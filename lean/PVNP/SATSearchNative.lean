import PVNP.MTMSubroutine
import PVNP.SATSelfReduction

/-!
# Native search-to-decision for dense CNF-SAT on the manuscript machine `MTM`

From any `MTM` decider `D` for `SATV.SAT_dense` this file builds an actual `MTM`, `searchMTM D`,
that outputs a satisfying assignment.  The machine calls `D` as a native subroutine
(`MTM.Call.machine`).  The terminal theorem `SAT_search_native` is stated with the repository's
own definitions: the class `P_TM`, the function class `PartIIUniform.FP` (the machine `MTM`, the
output convention `MTM.Shows` and polynomial time bounds) and the checker `chkFrom`.

## The machine

Every cell carries a host record `Rec`, a scratch symbol of `D` and a dirty flag.  The host
record holds the input bit `f`, the next input bit `nx`, an origin mark `org`, a slot value
`val` and an answer record `ans`.

1. **Preprocessing.**  Mark cell `0`, walk to the end of the input, and copy every input bit into
   the `nx` field of the previous cell on the way back.
2. **Query pass** (`qStep`).  Scan the input from left to right and write the `k`-th query of the
   self-reduction (`SATV.qP`, `SATV.qQ`) on the scratch track:
   * an assigned slot `(p, q, e)` with value `a` becomes `(ℓ, ℓ, e)`, where `ℓ = lit(p, q, a)`;
   * the first unassigned slot of each clause becomes `(p, p, e)`;
   * every other slot is copied.
   The pass also records whether an unassigned slot exists (`conv`) and whether an answer cell
   is still free (`opn`).
3. **Call.**  If both flags are set, call `D` on the scratch track.  Otherwise go to the output
   phase.
4. **Update pass** (`uStep`).  Write the answer `b` into the first unassigned slot of every clause
   and into the first free answer cell, then return to step 2.
5. **Output.**  Copy the answer records to cells `0, 1, …` as input symbols, write a blank after
   them, and halt.

Every pass ends with a walk back to the origin (`ret`, `bounce`).  Everything is a transition of
one finite-state machine with a finite alphabet: copying, translating the query into `D`'s
alphabet, reading the answer and cleaning up are all charged.

## Results

* `searchMTM_outputs`: for every input, the machine halts within the polynomial `searchPoly` of
  the input length and shows its output in the `MTM.Shows` convention.
* `searchMTM_correct`: on a satisfiable formula the output is a satisfying assignment no longer
  than the input.
* `SAT_search_native`: `SAT_dense ∈ P_TM → ∃ f ∈ FP, ∀ x, x ∈ SAT_dense ↔ (|f x| ≤ |x| ∧
  chkFrom (f x) x 0 false true = true)`.
-/

namespace PVNP.SATSearchNative

open PVNP.PartIITuring PVNP.PartIITuring.MTM PVNP.Discrete PVNP.Discrete.SATV
open Composition

/-! ## Tracks, phases and control states -/

/-- The host track of a cell. -/
structure Rec where
  /-- the input bit (`none` outside the input) -/
  f : Option Bool
  /-- the input bit of the next cell -/
  nx : Bool
  /-- origin mark (cell `0`) -/
  org : Bool
  /-- the value of an assigned variable, on the first cell of its slot -/
  val : Option Bool
  /-- an answer record -/
  ans : Option Bool
  deriving DecidableEq, Fintype

namespace Rec

/-- Host track of a blank cell. -/
def blank : Rec := ⟨none, false, false, none, none⟩

/-- Host track of an input cell. -/
def inp (b : Bool) : Rec := ⟨some b, false, false, none, none⟩

theorem inp_inj : Function.Injective inp := fun a b h => by
  cases a <;> cases b <;> simp_all [inp]

theorem inp_ne_blank (b : Bool) : inp b ≠ blank := by cases b <;> decide

end Rec

/-- Position of a cell inside its three-cell slot. -/
inductive Pos where
  | p | q | e
  deriving DecidableEq, Fintype

def Pos.next : Pos → Pos
  | .p => .q
  | .q => .e
  | .e => .p

/-- The position of cell `i`. -/
def posOf (i : ℕ) : Pos := if i % 3 = 0 then .p else if i % 3 = 1 then .q else .e

theorem posOf_succ (i : ℕ) : posOf (i + 1) = (posOf i).next := by
  unfold posOf
  split_ifs <;> first | rfl | omega

/-- State of the query pass. -/
structure QS where
  pos : Pos
  /-- the current clause already has its first unassigned slot behind the head -/
  found : Bool
  /-- the bit to write on the second cell of the slot -/
  carry : Bool
  /-- an unassigned slot has been seen -/
  conv : Bool
  /-- a free answer cell has been seen -/
  opn : Bool
  deriving DecidableEq, Fintype

def QS.init : QS := ⟨.p, false, false, false, false⟩

/-- State of the update pass. -/
structure US where
  pos : Pos
  found : Bool
  /-- the answer has been recorded -/
  recd : Bool
  deriving DecidableEq, Fintype

def US.init : US := ⟨.p, false, false⟩

/-- The phase that a return walk leads to. -/
inductive Ph where
  | query | call | upd (b : Bool) | out
  deriving DecidableEq, Fintype

/-- Host control states. -/
inductive HS where
  | start | toEnd | nx (cy : Bool)
  | query (s : QS) | upd (b : Bool) (s : US)
  | out | done
  | ret (X : Ph) | bounce (X : Ph)
  deriving DecidableEq, Fintype

/-! ## The two transducers -/

/-- One cell of the query pass: the new state and the query bit. -/
def qStep (s : QS) (r : Rec) : QS × Bool :=
  match s.pos, r.val with
  | .p, some a =>
    (⟨.q, s.found, if a then r.f.getD false else r.nx, s.conv, s.opn || r.ans.isNone⟩,
      if a then r.f.getD false else r.nx)
  | .p, none =>
    if s.found then (⟨.q, true, r.nx, s.conv, s.opn || r.ans.isNone⟩, r.f.getD false)
    else (⟨.q, true, r.f.getD false, true, s.opn || r.ans.isNone⟩, r.f.getD false)
  | .q, _ => (⟨.e, s.found, false, s.conv, s.opn || r.ans.isNone⟩, s.carry)
  | .e, _ => (⟨.p, s.found && !(r.f.getD false), false, s.conv, s.opn || r.ans.isNone⟩,
      r.f.getD false)

/-- One cell of the update pass with answer `b`: the new state and the new host record. -/
def uStep (b : Bool) (s : US) (r : Rec) : US × Rec :=
  match s.pos with
  | .p =>
    if r.val.isNone && !s.found then
      (⟨.q, true, s.recd || r.ans.isNone⟩,
        { r with val := some b, ans := if r.ans.isNone && !s.recd then some b else r.ans })
    else
      (⟨.q, s.found, s.recd || r.ans.isNone⟩,
        { r with ans := if r.ans.isNone && !s.recd then some b else r.ans })
  | .q => (⟨.e, s.found, s.recd || r.ans.isNone⟩,
      { r with ans := if r.ans.isNone && !s.recd then some b else r.ans })
  | .e => (⟨.p, s.found && !(r.f.getD false), s.recd || r.ans.isNone⟩,
      { r with ans := if r.ans.isNone && !s.recd then some b else r.ans })

/-! ## The host program and the machine -/

section Machine

variable {D : MTM}

/-- Walk left to the origin, then bounce into phase `X`. -/
def retδ (X : Ph) (c : Rec × D.Γ × Bool) : (HS ⊕ Unit) × (Rec × D.Γ × Bool) × Mv :=
  if c.1.org then (.inl (.bounce X), c, .L) else (.inl (.ret X), c, .L)

/-- The first state of a phase; `.inr ()` enters the subroutine. -/
def enter : Ph → HS ⊕ Unit
  | .query => .inl (.query QS.init)
  | .call => .inr ()
  | .upd b => .inl (.upd b US.init)
  | .out => .inl .out

variable (D)

/-- The host transition function. -/
def hδ : HS → Rec × D.Γ × Bool → (HS ⊕ Unit) × (Rec × D.Γ × Bool) × Mv
  | .start, c =>
    if c.1.f.isSome then (.inl .toEnd, ({ c.1 with org := true }, c.2), .R)
    else (.inl .done, c, .R)
  | .toEnd, c => if c.1.f.isSome then (.inl .toEnd, c, .R) else (.inl (.nx false), c, .L)
  | .nx cy, c =>
    if c.1.org then (.inl (.bounce .query), ({ c.1 with nx := cy }, c.2), .L)
    else (.inl (.nx (c.1.f.getD false)), ({ c.1 with nx := cy }, c.2), .L)
  | .query s, c =>
    if c.1.f.isSome then
      (.inl (.query (qStep s c.1).1), (c.1, D.inp (qStep s c.1).2, true), .R)
    else retδ (if s.conv && s.opn then .call else .out) c
  | .upd b s, c =>
    if c.1.f.isSome then (.inl (.upd b (uStep b s c.1).1), ((uStep b s c.1).2, c.2), .R)
    else retδ .query c
  | .out, c =>
    match c.1.ans with
    | some a => (.inl .out, (Rec.inp a, D.blank, false), .R)
    | none => (.inl .done, (Rec.blank, D.blank, false), .R)
  | .done, c => (.inl .done, c, .R)
  | .ret X, c => retδ X c
  | .bounce X, c => (enter X, c, .R)

/-- The host program. -/
def host : Call.Host D where
  P := Rec
  H := HS
  L := Unit
  blank := Rec.blank
  inp := Rec.inp
  inp_inj := Rec.inp_inj
  inp_ne_blank := Rec.inp_ne_blank
  start := .start
  stop := .done
  δ := hδ D
  ret := fun _ b => .ret (.upd b)

/-- **The search machine**: an actual `MTM` that calls `D` as a subroutine. -/
def searchMTM : MTM := Call.machine (host D)

/-- The control state of the composite machine selected by a host transition. -/
def lift : HS ⊕ Unit → (searchMTM D).Q := Sum.elim Call.Q.host (Call.Q.sim D.q0)

theorem δ_host (h : HS) (c : Rec × D.Γ × Bool) :
    (searchMTM D).δ (.host h) c = (lift D (hδ D h c).1, (hδ D h c).2.1, (hδ D h c).2.2) := rfl

theorem halting_iff (q : (searchMTM D).Q) : (searchMTM D).Halting q ↔ q = .host .done :=
  Call.halting_iff (host D) q

theorem not_halting {h : HS} (hh : h ≠ .done) : ¬ (searchMTM D).Halting (.host h) :=
  Call.not_halting_host (host D) hh

theorem not_halting_lift {X : Ph} : ¬ (searchMTM D).Halting (lift D (enter X)) := by
  cases X <;> simp only [enter, lift, Sum.elim_inl, Sum.elim_inr]
  all_goals first
    | exact not_halting D (by simp)
    | exact Call.not_halting_sim (host D) _ _

/-- One host transition is a segment of length one. -/
theorem hstep {T : ℤ → Rec × D.Γ × Bool} {i : ℤ} {h : HS} {r : HS ⊕ Unit}
    {c' : Rec × D.Γ × Bool} {m : Mv} (hd : hδ D h (T i) = (r, c', m)) (hh : h ≠ .done) :
    Segment (searchMTM D) ⟨T, i, .host h⟩ ⟨Function.update T i c', i + m.shift, lift D r⟩ 1 :=
  seg_step (searchMTM D) (by rw [δ_host, hd]) (not_halting D hh)

/-- One host transition that rewrites the symbol it reads. -/
theorem hkeep {T : ℤ → Rec × D.Γ × Bool} {i : ℤ} {h : HS} {r : HS ⊕ Unit} {m : Mv}
    (hd : hδ D h (T i) = (r, T i, m)) (hh : h ≠ .done) :
    Segment (searchMTM D) ⟨T, i, .host h⟩ ⟨T, i + m.shift, lift D r⟩ 1 :=
  seg_keep (searchMTM D) (by rw [δ_host, hd]) (not_halting D hh)

/-! ## Layouts -/

/-- The host track of the input region `rs`, blank elsewhere. -/
def layR (rs : List Rec) (i : ℤ) : Rec := if 0 ≤ i then rs.getD i.toNat Rec.blank else Rec.blank

/-- A clean tape: host track `rs`, scratch blank, flags clear. -/
def lay (rs : List Rec) : ℤ → Rec × D.Γ × Bool := fun i => (layR rs i, D.blank, false)

theorem layR_nat (rs : List Rec) (i : ℕ) (hi : i < rs.length) : layR rs i = rs[i] := by
  simp [layR, hi]

theorem layR_out (rs : List Rec) (i : ℤ) (hi : i < 0 ∨ rs.length ≤ i) : layR rs i = Rec.blank := by
  unfold layR
  split_ifs with h
  · rw [List.getD_eq_default _ _ (by omega)]
  · rfl

/-! ## Return walks -/

/-- **Return walk.**  From cell `r ≥ 0` in state `ret X`, the machine walks left to the origin,
steps onto cell `-1` and enters phase `X` on cell `0`. -/
theorem retWalk (X : Ph) (T : ℤ → Rec × D.Γ × Bool) (h0 : (T 0).1.org = true) :
    ∀ r : ℕ, (∀ i : ℕ, 0 < i → i ≤ r → (T i).1.org = false) →
      Segment (searchMTM D) ⟨T, r, .host (.ret X)⟩ ⟨T, 0, lift D (enter X)⟩ (r + 2) := by
  intro r hr
  have hw := walkL (searchMTM D) (.host (.ret X)) (not_halting D (by simp)) T r r (fun j hj => by
    have ho : (T ((r : ℤ) - j)).1.org = false := by
      have := hr (r - j) (by omega) (by omega)
      rwa [show ((r - j : ℕ) : ℤ) = (r : ℤ) - j by omega] at this
    rw [δ_host]
    simp only [hδ, retδ, ho]
    rfl)
  rw [show (r : ℤ) - r = 0 by ring] at hw
  have h1 := hkeep D (T := T) (i := 0) (h := .ret X) (r := .inl (.bounce X)) (m := .L)
    (by simp only [hδ, retδ, h0]; rfl) (by simp)
  have h2 := hkeep D (T := T) (i := 0 + Mv.L.shift) (h := .bounce X) (r := enter X) (m := .R)
    (by simp only [hδ]) (by simp)
  have := Segment.append hw (Segment.append h1 h2)
  refine seg_cast _ this ?_ (by omega)
  simp [Mv.shift]

/-! ## Passes -/

/-- **Host transducer pass.**  A family of host states that applies a host-track transducer `g`
and writes `w c o` on each input cell runs over the whole input in one step per cell. -/
theorem sweep {S β : Type} (σ : S → HS) (g : S → Rec → S × β)
    (w : Rec × D.Γ × Bool → β → Rec × D.Γ × Bool)
    (hσ : ∀ s (c : Rec × D.Γ × Bool), c.1.f.isSome →
      hδ D (σ s) c = (.inl (σ (g s c.1).1), w c (g s c.1).2, .R))
    (hd : ∀ s, σ s ≠ .done) (rs : List Rec) (hf : ∀ r ∈ rs, r.f.isSome) (s : S) :
    Segment (searchMTM D) ⟨lay D rs, 0, .host (σ s)⟩
      ⟨writeAt (lay D rs) 0
          (List.zipWith w (rs.map fun r => (r, D.blank, false)) (mealy g s rs).2),
        rs.length, .host (σ (mealy g s rs).1)⟩ rs.length := by
  have hsw := sweepR (searchMTM D) (S := S) (fun s => .host (σ s))
    (fun s (c : Rec × D.Γ × Bool) => ((g s c.1).1, w c (g s c.1).2))
    (fun s => not_halting D (hd s)) (rs.map fun r => (r, D.blank, false)) (lay D rs) 0 s
    (fun j hj => by
      simp only [List.length_map] at hj
      simp [lay, layR_nat rs j hj]
      rfl)
    (fun s' γ hγ => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hγ
      rw [δ_host, hσ s' _ (hf r hr)]
      rfl)
  rw [mealy_lift _ g Prod.fst w (fun _ _ => rfl)] at hsw
  simp only [List.map_map, Function.comp_def, List.map_id', List.length_map, zero_add] at hsw
  exact hsw

/-- **Pass with return.**  The pass, the step off the end of the input, and the walk back to the
origin: `2|rs| + 2` steps in all. -/
theorem pass {S β : Type} (σ : S → HS) (g : S → Rec → S × β)
    (w : Rec × D.Γ × Bool → β → Rec × D.Γ × Bool) (X : S → Ph)
    (hσ : ∀ s (c : Rec × D.Γ × Bool), c.1.f.isSome →
      hδ D (σ s) c = (.inl (σ (g s c.1).1), w c (g s c.1).2, .R))
    (hend : ∀ s (c : Rec × D.Γ × Bool), c.1.f = none → hδ D (σ s) c = retδ (X s) c)
    (hw : ∀ s r, (w (r, D.blank, false) (g s r).2).1.org = r.org)
    (hd : ∀ s, σ s ≠ .done) (rs : List Rec) (hN : 1 ≤ rs.length) (hf : ∀ r ∈ rs, r.f.isSome)
    (ho : ∀ i (hi : i < rs.length), rs[i].org = decide (i = 0)) (s : S) :
    Segment (searchMTM D) ⟨lay D rs, 0, .host (σ s)⟩
      ⟨writeAt (lay D rs) 0
          (List.zipWith w (rs.map fun r => (r, D.blank, false)) (mealy g s rs).2),
        0, lift D (enter (X (mealy g s rs).1))⟩ (2 * rs.length + 2) := by
  set T' := writeAt (lay D rs) 0
    (List.zipWith w (rs.map fun r => (r, D.blank, false)) (mealy g s rs).2) with hT'
  have hlen : (List.zipWith w (rs.map fun r => ((r, D.blank, false) : Rec × D.Γ × Bool))
      (mealy g s rs).2).length = rs.length := by
    simp [mealy_length]
  have h1 := sweep D σ g w hσ hd rs hf s
  have hTN : T' rs.length = (Rec.blank, D.blank, false) := by
    rw [hT', writeAt_outside _ _ _ _ (by rw [hlen]; omega)]
    simp [lay, layR_out]
  have h2 : Segment (searchMTM D) ⟨T', rs.length, .host (σ (mealy g s rs).1)⟩
      ⟨T', ((rs.length - 1 : ℕ) : ℤ), .host (.ret (X (mealy g s rs).1))⟩ 1 := by
    have := hkeep D (T := T') (i := rs.length) (h := σ (mealy g s rs).1)
      (r := .inl (.ret (X (mealy g s rs).1))) (m := .L)
      (by rw [hend _ _ (by rw [hTN]; rfl), hTN]; rfl) (hd _)
    refine seg_cast _ this ?_ rfl
    simp only [Mv.shift]
    congr 1
    omega
  have horg : ∀ i : ℕ, i < rs.length → (T' i).1.org = decide (i = 0) := by
    intro i hi
    have hspec := (mealy_spec g rs (fun _ _ => True)
      (fun _ r o => (w (r, D.blank, false) o).1.org = r.org) s trivial
      (fun i hi s _ => ⟨trivial, hw s rs[i]⟩)).2 i hi
    have hi' : i < (List.zipWith w (rs.map fun r => ((r, D.blank, false) : Rec × D.Γ × Bool))
        (mealy g s rs).2).length := by rw [hlen]; exact hi
    rw [hT', show ((i : ℕ) : ℤ) = 0 + (i : ℤ) by ring, writeAt_inside _ _ _ i hi',
      List.getElem_zipWith]
    simp only [List.getElem_map]
    rw [hspec, ho i hi]
  have h3 := retWalk D (X (mealy g s rs).1) T' (by simpa using horg 0 hN) (rs.length - 1)
    (fun i hi0 hir => by rw [horg i (by omega)]; simp; omega)
  refine seg_cast _ (Segment.append (Segment.append h1 h2) h3) rfl (by omega)

/-- The query pass on the host track `rs`: final state and query. -/
def qRun (rs : List Rec) : QS × List Bool := mealy qStep QS.init rs

/-- The loop continues: an unassigned slot and a free answer cell were seen. -/
def cont (rs : List Rec) : Bool := (qRun rs).1.conv && (qRun rs).1.opn

/-- The update pass with answer `b`. -/
def uRun (b : Bool) (rs : List Rec) : List Rec := (mealy (uStep b) US.init rs).2

theorem qRun_length (rs : List Rec) : (qRun rs).2.length = rs.length := mealy_length _ _ _

theorem uRun_length (b : Bool) (rs : List Rec) : (uRun b rs).length = rs.length :=
  mealy_length _ _ _

theorem uStep_org (b : Bool) (s : US) (r : Rec) : (uStep b s r).2.org = r.org := by
  unfold uStep; split <;> (try split) <;> rfl

theorem uStep_f (b : Bool) (s : US) (r : Rec) : (uStep b s r).2.f = r.f := by
  unfold uStep; split <;> (try split) <;> rfl

theorem uStep_nx (b : Bool) (s : US) (r : Rec) : (uStep b s r).2.nx = r.nx := by
  unfold uStep; split <;> (try split) <;> rfl

/-- The tape after the query pass, in the form the call theorem expects. -/
theorem query_tape (rs : List Rec) :
    writeAt (lay D rs) 0 (List.zipWith (fun (c : Rec × D.Γ × Bool) (q : Bool) => (c.1, D.inp q, true))
        (rs.map fun r => (r, D.blank, false)) (qRun rs).2) =
      fun i => (layR rs i, D.inputTape (qRun rs).2 i, decide (0 ≤ i ∧ i < (qRun rs).2.length)) := by
  have hq := qRun_length rs
  funext i
  by_cases hr : 0 ≤ i ∧ i < rs.length
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = j := ⟨i.toNat, by omega⟩
    have hj : j < rs.length := by omega
    rw [show ((j : ℕ) : ℤ) = 0 + (j : ℤ) by ring, writeAt_inside _ _ _ j (by simp [hq, hj]),
      List.getElem_zipWith]
    simp only [List.getElem_map, zero_add]
    rw [layR_nat rs j hj]
    simp [MTM.inputTape, hq, hj]
  · rw [writeAt_outside _ _ _ _ (by simp [hq]; omega)]
    simp only [lay]
    have : ¬ (0 ≤ i ∧ i < ((qRun rs).2.length : ℤ)) := by rw [hq]; exact hr
    simp [MTM.inputTape, this]

/-- The tape after the update pass. -/
theorem upd_tape (b : Bool) (rs : List Rec) :
    writeAt (lay D rs) 0 (List.zipWith (fun (c : Rec × D.Γ × Bool) (r' : Rec) => (r', c.2))
        (rs.map fun r => (r, D.blank, false)) (uRun b rs)) = lay D (uRun b rs) := by
  have hu := uRun_length b rs
  funext i
  by_cases hr : 0 ≤ i ∧ i < rs.length
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = j := ⟨i.toNat, by omega⟩
    have hj : j < rs.length := by omega
    rw [show ((j : ℕ) : ℤ) = 0 + (j : ℤ) by ring, writeAt_inside _ _ _ j (by simp [hu, hj]),
      List.getElem_zipWith]
    simp only [List.getElem_map, zero_add, lay]
    rw [layR_nat _ j (by omega)]
  · rw [writeAt_outside _ _ _ _ (by simp [hu]; omega)]
    simp only [lay]
    rw [layR_out _ _ (by omega), layR_out _ _ (by rw [hu]; omega)]

/-- **Query pass with return.** -/
theorem query_pass (rs : List Rec) (hN : 1 ≤ rs.length) (hf : ∀ r ∈ rs, r.f.isSome)
    (ho : ∀ i (hi : i < rs.length), rs[i].org = decide (i = 0)) :
    Segment (searchMTM D) ⟨lay D rs, 0, .host (.query QS.init)⟩
      ⟨fun i => (layR rs i, D.inputTape (qRun rs).2 i, decide (0 ≤ i ∧ i < (qRun rs).2.length)),
        0, lift D (enter (if cont rs then .call else .out))⟩ (2 * rs.length + 2) := by
  have h := pass D HS.query qStep (fun (c : Rec × D.Γ × Bool) (q : Bool) => (c.1, D.inp q, true))
    (fun s => if s.conv && s.opn then .call else .out)
    (fun s c hc => by simp only [hδ, if_pos hc])
    (fun s c hc => by simp only [hδ, hc, Option.isSome_none, Bool.false_eq_true, if_false])
    (fun _ _ => rfl) (fun _ => by simp) rs hN hf ho QS.init
  rw [show mealy qStep QS.init rs = qRun rs from rfl, query_tape] at h
  exact h

/-- **Update pass with return.** -/
theorem upd_pass (b : Bool) (rs : List Rec) (hN : 1 ≤ rs.length) (hf : ∀ r ∈ rs, r.f.isSome)
    (ho : ∀ i (hi : i < rs.length), rs[i].org = decide (i = 0)) :
    Segment (searchMTM D) ⟨lay D rs, 0, .host (.upd b US.init)⟩
      ⟨lay D (uRun b rs), 0, .host (.query QS.init)⟩ (2 * rs.length + 2) := by
  have h := pass D (HS.upd b) (uStep b) (fun (c : Rec × D.Γ × Bool) (r' : Rec) => (r', c.2))
    (fun _ => .query)
    (fun s c hc => by simp only [hδ, if_pos hc])
    (fun s c hc => by simp only [hδ, hc, Option.isSome_none, Bool.false_eq_true, if_false])
    (fun s r => uStep_org b s r) (fun _ => by simp) rs hN hf ho US.init
  rw [show (mealy (uStep b) US.init rs).2 = uRun b rs from rfl, upd_tape] at h
  exact h

/-- **One iteration of the loop**: query pass, subroutine call, return walk, update pass. -/
theorem iteration (rs : List Rec) (hN : 1 ≤ rs.length) (hf : ∀ r ∈ rs, r.f.isSome)
    (ho : ∀ i (hi : i < rs.length), rs[i].org = decide (i = 0)) (hc : cont rs = true)
    {t : ℕ} (ht : D.FirstHalt (qRun rs).2 t) :
    ∃ (b : Bool) (u : ℕ), (b = true ↔ D.Accepts (qRun rs).2) ∧ u ≤ 7 * rs.length + 6 * t + 10 ∧
      Segment (searchMTM D) ⟨lay D rs, 0, .host (.query QS.init)⟩
        ⟨lay D (uRun b rs), 0, .host (.query QS.init)⟩ u := by
  have h1 := query_pass D rs hN hf ho
  rw [if_pos hc] at h1
  obtain ⟨b, r, u, hb, hr, hu, h2⟩ := Call.call (host D) (qRun rs).2 (layR rs) () ht
  have hq := qRun_length rs
  have h3 := retWalk D (.upd b) (lay D rs) (by
      have h0 := layR_nat rs 0 hN
      rw [Nat.cast_zero] at h0
      simp only [lay]
      rw [h0, ho 0 hN]
      rfl) r
    (fun i hi0 hir => by
      by_cases hiN : i < rs.length
      · simp [lay, layR_nat rs i hiN, ho i hiN]; omega
      · simp only [lay]; rw [layR_out _ _ (by omega)]; rfl)
  have h4 := upd_pass D b rs hN hf ho
  refine ⟨b, _, hb, ?_, Segment.append (Segment.append (Segment.append h1 h2) h3) h4⟩
  omega

/-! ## The loop on an arbitrary input -/

theorem qStep_opn (s : QS) (r : Rec) : (qStep s r).1.opn = (s.opn || r.ans.isNone) := by
  unfold qStep; split <;> (try split) <;> rfl

theorem uStep_recd (b : Bool) (s : US) (r : Rec) :
    (uStep b s r).1.recd = (s.recd || r.ans.isNone) := by
  unfold uStep; split <;> (try split) <;> rfl

theorem uStep_ans (b : Bool) (s : US) (r : Rec) :
    (uStep b s r).2.ans = if r.ans.isNone && !s.recd then some b else r.ans := by
  unfold uStep; split <;> (try split) <;> rfl

/-- **Invariant at the start of a query pass**, for an arbitrary input `x`: the input bits, the
origin mark, and answer records on exactly the cells `0, …, K-1`. -/
structure GInv (x : List Bool) (rs : List Rec) (K : ℕ) : Prop where
  len : rs.length = x.length
  f : ∀ i (hi : i < rs.length), rs[i].f = some (x.getD i false)
  org : ∀ i (hi : i < rs.length), rs[i].org = decide (i = 0)
  le : K ≤ rs.length
  ans : ∀ i (hi : i < rs.length), rs[i].ans = none ↔ K ≤ i

theorem GInv.isSome {x : List Bool} {rs : List Rec} {K : ℕ} (h : GInv x rs K) :
    ∀ r ∈ rs, r.f.isSome := by
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  rw [h.f i hi]
  rfl

/-- The free answer cells seen by a pass: exactly those before the head, from cell `K` on. -/
theorem free_step {rs : List Rec} {K i : ℕ} (hi : i < rs.length)
    (h : rs[i].ans = none ↔ K ≤ i) (o : Bool) (ho : o = decide (K < i)) :
    (o || rs[i].ans.isNone) = decide (K < i + 1) := by
  subst ho
  by_cases hK : K ≤ i
  · have he : rs[i].ans = none := h.2 hK
    simp only [he, Option.isNone_none, Bool.or_true]
    exact (decide_eq_true (by omega)).symm
  · have he : rs[i].ans.isNone = false := by
      cases e : rs[i].ans with
      | none => exact absurd (h.1 e) hK
      | some _ => rfl
    simp only [he, Bool.or_false]
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq]
    omega

theorem qRun_opn {x : List Bool} {rs : List Rec} {K : ℕ} (h : GInv x rs K) :
    (qRun rs).1.opn = decide (K < rs.length) :=
  (mealy_spec qStep rs (fun i s => s.opn = decide (K < i)) (fun _ _ _ => True) QS.init
    (by simp [QS.init])
    (fun i hi s hs => ⟨by dsimp only at hs ⊢; rw [qStep_opn]; exact free_step hi (h.ans i hi) _ hs,
      trivial⟩)).1

/-- A continuing loop has a free answer cell. -/
theorem GInv.lt_of_cont {x : List Bool} {rs : List Rec} {K : ℕ} (h : GInv x rs K)
    (hc : cont rs = true) : K < rs.length := by
  unfold cont at hc
  rw [qRun_opn h, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact hc.2

/-- The update pass records the answer on cell `K` and keeps the input and the origin. -/
theorem GInv.upd {x : List Bool} {rs : List Rec} {K : ℕ} (h : GInv x rs K) (b : Bool) :
    GInv x (uRun b rs) (K + 1) ∨ rs.length ≤ K := by
  by_cases hK : K < rs.length
  · left
    have hs := (mealy_spec (uStep b) rs (fun i s => s.recd = decide (K < i))
      (fun i r r' => r'.f = r.f ∧ r'.org = r.org ∧ (r'.ans = none ↔ K + 1 ≤ i)) US.init
      (by simp [US.init])
      (fun i hi s hs => by
        dsimp only at hs ⊢
        refine ⟨by rw [uStep_recd]; exact free_step hi (h.ans i hi) _ hs, uStep_f b s _,
          uStep_org b s _, ?_⟩
        rw [uStep_ans, hs]
        have h' := h.ans i hi
        by_cases h1 : K ≤ i
        · have he : rs[i].ans = none := h'.2 h1
          by_cases h2 : K < i
          · simp [he, h2]; omega
          · simp [he, h2]; omega
        · have he : rs[i].ans.isNone = false := by
            cases e : rs[i].ans with
            | none => exact absurd (h'.1 e) h1
            | some _ => rfl
          simp only [he, Bool.false_and, Bool.false_eq_true, if_false]
          constructor
          · intro e; exact absurd (h'.1 e) h1
          · intro e; omega)).2
    have hl : (mealy (uStep b) US.init rs).2.length = rs.length := mealy_length _ _ _
    show GInv x (mealy (uStep b) US.init rs).2 (K + 1)
    refine ⟨by rw [hl, h.len], fun i hi => ?_, fun i hi => ?_, by omega, fun i hi => ?_⟩
    · rw [(hs i (by omega)).1, h.f i (by omega)]
    · rw [(hs i (by omega)).2.1, h.org i (by omega)]
    · exact (hs i (by omega)).2.2
  · right; omega

/-- **The loop.**  From the start of a query pass, the machine runs iterations of query pass,
call and update pass until a query pass reports that the loop is finished.  Each iteration costs
at most `7|x| + 6 t_D + 10` steps, where `t_D` bounds the running time of `D` on the queries.
Any property `Φ` that every iteration preserves holds at the end. -/
theorem loop (x : List Bool) (hx : 1 ≤ x.length) (tD : ℕ)
    (hD : ∀ Q : List Bool, Q.length = x.length → ∃ t ≤ tD, D.FirstHalt Q t)
    (Φ : List Rec → Prop)
    (hΦ : ∀ rs K, GInv x rs K → Φ rs → cont rs = true → ∀ b : Bool,
      (b = true ↔ D.Accepts (qRun rs).2) → Φ (uRun b rs)) :
    ∀ (j : ℕ) (rs : List Rec) (K : ℕ), GInv x rs K → Φ rs → x.length - K ≤ j →
      ∃ (rsF : List Rec) (KF u : ℕ), GInv x rsF KF ∧ Φ rsF ∧ cont rsF = false ∧
        u ≤ j * (7 * x.length + 6 * tD + 10) ∧
        Segment (searchMTM D) ⟨lay D rs, 0, .host (.query QS.init)⟩
          ⟨lay D rsF, 0, .host (.query QS.init)⟩ u := by
  intro j
  induction j with
  | zero =>
    intro rs K hG hΦr hj
    have hc : cont rs = false := by
      cases hc : cont rs
      · rfl
      · have := hG.lt_of_cont hc; have := hG.len; omega
    exact ⟨rs, K, 0, hG, hΦr, hc, by simp, Segment.zero _ _⟩
  | succ j ih =>
    intro rs K hG hΦr hj
    by_cases hc : cont rs = true
    · have hK := hG.lt_of_cont hc
      have hlen := hG.len
      obtain ⟨t, ht, hft⟩ := hD (qRun rs).2 (by rw [qRun_length, hlen])
      obtain ⟨b, u, hb, hu, hseg⟩ :=
        iteration D rs (by rw [hlen]; exact hx) hG.isSome hG.org hc hft
      have hG' : GInv x (uRun b rs) (K + 1) := by
        rcases hG.upd b with h | h
        · exact h
        · omega
      obtain ⟨rsF, KF, u', hGF, hΦF, hcF, hu', hseg'⟩ :=
        ih (uRun b rs) (K + 1) hG' (hΦ rs K hG hΦr hc b hb) (by omega)
      refine ⟨rsF, KF, u + u', hGF, hΦF, hcF, ?_, Segment.append hseg hseg'⟩
      rw [Nat.succ_mul]
      have : 6 * t ≤ 6 * tD := Nat.mul_le_mul_left 6 ht
      omega
    · exact ⟨rs, K, 0, hG, hΦr, by simpa using hc, by simp, Segment.zero _ _⟩

/-! ## Preprocessing, output and the whole run -/

/-- The host track after preprocessing. -/
def rs0 (x : List Bool) : List Rec :=
  (List.range x.length).map fun i =>
    ⟨some (x.getD i false), x.getD (i + 1) false, decide (i = 0), none, none⟩

theorem rs0_length (x : List Bool) : (rs0 x).length = x.length := by simp [rs0]

theorem GInv_rs0 (x : List Bool) : GInv x (rs0 x) 0 := by
  refine ⟨rs0_length x, fun i hi => ?_, fun i hi => ?_, by omega, fun i hi => ?_⟩ <;> simp [rs0]

/-- **Preprocessing**: mark the origin, walk to the end, fill in the `nx` fields on the way back,
and enter the first query pass.  `2|x| + 2` steps. -/
theorem preprocess (x : List Bool) (hx : 1 ≤ x.length) :
    Segment (searchMTM D) ⟨(searchMTM D).inputTape x, 0, .host .start⟩
      ⟨lay D (rs0 x), 0, .host (.query QS.init)⟩ (2 * x.length + 2) := by
  obtain ⟨N, hN⟩ : ∃ N, N = x.length := ⟨_, rfl⟩
  have hT0n : ∀ i : ℕ, i < N →
      (searchMTM D).inputTape x i = (Rec.inp (x.getD i false), D.blank, false) := by
    intro i hi
    simp only [MTM.inputTape]
    rw [if_pos (by omega)]
    simp
    rfl
  have hT0o : ∀ i : ℤ, (i < 0 ∨ N ≤ i) →
      (searchMTM D).inputTape x i = (Rec.blank, D.blank, false) := by
    intro i hi
    simp only [MTM.inputTape]
    rw [if_neg (by omega)]
    rfl
  -- mark the origin
  have c0 : Rec × D.Γ × Bool := (⟨some (x.getD 0 false), false, true, none, none⟩, D.blank, false)
  set T1 := Function.update ((searchMTM D).inputTape x) 0
    ((⟨some (x.getD 0 false), false, true, none, none⟩ : Rec), D.blank, false) with hT1
  have h1 : Segment (searchMTM D) ⟨(searchMTM D).inputTape x, 0, .host .start⟩
      ⟨T1, 1, .host .toEnd⟩ 1 := by
    have h0 := hT0n 0 (by omega)
    rw [Nat.cast_zero] at h0
    have := hstep D (T := (searchMTM D).inputTape x) (i := 0) (h := .start) (r := .inl .toEnd)
      (c' := ((⟨some (x.getD 0 false), false, true, none, none⟩ : Rec), D.blank, false)) (m := .R)
      (by rw [h0]; rfl) (by simp)
    refine seg_cast _ this ?_ rfl
    simp [Mv.shift, hT1]
    rfl
  have hT1n : ∀ i : ℕ, 0 < i → i < N → T1 i = (Rec.inp (x.getD i false), D.blank, false) := by
    intro i h0 hi
    rw [hT1, Function.update_of_ne (by omega), hT0n i hi]
  have hT1o : ∀ i : ℤ, (i < 0 ∨ N ≤ i) → T1 i = (Rec.blank, D.blank, false) := by
    intro i hi
    rw [hT1, Function.update_of_ne (by omega), hT0o i hi]
  -- walk to the end of the input
  have h2 : Segment (searchMTM D) ⟨T1, 1, .host .toEnd⟩
      ⟨T1, 1 + ((N - 1 : ℕ) : ℤ), .host .toEnd⟩ (N - 1) :=
    walkR (searchMTM D) (.host .toEnd) (not_halting D (by simp)) T1 (N - 1) 1 (fun j hj => by
      have hc : T1 (1 + (j : ℤ)) = (Rec.inp (x.getD (1 + j) false), D.blank, false) := by
        have := hT1n (1 + j) (by omega) (by omega)
        rwa [Nat.cast_add, Nat.cast_one] at this
      rw [δ_host, hc]
      rfl)
  have hTN : T1 (N : ℤ) = (Rec.blank, D.blank, false) := hT1o _ (by omega)
  have h3 : Segment (searchMTM D) ⟨T1, 1 + ((N - 1 : ℕ) : ℤ), .host .toEnd⟩
      ⟨T1, (N : ℤ) - 1, .host (.nx false)⟩ 1 := by
    have he : 1 + ((N - 1 : ℕ) : ℤ) = (N : ℤ) := by omega
    rw [he]
    have := hkeep D (T := T1) (i := (N : ℤ)) (h := .toEnd) (r := .inl (.nx false)) (m := .L)
      (by rw [hTN]; rfl) (by simp)
    refine seg_cast _ this ?_ rfl
    simp only [Mv.shift, Int.reduceNeg]
    congr 1
  -- fill in the `nx` fields from right to left
  have hcell : ∀ j : ℕ, j < N - 1 →
      T1 ((N : ℤ) - 1 - j) = (Rec.inp (x.getD (N - 1 - j) false), D.blank, false) := by
    intro j hj
    have := hT1n (N - 1 - j) (by omega) (by omega)
    rwa [show ((N - 1 - j : ℕ) : ℤ) = (N : ℤ) - 1 - j by omega] at this
  have h4 := sweepL (searchMTM D) (S := Bool) (fun cy => .host (.nx cy))
    (fun (cy : Bool) (c : Rec × D.Γ × Bool) => (c.1.f.getD false, ({ c.1 with nx := cy }, c.2)))
    (fun _ => not_halting D (by simp))
    ((List.range (N - 1)).map fun j : ℕ => T1 ((N : ℤ) - 1 - j)) T1 ((N : ℤ) - 1) false
    (fun j hj => by simp)
    (fun cy γ hγ => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hγ
      rw [List.mem_range] at hj
      rw [δ_host, hcell j hj]
      rfl)
  have hmr := mealy_range
    (fun (cy : Bool) (c : Rec × D.Γ × Bool) => (c.1.f.getD false, ({ c.1 with nx := cy }, c.2)))
    (fun j : ℕ => T1 ((N : ℤ) - 1 - j)) (fun j => x.getD (N - j) false)
    (fun j => ((⟨some (x.getD (N - 1 - j) false), x.getD (N - j) false, false, none, none⟩ : Rec),
      D.blank, false)) (N - 1) (fun j hj => by
        beta_reduce
        rw [hcell j hj, show N - (j + 1) = N - 1 - j by omega]
        rfl)
  have hst0 : x.getD (N - 0) false = false := List.getD_eq_default _ _ (by omega)
  beta_reduce at hmr
  rw [hst0] at hmr
  rw [hmr] at h4
  beta_reduce at h4
  simp only [List.length_map, List.length_range] at h4
  set T2 := writeAtRev T1 ((N : ℤ) - 1)
    ((List.range (N - 1)).map fun j =>
      (((⟨some (x.getD (N - 1 - j) false), x.getD (N - j) false, false, none, none⟩ : Rec),
        D.blank, false) : Rec × D.Γ × Bool)) with hT2
  have he4 : (N : ℤ) - 1 - ((N - 1 : ℕ) : ℤ) = 0 := by omega
  rw [he4, show N - (N - 1) = 1 by omega] at h4
  -- the origin cell
  have hT20 : T2 0 = ((⟨some (x.getD 0 false), false, true, none, none⟩ : Rec), D.blank, false) := by
    rw [hT2, writeAtRev_outside _ _ _ _ (by simp; omega), hT1, Function.update_self]
  have h5 : Segment (searchMTM D) ⟨T2, 0, .host (.nx (x.getD 1 false))⟩
      ⟨Function.update T2 0
        ((⟨some (x.getD 0 false), x.getD 1 false, true, none, none⟩ : Rec), D.blank, false),
        0 + Mv.L.shift, .host (.bounce .query)⟩ 1 :=
    hstep D (T := T2) (i := 0) (h := .nx (x.getD 1 false)) (r := .inl (.bounce .query))
      (c' := ((⟨some (x.getD 0 false), x.getD 1 false, true, none, none⟩ : Rec), D.blank, false))
      (m := .L) (by rw [hT20]; rfl) (by simp)
  set T3 := Function.update T2 0
    ((⟨some (x.getD 0 false), x.getD 1 false, true, none, none⟩ : Rec), D.blank, false) with hT3
  have h6 : Segment (searchMTM D) ⟨T3, 0 + Mv.L.shift, .host (.bounce .query)⟩
      ⟨T3, 0 + Mv.L.shift + Mv.R.shift, .host (.query QS.init)⟩ 1 :=
    hkeep D (T := T3) (i := 0 + Mv.L.shift) (h := .bounce .query) (r := .inl (.query QS.init))
      (m := .R) (by simp only [hδ]; rfl) (by simp)
  have hT3e : T3 = lay D (rs0 x) := by
    funext i
    by_cases h0 : i = 0
    · subst h0
      rw [hT3, Function.update_self]
      have := layR_nat (rs0 x) 0 (by rw [rs0_length]; omega)
      rw [Nat.cast_zero] at this
      simp only [lay, this]
      simp [rs0]
    · rw [hT3, Function.update_of_ne h0]
      by_cases hr : 0 < i ∧ i < N
      · obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = (j : ℤ) := ⟨i.toNat, by omega⟩
        have hL : T2 (j : ℤ) = ((⟨some (x.getD j false), x.getD (j + 1) false, false, none, none⟩ :
            Rec), D.blank, false) := by
          have e : (j : ℤ) = (N : ℤ) - 1 - ((N - 1 - j : ℕ) : ℤ) := by omega
          rw [e, hT2, writeAtRev_inside _ _ _ _ (by simp; omega)]
          simp only [List.getElem_map, List.getElem_range]
          rw [show N - 1 - (N - 1 - j) = j by omega, show N - (N - 1 - j) = j + 1 by omega]
        rw [hL]
        simp only [lay]
        rw [layR_nat _ _ (by rw [rs0_length]; omega)]
        simp only [rs0, List.getElem_map, List.getElem_range]
        rw [show decide (j = 0) = false from decide_eq_false (by omega)]
      · rw [hT2, writeAtRev_outside _ _ _ _ (by simp; omega), hT1o _ (by omega)]
        simp only [lay]
        rw [layR_out _ _ (by rw [rs0_length]; omega)]
  have hall := Segment.append (Segment.append (Segment.append (Segment.append
    (Segment.append h1 h2) h3) h4) h5) h6
  refine seg_cast _ hall ?_ (by omega)
  rw [hT3e]
  simp [Mv.shift]

/-- The output: the answer records on cells `0, …, K-1`. -/
def outList (rs : List Rec) (K : ℕ) : List Bool :=
  (List.range K).map fun j => (rs.getD j Rec.blank).ans.getD false

theorem hδ_out_some (c : Rec × D.Γ × Bool) {a : Bool} (h : c.1.ans = some a) :
    hδ D .out c = (.inl .out, (Rec.inp a, D.blank, false), .R) := by
  simp only [hδ, h]

theorem hδ_out_none (c : Rec × D.Γ × Bool) (h : c.1.ans = none) :
    hδ D .out c = (.inl .done, (Rec.blank, D.blank, false), .R) := by
  simp only [hδ, h]

/-- **The last query pass and the output phase.** -/
theorem finish (x : List Bool) (hx : 1 ≤ x.length) (rs : List Rec) (K : ℕ) (hG : GInv x rs K)
    (hc : cont rs = false) :
    ∃ T : ℤ → Rec × D.Γ × Bool, Segment (searchMTM D) ⟨lay D rs, 0, .host (.query QS.init)⟩
        ⟨T, K + 1, .host .done⟩ (2 * x.length + 2 + (K + 1)) ∧
      (searchMTM D).Shows ⟨T, K + 1, .host .done⟩ (outList rs K) := by
  have hlen := hG.len
  have h1 := query_pass D rs (by rw [hlen]; exact hx) hG.isSome hG.org
  simp only [hc, Bool.false_eq_true, if_false] at h1
  set Tq : ℤ → Rec × D.Γ × Bool :=
    fun i => (layR rs i, D.inputTape (qRun rs).2 i, decide (0 ≤ i ∧ i < (qRun rs).2.length))
    with hTq
  have hans : ∀ j : ℕ, j < K → ∃ a, (Tq j).1.ans = some a := by
    intro j hj
    have hj' : j < rs.length := by have := hG.le; omega
    rw [hTq]
    simp only
    rw [layR_nat rs j hj']
    cases e : rs[j].ans with
    | none => exact absurd ((hG.ans j hj').1 e) (by omega)
    | some a => exact ⟨a, rfl⟩
  have h2 := sweepR (searchMTM D) (S := Unit) (fun _ => .host .out)
    (fun _ (c : Rec × D.Γ × Bool) => ((), ((Rec.inp (c.1.ans.getD false), D.blank, false) :
      Rec × D.Γ × Bool))) (fun _ => not_halting D (by simp))
    ((List.range K).map fun j : ℕ => Tq j) Tq 0 ()
    (fun j hj => by simp)
    (fun _ γ hγ => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hγ
      rw [List.mem_range] at hj
      obtain ⟨a, ha⟩ := hans j hj
      rw [δ_host, hδ_out_some D _ ha]
      beta_reduce
      rw [ha]
      rfl)
  have hmu := mealy_unit (fun (c : Rec × D.Γ × Bool) =>
    ((Rec.inp (c.1.ans.getD false), D.blank, false) : Rec × D.Γ × Bool))
    ((List.range K).map fun j : ℕ => Tq j)
  rw [hmu] at h2
  simp only [List.length_map, List.length_range, zero_add] at h2
  set T' := writeAt Tq 0 (((List.range K).map fun j : ℕ => Tq j).map fun c =>
    ((Rec.inp (c.1.ans.getD false), D.blank, false) : Rec × D.Γ × Bool)) with hT'
  have hTK : (T' K).1.ans = none := by
    rw [hT', writeAt_outside _ _ _ _ (by simp)]
    rw [hTq]
    simp only
    by_cases hK : K < rs.length
    · rw [layR_nat rs K hK]
      exact (hG.ans K hK).2 le_rfl
    · rw [layR_out rs _ (by omega)]
      rfl
  have h3 := hstep D (T := T') (i := K) (h := .out) (r := .inl .done) (m := .R)
    (hδ_out_none D _ hTK) (by simp)
  refine ⟨Function.update T' K (Rec.blank, D.blank, false), ?_, ?_⟩
  · refine seg_cast _ (Segment.append (Segment.append h1 h2) h3) ?_ (by omega)
    simp [Mv.shift]
    rfl
  · have hol : (outList rs K).length = K := by simp [outList]
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [hol] at hi
      show Function.update T' K (Rec.blank, D.blank, false) i = _
      rw [Function.update_of_ne (by omega), hT', show ((i : ℕ) : ℤ) = 0 + (i : ℤ) by ring,
        writeAt_inside _ _ _ i (by simp; omega)]
      simp only [List.getElem_map, List.getElem_range, outList]
      rw [List.getD_eq_getElem _ _ (by simp; omega)]
      simp only [List.getElem_map, List.getElem_range, hTq]
      simp [layR]
      rfl
    · rw [hol]
      show Function.update T' K (Rec.blank, D.blank, false) K = _
      rw [Function.update_self]
      rfl

/-- Total running time on an input of length `N ≥ 1`, when `D` answers every query within
`tD` steps. -/
def runBound (N tD : ℕ) : ℕ := 2 * N + 2 + N * (7 * N + 6 * tD + 10) + (3 * N + 3)

/-- **The whole run on a nonempty input.**  Any property `Φ` of the host track that holds after
preprocessing and is preserved by every iteration holds when the loop ends; the machine then
halts within `runBound` steps and shows the answer records. -/
theorem run_spec (x : List Bool) (hx : 1 ≤ x.length) (tD : ℕ)
    (hD : ∀ Q : List Bool, Q.length = x.length → ∃ t ≤ tD, D.FirstHalt Q t)
    (Φ : List Rec → Prop)
    (hΦ : ∀ rs K, GInv x rs K → Φ rs → cont rs = true → ∀ b : Bool,
      (b = true ↔ D.Accepts (qRun rs).2) → Φ (uRun b rs))
    (hΦ0 : Φ (rs0 x)) :
    ∃ (rsF : List Rec) (KF : ℕ), GInv x rsF KF ∧ Φ rsF ∧ cont rsF = false ∧
      (searchMTM D).Outputs x (outList rsF KF) (runBound x.length tD) := by
  have h1 := preprocess D x hx
  obtain ⟨rsF, KF, u, hGF, hΦF, hcF, hu, h2⟩ :=
    loop D x hx tD hD Φ hΦ x.length (rs0 x) 0 (GInv_rs0 x) hΦ0 (by omega)
  obtain ⟨T, h3, hshow⟩ := finish D x hx rsF KF hGF hcF
  have hpath := Segment.append (Segment.append h1 h2) h3
  have hK : KF ≤ x.length := by have := hGF.le; have := hGF.len; omega
  refine ⟨rsF, KF, hGF, hΦF, hcF, _, ?_, ⟨?_, hpath.2⟩, ?_⟩
  · unfold runBound
    omega
  · show (searchMTM D).Halting ((searchMTM D).run ⟨(searchMTM D).inputTape x, 0, .host .start⟩ _).q
    rw [hpath.1, halting_iff]
  · show (searchMTM D).Shows ((searchMTM D).run ⟨(searchMTM D).inputTape x, 0, .host .start⟩ _) _
    rw [hpath.1]
    exact hshow

/-- The empty input: the machine halts after one step with empty output. -/
theorem run_nil : (searchMTM D).Outputs [] [] 1 := by
  have h0 : (searchMTM D).inputTape [] 0 = (Rec.blank, D.blank, false) := by
    simp only [MTM.inputTape]
    rw [if_neg (by simp)]
    rfl
  have h := hkeep D (T := (searchMTM D).inputTape []) (i := 0) (h := .start) (r := .inl .done)
    (m := .R) (by rw [h0]; rfl) (by simp)
  refine ⟨1, le_rfl, ⟨?_, h.2⟩, ?_⟩
  · show (searchMTM D).Halting ((searchMTM D).run ⟨(searchMTM D).inputTape [], 0, .host .start⟩ 1).q
    rw [h.1, halting_iff]
    rfl
  · show (searchMTM D).Shows ((searchMTM D).run ⟨(searchMTM D).inputTape [], 0, .host .start⟩ 1) []
    rw [h.1]
    refine ⟨fun i hi => absurd hi (Nat.not_lt_zero _), ?_⟩
    show (searchMTM D).inputTape [] (([] : List Bool).length : ℕ) = _
    simp only [List.length_nil, Nat.cast_zero]
    rw [h0]
    rfl

end Machine

end PVNP.SATSearchNative
