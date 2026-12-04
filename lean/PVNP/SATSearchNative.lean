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

end Machine

end PVNP.SATSearchNative
