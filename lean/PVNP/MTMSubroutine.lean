import PVNP.MTMCompose

/-!
# Native subroutine calls, sweeps and loops on the manuscript machine `MTM`

`PVNP.PartIITuring.MTM` is the single-tape machine of Part II, Definition `def:tm`: finite
control, finite tape alphabet, total transition function, head moves `L`/`R` only, halting states
`q_acc` and `q_rej`.  This file provides machine-level infrastructure for programs that call a
decision subroutine repeatedly.

**Sweeps.**
* `sweepR`, `sweepL`: one pass of a finite-state transducer over consecutive cells, left to right
  or right to left.  The tape afterwards is given exactly (`mealy`, `writeAt`, `writeAtRev`) and
  the pass costs one transition per cell.
* `walkL`: the head moves left across cells it does not change.

**Subroutine calls** (`Call`).  `Call.machine A` is an actual `MTM` built from a host description
`A` and a subroutine `D` (any `MTM`).  Every cell has three tracks: a host symbol, a scratch symbol
in `D`'s own alphabet, and a dirty flag.
* A host transition may enter `D`'s start state together with a return label.
* Each step of `D` is one step of the composite machine.  It acts on the scratch track, sets the
  dirty flag of the cell it writes, and leaves the host track unchanged.
* When `D` reaches `q_acc` or `q_rej`, the machine walks to the left end of the dirty interval,
  wipes the interval, and enters the host state chosen by the label and the answer bit.

**Call theorem** (`Call.call`).  Suppose the scratch track holds exactly `D`'s initial tape on a
query `Q`, the dirty flags mark exactly the cells of `Q`, and `D` first halts on `Q` at time `t`.
Then the composite machine
* reaches the return state for the correct answer (`b = true ↔ D.Accepts Q`),
* leaves the host track unchanged, the scratch track blank and every flag clear,
* takes at most `5t + 2|Q| + 4` steps and never passes through a halting state,
* stops with the head at a cell `r` with `0 ≤ r ≤ |Q| + t`.

Nothing is charged outside the transition table: copying the query, translating it into `D`'s
alphabet, reading the answer and cleaning up are all transitions of the composite machine.
-/

namespace PVNP.PartIITuring.MTM

open Composition

/-! ## Finite-state passes over lists -/

section Mealy

variable {S α β : Type*}

/-- A finite-state transducer run over a list: final state and output list. -/
def mealy (f : S → α → S × β) : S → List α → S × List β
  | s, [] => (s, [])
  | s, a :: l => ((mealy f (f s a).1 l).1, (f s a).2 :: (mealy f (f s a).1 l).2)

@[simp] theorem mealy_nil (f : S → α → S × β) (s : S) : mealy f s [] = (s, []) := rfl

@[simp] theorem mealy_cons (f : S → α → S × β) (s : S) (a : α) (l : List α) :
    mealy f s (a :: l) = ((mealy f (f s a).1 l).1, (f s a).2 :: (mealy f (f s a).1 l).2) := rfl

theorem mealy_length (f : S → α → S × β) :
    ∀ (s : S) (l : List α), (mealy f s l).2.length = l.length
  | _, [] => rfl
  | s, a :: l => by simp [mealy_length f _ l]

theorem mealy_append (f : S → α → S × β) : ∀ (s : S) (l₁ l₂ : List α),
    mealy f s (l₁ ++ l₂) =
      ((mealy f (mealy f s l₁).1 l₂).1, (mealy f s l₁).2 ++ (mealy f (mealy f s l₁).1 l₂).2)
  | _, [], _ => rfl
  | s, a :: l₁, l₂ => by simp [mealy_append f _ l₁ l₂]

/-- **Closed-form runs.**  If the transducer maps state `St i` and input `g i` to
`(St (i+1), O i)` for every `i < N`, then on the first `N` inputs it ends in `St N` and outputs
`O 0, …, O (N-1)`. -/
theorem mealy_range (f : S → α → S × β) (g : ℕ → α) (St : ℕ → S) (O : ℕ → β) :
    ∀ N : ℕ, (∀ i < N, f (St i) (g i) = (St (i + 1), O i)) →
      mealy f (St 0) ((List.range N).map g) = (St N, (List.range N).map O)
  | 0, _ => rfl
  | N + 1, h => by
    rw [List.range_succ, List.map_append, List.map_append, mealy_append,
      mealy_range f g St O N (fun i hi => h i (by omega))]
    simp [h N (by omega)]

/-- A transducer with a single state is a map. -/
theorem mealy_unit (f : α → β) : ∀ l : List α, mealy (fun (_ : Unit) a => ((), f a)) () l = ((), l.map f)
  | [] => rfl
  | a :: l => by simp [mealy_unit f l]

/-- **Invariant form of a pass.**  If a state invariant `I` and a cell relation `R` are preserved
cell by cell, the final state satisfies `I` and every output cell satisfies `R`. -/
theorem mealy_spec (f : S → α → S × β) :
    ∀ (l : List α) (I : ℕ → S → Prop) (R : ℕ → α → β → Prop) (s : S), I 0 s →
      (∀ i (hi : i < l.length) s, I i s → I (i + 1) (f s l[i]).1 ∧ R i l[i] (f s l[i]).2) →
      I l.length (mealy f s l).1 ∧
        ∀ i (hi : i < l.length), R i l[i] ((mealy f s l).2[i]'(by rw [mealy_length]; exact hi))
  | [], _, _, _, h0, _ => ⟨h0, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | a :: l, I, R, s, h0, hstep => by
    have h1 := hstep 0 (by simp) s h0
    simp only [List.getElem_cons_zero] at h1
    have ih := mealy_spec f l (fun i => I (i + 1)) (fun i => R (i + 1)) (f s a).1 h1.1
      (fun i hi s' hs' => by
        have := hstep (i + 1) (by simp; omega) s' hs'
        simpa using this)
    refine ⟨by simpa using ih.1, ?_⟩
    intro i hi
    rcases i with _ | i
    · simpa using h1.2
    · simpa using ih.2 i (by simpa using hi)

/-- A pass of a transducer that reads one component of each cell and writes a cell built from the
old cell and its output. -/
theorem mealy_lift {γ δ α' : Type*} (F : S → α' → S × γ) (g : S → α → S × δ) (π : α' → α)
    (ρ : α' → δ → γ) (h : ∀ s a, F s a = ((g s (π a)).1, ρ a (g s (π a)).2)) :
    ∀ (s : S) (l : List α'), mealy F s l =
      ((mealy g s (l.map π)).1, List.zipWith ρ l (mealy g s (l.map π)).2)
  | _, [] => rfl
  | s, a :: l => by simp [h, mealy_lift F g π ρ h _ l]

end Mealy

/-! ## Writing a list on consecutive cells -/

section Write

variable {α : Type*}

/-- `l` written on cells `a, a+1, …, a+|l|-1`; every other cell keeps `T`. -/
def writeAt (T : ℤ → α) (a : ℤ) (l : List α) (i : ℤ) : α :=
  if a ≤ i ∧ i < a + l.length then l.getD (i - a).toNat (T i) else T i

/-- `l` written on cells `a, a-1, …, a-|l|+1`; every other cell keeps `T`. -/
def writeAtRev (T : ℤ → α) (a : ℤ) (l : List α) (i : ℤ) : α :=
  if a - l.length < i ∧ i ≤ a then l.getD (a - i).toNat (T i) else T i

@[simp] theorem writeAt_nil (T : ℤ → α) (a : ℤ) : writeAt T a [] = T := by
  funext i
  simp only [writeAt, List.length_nil, Nat.cast_zero, add_zero]
  rw [if_neg (by omega)]

@[simp] theorem writeAtRev_nil (T : ℤ → α) (a : ℤ) : writeAtRev T a [] = T := by
  funext i
  simp only [writeAtRev, List.length_nil, Nat.cast_zero, sub_zero]
  rw [if_neg (by omega)]

theorem writeAt_cons (T : ℤ → α) (a : ℤ) (γ : α) (l : List α) :
    writeAt (Function.update T a γ) (a + 1) l = writeAt T a (γ :: l) := by
  funext i
  simp only [writeAt, List.length_cons, Nat.cast_add, Nat.cast_one]
  by_cases hi : i = a
  · subst hi
    rw [if_neg (by omega), if_pos (by omega)]
    simp
  · rw [Function.update_of_ne hi]
    by_cases hr : a + 1 ≤ i ∧ i < a + 1 + l.length
    · rw [if_pos hr, if_pos (by omega)]
      have he : (i - a).toNat = (i - (a + 1)).toNat + 1 := by omega
      rw [he, List.getD_cons_succ]
    · rw [if_neg hr, if_neg (by omega)]

theorem writeAtRev_cons (T : ℤ → α) (a : ℤ) (γ : α) (l : List α) :
    writeAtRev (Function.update T a γ) (a - 1) l = writeAtRev T a (γ :: l) := by
  funext i
  simp only [writeAtRev, List.length_cons, Nat.cast_add, Nat.cast_one]
  by_cases hi : i = a
  · subst hi
    rw [if_neg (by omega), if_pos (by omega)]
    simp
  · rw [Function.update_of_ne hi]
    by_cases hr : a - 1 - l.length < i ∧ i ≤ a - 1
    · rw [if_pos hr, if_pos (by omega)]
      have he : (a - i).toNat = (a - 1 - i).toNat + 1 := by omega
      rw [he, List.getD_cons_succ]
    · rw [if_neg hr, if_neg (by omega)]

/-- Writing back the cells that are already there changes nothing. -/
theorem writeAt_self (T : ℤ → α) (a : ℤ) (k : ℕ) :
    writeAt T a ((List.range k).map fun j : ℕ => T (a + j)) = T := by
  funext i
  simp only [writeAt, List.length_map, List.length_range]
  split_ifs with h
  · have hj : (i - a).toNat < k := by omega
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp only [List.getElem_map, List.getElem_range]
    congr 1
    omega
  · rfl

theorem writeAt_inside (T : ℤ → α) (a : ℤ) (l : List α) (j : ℕ) (hj : j < l.length) :
    writeAt T a l (a + j) = l[j] := by
  simp only [writeAt]
  rw [if_pos (by omega)]
  have he : (a + j - a).toNat = j := by omega
  rw [he, List.getD_eq_getElem _ _ hj]

theorem writeAt_outside (T : ℤ → α) (a : ℤ) (l : List α) (i : ℤ)
    (hi : i < a ∨ a + l.length ≤ i) : writeAt T a l i = T i := by
  simp only [writeAt]
  rw [if_neg (by omega)]

theorem writeAtRev_inside (T : ℤ → α) (a : ℤ) (l : List α) (j : ℕ) (hj : j < l.length) :
    writeAtRev T a l (a - j) = l[j] := by
  simp only [writeAtRev]
  rw [if_pos (by omega)]
  have he : (a - (a - j)).toNat = j := by omega
  rw [he, List.getD_eq_getElem _ _ hj]

theorem writeAtRev_outside (T : ℤ → α) (a : ℤ) (l : List α) (i : ℤ)
    (hi : i ≤ a - l.length ∨ a < i) : writeAtRev T a l i = T i := by
  simp only [writeAtRev]
  rw [if_neg (by omega)]

end Write

/-! ## Single steps, sweeps and walks -/

section Runs

variable (C : MTM)

theorem step_eq {T : ℤ → C.Γ} {h : ℤ} {q q' : C.Q} {γ : C.Γ} {m : Mv}
    (hδ : C.δ q (T h) = (q', γ, m)) :
    C.step ⟨T, h, q⟩ = ⟨Function.update T h γ, h + m.shift, q'⟩ := by
  simp only [MTM.step, hδ]

theorem step_keep {T : ℤ → C.Γ} {h : ℤ} {q q' : C.Q} {m : Mv}
    (hδ : C.δ q (T h) = (q', T h, m)) :
    C.step ⟨T, h, q⟩ = ⟨T, h + m.shift, q'⟩ := by
  rw [step_eq C hδ, Function.update_eq_self]

/-- One non-halting transition is a segment of length one. -/
theorem seg_step {T : ℤ → C.Γ} {h : ℤ} {q q' : C.Q} {γ : C.Γ} {m : Mv}
    (hδ : C.δ q (T h) = (q', γ, m)) (hq : ¬ C.Halting q) :
    Segment C ⟨T, h, q⟩ ⟨Function.update T h γ, h + m.shift, q'⟩ 1 :=
  Segment.one (step_eq C hδ) hq

/-- One non-halting transition that rewrites the symbol it reads. -/
theorem seg_keep {T : ℤ → C.Γ} {h : ℤ} {q q' : C.Q} {m : Mv}
    (hδ : C.δ q (T h) = (q', T h, m)) (hq : ¬ C.Halting q) :
    Segment C ⟨T, h, q⟩ ⟨T, h + m.shift, q'⟩ 1 :=
  Segment.one (step_keep C hδ) hq

theorem seg_cast {a b b' : C.Cfg} {t t' : ℕ} (h : Segment C a b t) (hb : b = b') (ht : t = t') :
    Segment C a b' t' := by
  subst hb; subst ht; exact h

/-- **Rightward transducer pass.**  Over the cells `a, …, a+|l|-1` holding `l`, a family of
non-halting states `σ s` that replace each symbol `γ` by `(f s γ).2`, switch to `σ (f s γ).1` and
move right, runs in exactly `|l|` steps and writes the transducer output. -/
theorem sweepR {S : Type*} (σ : S → C.Q) (f : S → C.Γ → S × C.Γ)
    (hσ : ∀ s, ¬ C.Halting (σ s)) :
    ∀ (l : List C.Γ) (T : ℤ → C.Γ) (a : ℤ) (s : S),
      (∀ j : ℕ, ∀ hj : j < l.length, T (a + j) = l[j]) →
      (∀ s' γ, γ ∈ l → C.δ (σ s') γ = (σ (f s' γ).1, (f s' γ).2, Mv.R)) →
      Segment C ⟨T, a, σ s⟩
        ⟨writeAt T a (mealy f s l).2, a + l.length, σ (mealy f s l).1⟩ l.length
  | [], T, a, s, _, _ => by
    refine seg_cast C (Segment.zero C ⟨T, a, σ s⟩) ?_ rfl
    simp
  | γ :: l, T, a, s, hT, hδ => by
    have h0 : T a = γ := by simpa using hT 0 (by simp)
    have h1 := seg_step C (q' := σ (f s γ).1) (γ := (f s γ).2) (m := Mv.R) (T := T) (h := a)
      (by rw [h0]; exact hδ s γ (by simp)) (hσ s)
    have h2 := sweepR σ f hσ l (Function.update T a (f s γ).2) (a + Mv.R.shift) (f s γ).1
      (fun j hj => by
        rw [Function.update_of_ne (by simp [Mv.shift]; omega)]
        have := hT (j + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at this
        rw [← this]
        congr 1
        simp [Mv.shift]
        ring)
      (fun s' γ' hγ' => hδ s' γ' (List.mem_cons_of_mem _ hγ'))
    refine seg_cast C (Segment.append h1 h2) ?_ (by simp; omega)
    simp only [Mv.shift, mealy_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [writeAt_cons]
    congr 1
    ring

/-- **Leftward transducer pass**: as `sweepR`, over the cells `a, a-1, …, a-|l|+1`. -/
theorem sweepL {S : Type*} (σ : S → C.Q) (f : S → C.Γ → S × C.Γ)
    (hσ : ∀ s, ¬ C.Halting (σ s)) :
    ∀ (l : List C.Γ) (T : ℤ → C.Γ) (a : ℤ) (s : S),
      (∀ j : ℕ, ∀ hj : j < l.length, T (a - j) = l[j]) →
      (∀ s' γ, γ ∈ l → C.δ (σ s') γ = (σ (f s' γ).1, (f s' γ).2, Mv.L)) →
      Segment C ⟨T, a, σ s⟩
        ⟨writeAtRev T a (mealy f s l).2, a - l.length, σ (mealy f s l).1⟩ l.length
  | [], T, a, s, _, _ => by
    refine seg_cast C (Segment.zero C ⟨T, a, σ s⟩) ?_ rfl
    simp
  | γ :: l, T, a, s, hT, hδ => by
    have h0 : T a = γ := by simpa using hT 0 (by simp)
    have h1 := seg_step C (q' := σ (f s γ).1) (γ := (f s γ).2) (m := Mv.L) (T := T) (h := a)
      (by rw [h0]; exact hδ s γ (by simp)) (hσ s)
    have h2 := sweepL σ f hσ l (Function.update T a (f s γ).2) (a + Mv.L.shift) (f s γ).1
      (fun j hj => by
        rw [Function.update_of_ne (by simp [Mv.shift]; omega)]
        have := hT (j + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at this
        rw [← this]
        congr 1
        simp [Mv.shift]
        ring)
      (fun s' γ' hγ' => hδ s' γ' (List.mem_cons_of_mem _ hγ'))
    refine seg_cast C (Segment.append h1 h2) ?_ (by simp; omega)
    simp only [Mv.shift, mealy_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have he : a + -1 = a - 1 := by ring
    rw [he, writeAtRev_cons]
    congr 1
    ring

/-- **Walk left** over `k` cells that the state `q` rewrites unchanged. -/
theorem walkL (q : C.Q) (hq : ¬ C.Halting q) (T : ℤ → C.Γ) :
    ∀ (k : ℕ) (a : ℤ), (∀ j : ℕ, j < k → C.δ q (T (a - j)) = (q, T (a - j), Mv.L)) →
      Segment C ⟨T, a, q⟩ ⟨T, a - k, q⟩ k
  | 0, a, _ => seg_cast C (Segment.zero C _) (by simp) rfl
  | k + 1, a, h => by
    have h1 := seg_keep C (T := T) (h := a) (by simpa using h 0 (by omega)) hq
    have h2 := walkL q hq T k (a + Mv.L.shift) (fun j hj => by
      have := h (j + 1) (by omega)
      simp only [Mv.shift]
      have he : a + -1 - j = a - ((j + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [he]; exact this)
    refine seg_cast C (Segment.append h1 h2) ?_ (by omega)
    simp only [Mv.shift]
    congr 1
    push_cast
    ring

/-- **Walk right** over `k` cells that the state `q` rewrites unchanged. -/
theorem walkR (q : C.Q) (hq : ¬ C.Halting q) (T : ℤ → C.Γ) :
    ∀ (k : ℕ) (a : ℤ), (∀ j : ℕ, j < k → C.δ q (T (a + j)) = (q, T (a + j), Mv.R)) →
      Segment C ⟨T, a, q⟩ ⟨T, a + k, q⟩ k
  | 0, a, _ => seg_cast C (Segment.zero C _) (by simp) rfl
  | k + 1, a, h => by
    have h1 := seg_keep C (T := T) (h := a) (by simpa using h 0 (by omega)) hq
    have h2 := walkR q hq T k (a + Mv.R.shift) (fun j hj => by
      have := h (j + 1) (by omega)
      simp only [Mv.shift]
      have he : a + 1 + j = a + ((j + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [he]; exact this)
    refine seg_cast C (Segment.append h1 h2) ?_ (by omega)
    simp only [Mv.shift]
    congr 1
    push_cast
    ring

end Runs

/-! ## Subroutine calls -/

namespace Call

/-- Control states: the host's states and the three phases of a call, each carrying the return
label. -/
inductive Q (H L DQ : Type) where
  | host (h : H)
  | sim (q : DQ) (l : L)
  | scan (b : Bool) (l : L)
  | wipe (b : Bool) (l : L)
  deriving DecidableEq, Fintype

/-- A host program for the subroutine `D`.  `δ h c` is one host transition; a next state
`.inr l` enters `D` in its start state with return label `l`.  After `D` answers `b`, control
returns to the host state `ret l b`. -/
structure Host (D : MTM) where
  P : Type
  H : Type
  L : Type
  [finP : Fintype P]
  [decP : DecidableEq P]
  [finH : Fintype H]
  [decH : DecidableEq H]
  [finL : Fintype L]
  [decL : DecidableEq L]
  blank : P
  inp : Bool → P
  inp_inj : Function.Injective inp
  inp_ne_blank : ∀ b, inp b ≠ blank
  start : H
  stop : H
  δ : H → P × D.Γ × Bool → (H ⊕ L) × (P × D.Γ × Bool) × Mv
  ret : L → Bool → H

attribute [instance] Host.finP Host.decP Host.finH Host.decH Host.finL Host.decL

variable {D : MTM} (A : Host D)

/-- The composite transition function. -/
def delta : Q A.H A.L D.Q → A.P × D.Γ × Bool → Q A.H A.L D.Q × (A.P × D.Γ × Bool) × Mv
  | .host h, c => (Sum.elim Q.host (Q.sim D.q0) (A.δ h c).1, (A.δ h c).2.1, (A.δ h c).2.2)
  | .sim q l, c =>
    if q = D.qacc ∨ q = D.qrej then (.scan (decide (q = D.qacc)) l, (c.1, c.2.1, true), .L)
    else (.sim (D.δ q c.2.1).1 l, (c.1, (D.δ q c.2.1).2.1, true), (D.δ q c.2.1).2.2)
  | .scan b l, c => if c.2.2 then (.scan b l, c, .L) else (.wipe b l, c, .R)
  | .wipe b l, c =>
    if c.2.2 then (.wipe b l, (c.1, D.blank, false), .R) else (.host (A.ret l b), c, .L)

/-- **The composite machine**: an actual `MTM` with finite control and finite tape alphabet. -/
def machine : MTM where
  Q := Q A.H A.L D.Q
  Γ := A.P × D.Γ × Bool
  blank := (A.blank, D.blank, false)
  inp b := (A.inp b, D.blank, false)
  inp_inj := fun _ _ h => A.inp_inj (congrArg Prod.fst h)
  inp_ne_blank := fun b h => A.inp_ne_blank b (congrArg Prod.fst h)
  δ := delta A
  q0 := .host A.start
  qacc := .host A.stop
  qrej := .host A.stop

theorem halting_iff (q : (machine A).Q) : (machine A).Halting q ↔ q = .host A.stop := by
  change (q = Q.host A.stop ∨ q = Q.host A.stop) ↔ _
  simp

theorem not_halting_host {h : A.H} (hh : h ≠ A.stop) : ¬ (machine A).Halting (.host h) := by
  rw [halting_iff]
  intro he
  exact hh (Q.host.inj he)

theorem not_halting_sim (q : D.Q) (l : A.L) : ¬ (machine A).Halting (.sim q l) := by
  rw [halting_iff]; exact fun h => Q.noConfusion h

theorem not_halting_scan (b : Bool) (l : A.L) : ¬ (machine A).Halting (.scan b l) := by
  rw [halting_iff]; exact fun h => Q.noConfusion h

theorem not_halting_wipe (b : Bool) (l : A.L) : ¬ (machine A).Halting (.wipe b l) := by
  rw [halting_iff]; exact fun h => Q.noConfusion h

/-- A host transition of the composite machine. -/
theorem delta_host (h : A.H) (c : A.P × D.Γ × Bool) :
    (machine A).δ (.host h) c =
      (Sum.elim Q.host (Q.sim D.q0) (A.δ h c).1, (A.δ h c).2.1, (A.δ h c).2.2) := rfl

theorem delta_sim (q : D.Q) (l : A.L) (c : A.P × D.Γ × Bool) :
    (machine A).δ (.sim q l) c =
      if q = D.qacc ∨ q = D.qrej then (.scan (decide (q = D.qacc)) l, (c.1, c.2.1, true), .L)
      else (.sim (D.δ q c.2.1).1 l, (c.1, (D.δ q c.2.1).2.1, true), (D.δ q c.2.1).2.2) := rfl

theorem delta_scan (b : Bool) (l : A.L) (c : A.P × D.Γ × Bool) :
    (machine A).δ (.scan b l) c = if c.2.2 then (.scan b l, c, .L) else (.wipe b l, c, .R) := rfl

theorem delta_wipe (b : Bool) (l : A.L) (c : A.P × D.Γ × Bool) :
    (machine A).δ (.wipe b l) c =
      if c.2.2 then (.wipe b l, (c.1, D.blank, false), .R) else (.host (A.ret l b), c, .L) := rfl

/-! ### The simulated run of the subroutine -/

section CallRun

variable (D) (Q : List Bool)

/-- Dirty flags after `s` simulated steps: the query cells and every cell written so far. -/
def vis : ℕ → ℤ → Bool
  | 0 => fun i => decide (0 ≤ i ∧ i < Q.length)
  | s + 1 => Function.update (vis s) (D.run (D.init Q) s).head true

/-- Left end of the dirty interval (together with the current head cell). -/
def lo : ℕ → ℤ
  | 0 => 0
  | s + 1 => min (lo s) (D.run (D.init Q) (s + 1)).head

/-- Right end of the dirty interval (together with the current head cell). -/
def hi : ℕ → ℤ
  | 0 => (max Q.length 1 : ℕ) - 1
  | s + 1 => max (hi s) (D.run (D.init Q) (s + 1)).head

theorem head_succ (s : ℕ) :
    (D.run (D.init Q) (s + 1)).head = (D.run (D.init Q) s).head + 1 ∨
      (D.run (D.init Q) (s + 1)).head = (D.run (D.init Q) s).head - 1 := by
  rw [D.run_succ]
  simp only [MTM.step]
  cases (D.δ (D.run (D.init Q) s).q ((D.run (D.init Q) s).tape (D.run (D.init Q) s).head)).2.2 <;>
    simp [Mv.shift, sub_eq_add_neg]

theorem tape_succ (s : ℕ) :
    (D.run (D.init Q) (s + 1)).tape = Function.update (D.run (D.init Q) s).tape
      (D.run (D.init Q) s).head
      (D.δ (D.run (D.init Q) s).q ((D.run (D.init Q) s).tape (D.run (D.init Q) s).head)).2.1 := by
  rw [D.run_succ]; rfl

/-- The dirty-interval invariant. -/
structure Inv (s : ℕ) : Prop where
  lo_le : lo D Q s ≤ (D.run (D.init Q) s).head
  le_hi : (D.run (D.init Q) s).head ≤ hi D Q s
  lo_nonpos : lo D Q s ≤ 0
  hi_nonneg : 0 ≤ hi D Q s
  vis_iff : ∀ i, (vis D Q s i = true ∨ i = (D.run (D.init Q) s).head) ↔ lo D Q s ≤ i ∧ i ≤ hi D Q s
  blank_out : ∀ i, (i < lo D Q s ∨ hi D Q s < i) → (D.run (D.init Q) s).tape i = D.blank
  lo_ge : -(s : ℤ) ≤ lo D Q s
  hi_le : hi D Q s ≤ (max Q.length 1 : ℕ) - 1 + s

theorem inv : ∀ s, Inv D Q s
  | 0 => by
    have hh : (D.run (D.init Q) 0).head = 0 := rfl
    have hm : (Q.length : ℤ) ≤ (max Q.length 1 : ℕ) := by exact_mod_cast le_max_left _ _
    have hm1 : (1 : ℤ) ≤ (max Q.length 1 : ℕ) := by exact_mod_cast le_max_right _ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [lo, hi, vis, hh, Nat.cast_zero]
    · exact le_rfl
    · omega
    · exact le_rfl
    · omega
    · intro i
      simp only [decide_eq_true_eq]
      constructor
      · rintro (h | h) <;> omega
      · intro h
        by_cases hi : i = 0
        · exact Or.inr hi
        · left; omega
    · intro i hi
      exact D.inputTape_blank (by omega)
    · simp
    · simp
  | s + 1 => by
    have ih := inv s
    have hs := head_succ D Q s
    set h := (D.run (D.init Q) s).head with hh
    set h' := (D.run (D.init Q) (s + 1)).head with hh'
    have hlo : lo D Q (s + 1) = min (lo D Q s) h' := rfl
    have hhi : hi D Q (s + 1) = max (hi D Q s) h' := rfl
    have hvis : vis D Q (s + 1) = Function.update (vis D Q s) h true := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hlo]; exact min_le_right _ _
    · rw [hhi]; exact le_max_right _ _
    · rw [hlo]; exact le_trans (min_le_left _ _) ih.lo_nonpos
    · rw [hhi]; exact le_trans ih.hi_nonneg (le_max_left _ _)
    · intro i
      rw [hvis, hlo, hhi]
      by_cases hih : i = h
      · subst hih
        simp only [Function.update_self, true_or, true_iff]
        have := ih.lo_le; have := ih.le_hi
        constructor <;> omega
      · rw [Function.update_of_ne hih]
        have hv := ih.vis_iff i
        constructor
        · rintro (hv' | he)
          · have := hv.1 (Or.inl hv')
            constructor <;> omega
          · constructor <;> omega
        · intro hr
          by_cases he : i = h'
          · exact Or.inr he
          · left
            have hr' : lo D Q s ≤ i ∧ i ≤ hi D Q s := by
              have := ih.lo_le; have := ih.le_hi
              constructor <;> omega
            rcases hv.2 hr' with hv' | hv'
            · exact hv'
            · exact absurd hv' hih
    · intro i hi
      rw [hlo, hhi] at hi
      rw [tape_succ, ← hh, Function.update_of_ne (by have := ih.lo_le; have := ih.le_hi; omega)]
      exact ih.blank_out i (by omega)
    · rw [hlo]
      have := ih.lo_ge; have := ih.lo_le
      push_cast
      exact le_min (by omega) (by omega)
    · rw [hhi]
      have := ih.hi_le; have := ih.le_hi
      push_cast
      exact max_le (by omega) (by omega)

variable {D}

/-- The composite tape after `s` simulated steps. -/
def simTape (Pt : ℤ → A.P) (s : ℕ) : ℤ → A.P × D.Γ × Bool :=
  fun i => (Pt i, (D.run (D.init Q) s).tape i, vis D Q s i)

theorem simTape_zero (Pt : ℤ → A.P) :
    simTape A Q Pt 0 = fun i => (Pt i, D.inputTape Q i, decide (0 ≤ i ∧ i < Q.length)) := rfl

theorem simTape_succ (Pt : ℤ → A.P) (s : ℕ) :
    simTape A Q Pt (s + 1) =
      Function.update (simTape A Q Pt s) (D.run (D.init Q) s).head
        (Pt (D.run (D.init Q) s).head,
          (D.δ (D.run (D.init Q) s).q
            ((D.run (D.init Q) s).tape (D.run (D.init Q) s).head)).2.1, true) := by
  funext i
  simp only [simTape, tape_succ, vis, Function.update_apply]
  split_ifs with h <;> simp_all

theorem run_succ_head (s : ℕ) :
    (D.run (D.init Q) (s + 1)).head = (D.run (D.init Q) s).head +
      (D.δ (D.run (D.init Q) s).q ((D.run (D.init Q) s).tape (D.run (D.init Q) s).head)).2.2.shift := by
  rw [D.run_succ]; rfl

theorem run_succ_q (s : ℕ) :
    (D.run (D.init Q) (s + 1)).q =
      (D.δ (D.run (D.init Q) s).q ((D.run (D.init Q) s).tape (D.run (D.init Q) s).head)).1 := by
  rw [D.run_succ]; rfl

/-- **Simulation.**  Before `D` halts, `s` steps of the composite machine are exactly `s` steps
of `D` on the scratch track. -/
theorem sim_run (Pt : ℤ → A.P) (l : A.L) (t : ℕ)
    (hnh : ∀ s < t, ¬ D.Halting (D.run (D.init Q) s).q) :
    ∀ s ≤ t, Segment (machine A) ⟨simTape A Q Pt 0, 0, .sim D.q0 l⟩
      ⟨simTape A Q Pt s, (D.run (D.init Q) s).head, .sim (D.run (D.init Q) s).q l⟩ s
  | 0, _ => Segment.zero _ _
  | s + 1, hs => by
    have ih := sim_run Pt l t hnh s (by omega)
    have hq' : ¬ ((D.run (D.init Q) s).q = D.qacc ∨ (D.run (D.init Q) s).q = D.qrej) :=
      hnh s (by omega)
    have hδ := delta_sim A (D.run (D.init Q) s).q l
      (simTape A Q Pt s (D.run (D.init Q) s).head)
    rw [if_neg hq'] at hδ
    have h1 := seg_step (machine A) hδ (not_halting_sim A _ l)
    refine seg_cast _ (Segment.append ih h1) ?_ (by omega)
    rw [simTape_succ, run_succ_head, run_succ_q]
    rfl

/-- **Call theorem.** -/
theorem call (Pt : ℤ → A.P) (l : A.L) {t : ℕ} (ht : D.FirstHalt Q t) :
    ∃ (b : Bool) (r u : ℕ), (b = true ↔ D.Accepts Q) ∧ r ≤ Q.length + t ∧
      u ≤ 5 * t + 2 * Q.length + 4 ∧
      Segment (machine A)
        ⟨fun i => (Pt i, D.inputTape Q i, decide (0 ≤ i ∧ i < Q.length)), 0, .sim D.q0 l⟩
        ⟨fun i => (Pt i, D.blank, false), r, .host (A.ret l b)⟩ u := by
  have hI := inv D Q t
  obtain ⟨c, hc⟩ : ∃ c, c = D.run (D.init Q) t := ⟨_, rfl⟩
  have Ilo : lo D Q t ≤ c.head := hc ▸ hI.lo_le
  have Ihi : c.head ≤ hi D Q t := hc ▸ hI.le_hi
  have Ilo0 : lo D Q t ≤ 0 := hI.lo_nonpos
  have Ihi0 : 0 ≤ hi D Q t := hI.hi_nonneg
  have Ivis : ∀ i, (vis D Q t i = true ∨ i = c.head) ↔ lo D Q t ≤ i ∧ i ≤ hi D Q t :=
    hc ▸ hI.vis_iff
  have Iblank : ∀ i, (i < lo D Q t ∨ hi D Q t < i) → c.tape i = D.blank := hc ▸ hI.blank_out
  have Ilo_ge : -(t : ℤ) ≤ lo D Q t := hI.lo_ge
  have Ihi_le : hi D Q t ≤ (max Q.length 1 : ℕ) - 1 + t := hI.hi_le
  have hsim : ∀ i, simTape A Q Pt t i = (Pt i, c.tape i, vis D Q t i) := fun i => by
    rw [hc]; rfl
  set b := decide (c.q = D.qacc) with hb
  -- simulation phase
  have h1 := sim_run A Q Pt l t (fun s hs => ht.2 s hs) t le_rfl
  rw [simTape_zero, ← hc] at h1
  -- the halting transition marks the head cell
  have hhalt : c.q = D.qacc ∨ c.q = D.qrej := hc ▸ ht.1
  set T1 : ℤ → A.P × D.Γ × Bool :=
    Function.update (simTape A Q Pt t) c.head (Pt c.head, c.tape c.head, true) with hT1
  have h2 : Segment (machine A) ⟨simTape A Q Pt t, c.head, .sim c.q l⟩
      ⟨T1, c.head - 1, .scan b l⟩ 1 := by
    have hδ := delta_sim A c.q l (simTape A Q Pt t c.head)
    rw [if_pos hhalt] at hδ
    refine seg_cast _ (seg_step (machine A) hδ (not_halting_sim A _ l)) ?_ rfl
    rw [hsim c.head]
    rfl
  -- flags after the marking step: exactly the dirty interval
  have hT1v : ∀ i, (T1 i).2.2 = true ↔ lo D Q t ≤ i ∧ i ≤ hi D Q t := by
    intro i
    rw [← Ivis i, hT1]
    by_cases hi : i = c.head
    · subst hi; simp
    · rw [Function.update_of_ne hi, hsim]; simp [hi]
  have hT1p : ∀ i, (T1 i).1 = Pt i := by
    intro i
    rw [hT1]
    by_cases hi : i = c.head
    · subst hi; simp
    · rw [Function.update_of_ne hi, hsim]
  -- scan left to the cell before the interval
  obtain ⟨k1, hk1⟩ : ∃ k1 : ℕ, (k1 : ℤ) = c.head - lo D Q t := ⟨(c.head - lo D Q t).toNat, by omega⟩
  have h3 : Segment (machine A) ⟨T1, c.head - 1, .scan b l⟩ ⟨T1, c.head - 1 - k1, .scan b l⟩ k1 :=
    walkL (machine A) (.scan b l) (not_halting_scan A b l) T1 k1 (c.head - 1) (fun j hj => by
      have hv : (T1 (c.head - 1 - j)).2.2 = true := (hT1v _).2 (by constructor <;> omega)
      rw [delta_scan, if_pos hv])
  have hstart : c.head - 1 - k1 = lo D Q t - 1 := by omega
  rw [hstart] at h3
  have h4 : Segment (machine A) ⟨T1, lo D Q t - 1, .scan b l⟩ ⟨T1, lo D Q t, .wipe b l⟩ 1 := by
    have hv : (T1 (lo D Q t - 1)).2.2 = false := by
      cases hh : (T1 (lo D Q t - 1)).2.2
      · rfl
      · have := (hT1v _).1 hh; omega
    have hδ := delta_scan A b l (T1 (lo D Q t - 1))
    rw [hv, if_neg (by simp)] at hδ
    refine seg_cast _ (seg_keep (machine A) hδ (not_halting_scan A b l)) ?_ rfl
    simp [Mv.shift]
  -- wipe the interval
  obtain ⟨k2, hk2⟩ : ∃ k2 : ℕ, (k2 : ℤ) = hi D Q t - lo D Q t + 1 :=
    ⟨(hi D Q t - lo D Q t + 1).toNat, by omega⟩
  set cells : List (machine A).Γ :=
    (List.range k2).map (fun j : ℕ => T1 (lo D Q t + (j : ℤ))) with hcells
  have hcl : cells.length = k2 := by simp [hcells]
  have h5 := sweepR (machine A) (S := Unit) (fun _ => .wipe b l)
    (fun _ c => ((), (c.1, D.blank, false))) (fun _ => not_halting_wipe A b l) cells T1 (lo D Q t) ()
    (fun j hj => by simp [hcells])
    (fun _ γ hγ => by
      have hv : γ.2.2 = true := by
        simp only [hcells, List.mem_map, List.mem_range] at hγ
        obtain ⟨j, hj, rfl⟩ := hγ
        exact (hT1v _).2 (by constructor <;> omega)
      rw [delta_wipe, if_pos hv])
  have hmu : mealy (fun (_ : Unit) (c : (machine A).Γ) => ((), ((c.1, D.blank, false) : (machine A).Γ)))
      () cells = ((), cells.map fun c : (machine A).Γ => ((c.1, D.blank, false) : (machine A).Γ)) :=
    mealy_unit _ cells
  rw [hmu, hcl] at h5
  set T2 := writeAt T1 (lo D Q t)
    (cells.map fun c : (machine A).Γ => ((c.1, D.blank, false) : (machine A).Γ)) with hT2
  have hT2e : T2 = fun i => (Pt i, D.blank, false) := by
    funext i
    rw [hT2]
    by_cases hr : lo D Q t ≤ i ∧ i < lo D Q t + k2
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, i = lo D Q t + j := ⟨(i - lo D Q t).toNat, by omega⟩
      subst hj
      have hjl : j < k2 := by omega
      rw [writeAt_inside _ _ _ j (by simp [hcl]; omega)]
      simp [hcells, hT1p]
    · rw [writeAt_outside _ _ _ _ (by simp [hcl]; omega)]
      have hout : i < lo D Q t ∨ hi D Q t < i := by omega
      have hne : i ≠ c.head := by omega
      rw [hT1, Function.update_of_ne hne, hsim]
      have hv : vis D Q t i = false := by
        cases hh : vis D Q t i
        · rfl
        · have := (Ivis i).1 (Or.inl hh); omega
      rw [Iblank i hout, hv]
  -- return to the host
  have h6 : Segment (machine A) ⟨T2, lo D Q t + k2, .wipe b l⟩
      ⟨T2, hi D Q t, .host (A.ret l b)⟩ 1 := by
    have hv : (T2 (lo D Q t + k2)).2.2 = false := by rw [hT2e]
    have hδ := delta_wipe A b l (T2 (lo D Q t + k2))
    rw [hv, if_neg (by simp)] at hδ
    refine seg_cast _ (seg_keep (machine A) hδ (not_halting_wipe A b l)) ?_ rfl
    simp only [Mv.shift]
    congr 1
    omega
  have hm : ((max Q.length 1 : ℕ) : ℤ) ≤ Q.length + 1 := by
    have : max Q.length 1 ≤ Q.length + 1 := max_le (by omega) (by omega)
    exact_mod_cast this
  refine ⟨b, (hi D Q t).toNat, t + 1 + k1 + 1 + k2 + 1, ?_, ?_, ?_, ?_⟩
  · rw [hb, decide_eq_true_iff, MTM.accepts_iff_of_firstHalt D ht, hc]
  · omega
  · omega
  · have h12 := Segment.append h1 h2
    have h123 := Segment.append h12 h3
    have h1234 := Segment.append h123 h4
    have h5' : Segment (machine A) ⟨T1, lo D Q t, .wipe b l⟩ ⟨T2, lo D Q t + k2, .wipe b l⟩ k2 :=
      h5
    have h12345 := Segment.append h1234 h5'
    have hall := Segment.append h12345 h6
    refine seg_cast _ hall ?_ rfl
    rw [hT2e]
    congr 1
    omega

end CallRun

end Call

end PVNP.PartIITuring.MTM
