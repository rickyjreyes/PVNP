import PVNP.MTMSubroutine

/-!
# Machines with several tapes, and their simulation on the manuscript machine `MTM`

`PVNP.PartIITuring.MTM` is the single-tape machine of Part II, Definition `def:tm`.  Part I
argues in the proof of its verifier lemma that "a standard multitape Turing implementation is
polynomial-time".  This file supplies the machine model behind that phrase and proves the
correspondence with the single-tape model on the repository's own definitions.

## The model `KTM ι`

A `KTM ι` has one two-way infinite tape and one head for each index in a finite type `ι`, a
finite control and a finite tape alphabet with input symbols `inp 0`, `inp 1` and a blank.  A
transition reads the symbols under all heads, writes one symbol on every tape and moves every head
left, right or not at all (`Dir`).  The input starts on tape `io`, every other tape is blank, and
every head starts on cell `0`.  The output is read from tape `io` in the `MTM.Shows` convention.

## The simulator `Sim.machine K`

An actual `MTM`.  Each cell carries the symbols of all tapes at that cell, a mark for every head
on that cell, and two boundary flags.  The simulated region `[L, R]` grows by one cell on each
side per simulated step, and every head stays strictly inside it.

1. **Set-up** (`init_phase`, `2·max(n,1) + 1` steps): mark every head on cell `0`, put the right
   flag on the first blank cell after the input and come back.
2. **One step of `K`** (`round`, `2(R − L) + 3` steps).  At `L` the control state knows the
   symbols under all heads and applies `δ`.  A right pass writes every tape under its head and
   moves the right-moving marks.  The right flag moves one cell out.  A left pass moves the
   left-moving marks and reads the symbols under the new marks.  The left flag moves one cell out.
3. **Clean-up** (`finish`): when `K` halts, one right pass replaces every cell of the region by the
   symbol of tape `io` alone, and the simulator halts in the state matching `K`'s.

## Results

* `simulate`: if `K` first halts at time `t`, the simulator first halts at a time
  `T ≤ 2t² + (2n + 7)t + 3n + 6`, accepts iff `K` accepts, and shows every output that `K` shows.
* `ofMTM`: every `MTM` is a one-tape `KTM` with the same runs.
* `P_multi_eq_P_TM`: languages decided in polynomial time by machines with finitely many tapes
  are exactly `P_TM`.
* `FP_multi_iff_FP`: functions computed in polynomial time by machines with finitely many tapes
  are exactly `PartIIUniform.FP`.

Every step of the simulation is a transition of one finite-state machine with a finite
alphabet: finding the heads, writing, moving marks and extending the region are all charged.
-/

namespace PVNP.MultiTape

open PVNP.PartIITuring PVNP.PartIITuring.MTM PVNP.Discrete
open Composition

/-! ## Machines with several tapes -/

/-- A deterministic machine with one two-way infinite tape and one head for each index in the
finite type `ι`.  Tape `io` holds the input at the start and the output at the end. -/
structure KTM (ι : Type) [Fintype ι] [DecidableEq ι] where
  Q : Type
  Γ : Type
  [finQ : Fintype Q]
  [finΓ : Fintype Γ]
  [decQ : DecidableEq Q]
  [decΓ : DecidableEq Γ]
  blank : Γ
  /-- The input alphabet `{0,1}` inside `Γ`. -/
  inp : Bool → Γ
  inp_inj : Function.Injective inp
  inp_ne_blank : ∀ b, inp b ≠ blank
  /-- Total transition function: the symbols under all heads determine the next state, the
  symbol written on every tape and the move of every head. -/
  δ : Q → (ι → Γ) → Q × (ι → Γ) × (ι → Dir)
  io : ι
  q0 : Q
  qacc : Q
  qrej : Q

namespace KTM

attribute [instance] KTM.finQ KTM.finΓ KTM.decQ KTM.decΓ

variable {ι : Type} [Fintype ι] [DecidableEq ι] (K : KTM ι)

/-- A configuration: the tapes, the heads and the control state. -/
structure Cfg where
  tape : ι → ℤ → K.Γ
  head : ι → ℤ
  q : K.Q

/-- The symbols under the heads. -/
def read (c : K.Cfg) : ι → K.Γ := fun i => c.tape i (c.head i)

/-- One transition. -/
def step (c : K.Cfg) : K.Cfg :=
  ⟨fun i => Function.update (c.tape i) (c.head i) ((K.δ c.q (K.read c)).2.1 i),
    fun i => c.head i + ((K.δ c.q (K.read c)).2.2 i).shift, (K.δ c.q (K.read c)).1⟩

/-- `t` transitions. -/
def run (c : K.Cfg) (t : ℕ) : K.Cfg := K.step^[t] c

theorem run_zero (c : K.Cfg) : K.run c 0 = c := rfl

theorem run_succ (c : K.Cfg) (t : ℕ) : K.run c (t + 1) = K.step (K.run c t) :=
  Function.iterate_succ_apply' K.step t c

/-- The input `x₁ … x_n` on cells `0, …, n−1`, blank elsewhere. -/
def inputTape (x : List Bool) (j : ℤ) : K.Γ :=
  if 0 ≤ j ∧ j < x.length then K.inp (x.getD j.toNat false) else K.blank

/-- Initial configuration: the input on tape `io`, every other tape blank, every head on cell
`0`, state `q0`. -/
def init (x : List Bool) : K.Cfg :=
  ⟨fun i => if i = K.io then K.inputTape x else fun _ => K.blank, fun _ => 0, K.q0⟩

/-- The halting states. -/
def Halting (q : K.Q) : Prop := q = K.qacc ∨ q = K.qrej

/-- The run on `x` first enters a halting state at time `t`. -/
def FirstHalt (x : List Bool) (t : ℕ) : Prop :=
  K.Halting (K.run (K.init x) t).q ∧ ∀ s < t, ¬ K.Halting (K.run (K.init x) s).q

/-- The first halting state is `qacc`. -/
def Accepts (x : List Bool) : Prop :=
  ∃ t, K.FirstHalt x t ∧ (K.run (K.init x) t).q = K.qacc

/-- The run on `x` halts within `B` steps. -/
def HaltsWithin (x : List Bool) (B : ℕ) : Prop := ∃ t ≤ B, K.FirstHalt x t

/-- Tape `io` shows `y`: cells `0, …, |y|−1` hold its input symbols and cell `|y|` is blank. -/
def Shows (c : K.Cfg) (y : List Bool) : Prop :=
  (∀ i : ℕ, i < y.length → c.tape K.io i = K.inp (y.getD i false)) ∧
    c.tape K.io y.length = K.blank

/-- On input `z`, the machine halts within `B` steps with output `y`. -/
def Outputs (z y : List Bool) (B : ℕ) : Prop :=
  ∃ t ≤ B, K.FirstHalt z t ∧ K.Shows (K.run (K.init z) t) y

/-- The machine computes `f` within the polynomial time bound `p`. -/
def ComputesIn (f : List Bool → List Bool) (p : Polynomial ℕ) : Prop :=
  ∀ x, K.Outputs x (f x) (p.eval x.length)

theorem firstHalt_unique {x : List Bool} {t t' : ℕ} (h : K.FirstHalt x t)
    (h' : K.FirstHalt x t') : t = t' := by
  rcases lt_trichotomy t t' with hl | he | hg
  · exact absurd h.1 (h'.2 t hl)
  · exact he
  · exact absurd h'.1 (h.2 t' hg)

theorem accepts_iff_of_firstHalt {x : List Bool} {t : ℕ} (h : K.FirstHalt x t) :
    K.Accepts x ↔ (K.run (K.init x) t).q = K.qacc := by
  constructor
  · rintro ⟨t', h', hq⟩
    rwa [K.firstHalt_unique h h']
  · intro hq
    exact ⟨t, h, hq⟩

end KTM

/-- Languages decided in polynomial time by a machine with finitely many tapes. -/
def P_multi : Set (Set (List Bool)) :=
  {L | ∃ (k : ℕ) (K : KTM (Fin k)) (p : Polynomial ℕ),
    ∀ x, K.HaltsWithin x (p.eval x.length) ∧ (K.Accepts x ↔ x ∈ L)}

/-- Functions computed in polynomial time by a machine with finitely many tapes. -/
def FP_multi (f : List Bool → List Bool) : Prop :=
  ∃ (k : ℕ) (K : KTM (Fin k)) (p : Polynomial ℕ), K.ComputesIn f p

/-! ## The simulator -/

/-- A cell of the simulating tape: one symbol and one head mark for each tape, and the left and
right boundary flags of the simulated region. -/
@[ext] structure Cell (S Mk : Type) where
  sym : S
  hd : Mk
  lb : Bool
  rb : Bool
  deriving DecidableEq, Fintype

/-- Control states of the simulator.  `V` holds symbol vectors, `D` move vectors, `C` sets of
carried marks and `R` partial read vectors. -/
inductive SQ (Q V D C R : Type) where
  | start
  | toEnd (v : V)
  | toOrg (v : V)
  | setL (q : Q) (v : V)
  | wr (q : Q) (w : V) (d : D) (cr : C)
  | setR (q : Q) (d : D)
  | lm (q : Q) (d : D) (cr : C) (ρ : R)
  | cl (b : Bool)
  | acc
  | rej
  deriving DecidableEq, Fintype

namespace Sim

variable {ι : Type} [Fintype ι] [DecidableEq ι] (K : KTM ι)

/-- Simulator symbols. -/
abbrev CellT := Cell (ι → K.Γ) (ι → Bool)

/-- Simulator states. -/
abbrev StT := SQ K.Q (ι → K.Γ) (ι → Dir) (ι → Bool) (ι → Option K.Γ)

/-- The blank simulator cell. -/
def blankCell : CellT K := ⟨fun _ => K.blank, fun _ => false, false, false⟩

/-- The simulator's input symbol: the input bit on tape `io`, blank on the other tapes. -/
def inpCell (b : Bool) : CellT K :=
  ⟨fun k => if k = K.io then K.inp b else K.blank, fun _ => false, false, false⟩

/-- A cell reduced to the symbol of tape `io`. -/
def clean (c : CellT K) : CellT K :=
  ⟨fun k => if k = K.io then c.sym K.io else K.blank, fun _ => false, false, false⟩

/-- The transition function of the simulator. -/
def delta : StT K → CellT K → StT K × CellT K × Mv
  | .start, c => (.toEnd c.sym, { c with hd := fun _ => true }, .R)
  | .toEnd v, c =>
    if c.sym K.io = K.blank then (.toOrg v, { c with rb := true }, .L) else (.toEnd v, c, .R)
  | .toOrg v, c => if c.hd K.io then (.setL K.q0 v, c, .L) else (.toOrg v, c, .L)
  | .setL q v, c =>
    if q = K.qacc ∨ q = K.qrej then (.cl (decide (q = K.qacc)), clean K c, .R)
    else (.wr (K.δ q v).1 (K.δ q v).2.1 (K.δ q v).2.2 (fun _ => false), { c with lb := true }, .R)
  | .wr q w d cr, c =>
    if c.rb then (.setR q d, { c with hd := cr, rb := false }, .R)
    else (.wr q w d (fun k => c.hd k && decide (d k = .R)),
      { c with sym := fun k => if c.hd k then w k else c.sym k,
               hd := fun k => cr k || (c.hd k && decide (d k ≠ .R)) }, .R)
  | .setR q d, c => (.lm q d (fun _ => false) (fun _ => none), { c with rb := true }, .L)
  | .lm q d cr ρ, c =>
    if c.lb then
      (.setL q (fun k => (if cr k then some (c.sym k) else ρ k).getD K.blank),
        { c with hd := cr, lb := false }, .L)
    else
      (.lm q d (fun k => c.hd k && decide (d k = .L))
          (fun k => if cr k || (c.hd k && decide (d k ≠ .L)) then some (c.sym k) else ρ k),
        { c with hd := fun k => cr k || (c.hd k && decide (d k ≠ .L)) }, .L)
  | .cl b, c => if c.rb then ((if b then .acc else .rej), clean K c, .R) else (.cl b, clean K c, .R)
  | .acc, c => (.acc, c, .R)
  | .rej, c => (.rej, c, .R)

/-- The simulator, an `MTM` of Part II, Definition `def:tm`. -/
def machine : MTM where
  Q := StT K
  Γ := CellT K
  blank := blankCell K
  inp := inpCell K
  inp_inj := by
    intro a b h
    have := congrArg (fun c : CellT K => c.sym K.io) h
    simp only [inpCell] at this
    exact K.inp_inj this
  inp_ne_blank := by
    intro b h
    have := congrArg (fun c : CellT K => c.sym K.io) h
    simp only [inpCell, blankCell] at this
    exact K.inp_ne_blank b this
  δ := delta K
  q0 := .start
  qacc := .acc
  qrej := .rej

theorem halting_iff (q : (machine K).Q) : (machine K).Halting q ↔ q = .acc ∨ q = .rej := Iff.rfl

theorem machine_delta : (machine K).δ = delta K := rfl


/-! ## Passes described cell by cell -/

section Pass

variable (C : MTM)

/-- **Rightward pass.**  If at every cell `j` of `[a, a + n)` the state `st j` reads `T j`,
writes `U j`, moves right and enters `st (j + 1)`, then the pass takes `n` steps. -/
theorem passR (st : ℤ → C.Q) (U T : ℤ → C.Γ) (a : ℤ) :
    ∀ n : ℕ, (∀ j : ℤ, a ≤ j → j < a + n →
        C.δ (st j) (T j) = (st (j + 1), U j, Mv.R) ∧ ¬ C.Halting (st j)) →
      Segment C ⟨T, a, st a⟩
        ⟨fun j => if a ≤ j ∧ j < a + n then U j else T j, a + n, st (a + n)⟩ n
  | 0, _ => by
    refine seg_cast C (Segment.zero C _) ?_ rfl
    have hT : (fun j => if a ≤ j ∧ j < a + ((0 : ℕ) : ℤ) then U j else T j) = T := by
      funext j; rw [if_neg (by omega)]
    rw [hT]
    simp
  | n + 1, h => by
    have ih := passR st U T a n (fun j h1 h2 => h j h1 (by push_cast; omega))
    obtain ⟨hδ, hq⟩ := h (a + n) (by omega) (by push_cast; omega)
    have hT : (fun j => if a ≤ j ∧ j < a + n then U j else T j) (a + n) = T (a + n) := by
      simp only; rw [if_neg (by omega)]
    have h1 := seg_step C (T := fun j => if a ≤ j ∧ j < a + n then U j else T j) (h := a + n)
      (q := st (a + n)) (q' := st (a + n + 1)) (γ := U (a + n)) (m := Mv.R)
      (by rw [hT]; exact hδ) hq
    refine seg_cast C (Segment.append ih h1) ?_ rfl
    have e : a + (n : ℤ) + 1 = a + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    simp only [Mv.shift]
    rw [e]
    congr 1
    funext j
    rw [Function.update_apply]
    by_cases hj : j = a + n
    · subst hj; rw [if_pos rfl, if_pos (by push_cast; omega)]
    · rw [if_neg hj]
      by_cases hj2 : a ≤ j ∧ j < a + n
      · rw [if_pos hj2, if_pos (by push_cast; omega)]
      · rw [if_neg hj2, if_neg (by push_cast; omega)]

/-- **Leftward pass**: as `passR`, over the cells `a, a − 1, …, a − n + 1`. -/
theorem passL (st : ℤ → C.Q) (U T : ℤ → C.Γ) (a : ℤ) :
    ∀ n : ℕ, (∀ j : ℤ, a - n < j → j ≤ a →
        C.δ (st j) (T j) = (st (j - 1), U j, Mv.L) ∧ ¬ C.Halting (st j)) →
      Segment C ⟨T, a, st a⟩
        ⟨fun j => if a - n < j ∧ j ≤ a then U j else T j, a - n, st (a - n)⟩ n
  | 0, _ => by
    refine seg_cast C (Segment.zero C _) ?_ rfl
    have hT : (fun j => if a - ((0 : ℕ) : ℤ) < j ∧ j ≤ a then U j else T j) = T := by
      funext j; rw [if_neg (by omega)]
    rw [hT]
    simp
  | n + 1, h => by
    have ih := passL st U T a n (fun j h1 h2 => h j (by push_cast; omega) h2)
    obtain ⟨hδ, hq⟩ := h (a - n) (by push_cast; omega) (by omega)
    have hT : (fun j => if a - n < j ∧ j ≤ a then U j else T j) (a - n) = T (a - n) := by
      simp only; rw [if_neg (by omega)]
    have h1 := seg_step C (T := fun j => if a - n < j ∧ j ≤ a then U j else T j) (h := a - n)
      (q := st (a - n)) (q' := st (a - n - 1)) (γ := U (a - n)) (m := Mv.L)
      (by rw [hT]; exact hδ) hq
    refine seg_cast C (Segment.append ih h1) ?_ rfl
    have e : a - (n : ℤ) + -1 = a - ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    have e' : a - (n : ℤ) - 1 = a - ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    simp only [Mv.shift]
    rw [e, e']
    congr 1
    funext j
    rw [Function.update_apply]
    by_cases hj : j = a - n
    · subst hj; rw [if_pos rfl, if_pos (by push_cast; omega)]
    · rw [if_neg hj]
      by_cases hj2 : a - n < j ∧ j ≤ a
      · rw [if_pos hj2, if_pos (by push_cast; omega)]
      · rw [if_neg hj2, if_neg (by push_cast; omega)]

end Pass

/-! ## The simulating tape -/

/-- Cell `j` of the simulating tape: the symbols of all tapes at `j`, a mark for every head on
`j`, and the flags `lb j`, `rb j`. -/
def enc (T : ι → ℤ → K.Γ) (h : ι → ℤ) (lb rb : ℤ → Bool) (j : ℤ) : CellT K :=
  ⟨fun k => T k j, fun k => decide (h k = j), lb j, rb j⟩

/-- The simulator at the start of a round: the right flag on `R`, no left flag, the head on `L`,
and the control state holding `K`'s state and the symbols under `K`'s heads. -/
def pcfg (c : K.Cfg) (L R : ℤ) : (machine K).Cfg :=
  ⟨enc K c.tape c.head (fun _ => false) (fun j => decide (j = R)), L, .setL c.q (K.read c)⟩

/-- Heads after the right moves. -/
def mvR (d : ι → Dir) (h : ι → ℤ) : ι → ℤ := fun k => if d k = .R then h k + 1 else h k

/-- Heads after the left moves. -/
def mvL (d : ι → Dir) (h : ι → ℤ) : ι → ℤ := fun k => if d k = .L then h k - 1 else h k

/-- The symbols under the heads `h` that lie right of `j`. -/
def rdv (T : ι → ℤ → K.Γ) (h : ι → ℤ) (j : ℤ) : ι → Option K.Γ :=
  fun k => if j < h k then some (T k (h k)) else none

omit [Fintype ι] [DecidableEq ι] in
theorem mvL_mvR (d : ι → Dir) (h : ι → ℤ) (k : ι) : mvL d (mvR d h) k = h k + (d k).shift := by
  simp only [mvL, mvR]
  cases d k <;> simp [Dir.shift]; ring

theorem enc_congr {T T' : ι → ℤ → K.Γ} {h h' : ι → ℤ} {lb lb' rb rb' : ℤ → Bool} {j : ℤ}
    (hT : ∀ k, T k j = T' k j) (hh : ∀ k, (h k = j ↔ h' k = j)) (hl : lb j = lb' j)
    (hr : rb j = rb' j) : enc K T h lb rb j = enc K T' h' lb' rb' j := by
  simp only [enc, hl, hr]
  congr 1
  · funext k; exact hT k
  · funext k; exact decide_eq_decide.mpr (hh k)

/-! ## One cell of each pass -/

theorem wr_cell (q : K.Q) (w : ι → K.Γ) (d : ι → Dir) (T : ι → ℤ → K.Γ) (h : ι → ℤ)
    (lb rb : ℤ → Bool) (j : ℤ) (hrb : rb j = false) :
    delta K (.wr q w d (fun k => decide (h k + 1 = j ∧ d k = .R))) (enc K T h lb rb j) =
      (.wr q w d (fun k => decide (h k + 1 = j + 1 ∧ d k = .R)),
        enc K (fun k => Function.update (T k) (h k) (w k)) (mvR d h) lb rb j, .R) := by
  simp only [delta, enc, hrb, Bool.false_eq_true, if_false]
  congr 2
  · funext k
    by_cases h1 : h k = j <;> by_cases h2 : d k = .R <;> simp [h1, h2]
  · congr 1
    · funext k
      by_cases h1 : h k = j
      · subst h1; simp
      · rw [Function.update_of_ne (Ne.symm h1)]
        simp [h1]
    · funext k
      simp only [mvR]
      by_cases h2 : d k = .R <;> simp [h2]

theorem wr_last (q : K.Q) (w : ι → K.Γ) (d : ι → Dir) (T : ι → ℤ → K.Γ) (h : ι → ℤ)
    (lb : ℤ → Bool) (R : ℤ) (hh : ∀ k, h k < R) :
    delta K (.wr q w d (fun k => decide (h k + 1 = R ∧ d k = .R)))
        (enc K T h lb (fun j => decide (j = R)) R) =
      (.setR q d, enc K (fun k => Function.update (T k) (h k) (w k)) (mvR d h) lb
        (fun j => decide (j = R + 1)) R, .R) := by
  simp only [delta, enc, decide_true, if_true]
  congr 2
  congr 1
  · funext k
    rw [Function.update_of_ne (by have := hh k; omega)]
  · funext k
    simp only [mvR]
    have := hh k
    by_cases h2 : d k = .R
    · simp [h2]
    · simp only [h2, and_false, decide_false, if_false]
      symm
      simp only [decide_eq_false_iff_not]
      omega
  · simp

theorem lm_cell (q : K.Q) (d : ι → Dir) (T : ι → ℤ → K.Γ) (g : ι → ℤ) (lb rb : ℤ → Bool)
    (j : ℤ) (hlb : lb j = false) :
    delta K (.lm q d (fun k => decide (g k = j + 1 ∧ d k = .L)) (rdv K T (mvL d g) j))
        (enc K T g lb rb j) =
      (.lm q d (fun k => decide (g k = j - 1 + 1 ∧ d k = .L)) (rdv K T (mvL d g) (j - 1)),
        enc K T (mvL d g) lb rb j, .L) := by
  simp only [delta, enc, hlb, Bool.false_eq_true, if_false, sub_add_cancel]
  congr 2
  · funext k
    by_cases h1 : g k = j <;> by_cases h2 : d k = .L <;> simp [h1, h2]
  · funext k
    simp only [rdv, mvL]
    by_cases h2 : d k = .L
    · by_cases h1 : g k = j + 1
      · have e : g k - 1 = j := by omega
        simp [h1, h2]
      · have hc : (decide (g k = j + 1 ∧ d k = .L) ||
            (decide (g k = j) && decide (d k ≠ .L))) = false := by simp [h1, h2]
        rw [hc, if_neg Bool.false_ne_true]
        simp only [h2, if_true]
        by_cases h3 : j < g k - 1
        · rw [if_pos h3, if_pos (by omega)]
        · rw [if_neg h3, if_neg (by omega)]
    · by_cases h1 : g k = j
      · have hc : (decide (g k = j + 1 ∧ d k = .L) ||
            (decide (g k = j) && decide (d k ≠ .L))) = true := by simp [h1, h2]
        rw [hc, if_pos rfl]
        simp only [h2, if_false]
        rw [if_pos (by omega), h1]
      · have hc : (decide (g k = j + 1 ∧ d k = .L) ||
            (decide (g k = j) && decide (d k ≠ .L))) = false := by simp [h1, h2]
        rw [hc, if_neg Bool.false_ne_true]
        simp only [h2, if_false]
        by_cases h3 : j < g k
        · rw [if_pos h3, if_pos (by omega)]
        · rw [if_neg h3, if_neg (by omega)]
  · congr 1
    funext k
    simp only [mvL]
    by_cases h2 : d k = .L
    · simp only [h2, if_true]
      by_cases h1 : g k = j + 1
      · simp [h1]
      · have : g k - 1 ≠ j := by omega
        simp [h1, this]
    · simp [h2]

theorem lm_last (q : K.Q) (d : ι → Dir) (T : ι → ℤ → K.Γ) (g : ι → ℤ) (L : ℤ)
    (rb : ℤ → Bool) (hg : ∀ k, L < g k) :
    delta K (.lm q d (fun k => decide (g k = L + 1 ∧ d k = .L)) (rdv K T (mvL d g) L))
        (enc K T g (fun j => decide (j = L)) rb L) =
      (.setL q (fun k => T k (mvL d g k)), enc K T (mvL d g) (fun _ => false) rb L, .L) := by
  simp only [delta, enc, decide_true, if_true]
  congr 2
  · funext k
    simp only [rdv, mvL]
    have := hg k
    by_cases h2 : d k = .L
    · by_cases h1 : g k = L + 1
      · have e : g k - 1 = L := by omega
        simp [h1, h2]
      · have hc : decide (g k = L + 1 ∧ d k = .L) = false := by simp [h1]
        rw [hc, if_neg Bool.false_ne_true]
        simp only [h2, if_true]
        rw [if_pos (by omega)]
        rfl
    · have hc : decide (g k = L + 1 ∧ d k = .L) = false := by simp [h2]
      rw [hc, if_neg Bool.false_ne_true]
      simp only [h2, if_false]
      rw [if_pos this]
      rfl
  · congr 1
    funext k
    simp only [mvL]
    have := hg k
    by_cases h2 : d k = .L
    · simp only [h2, if_true]
      by_cases h1 : g k = L + 1
      · simp [h1]
      · have : g k - 1 ≠ L := by omega
        simp [h1, this]
    · have : g k ≠ L := by omega
      simp [h2, this]

theorem nh {s : (machine K).Q} (h1 : s ≠ .acc) (h2 : s ≠ .rej) : ¬ (machine K).Halting s := by
  rintro (h | h)
  · exact h1 h
  · exact h2 h

/-- One step of the simulator from a cell `a`. -/
theorem sstep {T : ℤ → CellT K} {h : ℤ} {q q' : StT K} {γ a : CellT K} {m : Mv} (ha : T h = a)
    (hδ : delta K q a = (q', γ, m)) (hq : q ≠ .acc ∧ q ≠ .rej) :
    Segment (machine K) ⟨T, h, q⟩ ⟨Function.update T h γ, h + m.shift, q'⟩ 1 := by
  apply seg_step (machine K) (T := T) (h := h)
  · rw [ha]; exact hδ
  · exact nh K hq.1 hq.2

/-! ## One step of `K` -/

/-- **One round.**  From the start of a round for tapes `T`, heads `h` and a non-halting state
`q` reading `v`, the simulator reaches the start of the next round, for the configuration after
`δ q v = (q', w, d)`, in `2(R − L) + 3` steps.  The region grows to `[L − 1, R + 1]`. -/
theorem round_core (T : ι → ℤ → K.Γ) (h : ι → ℤ) (q : K.Q) (v : ι → K.Γ) (q' : K.Q)
    (w : ι → K.Γ) (d : ι → Dir) (L R : ℤ) (hreg : ∀ k, L < h k ∧ h k < R)
    (hq : ¬ K.Halting q) (hδc : K.δ q v = (q', w, d)) :
    Segment (machine K)
      ⟨enc K T h (fun _ => false) (fun j => decide (j = R)), L, .setL q v⟩
      ⟨enc K (fun k => Function.update (T k) (h k) (w k)) (mvL d (mvR d h)) (fun _ => false)
          (fun j => decide (j = R + 1)), L - 1,
        .setL q' (fun k => Function.update (T k) (h k) (w k) (mvL d (mvR d h) k))⟩
      (2 * (R - L).toNat + 3) := by
  have hLR : L + 2 ≤ R := by obtain ⟨h1, h2⟩ := hreg K.io; omega
  have hg : ∀ k, L < mvR d h k ∧ mvR d h k ≤ R := by
    intro k
    obtain ⟨h1, h2⟩ := hreg k
    simp only [mvR]
    split_ifs <;> omega
  have hh' : ∀ k, L ≤ mvL d (mvR d h) k ∧ mvL d (mvR d h) k ≤ R := by
    intro k
    obtain ⟨h1, h2⟩ := hg k
    simp only [mvL]
    split_ifs <;> omega
  -- 1. Set the left flag and apply `δ`.
  have p1 : Segment (machine K) ⟨enc K T h (fun _ => false) (fun j => decide (j = R)), L, .setL q v⟩
      ⟨enc K T h (fun j => decide (j = L)) (fun j => decide (j = R)), L + 1,
        .wr q' w d (fun k => decide (h k + 1 = L + 1 ∧ d k = .R))⟩ 1 := by
    have hδ : delta K (.setL q v) (enc K T h (fun _ => false) (fun j => decide (j = R)) L) =
        (.wr q' w d (fun k => decide (h k + 1 = L + 1 ∧ d k = .R)),
          enc K T h (fun j => decide (j = L)) (fun j => decide (j = R)) L, Mv.R) := by
      have hq2 : ¬ (q = K.qacc ∨ q = K.qrej) := hq
      simp only [delta, if_neg hq2, hδc]
      congr 2
      · funext k
        have := (hreg k).1
        have hne : h k + 1 ≠ L + 1 := by omega
        simp [hne]
      · simp [enc]
    refine seg_cast _ (sstep K (T := enc K T h (fun _ => false) (fun j => decide (j = R)))
      (h := L) rfl hδ (by simp)) ?_ rfl
    simp only [Mv.shift]
    congr 1
    funext j
    rw [Function.update_apply]
    split_ifs with hj
    · subst hj; rfl
    · simp [enc, hj]
  -- 2. The right pass over `L + 1, …, R − 1`.
  have hn : (((R - L - 1).toNat : ℕ) : ℤ) = R - L - 1 := Int.toNat_of_nonneg (by omega)
  have p2 := passR (machine K)
    (fun j => (SQ.wr q' w d (fun k => decide (h k + 1 = j ∧ d k = .R)) : (machine K).Q))
    (enc K (fun k => Function.update (T k) (h k) (w k)) (mvR d h) (fun j => decide (j = L))
      (fun j => decide (j = R)))
    (enc K T h (fun j => decide (j = L)) (fun j => decide (j = R))) (L + 1) (R - L - 1).toNat
    (fun j h1 h2 => ⟨wr_cell K q' w d T h _ _ j (by
        show decide (j = R) = false
        simp only [decide_eq_false_iff_not]; omega), nh K (by simp) (by simp)⟩)
  have e1 : L + 1 + (((R - L - 1).toNat : ℕ) : ℤ) = R := by omega
  rw [e1] at p2
  -- 3. At `R`: drop the carried marks and clear the right flag.
  have p3 : Segment (machine K)
      ⟨fun j => if L + 1 ≤ j ∧ j < R then
          enc K (fun k => Function.update (T k) (h k) (w k)) (mvR d h) (fun j => decide (j = L))
            (fun j => decide (j = R)) j
        else enc K T h (fun j => decide (j = L)) (fun j => decide (j = R)) j, R,
        .wr q' w d (fun k => decide (h k + 1 = R ∧ d k = .R))⟩
      ⟨enc K (fun k => Function.update (T k) (h k) (w k)) (mvR d h) (fun j => decide (j = L))
          (fun j => decide (j = R + 1)), R,
        .lm q' d (fun k => decide (mvR d h k = R + 1 ∧ d k = .L))
          (rdv K (fun k => Function.update (T k) (h k) (w k)) (mvL d (mvR d h)) R)⟩ 2 := by
    have hδ : delta K (.wr q' w d (fun k => decide (h k + 1 = R ∧ d k = .R)))
        (enc K T h (fun j => decide (j = L)) (fun j => decide (j = R)) R) =
        (.setR q' d, enc K (fun k => Function.update (T k) (h k) (w k)) (mvR d h)
          (fun j => decide (j = L)) (fun j => decide (j = R + 1)) R, Mv.R) :=
      wr_last K q' w d T h _ R (fun k => (hreg k).2)
    have s3 := sstep K (T := (fun j => if L + 1 ≤ j ∧ j < R then
          enc K (fun k => Function.update (T k) (h k) (w k)) (mvR d h) (fun j => decide (j = L))
            (fun j => decide (j = R)) j
        else enc K T h (fun j => decide (j = L)) (fun j => decide (j = R)) j)) (h := R)
      (by simp only [lt_irrefl, and_false, if_false]) hδ (by simp)
    have hδ4 : delta K (.setR q' d)
        (enc K T h (fun j => decide (j = L)) (fun j => decide (j = R)) (R + 1)) =
        (.lm q' d (fun k => decide (mvR d h k = R + 1 ∧ d k = .L))
          (rdv K (fun k => Function.update (T k) (h k) (w k)) (mvL d (mvR d h)) R),
          enc K (fun k => Function.update (T k) (h k) (w k)) (mvR d h) (fun j => decide (j = L))
            (fun j => decide (j = R + 1)) (R + 1), Mv.L) := by
      simp only [delta]
      congr 2
      · funext k
        have := (hg k).2
        have hne : mvR d h k ≠ R + 1 := by omega
        simp [hne]
      · funext k
        simp only [rdv]
        rw [if_neg (by have := (hh' k).2; omega)]
      · simp only [enc]
        congr 1
        · funext k
          rw [Function.update_of_ne (by have := (hreg k).2; omega)]
        · funext k
          have := (hg k).2
          have h1 : h k ≠ R + 1 := by have := (hreg k).2; omega
          have h2 : mvR d h k ≠ R + 1 := by omega
          simp [h1, h2]
    have s4 := sstep K (T := Function.update (fun j => if L + 1 ≤ j ∧ j < R then
          enc K (fun k => Function.update (T k) (h k) (w k)) (mvR d h) (fun j => decide (j = L))
            (fun j => decide (j = R)) j
        else enc K T h (fun j => decide (j = L)) (fun j => decide (j = R)) j) R
      (enc K (fun k => Function.update (T k) (h k) (w k)) (mvR d h)
        (fun j => decide (j = L)) (fun j => decide (j = R + 1)) R)) (h := R + Mv.R.shift)
      (by
        simp only [Mv.shift]
        rw [Function.update_of_ne (by omega), if_neg (by omega)]) hδ4 (by simp)
    refine seg_cast _ (Segment.append s3 s4) ?_ rfl
    simp only [Mv.shift]
    have e : R + 1 + -1 = R := by ring
    rw [e]
    congr 1
    funext j
    rw [Function.update_apply, Function.update_apply]
    by_cases hj1 : j = R + 1
    · rw [if_pos hj1, hj1]
    · rw [if_neg hj1]
      by_cases hj2 : j = R
      · rw [if_pos hj2, hj2]
      · rw [if_neg hj2]
        by_cases hj3 : L + 1 ≤ j ∧ j < R
        · rw [if_pos hj3]
          refine enc_congr K (fun k => rfl) (fun k => Iff.rfl) rfl ?_
          simp only [decide_eq_decide]
          omega
        · rw [if_neg hj3]
          refine enc_congr K (fun k => ?_) (fun k => ?_) rfl ?_
          · rw [Function.update_of_ne (by have := hreg k; omega)]
          · have := hreg k
            have := hg k
            constructor <;> intro <;> omega
          · simp only [decide_eq_decide]
            omega
  -- 4. The left pass over `R, …, L + 1`.
  have hn' : (((R - L).toNat : ℕ) : ℤ) = R - L := Int.toNat_of_nonneg (by omega)
  have p4 := passL (machine K)
    (fun j => (SQ.lm q' d (fun k => decide (mvR d h k = j + 1 ∧ d k = .L))
      (rdv K (fun k => Function.update (T k) (h k) (w k)) (mvL d (mvR d h)) j) : (machine K).Q))
    (enc K (fun k => Function.update (T k) (h k) (w k)) (mvL d (mvR d h))
      (fun j => decide (j = L)) (fun j => decide (j = R + 1)))
    (enc K (fun k => Function.update (T k) (h k) (w k)) (mvR d h) (fun j => decide (j = L))
      (fun j => decide (j = R + 1))) R (R - L).toNat
    (fun j h1 h2 => ⟨lm_cell K q' d _ (mvR d h) _ _ j (by
        show decide (j = L) = false
        simp only [decide_eq_false_iff_not]; omega), nh K (by simp) (by simp)⟩)
  have e2 : R - (((R - L).toNat : ℕ) : ℤ) = L := by omega
  rw [e2] at p4
  -- 5. At `L`: drop the carried marks, read, clear the left flag.
  have hδ5 := lm_last K q' d (fun k => Function.update (T k) (h k) (w k)) (mvR d h) L
    (fun j => decide (j = R + 1)) (fun k => (hg k).1)
  have p5 := sstep K (T := (fun j => if L < j ∧ j ≤ R then
          enc K (fun k => Function.update (T k) (h k) (w k)) (mvL d (mvR d h))
            (fun j => decide (j = L)) (fun j => decide (j = R + 1)) j
        else enc K (fun k => Function.update (T k) (h k) (w k)) (mvR d h)
            (fun j => decide (j = L)) (fun j => decide (j = R + 1)) j)) (h := L)
    (by simp only [lt_irrefl, false_and, if_false]) hδ5 (by simp)
  have hall := Segment.append p1 (Segment.append p2 (Segment.append p3 (Segment.append p4 p5)))
  refine seg_cast _ hall ?_ (by omega)
  simp only [Mv.shift]
  have e : L + -1 = L - 1 := by ring
  rw [e]
  congr 1
  funext j
  rw [Function.update_apply]
  by_cases hj1 : j = L
  · rw [if_pos hj1, hj1]
  · rw [if_neg hj1]
    by_cases hj2 : L < j ∧ j ≤ R
    · rw [if_pos hj2]
      refine enc_congr K (fun k => rfl) (fun k => Iff.rfl) ?_ rfl
      simp only [decide_eq_false_iff_not]
      exact hj1
    · rw [if_neg hj2]
      refine enc_congr K (fun k => rfl) (fun k => ?_) ?_ rfl
      · have := hg k
        have := hh' k
        constructor <;> intro <;> omega
      · simp only [decide_eq_false_iff_not]
        exact hj1

/-- **One round**, for the configuration `c` of `K`. -/
theorem round (c : K.Cfg) (L R : ℤ) (hreg : ∀ k, L < c.head k ∧ c.head k < R)
    (hq : ¬ K.Halting c.q) :
    Segment (machine K) (pcfg K c L R) (pcfg K (K.step c) (L - 1) (R + 1))
      (2 * (R - L).toNat + 3) := by
  rcases hδc : K.δ c.q (K.read c) with ⟨q', w, d⟩
  have hs : K.step c =
      ⟨fun k => Function.update (c.tape k) (c.head k) (w k), mvL d (mvR d c.head), q'⟩ := by
    simp only [KTM.step, hδc]
    congr 1
    funext k
    rw [mvL_mvR]
  rw [hs]
  exact round_core K c.tape c.head c.q (K.read c) q' w d L R hreg hq hδc

/-! ## Clean-up -/

/-- **Clean-up.**  When `K` has halted, one right pass replaces every cell of `[L, R]` by its
tape-`io` symbol, and the simulator halts in `acc` or `rej`, as `K` did. -/
theorem finish_core (T : ι → ℤ → K.Γ) (h : ι → ℤ) (q : K.Q) (v : ι → K.Γ) (L R : ℤ)
    (hreg : ∀ k, L < h k ∧ h k < R) (hq : K.Halting q) :
    Segment (machine K)
      ⟨enc K T h (fun _ => false) (fun j => decide (j = R)), L, .setL q v⟩
      ⟨fun j => if L ≤ j ∧ j ≤ R then
          clean K (enc K T h (fun _ => false) (fun j => decide (j = R)) j)
        else enc K T h (fun _ => false) (fun j => decide (j = R)) j,
        R + 1, if q = K.qacc then .acc else .rej⟩ ((R - L).toNat + 1) := by
  have hLR : L + 2 ≤ R := by obtain ⟨h1, h2⟩ := hreg K.io; omega
  have hq2 : q = K.qacc ∨ q = K.qrej := hq
  have hδ1 : delta K (.setL q v) (enc K T h (fun _ => false) (fun j => decide (j = R)) L) =
      (.cl (decide (q = K.qacc)),
        clean K (enc K T h (fun _ => false) (fun j => decide (j = R)) L), Mv.R) := by
    simp only [delta, if_pos hq2]
  have p1 := sstep K (T := enc K T h (fun _ => false) (fun j => decide (j = R))) (h := L) rfl hδ1
    (by simp)
  have hn : (((R - L - 1).toNat : ℕ) : ℤ) = R - L - 1 := Int.toNat_of_nonneg (by omega)
  have p2 := passR (machine K) (fun _ => (SQ.cl (decide (q = K.qacc)) : (machine K).Q))
    (fun j => clean K (enc K T h (fun _ => false) (fun j => decide (j = R)) j))
    (Function.update (enc K T h (fun _ => false) (fun j => decide (j = R))) L
      (clean K (enc K T h (fun _ => false) (fun j => decide (j = R)) L)))
    (L + Mv.R.shift) (R - L - 1).toNat (fun j h1 h2 => by
      refine ⟨?_, nh K (by simp) (by simp)⟩
      simp only [Mv.shift] at h1 h2
      rw [Function.update_of_ne (by omega)]
      have hrb : decide (j = R) = false := by simp only [decide_eq_false_iff_not]; omega
      rw [machine_delta]
      simp only [delta, enc, hrb, Bool.false_eq_true, if_false])
  have e1 : L + Mv.R.shift + (((R - L - 1).toNat : ℕ) : ℤ) = R := by simp only [Mv.shift]; omega
  rw [e1] at p2
  have hδ3 : delta K (.cl (decide (q = K.qacc)))
      (enc K T h (fun _ => false) (fun j => decide (j = R)) R) =
      (if q = K.qacc then .acc else .rej,
        clean K (enc K T h (fun _ => false) (fun j => decide (j = R)) R), Mv.R) := by
    by_cases hqa : q = K.qacc <;> simp [delta, enc, hqa]
  have p3 := sstep K (T := fun j => if L + Mv.R.shift ≤ j ∧ j < R then
      clean K (enc K T h (fun _ => false) (fun j => decide (j = R)) j)
    else Function.update (enc K T h (fun _ => false) (fun j => decide (j = R))) L
      (clean K (enc K T h (fun _ => false) (fun j => decide (j = R)) L)) j) (h := R)
    (by
      simp only [lt_irrefl, and_false, if_false]
      rw [Function.update_of_ne (by omega)]) hδ3 (by simp)
  refine seg_cast _ (Segment.append p1 (Segment.append p2 p3)) ?_ (by omega)
  simp only [Mv.shift]
  congr 1
  funext j
  rw [Function.update_apply]
  by_cases hj1 : j = R
  · rw [if_pos hj1, hj1, if_pos (by omega)]
  · rw [if_neg hj1]
    by_cases hj2 : L + 1 ≤ j ∧ j < R
    · rw [if_pos hj2, if_pos (by omega)]
    · rw [if_neg hj2, Function.update_apply]
      by_cases hj3 : j = L
      · rw [if_pos hj3, hj3, if_pos (by omega)]
      · rw [if_neg hj3, if_neg (by omega)]

theorem finish (c : K.Cfg) (L R : ℤ) (hreg : ∀ k, L < c.head k ∧ c.head k < R)
    (hq : K.Halting c.q) :
    Segment (machine K) (pcfg K c L R)
      ⟨fun j => if L ≤ j ∧ j ≤ R then
          clean K (enc K c.tape c.head (fun _ => false) (fun j => decide (j = R)) j)
        else enc K c.tape c.head (fun _ => false) (fun j => decide (j = R)) j,
        R + 1, if c.q = K.qacc then .acc else .rej⟩ ((R - L).toNat + 1) :=
  finish_core K c.tape c.head c.q (K.read c) L R hreg hq

/-! ## Set-up -/

/-- **Set-up.**  Mark every head on cell `0`, put the right flag on cell `max(n, 1)` and return:
`2·max(n,1) + 1` steps to the start of the first round. -/
theorem init_phase (x : List Bool) :
    Segment (machine K) ((machine K).init x)
      (pcfg K (K.init x) (-1) ((max x.length 1 : ℕ) : ℤ)) (2 * max x.length 1 + 1) := by
  set R0 : ℕ := max x.length 1 with hR0
  have hR1 : 1 ≤ R0 := le_max_right _ _
  have hRn : x.length ≤ R0 := le_max_left _ _
  -- the initial tape
  let E0 : ℤ → CellT K := fun j => ⟨fun k => (K.init x).tape k j, fun _ => false, false, false⟩
  have hE0 : (machine K).init x = ⟨E0, 0, .start⟩ := by
    simp only [MTM.init]
    congr 1
    funext j
    simp only [MTM.inputTape, E0, KTM.init]
    by_cases hj : 0 ≤ j ∧ j < x.length
    · rw [if_pos hj]
      show inpCell K _ = _
      simp only [inpCell]
      congr 1
      funext k
      by_cases hk : k = K.io
      · rw [if_pos hk, if_pos hk]
        simp only [KTM.inputTape]
        rw [if_pos hj]
      · rw [if_neg hk, if_neg hk]
    · rw [if_neg hj]
      show blankCell K = _
      simp only [blankCell]
      congr 1
      funext k
      by_cases hk : k = K.io
      · rw [if_pos hk]
        simp only [KTM.inputTape]
        rw [if_neg hj]
      · rw [if_neg hk]
  have hsym : ∀ j : ℤ, (E0 j).sym K.io = K.inputTape x j := by
    intro j; simp [E0, KTM.init]
  -- 1. mark the heads
  set c0 : CellT K := { E0 0 with hd := fun _ => true } with hc0
  have p1 := sstep K (T := E0) (h := 0) (q := .start) rfl
    (show delta K .start (E0 0) = (.toEnd (E0 0).sym, c0, Mv.R) from rfl) (by simp)
  -- 2. walk right over the input
  set A1 := Function.update E0 0 c0 with hA1
  have p2 := walkR (machine K) (.toEnd (E0 0).sym) (nh K (by simp) (by simp)) A1 (R0 - 1)
    (0 + Mv.R.shift) (fun j hj => by
      simp only [Mv.shift]
      rw [hA1, Function.update_of_ne (by omega)]
      have hin : K.inputTape x (0 + 1 + (j : ℤ)) ≠ K.blank := by
        simp only [KTM.inputTape]
        rw [if_pos (by
          constructor
          · omega
          · have : R0 = x.length := by omega
            omega)]
        exact K.inp_ne_blank _
      rw [machine_delta]
      simp only [delta, hsym, hin, if_false])
  -- 3. the right flag on `R0`
  have hR0b : K.inputTape x (R0 : ℤ) = K.blank := by
    simp only [KTM.inputTape]
    rw [if_neg (by omega)]
  have e2 : 0 + Mv.R.shift + ((R0 - 1 : ℕ) : ℤ) = (R0 : ℤ) := by simp only [Mv.shift]; omega
  rw [e2] at p2
  have p3 := sstep K (T := A1) (h := (R0 : ℤ)) (q := .toEnd (E0 0).sym)
    (by rw [hA1, Function.update_of_ne (by omega)])
    (show delta K (.toEnd (E0 0).sym) (E0 R0) = (.toOrg (E0 0).sym, { E0 R0 with rb := true }, Mv.L) by
      simp only [delta, hsym, hR0b, if_true]) (by simp)
  -- 4. walk back to cell `0`
  set A2 := Function.update A1 (R0 : ℤ) { E0 R0 with rb := true } with hA2
  have p4 := walkL (machine K) (.toOrg (E0 0).sym) (nh K (by simp) (by simp)) A2 (R0 - 1)
    ((R0 : ℤ) + Mv.L.shift) (fun j hj => by
      simp only [Mv.shift]
      rw [hA2, Function.update_of_ne (by omega), hA1, Function.update_of_ne (by omega)]
      rw [machine_delta]
      simp only [delta, E0, Bool.false_eq_true, if_false])
  have e4 : (R0 : ℤ) + Mv.L.shift - ((R0 - 1 : ℕ) : ℤ) = 0 := by simp only [Mv.shift]; omega
  rw [e4] at p4
  -- 5. step left of the origin
  have hA20 : A2 0 = c0 := by
    rw [hA2, Function.update_of_ne (by omega), hA1, Function.update_self]
  have p5 := sstep K (T := A2) (h := 0) (q := .toOrg (E0 0).sym) hA20
    (show delta K (.toOrg (E0 0).sym) c0 = (.setL K.q0 (E0 0).sym, c0, Mv.L) by
      simp [delta, hc0]) (by simp)
  rw [← hA20, Function.update_eq_self] at p5
  rw [hE0]
  refine seg_cast _ (Segment.append p1 (Segment.append p2 (Segment.append p3
    (Segment.append p4 p5)))) ?_ (by omega)
  simp only [pcfg, Mv.shift]
  congr 1
  funext j
  rw [hA2, Function.update_apply, hA1, Function.update_apply]
  by_cases hj1 : j = (R0 : ℤ)
  · rw [if_pos hj1]
    subst hj1
    simp only [enc, KTM.init, E0]
    congr 1
    funext k
    symm
    simp only [decide_eq_false_iff_not]
    omega
  · rw [if_neg hj1]
    by_cases hj2 : j = 0
    · rw [if_pos hj2]
      subst hj2
      simp [enc, KTM.init, hc0, E0, hj1]
    · rw [if_neg hj2]
      simp only [enc, KTM.init, E0]
      congr 1
      · funext k
        symm
        simp only [decide_eq_false_iff_not]
        omega
      · symm
        simp only [decide_eq_false_iff_not]
        exact hj1

/-! ## The simulation theorem -/

/-- After `s` steps every head of `K` lies in `[−s, s]`. -/
theorem head_bound (x : List Bool) :
    ∀ (s : ℕ) (k : ι), -(s : ℤ) ≤ (K.run (K.init x) s).head k ∧ (K.run (K.init x) s).head k ≤ s
  | 0, k => by simp [KTM.run_zero, KTM.init]
  | s + 1, k => by
    rw [KTM.run_succ]
    obtain ⟨h1, h2⟩ := head_bound x s k
    have hm : ∀ m : Dir, -1 ≤ m.shift ∧ m.shift ≤ 1 := by
      intro m; cases m <;> simp only [Dir.shift] <;> omega
    have := hm ((K.δ (K.run (K.init x) s).q (K.read (K.run (K.init x) s))).2.2 k)
    simp only [KTM.step]
    push_cast
    omega

/-- After `s` steps every tape of `K` is blank left of `−s` and from `n + s` on. -/
theorem tape_out (x : List Bool) :
    ∀ (s : ℕ) (k : ι) (j : ℤ), (j < -(s : ℤ) ∨ (x.length : ℤ) + s ≤ j) →
      (K.run (K.init x) s).tape k j = K.blank
  | 0, k, j, hj => by
    simp only [KTM.run_zero, KTM.init]
    split_ifs with hk
    · simp only [KTM.inputTape]
      rw [if_neg (by push_cast at hj; omega)]
    · rfl
  | s + 1, k, j, hj => by
    rw [KTM.run_succ]
    simp only [KTM.step]
    have := head_bound K x s k
    rw [Function.update_of_ne (by push_cast at hj; omega)]
    exact tape_out x s k j (by push_cast at hj; omega)

/-- Steps taken by the first `s` rounds when the region starts as `[−1, R0]`. -/
def roundTime (R0 : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => roundTime R0 s + (2 * (R0 + 1 + 2 * s) + 3)

omit [Fintype ι] [DecidableEq ι] in
theorem roundTime_eq (R0 : ℕ) : ∀ s, roundTime R0 s = 2 * s * s + (2 * R0 + 3) * s
  | 0 => rfl
  | s + 1 => by rw [roundTime, roundTime_eq R0 s]; ring

/-- **The rounds.**  Before `K` halts, round `s` starts with region `[−1 − s, max(n,1) + s]`. -/
theorem rounds (x : List Bool) (t : ℕ) (hF : ∀ s < t, ¬ K.Halting (K.run (K.init x) s).q) :
    ∀ s ≤ t, Segment (machine K) (pcfg K (K.init x) (-1) ((max x.length 1 : ℕ) : ℤ))
      (pcfg K (K.run (K.init x) s) (-1 - s) (((max x.length 1 : ℕ) : ℤ) + s))
      (roundTime (max x.length 1) s)
  | 0, _ => by
    simp only [Nat.cast_zero, sub_zero, add_zero]
    exact Segment.zero _ _
  | s + 1, hs => by
    have ih := rounds x t hF s (by omega)
    have hR1 : 1 ≤ max x.length 1 := le_max_right _ _
    have hr := round K (K.run (K.init x) s) (-1 - s) (((max x.length 1 : ℕ) : ℤ) + s)
      (fun k => by
        have := head_bound K x s k
        constructor <;> omega) (hF s (by omega))
    rw [← KTM.run_succ] at hr
    refine seg_cast _ (Segment.append ih hr) ?_ ?_
    · congr 1; push_cast; ring
    · rw [roundTime]
      congr 1
      have h0 := Int.toNat_of_nonneg
        (show (0 : ℤ) ≤ ((max x.length 1 : ℕ) : ℤ) + s - (-1 - s) by omega)
      omega

/-- **Simulation theorem.**  If `K` first halts on `x` at time `t`, the simulator first halts at a
time `T ≤ 2t² + (2n + 7)t + 3n + 6`, accepts iff `K` accepts, and shows every output `K` shows. -/
theorem simulate {x : List Bool} {t : ℕ} (hF : K.FirstHalt x t) :
    ∃ T ≤ 2 * t * t + (2 * x.length + 7) * t + 3 * x.length + 6,
      (machine K).FirstHalt x T ∧
      (((machine K).run ((machine K).init x) T).q = .acc ↔ (K.run (K.init x) t).q = K.qacc) ∧
      ∀ y, K.Shows (K.run (K.init x) t) y →
        (machine K).Shows ((machine K).run ((machine K).init x) T) y := by
  have hR1 : 1 ≤ max x.length 1 := le_max_right _ _
  have hRn : max x.length 1 ≤ x.length + 1 := by omega
  have hi := init_phase K x
  have hr := rounds K x t hF.2 t le_rfl
  have hreg : ∀ k, (-1 - (t : ℤ)) < (K.run (K.init x) t).head k ∧
      (K.run (K.init x) t).head k < ((max x.length 1 : ℕ) : ℤ) + t := by
    intro k
    have := head_bound K x t k
    constructor <;> omega
  have hf := finish K (K.run (K.init x) t) (-1 - t) (((max x.length 1 : ℕ) : ℤ) + t) hreg hF.1
  have hseg := Segment.append hi (Segment.append hr hf)
  have htn : ((((max x.length 1 : ℕ) : ℤ) + t - (-1 - t)).toNat) = max x.length 1 + 1 + 2 * t := by
    have := Int.toNat_of_nonneg
      (show (0 : ℤ) ≤ ((max x.length 1 : ℕ) : ℤ) + t - (-1 - t) by omega)
    omega
  refine ⟨_, ?_, ⟨?_, fun j hj => hseg.2 j hj⟩, ?_, ?_⟩
  · rw [htn, roundTime_eq]
    have hm : (2 * max x.length 1 + 3) * t ≤ (2 * x.length + 5) * t :=
      Nat.mul_le_mul_right t (by omega)
    nlinarith [hm]
  · rw [hseg.1]
    by_cases hq : (K.run (K.init x) t).q = K.qacc
    · left; simp only [hq, if_true]; rfl
    · right; simp only [hq, if_false]; rfl
  · rw [hseg.1]
    by_cases hq : (K.run (K.init x) t).q = K.qacc <;> simp [hq]
  · intro y hy
    rw [hseg.1]
    obtain ⟨hy1, hy2⟩ := hy
    have hout : ∀ k (j : ℤ), ((max x.length 1 : ℕ) : ℤ) + t < j →
        (K.run (K.init x) t).tape k j = K.blank :=
      fun k j hj => tape_out K x t k j (Or.inr (by omega))
    constructor
    · intro i hi
      have hiR : (i : ℤ) ≤ ((max x.length 1 : ℕ) : ℤ) + t := by
        by_contra hcon
        have := hout K.io i (by omega)
        rw [hy1 i hi] at this
        exact K.inp_ne_blank _ this
      dsimp only
      rw [if_pos ⟨by omega, hiR⟩]
      show clean K _ = inpCell K _
      simp only [clean, enc, inpCell]
      congr 1
      funext k
      split_ifs with hk
      · subst hk; exact hy1 i hi
      · rfl
    · dsimp only
      by_cases hyR : (y.length : ℤ) ≤ ((max x.length 1 : ℕ) : ℤ) + t
      · rw [if_pos ⟨by omega, hyR⟩]
        show clean K _ = blankCell K
        simp only [clean, enc, blankCell]
        congr 1
        funext k
        split_ifs with hk
        · subst hk; exact hy2
        · rfl
      · rw [if_neg (by omega)]
        show enc K _ _ _ _ _ = blankCell K
        simp only [enc, blankCell]
        congr 1
        · funext k; exact hout k _ (by omega)
        · funext k
          have := hreg k
          simp only [decide_eq_false_iff_not]
          omega
        · simp only [decide_eq_false_iff_not]
          omega

end Sim

/-! ## Machines with one tape -/

/-- An `MTM` as a machine with one tape. -/
def ofMTM (M : MTM) : KTM (Fin 1) where
  Q := M.Q
  Γ := M.Γ
  blank := M.blank
  inp := M.inp
  inp_inj := M.inp_inj
  inp_ne_blank := M.inp_ne_blank
  δ q r := ((M.δ q (r 0)).1, fun _ => (M.δ q (r 0)).2.1, fun _ => (M.δ q (r 0)).2.2.toDir)
  io := 0
  q0 := M.q0
  qacc := M.qacc
  qrej := M.qrej

/-- `ofMTM M` has the runs of `M`. -/
theorem ofMTM_run (M : MTM) (x : List Bool) : ∀ t : ℕ,
    (ofMTM M).run ((ofMTM M).init x) t =
      ⟨fun _ => (M.run (M.init x) t).tape, fun _ => (M.run (M.init x) t).head,
        (M.run (M.init x) t).q⟩
  | 0 => by
    simp only [KTM.run_zero, MTM.run_zero, KTM.init, MTM.init]
    congr 1
    funext i
    rw [if_pos (Subsingleton.elim _ _)]
    rfl
  | t + 1 => by
    rw [KTM.run_succ, ofMTM_run M x t, MTM.run_succ]
    simp only [KTM.step, MTM.step]
    congr 1
    funext i
    exact congrArg _ (Mv.toDir_shift _)

theorem ofMTM_firstHalt (M : MTM) (x : List Bool) (t : ℕ) :
    (ofMTM M).FirstHalt x t ↔ M.FirstHalt x t := by
  simp only [KTM.FirstHalt, MTM.FirstHalt, ofMTM_run]
  rfl

theorem ofMTM_accepts (M : MTM) (x : List Bool) : (ofMTM M).Accepts x ↔ M.Accepts x := by
  simp only [KTM.Accepts, MTM.Accepts, ofMTM_firstHalt, ofMTM_run]
  rfl

theorem ofMTM_shows (M : MTM) (x : List Bool) (t : ℕ) (y : List Bool) :
    (ofMTM M).Shows ((ofMTM M).run ((ofMTM M).init x) t) y ↔ M.Shows (M.run (M.init x) t) y := by
  simp only [KTM.Shows, MTM.Shows, ofMTM_run]
  rfl

/-! ## The classes -/

/-- The simulator's time bound is a polynomial in the input length. -/
theorem sim_bound (p : Polynomial ℕ) (n t : ℕ) (ht : t ≤ p.eval n) :
    2 * t * t + (2 * n + 7) * t + 3 * n + 6 ≤
      (2 * p * p + (2 * Polynomial.X + 7) * p + 3 * Polynomial.X + 6 : Polynomial ℕ).eval n := by
  have h1 : t * t ≤ p.eval n * p.eval n := Nat.mul_le_mul ht ht
  have h2 : (2 * n + 7) * t ≤ (2 * n + 7) * p.eval n := Nat.mul_le_mul_left _ ht
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
  nlinarith [h1, h2]

/-- **Multitape machines in polynomial time decide only `P_TM` languages.** -/
theorem P_multi_subset_P_TM : P_multi ⊆ P_TM := by
  rintro L ⟨k, K, p, hK⟩
  apply P_Turing_subset_P_TM
  obtain ⟨c, e, hc, he, hq⟩ :=
    poly_le_cmax (2 * p * p + (2 * Polynomial.X + 7) * p + 3 * Polynomial.X + 6)
  refine ⟨Sim.machine K, c, e, hc, he, fun x => ?_, fun x => ?_⟩
  · obtain ⟨t, ht, hF⟩ := (hK x).1
    obtain ⟨T, hT, hFS, -, -⟩ := Sim.simulate K hF
    exact ⟨T, le_trans hT (le_trans (sim_bound p x.length t ht) (hq x.length)), hFS⟩
  · obtain ⟨t, ht, hF⟩ := (hK x).1
    obtain ⟨T, hT, hFS, hacc, -⟩ := Sim.simulate K hF
    rw [MTM.accepts_iff_of_firstHalt _ hFS, ← (hK x).2, K.accepts_iff_of_firstHalt hF]
    exact hacc

/-- **Every `P_TM` language is decided in polynomial time by a machine with one tape.** -/
theorem P_TM_subset_P_multi : P_TM ⊆ P_multi := by
  intro L hL
  obtain ⟨M, c, e, -, -, hT, hA⟩ := P_TM_subset_P_Turing hL
  refine ⟨1, ofMTM M, Polynomial.C c * (Polynomial.X + 1) ^ e, fun x => ⟨?_, ?_⟩⟩
  · obtain ⟨t, ht, hF⟩ := hT x
    exact ⟨t, le_trans ht (cmax_le_poly c e x.length), (ofMTM_firstHalt M x t).2 hF⟩
  · rw [ofMTM_accepts]
    exact hA x

/-- **Single-tape/multitape correspondence for decision**: the languages decided in polynomial
time by machines with finitely many tapes are exactly `P_TM`. -/
theorem P_multi_eq_P_TM : P_multi = P_TM :=
  Set.Subset.antisymm P_multi_subset_P_TM P_TM_subset_P_multi

/-- **Single-tape/multitape correspondence for functions**: the functions computed in polynomial
time by machines with finitely many tapes are exactly `PartIIUniform.FP`. -/
theorem FP_multi_iff_FP (f : List Bool → List Bool) : FP_multi f ↔ PartIIUniform.FP f := by
  constructor
  · rintro ⟨k, K, p, hK⟩
    refine ⟨Sim.machine K, 2 * p * p + (2 * Polynomial.X + 7) * p + 3 * Polynomial.X + 6,
      fun x => ?_⟩
    obtain ⟨t, ht, hF, hS⟩ := hK x
    obtain ⟨T, hT, hFS, -, hSh⟩ := Sim.simulate K hF
    exact ⟨T, le_trans hT (sim_bound p x.length t ht), hFS, hSh _ hS⟩
  · rintro ⟨M, p, hM⟩
    refine ⟨1, ofMTM M, p, fun x => ?_⟩
    obtain ⟨t, ht, hF, hS⟩ := hM x
    exact ⟨t, ht, (ofMTM_firstHalt M x t).2 hF, (ofMTM_shows M x t _).2 hS⟩

end PVNP.MultiTape
