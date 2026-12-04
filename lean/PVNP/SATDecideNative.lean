import PVNP.SATSearchNative
import PVNP.CookLevinUniform

/-!
# Native decision from search for dense CNF-SAT on the manuscript machine `MTM`

`SATSearchNative.SAT_search_native` builds witnesses from a decider.  This file proves the
reverse implication on the same machine model: from any `MTM` that computes, in polynomial time,
a satisfying assignment of every satisfiable dense CNF code, it builds an actual `MTM` that
decides `SATV.SAT_dense` in polynomial time.

## The machine

Every cell carries a symbol of the witness machine `M` and a check record `XC`: the input bit,
an origin mark, a witness cursor and a slot marker.

1. **Origin.**  Mark cell `0`.
2. **Witness.**  Run `M` on the first track.  The check records keep the input `x`, and a side
   flag in the control state records on which side of the origin the head is.  When `M` halts,
   walk back to the origin.  The first track now shows `y = f x` in the `MTM.Shows` convention.
3. **Check.**  Evaluate `chkFrom y x 0 false true` slot by slot.  The cursor marks the witness
   bit `y_j` of the current clause position and the marker marks the third cell of the current
   slot.  For each slot the machine reads `y_j` under the cursor, reads `(p, q, e)` at the slot,
   moves the cursor to `j + 1` (or back to cell `0` at the end of a clause, after checking that
   `j + 1 = |y|` and that the clause is satisfied), and moves the marker to the next slot.

Every step is a transition of one finite-state machine with a finite alphabet: reading the
witness, comparing it with the input and moving the marks are all charged.

## Results

* `decide_run`: on every input the machine halts within `2·t + |x|·(2|x| + 2) + 7` steps, where
  `t` is the running time of `M`, and accepts iff `chkFrom y x 0 false true` for the output `y`.
* `decides`: if `M` computes `f` within `p`, the machine halts within
  `2·p(|x|) + |x|·(2|x| + 2) + 7` steps and accepts iff `chkFrom (f x) x 0 false true`.
* `SAT_dense_mem_P_TM_of_search`: if `f ∈ FP` and `chkFrom (f x) x 0 false true` holds for every
  `x ∈ SAT_dense`, then `SAT_dense ∈ P_TM`.
* `P_eq_NP_iff_SAT_search`: `P_TM = NP_TM` iff some `FP` function constructs, for every
  satisfiable dense CNF code, a satisfying assignment no longer than the input.
* `P_ne_NP_iff_no_SAT_search`: the search reading of I-2 is exactly `P_TM ≠ NP_TM`.
* `P_ne_NP_of_no_unique_search`: the unique-witness reading (no `FP` function finds the witness of
  every uniquely satisfiable code) implies `P_TM ≠ NP_TM`; the converse is not claimed.
-/

namespace PVNP.SATDecideNative

open PVNP.PartIITuring PVNP.PartIITuring.MTM PVNP.Discrete PVNP.Discrete.SATV
open Composition

/-! ## Tracks and control states -/

/-- The check record of a cell. -/
structure XC where
  /-- the input bit (`none` outside the input) -/
  xb : Option Bool
  /-- origin mark (cell `0`) -/
  org : Bool
  /-- the witness cursor -/
  cur : Bool
  /-- the slot marker, on the third cell of the current slot -/
  slot : Bool
  deriving DecidableEq, Fintype

/-- Check record of a blank cell. -/
def XC.blank : XC := ⟨none, false, false, false⟩

/-- Check record of an input cell. -/
def XC.inp (b : Bool) : XC := ⟨some b, false, false, false⟩

/-- Control states. -/
inductive St (MQ : Type) where
  | mark | enter
  | sim (q : MQ) (left : Bool)
  | seekL | seekR | vEnter
  | v0 | v1 | v2
  | toCur (fl : Bool)
  | toMk (fl y : Bool)
  | rdQ (fl y e : Bool)
  | rdP (fl y e q : Bool)
  | toCur2 (e fl : Bool)
  | atNext (e fl : Bool)
  | toOrg
  | toMk2 (fl atB : Bool)
  | adv1 (fl atB : Bool)
  | adv2 (fl : Bool)
  | adv3 (fl : Bool)
  | acc | rej
  deriving DecidableEq, Fintype

variable (M : MTM)

/-- The witness bit shown by a symbol of `M`. -/
def dec (a : M.Γ) : Option Bool :=
  if a = M.inp true then some true else if a = M.inp false then some false else none

theorem dec_inp (b : Bool) : dec M (M.inp b) = some b := by
  cases b
  · have h : M.inp false ≠ M.inp true := fun h => Bool.noConfusion (M.inp_inj h)
    simp [dec, h]
  · simp [dec]

theorem dec_blank : dec M M.blank = none := by
  have h1 : M.blank ≠ M.inp true := fun h => M.inp_ne_blank true h.symm
  have h2 : M.blank ≠ M.inp false := fun h => M.inp_ne_blank false h.symm
  simp [dec, h1, h2]

/-- Cell symbols. -/
abbrev Sym := M.Γ × XC

/-- The transition function. -/
def delta : St M.Q → Sym M → St M.Q × Sym M × Mv
  | .mark, c => (.enter, (c.1, { c.2 with org := true }), .R)
  | .enter, c => (.sim M.q0 false, c, .L)
  | .sim q s, c =>
    if q = M.qacc ∨ q = M.qrej then
      if c.2.org then (.vEnter, c, .R) else if s then (.seekR, c, .R) else (.seekL, c, .L)
    else
      (.sim (M.δ q c.1).1 (if c.2.org then decide ((M.δ q c.1).2.2 = .L) else s),
        ((M.δ q c.1).2.1, c.2), (M.δ q c.1).2.2)
  | .seekL, c => if c.2.org then (.vEnter, c, .R) else (.seekL, c, .L)
  | .seekR, c => if c.2.org then (.vEnter, c, .R) else (.seekR, c, .R)
  | .vEnter, c => (.v0, c, .L)
  | .v0, c => if c.2.xb = none then (.acc, c, .R) else (.v1, (c.1, { c.2 with cur := true }), .R)
  | .v1, c => if c.2.xb = none then (.rej, c, .R) else (.v2, c, .R)
  | .v2, c =>
    if c.2.xb = none then (.rej, c, .R) else (.toCur false, (c.1, { c.2 with slot := true }), .L)
  | .toCur fl, c =>
    if c.2.cur then
      match dec M c.1 with
      | none => (.rej, c, .R)
      | some y => (.toMk fl y, c, .R)
    else (.toCur fl, c, .L)
  | .toMk fl y, c =>
    if c.2.slot then (.rdQ fl y (c.2.xb.getD false), c, .L) else (.toMk fl y, c, .R)
  | .rdQ fl y e, c => (.rdP fl y e (c.2.xb.getD false), c, .L)
  | .rdP fl y e q, c =>
    if c.2.cur then
      (.atNext e (fl || lit (c.2.xb.getD false) q y), (c.1, { c.2 with cur := false }), .R)
    else (.toCur2 e (fl || lit (c.2.xb.getD false) q y), c, .L)
  | .toCur2 e fl, c =>
    if c.2.cur then (.atNext e fl, (c.1, { c.2 with cur := false }), .R)
    else (.toCur2 e fl, c, .L)
  | .atNext e fl, c =>
    if e then
      (if dec M c.1 = none ∧ fl = true then (.toOrg, c, .L) else (.rej, c, .R))
    else (.toMk2 fl false, (c.1, { c.2 with cur := true }), .R)
  | .toOrg, c =>
    if c.2.org then (.toMk2 false true, (c.1, { c.2 with cur := true }), .R)
    else (.toOrg, c, .L)
  | .toMk2 fl atB, c =>
    if c.2.slot then (.adv1 fl atB, (c.1, { c.2 with slot := false }), .R)
    else (.toMk2 fl atB, c, .R)
  | .adv1 fl atB, c =>
    if c.2.xb = none then ((if atB then .acc else .rej), c, .R) else (.adv2 fl, c, .R)
  | .adv2 fl, c => if c.2.xb = none then (.rej, c, .R) else (.adv3 fl, c, .R)
  | .adv3 fl, c =>
    if c.2.xb = none then (.rej, c, .R) else (.toCur fl, (c.1, { c.2 with slot := true }), .L)
  | .acc, c => (.acc, c, .R)
  | .rej, c => (.rej, c, .R)

/-- **The decider**: an actual `MTM` with finite control and finite tape alphabet. -/
def machine : MTM where
  Q := St M.Q
  Γ := Sym M
  blank := (M.blank, XC.blank)
  inp b := (M.inp b, XC.inp b)
  inp_inj := fun _ _ h => M.inp_inj (congrArg Prod.fst h)
  inp_ne_blank := fun b h => M.inp_ne_blank b (congrArg Prod.fst h)
  δ := delta M
  q0 := .mark
  qacc := .acc
  qrej := .rej

theorem halting_iff (q : (machine M).Q) : (machine M).Halting q ↔ q = .acc ∨ q = .rej :=
  Iff.rfl

/-! ## Tapes -/

/-- The input bit of cell `i`. -/
def xbit (x : List Bool) (i : ℤ) : Option Bool :=
  if 0 ≤ i ∧ i < x.length then some (x.getD i.toNat false) else none

/-- Check track: the input bits, the origin mark, the cursor at `cj` and the marker at `mm`. -/
def xt (x : List Bool) (cj mm : Option ℤ) (i : ℤ) : XC :=
  ⟨xbit x i, decide (i = 0), decide (cj = some i), decide (mm = some i)⟩

/-- A tape of the decider: `T` on the first track and the check track. -/
def tp (T : ℤ → M.Γ) (x : List Bool) (cj mm : Option ℤ) (i : ℤ) : Sym M := (T i, xt x cj mm i)

@[simp] theorem xt_xb (x : List Bool) (cj mm : Option ℤ) (i : ℤ) :
    (xt x cj mm i).xb = xbit x i := rfl
@[simp] theorem xt_org (x : List Bool) (cj mm : Option ℤ) (i : ℤ) :
    (xt x cj mm i).org = decide (i = 0) := rfl
@[simp] theorem xt_cur (x : List Bool) (cj mm : Option ℤ) (i : ℤ) :
    (xt x cj mm i).cur = decide (cj = some i) := rfl
@[simp] theorem xt_slot (x : List Bool) (cj mm : Option ℤ) (i : ℤ) :
    (xt x cj mm i).slot = decide (mm = some i) := rfl

theorem xbit_in (x : List Bool) (i : ℕ) (hi : i < x.length) :
    xbit x i = some (x.getD i false) := by
  simp [xbit, hi]

theorem xbit_out (x : List Bool) (i : ℤ) (hi : i < 0 ∨ x.length ≤ i) : xbit x i = none := by
  simp only [xbit]
  rw [if_neg (by omega)]

theorem tp_update (T : ℤ → M.Γ) (x : List Bool) (cj mm : Option ℤ) (h : ℤ) (a : M.Γ) :
    Function.update (tp M T x cj mm) h (a, xt x cj mm h) = tp M (Function.update T h a) x cj mm := by
  funext i
  by_cases hi : i = h
  · subst hi; simp [tp]
  · simp [tp, Function.update_of_ne hi]

/-- Placing the cursor on a tape without one. -/
theorem tp_setCur (T : ℤ → M.Γ) (x : List Bool) (mm : Option ℤ) (h : ℤ) :
    Function.update (tp M T x none mm) h (T h, { xt x none mm h with cur := true }) =
      tp M T x (some h) mm := by
  funext i
  by_cases hi : i = h
  · subst hi; simp [tp, xt]
  · rw [Function.update_of_ne hi]
    simp [tp, xt, Ne.symm hi]

/-- Removing the cursor. -/
theorem tp_clearCur (T : ℤ → M.Γ) (x : List Bool) (mm : Option ℤ) (h : ℤ) :
    Function.update (tp M T x (some h) mm) h (T h, { xt x (some h) mm h with cur := false }) =
      tp M T x none mm := by
  funext i
  by_cases hi : i = h
  · subst hi; simp [tp, xt]
  · rw [Function.update_of_ne hi]
    simp [tp, xt, Ne.symm hi]

/-- Placing the marker on a tape without one. -/
theorem tp_setSlot (T : ℤ → M.Γ) (x : List Bool) (cj : Option ℤ) (h : ℤ) :
    Function.update (tp M T x cj none) h (T h, { xt x cj none h with slot := true }) =
      tp M T x cj (some h) := by
  funext i
  by_cases hi : i = h
  · subst hi; simp [tp, xt]
  · rw [Function.update_of_ne hi]
    simp [tp, xt, Ne.symm hi]

/-- Removing the marker. -/
theorem tp_clearSlot (T : ℤ → M.Γ) (x : List Bool) (cj : Option ℤ) (h : ℤ) :
    Function.update (tp M T x cj (some h)) h (T h, { xt x cj (some h) h with slot := false }) =
      tp M T x cj none := by
  funext i
  by_cases hi : i = h
  · subst hi; simp [tp, xt]
  · rw [Function.update_of_ne hi]
    simp [tp, xt, Ne.symm hi]

theorem machine_halting_iff (q : (machine M).Q) :
    (machine M).Halting q ↔ q = .acc ∨ q = .rej := Iff.rfl

/-! ## Running the witness machine -/

section Sim

variable (x : List Bool)

/-- Configuration while `M` runs: `M`'s configuration on the first track, the input and the
origin mark on the check track, and the side flag in the control state. -/
def simCfg (c : M.Cfg) (s : Bool) : (machine M).Cfg := ⟨tp M c.tape x none none, c.head, .sim c.q s⟩

theorem sim_step (c : M.Cfg) (s : Bool) (hn : ¬ M.Halting c.q) :
    (machine M).step (simCfg M x c s) =
      simCfg M x (M.step c) (nextSide c.head (M.δ c.q (c.tape c.head)).2.2 s) := by
  have h : ¬ (c.q = M.qacc ∨ c.q = M.qrej) := hn
  have hd : (machine M).δ (.sim c.q s) (tp M c.tape x none none c.head) =
      (.sim (M.δ c.q (c.tape c.head)).1 (nextSide c.head (M.δ c.q (c.tape c.head)).2.2 s),
        ((M.δ c.q (c.tape c.head)).2.1, xt x none none c.head), (M.δ c.q (c.tape c.head)).2.2) := by
    simp only [machine, delta, tp, if_neg h, xt_org, nextSide]
  rw [simCfg, step_eq (machine M) hd, tp_update]
  rfl

/-- **The witness machine runs unchanged on the first track**, and the side flag is correct. -/
theorem sim_segment {B : ℕ} (h : M.FirstHalt x B) :
    ∀ t ≤ B, ∃ s, Segment (machine M) (simCfg M x (M.init x) false)
        (simCfg M x (M.run (M.init x) t) s) t ∧ SideOK (M.run (M.init x) t).head s
  | 0, _ => ⟨false, Segment.zero _ _, by simp [SideOK, MTM.init, MTM.run]⟩
  | t + 1, ht => by
    obtain ⟨s, hs, hside⟩ := sim_segment h t (by omega)
    let c := M.run (M.init x) t
    let s' := nextSide c.head (M.δ c.q (c.tape c.head)).2.2 s
    have hstep : Segment (machine M) (simCfg M x c s) (simCfg M x (M.step c) s') 1 :=
      Segment.one (sim_step M x c s (h.2 t (by omega))) (by simp [simCfg, machine_halting_iff])
    refine ⟨s', ?_, ?_⟩
    · rw [MTM.run_succ]
      exact Segment.append hs hstep
    · rw [MTM.run_succ]
      exact nextSide_ok c.head _ s hside

theorem machine_inputTape (i : ℤ) :
    (machine M).inputTape x i = (M.inputTape x i, ⟨xbit x i, false, false, false⟩) := by
  unfold MTM.inputTape xbit
  split_ifs <;> rfl

/-- **Marking the origin**: two transitions. -/
theorem init_segment :
    Segment (machine M) ((machine M).init x) (simCfg M x (M.init x) false) 2 := by
  have h1 : (machine M).δ .mark ((machine M).inputTape x 0) =
      (.enter, (M.inputTape x 0, xt x none none 0), .R) := by
    rw [machine_inputTape]
    simp [machine, delta, xt]
  have hT : Function.update ((machine M).inputTape x) 0 (M.inputTape x 0, xt x none none 0) =
      tp M (M.inputTape x) x none none := by
    funext i
    by_cases hi : i = 0
    · subst hi; simp [tp]
    · rw [Function.update_of_ne hi, machine_inputTape]
      simp [tp, xt, hi]
  have s1 := seg_step (machine M) (T := (machine M).inputTape x) (h := 0) h1
    (by simp [machine_halting_iff])
  rw [hT] at s1
  have h2 : (machine M).δ .enter (tp M (M.inputTape x) x none none (0 + Mv.R.shift)) =
      (.sim M.q0 false, tp M (M.inputTape x) x none none (0 + Mv.R.shift), .L) := by
    simp [machine, delta]
  have s2 := seg_keep (machine M) h2 (by simp [machine_halting_iff])
  refine seg_cast (machine M) (Segment.append s1 s2) ?_ rfl
  simp [simCfg, MTM.init, Mv.shift]

/-- **Back to the origin** after `M` halts: at most `|h| + 2` transitions, where `h` is the head
position. -/
theorem seek_segment (c : M.Cfg) (s : Bool) (hh : M.Halting c.q) (hside : SideOK c.head s) :
    ∃ k ≤ c.head.natAbs + 2,
      Segment (machine M) (simCfg M x c s) ⟨tp M c.tape x none none, 0, .v0⟩ k := by
  have hH : c.q = M.qacc ∨ c.q = M.qrej := hh
  set T := tp M c.tape x none none with hTdef
  have hnh : ∀ q : St M.Q, q ≠ .acc → q ≠ .rej → ¬ (machine M).Halting q := by
    intro q h1 h2 h
    rcases h with h | h
    · exact h1 h
    · exact h2 h
  -- the final bounce: from the origin in a state that sees the mark
  have bounce : ∀ q : St M.Q, (machine M).δ q (T 0) = (.vEnter, T 0, .R) → q ≠ .acc → q ≠ .rej →
      Segment (machine M) ⟨T, 0, q⟩ ⟨T, 0, .v0⟩ 2 := by
    intro q hq h1 h2
    have s1 := seg_keep (machine M) (T := T) (h := 0) hq (hnh q h1 h2)
    have h3 : (machine M).δ .vEnter (T (0 + Mv.R.shift)) =
        (.v0, T (0 + Mv.R.shift), .L) := by simp [machine, delta]
    have s2 := seg_keep (machine M) h3 (hnh _ (by simp) (by simp))
    exact seg_cast (machine M) (Segment.append s1 s2) (by simp [Mv.shift]) rfl
  rcases lt_trichotomy c.head 0 with hneg | hzero | hpos
  · -- left of the origin: walk right
    have hs : s = true := by have := hside (by omega); simpa [hneg] using this
    have h1 : (machine M).δ (.sim c.q s) (T c.head) = (.seekR, T c.head, .R) := by
      simp [hTdef, machine, delta, hH, tp, show c.head ≠ 0 by omega, hs]
    have s1 := seg_keep (machine M) h1 (hnh _ (by simp) (by simp))
    have s2 := walkR (machine M) .seekR (hnh _ (by simp) (by simp)) T (c.head.natAbs - 1)
      (c.head + Mv.R.shift) (fun j hj => by
        have hne : c.head + Mv.R.shift + j ≠ 0 := by simp [Mv.shift]; omega
        simp [hTdef, machine, delta, tp, hne])
    have he : c.head + Mv.R.shift + ((c.head.natAbs - 1 : ℕ) : ℤ) = 0 := by
      simp [Mv.shift]; omega
    rw [he] at s2
    have s3 := bounce .seekR (by simp [hTdef, machine, delta, tp]) (by simp) (by simp)
    refine ⟨1 + (c.head.natAbs - 1) + 2, by omega, ?_⟩
    exact Segment.append (Segment.append s1 s2) s3
  · -- at the origin
    have h1 : (machine M).δ (.sim c.q s) (T c.head) = (.vEnter, T c.head, .R) := by
      simp [hTdef, machine, delta, hH, tp, hzero]
    rw [hzero] at h1
    refine ⟨2, by omega, ?_⟩
    have := bounce (.sim c.q s) h1 (by simp) (by simp)
    simpa [simCfg, hTdef, hzero] using this
  · -- right of the origin: walk left
    have hs : s = false := by have := hside (by omega); simpa [show ¬ c.head < 0 by omega] using this
    have h1 : (machine M).δ (.sim c.q s) (T c.head) = (.seekL, T c.head, .L) := by
      simp [hTdef, machine, delta, hH, tp, show c.head ≠ 0 by omega, hs]
    have s1 := seg_keep (machine M) h1 (hnh _ (by simp) (by simp))
    have s2 := walkL (machine M) .seekL (hnh _ (by simp) (by simp)) T (c.head.natAbs - 1)
      (c.head + Mv.L.shift) (fun j hj => by
        have hne : c.head + Mv.L.shift - j ≠ 0 := by simp [Mv.shift]; omega
        simp [hTdef, machine, delta, tp, hne])
    have he : c.head + Mv.L.shift - ((c.head.natAbs - 1 : ℕ) : ℤ) = 0 := by
      simp [Mv.shift]; omega
    rw [he] at s2
    have s3 := bounce .seekL (by simp [hTdef, machine, delta, tp]) (by simp) (by simp)
    refine ⟨1 + (c.head.natAbs - 1) + 2, by omega, ?_⟩
    exact Segment.append (Segment.append s1 s2) s3

end Sim

/-! ## Single transitions of the check phase -/

section Delta

variable {M}

theorem d_v0_nil (a : M.Γ) (r : XC) (h : r.xb = none) :
    (machine M).δ .v0 (a, r) = (.acc, (a, r), .R) := by simp [machine, delta, h]
theorem d_v0_go (a : M.Γ) (r : XC) (h : r.xb ≠ none) :
    (machine M).δ .v0 (a, r) = (.v1, (a, { r with cur := true }), .R) := by
  simp [machine, delta, h]
theorem d_v1_end (a : M.Γ) (r : XC) (h : r.xb = none) :
    (machine M).δ .v1 (a, r) = (.rej, (a, r), .R) := by simp [machine, delta, h]
theorem d_v1_go (a : M.Γ) (r : XC) (h : r.xb ≠ none) :
    (machine M).δ .v1 (a, r) = (.v2, (a, r), .R) := by simp [machine, delta, h]
theorem d_v2_end (a : M.Γ) (r : XC) (h : r.xb = none) :
    (machine M).δ .v2 (a, r) = (.rej, (a, r), .R) := by simp [machine, delta, h]
theorem d_v2_go (a : M.Γ) (r : XC) (h : r.xb ≠ none) :
    (machine M).δ .v2 (a, r) = (.toCur false, (a, { r with slot := true }), .L) := by
  simp [machine, delta, h]
theorem d_toCur_walk (fl : Bool) (a : M.Γ) (r : XC) (h : r.cur = false) :
    (machine M).δ (.toCur fl) (a, r) = (.toCur fl, (a, r), .L) := by simp [machine, delta, h]
theorem d_toCur_hit (fl y : Bool) (a : M.Γ) (r : XC) (h : r.cur = true)
    (hy : dec M a = some y) :
    (machine M).δ (.toCur fl) (a, r) = (.toMk fl y, (a, r), .R) := by
  simp [machine, delta, h, hy]
theorem d_toCur_end (fl : Bool) (a : M.Γ) (r : XC) (h : r.cur = true) (hy : dec M a = none) :
    (machine M).δ (.toCur fl) (a, r) = (.rej, (a, r), .R) := by simp [machine, delta, h, hy]
theorem d_toMk_walk (fl y : Bool) (a : M.Γ) (r : XC) (h : r.slot = false) :
    (machine M).δ (.toMk fl y) (a, r) = (.toMk fl y, (a, r), .R) := by simp [machine, delta, h]
theorem d_toMk_hit (fl y e : Bool) (a : M.Γ) (r : XC) (h : r.slot = true)
    (he : r.xb.getD false = e) :
    (machine M).δ (.toMk fl y) (a, r) = (.rdQ fl y e, (a, r), .L) := by
  simp [machine, delta, h, he]
theorem d_rdQ (fl y e q : Bool) (a : M.Γ) (r : XC) (hq : r.xb.getD false = q) :
    (machine M).δ (.rdQ fl y e) (a, r) = (.rdP fl y e q, (a, r), .L) := by
  simp [machine, delta, hq]
theorem d_rdP_hit (fl y e q p : Bool) (a : M.Γ) (r : XC) (h : r.cur = true)
    (hp : r.xb.getD false = p) :
    (machine M).δ (.rdP fl y e q) (a, r) =
      (.atNext e (fl || lit p q y), (a, { r with cur := false }), .R) := by
  simp [machine, delta, h, hp]
theorem d_rdP_walk (fl y e q p : Bool) (a : M.Γ) (r : XC) (h : r.cur = false)
    (hp : r.xb.getD false = p) :
    (machine M).δ (.rdP fl y e q) (a, r) =
      (.toCur2 e (fl || lit p q y), (a, r), .L) := by
  simp [machine, delta, h, hp]
theorem d_toCur2_walk (e fl : Bool) (a : M.Γ) (r : XC) (h : r.cur = false) :
    (machine M).δ (.toCur2 e fl) (a, r) = (.toCur2 e fl, (a, r), .L) := by
  simp [machine, delta, h]
theorem d_toCur2_hit (e fl : Bool) (a : M.Γ) (r : XC) (h : r.cur = true) :
    (machine M).δ (.toCur2 e fl) (a, r) = (.atNext e fl, (a, { r with cur := false }), .R) := by
  simp [machine, delta, h]
theorem d_atNext_false (fl : Bool) (a : M.Γ) (r : XC) :
    (machine M).δ (.atNext false fl) (a, r) = (.toMk2 fl false, (a, { r with cur := true }), .R) := by
  simp [machine, delta]
theorem d_atNext_ok (a : M.Γ) (r : XC) (h : dec M a = none) :
    (machine M).δ (.atNext true true) (a, r) = (.toOrg, (a, r), .L) := by
  simp [machine, delta, h]
theorem d_atNext_bad (fl : Bool) (a : M.Γ) (r : XC) (h : ¬ (dec M a = none ∧ fl = true)) :
    (machine M).δ (.atNext true fl) (a, r) = (.rej, (a, r), .R) := by
  simp only [machine, delta, if_true]
  rw [if_neg h]
theorem d_toOrg_walk (a : M.Γ) (r : XC) (h : r.org = false) :
    (machine M).δ .toOrg (a, r) = (.toOrg, (a, r), .L) := by simp [machine, delta, h]
theorem d_toOrg_hit (a : M.Γ) (r : XC) (h : r.org = true) :
    (machine M).δ .toOrg (a, r) = (.toMk2 false true, (a, { r with cur := true }), .R) := by
  simp [machine, delta, h]
theorem d_toMk2_walk (fl atB : Bool) (a : M.Γ) (r : XC) (h : r.slot = false) :
    (machine M).δ (.toMk2 fl atB) (a, r) = (.toMk2 fl atB, (a, r), .R) := by
  simp [machine, delta, h]
theorem d_toMk2_hit (fl atB : Bool) (a : M.Γ) (r : XC) (h : r.slot = true) :
    (machine M).δ (.toMk2 fl atB) (a, r) = (.adv1 fl atB, (a, { r with slot := false }), .R) := by
  simp [machine, delta, h]
theorem d_adv1_end (fl atB : Bool) (a : M.Γ) (r : XC) (h : r.xb = none) :
    (machine M).δ (.adv1 fl atB) (a, r) = ((if atB then .acc else .rej), (a, r), .R) := by
  simp [machine, delta, h]
theorem d_adv1_go (fl atB : Bool) (a : M.Γ) (r : XC) (h : r.xb ≠ none) :
    (machine M).δ (.adv1 fl atB) (a, r) = (.adv2 fl, (a, r), .R) := by
  simp [machine, delta, h]
theorem d_adv2_end (fl : Bool) (a : M.Γ) (r : XC) (h : r.xb = none) :
    (machine M).δ (.adv2 fl) (a, r) = (.rej, (a, r), .R) := by simp [machine, delta, h]
theorem d_adv2_go (fl : Bool) (a : M.Γ) (r : XC) (h : r.xb ≠ none) :
    (machine M).δ (.adv2 fl) (a, r) = (.adv3 fl, (a, r), .R) := by simp [machine, delta, h]
theorem d_adv3_end (fl : Bool) (a : M.Γ) (r : XC) (h : r.xb = none) :
    (machine M).δ (.adv3 fl) (a, r) = (.rej, (a, r), .R) := by simp [machine, delta, h]
theorem d_adv3_go (fl : Bool) (a : M.Γ) (r : XC) (h : r.xb ≠ none) :
    (machine M).δ (.adv3 fl) (a, r) = (.toCur fl, (a, { r with slot := true }), .L) := by
  simp [machine, delta, h]

end Delta

/-! ## The check phase -/

theorem seg_head {C : MTM} {a : C.Cfg} {T' : ℤ → C.Γ} {b b' : ℤ} {q' : C.Q} {k : ℕ}
    (h : Segment C a ⟨T', b, q'⟩ k) (hb : b = b') : Segment C a ⟨T', b', q'⟩ k := by
  subst hb; exact h

theorem nh {q : St M.Q} (h1 : q ≠ .acc) (h2 : q ≠ .rej) : ¬ (machine M).Halting q := by
  rintro (h | h)
  · exact h1 h
  · exact h2 h

theorem xbit_of (x : List Bool) (i : ℤ) (n : ℕ) (hi : i = n) (hn : n < x.length) :
    xbit x i = some (x.getD n false) := by
  subst hi; exact xbit_in x n hn

theorem tp_clearCur' (T : ℤ → M.Γ) (x : List Bool) (mm : Option ℤ) (c h : ℤ) (hh : c = h) :
    Function.update (tp M T x (some c) mm) h (T h, { xt x (some c) mm h with cur := false }) =
      tp M T x none mm := by
  subst hh; exact tp_clearCur M T x mm c

theorem tp_clearSlot' (T : ℤ → M.Γ) (x : List Bool) (cj : Option ℤ) (c h : ℤ) (hh : c = h) :
    Function.update (tp M T x cj (some c)) h (T h, { xt x cj (some c) h with slot := false }) =
      tp M T x cj none := by
  subst hh; exact tp_clearSlot M T x cj c

/-! ### The checker `chkFrom` on suffixes -/

theorem ck_drop3 (x : List Bool) (n : ℕ) (h : n + 3 ≤ x.length) :
    x.drop n = x.getD n false :: x.getD (n + 1) false :: x.getD (n + 2) false :: x.drop (n + 3) := by
  have h0 : x.drop n = x[n] :: x.drop (n + 1) := List.drop_eq_getElem_cons (by omega)
  have h1 : x.drop (n + 1) = x[n + 1] :: x.drop (n + 2) := List.drop_eq_getElem_cons (by omega)
  have h2 : x.drop (n + 2) = x[n + 2] :: x.drop (n + 3) := List.drop_eq_getElem_cons (by omega)
  rw [h0, h1, h2, List.getD_eq_getElem _ _ (by omega : n < x.length),
    List.getD_eq_getElem _ _ (by omega : n + 1 < x.length),
    List.getD_eq_getElem _ _ (by omega : n + 2 < x.length)]

theorem ck_out (x w : List Bool) (s j : ℕ) (fl a : Bool) (h : 3 * s + 3 ≤ x.length)
    (hj : w.length ≤ j) : chkFrom w (x.drop (3 * s)) j fl a = false := by
  rw [ck_drop3 x (3 * s) h]
  simp [chkFrom, show ¬ j < w.length by omega]

theorem ck_false (x w : List Bool) (s j : ℕ) (fl a : Bool) (h : 3 * s + 3 ≤ x.length)
    (hj : j < w.length) (he : x.getD (3 * s + 2) false = false) :
    chkFrom w (x.drop (3 * s)) j fl a = chkFrom w (x.drop (3 * (s + 1))) (j + 1)
      (fl || lit (x.getD (3 * s) false) (x.getD (3 * s + 1) false) (w.getD j false)) false := by
  rw [ck_drop3 x (3 * s) h, he, show 3 * (s + 1) = 3 * s + 3 by ring]
  simp [chkFrom, hj]

theorem ck_true (x w : List Bool) (s j : ℕ) (fl a : Bool) (h : 3 * s + 3 ≤ x.length)
    (hj : j < w.length) (he : x.getD (3 * s + 2) false = true) :
    chkFrom w (x.drop (3 * s)) j fl a =
      ((decide (j + 1 = w.length) &&
        (fl || lit (x.getD (3 * s) false) (x.getD (3 * s + 1) false) (w.getD j false))) &&
        chkFrom w (x.drop (3 * (s + 1))) 0 false true) := by
  rw [ck_drop3 x (3 * s) h, he, show 3 * (s + 1) = 3 * s + 3 by ring]
  simp [chkFrom, hj]

theorem ck_atB (x w : List Bool) (n j : ℕ) (fl a b : Bool) (h : n + 3 ≤ x.length) :
    chkFrom w (x.drop n) j fl a = chkFrom w (x.drop n) j fl b := by
  rw [ck_drop3 x n h]; rfl

theorem ck_nil (x w : List Bool) (n j : ℕ) (fl a : Bool) (h : x.length ≤ n) :
    chkFrom w (x.drop n) j fl a = a := by
  rw [List.drop_eq_nil_of_le h]; rfl

theorem ck_short (x w : List Bool) (n j : ℕ) (fl a : Bool)
    (h : x.length = n + 1 ∨ x.length = n + 2) : chkFrom w (x.drop n) j fl a = false := by
  have hl : (x.drop n).length = 1 ∨ (x.drop n).length = 2 := by rw [List.length_drop]; omega
  generalize x.drop n = l at hl
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp_all [chkFrom]

/-- An accepted nonempty formula code bounds the witness length: every clause ends with
`j + 1 = |w|`, so `|w|` is at most the number of slots. -/
theorem ck_len (w : List Bool) : ∀ (x : List Bool) (j : ℕ) (fl atB : Bool),
    chkFrom w x j fl atB = true → x ≠ [] → w.length ≤ j + x.length
  | [], _, _, _, _, h => absurd rfl h
  | [_], _, _, _, h, _ => by simp [chkFrom] at h
  | [_, _], _, _, _, h, _ => by simp [chkFrom] at h
  | p :: q :: e :: rest, j, fl, atB, h, _ => by
    by_cases hj : j < w.length
    · cases e
      · have h' : chkFrom w rest (j + 1) (fl || lit p q (w.getD j false)) false = true := by
          simpa [chkFrom, hj] using h
        by_cases hr : rest = []
        · subst hr; simp [chkFrom] at h'
        · have := ck_len w rest (j + 1) _ false h' hr
          simp only [List.length_cons]
          omega
      · have h' : j + 1 = w.length := by
          by_contra hne
          simp [chkFrom, hj, hne] at h
        simp only [List.length_cons]
        omega
    · simp [chkFrom, hj] at h

section Check

variable {M} {T : ℤ → M.Γ} {x y : List Bool}

/-- **One slot, up to the cursor move.**  From the loop entry for slot `s` with the cursor on
`j`, the machine reads `y_j`, reads the slot `(p, q, e)`, removes the cursor and stands on cell
`j + 1` with the new clause flag `fl || lit p q y_j`. -/
theorem reach_atNext (hT : ∀ i : ℕ, i < y.length → T i = M.inp (y.getD i false))
    (s j : ℕ) (fl : Bool) (hj : j ≤ s) (hjy : j < y.length) (hx : 3 * s + 3 ≤ x.length) :
    ∃ k ≤ 9 * s + 6, Segment (machine M)
      ⟨tp M T x (some (j : ℤ)) (some (3 * (s : ℤ) + 2)), 3 * (s : ℤ) + 1, .toCur fl⟩
      ⟨tp M T x none (some (3 * (s : ℤ) + 2)), (j : ℤ) + 1,
        .atNext (x.getD (3 * s + 2) false)
          (fl || lit (x.getD (3 * s) false) (x.getD (3 * s + 1) false) (y.getD j false))⟩ k := by
  set X := tp M T x (some (j : ℤ)) (some (3 * (s : ℤ) + 2)) with hX
  set yj := y.getD j false with hyj
  set p := x.getD (3 * s) false with hp
  set q := x.getD (3 * s + 1) false with hq
  set e := x.getD (3 * s + 2) false with he
  -- walk left to the cursor and read the witness bit
  have sA1 := walkL (machine M) (.toCur fl) (nh M (by simp) (by simp)) X (3 * s + 1 - j)
    (3 * (s : ℤ) + 1) (fun i hi => d_toCur_walk fl _ _ (by
      simp only [xt_cur, decide_eq_false_iff_not, Option.some.injEq]; omega))
  have sA1' := seg_head sA1 (show 3 * (s : ℤ) + 1 - ((3 * s + 1 - j : ℕ) : ℤ) = j by omega)
  have hdA : (machine M).δ (.toCur fl) (X j) = (.toMk fl yj, X j, .R) :=
    d_toCur_hit fl yj _ _ (by simp) (by rw [hT j hjy, dec_inp])
  have sA2 := seg_head (seg_keep (machine M) hdA (nh M (by simp) (by simp)))
    (show (j : ℤ) + Mv.R.shift = j + 1 by simp [Mv.shift])
  -- walk right to the marker and read the slot
  have sB1 := walkR (machine M) (.toMk fl yj) (nh M (by simp) (by simp)) X (3 * s + 1 - j)
    ((j : ℤ) + 1) (fun i hi => d_toMk_walk fl yj _ _ (by
      simp only [xt_slot, decide_eq_false_iff_not, Option.some.injEq]; omega))
  have sB1' := seg_head sB1
    (show (j : ℤ) + 1 + ((3 * s + 1 - j : ℕ) : ℤ) = 3 * s + 2 by omega)
  have hdB : (machine M).δ (.toMk fl yj) (X (3 * s + 2)) = (.rdQ fl yj e, X (3 * s + 2), .L) :=
    d_toMk_hit fl yj e _ _ (by simp) (by
      simp only [xt_xb]
      rw [xbit_of x _ (3 * s + 2) (by push_cast; ring) (by omega)]; rfl)
  have sB2 := seg_head (seg_keep (machine M) hdB (nh M (by simp) (by simp)))
    (show 3 * (s : ℤ) + 2 + Mv.L.shift = 3 * s + 1 by simp [Mv.shift]; ring)
  have hdC : (machine M).δ (.rdQ fl yj e) (X (3 * s + 1)) =
      (.rdP fl yj e q, X (3 * s + 1), .L) :=
    d_rdQ fl yj e q _ _ (by
      simp only [xt_xb]
      rw [xbit_of x _ (3 * s + 1) (by push_cast; ring) (by omega)]; rfl)
  have sC := seg_head (seg_keep (machine M) hdC (nh M (by simp) (by simp)))
    (show 3 * (s : ℤ) + 1 + Mv.L.shift = 3 * s by simp [Mv.shift])
  have hpx : (X (3 * s)).2.xb.getD false = p := by
    simp only [hX, tp, xt_xb]
    rw [xbit_of x _ (3 * s) (by push_cast; ring) (by omega)]; rfl
  rcases Nat.lt_or_ge j (3 * s) with hjs | hjs
  · -- the cursor lies to the left of the slot
    have hdD : (machine M).δ (.rdP fl yj e q) (X (3 * s)) =
        (.toCur2 e (fl || lit p q yj), X (3 * s), .L) :=
      d_rdP_walk fl yj e q p _ _ (by
        simp only [xt_cur, decide_eq_false_iff_not, Option.some.injEq]; omega) hpx
    have sD1 := seg_head (seg_keep (machine M) hdD (nh M (by simp) (by simp)))
      (show 3 * (s : ℤ) + Mv.L.shift = 3 * s - 1 by simp [Mv.shift]; ring)
    have sD2 := walkL (machine M) (.toCur2 e (fl || lit p q yj)) (nh M (by simp) (by simp)) X
      (3 * s - 1 - j) (3 * (s : ℤ) - 1) (fun i hi => d_toCur2_walk e _ _ _ (by
        simp only [xt_cur, decide_eq_false_iff_not, Option.some.injEq]; omega))
    have sD2' := seg_head sD2 (show 3 * (s : ℤ) - 1 - ((3 * s - 1 - j : ℕ) : ℤ) = j by omega)
    have hdD3 : (machine M).δ (.toCur2 e (fl || lit p q yj)) (X j) =
        (.atNext e (fl || lit p q yj),
          (T j, { xt x (some (j : ℤ)) (some (3 * (s : ℤ) + 2)) j with cur := false }), .R) :=
      d_toCur2_hit e _ _ _ (by simp)
    have sD3 := seg_step (machine M) hdD3 (nh M (by simp) (by simp))
    have hU : Function.update X (j : ℤ)
        (T j, { xt x (some (j : ℤ)) (some (3 * (s : ℤ) + 2)) j with cur := false }) =
        tp M T x none (some (3 * (s : ℤ) + 2)) := by
      rw [hX]; exact tp_clearCur' M T x _ _ _ rfl
    rw [hU] at sD3
    have sD3' := seg_head sD3 (show (j : ℤ) + Mv.R.shift = j + 1 by simp [Mv.shift])
    refine ⟨_, ?_, Segment.append (Segment.append (Segment.append (Segment.append
      (Segment.append (Segment.append (Segment.append sA1' sA2) sB1') sB2) sC) sD1) sD2') sD3'⟩
    omega
  · -- the cursor is on the first cell of the slot (`s = j = 0`)
    have hjs' : (j : ℤ) = 3 * s := by omega
    have hdD : (machine M).δ (.rdP fl yj e q) (X (3 * s)) =
        (.atNext e (fl || lit p q yj),
          (T (3 * s), { xt x (some (j : ℤ)) (some (3 * (s : ℤ) + 2)) (3 * s) with cur := false }),
          .R) :=
      d_rdP_hit fl yj e q p _ _ (by simp [hjs']) hpx
    have sD := seg_step (machine M) hdD (nh M (by simp) (by simp))
    have hU : Function.update X (3 * (s : ℤ))
        (T (3 * s), { xt x (some (j : ℤ)) (some (3 * (s : ℤ) + 2)) (3 * s) with cur := false }) =
        tp M T x none (some (3 * (s : ℤ) + 2)) := by
      rw [hX]; exact tp_clearCur' M T x _ _ _ hjs'
    rw [hU] at sD
    have sD' := seg_head sD (show 3 * (s : ℤ) + Mv.R.shift = j + 1 by simp [Mv.shift]; omega)
    refine ⟨_, ?_, Segment.append (Segment.append (Segment.append (Segment.append
      (Segment.append sA1' sA2) sB1') sB2) sC) sD'⟩
    omega

/-- **The cursor stands past the witness** (`j = |y|`): the machine rejects. -/
theorem reject_cursor (hTn : T y.length = M.blank) (s j : ℕ) (fl : Bool) (hj : j ≤ s)
    (hjy : j = y.length) :
    ∃ k ≤ 3 * s + 2, ∃ c : (machine M).Cfg, Segment (machine M)
      ⟨tp M T x (some (j : ℤ)) (some (3 * (s : ℤ) + 2)), 3 * (s : ℤ) + 1, .toCur fl⟩ c k ∧
      c.q = .rej := by
  set X := tp M T x (some (j : ℤ)) (some (3 * (s : ℤ) + 2)) with hX
  have sA1 := walkL (machine M) (.toCur fl) (nh M (by simp) (by simp)) X (3 * s + 1 - j)
    (3 * (s : ℤ) + 1) (fun i hi => d_toCur_walk fl _ _ (by
      simp only [xt_cur, decide_eq_false_iff_not, Option.some.injEq]; omega))
  have sA1' := seg_head sA1 (show 3 * (s : ℤ) + 1 - ((3 * s + 1 - j : ℕ) : ℤ) = j by omega)
  have hdA : (machine M).δ (.toCur fl) (X j) = (.rej, X j, .R) :=
    d_toCur_end fl _ _ (by simp) (by rw [hjy, hTn, dec_blank])
  have sA2 := seg_keep (machine M) hdA (nh M (by simp) (by simp))
  exact ⟨_, by omega, _, Segment.append sA1' sA2, rfl⟩

/-- **Next clause position** (`e = false`): the cursor moves to `j + 1` and the marker is
removed; the head stands on the cell after the slot. -/
theorem after_false (s j : ℕ) (fl : Bool) (hj : j ≤ s) :
    ∃ k ≤ 3 * s + 2, Segment (machine M)
      ⟨tp M T x none (some (3 * (s : ℤ) + 2)), (j : ℤ) + 1, .atNext false fl⟩
      ⟨tp M T x (some ((j : ℤ) + 1)) none, 3 * (s : ℤ) + 3, .adv1 fl false⟩ k := by
  set Y := tp M T x none (some (3 * (s : ℤ) + 2)) with hY
  have hd1 : (machine M).δ (.atNext false fl) (Y ((j : ℤ) + 1)) =
      (.toMk2 fl false, (T ((j : ℤ) + 1),
        { xt x none (some (3 * (s : ℤ) + 2)) ((j : ℤ) + 1) with cur := true }), .R) :=
    d_atNext_false fl _ _
  have s1 := seg_step (machine M) hd1 (nh M (by simp) (by simp))
  have hU : Function.update Y ((j : ℤ) + 1) (T ((j : ℤ) + 1),
      { xt x none (some (3 * (s : ℤ) + 2)) ((j : ℤ) + 1) with cur := true }) =
      tp M T x (some ((j : ℤ) + 1)) (some (3 * (s : ℤ) + 2)) := by
    rw [hY]; exact tp_setCur M T x _ _
  rw [hU] at s1
  have s1' := seg_head s1 (show (j : ℤ) + 1 + Mv.R.shift = j + 2 by simp [Mv.shift]; ring)
  set Z := tp M T x (some ((j : ℤ) + 1)) (some (3 * (s : ℤ) + 2)) with hZ
  have s2 := walkR (machine M) (.toMk2 fl false) (nh M (by simp) (by simp)) Z (3 * s - j)
    ((j : ℤ) + 2) (fun i hi => d_toMk2_walk fl false _ _ (by
      simp only [xt_slot, decide_eq_false_iff_not, Option.some.injEq]; omega))
  have s2' := seg_head s2 (show (j : ℤ) + 2 + ((3 * s - j : ℕ) : ℤ) = 3 * s + 2 by omega)
  have hd3 : (machine M).δ (.toMk2 fl false) (Z (3 * s + 2)) =
      (.adv1 fl false, (T (3 * s + 2), { xt x (some ((j : ℤ) + 1)) (some (3 * (s : ℤ) + 2))
        (3 * s + 2) with slot := false }), .R) :=
    d_toMk2_hit fl false _ _ (by simp)
  have s3 := seg_step (machine M) hd3 (nh M (by simp) (by simp))
  have hU3 : Function.update Z (3 * (s : ℤ) + 2) (T (3 * s + 2),
      { xt x (some ((j : ℤ) + 1)) (some (3 * (s : ℤ) + 2)) (3 * s + 2) with slot := false }) =
      tp M T x (some ((j : ℤ) + 1)) none := by
    rw [hZ]; exact tp_clearSlot' M T x _ _ _ rfl
  rw [hU3] at s3
  have s3' := seg_head s3
    (show 3 * (s : ℤ) + 2 + Mv.R.shift = 3 * s + 3 by simp [Mv.shift]; ring)
  exact ⟨_, by omega, Segment.append (Segment.append s1' s2') s3'⟩

/-- **End of a satisfied clause** (`e = true`, `j + 1 = |y|`): the cursor returns to cell `0`
and the marker is removed. -/
theorem after_true (hTn : T y.length = M.blank) (s j : ℕ) (hj : j ≤ s) (hjy : j + 1 = y.length) :
    ∃ k ≤ 4 * s + 4, Segment (machine M)
      ⟨tp M T x none (some (3 * (s : ℤ) + 2)), (j : ℤ) + 1, .atNext true true⟩
      ⟨tp M T x (some 0) none, 3 * (s : ℤ) + 3, .adv1 false true⟩ k := by
  set Y := tp M T x none (some (3 * (s : ℤ) + 2)) with hY
  have hd1 : (machine M).δ (.atNext true true) (Y ((j : ℤ) + 1)) = (.toOrg, Y ((j : ℤ) + 1), .L) :=
    d_atNext_ok _ _ (by
      have hc : ((j : ℤ) + 1) = ((y.length : ℕ) : ℤ) := by omega
      rw [hc, hTn, dec_blank])
  have s1 := seg_head (seg_keep (machine M) hd1 (nh M (by simp) (by simp)))
    (show (j : ℤ) + 1 + Mv.L.shift = j by simp [Mv.shift])
  have s2 := walkL (machine M) .toOrg (nh M (by simp) (by simp)) Y j (j : ℤ)
    (fun i hi => d_toOrg_walk _ _ (by simp only [xt_org, decide_eq_false_iff_not]; omega))
  have s2' := seg_head s2 (show (j : ℤ) - ((j : ℕ) : ℤ) = 0 by simp)
  have hd3 : (machine M).δ .toOrg (Y 0) = (.toMk2 false true,
      (T 0, { xt x none (some (3 * (s : ℤ) + 2)) 0 with cur := true }), .R) :=
    d_toOrg_hit _ _ (by simp)
  have s3 := seg_step (machine M) hd3 (nh M (by simp) (by simp))
  have hU : Function.update Y 0 (T 0, { xt x none (some (3 * (s : ℤ) + 2)) 0 with cur := true }) =
      tp M T x (some 0) (some (3 * (s : ℤ) + 2)) := by
    rw [hY]; exact tp_setCur M T x _ _
  rw [hU] at s3
  have s3' := seg_head s3 (show (0 : ℤ) + Mv.R.shift = 1 by simp [Mv.shift])
  set Z := tp M T x (some 0) (some (3 * (s : ℤ) + 2)) with hZ
  have s4 := walkR (machine M) (.toMk2 false true) (nh M (by simp) (by simp)) Z (3 * s + 1) 1
    (fun i hi => d_toMk2_walk false true _ _ (by
      simp only [xt_slot, decide_eq_false_iff_not, Option.some.injEq]; omega))
  have s4' := seg_head s4 (show (1 : ℤ) + ((3 * s + 1 : ℕ) : ℤ) = 3 * s + 2 by push_cast; ring)
  have hd5 : (machine M).δ (.toMk2 false true) (Z (3 * s + 2)) = (.adv1 false true,
      (T (3 * s + 2), { xt x (some 0) (some (3 * (s : ℤ) + 2)) (3 * s + 2) with slot := false }),
      .R) :=
    d_toMk2_hit false true _ _ (by simp)
  have s5 := seg_step (machine M) hd5 (nh M (by simp) (by simp))
  have hU5 : Function.update Z (3 * (s : ℤ) + 2) (T (3 * s + 2),
      { xt x (some 0) (some (3 * (s : ℤ) + 2)) (3 * s + 2) with slot := false }) =
      tp M T x (some 0) none := by
    rw [hZ]; exact tp_clearSlot' M T x _ _ _ rfl
  rw [hU5] at s5
  have s5' := seg_head s5
    (show 3 * (s : ℤ) + 2 + Mv.R.shift = 3 * s + 3 by simp [Mv.shift]; ring)
  exact ⟨_, by omega, Segment.append (Segment.append (Segment.append (Segment.append s1 s2') s3')
    s4') s5'⟩

/-- **A failed clause end** (`e = true` and not both `j + 1 = |y|` and the clause flag): the
machine rejects. -/
theorem reject_true (s j : ℕ) (fl : Bool)
    (hbad : ¬ (dec M (T ((j : ℤ) + 1)) = none ∧ fl = true)) :
    ∃ c : (machine M).Cfg, Segment (machine M)
      ⟨tp M T x none (some (3 * (s : ℤ) + 2)), (j : ℤ) + 1, .atNext true fl⟩ c 1 ∧
      c.q = .rej := by
  have hd : (machine M).δ (.atNext true fl) (tp M T x none (some (3 * (s : ℤ) + 2)) ((j : ℤ) + 1)) =
      (.rej, tp M T x none (some (3 * (s : ℤ) + 2)) ((j : ℤ) + 1), .R) :=
    d_atNext_bad fl _ _ hbad
  exact ⟨_, seg_keep (machine M) hd (nh M (by simp) (by simp)), rfl⟩

theorem xb_some (i : ℤ) (n : ℕ) (hi : i = n) (hn : n < x.length) (cj mm : Option ℤ) :
    (xt x cj mm i).xb ≠ none := by
  simp only [xt_xb]; rw [xbit_of x i n hi hn]; simp

theorem xb_none (i : ℤ) (hi : (x.length : ℤ) ≤ i) (cj mm : Option ℤ) : (xt x cj mm i).xb = none := by
  simp only [xt_xb]; exact xbit_out x i (Or.inr hi)

/-- **The input ends after the slot**: the answer is the boundary flag. -/
theorem adv_end (cj : Option ℤ) (s : ℕ) (fl atB : Bool) (hx : x.length = 3 * s + 3) :
    ∃ c : (machine M).Cfg, Segment (machine M)
      ⟨tp M T x cj none, 3 * (s : ℤ) + 3, .adv1 fl atB⟩ c 1 ∧
      c.q = if atB then .acc else .rej := by
  have hd : (machine M).δ (.adv1 fl atB) (tp M T x cj none (3 * (s : ℤ) + 3)) =
      ((if atB then .acc else .rej), tp M T x cj none (3 * (s : ℤ) + 3), .R) :=
    d_adv1_end fl atB _ _ (xb_none _ (by omega) _ _)
  exact ⟨_, seg_keep (machine M) hd (nh M (by simp) (by simp)), rfl⟩

/-- **One or two input bits are left over**: the machine rejects. -/
theorem adv_short (cj : Option ℤ) (s : ℕ) (fl atB : Bool)
    (hx : x.length = 3 * s + 4 ∨ x.length = 3 * s + 5) :
    ∃ k ≤ 3, ∃ c : (machine M).Cfg, Segment (machine M)
      ⟨tp M T x cj none, 3 * (s : ℤ) + 3, .adv1 fl atB⟩ c k ∧ c.q = .rej := by
  set X := tp M T x cj none with hX
  have hd1 : (machine M).δ (.adv1 fl atB) (X (3 * s + 3)) = (.adv2 fl, X (3 * s + 3), .R) :=
    d_adv1_go fl atB _ _ (xb_some _ (3 * s + 3) (by push_cast; ring) (by omega) _ _)
  have s1 := seg_head (seg_keep (machine M) hd1 (nh M (by simp) (by simp)))
    (show 3 * (s : ℤ) + 3 + Mv.R.shift = 3 * s + 4 by simp [Mv.shift]; ring)
  rcases hx with hx | hx
  · have hd2 : (machine M).δ (.adv2 fl) (X (3 * s + 4)) = (.rej, X (3 * s + 4), .R) :=
      d_adv2_end fl _ _ (xb_none _ (by omega) _ _)
    exact ⟨_, by omega, _, Segment.append s1 (seg_keep (machine M) hd2 (nh M (by simp) (by simp))),
      rfl⟩
  · have hd2 : (machine M).δ (.adv2 fl) (X (3 * s + 4)) = (.adv3 fl, X (3 * s + 4), .R) :=
      d_adv2_go fl _ _ (xb_some _ (3 * s + 4) (by push_cast; ring) (by omega) _ _)
    have s2 := seg_head (seg_keep (machine M) hd2 (nh M (by simp) (by simp)))
      (show 3 * (s : ℤ) + 4 + Mv.R.shift = 3 * s + 5 by simp [Mv.shift]; ring)
    have hd3 : (machine M).δ (.adv3 fl) (X (3 * s + 5)) = (.rej, X (3 * s + 5), .R) :=
      d_adv3_end fl _ _ (xb_none _ (by omega) _ _)
    exact ⟨_, by omega, _, Segment.append (Segment.append s1 s2)
      (seg_keep (machine M) hd3 (nh M (by simp) (by simp))), rfl⟩

/-- **The next slot exists**: the marker moves to its third cell and the loop starts again. -/
theorem adv_next (cj : Option ℤ) (s : ℕ) (fl atB : Bool) (hx : 3 * s + 6 ≤ x.length) :
    Segment (machine M) ⟨tp M T x cj none, 3 * (s : ℤ) + 3, .adv1 fl atB⟩
      ⟨tp M T x cj (some (3 * ((s + 1 : ℕ) : ℤ) + 2)), 3 * ((s + 1 : ℕ) : ℤ) + 1, .toCur fl⟩ 3 := by
  set X := tp M T x cj none with hX
  have hd1 : (machine M).δ (.adv1 fl atB) (X (3 * s + 3)) = (.adv2 fl, X (3 * s + 3), .R) :=
    d_adv1_go fl atB _ _ (xb_some _ (3 * s + 3) (by push_cast; ring) (by omega) _ _)
  have s1 := seg_head (seg_keep (machine M) hd1 (nh M (by simp) (by simp)))
    (show 3 * (s : ℤ) + 3 + Mv.R.shift = 3 * s + 4 by simp [Mv.shift]; ring)
  have hd2 : (machine M).δ (.adv2 fl) (X (3 * s + 4)) = (.adv3 fl, X (3 * s + 4), .R) :=
    d_adv2_go fl _ _ (xb_some _ (3 * s + 4) (by push_cast; ring) (by omega) _ _)
  have s2 := seg_head (seg_keep (machine M) hd2 (nh M (by simp) (by simp)))
    (show 3 * (s : ℤ) + 4 + Mv.R.shift = 3 * s + 5 by simp [Mv.shift]; ring)
  have hd3 : (machine M).δ (.adv3 fl) (X (3 * s + 5)) =
      (.toCur fl, (T (3 * s + 5), { xt x cj none (3 * s + 5) with slot := true }), .L) :=
    d_adv3_go fl _ _ (xb_some _ (3 * s + 5) (by push_cast; ring) (by omega) _ _)
  have s3 := seg_step (machine M) hd3 (nh M (by simp) (by simp))
  have hU : Function.update X (3 * (s : ℤ) + 5)
      (T (3 * s + 5), { xt x cj none (3 * s + 5) with slot := true }) =
      tp M T x cj (some (3 * (s : ℤ) + 5)) := by
    rw [hX]; exact tp_setSlot M T x _ _
  rw [hU] at s3
  refine seg_cast (machine M) (Segment.append (Segment.append s1 s2) s3) ?_ rfl
  have e2 : 3 * (s : ℤ) + 5 + Mv.L.shift = 3 * ((s + 1 : ℕ) : ℤ) + 1 := by
    simp [Mv.shift]; ring
  have e1 : 3 * (s : ℤ) + 5 = 3 * ((s + 1 : ℕ) : ℤ) + 2 := by push_cast; ring
  rw [e2, e1]

/-! ### The start of the check -/

/-- **Empty input**: accepted at once. -/
theorem v_nil (hx : x = []) :
    ∃ c : (machine M).Cfg, Segment (machine M) ⟨tp M T x none none, 0, .v0⟩ c 1 ∧ c.q = .acc := by
  have hd : (machine M).δ .v0 (tp M T x none none 0) = (.acc, tp M T x none none 0, .R) :=
    d_v0_nil _ _ (xb_none _ (by subst hx; simp) _ _)
  exact ⟨_, seg_keep (machine M) hd (nh M (by simp) (by simp)), rfl⟩

/-- **One or two input bits**: rejected. -/
theorem v_short (hx : x.length = 1 ∨ x.length = 2) :
    ∃ k ≤ 3, ∃ c : (machine M).Cfg, Segment (machine M) ⟨tp M T x none none, 0, .v0⟩ c k ∧
      c.q = .rej := by
  have hd1 : (machine M).δ .v0 (tp M T x none none 0) =
      (.v1, (T 0, { xt x none none 0 with cur := true }), .R) :=
    d_v0_go _ _ (xb_some _ 0 (by simp) (by omega) _ _)
  have s1 := seg_step (machine M) hd1 (nh M (by simp) (by simp))
  rw [tp_setCur] at s1
  have s1' := seg_head s1 (show (0 : ℤ) + Mv.R.shift = 1 by simp [Mv.shift])
  set X := tp M T x (some 0) none with hX
  rcases hx with hx | hx
  · have hd2 : (machine M).δ .v1 (X 1) = (.rej, X 1, .R) :=
      d_v1_end _ _ (xb_none _ (by omega) _ _)
    exact ⟨_, by omega, _, Segment.append s1' (seg_keep (machine M) hd2 (nh M (by simp) (by simp))),
      rfl⟩
  · have hd2 : (machine M).δ .v1 (X 1) = (.v2, X 1, .R) :=
      d_v1_go _ _ (xb_some _ 1 (by simp) (by omega) _ _)
    have s2 := seg_head (seg_keep (machine M) hd2 (nh M (by simp) (by simp)))
      (show (1 : ℤ) + Mv.R.shift = 2 by norm_num [Mv.shift])
    have hd3 : (machine M).δ .v2 (X 2) = (.rej, X 2, .R) :=
      d_v2_end _ _ (xb_none _ (by omega) _ _)
    exact ⟨_, by omega, _, Segment.append (Segment.append s1' s2)
      (seg_keep (machine M) hd3 (nh M (by simp) (by simp))), rfl⟩

/-- **At least three input bits**: the cursor goes on cell `0`, the marker on cell `2`, and the
loop starts on slot `0`. -/
theorem v_start (hx : 3 ≤ x.length) :
    Segment (machine M) ⟨tp M T x none none, 0, .v0⟩
      ⟨tp M T x (some ((0 : ℕ) : ℤ)) (some (3 * ((0 : ℕ) : ℤ) + 2)), 3 * ((0 : ℕ) : ℤ) + 1,
        .toCur false⟩ 3 := by
  have hd1 : (machine M).δ .v0 (tp M T x none none 0) =
      (.v1, (T 0, { xt x none none 0 with cur := true }), .R) :=
    d_v0_go _ _ (xb_some _ 0 (by simp) (by omega) _ _)
  have s1 := seg_step (machine M) hd1 (nh M (by simp) (by simp))
  rw [tp_setCur] at s1
  have s1' := seg_head s1 (show (0 : ℤ) + Mv.R.shift = 1 by simp [Mv.shift])
  set X := tp M T x (some 0) none with hX
  have hd2 : (machine M).δ .v1 (X 1) = (.v2, X 1, .R) :=
    d_v1_go _ _ (xb_some _ 1 (by simp) (by omega) _ _)
  have s2 := seg_head (seg_keep (machine M) hd2 (nh M (by simp) (by simp)))
    (show (1 : ℤ) + Mv.R.shift = 2 by norm_num [Mv.shift])
  have hd3 : (machine M).δ .v2 (X 2) =
      (.toCur false, (T 2, { xt x (some 0) none 2 with slot := true }), .L) :=
    d_v2_go _ _ (xb_some _ 2 (by simp) (by omega) _ _)
  have s3 := seg_step (machine M) hd3 (nh M (by simp) (by simp))
  have hU : Function.update X 2 (T 2, { xt x (some 0) none 2 with slot := true }) =
      tp M T x (some 0) (some 2) := by
    rw [hX]; exact tp_setSlot M T x _ _
  rw [hU] at s3
  refine seg_cast (machine M) (Segment.append (Segment.append s1' s2) s3) ?_ rfl
  simp [Mv.shift]

/-! ### The loop over slots -/

/-- **After a slot**: the input ends (answer `atB`), one or two bits are left over (reject), or the
marker moves on to the next slot. -/
theorem tail (s j' : ℕ) (fl atB : Bool) (B : ℕ) (hx : 3 * s + 3 ≤ x.length)
    (H : 3 * s + 6 ≤ x.length → ∃ k ≤ B, ∃ c : (machine M).Cfg, Segment (machine M)
      ⟨tp M T x (some (j' : ℤ)) (some (3 * ((s + 1 : ℕ) : ℤ) + 2)), 3 * ((s + 1 : ℕ) : ℤ) + 1,
        .toCur fl⟩ c k ∧
      c.q = if chkFrom y (x.drop (3 * (s + 1))) j' fl true then .acc else .rej) :
    ∃ k ≤ B + 3, ∃ c : (machine M).Cfg, Segment (machine M)
      ⟨tp M T x (some (j' : ℤ)) none, 3 * (s : ℤ) + 3, .adv1 fl atB⟩ c k ∧
      c.q = if chkFrom y (x.drop (3 * (s + 1))) j' fl atB then .acc else .rej := by
  rcases (show x.length = 3 * s + 3 ∨ x.length = 3 * s + 4 ∨ x.length = 3 * s + 5 ∨
      3 * s + 6 ≤ x.length by omega) with h | h | h | h
  · obtain ⟨c, S, hq⟩ := adv_end (T := T) (some (j' : ℤ)) s fl atB h
    refine ⟨1, by omega, c, S, ?_⟩
    rw [hq, ck_nil x y (3 * (s + 1)) j' fl atB (by omega)]
  · obtain ⟨k, hk, c, S, hq⟩ := adv_short (T := T) (some (j' : ℤ)) s fl atB (Or.inl h)
    refine ⟨k, by omega, c, S, ?_⟩
    rw [hq, ck_short x y (3 * (s + 1)) j' fl atB (by omega)]
    rfl
  · obtain ⟨k, hk, c, S, hq⟩ := adv_short (T := T) (some (j' : ℤ)) s fl atB (Or.inr h)
    refine ⟨k, by omega, c, S, ?_⟩
    rw [hq, ck_short x y (3 * (s + 1)) j' fl atB (by omega)]
    rfl
  · obtain ⟨k, hk, c, S, hq⟩ := H h
    refine ⟨3 + k, by omega, c, Segment.append (adv_next (T := T) (some (j' : ℤ)) s fl atB h) S, ?_⟩
    rw [hq, ck_atB x y (3 * (s + 1)) j' fl true atB (by omega)]

/-- **The check loop.**  From the start of slot `s` (cursor on `j`, clause flag `fl`), the machine
halts within `r·(2|x| + 2)` steps, where `|x| = 3s + r`, in the state given by
`chkFrom y (x.drop 3s) j fl`. -/
theorem loop (hT : ∀ i : ℕ, i < y.length → T i = M.inp (y.getD i false))
    (hTn : T y.length = M.blank) (r : ℕ) :
    ∀ s j : ℕ, ∀ fl : Bool, x.length = 3 * s + r → 3 ≤ r → j ≤ s → j ≤ y.length →
    ∃ k ≤ r * (2 * x.length + 2), ∃ c : (machine M).Cfg, Segment (machine M)
      ⟨tp M T x (some (j : ℤ)) (some (3 * (s : ℤ) + 2)), 3 * (s : ℤ) + 1, .toCur fl⟩ c k ∧
      c.q = if chkFrom y (x.drop (3 * s)) j fl true then .acc else .rej := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro s j fl hx hr hj hjy
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 3 := ⟨r - 3, by omega⟩
  rw [Nat.add_mul]
  have hx3 : 3 * s + 3 ≤ x.length := by omega
  have H : ∀ (j' : ℕ) (fl' : Bool), j' ≤ s + 1 → j' ≤ y.length → 3 * s + 6 ≤ x.length →
      ∃ k ≤ r' * (2 * x.length + 2), ∃ c : (machine M).Cfg, Segment (machine M)
        ⟨tp M T x (some (j' : ℤ)) (some (3 * ((s + 1 : ℕ) : ℤ) + 2)), 3 * ((s + 1 : ℕ) : ℤ) + 1,
          .toCur fl'⟩ c k ∧
        c.q = if chkFrom y (x.drop (3 * (s + 1))) j' fl' true then .acc else .rej :=
    fun j' fl' h1 h2 h3 => ih r' (by omega) (s + 1) j' fl' (by omega) (by omega) h1 h2
  rcases Nat.lt_or_ge j y.length with hjy' | hjy'
  · obtain ⟨k1, hk1, S1⟩ := reach_atNext hT s j fl hj hjy' hx3
    cases he : x.getD (3 * s + 2) false
    · rw [he] at S1
      rw [ck_false x y s j fl true hx3 hjy' he]
      obtain ⟨k2, hk2, S2⟩ := after_false (T := T) (x := x) s j
        (fl || lit (x.getD (3 * s) false) (x.getD (3 * s + 1) false) (y.getD j false)) hj
      obtain ⟨k3, hk3, c, S3, hq⟩ := tail (T := T) (y := y) s (j + 1)
        (fl || lit (x.getD (3 * s) false) (x.getD (3 * s + 1) false) (y.getD j false)) false
        (r' * (2 * x.length + 2)) hx3 (H (j + 1) _ (by omega) (by omega))
      have hc : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := by push_cast; ring
      rw [hc] at S3
      exact ⟨k1 + k2 + k3, by omega, c, Segment.append (Segment.append S1 S2) S3, hq⟩
    · rw [he] at S1
      rw [ck_true x y s j fl true hx3 hjy' he]
      by_cases hok : j + 1 = y.length ∧
          (fl || lit (x.getD (3 * s) false) (x.getD (3 * s + 1) false) (y.getD j false)) = true
      · obtain ⟨hj1, hfl⟩ := hok
        rw [hfl] at S1
        obtain ⟨k2, hk2, S2⟩ := after_true (T := T) (x := x) hTn s j hj hj1
        obtain ⟨k3, hk3, c, S3, hq⟩ := tail (T := T) (y := y) s 0 false true
          (r' * (2 * x.length + 2)) hx3 (H 0 false (by omega) (by omega))
        simp only [Nat.cast_zero] at S3
        refine ⟨k1 + k2 + k3, by omega, c, Segment.append (Segment.append S1 S2) S3, ?_⟩
        rw [hq, hfl]
        simp [hj1]
      · have hbad : ¬ (dec M (T ((j : ℤ) + 1)) = none ∧
            (fl || lit (x.getD (3 * s) false) (x.getD (3 * s + 1) false) (y.getD j false)) =
              true) := by
          rintro ⟨hd, hf⟩
          refine hok ⟨?_, hf⟩
          by_contra hne
          have hT1 := hT (j + 1) (by omega)
          rw [show ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 by push_cast; ring] at hT1
          rw [hT1, dec_inp] at hd
          exact absurd hd (by simp)
        obtain ⟨c, S2, hq⟩ := reject_true (T := T) (x := x) s j _ hbad
        refine ⟨k1 + 1, by omega, c, Segment.append S1 S2, ?_⟩
        have hf : (decide (j + 1 = y.length) &&
            (fl || lit (x.getD (3 * s) false) (x.getD (3 * s + 1) false) (y.getD j false))) =
              false := by
          by_cases h1 : j + 1 = y.length
          · cases h2 : (fl || lit (x.getD (3 * s) false) (x.getD (3 * s + 1) false)
                (y.getD j false)) with
            | false => simp
            | true => exact absurd ⟨h1, h2⟩ hok
          · simp [h1]
        rw [hq, hf]
        rfl
  · have hjeq : j = y.length := by omega
    obtain ⟨k, hk, c, S, hq⟩ := reject_cursor (T := T) (x := x) hTn s j fl hj hjeq
    refine ⟨k, by omega, c, S, ?_⟩
    rw [hq, ck_out x y s j fl true hx3 hjy']
    rfl

/-- **The check phase**: from the origin in state `v0`, the machine halts within
`|x|·(2|x| + 2) + 3` steps, accepting iff `chkFrom y x 0 false true`. -/
theorem check_run (hT : ∀ i : ℕ, i < y.length → T i = M.inp (y.getD i false))
    (hTn : T y.length = M.blank) :
    ∃ k ≤ x.length * (2 * x.length + 2) + 3, ∃ c : (machine M).Cfg,
      Segment (machine M) ⟨tp M T x none none, 0, .v0⟩ c k ∧
      c.q = if chkFrom y x 0 false true then .acc else .rej := by
  rcases (show x = [] ∨ x.length = 1 ∨ x.length = 2 ∨ 3 ≤ x.length by
      rcases x with _ | ⟨a, x⟩
      · exact Or.inl rfl
      · right; simp only [List.length_cons]; omega) with h | h | h | h
  · obtain ⟨c, S, hq⟩ := v_nil (T := T) h
    refine ⟨1, by omega, c, S, ?_⟩
    rw [hq, h]; rfl
  · obtain ⟨k, hk, c, S, hq⟩ := v_short (T := T) (x := x) (Or.inl h)
    refine ⟨k, by omega, c, S, ?_⟩
    have h0 : chkFrom y x 0 false true = false := by
      simpa using ck_short x y 0 0 false true (by omega)
    rw [hq, h0]; rfl
  · obtain ⟨k, hk, c, S, hq⟩ := v_short (T := T) (x := x) (Or.inr h)
    refine ⟨k, by omega, c, S, ?_⟩
    have h0 : chkFrom y x 0 false true = false := by
      simpa using ck_short x y 0 0 false true (by omega)
    rw [hq, h0]; rfl
  · obtain ⟨k, hk, c, S, hq⟩ := loop (T := T) (x := x) hT hTn x.length 0 0 false (by omega) h
      le_rfl (Nat.zero_le _)
    refine ⟨3 + k, by omega, c, Segment.append (v_start (T := T) h) S, ?_⟩
    rw [hq]
    simp

end Check


/-! ## The decider -/

section Run

/-- **The run of the decider**: marking (`2` steps), the simulation of `M` (`t` steps), the
return to the origin (`≤ t + 2` steps) and the check (`≤ |x|(2|x| + 2) + 3` steps). -/
theorem decide_run (x y : List Bool) {t : ℕ} (hF : M.FirstHalt x t)
    (hS : M.Shows (M.run (M.init x) t) y) :
    ∃ K ≤ 2 * t + x.length * (2 * x.length + 2) + 7, (machine M).FirstHalt x K ∧
      ((machine M).run ((machine M).init x) K).q =
        if chkFrom y x 0 false true then .acc else .rej := by
  obtain ⟨s, S2, hside⟩ := sim_segment M x hF t le_rfl
  obtain ⟨k3, hk3, S3⟩ := seek_segment M x _ s hF.1 hside
  obtain ⟨k4, hk4, c, S4, hq⟩ :=
    check_run (T := (M.run (M.init x) t).tape) (x := x) (y := y) hS.1 hS.2
  have S := Segment.append (Segment.append (Segment.append (init_segment M x) S2) S3) S4
  have hhead : (M.run (M.init x) t).head.natAbs ≤ t := by
    have h := PVNP.PartIITwoPhase.head_bound M x t
    rw [Int.abs_eq_natAbs] at h
    exact_mod_cast h
  refine ⟨2 + t + k3 + k4, by omega, ⟨?_, S.2⟩, ?_⟩
  · rw [S.1, machine_halting_iff, hq]
    split <;> simp
  · rw [S.1, hq]

/-- **The decider decides `{x | chkFrom (f x) x 0 false true}`** within
`2·p(|x|) + |x|(2|x| + 2) + 7` steps, for any machine computing `f` within `p`. -/
theorem decides {f : List Bool → List Bool} {p : Polynomial ℕ} (hM : M.ComputesIn f p)
    (x : List Bool) :
    (machine M).HaltsWithin x (2 * p.eval x.length + x.length * (2 * x.length + 2) + 7) ∧
      ((machine M).Accepts x ↔ chkFrom (f x) x 0 false true = true) := by
  obtain ⟨t, ht, hF, hS⟩ := hM x
  obtain ⟨K, hK, hFK, hq⟩ := decide_run M x (f x) hF hS
  refine ⟨⟨K, by omega, hFK⟩, ?_⟩
  rw [(machine M).accepts_iff_of_firstHalt hFK, hq]
  cases chkFrom (f x) x 0 false true <;> simp [machine]

end Run

/-! ## Terminal theorems -/

/-- **Decision from search.**  A polynomial-time witness constructor for `SAT_dense` puts
`SAT_dense` in `P_TM`.  The constructor is any `PartIIUniform.FP` function whose output satisfies
every satisfiable dense CNF code; nothing is assumed about its output on other inputs. -/
theorem SAT_dense_mem_P_TM_of_search {f : List Bool → List Bool} (hf : PartIIUniform.FP f)
    (hs : ∀ x ∈ SAT_dense, chkFrom (f x) x 0 false true = true) : SAT_dense ∈ P_TM := by
  obtain ⟨M, p, hM⟩ := hf
  obtain ⟨c, k, hc, hk, hp⟩ :=
    poly_le_cmax (2 * p + Polynomial.X * (2 * Polynomial.X + 2) + 7)
  apply P_Turing_subset_P_TM
  refine ⟨machine M, c, k, hc, hk, fun x => ?_, fun x => ?_⟩
  · refine (machine M).haltsWithin_mono (decides M hM x).1 ?_
    have h := hp x.length
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat] at h
    exact h
  · rw [(decides M hM x).2]
    constructor
    · intro h
      by_cases hx : x = []
      · subst hx
        exact ⟨[], le_rfl, rfl⟩
      · exact ⟨f x, by have := ck_len (f x) x 0 false true h hx; omega, h⟩
    · exact hs x

/-- **`P_TM = NP_TM` from a polynomial-time SAT witness constructor.** -/
theorem P_eq_NP_of_SAT_search {f : List Bool → List Bool} (hf : PartIIUniform.FP f)
    (hs : ∀ x ∈ SAT_dense, chkFrom (f x) x 0 false true = true) : P_TM = NP_TM :=
  PVNP.CookLevin.Gen.SAT_mem_P_TM_iff.1 (SAT_dense_mem_P_TM_of_search hf hs)

/-- **The search reading of `P_TM = NP_TM`**: both directions on native Turing machines. -/
theorem P_eq_NP_iff_SAT_search :
    P_TM = NP_TM ↔ ∃ f : List Bool → List Bool, PartIIUniform.FP f ∧
      ∀ x ∈ SAT_dense, (f x).length ≤ x.length ∧ chkFrom (f x) x 0 false true = true := by
  constructor
  · exact PVNP.SATSearchNative.SAT_search_of_P_eq_NP
  · rintro ⟨f, hf, hs⟩
    exact P_eq_NP_of_SAT_search hf (fun x hx => (hs x hx).2)

/-- **`P_TM ≠ NP_TM` is exactly the absence of a polynomial-time SAT witness constructor.** -/
theorem P_ne_NP_iff_no_SAT_search :
    P_TM ≠ NP_TM ↔ ¬ ∃ f : List Bool → List Bool, PartIIUniform.FP f ∧
      ∀ x ∈ SAT_dense, (f x).length ≤ x.length ∧ chkFrom (f x) x 0 false true = true :=
  P_eq_NP_iff_SAT_search.not

/-! ## The unique-witness reading -/

/-- `x` has exactly one witness of length at most `|x|`. -/
def UniqueSAT (x : List Bool) : Prop :=
  ∃! w : List Bool, w.length ≤ x.length ∧ chkFrom w x 0 false true = true

theorem UniqueSAT.mem {x : List Bool} (h : UniqueSAT x) : x ∈ SAT_dense := by
  obtain ⟨w, hw, -⟩ := h
  exact ⟨w, hw.1, hw.2⟩

/-- **`P_TM = NP_TM` gives a unique-witness constructor**: the search function of
`SATSearchNative.SAT_search_of_P_eq_NP` finds the witness of every uniquely satisfiable code. -/
theorem unique_search_of_P_eq_NP (h : P_TM = NP_TM) :
    ∃ f : List Bool → List Bool, PartIIUniform.FP f ∧
      ∀ x, UniqueSAT x → (f x).length ≤ x.length ∧ chkFrom (f x) x 0 false true = true := by
  obtain ⟨f, hf, hs⟩ := PVNP.SATSearchNative.SAT_search_of_P_eq_NP h
  exact ⟨f, hf, fun x hx => hs x hx.mem⟩

/-- **The unique-witness reading implies the separation.**  If no `FP` function constructs the
witness of every uniquely satisfiable dense CNF code, then `P_TM ≠ NP_TM`.  The converse is open:
the known reduction from satisfiability to unique satisfiability (Valiant–Vazirani) is randomized,
and nothing here derandomizes it. -/
theorem P_ne_NP_of_no_unique_search
    (h : ¬ ∃ f : List Bool → List Bool, PartIIUniform.FP f ∧
      ∀ x, UniqueSAT x → (f x).length ≤ x.length ∧ chkFrom (f x) x 0 false true = true) :
    P_TM ≠ NP_TM :=
  fun hPNP => h (unique_search_of_P_eq_NP hPNP)

end PVNP.SATDecideNative
