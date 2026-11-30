import PVNP.CrossingSAT
import PVNP.PhysicalTMEmbedding
import PVNP.WCCRadius
import PVNP.WCCGenerality

/-!
# Part I, Theorem 5.6: a universal depth lower bound for every WCC deciding SAT

Part I, Theorem 5.6 concludes that hard SAT instances "are not in P_WCC". That conclusion needs a
lower bound valid for every WCC decider. This module proves one unconditionally, with explicit
universal constants, for every decider in each WCC model of the repository.

* **One dimension, radius one** (`depth_lower`). Every WCC that decides `SAT_dense` within `T` has
  `T(24 + 6g) ≥ 3g + 1`, that is, `T(N) ≥ (N − 22)/2` at every length `N = 24 + 6g`. The per-input
  form is `depth_per_input`: above every length threshold, some satisfiable input receives no
  answer before time `(|x| − 22)/2`.
* **Radius `r`** (`wccr_depth_lower`): `r · T(24 + 6g) > 3g`.
* **`1 + d` dimensions** (`wccd_depth_lower`): `T(24 + 6g) ≥ 3g + 1`.
* **Controlled devices** (`ctrl_depth_lower`). Every controlled cavity array of
  `PhysicalTMEmbedding` that decides `SAT_dense` needs as many rounds, for all parameters of the
  frozen equation.
* **Part I's curvature resource** (`curvature_budget_lower`). For every injective embedding of the
  alphabet, the cumulative discrete curvature (`WCC.runCurv`) up to time `3g` is at least
  `3g + 1`. A deciding WCC is never all-blank before it answers (`not_all_blank`), and a non-blank
  configuration has curvature at least `1` (`runCurv_pos`).

**The argument.**
1. **Light cone** (`run_eq_of_agree`, `wccr_run_eq_of_agree`, `wccd_run_eq_of_agree`). After `t`
   steps a cell depends only on the input within distance `t`, or `rt` at radius `r`.
2. **Instances** (`CrossingSAT.encSplit`, padding `g`). With `u = (1,0)` and `v = (0,1)`, the
   instances `(u, v)` and `(v, u)` are satisfiable, and the recombinations `(u, u)` and `(v, v)` are
   unsatisfiable (`mem_iff`).
3. **Recombination** (`crossed_silent`, `crossed_accepts`). Up to time `3g`, a cell left of the
   middle of the padding sees only the left block, and a cell right of it only the right block. So
   every cell of a recombination is a cell of one of the satisfiable instances. Since the readout
   is an OR over cells, silence and acceptance transfer to the recombinations.
4. **Fooling** (`silent_of_recombination`, independent of the model). Suppose a satisfiable
   instance answered first at a time `t ≤ 3g`. Its answer is `true`, so some recombination would
   answer `true` first, although it is unsatisfiable.

**Scope.** These are linear lower bounds. Together with the quadratic single-tape bound
(`CrossingSATMatrix.quadratic_every_budget`), they are fixed-polynomial. They do not show
`SAT_dense ∉ P_WCC`. The superpolynomial statement `CrossingSAT.SATLowerBound` (registry C9.1) is
not proved here and remains open.
-/

namespace PVNP.WCCDepthBound

open PVNP.Discrete PVNP.Discrete.SATV PVNP.CrossingSAT PVNP.CrossingHennie PVNP.SplitSATCapacity

/-! ### The light cone -/

/-- **Light cone.** After `t` steps, the state of cell `i` depends only on the configuration in
`[i − t, i + t]`. -/
theorem run_eq_of_agree (A : WCC) {c d : ℤ → A.S} : ∀ (t : ℕ) (i : ℤ),
    (∀ j : ℤ, i - t ≤ j → j ≤ i + t → c j = d j) → A.run c t i = A.run d t i
  | 0, i, h => by
    have := h i (by simp) (by simp)
    simpa [WCC.run] using this
  | t + 1, i, h => by
    rw [A.run_succ, A.run_succ]
    simp only [WCC.step]
    rw [run_eq_of_agree A t (i - 1) (fun j h1 h2 => h j (by push_cast; omega) (by push_cast; omega)),
      run_eq_of_agree A t i (fun j h1 h2 => h j (by push_cast; omega) (by push_cast; omega)),
      run_eq_of_agree A t (i + 1) (fun j h1 h2 => h j (by push_cast; omega) (by push_cast; omega))]

/-- **Initial agreement, for the common input convention of every WCC model.** Two inputs of equal
length that agree at every position of `[lo, hi]` give the same initial cell at every `i` in
`[lo, hi]`. -/
theorem init1_agree {S : Type*} (o : Option Bool → S) (f : Bool → S) (bl : S) {x y : List Bool}
    (hl : x.length = y.length) {lo hi : ℤ}
    (h : ∀ j : ℕ, lo ≤ (j : ℤ) → (j : ℤ) ≤ hi → x.getD j false = y.getD j false)
    (i : ℤ) (h1 : lo ≤ i) (h2 : i ≤ hi) :
    (if i = 0 then o x.head? else if 0 < i ∧ i < (x.length : ℤ) then f (x.getD i.toNat false)
      else bl) =
    (if i = 0 then o y.head? else if 0 < i ∧ i < (y.length : ℤ) then f (y.getD i.toNat false)
      else bl) := by
  by_cases h0 : i = 0
  · subst h0
    simp only [if_true]
    congr 1
    have e := h 0 (by simpa using h1) (by simpa using h2)
    cases x with
    | nil =>
      cases y with
      | nil => rfl
      | cons b y => simp at hl
    | cons a x =>
      cases y with
      | nil => simp at hl
      | cons b y => simp at e; simp [e]
  · rw [if_neg h0, if_neg h0]
    have hl' : (x.length : ℤ) = (y.length : ℤ) := by exact_mod_cast hl
    by_cases hi : 0 < i ∧ i < x.length
    · rw [if_pos hi, if_pos (by rw [← hl']; exact hi)]
      congr 1
      have hti : ((i.toNat : ℕ) : ℤ) = i := Int.toNat_of_nonneg (by omega)
      exact h i.toNat (by rw [hti]; exact h1) (by rw [hti]; exact h2)
    · rw [if_neg hi, if_neg (by rw [← hl']; exact hi)]

/-- Two inputs of equal length that agree at every position of `[lo, hi]` have initial
configurations that agree on `[lo, hi]`. -/
theorem init_agree (A : WCC) {x y : List Bool} (hl : x.length = y.length) {lo hi : ℤ}
    (h : ∀ j : ℕ, lo ≤ (j : ℤ) → (j : ℤ) ≤ hi → x.getD j false = y.getD j false) :
    ∀ i : ℤ, lo ≤ i → i ≤ hi → A.init x i = A.init y i := by
  intro i h1 h2
  unfold WCC.init
  exact init1_agree _ _ _ hl h i h1 h2

/-! ### The split instances -/

/-- The block `u = (1, 0)`. -/
def bu : Bits 2 := ![true, false]

/-- The block `v = (0, 1)`. -/
def bv : Bits 2 := ![false, true]

theorem disjoint_uv : PVNP.Communication.disjoint bu bv := by
  intro i; fin_cases i <;> simp [bu, bv]

theorem disjoint_vu : PVNP.Communication.disjoint bv bu := by
  intro i; fin_cases i <;> simp [bu, bv]

theorem not_disjoint_uu : ¬ PVNP.Communication.disjoint bu bu := by
  intro h; have := h 0; simp [bu] at this

theorem not_disjoint_vv : ¬ PVNP.Communication.disjoint bv bv := by
  intro h; have := h 1; simp [bv] at this

theorem mem_iff (g : ℕ) (a b : Bits 2) :
    encSplit 2 g a b ∈ SAT_dense ↔ PVNP.Communication.disjoint a b :=
  (encSplit_mem_iff 2 g (by norm_num) a b).trans (split_three_sat_iff_disjoint a b)

theorem length_enc (g : ℕ) (a b : Bits 2) : (encSplit 2 g a b).length = 24 + 6 * g := by
  rw [length_encSplit]; ring

/-- Instances with the same left block agree left of the right block. -/
theorem getD_left (g : ℕ) (a b b' : Bits 2) (j : ℕ) (hj : j < 12 + 6 * g) :
    (encSplit 2 g a b).getD j false = (encSplit 2 g a b').getD j false := by
  have hA : (partA 2 a ++ partP 2 g).length = 12 + 6 * g := by
    rw [List.length_append, length_partA, length_partP]
  rw [encSplit_layout, encSplit_layout,
    List.getD_append (partA 2 a ++ partP 2 g) (partB 2 b) false j (by omega),
    List.getD_append (partA 2 a ++ partP 2 g) (partB 2 b') false j (by omega)]

/-- Instances with the same right block agree right of the left block. -/
theorem getD_right (g : ℕ) (a a' b : Bits 2) (j : ℕ) (hj : 12 ≤ j) :
    (encSplit 2 g a b).getD j false = (encSplit 2 g a' b).getD j false := by
  have hA : (partA 2 a).length = 12 := by rw [length_partA]
  have hA' : (partA 2 a').length = 12 := by rw [length_partA]
  rw [encSplit_layout, encSplit_layout, List.append_assoc, List.append_assoc,
    List.getD_append_right (partA 2 a) (partP 2 g ++ partB 2 b) false j (by omega),
    List.getD_append_right (partA 2 a') (partP 2 g ++ partB 2 b) false j (by omega), hA, hA']

/-- **Left cells cannot see the right block.** Up to time `3g`, the cells left of the middle of
the padding evolve identically on instances with the same left block. -/
theorem run_agree_left (A : WCC) (g t : ℕ) (ht : t ≤ 3 * g) (a b b' : Bits 2) (i : ℤ)
    (hi : i < 12 + 3 * g) :
    A.run (A.init (encSplit 2 g a b)) t i = A.run (A.init (encSplit 2 g a b')) t i := by
  apply run_eq_of_agree A t i
  intro j hj1 hj2
  refine init_agree A (by rw [length_enc, length_enc]) (lo := i - t) (hi := i + t)
    (fun k hk1 hk2 => getD_left g a b b' k (by omega)) j hj1 hj2

/-- **Right cells cannot see the left block.** -/
theorem run_agree_right (A : WCC) (g t : ℕ) (ht : t ≤ 3 * g) (a a' b : Bits 2) (i : ℤ)
    (hi : 12 + 3 * g ≤ i) :
    A.run (A.init (encSplit 2 g a b)) t i = A.run (A.init (encSplit 2 g a' b)) t i := by
  apply run_eq_of_agree A t i
  intro j hj1 hj2
  refine init_agree A (by rw [length_enc, length_enc]) (lo := i - t) (hi := i + t)
    (fun k hk1 hk2 => getD_right g a a' b k (by omega)) j hj1 hj2

/-! ### The OR readout -/

theorem out_none_iff (A : WCC) (x : List Bool) (t : ℕ) :
    A.out x t = none ↔
      ∀ i, A.acc (A.run (A.init x) t i) = false ∧ A.rej (A.run (A.init x) t i) = false := by
  classical
  simp only [WCC.out, WCC.outCfg, answerOf]
  constructor
  · intro h i
    by_cases ha : ∃ i, A.acc (A.run (A.init x) t i) = true
    · simp [ha] at h
    · by_cases hr : ∃ i, A.rej (A.run (A.init x) t i) = true
      · simp [ha, hr] at h
      · push_neg at ha hr
        exact ⟨by simpa using ha i, by simpa using hr i⟩
  · intro h
    have ha : ¬ ∃ i, A.acc (A.run (A.init x) t i) = true := by
      rintro ⟨i, hi⟩; rw [(h i).1] at hi; exact Bool.false_ne_true hi
    have hr : ¬ ∃ i, A.rej (A.run (A.init x) t i) = true := by
      rintro ⟨i, hi⟩; rw [(h i).2] at hi; exact Bool.false_ne_true hi
    simp [ha, hr]

theorem out_true_iff (A : WCC) (x : List Bool) (t : ℕ) :
    A.out x t = some true ↔ ∃ i, A.acc (A.run (A.init x) t i) = true := by
  classical
  simp only [WCC.out, WCC.outCfg, answerOf]
  by_cases ha : ∃ i, A.acc (A.run (A.init x) t i) = true
  · simp [ha]
  · by_cases hr : ∃ i, A.rej (A.run (A.init x) t i) = true
    · simp [ha, hr]
    · simp [ha, hr]

/-! ### Two satisfiable instances whose recombinations are unsatisfiable -/

/-- The satisfiable instance with left block `u` and right block `v`. -/
abbrev x1 (g : ℕ) : List Bool := encSplit 2 g bu bv

/-- The satisfiable instance with left block `v` and right block `u`. -/
abbrev x2 (g : ℕ) : List Bool := encSplit 2 g bv bu

/-- The unsatisfiable recombination `(u, u)`. -/
abbrev y12 (g : ℕ) : List Bool := encSplit 2 g bu bu

/-- The unsatisfiable recombination `(v, v)`. -/
abbrev y21 (g : ℕ) : List Bool := encSplit 2 g bv bv

theorem x1_mem (g : ℕ) : x1 g ∈ SAT_dense := (mem_iff g bu bv).2 disjoint_uv
theorem x2_mem (g : ℕ) : x2 g ∈ SAT_dense := (mem_iff g bv bu).2 disjoint_vu
theorem y12_nmem (g : ℕ) : y12 g ∉ SAT_dense := fun h => not_disjoint_uu ((mem_iff g bu bu).1 h)
theorem y21_nmem (g : ℕ) : y21 g ∉ SAT_dense := fun h => not_disjoint_vv ((mem_iff g bv bv).1 h)

/-- **Recombination of silence.** Up to time `3g`, if neither satisfiable instance displays an
answer, neither recombination does: each cell of a recombination is a cell of one of them. -/
theorem crossed_silent (A : WCC) (g t : ℕ) (ht : t ≤ 3 * g)
    (h1 : A.out (x1 g) t = none) (h2 : A.out (x2 g) t = none) :
    A.out (y12 g) t = none ∧ A.out (y21 g) t = none := by
  rw [out_none_iff] at h1 h2
  rw [out_none_iff, out_none_iff]
  constructor
  · intro i
    by_cases hi : i < 12 + 3 * (g : ℤ)
    · rw [← run_agree_left A g t ht bu bv bu i hi]; exact h1 i
    · rw [← run_agree_right A g t ht bv bu bu i (by omega)]; exact h2 i
  · intro i
    by_cases hi : i < 12 + 3 * (g : ℤ)
    · rw [← run_agree_left A g t ht bv bu bv i hi]; exact h2 i
    · rw [← run_agree_right A g t ht bu bv bv i (by omega)]; exact h1 i

/-- **Recombination of acceptance.** Up to time `3g`, an accepting cell of a satisfiable instance
is an accepting cell of one of the recombinations. -/
theorem crossed_accepts (A : WCC) (g t : ℕ) (ht : t ≤ 3 * g)
    (h : A.out (x1 g) t = some true ∨ A.out (x2 g) t = some true) :
    A.out (y12 g) t = some true ∨ A.out (y21 g) t = some true := by
  rw [out_true_iff, out_true_iff] at h
  rw [out_true_iff, out_true_iff]
  rcases h with ⟨i, hi⟩ | ⟨i, hi⟩
  · by_cases hlt : i < 12 + 3 * (g : ℤ)
    · exact Or.inl ⟨i, by rw [← run_agree_left A g t ht bu bv bu i hlt]; exact hi⟩
    · exact Or.inr ⟨i, by rw [← run_agree_right A g t ht bu bv bv i (by omega)]; exact hi⟩
  · by_cases hlt : i < 12 + 3 * (g : ℤ)
    · exact Or.inr ⟨i, by rw [← run_agree_left A g t ht bv bu bv i hlt]; exact hi⟩
    · exact Or.inl ⟨i, by rw [← run_agree_right A g t ht bv bu bu i (by omega)]; exact hi⟩

/-! ### The fooling argument, for any output convention -/

/-- **The recombination argument.** Let `out` be the output streams of a decider of `SAT_dense`
(any model). Let `x1, x2` be satisfiable and `y12, y21` unsatisfiable, and suppose that up to time
`K` silence of `x1` and `x2` implies silence of `y12` and `y21`, and an acceptance by `x1` or `x2`
is an acceptance by `y12` or `y21`. Then neither `x1` nor `x2` displays an answer up to time
`K`. -/
theorem silent_of_recombination {out : List Bool → ℕ → Option Bool} {T : ℕ → ℕ}
    (hdec : ∀ x, DecidesAt (out x) (T x.length) x SAT_dense)
    {x1 x2 y12 y21 : List Bool} (h1 : x1 ∈ SAT_dense) (h2 : x2 ∈ SAT_dense)
    (h12 : y12 ∉ SAT_dense) (h21 : y21 ∉ SAT_dense) (K : ℕ)
    (hsil : ∀ t ≤ K, out x1 t = none → out x2 t = none → out y12 t = none ∧ out y21 t = none)
    (hacc : ∀ t ≤ K, (out x1 t = some true ∨ out x2 t = some true) →
      out y12 t = some true ∨ out y21 t = some true) :
    ∀ t ≤ K, out x1 t = none ∧ out x2 t = none := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    have hprev : ∀ s < t, out x1 s = none ∧ out x2 s = none := fun s hs => ih s hs (by omega)
    have hcross : ∀ s < t, out y12 s = none ∧ out y21 s = none :=
      fun s hs => hsil s (by omega) (hprev s hs).1 (hprev s hs).2
    have hsat : ∀ x, x ∈ SAT_dense → (∀ s < t, out x s = none) → out x t ≠ none →
        out x t = some true := by
      intro x hx hpre hne
      obtain ⟨b, hb, hiff⟩ := hdec x
      obtain ⟨b', hb'⟩ := Option.ne_none_iff_exists'.1 hne
      have e := firstAnswer_unique hb hb' hpre
      rw [hb', ← e, hiff.2 hx]
    have hno : ∀ y, y ∉ SAT_dense → (∀ s < t, out y s = none) → out y t ≠ some true := by
      intro y hy hpre htrue
      obtain ⟨b, hb, hiff⟩ := hdec y
      exact hy (hiff.1 (firstAnswer_unique hb htrue hpre))
    by_contra hcon
    have hans : out x1 t = some true ∨ out x2 t = some true := by
      by_cases hx1 : out x1 t = none
      · have hx2 : out x2 t ≠ none := fun hx2 => hcon ⟨hx1, hx2⟩
        exact Or.inr (hsat _ h2 (fun s hs => (hprev s hs).2) hx2)
      · exact Or.inl (hsat _ h1 (fun s hs => (hprev s hs).1) hx1)
    rcases hacc t ht hans with h | h
    · exact hno _ h12 (fun s hs => (hcross s hs).1) h
    · exact hno _ h21 (fun s hs => (hcross s hs).2) h

/-! ### The depth lower bound -/

/-- **No answer before the light cone closes.** Every WCC that decides `SAT_dense` (within any
time bound) displays no answer on either satisfiable instance at any time `t ≤ 3g`. -/
theorem silent (A : WCC) {T : ℕ → ℕ} (hA : A.Decides SAT_dense T) (g : ℕ) :
    ∀ t ≤ 3 * g, A.out (x1 g) t = none ∧ A.out (x2 g) t = none :=
  silent_of_recombination hA (x1_mem g) (x2_mem g) (y12_nmem g) (y21_nmem g) (3 * g)
    (fun t ht => crossed_silent A g t ht) (fun t ht => crossed_accepts A g t ht)

/-- **Depth lower bound (the model of Part I, Theorem 5.6).** Every WCC that decides `SAT_dense`
within `T` has `T(24 + 6g) ≥ 3g + 1` for every `g`: on inputs of length `N = 24 + 6g` the time
bound is at least `(N − 22)/2`. -/
theorem depth_lower (A : WCC) {T : ℕ → ℕ} (hA : A.Decides SAT_dense T) (g : ℕ) :
    3 * g + 1 ≤ T (24 + 6 * g) := by
  obtain ⟨b, ⟨s, hs, hsb, -⟩, -⟩ := hA (x1 g)
  rw [show (x1 g).length = 24 + 6 * g from length_enc g bu bv] at hs
  by_contra hlt
  rw [(silent A hA g s (by omega)).1] at hsb
  exact Option.noConfusion hsb

/-- **Per-input form.** For every WCC deciding `SAT_dense` and every length threshold `N₀`, some
satisfiable input `x` with `|x| ≥ N₀` receives no answer at any time `s` with
`2s + 22 < |x|`. -/
theorem depth_per_input (A : WCC) {T : ℕ → ℕ} (hA : A.Decides SAT_dense T) (N₀ : ℕ) :
    ∃ x ∈ SAT_dense, N₀ ≤ x.length ∧ ∀ s, 2 * s + 22 < x.length → A.out x s = none := by
  refine ⟨x1 N₀, x1_mem N₀, by rw [length_enc]; omega, fun s hs => ?_⟩
  rw [length_enc] at hs
  exact (silent A hA N₀ s (by omega)).1

/-! ### Controlled devices -/

open PhysicalTMEmbedding in
/-- **Controlled devices.** Every controlled cavity array that decides `SAT_dense` within `T`
rounds, for any parameters of the frozen equation, has `T(24 + 6g) ≥ 3g + 1`. -/
theorem ctrl_depth_lower (L κ β γ τ : ℝ) (D : CtrlDev) {T : ℕ → ℕ}
    (hD : D.Decides L κ β γ τ SAT_dense T) (g : ℕ) : 3 * g + 1 ≤ T (24 + 6 * g) := by
  have hA : D.A.Decides SAT_dense T := by
    intro x
    have hx := hD x
    rwa [show out L κ β γ τ D.E x = D.A.out x from funext (out_eq L κ β γ τ D.E x)] at hx
  exact depth_lower D.A hA g

/-! ### Part I's curvature resource -/

/-- An all-blank configuration stays all-blank. -/
theorem run_blank_forever (A : WCC) {c : ℤ → A.S} (hc : ∀ i, c i = A.blank) :
    ∀ (k : ℕ) (i : ℤ), A.run c k i = A.blank
  | 0, i => hc i
  | k + 1, i => by
    rw [A.run_succ]
    simp only [WCC.step]
    rw [run_blank_forever A hc k (i - 1), run_blank_forever A hc k i,
      run_blank_forever A hc k (i + 1), A.quiescent]

/-- **A deciding WCC is never all-blank before it answers.** If every output up to time `t` is
`none`, some cell is not blank at time `t`: otherwise the run is frozen and never answers. -/
theorem not_all_blank (A : WCC) {L : Set (List Bool)} {T : ℕ → ℕ} (hA : A.Decides L T)
    (x : List Bool) (t : ℕ) (hsil : ∀ s ≤ t, A.out x s = none) :
    ∃ i, A.run (A.init x) t i ≠ A.blank := by
  by_contra hall
  push_neg at hall
  obtain ⟨b, ⟨s, -, hs, -⟩, -⟩ := hA x
  have hnone : A.out x s = none := by
    by_cases hst : s ≤ t
    · exact hsil s hst
    · have hcfg : A.run (A.init x) s = A.run (A.init x) t := by
        funext i
        have hk : s = (s - t) + t := by omega
        rw [hk]
        show (A.step)^[(s - t) + t] (A.init x) i = _
        rw [Function.iterate_add_apply]
        show A.run (A.run (A.init x) t) (s - t) i = _
        rw [run_blank_forever A hall (s - t) i, hall i]
      show A.outCfg (A.run (A.init x) s) = none
      rw [hcfg]
      exact hsil t le_rfl
  rw [hnone] at hs
  exact Option.noConfusion hs

/-- **Curvature is positive while a configuration is not blank.** For an injective embedding, a
non-blank configuration of the run has discrete curvature at least `1` in the window of
`WCC.runCurv`: at the left end of its support the second difference is a nonzero integer. -/
theorem runCurv_pos (A : WCC) (emb : A.S → ℤ) (hemb : Function.Injective emb) (x : List Bool)
    (t : ℕ) (hne : ∃ i, A.run (A.init x) t i ≠ A.blank) : 1 ≤ A.runCurv emb x t := by
  classical
  have hout := A.run_blank_outside x t
  set c := A.run (A.init x) t with hc
  set Sx := (Finset.Icc (-(t : ℤ)) ((x.length : ℤ) + t)).filter (fun i => c i ≠ A.blank)
  have hSne : Sx.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩, hi⟩⟩
    · by_contra h; exact hi (hout i (Or.inl (by omega)))
    · by_contra h; exact hi (hout i (Or.inr (by omega)))
  have hp : Sx.min' hSne ∈ Sx := Finset.min'_mem Sx hSne
  obtain ⟨hpI, hpc⟩ := Finset.mem_filter.1 hp
  rw [Finset.mem_Icc] at hpI
  set p := Sx.min' hSne
  have hblank : ∀ j, j < p → c j = A.blank := by
    intro j hj
    by_contra hcj
    by_cases hjlo : -(t : ℤ) ≤ j
    · have hjS : j ∈ Sx := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hjlo, by omega⟩, hcj⟩
      have := Finset.min'_le Sx j hjS
      omega
    · exact hcj (hout j (Or.inl (by omega)))
  have hlap : A.lap emb c (p - 1) = emb (c p) - emb A.blank := by
    simp only [WCC.lap]
    rw [hblank (p - 1 - 1) (by omega), hblank (p - 1) (by omega), show p - 1 + 1 = p by ring]
    ring
  have hlap_ne : A.lap emb c (p - 1) ≠ 0 := by
    rw [hlap]
    intro h
    exact hpc (hemb (by linarith))
  have hmem : p - 1 ∈ Finset.Icc (-(t : ℤ) - 1) ((x.length : ℤ) + t + 1) :=
    Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hsq : 0 < (A.lap emb c (p - 1)) ^ 2 := by positivity
  unfold WCC.runCurv WCC.curv
  rw [← hc]
  calc (1 : ℤ) ≤ (A.lap emb c (p - 1)) ^ 2 := by omega
    _ ≤ ∑ i ∈ Finset.Icc (-(t : ℤ) - 1) ((x.length : ℤ) + t + 1), (A.lap emb c i) ^ 2 :=
        Finset.single_le_sum (f := fun i => (A.lap emb c i) ^ 2) (fun i _ => sq_nonneg _) hmem

/-- **Curvature budget (Part I's resource).** For every WCC that decides `SAT_dense` and every
injective embedding of its alphabet, the run on the satisfiable instance of length `24 + 6g`
carries discrete curvature at least `1` at each of the times `0, …, 3g`, so its cumulative
curvature up to time `3g` is at least `3g + 1`. -/
theorem curvature_budget_lower (A : WCC) {T : ℕ → ℕ} (hA : A.Decides SAT_dense T)
    (emb : A.S → ℤ) (hemb : Function.Injective emb) (g : ℕ) :
    3 * (g : ℤ) + 1 ≤ ∑ t ∈ Finset.range (3 * g + 1), A.runCurv emb (x1 g) t := by
  have hpos : ∀ t ∈ Finset.range (3 * g + 1), (1 : ℤ) ≤ A.runCurv emb (x1 g) t := by
    intro t ht
    rw [Finset.mem_range] at ht
    exact runCurv_pos A emb hemb (x1 g) t
      (not_all_blank A hA (x1 g) t (fun s hs => (silent A hA g s (by omega)).1))
  have hsum : (∑ _t ∈ Finset.range (3 * g + 1), (1 : ℤ)) = 3 * (g : ℤ) + 1 := by
    simp
  calc 3 * (g : ℤ) + 1 = ∑ _t ∈ Finset.range (3 * g + 1), (1 : ℤ) := hsum.symm
    _ ≤ _ := Finset.sum_le_sum hpos

/-! ### Radius-`r` WCCs -/

/-- **Light cone of radius `r`.** -/
theorem wccr_run_eq_of_agree (A : WCCR) {c d : ℤ → A.S} : ∀ (t : ℕ) (i : ℤ),
    (∀ j : ℤ, i - A.r * t ≤ j → j ≤ i + A.r * t → c j = d j) → A.run c t i = A.run d t i
  | 0, i, h => by
    have := h i (by simp) (by simp)
    simpa [WCCR.run] using this
  | t + 1, i, h => by
    rw [A.run_succ, A.run_succ]
    simp only [WCCR.step]
    congr 1
    funext k
    apply wccr_run_eq_of_agree A t
    intro j h1 h2
    have hk : ((k : ℕ) : ℤ) ≤ 2 * A.r := by have := k.isLt; omega
    have e : (A.r : ℤ) * ((t + 1 : ℕ) : ℤ) = A.r * t + A.r := by push_cast; ring
    apply h j
    · rw [e]; omega
    · rw [e]; omega

theorem wccr_init_agree (A : WCCR) {x y : List Bool} (hl : x.length = y.length) {lo hi : ℤ}
    (h : ∀ j : ℕ, lo ≤ (j : ℤ) → (j : ℤ) ≤ hi → x.getD j false = y.getD j false) :
    ∀ i : ℤ, lo ≤ i → i ≤ hi → A.init x i = A.init y i := by
  intro i h1 h2
  unfold WCCR.init
  exact init1_agree _ _ _ hl h i h1 h2

theorem wccr_run_agree_left (A : WCCR) (g t : ℕ) (ht : A.r * t ≤ 3 * g) (a b b' : Bits 2)
    (i : ℤ) (hi : i < 12 + 3 * g) :
    A.run (A.init (encSplit 2 g a b)) t i = A.run (A.init (encSplit 2 g a b')) t i := by
  have ht' : (A.r : ℤ) * t ≤ 3 * g := by exact_mod_cast ht
  apply wccr_run_eq_of_agree A t i
  intro j hj1 hj2
  exact wccr_init_agree A (by rw [length_enc, length_enc]) (lo := i - A.r * t) (hi := i + A.r * t)
    (fun k hk1 hk2 => getD_left g a b b' k (by omega)) j hj1 hj2

theorem wccr_run_agree_right (A : WCCR) (g t : ℕ) (ht : A.r * t ≤ 3 * g) (a a' b : Bits 2)
    (i : ℤ) (hi : 12 + 3 * g ≤ i) :
    A.run (A.init (encSplit 2 g a b)) t i = A.run (A.init (encSplit 2 g a' b)) t i := by
  have ht' : (A.r : ℤ) * t ≤ 3 * g := by exact_mod_cast ht
  apply wccr_run_eq_of_agree A t i
  intro j hj1 hj2
  exact wccr_init_agree A (by rw [length_enc, length_enc]) (lo := i - A.r * t) (hi := i + A.r * t)
    (fun k hk1 hk2 => getD_right g a a' b k (by omega)) j hj1 hj2

theorem wccr_out_none_iff (A : WCCR) (x : List Bool) (t : ℕ) :
    A.out x t = none ↔
      ∀ i, A.acc (A.run (A.init x) t i) = false ∧ A.rej (A.run (A.init x) t i) = false := by
  classical
  simp only [WCCR.out, WCCR.outCfg, answerOf]
  constructor
  · intro h i
    by_cases ha : ∃ i, A.acc (A.run (A.init x) t i) = true
    · simp [ha] at h
    · by_cases hr : ∃ i, A.rej (A.run (A.init x) t i) = true
      · simp [ha, hr] at h
      · push_neg at ha hr
        exact ⟨by simpa using ha i, by simpa using hr i⟩
  · intro h
    have ha : ¬ ∃ i, A.acc (A.run (A.init x) t i) = true := by
      rintro ⟨i, hi⟩; rw [(h i).1] at hi; exact Bool.false_ne_true hi
    have hr : ¬ ∃ i, A.rej (A.run (A.init x) t i) = true := by
      rintro ⟨i, hi⟩; rw [(h i).2] at hi; exact Bool.false_ne_true hi
    simp [ha, hr]

theorem wccr_out_true_iff (A : WCCR) (x : List Bool) (t : ℕ) :
    A.out x t = some true ↔ ∃ i, A.acc (A.run (A.init x) t i) = true := by
  classical
  simp only [WCCR.out, WCCR.outCfg, answerOf]
  by_cases ha : ∃ i, A.acc (A.run (A.init x) t i) = true
  · simp [ha]
  · by_cases hr : ∃ i, A.rej (A.run (A.init x) t i) = true
    · simp [ha, hr]
    · simp [ha, hr]

/-- **Depth lower bound for radius-`r` WCCs.** Every radius-`r` WCC that decides `SAT_dense`
within `T` has `r · T(24 + 6g) > 3g`. -/
theorem wccr_depth_lower (A : WCCR) {T : ℕ → ℕ} (hA : A.Decides SAT_dense T) (g : ℕ) :
    3 * g < A.r * T (24 + 6 * g) := by
  have hr : 0 < A.r := A.hr
  have hK : A.r * (3 * g / A.r) ≤ 3 * g := Nat.mul_div_le (3 * g) A.r
  have hsil := silent_of_recombination (out := A.out) hA (x1_mem g) (x2_mem g) (y12_nmem g)
    (y21_nmem g) (3 * g / A.r)
    (fun t ht h1 h2 => by
      have htr : A.r * t ≤ 3 * g := le_trans (Nat.mul_le_mul_left _ ht) hK
      rw [wccr_out_none_iff] at h1 h2
      rw [wccr_out_none_iff, wccr_out_none_iff]
      constructor
      · intro i
        by_cases hi : i < 12 + 3 * (g : ℤ)
        · rw [← wccr_run_agree_left A g t htr bu bv bu i hi]; exact h1 i
        · rw [← wccr_run_agree_right A g t htr bv bu bu i (by omega)]; exact h2 i
      · intro i
        by_cases hi : i < 12 + 3 * (g : ℤ)
        · rw [← wccr_run_agree_left A g t htr bv bu bv i hi]; exact h2 i
        · rw [← wccr_run_agree_right A g t htr bu bv bv i (by omega)]; exact h1 i)
    (fun t ht h => by
      have htr : A.r * t ≤ 3 * g := le_trans (Nat.mul_le_mul_left _ ht) hK
      rw [wccr_out_true_iff, wccr_out_true_iff] at h
      rw [wccr_out_true_iff, wccr_out_true_iff]
      rcases h with ⟨i, hi⟩ | ⟨i, hi⟩
      · by_cases hlt : i < 12 + 3 * (g : ℤ)
        · exact Or.inl ⟨i, by rw [← wccr_run_agree_left A g t htr bu bv bu i hlt]; exact hi⟩
        · exact Or.inr ⟨i, by rw [← wccr_run_agree_right A g t htr bu bv bv i (by omega)]; exact hi⟩
      · by_cases hlt : i < 12 + 3 * (g : ℤ)
        · exact Or.inr ⟨i, by rw [← wccr_run_agree_left A g t htr bv bu bv i hlt]; exact hi⟩
        · exact Or.inl ⟨i, by rw [← wccr_run_agree_right A g t htr bv bu bu i (by omega)]; exact hi⟩)
  obtain ⟨b, ⟨s, hs, hsb, -⟩, -⟩ := hA (x1 g)
  rw [show (x1 g).length = 24 + 6 * g from length_enc g bu bv] at hs
  have hsK : 3 * g / A.r < s := by
    by_contra hle
    rw [(hsil s (by omega)).1] at hsb
    exact Option.noConfusion hsb
  calc 3 * g < A.r * (3 * g / A.r + 1) := Nat.lt_mul_div_succ (3 * g) hr
    _ ≤ A.r * T (24 + 6 * g) := Nat.mul_le_mul_left _ (by omega)

/-! ### `(1 + d)`-dimensional WCCs -/

section Dim

variable {d : ℕ}

/-- **Light cone along the input axis.** If two configurations agree on the slab of sites whose
first coordinate lies within `t` of `p.1`, their runs agree at `p` after `t` steps. -/
theorem wccd_run_eq_of_agree (A : WCCD d) {c c' : WCCD.Site d → A.S} : ∀ (t : ℕ) (p : WCCD.Site d),
    (∀ q : WCCD.Site d, p.1 - t ≤ q.1 → q.1 ≤ p.1 + t → c q = c' q) → A.run c t p = A.run c' t p
  | 0, p, h => by
    have := h p (by simp) (by simp)
    simpa [WCCD.run] using this
  | t + 1, p, h => by
    rw [A.run_succ, A.run_succ]
    simp only [WCCD.step]
    congr 1
    funext u
    apply wccd_run_eq_of_agree A t
    intro q h1 h2
    have hu : -1 ≤ WCCD.off u.1 ∧ WCCD.off u.1 ≤ 1 := by
      unfold WCCD.off; have := u.1.isLt; omega
    apply h q
    · push_cast at h1 ⊢; omega
    · push_cast at h2 ⊢; omega

theorem wccd_init_agree (A : WCCD d) {x y : List Bool} (hl : x.length = y.length) {lo hi : ℤ}
    (h : ∀ j : ℕ, lo ≤ (j : ℤ) → (j : ℤ) ≤ hi → x.getD j false = y.getD j false) :
    ∀ q : WCCD.Site d, lo ≤ q.1 → q.1 ≤ hi → A.init x q = A.init y q := by
  intro q h1 h2
  unfold WCCD.init
  by_cases hq : q.2 = 0
  · rw [if_pos hq, if_pos hq]
    exact init1_agree _ _ _ hl h q.1 h1 h2
  · rw [if_neg hq, if_neg hq]

theorem wccd_run_agree_left (A : WCCD d) (g t : ℕ) (ht : t ≤ 3 * g) (a b b' : Bits 2)
    (p : WCCD.Site d) (hi : p.1 < 12 + 3 * g) :
    A.run (A.init (encSplit 2 g a b)) t p = A.run (A.init (encSplit 2 g a b')) t p := by
  apply wccd_run_eq_of_agree A t p
  intro q hq1 hq2
  exact wccd_init_agree A (by rw [length_enc, length_enc]) (lo := p.1 - t) (hi := p.1 + t)
    (fun k hk1 hk2 => getD_left g a b b' k (by omega)) q hq1 hq2

theorem wccd_run_agree_right (A : WCCD d) (g t : ℕ) (ht : t ≤ 3 * g) (a a' b : Bits 2)
    (p : WCCD.Site d) (hi : 12 + 3 * g ≤ p.1) :
    A.run (A.init (encSplit 2 g a b)) t p = A.run (A.init (encSplit 2 g a' b)) t p := by
  apply wccd_run_eq_of_agree A t p
  intro q hq1 hq2
  exact wccd_init_agree A (by rw [length_enc, length_enc]) (lo := p.1 - t) (hi := p.1 + t)
    (fun k hk1 hk2 => getD_right g a a' b k (by omega)) q hq1 hq2

theorem wccd_out_none_iff (A : WCCD d) (x : List Bool) (t : ℕ) :
    A.out x t = none ↔
      ∀ p, A.acc (A.run (A.init x) t p) = false ∧ A.rej (A.run (A.init x) t p) = false := by
  classical
  simp only [WCCD.out, WCCD.outCfg, answerOf]
  constructor
  · intro h p
    by_cases ha : ∃ p, A.acc (A.run (A.init x) t p) = true
    · simp [ha] at h
    · by_cases hr : ∃ p, A.rej (A.run (A.init x) t p) = true
      · simp [ha, hr] at h
      · push_neg at ha hr
        exact ⟨by simpa using ha p, by simpa using hr p⟩
  · intro h
    have ha : ¬ ∃ p, A.acc (A.run (A.init x) t p) = true := by
      rintro ⟨p, hp⟩; rw [(h p).1] at hp; exact Bool.false_ne_true hp
    have hr : ¬ ∃ p, A.rej (A.run (A.init x) t p) = true := by
      rintro ⟨p, hp⟩; rw [(h p).2] at hp; exact Bool.false_ne_true hp
    simp [ha, hr]

theorem wccd_out_true_iff (A : WCCD d) (x : List Bool) (t : ℕ) :
    A.out x t = some true ↔ ∃ p, A.acc (A.run (A.init x) t p) = true := by
  classical
  simp only [WCCD.out, WCCD.outCfg, answerOf]
  by_cases ha : ∃ p, A.acc (A.run (A.init x) t p) = true
  · simp [ha]
  · by_cases hr : ∃ p, A.rej (A.run (A.init x) t p) = true
    · simp [ha, hr]
    · simp [ha, hr]

/-- **Depth lower bound for `(1 + d)`-dimensional WCCs.** Every WCC on `ℤ^(1+d)` that decides
`SAT_dense` within `T` has `T(24 + 6g) ≥ 3g + 1`. -/
theorem wccd_depth_lower (A : WCCD d) {T : ℕ → ℕ} (hA : A.Decides SAT_dense T) (g : ℕ) :
    3 * g + 1 ≤ T (24 + 6 * g) := by
  have hsil := silent_of_recombination (out := A.out) hA (x1_mem g) (x2_mem g) (y12_nmem g)
    (y21_nmem g) (3 * g)
    (fun t ht h1 h2 => by
      rw [wccd_out_none_iff] at h1 h2
      rw [wccd_out_none_iff, wccd_out_none_iff]
      constructor
      · intro p
        by_cases hi : p.1 < 12 + 3 * (g : ℤ)
        · rw [← wccd_run_agree_left A g t ht bu bv bu p hi]; exact h1 p
        · rw [← wccd_run_agree_right A g t ht bv bu bu p (by omega)]; exact h2 p
      · intro p
        by_cases hi : p.1 < 12 + 3 * (g : ℤ)
        · rw [← wccd_run_agree_left A g t ht bv bu bv p hi]; exact h2 p
        · rw [← wccd_run_agree_right A g t ht bu bv bv p (by omega)]; exact h1 p)
    (fun t ht h => by
      rw [wccd_out_true_iff, wccd_out_true_iff] at h
      rw [wccd_out_true_iff, wccd_out_true_iff]
      rcases h with ⟨p, hp⟩ | ⟨p, hp⟩
      · by_cases hlt : p.1 < 12 + 3 * (g : ℤ)
        · exact Or.inl ⟨p, by rw [← wccd_run_agree_left A g t ht bu bv bu p hlt]; exact hp⟩
        · exact Or.inr ⟨p, by rw [← wccd_run_agree_right A g t ht bu bv bv p (by omega)]; exact hp⟩
      · by_cases hlt : p.1 < 12 + 3 * (g : ℤ)
        · exact Or.inr ⟨p, by rw [← wccd_run_agree_left A g t ht bv bu bv p hlt]; exact hp⟩
        · exact Or.inl ⟨p, by rw [← wccd_run_agree_right A g t ht bv bu bu p (by omega)]; exact hp⟩)
  obtain ⟨b, ⟨s, hs, hsb, -⟩, -⟩ := hA (x1 g)
  rw [show (x1 g).length = 24 + 6 * g from length_enc g bu bv] at hs
  by_contra hlt
  rw [(hsil s (by omega)).1] at hsb
  exact Option.noConfusion hsb

end Dim

end PVNP.WCCDepthBound
