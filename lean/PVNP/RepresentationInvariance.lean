import PVNP.CubeInterface
import PVNP.EvalGauge
import PVNP.TwoPhasePrefixWriter
import PVNP.MTMCompose
import PVNP.PartIIUniformEquiv
import PVNP.CookLevinUniform

/-!
# Representation-independent invariants are exactly as hard as `P_TM ≠ NP_TM` (#100, #101)

A lower-bound measure is **representation-independent** when it does not change under a
polynomial-time change of encoding of the problem. This module makes that notion precise with
polynomial-time many-one (Karp) reductions on the native Turing machines of Part II
(`PartIIUniform.FP`) and proves what such invariants can and cannot do.

**Reductions on native machines.**
* `FP_decide`: the characteristic word `x ↦ [1_L(x)]` of every `L ∈ P_TM` is polynomial-time
  computable (answer writer of Part II).
* `mem_P_TM_of_FP_decide`: conversely, if `x ↦ [1_L(x)]` is polynomial-time computable then
  `L ∈ P_TM` (a one-cell uniform WCC whose encoder writes that bit, then `P_disc ⊆ P_TM`).
* `FP_select`: `x ↦ (if x ∈ L then y₁ else y₀)` is polynomial-time computable for `L ∈ P_TM` and
  fixed words `y₀, y₁` (answer writer composed with the bounded-prefix writer of Part II).
* `ManyOne`, `mem_P_TM_of_manyOne` (closure of `P_TM` under reductions), `manyOne_of_mem_P_TM`
  (every language of `P_TM` reduces to every nontrivial language), `pequiv_of_mem_P_TM`: all
  nontrivial languages of `P_TM` are polynomially equivalent.

**The invariance–separation theorem.** Call a property of languages `Invariant` when it is
preserved by polynomial-time equivalence.
* `invariant_const_on_P`: an invariant property is constant on the nontrivial languages of
  `P_TM`.
* `P_ne_NP_of_invariant`: if an invariant property holds for `SAT_dense` and fails for one
  nontrivial language of `P_TM`, then `P_TM ≠ NP_TM`.
* `separating_invariant_iff`: **an invariant separating `SAT_dense` from some nontrivial
  polynomial-time language exists if and only if `P_TM ≠ NP_TM`**. The forward direction says that
  any such invariant already proves the separation; the backward direction is witnessed by
  membership in `P_TM` itself.

So a representation-independent resource invariant cannot be weaker than the classical question:
establishing that it separates *is* establishing `P_TM ≠ NP_TM`. This is a theorem, not a choice
of definition.

**Geometric measures are representations, not invariants.** `PARITY` and `firstBit` (the first bit
is `1`) are both nontrivial languages of `P_TM`, hence polynomially equivalent (`parity_equiv_firstBit`).
* `cubeExcess_not_invariant`: every slice of `firstBit` has cube interface `B→ = 2ⁿ`
  (`firstBit_interface`), while the slices of `PARITY` have `n 2ⁿ`; the property "some slice has
  cube interface above `2ⁿ`" holds for `PARITY` and fails for `firstBit`.
* `orderExcess_not_invariant`: every slice of `firstBit` has a threshold representation of
  interaction order `1` (`firstBit_threshold`), while the order-2 slice of `PARITY` has none.

The two invariants that Part I proposes for I-2 (interaction order) and I-32 (interface measure)
therefore change under a polynomial-time re-encoding of the same problem. They are properties of
a representation, and by the theorem above no lower bound on them can transfer to time unless it
is first made invariant, at which point it is the classical question.
-/

namespace PVNP.RepresentationInvariance

open PVNP.Discrete PVNP.PartIITuring PVNP.PartIIUniform Classical

/-! ## 1. Characteristic words -/

/-- **Deciders give characteristic words.** For `L ∈ P_TM`, the map `x ↦ [1_L(x)]` is
polynomial-time computable on the native machine. -/
theorem FP_decide {L : Set (List Bool)} (h : L ∈ P_TM) : FP fun x => [decide (x ∈ L)] := by
  obtain ⟨M, c, k, -, -, hT, hL⟩ := P_TM_subset_P_Turing h
  refine ⟨M.answerWriter, 2 * (Polynomial.C c * (Polynomial.X + 1) ^ k) + 2, fun x => ?_⟩
  obtain ⟨T, hTc, hf⟩ := hT x
  have hacc : decide (x ∈ L) = decide ((M.run (M.init x) T).q = M.qacc) :=
    Bool.decide_congr ((hL x).symm.trans (M.accepts_iff_of_firstHalt hf))
  show M.answerWriter.Outputs x [decide (x ∈ L)] _
  rw [hacc]
  refine MTM.outputs_mono (M.answerWriter_outputs x hf) ?_
  have := cmax_le_poly c k x.length
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at this ⊢
  omega

/-- The one-cell uniform machine whose encoder writes the bit `1_L(x)`, given that the
characteristic word is polynomial-time computable. -/
noncomputable def bitCell (L : Set (List Bool)) (hL : FP fun x => [decide (x ∈ L)]) : UWCC where
  d := 1
  d_pos := le_rfl
  r := 0
  S := Bool
  sbd := false
  U := fun nb => nb (fun _ => ⟨0, by norm_num⟩)
  w := 1
  bits b := [b]
  bits_len _ := rfl
  bits_inj := fun _ _ h => by simpa using h
  R := fun _ => 0
  Λ := fun _ => {0}
  decΛ := fun _ i => decidable_of_iff (i = 0) Set.mem_singleton_iff.symm
  margin := by
    intro n i hi k
    rw [Set.mem_singleton_iff] at hi
    subst hi; simp
  enc x _ := decide (x ∈ L)
  dec _ C := some (C 0)
  lat_fp := ⟨latMTM, Polynomial.C 3, fun y => by
    simp only [latCode, boxIdx_one_zero, site_one_zero, List.replicate_zero, List.nil_append,
      List.map_cons, List.map_nil, Set.mem_singleton_iff, decide_true, Polynomial.eval_C]
    exact latMTM_outputs y⟩
  enc_fp := by
    obtain ⟨M', p, hM'⟩ := hL
    refine ⟨M', p, fun x => ?_⟩
    simp only [cfgCode, boxIdx_one_zero, site_one_zero, Set.mem_singleton_iff, decide_true,
      List.filter_cons_of_pos, List.filter_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    exact hM' x
  dec_fp := ⟨decMTM, 2 * Polynomial.X + 6, fun n C => by
    simp only [cfgCode, boxIdx_one_zero, site_one_zero, Set.mem_singleton_iff, decide_true,
      List.filter_cons_of_pos, List.filter_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    simpa [decOut] using decMTM_outputs n (C 0)⟩

/-- **Characteristic words give deciders.** If `x ↦ [1_L(x)]` is polynomial-time computable on
the native machine, then `L ∈ P_TM`. -/
theorem mem_P_TM_of_FP_decide {L : Set (List Bool)} (hL : FP fun x => [decide (x ∈ L)]) :
    L ∈ P_TM := by
  apply P_disc_subset_P_TM
  refine ⟨bitCell L hL, 0, fun x =>
    ⟨0, Nat.zero_le _, fun s hs => absurd hs (Nat.not_lt_zero _), decide (x ∈ L), ?_, ?_⟩⟩
  · show some ((bitCell L hL).init x 0) = _
    simp [UWCC.init, bitCell]
  · rw [decide_eq_true_iff]

theorem mem_P_TM_iff_FP_decide (L : Set (List Bool)) :
    L ∈ P_TM ↔ FP fun x => [decide (x ∈ L)] :=
  ⟨FP_decide, mem_P_TM_of_FP_decide⟩

/-! ## 2. Selection between two fixed words -/

/-- Read the first cell and write `y₁` if it holds `1`, otherwise `y₀`. -/
def selWord (y₀ y₁ : List Bool) (mem : TwoPhasePrefixWriter.Memory 1) : List Bool :=
  if mem 0 = some true then y₁ else y₀

theorem FP_sel (y₀ y₁ : List Bool) :
    FP fun z => if z.head? = some true then y₁ else y₀ := by
  set w := max y₀.length y₁.length
  refine ⟨TwoPhasePrefixWriter.machine 1 w (selWord y₀ y₁), Polynomial.C (2 * 1 + 2 + w + 1),
    fun z => ?_⟩
  have hmem : selWord y₀ y₁ (TwoPhasePrefixWriter.memoryAt z 1) =
      if z.head? = some true then y₁ else y₀ := by
    simp only [selWord, TwoPhasePrefixWriter.memoryAt]
    cases z <;> simp
  have hw : (selWord y₀ y₁ (TwoPhasePrefixWriter.memoryAt z 1)).length ≤ w := by
    simp only [selWord]
    split_ifs <;> omega
  have h := TwoPhasePrefixWriter.outputs (selWord y₀ y₁) z hw
  rw [hmem] at h
  simpa using h

/-- **Selection.** For `L ∈ P_TM` and fixed words `y₀, y₁`, the map
`x ↦ if x ∈ L then y₁ else y₀` is polynomial-time computable. -/
theorem FP_select {L : Set (List Bool)} (h : L ∈ P_TM) (y₀ y₁ : List Bool) :
    FP fun x => if x ∈ L then y₁ else y₀ := by
  have hc := FP_compose (FP_decide h) (FP_sel y₀ y₁)
  have he : ((fun z : List Bool => if z.head? = some true then y₁ else y₀) ∘
      fun x => [decide (x ∈ L)]) = fun x => if x ∈ L then y₁ else y₀ := by
    funext x
    by_cases hx : x ∈ L <;> simp [hx]
  rwa [he] at hc

/-! ## 3. Many-one reductions -/

/-- Polynomial-time many-one (Karp) reducibility on the native machine. -/
def ManyOne (L K : Set (List Bool)) : Prop :=
  ∃ f : List Bool → List Bool, FP f ∧ ∀ x, x ∈ L ↔ f x ∈ K

/-- Polynomial-time equivalence. -/
def PEquiv (L K : Set (List Bool)) : Prop := ManyOne L K ∧ ManyOne K L

/-- A language with a member and a non-member. -/
def Nontrivial (L : Set (List Bool)) : Prop := (∃ y, y ∈ L) ∧ ∃ y, y ∉ L

theorem ManyOne.trans {L K J : Set (List Bool)} (h₁ : ManyOne L K) (h₂ : ManyOne K J) :
    ManyOne L J := by
  obtain ⟨f, hf, hfL⟩ := h₁
  obtain ⟨g, hg, hgK⟩ := h₂
  exact ⟨g ∘ f, FP_compose hf hg, fun x => (hfL x).trans (hgK (f x))⟩

theorem PEquiv.symm {L K : Set (List Bool)} (h : PEquiv L K) : PEquiv K L := ⟨h.2, h.1⟩

theorem PEquiv.trans {L K J : Set (List Bool)} (h₁ : PEquiv L K) (h₂ : PEquiv K J) :
    PEquiv L J := ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- **`P_TM` is closed under reductions.** -/
theorem mem_P_TM_of_manyOne {L K : Set (List Bool)} (h : ManyOne L K) (hK : K ∈ P_TM) :
    L ∈ P_TM := by
  obtain ⟨f, hf, hfL⟩ := h
  apply mem_P_TM_of_FP_decide
  have hc := FP_compose hf (FP_decide hK)
  have he : ((fun z => [decide (z ∈ K)]) ∘ f) = fun x => [decide (x ∈ L)] := by
    funext x
    simp only [Function.comp_apply, List.cons.injEq, and_true]
    exact Bool.decide_congr (hfL x).symm
  rwa [he] at hc

/-- **Every polynomial-time language reduces to every nontrivial language.** -/
theorem manyOne_of_mem_P_TM {L K : Set (List Bool)} (hL : L ∈ P_TM) (hK : Nontrivial K) :
    ManyOne L K := by
  obtain ⟨⟨y₁, hy₁⟩, ⟨y₀, hy₀⟩⟩ := hK
  refine ⟨fun x => if x ∈ L then y₁ else y₀, FP_select hL y₀ y₁, fun x => ?_⟩
  by_cases hx : x ∈ L <;> simp [hx, hy₁, hy₀]

/-- **All nontrivial polynomial-time languages are polynomially equivalent.** -/
theorem pequiv_of_mem_P_TM {L K : Set (List Bool)} (hL : L ∈ P_TM) (hK : K ∈ P_TM)
    (hLn : Nontrivial L) (hKn : Nontrivial K) : PEquiv L K :=
  ⟨manyOne_of_mem_P_TM hL hKn, manyOne_of_mem_P_TM hK hLn⟩

/-! ## 4. The invariance–separation theorem -/

/-- A property of languages that does not change under polynomial-time equivalence: a
representation-independent property. -/
def Invariant (Φ : Set (List Bool) → Prop) : Prop :=
  ∀ L K, PEquiv L K → (Φ L ↔ Φ K)

/-- An invariant property is constant on the nontrivial languages of `P_TM`. -/
theorem invariant_const_on_P {Φ : Set (List Bool) → Prop} (hΦ : Invariant Φ)
    {L K : Set (List Bool)} (hL : L ∈ P_TM) (hK : K ∈ P_TM) (hLn : Nontrivial L)
    (hKn : Nontrivial K) : Φ L ↔ Φ K :=
  hΦ L K (pequiv_of_mem_P_TM hL hK hLn hKn)

/-- `SAT_dense` is nontrivial. -/
theorem SAT_dense_nontrivial : Nontrivial SATV.SAT_dense :=
  ⟨⟨_, CubeInterface.wordOf_mem true []⟩, ⟨_, CubeInterface.not_mem_empty_clause []⟩⟩

/-- `PARITY` is a nontrivial language of `P_TM`. -/
theorem PARITY_nontrivial : Nontrivial CubeInterface.PARITY :=
  ⟨⟨[true], rfl⟩, ⟨[], fun h => Bool.noConfusion h⟩⟩

/-- `firstBit` is a nontrivial language of `P_TM`. -/
theorem firstBit_nontrivial : Nontrivial SweepReg.Ev.firstBit :=
  ⟨⟨[true], rfl⟩, ⟨[], fun h => Option.noConfusion h⟩⟩

/-- **An invariant that separates proves the separation.** If an invariant property holds for
`SAT_dense` and fails for one nontrivial language of `P_TM`, then `P_TM ≠ NP_TM`. -/
theorem P_ne_NP_of_invariant {Φ : Set (List Bool) → Prop} (hΦ : Invariant Φ)
    (hSAT : Φ SATV.SAT_dense) {L₀ : Set (List Bool)} (hL₀ : L₀ ∈ P_TM) (hn : Nontrivial L₀)
    (hL₀Φ : ¬ Φ L₀) : P_TM ≠ NP_TM := by
  intro hPNP
  have hS : SATV.SAT_dense ∈ P_TM := CookLevin.Gen.SAT_mem_P_TM_iff.2 hPNP
  exact hL₀Φ ((invariant_const_on_P hΦ hS hL₀ SAT_dense_nontrivial hn).1 hSAT)

/-- Membership in `P_TM` is an invariant property. -/
theorem notMem_P_TM_invariant : Invariant fun L => L ∉ P_TM := fun _ _ h =>
  ⟨fun hL hK => hL (mem_P_TM_of_manyOne h.1 hK), fun hK hL => hK (mem_P_TM_of_manyOne h.2 hL)⟩

/-- **The invariance–separation theorem.** A representation-independent property separating
`SAT_dense` from some nontrivial polynomial-time language exists if and only if
`P_TM ≠ NP_TM`. -/
theorem separating_invariant_iff :
    (∃ Φ : Set (List Bool) → Prop, Invariant Φ ∧ Φ SATV.SAT_dense ∧
      ∃ L₀ ∈ P_TM, Nontrivial L₀ ∧ ¬ Φ L₀) ↔ P_TM ≠ NP_TM := by
  constructor
  · rintro ⟨Φ, hΦ, hS, L₀, hL₀, hn, hL₀Φ⟩
    exact P_ne_NP_of_invariant hΦ hS hL₀ hn hL₀Φ
  · intro hne
    refine ⟨fun L => L ∉ P_TM, notMem_P_TM_invariant, fun hS => hne
      (CookLevin.Gen.SAT_mem_P_TM_iff.1 hS), CubeInterface.PARITY, CubeInterface.PARITY_mem_P_TM,
      PARITY_nontrivial, fun h => h CubeInterface.PARITY_mem_P_TM⟩

/-! ## 5. Geometric measures change under re-encoding -/

/-- `PARITY` and `firstBit` are polynomially equivalent. -/
theorem parity_equiv_firstBit : PEquiv CubeInterface.PARITY SweepReg.Ev.firstBit :=
  pequiv_of_mem_P_TM CubeInterface.PARITY_mem_P_TM SweepReg.Ev.firstBit_mem_P_TM
    PARITY_nontrivial firstBit_nontrivial

/-- The slices of `firstBit` read the first coordinate. -/
theorem slice_firstBit {n : ℕ} (x : Fin (n + 1) → Bool) :
    NaturalProofs.slice SweepReg.Ev.firstBit (n + 1) x = x 0 := by
  unfold NaturalProofs.slice SweepReg.Ev.firstBit
  rw [List.ofFn_succ]
  cases h : x 0 <;> simp

/-- **Cube interface of `firstBit`.** Only the first direction separates, so `B→ = 2^(n+1)` on the
slice of length `n + 1`. -/
theorem firstBit_interface (n : ℕ) :
    PartIII.directedBoundaryCount (NaturalProofs.slice SweepReg.Ev.firstBit (n + 1)) =
      2 ^ (n + 1) := by
  unfold PartIII.directedBoundaryCount PartIII.directionalBoundaryCount
  rw [Fin.sum_univ_succ]
  have h0 : (Finset.univ.filter fun x : PartIII.Assignment (n + 1) =>
      NaturalProofs.slice SweepReg.Ev.firstBit (n + 1) x ≠
        NaturalProofs.slice SweepReg.Ev.firstBit (n + 1) (PartIII.flip x 0)) = Finset.univ := by
    apply Finset.filter_true_of_mem
    intro x _
    rw [slice_firstBit, slice_firstBit]
    simp [PartIII.flip]
  have hs : ∀ i : Fin n, (Finset.univ.filter fun x : PartIII.Assignment (n + 1) =>
      NaturalProofs.slice SweepReg.Ev.firstBit (n + 1) x ≠
        NaturalProofs.slice SweepReg.Ev.firstBit (n + 1) (PartIII.flip x i.succ)) = ∅ := by
    intro i
    apply Finset.filter_false_of_mem
    intro x _
    rw [slice_firstBit, slice_firstBit]
    simp [PartIII.flip, Function.update, (Fin.succ_ne_zero i).symm]
  rw [h0, Finset.sum_congr rfl fun i _ => by rw [hs i], Finset.card_univ]
  simp [PartIII.Assignment]

/-- The property "some slice has cube interface above `2ⁿ`". -/
def CubeExcess (L : Set (List Bool)) : Prop :=
  ∃ n, 2 ^ n < PartIII.directedBoundaryCount (NaturalProofs.slice L n)

theorem cubeExcess_PARITY : CubeExcess CubeInterface.PARITY := by
  refine ⟨2, ?_⟩
  rw [CubeInterface.PARITY_interface]
  norm_num

theorem not_cubeExcess_firstBit : ¬ CubeExcess SweepReg.Ev.firstBit := by
  rintro ⟨n, hn⟩
  cases n with
  | zero =>
    have : PartIII.directedBoundaryCount (NaturalProofs.slice SweepReg.Ev.firstBit 0) = 0 := by
      simp [PartIII.directedBoundaryCount]
    omega
  | succ n =>
    rw [firstBit_interface] at hn
    exact lt_irrefl _ hn

/-- **The I-32 cube invariant is not representation-independent**: it holds for `PARITY` and fails
for the polynomially equivalent `firstBit`. -/
theorem cubeExcess_not_invariant : ¬ Invariant CubeExcess := fun h =>
  not_cubeExcess_firstBit ((h _ _ parity_equiv_firstBit).1 cubeExcess_PARITY)

/-- A threshold representation of the slice of `L` at length `n` with interaction order `k`. -/
def HasThreshold (L : Set (List Bool)) (n k : ℕ) : Prop :=
  ∃ (g : (Fin n → Bool) → ℝ) (θ : ℝ), InterferenceOrder.OrderLE k g ∧
    ∀ z : Fin n → Bool, (List.ofFn z ∈ L ↔ θ < g z)

/-- Every slice of `firstBit` has a threshold representation of interaction order `1`. -/
theorem firstBit_threshold (n : ℕ) : HasThreshold SweepReg.Ev.firstBit n 1 := by
  cases n with
  | zero =>
    refine ⟨fun _ => 0, 0, ⟨[], by simp, fun _ => by simp⟩, fun z => ?_⟩
    simp [SweepReg.Ev.firstBit]
  | succ n =>
    refine ⟨fun z => if z 0 then 1 else 0, 0, ⟨[({0}, fun z => if z 0 then 1 else 0)], ?_, ?_⟩, ?_⟩
    · intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨by simp, fun x y hxy => ?_⟩
      show (if x 0 = true then (1 : ℝ) else 0) = if y 0 = true then 1 else 0
      rw [hxy 0 (Finset.mem_singleton_self 0)]
    · intro z; simp
    · intro z
      simp only [SweepReg.Ev.firstBit, Set.mem_setOf_eq, List.ofFn_succ, List.head?_cons,
        Option.some.injEq]
      cases z 0 <;> simp

/-- The property "some slice needs interaction order at least `2`". -/
def OrderExcess (L : Set (List Bool)) : Prop := ∃ n, ¬ HasThreshold L n 1

theorem orderExcess_PARITY : OrderExcess CubeInterface.PARITY :=
  ⟨2, fun ⟨_, θ, hg, h⟩ => CubeInterface.PARITY_no_threshold 2 (by norm_num) hg θ h⟩

/-- **The I-2 order invariant is not representation-independent**: it holds for `PARITY` and fails
for the polynomially equivalent `firstBit`. -/
theorem orderExcess_not_invariant : ¬ Invariant OrderExcess := fun h => by
  obtain ⟨n, hn⟩ := (h _ _ parity_equiv_firstBit).1 orderExcess_PARITY
  exact hn (firstBit_threshold n)

end PVNP.RepresentationInvariance
