import PVNP.LandscapeAccess
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.Powerset

/-!
# The algebrization barrier: query lower bounds for algebraic oracles (#100)

Aaronson and Wigderson (ACM Trans. Comput. Theory 1 (2009), art. 2) refined relativization.
A method *algebrizes* if it still works when the machine on one side is given a low-degree
extension `Ã` of the oracle `A` over a field: a polynomial agreeing with `A` on Boolean points.
Arithmetization-based results (`IP = PSPACE`, interactive proofs, low-degree testing) algebrize.
They showed that algebrizing methods cannot prove `P ≠ NP`, nor `P = NP`.

The core of their lower bounds (Lemma 4.2 and its multiquadratic corollary) is a query bound,
proved here over **every field** `F`, for the adaptive batched strategies of `LandscapeAccess`
querying points of `F^n`:

* `exists_vanishing_extension`: for every set `Y ⊆ F^n` with fewer than `2ⁿ` points there are a
  Boolean point `z₀` and a polynomial `P` of degree at most two in each variable
  (`MultiQuadratic`) that vanishes on `Y` and extends the indicator of `z₀`.
* `algebraic_query_lower_bound`: a strategy that queries fewer than `2ⁿ` points on the zero
  oracle cannot tell the zero function's extension from such a `P`.
* `no_algebraic_OR`: no strategy with fewer than `2ⁿ` queries decides whether a Boolean function
  has a `1`, given an arbitrary multiquadratic extension. With Boolean access the same question has
  one-query certificates.

**The extension type matters** (`midpoint_detects`). Over a field of characteristic zero the
*multilinear* extension of `A` at the midpoint `(1/2, …, 1/2)` equals `2^{-n} Σ_z A(z)`, so one
query decides whether `A` has a `1`. This is why the barrier is stated for multiquadratic
extensions, as in Aaronson–Wigderson.

**Consequence for this repository.** The WCT field evaluates the energy landscape at continuous
amplitudes, an algebraic extension of the Boolean landscape. For the black-box needle landscapes
of `LandscapeAccess`, multiquadratic extension access still costs `2ⁿ` evaluations, while the
multilinear extension at the midpoint gives the landscape's average in one evaluation. A physical
mechanism that reads averages of this kind is an arithmetization, and arithmetization algebrizes.

**Scope.** This module proves the query-complexity core. The complexity-class statements of
Aaronson–Wigderson (`NP^A ⊄ P^Ã` by diagonalization, `NP^Ã ⊆ P^A` for a PSPACE-type oracle) need
oracle machines that the repository does not have; they are cited, not formalized.
-/

namespace PVNP.Algebrization

open MvPolynomial Finset PVNP.LandscapeAccess

variable {F : Type} [Field F] {n : ℕ}

/-- The Boolean point of `F^n` with coordinates `z`. -/
def bpt (z : Fin n → Bool) : Fin n → F := fun i => if z i then 1 else 0

/-- `P` extends the Boolean function `A`: on every Boolean point it takes the value of `A`. -/
def Extends (P : MvPolynomial (Fin n) F) (A : (Fin n → Bool) → Bool) : Prop :=
  ∀ z, eval (bpt z) P = if A z then 1 else 0

/-- Degree at most two in every variable. -/
def MultiQuadratic (P : MvPolynomial (Fin n) F) : Prop := ∀ i, P.degreeOf i ≤ 2

/-! ## Multilinear polynomials from coefficient vectors -/

/-- The multilinear polynomial `Σ_S c_S ∏_{i ∈ S} X_i`. -/
noncomputable def ml (c : Finset (Fin n) → F) : MvPolynomial (Fin n) F :=
  ∑ S, C (c S) * ∏ i ∈ S, X i

theorem eval_ml (c : Finset (Fin n) → F) (y : Fin n → F) :
    eval y (ml c) = ∑ S, c S * ∏ i ∈ S, y i := by
  simp [ml]

theorem degreeOf_ml_le (c : Finset (Fin n) → F) (i : Fin n) : (ml c).degreeOf i ≤ 1 := by
  classical
  refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun S _ => ?_)
  refine (degreeOf_C_mul_le _ i _).trans ((degreeOf_prod_le i S _).trans ?_)
  simp only [degreeOf_X]
  rw [Finset.sum_ite_eq]
  split_ifs <;> omega

/-- Evaluation of coefficient vectors at the points of `Y`. -/
def evMap (Y : Finset (Fin n → F)) : (Finset (Fin n) → F) →ₗ[F] (Y → F) where
  toFun c y := ∑ S, c S * ∏ i ∈ S, (y : Fin n → F) i
  map_add' c c' := by
    funext y
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    funext y
    simp [Finset.mul_sum, mul_assoc]

/-- A nonzero coefficient vector vanishing on fewer than `2ⁿ` points exists. -/
theorem exists_coeff_vanishing (Y : Finset (Fin n → F)) (hY : Y.card < 2 ^ n) :
    ∃ c : Finset (Fin n) → F, c ≠ 0 ∧ ∀ y ∈ Y, ∑ S, c S * ∏ i ∈ S, y i = 0 := by
  classical
  have hker : LinearMap.ker (evMap Y) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_finset, Fintype.card_fin, Fintype.card_coe]
    exact hY
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).1 hker
  refine ⟨c, hc0, fun y hy => ?_⟩
  have := congrFun (LinearMap.mem_ker.1 hc) ⟨y, hy⟩
  simpa [evMap] using this

/-- The product of `0/1` indicators of `T` over `S` is the indicator of `S ⊆ T`. -/
theorem prod_bpt (S T : Finset (Fin n)) :
    ∏ i ∈ S, (bpt (F := F) (fun j => decide (j ∈ T))) i = if S ⊆ T then 1 else 0 := by
  classical
  split_ifs with h
  · exact Finset.prod_eq_one fun i hi => by simp [bpt, h hi]
  · obtain ⟨i, hiS, hiT⟩ := Finset.not_subset.1 h
    exact Finset.prod_eq_zero hiS (by simp [bpt, hiT])

/-- **Multilinear uniqueness on the cube.** A coefficient vector whose multilinear polynomial
vanishes at every Boolean point is zero. -/
theorem coeff_eq_zero_of_cube (c : Finset (Fin n) → F)
    (h : ∀ T : Finset (Fin n), ∑ S, c S * ∏ i ∈ S, (bpt (F := F) (fun j => decide (j ∈ T))) i = 0) :
    c = 0 := by
  classical
  funext T
  refine Finset.strongInduction (p := fun T => c T = 0) (fun T ih => ?_) T
  have hT := h T
  simp only [prod_bpt, mul_ite, mul_one, mul_zero] at hT
  rw [← Finset.sum_filter] at hT
  rw [Finset.sum_eq_single_of_mem T (by simp) fun S hS hne =>
    ih S (Finset.ssubset_iff_subset_ne.2 ⟨(Finset.mem_filter.1 hS).2, hne⟩)] at hT
  exact hT

/-! ## Point indicators -/

/-- The multilinear indicator polynomial of the Boolean point `z₀`. -/
noncomputable def delta (z₀ : Fin n → Bool) : MvPolynomial (Fin n) F :=
  ∏ i, if z₀ i then X i else 1 - X i

theorem eval_delta (z₀ z : Fin n → Bool) :
    eval (bpt z) (delta (F := F) z₀) = if z = z₀ then 1 else 0 := by
  classical
  simp only [delta, eval_prod]
  split_ifs with h
  · subst h
    exact Finset.prod_eq_one fun i _ => by cases hz : z i <;> simp [bpt, hz]
  · obtain ⟨i, hi⟩ : ∃ i, z i ≠ z₀ i := by
      by_contra hn
      push_neg at hn
      exact h (funext hn)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases hz : z i <;> cases hz₀ : z₀ i <;> simp_all [bpt]

theorem degreeOf_delta_le (z₀ : Fin n → Bool) (i : Fin n) : (delta (F := F) z₀).degreeOf i ≤ 1 := by
  classical
  refine (degreeOf_prod_le i _ _).trans ?_
  have hj : ∀ j, (if z₀ j then (X j : MvPolynomial (Fin n) F) else 1 - X j).degreeOf i ≤
      if i = j then 1 else 0 := by
    intro j
    have hX : (X j : MvPolynomial (Fin n) F).degreeOf i = if i = j then 1 else 0 := degreeOf_X i j
    by_cases hz : z₀ j = true
    · rw [if_pos hz, hX]
    · rw [if_neg hz]
      refine (degreeOf_sub_le i _ _).trans ?_
      rw [← C_1, degreeOf_C, hX]
      simp
  refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
  rw [Finset.sum_ite_eq]
  simp

/-! ## The vanishing extension -/

/-- **Aaronson–Wigderson, multiquadratic form of Lemma 4.2.** For fewer than `2ⁿ` points of
`F^n` there is a Boolean point `z₀` and a multiquadratic extension of its indicator vanishing at
all the points. -/
theorem exists_vanishing_extension (Y : Finset (Fin n → F)) (hY : Y.card < 2 ^ n) :
    ∃ (z₀ : Fin n → Bool) (P : MvPolynomial (Fin n) F), MultiQuadratic P ∧
      Extends P (fun z => decide (z = z₀)) ∧ ∀ y ∈ Y, eval y P = 0 := by
  classical
  obtain ⟨c, hc0, hcY⟩ := exists_coeff_vanishing Y hY
  -- the multilinear polynomial of `c` is nonzero at some Boolean point
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fin n),
      ∑ S, c S * ∏ i ∈ S, (bpt (F := F) (fun j => decide (j ∈ T))) i ≠ 0 := by
    by_contra hn
    push_neg at hn
    exact hc0 (coeff_eq_zero_of_cube c hn)
  set z₀ : Fin n → Bool := fun j => decide (j ∈ T)
  set m₀ : F := eval (bpt z₀) (ml c)
  have hm₀ : m₀ ≠ 0 := by rw [show m₀ = eval (bpt z₀) (ml c) from rfl, eval_ml]; exact hT
  refine ⟨z₀, C m₀⁻¹ * ml c * delta z₀, fun i => ?_, fun z => ?_, fun y hy => ?_⟩
  · calc (C m₀⁻¹ * ml c * delta z₀).degreeOf i
        ≤ (C m₀⁻¹ * ml c).degreeOf i + (delta (F := F) z₀).degreeOf i := degreeOf_mul_le _ _ _
      _ ≤ (ml c).degreeOf i + 1 := Nat.add_le_add (degreeOf_C_mul_le _ _ _) (degreeOf_delta_le _ _)
      _ ≤ 2 := by have := degreeOf_ml_le c i; omega
  · simp only [eval_mul, eval_C, eval_delta, decide_eq_true_eq]
    by_cases hz : z = z₀
    · rw [if_pos hz, mul_one, hz]
      exact inv_mul_cancel₀ hm₀
    · rw [if_neg hz, mul_zero]
  · simp only [eval_mul, eval_C, eval_ml, hcY y hy, mul_zero, zero_mul]

/-! ## Query lower bounds -/

theorem extends_zero : Extends (0 : MvPolynomial (Fin n) F) (fun _ => false) := fun z => by simp

theorem multiQuadratic_zero : MultiQuadratic (0 : MvPolynomial (Fin n) F) := fun i => by
  rw [degreeOf_zero]
  omega

section Queries

variable [DecidableEq F]

/-- **Algebraic query lower bound.** A strategy that queries fewer than `2ⁿ` points on the zero
oracle answers the same on some multiquadratic extension of a point indicator. -/
theorem algebraic_query_lower_bound (S : Strat (Fin n → F) F) (hS : S.cost (fun _ => 0) < 2 ^ n) :
    ∃ (z₀ : Fin n → Bool) (P : MvPolynomial (Fin n) F), MultiQuadratic P ∧
      Extends P (fun z => decide (z = z₀)) ∧ S.run (fun y => eval y P) = S.run (fun _ => 0) := by
  obtain ⟨z₀, P, hq, hext, hvan⟩ := exists_vanishing_extension (S.seen fun _ => 0)
    (lt_of_le_of_lt (Strat.card_seen_le_cost _ S) hS)
  exact ⟨z₀, P, hq, hext, (Strat.run_eq_of_agree S fun y hy => (hvan y hy).symm).1⟩

/-- **No algebrizing `OR` decider.** No strategy with fewer than `2ⁿ` queries decides, from an
arbitrary multiquadratic extension, whether a Boolean function has a `1`. -/
theorem no_algebraic_OR (S : Strat (Fin n → F) F) (hS : S.cost (fun _ => 0) < 2 ^ n) :
    ¬ ∀ (A : (Fin n → Bool) → Bool) (P : MvPolynomial (Fin n) F), MultiQuadratic P →
      Extends P A → (S.run (fun y => eval y P) = true ↔ ∃ z, A z = true) := by
  intro h
  have h0 := h (fun _ => false) 0 multiQuadratic_zero extends_zero
  simp only [map_zero, Bool.false_eq_true, exists_const, iff_false] at h0
  obtain ⟨z₀, P, hq, hext, hrun⟩ := algebraic_query_lower_bound S hS
  have h1 := h _ P hq hext
  rw [hrun] at h1
  exact h0 (h1.2 ⟨z₀, by simp⟩)

end Queries

/-- With Boolean access the same question has one-query certificates: a point `z` with
`A z = true`, checked by evaluating the extension at `bpt z`. -/
theorem boolean_certificate (A : (Fin n → Bool) → Bool) (P : MvPolynomial (Fin n) F)
    (hP : Extends P A) : (∃ z, A z = true) ↔ ∃ z, eval (bpt z) P = 1 := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, by rw [hP z, hz, if_pos rfl]⟩
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [hP z] at hz
    by_contra hA
    rw [Bool.not_eq_true] at hA
    rw [hA, if_neg (by simp)] at hz
    exact zero_ne_one hz

/-! ## Multilinear extensions are different -/

/-- The multilinear extension of `A`. -/
noncomputable def mle (A : (Fin n → Bool) → Bool) : MvPolynomial (Fin n) F :=
  ∑ z, C (if A z then 1 else 0) * delta z

theorem mle_extends (A : (Fin n → Bool) → Bool) : Extends (mle (F := F) A) A := by
  classical
  intro z
  simp only [mle, eval_sum, eval_mul, eval_C, eval_delta, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

/-- The midpoint `(1/2, …, 1/2)`. -/
noncomputable def mid : Fin n → F := fun _ => 1 / 2

/-- **One midpoint query.** Over a field of characteristic zero, the multilinear extension at the
midpoint is nonzero exactly when `A` has a `1`. -/
theorem midpoint_detects [CharZero F] (A : (Fin n → Bool) → Bool) :
    eval mid (mle (F := F) A) ≠ 0 ↔ ∃ z, A z = true := by
  classical
  have hdelta : ∀ z₀ : Fin n → Bool, eval (mid (n := n)) (delta (F := F) z₀) = (1 / 2) ^ n := by
    intro z₀
    simp only [delta, eval_prod]
    rw [show ((1 : F) / 2) ^ n = ∏ _i : Fin n, (1 / 2 : F) by simp]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases z₀ i <;> simp [mid]; norm_num
  have hsum : eval (mid (n := n)) (mle (F := F) A) =
      ((univ.filter fun z => A z = true).card : F) * (1 / 2) ^ n := by
    simp only [mle, eval_sum, eval_mul, eval_C, hdelta, ← Finset.sum_mul]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum]
  have h2 : ((1 : F) / 2) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  constructor
  · intro h
    have hc : (univ.filter fun z => A z = true).card ≠ 0 := by
      intro h0
      apply h
      rw [h0, Nat.cast_zero, zero_mul]
    obtain ⟨z, hz⟩ := Finset.card_ne_zero.1 hc
    exact ⟨z, (Finset.mem_filter.1 hz).2⟩
  · rintro ⟨z, hz⟩
    refine mul_ne_zero ?_ h2
    exact_mod_cast (Finset.card_pos.2 ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ z, hz⟩⟩).ne'

theorem degreeOf_mle_le (A : (Fin n → Bool) → Bool) (i : Fin n) : (mle (F := F) A).degreeOf i ≤ 1 :=
  (degreeOf_sum_le i _ _).trans
    (Finset.sup_le fun z _ => (degreeOf_C_mul_le _ i _).trans (degreeOf_delta_le z i))

end PVNP.Algebrization
