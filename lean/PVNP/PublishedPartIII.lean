import PVNP.PartIIIAnalytic

/-!
# Published Part III, Section 2 and Theorem 5.2: the curvature cost of bits

Source: Part III as published (Zenodo record 17783074, PDF of 1 December 2025).

* Definition 2.1 (published): `C_Θ(ψ) = ∫_Ω |Δψ / (ψ + ε)|² dx`, and the separation cost of two
  encodings is `ΔC_Θ(ψ₀, ψ₁) = C_Θ(ψ₁ − ψ₀)` (`costIII`). This is the published integrand, not the
  regularization `Θ_ε` of the revised source (`PartIIIAnalytic.theta`).
* Lemma 2.2 (published) claims that distinct encodings have `ΔC_Θ > 0`. Its proof claims that
  `ψ₀ ≠ ψ₁` forces `Δ(ψ₁ − ψ₀) ≢ 0`.
* Proposition 2.3 (published) claims `C_Θ(ψ_w) ≥ c₀ n` for every physically encoded `n`-bit
  configuration.
* Theorem 5.2 (published) claims `C_Θ(ψ*) ≥ 2^{Ω(n)}` for every physically valid configuration
  representing a satisfying assignment of a Locked Expander instance.

All three fail for constant fields. A constant field has `Δψ = 0`, so its published cost is `0`.
Distinct constants are distinct encodings, and `2ⁿ` distinct constants encode `n` bits injectively.

* `costIII_const`: every constant field has cost `0`.
* `published_lemma22_false`: `ψ₀ ≡ 0`, `ψ₁ ≡ 1` are distinct at every point and `ΔC_Θ(ψ₀, ψ₁) = 0`.
* `published_prop23_false`: for every `c₀ > 0` and `n ≥ 1` there is an injective encoding of
  `n`-bit strings with `C_Θ(ψ_w) = 0 < c₀ n` for every `w`.
* `published_thm52_false`: the same encoding represents every assignment, satisfying or not, at
  cost `0 < c 2^{γn}`, for every `c, γ > 0`.

Theorem 5.3 of Part III (`P_WCC ≠ NP_WCC`) uses Theorem 5.2 in its proof. As a statement it is
exactly `P_TM ≠ NP_TM` (`Published.published_internal_separation_iff`), which is open.
-/

namespace PVNP.Published.PartIII

open MeasureTheory PVNP.PartIIIAnalytic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

open InnerProductSpace in
/-- **Published Definition 2.1**: the curvature cost `C_Θ(ψ) = ∫ |Δψ / (ψ + ε)|²`. -/
noncomputable def costIII (μ : Measure E) (ε : ℝ) (ψ : E → ℂ) : ENNReal :=
  ∫⁻ x, ENNReal.ofReal (‖laplacian ψ x / (ψ x + ε)‖ ^ 2) ∂μ

/-- Every constant field has published curvature cost `0`. -/
theorem costIII_const (μ : Measure E) (ε : ℝ) (c : ℂ) : costIII μ ε (fun _ : E => c) = 0 := by
  unfold costIII
  rw [laplacian_const]
  simp

/-- **Published Lemma 2.2 is false.** The fields `ψ₀ ≡ 0` and `ψ₁ ≡ 1` differ at every point,
yet `ΔC_Θ(ψ₀, ψ₁) = C_Θ(ψ₁ − ψ₀) = 0`. -/
theorem published_lemma22_false (μ : Measure E) (ε : ℝ) :
    (∀ x : E, (fun _ : E => (1 : ℂ)) x ≠ (fun _ : E => (0 : ℂ)) x) ∧
      costIII μ ε ((fun _ : E => (1 : ℂ)) - fun _ : E => (0 : ℂ)) = 0 := by
  refine ⟨fun _ => one_ne_zero, ?_⟩
  have h : ((fun _ : E => (1 : ℂ)) - fun _ : E => (0 : ℂ)) = fun _ : E => (1 - 0 : ℂ) := rfl
  rw [h, costIII_const]

/-- The constant-field encoding of `n`-bit strings: `w` is mapped to the constant field equal to
its index. -/
noncomputable def constEnc (n : ℕ) (w : Fin n → Bool) : E → ℂ :=
  fun _ => ((Fintype.equivFin (Fin n → Bool) w : ℕ) : ℂ)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] in
theorem constEnc_injective [Nonempty E] (n : ℕ) : Function.Injective (constEnc (E := E) n) := by
  intro w w' h
  obtain ⟨x⟩ := ‹Nonempty E›
  have hx := congrFun h x
  simp only [constEnc, Nat.cast_inj] at hx
  exact (Fintype.equivFin (Fin n → Bool)).injective (Fin.ext hx)

/-- **Published Proposition 2.3 is false.** For every `c₀ > 0` and `n ≥ 1`, the constant-field
encoding of `n`-bit strings is injective and every configuration has cost `0 < c₀ n`. -/
theorem published_prop23_false [Nonempty E] (μ : Measure E) (ε : ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (constEnc (E := E) n) ∧
      ∀ w, costIII μ ε (constEnc n w) < ENNReal.ofReal (c₀ * n) := by
  refine ⟨constEnc_injective n, fun w => ?_⟩
  rw [show constEnc (E := E) n w = fun _ : E => ((Fintype.equivFin (Fin n → Bool) w : ℕ) : ℂ)
    from rfl, costIII_const]
  have : (0 : ℝ) < c₀ * n := mul_pos hc₀ (by exact_mod_cast hn)
  exact ENNReal.ofReal_pos.mpr this

/-- **Published Theorem 5.2 is false** for this encoding. Every assignment of `n` variables,
satisfying or not and for every formula, is represented injectively at cost `0 < c 2^{γn}`, for
every `c, γ > 0`. -/
theorem published_thm52_false [Nonempty E] (μ : Measure E) (ε : ℝ) {c γ : ℝ} (hc : 0 < c)
    (n : ℕ) :
    Function.Injective (constEnc (E := E) n) ∧
      ∀ w, costIII μ ε (constEnc n w) < ENNReal.ofReal (c * Real.rpow 2 (γ * n)) := by
  refine ⟨constEnc_injective n, fun w => ?_⟩
  rw [show constEnc (E := E) n w = fun _ : E => ((Fintype.equivFin (Fin n → Bool) w : ℕ) : ℂ)
    from rfl, costIII_const]
  exact ENNReal.ofReal_pos.mpr (mul_pos hc (Real.rpow_pos_of_pos (by norm_num) _))

/-! ### The hypotheses as printed: distinguishability and the direct-sum encoding -/

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- **Distinguishability (§2.1).** `ψ₀ ≡ 0` and `ψ₁ ≡ 1` have squared `L²` distance `μ(Ω) > 0` on a
domain of positive measure. Their gradients vanish, so this is also their squared `H¹` distance,
and the hypothesis `‖ψ₀ − ψ₁‖_{H¹(Ω)} > 0` of Lemma 2.2 holds. -/
theorem published_lemma22_hyp (μ : Measure E) (hμ : μ Set.univ ≠ 0) :
    ∫⁻ x, ENNReal.ofReal (‖(fun _ : E => (1 : ℂ)) x - (fun _ : E => (0 : ℂ)) x‖ ^ 2) ∂μ ≠ 0 := by
  simpa using hμ

/-- The published encoding of §2.2, `ψ_w = ψ_{b₁} ⊕ ⋯ ⊕ ψ_{bₙ}`: bit `i` is the field `ψ_{bᵢ}` on its
own region (the `i`-th copy of the domain), with `ψ₀ ≡ 0` and `ψ₁ ≡ 1` as in Lemma 2.2. -/
def sumEnc (n : ℕ) (w : Fin n → Bool) : Fin n → E → ℂ := fun i _ => if w i then 1 else 0

/-- The published cost of a configuration on spatially separated regions. `C_Θ` integrates a local
density, so on a disjoint union of regions it is the sum of the regions' costs. -/
noncomputable def costSum (μ : Measure E) (ε : ℝ) {n : ℕ} (ψ : Fin n → E → ℂ) : ENNReal :=
  ∑ i, costIII μ ε (ψ i)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] in
theorem sumEnc_injective [Nonempty E] (n : ℕ) : Function.Injective (sumEnc (E := E) n) := by
  intro w w' h
  obtain ⟨x⟩ := ‹Nonempty E›
  funext i
  have hx := congrFun (congrFun h i) x
  simp only [sumEnc] at hx
  cases hw : w i <;> cases hw' : w' i <;> simp_all

theorem costSum_sumEnc (μ : Measure E) (ε : ℝ) (n : ℕ) (w : Fin n → Bool) :
    costSum μ ε (sumEnc n w) = 0 := by
  unfold costSum
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [show sumEnc (E := E) n w i = fun _ : E => (if w i then 1 else 0 : ℂ) from rfl, costIII_const]

/-- **Published Proposition 2.3 is false for the published encoding.** For every `c₀ > 0` and
`n ≥ 1`, the direct-sum encoding of `n`-bit strings on separated regions is injective and costs
`0 < c₀ n`. -/
theorem published_prop23_false_sum [Nonempty E] (μ : Measure E) (ε : ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (sumEnc (E := E) n) ∧
      ∀ w, costSum μ ε (sumEnc n w) < ENNReal.ofReal (c₀ * n) := by
  refine ⟨sumEnc_injective n, fun w => ?_⟩
  rw [costSum_sumEnc]
  exact ENNReal.ofReal_pos.mpr (mul_pos hc₀ (by exact_mod_cast hn))

/-- **Published Theorem 5.2 is false for the published encoding.** Every assignment, in particular
every satisfying assignment of every Locked Expander instance, is represented on separated regions
at cost `0 < c 2^{γn}`, for every `c, γ > 0`. -/
theorem published_thm52_false_sum [Nonempty E] (μ : Measure E) (ε : ℝ) {c γ : ℝ} (hc : 0 < c)
    (n : ℕ) :
    Function.Injective (sumEnc (E := E) n) ∧
      ∀ w, costSum μ ε (sumEnc n w) < ENNReal.ofReal (c * Real.rpow 2 (γ * n)) := by
  refine ⟨sumEnc_injective n, fun w => ?_⟩
  rw [costSum_sumEnc]
  exact ENNReal.ofReal_pos.mpr (mul_pos hc (Real.rpow_pos_of_pos (by norm_num) _))

end PVNP.Published.PartIII
