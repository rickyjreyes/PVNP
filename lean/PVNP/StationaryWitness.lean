import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Algebra.Module.Multilinear.Topology
import PVNP.LockedExpanderScope

/-!
# I-32 in the published stationary-witness semantics (#102)

Source: Part I, DOI 10.5281/zenodo.17743607 (published PDF MD5
`4ed0dd9e874a6064d85dfae111069383`): equation (8) (the curvature operator
`Θ[ψ] = −∇²ψ / (ψ + ε e^{−α|ψ|²})`), equation (9) (the Lyapunov functional
`E₀[ψ] = ∫_Ω |∇ψ|² + |Θ[ψ]|²`), Definition K.1 (witnesses are the weak stationary points of `E₀`
under the boundary data `E(x)`; "no dynamics are assumed; only stationarity is used"),
Definition K.2 (`C_Θ(f) = inf_E sup_x inf_{ψ ∈ Ψ_E(x)} ‖Θ[ψ]‖²_{L²}`), Lemma K.4 and Lemma L.1 (the
separator–curvature inequality `∫_Ω |Θ[ψ]|² ≥ κ₀ H^{d−1}(∂R)` for every stationary `ψ` with decision
region `R = {y ∈ Ω : V(ψ(y)) ≥ τ}`), the pin encoding `ψ|_Γ ∈ {ψ₀, ψ₁}` with `ψ₁ > ψ₀ > 0`
(Appendix K, p. 93), Definition L.2 and Proposition L.3.

`LockedExpanderScope` states the published propositions for the frozen time-dependent readout
model. This module uses the published **stationary** semantics. It keeps the actual functional
`E₀`, the actual operator `Θ`, complex fields, any finite-dimensional real inner product space `E`
(so every `d`, including `d ≤ 3`), any domain `Ω`, and Dirichlet boundary data.

**Definitions.**
* `gradSq ψ y = Σᵢ ‖∂ᵢψ(y)‖²` in an orthonormal basis, `theta ε α ψ` = `Θ[ψ]`,
  `energy ε α Ω ψ` = `E₀[ψ]`, `thetaCost ε α Ω ψ` = `‖Θ[ψ]‖²_{L²(Ω)}`.
* `IsStationary ε α Ω ψ`: the first variation `d/ds E₀[ψ + sφ]` exists and vanishes at `s = 0`
  for every `C²` test field `φ` with compact support in `Ω`. This test class contains `C_c^∞(Ω)`,
  so the condition is at least as strong as weak stationarity.
* `witnesses ε α Ω g` = `Ψ_E(x)` for the Dirichlet datum `g = E(x)`: the stationary fields that are
  continuous on `closure Ω` and equal to `g` on `∂Ω`.
* `region V τ Ω ψ = {y ∈ Ω : τ ≤ V(ψ y)}` and `interface = ∂(region) ∩ Ω`.

**Results.**
* `energy_nonneg`, `energy_const`: `E₀ ≥ 0` and `E₀[c] = 0`. A constant field is a global
  minimizer of `E₀` over all fields, so it is stationary for any test class that admits first
  variations. `const_isStationary` proves the formal condition directly from a quadratic bound
  on `E₀[c + sφ]`.
* `affine_isStationary`, `affine_interface`, `lemmaL1_refuted`: **Lemma K.4 and Lemma L.1 are
  refuted** in `d = 1`. On `Ω = (0, 1)` the affine field `ψ₀ + (ψ₁ − ψ₀) y` with the pin data
  `ψ(0) = ψ₀`, `ψ(1) = ψ₁` is a stationary witness with `Θ ≡ 0`. Its decision region for the
  midpoint threshold has exactly one interface point, `H⁰ = 1`, so `∫|Θ|² ≥ κ₀ H⁰(∂R)` fails for
  every `κ₀ > 0`. `lemmaL10_refuted` gives the same counterexample for the exact hypotheses of
  Lemma L.10 (a `[0, 1]`-valued evaluation with a fixed Lipschitz constant, here `clampEval`).
  The same profile in one coordinate is a counterexample in `d = 2, 3`. Only `d = 1` is
  formalized, because higher dimensions need `H^{d−1}` of a hyperplane slice.
* `constDevice_*`: the charged constant device of a language `L`. On input `x` it imposes the
  pin value `ψ₁` on all of `∂Ω` if `x ∈ L` and `ψ₀` otherwise. Every witness reads the correct
  bit on every boundary point (`constDevice_reads`), the trace has Lipschitz constant `0`
  (`constDevice_lipschitz`), and the constant field is a witness with `Θ ≡ 0` and empty interface
  (`constDevice_witness`).
* `published_L3_refuted`, `published_L13_refuted`: for every formula family with polynomially
  many clauses, the evaluation problem quantified over in the proof of Proposition L.3 has a
  device admissible under Definition L.2. Its description is a polynomial-size circuit family
  (`LockedExpanderScope.assignLang_mem_Ppoly`), its traces are constant, and the class is closed
  under projections (`CircuitCookLevin.Ppoly_of_projection`). Every input has a stationary witness
  with **no interface** and **zero curvature cost**. Hence Propositions L.3, L.6 and L.11 (some
  input forces interface measure `c 2^{γn}` for every witness) and the bound
  `C_Θ(F_n) ≥ 2^{Ω(n)}` of Lemma K.5 and Lemma L.13 fail in the published semantics. This is
  unconditional and independent of Lemma L.9.
* `stationaryGrowth_iff`, `stationaryGrowth_SAT_P_ne_NP`: the I-32 interface hypothesis,
  restricted to charged constant devices with a polynomial-size description, is **equivalent** to
  `L ∉ Ppoly` for an open domain with nonempty boundary. For dense SAT it is exactly
  `SAT_dense ∉ Ppoly` and implies `P_TM ≠ NP_TM`. The dense-SAT reading of I-32 stays open; the
  frozen-model analogue is `LockedExpanderScope.expanderGrowthNU_SAT_iff`.
-/

open MeasureTheory Filter Topology Set InnerProductSpace

namespace PVNP.StationaryWitness

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `|∇ψ|² = Σᵢ ‖∂ᵢψ‖²` in the standard orthonormal basis (complex fields allowed). -/
noncomputable def gradSq (ψ : E → ℂ) (y : E) : ℝ :=
  ∑ i, ‖fderiv ℝ ψ y (stdOrthonormalBasis ℝ E i)‖ ^ 2

/-- The denominator `ψ + ε e^{−α|ψ|²}` of the curvature operator. -/
noncomputable def denom (ε α : ℝ) (z : ℂ) : ℂ :=
  z + ((ε * Real.exp (-α * ‖z‖ ^ 2) : ℝ) : ℂ)

/-- The WCT curvature operator `Θ[ψ] = −∇²ψ / (ψ + ε e^{−α|ψ|²})` (Part I, equation (8)). -/
noncomputable def theta (ε α : ℝ) (ψ : E → ℂ) (y : E) : ℂ :=
  -(Δ ψ y) / denom ε α (ψ y)

/-- The decision region `R = {y ∈ Ω : V(ψ(y)) ≥ τ}` of Lemma K.4. -/
def region (V : ℂ → ℝ) (τ : ℝ) (Ω : Set E) (ψ : E → ℂ) : Set E :=
  {y | y ∈ Ω ∧ τ ≤ V (ψ y)}

/-- The separating interface `∂R ∩ Ω`. -/
def interface (V : ℂ → ℝ) (τ : ℝ) (Ω : Set E) (ψ : E → ℂ) : Set E :=
  frontier (region V τ Ω ψ) ∩ Ω

theorem gradSq_nonneg (ψ : E → ℂ) (y : E) : 0 ≤ gradSq ψ y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- A field with constant derivative has zero Laplacian. -/
theorem laplacian_eq_zero_of_fderiv_const {ψ : E → ℂ} {L : E →L[ℝ] ℂ}
    (h : ∀ y, fderiv ℝ ψ y = L) (y : E) : Δ ψ y = 0 := by
  have hf : fderiv ℝ ψ = Function.const E L := funext h
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp [iteratedFDeriv_two_apply, hf, fderiv_const]

theorem laplacian_const (c : ℂ) (y : E) : Δ (fun _ : E => c) y = 0 :=
  laplacian_eq_zero_of_fderiv_const (L := 0) (fun y => by simp) y

theorem gradSq_const (c : ℂ) (y : E) : gradSq (fun _ : E => c) y = 0 := by
  simp [gradSq]

theorem theta_const (ε α : ℝ) (c : ℂ) (y : E) : theta ε α (fun _ : E => c) y = 0 := by
  simp [theta, laplacian_const]

/-- A zero first derivative from a quadratic bound. -/
theorem hasDerivAt_zero_of_sq_bound {f : ℝ → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (h : ∀ s : ℝ, |s| < δ → |f s - f 0| ≤ C * s ^ 2) : HasDerivAt f 0 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have h1 : (fun s : ℝ => f (0 + s) - f 0 - s • (0 : ℝ)) =O[𝓝 0] (fun s : ℝ => s ^ 2) := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
    have hs' : |s| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hs
    rw [zero_add, smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg s)]
    exact h s hs'
  exact h1.trans_isLittleO (Asymptotics.isLittleO_pow_id (by norm_num))

omit [FiniteDimensional ℝ E] in
/-- Derivative of a variation `ψ + sφ`. -/
theorem fderiv_add_smul {ψ φ : E → ℂ} {y : E} (hψ : DifferentiableAt ℝ ψ y)
    (hφ : DifferentiableAt ℝ φ y) (s : ℝ) :
    fderiv ℝ (fun z => ψ z + s • φ z) y = fderiv ℝ ψ y + s • fderiv ℝ φ y := by
  exact (hψ.hasFDerivAt.add (hφ.hasFDerivAt.const_smul s)).fderiv

/-- Laplacian of a variation `ψ + sφ`. -/
theorem laplacian_add_smul {ψ φ : E → ℂ} {y : E} (hψ : ContDiffAt ℝ 2 ψ y)
    (hφ : ContDiffAt ℝ 2 φ y) (s : ℝ) :
    Δ (fun z => ψ z + s • φ z) y = Δ ψ y + s • Δ φ y := by
  have h1 : (fun z => ψ z + s • φ z) = ψ + s • φ := rfl
  have h2 : ContDiffAt ℝ 2 (s • φ) y := hφ.const_smul s
  rw [h1, hψ.laplacian_add h2, laplacian_smul s hφ]

/-- Outside the support of a test field its derivative and Laplacian vanish. -/
theorem fderiv_laplacian_eq_zero_of_notMem {φ : E → ℂ} {y : E} (hy : y ∉ tsupport φ) :
    fderiv ℝ φ y = 0 ∧ Δ φ y = 0 := by
  have h0 : φ =ᶠ[𝓝 y] fun _ => (0 : ℂ) := notMem_tsupport_iff_eventuallyEq.1 hy
  refine ⟨?_, ?_⟩
  · rw [h0.fderiv_eq]; simp
  · rw [(laplacian_congr_nhds h0).self_of_nhds, laplacian_const]

theorem continuous_laplacian {φ : E → ℂ} (hφ : ContDiff ℝ 2 φ) : Continuous (Δ φ) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine continuous_finset_sum _ fun i _ => ?_
  exact (hφ.continuous_iteratedFDeriv (m := 2) le_rfl).eval_const _

theorem continuous_gradSq {φ : E → ℂ} (hφ : ContDiff ℝ 2 φ) : Continuous (gradSq φ) := by
  unfold gradSq
  refine continuous_finset_sum _ fun i _ => ?_
  exact (((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const).norm).pow 2

theorem continuous_denom (ε α : ℝ) : Continuous (denom ε α) := by
  unfold denom
  fun_prop

/-- The real part of the denominator is at least the real part of the field when `ε ≥ 0`. -/
theorem re_le_denom_re {ε : ℝ} (hε : 0 ≤ ε) (α : ℝ) (z : ℂ) : z.re ≤ (denom ε α z).re := by
  simp only [denom, Complex.add_re, Complex.ofReal_re]
  have := Real.exp_pos (-α * ‖z‖ ^ 2)
  nlinarith

/-- The energy density of a variation `c + sφ` of a constant field. -/
theorem density_const_var {φ : E → ℂ} (hφ : ContDiff ℝ 2 φ) (ε α : ℝ) (c : ℂ) (s : ℝ) (y : E) :
    gradSq (fun z => c + s • φ z) y + ‖theta ε α (fun z => c + s • φ z) y‖ ^ 2 =
      s ^ 2 * (gradSq φ y + ‖Δ φ y‖ ^ 2 / ‖denom ε α (c + s • φ y)‖ ^ 2) := by
  have hd : DifferentiableAt ℝ φ y := (hφ.differentiable (by norm_num)) y
  have hf : fderiv ℝ (fun z => c + s • φ z) y = s • fderiv ℝ φ y := by
    rw [fderiv_const_add, fderiv_fun_const_smul hd]
  have hl : Δ (fun z => c + s • φ z) y = s • Δ φ y := by
    have := laplacian_add_smul (ψ := fun _ => c) (y := y) contDiffAt_const hφ.contDiffAt s
    simpa [laplacian_const] using this
  simp only [gradSq, theta, hf, hl, ContinuousLinearMap.smul_apply, norm_smul, norm_div, norm_neg,
    Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
  rw [← Finset.mul_sum]
  ring

section Measure

variable [MeasureSpace E]

/-- The Lyapunov functional `E₀[ψ] = ∫_Ω |∇ψ|² + |Θ[ψ]|²` (Part I, equation (9)). -/
noncomputable def energy (ε α : ℝ) (Ω : Set E) (ψ : E → ℂ) : ℝ :=
  ∫ y in Ω, (gradSq ψ y + ‖theta ε α ψ y‖ ^ 2)

/-- The curvature cost `‖Θ[ψ]‖²_{L²(Ω)}` of Definition K.2. -/
noncomputable def thetaCost (ε α : ℝ) (Ω : Set E) (ψ : E → ℂ) : ℝ :=
  ∫ y in Ω, ‖theta ε α ψ y‖ ^ 2

/-- Test fields: `C²`, compactly supported, with support inside `Ω` (this contains `C_c^∞(Ω)`). -/
def IsTest (Ω : Set E) (φ : E → ℂ) : Prop :=
  ContDiff ℝ 2 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- Weak stationarity of `E₀` (Definition K.1): the first variation vanishes in every test
direction. -/
def IsStationary (ε α : ℝ) (Ω : Set E) (ψ : E → ℂ) : Prop :=
  ∀ φ : E → ℂ, IsTest Ω φ →
    HasDerivAt (fun s : ℝ => energy ε α Ω (fun y => ψ y + s • φ y)) 0 0

/-- The witness set `Ψ_E(x)` for the Dirichlet datum `g = E(x)` (Definition K.1). -/
def witnesses (ε α : ℝ) (Ω : Set E) (g : E → ℂ) : Set (E → ℂ) :=
  {ψ | ContinuousOn ψ (closure Ω) ∧ (∀ y ∈ frontier Ω, ψ y = g y) ∧ IsStationary ε α Ω ψ}

theorem energy_nonneg (ε α : ℝ) (Ω : Set E) (ψ : E → ℂ) : 0 ≤ energy ε α Ω ψ :=
  integral_nonneg fun y => add_nonneg (gradSq_nonneg ψ y) (sq_nonneg _)

theorem thetaCost_nonneg (ε α : ℝ) (Ω : Set E) (ψ : E → ℂ) : 0 ≤ thetaCost ε α Ω ψ :=
  integral_nonneg fun _ => sq_nonneg _

/-- `E₀` vanishes at every constant field, which is therefore a global minimizer. -/
theorem energy_const (ε α : ℝ) (Ω : Set E) (c : ℂ) : energy ε α Ω (fun _ => c) = 0 := by
  simp [energy, gradSq_const, theta_const]

theorem thetaCost_const (ε α : ℝ) (Ω : Set E) (c : ℂ) : thetaCost ε α Ω (fun _ => c) = 0 := by
  simp [thetaCost, theta_const]

/-- **Constant fields are weak stationary points of `E₀`** (any domain, any dimension, any
`α`, any `ε ≥ 0`, any positive level). -/
theorem const_isStationary [BorelSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)] {ε : ℝ}
    (hε : 0 ≤ ε)
    (α : ℝ) (Ω : Set E) {c : ℝ} (hc : 0 < c) : IsStationary ε α Ω (fun _ => (c : ℂ)) := by
  rintro φ ⟨hφ, hφc, -⟩
  obtain ⟨Bφ, hBφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hK : IsCompact (tsupport φ) := hφc
  obtain ⟨Bg, hBg⟩ := hK.exists_bound_of_continuousOn (continuous_gradSq hφ).continuousOn
  obtain ⟨BΔ, hBΔ⟩ := hK.exists_bound_of_continuousOn (continuous_laplacian hφ).continuousOn
  have hKm : MeasurableSet (tsupport φ) := (isClosed_tsupport φ).measurableSet
  set M : ℝ := Bg + BΔ ^ 2 / (c / 2) ^ 2 with hM
  set C : ℝ := ∫ y in Ω, (tsupport φ).indicator (fun _ => M) y with hC
  have hint : Integrable ((tsupport φ).indicator (fun _ => M)) (volume.restrict Ω) := by
    refine Integrable.restrict ?_
    rw [integrable_indicator_iff hKm]
    exact integrableOn_const hK.measure_lt_top.ne
  set δ : ℝ := c / (2 * (|Bφ| + 1)) with hδ
  have hδpos : 0 < δ := by positivity
  have hδeq : δ * (|Bφ| + 1) = c / 2 := by
    rw [hδ]; field_simp
  have hE : ∀ t : ℝ, energy ε α Ω (fun y => (c : ℂ) + t • φ y) =
      t ^ 2 * ∫ y in Ω, (gradSq φ y + ‖Δ φ y‖ ^ 2 / ‖denom ε α ((c : ℂ) + t • φ y)‖ ^ 2) := by
    intro t
    simp only [energy]
    rw [← integral_const_mul]
    congr 1
    funext y
    exact density_const_var hφ ε α c t y
  refine hasDerivAt_zero_of_sq_bound (f := fun t => energy ε α Ω (fun y => (c : ℂ) + t • φ y))
    (C := C) hδpos fun s hs => ?_
  dsimp only
  rw [hE s, hE 0]
  have hI0 : 0 ≤ ∫ y in Ω, (gradSq φ y + ‖Δ φ y‖ ^ 2 / ‖denom ε α ((c : ℂ) + s • φ y)‖ ^ 2) :=
    integral_nonneg fun y => add_nonneg (gradSq_nonneg φ y) (by positivity)
  have hIC : ∫ y in Ω, (gradSq φ y + ‖Δ φ y‖ ^ 2 / ‖denom ε α ((c : ℂ) + s • φ y)‖ ^ 2) ≤ C := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun y => ?_) hint
      (Eventually.of_forall fun y => ?_)
    · exact add_nonneg (gradSq_nonneg φ y) (by positivity)
    · by_cases hy : y ∈ tsupport φ
      · rw [indicator_of_mem hy]
        have h1 : gradSq φ y ≤ Bg := le_trans (le_abs_self _) (by simpa using hBg y hy)
        have h2 : ‖Δ φ y‖ ≤ BΔ := hBΔ y hy
        have h3 : c / 2 ≤ ‖denom ε α ((c : ℂ) + s • φ y)‖ := by
          have hre := re_le_denom_re hε α ((c : ℂ) + s • φ y)
          have hn := Complex.re_le_norm (denom ε α ((c : ℂ) + s • φ y))
          have hre1 : ((c : ℂ) + s • φ y).re = c + s * (φ y).re := by simp
          have hre2 : |s * (φ y).re| ≤ |s| * ‖φ y‖ := by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (φ y)) (abs_nonneg s)
          have hφy : ‖φ y‖ ≤ |Bφ| + 1 := by linarith [hBφ y, le_abs_self Bφ]
          have hsφ : |s| * ‖φ y‖ ≤ δ * (|Bφ| + 1) :=
            mul_le_mul hs.le hφy (norm_nonneg _) hδpos.le
          linarith [neg_abs_le (s * (φ y).re)]
        have h4 : ‖Δ φ y‖ ^ 2 / ‖denom ε α ((c : ℂ) + s • φ y)‖ ^ 2 ≤ BΔ ^ 2 / (c / 2) ^ 2 := by
          have hc2 : 0 < c / 2 := by positivity
          gcongr
        show gradSq φ y + _ ≤ M
        rw [hM]; linarith
      · rw [indicator_of_notMem hy]
        obtain ⟨hf0, hl0⟩ := fderiv_laplacian_eq_zero_of_notMem hy
        simp [gradSq, hf0, hl0]
  have hsq : (0 : ℝ) ^ 2 = 0 := by norm_num
  rw [hsq, zero_mul, sub_zero, abs_of_nonneg (mul_nonneg (sq_nonneg s) hI0)]
  nlinarith [mul_le_mul_of_nonneg_left hIC (sq_nonneg s)]

end Measure

end General

/-! ## The charged constant device in the stationary semantics -/

section Device

open PVNP.Circuits PVNP.LockedExpanderScope PVNP.PartI PVNP.Discrete

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)]

open Classical in
/-- The pin level of a language: `ψ₁` on members, `ψ₀` otherwise (Appendix K, p. 93). -/
noncomputable def level (ψ₀ ψ₁ : ℝ) (L : Set (List Bool)) (x : List Bool) : ℝ :=
  if x ∈ L then ψ₁ else ψ₀

/-- The charged constant device of `L`: on input `x` the Dirichlet datum is the constant
`level x` on all of `∂Ω`. Its description is a circuit family for `L`. -/
noncomputable def constDevice (ψ₀ ψ₁ : ℝ) (L : Set (List Bool)) (x : List Bool) : E → ℂ :=
  fun _ => ((level ψ₀ ψ₁ L x : ℝ) : ℂ)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [IsFiniteMeasureOnCompacts (volume : Measure E)] in
/-- Definition L.2(2): the trace of the device is constant (Lipschitz constant `0`, the zeroth
harmonic on every cell). -/
theorem constDevice_lipschitz (ψ₀ ψ₁ : ℝ) (L : Set (List Bool)) (x : List Bool) :
    LipschitzWith 0 (constDevice (E := E) ψ₀ ψ₁ L x) :=
  LipschitzWith.const _

theorem level_pos {ψ₀ ψ₁ : ℝ} (h0 : 0 < ψ₀) (h01 : ψ₀ < ψ₁) (L : Set (List Bool))
    (x : List Bool) : 0 < level ψ₀ ψ₁ L x := by
  unfold level; split_ifs <;> linarith

theorem level_read {ψ₀ ψ₁ τ : ℝ} (hτ0 : ψ₀ < τ) (hτ1 : τ ≤ ψ₁) (L : Set (List Bool))
    (x : List Bool) : τ ≤ level ψ₀ ψ₁ L x ↔ x ∈ L := by
  unfold level
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => hτ1⟩
  · exact ⟨fun h' => absurd h' (not_le.2 hτ0), fun h' => absurd h' h⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [IsFiniteMeasureOnCompacts (volume : Measure E)] in
/-- The interface of a constant field in an open domain is empty. -/
theorem interface_const {Ω : Set E} (hΩ : IsOpen Ω) (V : ℂ → ℝ) (τ : ℝ) (z : ℂ) :
    interface V τ Ω (fun _ => z) = ∅ := by
  unfold interface region
  by_cases h : τ ≤ V z
  · have : {y | y ∈ Ω ∧ τ ≤ V z} = Ω := by ext y; simp [h]
    rw [this, hΩ.frontier_eq]
    ext y; simp
  · have : {y | y ∈ Ω ∧ τ ≤ V z} = ∅ := by ext y; simp [h]
    rw [this, frontier_empty, empty_inter]

omit [BorelSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)] in
/-- **Readout.** Every witness of the device, constant or not, carries the encoded bit at every
boundary point, so a boundary output segment reads membership in `L` correctly. -/
theorem constDevice_reads {ε α ψ₀ ψ₁ τ : ℝ} {Ω : Set E} (hτ0 : ψ₀ < τ) (hτ1 : τ ≤ ψ₁)
    (L : Set (List Bool)) (x : List Bool) {ψ : E → ℂ}
    (hψ : ψ ∈ witnesses ε α Ω (constDevice ψ₀ ψ₁ L x)) {y : E} (hy : y ∈ frontier Ω) :
    τ ≤ (ψ y).re ↔ x ∈ L := by
  rw [hψ.2.1 y hy]
  simpa [constDevice] using level_read hτ0 hτ1 L x

/-- **The constant witness.** For every input the constant field is a stationary witness of the
device with zero curvature cost, zero energy and, for open `Ω`, no interface. -/
theorem constDevice_witness {ε : ℝ} (hε : 0 ≤ ε) (α : ℝ) {Ω : Set E} (hΩ : IsOpen Ω)
    {ψ₀ ψ₁ : ℝ} (h0 : 0 < ψ₀) (h01 : ψ₀ < ψ₁) (V : ℂ → ℝ) (τ : ℝ) (L : Set (List Bool))
    (x : List Bool) :
    constDevice ψ₀ ψ₁ L x ∈ witnesses ε α Ω (constDevice ψ₀ ψ₁ L x) ∧
      thetaCost ε α Ω (constDevice ψ₀ ψ₁ L x) = 0 ∧ energy ε α Ω (constDevice ψ₀ ψ₁ L x) = 0 ∧
      interface V τ Ω (constDevice ψ₀ ψ₁ L x) = ∅ :=
  ⟨⟨continuousOn_const, fun _ _ => rfl,
      const_isStationary hε α Ω (level_pos h0 h01 L x)⟩,
    thetaCost_const ε α Ω _, energy_const ε α Ω _, interface_const hΩ V τ _⟩

/-- The I-32 interface hypothesis for a language `L` in the stationary semantics, restricted to
charged constant devices with a polynomial-size description that read `L` correctly at the
boundary. The published hypothesis quantifies over all admissible encodings, so it implies this
restricted form. -/
def StationaryGrowth (ε α : ℝ) (Ω : Set E) (τ ψ₀ ψ₁ : ℝ) (μ : Measure E) (L : Set (List Bool)) :
    Prop :=
  ∀ L' ∈ Ppoly, (∀ x, ∀ ψ ∈ witnesses ε α Ω (constDevice ψ₀ ψ₁ L' x), ∀ y ∈ frontier Ω,
      (τ ≤ (ψ y).re ↔ x ∈ L)) →
    ∃ c > (0 : ℝ), ∃ γ : ℝ, ∃ x : List Bool, ∀ ψ ∈ witnesses ε α Ω (constDevice ψ₀ ψ₁ L' x),
      c * 2 ^ (γ * x.length) ≤ (μ (interface Complex.re τ Ω ψ)).toReal

/-- The stationary interface hypothesis for `L` implies `L ∉ Ppoly`. -/
theorem not_Ppoly_of_stationaryGrowth {ε : ℝ} (hε : 0 ≤ ε) (α : ℝ) {Ω : Set E} (hΩ : IsOpen Ω)
    {τ ψ₀ ψ₁ : ℝ} (h0 : 0 < ψ₀) (h01 : ψ₀ < ψ₁) (hτ0 : ψ₀ < τ) (hτ1 : τ ≤ ψ₁) (μ : Measure E)
    {L : Set (List Bool)} (h : StationaryGrowth ε α Ω τ ψ₀ ψ₁ μ L) : L ∉ Ppoly := by
  intro hL
  obtain ⟨c, hc, γ, x, hx⟩ :=
    h L hL fun x ψ hψ y hy => constDevice_reads hτ0 hτ1 L x hψ hy
  obtain ⟨hw, -, -, hI⟩ := constDevice_witness hε α hΩ h0 h01 Complex.re τ L x
  have := hx _ hw
  rw [hI, measure_empty, ENNReal.toReal_zero] at this
  have : 0 < c * (2 : ℝ) ^ (γ * x.length) := by positivity
  linarith

/-- **Published Propositions L.3, L.6 and L.11 fail in the stationary semantics.** For every
formula family with polynomially many clauses the evaluation problem quantified over in the
proof of Proposition L.3 has an admissible device (polynomial description, constant trace) that
reads correctly from every witness and has, at every input, a stationary witness with no
interface and zero curvature cost. -/
theorem published_L3_refuted (F : ℕ → Formula) (p : Polynomial ℕ)
    (hF : ∀ n, (F n).length ≤ p.eval n) {ε : ℝ} (hε : 0 ≤ ε) (α : ℝ) {Ω : Set E}
    (hΩ : IsOpen Ω) {ψ₀ ψ₁ τ : ℝ} (h0 : 0 < ψ₀) (h01 : ψ₀ < ψ₁) (hτ0 : ψ₀ < τ) (hτ1 : τ ≤ ψ₁) :
    AssignLang F ∈ Ppoly ∧
      (∀ x, LipschitzWith 0 (constDevice (E := E) ψ₀ ψ₁ (AssignLang F) x)) ∧
      (∀ x, ∀ ψ ∈ witnesses ε α Ω (constDevice ψ₀ ψ₁ (AssignLang F) x), ∀ y ∈ frontier Ω,
        (τ ≤ (ψ y).re ↔ x ∈ AssignLang F)) ∧
      (∀ x, ∃ ψ ∈ witnesses ε α Ω (constDevice ψ₀ ψ₁ (AssignLang F) x),
        interface Complex.re τ Ω ψ = ∅ ∧ thetaCost ε α Ω ψ = 0) :=
  ⟨assignLang_mem_Ppoly F p hF, fun x => constDevice_lipschitz ψ₀ ψ₁ _ x,
    fun x _ hψ _ hy => constDevice_reads hτ0 hτ1 _ x hψ hy,
    fun x => ⟨_, (constDevice_witness hε α hΩ h0 h01 Complex.re τ _ x).1,
      (constDevice_witness hε α hΩ h0 h01 Complex.re τ _ x).2.2.2,
      (constDevice_witness hε α hΩ h0 h01 Complex.re τ _ x).2.1⟩⟩

/-- The literal conclusion of Proposition L.3 fails for this admissible device: no input has
interface measure `c 2^{γ|x|}` for all of its witnesses, for any measure (in particular any
Hausdorff measure `μH[d − 1]`). -/
theorem published_L3_literal_false (F : ℕ → Formula) (p : Polynomial ℕ)
    (hF : ∀ n, (F n).length ≤ p.eval n) {ε : ℝ} (hε : 0 ≤ ε) (α : ℝ) {Ω : Set E}
    (hΩ : IsOpen Ω) {ψ₀ ψ₁ τ : ℝ} (h0 : 0 < ψ₀) (h01 : ψ₀ < ψ₁) (hτ0 : ψ₀ < τ)
    (hτ1 : τ ≤ ψ₁) (μ : Measure E) {c : ℝ} (hc : 0 < c) (γ : ℝ) :
    ¬ ∃ x : List Bool, ∀ ψ ∈ witnesses ε α Ω (constDevice ψ₀ ψ₁ (AssignLang F) x),
      c * 2 ^ (γ * x.length) ≤ (μ (interface Complex.re τ Ω ψ)).toReal := by
  rintro ⟨x, hx⟩
  obtain ⟨ψ, hψ, hI, -⟩ := (published_L3_refuted F p hF hε α hΩ h0 h01 hτ0 hτ1).2.2.2 x
  have := hx ψ hψ
  rw [hI, measure_empty, ENNReal.toReal_zero] at this
  have : 0 < c * (2 : ℝ) ^ (γ * x.length) := by positivity
  linarith

/-- **Lemma K.5 and Lemma L.13 fail in the stationary semantics.** For the same admissible device
no input forces curvature cost `c 2^{γ|x|}` on all of its witnesses, so the min–max
`C_Θ(F_n) = inf_E sup_x inf_ψ ‖Θ[ψ]‖²` of Definition K.2 is `0`, not `2^{Ω(n)}`. This does not
use Lemma L.9. -/
theorem published_L13_refuted (F : ℕ → Formula) (p : Polynomial ℕ)
    (hF : ∀ n, (F n).length ≤ p.eval n) {ε : ℝ} (hε : 0 ≤ ε) (α : ℝ) {Ω : Set E}
    (hΩ : IsOpen Ω) {ψ₀ ψ₁ τ : ℝ} (h0 : 0 < ψ₀) (h01 : ψ₀ < ψ₁) (hτ0 : ψ₀ < τ)
    (hτ1 : τ ≤ ψ₁) {c : ℝ} (hc : 0 < c) (γ : ℝ) :
    ¬ ∃ x : List Bool, ∀ ψ ∈ witnesses ε α Ω (constDevice ψ₀ ψ₁ (AssignLang F) x),
      c * 2 ^ (γ * x.length) ≤ thetaCost ε α Ω ψ := by
  rintro ⟨x, hx⟩
  obtain ⟨ψ, hψ, -, hT⟩ := (published_L3_refuted F p hF hε α hΩ h0 h01 hτ0 hτ1).2.2.2 x
  have := hx ψ hψ
  rw [hT] at this
  have : 0 < c * (2 : ℝ) ^ (γ * x.length) := by positivity
  linarith

/-- The published stationary hypothesis for the literal (evaluation) problem is false. -/
theorem stationaryGrowth_assignLang_false (F : ℕ → Formula) (p : Polynomial ℕ)
    (hF : ∀ n, (F n).length ≤ p.eval n) {ε : ℝ} (hε : 0 ≤ ε) (α : ℝ) {Ω : Set E}
    (hΩ : IsOpen Ω) {τ ψ₀ ψ₁ : ℝ} (h0 : 0 < ψ₀) (h01 : ψ₀ < ψ₁) (hτ0 : ψ₀ < τ) (hτ1 : τ ≤ ψ₁)
    (μ : Measure E) : ¬ StationaryGrowth ε α Ω τ ψ₀ ψ₁ μ (AssignLang F) := fun h =>
  not_Ppoly_of_stationaryGrowth hε α hΩ h0 h01 hτ0 hτ1 μ h (assignLang_mem_Ppoly F p hF)

/-- **Dense-SAT reading.** The stationary interface hypothesis for dense SAT implies
`SAT_dense ∉ Ppoly`, hence `P_TM ≠ NP_TM`: proving it is at least as hard as a superpolynomial
circuit lower bound for SAT. -/
theorem stationaryGrowth_SAT_P_ne_NP {ε : ℝ} (hε : 0 ≤ ε) (α : ℝ) {Ω : Set E} (hΩ : IsOpen Ω)
    {τ ψ₀ ψ₁ : ℝ} (h0 : 0 < ψ₀) (h01 : ψ₀ < ψ₁) (hτ0 : ψ₀ < τ) (hτ1 : τ ≤ ψ₁) (μ : Measure E)
    (h : StationaryGrowth ε α Ω τ ψ₀ ψ₁ μ SATV.SAT_dense) :
    SATV.SAT_dense ∉ Ppoly ∧ P_TM ≠ NP_TM := by
  have hS := not_Ppoly_of_stationaryGrowth hε α hΩ h0 h01 hτ0 hτ1 μ h
  exact ⟨hS, PVNP.TMCircuit.P_ne_NP_of_not_Ppoly hS⟩

/-- **Converse.** When `∂Ω` is nonempty, the restricted hypothesis holds for every language outside
`Ppoly`: a charged constant device that reads `L` correctly at one boundary point decides `L`, so
its polynomial-size description would place `L` in `Ppoly`. -/
theorem stationaryGrowth_of_not_Ppoly {ε : ℝ} (hε : 0 ≤ ε) (α : ℝ) {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : (frontier Ω).Nonempty) {τ ψ₀ ψ₁ : ℝ} (h0 : 0 < ψ₀) (h01 : ψ₀ < ψ₁) (hτ0 : ψ₀ < τ)
    (hτ1 : τ ≤ ψ₁) (μ : Measure E) {L : Set (List Bool)} (hL : L ∉ Ppoly) :
    StationaryGrowth ε α Ω τ ψ₀ ψ₁ μ L := by
  intro L' hL' hread
  obtain ⟨y, hy⟩ := hb
  have hLL : L' = L := by
    ext x
    have hw := (constDevice_witness hε α hΩ h0 h01 Complex.re τ L' x).1
    exact (constDevice_reads hτ0 hτ1 L' x hw hy).symm.trans (hread x _ hw y hy)
  exact absurd (hLL ▸ hL') hL

/-- **Exact obstacle in the stationary semantics.** For an open domain with nonempty boundary the
restricted stationary interface hypothesis for `L` is equivalent to `L ∉ Ppoly`. Interface
measure adds nothing that a constant encoder cannot remove, and for dense SAT the hypothesis is
exactly the circuit lower bound `SAT_dense ∉ Ppoly`. -/
theorem stationaryGrowth_iff {ε : ℝ} (hε : 0 ≤ ε) (α : ℝ) {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : (frontier Ω).Nonempty) {τ ψ₀ ψ₁ : ℝ} (h0 : 0 < ψ₀) (h01 : ψ₀ < ψ₁) (hτ0 : ψ₀ < τ)
    (hτ1 : τ ≤ ψ₁) (μ : Measure E) (L : Set (List Bool)) :
    StationaryGrowth ε α Ω τ ψ₀ ψ₁ μ L ↔ L ∉ Ppoly :=
  ⟨not_Ppoly_of_stationaryGrowth hε α hΩ h0 h01 hτ0 hτ1 μ,
    stationaryGrowth_of_not_Ppoly hε α hΩ hb h0 h01 hτ0 hτ1 μ⟩

end Device

/-! ## Lemma K.4 and Lemma L.1 in one dimension -/

section OneDim

/-- In one dimension `|∇ψ|²` is `‖ψ'‖²`. -/
theorem gradSq_real (ψ : ℝ → ℂ) (y : ℝ) : gradSq ψ y = ‖deriv ψ y‖ ^ 2 := by
  unfold gradSq
  have h : ∀ v : ℝ, fderiv ℝ ψ y v = v • deriv ψ y := fun v => by
    conv_lhs => rw [← mul_one v, ← smul_eq_mul]
    rw [ContinuousLinearMap.map_smul, fderiv_deriv]
  have hb : ∀ i, ((stdOrthonormalBasis ℝ ℝ) i) ^ 2 = 1 := fun i => by
    have := (stdOrthonormalBasis ℝ ℝ).orthonormal.norm_eq_one i
    rw [Real.norm_eq_abs] at this
    rw [← sq_abs, this, one_pow]
  simp only [h, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hb, one_mul]
  simp [Finset.sum_const, Finset.card_univ, Module.finrank_self]

/-- The affine pin profile `ψ₀ + (ψ₁ − ψ₀) y`. -/
noncomputable def affine (ψ₀ ψ₁ : ℝ) (y : ℝ) : ℂ := ((ψ₀ + (ψ₁ - ψ₀) * y : ℝ) : ℂ)

theorem hasDerivAt_affine (ψ₀ ψ₁ y : ℝ) :
    HasDerivAt (affine ψ₀ ψ₁) ((ψ₁ - ψ₀ : ℝ) : ℂ) y := by
  have h : HasDerivAt (fun y : ℝ => ψ₀ + (ψ₁ - ψ₀) * y) (ψ₁ - ψ₀) y := by
    simpa using ((hasDerivAt_id y).const_mul (ψ₁ - ψ₀)).const_add ψ₀
  exact h.ofReal_comp

theorem contDiff_affine (ψ₀ ψ₁ : ℝ) : ContDiff ℝ 2 (affine ψ₀ ψ₁) := by
  unfold affine
  exact Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))

theorem laplacian_affine (ψ₀ ψ₁ y : ℝ) : Δ (affine ψ₀ ψ₁) y = 0 :=
  laplacian_eq_zero_of_fderiv_const
    (fun z => (hasDerivAt_affine ψ₀ ψ₁ z).hasFDerivAt.fderiv) y

theorem norm_sq_ofReal_add_smul (m s : ℝ) (w : ℂ) :
    ‖(m : ℂ) + s • w‖ ^ 2 = m ^ 2 + s * (2 * m * w.re) + s ^ 2 * ‖w‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

/-- The remainder density of a variation of the affine profile. -/
noncomputable def affineRem (ε α ψ₀ ψ₁ : ℝ) (φ : ℝ → ℂ) (s y : ℝ) : ℝ :=
  ‖deriv φ y‖ ^ 2 + ‖Δ φ y‖ ^ 2 / ‖denom ε α (affine ψ₀ ψ₁ y + s • φ y)‖ ^ 2

theorem affineRem_nonneg (ε α ψ₀ ψ₁ : ℝ) (φ : ℝ → ℂ) (s y : ℝ) :
    0 ≤ affineRem ε α ψ₀ ψ₁ φ s y := by
  unfold affineRem; positivity

theorem density_affine_var {φ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) (ε α ψ₀ ψ₁ s y : ℝ) :
    gradSq (fun z => affine ψ₀ ψ₁ z + s • φ z) y +
        ‖theta ε α (fun z => affine ψ₀ ψ₁ z + s • φ z) y‖ ^ 2 =
      (ψ₁ - ψ₀) ^ 2 + s * (2 * (ψ₁ - ψ₀) * (deriv φ y).re) +
        s ^ 2 * affineRem ε α ψ₀ ψ₁ φ s y := by
  have hd : DifferentiableAt ℝ φ y := (hφ.differentiable (by norm_num)) y
  have hderiv : deriv (fun z => affine ψ₀ ψ₁ z + s • φ z) y =
      ((ψ₁ - ψ₀ : ℝ) : ℂ) + s • deriv φ y :=
    ((hasDerivAt_affine ψ₀ ψ₁ y).add (hd.hasDerivAt.const_smul s)).deriv
  have hl : Δ (fun z => affine ψ₀ ψ₁ z + s • φ z) y = s • Δ φ y := by
    rw [laplacian_add_smul (contDiff_affine ψ₀ ψ₁).contDiffAt hφ.contDiffAt s,
      laplacian_affine, zero_add]
  rw [gradSq_real, hderiv, norm_sq_ofReal_add_smul]
  simp only [theta, hl, affineRem, norm_div, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, div_pow]
  ring

/-- **The affine pin profile is a weak stationary point of `E₀` on `(0, 1)`.** -/
theorem affine_isStationary {ε : ℝ} (hε : 0 ≤ ε) (α : ℝ) {ψ₀ ψ₁ : ℝ} (h0 : 0 < ψ₀)
    (h01 : ψ₀ < ψ₁) : IsStationary ε α (Ioo (0 : ℝ) 1) (affine ψ₀ ψ₁) := by
  rintro φ ⟨hφ, hφc, hsub⟩
  have hφd := hφ.differentiable (by norm_num)
  have hcd : Continuous (deriv φ) := hφ.continuous_deriv (by norm_num)
  obtain ⟨Bφ, hBφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  obtain ⟨B1, hB1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcd.continuousOn
  obtain ⟨BΔ, hBΔ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_laplacian hφ).continuousOn
  set M : ℝ := B1 ^ 2 + BΔ ^ 2 / (ψ₀ / 2) ^ 2 with hM
  set C : ℝ := ∫ _ in Ioo (0 : ℝ) 1, M with hC
  set δ : ℝ := ψ₀ / (2 * (|Bφ| + 1)) with hδ
  have hδpos : 0 < δ := by positivity
  have hδeq : δ * (|Bφ| + 1) = ψ₀ / 2 := by rw [hδ]; field_simp
  have hφ0 : φ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h => by simpa using hsub h
  have hφ1 : φ 1 = 0 := image_eq_zero_of_notMem_tsupport fun h => by simpa using hsub h
  have hLint : ∫ y in Ioo (0 : ℝ) 1, (2 * (ψ₁ - ψ₀) * (deriv φ y).re) = 0 := by
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hre : ∀ y ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun y => (φ y).re) (deriv φ y).re y :=
      fun y _ => by
        simpa using Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hφd y).hasDerivAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hre
      ((Complex.continuous_re.comp hcd : Continuous fun y => (deriv φ y).re).intervalIntegrable
        0 1)]
    simp [hφ0, hφ1]
  have hE : ∀ t : ℝ, energy ε α (Ioo (0 : ℝ) 1) (fun y => affine ψ₀ ψ₁ y + t • φ y) =
      ∫ y in Ioo (0 : ℝ) 1, ((ψ₁ - ψ₀) ^ 2 + t * (2 * (ψ₁ - ψ₀) * (deriv φ y).re) +
        t ^ 2 * affineRem ε α ψ₀ ψ₁ φ t y) := by
    intro t
    simp only [energy]
    congr 1
    funext y
    exact density_affine_var hφ ε α ψ₀ ψ₁ t y
  refine hasDerivAt_zero_of_sq_bound
    (f := fun t => energy ε α (Ioo (0 : ℝ) 1) (fun y => affine ψ₀ ψ₁ y + t • φ y))
    (C := C) hδpos fun s hs => ?_
  dsimp only
  -- the denominator is bounded below on `[0, 1]`
  have hden : ∀ y ∈ Icc (0 : ℝ) 1, ψ₀ / 2 ≤ ‖denom ε α (affine ψ₀ ψ₁ y + s • φ y)‖ := by
    intro y hy
    have hre := re_le_denom_re hε α (affine ψ₀ ψ₁ y + s • φ y)
    have hn := Complex.re_le_norm (denom ε α (affine ψ₀ ψ₁ y + s • φ y))
    have hre1 : (affine ψ₀ ψ₁ y + s • φ y).re = ψ₀ + (ψ₁ - ψ₀) * y + s * (φ y).re := by
      simp [affine]
    have hre2 : |s * (φ y).re| ≤ |s| * ‖φ y‖ := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (φ y)) (abs_nonneg s)
    have hφy : ‖φ y‖ ≤ |Bφ| + 1 := by linarith [hBφ y, le_abs_self Bφ]
    have hsφ : |s| * ‖φ y‖ ≤ δ * (|Bφ| + 1) := mul_le_mul hs.le hφy (norm_nonneg _) hδpos.le
    have hy0 : 0 ≤ (ψ₁ - ψ₀) * y := mul_nonneg (by linarith) hy.1
    linarith [neg_abs_le (s * (φ y).re)]
  have hRc : ContinuousOn (affineRem ε α ψ₀ ψ₁ φ s) (Icc (0 : ℝ) 1) := by
    have hnum : Continuous fun y => ‖Δ φ y‖ ^ 2 := ((continuous_laplacian hφ).norm).pow 2
    have hD : Continuous fun y => ‖denom ε α (affine ψ₀ ψ₁ y + s • φ y)‖ ^ 2 :=
      ((continuous_denom ε α).comp
        ((contDiff_affine ψ₀ ψ₁).continuous.add (hφ.continuous.const_smul s))).norm.pow 2
    refine ((hcd.norm.pow 2).continuousOn).add (hnum.continuousOn.div hD.continuousOn ?_)
    intro y hy
    have h1 : 0 < ψ₀ / 2 := by positivity
    exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le h1 (hden y hy)))
  have hRi : IntegrableOn (affineRem ε α ψ₀ ψ₁ φ s) (Ioo (0 : ℝ) 1) :=
    hRc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hLi : IntegrableOn (fun y => 2 * (ψ₁ - ψ₀) * (deriv φ y).re) (Ioo (0 : ℝ) 1) :=
    ((continuous_const.mul (Complex.continuous_re.comp hcd)).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  have hKi : IntegrableOn (fun _ : ℝ => (ψ₁ - ψ₀) ^ 2) (Ioo (0 : ℝ) 1) :=
    integrableOn_const measure_Ioo_lt_top.ne
  have hsplit : ∀ t : ℝ, IntegrableOn (affineRem ε α ψ₀ ψ₁ φ t) (Ioo (0 : ℝ) 1) →
      ∫ y in Ioo (0 : ℝ) 1, ((ψ₁ - ψ₀) ^ 2 + t * (2 * (ψ₁ - ψ₀) * (deriv φ y).re) +
        t ^ 2 * affineRem ε α ψ₀ ψ₁ φ t y) =
      (∫ _ in Ioo (0 : ℝ) 1, (ψ₁ - ψ₀) ^ 2) + t ^ 2 * ∫ y in Ioo (0 : ℝ) 1,
        affineRem ε α ψ₀ ψ₁ φ t y := by
    intro t ht
    have hA : IntegrableOn (fun y => (ψ₁ - ψ₀) ^ 2 + t * (2 * (ψ₁ - ψ₀) * (deriv φ y).re))
        (Ioo (0 : ℝ) 1) := hKi.add (hLi.const_mul t)
    have hB : IntegrableOn (fun y => t ^ 2 * affineRem ε α ψ₀ ψ₁ φ t y) (Ioo (0 : ℝ) 1) :=
      ht.const_mul (t ^ 2)
    rw [integral_add hA hB, integral_add hKi (hLi.const_mul t), integral_const_mul t, hLint,
      mul_zero, add_zero, integral_const_mul]
  have hE0 : energy ε α (Ioo (0 : ℝ) 1) (fun y => affine ψ₀ ψ₁ y + (0 : ℝ) • φ y) =
      ∫ _ in Ioo (0 : ℝ) 1, (ψ₁ - ψ₀) ^ 2 := by
    rw [hE 0]
    congr 1
    funext y
    ring
  rw [hE s, hsplit s hRi, hE0, add_sub_cancel_left]
  have hI0 : 0 ≤ ∫ y in Ioo (0 : ℝ) 1, affineRem ε α ψ₀ ψ₁ φ s y :=
    setIntegral_nonneg measurableSet_Ioo fun y _ => affineRem_nonneg ε α ψ₀ ψ₁ φ s y
  have hIC : ∫ y in Ioo (0 : ℝ) 1, affineRem ε α ψ₀ ψ₁ φ s y ≤ C := by
    refine setIntegral_mono_on hRi (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo
      fun y hy => ?_
    have hy' : y ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hy
    have h1 : ‖deriv φ y‖ ≤ B1 := hB1 y hy'
    have h2 : ‖Δ φ y‖ ≤ BΔ := hBΔ y hy'
    have h3 := hden y hy'
    have h4 : ‖Δ φ y‖ ^ 2 / ‖denom ε α (affine ψ₀ ψ₁ y + s • φ y)‖ ^ 2 ≤
        BΔ ^ 2 / (ψ₀ / 2) ^ 2 := by
      have : 0 < ψ₀ / 2 := by positivity
      gcongr
    have h5 : ‖deriv φ y‖ ^ 2 ≤ B1 ^ 2 := by gcongr
    show affineRem ε α ψ₀ ψ₁ φ s y ≤ M
    unfold affineRem
    rw [hM]
    linarith
  rw [abs_of_nonneg (mul_nonneg (sq_nonneg s) hI0)]
  nlinarith [mul_le_mul_of_nonneg_left hIC (sq_nonneg s)]

/-- The decision region of the affine profile at the midpoint threshold is `[1/2, 1)`. -/
theorem affine_region {ψ₀ ψ₁ : ℝ} (h01 : ψ₀ < ψ₁) :
    region Complex.re ((ψ₀ + ψ₁) / 2) (Ioo (0 : ℝ) 1) (affine ψ₀ ψ₁) = Ico (1 / 2) 1 := by
  ext y
  simp only [region, affine, mem_setOf_eq, mem_Ioo, mem_Ico, Complex.ofReal_re]
  constructor
  · rintro ⟨⟨-, h1⟩, h⟩
    exact ⟨by nlinarith, h1⟩
  · rintro ⟨h, h1⟩
    exact ⟨⟨by linarith, h1⟩, by nlinarith⟩

/-- The affine profile has exactly one interface point in `(0, 1)`. -/
theorem affine_interface {ψ₀ ψ₁ : ℝ} (h01 : ψ₀ < ψ₁) :
    interface Complex.re ((ψ₀ + ψ₁) / 2) (Ioo (0 : ℝ) 1) (affine ψ₀ ψ₁) = {1 / 2} := by
  unfold interface
  rw [affine_region h01, frontier_Ico (by norm_num : (1 / 2 : ℝ) < 1)]
  ext y
  simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_Ioo]
  constructor
  · rintro ⟨h | h, -, h1⟩
    · exact h
    · rw [h] at h1; exact absurd h1 (lt_irrefl 1)
  · rintro rfl; norm_num

theorem thetaCost_affine (ε α ψ₀ ψ₁ : ℝ) (Ω : Set ℝ) : thetaCost ε α Ω (affine ψ₀ ψ₁) = 0 := by
  simp [thetaCost, theta, laplacian_affine]

/-- **Lemma K.4 and Lemma L.1 are false in `d = 1`.** With the pin data `ψ(0) = ψ₀`,
`ψ(1) = ψ₁`, the affine profile is a stationary witness with `∫|Θ[ψ]|² = 0`, while its decision
region at the midpoint threshold has one interface point, `H⁰(∂R ∩ Ω) = 1`. So
`∫|Θ[ψ]|² ≥ κ₀ H⁰(∂R)` fails for every `κ₀ > 0`. -/
theorem lemmaL1_refuted {ε : ℝ} (hε : 0 ≤ ε) (α : ℝ) {ψ₀ ψ₁ : ℝ} (h0 : 0 < ψ₀) (h01 : ψ₀ < ψ₁) :
    affine ψ₀ ψ₁ ∈ witnesses ε α (Ioo (0 : ℝ) 1) (affine ψ₀ ψ₁) ∧
      affine ψ₀ ψ₁ 0 = ψ₀ ∧ affine ψ₀ ψ₁ 1 = ψ₁ ∧
      thetaCost ε α (Ioo (0 : ℝ) 1) (affine ψ₀ ψ₁) = 0 ∧
      μH[0] (interface Complex.re ((ψ₀ + ψ₁) / 2) (Ioo (0 : ℝ) 1) (affine ψ₀ ψ₁)) = 1 ∧
      ∀ κ₀ > (0 : ℝ), thetaCost ε α (Ioo (0 : ℝ) 1) (affine ψ₀ ψ₁) <
        κ₀ * (μH[0] (interface Complex.re ((ψ₀ + ψ₁) / 2) (Ioo (0 : ℝ) 1)
          (affine ψ₀ ψ₁))).toReal := by
  have hI : μH[0] (interface Complex.re ((ψ₀ + ψ₁) / 2) (Ioo (0 : ℝ) 1) (affine ψ₀ ψ₁)) = 1 := by
    rw [affine_interface h01, Measure.hausdorffMeasure_zero_singleton]
  refine ⟨⟨(contDiff_affine ψ₀ ψ₁).continuous.continuousOn, fun _ _ => rfl,
    affine_isStationary hε α h0 h01⟩, by simp [affine], by simp [affine],
    thetaCost_affine ε α ψ₀ ψ₁ _, hI, fun κ₀ hκ₀ => ?_⟩
  rw [thetaCost_affine, hI, ENNReal.toReal_one, mul_one]
  exact hκ₀

/-- The `[0, 1]`-valued evaluation `V(z) = clamp((Re z − ψ₀)/(ψ₁ − ψ₀))` of Lemma L.10. -/
noncomputable def clampEval (ψ₀ ψ₁ : ℝ) (z : ℂ) : ℝ :=
  max 0 (min 1 ((z.re - ψ₀) / (ψ₁ - ψ₀)))

theorem clampEval_mem (ψ₀ ψ₁ : ℝ) (z : ℂ) : clampEval ψ₀ ψ₁ z ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- `clampEval` is Lipschitz with constant `1/(ψ₁ − ψ₀)`. -/
theorem clampEval_lipschitz {ψ₀ ψ₁ : ℝ} (h01 : ψ₀ < ψ₁) (z w : ℂ) :
    |clampEval ψ₀ ψ₁ z - clampEval ψ₀ ψ₁ w| ≤ 1 / (ψ₁ - ψ₀) * ‖z - w‖ := by
  have hd : 0 < ψ₁ - ψ₀ := by linarith
  unfold clampEval
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), ← sub_div, abs_div, abs_of_pos hd,
    div_eq_inv_mul, one_div]
  gcongr
  have := Complex.abs_re_le_norm (z - w)
  rw [Complex.sub_re] at this
  calc |z.re - ψ₀ - (w.re - ψ₀)| = |z.re - w.re| := by ring_nf
    _ ≤ ‖z - w‖ := this

/-- **Lemma L.10 (uniform form in PWCC) is false in `d = 1`.** For the `[0, 1]`-valued,
`1/(ψ₁ − ψ₀)`-Lipschitz evaluation `clampEval` and threshold `1/2`, the affine pin profile has
the two-phase set `[1/2, 1)` with one interface point, and `∫|Θ[ψ]|² = 0`. -/
theorem lemmaL10_refuted {ε : ℝ} (hε : 0 ≤ ε) (α : ℝ) {ψ₀ ψ₁ : ℝ} (h0 : 0 < ψ₀)
    (h01 : ψ₀ < ψ₁) :
    affine ψ₀ ψ₁ ∈ witnesses ε α (Ioo (0 : ℝ) 1) (affine ψ₀ ψ₁) ∧
      interface (clampEval ψ₀ ψ₁) (1 / 2) (Ioo (0 : ℝ) 1) (affine ψ₀ ψ₁) = {1 / 2} ∧
      ∀ κ₀ > (0 : ℝ), thetaCost ε α (Ioo (0 : ℝ) 1) (affine ψ₀ ψ₁) <
        κ₀ * (μH[0] (interface (clampEval ψ₀ ψ₁) (1 / 2) (Ioo (0 : ℝ) 1)
          (affine ψ₀ ψ₁))).toReal := by
  have hd : 0 < ψ₁ - ψ₀ := by linarith
  have hR : region (clampEval ψ₀ ψ₁) (1 / 2) (Ioo (0 : ℝ) 1) (affine ψ₀ ψ₁) =
      region Complex.re ((ψ₀ + ψ₁) / 2) (Ioo (0 : ℝ) 1) (affine ψ₀ ψ₁) := by
    ext y
    simp only [region, mem_setOf_eq, mem_Ioo, clampEval, affine, Complex.ofReal_re]
    constructor
    · rintro ⟨⟨hy0, hy1⟩, h⟩
      refine ⟨⟨hy0, hy1⟩, ?_⟩
      have hq : (ψ₀ + (ψ₁ - ψ₀) * y - ψ₀) / (ψ₁ - ψ₀) = y := by field_simp; ring
      rw [hq, min_eq_right hy1.le, max_eq_right hy0.le] at h
      nlinarith
    · rintro ⟨⟨hy0, hy1⟩, h⟩
      refine ⟨⟨hy0, hy1⟩, ?_⟩
      have hq : (ψ₀ + (ψ₁ - ψ₀) * y - ψ₀) / (ψ₁ - ψ₀) = y := by field_simp; ring
      rw [hq, min_eq_right hy1.le, max_eq_right hy0.le]
      nlinarith
  have hI : interface (clampEval ψ₀ ψ₁) (1 / 2) (Ioo (0 : ℝ) 1) (affine ψ₀ ψ₁) = {1 / 2} := by
    rw [← affine_interface h01]
    unfold interface
    rw [hR]
  refine ⟨(lemmaL1_refuted hε α h0 h01).1, hI, fun κ₀ hκ₀ => ?_⟩
  rw [thetaCost_affine, hI, Measure.hausdorffMeasure_zero_singleton, ENNReal.toReal_one, mul_one]
  exact hκ₀

/-- The premises of `stationaryGrowth_iff` are jointly satisfiable. On `Ω = (0, 1)` with pins
`0 < 1 < 2` and threshold `3/2`, the restricted stationary hypothesis for dense SAT is exactly
`SAT_dense ∉ Ppoly`. -/
theorem stationaryGrowth_SAT_iff_unitInterval (μ : Measure ℝ) :
    StationaryGrowth 0 0 (Ioo (0 : ℝ) 1) (3 / 2) 1 2 μ PVNP.Discrete.SATV.SAT_dense ↔
      PVNP.Discrete.SATV.SAT_dense ∉ PVNP.Circuits.Ppoly :=
  stationaryGrowth_iff le_rfl 0 isOpen_Ioo
    ⟨0, by rw [frontier_Ioo (by norm_num : (0 : ℝ) < 1)]; simp⟩ one_pos (by norm_num)
    (by norm_num) (by norm_num) μ _

end OneDim

end PVNP.StationaryWitness
