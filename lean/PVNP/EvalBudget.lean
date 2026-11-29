import PVNP.EvalDevice

/-!
# The data-input device class and the analytic correctness of the integer evaluator

`RDev` is the restricted class of frozen-torus devices described in `EvalDevice`. This module
proves, for one input, that the integer evaluator decides like the device whenever its cutoff,
order, step count and precision satisfy four explicit inequalities (`Budget`): the step-size and
order conditions of `GalerkinTaylor.certified_integrator`, its precision condition with the rounding
error of `step_err`, and the cutoff condition of `DetectorPDE.pde_detector_poly` evaluated at a
uniform bound for the data. The detector reading of the final integer state is `G/(A² A_h L)` by
`Jdet_int`, so the decision is the comparison of one integer with a rational threshold.
-/

namespace PVNP.Eval

open Finset PVNP.Torus PVNP.TorusGalerkin PVNP.GalerkinTaylor Complex PVNP.Discrete.SweepReg
open PVNP.Discrete.SweepReg.Ev

section Pre

variable {L : ℝ}

/-! ### One integer Taylor step -/

/-- **One integer step is the Galerkin Taylor step up to one rounding per coefficient.** -/
theorem step_err (hL : 0 < L) (κ β γ : ℝ) (σI : Fin KK → ℤ) (R q : ℕ) (C : Z2 → GaussianInt)
    (hC : ∀ k ∉ box R, C k = 0) {A B dω : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hHD : 0 < σI HD) (hHDQ : σI HDQ = σI HD ^ q)
    (hW : ∀ k ∈ box R, (wdisp (σI ALP) (σI BET) k : ℝ) = dω * om L κ k)
    (hμ : ∀ n : ℕ, n < q → (muS σI n : ℝ) * ((n : ℝ) + 1) * dω = B)
    (hν : ∀ n : ℕ, n < q → (nuS σI n : ℝ) * ((n : ℝ) + 1) * A ^ 2 = B * β / L ^ 2)
    (hξ : ∀ n : ℕ, n < q → (xiS σI n : ℝ) * ((n : ℝ) + 1) * A ^ 4 = B * γ / L ^ 4) :
    ‖mkB L R (fun k => (stepData σI R q C k : ℂ) / A) -
      taylorStep L κ β γ (box R) q (B / σI HD) (mkB L R (fun k => (C k : ℂ) / A))‖ ≤
      (∑ k ∈ box R, wt L k) / A := by
  set u := mkB L R (fun k => (C k : ℂ) / A) with hu
  have hus : Supported (box R) u := mkB_supported L R _
  have hA' : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hB' : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  have hD' : ((σI HD : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hHD.ne'
  have h0 : ∀ k, (C k : ℂ) = (A : ℂ) * co L u k := by
    intro k
    rw [hu, co_mkB]
    split_ifs with hk
    · field_simp
    · rw [hC k hk, GaussianInt.toComplex_zero, mul_zero]
  have hco := gco_eq_le hL κ β γ R hus (wdisp (σI ALP) (σI BET)) (muS σI) (nuS σI) (xiS σI) C
    A B dω q hW hμ hν hξ h0
  set v := mkB L R (fun k => (stepData σI R q C k : ℂ) / A) -
    taylorStep L κ β γ (box R) q (B / σI HD) u with hv
  have hvs : Supported (box R) v := by
    intro k hk
    rw [hv, lp.coeFn_sub, Pi.sub_apply, mkB_supported L R _ k hk,
      taylorStep_supported κ β γ R q _ hus k hk, sub_zero]
  rw [eq_mkB hvs]
  refine (norm_mkB_le L R _).trans ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [div_eq_mul_one_div (wt L k)]
  refine mul_le_mul_of_nonneg_left ?_ (wt_pos L k).le
  -- the Taylor sum at `k`
  have hsum : ∑ n ∈ range (q + 1), (((B / σI HD : ℝ) : ℂ)) ^ n *
      co L (coeff L κ β γ (box R) u n) k =
      (((sRe σI R q C k : ℤ) : ℂ) + ((sIm σI R q C k : ℤ) : ℂ) * I) /
        ((A : ℂ) * ((σI HDQ : ℤ) : ℂ)) := by
    rw [hHDQ]
    simp only [sRe, sIm]
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnq : n ≤ q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
    have hc : co L (coeff L κ β γ (box R) u n) k =
        (gco R (wdisp (σI ALP) (σI BET)) (muS σI) (nuS σI) (xiS σI) C n k : ℂ) /
          ((A : ℂ) * (B : ℂ) ^ n) := by
      rw [hco n hnq k]; field_simp
    have hq : ((σI HD : ℤ) : ℂ) ^ q = ((σI HD : ℤ) : ℂ) ^ (q - n) * ((σI HD : ℤ) : ℂ) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hnq]
    rw [hc, GaussianInt.toComplex_def, hq, div_pow]
    simp only [gC]
    have hDn : ((σI HD : ℤ) : ℂ) ^ n ≠ 0 := pow_ne_zero n hD'
    have hDm : ((σI HD : ℤ) : ℂ) ^ (q - n) ≠ 0 := pow_ne_zero _ hD'
    have hBn : (B : ℂ) ^ n ≠ 0 := pow_ne_zero n hB'
    field_simp
  have hk' : co L v k = ((((rnd (sRe σI R q C k) (σI HDQ) : ℤ) : ℝ) -
        (sRe σI R q C k : ℝ) / (σI HDQ : ℝ) : ℝ) +
      ((((rnd (sIm σI R q C k) (σI HDQ) : ℤ) : ℝ) - (sIm σI R q C k : ℝ) / (σI HDQ : ℝ) : ℝ) : ℂ) *
        I) / A := by
    rw [hv, co_sub, Pi.sub_apply, co_mkB, if_pos hk, co_taylorStep, hsum]
    simp only [stepData, if_pos hk, GaussianInt.toComplex_def']
    have hQ' : ((σI HDQ : ℤ) : ℂ) ≠ 0 := by rw [hHDQ]; push_cast; exact pow_ne_zero _ hD'
    push_cast
    field_simp
    ring
  have hQ : 0 < σI HDQ := by rw [hHDQ]; exact pow_pos hHD q
  rw [hk', norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA, div_le_div_iff_of_pos_right hA]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, Complex.add_im, Complex.mul_im, mul_zero, mul_one, sub_zero, zero_add,
    add_zero]
  have e1 := rnd_err (sRe σI R q C k) (σI HDQ) hQ
  have e2 := rnd_err (sIm σI R q C k) (σI HDQ) hQ
  linarith

/-! ### Nonnegativity helper -/

/-- Closes nonnegativity goals built from `+`, `*`, powers and hypotheses. -/
syntax "nnt" : tactic
macro_rules
  | `(tactic| nnt) => `(tactic| first
      | assumption
      | positivity
      | (apply add_nonneg <;> nnt)
      | (apply mul_nonneg <;> nnt)
      | (apply pow_nonneg; nnt))

/-! ### Monotonicity of the analytic constants -/

section Mono

open PVNP.Analytic PVNP.DetectorDynamic

variable {κ β γ : ℝ}

theorem potBudget_mono (hL : 0 < L) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    potBudget L β γ a ≤ potBudget L β γ b := by
  have hc : 0 ≤ L⁻¹ * Real.sqrt (SL L) := mul_nonneg (inv_nonneg.2 hL.le) (Real.sqrt_nonneg _)
  have h1 : L⁻¹ * Real.sqrt (SL L) * a ≤ L⁻¹ * Real.sqrt (SL L) * b :=
    mul_le_mul_of_nonneg_left hab hc
  have h0 : 0 ≤ L⁻¹ * Real.sqrt (SL L) * a := mul_nonneg hc ha
  unfold potBudget
  gcongr

theorem energyBudget_mono (hL : 0 < L) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    energyBudget L κ β γ a ≤ energyBudget L κ β γ b := by
  unfold energyBudget
  have h1 := potBudget_mono (β := β) (γ := γ) hL ha hab
  have h2 := potBudget_nonneg L β γ a
  have h4 := potBudget_nonneg L β γ b
  have h3 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
  gcongr

theorem BR_mono (hL : 0 < L) (hγ : 0 < γ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    BR L κ β γ a ≤ BR L κ β γ b := by
  unfold BR
  refine Rap_mono hγ ?_ ?_
  · nlinarith
  · linarith [energyBudget_mono (κ := κ) (β := β) (γ := γ) hL ha hab]

theorem BR_nonneg' (a : ℝ) : 0 ≤ BR L κ β γ a := Rap_nonneg _ _ _ _ _

theorem KR_mono (hL : 0 < L) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    KR L κ β γ a ≤ KR L κ β γ b := by
  have hCA := CA_nonneg hL
  have hCB := CB_nonneg hL
  have hb : 0 ≤ b := ha.trans hab
  unfold KR LF QR
  gcongr

theorem σpoly_anti (hL : 0 < L) (hγ : 0 < γ) {σ₀ T a b : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a)
    (hab : a ≤ b) : σpoly L κ β γ σ₀ b T ≤ σpoly L κ β γ σ₀ a T := by
  unfold σpoly
  refine min_le_min_left _ ?_
  have hk := KR_mono (κ := κ) (β := β) (γ := γ) hL (BR_nonneg' a) (BR_mono (κ := κ) (β := β) hL hγ ha hab)
  have hk0 := KR_nonneg hL κ β γ (BR_nonneg' (κ := κ) (β := β) (γ := γ) (L := L) a)
  have h1 : 0 < 1 + T * KR L κ β γ (BR L κ β γ a) := by nlinarith [mul_nonneg hT hk0]
  have h2 : 1 + T * KR L κ β γ (BR L κ β γ a) ≤ 1 + T * KR L κ β γ (BR L κ β γ b) := by
    nlinarith [mul_le_mul_of_nonneg_left hk hT]
  exact pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) (inv_anti₀ h1 h2) 2

theorem G_mono (hL : 0 < L) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    G L β γ a ≤ G L β γ b := by
  have hCA := CA_nonneg hL
  unfold G
  gcongr

theorem KF_mono (hL : 0 < L) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    KF L β γ a ≤ KF L β γ b := by
  have hCA := CA_nonneg hL
  unfold KF
  gcongr

theorem aw_mono {σ σ' : ℝ} (h : σ ≤ σ') (k : Z2) : aw σ k ≤ aw σ' k :=
  Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h (size_nonneg k))

theorem asq_fin {S : Finset Z2} {v : ℓ2} (hv : Supported S v) (σ : ℝ) :
    asq σ v = ∑ k ∈ S, (aw σ k * ‖v k‖) ^ 2 :=
  tsum_eq_sum fun k hk => by simp [hv k hk]

theorem asum_fin {S : Finset Z2} {v : ℓ2} (hv : Supported S v) (σ : ℝ) : ASum σ v :=
  summable_of_ne_finset_zero (s := S) fun k hk => by simp [hv k hk]

theorem asq_mono_fin {S : Finset Z2} {v : ℓ2} (hv : Supported S v) {σ σ' : ℝ} (h : σ ≤ σ') :
    asq σ v ≤ asq σ' v := by
  rw [asq_fin hv, asq_fin hv]
  exact Finset.sum_le_sum fun k _ => pow_le_pow_left₀
    (mul_nonneg (aw_pos _ _).le (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (aw_mono h k) (norm_nonneg _)) 2

theorem anorm_mono_fin {S : Finset Z2} {v : ℓ2} (hv : Supported S v) {σ σ' : ℝ} (h : σ ≤ σ') :
    anorm σ v ≤ anorm σ' v :=
  Real.sqrt_le_sqrt (asq_mono_fin hv h)

theorem sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) {t : ι → ℝ} (ht : ∀ i ∈ s, 0 ≤ t i) :
    ∑ i ∈ s, t i ^ 2 ≤ (∑ i ∈ s, t i) ^ 2 := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum ht hi) (ht i hi)

theorem le_uniformRadius {B : ℝ} (hB : 0 ≤ B) (κ' β' γ' : ℝ) : B ≤ uniformRadius L κ' β' γ' B := by
  unfold uniformRadius Rap
  rw [Real.sqrt_sq hB]
  have := Real.sqrt_nonneg (energyBudget L κ' β' γ' B + 3 * β' ^ 2 / (16 * γ') * B ^ 2)
  nlinarith [abs_nonneg κ']

end Mono

end Pre

/-! ### The device class -/

/-- A **data-input device** of the frozen torus PDE: rational dimensionless parameters, a real
detector with rational coefficients, a rational threshold, a margin `e^{-poly}`, a polynomial
horizon, and initial data read from the input as `w`-bit words on a polynomial box. -/
structure RDev where
  /-- `L = 2π ln/ld`. -/
  ln : ℕ
  ld : ℕ
  /-- `κ = kn/kd`. -/
  kn : ℤ
  kd : ℕ
  /-- `β/L² = bn/bd`. -/
  bn : ℤ
  bd : ℕ
  /-- `γ/L⁴ = gn/gd`. -/
  gn : ℕ
  gd : ℕ
  /-- The detector: Fourier coefficients `H_k / Ah` on `box Rh`. -/
  Rh : ℕ
  H : Z2 → GaussianInt
  Ah : ℕ
  /-- The threshold `θ = θn / (θd L)`. -/
  θn : ℤ
  θd : ℕ
  /-- The margin `m(n) = e^{-mc (n+1)^me} / (md L)`. -/
  md : ℕ
  mc : ℕ
  me : ℕ
  /-- The horizon `T(n) = tn (n+1)^te / td`. -/
  tn : ℕ
  td : ℕ
  te : ℕ
  /-- The data box `R₀(n) = r0 (n+1)^e0` and the word width `w`. -/
  r0 : ℕ
  e0 : ℕ
  w : ℕ
  hln : 0 < ln
  hld : 0 < ld
  hkd : 0 < kd
  hbd : 0 < bd
  hgn : 0 < gn
  hgd : 0 < gd
  hAh : 0 < Ah
  hθd : 0 < θd
  hmd : 0 < md
  htn : 0 < tn
  htd : 0 < td
  hw : 0 < w
  hH : ∀ k ∉ box Rh, H k = 0
  hHerm : ∀ k, H (-k) = star (H k)

namespace RDev

open PVNP.Analytic PVNP.DetectorDynamic PVNP.ContinuumPrecision

variable (D : RDev)

noncomputable def L : ℝ := 2 * Real.pi * ((D.ln : ℝ) / D.ld)
noncomputable def κ : ℝ := (D.kn : ℝ) / D.kd
noncomputable def β : ℝ := (D.bn : ℝ) / D.bd * D.L ^ 2
noncomputable def γ : ℝ := (D.gn : ℝ) / D.gd * D.L ^ 4
/-- The detector weight. -/
noncomputable def χ : ℓ2 := mkB D.L D.Rh (fun k => (D.H k : ℂ) / ((D.Ah : ℝ) : ℂ))
noncomputable def θ : ℝ := (D.θn : ℝ) / (D.θd * D.L)
noncomputable def mg (n : ℕ) : ℝ := Real.exp (-((D.mc : ℝ) * ((n : ℝ) + 1) ^ D.me)) / (D.md * D.L)
noncomputable def T (n : ℕ) : ℝ := D.tn * ((n : ℝ) + 1) ^ D.te / D.td
def R0 (n : ℕ) : ℕ := D.r0 * (n + 1) ^ D.e0
/-- The `i`-th `w`-bit word of the input. -/
def word (x : List Bool) (i : ℕ) : ℕ := PVNP.Discrete.SweepArith.val x / 2 ^ (i * D.w) % 2 ^ D.w
/-- The row-major index of a mode of `box s`. -/
def idx (s : ℕ) (k : Z2) : ℕ := (k.1 + s).toNat + (2 * s + 1) * (k.2 + s).toNat
/-- The Fourier coefficient of the encoded datum at the mode `k`. -/
noncomputable def dat (x : List Bool) (k : Z2) : ℂ :=
  ((D.word x (2 * idx (D.R0 x.length) k) : ℂ) +
    (D.word x (2 * idx (D.R0 x.length) k + 1) : ℂ) * I) / 2 ^ D.w
/-- The encoded initial datum. -/
noncomputable def u0 (x : List Bool) : ℓ2 := mkB D.L (D.R0 x.length) (D.dat x)

/-- **The device decides `Lang`**: for every input, every solution from the encoded datum reads at
least `θ + m` at the horizon on members of `Lang` and at most `θ − m` on non-members. -/
def Decides (Lang : Set (List Bool)) : Prop :=
  ∀ (x : List Bool) (u : ℝ → ℓ2), u 0 = D.u0 x → IsSolution D.L D.κ D.β D.γ u →
    (x ∈ Lang → D.θ + D.mg x.length ≤ Jdet D.L D.χ (u (D.T x.length))) ∧
    (x ∉ Lang → Jdet D.L D.χ (u (D.T x.length)) ≤ D.θ - D.mg x.length)

theorem L_pos : 0 < D.L := by
  have := D.hln; have := D.hld
  unfold L; positivity

theorem γ_pos : 0 < D.γ := by
  have := D.hgn; have := D.hgd; have := D.L_pos
  unfold γ; positivity

theorem mg_pos (n : ℕ) : 0 < D.mg n := by
  have := D.hmd; have := D.L_pos
  unfold mg; positivity

theorem T_nonneg (n : ℕ) : 0 ≤ D.T n := by unfold T; positivity

/-! #### The uniform analytic quantities of inputs of length `n` -/

noncomputable def σ0 (n : ℕ) : ℝ := 1 / ((D.R0 n : ℝ) + 1)
noncomputable def Abar (n : ℕ) : ℝ := Real.exp 2 * ∑ k ∈ box (D.R0 n), wt D.L k * 2
noncomputable def K0 (n : ℕ) : ℝ := uniformRadius D.L D.κ D.β D.γ (D.Abar n)
noncomputable def Om (R : ℕ) : ℝ := (|D.κ| + (2 * Real.pi / D.L) ^ 2 * (2 * (R : ℝ) ^ 2)) ^ 2
noncomputable def Lp (n R : ℕ) : ℝ := D.Om R + LF D.L D.β D.γ (2 * (D.K0 n + 1))
noncomputable def eps1 (n : ℕ) : ℝ :=
  min 1 (D.mg n / (4 * (Cdet D.L D.χ * (2 * D.K0 n + 1) + 1)))
noncomputable def rho (R : ℕ) (A : ℝ) : ℝ := (∑ k ∈ box R, wt D.L k) / A
noncomputable def sbar (n : ℕ) : ℝ := σpoly D.L D.κ D.β D.γ (D.σ0 n) (D.Abar n) (D.T n)
noncomputable def Phibar (n R : ℕ) : ℝ :=
  CA D.L * anorm (D.σ0 n) D.χ * (2 * BR D.L D.κ D.β D.γ (D.Abar n)) *
    Real.exp (-(2 * D.sbar n * ((R : ℝ) + 1))) *
    Real.sqrt ((D.Abar n ^ 2 + G D.L D.β D.γ (BR D.L D.κ D.β D.γ (D.Abar n)) ^ 2 * D.T n) *
      Real.exp ((2 * KF D.L D.β D.γ (BR D.L D.κ D.β D.γ (D.Abar n)) + 1) * D.T n))

theorem σ0_pos (n : ℕ) : 0 < D.σ0 n := by unfold σ0; positivity

theorem Abar_nonneg (n : ℕ) : 0 ≤ D.Abar n := by
  unfold Abar
  exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun k _ => by
    have := wt_pos D.L k; positivity)

theorem K0_nonneg (n : ℕ) : 0 ≤ D.K0 n := uniformRadius_nonneg _ _ _ _ _

theorem eps1_pos (n : ℕ) : 0 < D.eps1 n := by
  have := D.mg_pos n
  have := Cdet_nonneg D.L_pos D.χ
  have := D.K0_nonneg n
  unfold eps1
  exact lt_min one_pos (by positivity)

theorem eps1_le_one (n : ℕ) : D.eps1 n ≤ 1 := min_le_left _ _

theorem Cdet_eps1 (n : ℕ) : Cdet D.L D.χ * (2 * D.K0 n + 1) * D.eps1 n ≤ D.mg n / 4 := by
  have hm := D.mg_pos n
  have hC := Cdet_nonneg D.L_pos D.χ
  have hK := D.K0_nonneg n
  set c := Cdet D.L D.χ * (2 * D.K0 n + 1) with hc
  have hc0 : 0 ≤ c := by positivity
  have he : D.eps1 n ≤ D.mg n / (4 * (c + 1)) := min_le_right _ _
  calc c * D.eps1 n ≤ c * (D.mg n / (4 * (c + 1))) := mul_le_mul_of_nonneg_left he hc0
    _ ≤ D.mg n / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith

/-! #### The encoded datum -/

theorem norm_dat_le (x : List Bool) (k : Z2) : ‖D.dat x k‖ ≤ 2 := by
  unfold dat
  have hw : (0 : ℝ) < 2 ^ D.w := by positivity
  have h1 : (D.word x (2 * idx (D.R0 x.length) k) : ℝ) < 2 ^ D.w := by
    have := Nat.mod_lt (PVNP.Discrete.SweepArith.val x / 2 ^ ((2 * idx (D.R0 x.length) k) * D.w))
      (show 0 < 2 ^ D.w by positivity)
    exact_mod_cast this
  have h2 : (D.word x (2 * idx (D.R0 x.length) k + 1) : ℝ) < 2 ^ D.w := by
    have := Nat.mod_lt (PVNP.Discrete.SweepArith.val x / 2 ^ ((2 * idx (D.R0 x.length) k + 1) * D.w))
      (show 0 < 2 ^ D.w by positivity)
    exact_mod_cast this
  rw [norm_div, norm_pow, Complex.norm_two, div_le_iff₀ hw]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_natCast, Complex.norm_natCast]
  linarith

theorem u0_supported (x : List Bool) : Supported (box (D.R0 x.length)) (D.u0 x) :=
  mkB_supported _ _ _

theorem norm_u0_le (x : List Bool) : ‖D.u0 x‖ ≤ D.Abar x.length := by
  refine (norm_mkB_le _ _ _).trans ?_
  unfold Abar
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 := wt_pos D.L k
  have h2 := D.norm_dat_le x k
  have h3 : (1 : ℝ) ≤ Real.exp 2 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by norm_num)
  nlinarith

theorem anorm_u0_le (x : List Bool) : anorm (D.σ0 x.length) (D.u0 x) ≤ D.Abar x.length := by
  set n := x.length
  have hs := D.u0_supported x
  have hterm : ∀ k ∈ box (D.R0 n), aw (D.σ0 n) k * ‖D.u0 x k‖ ≤ Real.exp 2 * (wt D.L k * 2) := by
    intro k hk
    have haw : aw (D.σ0 n) k ≤ Real.exp 2 := by
      unfold aw
      refine Real.exp_le_exp.2 ?_
      rw [mem_box] at hk
      have hsz : size k ≤ 2 * (D.R0 n : ℝ) := by
        unfold size
        have a1 : |(k.1 : ℝ)| ≤ D.R0 n := by
          rw [abs_le]; constructor <;> exact_mod_cast (by omega)
        have a2 : |(k.2 : ℝ)| ≤ D.R0 n := by
          rw [abs_le]; constructor <;> exact_mod_cast (by omega)
        linarith
      unfold σ0
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      nlinarith
    have hu : ‖D.u0 x k‖ ≤ wt D.L k * 2 := by
      rw [u0, mkB_apply, if_pos hk, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (wt_pos D.L k)]
      exact mul_le_mul_of_nonneg_left (D.norm_dat_le x k) (wt_pos D.L k).le
    exact mul_le_mul haw hu (norm_nonneg _) (Real.exp_pos _).le
  unfold anorm
  rw [asq_fin hs]
  refine (Real.sqrt_le_sqrt (sum_sq_le_sq_sum _ fun k _ =>
    mul_nonneg (aw_pos _ _).le (norm_nonneg _))).trans ?_
  rw [Real.sqrt_sq (Finset.sum_nonneg fun k _ => mul_nonneg (aw_pos _ _).le (norm_nonneg _))]
  unfold Abar
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum hterm

theorem om_le_Om {R : ℕ} {k : Z2} (hk : k ∈ box R) : om D.L D.κ k ≤ D.Om R := by
  unfold om Om
  have hq0 : 0 ≤ qf D.L k := qf_nonneg D.L k
  have hq : qf D.L k ≤ (2 * Real.pi / D.L) ^ 2 * (2 * (R : ℝ) ^ 2) := by
    unfold qf xi1 xi2
    rw [mem_box] at hk
    have a1 : (k.1 : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := by
      apply sq_le_sq'
      · exact_mod_cast (by omega)
      · exact_mod_cast (by omega)
    have a2 : (k.2 : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := by
      apply sq_le_sq'
      · exact_mod_cast (by omega)
      · exact_mod_cast (by omega)
    have h2 : 0 ≤ (2 * Real.pi / D.L) ^ 2 := sq_nonneg _
    nlinarith
  have h1 : |D.κ - qf D.L k| ≤ |D.κ| + (2 * Real.pi / D.L) ^ 2 * (2 * (R : ℝ) ^ 2) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hq0]
    linarith
  calc (D.κ - qf D.L k) ^ 2 = |D.κ - qf D.L k| ^ 2 := (sq_abs _).symm
    _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) h1 2

theorem size_ge {R : ℕ} {k : Z2} (hk : k ∉ box R) : (R : ℝ) + 1 ≤ size k := by
  rw [mem_box] at hk
  unfold size
  have h1 := abs_nonneg (k.1 : ℝ)
  have h2 := abs_nonneg (k.2 : ℝ)
  by_cases a : (R : ℤ) + 1 ≤ |k.1|
  · have : (R : ℝ) + 1 ≤ |(k.1 : ℝ)| := by exact_mod_cast a
    linarith
  · have b : (R : ℤ) + 1 ≤ |k.2| := by
      rw [not_le] at a
      rw [abs_lt] at a
      rw [le_abs]
      omega
    have : (R : ℝ) + 1 ≤ |(k.2 : ℝ)| := by exact_mod_cast b
    linarith

end RDev

/-- **The four budget conditions** of an evaluation at input length `n` with cutoff `R`, order `q`,
`Nst` steps and integer scale `A`. -/
structure Budget (D : RDev) (n R q Nst : ℕ) (A : ℝ) : Prop where
  hR0 : D.R0 n ≤ R
  hNst : 1 ≤ Nst
  hA : 0 < A
  c1 : D.T n / Nst * (2 * PVNP.TaylorMajorant.rate (D.K0 n + 1) (D.Om R) (|D.β| * CA D.L ^ 2)
    (|D.γ| * CA D.L ^ 4) + 2) ≤ 1
  c2 : 4 * (D.K0 n + 1) * Nst * Real.exp (D.Lp n R * D.T n) ≤ 2 ^ (q + 1) * D.eps1 n
  c3 : 2 * Nst * Real.exp (D.Lp n R * D.T n) * D.rho R A ≤ D.eps1 n
  c4 : D.Phibar n R ≤ D.mg n / 2

namespace RDev

open PVNP.Analytic PVNP.DetectorDynamic PVNP.ContinuumPrecision PVNP.DetectorPDE

variable (D : RDev)

/-- The cutoff error of `pde_detector_poly` at the actual datum is at most its value at the
uniform data bound. -/
theorem Phi_le (n R : ℕ) {v : ℓ2} (hv : Supported (box (D.R0 n)) v)
    (hA : anorm (D.σ0 n) v ≤ D.Abar n) :
    CA D.L * anorm (σpoly D.L D.κ D.β D.γ (D.σ0 n) (anorm (D.σ0 n) v) (D.T n)) D.χ *
        (2 * BR D.L D.κ D.β D.γ (anorm (D.σ0 n) v)) *
        Real.exp (-(2 * σpoly D.L D.κ D.β D.γ (D.σ0 n) (anorm (D.σ0 n) v) (D.T n) *
          ((R : ℝ) + 1))) *
        Real.sqrt ((asq (σpoly D.L D.κ D.β D.γ (D.σ0 n) (anorm (D.σ0 n) v) (D.T n)) v +
            G D.L D.β D.γ (BR D.L D.κ D.β D.γ (anorm (D.σ0 n) v)) ^ 2 * D.T n) *
          Real.exp ((2 * KF D.L D.β D.γ (BR D.L D.κ D.β D.γ (anorm (D.σ0 n) v)) + 1) * D.T n)) ≤
      D.Phibar n R := by
  have hL := D.L_pos
  have hγ := D.γ_pos
  have hT := D.T_nonneg n
  have hσ := D.σ0_pos n
  set a := anorm (D.σ0 n) v with ha_def
  have ha0 : 0 ≤ a := anorm_nonneg _ _
  have hsp := σpoly_spec hL D.κ D.β D.γ (σ₀ := D.σ0 n) (A₀ := a) (T := D.T n) hσ.le hT
  set σp := σpoly D.L D.κ D.β D.γ (D.σ0 n) a (D.T n) with hσp
  have hsb : σpoly D.L D.κ D.β D.γ (D.σ0 n) (D.Abar n) (D.T n) ≤ σp := σpoly_anti hL hγ hT ha0 hA
  have hBR := BR_mono (κ := D.κ) (β := D.β) hL hγ ha0 hA
  have hBR0 := BR_nonneg' (L := D.L) (κ := D.κ) (β := D.β) (γ := D.γ) a
  have hχ : anorm σp D.χ ≤ anorm (D.σ0 n) D.χ := anorm_mono_fin (mkB_supported _ _ _) hsp.2.1
  have hasq : asq σp v ≤ D.Abar n ^ 2 := by
    have h1 := asq_mono_fin hv hsp.2.1
    have h2 : asq (D.σ0 n) v = a ^ 2 := by rw [ha_def, anorm, Real.sq_sqrt (asq_nonneg _ _)]
    nlinarith
  have hG := G_mono (β := D.β) (γ := D.γ) hL hBR0 hBR
  have hG0 := G_nonneg D.L D.β D.γ hBR0
  have hKF := KF_mono (β := D.β) (γ := D.γ) hL hBR0 hBR
  have hCA := CA_nonneg hL
  have han := anorm_nonneg σp D.χ
  have hχ0 := anorm_nonneg (D.σ0 n) D.χ
  have hBRA := BR_nonneg' (L := D.L) (κ := D.κ) (β := D.β) (γ := D.γ) (D.Abar n)
  unfold Phibar sbar
  gcongr

set_option maxHeartbeats 2000000 in
/-- **Analytic correctness of the integer evaluator.** If the budget conditions hold at the input
length, and the integer states `Cs j` start from the encoded datum scaled by `A` and follow the
Galerkin Taylor steps of size `T/Nst` up to the rounding error `ρ`, then the device's decision is
the comparison of the readout integer with `θ A² A_h L`, and every scaled state stays in the ball
of radius `K₀ + 1`. -/
theorem eval_correct {Lang : Set (List Bool)} (hD : D.Decides Lang) (x : List Bool)
    {R q Nst : ℕ} {A : ℝ} (hb : Budget D x.length R q Nst A)
    (Cs : ℕ → Z2 → GaussianInt) (hsupp : ∀ j, ∀ k ∉ box R, Cs j k = 0)
    (h0 : ∀ k, (Cs 0 k : ℂ) / (A : ℂ) = co D.L (D.u0 x) k)
    (hstep : ∀ j, ‖mkB D.L R (fun k => (Cs (j + 1) k : ℂ) / (A : ℂ)) -
      taylorStep D.L D.κ D.β D.γ (box R) q (D.T x.length / Nst)
        (mkB D.L R (fun k => (Cs j k : ℂ) / (A : ℂ)))‖ ≤ D.rho R A) :
    (x ∈ Lang ↔ D.θ * (A ^ 2 * D.Ah * D.L) <
      ((cprod (R + D.Rh) (cprod R (grev (ord0 (Cs Nst))) (ord0 D.H)) (ord0 (Cs Nst)) 0
        (0, 0)).re : ℝ)) ∧
    ∀ j ≤ Nst, ‖mkB D.L R (fun k => (Cs j k : ℂ) / (A : ℂ))‖ ≤ D.K0 x.length + 1 := by
  set n := x.length with hn
  have hL := D.L_pos
  have hγ := D.γ_pos
  have hT := D.T_nonneg n
  have hσ := D.σ0_pos n
  have hA := hb.hA
  set ũ : ℕ → ℓ2 := fun j => mkB D.L R (fun k => (Cs j k : ℂ) / (A : ℂ)) with hũ
  set u₀ := D.u0 x with hu₀
  have hu₀s : Supported (box (D.R0 n)) u₀ := D.u0_supported x
  have hu₀R : Supported (box R) u₀ := fun k hk => hu₀s k (fun h => hk (box_mono hb.hR0 h))
  have hũ0 : ũ 0 = u₀ := (mkB_congr fun k _ => h0 k).trans (eq_mkB hu₀R).symm
  have hnorm : ‖u₀‖ ≤ D.Abar n := D.norm_u0_le x
  have hK0 : 0 ≤ D.K0 n := D.K0_nonneg n
  have hAb := D.Abar_nonneg n
  -- the Galerkin solution
  obtain ⟨W, hW0, hWs, hWd, hWb⟩ :=
    exists_uniform_galerkin (κ := D.κ) (β := D.β) hL hγ (box R) hnorm
  have hW0' : W 0 = u₀ := by rw [hW0, trunc_eq_self hu₀R]
  -- the PDE solution and its interaction picture
  obtain ⟨u, ⟨hu0, husol⟩, -⟩ := global_wellposed (κ := D.κ) (β := D.β) hL hγ u₀
  have hdec := hD x u hu0 husol
  set w : ℝ → ℓ2 := fun s => U D.L D.κ (-s) (u s) with hw_def
  have hw : ∀ t, HasDerivAt w (Gf D.L D.κ D.β D.γ t (w t)) t := fun t =>
    ode_of_isSolution hL husol t
  have hw0 : w 0 = u₀ := by simp only [hw_def, neg_zero, U_zero, hu0]
  have hwb : ∀ t, ‖w t‖ ≤ D.K0 n := by
    intro t
    simp only [hw_def]
    rw [norm_U]
    have h1 := norm_le_apriori (κ := D.κ) (β := D.β) hL hγ (u t)
    obtain ⟨hm, hh⟩ := conservation hL husol t
    rw [hm, hh, hu0] at h1
    exact h1.trans (initial_radius_upper hL hγ hnorm)
  -- the integrator after every number of steps
  have hε := D.eps1_pos n
  have hε1 := D.eps1_le_one n
  have hρ : 0 ≤ D.rho R A := div_nonneg (Finset.sum_nonneg fun k _ => (wt_pos _ _).le) hA.le
  have hΩ : 0 ≤ D.Om R := sq_nonneg _
  have hLp : 0 ≤ D.Lp n R := add_nonneg hΩ (LF_nonneg _ _ _ _)
  have hint : ∀ j, 1 ≤ j → j ≤ Nst →
      ‖ũ j - U D.L D.κ ((j : ℝ) * (D.T n / Nst)) (W ((j : ℝ) * (D.T n / Nst)))‖ ≤ D.eps1 n := by
    intro j hj1 hjN
    have hj : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hjN' : (j : ℝ) ≤ Nst := by exact_mod_cast hjN
    have hTj : 0 ≤ (j : ℝ) * (D.T n / Nst) := by positivity
    have hsz : (j : ℝ) * (D.T n / Nst) / j = D.T n / Nst := by field_simp
    have hTjT : (j : ℝ) * (D.T n / Nst) ≤ D.T n := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    have hexp : Real.exp (D.Lp n R * ((j : ℝ) * (D.T n / Nst))) ≤ Real.exp (D.Lp n R * D.T n) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hTjT hLp)
    have e : D.Om R + LF D.L D.β D.γ (2 * (D.K0 n + 1)) = D.Lp n R := rfl
    refine certified_integrator (u := fun s => U D.L D.κ s (W s)) (ũ := ũ) hL
      (fun t => hasDerivAt_phys hL hWs hWd t) hK0 hΩ (fun k hk => D.om_le_Om hk)
      (fun t => by rw [norm_U]; exact hWb t) hTj hε hε1 hρ j q hj1 ?_ ?_ ?_ ?_ ?_
    · rw [hsz]; exact hb.c1
    · rw [e]
      calc 4 * (D.K0 n + 1) * (j : ℝ) * Real.exp (D.Lp n R * ((j : ℝ) * (D.T n / Nst)))
          ≤ 4 * (D.K0 n + 1) * Nst * Real.exp (D.Lp n R * D.T n) := by
            have h4 : 0 ≤ 4 * (D.K0 n + 1) := by positivity
            exact mul_le_mul (mul_le_mul_of_nonneg_left hjN' h4) hexp (Real.exp_pos _).le
              (by positivity)
        _ ≤ 2 ^ (q + 1) * D.eps1 n := hb.c2
    · rw [e]
      calc 2 * (j : ℝ) * Real.exp (D.Lp n R * ((j : ℝ) * (D.T n / Nst))) * D.rho R A
          ≤ 2 * Nst * Real.exp (D.Lp n R * D.T n) * D.rho R A := by
            refine mul_le_mul_of_nonneg_right ?_ hρ
            exact mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by positivity)
        _ ≤ D.eps1 n := hb.c3
    · show ũ 0 = U D.L D.κ 0 (W 0)
      rw [U_zero, hW0']
      exact hũ0
    · intro i
      rw [hsz]
      exact hstep i
  have hbnd : ∀ j ≤ Nst, ‖ũ j‖ ≤ D.K0 n + 1 := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · rw [hũ0]
      have := le_uniformRadius (L := D.L) hAb D.κ D.β D.γ
      have : D.Abar n ≤ D.K0 n := this
      linarith
    · have h1 := hint j hj1 hj
      have h2 : ‖U D.L D.κ ((j : ℝ) * (D.T n / Nst)) (W ((j : ℝ) * (D.T n / Nst)))‖ ≤ D.K0 n := by
        rw [norm_U]; exact hWb _
      calc ‖ũ j‖ = ‖(ũ j - U D.L D.κ ((j : ℝ) * (D.T n / Nst)) (W ((j : ℝ) * (D.T n / Nst)))) +
            U D.L D.κ ((j : ℝ) * (D.T n / Nst)) (W ((j : ℝ) * (D.T n / Nst)))‖ := by
            rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
        _ ≤ D.eps1 n + D.K0 n := add_le_add h1 h2
        _ ≤ D.K0 n + 1 := by linarith
  have hNst : (0 : ℝ) < Nst := by exact_mod_cast hb.hNst
  have hTN : (Nst : ℝ) * (D.T n / Nst) = D.T n := by field_simp
  have hfin := hint Nst hb.hNst le_rfl
  rw [hTN] at hfin
  -- the detector: PDE versus Galerkin
  have hreal := rev_co_det (L := D.L) D.Rh D.H (D.Ah : ℝ) D.hHerm
  have hasq : asq (D.σ0 n) u₀ ≤ (2 * D.K0 n + D.Abar n + 1) ^ 2 := by
    have h1 := D.anorm_u0_le x
    have h2 : asq (D.σ0 n) u₀ = anorm (D.σ0 n) u₀ ^ 2 := by
      rw [anorm, Real.sq_sqrt (asq_nonneg _ _)]
    rw [h2]
    have h3 := anorm_nonneg (D.σ0 n) u₀
    nlinarith
  have hM : 0 < 2 * D.K0 n + D.Abar n + 1 := by linarith
  have hχs : ASum (D.σ0 n) D.χ := asum_fin (mkB_supported _ _ _) _
  have hB : ‖w 0‖ ≤ D.Abar n := by rw [hw0]; exact hnorm
  have hRM : 2 * D.K0 n ≤ 2 * D.K0 n + D.Abar n + 1 := by linarith
  have ha : ASum (D.σ0 n) (w 0) := by rw [hw0]; exact asum_fin hu₀s _
  have h0' : asq (D.σ0 n) (w 0) ≤ (2 * D.K0 n + D.Abar n + 1) ^ 2 := by rw [hw0]; exact hasq
  have hS : ∀ k ∉ box R, ((R : ℝ) + 1) ≤ size k := fun k hk => size_ge hk
  have hW0'' : W 0 = trunc (box R) (w 0) := by rw [hW0, hw0]
  have hRB : uniformRadius D.L D.κ D.β D.γ (D.Abar n) ≤ D.K0 n := le_rfl
  have hpde := pde_detector_poly hL hγ hreal hσ hM hT hχs hw hB hwb hRB hRM ha h0' hS hWs hWd
    hW0''
  rw [hw0] at hpde
  have hU : U D.L D.κ (D.T n) (w (D.T n)) = u (D.T n) := U_U_neg _ _ _ _
  rw [hU] at hpde
  -- the readout
  have hUW : ‖U D.L D.κ (D.T n) (W (D.T n))‖ ≤ D.K0 n := by rw [norm_U]; exact hWb _
  have hũN := hbnd Nst le_rfl
  have hC := Cdet_nonneg hL D.χ
  have hlip := Jdet_lipschitz hL hreal (ũ Nst) (U D.L D.κ (D.T n) (W (D.T n)))
  have herr : |Jdet D.L D.χ (ũ Nst) - Jdet D.L D.χ (u (D.T n))| < D.mg n := by
    have e1 : |Jdet D.L D.χ (ũ Nst) - Jdet D.L D.χ (U D.L D.κ (D.T n) (W (D.T n)))| ≤
        D.mg n / 4 := by
      refine hlip.trans ?_
      refine le_trans ?_ (D.Cdet_eps1 n)
      have hs : ‖ũ Nst‖ + ‖U D.L D.κ (D.T n) (W (D.T n))‖ ≤ 2 * D.K0 n + 1 := by linarith
      have h0' : 0 ≤ ‖ũ Nst‖ + ‖U D.L D.κ (D.T n) (W (D.T n))‖ := by positivity
      calc Cdet D.L D.χ * (‖ũ Nst‖ + ‖U D.L D.κ (D.T n) (W (D.T n))‖) *
            ‖ũ Nst - U D.L D.κ (D.T n) (W (D.T n))‖
          ≤ Cdet D.L D.χ * (2 * D.K0 n + 1) * D.eps1 n := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hs hC) hfin (norm_nonneg _) ?_
            positivity
        _ = _ := rfl
    have e2 : |Jdet D.L D.χ (U D.L D.κ (D.T n) (W (D.T n))) - Jdet D.L D.χ (u (D.T n))| ≤
        D.mg n / 2 := by
      rw [abs_sub_comm]
      exact hpde.trans ((D.Phi_le n R hu₀s (D.anorm_u0_le x)).trans hb.c4)
    have := D.mg_pos n
    calc |Jdet D.L D.χ (ũ Nst) - Jdet D.L D.χ (u (D.T n))|
        ≤ |Jdet D.L D.χ (ũ Nst) - Jdet D.L D.χ (U D.L D.κ (D.T n) (W (D.T n)))| +
          |Jdet D.L D.χ (U D.L D.κ (D.T n) (W (D.T n))) - Jdet D.L D.χ (u (D.T n))| :=
          abs_sub_le _ _ _
      _ ≤ D.mg n / 4 + D.mg n / 2 := add_le_add e1 e2
      _ < D.mg n := by linarith
  have hAh : (0 : ℝ) < D.Ah := by exact_mod_cast D.hAh
  have hJ : Jdet D.L D.χ (ũ Nst) =
      ((cprod (R + D.Rh) (cprod R (grev (ord0 (Cs Nst))) (ord0 D.H)) (ord0 (Cs Nst)) 0
        (0, 0)).re : ℝ) / (A ^ 2 * D.Ah * D.L) :=
    Jdet_int hL R D.Rh (Cs Nst) D.H hA hAh (hsupp Nst) D.hH D.hHerm
  have hpos : 0 < A ^ 2 * D.Ah * D.L := by positivity
  refine ⟨⟨fun hx => ?_, fun hlt => ?_⟩, hbnd⟩
  · have h1 := hdec.1 hx
    have h3 : D.θ < Jdet D.L D.χ (ũ Nst) := by linarith [(abs_lt.1 herr).1]
    rw [hJ, lt_div_iff₀ hpos] at h3
    exact h3
  · by_contra hx
    have h1 := hdec.2 hx
    have h3 : Jdet D.L D.χ (ũ Nst) < D.θ := by linarith [(abs_lt.1 herr).2]
    rw [hJ, div_lt_iff₀ hpos] at h3
    linarith

end RDev

end PVNP.Eval
