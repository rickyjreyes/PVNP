import PVNP.EvalReadout
import PVNP.AnalyticAlmostConservation
import PVNP.AnalyticSimulation
import PVNP.ContinuumPrecision
import PVNP.UniformGalerkinRadius
import PVNP.TorusWellPosed

/-!
# The restricted continuum device class

A **data-input device** of the frozen torus PDE
`i∂ₜψ = (Δ+κ)²ψ − β|ψ|²ψ + γ|ψ|⁴ψ` on `T_L²` is given by

* rational dimensionless parameters: `L = 2πℓ` with `ℓ = ln/ld`, `κ = kn/kd`, and the Fourier-space
  couplings `β/L² = bn/bd`, `γ/L⁴ = gn/gd > 0`;
* a real detector `χ` with rational Fourier coefficients `H_k / A_h` on the box `|k|∞ ≤ R_h`;
* a threshold `θ = θn/(θd L)`, a margin `m(n) = e^{−mc (n+1)^me} / (md L)` and a polynomial horizon
  `T(n) = tn (n+1)^te / td`;
* the input format: the input `x` of length `n`, read as consecutive `w`-bit words, gives the real
  and imaginary parts of the Fourier coefficients `ψ̂₀(k) = (d_re + i d_im)/2^w` of the initial field
  on the box `|k|∞ ≤ R₀(n) = r0 (n+1)^e0`, in row-major order; bits past the end of `x` are zero.

The device decides `Lang` when, for every input `x`, the solution from the encoded datum has
detector reading at least `θ + m(n)` if `x ∈ Lang` and at most `θ − m(n)` otherwise. Nothing about
the language or the answer enters the definition: the device sees only the encoded datum, and every
input has to respect the margin.

This module also proves the two exact identities that tie the integer evaluator to the analysis:
the readout integer is `A² A_h L` times the detector reading of the integer state, and the integer
Taylor step is the Galerkin Taylor step up to one rounding per coefficient.
-/

namespace PVNP.Eval

open Finset PVNP.Torus PVNP.TorusGalerkin PVNP.GalerkinTaylor Complex PVNP.Discrete.SweepReg

variable {L : ℝ}

/-! ### Finitely supported states -/

/-- The `H²` state with Fourier coefficients `c` on `box R` and zero elsewhere. -/
noncomputable def mkB (L : ℝ) (R : ℕ) (c : Z2 → ℂ) : ℓ2 :=
  ∑ k ∈ box R, lp.single 2 k ((wt L k : ℂ) * c k)

theorem mkB_apply (L : ℝ) (R : ℕ) (c : Z2 → ℂ) (k : Z2) :
    mkB L R c k = if k ∈ box R then (wt L k : ℂ) * c k else 0 := by
  rw [mkB, lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_single, Pi.single_apply]
  rw [Finset.sum_ite_eq]

theorem co_mkB (L : ℝ) (R : ℕ) (c : Z2 → ℂ) (k : Z2) :
    co L (mkB L R c) k = if k ∈ box R then c k else 0 := by
  rw [co, mkB_apply]
  split_ifs
  · rw [mul_div_cancel_left₀ _ (wt_ne_zero L k)]
  · rw [zero_div]

theorem mkB_supported (L : ℝ) (R : ℕ) (c : Z2 → ℂ) : Supported (box R) (mkB L R c) := by
  intro k hk; rw [mkB_apply, if_neg hk]

theorem norm_mkB_le (L : ℝ) (R : ℕ) (c : Z2 → ℂ) :
    ‖mkB L R c‖ ≤ ∑ k ∈ box R, wt L k * ‖c k‖ := by
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
  rw [lp.norm_single (by norm_num), norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (wt_pos L k)]

/-- A state supported on `box R` is the finite state of its own coefficients. -/
theorem eq_mkB {R : ℕ} {v : ℓ2} (hv : Supported (box R) v) : v = mkB L R (co L v) := by
  ext k
  rw [mkB_apply]
  split_ifs with hk
  · rw [wt_mul_co]
  · exact hv k hk

theorem mkB_congr {R : ℕ} {c c' : Z2 → ℂ} (h : ∀ k ∈ box R, c k = c' k) :
    mkB L R c = mkB L R c' :=
  Finset.sum_congr rfl fun k hk => by rw [h k hk]

theorem trunc_eq_self {S : Finset Z2} {v : ℓ2} (hv : Supported S v) : trunc S v = v := by
  ext k
  rw [trunc_apply]
  split_ifs with hk
  · rfl
  · exact (hv k hk).symm

/-! ### The detector reading of finite states -/

theorem tsum_box {R : ℕ} {f : Z2 → ℂ} (hf : ∀ k ∉ box R, f k = 0) :
    ∑' k, f k = ∑ k ∈ box R, f k :=
  tsum_eq_sum fun k hk => hf k hk

/-- **The detector reading of a finite state** as a finite double sum. -/
theorem Jdet_mkB (hL : 0 < L) {R Rh : ℕ} {c h : Z2 → ℂ} (hreal : rev (co L (mkB L Rh h)) = co L (mkB L Rh h)) :
    Jdet L (mkB L Rh h) (mkB L R c) =
      ((L : ℂ)⁻¹ * ∑ k ∈ box R, (starRingEnd ℂ) (c k) *
        ∑ j ∈ box R, co L (mkB L Rh h) (k - j) * c j).re := by
  rw [Jdet_eq_re hL hreal, inner_Lc, co_mulH hL]
  congr 1
  rw [tsum_box (R := R) (fun k hk => by rw [co_mkB L R c k, if_neg hk, map_zero, zero_mul]),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hpr : pr L (co L (mkB L Rh h)) (co L (mkB L R c)) k =
      (L : ℂ)⁻¹ * ∑ j ∈ box R, co L (mkB L Rh h) (k - j) * c j := by
    rw [pr, tsum_box (R := R) (fun j hj => by rw [co_mkB L R c j, if_neg hj, mul_zero])]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [co_mkB L R c j, if_pos hj]
  rw [hpr, co_mkB L R c k, if_pos hk]
  ring

/-! ### The integer readout -/

/-- The order-`0` embedding of a Fourier array. -/
def ord0 (C : Z2 → GaussianInt) : ℕ → Z2 → GaussianInt := fun i k => if i = 0 then C k else 0

theorem box_mono {s t : ℕ} (h : s ≤ t) : box s ⊆ box t := by
  intro k hk
  rw [mem_box] at hk ⊢
  omega

theorem cprod_zero {R' : Type*} [CommRing R'] (s : ℕ) (f g : ℕ → Z2 → R') (k : Z2) :
    cprod s f g 0 k = ∑ j ∈ box s, f 0 j * g 0 (k - j) := by
  simp [cprod]

/-- **The readout integer** is the Hermitian form `Σ_k C̄_k (H ⋆ C)_k`. -/
theorem readout_int (R Rh : ℕ) (C H : Z2 → GaussianInt) (hC : ∀ k ∉ box R, C k = 0) :
    cprod (R + Rh) (cprod R (grev (ord0 C)) (ord0 H)) (ord0 C) 0 (0, 0) =
      ∑ k ∈ box R, star (C k) * ∑ j ∈ box R, H (k - j) * C j := by
  have e1 : ∀ j : Z2, cprod R (grev (ord0 C)) (ord0 H) 0 j =
      ∑ k ∈ box R, star (C k) * H (j + k) := by
    intro j
    rw [cprod_zero, ← Ev.sum_box_neg R (fun k => star (C k) * H (j + k))]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [grev, ord0, sub_eq_add_neg, ↓reduceIte]
  have e3 : ∀ j : Z2, ord0 C 0 ((0, 0) - j) = C (-j) := fun j => by
    have : ((0, 0) : Z2) - j = -j := by ext <;> simp
    simp only [ord0, ↓reduceIte, this]
  have e2 : ∑ j ∈ box (R + Rh), (∑ k ∈ box R, star (C k) * H (j + k)) * C (-j) =
      ∑ j ∈ box (R + Rh), (∑ k ∈ box R, star (C k) * H (k - j)) * C j := by
    rw [← Ev.sum_box_neg (R + Rh) (fun j => (∑ k ∈ box R, star (C k) * H (k - j)) * C j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [neg_neg, sub_neg_eq_add, add_comm]
  rw [cprod_zero]
  simp_rw [e1, e3]
  rw [e2]
  calc ∑ j ∈ box (R + Rh), (∑ k ∈ box R, star (C k) * H (k - j)) * C j
      = ∑ j ∈ box (R + Rh), ∑ k ∈ box R, star (C k) * (H (k - j) * C j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k ∈ box R, ∑ j ∈ box (R + Rh), star (C k) * (H (k - j) * C j) := Finset.sum_comm
    _ = ∑ k ∈ box R, star (C k) * ∑ j ∈ box R, H (k - j) * C j := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine (Finset.sum_subset (box_mono (Nat.le_add_right R Rh)) fun j _ hj => ?_).symm
        rw [hC j hj, mul_zero, mul_zero]

/-- The detector of a Hermitian integer array is real. -/
theorem rev_co_det (Rh : ℕ) (H : Z2 → GaussianInt) (Ah : ℝ) (hH : ∀ k, H (-k) = star (H k)) :
    rev (co L (mkB L Rh (fun k => (H k : ℂ) / Ah))) = co L (mkB L Rh (fun k => (H k : ℂ) / Ah)) := by
  funext k
  rw [rev, co_mkB, co_mkB]
  have hm : -k ∈ box Rh ↔ k ∈ box Rh := ⟨fun h => by simpa using neg_mem_box h, neg_mem_box⟩
  by_cases hk : k ∈ box Rh
  · rw [if_pos (hm.2 hk), if_pos hk, map_div₀, hH, GaussianInt.toComplex_star, Complex.conj_conj,
      Complex.conj_ofReal]
  · rw [if_neg (fun h => hk (hm.1 h)), if_neg hk, map_zero]

theorem co_det (Rh : ℕ) (H : Z2 → GaussianInt) (Ah : ℝ) (hH : ∀ k ∉ box Rh, H k = 0) (m : Z2) :
    co L (mkB L Rh (fun k => (H k : ℂ) / Ah)) m = (H m : ℂ) / Ah := by
  rw [co_mkB]
  split_ifs with hm
  · rfl
  · rw [hH m hm, GaussianInt.toComplex_zero, zero_div]

/-- **The integer readout is `A² A_h L` times the detector reading of the integer state.** -/
theorem Jdet_int (hL : 0 < L) (R Rh : ℕ) (C H : Z2 → GaussianInt) {A Ah : ℝ} (hA : 0 < A)
    (hAh : 0 < Ah) (hC : ∀ k ∉ box R, C k = 0) (hH : ∀ k ∉ box Rh, H k = 0)
    (hHerm : ∀ k, H (-k) = star (H k)) :
    Jdet L (mkB L Rh (fun k => (H k : ℂ) / Ah)) (mkB L R (fun k => (C k : ℂ) / A)) =
      ((cprod (R + Rh) (cprod R (grev (ord0 C)) (ord0 H)) (ord0 C) 0 (0, 0)).re : ℝ) /
        (A ^ 2 * Ah * L) := by
  rw [Jdet_mkB hL (rev_co_det Rh H Ah hHerm), readout_int R Rh C H hC]
  simp_rw [co_det Rh H Ah hH]
  have hA' : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hAh' : (Ah : ℂ) ≠ 0 := by exact_mod_cast hAh.ne'
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have e : (L : ℂ)⁻¹ * ∑ k ∈ box R, (starRingEnd ℂ) ((C k : ℂ) / A) *
        ∑ j ∈ box R, (H (k - j) : ℂ) / Ah * ((C j : ℂ) / A) =
      (((∑ k ∈ box R, star (C k) * ∑ j ∈ box R, H (k - j) * C j : GaussianInt) : ℂ)) /
        ((A ^ 2 * Ah * L : ℝ) : ℂ) := by
    rw [map_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [GaussianInt.toComplex_mul, map_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [GaussianInt.toComplex_mul, GaussianInt.toComplex_star, map_div₀, Complex.conj_ofReal]
    push_cast
    field_simp
  rw [e, Complex.div_ofReal_re, ← GaussianInt.intCast_re]

/-! ### The integer Taylor step -/

theorem co_taylorStep (κ β γ : ℝ) (S : Finset Z2) (q : ℕ) (h : ℝ) (v : ℓ2) (k : Z2) :
    co L (taylorStep L κ β γ S q h v) k =
      ∑ n ∈ range (q + 1), (h : ℂ) ^ n * co L (coeff L κ β γ S v n) k := by
  rw [taylorStep, co_sum', Finset.sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [co_rsmul]
  push_cast
  rfl

theorem taylorStep_supported (κ β γ : ℝ) (R q : ℕ) (h : ℝ) {v : ℓ2} (hv : Supported (box R) v) :
    Supported (box R) (taylorStep L κ β γ (box R) q h v) := by
  intro k hk
  rw [taylorStep, lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [lp.coeFn_smul, Pi.smul_apply, coeff_supported κ β γ R hv n k hk, smul_zero]

/-- The error of rounding to the nearest integer. -/
theorem rnd_err (s D : ℤ) (hD : 0 < D) : |((Ev.rnd s D : ℤ) : ℝ) - (s : ℝ) / D| ≤ 1 / 2 := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have e := Int.emod_add_ediv (s + D / 2) D
  have h1 := Int.emod_nonneg (s + D / 2) hD.ne'
  have h2 := Int.emod_lt_of_pos (s + D / 2) hD
  have h3 := Int.emod_add_ediv D 2
  have h4 := Int.emod_nonneg D (by norm_num : (2 : ℤ) ≠ 0)
  have h5 := Int.emod_lt_of_pos D (by norm_num : (0 : ℤ) < 2)
  set m := (s + D / 2) / D with hm
  set r := (s + D / 2) % D
  set d := D / 2
  have hr : Ev.rnd s D = m := rfl
  rw [hr, abs_le]
  have key : (D : ℝ) * m - s = d - r := by
    have : (r : ℝ) + D * m = s + d := by exact_mod_cast e
    linarith
  have hd1 : (2 : ℝ) * d ≤ D := by
    have : D % 2 + 2 * d = D := h3
    have : (2 : ℤ) * d ≤ D := by omega
    exact_mod_cast this
  have hd2 : (D : ℝ) ≤ 2 * d + 1 := by
    have : D % 2 + 2 * d = D := h3
    have : D ≤ 2 * d + 1 := by omega
    exact_mod_cast this
  have hr0 : (0 : ℝ) ≤ r := by exact_mod_cast h1
  have hr1 : (r : ℝ) + 1 ≤ D := by
    have : r + 1 ≤ D := by omega
    exact_mod_cast this
  have hdiv : (s : ℝ) / D = m - (d - r) / D := by
    field_simp
    linarith
  rw [hdiv, sub_sub_cancel]
  constructor
  · rw [le_div_iff₀ hD']; linarith
  · rw [div_le_iff₀ hD']; linarith

end PVNP.Eval
