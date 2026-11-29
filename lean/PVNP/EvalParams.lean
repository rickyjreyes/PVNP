import PVNP.EvalBounds

/-!
# Polynomial parameter selection

Every analytic quantity the evaluator's error budget depends on (the uniform data bound, the a
priori radius, the bootstrap and nonlinearity constants, the dispersion bound on the cutoff box,
the inverse of the polynomial radius) is bounded by a polynomial in `n + 1`. This module proves
those bounds (`PBR`), and then chooses the cutoff `R`, the steps per unit time `N'`, the order `q`
and the precision exponent `a` as monomials `c (n+1)^d` so that the four budget conditions hold
for **every** input length (`budget_holds`).
-/

namespace PVNP.Eval

open Finset PVNP.Torus PVNP.TorusGalerkin PVNP.GalerkinTaylor PVNP.Analytic
open PVNP.DetectorDynamic PVNP.ContinuumPrecision

/-! ### Polynomially bounded real sequences -/

/-- `f` is bounded by a monomial in `n + 1`. -/
def PBR (f : ℕ → ℝ) : Prop := ∃ c d : ℕ, ∀ n, f n ≤ c * ((n : ℝ) + 1) ^ d

theorem one_le_nu (n : ℕ) : (1 : ℝ) ≤ (n : ℝ) + 1 := by
  have := Nat.cast_nonneg (α := ℝ) n; linarith

theorem nu_pow_mono (n : ℕ) {d e : ℕ} (h : d ≤ e) : ((n : ℝ) + 1) ^ d ≤ ((n : ℝ) + 1) ^ e :=
  pow_le_pow_right₀ (one_le_nu n) h

namespace PBR

theorem const (r : ℝ) : PBR (fun _ => r) :=
  ⟨⌈r⌉₊, 0, fun n => by simpa using Nat.le_ceil r⟩

theorem nu : PBR (fun n => (n : ℝ) + 1) := ⟨1, 1, fun n => by simp⟩

theorem mono {f g : ℕ → ℝ} (h : ∀ n, f n ≤ g n) (hg : PBR g) : PBR f := by
  obtain ⟨c, d, hc⟩ := hg
  exact ⟨c, d, fun n => (h n).trans (hc n)⟩

theorem add {f g : ℕ → ℝ} (hf : PBR f) (hg : PBR g) : PBR (fun n => f n + g n) := by
  obtain ⟨c, d, hc⟩ := hf
  obtain ⟨c', d', hc'⟩ := hg
  refine ⟨c + c', max d d', fun n => ?_⟩
  have h1 := nu_pow_mono n (le_max_left d d')
  have h2 := nu_pow_mono n (le_max_right d d')
  have h3 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have h4 : (0 : ℝ) ≤ c' := Nat.cast_nonneg c'
  push_cast
  nlinarith [hc n, hc' n]

theorem mul {f g : ℕ → ℝ} (hf : PBR f) (hg : PBR g) (h0f : ∀ n, 0 ≤ f n)
    (h0g : ∀ n, 0 ≤ g n) : PBR (fun n => f n * g n) := by
  obtain ⟨c, d, hc⟩ := hf
  obtain ⟨c', d', hc'⟩ := hg
  refine ⟨c * c', d + d', fun n => ?_⟩
  calc f n * g n ≤ (c * ((n : ℝ) + 1) ^ d) * (c' * ((n : ℝ) + 1) ^ d') :=
        mul_le_mul (hc n) (hc' n) (h0g n) ((h0f n).trans (hc n))
    _ = ((c * c' : ℕ) : ℝ) * ((n : ℝ) + 1) ^ (d + d') := by push_cast; ring

theorem pow {f : ℕ → ℝ} (hf : PBR f) (h0 : ∀ n, 0 ≤ f n) (k : ℕ) : PBR (fun n => f n ^ k) := by
  induction k with
  | zero => simpa using const 1
  | succ k ih =>
    have := mul ih hf (fun n => pow_nonneg (h0 n) k) h0
    simpa [pow_succ] using this

theorem sqrt {f : ℕ → ℝ} (hf : PBR f) (h0 : ∀ n, 0 ≤ f n) : PBR (fun n => Real.sqrt (f n)) := by
  refine mono (g := fun n => f n + 1) (fun n => ?_) (add hf (const 1))
  have h := Real.sqrt_le_sqrt (show f n ≤ (f n + 1) ^ 2 by nlinarith [h0 n])
  rwa [Real.sqrt_sq (by linarith [h0 n])] at h

/-- A monomial bound with a natural coefficient at least `1`. -/
theorem nat_bound {f : ℕ → ℝ} (hf : PBR f) : ∃ c d : ℕ, 1 ≤ c ∧ ∀ n, f n ≤ ((c * (n + 1) ^ d : ℕ) : ℝ) := by
  obtain ⟨c, d, hc⟩ := hf
  refine ⟨c + 1, d, by omega, fun n => (hc n).trans ?_⟩
  push_cast
  have := pow_nonneg (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity) d
  nlinarith

end PBR

theorem PBR.cmul {f : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r) (hf : PBR f) (h0 : ∀ n, 0 ≤ f n) :
    PBR (fun n => r * f n) := PBR.mul (PBR.const r) hf (fun _ => hr) h0

theorem PBR.of_eq {f g : ℕ → ℝ} (h : ∀ n, f n = g n) (hg : PBR g) : PBR f :=
  PBR.mono (fun n => (h n).le) hg

/-! ### Polynomial bounds for the analytic constants -/

section Funs

variable {L κ β γ : ℝ}

theorem pbr_potBudget (hL : 0 < L) {f : ℕ → ℝ} (hf : PBR f) (h0 : ∀ n, 0 ≤ f n) :
    PBR (fun n => potBudget L β γ (f n)) := by
  have hc : 0 ≤ L⁻¹ * Real.sqrt (SL L) := mul_nonneg (inv_nonneg.2 hL.le) (Real.sqrt_nonneg _)
  have h1 : PBR (fun n => L⁻¹ * Real.sqrt (SL L) * f n) := PBR.cmul hc hf h0
  have h10 : ∀ n, 0 ≤ L⁻¹ * Real.sqrt (SL L) * f n := fun n => mul_nonneg hc (h0 n)
  refine PBR.of_eq (fun n => rfl) (PBR.add (PBR.cmul (by positivity) (PBR.pow h1 h10 2)
    (fun n => by positivity)) (PBR.cmul (by positivity) (PBR.pow h1 h10 4) (fun n => by positivity)))

theorem energyBudget_nonneg' (B : ℝ) : 0 ≤ energyBudget L κ β γ B := by
  unfold energyBudget
  have := potBudget_nonneg L β γ B
  positivity

theorem pbr_energyBudget (hL : 0 < L) {f : ℕ → ℝ} (hf : PBR f) (h0 : ∀ n, 0 ≤ f n) :
    PBR (fun n => energyBudget L κ β γ (f n)) :=
  PBR.of_eq (fun n => rfl) (PBR.add
    (PBR.pow (PBR.cmul (by positivity) hf h0) (fun n => by have := h0 n; positivity) 2)
    (PBR.mul (pbr_potBudget (β := β) (γ := γ) hL hf h0) (PBR.pow hf h0 2)
      (fun n => potBudget_nonneg _ _ _ _) (fun n => by positivity)))

theorem pbr_Rap (hγ : 0 < γ) {M H : ℕ → ℝ} (hM : PBR M) (hM0 : ∀ n, 0 ≤ M n) (hH : PBR H)
    (hH0 : ∀ n, 0 ≤ H n) : PBR (fun n => Rap κ β γ (M n) (H n)) := by
  have hc : 0 ≤ 3 * β ^ 2 / (16 * γ) := div_nonneg (by positivity) (by linarith)
  exact PBR.of_eq (fun n => rfl) (PBR.add
    (PBR.cmul (by positivity) (PBR.sqrt hM hM0) (fun n => Real.sqrt_nonneg _))
    (PBR.sqrt (PBR.add hH (PBR.cmul hc hM hM0)) (fun n => by have := hH0 n; have := hM0 n; positivity)))

theorem pbr_uniformRadius (hL : 0 < L) (hγ : 0 < γ) {f : ℕ → ℝ} (hf : PBR f)
    (h0 : ∀ n, 0 ≤ f n) : PBR (fun n => uniformRadius L κ β γ (f n)) :=
  PBR.of_eq (fun n => rfl) (pbr_Rap hγ (PBR.pow hf h0 2) (fun n => by have := h0 n; positivity)
    (pbr_energyBudget (κ := κ) (β := β) (γ := γ) hL hf h0) (fun n => energyBudget_nonneg' _))

theorem pbr_BR (hL : 0 < L) (hγ : 0 < γ) {f : ℕ → ℝ} (hf : PBR f) (h0 : ∀ n, 0 ≤ f n) :
    PBR (fun n => BR L κ β γ (f n)) :=
  PBR.of_eq (fun n => rfl) (pbr_Rap hγ (PBR.add (PBR.pow hf h0 2) (PBR.const 1))
    (fun n => by have := h0 n; positivity)
    (PBR.add (pbr_energyBudget (κ := κ) (β := β) (γ := γ) hL hf h0) (PBR.const 1))
    (fun n => by have := energyBudget_nonneg' (L := L) (κ := κ) (β := β) (γ := γ) (f n); positivity))

theorem pbr_LF (hL : 0 < L) {f : ℕ → ℝ} (hf : PBR f) (h0 : ∀ n, 0 ≤ f n) :
    PBR (fun n => LF L β γ (f n)) := by
  have hCA := CA_nonneg hL
  exact PBR.of_eq (fun n => rfl) (PBR.add
    (PBR.cmul (abs_nonneg β) (PBR.cmul (by positivity) (PBR.pow hf h0 2) (fun n => by positivity))
      (fun n => by positivity))
    (PBR.cmul (abs_nonneg γ) (PBR.cmul (by positivity) (PBR.pow hf h0 4) (fun n => by positivity))
      (fun n => by positivity)))

theorem pbr_KF (hL : 0 < L) {f : ℕ → ℝ} (hf : PBR f) (h0 : ∀ n, 0 ≤ f n) :
    PBR (fun n => KF L β γ (f n)) := by
  have hCA := CA_nonneg hL
  exact PBR.of_eq (fun n => rfl) (PBR.add
    (PBR.cmul (by positivity) (PBR.pow hf h0 2) (fun n => by positivity))
    (PBR.cmul (by positivity) (PBR.pow hf h0 4) (fun n => by positivity)))

theorem pbr_G (hL : 0 < L) {f : ℕ → ℝ} (hf : PBR f) (h0 : ∀ n, 0 ≤ f n) :
    PBR (fun n => G L β γ (f n)) := by
  have hCA := CA_nonneg hL
  exact PBR.of_eq (fun n => rfl) (PBR.add
    (PBR.cmul (by positivity) (PBR.pow hf h0 3) (fun n => by have := h0 n; positivity))
    (PBR.cmul (by positivity) (PBR.pow hf h0 5) (fun n => by have := h0 n; positivity)))

theorem pbr_KR (hL : 0 < L) {f : ℕ → ℝ} (hf : PBR f) (h0 : ∀ n, 0 ≤ f n) :
    PBR (fun n => KR L κ β γ (f n)) := by
  have hCA := CA_nonneg hL
  have hCB := CB_nonneg hL
  have h2 : PBR (fun n => 2 * f n) := PBR.cmul (by norm_num) hf h0
  have h20 : ∀ n, 0 ≤ 2 * f n := fun n => by have := h0 n; positivity
  have hLF := pbr_LF (β := β) (γ := γ) hL h2 h20
  have hQR : PBR (fun n => QR L β γ (2 * f n)) :=
    PBR.of_eq (fun n => rfl) (PBR.cmul hCB (PBR.add
      (PBR.cmul (by positivity) (PBR.pow h2 h20 3) (fun n => by have := h20 n; positivity))
      (PBR.cmul (by positivity) (PBR.pow h2 h20 5) (fun n => by have := h20 n; positivity)))
      (fun n => by have := h20 n; positivity))
  refine PBR.of_eq (fun n => rfl) (PBR.mul (PBR.add (PBR.add (PBR.cmul (by norm_num) hf h0)
    (PBR.cmul (by positivity) hf h0)) (PBR.cmul (by norm_num)
      (PBR.mul hLF hf (fun n => LF_nonneg _ _ _ _) h0) (fun n => by
        have := LF_nonneg L β γ (2 * f n); have := h0 n; positivity))) hQR
    (fun n => by have := LF_nonneg L β γ (2 * f n); have := h0 n; positivity)
    (fun n => QR_nonneg hL β γ (h20 n)))

theorem pbr_rate {K Ω : ℕ → ℝ} {b g : ℝ} (hb : 0 ≤ b) (hg : 0 ≤ g) (hK : PBR K)
    (hK0 : ∀ n, 0 ≤ K n) (hΩ : PBR Ω) (hΩ0 : ∀ n, 0 ≤ Ω n) :
    PBR (fun n => PVNP.TaylorMajorant.rate (K n) (Ω n) b g) :=
  PBR.of_eq (fun n => rfl) (PBR.cmul (by norm_num) (PBR.add (PBR.add hΩ
    (PBR.cmul (by positivity) (PBR.pow hK hK0 2) (fun n => by positivity)))
    (PBR.cmul (by positivity) (PBR.pow hK hK0 4) (fun n => by positivity)))
    (fun n => by have := hΩ0 n; positivity))

end Funs

/-! ### The budget at one input length -/

theorem le_exp_self' (t : ℝ) : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]

theorem exp_half_le_two_pow (m : ℕ) : Real.exp ((m : ℝ) / 2) ≤ 2 ^ m := by
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine Real.exp_le_exp.2 ?_
  have := Real.log_two_gt_d9
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

namespace RDev

variable (D : RDev)

/-- A bound for the sum of the weights over `box R`. -/
noncomputable def Wsum (R : ℕ) : ℝ :=
  (2 * (R : ℝ) + 1) ^ 2 * (1 + (2 * Real.pi / D.L) ^ 2 * (2 * (R : ℝ) ^ 2))

theorem qf_le' {R : ℕ} {k : Z2} (hk : k ∈ box R) :
    qf D.L k ≤ (2 * Real.pi / D.L) ^ 2 * (2 * (R : ℝ) ^ 2) := by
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

theorem sum_wt_le (R : ℕ) : ∑ k ∈ box R, wt D.L k ≤ D.Wsum R := by
  calc ∑ k ∈ box R, wt D.L k ≤ ∑ k ∈ box R, (1 + (2 * Real.pi / D.L) ^ 2 * (2 * (R : ℝ) ^ 2)) :=
        Finset.sum_le_sum fun k hk => by unfold wt; linarith [D.qf_le' hk]
    _ = D.Wsum R := by rw [Finset.sum_const, nsmul_eq_mul, card_box]; rfl

theorem pbr_Wsum {R : ℕ → ℕ} (hR : PBR (fun n => (R n : ℝ))) : PBR (fun n => D.Wsum (R n)) := by
  have hR0 : ∀ n, (0 : ℝ) ≤ R n := fun n => Nat.cast_nonneg _
  exact PBR.of_eq (fun n => rfl) (PBR.mul
    (PBR.pow (PBR.add (PBR.cmul (by norm_num) hR hR0) (PBR.const 1)) (fun n => by
      have := hR0 n; positivity) 2)
    (PBR.add (PBR.const 1) (PBR.cmul (sq_nonneg _) (PBR.cmul (by norm_num) (PBR.pow hR hR0 2)
      (fun n => by positivity)) (fun n => by positivity)))
    (fun n => by positivity) (fun n => by positivity))

theorem pbr_R0 : PBR (fun n => (D.R0 n : ℝ)) := ⟨D.r0, D.e0, fun n => by simp [R0]⟩

theorem pbr_mono {c d : ℕ} : PBR (fun n => (((c * (n + 1) ^ d : ℕ)) : ℝ)) :=
  ⟨c, d, fun n => by push_cast; rfl⟩

theorem Abar_le (n : ℕ) : D.Abar n ≤ Real.exp 2 * (2 * D.Wsum (D.R0 n)) := by
  unfold Abar
  rw [← Finset.sum_mul, mul_comm (∑ k ∈ box (D.R0 n), wt D.L k) 2]
  gcongr
  exact D.sum_wt_le _

theorem pbr_Abar : PBR (fun n => D.Abar n) :=
  PBR.mono (fun n => D.Abar_le n) (PBR.cmul (by positivity) (PBR.cmul (by norm_num)
    (D.pbr_Wsum D.pbr_R0) (fun n => by unfold Wsum; positivity)) (fun n => by unfold Wsum; positivity))

theorem pbr_K0 : PBR (fun n => D.K0 n) :=
  pbr_uniformRadius D.L_pos D.γ_pos D.pbr_Abar D.Abar_nonneg

theorem pbr_T : PBR (fun n => D.T n) := by
  refine PBR.mono (g := fun n => (D.tn : ℝ) * ((n : ℝ) + 1) ^ D.te) (fun n => ?_) ⟨D.tn, D.te, fun n => le_rfl⟩
  unfold T
  have : (1 : ℝ) ≤ D.td := by exact_mod_cast D.htd
  exact div_le_self (by positivity) this

theorem pbr_BRA : PBR (fun n => BR D.L D.κ D.β D.γ (D.Abar n)) :=
  pbr_BR D.L_pos D.γ_pos D.pbr_Abar D.Abar_nonneg

theorem BRA_nonneg (n : ℕ) : 0 ≤ BR D.L D.κ D.β D.γ (D.Abar n) := BR_nonneg' _

/-- The inverse of the polynomial radius is at most `Sinv`. -/
noncomputable def Sinv (n : ℕ) : ℝ :=
  ((D.R0 n : ℝ) + 1) + (1 + D.T n * KR D.L D.κ D.β D.γ (BR D.L D.κ D.β D.γ (D.Abar n))) ^ 2

theorem sbar_ge (n : ℕ) : 1 / D.Sinv n ≤ D.sbar n := by
  have hK := KR_nonneg D.L_pos D.κ D.β D.γ (D.BRA_nonneg n)
  have hT := D.T_nonneg n
  set K := KR D.L D.κ D.β D.γ (BR D.L D.κ D.β D.γ (D.Abar n))
  have h1 : 0 < 1 + D.T n * K := by positivity
  unfold sbar σpoly Sinv σ0
  have hR : (0 : ℝ) ≤ D.R0 n := Nat.cast_nonneg _
  refine le_min ?_ ?_
  · exact one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg (1 + D.T n * K)])
  · rw [inv_pow, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem pbr_Sinv : PBR (fun n => D.Sinv n) := by
  have hKR := pbr_KR (κ := D.κ) (β := D.β) (γ := D.γ) D.L_pos D.pbr_BRA D.BRA_nonneg
  exact PBR.of_eq (fun n => rfl) (PBR.add (PBR.add D.pbr_R0 (PBR.const 1))
    (PBR.pow (PBR.add (PBR.const 1) (PBR.mul D.pbr_T hKR D.T_nonneg
      (fun n => KR_nonneg D.L_pos _ _ _ (D.BRA_nonneg n))))
      (fun n => by have := D.T_nonneg n; have := KR_nonneg D.L_pos D.κ D.β D.γ (D.BRA_nonneg n); positivity) 2))

/-- The prefactor and the exponent of the cutoff error. -/
noncomputable def Xc (n : ℕ) : ℝ :=
  CA D.L * anorm 1 D.χ * (2 * BR D.L D.κ D.β D.γ (D.Abar n)) *
    Real.sqrt (D.Abar n ^ 2 + G D.L D.β D.γ (BR D.L D.κ D.β D.γ (D.Abar n)) ^ 2 * D.T n)
noncomputable def Yc (n : ℕ) : ℝ := (2 * KF D.L D.β D.γ (BR D.L D.κ D.β D.γ (D.Abar n)) + 1) * D.T n / 2
noncomputable def mex (n : ℕ) : ℝ := (D.mc : ℝ) * ((n : ℝ) + 1) ^ D.me

theorem Xc_nonneg (n : ℕ) : 0 ≤ D.Xc n := by
  have := CA_nonneg D.L_pos; have := anorm_nonneg 1 D.χ; have := D.BRA_nonneg n
  unfold Xc; positivity

theorem Yc_nonneg (n : ℕ) : 0 ≤ D.Yc n := by
  have := KF_nonneg D.L D.β D.γ (BR D.L D.κ D.β D.γ (D.Abar n)); have := D.T_nonneg n
  unfold Yc; positivity

theorem mex_nonneg (n : ℕ) : 0 ≤ D.mex n := by unfold mex; positivity

/-- The lower bound for the cutoff. -/
noncomputable def fR (n : ℕ) : ℝ :=
  D.Sinv n * (2 * D.md * D.L * D.Xc n + D.Yc n + D.mex n) / 2 + D.R0 n + D.Rh

theorem Phibar_le {n R : ℕ} (hR : D.fR n ≤ R) : D.Phibar n R ≤ D.mg n / 2 := by
  have hL := D.L_pos
  have hmd : (1 : ℝ) ≤ D.md := by exact_mod_cast D.hmd
  have hX := D.Xc_nonneg n
  have hY := D.Yc_nonneg n
  have hm := D.mex_nonneg n
  have hSinv : 0 < D.Sinv n := by
    have := D.T_nonneg n; have := KR_nonneg D.L_pos D.κ D.β D.γ (D.BRA_nonneg n)
    unfold Sinv; positivity
  have hs := D.sbar_ge n
  have hs0 : 0 < D.sbar n := lt_of_lt_of_le (by positivity) hs
  -- the exponent condition
  have hE : 2 * D.md * D.L * D.Xc n + D.Yc n + D.mex n ≤ 2 * D.sbar n * ((R : ℝ) + 1) := by
    have h1 : D.Sinv n * (2 * D.md * D.L * D.Xc n + D.Yc n + D.mex n) / 2 ≤ (R : ℝ) + 1 := by
      unfold fR at hR
      have : (0 : ℝ) ≤ D.R0 n := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ D.Rh := Nat.cast_nonneg _
      linarith
    have h2 : 1 ≤ D.Sinv n * D.sbar n := by
      rw [one_div, inv_le_iff_one_le_mul₀' hSinv] at hs; linarith
    have h3 : 0 ≤ 2 * D.md * D.L * D.Xc n + D.Yc n + D.mex n := by positivity
    nlinarith
  -- `Phibar ≤ X e^{-2 s (R+1)} e^{Y}`
  have hP0 : 0 ≤ D.Abar n ^ 2 + G D.L D.β D.γ (BR D.L D.κ D.β D.γ (D.Abar n)) ^ 2 * D.T n := by
    have := D.T_nonneg n; positivity
  have hsq : Real.sqrt ((D.Abar n ^ 2 + G D.L D.β D.γ (BR D.L D.κ D.β D.γ (D.Abar n)) ^ 2 * D.T n) *
      Real.exp ((2 * KF D.L D.β D.γ (BR D.L D.κ D.β D.γ (D.Abar n)) + 1) * D.T n)) =
      Real.sqrt (D.Abar n ^ 2 + G D.L D.β D.γ (BR D.L D.κ D.β D.γ (D.Abar n)) ^ 2 * D.T n) *
        Real.exp (D.Yc n) := by
    rw [Real.sqrt_mul hP0, ← Real.exp_half]
    rfl
  have han : anorm (D.σ0 n) D.χ ≤ anorm 1 D.χ := by
    refine anorm_mono_fin (mkB_supported _ _ _) ?_
    unfold σ0; rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ D.R0 n := Nat.cast_nonneg _; linarith
  have hPhi : D.Phibar n R ≤ D.Xc n * Real.exp (-(2 * D.sbar n * ((R : ℝ) + 1))) *
      Real.exp (D.Yc n) := by
    unfold Phibar
    rw [hsq]
    have := CA_nonneg D.L_pos
    have := D.BRA_nonneg n
    have := anorm_nonneg (D.σ0 n) D.χ
    unfold Xc
    have h5 : CA D.L * anorm (D.σ0 n) D.χ ≤ CA D.L * anorm 1 D.χ := mul_le_mul_of_nonneg_left han (by assumption)
    calc CA D.L * anorm (D.σ0 n) D.χ * (2 * BR D.L D.κ D.β D.γ (D.Abar n)) *
          Real.exp (-(2 * D.sbar n * (↑R + 1))) *
          (Real.sqrt (D.Abar n ^ 2 + G D.L D.β D.γ (BR D.L D.κ D.β D.γ (D.Abar n)) ^ 2 * D.T n) *
            Real.exp (D.Yc n))
        ≤ CA D.L * anorm 1 D.χ * (2 * BR D.L D.κ D.β D.γ (D.Abar n)) *
          Real.exp (-(2 * D.sbar n * (↑R + 1))) *
          (Real.sqrt (D.Abar n ^ 2 + G D.L D.β D.γ (BR D.L D.κ D.β D.γ (D.Abar n)) ^ 2 * D.T n) *
            Real.exp (D.Yc n)) := by gcongr
      _ = _ := by ring
  refine hPhi.trans ?_
  -- `X e^{-t} ≤ 1/(2 md L)` with `t = 2 md L X`
  set t := 2 * D.md * D.L * D.Xc n with ht
  have hc : 0 < 2 * (D.md : ℝ) * D.L := by positivity
  have hXt : D.Xc n * Real.exp (-t) ≤ 1 / (2 * D.md * D.L) := by
    have h1 : D.Xc n = t / (2 * D.md * D.L) := by rw [ht]; field_simp
    rw [h1, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hc]
    calc t * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right (le_exp_self' t) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp : Real.exp (-(2 * D.sbar n * ((R : ℝ) + 1))) * Real.exp (D.Yc n) ≤
      Real.exp (-t) * Real.exp (-D.mex n) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  calc D.Xc n * Real.exp (-(2 * D.sbar n * ((R : ℝ) + 1))) * Real.exp (D.Yc n)
      = D.Xc n * (Real.exp (-(2 * D.sbar n * ((R : ℝ) + 1))) * Real.exp (D.Yc n)) := by ring
    _ ≤ D.Xc n * (Real.exp (-t) * Real.exp (-D.mex n)) := mul_le_mul_of_nonneg_left hexp hX
    _ = D.Xc n * Real.exp (-t) * Real.exp (-D.mex n) := by ring
    _ ≤ 1 / (2 * D.md * D.L) * Real.exp (-D.mex n) := mul_le_mul_of_nonneg_right hXt (Real.exp_pos _).le
    _ = D.mg n / 2 := by unfold mg mex; field_simp

/-! #### Steps, order and precision -/

noncomputable def fN (n R : ℕ) : ℝ :=
  2 * PVNP.TaylorMajorant.rate (D.K0 n + 1) (D.Om R) (|D.β| * CA D.L ^ 2) (|D.γ| * CA D.L ^ 4) + 2
noncomputable def Zc (n : ℕ) : ℝ := 4 * (Cdet D.L D.χ * (2 * D.K0 n + 1) + 1) * D.md * D.L + 1
/-- The number of integration steps. -/
def Nst (n N' : ℕ) : ℕ := D.tn * (n + 1) ^ D.te * N'
noncomputable def fq (n R N' : ℕ) : ℝ :=
  2 * (4 * (D.K0 n + 1) * (D.Nst n N' : ℝ) * D.Zc n + D.Lp n R * D.T n + D.mex n)
noncomputable def fa (n R N' : ℕ) : ℝ :=
  2 * (2 * (D.Nst n N' : ℝ) * D.Wsum R * D.Zc n + D.Lp n R * D.T n + D.mex n) + D.w

theorem Zc_pos (n : ℕ) : 0 < D.Zc n := by
  have := Cdet_nonneg D.L_pos D.χ; have := D.K0_nonneg n; have := D.L_pos
  unfold Zc; positivity

theorem eps1_ge (n : ℕ) : Real.exp (-D.mex n) / D.Zc n ≤ D.eps1 n := by
  have hZ := D.Zc_pos n
  have hC := Cdet_nonneg D.L_pos D.χ
  have hK := D.K0_nonneg n
  have hL := D.L_pos
  have hmd : (1 : ℝ) ≤ D.md := by exact_mod_cast D.hmd
  have hm := D.mex_nonneg n
  have he : Real.exp (-D.mex n) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  unfold eps1
  refine le_min ?_ ?_
  · rw [div_le_one hZ]
    have : 1 ≤ D.Zc n := by unfold Zc; have := mul_nonneg (mul_nonneg (by positivity :
        (0:ℝ) ≤ 4 * (Cdet D.L D.χ * (2 * D.K0 n + 1) + 1)) (by positivity : (0:ℝ) ≤ D.md)) hL.le; linarith
    linarith
  · unfold mg mex Zc
    rw [div_div]
    have hc : 0 < 4 * (Cdet D.L D.χ * (2 * D.K0 n + 1) + 1) * (D.md * D.L) := by positivity
    have h4 : 4 * (Cdet D.L D.χ * (2 * D.K0 n + 1) + 1) * D.md * D.L + 1 ≥
        D.md * D.L * (4 * (Cdet D.L D.χ * (2 * D.K0 n + 1) + 1)) := by nlinarith
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) h4

theorem c1_of {n R N' : ℕ} (hN : D.fN n R ≤ N') :
    D.T n / (D.Nst n N' : ℝ) * (2 * PVNP.TaylorMajorant.rate (D.K0 n + 1) (D.Om R)
      (|D.β| * CA D.L ^ 2) (|D.γ| * CA D.L ^ 4) + 2) ≤ 1 := by
  have htn : (0 : ℝ) < D.tn := by exact_mod_cast D.htn
  have htd : (1 : ℝ) ≤ D.td := by exact_mod_cast D.htd
  have hf : 0 < D.fN n R := by
    have hΩ : 0 ≤ D.Om R := by unfold Om; positivity
    have := rate_nonneg (K := D.K0 n + 1) hΩ
      (by have := CA_nonneg D.L_pos; positivity : (0:ℝ) ≤ |D.β| * CA D.L ^ 2)
      (by have := CA_nonneg D.L_pos; positivity : (0:ℝ) ≤ |D.γ| * CA D.L ^ 4)
    unfold fN
    linarith
  have hN0 : (0 : ℝ) < N' := lt_of_lt_of_le hf hN
  have e : D.T n / (D.Nst n N' : ℝ) = 1 / (D.td * N') := by
    unfold T Nst; push_cast; field_simp
  rw [e, one_div_mul_eq_div, div_le_one (by positivity)]
  have : D.fN n R ≤ D.td * N' := hN.trans (by nlinarith)
  unfold fN at this
  linarith

theorem Lp_nonneg (n R : ℕ) : 0 ≤ D.Lp n R := add_nonneg (sq_nonneg _) (LF_nonneg _ _ _ _)

theorem c2_of {n R N' q : ℕ} (hq : D.fq n R N' ≤ q) :
    4 * (D.K0 n + 1) * (D.Nst n N' : ℝ) * Real.exp (D.Lp n R * D.T n) ≤ 2 ^ (q + 1) * D.eps1 n := by
  have hZ := D.Zc_pos n
  have hK := D.K0_nonneg n
  have hm := D.mex_nonneg n
  set P := 4 * (D.K0 n + 1) * (D.Nst n N' : ℝ) * D.Zc n with hP
  set E := D.Lp n R * D.T n with hE
  have hE0 : 0 ≤ E := mul_nonneg (D.Lp_nonneg n R) (D.T_nonneg n)
  have hPE : P + E ≤ ((q : ℝ) + 1) / 2 + -D.mex n := by unfold fq at hq; linarith
  have h2 := exp_half_le_two_pow (q + 1)
  push_cast at h2
  calc 4 * (D.K0 n + 1) * (D.Nst n N' : ℝ) * Real.exp E = P * Real.exp E / D.Zc n := by
        rw [hP]; field_simp
    _ ≤ Real.exp P * Real.exp E / D.Zc n := by
        gcongr; exact le_exp_self' P
    _ = Real.exp (P + E) / D.Zc n := by rw [Real.exp_add]
    _ ≤ Real.exp (((q : ℝ) + 1) / 2 + -D.mex n) / D.Zc n := by gcongr
    _ = Real.exp (((q : ℝ) + 1) / 2) * (Real.exp (-D.mex n) / D.Zc n) := by
        rw [Real.exp_add]; ring
    _ ≤ 2 ^ (q + 1) * D.eps1 n :=
        mul_le_mul h2 (D.eps1_ge n) (by positivity) (by positivity)

theorem c3_of {n R N' a : ℕ} (ha : D.fa n R N' ≤ a) :
    2 * (D.Nst n N' : ℝ) * Real.exp (D.Lp n R * D.T n) * D.rho R (D.θd * 2 ^ a) ≤ D.eps1 n := by
  have hZ := D.Zc_pos n
  have hm := D.mex_nonneg n
  have hθ : (1 : ℝ) ≤ D.θd := by exact_mod_cast D.hθd
  set A : ℝ := D.θd * 2 ^ a with hA
  have hA0 : 0 < A := by positivity
  have hW0 : 0 ≤ D.Wsum R := by unfold Wsum; positivity
  set P := 2 * (D.Nst n N' : ℝ) * D.Wsum R * D.Zc n with hP
  set E := D.Lp n R * D.T n with hE
  have hPE : P + E ≤ (a : ℝ) / 2 + -D.mex n := by
    unfold fa at ha; have : (0 : ℝ) ≤ D.w := Nat.cast_nonneg _; linarith
  have h2 : Real.exp ((a : ℝ) / 2) ≤ A := by
    refine (exp_half_le_two_pow a).trans ?_
    rw [hA]; nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) a]
  have hrho : D.rho R A ≤ D.Wsum R / A := div_le_div_of_nonneg_right (D.sum_wt_le R) hA0.le
  calc 2 * (D.Nst n N' : ℝ) * Real.exp E * D.rho R A
      ≤ 2 * (D.Nst n N' : ℝ) * Real.exp E * (D.Wsum R / A) := by gcongr
    _ = P * Real.exp E / (D.Zc n * A) := by rw [hP]; field_simp
    _ ≤ Real.exp P * Real.exp E / (D.Zc n * A) := by gcongr; exact le_exp_self' P
    _ = Real.exp (P + E) / (D.Zc n * A) := by rw [Real.exp_add]
    _ ≤ Real.exp ((a : ℝ) / 2 + -D.mex n) / (D.Zc n * A) := by gcongr
    _ = Real.exp ((a : ℝ) / 2) / A * (Real.exp (-D.mex n) / D.Zc n) := by
        rw [Real.exp_add]; field_simp
    _ ≤ 1 * (Real.exp (-D.mex n) / D.Zc n) := by
        gcongr; rw [div_le_one hA0]; exact h2
    _ ≤ D.eps1 n := by rw [one_mul]; exact D.eps1_ge n

/-- **The budget holds** at the length `n` once `R`, `N'`, `q` and `a` exceed their lower bounds. -/
theorem budget_of {n R N' q a : ℕ} (hR : D.fR n ≤ R) (hN : D.fN n R ≤ N') (hN1 : 1 ≤ N')
    (hq : D.fq n R N' ≤ q) (ha : D.fa n R N' ≤ a) :
    Budget D n R q (D.Nst n N') (D.θd * 2 ^ a) := by
  have hR0 : D.R0 n ≤ R := by
    have h1 : (D.R0 n : ℝ) ≤ R := by
      have : 0 ≤ D.Sinv n * (2 * D.md * D.L * D.Xc n + D.Yc n + D.mex n) / 2 := by
        have := D.Xc_nonneg n; have := D.Yc_nonneg n; have := D.mex_nonneg n
        have := D.T_nonneg n; have := KR_nonneg D.L_pos D.κ D.β D.γ (D.BRA_nonneg n)
        have := D.L_pos
        unfold Sinv; positivity
      unfold fR at hR
      have : (0 : ℝ) ≤ D.Rh := Nat.cast_nonneg _
      linarith
    exact_mod_cast h1
  refine ⟨hR0, ?_, by have := D.hθd; positivity, D.c1_of hN, D.c2_of hq, D.c3_of ha,
    D.Phibar_le (hR.trans (by linarith))⟩
  unfold Nst
  have := D.htn
  have : 0 < (n + 1) ^ D.te := by positivity
  exact Nat.one_le_iff_ne_zero.2 (by positivity)

/-! #### The monomial parameters -/

theorem pbr_mex : PBR (fun n => D.mex n) :=
  PBR.cmul (Nat.cast_nonneg _) (PBR.pow PBR.nu (fun n => by positivity) _) (fun n => by positivity)

theorem Sinv_nonneg (n : ℕ) : 0 ≤ D.Sinv n := by
  have := D.T_nonneg n
  have := KR_nonneg D.L_pos D.κ D.β D.γ (D.BRA_nonneg n)
  unfold Sinv; positivity

theorem pbr_Xc : PBR (fun n => D.Xc n) := by
  have hL := D.L_pos
  have hCA := CA_nonneg hL
  have han := anorm_nonneg 1 D.χ
  have hBR := D.pbr_BRA
  have hG := pbr_G (β := D.β) (γ := D.γ) hL hBR D.BRA_nonneg
  have hG0 : ∀ n, 0 ≤ G D.L D.β D.γ (BR D.L D.κ D.β D.γ (D.Abar n)) := fun n =>
    G_nonneg _ _ _ (D.BRA_nonneg n)
  have hP0 : ∀ n, 0 ≤ D.Abar n ^ 2 + G D.L D.β D.γ (BR D.L D.κ D.β D.γ (D.Abar n)) ^ 2 * D.T n :=
    fun n => by have := D.T_nonneg n; positivity
  have hP : PBR (fun n => D.Abar n ^ 2 + G D.L D.β D.γ (BR D.L D.κ D.β D.γ (D.Abar n)) ^ 2 * D.T n) :=
    PBR.add (PBR.pow D.pbr_Abar D.Abar_nonneg 2) (PBR.mul (PBR.pow hG hG0 2) D.pbr_T
      (fun n => by positivity) D.T_nonneg)
  have h2 : PBR (fun n => 2 * BR D.L D.κ D.β D.γ (D.Abar n)) :=
    PBR.cmul (by norm_num) hBR D.BRA_nonneg
  have h20 : ∀ n, 0 ≤ 2 * BR D.L D.κ D.β D.γ (D.Abar n) := fun n => by
    have := D.BRA_nonneg n; positivity
  have h3 : PBR (fun n => CA D.L * anorm 1 D.χ * (2 * BR D.L D.κ D.β D.γ (D.Abar n))) :=
    PBR.cmul (by positivity) h2 h20
  have h30 : ∀ n, 0 ≤ CA D.L * anorm 1 D.χ * (2 * BR D.L D.κ D.β D.γ (D.Abar n)) := fun n => by
    have := h20 n; positivity
  exact PBR.mul h3 (PBR.sqrt hP hP0) h30 (fun n => Real.sqrt_nonneg _)

theorem pbr_Yc : PBR (fun n => D.Yc n) := by
  have hL := D.L_pos
  have hKF := pbr_KF (β := D.β) (γ := D.γ) hL D.pbr_BRA D.BRA_nonneg
  have hK0 : ∀ n, 0 ≤ KF D.L D.β D.γ (BR D.L D.κ D.β D.γ (D.Abar n)) := fun n => KF_nonneg _ _ _ _
  have h1 : PBR (fun n => 2 * KF D.L D.β D.γ (BR D.L D.κ D.β D.γ (D.Abar n)) + 1) :=
    PBR.add (PBR.cmul (by norm_num) hKF hK0) (PBR.const 1)
  have h10 : ∀ n, 0 ≤ 2 * KF D.L D.β D.γ (BR D.L D.κ D.β D.γ (D.Abar n)) + 1 := fun n => by
    have := hK0 n; positivity
  refine PBR.mono (fun n => ?_) (PBR.mul h1 D.pbr_T h10 D.T_nonneg)
  have := h10 n; have := D.T_nonneg n
  unfold Yc
  exact div_le_self (by positivity) (by norm_num)

theorem pbr_fR : PBR (fun n => D.fR n) := by
  have hL := D.L_pos
  have hS0 := D.Sinv_nonneg
  have hX0 := D.Xc_nonneg
  have hY0 := D.Yc_nonneg
  have hm0 := D.mex_nonneg
  have hE0 : ∀ n, 0 ≤ 2 * D.md * D.L * D.Xc n + D.Yc n + D.mex n := fun n => by
    have := hX0 n; have := hY0 n; have := hm0 n; positivity
  have hE : PBR (fun n => 2 * D.md * D.L * D.Xc n + D.Yc n + D.mex n) :=
    PBR.add (PBR.add (PBR.cmul (by positivity) D.pbr_Xc hX0) D.pbr_Yc) D.pbr_mex
  refine PBR.mono (fun n => ?_) (PBR.add (PBR.add (PBR.mul D.pbr_Sinv hE hS0 hE0) D.pbr_R0)
    (PBR.const (D.Rh : ℝ)))
  have := hS0 n; have := hE0 n
  unfold fR
  have : D.Sinv n * (2 * D.md * D.L * D.Xc n + D.Yc n + D.mex n) / 2 ≤
      D.Sinv n * (2 * D.md * D.L * D.Xc n + D.Yc n + D.mex n) := div_le_self (by positivity) (by norm_num)
  linarith

theorem pbr_Om {R : ℕ → ℕ} (hR : PBR (fun n => (R n : ℝ))) : PBR (fun n => D.Om (R n)) := by
  have hR0 : ∀ n, (0 : ℝ) ≤ R n := fun n => Nat.cast_nonneg _
  have h1 : PBR (fun n => (2 * Real.pi / D.L) ^ 2 * (2 * (R n : ℝ) ^ 2)) :=
    PBR.cmul (sq_nonneg _) (PBR.cmul (by norm_num) (PBR.pow hR hR0 2) (fun n => by positivity))
      (fun n => by positivity)
  have h2 : PBR (fun n => |D.κ| + (2 * Real.pi / D.L) ^ 2 * (2 * (R n : ℝ) ^ 2)) :=
    PBR.add (PBR.const _) h1
  exact PBR.pow h2 (fun n => by positivity) 2

theorem Om_nonneg (R : ℕ) : 0 ≤ D.Om R := by unfold Om; positivity

theorem pbr_K1 : PBR (fun n => D.K0 n + 1) := PBR.add D.pbr_K0 (PBR.const 1)

theorem pbr_fN {R : ℕ → ℕ} (hR : PBR (fun n => (R n : ℝ))) : PBR (fun n => D.fN n (R n)) := by
  have hCA := CA_nonneg D.L_pos
  have hr := pbr_rate (b := |D.β| * CA D.L ^ 2) (g := |D.γ| * CA D.L ^ 4) (by positivity)
    (by positivity) D.pbr_K1 (fun n => by have := D.K0_nonneg n; positivity) (D.pbr_Om hR)
    (fun n => D.Om_nonneg _)
  have hr0 : ∀ n, 0 ≤ PVNP.TaylorMajorant.rate (D.K0 n + 1) (D.Om (R n)) (|D.β| * CA D.L ^ 2)
      (|D.γ| * CA D.L ^ 4) := fun n => rate_nonneg (D.Om_nonneg _) (by positivity) (by positivity)
  exact PBR.add (PBR.cmul (by norm_num) hr hr0) (PBR.const 2)

theorem pbr_Lp {R : ℕ → ℕ} (hR : PBR (fun n => (R n : ℝ))) : PBR (fun n => D.Lp n (R n)) := by
  have h1 : PBR (fun n => 2 * (D.K0 n + 1)) :=
    PBR.cmul (by norm_num) D.pbr_K1 (fun n => by have := D.K0_nonneg n; positivity)
  have h2 := pbr_LF (β := D.β) (γ := D.γ) D.L_pos h1 (fun n => by have := D.K0_nonneg n; positivity)
  exact PBR.add (D.pbr_Om hR) h2

theorem pbr_Zc : PBR (fun n => D.Zc n) := by
  have hC := Cdet_nonneg D.L_pos D.χ
  have hL := D.L_pos
  have h1 : PBR (fun n => Cdet D.L D.χ * (2 * D.K0 n + 1) + 1) :=
    PBR.add (PBR.cmul hC (PBR.add (PBR.cmul (by norm_num) D.pbr_K0 D.K0_nonneg) (PBR.const 1))
      (fun n => by have := D.K0_nonneg n; positivity)) (PBR.const 1)
  have h10 : ∀ n, 0 ≤ Cdet D.L D.χ * (2 * D.K0 n + 1) + 1 := fun n => by
    have := D.K0_nonneg n; positivity
  refine PBR.mono (fun n => le_of_eq ?_) (PBR.add (PBR.cmul (r := 4 * D.md * D.L) (by positivity)
    h1 h10) (PBR.const 1))
  unfold Zc; ring

theorem pbr_Nst {N' : ℕ → ℕ} (hN : PBR (fun n => (N' n : ℝ))) :
    PBR (fun n => (D.Nst n (N' n) : ℝ)) := by
  have h1 : PBR (fun n => (D.tn : ℝ) * ((n : ℝ) + 1) ^ D.te) :=
    PBR.cmul (Nat.cast_nonneg _) (PBR.pow PBR.nu (fun n => by positivity) _) (fun n => by positivity)
  refine PBR.mono (fun n => le_of_eq ?_) (PBR.mul h1 hN (fun n => by positivity)
    (fun n => Nat.cast_nonneg _))
  unfold Nst; push_cast; ring

theorem pbr_fq {R N' : ℕ → ℕ} (hR : PBR (fun n => (R n : ℝ))) (hN : PBR (fun n => (N' n : ℝ))) :
    PBR (fun n => D.fq n (R n) (N' n)) := by
  have hK0 := D.K0_nonneg
  have hZ0 : ∀ n, 0 ≤ D.Zc n := fun n => (D.Zc_pos n).le
  have h1 : PBR (fun n => 4 * (D.K0 n + 1)) :=
    PBR.cmul (by norm_num) D.pbr_K1 (fun n => by have := hK0 n; positivity)
  have h2 : PBR (fun n => 4 * (D.K0 n + 1) * (D.Nst n (N' n) : ℝ)) :=
    PBR.mul h1 (D.pbr_Nst hN) (fun n => by have := hK0 n; positivity) (fun n => Nat.cast_nonneg _)
  have h3 : PBR (fun n => 4 * (D.K0 n + 1) * (D.Nst n (N' n) : ℝ) * D.Zc n) :=
    PBR.mul h2 D.pbr_Zc (fun n => by have := hK0 n; positivity) hZ0
  have h4 : PBR (fun n => D.Lp n (R n) * D.T n) :=
    PBR.mul (D.pbr_Lp hR) D.pbr_T (fun n => D.Lp_nonneg _ _) D.T_nonneg
  have h5 := PBR.add (PBR.add h3 h4) D.pbr_mex
  have h50 : ∀ n, 0 ≤ 4 * (D.K0 n + 1) * (D.Nst n (N' n) : ℝ) * D.Zc n + D.Lp n (R n) * D.T n +
      D.mex n := fun n => by
    have := hK0 n; have := hZ0 n; have := D.Lp_nonneg n (R n); have := D.T_nonneg n
    have := D.mex_nonneg n; positivity
  exact PBR.cmul (by norm_num) h5 h50

theorem pbr_fa {R N' : ℕ → ℕ} (hR : PBR (fun n => (R n : ℝ))) (hN : PBR (fun n => (N' n : ℝ))) :
    PBR (fun n => D.fa n (R n) (N' n)) := by
  have hZ0 : ∀ n, 0 ≤ D.Zc n := fun n => (D.Zc_pos n).le
  have hW0 : ∀ n, 0 ≤ D.Wsum (R n) := fun n => by unfold Wsum; positivity
  have h1 : PBR (fun n => 2 * (D.Nst n (N' n) : ℝ)) :=
    PBR.cmul (by norm_num) (D.pbr_Nst hN) (fun n => Nat.cast_nonneg _)
  have h2 : PBR (fun n => 2 * (D.Nst n (N' n) : ℝ) * D.Wsum (R n)) :=
    PBR.mul h1 (D.pbr_Wsum hR) (fun n => by positivity) hW0
  have h3 : PBR (fun n => 2 * (D.Nst n (N' n) : ℝ) * D.Wsum (R n) * D.Zc n) :=
    PBR.mul h2 D.pbr_Zc (fun n => by have := hW0 n; positivity) hZ0
  have h4 : PBR (fun n => D.Lp n (R n) * D.T n) :=
    PBR.mul (D.pbr_Lp hR) D.pbr_T (fun n => D.Lp_nonneg _ _) D.T_nonneg
  have h5 := PBR.add (PBR.add h3 h4) D.pbr_mex
  have h50 : ∀ n, 0 ≤ 2 * (D.Nst n (N' n) : ℝ) * D.Wsum (R n) * D.Zc n + D.Lp n (R n) * D.T n +
      D.mex n := fun n => by
    have := hW0 n; have := hZ0 n; have := D.Lp_nonneg n (R n); have := D.T_nonneg n
    have := D.mex_nonneg n; positivity
  exact PBR.add (PBR.cmul (by norm_num) h5 h50) (PBR.const _)

theorem fR_ge (n : ℕ) : ((D.R0 n : ℝ)) + D.Rh ≤ D.fR n := by
  have := D.Sinv_nonneg n; have := D.Xc_nonneg n; have := D.Yc_nonneg n; have := D.mex_nonneg n
  have := D.L_pos
  have : 0 ≤ D.Sinv n * (2 * D.md * D.L * D.Xc n + D.Yc n + D.mex n) / 2 := by positivity
  unfold fR; linarith

theorem fa_ge (n R N' : ℕ) : (D.w : ℝ) ≤ D.fa n R N' := by
  have := D.Zc_pos n; have := D.Lp_nonneg n R; have := D.T_nonneg n; have := D.mex_nonneg n
  have : 0 ≤ D.Wsum R := by unfold Wsum; positivity
  have : 0 ≤ 2 * (2 * (D.Nst n N' : ℝ) * D.Wsum R * D.Zc n + D.Lp n R * D.T n + D.mex n) := by
    positivity
  unfold fa; linarith

/-- **Polynomial parameter selection.** There are monomials `R(n) = cR (n+1)^dR`,
`N'(n) = cN (n+1)^dN`, `q(n) = cq (n+1)^dq` and `a(n) = ca (n+1)^da` for which the four budget
conditions hold at every input length, the cutoff box contains the data box and the detector box,
and the precision exponent covers the input word width. -/
theorem budget_exists : ∃ cR dR cN dN cq dq ca da : ℕ, 1 ≤ cN ∧ ∀ n : ℕ,
    Budget D n (cR * (n + 1) ^ dR) (cq * (n + 1) ^ dq) (D.Nst n (cN * (n + 1) ^ dN))
      (D.θd * 2 ^ (ca * (n + 1) ^ da)) ∧ D.Rh ≤ cR * (n + 1) ^ dR ∧ D.w ≤ ca * (n + 1) ^ da := by
  obtain ⟨cR, dR, -, hR⟩ := PBR.nat_bound D.pbr_fR
  have hRp : PBR (fun n => ((cR * (n + 1) ^ dR : ℕ) : ℝ)) := pbr_mono
  obtain ⟨cN, dN, hcN, hN⟩ := PBR.nat_bound (D.pbr_fN hRp)
  have hNp : PBR (fun n => ((cN * (n + 1) ^ dN : ℕ) : ℝ)) := pbr_mono
  obtain ⟨cq, dq, -, hq⟩ := PBR.nat_bound (D.pbr_fq hRp hNp)
  obtain ⟨ca, da, -, ha⟩ := PBR.nat_bound (D.pbr_fa hRp hNp)
  refine ⟨cR, dR, cN, dN, cq, dq, ca, da, hcN, fun n => ⟨D.budget_of (hR n) (hN n) ?_ (hq n) (ha n),
    ?_, ?_⟩⟩
  · have : 0 < (n + 1) ^ dN := by positivity
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  · have h1 : (D.Rh : ℝ) ≤ ((cR * (n + 1) ^ dR : ℕ) : ℝ) := by
      have := D.fR_ge n; have : (0 : ℝ) ≤ D.R0 n := Nat.cast_nonneg _
      linarith [hR n]
    exact_mod_cast h1
  · have h1 : (D.w : ℝ) ≤ ((ca * (n + 1) ^ da : ℕ) : ℝ) := (D.fa_ge _ _ _).trans (ha n)
    exact_mod_cast h1

end RDev

end PVNP.Eval
