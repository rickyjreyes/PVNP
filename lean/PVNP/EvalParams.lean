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

end RDev

end PVNP.Eval
