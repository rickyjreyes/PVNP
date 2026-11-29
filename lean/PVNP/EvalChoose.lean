import PVNP.EvalMain
import PVNP.EvalSize

/-!
# Choosing the evaluator's polynomial constants

For every device we choose the word width `W_b = c_W (n+1)^{d_W}` and the tape length through the
bootstrap constants `c_T, d_T` so that the size conditions of the end-to-end theorem hold for
every input length, and we bound the evaluator's cost by a polynomial.
-/

namespace PVNP.Discrete.SweepReg.Ev

open PVNP.Discrete PVNP.Discrete.Sweep PVNP.Discrete.SweepArith PVNP.Discrete.SweepReg RProg
open PVNP.Eval
open PVNP.Torus (Z2 CA CA_nonneg)

theorem NPB.comp' {f g : ℕ → ℕ} (hf : NPB f) (hg : NPB g) : NPB (fun n => f (g n)) := by
  obtain ⟨a, d, ha⟩ := hf; obtain ⟨b, e, hb⟩ := hg
  refine ⟨a * (b + 1) ^ d, e * d, fun n => ?_⟩
  calc f (g n) ≤ a * (g n + 1) ^ d := ha _
    _ ≤ a * ((b + 1) * (n + 1) ^ e) ^ d := by
        apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
        have := hb n; have := one_le_nu_pow n e; nlinarith
    _ = a * (b + 1) ^ d * (n + 1) ^ (e * d) := by rw [mul_pow, ← pow_mul]; ring

/-- Closing `NPB` goals built from sums, products and the given base cases. -/
macro "npb" : tactic => `(tactic| repeat (first
  | with_reducible exact NPB.id | with_reducible assumption
  | with_reducible refine NPB.add ?_ ?_ | with_reducible refine NPB.mul ?_ ?_
  | with_reducible refine NPB.pow ?_ _ | with_reducible exact NPB.const _))

/-! ### The cost functions are polynomial in the tape length -/

theorem npb_mulCost : NPB mulCost := by unfold mulCost; npb
theorem npb_cI : NPB SInstr.cI := by unfold SInstr.cI; npb
theorem npb_mB : NPB mB := by unfold mB; have := npb_mulCost; npb
theorem npb_HBc : NPB HBc := by unfold HBc; have := npb_mulCost; npb
theorem npb_RBc : NPB RBc := by unfold RBc; have := npb_mulCost; npb
theorem npb_DTc : NPB DTc := by unfold DTc; have := npb_mulCost; npb

/-! ### The parameters -/

section Params

variable (D : RDev) (P : EvC)

theorem npb_R : NPB P.R := NPB.mono' _ _
theorem npb_q : NPB P.q := NPB.mono' _ _
theorem npb_Np : NPB P.Np := NPB.mono' _ _
theorem npb_a : NPB P.a := NPB.mono' _ _
theorem npb_Wb : NPB P.Wb := NPB.mono' _ _
theorem npb_W : NPB P.W := by
  have := npb_R P; show NPB (fun n => 10 * P.R n + 1); npb
theorem npb_Mv : NPB P.Mv := by
  have := npb_q P; have := npb_W P; show NPB (fun n => (5 * P.q n + 1) * (P.W n * P.W n)); npb
theorem npb_R0 : NPB D.R0 := NPB.mono' _ _
theorem npb_Nst : NPB (fun n => D.Nst n (P.Np n)) := by
  have := npb_Np P
  have h : NPB (fun n => D.tn * (n + 1) ^ D.te) := NPB.mono' _ _
  show NPB (fun n => D.tn * (n + 1) ^ D.te * P.Np n); npb
theorem npb_Mld : NPB (Mld D) := by
  have := npb_R0 D
  show NPB (fun n => n + 2 * ((2 * D.R0 n + 1) * (2 * D.R0 n + 1)) + 1); npb
theorem npb_Nb (cT dT : ℕ) : NPB (Nb cT dT) := by
  have h : NPB (fun n => cT * (n + 1) ^ dT) := NPB.mono' _ _
  show NPB (fun n => n + cT + dT * n + cT * (n + 1) ^ dT); npb

end Params

/-! ### The cost of the evaluator is polynomial -/

set_option maxRecDepth 100000 in
theorem npb_cost (D : RDev) (P : EvC) (cT dT : ℕ) :
    NPB (fun n => evalCost D P cT dT n + 2 * Nb cT dT n + 4) := by
  have hN := npb_Nb cT dT
  have hcI : NPB (fun n => SInstr.cI (Nb cT dT n)) := NPB.comp' npb_cI hN
  have hmul : NPB (fun n => mulCost (Nb cT dT n)) := NPB.comp' npb_mulCost hN
  have hmB : NPB (fun n => mB (Nb cT dT n)) := NPB.comp' npb_mB hN
  have hHB : NPB (fun n => HBc (Nb cT dT n)) := NPB.comp' npb_HBc hN
  have hRB : NPB (fun n => RBc (Nb cT dT n)) := NPB.comp' npb_RBc hN
  have hDT : NPB (fun n => DTc (Nb cT dT n)) := NPB.comp' npb_DTc hN
  have hcI0 : NPB (fun n => SInstr.cI (n + cT + dT * n)) := by
    refine NPB.comp' npb_cI ?_; npb
  have hR := npb_R P; have hq := npb_q P; have hW := npb_W P; have hMv := npb_Mv P
  have hR0 := npb_R0 D; have hNst := npb_Nst D P
  have hpw : NPB (fun n => cT * (n + 1) ^ dT) := NPB.mono' _ _
  unfold evalCost bootCost setupCost ISB BL
  npb

/-! ### Exponential-polynomial bounds of the integer constants -/

section Sizes

variable (D : RDev) (P : EvC)

theorem neb_A : NEB (fun n => D.θd * 2 ^ P.a n) := NEB.mul (NEB.const _) (NEB.two_pow (npb_a P))

theorem neb_HDv : NEB (HDv D P) := by
  show NEB (fun n => (P.q n).factorial * (D.bd * D.gd) * (D.θd * 2 ^ P.a n) ^ 4 *
    (dwN D * D.td) * P.Np n)
  exact NEB.mul (NEB.mul (NEB.mul (NEB.mul (NEB.fact (npb_q P)) (NEB.const _))
    (NEB.pow (neb_A D P) (NPB.const 4))) (NEB.const _)) (NEB.of_npb (npb_Np P))

theorem neb_HDq : NEB (fun n => HDv D P n ^ P.q n) := NEB.pow (neb_HDv D P) (npb_q P)

theorem neb_BMU : NEB (BMUv D P) := by
  show NEB (fun n => (P.q n).factorial * (D.bd * D.gd) * (D.θd * 2 ^ P.a n) ^ 4)
  exact NEB.mul (NEB.mul (NEB.fact (npb_q P)) (NEB.const _)) (NEB.pow (neb_A D P) (NPB.const 4))

theorem neb_BNU : NEB (BNUv D P) := by
  show NEB (fun n => (P.q n).factorial * (dwN D * D.gd * D.bn.natAbs) * (D.θd * 2 ^ P.a n) ^ 2)
  exact NEB.mul (NEB.mul (NEB.fact (npb_q P)) (NEB.const _)) (NEB.pow (neb_A D P) (NPB.const 2))

theorem neb_BXI : NEB (BXIv D P) := by
  show NEB (fun n => (P.q n).factorial * (dwN D * D.bd * D.gn))
  exact NEB.mul (NEB.fact (npb_q P)) (NEB.const _)

theorem neb_OFF : NEB (OFFv D P) :=
  NEB.le (fun _ => Nat.add_le_add_left (Nat.div_le_self _ _) _)
    (NEB.add (NEB.mul (NEB.two_pow (npb_Wb P)) (neb_HDq D P)) (neb_HDq D P))

theorem neb_thr : NEB (fun n => D.θn.natAbs * (D.θd * D.Ah * 2 ^ (2 * P.a n))) := by
  refine NEB.mul (NEB.const _) (NEB.mul (NEB.const _) (NEB.two_pow ?_))
  have := npb_a P; npb

/-- All the quantities that must fit in the tape's words. -/
def Xtot (n : ℕ) : ℕ :=
  P.Mv n + (P.q n + 1) + 2 * ((2 * D.R0 n + 1) * (2 * D.R0 n + 1)) + 2 * HDv D P n ^ P.q n +
    2 * ((2 * P.R n + 1) * (2 * P.R n + 1)) + 2 * BMUv D P n + 2 * BNUv D P n + 2 * BXIv D P n +
    2 * (2 ^ P.Wb n + OFFv D P n) + D.Nst n (P.Np n) +
    (2 ^ P.Wb n + D.θn.natAbs * (D.θd * D.Ah * 2 ^ (2 * P.a n)))

theorem neb_Xtot : NEB (Xtot D P) := by
  have h1 := NEB.of_npb (npb_Mv P)
  have h2 : NEB (fun n => P.q n + 1) := NEB.of_npb (by have := npb_q P; npb)
  have h3 : NEB (fun n => 2 * ((2 * D.R0 n + 1) * (2 * D.R0 n + 1))) :=
    NEB.of_npb (by have := npb_R0 D; npb)
  have h5 : NEB (fun n => 2 * ((2 * P.R n + 1) * (2 * P.R n + 1))) :=
    NEB.of_npb (by have := npb_R P; npb)
  have h10 := NEB.of_npb (npb_Nst D P)
  have hW := NEB.two_pow (npb_Wb P)
  unfold Xtot
  refine NEB.add (NEB.add (NEB.add (NEB.add (NEB.add (NEB.add (NEB.add (NEB.add (NEB.add
    (NEB.add h1 h2) h3) (NEB.mul (NEB.const 2) (neb_HDq D P))) h5)
    (NEB.mul (NEB.const 2) (neb_BMU D P))) (NEB.mul (NEB.const 2) (neb_BNU D P)))
    (NEB.mul (NEB.const 2) (neb_BXI D P))) (NEB.mul (NEB.const 2) (NEB.add hW (neb_OFF D P))))
    h10) (NEB.add hW (neb_thr D P))

/-- All the lengths that must fit on the tape. -/
def Ptot (n : ℕ) : ℕ :=
  2 + P.Wb n * (P.W n * P.W n) + 2 * P.a n + D.w * Mld D n + P.Wb n * P.Mv n

theorem npb_Ptot : NPB (Ptot D P) := by
  have := npb_Wb P; have := npb_W P; have := npb_a P; have := npb_Mld D; have := npb_Mv P
  unfold Ptot; npb

end Sizes

/-! ### The real word-size bounds -/

section Words

variable (D : RDev) (P : EvC)

/-- All the word-size requirements, added up. -/
noncomputable def Etot (n : ℕ) : ℝ :=
  (Mcv D P n + 1) +
  ((BXIv D P n : ℝ) * (cfac (5 * P.q n) (P.R n) ^ 4 * Mcv D P n ^ 5) +
    (BNUv D P n : ℝ) * (cfac (5 * P.q n) (P.R n) ^ 2 * Mcv D P n ^ 3) + 1) +
  (((P.q n : ℝ) + 1) * Mcv D P n * (HDv D P n : ℝ) ^ P.q n + 1) +
  (((PVNP.Eval.box (P.R n + D.Rh)).card : ℝ) * ((PVNP.Eval.box (P.R n)).card *
    (Mcv D P n * Mh D)) * Mcv D P n + 1) +
  ((D.θn.natAbs * (D.θd * D.Ah * 2 ^ (2 * P.a n)) : ℕ) : ℝ)

theorem Mcv_nonneg (n : ℕ) : 0 ≤ Mcv D P n := by
  have hA := Asc_pos D P n; have hB := Bsc_pos D P n; have hK := D.K0_nonneg n
  have hCA := CA_nonneg D.L_pos
  have hl : 0 ≤ lamv D P n :=
    PVNP.GalerkinTaylor.rate_nonneg (D.Om_nonneg _) (by positivity) (by positivity)
  unfold Mcv; positivity

theorem reb_Mcv : REB (Mcv D P) := by
  have hA : REB (Asc D P) :=
    REB.le (fun n => le_of_eq (by simp [Asc])) (REB.of_neb (neb_A D P))
  have hBs : REB (Bsc D P) := by
    refine REB.le (fun n => le_of_eq ?_) (REB.of_neb (f := fun n => (P.q n).factorial *
      (D.bd * D.gd) * (D.θd * 2 ^ P.a n) ^ 4 * dwN D) (NEB.mul (NEB.mul (NEB.mul
      (NEB.fact (npb_q P)) (NEB.const _)) (NEB.pow (neb_A D P) (NPB.const 4))) (NEB.const _)))
    simp [Bsc, Asc]
  have hK : REB (fun n => D.K0 n + 1) := REB.of_pbr D.pbr_K1
  have hCA := CA_nonneg D.L_pos
  have hl0 : ∀ n, 0 ≤ lamv D P n := fun n =>
    PVNP.GalerkinTaylor.rate_nonneg (D.Om_nonneg _) (by positivity) (by positivity)
  have hl : REB (lamv D P) := REB.of_pbr (pbr_rate (b := |D.β| * CA D.L ^ 2)
    (g := |D.γ| * CA D.L ^ 4) (by positivity) (by positivity) D.pbr_K1
    (fun n => by have := D.K0_nonneg n; positivity) (D.pbr_Om (RDev.pbr_mono (c := P.cR) (d := P.dR)))
    (fun n => D.Om_nonneg _))
  have hB0 : ∀ n, 0 ≤ Bsc D P n := fun n => (Bsc_pos D P n).le
  have h1 : REB (fun n => Bsc D P n * lamv D P n + 1) := REB.add (REB.mul hBs hl hl0) (REB.const 1)
  have h2 : REB (fun n => (Bsc D P n * lamv D P n + 1) ^ P.q n) :=
    REB.pow h1 (fun n => by have := hB0 n; have := hl0 n; positivity) (npb_q P)
  have h3 : REB (fun n => Asc D P n * (D.K0 n + 1)) :=
    REB.mul hA hK (fun n => by have := D.K0_nonneg n; positivity)
  exact REB.mul h3 h2 (fun n => by have := hB0 n; have := hl0 n; positivity)

theorem cfac_eq (m R : ℕ) : cfac m R = (((m + 1) * (2 * (4 * R) + 1) ^ 2 : ℕ) : ℝ) := by
  rw [cfac, card_box]; push_cast; ring

theorem card_eq (s : ℕ) : ((PVNP.Eval.box s).card : ℝ) = (((2 * s + 1) ^ 2 : ℕ) : ℝ) := by
  rw [card_box]; push_cast; ring

theorem reb_Etot : REB (Etot D P) := by
  have hM := reb_Mcv D P
  have hM0 := Mcv_nonneg D P
  have hcf : REB (fun n => cfac (5 * P.q n) (P.R n)) := by
    refine REB.le (fun n => le_of_eq (cfac_eq _ _)) (REB.of_neb (NEB.of_npb ?_))
    have := npb_q P; have := npb_R P; npb
  have hcf0 : ∀ n, 0 ≤ cfac (5 * P.q n) (P.R n) := fun n => by rw [cfac_eq]; positivity
  have hc1 : REB (fun n => ((PVNP.Eval.box (P.R n + D.Rh)).card : ℝ)) := by
    refine REB.le (fun n => le_of_eq (card_eq _)) (REB.of_neb (NEB.of_npb ?_))
    have := npb_R P; npb
  have hc2 : REB (fun n => ((PVNP.Eval.box (P.R n)).card : ℝ)) := by
    refine REB.le (fun n => le_of_eq (card_eq _)) (REB.of_neb (NEB.of_npb ?_))
    have := npb_R P; npb
  have hMh0 : 0 ≤ Mh D := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hBX := REB.of_neb (neb_BXI D P)
  have hBN := REB.of_neb (neb_BNU D P)
  have hHq : REB (fun n => (HDv D P n : ℝ) ^ P.q n) :=
    REB.pow (REB.of_neb (neb_HDv D P)) (fun n => Nat.cast_nonneg _) (npb_q P)
  have hq1 : REB (fun n => (P.q n : ℝ) + 1) :=
    REB.add (REB.le (fun n => le_rfl) (REB.of_neb (NEB.of_npb (npb_q P)))) (REB.const 1)
  have p5 : REB (fun n => Mcv D P n ^ 5) := REB.pow hM hM0 (NPB.const 5)
  have p3 : REB (fun n => Mcv D P n ^ 3) := REB.pow hM hM0 (NPB.const 3)
  have c4 : REB (fun n => cfac (5 * P.q n) (P.R n) ^ 4) := REB.pow hcf hcf0 (NPB.const 4)
  have c2' : REB (fun n => cfac (5 * P.q n) (P.R n) ^ 2) := REB.pow hcf hcf0 (NPB.const 2)
  have t1 : REB (fun n => Mcv D P n + 1) := REB.add hM (REB.const 1)
  have t2 : REB (fun n => (BXIv D P n : ℝ) * (cfac (5 * P.q n) (P.R n) ^ 4 * Mcv D P n ^ 5) +
      (BNUv D P n : ℝ) * (cfac (5 * P.q n) (P.R n) ^ 2 * Mcv D P n ^ 3) + 1) :=
    REB.add (REB.add
      (REB.mul hBX (REB.mul c4 p5 (fun n => by have := hM0 n; positivity))
        (fun n => by have := hM0 n; have := hcf0 n; positivity))
      (REB.mul hBN (REB.mul c2' p3 (fun n => by have := hM0 n; positivity))
        (fun n => by have := hM0 n; have := hcf0 n; positivity))) (REB.const 1)
  have t3 : REB (fun n => ((P.q n : ℝ) + 1) * Mcv D P n * (HDv D P n : ℝ) ^ P.q n + 1) :=
    REB.add (REB.mul (REB.mul hq1 hM hM0) hHq (fun n => by positivity)) (REB.const 1)
  have t4 : REB (fun n => ((PVNP.Eval.box (P.R n + D.Rh)).card : ℝ) *
      ((PVNP.Eval.box (P.R n)).card * (Mcv D P n * Mh D)) * Mcv D P n + 1) :=
    REB.add (REB.mul (REB.mul hc1 (REB.mul hc2 (REB.mul hM (REB.const _) (fun _ => hMh0))
      (fun n => by have := hM0 n; positivity)) (fun n => by have := hM0 n; positivity)) hM hM0)
      (REB.const 1)
  have t5 := REB.of_neb (neb_thr D P)
  unfold Etot
  exact REB.add (REB.add (REB.add (REB.add t1 t2) t3) t4) t5

end Words

/-! ### The choice of the constants -/

theorem Etot_cW (D : RDev) (cR dR cN dN cq dq ca da cW dW cW' dW' : ℕ) :
    Etot D ⟨cR, dR, cN, dN, cq, dq, ca, da, cW, dW⟩ =
      Etot D ⟨cR, dR, cN, dN, cq, dq, ca, da, cW', dW'⟩ := rfl

set_option maxHeartbeats 4000000 in
/-- **Polynomial constants exist for every device**: the error budget of the integration, the
word width and the tape length meet every size condition, for every input length. -/
theorem exists_params (D : RDev) : ∃ (P : EvC) (cT dT : ℕ), 1 ≤ cT ∧ ∀ n,
    Budget D n (P.R n) (P.q n) (D.Nst n (P.Np n)) (Asc D P n) ∧ SOK D P n (Nb cT dT n) ∧
      LOK D P n (Nb cT dT n) ∧ WOK D P n := by
  obtain ⟨cR, dR, cN, dN, cq, dq, ca, da, hcN, hB⟩ := D.budget_exists
  obtain ⟨ce, de, he⟩ := REB.two_pow_ge (reb_Etot D ⟨cR, dR, cN, dN, cq, dq, ca, da, 0, 0⟩)
  set P : EvC := ⟨cR, dR, cN, dN, cq, dq, ca, da, ce + 1, de⟩ with hP
  have hWb : ∀ n, ce * (n + 1) ^ de ≤ P.Wb n - 1 := fun n => by
    have := one_le_nu_pow n de
    show ce * (n + 1) ^ de ≤ (ce + 1) * (n + 1) ^ de - 1
    rw [add_mul, one_mul]; omega
  have hWb1 : ∀ n, 1 ≤ P.Wb n := fun n => by
    have := one_le_nu_pow n de
    show 1 ≤ (ce + 1) * (n + 1) ^ de
    nlinarith
  have hE : ∀ n, Etot D P n ≤ 2 ^ (P.Wb n - 1) := fun n => by
    rw [hP, Etot_cW D cR dR cN dN cq dq ca da (ce + 1) de 0 0]; exact he n _ (hWb n)
  obtain ⟨c1, d1, h1⟩ := npb_Ptot D P
  obtain ⟨c2, d2, h2⟩ := neb_Xtot D P
  refine ⟨P, c1 + c2 + 2, d1 + d2, by omega, fun n => ?_⟩
  obtain ⟨hBn, hRh, hwa⟩ := hB n
  set N := Nb (c1 + c2 + 2) (d1 + d2) n with hN
  have hX1 := nu_pow_le n (Nat.le_add_right d1 d2)
  have hX2 := nu_pow_le n (Nat.le_add_left d2 d1)
  have hX0 := one_le_nu_pow n (d1 + d2)
  have hNge : (c1 + c2 + 2) * (n + 1) ^ (d1 + d2) ≤ N := by
    simp only [hN, Nb]; omega
  have hP1 : Ptot D P n ≤ N := by
    have := h1 n
    have : c1 * (n + 1) ^ d1 ≤ (c1 + c2 + 2) * (n + 1) ^ (d1 + d2) := by nlinarith
    omega
  have hP2 : Xtot D P n < 2 ^ N := by
    have := h2 n
    have h3 : c2 * (n + 1) ^ d2 < N := by
      have : c2 * (n + 1) ^ d2 + 1 ≤ (c1 + c2 + 2) * (n + 1) ^ (d1 + d2) := by nlinarith
      omega
    exact lt_of_le_of_lt this (Nat.pow_lt_pow_right (by norm_num) h3)
  simp only [Ptot] at hP1
  simp only [Xtot] at hP2
  have hWq : P.Wb n * (P.W n * P.W n) ≤ P.Wb n * P.Mv n := Nat.mul_le_mul_left _
    (by simp only [EvC.Mv]; exact Nat.le_mul_of_pos_left _ (by omega))
  have hy : 0 ≤ 2 ^ P.Wb n := Nat.zero_le _
  have hSOK : SOK D P n N := by
    exact ⟨by omega, hwa, hWb1 n, hBn.hR0, hRh, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega⟩
  have hLOK : LOK D P n N := by
    have : 2 ^ P.Wb n / 2 ≤ 2 ^ P.Wb n := Nat.div_le_self _ _
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, hcN⟩
  refine ⟨hBn, hSOK, hLOK, ?_⟩
  · have hE' := hE n
    unfold Etot at hE'
    have hM0 := Mcv_nonneg D P n
    have hMh0 : 0 ≤ Mh D := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hcf0 : 0 ≤ cfac (5 * P.q n) (P.R n) := by rw [cfac_eq]; positivity
    have i2 : 0 ≤ (BXIv D P n : ℝ) * (cfac (5 * P.q n) (P.R n) ^ 4 * Mcv D P n ^ 5) +
        (BNUv D P n : ℝ) * (cfac (5 * P.q n) (P.R n) ^ 2 * Mcv D P n ^ 3) + 1 := by positivity
    have i3 : 0 ≤ ((P.q n : ℝ) + 1) * Mcv D P n * (HDv D P n : ℝ) ^ P.q n + 1 := by positivity
    have i4 : 0 ≤ ((PVNP.Eval.box (P.R n + D.Rh)).card : ℝ) * ((PVNP.Eval.box (P.R n)).card *
        (Mcv D P n * Mh D)) * Mcv D P n + 1 := by positivity
    have i5 : (0 : ℝ) ≤ ((D.θn.natAbs * (D.θd * D.Ah * 2 ^ (2 * P.a n)) : ℕ) : ℝ) := by positivity
    refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
    have h5 : ((D.θn.natAbs * (D.θd * D.Ah * 2 ^ (2 * P.a n)) : ℕ) : ℝ) ≤ 2 ^ (P.Wb n - 1) := by
      linarith
    have h5' : D.θn.natAbs * (D.θd * D.Ah * 2 ^ (2 * P.a n)) ≤ 2 ^ (P.Wb n - 1) := by
      exact_mod_cast h5
    have e : 2 ^ P.Wb n / 2 = 2 ^ (P.Wb n - 1) := by
      obtain ⟨j, hj⟩ : ∃ j, P.Wb n = j + 1 := ⟨P.Wb n - 1, by have := hWb1 n; omega⟩
      rw [hj, pow_succ, Nat.mul_div_cancel _ (by norm_num), Nat.add_sub_cancel]
    rw [e]; exact h5'

/-! ### The restricted continuum computational equivalence -/

/-- **The restricted continuum evaluator.** For every rational analytic-input device deciding
`Lang`, one explicit register program, whose constants depend only on the device, reproduces the
device's decision on every input, within a polynomial number of steps. -/
theorem restricted_evaluator (D : RDev) {Lang : Set (List Bool)} (hD : D.Decides Lang) :
    ∃ (P : EvC) (cT dT : ℕ) (p : Polynomial ℕ), ∀ x : List Bool, ∃ l' c,
      Run (evalProg D P cT dT) (x.map rlift) l' c ∧ c + 2 * l'.length + 4 ≤ p.eval x.length ∧
        (rv l' OUT ≠ 0 ↔ x ∈ Lang) := by
  obtain ⟨P, cT, dT, hc, hall⟩ := exists_params D
  obtain ⟨C, d, hC⟩ := npb_cost D P cT dT
  refine ⟨P, cT, dT, Polynomial.C C * (Polynomial.X + 1) ^ d, fun x => ?_⟩
  obtain ⟨hB, hS, hL, hW⟩ := hall x.length
  obtain ⟨l', c, r, hlen, hiff, hcost⟩ := eval_run D hD P cT dT hc x hB hS hL hW
  refine ⟨l', c, r, ?_, hiff⟩
  have h1 : evalCost D P cT dT x.length + 2 * Nb cT dT x.length + 4 ≤ C * (x.length + 1) ^ d :=
    hC x.length
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  rw [hlen]
  omega

/-- **`P_phys,restricted ⊆ P_TM`**: every language decided by a rational analytic-input
continuum device (fixed device, raw input encoding, polynomial horizon, exponentially small
margin) is decided by a Turing machine in polynomial time. -/
theorem restricted_subset_P_TM : {Lang | ∃ D : RDev, D.Decides Lang} ⊆ P_TM := by
  rintro Lang ⟨D, hD⟩
  obtain ⟨P, cT, dT, p, h⟩ := restricted_evaluator D hD
  exact mem_P_TM_of_run (evalProg D P cT dT) OUT Lang p h

end PVNP.Discrete.SweepReg.Ev
