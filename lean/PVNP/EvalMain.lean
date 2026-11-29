import PVNP.EvalLink

/-!
# The end-to-end evaluator

For a device `D` deciding `Lang`, the evaluator program decides `x ∈ Lang` on its output register,
provided the word width and the tape length meet explicit size conditions. The analytic error
budget (`Budget`) controls the integer Taylor integration; the word-size conditions (`WOK`) keep
every integer word of every step, and of the readout, inside its slot.
-/

namespace PVNP.Discrete.SweepReg.Ev

open PVNP.Discrete PVNP.Discrete.Sweep PVNP.Discrete.SweepArith PVNP.Discrete.SweepReg RProg
open PVNP.Eval
open PVNP.Torus (Z2 CA CA_nonneg om co)
open PVNP.GalerkinTaylor (taylorStep rate_nonneg)

/-- The majorant rate of the Taylor coefficients at the state bound `K₀ + 1`. -/
noncomputable def lamv (D : RDev) (P : EvC) (n : ℕ) : ℝ :=
  PVNP.TaylorMajorant.rate (D.K0 n + 1) (D.Om (P.R n)) (|D.β| * CA D.L ^ 2) (|D.γ| * CA D.L ^ 4)

/-- The bound on every integer Taylor coefficient of every step. -/
noncomputable def Mcv (D : RDev) (P : EvC) (n : ℕ) : ℝ :=
  Asc D P n * (D.K0 n + 1) * (Bsc D P n * lamv D P n + 1) ^ P.q n

/-- A bound on the detector's integer coefficients. -/
noncomputable def Mh (D : RDev) : ℝ := ∑ k ∈ box D.Rh, ‖((D.H k : GaussianInt) : ℂ)‖

theorem Mh_bound (D : RDev) : ∀ k, ‖((D.H k : GaussianInt) : ℂ)‖ ≤ Mh D := by
  intro k
  by_cases hk : k ∈ box D.Rh
  · exact Finset.single_le_sum (f := fun k => ‖((D.H k : GaussianInt) : ℂ)‖)
      (fun _ _ => norm_nonneg _) hk
  · rw [D.hH k hk]; simp only [GaussianInt.toComplex_zero, norm_zero]
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- **The word-size conditions** on the word width `W_b`. -/
structure WOK (D : RDev) (P : EvC) (n : ℕ) : Prop where
  w1 : Mcv D P n + 1 ≤ 2 ^ (P.Wb n - 1)
  w2 : (BXIv D P n : ℝ) * (cfac (5 * P.q n) (P.R n) ^ 4 * Mcv D P n ^ 5) +
    (BNUv D P n : ℝ) * (cfac (5 * P.q n) (P.R n) ^ 2 * Mcv D P n ^ 3) + 1 ≤ 2 ^ (P.Wb n - 1)
  w3 : ((P.q n : ℝ) + 1) * Mcv D P n * (HDv D P n : ℝ) ^ P.q n + 1 ≤ 2 ^ (P.Wb n - 1)
  w4 : ((box (P.R n + D.Rh)).card : ℝ) * ((box (P.R n)).card * (Mcv D P n * Mh D)) *
    Mcv D P n + 1 ≤ 2 ^ (P.Wb n - 1)
  w5 : D.θn.natAbs * (D.θd * D.Ah * 2 ^ (2 * P.a n)) ≤ 2 ^ P.Wb n / 2

/-! ### Frames of the loop state -/

theorem bstate_frame (σI : Fin KK → ℤ) (Wb W R q : ℕ) (C : Z2 → GaussianInt) (s : ℕ)
    {m : Fin KK} (hm : m ∉ [SC, OFS, NP1, LC, CR, CI, DR, DI]) :
    bstate σI Wb W R q C s m = σI m := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hm
  simp only [bstate, lstate, Function.update_apply, if_neg h1, if_neg h2, if_neg h3, if_neg h4,
    if_neg h5, if_neg h6, if_neg h7, if_neg h8]

theorem bstate_kv (σI : Fin KK → ℤ) (Wb W R q : ℕ) (C : Z2 → GaussianInt) (s : ℕ) :
    bstate σI Wb W R q C s CR = kv (2 ^ Wb) W R 0 (fun i k => (ord0 C i k).re) ∧
    bstate σI Wb W R q C s CI = kv (2 ^ Wb) W R 0 (fun i k => (ord0 C i k).im) ∧
    bstate σI Wb W R q C s DR = kv (2 ^ Wb) W R 0 (fun i k => (grev (ord0 C) i k).re) ∧
    bstate σI Wb W R q C s DI = kv (2 ^ Wb) W R 0 (fun i k => (grev (ord0 C) i k).im) := by
  obtain ⟨e1, e2, e3, e4⟩ := kv_gC0 (Function.update σI SC (s : ℤ)) Wb W R C
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp +decide only [bstate, lstate, Function.update_apply, if_true, if_false]
  · exact e1
  · exact e2
  · exact e3
  · exact e4

/-! ### The end-to-end evaluator -/

/-- The cost bound of the evaluator on inputs of length `n`. -/
def evalCost (D : RDev) (P : EvC) (cT dT n : ℕ) : ℕ :=
  bootCost cT dT n + (setupCost D P n (Nb cT dT n) +
    ((D.Nst n (P.Np n) * (2 * Nb cT dT n + 2 +
      ISB ((2 * P.R n + 1) * (2 * P.R n + 1)) (P.q n) (Nb cT dT n)) + (2 * Nb cT dT n + 2)) +
      DTc (Nb cT dT n)))

set_option maxHeartbeats 64000000 in
/-- **The evaluator decides the device's language** on every input whose size conditions hold. -/
theorem eval_run (D : RDev) {Lang : Set (List Bool)} (hD : D.Decides Lang) (P : EvC) (cT dT : ℕ)
    (hc : 1 ≤ cT) (x : List Bool)
    (hB : Budget D x.length (P.R x.length) (P.q x.length) (D.Nst x.length (P.Np x.length))
      (Asc D P x.length))
    (hS : SOK D P x.length (Nb cT dT x.length)) (hL : LOK D P x.length (Nb cT dT x.length))
    (hW : WOK D P x.length) :
    ∃ l' c, Run (evalProg D P cT dT) (x.map rlift) l' c ∧ l'.length = Nb cT dT x.length ∧
      (rv l' OUT ≠ 0 ↔ x ∈ Lang) ∧ c ≤ evalCost D P cT dT x.length := by
  set n := x.length with hn
  set N := Nb cT dT n with hN
  -- the bootstrap and the setup
  obtain ⟨l0, c0, r0, n0, v0, k0⟩ := run_boot cT dT hc x
  obtain ⟨l1, c1, r1, n1, v1, k1⟩ := run_setup D P x N hS l0 n0 v0
  have V : VS D P n (val x) (sS D P x) := sS_vals D P x hS.hwa hS.hWb hS.hR0
  set σI := sS D P x with hσI
  set R := P.R n with hR
  set q := P.q n with hq
  set Wb := P.Wb n with hWb
  set W := P.W n with hW'
  set Nst := D.Nst n (P.Np n) with hNst
  set C0 := Cz D P n (val x) with hC0d
  set A := Asc D P n with hAd
  have hA : 0 < A := Asc_pos D P n
  have hBpos : 0 < Bsc D P n := Bsc_pos D P n
  -- the exact scalings of the integer recurrence
  have hWd : ∀ k ∈ box R, (wdisp (σI ALP) (σI BET) k : ℝ) = (dwN D : ℝ) * om D.L D.κ k :=
    fun k _ => by rw [V.ALP, V.BET]; exact wdisp_eq D k
  have hμ := scal_mu D P n (val x) σI V
  have hν := scal_nu D P n (val x) σI V
  have hξ := scal_xi D P n (val x) σI V
  have hHD1 : (1 : ℤ) ≤ σI HD := by rw [vs_HD_eq V]; exact_mod_cast HDv_pos D P n hL.hcN
  have hC0 : ∀ k ∉ box R, C0 k = 0 := Cz_supp D P n (val x) hS.hR0
  set Cs : ℕ → Z2 → GaussianInt := fun j => (stepData σI R q)^[j] C0 with hCs
  have hsupp : ∀ j, ∀ k ∉ box R, Cs j k = 0 := iter_supp σI R q C0 hC0
  have h0 : ∀ k, (Cs 0 k : ℂ) / (A : ℂ) = co D.L (D.u0 x) k := fun k => data_eq D P x hS.hwa k
  have hh : Bsc D P n / (σI HD : ℝ) = D.T n / (Nst : ℝ) := step_size D P n (val x) σI V hL.hcN
  have hstep : ∀ j, ‖mkB D.L R (fun k => (Cs (j + 1) k : ℂ) / (A : ℂ)) -
      taylorStep D.L D.κ D.β D.γ (box R) q (D.T n / Nst)
        (mkB D.L R (fun k => (Cs j k : ℂ) / (A : ℂ)))‖ ≤ D.rho R A := by
    intro j
    have e : Cs (j + 1) = stepData σI R q (Cs j) := by
      simp only [hCs]; rw [Function.iterate_succ_apply']
    rw [e, ← hh]
    exact step_err D.L_pos D.κ D.β D.γ σI R q (Cs j) (hsupp j) hA hBpos (by omega) V.HDQ hWd hμ
      hν hξ
  -- the analytic correctness of the integer integration
  obtain ⟨hiff, hnorm⟩ := D.eval_correct hD x hB Cs hsupp h0 hstep
  -- the word sizes of every integration step
  have hΩ : 0 ≤ D.Om R := D.Om_nonneg _
  have hK : 0 ≤ D.K0 n + 1 := by have := D.K0_nonneg n; linarith
  have eBXI : ((σI BXI : ℤ) : ℝ) = (BXIv D P n : ℝ) := by rw [V.BXI]; simp [BXIv]
  have eBNU : ((σI BNU : ℤ) : ℝ) = (BNUv D P n : ℝ) := by rw [V.BNU]; simp [BNUv]
  have eHD : ((σI HD : ℤ) : ℝ) = (HDv D P n : ℝ) := by rw [vs_HD_eq V]; simp
  have hSG : |σI SGN| ≤ 1 := by
    rw [V.SGN]; rcases Int.sign_trichotomy D.bn with h | h | h <;> rw [h] <;> norm_num
  have hbd : ∀ j < Nst, EBd σI Wb R q (Cs j) := by
    intro j hj
    refine ebd_of_bound D.L_pos D.κ D.β D.γ σI Wb R q (Cs j) (hsupp j) (B := Bsc D P n)
      (dω := (dwN D : ℝ)) (Mc := Mcv D P n) hA hK hΩ (fun k hk => D.om_le_Om hk) (hnorm j hj.le)
      hWd hμ hν hξ hBpos.le le_rfl ?_ ?_ hSG hHD1 hS.hWb hW.w1 ?_ ?_
    · rw [V.BXI]; positivity
    · rw [V.BNU]; positivity
    · rw [eBXI, eBNU]; exact hW.w2
    · rw [eHD]; exact hW.w3
  -- the integration loop
  have hr1 : rv l1 = fun i => tc N (bstate σI Wb W R q C0 Nst i) := by
    have e := bstate_self D P n (val x) σI V
    rw [e]; exact v1
  obtain ⟨l2, c2, r2, n2, v2, k2⟩ := run_steps Wb W R q (P.Mv n) (5 * q + 1)
    ((2 * R + 1) * (2 * R + 1)) (excess (2 ^ Wb) (P.Mv n)) N Nst σI C0
    (ebase_of D P n (val x) σI V hS.hWb) (enf_of D P n (val x) N σI V hS hL) hbd hL.hNst l1 n1 hr1
  -- the readout
  set Cf := (stepData σI R q)^[Nst] C0 with hCf
  set σF := bstate σI Wb W R q Cf 0 with hσF
  obtain ⟨d1, d2, d3, d4⟩ := bstate_kv σI Wb W R q Cf 0
  have fF : ∀ m ∉ [SC, OFS, NP1, LC, CR, CI, DR, DI], σF m = σI m := fun m hm =>
    bstate_frame σI Wb W R q Cf 0 hm
  have hCfs : ∀ k ∉ box R, Cf k = 0 := hsupp Nst
  have hcb : ∀ k, ‖((Cf k : GaussianInt) : ℂ)‖ ≤ A * (D.K0 n + 1) :=
    coef_bound hA hCfs (hnorm Nst le_rfl)
  have hCA := CA_nonneg D.L_pos
  have hlam0 : 0 ≤ lamv D P n := rate_nonneg hΩ (by positivity) (by positivity)
  have hMcA : A * (D.K0 n + 1) ≤ Mcv D P n := by
    have h1 : 1 ≤ (Bsc D P n * lamv D P n + 1) ^ P.q n :=
      one_le_pow₀ (by nlinarith [mul_nonneg hBpos.le hlam0])
    have : 0 ≤ A * (D.K0 n + 1) := by positivity
    calc A * (D.K0 n + 1) = A * (D.K0 n + 1) * 1 := (mul_one _).symm
      _ ≤ A * (D.K0 n + 1) * (Bsc D P n * lamv D P n + 1) ^ P.q n :=
          mul_le_mul_of_nonneg_left h1 this
  have hMc0 : 0 ≤ Mcv D P n := le_trans (by positivity) hMcA
  have hMh0 : 0 ≤ Mh D := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hdb := det_hb hS.hWb Cf D.H hMc0 hMh0 (fun k => (hcb k).trans hMcA) (Mh_bound D) hW.w4
  have hSC : Supp R 0 (ord0 Cf) := by
    intro i k h
    simp only [ord0]
    split_ifs with hi
    · subst hi; rcases h with h | h
      · omega
      · exact hCfs k h
    · rfl
  have hSD : Supp R 0 (grev (ord0 Cf)) := by
    intro i k h
    simp only [grev, ord0]
    split_ifs with hi
    · subst hi; rcases h with h | h
      · omega
      · rw [hCfs (-k) (fun h' => h (by simpa using neg_mem_box h')), star_zero]
    · exact star_zero _
  have hSH : Supp D.Rh 0 (ord0 D.H) := by
    intro i k h
    simp only [ord0]
    split_ifs with hi
    · subst hi; rcases h with h | h
      · omega
      · exact D.hH k h
    · rfl
  have hW2 : 2 * (2 * R + D.Rh) + 1 ≤ W := by
    have := hS.hRh; simp only [hW', EvC.W]; omega
  have hMW : W * W ≤ P.Mv n := by
    simp only [EvC.Mv]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hMN : (2 ^ Wb) ^ P.Mv n ≤ 2 ^ N := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) hL.hMN
  have hWbN : Wb ≤ N := le_trans (Nat.le_mul_of_pos_right _
    (Nat.one_le_iff_ne_zero.mpr (by simp [EvC.W]))) hS.hWq
  have hTHD : σF THD = 1 := by rw [fF THD (by decide)]; exact V.THD
  have hOFD : σF OFD = ((2 ^ Wb / 2 : ℕ) : ℤ) := by rw [fF OFD (by decide)]; exact V.OFD
  have hTHN : σF THN = ((2 ^ Wb / 2 : ℕ) : ℤ) + D.θn * (D.θd * D.Ah * 2 ^ (2 * P.a n)) := by
    rw [fF THN (by decide)]; exact V.THN
  -- the threshold word
  set T := (D.θd * D.Ah * 2 ^ (2 * P.a n) : ℕ) with hT
  have eT : ((D.θd : ℤ) * D.Ah * 2 ^ (2 * P.a n)) = (T : ℤ) := by rw [hT]; push_cast; ring
  have hw5 : ((D.θn.natAbs * T : ℕ) : ℤ) ≤ ((2 ^ Wb / 2 : ℕ) : ℤ) := by exact_mod_cast hW.w5
  have hab : |D.θn * (T : ℤ)| = ((D.θn.natAbs * T : ℕ) : ℤ) := by
    rw [abs_mul, Int.abs_eq_natAbs, abs_of_nonneg (by positivity)]; push_cast; ring
  have hTHN2 : ((2 ^ Wb / 2 : ℕ) : ℤ) + ((D.θn.natAbs * T : ℕ) : ℤ) < 2 ^ N := by
    have := hL.hTHN; rw [← hT] at this; exact_mod_cast this
  obtain ⟨l3, c3, r3, n3, hout, k3⟩ := run_det Wb W R D.Rh (P.Mv n) (excess (2 ^ Wb) (P.Mv n)) N
    σF (ord0 Cf) (grev (ord0 Cf)) (ord0 D.H) hSC hSD hSH hW2 hMW rfl d1 d2 d3 d4
    (by rw [fF CHR (by decide)]; exact V.CHR) (by rw [fF CHI (by decide)]; exact V.CHI)
    (by rw [fF O1 (by decide)]; exact V.O1) (by rw [fF EX (by decide)]; exact V.EX)
    (by rw [fF MSK (by decide)]; exact V.MSK) (by rw [fF HLF (by decide)]; exact V.HLF)
    (by rw [fF PCEN (by decide)]; exact V.PCEN)
    (by rw [fF T1 (by decide)]; exact V.hz _ (by decide))
    (by rw [fF T2 (by decide)]; exact V.hz _ (by decide))
    (by rw [fF S1 (by decide)]; exact V.hz _ (by decide))
    (by rw [fF S2 (by decide)]; exact V.hz _ (by decide))
    (by rw [fF S3 (by decide)]; exact V.hz _ (by decide)) hdb
    (by have := hS.h2N; omega) hWbN hMN
    (lt_of_lt_of_le (excess_lt _ _ Nat.one_le_two_pow) hMN)
    (by rw [hTHD]; norm_num) (by rw [hTHD, hOFD, mul_one])
    (by
      rw [hTHD, hOFD, mul_one]
      have h1 : 2 * (2 ^ Wb + OFFv D P n) < 2 ^ N := hL.hOFF
      have h2 : 2 ^ Wb / 2 ≤ 2 ^ Wb := Nat.div_le_self _ _
      have h3 : 2 ^ Wb + 2 ^ Wb / 2 < 2 ^ N := by omega
      exact_mod_cast h3)
    (by
      rw [hTHN, eT]
      have h1 := abs_le.mp (le_of_eq hab)
      constructor
      · have := (abs_le.mp (hab.le.trans hw5)).1; linarith
      · have := (abs_le.mp (le_refl |D.θn * (T : ℤ)|)).2; rw [hab] at this; linarith)
    l2 n2 v2
  -- the output is the membership
  have hthr : D.θ * (A ^ 2 * D.Ah * D.L) = (((D.θn * (T : ℤ)) : ℤ) : ℝ) := by
    have hL0 : D.L ≠ 0 := D.L_pos.ne'
    have hθ : (D.θd : ℝ) ≠ 0 := by exact_mod_cast D.hθd.ne'
    rw [RDev.θ, hAd, Asc, hT]
    push_cast
    field_simp
    ring
  have hiff' : x ∈ Lang ↔ D.θ * (A ^ 2 * D.Ah * D.L) <
      ((cprod (R + D.Rh) (cprod R (grev (ord0 Cf)) (ord0 D.H)) (ord0 Cf) 0 (0, 0)).re : ℝ) :=
    hiff
  set G := (cprod (R + D.Rh) (cprod R (grev (ord0 Cf)) (ord0 D.H)) (ord0 Cf) 0 (0, 0)).re
    with hG
  refine ⟨l3, c0 + (c1 + (c2 + c3)), Run.seq r0 (Run.seq r1 (Run.seq r2 r3)), n3, ?_, ?_⟩
  · rw [hout, hiff', hTHN, hTHD, hOFD, eT, hthr, mul_one]
    constructor
    · intro h
      have h' : D.θn * (T : ℤ) < G := by linarith
      exact_mod_cast h'
    · intro h
      have h' : D.θn * (T : ℤ) < G := by exact_mod_cast h
      linarith
  · have k0' : c0 ≤ bootCost cT dT n := k0
    have k1' : c1 ≤ setupCost D P n (Nb cT dT n) := k1
    have k2' : c2 ≤ D.Nst n (P.Np n) * (2 * Nb cT dT n + 2 +
        ISB ((2 * P.R n + 1) * (2 * P.R n + 1)) (P.q n) (Nb cT dT n)) + (2 * Nb cT dT n + 2) := k2
    have k3' : c3 ≤ DTc (Nb cT dT n) := k3
    unfold evalCost
    omega

end PVNP.Discrete.SweepReg.Ev
