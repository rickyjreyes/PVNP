import PVNP.EvalRun

/-!
# The setup's register file as the integration loop's invariant

The register file `sS` left by the setup is the loop state `bstate` with the loaded data, it
carries the evaluator's constants (`EBase`), and on a long enough tape the length conditions
(`ENf`) hold. Its integer recurrence scalars realise the device's rational coefficients exactly.
-/

namespace PVNP.Discrete.SweepReg.Ev

open PVNP.Discrete PVNP.Discrete.Sweep PVNP.Discrete.SweepArith PVNP.Discrete.SweepReg RProg
open PVNP.Eval
open PVNP.Torus (Z2 om qf xi1 xi2 co norm_co_le wt)

theorem kv0_congr {R' : Type*} [CommRing R'] (X W s : ℕ) {f g : ℕ → Z2 → R'}
    (h : ∀ k, f 0 k = g 0 k) : kv X W s 0 f = kv X W s 0 g := by
  rw [kv_zero_eq, kv_zero_eq]
  exact Finset.sum_congr rfl fun k _ => by rw [h k]

/-- At level zero the Kronecker values of the integer coefficients are those of the data. -/
theorem kv_gC0 (σI : Fin KK → ℤ) (Wb W R : ℕ) (C : Z2 → GaussianInt) :
    kv (2 ^ Wb) W R 0 (fun i k => (gC σI R C i k).re) =
      kv (2 ^ Wb) W R 0 (fun i k => (ord0 C i k).re) ∧
    kv (2 ^ Wb) W R 0 (fun i k => (gC σI R C i k).im) =
      kv (2 ^ Wb) W R 0 (fun i k => (ord0 C i k).im) ∧
    kv (2 ^ Wb) W R 0 (fun i k => (grev (gC σI R C) i k).re) =
      kv (2 ^ Wb) W R 0 (fun i k => (grev (ord0 C) i k).re) ∧
    kv (2 ^ Wb) W R 0 (fun i k => (grev (gC σI R C) i k).im) =
      kv (2 ^ Wb) W R 0 (fun i k => (grev (ord0 C) i k).im) := by
  have h0 : gC σI R C 0 = C := by simp only [gC]; exact gco_zero _ _ _ _ _ _
  refine ⟨kv0_congr _ _ _ fun k => ?_, kv0_congr _ _ _ fun k => ?_, kv0_congr _ _ _ fun k => ?_,
    kv0_congr _ _ _ fun k => ?_⟩ <;> simp only [grev, ord0, if_true, h0]

/-- **The setup leaves the loop state.** -/
theorem bstate_self (D : RDev) (P : EvC) (n v : ℕ) (σ : Fin KK → ℤ) (V : VS D P n v σ) :
    bstate σ (P.Wb n) (P.W n) (P.R n) (P.q n) (Cz D P n v) (D.Nst n (P.Np n)) = σ := by
  obtain ⟨e1, e2, e3, e4⟩ := kv_gC0 (Function.update σ SC (D.Nst n (P.Np n) : ℤ)) (P.Wb n)
    (P.W n) (P.R n) (Cz D P n v)
  rw [gC_upd] at e1 e2 e3 e4
  funext m
  by_cases h1 : m = LC
  · subst h1
    simp +decide only [bstate, lstate, Function.update_apply, if_true]; exact V.LC.symm
  by_cases h2 : m = NP1
  · subst h2
    simp +decide only [bstate, lstate, Function.update_apply, if_true, if_false]; exact V.NP1.symm
  by_cases h3 : m = OFS
  · subst h3
    simp +decide only [bstate, lstate, Function.update_apply, if_true, if_false]; exact V.OFS.symm
  by_cases h4 : m = DI
  · subst h4
    simp +decide only [bstate, lstate, Function.update_apply, if_true, if_false]
    rw [gC_upd, e4]; exact V.DI.symm
  by_cases h5 : m = DR
  · subst h5
    simp +decide only [bstate, lstate, Function.update_apply, if_true, if_false]
    rw [gC_upd, e3]; exact V.DR.symm
  by_cases h6 : m = CI
  · subst h6
    simp +decide only [bstate, lstate, Function.update_apply, if_true, if_false]
    rw [gC_upd, e2]; exact V.CI.symm
  by_cases h7 : m = CR
  · subst h7
    simp +decide only [bstate, lstate, Function.update_apply, if_true, if_false]
    rw [gC_upd, e1]; exact V.CR.symm
  by_cases h8 : m = SC
  · subst h8
    simp +decide only [bstate, lstate, Function.update_apply, if_true, if_false]; exact V.SC.symm
  simp only [bstate, lstate, Function.update_apply, if_neg h1, if_neg h2, if_neg h3, if_neg h4,
    if_neg h5, if_neg h6, if_neg h7, if_neg h8]

/-! ### The constants and the length conditions of the loop -/

theorem ebase_of (D : RDev) (P : EvC) (n v : ℕ) (σ : Fin KK → ℤ) (V : VS D P n v σ)
    (hWb : 1 ≤ P.Wb n) :
    EBase σ (P.Wb n) (P.W n) (P.R n) (P.q n) (P.Mv n) (5 * P.q n + 1)
      ((2 * P.R n + 1) * (2 * P.R n + 1)) (excess (2 ^ P.Wb n) (P.Mv n)) :=
  ⟨V.O1, V.EX, V.ZR, V.WB, V.W1, V.R2, V.RR, V.D2B, V.C4, V.WW, V.MSK, V.HLF, V.KM, V.QQ, V.QP1,
    V.WBB, V.MSB, V.HLB, V.CBK, V.OFF, V.hz, rfl, hWb, le_rfl, rfl, le_rfl, rfl⟩

/-- The integer values of the recurrence scalars. -/
def BMUv (D : RDev) (P : EvC) (n : ℕ) : ℕ :=
  (P.q n).factorial * (D.bd * D.gd) * (D.θd * 2 ^ P.a n) ^ 4
def BNUv (D : RDev) (P : EvC) (n : ℕ) : ℕ :=
  (P.q n).factorial * (dwN D * D.gd * D.bn.natAbs) * (D.θd * 2 ^ P.a n) ^ 2
def BXIv (D : RDev) (P : EvC) (n : ℕ) : ℕ := (P.q n).factorial * (dwN D * D.bd * D.gn)
def OFFv (D : RDev) (P : EvC) (n : ℕ) : ℕ :=
  2 ^ P.Wb n * HDv D P n ^ P.q n + HDv D P n ^ P.q n / 2

/-- **The length conditions of the loop and the readout.** -/
structure LOK (D : RDev) (P : EvC) (n N : ℕ) : Prop where
  hMN : P.Wb n * P.Mv n ≤ N
  hKm : 2 * ((2 * P.R n + 1) * (2 * P.R n + 1)) < 2 ^ N
  hq1 : P.q n + 1 < 2 ^ N
  hBMU : 2 * BMUv D P n < 2 ^ N
  hBNU : 2 * BNUv D P n < 2 ^ N
  hBXI : 2 * BXIv D P n < 2 ^ N
  hOFF : 2 * (2 ^ P.Wb n + OFFv D P n) < 2 ^ N
  hNst : D.Nst n (P.Np n) < 2 ^ N
  hTHN : 2 ^ P.Wb n / 2 + D.θn.natAbs * (D.θd * D.Ah * 2 ^ (2 * P.a n)) < 2 ^ N
  hcN : 1 ≤ P.cN

theorem dwN_pos (D : RDev) : 1 ≤ dwN D := by
  unfold dwN
  have : 1 ≤ D.kd * D.ln ^ 2 := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero D.hkd.ne' (pow_ne_zero _ D.hln.ne'))
  nlinarith

theorem HDv_pos (D : RDev) (P : EvC) (n : ℕ) (hcN : 1 ≤ P.cN) : 1 ≤ HDv D P n := by
  have h1 := Nat.factorial_pos (P.q n)
  have h2 : 1 ≤ D.bd * D.gd := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero D.hbd.ne' D.hgd.ne')
  have h3 : 1 ≤ D.θd * 2 ^ P.a n := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero D.hθd.ne' (pow_ne_zero _ (by norm_num)))
  have h4 : 1 ≤ dwN D * D.td := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by have := dwN_pos D; omega) D.htd.ne')
  have h5 : 1 ≤ P.Np n := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega)))
  unfold HDv
  have h3' : 1 ≤ (D.θd * 2 ^ P.a n) ^ 4 := Nat.one_le_pow _ _ h3
  have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3') h4) h5
  simpa using this

theorem vs_HD_eq {D : RDev} {P : EvC} {n v : ℕ} {σ : Fin KK → ℤ} (V : VS D P n v σ) :
    σ HD = (HDv D P n : ℤ) := by rw [V.HD]; simp [HDv]

theorem vs_HDQ_eq {D : RDev} {P : EvC} {n v : ℕ} {σ : Fin KK → ℤ} (V : VS D P n v σ) :
    σ HDQ = ((HDv D P n ^ P.q n : ℕ) : ℤ) := by rw [V.HDQ, vs_HD_eq V]; push_cast; rfl

theorem enf_of (D : RDev) (P : EvC) (n v N : ℕ) (σ : Fin KK → ℤ) (V : VS D P n v σ)
    (hS : SOK D P n N) (hL : LOK D P n N) :
    ENf σ (P.Wb n) (P.W n) (P.R n) (P.q n) (P.Mv n) ((2 * P.R n + 1) * (2 * P.R n + 1))
      (excess (2 ^ P.Wb n) (P.Mv n)) N := by
  have hHD1 := HDv_pos D P n hL.hcN
  have hHQ1 : 1 ≤ HDv D P n ^ P.q n := Nat.one_le_pow _ _ hHD1
  have hMN : (2 ^ P.Wb n) ^ P.Mv n ≤ 2 ^ N := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) hL.hMN
  have hW2 := W_bound2 (R := P.R n) (W := P.W n) (by simp [EvC.W])
  refine ⟨by have := hS.h2N; omega, hS.hWq, hMN, hL.hKm,
    lt_of_lt_of_le (excess_lt _ _ Nat.one_le_two_pow) hMN,
    le_trans (Nat.mul_le_mul_left _ hW2.le) hS.hWq, hL.hq1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [V.BMU]; refine ⟨by positivity, ?_⟩
    have := hL.hBMU; zify [BMUv] at this; simpa [BMUv] using this
  · rw [V.BNU]; refine ⟨by positivity, ?_⟩
    have := hL.hBNU; zify [BNUv] at this; simpa [BNUv] using this
  · rw [V.BXI]; refine ⟨by positivity, ?_⟩
    have := hL.hBXI; zify [BXIv] at this; simpa [BXIv] using this
  · rw [vs_HDQ_eq V]; refine ⟨by exact_mod_cast hHQ1, ?_⟩
    have := hS.hHD; exact_mod_cast (by omega : HDv D P n ^ P.q n < 2 ^ N)
  · rw [V.OFF, V.ZQ, vs_HDQ_eq V]
    have h : 2 ^ P.Wb n / 2 ≤ 2 ^ P.Wb n * HDv D P n ^ P.q n + HDv D P n ^ P.q n / 2 :=
      le_trans (Nat.div_le_self _ _) (le_trans (Nat.le_mul_of_pos_right _ hHQ1) (Nat.le_add_right _ _))
    have h' : (((2 ^ P.Wb n / 2 : ℕ) : ℤ)) ≤
        (((2 ^ P.Wb n * HDv D P n ^ P.q n + HDv D P n ^ P.q n / 2 : ℕ) : ℤ)) := by exact_mod_cast h
    push_cast at h' ⊢
    have e : ((HDv D P n ^ P.q n / 2 : ℕ) : ℤ) = ((HDv D P n : ℤ) ^ P.q n) / 2 := by
      push_cast; rfl
    rw [← e]; simpa using h'
  · rw [V.OFF, V.ZQ, vs_HDQ_eq V]
    have h' : ((2 * (2 ^ P.Wb n + OFFv D P n) : ℕ) : ℤ) < ((2 ^ N : ℕ) : ℤ) := by
      exact_mod_cast hL.hOFF
    simp only [OFFv] at h'
    push_cast [Int.natCast_div] at h' ⊢
    linarith

/-! ### The integer recurrence realises the device's coefficients -/

/-- The scale `A = θd 2^a` of the integer data. -/
noncomputable def Asc (D : RDev) (P : EvC) (n : ℕ) : ℝ := (D.θd : ℝ) * 2 ^ P.a n

/-- The common scale `B` of the recurrence scalars. -/
noncomputable def Bsc (D : RDev) (P : EvC) (n : ℕ) : ℝ :=
  ((P.q n).factorial : ℝ) * (D.bd * D.gd) * Asc D P n ^ 4 * dwN D

theorem Asc_pos (D : RDev) (P : EvC) (n : ℕ) : 0 < Asc D P n := by
  unfold Asc; have := D.hθd; positivity

theorem Bsc_pos (D : RDev) (P : EvC) (n : ℕ) : 0 < Bsc D P n := by
  unfold Bsc
  have := D.hbd; have := D.hgd; have := Asc_pos D P n; have := dwN_pos D
  have : (0 : ℝ) < dwN D := by exact_mod_cast (by omega : 0 < dwN D)
  positivity

theorem fact_div_mul (q n : ℕ) (hn : n < q) (c : ℤ) :
    ((q.factorial : ℤ) * c / ((n + 1 : ℕ) : ℤ)) * ((n + 1 : ℕ) : ℤ) = q.factorial * c := by
  apply Int.ediv_mul_cancel
  exact Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial (by omega) hn)) c

theorem wdisp_eq (D : RDev) (k : Z2) :
    (wdisp (D.kn * D.ln ^ 2) (D.kd * D.ld ^ 2) k : ℝ) = (dwN D : ℝ) * om D.L D.κ k := by
  have hln : (D.ln : ℝ) ≠ 0 := by exact_mod_cast D.hln.ne'
  have hld : (D.ld : ℝ) ≠ 0 := by exact_mod_cast D.hld.ne'
  have hkd : (D.kd : ℝ) ≠ 0 := by exact_mod_cast D.hkd.ne'
  have hpi := Real.pi_ne_zero
  simp only [wdisp, om, qf, xi1, xi2, RDev.L, RDev.κ, dwN]
  push_cast
  field_simp

theorem scal_mu (D : RDev) (P : EvC) (n v : ℕ) (σ : Fin KK → ℤ) (V : VS D P n v σ) :
    ∀ j : ℕ, j < P.q n → (muS σ j : ℝ) * ((j : ℝ) + 1) * dwN D = Bsc D P n := by
  intro j hj
  have e : muS σ j * ((j + 1 : ℕ) : ℤ) = ((P.q n).factorial : ℤ) *
      ((D.bd * D.gd) * (D.θd * 2 ^ P.a n) ^ 4) := by
    rw [muS, V.BMU, mul_assoc]; exact fact_div_mul _ _ hj _
  have e' : (muS σ j : ℝ) * ((j : ℝ) + 1) = ((P.q n).factorial : ℝ) *
      ((D.bd * D.gd) * (D.θd * 2 ^ P.a n) ^ 4) := by exact_mod_cast e
  rw [e', Bsc, Asc]; ring

theorem scal_nu (D : RDev) (P : EvC) (n v : ℕ) (σ : Fin KK → ℤ) (V : VS D P n v σ) :
    ∀ j : ℕ, j < P.q n → (nuS σ j : ℝ) * ((j : ℝ) + 1) * Asc D P n ^ 2 =
      Bsc D P n * D.β / D.L ^ 2 := by
  intro j hj
  have e : nuS σ j * ((j + 1 : ℕ) : ℤ) = Int.sign D.bn * (((P.q n).factorial : ℤ) *
      ((dwN D * D.gd * D.bn.natAbs) * (D.θd * 2 ^ P.a n) ^ 2)) := by
    rw [nuS, V.SGN, V.BNU, mul_assoc (Int.sign D.bn), mul_assoc ((P.q n).factorial : ℤ)]
    rw [fact_div_mul _ _ hj _]
  have e2 : Int.sign D.bn * (D.bn.natAbs : ℤ) = D.bn := Int.sign_mul_natAbs D.bn
  have e' : (nuS σ j : ℝ) * ((j : ℝ) + 1) = ((P.q n).factorial : ℝ) *
      ((dwN D * D.gd * D.bn) * (D.θd * 2 ^ P.a n) ^ 2) := by
    have : (nuS σ j : ℤ) * ((j + 1 : ℕ) : ℤ) = ((P.q n).factorial : ℤ) *
        ((dwN D * D.gd * D.bn) * (D.θd * 2 ^ P.a n) ^ 2) := by
      rw [e]
      calc Int.sign D.bn * (((P.q n).factorial : ℤ) *
            ((dwN D * D.gd * D.bn.natAbs) * (D.θd * 2 ^ P.a n) ^ 2)) =
          ((P.q n).factorial : ℤ) * ((dwN D * D.gd * (Int.sign D.bn * D.bn.natAbs)) *
            (D.θd * 2 ^ P.a n) ^ 2) := by ring
        _ = _ := by rw [e2]
    exact_mod_cast this
  have hL : D.L ≠ 0 := D.L_pos.ne'
  have hbd : (D.bd : ℝ) ≠ 0 := by exact_mod_cast D.hbd.ne'
  rw [e', Bsc, Asc, RDev.β]
  field_simp

theorem scal_xi (D : RDev) (P : EvC) (n v : ℕ) (σ : Fin KK → ℤ) (V : VS D P n v σ) :
    ∀ j : ℕ, j < P.q n → (xiS σ j : ℝ) * ((j : ℝ) + 1) * Asc D P n ^ 4 =
      Bsc D P n * D.γ / D.L ^ 4 := by
  intro j hj
  have e : xiS σ j * ((j + 1 : ℕ) : ℤ) = ((P.q n).factorial : ℤ) * (dwN D * D.bd * D.gn) := by
    rw [xiS, V.BXI]; exact fact_div_mul _ _ hj _
  have e' : (xiS σ j : ℝ) * ((j : ℝ) + 1) = ((P.q n).factorial : ℝ) * (dwN D * D.bd * D.gn) := by
    exact_mod_cast e
  have hL : D.L ≠ 0 := D.L_pos.ne'
  have hgd : (D.gd : ℝ) ≠ 0 := by exact_mod_cast D.hgd.ne'
  rw [e', Bsc, Asc, RDev.γ]
  field_simp

theorem step_size (D : RDev) (P : EvC) (n v : ℕ) (σ : Fin KK → ℤ) (V : VS D P n v σ)
    (hcN : 1 ≤ P.cN) : Bsc D P n / (σ HD : ℝ) = D.T n / (D.Nst n (P.Np n) : ℝ) := by
  rw [vs_HD_eq V]
  have h1 := HDv_pos D P n hcN
  have hNp : (0 : ℝ) < P.Np n := by
    have : 0 < P.Np n := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    exact_mod_cast this
  have htn : (0 : ℝ) < D.tn := by exact_mod_cast D.htn
  have htd : (0 : ℝ) < D.td := by exact_mod_cast D.htd
  have hbd : (0 : ℝ) < D.bd := by exact_mod_cast D.hbd
  have hgd : (0 : ℝ) < D.gd := by exact_mod_cast D.hgd
  have hθ : (0 : ℝ) < D.θd := by exact_mod_cast D.hθd
  have hdw : (0 : ℝ) < dwN D := by exact_mod_cast (by have := dwN_pos D; omega : 0 < dwN D)
  have hq : (0 : ℝ) < (P.q n).factorial := by exact_mod_cast Nat.factorial_pos _
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  simp only [Bsc, Asc, HDv, RDev.T, RDev.Nst]
  push_cast
  field_simp

/-! ### The loaded data is the encoded datum -/

theorem data_eq (D : RDev) (P : EvC) (x : List Bool) (hwa : D.w ≤ P.a x.length) (k : Z2) :
    ((Cz D P x.length (val x) k : GaussianInt) : ℂ) / ((Asc D P x.length : ℝ) : ℂ) =
      co D.L (D.u0 x) k := by
  rw [RDev.u0, co_mkB]
  unfold Cz Cini
  split_ifs with hk
  · rw [GaussianInt.toComplex_def']
    have hw1 : D.word x (2 * RDev.idx (D.R0 x.length) k) =
        wd (val x) D.w (2 * RDev.idx (D.R0 x.length) k) := rfl
    have hw2 : D.word x (2 * RDev.idx (D.R0 x.length) k + 1) =
        wd (val x) D.w (2 * RDev.idx (D.R0 x.length) k + 1) := rfl
    simp only [RDev.dat, hw1, hw2, Asc]
    generalize wd (val x) D.w (2 * RDev.idx (D.R0 x.length) k) = a1
    generalize wd (val x) D.w (2 * RDev.idx (D.R0 x.length) k + 1) = a2
    have e : (2 : ℂ) ^ P.a x.length = 2 ^ (P.a x.length - D.w) * 2 ^ D.w := by
      rw [← pow_add, Nat.sub_add_cancel hwa]
    have hθ : (D.θd : ℂ) ≠ 0 := by exact_mod_cast D.hθd.ne'
    push_cast
    rw [e]
    field_simp
  · simp

theorem Cz_supp (D : RDev) (P : EvC) (n v : ℕ) (hR0 : D.R0 n ≤ P.R n) :
    ∀ k ∉ box (P.R n), Cz D P n v k = 0 := by
  intro k hk
  unfold Cz Cini
  rw [if_neg (fun h => hk (box_mono hR0 h))]

theorem iter_supp (σ : Fin KK → ℤ) (R q : ℕ) (C : Z2 → GaussianInt) (hC : ∀ k ∉ box R, C k = 0) :
    ∀ j, ∀ k ∉ box R, (stepData σ R q)^[j] C k = 0
  | 0 => hC
  | j + 1 => fun k hk => by
    rw [Function.iterate_succ_apply']
    simp only [stepData, if_neg hk]

/-- **A state bound bounds every integer coefficient.** -/
theorem coef_bound {L : ℝ} {R : ℕ} {C : Z2 → GaussianInt} {A K : ℝ} (hA : 0 < A)
    (hC : ∀ k ∉ box R, C k = 0) (h : ‖mkB L R (fun k => (C k : ℂ) / (A : ℂ))‖ ≤ K) :
    ∀ k, ‖((C k : GaussianInt) : ℂ)‖ ≤ A * K := by
  have hK : 0 ≤ K := le_trans (norm_nonneg _) h
  intro k
  by_cases hk : k ∈ box R
  · have e := co_mkB L R (fun k => (C k : ℂ) / (A : ℂ)) k
    rw [if_pos hk] at e
    have h1 : ‖co L (mkB L R (fun k => (C k : ℂ) / (A : ℂ))) k‖ ≤ K :=
      (norm_co_le L _ k).trans ((lp.norm_apply_le_norm (by norm_num) _ k).trans h)
    rw [e, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA] at h1
    rwa [div_le_iff₀ hA, mul_comm] at h1
  · rw [hC k hk]; simp only [GaussianInt.toComplex_zero, norm_zero]; positivity

end PVNP.Discrete.SweepReg.Ev
