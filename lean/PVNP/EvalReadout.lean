import PVNP.EvalInteg

/-!
# The detector readout on the TM

* `aspec_lt`: comparison of two nonnegative integers.
* `det`, `run_det`: with the packed data `C`, its conjugate reflection `D` and the packed
  detector coefficients `H` in registers, two complex Kronecker products give `(D ⋆ H) ⋆ C`; its
  centre word is read and compared: the output register is nonzero exactly when
  `THN < Re((D ⋆ H) ⋆ C)(0) · THD + OFD`.
-/

namespace PVNP.Discrete.SweepReg

open PVNP.Discrete PVNP.Discrete.Sweep PVNP.Discrete.SweepArith

variable {K : ℕ}

theorem tc_neg_one (N : ℕ) : tc N (-1) = 2 ^ N - 1 := by
  have h : ((tc N (-1) : ℕ) : ℤ) = ((2 ^ N - 1 : ℕ) : ℤ) := by
    rw [tc_cast]
    have hp : (1 : ℤ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
    rw [Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [show (-1 : ℤ) = (2 ^ N - 1) + (-1) * 2 ^ N by ring, Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  exact_mod_cast h

def fLt (i j k : Fin K) (σ : Fin K → ℤ) : Fin K → ℤ :=
  Function.update σ i (if σ j < σ k then -1 else 0)
def pLt (j k : Fin K) (N : ℕ) (σ : Fin K → ℤ) : Prop :=
  0 ≤ σ j ∧ σ j < 2 ^ N ∧ 0 ≤ σ k ∧ σ k < 2 ^ N

/-- **Comparison** of two nonnegative values. -/
theorem aspec_lt (i j k : Fin K) : ASpec (.prim (.lt i j k)) (pLt j k) (fLt i j k) cP := by
  intro l σ hl ⟨h1, h2, h3, h4⟩
  obtain ⟨r, n, v⟩ := run_prim (p := Prim.lt i j k) (by simp) l
  refine ⟨_, _, r, n, ?_, le_rfl⟩
  rw [v]; simp only [Prim.sem]
  rw [hl]; beta_reduce
  rw [tc_toNat h1 h2, tc_toNat h3 h4]
  have e : ((σ j).toNat < (σ k).toNat) ↔ σ j < σ k := by omega
  funext m
  by_cases hm : m = i
  · subst hm
    simp only [Function.update_self, fLt]
    by_cases hc : σ j < σ k
    · rw [if_pos (e.2 hc), if_pos hc, tc_neg_one]
    · rw [if_neg (fun h => hc (e.1 h)), if_neg hc, tc_zero']
  · simp [fLt, hm]

end PVNP.Discrete.SweepReg

namespace PVNP.Discrete.SweepReg.Ev

open PVNP.Discrete PVNP.Discrete.Sweep PVNP.Discrete.SweepArith PVNP.Discrete.SweepReg RProg
open PVNP.Eval
open PVNP.Torus (Z2)

abbrev CHR : Fin KK := 94
abbrev CHI : Fin KK := 95
abbrev PCEN : Fin KK := 96
abbrev THD : Fin KK := 97
abbrev OFD : Fin KK := 98
abbrev THN : Fin KK := 99
abbrev OUT : Fin KK := 100

/-- **The detector readout**: `G := (D·H)·C` (two complex Kronecker products), the real part of
its centre word, and the comparison `THN < Re G(0)·THD + OFD`. -/
def det : RProg KK :=
  .seq (cprodC P1R P1I DR DI CHR CHI T1 T2 S1 S2 S3) <|
  .seq (cprodC GR GI P1R P1I CR CI T1 T2 S1 S2 S3) <|
  .seq (crd WCR GR EX PCEN S1 MSK HLF O1) <|
  .seq (cmul TR WCR THD S1 S2 S3) <|
  .seq (.prim (.add TR TR OFD)) <|
  .prim (.lt OUT THN TR)

/-- The cost bound of the readout. -/
def DTc (N : ℕ) : ℕ :=
  2 * (4 * mulCost N + 4 * (2 * N + 2)) + (7 * (2 * N + 2) + N * (3 * (2 * N + 2))) + mulCost N +
    2 * (2 * N + 2)

theorem gz_kv0 (Wb W R : ℕ) (C : ℕ → Z2 → GaussianInt) (σ : Fin KK → ℤ) (a b : Fin KK)
    (ha : σ a = kv (2 ^ Wb) W R 0 (fun i k => (C i k).re))
    (hb : σ b = kv (2 ^ Wb) W R 0 (fun i k => (C i k).im)) :
    gz σ a b = kv (2 ^ Wb) W R 0 C := by
  apply Zsqrtd.ext
  · rw [kv_re]; exact ha
  · rw [kv_im]; exact hb

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
/-- **The detector readout on the TM.** The output register is nonzero exactly when the real
part of the centre coefficient of `(D ⋆ H) ⋆ C`, scaled by `THD` and shifted by `OFD`, exceeds
`THN`. -/
theorem run_det (Wb W R Rh M Ev N : ℕ) (σ : Fin KK → ℤ) (C D H : ℕ → Z2 → GaussianInt)
    (hC : Supp R 0 C) (hD : Supp R 0 D) (hH : Supp Rh 0 H)
    (hW : 2 * (2 * R + Rh) + 1 ≤ W) (hM : W * W ≤ M) (hEv : Ev = excess (2 ^ Wb) M)
    (hCR : σ CR = kv (2 ^ Wb) W R 0 (fun i k => (C i k).re))
    (hCI : σ CI = kv (2 ^ Wb) W R 0 (fun i k => (C i k).im))
    (hDR : σ DR = kv (2 ^ Wb) W R 0 (fun i k => (D i k).re))
    (hDI : σ DI = kv (2 ^ Wb) W R 0 (fun i k => (D i k).im))
    (hHR : σ CHR = kv (2 ^ Wb) W Rh 0 (fun i k => (H i k).re))
    (hHI : σ CHI = kv (2 ^ Wb) W Rh 0 (fun i k => (H i k).im))
    (hO1 : σ O1 = 1) (hEX : σ EX = Ev) (hMSK : σ MSK = ((2 ^ Wb - 1 : ℕ) : ℤ))
    (hHLF : σ HLF = ((2 ^ Wb / 2 : ℕ) : ℤ))
    (hPCEN : σ PCEN = ((Wb * ((2 * R + Rh) * (1 + W)) : ℕ) : ℤ))
    (hT1 : σ T1 = 0) (hT2 : σ T2 = 0) (hS1 : σ S1 = 0) (hS2 : σ S2 = 0) (hS3 : σ S3 = 0)
    (hb : ∀ k ∈ box (2 * R + Rh), inW Wb (cprod (R + Rh) (cprod R D H) C 0 k).re)
    (h1N : 1 ≤ N) (hWbN : Wb ≤ N) (hMN : (2 ^ Wb) ^ M ≤ 2 ^ N) (hEvN : Ev < 2 ^ N)
    (hTHD : 0 ≤ σ THD) (hOFD : ((2 ^ Wb / 2 : ℕ) : ℤ) * σ THD ≤ σ OFD)
    (hOFD2 : (2 : ℤ) ^ Wb * σ THD + σ OFD < 2 ^ N) (hTHN : 0 ≤ σ THN ∧ σ THN < 2 ^ N)
    (l : List (RC KK)) (hl : l.length = N) (hr : rv l = fun i => tc N (σ i)) :
    ∃ l' c, Run det l l' c ∧ l'.length = N ∧
      (rv l' OUT ≠ 0 ↔ σ THN < (cprod (R + Rh) (cprod R D H) C 0 (0, 0)).re * σ THD + σ OFD) ∧
      c ≤ DTc N := by
  have h := (aspec_cprodC (pR := P1R) (pI := P1I) (aR := DR) (aI := DI) (bR := CHR) (bI := CHI)
    (t1 := T1) (t2 := T2) (x := S1) (y := S2) (t := S3) (by decide) (by decide) (by decide) (by decide) (by decide)).seq <|
    (aspec_cprodC (pR := GR) (pI := GI) (aR := P1R) (aI := P1I) (bR := CR) (bI := CI)
    (t1 := T1) (t2 := T2) (x := S1) (y := S2) (t := S3) (by decide) (by decide) (by decide) (by decide) (by decide)).seq <|
    (aspec_crd (t := WCR) (V := GR) (E := EX) (e := PCEN) (c := S1) (mask := MSK) (half := HLF)
    (o := O1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) Wb M).seq <|
    (aspec_mul (p := TR) (a := WCR) (b := THD) (x := S1) (y := S2) (t := S3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).seq <|
    (aspec_add TR TR OFD).seq (aspec_lt OUT THN TR)
  -- the centre coefficient
  set P := cprod (R + Rh) (cprod R D H) C with hP
  have hprod : gz σ DR DI * gz σ CHR CHI * gz σ CR CI = kv (2 ^ Wb) W (2 * R + Rh) 0 P := by
    rw [gz_kv0 Wb W R D σ DR DI hDR hDI, gz_kv0 Wb W Rh H σ CHR CHI hHR hHI,
      gz_kv0 Wb W R C σ CR CI hCR hCI, kv_mul _ _ _ _ _ _ hD hH,
      kv_mul _ _ _ _ _ _ (supp_cprod hD hH) hC, show R + Rh + R = 2 * R + Rh by ring]
  have hGR : (gz σ DR DI * gz σ CHR CHI * gz σ CR CI).re =
      kv (2 ^ Wb) W (2 * R + Rh) 0 (fun i k => (P i k).re) := by rw [hprod, kv_re]
  have rd := kv_read Wb W (2 * R + Rh) 0 M (fun i k => (P i k).re) hW (by omega)
    (fun i hi k hk => by obtain rfl : i = 0 := by omega
                         exact hb k hk)
  have hcen : (0, 0) ∈ box (2 * R + Rh) := by
    rw [mem_box]; simp only [Prod.fst_zero, Prod.snd_zero]; omega
  have hex : ex W (2 * R + Rh) 0 (0, 0) = (2 * R + Rh) * (1 + W) := by
    have e : ((0 : ℤ) + ((2 * R + Rh : ℕ) : ℤ)).toNat = 2 * R + Rh := by
      rw [zero_add, Int.toNat_natCast]
    show 0 * (W * W) + ((0 : ℤ) + ((2 * R + Rh : ℕ) : ℤ)).toNat +
      W * ((0 : ℤ) + ((2 * R + Rh : ℕ) : ℤ)).toNat = _
    rw [e]; ring
  have hv : (fCprod GR GI P1R P1I CR CI (fCprod P1R P1I DR DI CHR CHI σ)) GR = (gz σ DR DI * gz σ CHR CHI * gz σ CR CI).re := by
    simp +decide only [fCprod, fCrd, fMul, fAdd, Function.update_apply, if_true, if_false]
    rw [gre_mul, gre_mul, gim_mul]; simp only [gz]
    try ring
  have hval : (fCrd Wb WCR GR EX PCEN (fCprod GR GI P1R P1I CR CI (fCprod P1R P1I DR DI CHR CHI σ))) WCR = (P 0 (0, 0)).re := by
    simp +decide only [fCrd, Function.update_apply, if_true, if_false]
    rw [hv, hGR]
    have e3 : (fCprod GR GI P1R P1I CR CI (fCprod P1R P1I DR DI CHR CHI σ)) EX = Ev := by simp +decide only [fCprod, fCrd, fMul, fAdd, Function.update_apply, if_true, if_false, hEX]
    have e4 : (fCprod GR GI P1R P1I CR CI (fCprod P1R P1I DR DI CHR CHI σ)) PCEN = ((Wb * ex W (2 * R + Rh) 0 (0, 0) : ℕ) : ℤ) := by
      simp +decide only [fCprod, fCrd, fMul, fAdd, Function.update_apply, if_true, if_false, hPCEN, hex]
    rw [e3, e4, hEv, Int.toNat_natCast]
    exact rd.2.2 0 le_rfl _ hcen
  have hbc := hb _ hcen
  have hW2 : (2 * R + Rh) * (1 + W) < W * W := by
    have := W_bound2' (R := 0) (W := 1) (by norm_num)
    nlinarith
  obtain ⟨l', c, r, n, v, k⟩ := h l σ (by rw [hr, hl]) (by
    refine ⟨⟨hT1, hT2, hS1, hS2, hS3⟩, ⟨by simp +decide only [fCprod, fCrd, fMul, fAdd, Function.update_apply, if_true, if_false, hT1],
      by simp +decide only [fCprod, fCrd, fMul, fAdd, Function.update_apply, if_true, if_false, hT2], by simp +decide only [fCprod, fCrd, fMul, fAdd, Function.update_apply, if_true, if_false, hS1],
      by simp +decide only [fCprod, fCrd, fMul, fAdd, Function.update_apply, if_true, if_false, hS2], by simp +decide only [fCprod, fCrd, fMul, fAdd, Function.update_apply, if_true, if_false, hS3]⟩,
      ⟨by rw [hl]; exact hWbN, by rw [hl]; exact hMN, by rw [hl]; exact h1N,
        by simp +decide only [fCprod, fCrd, fMul, fAdd, Function.update_apply, if_true, if_false, hEX]; positivity,
        by simp +decide only [fCprod, fCrd, fMul, fAdd, Function.update_apply, if_true, if_false, hEX]; rw [hl]; exact_mod_cast hEvN,
        by rw [hv, hGR, (by simp +decide only [fCprod, fCrd, fMul, fAdd, Function.update_apply, if_true, if_false, hEX] : (fCprod GR GI P1R P1I CR CI (fCprod P1R P1I DR DI CHR CHI σ)) EX = Ev), hEv]; exact rd.1,
        by rw [hv, hGR, (by simp +decide only [fCprod, fCrd, fMul, fAdd, Function.update_apply, if_true, if_false, hEX] : (fCprod GR GI P1R P1I CR CI (fCprod P1R P1I DR DI CHR CHI σ)) EX = Ev), hEv]; exact rd.2.1,
        ⟨(2 * R + Rh) * (1 + W), by omega, by simp +decide only [fCprod, fCrd, fMul, fAdd, Function.update_apply, if_true, if_false, hPCEN]; push_cast; ring⟩,
        by simp +decide only [fCprod, fCrd, fMul, fAdd, Function.update_apply, if_true, if_false, hMSK], by simp +decide only [fCprod, fCrd, fMul, fAdd, Function.update_apply, if_true, if_false, hHLF],
        by simp +decide only [fCprod, fCrd, fMul, fAdd, Function.update_apply, if_true, if_false, hO1], by simp +decide only [fCprod, fCrd, fMul, fAdd, Function.update_apply, if_true, if_false, hS1]⟩,
      ⟨by simp +decide only [fCprod, fCrd, fMul, fAdd, Function.update_apply, if_true, if_false, hS1], by simp +decide only [fCprod, fCrd, fMul, fAdd, Function.update_apply, if_true, if_false, hS2],
        by simp +decide only [fCprod, fCrd, fMul, fAdd, Function.update_apply, if_true, if_false, hS3]⟩, trivial, ?_⟩
    have hx : (fAdd TR TR OFD (fMul TR WCR THD (fCrd Wb WCR GR EX PCEN (fCprod GR GI P1R P1I CR CI (fCprod P1R P1I DR DI CHR CHI σ))))) TR = (P 0 (0, 0)).re * σ THD + σ OFD := by
      simp +decide only [fAdd, fMul, Function.update_apply, if_true, if_false]
      rw [hval]
      congr 1 <;> simp +decide only [fCprod, fCrd, fMul, fAdd, Function.update_apply, if_true, if_false]
    have hy : (fAdd TR TR OFD (fMul TR WCR THD (fCrd Wb WCR GR EX PCEN (fCprod GR GI P1R P1I CR CI (fCprod P1R P1I DR DI CHR CHI σ))))) THN = σ THN := by simp +decide only [fCprod, fCrd, fMul, fAdd, Function.update_apply, if_true, if_false]
    obtain ⟨b1, b2⟩ := hbc
    have hX : ((2 ^ Wb / 2 : ℕ) : ℤ) ≤ (2 : ℤ) ^ Wb := by
      have := Nat.div_le_self (2 ^ Wb) 2; exact_mod_cast this
    have hX2 : ((2 ^ Wb - 2 ^ Wb / 2 : ℕ) : ℤ) ≤ (2 : ℤ) ^ Wb := by
      have := Nat.sub_le (2 ^ Wb) (2 ^ Wb / 2); exact_mod_cast this
    refine ⟨by rw [hy]; exact hTHN.1, by rw [hy, hl]; exact hTHN.2, ?_, ?_⟩
    · rw [hx]; nlinarith
    · rw [hx, hl]; nlinarith)
  refine ⟨l', c, r, by rw [n, hl], ?_, ?_⟩
  · rw [v]; beta_reduce
    simp +decide only [fLt, Function.update_apply, if_true]
    have hx : (fAdd TR TR OFD (fMul TR WCR THD (fCrd Wb WCR GR EX PCEN (fCprod GR GI P1R P1I CR CI (fCprod P1R P1I DR DI CHR CHI σ))))) TR = (P 0 (0, 0)).re * σ THD + σ OFD := by
      simp +decide only [fAdd, fMul, Function.update_apply, if_true, if_false]
      rw [hval]
      congr 1 <;> simp +decide only [fCprod, fCrd, fMul, fAdd, Function.update_apply, if_true, if_false]
    have hy : (fAdd TR TR OFD (fMul TR WCR THD (fCrd Wb WCR GR EX PCEN (fCprod GR GI P1R P1I CR CI (fCprod P1R P1I DR DI CHR CHI σ))))) THN = σ THN := by simp +decide only [fCprod, fCrd, fMul, fAdd, Function.update_apply, if_true, if_false]
    rw [hx, hy, hl]
    by_cases hc : σ THN < (P 0 (0, 0)).re * σ THD + σ OFD
    · rw [if_pos hc, tc_neg_one]
      have : 1 < 2 ^ N := Nat.one_lt_two_pow (by omega)
      exact ⟨fun _ => hc, fun _ => by omega⟩
    · rw [if_neg hc, tc_zero']; exact ⟨fun h => absurd rfl h, fun h => absurd h hc⟩
  · simp only [cCprod, cCrd, cMul, cP] at k
    rw [hl] at k
    exact le_trans k (le_of_eq (by unfold DTc; ring))

end PVNP.Discrete.SweepReg.Ev
