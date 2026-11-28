import PVNP.EvalStep

/-!
# The integration loop on the TM

* `hacc_kv`: the packed Horner accumulator is the Kronecker value of the per-mode sums
  `Σ_{n ≤ q} C_n(k) D^{q-n}`; `round_sum`: the rounding loop writes the packed rounded quotients
  by `D^q` and their conjugate reflections (`rnd s D = ⌊(s + ⌊D/2⌋)/D⌋`).
* `stepData`: the rounded Taylor step on integer data,
  `C'(k) = rnd(Σ_{n ≤ q} C_n(k) D^{q-n}, D^q)` on the box.
* `istep`, `run_istep`: one integration step (order-0 setup, level loop, Horner loop, rounding
  loop, merge) maps the register file `bstate C0 s` to `bstate (stepData C0) (s-1)` at cost
  `≤ ISB`, under the constants `EBase`, the length conditions `ENf` and the word bounds `EBd`.
* `run_steps`: the loop of `Nst` steps ends with the packed data `stepData^[Nst] C0`.
-/

namespace PVNP.Eval

open Finset PVNP.Torus

theorem kv_sum {R' : Type*} [CommRing R'] (X W s q : ℕ) (J : ℕ) (g : ℕ → ℕ → Z2 → R') :
    kv X W s q (fun i k => ∑ n ∈ range J, g n i k) = ∑ n ∈ range J, kv X W s q (g n) := by
  unfold kv
  simp only [Finset.sum_mul]
  exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm

end PVNP.Eval

namespace PVNP.Discrete.SweepReg.Ev

open PVNP.Discrete PVNP.Discrete.Sweep PVNP.Discrete.SweepArith PVNP.Discrete.SweepReg RProg
open PVNP.Eval
open PVNP.Torus (Z2)

theorem hacc_sum (σ0 : Fin KK → ℤ) (Wbb : ℕ) (V : Fin KK) (b : ℕ → ℤ) :
    ∀ J, (∀ n < J, hblk σ0 Wbb V n = b n) →
      hacc σ0 Wbb V J = ∑ n ∈ Finset.range J, b n * σ0 HD ^ (J - 1 - n)
  | 0, _ => by simp [hacc]
  | J + 1, h => by
    rw [hacc, hacc_sum σ0 Wbb V b J (fun n hn => h n (by omega)), h J (by omega),
      Finset.sum_range_succ, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun n hn => ?_
      have : n < J := Finset.mem_range.1 hn
      rw [mul_assoc, ← pow_succ, show J - 1 - n + 1 = J + 1 - 1 - n by omega]
    · simp

/-- **The packed Horner sum is the Kronecker value of the per-mode Taylor sums.** -/
theorem hacc_kv (σ0 : Fin KK → ℤ) (Wb W R q Mb : ℕ) (V : Fin KK) (f : ℕ → Z2 → ℤ)
    (hW : 2 * R + 1 ≤ W) (hq : q < Mb)
    (hV : σ0 V = kv (2 ^ Wb) W R q f) (hEX : σ0 EX = excess (2 ^ Wb) (Mb * (W * W)))
    (hCBK : σ0 CBK = ((2 ^ (Wb * (W * W)) / 2 : ℕ) : ℤ) - (excess (2 ^ Wb) (W * W) : ℤ))
    (hb : ∀ n ≤ q, ∀ k ∈ box R, inW Wb (f n k)) :
    hacc σ0 (Wb * (W * W)) V (q + 1) =
      kv (2 ^ Wb) W R 0 (fun _ k => ∑ n ∈ Finset.range (q + 1), f n k * σ0 HD ^ (q - n)) := by
  have hr := kv_block_read Wb W R q Mb f hW hq hb
  rw [hacc_sum σ0 (Wb * (W * W)) V (fun n => kv (2 ^ Wb) W R 0 (fun _ k => f n k)) (q + 1)
    (fun n hn => by
      unfold hblk
      rw [hV, hEX, hr.2.2 n (by omega), hCBK]; ring)]
  rw [kv_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [show q + 1 - 1 - n = q - n by omega, mul_comm, ← kv_smul]
  congr 1; funext i k; ring

/-- Rounding to the nearest integer, ties upward: `⌊(s + ⌊D/2⌋)/D⌋`. -/
def rnd (s D : ℤ) : ℤ := (s + D / 2) / D

theorem rnd_off (s D Z : ℤ) (hD : 0 < D) : (s + (Z * D + D / 2)) / D - Z = rnd s D := by
  unfold rnd
  rw [show s + (Z * D + D / 2) = s + D / 2 + Z * D by ring, Int.add_mul_ediv_right _ _ hD.ne']
  ring

theorem mPos_eq (Wb W R j : ℕ) : mPos Wb W R j = ((Wb * ex W R 0 (modeOf R j) : ℕ) : ℤ) := by
  have := mBC_eq Wb W R 0 j
  simp only [mBC, Nat.zero_mul, Nat.mul_zero, Nat.cast_zero, zero_add] at this
  exact this

theorem rBV_eq (Wb W R j : ℕ) (hj : j < (2 * R + 1) * (2 * R + 1)) :
    rBV Wb W R j = ((Wb * ex W R 0 (-modeOf R j) : ℕ) : ℤ) := by
  have h := mBV_eq Wb W R 0 j hj
  have e : ex W R (0 + 1) (-modeOf R j) = W * W + ex W R 0 (-modeOf R j) := by
    rw [ex_zero_add]; ring
  rw [e] at h
  simp only [mBV, Nat.zero_mul, Nat.mul_zero, Nat.cast_zero, add_zero] at h
  unfold rBV
  have h2 : ((Wb * (W * W + ex W R 0 (-modeOf R j)) : ℕ) : ℤ) =
      ((Wb * (W * W) : ℕ) : ℤ) + ((Wb * ex W R 0 (-modeOf R j) : ℕ) : ℤ) := by push_cast; ring
  rw [h2] at h
  linarith

theorem kv_zero_eq {R' : Type*} [CommRing R'] (X W s : ℕ) (f : ℕ → Z2 → R') :
    kv X W s 0 f = ∑ k ∈ box s, f 0 k * (X : R') ^ ex W s 0 k := by
  unfold kv; rw [Finset.sum_range_one]

/-- **The words written by the rounding loop.** If `SR, SI` hold the packed sums `s_R, s_I` at
order `0`, the accumulators hold the packed rounded quotients by `D^q` and their conjugate
reflections. -/
theorem round_sum (σ0 : Fin KK → ℤ) (Wb W R M Ev : ℕ) (sR sI : Z2 → ℤ)
    (hW : 2 * R + 1 ≤ W) (hM : W * W ≤ M) (hEv : Ev = excess (2 ^ Wb) M)
    (hSR : σ0 SR = kv (2 ^ Wb) W R 0 (fun _ k => sR k))
    (hSI : σ0 SI = kv (2 ^ Wb) W R 0 (fun _ k => sI k))
    (hOFF : σ0 OFF = σ0 ZQ * σ0 HDQ + σ0 HDQ / 2) (hHDQ : 0 < σ0 HDQ)
    (hb : ∀ k ∈ box R, inW Wb (sR k) ∧ inW Wb (sI k)) :
    rNR σ0 Wb W R Ev ((2 * R + 1) * (2 * R + 1)) =
        kv (2 ^ Wb) W R 0 (fun _ k => rnd (sR k) (σ0 HDQ)) ∧
      rNI σ0 Wb W R Ev ((2 * R + 1) * (2 * R + 1)) =
        kv (2 ^ Wb) W R 0 (fun _ k => rnd (sI k) (σ0 HDQ)) ∧
      rVR σ0 Wb W R Ev ((2 * R + 1) * (2 * R + 1)) =
        kv (2 ^ Wb) W R 0 (fun _ k => rnd (sR (-k)) (σ0 HDQ)) ∧
      rVI σ0 Wb W R Ev ((2 * R + 1) * (2 * R + 1)) =
        kv (2 ^ Wb) W R 0 (fun _ k => -rnd (sI (-k)) (σ0 HDQ)) := by
  have hM1 : (0 + 1) * (W * W) ≤ M := by omega
  have rR := (kv_read Wb W R 0 M (fun _ k => sR k) hW hM1 (fun _ _ k hk => (hb k hk).1)).2.2
  have rI := (kv_read Wb W R 0 M (fun _ k => sI k) hW hM1 (fun _ _ k hk => (hb k hk).2)).2.2
  have hX : ∀ j, j < (2 * R + 1) * (2 * R + 1) →
      rX σ0 Wb W R Ev j = rnd (sR (modeOf R j)) (σ0 HDQ) ∧
        rY σ0 Wb W R Ev j = rnd (sI (modeOf R j)) (σ0 HDQ) := by
    intro j hj
    have hk := modeOf_mem R j hj
    unfold rX rY mRd
    rw [mPos_eq, hSR, hSI, hEv, Int.toNat_natCast, rR 0 le_rfl _ hk, rI 0 le_rfl _ hk, hOFF,
      rnd_off _ _ _ hHDQ, rnd_off _ _ _ hHDQ]
    exact ⟨rfl, rfl⟩
  have hJ : ∀ j ∈ Finset.range ((2 * R + 1) * (2 * R + 1)), j < (2 * R + 1) * (2 * R + 1) :=
    fun j hj => Finset.mem_range.1 hj
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold rNR
    rw [kv_zero_eq, Finset.sum_congr rfl fun j hj => by
        rw [(hX j (hJ j hj)).1, mPos_eq, Int.toNat_natCast],
      ← sum_box_eq R (fun k => rnd (sR k) (σ0 HDQ) * (2 : ℤ) ^ (Wb * ex W R 0 k))]
    exact Finset.sum_congr rfl fun k _ => by rw [pow_ex]
  · unfold rNI
    rw [kv_zero_eq, Finset.sum_congr rfl fun j hj => by
        rw [(hX j (hJ j hj)).2, mPos_eq, Int.toNat_natCast],
      ← sum_box_eq R (fun k => rnd (sI k) (σ0 HDQ) * (2 : ℤ) ^ (Wb * ex W R 0 k))]
    exact Finset.sum_congr rfl fun k _ => by rw [pow_ex]
  · unfold rVR
    rw [kv_zero_eq, Finset.sum_congr rfl fun j hj => by
        rw [(hX j (hJ j hj)).1, rBV_eq Wb W R j (hJ j hj), Int.toNat_natCast],
      ← sum_box_eq R (fun k => rnd (sR k) (σ0 HDQ) * (2 : ℤ) ^ (Wb * ex W R 0 (-k))),
      ← sum_box_neg R]
    exact Finset.sum_congr rfl fun k _ => by rw [pow_ex, neg_neg]
  · unfold rVI
    rw [kv_zero_eq, Finset.sum_congr rfl fun j hj => by
        rw [(hX j (hJ j hj)).2, rBV_eq Wb W R j (hJ j hj), Int.toNat_natCast],
      ← sum_box_eq R (fun k => (0 - rnd (sI k) (σ0 HDQ)) * (2 : ℤ) ^ (Wb * ex W R 0 (-k))),
      ← sum_box_neg R]
    exact Finset.sum_congr rfl fun k _ => by rw [pow_ex, neg_neg]; ring

/-! ### One integration step -/

abbrev QQ : Fin KK := 92
abbrev SC : Fin KK := 93

/-- Merge the rounded data and count the step. -/
def ipost : RProg KK :=
  .seq (mov CR NR) <| .seq (mov CI NI) <| .seq (mov DR VR) <| .seq (mov DI VI) <|
  .seq (clr NR) <| .seq (clr NI) <| .seq (clr VR) <| .seq (clr VI) <| .seq (clr PP) <|
  .seq (clr SR) <| .seq (clr SI) <| .seq (clr POS) <| .prim (.sub SC SC O1)

/-- **One integration step**: the Taylor coefficients of orders `≤ q`, the packed Horner sum and
the rounding loop. -/
def istep : RProg KK :=
  .seq (.seq (clr OFS) (.seq (mov NP1 O1) (mov LC QQ))) <| .seq (.loop LC lbody) <|
  .seq (mov IC QP1) <| .seq (.loop IC hbody) <| .seq (mov CNT KM) <| .seq (.loop CNT rbody) ipost

/-- The per-mode Horner sums `Σ_{n ≤ q} C_n(k) D^{q-n}`. -/
def sRe (σI : Fin KK → ℤ) (R q : ℕ) (C0 : Z2 → GaussianInt) (k : Z2) : ℤ :=
  ∑ n ∈ Finset.range (q + 1), (gC σI R C0 n k).re * σI HD ^ (q - n)
def sIm (σI : Fin KK → ℤ) (R q : ℕ) (C0 : Z2 → GaussianInt) (k : Z2) : ℤ :=
  ∑ n ∈ Finset.range (q + 1), (gC σI R C0 n k).im * σI HD ^ (q - n)

/-- **The rounded Taylor step on the integer data**: `C'(k) = round(Σ_n C_n(k) D^{q-n} / D^q)`. -/
def stepData (σI : Fin KK → ℤ) (R q : ℕ) (C0 : Z2 → GaussianInt) : Z2 → GaussianInt :=
  fun k => if k ∈ box R then ⟨rnd (sRe σI R q C0 k) (σI HDQ), rnd (sIm σI R q C0 k) (σI HDQ)⟩
    else 0

/-- The register file between steps: data `C0`, `s` steps remaining. -/
def bstate (σI : Fin KK → ℤ) (Wb W R q : ℕ) (C0 : Z2 → GaussianInt) (s : ℕ) : Fin KK → ℤ :=
  Function.update (Function.update (Function.update
    (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 0) OFS ((Wb * (q * (W * W)) : ℕ) : ℤ))
    NP1 ((q + 1 : ℕ) : ℤ)) LC 0

/-- The constants and zero registers of the evaluator. -/
structure EBase (σI : Fin KK → ℤ) (Wb W R q M Mb Km Ev : ℕ) : Prop where
  hO1 : σI O1 = 1
  hEX : σI EX = Ev
  hZR : σI ZR = 0
  hWB : σI WB = Wb
  hW1 : σI W1 = W
  hR2 : σI R2 = ((2 * R + 1 : ℕ) : ℤ)
  hRR : σI RR = R
  hD2B : σI D2B = ((Wb * (2 * R * (1 + W)) : ℕ) : ℤ)
  hC4 : σI C4 = ((Wb * (4 * R * (1 + W)) : ℕ) : ℤ)
  hWW : σI WW = ((Wb * (W * W) : ℕ) : ℤ)
  hMSK : σI MSK = ((2 ^ Wb - 1 : ℕ) : ℤ)
  hHLF : σI HLF = ((2 ^ Wb / 2 : ℕ) : ℤ)
  hKM : σI KM = Km
  hQQ : σI QQ = q
  hQP1 : σI QP1 = ((q + 1 : ℕ) : ℤ)
  hWBB : σI WBB = ((Wb * (W * W) : ℕ) : ℤ)
  hMSB : σI MSB = ((2 ^ (Wb * (W * W)) - 1 : ℕ) : ℤ)
  hHLB : σI HLB = ((2 ^ (Wb * (W * W)) / 2 : ℕ) : ℤ)
  hCBK : σI CBK = ((2 ^ (Wb * (W * W)) / 2 : ℕ) : ℤ) - (excess (2 ^ Wb) (W * W) : ℤ)
  hOFF : σI OFF = σI ZQ * σI HDQ + σI HDQ / 2
  hz : ∀ i ∈ [S1, S2, S3, S4, T1, T2, P1R, P1I, CUR, CUI, Q2R, Q2I, Q3R, Q3I, GR, GI, MU, NU, XI, REM, CNT, PP, NR, NI, VR, VI, I1, I2, P0, BC, B5, BN, BV, K1, K2, WK, XT, WCR, WCI, WGR, WGI, TR, TI, SR, SI, POS, IC, YT, YT2], σI i = 0
  hKm : Km = (2 * R + 1) * (2 * R + 1)
  hWb : 0 < Wb
  hW : 10 * R + 1 ≤ W
  hM : M = Mb * (W * W)
  hMb : 5 * q + 1 ≤ Mb
  hEv : Ev = excess (2 ^ Wb) M

/-- The register length is large enough. -/
structure ENf (σI : Fin KK → ℤ) (Wb W R q M Km Ev N : ℕ) : Prop where
  h1N : 1 ≤ N
  hWbN : Wb * (W * W) ≤ N
  hMN : (2 ^ Wb) ^ M ≤ 2 ^ N
  hKmN : 2 * Km < 2 ^ N
  hEvN : Ev < 2 ^ N
  hDN : Wb * (2 * R * (1 + W)) ≤ N
  hqN : q + 1 < 2 ^ N
  hBMU : 0 ≤ σI BMU ∧ 2 * σI BMU < 2 ^ N
  hBNU : 0 ≤ σI BNU ∧ 2 * σI BNU < 2 ^ N
  hBXI : 0 ≤ σI BXI ∧ 2 * σI BXI < 2 ^ N
  hHDQ : 1 ≤ σI HDQ ∧ σI HDQ < 2 ^ N
  hOFF1 : ((2 ^ Wb / 2 : ℕ) : ℤ) ≤ σI OFF
  hOFF2 : 2 * ((2 : ℤ) ^ Wb + σI OFF) < 2 ^ N

/-- The word bounds of one step. -/
structure EBd (σI : Fin KK → ℤ) (Wb R q : ℕ) (C0 : Z2 → GaussianInt) : Prop where
  hC0 : ∀ k ∉ box R, C0 k = 0
  hbC : ∀ i ≤ q, ∀ k ∈ box R, inW Wb (gC σI R C0 i k).re ∧ inW Wb (gC σI R C0 i k).im
  hbG : ∀ n < q, ∀ i ≤ 5 * n, ∀ k ∈ box (5 * R),
    inW Wb (xiS σI n * (quin R (trunc' n (gC σI R C0)) (trunc' n (grev (gC σI R C0))) i k).re -
      nuS σI n * (cub R (trunc' n (gC σI R C0)) (trunc' n (grev (gC σI R C0))) i k).re) ∧
    inW Wb (xiS σI n * (quin R (trunc' n (gC σI R C0)) (trunc' n (grev (gC σI R C0))) i k).im -
      nuS σI n * (cub R (trunc' n (gC σI R C0)) (trunc' n (grev (gC σI R C0))) i k).im)
  hbS : ∀ k ∈ box R, inW Wb (sRe σI R q C0 k) ∧ inW Wb (sIm σI R q C0 k)

theorem gC_upd (σI : Fin KK → ℤ) (R : ℕ) (C0 : Z2 → GaussianInt) (v : ℤ) :
    gC (Function.update σI SC v) R C0 = gC σI R C0 := by
  have h1 : muS (Function.update σI SC v) = muS σI := by
    funext n; simp +decide only [muS, Function.update_apply, if_false]
  have h2 : nuS (Function.update σI SC v) = nuS σI := by
    funext n; simp +decide only [nuS, Function.update_apply, if_false]
  have h3 : xiS (Function.update σI SC v) = xiS σI := by
    funext n; simp +decide only [xiS, Function.update_apply, if_false]
  have h4 : Function.update σI SC v ALP = σI ALP := by
    simp +decide only [Function.update_apply, if_false]
  have h5 : Function.update σI SC v BET = σI BET := by
    simp +decide only [Function.update_apply, if_false]
  unfold gC; rw [h1, h2, h3, h4, h5]

def fIpost (σ : Fin KK → ℤ) : Fin KK → ℤ :=
  Function.update (Function.update (Function.update (Function.update (Function.update
  (Function.update (Function.update (Function.update (Function.update (Function.update
  (Function.update (Function.update (Function.update σ CR (σ NR)) CI (σ NI)) DR (σ VR)) DI (σ VI))
    NR 0) NI 0) VR 0) VI 0) PP 0) SR 0) SI 0) POS 0) SC (σ SC - σ O1)

theorem aspec_ipost : ASpec ipost pT fIpost (fun N _ => 13 * (2 * N + 2)) := by
  have h := (aspec_mov CR NR).seq <|
    (aspec_mov CI NI).seq <|
    (aspec_mov DR VR).seq <|
    (aspec_mov DI VI).seq <|
    (aspec_clr NR).seq <|
    (aspec_clr NI).seq <|
    (aspec_clr VR).seq <|
    (aspec_clr VI).seq <|
    (aspec_clr PP).seq <|
    (aspec_clr SR).seq <|
    (aspec_clr SI).seq <|
    (aspec_clr POS).seq <|
    (aspec_sub SC SC O1)
  refine ASpec.congrF (ASpec.mono h fun N σ _ => ⟨?_, ?_⟩) fun σ => ?_
  · simp only [pT, and_self]
  · simp only [cP]; omega
  · funext m
    by_cases hm : m ∈ [CR, CI, DR, DI, NR, NI, VR, VI, PP, SR, SI, POS, SC]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp +decide only [fIpost, fMov, fSub, fClr, Function.update_apply, if_true, if_false]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
      obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hm
      simp only [fIpost, fMov, fSub, fClr, Function.update_apply, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, if_false]

theorem muS_upd (σI : Fin KK → ℤ) (v : ℤ) : muS (Function.update σI SC v) = muS σI := by
  funext n; simp +decide only [muS, Function.update_apply, if_false]
theorem nuS_upd (σI : Fin KK → ℤ) (v : ℤ) : nuS (Function.update σI SC v) = nuS σI := by
  funext n; simp +decide only [nuS, Function.update_apply, if_false]
theorem xiS_upd (σI : Fin KK → ℤ) (v : ℤ) : xiS (Function.update σI SC v) = xiS σI := by
  funext n; simp +decide only [xiS, Function.update_apply, if_false]

theorem sRe_upd (σI : Fin KK → ℤ) (R q : ℕ) (C0 : Z2 → GaussianInt) (v : ℤ) :
    sRe (Function.update σI SC v) R q C0 = sRe σI R q C0 := by
  funext k; simp +decide only [sRe, gC_upd, Function.update_apply, if_false]
theorem sIm_upd (σI : Fin KK → ℤ) (R q : ℕ) (C0 : Z2 → GaussianInt) (v : ℤ) :
    sIm (Function.update σI SC v) R q C0 = sIm σI R q C0 := by
  funext k; simp +decide only [sIm, gC_upd, Function.update_apply, if_false]

/-- The packed data held by `bstate`. -/
theorem bstate_data (σI : Fin KK → ℤ) (Wb W R q : ℕ) (C : Z2 → GaussianInt) (s : ℕ) :
    bstate σI Wb W R q C s CR = kv (2 ^ Wb) W R 0 (fun _ k => (C k).re) ∧
    bstate σI Wb W R q C s CI = kv (2 ^ Wb) W R 0 (fun _ k => (C k).im) ∧
    bstate σI Wb W R q C s DR = kv (2 ^ Wb) W R 0 (fun _ k => (C (-k)).re) ∧
    bstate σI Wb W R q C s DI = kv (2 ^ Wb) W R 0 (fun _ k => -(C (-k)).im) := by
  have g0 : gC (Function.update σI SC (s : ℤ)) R C 0 = C := by rw [gC_upd]; exact gco_zero _ _ _ _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp +decide only [bstate, lstate, Function.update_apply, if_true, if_false]
    refine kv_congr' _ _ _ _ fun i hi k _ => ?_
    obtain rfl : i = 0 := by omega
    simp [grev, g0]

/-- The cost bound of one integration step. -/
def ISB (Km q N : ℕ) : ℕ :=
  3 * (2 * N + 2) + (q * (2 * N + 2 + BL Km N) + (2 * N + 2)) + (2 * N + 2) +
    ((q + 1) * (2 * N + 2 + HBc N) + (2 * N + 2)) + (2 * N + 2) +
    (Km * (2 * N + 2 + RBc N) + (2 * N + 2)) + 13 * (2 * N + 2)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 16000000 in
/-- **One integration step on the TM.** From the register file holding the packed data `C0`,
the step program ends holding the packed rounded Taylor step `stepData C0` (and its conjugate
reflection), with one step fewer to go, at cost at most `ISB`. -/
theorem run_istep (Wb W R q M Mb Km Ev N : ℕ) (σI : Fin KK → ℤ) (C0 : Z2 → GaussianInt)
    (s : ℕ) (hs : 1 ≤ s)
    (hB : EBase σI Wb W R q M Mb Km Ev) (hN : ENf σI Wb W R q M Km Ev N) (hD : EBd σI Wb R q C0)
    (l : List (RC KK)) (hl : l.length = N)
    (hr : rv l = fun i => tc N (bstate σI Wb W R q C0 s i)) :
    ∃ l' c, Run istep l l' c ∧ l'.length = N ∧
      rv l' = (fun i => tc N (bstate σI Wb W R q (stepData σI R q C0) (s - 1) i)) ∧
      c ≤ ISB Km q N := by
  obtain ⟨hO1, hEX, hZR, hWB, hW1, hR2, hRR, hD2B, hC4, hWW, hMSK, hHLF, hKM, hQQ, hQP1, hWBB,
    hMSB, hHLB, hCBK, hOFF, hz, hKm, hWb, hW, hM, hMb, hEv⟩ := hB
  obtain ⟨h1N, hWbbN, hMN, hKmN, hEvN, hDN, hqN, hBMU, hBNU, hBXI, hHDQ, hOFF1, hOFF2⟩ := hN
  obtain ⟨hC0, hbC, hbG, hbS⟩ := hD
  have zS1 : σI S1 = 0 := hz S1 (by decide)
  have zS2 : σI S2 = 0 := hz S2 (by decide)
  have zS3 : σI S3 = 0 := hz S3 (by decide)
  have zS4 : σI S4 = 0 := hz S4 (by decide)
  have zT1 : σI T1 = 0 := hz T1 (by decide)
  have zT2 : σI T2 = 0 := hz T2 (by decide)
  have zP1R : σI P1R = 0 := hz P1R (by decide)
  have zP1I : σI P1I = 0 := hz P1I (by decide)
  have zCUR : σI CUR = 0 := hz CUR (by decide)
  have zCUI : σI CUI = 0 := hz CUI (by decide)
  have zQ2R : σI Q2R = 0 := hz Q2R (by decide)
  have zQ2I : σI Q2I = 0 := hz Q2I (by decide)
  have zQ3R : σI Q3R = 0 := hz Q3R (by decide)
  have zQ3I : σI Q3I = 0 := hz Q3I (by decide)
  have zGR : σI GR = 0 := hz GR (by decide)
  have zGI : σI GI = 0 := hz GI (by decide)
  have zMU : σI MU = 0 := hz MU (by decide)
  have zNU : σI NU = 0 := hz NU (by decide)
  have zXI : σI XI = 0 := hz XI (by decide)
  have zREM : σI REM = 0 := hz REM (by decide)
  have zCNT : σI CNT = 0 := hz CNT (by decide)
  have zPP : σI PP = 0 := hz PP (by decide)
  have zNR : σI NR = 0 := hz NR (by decide)
  have zNI : σI NI = 0 := hz NI (by decide)
  have zVR : σI VR = 0 := hz VR (by decide)
  have zVI : σI VI = 0 := hz VI (by decide)
  have zI1 : σI I1 = 0 := hz I1 (by decide)
  have zI2 : σI I2 = 0 := hz I2 (by decide)
  have zP0 : σI P0 = 0 := hz P0 (by decide)
  have zBC : σI BC = 0 := hz BC (by decide)
  have zB5 : σI B5 = 0 := hz B5 (by decide)
  have zBN : σI BN = 0 := hz BN (by decide)
  have zBV : σI BV = 0 := hz BV (by decide)
  have zK1 : σI K1 = 0 := hz K1 (by decide)
  have zK2 : σI K2 = 0 := hz K2 (by decide)
  have zWK : σI WK = 0 := hz WK (by decide)
  have zXT : σI XT = 0 := hz XT (by decide)
  have zWCR : σI WCR = 0 := hz WCR (by decide)
  have zWCI : σI WCI = 0 := hz WCI (by decide)
  have zWGR : σI WGR = 0 := hz WGR (by decide)
  have zWGI : σI WGI = 0 := hz WGI (by decide)
  have zTR : σI TR = 0 := hz TR (by decide)
  have zTI : σI TI = 0 := hz TI (by decide)
  have zSR : σI SR = 0 := hz SR (by decide)
  have zSI : σI SI = 0 := hz SI (by decide)
  have zPOS : σI POS = 0 := hz POS (by decide)
  have zIC : σI IC = 0 := hz IC (by decide)
  have zYT : σI YT = 0 := hz YT (by decide)
  have zYT2 : σI YT2 = 0 := hz YT2 (by decide)
  have u : ∀ X, X ≠ SC → (Function.update σI SC (s : ℤ)) X = σI X := fun X h => Function.update_of_ne h _ _
  have hW1' : 1 ≤ W * W := Nat.mul_pos (by omega) (by omega)
  have hWbN : Wb ≤ N := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hWbbN
  have hMMb : (5 * q + 1) * (W * W) ≤ M := by rw [hM]; exact Nat.mul_le_mul_right _ hMb
  have hEv' : Ev = excess (2 ^ Wb) (Mb * (W * W)) := by rw [hEv, hM]
  have hMbN : (2 ^ (Wb * (W * W))) ^ Mb ≤ 2 ^ N := by
    rw [← pow_mul, show Wb * (W * W) * Mb = Wb * M by rw [hM]; ring, pow_mul]; exact hMN
  have hWM : W * W ≤ M := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hMMb
  -- 1. the order-0 state of the level loop
  obtain ⟨l1, c1, r1, n1, v1, k1⟩ := ((aspec_clr OFS).seq ((aspec_mov NP1 O1).seq
    (aspec_mov LC QQ))) l (bstate σI Wb W R q C0 s) (by rw [hr, hl]) ⟨trivial, trivial, trivial⟩
  have e1 : fMov LC QQ (fMov NP1 O1 (fClr OFS (bstate σI Wb W R q C0 s))) =
      lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 0 := by
    funext m
    by_cases hm : m ∈ [OFS, NP1, LC]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;>
        simp +decide only [fMov, fClr, bstate, lstate, Function.update_apply, if_true, if_false,
          hO1, hQQ, Nat.zero_mul, Nat.mul_zero, Nat.cast_zero, Nat.sub_zero, zero_add,
          Nat.cast_one]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
      obtain ⟨a1, a2, a3⟩ := hm
      simp only [fMov, fClr, bstate, Function.update_apply, a1, a2, a3, if_false]
  -- 2. the level loop
  obtain ⟨l2, c2, r2, n2, v2, k2⟩ := run_levels Wb W R q M Km Ev N (Function.update σI SC (s : ℤ)) C0 hC0 hKm hWb hW hMMb hEv
    (by rw [u O1 (by decide)]; exact hO1) (by rw [u EX (by decide)]; exact hEX)
    (by rw [u ZR (by decide)]; exact hZR) (by rw [u WB (by decide)]; exact hWB)
    (by rw [u W1 (by decide)]; exact hW1) (by rw [u R2 (by decide)]; exact hR2)
    (by rw [u RR (by decide)]; exact hRR) (by rw [u D2B (by decide)]; exact hD2B)
    (by rw [u C4 (by decide)]; exact hC4) (by rw [u WW (by decide)]; exact hWW)
    (by rw [u MSK (by decide)]; exact hMSK) (by rw [u HLF (by decide)]; exact hHLF)
    (by rw [u KM (by decide)]; exact hKM) (by rw [u BMU (by decide)]; exact hBMU)
    (by rw [u BNU (by decide)]; exact hBNU) (by rw [u BXI (by decide)]; exact hBXI)
    (fun i hi => by
      rw [u i (fun h => by subst h; revert hi; decide)]
      exact hz i (List.mem_append_left [SR, SI, POS, IC, YT, YT2] hi))
    h1N hWbN hMN hKmN hEvN hDN hqN (by rw [gC_upd]; exact hbC)
    (by rw [gC_upd, xiS_upd, nuS_upd]; exact hbG) l1 (by rw [n1, hl])
    (by rw [v1]; beta_reduce; rw [e1, hl])
  -- 3. the Horner loop
  obtain ⟨l3, c3, r3, n3, v3, k3⟩ := (aspec_mov IC QP1) l2 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)
    (by rw [v2, n2]) trivial
  have L3CR : (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) CR = kv (2 ^ Wb) W R q (fun i k => (gC σI R C0 i k).re) := by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, gC_upd]
  have L3CI : (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) CI = kv (2 ^ Wb) W R q (fun i k => (gC σI R C0 i k).im) := by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, gC_upd]
  have rb := kv_block_read Wb W R q Mb (fun i k => (gC σI R C0 i k).re) (by omega) (by omega)
    (fun n hn k hk => (hbC n hn k hk).1)
  have rbI := kv_block_read Wb W R q Mb (fun i k => (gC σI R C0 i k).im) (by omega) (by omega)
    (fun n hn k hk => (hbC n hn k hk).2)
  obtain ⟨l4, c4, r4, n4, v4, k4⟩ := run_hloop (Wb * (W * W)) Mb (q + 1) Ev N (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q))
    (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, hO1]) (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, hEX]) (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, hWBB]) (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, hMSB]) (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, hHLB])
    (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, zS1]) (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, zS2]) (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, zS3]) (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, zTR]) (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, zTI])
    (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, zSR]) (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, zSI]) (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, zPOS]) (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, hQP1]) (by omega) h1N hWbbN hMbN hEvN
    (by have : ((q + 1 : ℕ) : ℤ) < 2 ^ N := by exact_mod_cast hqN
        exact this)
    (by rw [L3CR, hEv']; exact ⟨rb.1, rb.2.1⟩) (by rw [L3CI, hEv']; exact ⟨rbI.1, rbI.2.1⟩)
    l3 (by rw [n3, n2]) (by rw [v3, n2])
  -- the Horner sums
  have hS : hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CR (q + 1) =
      kv (2 ^ Wb) W R 0 (fun _ k => sRe σI R q C0 k) := by
    rw [hacc_kv (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) Wb W R q Mb CR (fun i k => (gC σI R C0 i k).re) (by omega) (by omega) L3CR
      (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, hEX, hEv']) (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, hCBK]) (fun n hn k hk => (hbC n hn k hk).1)]
    congr 1
  have hSI : hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CI (q + 1) =
      kv (2 ^ Wb) W R 0 (fun _ k => sIm σI R q C0 k) := by
    rw [hacc_kv (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) Wb W R q Mb CI (fun i k => (gC σI R C0 i k).im) (by omega) (by omega) L3CI
      (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, hEX, hEv']) (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, hCBK]) (fun n hn k hk => (hbC n hn k hk).2)]
    congr 1
  -- 4. the rounding loop
  obtain ⟨l5, c5, r5, n5, v5, k5⟩ := (aspec_mov CNT KM) l4 (hstate (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) (q + 1) (q + 1) (hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CR (q + 1)) (hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CI (q + 1))) (by rw [v4, n4]) trivial
  have L5SR : (fMov CNT KM (hstate (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) (q + 1) (q + 1) (hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CR (q + 1)) (hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CI (q + 1)))) SR = kv (2 ^ Wb) W R 0 (fun _ k => sRe σI R q C0 k) := by
    simp +decide only [fMov, hstate, Function.update_apply, if_true, if_false]; exact hS
  have L5SI : (fMov CNT KM (hstate (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) (q + 1) (q + 1) (hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CR (q + 1)) (hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CI (q + 1)))) SI = kv (2 ^ Wb) W R 0 (fun _ k => sIm σI R q C0 k) := by
    simp +decide only [fMov, hstate, Function.update_apply, if_true, if_false]; exact hSI
  have L5HDQ : (fMov CNT KM (hstate (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) (q + 1) (q + 1) (hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CR (q + 1)) (hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CI (q + 1)))) HDQ = σI HDQ := by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false]
  have L5OFF : (fMov CNT KM (hstate (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) (q + 1) (q + 1) (hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CR (q + 1)) (hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CI (q + 1)))) OFF = (fMov CNT KM (hstate (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) (q + 1) (q + 1) (hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CR (q + 1)) (hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CI (q + 1)))) ZQ * (fMov CNT KM (hstate (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) (q + 1) (q + 1) (hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CR (q + 1)) (hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CI (q + 1)))) HDQ + (fMov CNT KM (hstate (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) (q + 1) (q + 1) (hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CR (q + 1)) (hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CI (q + 1)))) HDQ / 2 := by
    simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false]; exact hOFF
  have rS := kv_read Wb W R 0 M (fun _ k => sRe σI R q C0 k) (by omega) (by omega)
    (fun _ _ k hk => (hbS k hk).1)
  have rSI := kv_read Wb W R 0 M (fun _ k => sIm σI R q C0 k) (by omega) (by omega)
    (fun _ _ k hk => (hbS k hk).2)
  obtain ⟨l6, c6, r6, n6, v6, k6⟩ := run_rloop Wb W R M Km Ev N (fMov CNT KM (hstate (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) (q + 1) (q + 1) (hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CR (q + 1)) (hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CI (q + 1)))) hKm
    (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, hO1]) (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, hEX]) (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, hZR]) (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, hWB]) (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, hW1]) (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, hR2])
    (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, hD2B]) (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, hMSK]) (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, hHLF]) (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, zS1]) (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, zS2]) (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, zS3])
    (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, zS4]) (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, zI1]) (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, zI2]) (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, zP0]) (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, zBV]) (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, zWCR]) (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, zWCI]) (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, zTR]) (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, zTI]) (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, zXT]) (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, zYT]) (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, zYT2]) (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, zREM])
    (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, zPP]) (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, hKM]) (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, zNR]) (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, zNI]) (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, zVR]) (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false, zVI])
    h1N hWbN hMN hKmN hEvN (by omega) hWM hDN
    (by rw [L5SR, hEv]; exact ⟨rS.1, rS.2.1⟩) (by rw [L5SI, hEv]; exact ⟨rSI.1, rSI.2.1⟩)
    (by rw [L5HDQ]; exact hHDQ) (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false]; exact hOFF1)
    (by simp +decide only [fMov, hstate, lstate, Function.update_apply, if_true, if_false]; exact hOFF2) l5 (by rw [n5, n4]) (by rw [v5, n4])
  -- 5. the merge
  obtain ⟨l7, c7, r7, n7, v7, k7⟩ := aspec_ipost l6 (mstate (fMov CNT KM (hstate (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) (q + 1) (q + 1) (hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CR (q + 1)) (hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CI (q + 1)))) Km Km (rNR (fMov CNT KM (hstate (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) (q + 1) (q + 1) (hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CR (q + 1)) (hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CI (q + 1)))) Wb W R Ev Km) (rNI (fMov CNT KM (hstate (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) (q + 1) (q + 1) (hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CR (q + 1)) (hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CI (q + 1)))) Wb W R Ev Km) (rVR (fMov CNT KM (hstate (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) (q + 1) (q + 1) (hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CR (q + 1)) (hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CI (q + 1)))) Wb W R Ev Km) (rVI (fMov CNT KM (hstate (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) (q + 1) (q + 1) (hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CR (q + 1)) (hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CI (q + 1)))) Wb W R Ev Km)) (by rw [v6, n6]) trivial
  have rs := round_sum (fMov CNT KM (hstate (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) (q + 1) (q + 1) (hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CR (q + 1)) (hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CI (q + 1)))) Wb W R M Ev (sRe σI R q C0) (sIm σI R q C0) (by omega) hWM hEv
    L5SR L5SI L5OFF (by rw [L5HDQ]; omega) hbS
  rw [← hKm, L5HDQ] at rs
  have dat := bstate_data σI Wb W R q (stepData σI R q C0) (s - 1)
  have sd : ∀ k ∈ box R, (stepData σI R q C0 k).re = rnd (sRe σI R q C0 k) (σI HDQ) ∧
      (stepData σI R q C0 k).im = rnd (sIm σI R q C0 k) (σI HDQ) := fun k hk => by
    simp [stepData, hk]
  have fin : fIpost (mstate (fMov CNT KM (hstate (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) (q + 1) (q + 1) (hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CR (q + 1)) (hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CI (q + 1)))) Km Km (rNR (fMov CNT KM (hstate (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) (q + 1) (q + 1) (hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CR (q + 1)) (hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CI (q + 1)))) Wb W R Ev Km) (rNI (fMov CNT KM (hstate (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) (q + 1) (q + 1) (hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CR (q + 1)) (hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CI (q + 1)))) Wb W R Ev Km) (rVR (fMov CNT KM (hstate (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) (q + 1) (q + 1) (hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CR (q + 1)) (hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CI (q + 1)))) Wb W R Ev Km) (rVI (fMov CNT KM (hstate (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) (q + 1) (q + 1) (hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CR (q + 1)) (hacc (fMov IC QP1 (lstate (Function.update σI SC (s : ℤ)) Wb W R q C0 q)) (Wb * (W * W)) CI (q + 1)))) Wb W R Ev Km)) = bstate σI Wb W R q (stepData σI R q C0) (s - 1) := by
    funext m
    by_cases hm : m ∈ [CR, CI, DR, DI, NR, NI, VR, VI, PP, SR, SI, POS, SC, CNT, IC, OFS, NP1, LC]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [dat.1]; simp +decide only [fIpost, mstate, Function.update_apply, if_true, if_false]
        rw [rs.1]
        exact kv_congr' _ _ _ _ fun i _ k hk => (sd k hk).1.symm
      · rw [dat.2.1]; simp +decide only [fIpost, mstate, Function.update_apply, if_true, if_false]
        rw [rs.2.1]
        exact kv_congr' _ _ _ _ fun i _ k hk => (sd k hk).2.symm
      · rw [dat.2.2.1]; simp +decide only [fIpost, mstate, Function.update_apply, if_true, if_false]
        rw [rs.2.2.1]
        exact kv_congr' _ _ _ _ fun i _ k hk => (sd (-k) (neg_mem_box hk)).1.symm
      · rw [dat.2.2.2]; simp +decide only [fIpost, mstate, Function.update_apply, if_true, if_false]
        rw [rs.2.2.2]
        exact kv_congr' _ _ _ _ fun i _ k hk => by rw [(sd (-k) (neg_mem_box hk)).2]
      all_goals simp +decide only [fIpost, mstate, fMov, hstate, lstate, bstate,
        Function.update_apply, if_true, if_false, zNR, zNI, zVR, zVI, zPP, zSR, zSI, zPOS, zCNT, zIC, Nat.sub_self, Nat.cast_zero, hO1]
      all_goals omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
      obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17⟩ := hm
      simp only [fIpost, mstate, fMov, hstate, lstate, bstate, Function.update_apply, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, if_false]
  refine ⟨l7, _, Run.seq r1 (Run.seq r2 (Run.seq r3 (Run.seq r4 (Run.seq r5 (Run.seq r6 r7))))),
    by rw [n7, n6], by rw [v7, n6, fin], ?_⟩
  simp only [cP] at k1 k3 k5 k7
  rw [hl] at k1; rw [n2] at k3; rw [n4] at k5; rw [n6] at k7
  unfold ISB
  omega

/-- **The integration loop.** `Nst` rounded Taylor steps on the TM: from the packed data `C0`
with step counter `Nst`, the loop ends holding the packed data `stepData^[Nst] C0`. -/
theorem run_steps (Wb W R q M Mb Km Ev N Nst : ℕ) (σI : Fin KK → ℤ) (C0 : Z2 → GaussianInt)
    (hB : EBase σI Wb W R q M Mb Km Ev) (hN : ENf σI Wb W R q M Km Ev N)
    (hbd : ∀ j < Nst, EBd σI Wb R q ((stepData σI R q)^[j] C0)) (hNst : Nst < 2 ^ N)
    (l : List (RC KK)) (hl : l.length = N)
    (hr : rv l = fun i => tc N (bstate σI Wb W R q C0 Nst i)) :
    ∃ l' c, Run (.loop SC istep) l l' c ∧ l'.length = N ∧
      rv l' = (fun i => tc N (bstate σI Wb W R q ((stepData σI R q)^[Nst] C0) 0 i)) ∧
      c ≤ Nst * (2 * N + 2 + ISB Km q N) + (2 * N + 2) := by
  have hSC : ∀ (C : Z2 → GaussianInt) (s : ℕ), bstate σI Wb W R q C s SC = s := fun C s => by
    simp +decide only [bstate, lstate, Function.update_apply, if_true, if_false]
  obtain ⟨l', c, r, hQ, k⟩ := run_loop (j := SC) (P := istep) N (ISB Km q N)
    (fun k l => k ≤ Nst ∧ l.length = N ∧
      rv l = fun i => tc N (bstate σI Wb W R q ((stepData σI R q)^[Nst - k] C0) k i))
    (fun l => l.length = N ∧
      rv l = fun i => tc N (bstate σI Wb W R q ((stepData σI R q)^[Nst] C0) 0 i))
    (fun k l h => h.2.1)
    (fun l ⟨_, _, h⟩ => by rw [h]; simp only [hSC, Nat.cast_zero, tc_zero'])
    (fun k l ⟨hk, hlen, h⟩ hz => by
      refine ⟨hlen, ?_⟩
      have hk0 : k = 0 := by
        by_contra hne
        simp only [h, hSC] at hz
        have : (k : ℕ) < 2 ^ N := lt_of_le_of_lt hk hNst
        rw [tc_nat N k this] at hz
        exact hne hz
      subst hk0
      rw [h, Nat.sub_zero])
    (fun k l ⟨hk, hlen, h⟩ _ => by
      have hj : Nst - (k + 1) < Nst := by omega
      obtain ⟨l2, c2, r2, n2, v2, k2⟩ := run_istep Wb W R q M Mb Km Ev N σI _ (k + 1) (by omega)
        hB hN (hbd _ hj) l hlen h
      refine ⟨l2, c2, r2, k2, by omega, n2, ?_⟩
      rw [v2, show Nst - k = Nst - (k + 1) + 1 by omega, Function.iterate_succ_apply',
        Nat.add_sub_cancel])
    Nst l ⟨le_rfl, hl, by rw [Nat.sub_self, Function.iterate_zero_apply]; exact hr⟩
  exact ⟨l', c, r, hQ.1, hQ.2, k⟩

end PVNP.Discrete.SweepReg.Ev
