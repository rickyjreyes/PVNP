import PVNP.EvalOrder

/-!
# One integration step on the TM: the Taylor sum and the rounding

After the level loop (`EvalOrder.run_levels`) the series registers hold the packed integer Taylor
coefficients of orders `≤ q`. One Taylor step of size `h` with `h/B = 1/D` and rounding to the
grid of the data is computed by two loops:

* `kv_blocks`, `kv_block_read`: the base-`2^{W_b W²}` digit `j` of `kv + excess` is the Kronecker
  value of the order-`j` coefficients plus the block excess, so a block of `W²` words is read by
  one word read of width `W_b W²`.
* `hbody`, `run_hloop`: the packed Horner sum `S := S·D + block_j` over the orders `j ≤ q`.
* `rbody`, `run_rloop`: for every mode, the Horner word is read, divided by `D^q` with rounding
  (`⌊(S + Z D^q + ⌊D^q/2⌋)/D^q⌋ − Z`), and written at order `0` into the accumulators of the new
  data and of its conjugate reflection.
-/

namespace PVNP.Eval

open Finset PVNP.Torus

theorem ex_zero_add (W s n : ℕ) (k : Z2) : ex W s n k = n * (W * W) + ex W s 0 k := by
  unfold ex; ring

/-- **Blocks of a Kronecker value**: the order-`n` coefficients form the base-`X^{W²}` digit `n`. -/
theorem kv_blocks {R' : Type*} [CommRing R'] (X W s q : ℕ) (f : ℕ → Z2 → R') :
    kv X W s q f = ∑ n ∈ range (q + 1), ((X : R') ^ (W * W)) ^ n * kv X W s 0 (fun _ k => f n k) := by
  unfold kv
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_range_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ex_zero_add W s n k, pow_add, ← pow_mul]; ring

theorem excess_blocks (X B : ℕ) : ∀ Mb, excess X (Mb * B) =
    ∑ n ∈ range Mb, (X ^ B) ^ n * excess X B
  | 0 => by simp [excess]
  | Mb + 1 => by
    rw [Finset.sum_range_succ, ← excess_blocks X B Mb, show (Mb + 1) * B = Mb * B + B by ring]
    unfold excess
    rw [Finset.sum_range_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [pow_add, ← pow_mul, mul_comm B Mb]; ring

theorem excess_lt (X M : ℕ) (hX : 1 ≤ X) : excess X M < X ^ M := by
  unfold excess
  exact digits_sum_lt X (fun _ => X / 2) (fun _ => Nat.div_lt_self (by omega) (by norm_num)) M

/-- **Reading a block.** With `W_b' = W_b W²` and `M_b` blocks of excess, the base-`2^{W_b'}`
digit `j` of `kv + excess` is the Kronecker value of the order-`j` coefficients plus the block
excess. -/
theorem kv_block_read (Wb W s q Mb : ℕ) (f : ℕ → Z2 → ℤ) (hW : 2 * s + 1 ≤ W) (hq : q < Mb)
    (hb : ∀ n ≤ q, ∀ k ∈ box s, -((2 ^ Wb / 2 : ℕ) : ℤ) ≤ f n k ∧
      f n k < ((2 ^ Wb - 2 ^ Wb / 2 : ℕ) : ℤ)) :
    0 ≤ kv (2 ^ Wb) W s q f + (excess (2 ^ Wb) (Mb * (W * W)) : ℤ) ∧
      kv (2 ^ Wb) W s q f + (excess (2 ^ Wb) (Mb * (W * W)) : ℤ) < (2 ^ (Wb * (W * W))) ^ Mb ∧
      ∀ j ≤ q, (((kv (2 ^ Wb) W s q f + (excess (2 ^ Wb) (Mb * (W * W)) : ℤ)).toNat /
        2 ^ (j * (Wb * (W * W))) % 2 ^ (Wb * (W * W)) : ℕ) : ℤ) =
          kv (2 ^ Wb) W s 0 (fun _ k => f j k) + (excess (2 ^ Wb) (W * W) : ℤ) := by
  set X := 2 ^ Wb with hXdef
  set Y := 2 ^ (Wb * (W * W)) with hYdef
  have hXY : Y = X ^ (W * W) := by rw [hYdef, hXdef, pow_mul]
  have hX1 : 1 ≤ X := Nat.one_le_two_pow
  -- the digits
  have hblk : ∀ n ≤ q, 0 ≤ kv X W s 0 (fun _ k => f n k) + (excess X (W * W) : ℤ) ∧
      kv X W s 0 (fun _ k => f n k) + (excess X (W * W) : ℤ) < (Y : ℤ) := by
    intro n hn
    have h := kv_read Wb W s 0 (W * W) (fun _ k => f n k) hW (by omega)
      (fun i hi k hk => hb n hn k hk)
    refine ⟨h.1, ?_⟩
    rw [hXY]; push_cast; exact_mod_cast h.2.1
  let d : ℕ → ℕ := fun n => if n ≤ q then (kv X W s 0 (fun _ k => f n k) +
    (excess X (W * W) : ℤ)).toNat else excess X (W * W)
  have hd : ∀ n, d n < Y := by
    intro n
    by_cases hn : n ≤ q
    · simp only [d, if_pos hn]
      have := hblk n hn
      have : ((kv X W s 0 (fun _ k => f n k) + (excess X (W * W) : ℤ)).toNat : ℤ) < Y := by
        rw [Int.toNat_of_nonneg this.1]; exact this.2
      exact_mod_cast this
    · simp only [d, if_neg hn]; rw [hXY]; exact excess_lt X _ hX1
  have hsum : kv X W s q f + (excess X (Mb * (W * W)) : ℤ) =
      ((∑ n ∈ range Mb, d n * Y ^ n : ℕ) : ℤ) := by
    have e1 : (∑ n ∈ range Mb, d n * Y ^ n) = ∑ n ∈ range (q + 1), d n * Y ^ n +
        ∑ n ∈ Ico (q + 1) Mb, d n * Y ^ n := (Finset.sum_range_add_sum_Ico _ (by omega)).symm
    have e2 : excess X (Mb * (W * W)) = ∑ n ∈ range (q + 1), (X ^ (W * W)) ^ n * excess X (W * W) +
        ∑ n ∈ Ico (q + 1) Mb, (X ^ (W * W)) ^ n * excess X (W * W) := by
      rw [excess_blocks]; exact (Finset.sum_range_add_sum_Ico _ (by omega)).symm
    rw [kv_blocks, e2, e1]
    push_cast
    rw [← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hn' : n ≤ q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
      simp only [d, if_pos hn']
      rw [Int.toNat_of_nonneg (hblk n hn').1, hXY]; push_cast; ring
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hn' : ¬ n ≤ q := by have := (Finset.mem_Ico.1 hn).1; omega
      simp only [d, if_neg hn', hXY]; push_cast; ring
  rw [hsum]
  refine ⟨by positivity, by exact_mod_cast digits_sum_lt Y d hd Mb, fun j hj => ?_⟩
  rw [Int.toNat_natCast, show 2 ^ (j * (Wb * (W * W))) = Y ^ j by rw [hYdef, ← pow_mul, mul_comm],
    digit_sum Y d hd j Mb (by omega)]
  simp only [d, if_pos hj]
  exact Int.toNat_of_nonneg (hblk j hj).1

end PVNP.Eval

namespace PVNP.Discrete.SweepReg.Ev

open PVNP.Discrete PVNP.Discrete.Sweep PVNP.Discrete.SweepArith PVNP.Discrete.SweepReg RProg

abbrev SR : Fin KK := 77
abbrev SI : Fin KK := 78
abbrev POS : Fin KK := 79
abbrev IC : Fin KK := 80
abbrev HD : Fin KK := 81
abbrev CBK : Fin KK := 82
abbrev WBB : Fin KK := 83
abbrev MSB : Fin KK := 84
abbrev HLB : Fin KK := 85
abbrev QP1 : Fin KK := 86
abbrev HDQ : Fin KK := 87
abbrev OFF : Fin KK := 88
abbrev ZQ : Fin KK := 89
abbrev YT : Fin KK := 90
abbrev YT2 : Fin KK := 91

/-- **One order of the packed Horner sum.** -/
def hbody : RProg KK :=
  .seq (crd TR CR EX POS S1 MSB HLB O1) <|
  .seq (.prim (.add TR TR CBK)) <|
  .seq (crd TI CI EX POS S1 MSB HLB O1) <|
  .seq (.prim (.add TI TI CBK)) <|
  .seq (cmul SR SR HD S1 S2 S3) <|
  .seq (.prim (.add SR SR TR)) <|
  .seq (cmul SI SI HD S1 S2 S3) <|
  .seq (.prim (.add SI SI TI)) <|
  .seq (.prim (.add POS POS WBB)) <|
  .seq (.prim (.sub IC IC O1)) <|
  .seq (clr TR) <|
  (clr TI)

/-- The effect of one order of the Horner sum (block width `Wb`). -/
def FHB (Wb : ℕ) (σ : Fin KK → ℤ) : Fin KK → ℤ :=
  fClr TI (fClr TR (fSub IC IC O1 (fAdd POS POS WBB (fAdd SI SI TI (fMul SI SI HD (fAdd SR SR TR (fMul SR SR HD (fAdd TI TI CBK (fCrd Wb TI CI EX POS (fAdd TR TR CBK (fCrd Wb TR CR EX POS (σ))))))))))))

/-- One block of the packed Horner sum: the base-`2^{W_b'}` digit of `V + E` at block `j`, minus
the half and plus the block correction. -/
def hblk (σ0 : Fin KK → ℤ) (Wbb : ℕ) (V : Fin KK) (j : ℕ) : ℤ :=
  (((σ0 V + σ0 EX).toNat / 2 ^ (j * Wbb) % 2 ^ Wbb : ℕ) : ℤ) - ((2 ^ Wbb / 2 : ℕ) : ℤ) + σ0 CBK

/-- The Horner accumulator `Σ_{n<j} blk_n D^{j-1-n}`. -/
def hacc (σ0 : Fin KK → ℤ) (Wbb : ℕ) (V : Fin KK) : ℕ → ℤ
  | 0 => 0
  | j + 1 => hacc σ0 Wbb V j * σ0 HD + hblk σ0 Wbb V j

/-- The Horner state after `j` orders. -/
def hstate (σ0 : Fin KK → ℤ) (Wbb Q j : ℕ) (a b : ℤ) : Fin KK → ℤ :=
  Function.update (Function.update (Function.update (Function.update σ0 SR a) SI b) POS
    ((j * Wbb : ℕ) : ℤ)) IC ((Q - j : ℕ) : ℤ)

set_option maxHeartbeats 4000000 in
theorem hstep (Wbb Q j : ℕ) (σ0 : Fin KK → ℤ) (a b : ℤ) (hj : j < Q) (hO1 : σ0 O1 = 1)
    (hWBB : σ0 WBB = Wbb) (hTR : σ0 TR = 0) (hTI : σ0 TI = 0) :
    FHB Wbb (hstate σ0 Wbb Q j a b) = hstate σ0 Wbb Q (j + 1)
      (a * σ0 HD + hblk σ0 Wbb CR j) (b * σ0 HD + hblk σ0 Wbb CI j) := by
  funext m
  by_cases hm : m ∈ [SR, SI, POS, IC, TR, TI]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp +decide only [FHB, hstate, hblk, fClr, fSub, fAdd, fMul, fCrd,
      Function.update_apply, hO1, hWBB, hTR, hTI, if_true, if_false, Int.toNat_natCast]
    all_goals push_cast; first | omega | ring
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
    obtain ⟨g0, g1, g2, g3, g4, g5⟩ := hm
    simp only [FHB, hstate, fClr, fSub, fAdd, fMul, fCrd, Function.update_apply, g0, g1, g2, g3, g4, g5, if_false]

/-- The cost bound of one order of the Horner sum. -/
def HBc (N : ℕ) : ℕ := 2 * (7 * (2 * N + 2) + N * (3 * (2 * N + 2))) + 2 * mulCost N +
  8 * (2 * N + 2)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 8000000 in
/-- **The packed Horner loop.** From zero accumulators, block position `0` and counter `Q`, the
loop over the blocks `j < Q` of the packed series ends with the Horner sums of the blocks. -/
theorem run_hloop (Wbb Mb Q Ev N : ℕ) (σ0 : Fin KK → ℤ) (hO1 : σ0 O1 = 1) (hEX : σ0 EX = Ev)
    (hWBB : σ0 WBB = Wbb) (hMSB : σ0 MSB = ((2 ^ Wbb - 1 : ℕ) : ℤ))
    (hHLB : σ0 HLB = ((2 ^ Wbb / 2 : ℕ) : ℤ)) (hS1 : σ0 S1 = 0) (hS2 : σ0 S2 = 0)
    (hS3 : σ0 S3 = 0) (hTR : σ0 TR = 0) (hTI : σ0 TI = 0) (hSR : σ0 SR = 0) (hSI : σ0 SI = 0)
    (hPOS : σ0 POS = 0) (hIC : σ0 IC = Q) (hQ : Q ≤ Mb) (h1N : 1 ≤ N) (hWbN : Wbb ≤ N)
    (hMN : (2 ^ Wbb) ^ Mb ≤ 2 ^ N) (hEvN : Ev < 2 ^ N) (hQN : (Q : ℤ) < 2 ^ N)
    (hCR : 0 ≤ σ0 CR + Ev ∧ σ0 CR + Ev < (2 ^ Wbb) ^ Mb)
    (hCI : 0 ≤ σ0 CI + Ev ∧ σ0 CI + Ev < (2 ^ Wbb) ^ Mb)
    (l : List (RC KK)) (hl : l.length = N) (hr : rv l = fun i => tc N (σ0 i)) :
    ∃ l' c, Run (.loop IC hbody) l l' c ∧ l'.length = N ∧
      rv l' = (fun i => tc N (hstate σ0 Wbb Q Q (hacc σ0 Wbb CR Q) (hacc σ0 Wbb CI Q) i)) ∧
      c ≤ Q * (2 * N + 2 + HBc N) + (2 * N + 2) := by
  have hB : ASpec hbody _ (FHB Wbb) _ := (aspec_crd (t := TR) (V := CR) (E := EX) (e := POS) (c := S1) (mask := MSB) (half := HLB) (o := O1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) Wbb Mb).seq <|
    (aspec_add TR TR CBK).seq <|
    (aspec_crd (t := TI) (V := CI) (E := EX) (e := POS) (c := S1) (mask := MSB) (half := HLB) (o := O1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) Wbb Mb).seq <|
    (aspec_add TI TI CBK).seq <|
    (aspec_mul (p := SR) (a := SR) (b := HD) (x := S1) (y := S2) (t := S3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).seq <|
    (aspec_add SR SR TR).seq <|
    (aspec_mul (p := SI) (a := SI) (b := HD) (x := S1) (y := S2) (t := S3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).seq <|
    (aspec_add SI SI TI).seq <|
    (aspec_add POS POS WBB).seq <|
    (aspec_sub IC IC O1).seq <|
    (aspec_clr TR).seq <|
    (aspec_clr TI)
  set Inv : ℕ → (Fin KK → ℤ) → Prop := fun k σ => k ≤ Q ∧
    σ = hstate σ0 Wbb Q (Q - k) (hacc σ0 Wbb CR (Q - k)) (hacc σ0 Wbb CI (Q - k)) with hInv
  have hj : ∀ k σ, Inv k σ → σ IC = k ∧ (k : ℤ) < 2 ^ N := by
    rintro k σ ⟨hk, rfl⟩
    refine ⟨?_, ?_⟩
    · simp +decide only [hstate, Function.update_apply, if_true, if_false]
      rw [Nat.sub_sub_self hk]
    · have : (k : ℤ) ≤ Q := by exact_mod_cast hk
      omega
  have h0 : σ0 = hstate σ0 Wbb Q 0 (hacc σ0 Wbb CR 0) (hacc σ0 Wbb CI 0) := by
    funext m
    simp only [hstate, hacc, Function.update_apply, Nat.zero_mul, Nat.sub_zero, Nat.cast_zero]
    split_ifs with e1 e2 e3 e4 <;> subst_vars <;> simp_all
  obtain ⟨l', c, r, n, v, ⟨-, hfin⟩, k⟩ := aspec_loop hB N (HBc N) Inv hj (by
      rintro k σ ⟨hk, rfl⟩
      have hjQ : Q - (k + 1) < Q := by omega
      have hjk : Q - k = Q - (k + 1) + 1 := by omega
      generalize Q - (k + 1) = j at hjQ hjk ⊢
      refine ⟨?_, ?_, ?_⟩
      · simp +decide only [pT, pMul, pCrd, hstate, fClr, fSub, fAdd, fMul, fCrd,
          Function.update_apply, if_true, if_false, hO1, hEX, hWBB, hMSB, hHLB, hS1, hS2, hS3,
          hTR, hTI, true_and, and_true]
        refine ⟨⟨hWbN, hMN, h1N, by positivity, by exact_mod_cast hEvN, hCR.1, hCR.2,
          ⟨j, by omega, by push_cast; ring⟩⟩, ⟨hWbN, hMN, h1N, by positivity,
          by exact_mod_cast hEvN, hCI.1, hCI.2, ⟨j, by omega, by push_cast; ring⟩⟩⟩
      · simp only [cP, cMul, cCrd, HBc]
        exact le_of_eq (by ring)
      · refine ⟨by omega, ?_⟩
        rw [hstep Wbb Q j σ0 _ _ hjQ hO1 hWBB hTR hTI, hjk]
        rfl)
    Q l σ0 hl hr ⟨le_rfl, by rw [Nat.sub_self]; exact h0⟩
  refine ⟨l', c, r, n, ?_, k⟩
  rw [v, hfin, Nat.sub_zero]

/-- **One mode of the rounding loop.** -/
def rbody : RProg KK :=
  .seq (cdiv I2 I1 PP R2 S1 S2 S3 S4 O1) <|
  .seq (cmul P0 W1 I2 S1 S2 S3) <|
  .seq (.prim (.add P0 P0 I1)) <|
  .seq (cmul P0 WB P0 S1 S2 S3) <|
  .seq (.prim (.sub BV D2B P0)) <|
  .seq (crd WCR SR EX P0 S1 MSK HLF O1) <|
  .seq (crd WCI SI EX P0 S1 MSK HLF O1) <|
  .seq (.prim (.add TR WCR OFF)) <|
  .seq (cdiv XT REM TR HDQ S1 S2 S3 S4 O1) <|
  .seq (clr REM) <|
  .seq (.prim (.sub XT XT ZQ)) <|
  .seq (.prim (.add TI WCI OFF)) <|
  .seq (cdiv YT REM TI HDQ S1 S2 S3 S4 O1) <|
  .seq (clr REM) <|
  .seq (.prim (.sub YT YT ZQ)) <|
  .seq (cwr NR XT P0 S1 S2 O1) <|
  .seq (cwr NI YT P0 S1 S2 O1) <|
  .seq (cwr VR XT BV S1 S2 O1) <|
  .seq (.prim (.sub YT2 ZR YT)) <|
  .seq (cwr VI YT2 BV S1 S2 O1) <|
  .seq (.prim (.add PP PP O1)) <|
  .seq (.prim (.sub CNT CNT O1)) <|
  .seq (clr I1) <|
  .seq (clr I2) <|
  .seq (clr P0) <|
  .seq (clr BV) <|
  .seq (clr WCR) <|
  .seq (clr WCI) <|
  .seq (clr TR) <|
  .seq (clr TI) <|
  .seq (clr XT) <|
  .seq (clr YT) <|
  (clr YT2)

/-- The effect of one mode of the rounding loop. -/
def FRB (Wb : ℕ) (σ : Fin KK → ℤ) : Fin KK → ℤ :=
  fClr YT2 (fClr YT (fClr XT (fClr TI (fClr TR (fClr WCI (fClr WCR (fClr BV (fClr P0 (fClr I2 (fClr I1 (fSub CNT CNT O1 (fAdd PP PP O1 (fCwr VI YT2 BV (fSub YT2 ZR YT (fCwr VR XT BV (fCwr NI YT P0 (fCwr NR XT P0 (fSub YT YT ZQ (fClr REM (fCdiv YT REM TI HDQ (fAdd TI WCI OFF (fSub XT XT ZQ (fClr REM (fCdiv XT REM TR HDQ (fAdd TR WCR OFF (fCrd Wb WCI SI EX P0 (fCrd Wb WCR SR EX P0 (fSub BV D2B P0 (fMul P0 WB P0 (fAdd P0 P0 I1 (fMul P0 W1 I2 (fCdiv I2 I1 PP R2 (σ)))))))))))))))))))))))))))))))))

section
variable (σ0 : Fin KK → ℤ) (Wb W R Ev : ℕ)

/-- The position of mode `j` at order `0`, and of its reflection. -/
def rBV (j : ℕ) : ℤ := ((Wb * (2 * R * (1 + W)) : ℕ) : ℤ) - mPos Wb W R j
/-- The rounded real and imaginary parts written for mode `j`. -/
def rX (j : ℕ) : ℤ := (mRd σ0 Wb Ev SR (mPos Wb W R j) + σ0 OFF) / σ0 HDQ - σ0 ZQ
def rY (j : ℕ) : ℤ := (mRd σ0 Wb Ev SI (mPos Wb W R j) + σ0 OFF) / σ0 HDQ - σ0 ZQ

end

set_option maxHeartbeats 4000000 in
theorem rstep (Wb W R Km Ev j : ℕ) (σ0 : Fin KK → ℤ) (a b c d : ℤ) (hj : j < Km)
    (hO1 : σ0 O1 = 1) (hEX : σ0 EX = Ev) (hZR : σ0 ZR = 0) (hWB : σ0 WB = Wb) (hW1 : σ0 W1 = W)
    (hR2 : σ0 R2 = ((2 * R + 1 : ℕ) : ℤ)) (hD2B : σ0 D2B = ((Wb * (2 * R * (1 + W)) : ℕ) : ℤ))
    (hI1 : σ0 I1 = 0) (hI2 : σ0 I2 = 0) (hP0 : σ0 P0 = 0) (hBV : σ0 BV = 0) (hWCR : σ0 WCR = 0) (hWCI : σ0 WCI = 0) (hTR : σ0 TR = 0) (hTI : σ0 TI = 0) (hXT : σ0 XT = 0) (hYT : σ0 YT = 0) (hYT2 : σ0 YT2 = 0) (hREM : σ0 REM = 0) :
    FRB Wb (mstate σ0 Km j a b c d) = mstate σ0 Km (j + 1)
      (a + rX σ0 Wb W R Ev j * 2 ^ (mPos Wb W R j).toNat)
      (b + rY σ0 Wb W R Ev j * 2 ^ (mPos Wb W R j).toNat)
      (c + rX σ0 Wb W R Ev j * 2 ^ (rBV Wb W R j).toNat)
      (d + (0 - rY σ0 Wb W R Ev j) * 2 ^ (rBV Wb W R j).toNat) := by
  funext m
  by_cases hm : m ∈ [PP, CNT, NR, NI, VR, VI, I1, I2, P0, BV, WCR, WCI, TR, TI, XT, YT, YT2, REM]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp +decide only [FRB, mstate, fClr, fSub, fAdd, fMul, fCrd, fCwr, fCdiv,
      Function.update_apply, hO1, hEX, hZR, hWB, hW1, hR2, hD2B, hI1, hI2, hP0, hBV, hWCR, hWCI, hTR, hTI, hXT, hYT, hYT2, hREM, rX, rY, rBV, mRd, mPos,
      mI1, mI2, if_true, if_false]
    all_goals push_cast; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
    obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17⟩ := hm
    simp only [FRB, mstate, fClr, fSub, fAdd, fMul, fCrd, fCwr, fCdiv, Function.update_apply, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17,
      if_false]

theorem W_bound2' {R W : ℕ} (hW : 2 * R + 1 ≤ W) : 2 * R * (1 + W) < W * W := by nlinarith

def rNR (σ0 : Fin KK → ℤ) (Wb W R Ev j : ℕ) : ℤ :=
  ∑ p ∈ Finset.range j, rX σ0 Wb W R Ev p * 2 ^ (mPos Wb W R p).toNat
def rNI (σ0 : Fin KK → ℤ) (Wb W R Ev j : ℕ) : ℤ :=
  ∑ p ∈ Finset.range j, rY σ0 Wb W R Ev p * 2 ^ (mPos Wb W R p).toNat
def rVR (σ0 : Fin KK → ℤ) (Wb W R Ev j : ℕ) : ℤ :=
  ∑ p ∈ Finset.range j, rX σ0 Wb W R Ev p * 2 ^ (rBV Wb W R p).toNat
def rVI (σ0 : Fin KK → ℤ) (Wb W R Ev j : ℕ) : ℤ :=
  ∑ p ∈ Finset.range j, (0 - rY σ0 Wb W R Ev p) * 2 ^ (rBV Wb W R p).toNat

/-- The cost bound of one mode of the rounding loop. -/
def RBc (N : ℕ) : ℕ :=
  3 * (16 * (N + 1) * (2 * N + 2) + 4 * (2 * N + 2)) + 2 * mulCost N +
    2 * (7 * (2 * N + 2) + N * (3 * (2 * N + 2))) + 4 * (6 * (2 * N + 2) + N * (3 * (2 * N + 2))) +
    22 * (2 * N + 2)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 8000000 in
/-- **The rounding loop.** For every mode of the box, the Horner sums of the mode are read from
`SR, SI`, divided by `D^q` with rounding, and written at order `0` into the accumulators of the
new data and of its conjugate reflection. -/
theorem run_rloop (Wb W R M Km Ev N : ℕ) (σ0 : Fin KK → ℤ) (hKm : Km = (2 * R + 1) * (2 * R + 1))
    (hO1 : σ0 O1 = 1) (hEX : σ0 EX = Ev) (hZR : σ0 ZR = 0) (hWB : σ0 WB = Wb) (hW1 : σ0 W1 = W)
    (hR2 : σ0 R2 = ((2 * R + 1 : ℕ) : ℤ)) (hD2B : σ0 D2B = ((Wb * (2 * R * (1 + W)) : ℕ) : ℤ))
    (hMSK : σ0 MSK = ((2 ^ Wb - 1 : ℕ) : ℤ)) (hHLF : σ0 HLF = ((2 ^ Wb / 2 : ℕ) : ℤ))
    (hS1 : σ0 S1 = 0) (hS2 : σ0 S2 = 0) (hS3 : σ0 S3 = 0) (hS4 : σ0 S4 = 0)
    (hI1 : σ0 I1 = 0) (hI2 : σ0 I2 = 0) (hP0 : σ0 P0 = 0) (hBV : σ0 BV = 0) (hWCR : σ0 WCR = 0) (hWCI : σ0 WCI = 0) (hTR : σ0 TR = 0) (hTI : σ0 TI = 0) (hXT : σ0 XT = 0) (hYT : σ0 YT = 0) (hYT2 : σ0 YT2 = 0) (hREM : σ0 REM = 0) (hPP : σ0 PP = 0) (hCNT : σ0 CNT = Km) (hNR : σ0 NR = 0) (hNI : σ0 NI = 0)
    (hVR : σ0 VR = 0) (hVI : σ0 VI = 0)
    (h1N : 1 ≤ N) (hWbN : Wb ≤ N) (hMN : (2 ^ Wb) ^ M ≤ 2 ^ N) (hKmN : 2 * Km < 2 ^ N)
    (hEvN : Ev < 2 ^ N) (hWR : 2 * R + 1 ≤ W) (hWM : W * W ≤ M)
    (hDN : Wb * (2 * R * (1 + W)) ≤ N)
    (hSR : 0 ≤ σ0 SR + Ev ∧ σ0 SR + Ev < (2 ^ Wb) ^ M)
    (hSI : 0 ≤ σ0 SI + Ev ∧ σ0 SI + Ev < (2 ^ Wb) ^ M)
    (hHDQ : 1 ≤ σ0 HDQ ∧ σ0 HDQ < 2 ^ N)
    (hOFF1 : ((2 ^ Wb / 2 : ℕ) : ℤ) ≤ σ0 OFF) (hOFF2 : 2 * ((2 : ℤ) ^ Wb + σ0 OFF) < 2 ^ N)
    (l : List (RC KK)) (hl : l.length = N) (hr : rv l = fun i => tc N (σ0 i)) :
    ∃ l' c, Run (.loop CNT rbody) l l' c ∧ l'.length = N ∧
      rv l' = (fun i => tc N (mstate σ0 Km Km (rNR σ0 Wb W R Ev Km) (rNI σ0 Wb W R Ev Km)
        (rVR σ0 Wb W R Ev Km) (rVI σ0 Wb W R Ev Km) i)) ∧
      c ≤ Km * (2 * N + 2 + RBc N) + (2 * N + 2) := by
  have hB : ASpec rbody _ (FRB Wb) _ := (aspec_cdiv (q := I2) (r := I1) (a := PP) (d := R2) (D := S1) (s := S2) (f := S3) (m := S4) (o := O1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).seq <|
    (aspec_mul (p := P0) (a := W1) (b := I2) (x := S1) (y := S2) (t := S3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).seq <|
    (aspec_add P0 P0 I1).seq <|
    (aspec_mul (p := P0) (a := WB) (b := P0) (x := S1) (y := S2) (t := S3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).seq <|
    (aspec_sub BV D2B P0).seq <|
    (aspec_crd (t := WCR) (V := SR) (E := EX) (e := P0) (c := S1) (mask := MSK) (half := HLF) (o := O1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) Wb M).seq <|
    (aspec_crd (t := WCI) (V := SI) (E := EX) (e := P0) (c := S1) (mask := MSK) (half := HLF) (o := O1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) Wb M).seq <|
    (aspec_add TR WCR OFF).seq <|
    (aspec_cdiv (q := XT) (r := REM) (a := TR) (d := HDQ) (D := S1) (s := S2) (f := S3) (m := S4) (o := O1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).seq <|
    (aspec_clr REM).seq <|
    (aspec_sub XT XT ZQ).seq <|
    (aspec_add TI WCI OFF).seq <|
    (aspec_cdiv (q := YT) (r := REM) (a := TI) (d := HDQ) (D := S1) (s := S2) (f := S3) (m := S4) (o := O1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).seq <|
    (aspec_clr REM).seq <|
    (aspec_sub YT YT ZQ).seq <|
    (aspec_cwr (O := NR) (w := XT) (e := P0) (t := S1) (c := S2) (o := O1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).seq <|
    (aspec_cwr (O := NI) (w := YT) (e := P0) (t := S1) (c := S2) (o := O1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).seq <|
    (aspec_cwr (O := VR) (w := XT) (e := BV) (t := S1) (c := S2) (o := O1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).seq <|
    (aspec_sub YT2 ZR YT).seq <|
    (aspec_cwr (O := VI) (w := YT2) (e := BV) (t := S1) (c := S2) (o := O1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).seq <|
    (aspec_add PP PP O1).seq <|
    (aspec_sub CNT CNT O1).seq <|
    (aspec_clr I1).seq <|
    (aspec_clr I2).seq <|
    (aspec_clr P0).seq <|
    (aspec_clr BV).seq <|
    (aspec_clr WCR).seq <|
    (aspec_clr WCI).seq <|
    (aspec_clr TR).seq <|
    (aspec_clr TI).seq <|
    (aspec_clr XT).seq <|
    (aspec_clr YT).seq <|
    (aspec_clr YT2)
  have hWMN : Wb * M ≤ N := by
    rw [← pow_mul] at hMN; exact (Nat.pow_le_pow_iff_right (by norm_num)).1 hMN
  have h0 : σ0 = mstate σ0 Km 0 0 0 0 0 := by
    funext m
    simp only [mstate, Function.update_apply]
    split_ifs with e1 e2 e3 e4 e5 e6 <;> subst_vars <;> simp_all
  have rdge : ∀ A : ℕ, 0 ≤ ((A % 2 ^ Wb : ℕ) : ℤ) - ((2 ^ Wb / 2 : ℕ) : ℤ) + σ0 OFF := fun A => by
    have : (0 : ℤ) ≤ ((A % 2 ^ Wb : ℕ) : ℤ) := by positivity
    linarith
  have rdlt : ∀ A : ℕ, 2 * (((A % 2 ^ Wb : ℕ) : ℤ) - ((2 ^ Wb / 2 : ℕ) : ℤ) + σ0 OFF) < 2 ^ N :=
    fun A => by
      have h1 : ((A % 2 ^ Wb : ℕ) : ℤ) < (2 : ℤ) ^ Wb := by
        exact_mod_cast Nat.mod_lt _ (by positivity)
      have h2 : (0 : ℤ) ≤ ((2 ^ Wb / 2 : ℕ) : ℤ) := by positivity
      linarith
  set Inv : ℕ → (Fin KK → ℤ) → Prop := fun k σ => k ≤ Km ∧ σ = mstate σ0 Km (Km - k)
    (rNR σ0 Wb W R Ev (Km - k)) (rNI σ0 Wb W R Ev (Km - k)) (rVR σ0 Wb W R Ev (Km - k))
    (rVI σ0 Wb W R Ev (Km - k)) with hInv
  have hj : ∀ k σ, Inv k σ → σ CNT = k ∧ (k : ℤ) < 2 ^ N := by
    rintro k σ ⟨hk, rfl⟩
    refine ⟨?_, ?_⟩
    · simp +decide only [mstate, Function.update_apply, if_true, if_false]
      rw [Nat.sub_sub_self hk]
    · have h1 : (k : ℤ) ≤ Km := by exact_mod_cast hk
      have h2 : (2 * Km : ℤ) < 2 ^ N := by exact_mod_cast hKmN
      omega
  obtain ⟨l', c, r, n, v, ⟨-, hfin⟩, k⟩ := aspec_loop hB N (RBc N) Inv hj (by
      rintro k σ ⟨hk, rfl⟩
      have hjK : Km - (k + 1) < Km := by omega
      have hjk : Km - k = Km - (k + 1) + 1 := by omega
      generalize Km - (k + 1) = j at hjK hjk ⊢
      refine ⟨?_, ?_, by omega, ?_⟩
      · simp +decide only [pT, pMul, pCrd, pCwr, pCdiv, mstate, fSub, fAdd, fMul, fCrd, fCwr,
          fCdiv, fClr, Function.update_apply, hO1, hEX, hZR, hWB, hW1, hR2, hD2B, hMSK, hHLF,
          hS1, hS2, hS3, hS4, hI1, hI2, hP0, hBV, hWCR, hWCI, hTR, hTI, hXT, hYT, hYT2, hREM, if_true, if_false, true_and, and_true, rdge, rdlt]
        have hR0 : 0 < 2 * R + 1 := by omega
        have ha : (j : ℤ) % ((2 * R + 1 : ℕ) : ℤ) = ((j % (2 * R + 1) : ℕ) : ℤ) := by
          push_cast; rfl
        have hb : (j : ℤ) / ((2 * R + 1 : ℕ) : ℤ) = ((j / (2 * R + 1) : ℕ) : ℤ) := by
          push_cast; rfl
        have hal : j % (2 * R + 1) ≤ 2 * R := by have := Nat.mod_lt j hR0; omega
        have hbl : j / (2 * R + 1) ≤ 2 * R := by
          have : j / (2 * R + 1) < 2 * R + 1 := by
            rw [Nat.div_lt_iff_lt_mul hR0]; rw [hKm] at hjK; exact hjK
          omega
        rw [ha, hb]
        generalize j % (2 * R + 1) = a at hal ⊢
        generalize j / (2 * R + 1) = b at hbl ⊢
        have hWb : W * b + a ≤ 2 * R * (1 + W) := by
          have h1 := Nat.mul_le_mul_left W hbl
          have h2 : W * (2 * R) + 2 * R = 2 * R * (1 + W) := by ring
          omega
        have hm1 : W * b + a < M := by
          have := W_bound2' (R := R) (W := W) hWR
          omega
        have hp1 : Wb * (W * b + a) ≤ N :=
          (Nat.mul_le_mul_left _ hWb).trans hDN
        have hp2 : Wb * (2 * R * (1 + W) - (W * b + a)) ≤ N :=
          (Nat.mul_le_mul_left _ (by omega)).trans hDN
        have pe : (Wb : ℤ) * ((W : ℤ) * (b : ℤ) + (a : ℤ)) = ((Wb * (W * b + a) : ℕ) : ℤ) := by
          push_cast; ring
        have ve : ((Wb * (2 * R * (1 + W)) : ℕ) : ℤ) - (Wb : ℤ) * ((W : ℤ) * (b : ℤ) + (a : ℤ)) =
            ((Wb * (2 * R * (1 + W) - (W * b + a)) : ℕ) : ℤ) := by
          push_cast [Nat.cast_sub hWb]; ring
        have hKmZ : (2 * (Km : ℤ)) < 2 ^ N := by exact_mod_cast hKmN
        have hjZ : (j : ℤ) < Km := by exact_mod_cast hjK
        have hRK : 2 * R + 1 ≤ Km := by rw [hKm]; exact Nat.le_mul_of_pos_right _ hR0
        have hRKZ : ((2 * R + 1 : ℕ) : ℤ) ≤ Km := by exact_mod_cast hRK
        refine ⟨⟨h1N, by omega, by omega, by omega, by omega⟩,
          ⟨hWbN, hMN, h1N, by positivity, by exact_mod_cast hEvN, hSR.1, hSR.2,
            ⟨W * b + a, hm1, by push_cast; ring⟩⟩,
          ⟨hWbN, hMN, h1N, by positivity, by exact_mod_cast hEvN, hSI.1, hSI.2,
            ⟨W * b + a, hm1, by push_cast; ring⟩⟩,
          ⟨h1N, hHDQ.1, hHDQ.2⟩, ⟨h1N, hHDQ.1, hHDQ.2⟩,
          ⟨h1N, by rw [pe]; positivity, by rw [pe]; exact_mod_cast hp1⟩,
          ⟨h1N, by rw [pe]; positivity, by rw [pe]; exact_mod_cast hp1⟩,
          ⟨h1N, by rw [ve]; positivity, by rw [ve]; exact_mod_cast hp2⟩,
          ⟨h1N, by rw [ve]; positivity, by rw [ve]; exact_mod_cast hp2⟩⟩
      · simp only [cP, cMul, cCrd, cCwr, cCdiv, RBc]
        exact le_of_eq (by ring)
      · rw [rstep Wb W R Km Ev j σ0 _ _ _ _ hjK hO1 hEX hZR hWB hW1 hR2 hD2B hI1 hI2 hP0 hBV hWCR hWCI hTR hTI hXT hYT hYT2 hREM, hjk]
        simp only [rNR, rNI, rVR, rVI, Finset.sum_range_succ])
    Km l σ0 hl hr ⟨le_rfl, by
      rw [Nat.sub_self]; simp only [rNR, rNI, rVR, rVI, Finset.range_zero, Finset.sum_empty]
      exact h0⟩
  refine ⟨l', c, r, n, ?_, k⟩
  rw [v, hfin, Nat.sub_zero]

end PVNP.Discrete.SweepReg.Ev
