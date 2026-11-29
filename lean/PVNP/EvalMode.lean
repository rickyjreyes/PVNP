import PVNP.EvalSpec
import PVNP.EvalLevel

/-!
# One order of the integer Taylor recurrence: the mode loop

* `kv_read`: the base-`2^{W_b}` digit of `kv + excess` at the exponent of `(n, k)`, minus
  `⌊2^{W_b}/2⌋`, is the coefficient (from `EvalKron.kv_decode`).
* `kv_level_products`: the values written by the products program of one order are the
  Kronecker values of `ξ Q − ν C` at offset `5R` (cubic product shifted by `EvalKron.kv_offset`).
* `aspec_lprod`: the products program on integer register files.
* `mbody`, `run_mloop`: the loop over the `(2R+1)²` modes of the box. One iteration reads the
  words of the order-`n` coefficient and of the products, forms `T = μ W_d(k) C + G`, and adds
  `−i T` at the exponents of `(n+1, k)` (series) and `(n+1, −k)` (conjugate reflection) to four
  accumulators. `mstep` is one iteration; `run_mloop` the whole loop, with exact cost.
* `mode_words`: the words formed for the counter `j` are the real and imaginary parts of the
  integer coefficient `gco (n+1)` at the mode of `j`.
-/

namespace PVNP.Eval

open Finset PVNP.Torus

/-- Kronecker values depend only on the values on the support box. -/
theorem kv_congr' {R' : Type*} [CommRing R'] (X W s q : ℕ) {f g : ℕ → Z2 → R'}
    (h : ∀ n ≤ q, ∀ k ∈ box s, f n k = g n k) : kv X W s q f = kv X W s q g := by
  unfold kv
  exact Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun k hk => by
    rw [h n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)) k hk]

/-- **Reading a packed word.** With `X = 2^{W_b}`, the base-`X` digit of `kv + excess` at the
exponent of `(n, k)`, minus `⌊X/2⌋`, is the coefficient `f(n, k)`. -/
theorem kv_read (Wb W s q M : ℕ) (f : ℕ → Z2 → ℤ) (hW : 2 * s + 1 ≤ W)
    (hM : (q + 1) * (W * W) ≤ M)
    (hb : ∀ n ≤ q, ∀ k ∈ box s, -((2 ^ Wb / 2 : ℕ) : ℤ) ≤ f n k ∧
      f n k < ((2 ^ Wb - 2 ^ Wb / 2 : ℕ) : ℤ)) :
    0 ≤ kv (2 ^ Wb) W s q f + (excess (2 ^ Wb) M : ℤ) ∧
      kv (2 ^ Wb) W s q f + (excess (2 ^ Wb) M : ℤ) < (2 ^ Wb) ^ M ∧
      ∀ n ≤ q, ∀ k ∈ box s, ((((kv (2 ^ Wb) W s q f + (excess (2 ^ Wb) M : ℤ)).toNat /
        2 ^ (Wb * ex W s n k) % 2 ^ Wb : ℕ) : ℤ) - ((2 ^ Wb / 2 : ℕ) : ℤ)) = f n k := by
  set g : ℕ → Z2 → ℤ := fun n k => if n ≤ q ∧ k ∈ box s then f n k else 0 with hg
  have hkv : kv (2 ^ Wb) W s q f = kv (2 ^ Wb) W s q g :=
    kv_congr' _ _ _ _ fun n hn k hk => by simp [hg, hn, hk]
  have hX : 1 ≤ 2 ^ Wb := Nat.one_le_two_pow
  have hhalf : 2 ^ Wb / 2 < 2 ^ Wb := Nat.div_lt_self (by omega) (by norm_num)
  obtain ⟨w, hw, hsum, hdig⟩ := kv_decode (2 ^ Wb) W s q M (f := g) hW hM (fun n k => by
    by_cases h : n ≤ q ∧ k ∈ box s
    · simp only [hg, if_pos h]; exact hb n h.1 k h.2
    · simp only [hg, if_neg h]
      exact ⟨neg_nonpos.2 (by positivity), by exact_mod_cast (by omega : 0 < 2 ^ Wb - 2 ^ Wb / 2)⟩)
  rw [hkv, hsum]
  have hlt := digits_sum_lt (2 ^ Wb) w hw M
  refine ⟨by positivity, by exact_mod_cast hlt, fun n hn k hk => ?_⟩
  rw [Int.toNat_natCast, pow_mul,
    digit_sum (2 ^ Wb) w hw _ M (lt_of_lt_of_le (ex_lt hk hW hn) hM), hdig n hn k hk]
  simp [hg, hn, hk]

/-! ### Supports of the integer recurrence -/

theorem gco_zero (R : ℕ) (Wd : Z2 → ℤ) (μ ν ξ : ℕ → ℤ) (C0 : Z2 → GaussianInt) :
    gco R Wd μ ν ξ C0 0 = C0 := by
  funext k; show (if (0 : ℕ) = 0 then C0 k else 0) = C0 k; rw [if_pos rfl]

theorem gco_boxSupp (R : ℕ) (Wd : Z2 → ℤ) (μ ν ξ : ℕ → ℤ) (C0 : Z2 → GaussianInt)
    (h0 : ∀ k ∉ box R, C0 k = 0) : BoxSupp R (fun i => gco R Wd μ ν ξ C0 i) := by
  intro n k hk
  induction n with
  | zero => show gco R Wd μ ν ξ C0 0 k = 0; rw [gco_zero]; exact h0 k hk
  | succ n ih =>
    simp only at ih ⊢
    rw [gco_succ]; unfold gstep; rw [if_neg hk]; beta_reduce; rw [ih]; simp

theorem grev_boxSupp {R : ℕ} {C : ℕ → Z2 → GaussianInt} (hC : BoxSupp R C) :
    BoxSupp R (grev C) := by
  intro n k hk
  have : -k ∉ box R := fun h => hk (by simpa using neg_mem_box h)
  simp [grev, hC n (-k) this]

theorem supp_mono_box {R' : Type*} [CommRing R'] {s s' q : ℕ} {f : ℕ → Z2 → R'}
    (hf : Supp s q f) (h : s ≤ s') : Supp s' q f := by
  intro n k hk
  refine hf n k (hk.imp id fun hk' hks => hk' ?_)
  rw [mem_box] at hks ⊢; omega

theorem supp_re {s q : ℕ} {f : ℕ → Z2 → GaussianInt} (hf : Supp s q f) :
    Supp s q (fun i k => (f i k).re) := fun n k h => by simp [hf n k h]

theorem supp_im {s q : ℕ} {f : ℕ → Z2 → GaussianInt} (hf : Supp s q f) :
    Supp s q (fun i k => (f i k).im) := fun n k h => by simp [hf n k h]

/-! ### The products of one order as Kronecker values -/

theorem kv_cub (X W R n : ℕ) {f r : ℕ → Z2 → GaussianInt} (hf : Supp R n f) (hr : Supp R n r) :
    kv X W R n f * kv X W R n f * kv X W R n r = kv X W (3 * R) (3 * n) (cub R f r) ∧
      Supp (3 * R) (3 * n) (cub R f r) := by
  have h2 := kv_mul X W R R n n hf hf
  have s2 := supp_cprod hf hf
  rw [show R + R = 2 * R by ring, show n + n = 2 * n by ring] at h2 s2
  have h3 := kv_mul X W (2 * R) R (2 * n) n s2 hr
  have s3 := supp_cprod s2 hr
  rw [show 2 * R + R = 3 * R by ring, show 2 * n + n = 3 * n by ring] at h3 s3
  exact ⟨by rw [h2, h3]; rfl, s3⟩

theorem kv_quin (X W R n : ℕ) {f r : ℕ → Z2 → GaussianInt} (hf : Supp R n f) (hr : Supp R n r) :
    kv X W R n f * kv X W R n f * kv X W R n f * kv X W R n r * kv X W R n r =
      kv X W (5 * R) (5 * n) (quin R f r) ∧ Supp (5 * R) (5 * n) (quin R f r) := by
  have h2 := kv_mul X W R R n n hf hf
  have s2 := supp_cprod hf hf
  rw [show R + R = 2 * R by ring, show n + n = 2 * n by ring] at h2 s2
  have h3 := kv_mul X W (2 * R) R (2 * n) n s2 hf
  have s3 := supp_cprod s2 hf
  rw [show 2 * R + R = 3 * R by ring, show 2 * n + n = 3 * n by ring] at h3 s3
  have h4 := kv_mul X W (3 * R) R (3 * n) n s3 hr
  have s4 := supp_cprod s3 hr
  rw [show 3 * R + R = 4 * R by ring, show 3 * n + n = 4 * n by ring] at h4 s4
  have h5 := kv_mul X W (4 * R) R (4 * n) n s4 hr
  have s5 := supp_cprod s4 hr
  rw [show 4 * R + R = 5 * R by ring, show 4 * n + n = 5 * n by ring] at h5 s5
  exact ⟨by rw [h2, h3, h4, h5]; rfl, s5⟩

/-- **The products of one order** (the values written by `run_lprod`) are Kronecker values of the
combined nonlinearity `ξ Q − ν C` at offset `5R`, in real and imaginary parts. -/
theorem kv_level_products (Wb W R n : ℕ) {f r : ℕ → Z2 → GaussianInt} (hf : Supp R n f)
    (hr : Supp R n r) (ν ξ : ℤ) :
    ξ * (kv (2 ^ Wb) W R n f * kv (2 ^ Wb) W R n f * kv (2 ^ Wb) W R n f * kv (2 ^ Wb) W R n r *
        kv (2 ^ Wb) W R n r).re -
      ν * (kv (2 ^ Wb) W R n f * kv (2 ^ Wb) W R n f * kv (2 ^ Wb) W R n r).re *
        2 ^ (Wb * (2 * R * (1 + W))) =
      kv (2 ^ Wb) W (5 * R) (5 * n)
        (fun i k => ξ * (quin R f r i k).re - ν * (cub R f r i k).re) ∧
    ξ * (kv (2 ^ Wb) W R n f * kv (2 ^ Wb) W R n f * kv (2 ^ Wb) W R n f * kv (2 ^ Wb) W R n r *
        kv (2 ^ Wb) W R n r).im -
      ν * (kv (2 ^ Wb) W R n f * kv (2 ^ Wb) W R n f * kv (2 ^ Wb) W R n r).im *
        2 ^ (Wb * (2 * R * (1 + W))) =
      kv (2 ^ Wb) W (5 * R) (5 * n)
        (fun i k => ξ * (quin R f r i k).im - ν * (cub R f r i k).im) := by
  obtain ⟨hc, sc⟩ := kv_cub (2 ^ Wb) W R n hf hr
  obtain ⟨hq, -⟩ := kv_quin (2 ^ Wb) W R n hf hr
  have shift : ∀ g : ℕ → Z2 → ℤ, Supp (3 * R) (3 * n) g →
      kv (2 ^ Wb) W (3 * R) (3 * n) g * 2 ^ (Wb * (2 * R * (1 + W))) =
        kv (2 ^ Wb) W (5 * R) (5 * n) g := by
    intro g hg
    have h1 := kv_offset (2 ^ Wb) W (3 * R) (2 * R) (3 * n) hg
    rw [show 3 * R + 2 * R = 5 * R by ring] at h1
    rw [kv_mono_q (supp_mono_box hg (by omega)) (by omega : 3 * n ≤ 5 * n), h1]
    push_cast; rw [← pow_mul]; ring
  constructor
  · rw [hq, hc, kv_re, kv_re, mul_assoc ν, shift _ (supp_re sc), kv_sub, kv_smul, kv_smul]
  · rw [hq, hc, kv_im, kv_im, mul_assoc ν, shift _ (supp_im sc), kv_sub, kv_smul, kv_smul]

end PVNP.Eval

namespace PVNP.Discrete.SweepReg.Ev

open PVNP.Discrete PVNP.Discrete.Sweep PVNP.Discrete.SweepArith PVNP.Discrete.SweepReg RProg

abbrev NR : Fin KK := 60
abbrev NI : Fin KK := 61
abbrev VR : Fin KK := 62
abbrev VI : Fin KK := 63
abbrev R2 : Fin KK := 64
abbrev C4 : Fin KK := 65
abbrev WW : Fin KK := 66
abbrev OFS : Fin KK := 67
abbrev P0 : Fin KK := 68

/-- The Gaussian integer held by a register pair. -/
def gz (σ : Fin KK → ℤ) (a b : Fin KK) : GaussianInt := ⟨σ a, σ b⟩

/-- The effect of the products of one order. -/
def fLprod (σ : Fin KK → ℤ) : Fin KK → ℤ :=
  Function.update (Function.update σ GR
    (σ XI * (gz σ CR CI * gz σ CR CI * gz σ CR CI * gz σ DR DI * gz σ DR DI).re -
      σ NU * (gz σ CR CI * gz σ CR CI * gz σ DR DI).re * 2 ^ (σ D2B).toNat)) GI
    (σ XI * (gz σ CR CI * gz σ CR CI * gz σ CR CI * gz σ DR DI * gz σ DR DI).im -
      σ NU * (gz σ CR CI * gz σ CR CI * gz σ DR DI).im * 2 ^ (σ D2B).toNat)

def pLprod (N : ℕ) (σ : Fin KK → ℤ) : Prop :=
  σ S1 = 0 ∧ σ S2 = 0 ∧ σ S3 = 0 ∧ σ S4 = 0 ∧ σ T1 = 0 ∧ σ T2 = 0 ∧ σ P1R = 0 ∧ σ P1I = 0 ∧
    σ CUR = 0 ∧ σ CUI = 0 ∧ σ Q2R = 0 ∧ σ Q2I = 0 ∧ σ Q3R = 0 ∧ σ Q3I = 0 ∧ σ GR = 0 ∧
    σ GI = 0 ∧ σ O1 = 1 ∧ 1 ≤ N ∧ 0 ≤ σ D2B ∧ σ D2B ≤ N

def cLprod (N : ℕ) (_ : Fin KK → ℤ) : ℕ :=
  24 * mulCost N + 2 * (N * (3 * (2 * N + 2))) + 36 * (2 * N + 2)

theorem aspec_lprod : ASpec lprod pLprod fLprod cLprod := by
  intro l σ hl ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hO, hN,
    hD0, hD1⟩
  have z : ∀ i, σ i = 0 → rv l i = 0 := fun i hi => by rw [hl]; simp [hi, tc_zero']
  have hD : rv l D2B = (σ D2B).toNat := by
    rw [hl]; exact tc_toNat hD0 (lt_of_le_of_lt hD1 (by exact_mod_cast Nat.lt_two_pow_self))
  obtain ⟨l', c, r, n, v, k⟩ := run_lprod l ⟨z _ h1, z _ h2, z _ h3, z _ h4, z _ h5, z _ h6,
    z _ h7, z _ h8, z _ h9, z _ h10, z _ h11, z _ h12, z _ h13, z _ h14, z _ h15, z _ h16⟩
    (gz σ CR CI) (gz σ DR DI) (σ NU) (σ XI) (σ D2B).toNat (by rw [hl]; rfl) (by rw [hl]; rfl)
    (by rw [hl]; rfl) (by rw [hl]; rfl) (by rw [hl]) (by rw [hl]) hD
    (by rw [hl]; simp [hO, tc_one' hN])
  refine ⟨l', c, r, n, ?_, ?_⟩
  · rw [v, hl, tc_upd, tc_upd]; rfl
  · have : (σ D2B).toNat ≤ l.length := by omega
    have := Nat.mul_le_mul_right (3 * (2 * l.length + 2)) this
    show c ≤ 24 * mulCost l.length + 2 * (l.length * (3 * (2 * l.length + 2))) +
      36 * (2 * l.length + 2)
    omega
def mbody : RProg KK :=
  .seq (cdiv I2 I1 PP R2 S1 S2 S3 S4 O1) <|
  .seq (cmul P0 W1 I2 S1 S2 S3) <|
  .seq (.prim (.add P0 P0 I1)) <|
  .seq (cmul P0 WB P0 S1 S2 S3) <|
  .seq (.prim (.add BC OFS P0)) <|
  .seq (.prim (.add B5 BC C4)) <|
  .seq (.prim (.add BN BC WW)) <|
  .seq (.prim (.sub BV D2B P0)) <|
  .seq (.prim (.add BV BV OFS)) <|
  .seq (.prim (.add BV BV WW)) <|
  .seq (.prim (.sub K1 I1 RR)) <|
  .seq (.prim (.sub K2 I2 RR)) <|
  .seq (cmul WK K1 K1 S1 S2 S3) <|
  .seq (cmul XT K2 K2 S1 S2 S3) <|
  .seq (.prim (.add WK WK XT)) <|
  .seq (cmul WK BET WK S1 S2 S3) <|
  .seq (.prim (.sub WK ALP WK)) <|
  .seq (cmul WK WK WK S1 S2 S3) <|
  .seq (cmul XT MU WK S1 S2 S3) <|
  .seq (crd WCR CR EX BC S1 MSK HLF O1) <|
  .seq (crd WCI CI EX BC S1 MSK HLF O1) <|
  .seq (crd WGR GR EX B5 S1 MSK HLF O1) <|
  .seq (crd WGI GI EX B5 S1 MSK HLF O1) <|
  .seq (cmul TR XT WCR S1 S2 S3) <|
  .seq (.prim (.add TR TR WGR)) <|
  .seq (cmul TI XT WCI S1 S2 S3) <|
  .seq (.prim (.add TI TI WGI)) <|
  .seq (cwr NR TI BN S1 S2 O1) <|
  .seq (.prim (.sub XT ZR TR)) <|
  .seq (cwr NI XT BN S1 S2 O1) <|
  .seq (cwr VR TI BV S1 S2 O1) <|
  .seq (cwr VI TR BV S1 S2 O1) <|
  .seq (.prim (.add PP PP O1)) <|
  .seq (.prim (.sub CNT CNT O1)) <|
  .seq (clr I1) <|
  .seq (clr I2) <|
  .seq (clr P0) <|
  .seq (clr BC) <|
  .seq (clr B5) <|
  .seq (clr BN) <|
  .seq (clr BV) <|
  .seq (clr K1) <|
  .seq (clr K2) <|
  .seq (clr WK) <|
  .seq (clr XT) <|
  .seq (clr WCR) <|
  .seq (clr WCI) <|
  .seq (clr WGR) <|
  .seq (clr WGI) <|
  .seq (clr TR) <|
  (clr TI)


/-- The effect of one mode on the integer register file. -/
def FMB (Wb : ℕ) (σ : Fin KK → ℤ) : Fin KK → ℤ :=
  fClr TI (fClr TR (fClr WGI (fClr WGR (fClr WCI (fClr WCR (fClr XT (fClr WK (fClr K2 (fClr K1 (fClr BV (fClr BN (fClr B5 (fClr BC (fClr P0 (fClr I2 (fClr I1 (fSub CNT CNT O1 (fAdd PP PP O1 (fCwr VI TR BV (fCwr VR TI BV (fCwr NI XT BN (fSub XT ZR TR (fCwr NR TI BN (fAdd TI TI WGI (fMul TI XT WCI (fAdd TR TR WGR (fMul TR XT WCR (fCrd Wb WGI GI EX B5 (fCrd Wb WGR GR EX B5 (fCrd Wb WCI CI EX BC (fCrd Wb WCR CR EX BC (fMul XT MU WK (fMul WK WK WK (fSub WK ALP WK (fMul WK BET WK (fAdd WK WK XT (fMul XT K2 K2 (fMul WK K1 K1 (fSub K2 I2 RR (fSub K1 I1 RR (fAdd BV BV WW (fAdd BV BV OFS (fSub BV D2B P0 (fAdd BN BC WW (fAdd B5 BC C4 (fAdd BC OFS P0 (fMul P0 WB P0 (fAdd P0 P0 I1 (fMul P0 W1 I2 (fCdiv I2 I1 PP R2 (σ)))))))))))))))))))))))))))))))))))))))))))))))))))

def mstate (σ0 : Fin KK → ℤ) (Km j : ℕ) (aNR aNI aVR aVI : ℤ) : Fin KK → ℤ :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update σ0 PP j) CNT ((Km - j : ℕ) : ℤ)) NR aNR) NI aNI) VR aVR) VI aVI


section
variable (σ0 : Fin KK → ℤ) (Wb W R o Ev : ℕ)

def mI1 (j : ℕ) : ℤ := (j : ℤ) % ((2 * R + 1 : ℕ) : ℤ)
def mI2 (j : ℕ) : ℤ := (j : ℤ) / ((2 * R + 1 : ℕ) : ℤ)
def mPos (j : ℕ) : ℤ := (Wb : ℤ) * ((W : ℤ) * mI2 R j + mI1 R j)
def mBC (j : ℕ) : ℤ := ((Wb * o : ℕ) : ℤ) + mPos Wb W R j
def mB5 (j : ℕ) : ℤ := mBC Wb W R o j + ((Wb * (4 * R * (1 + W)) : ℕ) : ℤ)
def mBN (j : ℕ) : ℤ := mBC Wb W R o j + ((Wb * (W * W) : ℕ) : ℤ)
def mBV (j : ℕ) : ℤ := ((Wb * (2 * R * (1 + W)) : ℕ) : ℤ) - mPos Wb W R j + ((Wb * o : ℕ) : ℤ) +
  ((Wb * (W * W) : ℕ) : ℤ)
def mWd (j : ℕ) : ℤ :=
  (σ0 ALP - σ0 BET * ((mI1 R j - R) * (mI1 R j - R) + (mI2 R j - R) * (mI2 R j - R))) *
    (σ0 ALP - σ0 BET * ((mI1 R j - R) * (mI1 R j - R) + (mI2 R j - R) * (mI2 R j - R)))
def mRd (V : Fin KK) (e : ℤ) : ℤ :=
  (((σ0 V + Ev).toNat / 2 ^ e.toNat % 2 ^ Wb : ℕ) : ℤ) - (2 ^ Wb / 2 : ℕ)
def mTR (j : ℕ) : ℤ := σ0 MU * mWd σ0 R j * mRd σ0 Wb Ev CR (mBC Wb W R o j) +
  mRd σ0 Wb Ev GR (mB5 Wb W R o j)
def mTI (j : ℕ) : ℤ := σ0 MU * mWd σ0 R j * mRd σ0 Wb Ev CI (mBC Wb W R o j) +
  mRd σ0 Wb Ev GI (mB5 Wb W R o j)

end

set_option maxHeartbeats 4000000 in
theorem mstep (Wb W R o Km Ev j : ℕ) (σ0 : Fin KK → ℤ) (a b c d : ℤ) (hj : j < Km)
    (hO1 : σ0 O1 = 1) (hEX : σ0 EX = Ev) (hZR : σ0 ZR = 0) (hWB : σ0 WB = Wb) (hW1 : σ0 W1 = W)
    (hR2 : σ0 R2 = ((2 * R + 1 : ℕ) : ℤ)) (hRR : σ0 RR = R)
    (hD2B : σ0 D2B = ((Wb * (2 * R * (1 + W)) : ℕ) : ℤ))
    (hC4 : σ0 C4 = ((Wb * (4 * R * (1 + W)) : ℕ) : ℤ))
    (hWW : σ0 WW = ((Wb * (W * W) : ℕ) : ℤ)) (hOFS : σ0 OFS = ((Wb * o : ℕ) : ℤ))
    (hI1 : σ0 I1 = 0) (hI2 : σ0 I2 = 0) (hP0 : σ0 P0 = 0) (hBC : σ0 BC = 0) (hB5 : σ0 B5 = 0) (hBN : σ0 BN = 0) (hBV : σ0 BV = 0) (hK1 : σ0 K1 = 0) (hK2 : σ0 K2 = 0) (hWK : σ0 WK = 0) (hXT : σ0 XT = 0) (hWCR : σ0 WCR = 0) (hWCI : σ0 WCI = 0) (hWGR : σ0 WGR = 0) (hWGI : σ0 WGI = 0) (hTR : σ0 TR = 0) (hTI : σ0 TI = 0) :
    FMB Wb (mstate σ0 Km j a b c d) = mstate σ0 Km (j + 1)
      (a + mTI σ0 Wb W R o Ev j * 2 ^ (mBN Wb W R o j).toNat)
      (b + (0 - mTR σ0 Wb W R o Ev j) * 2 ^ (mBN Wb W R o j).toNat)
      (c + mTI σ0 Wb W R o Ev j * 2 ^ (mBV Wb W R o j).toNat)
      (d + mTR σ0 Wb W R o Ev j * 2 ^ (mBV Wb W R o j).toNat) := by
  funext m
  by_cases hm : m ∈ [PP, CNT, NR, NI, VR, VI, I1, I2, P0, BC, B5, BN, BV, K1, K2, WK, XT, WCR, WCI, WGR, WGI, TR, TI]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp +decide only [FMB, mstate, fClr, fSub, fAdd, fMul, fCrd, fCwr, fCdiv,
      Function.update_apply, hO1, hEX, hZR, hWB, hW1, hR2, hRR, hD2B, hC4, hWW, hOFS, hI1, hI2, hP0, hBC, hB5, hBN, hBV, hK1, hK2, hWK, hXT, hWCR, hWCI, hWGR, hWGI, hTR, hTI,
      mTI, mTR, mRd, mWd, mBV, mBN, mB5, mBC, mPos, mI1, mI2, if_true, if_false]
    all_goals push_cast; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
    obtain ⟨hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, hm12, hm13, hm14, hm15, hm16, hm17, hm18, hm19, hm20, hm21, hm22⟩ := hm
    simp only [FMB, mstate, fClr, fSub, fAdd, fMul, fCrd, fCwr, fCdiv, Function.update_apply, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, hm12, hm13, hm14, hm15, hm16, hm17, hm18, hm19, hm20, hm21, hm22,
      if_false]


def aNR (σ0 : Fin KK → ℤ) (Wb W R o Ev j : ℕ) : ℤ :=
  ∑ p ∈ Finset.range j, mTI σ0 Wb W R o Ev p * 2 ^ (mBN Wb W R o p).toNat
def aNI (σ0 : Fin KK → ℤ) (Wb W R o Ev j : ℕ) : ℤ :=
  ∑ p ∈ Finset.range j, (0 - mTR σ0 Wb W R o Ev p) * 2 ^ (mBN Wb W R o p).toNat
def aVR (σ0 : Fin KK → ℤ) (Wb W R o Ev j : ℕ) : ℤ :=
  ∑ p ∈ Finset.range j, mTI σ0 Wb W R o Ev p * 2 ^ (mBV Wb W R o p).toNat
def aVI (σ0 : Fin KK → ℤ) (Wb W R o Ev j : ℕ) : ℤ :=
  ∑ p ∈ Finset.range j, mTR σ0 Wb W R o Ev p * 2 ^ (mBV Wb W R o p).toNat

/-- The cost bound of one mode. -/
def mB (N : ℕ) : ℕ :=
  16 * (N + 1) * (2 * N + 2) + 9 * mulCost N + 24 * N * (2 * N + 2) + 89 * (2 * N + 2)

set_option maxHeartbeats 8000000 in
/-- **The mode loop.** From a register file with the level constants, the packed series and
products, zero temporaries, counter `Km = (2R+1)²` and zero accumulators, the loop over the modes
ends with the accumulators holding the words of the new order, in two's complement. -/
theorem run_mloop (Wb W R o M Km Ev N : ℕ) (σ0 : Fin KK → ℤ) (hKm : Km = (2 * R + 1) * (2 * R + 1))
    (hO1 : σ0 O1 = 1) (hEX : σ0 EX = Ev) (hZR : σ0 ZR = 0) (hWB : σ0 WB = Wb) (hW1 : σ0 W1 = W)
    (hR2 : σ0 R2 = ((2 * R + 1 : ℕ) : ℤ)) (hRR : σ0 RR = R)
    (hD2B : σ0 D2B = ((Wb * (2 * R * (1 + W)) : ℕ) : ℤ))
    (hC4 : σ0 C4 = ((Wb * (4 * R * (1 + W)) : ℕ) : ℤ))
    (hWW : σ0 WW = ((Wb * (W * W) : ℕ) : ℤ)) (hOFS : σ0 OFS = ((Wb * o : ℕ) : ℤ))
    (hMSK : σ0 MSK = ((2 ^ Wb - 1 : ℕ) : ℤ)) (hHLF : σ0 HLF = ((2 ^ Wb / 2 : ℕ) : ℤ))
    (hS1 : σ0 S1 = 0) (hS2 : σ0 S2 = 0) (hS3 : σ0 S3 = 0) (hS4 : σ0 S4 = 0)
    (hI1 : σ0 I1 = 0) (hI2 : σ0 I2 = 0) (hP0 : σ0 P0 = 0) (hBC : σ0 BC = 0) (hB5 : σ0 B5 = 0) (hBN : σ0 BN = 0) (hBV : σ0 BV = 0) (hK1 : σ0 K1 = 0) (hK2 : σ0 K2 = 0) (hWK : σ0 WK = 0) (hXT : σ0 XT = 0) (hWCR : σ0 WCR = 0) (hWCI : σ0 WCI = 0) (hWGR : σ0 WGR = 0) (hWGI : σ0 WGI = 0) (hTR : σ0 TR = 0) (hTI : σ0 TI = 0) (hPP : σ0 PP = 0) (hCNT : σ0 CNT = Km) (hNR : σ0 NR = 0) (hNI : σ0 NI = 0)
    (hVR : σ0 VR = 0) (hVI : σ0 VI = 0)
    (h1N : 1 ≤ N) (hWbN : Wb ≤ N) (hMN : (2 ^ Wb) ^ M ≤ 2 ^ N) (hKmN : 2 * Km < 2 ^ N)
    (hM1 : o + 6 * R * (1 + W) < M) (hM2 : o + W * W + 2 * R * (1 + W) ≤ M) (hEvN : Ev < 2 ^ N)
    (hCR : 0 ≤ σ0 CR + Ev ∧ σ0 CR + Ev < (2 ^ Wb) ^ M)
    (hCI : 0 ≤ σ0 CI + Ev ∧ σ0 CI + Ev < (2 ^ Wb) ^ M)
    (hGR : 0 ≤ σ0 GR + Ev ∧ σ0 GR + Ev < (2 ^ Wb) ^ M)
    (hGI : 0 ≤ σ0 GI + Ev ∧ σ0 GI + Ev < (2 ^ Wb) ^ M)
    (l : List (RC KK)) (hl : l.length = N) (hr : rv l = fun i => tc N (σ0 i)) :
    ∃ l' c, Run (.loop CNT mbody) l l' c ∧ l'.length = N ∧
      rv l' = (fun i => tc N (mstate σ0 Km Km (aNR σ0 Wb W R o Ev Km) (aNI σ0 Wb W R o Ev Km)
        (aVR σ0 Wb W R o Ev Km) (aVI σ0 Wb W R o Ev Km) i)) ∧
      c ≤ Km * (2 * N + 2 + mB N) + (2 * N + 2) := by
  have hB : ASpec mbody _ (FMB Wb) _ := (aspec_cdiv (q := I2) (r := I1) (a := PP) (d := R2) (D := S1) (s := S2) (f := S3) (m := S4) (o := O1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).seq <|
    (aspec_mul (p := P0) (a := W1) (b := I2) (x := S1) (y := S2) (t := S3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).seq <|
    (aspec_add P0 P0 I1).seq <|
    (aspec_mul (p := P0) (a := WB) (b := P0) (x := S1) (y := S2) (t := S3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).seq <|
    (aspec_add BC OFS P0).seq <|
    (aspec_add B5 BC C4).seq <|
    (aspec_add BN BC WW).seq <|
    (aspec_sub BV D2B P0).seq <|
    (aspec_add BV BV OFS).seq <|
    (aspec_add BV BV WW).seq <|
    (aspec_sub K1 I1 RR).seq <|
    (aspec_sub K2 I2 RR).seq <|
    (aspec_mul (p := WK) (a := K1) (b := K1) (x := S1) (y := S2) (t := S3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).seq <|
    (aspec_mul (p := XT) (a := K2) (b := K2) (x := S1) (y := S2) (t := S3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).seq <|
    (aspec_add WK WK XT).seq <|
    (aspec_mul (p := WK) (a := BET) (b := WK) (x := S1) (y := S2) (t := S3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).seq <|
    (aspec_sub WK ALP WK).seq <|
    (aspec_mul (p := WK) (a := WK) (b := WK) (x := S1) (y := S2) (t := S3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).seq <|
    (aspec_mul (p := XT) (a := MU) (b := WK) (x := S1) (y := S2) (t := S3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).seq <|
    (aspec_crd (t := WCR) (V := CR) (E := EX) (e := BC) (c := S1) (mask := MSK) (half := HLF) (o := O1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) Wb M).seq <|
    (aspec_crd (t := WCI) (V := CI) (E := EX) (e := BC) (c := S1) (mask := MSK) (half := HLF) (o := O1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) Wb M).seq <|
    (aspec_crd (t := WGR) (V := GR) (E := EX) (e := B5) (c := S1) (mask := MSK) (half := HLF) (o := O1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) Wb M).seq <|
    (aspec_crd (t := WGI) (V := GI) (E := EX) (e := B5) (c := S1) (mask := MSK) (half := HLF) (o := O1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) Wb M).seq <|
    (aspec_mul (p := TR) (a := XT) (b := WCR) (x := S1) (y := S2) (t := S3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).seq <|
    (aspec_add TR TR WGR).seq <|
    (aspec_mul (p := TI) (a := XT) (b := WCI) (x := S1) (y := S2) (t := S3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).seq <|
    (aspec_add TI TI WGI).seq <|
    (aspec_cwr (O := NR) (w := TI) (e := BN) (t := S1) (c := S2) (o := O1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).seq <|
    (aspec_sub XT ZR TR).seq <|
    (aspec_cwr (O := NI) (w := XT) (e := BN) (t := S1) (c := S2) (o := O1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).seq <|
    (aspec_cwr (O := VR) (w := TI) (e := BV) (t := S1) (c := S2) (o := O1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).seq <|
    (aspec_cwr (O := VI) (w := TR) (e := BV) (t := S1) (c := S2) (o := O1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).seq <|
    (aspec_add PP PP O1).seq <|
    (aspec_sub CNT CNT O1).seq <|
    (aspec_clr I1).seq <|
    (aspec_clr I2).seq <|
    (aspec_clr P0).seq <|
    (aspec_clr BC).seq <|
    (aspec_clr B5).seq <|
    (aspec_clr BN).seq <|
    (aspec_clr BV).seq <|
    (aspec_clr K1).seq <|
    (aspec_clr K2).seq <|
    (aspec_clr WK).seq <|
    (aspec_clr XT).seq <|
    (aspec_clr WCR).seq <|
    (aspec_clr WCI).seq <|
    (aspec_clr WGR).seq <|
    (aspec_clr WGI).seq <|
    (aspec_clr TR).seq <|
    (aspec_clr TI)
  have hWM : Wb * M ≤ N := by
    rw [← pow_mul] at hMN; exact (Nat.pow_le_pow_iff_right (by norm_num)).1 hMN
  have h0 : σ0 = mstate σ0 Km 0 0 0 0 0 := by
    funext m
    simp only [mstate, Function.update_apply]
    split_ifs with e1 e2 e3 e4 e5 e6 <;> subst_vars <;> simp_all
  set Inv : ℕ → (Fin KK → ℤ) → Prop := fun k σ => k ≤ Km ∧ σ = mstate σ0 Km (Km - k)
    (aNR σ0 Wb W R o Ev (Km - k)) (aNI σ0 Wb W R o Ev (Km - k)) (aVR σ0 Wb W R o Ev (Km - k))
    (aVI σ0 Wb W R o Ev (Km - k)) with hInv
  have hj : ∀ k σ, Inv k σ → σ CNT = k ∧ (k : ℤ) < 2 ^ N := by
    rintro k σ ⟨hk, rfl⟩
    refine ⟨?_, ?_⟩
    · simp +decide only [mstate, Function.update_apply, if_true, if_false]
      rw [Nat.sub_sub_self hk]
    · have h1 : (k : ℤ) ≤ Km := by exact_mod_cast hk
      have h2 : (2 * Km : ℤ) < 2 ^ N := by exact_mod_cast hKmN
      omega
  obtain ⟨l', c, r, n, v, ⟨-, hfin⟩, k⟩ := aspec_loop hB N (mB N) Inv hj (by
        rintro k σ ⟨hk, rfl⟩
        have hjK : Km - (k + 1) < Km := by omega
        have hjk : Km - k = Km - (k + 1) + 1 := by omega
        generalize Km - (k + 1) = j at hjK hjk ⊢
        refine ⟨?_, ?_, by omega, ?_⟩
        · -- the precondition of one mode
          simp +decide only [pT, pMul, pCrd, pCwr, pCdiv, mstate, fSub,
            fAdd, fMul, fCrd, fCwr, fCdiv, Function.update_apply, hO1, hEX, hZR, hWB, hW1, hR2, hRR,
            hD2B, hC4, hWW, hOFS, hMSK, hHLF, hS1, hS2, hS3, hS4, hI1, hI2, hP0, hBC, hB5, hBN, hBV, hK1, hK2, hWK, hXT, hWCR, hWCI, hWGR, hWGI, hTR, hTI, if_true, if_false, true_and,
            and_true]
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
          have e4 : 4 * R * (1 + W) = 2 * (2 * R * (1 + W)) := by ring
          have e6 : 6 * R * (1 + W) = 3 * (2 * R * (1 + W)) := by ring
          have hm1 : o + W * b + a < M := by omega
          have hm5 : o + W * b + a + 4 * R * (1 + W) < M := by omega
          have hn1 : Wb * (o + W * b + a + W * W) ≤ N :=
            (Nat.mul_le_mul_left _ (by omega)).trans hWM
          have hn2 : Wb * (2 * R * (1 + W) - (W * b + a) + o + W * W) ≤ N :=
            (Nat.mul_le_mul_left _ (by omega)).trans hWM
          have bn_eq : ((Wb * o : ℕ) : ℤ) + (Wb : ℤ) * ((W : ℤ) * (b : ℤ) + (a : ℤ)) +
              ((Wb * (W * W) : ℕ) : ℤ) = ((Wb * (o + W * b + a + W * W) : ℕ) : ℤ) := by
            push_cast; ring
          have bv_eq : ((Wb * (2 * R * (1 + W)) : ℕ) : ℤ) - (Wb : ℤ) * ((W : ℤ) * (b : ℤ) + (a : ℤ)) +
              ((Wb * o : ℕ) : ℤ) + ((Wb * (W * W) : ℕ) : ℤ) =
              ((Wb * (2 * R * (1 + W) - (W * b + a) + o + W * W) : ℕ) : ℤ) := by
            push_cast [Nat.cast_sub hWb]; ring
          have hKmZ : (2 * (Km : ℤ)) < 2 ^ N := by exact_mod_cast hKmN
          have hjZ : (j : ℤ) < Km := by exact_mod_cast hjK
          have hRK : 2 * R + 1 ≤ Km := by rw [hKm]; exact Nat.le_mul_of_pos_right _ hR0
          have hRKZ : ((2 * R + 1 : ℕ) : ℤ) ≤ Km := by exact_mod_cast hRK
          refine ⟨⟨h1N, by omega, by omega, by omega, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · exact ⟨hWbN, hMN, h1N, by positivity, by exact_mod_cast hEvN, hCR.1, hCR.2,
              ⟨o + W * b + a, hm1, by push_cast; ring⟩⟩
          · exact ⟨hWbN, hMN, h1N, by positivity, by exact_mod_cast hEvN, hCI.1, hCI.2,
              ⟨o + W * b + a, hm1, by push_cast; ring⟩⟩
          · exact ⟨hWbN, hMN, h1N, by positivity, by exact_mod_cast hEvN, hGR.1, hGR.2,
              ⟨o + W * b + a + 4 * R * (1 + W), hm5, by push_cast; ring⟩⟩
          · exact ⟨hWbN, hMN, h1N, by positivity, by exact_mod_cast hEvN, hGI.1, hGI.2,
              ⟨o + W * b + a + 4 * R * (1 + W), hm5, by push_cast; ring⟩⟩
          · exact ⟨h1N, by rw [bn_eq]; positivity, by rw [bn_eq]; exact_mod_cast hn1⟩
          · exact ⟨h1N, by rw [bn_eq]; positivity, by rw [bn_eq]; exact_mod_cast hn1⟩
          · exact ⟨h1N, by rw [bv_eq]; positivity, by rw [bv_eq]; exact_mod_cast hn2⟩
          · exact ⟨h1N, by rw [bv_eq]; positivity, by rw [bv_eq]; exact_mod_cast hn2⟩
        · -- the cost of one mode
          simp only [cP, cMul, cCrd, cCwr, cCdiv, mB]
          exact le_of_eq (by ring)
        · rw [mstep Wb W R o Km Ev j σ0 _ _ _ _ hjK hO1 hEX hZR hWB hW1 hR2 hRR hD2B hC4 hWW hOFS
            hI1 hI2 hP0 hBC hB5 hBN hBV hK1 hK2 hWK hXT hWCR hWCI hWGR hWGI hTR hTI, hjk]
          simp only [aNR, aNI, aVR, aVI, Finset.sum_range_succ])
    Km l σ0 hl hr ⟨le_rfl, by
      rw [Nat.sub_self]; simp only [aNR, aNI, aVR, aVI, Finset.range_zero, Finset.sum_empty]
      exact h0⟩
  refine ⟨l', c, r, n, ?_, k⟩
  rw [v, hfin, Nat.sub_zero]


open PVNP.Eval
open PVNP.Torus (Z2)

/-- The dispersion numerators computed by the mode body. -/
def wdisp (α β : ℤ) (k : Z2) : ℤ :=
  (α - β * (k.1 * k.1 + k.2 * k.2)) * (α - β * (k.1 * k.1 + k.2 * k.2))

/-- A signed word of `W_b` bits. -/
def inW (Wb : ℕ) (v : ℤ) : Prop :=
  -((2 ^ Wb / 2 : ℕ) : ℤ) ≤ v ∧ v < ((2 ^ Wb - 2 ^ Wb / 2 : ℕ) : ℤ)

theorem modeOf_fst (R j : ℕ) : (modeOf R j).1 = mI1 R j - R := by
  simp [modeOf, mI1]

theorem modeOf_snd (R j : ℕ) : (modeOf R j).2 = mI2 R j - R := by
  simp [modeOf, mI2]

theorem ex_modeOf (W s R n j : ℕ) (h : R ≤ s) : ex W s n (modeOf R j) =
    n * (W * W) + (j % (2 * R + 1) + (s - R)) + W * (j / (2 * R + 1) + (s - R)) := by
  simp only [ex, modeOf]
  generalize j % (2 * R + 1) = a
  generalize j / (2 * R + 1) = b
  congr 3 <;> omega

theorem ex_neg_modeOf (W R n j : ℕ) (ha : j % (2 * R + 1) ≤ 2 * R) (hb : j / (2 * R + 1) ≤ 2 * R) :
    ex W R n (-modeOf R j) =
      n * (W * W) + (2 * R - j % (2 * R + 1)) + W * (2 * R - j / (2 * R + 1)) := by
  simp only [ex, modeOf, Prod.fst_neg, Prod.snd_neg]
  generalize j % (2 * R + 1) = a at ha ⊢
  generalize j / (2 * R + 1) = b at hb ⊢
  congr 3 <;> omega

theorem mI1_eq (R j : ℕ) : mI1 R j = ((j % (2 * R + 1) : ℕ) : ℤ) := by simp [mI1]
theorem mI2_eq (R j : ℕ) : mI2 R j = ((j / (2 * R + 1) : ℕ) : ℤ) := by simp [mI2]

theorem mBC_eq (Wb W R n j : ℕ) :
    mBC Wb W R (n * (W * W)) j = ((Wb * ex W R n (modeOf R j) : ℕ) : ℤ) := by
  rw [ex_modeOf W R R n j le_rfl, Nat.sub_self]
  simp only [mBC, mPos, mI1_eq, mI2_eq]; push_cast; ring

theorem mB5_eq (Wb W R n j : ℕ) :
    mB5 Wb W R (n * (W * W)) j = ((Wb * ex W (5 * R) n (modeOf R j) : ℕ) : ℤ) := by
  rw [ex_modeOf W (5 * R) R n j (by omega), show 5 * R - R = 4 * R by omega]
  simp only [mB5, mBC, mPos, mI1_eq, mI2_eq]; push_cast; ring

theorem mBN_eq (Wb W R n j : ℕ) :
    mBN Wb W R (n * (W * W)) j = ((Wb * ex W R (n + 1) (modeOf R j) : ℕ) : ℤ) := by
  rw [ex_modeOf W R R (n + 1) j le_rfl, Nat.sub_self]
  simp only [mBN, mBC, mPos, mI1_eq, mI2_eq]; push_cast; ring

theorem mBV_eq (Wb W R n j : ℕ) (hj : j < (2 * R + 1) * (2 * R + 1)) :
    mBV Wb W R (n * (W * W)) j = ((Wb * ex W R (n + 1) (-modeOf R j) : ℕ) : ℤ) := by
  have h0 : 0 < 2 * R + 1 := by omega
  have ha : j % (2 * R + 1) ≤ 2 * R := by have := Nat.mod_lt j h0; omega
  have hb : j / (2 * R + 1) ≤ 2 * R := by
    have : j / (2 * R + 1) < 2 * R + 1 := (Nat.div_lt_iff_lt_mul h0).2 hj
    omega
  rw [ex_neg_modeOf W R (n + 1) j ha hb]
  simp only [mBV, mPos, mI1_eq, mI2_eq]
  push_cast [Nat.cast_sub ha, Nat.cast_sub hb]; ring

theorem mWd_eq (σ0 : Fin KK → ℤ) (R j : ℕ) :
    mWd σ0 R j = wdisp (σ0 ALP) (σ0 BET) (modeOf R j) := by
  rw [wdisp, modeOf_fst, modeOf_snd]; rfl

theorem negI_re (z : GaussianInt) : (negI * z).re = z.im := by
  simp [negI, Zsqrtd.re_mul]

theorem negI_im (z : GaussianInt) : (negI * z).im = -z.re := by
  simp [negI, Zsqrtd.im_mul]

theorem intCast_mul_re (m : ℤ) (z : GaussianInt) : ((m : GaussianInt) * z).re = m * z.re := by
  simp [Zsqrtd.re_mul]

theorem intCast_mul_im (m : ℤ) (z : GaussianInt) : ((m : GaussianInt) * z).im = m * z.im := by
  simp [Zsqrtd.im_mul]

/-- **The words of one mode.** If the packed registers hold the Kronecker values of the integer
coefficients of orders `≤ n` and of the products of order `n`, the values `T_R, T_I` computed by
the mode body for the counter `j` are `−Im` and `Re` of the integer coefficient of order `n + 1` at
the mode of `j`. -/
theorem mode_words (Wb W R n M Ev : ℕ) (σ0 : Fin KK → ℤ) (μs νs ξs : ℕ → ℤ)
    (C0 : Z2 → GaussianInt) (hW : 10 * R + 1 ≤ W) (hM : (5 * n + 1) * (W * W) ≤ M) (hEv : Ev = excess (2 ^ Wb) M)
    (hMU : σ0 MU = μs n)
    (hCR : σ0 CR = kv (2 ^ Wb) W R n
      (fun i k => (gco R (wdisp (σ0 ALP) (σ0 BET)) μs νs ξs C0 i k).re))
    (hCI : σ0 CI = kv (2 ^ Wb) W R n
      (fun i k => (gco R (wdisp (σ0 ALP) (σ0 BET)) μs νs ξs C0 i k).im))
    (hGR : σ0 GR = kv (2 ^ Wb) W (5 * R) (5 * n) (fun i k =>
      ξs n * (quin R (trunc' n fun i => gco R (wdisp (σ0 ALP) (σ0 BET)) μs νs ξs C0 i)
        (trunc' n (grev fun i => gco R (wdisp (σ0 ALP) (σ0 BET)) μs νs ξs C0 i)) i k).re -
      νs n * (cub R (trunc' n fun i => gco R (wdisp (σ0 ALP) (σ0 BET)) μs νs ξs C0 i)
        (trunc' n (grev fun i => gco R (wdisp (σ0 ALP) (σ0 BET)) μs νs ξs C0 i)) i k).re))
    (hGI : σ0 GI = kv (2 ^ Wb) W (5 * R) (5 * n) (fun i k =>
      ξs n * (quin R (trunc' n fun i => gco R (wdisp (σ0 ALP) (σ0 BET)) μs νs ξs C0 i)
        (trunc' n (grev fun i => gco R (wdisp (σ0 ALP) (σ0 BET)) μs νs ξs C0 i)) i k).im -
      νs n * (cub R (trunc' n fun i => gco R (wdisp (σ0 ALP) (σ0 BET)) μs νs ξs C0 i)
        (trunc' n (grev fun i => gco R (wdisp (σ0 ALP) (σ0 BET)) μs νs ξs C0 i)) i k).im))
    (hbC : ∀ i ≤ n, ∀ k ∈ box R, inW Wb (gco R (wdisp (σ0 ALP) (σ0 BET)) μs νs ξs C0 i k).re ∧
      inW Wb (gco R (wdisp (σ0 ALP) (σ0 BET)) μs νs ξs C0 i k).im)
    (hbG : ∀ i ≤ 5 * n, ∀ k ∈ box (5 * R),
      inW Wb (ξs n * (quin R (trunc' n fun i => gco R (wdisp (σ0 ALP) (σ0 BET)) μs νs ξs C0 i)
        (trunc' n (grev fun i => gco R (wdisp (σ0 ALP) (σ0 BET)) μs νs ξs C0 i)) i k).re -
      νs n * (cub R (trunc' n fun i => gco R (wdisp (σ0 ALP) (σ0 BET)) μs νs ξs C0 i)
        (trunc' n (grev fun i => gco R (wdisp (σ0 ALP) (σ0 BET)) μs νs ξs C0 i)) i k).re) ∧
      inW Wb (ξs n * (quin R (trunc' n fun i => gco R (wdisp (σ0 ALP) (σ0 BET)) μs νs ξs C0 i)
        (trunc' n (grev fun i => gco R (wdisp (σ0 ALP) (σ0 BET)) μs νs ξs C0 i)) i k).im -
      νs n * (cub R (trunc' n fun i => gco R (wdisp (σ0 ALP) (σ0 BET)) μs νs ξs C0 i)
        (trunc' n (grev fun i => gco R (wdisp (σ0 ALP) (σ0 BET)) μs νs ξs C0 i)) i k).im))
    (j : ℕ) (hj : j < (2 * R + 1) * (2 * R + 1)) :
    mTI σ0 Wb W R (n * (W * W)) Ev j =
        (gco R (wdisp (σ0 ALP) (σ0 BET)) μs νs ξs C0 (n + 1) (modeOf R j)).re ∧
      mTR σ0 Wb W R (n * (W * W)) Ev j =
        -(gco R (wdisp (σ0 ALP) (σ0 BET)) μs νs ξs C0 (n + 1) (modeOf R j)).im := by
  set Wd := wdisp (σ0 ALP) (σ0 BET)
  set C : ℕ → Z2 → GaussianInt := fun i => gco R Wd μs νs ξs C0 i with hCdef
  have hk : modeOf R j ∈ box R := modeOf_mem R j hj
  have hk5 : modeOf R j ∈ box (5 * R) := by
    rw [mem_box] at hk ⊢; push_cast; omega
  have hW1 : 2 * R + 1 ≤ W := by omega
  have hW5 : 2 * (5 * R) + 1 ≤ W := by omega
  have hM1 : (n + 1) * (W * W) ≤ M := le_trans (Nat.mul_le_mul_right _ (by omega)) hM
  -- the four words
  have rCR := (kv_read Wb W R n M (fun i k => (C i k).re) hW1 hM1
    (fun i hi k hk => (hbC i hi k hk).1)).2.2 n le_rfl (modeOf R j) hk
  have rCI := (kv_read Wb W R n M (fun i k => (C i k).im) hW1 hM1
    (fun i hi k hk => (hbC i hi k hk).2)).2.2 n le_rfl (modeOf R j) hk
  have rGR := (kv_read Wb W (5 * R) (5 * n) M _ hW5 (by simpa [add_comm] using hM)
    (fun i hi k hk => (hbG i hi k hk).1)).2.2 n (by omega) (modeOf R j) hk5
  have rGI := (kv_read Wb W (5 * R) (5 * n) M _ hW5 (by simpa [add_comm] using hM)
    (fun i hi k hk => (hbG i hi k hk).2)).2.2 n (by omega) (modeOf R j) hk5
  -- the products of order n agree with those of the untruncated series
  have hq : quin R (trunc' n C) (trunc' n (grev C)) n (modeOf R j) =
      quin R C (grev C) n (modeOf R j) :=
    quin_congr R (fun i hi k => by simp [trunc', hi]) (fun i hi k => by simp [trunc', hi]) _
  have hc : cub R (trunc' n C) (trunc' n (grev C)) n (modeOf R j) =
      cub R C (grev C) n (modeOf R j) :=
    cub_congr R (fun i hi k => by simp [trunc', hi]) (fun i hi k => by simp [trunc', hi]) _
  have hsucc : C (n + 1) (modeOf R j) = negI * (((μs n * Wd (modeOf R j) : ℤ) : GaussianInt) *
      C n (modeOf R j) + (((-νs n : ℤ) : GaussianInt) * cub R C (grev C) n (modeOf R j) +
        ((ξs n : ℤ) : GaussianInt) * quin R C (grev C) n (modeOf R j))) := by
    show gco R Wd μs νs ξs C0 (n + 1) (modeOf R j) = _
    rw [gco_succ]; unfold gstep; rw [if_pos hk]
  simp only [mTI, mTR, mRd]
  rw [mBC_eq, mB5_eq, hCR, hCI, hGR, hGI, hEv, Int.toNat_natCast, Int.toNat_natCast, mWd_eq, hMU]
  rw [rCR, rCI, rGR, rGI, hq, hc]
  show _ = (C (n + 1) (modeOf R j)).re ∧ _ = -(C (n + 1) (modeOf R j)).im
  rw [hsucc, negI_re, negI_im]
  simp only [Zsqrtd.re_add, Zsqrtd.im_add, intCast_mul_re, intCast_mul_im]
  constructor <;> ring


end PVNP.Discrete.SweepReg.Ev
