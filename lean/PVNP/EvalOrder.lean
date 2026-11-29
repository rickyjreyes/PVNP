import PVNP.EvalMode

/-!
# The integer Taylor recurrence on the TM: all orders

* `gco_eq_le`: the integer recurrence computes the Galerkin Taylor coefficients up to order `q`
  under the scaling identities for `n < q`.
* `aspec_mloop`: the mode loop of `EvalMode` as a specification on integer register files.
* `level_sum`: the series registers plus the accumulators of the mode loop are the Kronecker
  values of the series of the next order (coefficients and conjugate reflection).
* `lprod_kv`: the products program writes the Kronecker values of the combined nonlinearity.
* `lbody`, `run_levels`: one order is the per-order scalars `μ_n = B_μ/(n+1)`,
  `ν_n = s B_ν/(n+1)`, `ξ_n = B_ξ/(n+1)`, the products, the mode loop and the merge; the loop
  over `n < q` ends with the packed series of the integer coefficients `gco` of orders `≤ q`,
  at the exact cost `q (2N + 2 + B_L) + 2N + 2` (`BL`).
-/

namespace PVNP.Eval

open Finset PVNP.Torus PVNP.GalerkinTaylor PVNP.TorusGalerkin Complex

variable {L : ℝ}

/-- **The integer recurrence computes the Galerkin Taylor coefficients up to order `q`**, under the
scaling identities for the orders `n < q` only (`EvalTaylor.gco_eq` with a bounded range). -/
theorem gco_eq_le (hL : 0 < L) (κ β γ : ℝ) (R : ℕ) {u₀ : ℓ2} (hu : Supported (box R) u₀)
    (Wd : Z2 → ℤ) (μ ν ξ : ℕ → ℤ) (C0 : Z2 → GaussianInt) (A B dω : ℝ) (q : ℕ)
    (hW : ∀ k ∈ box R, (Wd k : ℝ) = dω * om L κ k)
    (hμ : ∀ n : ℕ, n < q → (μ n : ℝ) * ((n : ℝ) + 1) * dω = B)
    (hν : ∀ n : ℕ, n < q → (ν n : ℝ) * ((n : ℝ) + 1) * A ^ 2 = B * β / L ^ 2)
    (hξ : ∀ n : ℕ, n < q → (ξ n : ℝ) * ((n : ℝ) + 1) * A ^ 4 = B * γ / L ^ 4)
    (h0 : ∀ k, (C0 k : ℂ) = (A : ℂ) * co L u₀ k) :
    ∀ n ≤ q, ∀ k, (gco R Wd μ ν ξ C0 n k : ℂ) =
      (A : ℂ) * (B : ℂ) ^ n * co L (coeff L κ β γ (box R) u₀ n) k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hnq
  rcases n with _ | n
  · intro k
    rw [pow_zero, mul_one, coeff_zero]
    exact h0 k
  · intro k
    set a : ℕ → Z2 → ℂ := fun i => co L (coeff L κ β γ (box R) u₀ i) with ha_def
    have ha : BoxSupp R a := co_coeff_supp κ β γ R hu
    have hG : ∀ i ≤ n, ∀ j, (gco R Wd μ ν ξ C0 i j : ℂ) = (A : ℂ) * (B : ℂ) ^ i * a i j :=
      fun i hi j => ih i (by omega) (by omega) j
    have hGr : ∀ i ≤ n, ∀ j, ((grev (fun i => gco R Wd μ ν ξ C0 i) i j : GaussianInt) : ℂ) =
        (A : ℂ) * (B : ℂ) ^ i * rev (a i) j := by
      intro i hi j
      rw [toComplex_grev]
      have e : (fun j => (gco R Wd μ ν ξ C0 i j : ℂ)) = fun j => ((A * B ^ i : ℝ) : ℂ) * a i j :=
        funext fun j => by rw [hG i hi j]; push_cast; ring
      rw [e, rev_real_smul]; push_cast; ring
    -- the cubic and quintic terms
    have hcub : ((cub R (fun i => gco R Wd μ ν ξ C0 i) (grev (fun i => gco R Wd μ ν ξ C0 i)) n k :
        GaussianInt) : ℂ) = (A : ℂ) * A * A * (B : ℂ) ^ n * cub R a (fun i => rev (a i)) n k := by
      rw [map_cub GaussianInt.toComplex]
      rw [cub_congr R (f' := fun i j => (A : ℂ) * (B : ℂ) ^ i * a i j)
        (r' := fun i j => (A : ℂ) * (B : ℂ) ^ i * rev (a i) j) hG hGr]
      exact cub_scale R a (fun i => rev (a i)) _ _ n k
    have hquin : ((quin R (fun i => gco R Wd μ ν ξ C0 i) (grev (fun i => gco R Wd μ ν ξ C0 i)) n k :
        GaussianInt) : ℂ) =
          (A : ℂ) * A * A * A * A * (B : ℂ) ^ n * quin R a (fun i => rev (a i)) n k := by
      rw [map_quin GaussianInt.toComplex]
      rw [quin_congr R (f' := fun i j => (A : ℂ) * (B : ℂ) ^ i * a i j)
        (r' := fun i j => (A : ℂ) * (B : ℂ) ^ i * rev (a i) j) hG hGr]
      exact quin_scale R a (fun i => rev (a i)) _ _ n k
    -- the coefficient identities
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hL0 : (L : ℝ) ≠ 0 := hL.ne'
    rw [gco_succ, gstep, GaussianInt.toComplex_mul, toComplex_negI, GaussianInt.toComplex_add,
      GaussianInt.toComplex_mul, map_intCast, hG n le_rfl k]
    rw [co_coeff_succ hL κ β γ R hu n k]
    by_cases hk : k ∈ box R
    · rw [if_pos hk, if_pos hk, GaussianInt.toComplex_add, GaussianInt.toComplex_mul,
        GaussianInt.toComplex_mul, map_intCast, map_intCast, hcub, hquin]
      simp only [omMul, if_pos hk]
      have e1 : (μ n : ℂ) * (Wd k : ℂ) = (B : ℂ) * ((n : ℂ) + 1)⁻¹ * (om L κ k : ℂ) := by
        have : ((μ n : ℝ) * (Wd k : ℝ)) = B * ((n : ℝ) + 1)⁻¹ * om L κ k := by
          rw [hW k hk, ← hμ n (by omega)]; field_simp
        have h := congrArg (fun x : ℝ => (x : ℂ)) this
        push_cast at h
        linear_combination h
      have e2 : (ν n : ℂ) * ((A : ℂ) * A) = (B : ℂ) * ((n : ℂ) + 1)⁻¹ * (β : ℂ) / (L : ℂ) ^ 2 := by
        have : ((ν n : ℝ) * (A * A)) = B * ((n : ℝ) + 1)⁻¹ * β / L ^ 2 := by
          rw [show (B * ((n : ℝ) + 1)⁻¹ * β / L ^ 2) = (B * β / L ^ 2) * ((n : ℝ) + 1)⁻¹ by ring,
            ← hν n (by omega)]; field_simp
        have h := congrArg (fun x : ℝ => (x : ℂ)) this
        push_cast at h
        linear_combination h
      have e3 : (ξ n : ℂ) * ((A : ℂ) * A * A * A) =
          (B : ℂ) * ((n : ℂ) + 1)⁻¹ * (γ : ℂ) / (L : ℂ) ^ 4 := by
        have : ((ξ n : ℝ) * (A * A * A * A)) = B * ((n : ℝ) + 1)⁻¹ * γ / L ^ 4 := by
          rw [show (B * ((n : ℝ) + 1)⁻¹ * γ / L ^ 4) = (B * γ / L ^ 4) * ((n : ℝ) + 1)⁻¹ by ring,
            ← hξ n (by omega)]; field_simp
        have h := congrArg (fun x : ℝ => (x : ℂ)) this
        push_cast at h
        linear_combination h
      push_cast
      unfold cub quin at *
      linear_combination (-I * (A : ℂ) * (B : ℂ) ^ n * a n k) * e1 +
        (I * (A : ℂ) * (B : ℂ) ^ n * cprod (2 * R) (cprod R a a) (fun i => rev (a i)) n k) * e2 +
        (-I * (A : ℂ) * (B : ℂ) ^ n * cprod (4 * R) (cprod (3 * R) (cprod (2 * R) (cprod R a a) a)
          (fun i => rev (a i))) (fun i => rev (a i)) n k) * e3
    · rw [if_neg hk, if_neg hk]
      simp only [omMul, if_neg hk]
      rw [ha n k hk]
      simp

end PVNP.Eval

namespace PVNP.Discrete.SweepReg.Ev

open PVNP.Discrete PVNP.Discrete.Sweep PVNP.Discrete.SweepArith PVNP.Discrete.SweepReg RProg

/-- The order offset held in `OFS`, in words. -/
def oOf (Wb : ℕ) (σ : Fin KK → ℤ) : ℕ := (σ OFS).toNat / Wb

/-- The effect of the mode loop. -/
def fMloop (Wb W R Ev Km : ℕ) (σ : Fin KK → ℤ) : Fin KK → ℤ :=
  mstate σ Km Km (aNR σ Wb W R (oOf Wb σ) Ev Km) (aNI σ Wb W R (oOf Wb σ) Ev Km)
    (aVR σ Wb W R (oOf Wb σ) Ev Km) (aVI σ Wb W R (oOf Wb σ) Ev Km)

/-- The precondition of the mode loop. -/
def pMloop (Wb W R M Km Ev : ℕ) (N : ℕ) (σ : Fin KK → ℤ) : Prop :=
  σ O1 = 1 ∧ σ EX = Ev ∧ σ ZR = 0 ∧ σ WB = Wb ∧ σ W1 = W ∧ σ R2 = ((2 * R + 1 : ℕ) : ℤ) ∧
    σ RR = R ∧ σ D2B = ((Wb * (2 * R * (1 + W)) : ℕ) : ℤ) ∧
    σ C4 = ((Wb * (4 * R * (1 + W)) : ℕ) : ℤ) ∧ σ WW = ((Wb * (W * W) : ℕ) : ℤ) ∧
    (∃ o, σ OFS = ((Wb * o : ℕ) : ℤ) ∧ o + 6 * R * (1 + W) < M ∧
      o + W * W + 2 * R * (1 + W) ≤ M) ∧
    σ MSK = ((2 ^ Wb - 1 : ℕ) : ℤ) ∧ σ HLF = ((2 ^ Wb / 2 : ℕ) : ℤ) ∧
    σ S1 = 0 ∧ σ S2 = 0 ∧ σ S3 = 0 ∧ σ S4 = 0 ∧ σ I1 = 0 ∧ σ I2 = 0 ∧ σ P0 = 0 ∧ σ BC = 0 ∧ σ B5 = 0 ∧ σ BN = 0 ∧ σ BV = 0 ∧ σ K1 = 0 ∧ σ K2 = 0 ∧ σ WK = 0 ∧ σ XT = 0 ∧ σ WCR = 0 ∧ σ WCI = 0 ∧ σ WGR = 0 ∧ σ WGI = 0 ∧ σ TR = 0 ∧ σ TI = 0 ∧
    σ PP = 0 ∧ σ CNT = Km ∧ σ NR = 0 ∧ σ NI = 0 ∧ σ VR = 0 ∧ σ VI = 0 ∧
    1 ≤ N ∧ Wb ≤ N ∧ (2 ^ Wb) ^ M ≤ 2 ^ N ∧ 2 * Km < 2 ^ N ∧ Ev < 2 ^ N ∧
    (0 ≤ σ CR + Ev ∧ σ CR + Ev < (2 ^ Wb) ^ M) ∧ (0 ≤ σ CI + Ev ∧ σ CI + Ev < (2 ^ Wb) ^ M) ∧
    (0 ≤ σ GR + Ev ∧ σ GR + Ev < (2 ^ Wb) ^ M) ∧ (0 ≤ σ GI + Ev ∧ σ GI + Ev < (2 ^ Wb) ^ M)

def cMloop (Km : ℕ) (N : ℕ) (_ : Fin KK → ℤ) : ℕ := Km * (2 * N + 2 + mB N) + (2 * N + 2)

theorem aspec_mloop (Wb W R M Km Ev : ℕ) (hKm : Km = (2 * R + 1) * (2 * R + 1)) (hWb : 0 < Wb) :
    ASpec (.loop CNT mbody) (pMloop Wb W R M Km Ev) (fMloop Wb W R Ev Km) (cMloop Km) := by
  intro l σ hl ⟨hO1, hEX, hZR, hWB, hW1, hR2, hRR, hD2B, hC4, hWW, ⟨o, hOFS, hM1, hM2⟩, hMSK,
    hHLF, hS1, hS2, hS3, hS4, hI1, hI2, hP0, hBC, hB5, hBN, hBV, hK1, hK2, hWK, hXT, hWCR, hWCI, hWGR, hWGI, hTR, hTI, hPP, hCNT, hNR, hNI, hVR, hVI, h1N, hWbN,
    hMN, hKmN, hEvN, hCR, hCI, hGR, hGI⟩
  have hoo : oOf Wb σ = o := by
    unfold oOf; rw [hOFS, Int.toNat_natCast]; exact Nat.mul_div_cancel_left o hWb
  obtain ⟨l', c, r, n, v, k⟩ := run_mloop Wb W R o M Km Ev l.length σ hKm hO1 hEX hZR hWB hW1
    hR2 hRR hD2B hC4 hWW hOFS hMSK hHLF hS1 hS2 hS3 hS4 hI1 hI2 hP0 hBC hB5 hBN hBV hK1 hK2 hWK hXT hWCR hWCI hWGR hWGI hTR hTI hPP hCNT hNR hNI hVR hVI h1N hWbN hMN
    hKmN hM1 hM2 hEvN hCR hCI hGR hGI l rfl hl
  exact ⟨l', c, r, n, by rw [v]; unfold fMloop; rw [hoo], k⟩

open PVNP.Eval
open PVNP.Torus (Z2)

theorem sum_box_neg (R : ℕ) {M : Type*} [AddCommMonoid M] (G : Z2 → M) :
    ∑ k ∈ box R, G (-k) = ∑ k ∈ box R, G k :=
  Finset.sum_nbij' (fun k => -k) (fun k => -k) (fun _ hk => neg_mem_box hk)
    (fun _ hk => neg_mem_box hk) (fun k _ => neg_neg k) (fun k _ => neg_neg k) (fun _ _ => rfl)

theorem pow_ex (Wb e : ℕ) : (((2 ^ Wb : ℕ) : ℤ)) ^ e = (2 : ℤ) ^ (Wb * e) := by
  push_cast; rw [pow_mul]

/-- **One order of the recurrence on the packed registers.** The series registers plus the
accumulators of the mode loop are the Kronecker values of the series of order `n + 1`, for the
coefficients and for their conjugate reflection. -/
theorem level_sum (Wb W R n M Ev : ℕ) (σ0 : Fin KK → ℤ) (μs νs ξs : ℕ → ℤ)
    (C0 : Z2 → GaussianInt) (α β : ℤ) (hALP : σ0 ALP = α) (hBET : σ0 BET = β) (hW : 10 * R + 1 ≤ W) (hM : (5 * n + 1) * (W * W) ≤ M)
    (hEv : Ev = excess (2 ^ Wb) M) (hMU : σ0 MU = μs n)
    (hCR : σ0 CR = kv (2 ^ Wb) W R n (fun i k => (gco R (wdisp α β) μs νs ξs C0 i k).re))
    (hCI : σ0 CI = kv (2 ^ Wb) W R n (fun i k => (gco R (wdisp α β) μs νs ξs C0 i k).im))
    (hGR : σ0 GR = kv (2 ^ Wb) W (5 * R) (5 * n) (fun i k =>
      ξs n * (quin R (trunc' n fun i => gco R (wdisp α β) μs νs ξs C0 i) (trunc' n (grev fun i => gco R (wdisp α β) μs νs ξs C0 i)) i k).re - νs n * (cub R (trunc' n fun i => gco R (wdisp α β) μs νs ξs C0 i) (trunc' n (grev fun i => gco R (wdisp α β) μs νs ξs C0 i)) i k).re))
    (hGI : σ0 GI = kv (2 ^ Wb) W (5 * R) (5 * n) (fun i k =>
      ξs n * (quin R (trunc' n fun i => gco R (wdisp α β) μs νs ξs C0 i) (trunc' n (grev fun i => gco R (wdisp α β) μs νs ξs C0 i)) i k).im - νs n * (cub R (trunc' n fun i => gco R (wdisp α β) μs νs ξs C0 i) (trunc' n (grev fun i => gco R (wdisp α β) μs νs ξs C0 i)) i k).im))
    (hbC : ∀ i ≤ n, ∀ k ∈ box R, inW Wb (gco R (wdisp α β) μs νs ξs C0 i k).re ∧ inW Wb (gco R (wdisp α β) μs νs ξs C0 i k).im)
    (hbG : ∀ i ≤ 5 * n, ∀ k ∈ box (5 * R),
      inW Wb (ξs n * (quin R (trunc' n fun i => gco R (wdisp α β) μs νs ξs C0 i) (trunc' n (grev fun i => gco R (wdisp α β) μs νs ξs C0 i)) i k).re - νs n * (cub R (trunc' n fun i => gco R (wdisp α β) μs νs ξs C0 i) (trunc' n (grev fun i => gco R (wdisp α β) μs νs ξs C0 i)) i k).re) ∧
      inW Wb (ξs n * (quin R (trunc' n fun i => gco R (wdisp α β) μs νs ξs C0 i) (trunc' n (grev fun i => gco R (wdisp α β) μs νs ξs C0 i)) i k).im - νs n * (cub R (trunc' n fun i => gco R (wdisp α β) μs νs ξs C0 i) (trunc' n (grev fun i => gco R (wdisp α β) μs νs ξs C0 i)) i k).im)) :
    kv (2 ^ Wb) W R n (fun i k => (gco R (wdisp α β) μs νs ξs C0 i k).re) +
        aNR σ0 Wb W R (n * (W * W)) Ev ((2 * R + 1) * (2 * R + 1)) =
      kv (2 ^ Wb) W R (n + 1) (fun i k => (gco R (wdisp α β) μs νs ξs C0 i k).re) ∧
    kv (2 ^ Wb) W R n (fun i k => (gco R (wdisp α β) μs νs ξs C0 i k).im) +
        aNI σ0 Wb W R (n * (W * W)) Ev ((2 * R + 1) * (2 * R + 1)) =
      kv (2 ^ Wb) W R (n + 1) (fun i k => (gco R (wdisp α β) μs νs ξs C0 i k).im) ∧
    kv (2 ^ Wb) W R n (fun i k => (grev (fun i => gco R (wdisp α β) μs νs ξs C0 i) i k).re) +
        aVR σ0 Wb W R (n * (W * W)) Ev ((2 * R + 1) * (2 * R + 1)) =
      kv (2 ^ Wb) W R (n + 1) (fun i k => (grev (fun i => gco R (wdisp α β) μs νs ξs C0 i) i k).re) ∧
    kv (2 ^ Wb) W R n (fun i k => (grev (fun i => gco R (wdisp α β) μs νs ξs C0 i) i k).im) +
        aVI σ0 Wb W R (n * (W * W)) Ev ((2 * R + 1) * (2 * R + 1)) =
      kv (2 ^ Wb) W R (n + 1) (fun i k => (grev (fun i => gco R (wdisp α β) μs νs ξs C0 i) i k).im) := by
  have mw := fun j hj => mode_words Wb W R n M Ev σ0 μs νs ξs C0 hW hM hEv hMU
    (by rw [hALP, hBET]; exact hCR) (by rw [hALP, hBET]; exact hCI)
    (by rw [hALP, hBET]; exact hGR) (by rw [hALP, hBET]; exact hGI)
    (by rw [hALP, hBET]; exact hbC) (by rw [hALP, hBET]; exact hbG) j hj
  simp only [hALP, hBET] at mw
  set C : ℕ → Z2 → GaussianInt := fun i => gco R (wdisp α β) μs νs ξs C0 i with hCdef
  have hJ : ∀ j ∈ Finset.range ((2 * R + 1) * (2 * R + 1)), j < (2 * R + 1) * (2 * R + 1) :=
    fun j hj => Finset.mem_range.1 hj
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [kv_succ]; congr 1
    unfold aNR
    rw [Finset.sum_congr rfl fun j hj => by rw [(mw j (hJ j hj)).1, mBN_eq, Int.toNat_natCast],
      ← sum_box_eq R (fun k => (C (n + 1) k).re * (2 : ℤ) ^ (Wb * ex W R (n + 1) k))]
    exact Finset.sum_congr rfl fun k _ => by rw [pow_ex]
  · rw [kv_succ]; congr 1
    unfold aNI
    rw [Finset.sum_congr rfl fun j hj => by rw [(mw j (hJ j hj)).2, mBN_eq, Int.toNat_natCast],
      ← sum_box_eq R (fun k => (0 - -(C (n + 1) k).im) * (2 : ℤ) ^ (Wb * ex W R (n + 1) k))]
    exact Finset.sum_congr rfl fun k _ => by rw [pow_ex]; ring
  · rw [kv_succ]; congr 1
    unfold aVR
    rw [Finset.sum_congr rfl fun j hj => by
        rw [(mw j (hJ j hj)).1, mBV_eq Wb W R n j (hJ j hj), Int.toNat_natCast],
      ← sum_box_eq R (fun k => (C (n + 1) k).re * (2 : ℤ) ^ (Wb * ex W R (n + 1) (-k))),
      ← sum_box_neg R]
    exact Finset.sum_congr rfl fun k _ => by rw [pow_ex, neg_neg]; simp [grev]
  · rw [kv_succ]; congr 1
    unfold aVI
    rw [Finset.sum_congr rfl fun j hj => by
        rw [(mw j (hJ j hj)).2, mBV_eq Wb W R n j (hJ j hj), Int.toNat_natCast],
      ← sum_box_eq R (fun k => -(C (n + 1) k).im * (2 : ℤ) ^ (Wb * ex W R (n + 1) (-k))),
      ← sum_box_neg R]
    exact Finset.sum_congr rfl fun k _ => by rw [pow_ex, neg_neg]; simp [grev]

/-! ### The products of one order on the packed registers -/

theorem gz_kv (Wb W R n : ℕ) (C : ℕ → Z2 → GaussianInt) (σ : Fin KK → ℤ) (a b : Fin KK)
    (ha : σ a = kv (2 ^ Wb) W R n (fun i k => (C i k).re))
    (hb : σ b = kv (2 ^ Wb) W R n (fun i k => (C i k).im)) :
    gz σ a b = kv (2 ^ Wb) W R n (trunc' n C) := by
  rw [kv_trunc']
  apply Zsqrtd.ext
  · rw [kv_re]; exact ha
  · rw [kv_im]; exact hb

/-- **The products written by `lprod`** are the Kronecker values of the combined nonlinearity of
the series truncated at order `n`. -/
theorem lprod_kv (Wb W R n : ℕ) (C : ℕ → Z2 → GaussianInt) (hC : BoxSupp R C)
    (σ : Fin KK → ℤ) (ν ξ : ℤ)
    (hCR : σ CR = kv (2 ^ Wb) W R n (fun i k => (C i k).re))
    (hCI : σ CI = kv (2 ^ Wb) W R n (fun i k => (C i k).im))
    (hDR : σ DR = kv (2 ^ Wb) W R n (fun i k => (grev C i k).re))
    (hDI : σ DI = kv (2 ^ Wb) W R n (fun i k => (grev C i k).im))
    (hXI : σ XI = ξ) (hNU : σ NU = ν) (hD2B : σ D2B = ((Wb * (2 * R * (1 + W)) : ℕ) : ℤ)) :
    fLprod σ GR = kv (2 ^ Wb) W (5 * R) (5 * n) (fun i k =>
        ξ * (quin R (trunc' n C) (trunc' n (grev C)) i k).re -
          ν * (cub R (trunc' n C) (trunc' n (grev C)) i k).re) ∧
      fLprod σ GI = kv (2 ^ Wb) W (5 * R) (5 * n) (fun i k =>
        ξ * (quin R (trunc' n C) (trunc' n (grev C)) i k).im -
          ν * (cub R (trunc' n C) (trunc' n (grev C)) i k).im) := by
  have hc := gz_kv Wb W R n C σ CR CI hCR hCI
  have hd := gz_kv Wb W R n (grev C) σ DR DI hDR hDI
  have hp := kv_level_products Wb W R n (supp_trunc' hC n) (supp_trunc' (grev_boxSupp hC) n) ν ξ
  rw [← hc, ← hd] at hp
  simp only [fLprod, Function.update_apply]
  simp +decide only [if_true, if_false, hXI, hNU, hD2B, Int.toNat_natCast]
  exact hp

/-! ### One order: registers, programs and effects -/

abbrev BMU : Fin KK := 69
abbrev BNU : Fin KK := 70
abbrev SGN : Fin KK := 71
abbrev BXI : Fin KK := 72
abbrev NP1 : Fin KK := 73
abbrev KM : Fin KK := 74
abbrev LC : Fin KK := 75
abbrev REM : Fin KK := 76

theorem ASpec.congrF {P : RProg KK} {p : ℕ → (Fin KK → ℤ) → Prop} {F G : (Fin KK → ℤ) → Fin KK → ℤ}
    {C : ℕ → (Fin KK → ℤ) → ℕ} (h : ASpec P p F C) (hFG : ∀ σ, F σ = G σ) : ASpec P p G C := by
  intro l σ hl hp
  obtain ⟨l', c, r, n, v, k⟩ := h l σ hl hp
  exact ⟨l', c, r, n, by rw [v, hFG], k⟩

/-- The scalars of one order: `μ = B_μ/(n+1)`, `ν = s (B_ν/(n+1))`, `ξ = B_ξ/(n+1)`. -/
def lpre : RProg KK :=
  .seq (cdiv MU REM BMU NP1 S1 S2 S3 S4 O1) <| .seq (clr REM) <|
  .seq (cdiv NU REM BNU NP1 S1 S2 S3 S4 O1) <| .seq (clr REM) <|
  .seq (cmul NU SGN NU S1 S2 S3) <| .seq (cdiv XI REM BXI NP1 S1 S2 S3 S4 O1) <| clr REM

def fLpre (σ : Fin KK → ℤ) : Fin KK → ℤ :=
  Function.update (Function.update (Function.update (Function.update σ MU (σ BMU / σ NP1)) NU
    (σ SGN * (σ BNU / σ NP1))) XI (σ BXI / σ NP1)) REM 0

def pLpre (N : ℕ) (σ : Fin KK → ℤ) : Prop :=
  1 ≤ N ∧ σ O1 = 1 ∧ 1 ≤ σ NP1 ∧ σ NP1 < 2 ^ N ∧ 0 ≤ σ BMU ∧ 2 * σ BMU < 2 ^ N ∧
    0 ≤ σ BNU ∧ 2 * σ BNU < 2 ^ N ∧ 0 ≤ σ BXI ∧ 2 * σ BXI < 2 ^ N ∧
    σ S1 = 0 ∧ σ S2 = 0 ∧ σ S3 = 0 ∧ σ S4 = 0 ∧ σ REM = 0

def cLpre (N : ℕ) (_ : Fin KK → ℤ) : ℕ :=
  3 * (16 * (N + 1) * (2 * N + 2) + 4 * (2 * N + 2)) + mulCost N + 3 * (2 * N + 2)

set_option linter.unusedSimpArgs false in
theorem aspec_lpre : ASpec lpre pLpre fLpre cLpre := by
  have h := (aspec_cdiv (q := MU) (r := REM) (a := BMU) (d := NP1) (D := S1) (s := S2) (f := S3)
    (m := S4) (o := O1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).seq <| (aspec_clr REM).seq <|
    (aspec_cdiv (q := NU) (r := REM) (a := BNU) (d := NP1) (D := S1) (s := S2) (f := S3)
    (m := S4) (o := O1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).seq <| (aspec_clr REM).seq <|
    (aspec_mul (p := NU) (a := SGN) (b := NU) (x := S1) (y := S2) (t := S3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).seq <|
    (aspec_cdiv (q := XI) (r := REM) (a := BXI) (d := NP1) (D := S1) (s := S2) (f := S3)
    (m := S4) (o := O1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).seq (aspec_clr REM)
  refine ASpec.congrF (ASpec.mono h fun N σ hp => ⟨?_, ?_⟩) fun σ => ?_
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, -⟩ := hp
    simp +decide only [pCdiv, pT, pMul, fCdiv, fClr, fMul, Function.update_apply, if_true,
      if_false, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, and_self]
  · simp only [cCdiv, cP, cMul, cLpre]; omega
  · funext m
    by_cases hm : m ∈ [MU, NU, XI, REM]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;>
        simp +decide only [fLpre, fCdiv, fClr, fMul, Function.update_apply, if_true, if_false]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
      obtain ⟨h1, h2, h3, h4⟩ := hm
      simp only [fLpre, fCdiv, fClr, fMul, Function.update_apply, h1, h2, h3, h4, if_false]

/-- Merge the new order into the series and advance the order. -/
def lpost : RProg KK :=
  .seq (.prim (.add CR CR NR)) <|
  .seq (.prim (.add CI CI NI)) <|
  .seq (.prim (.add DR DR VR)) <|
  .seq (.prim (.add DI DI VI)) <|
  .seq (clr NR) <|
  .seq (clr NI) <|
  .seq (clr VR) <|
  .seq (clr VI) <|
  .seq (clr PP) <|
  .seq (clr GR) <|
  .seq (clr GI) <|
  .seq (clr MU) <|
  .seq (clr NU) <|
  .seq (clr XI) <|
  .seq (.prim (.add OFS OFS WW)) <|
  .seq (.prim (.add NP1 NP1 O1)) <|
  (.prim (.sub LC LC O1))

def fLpost (σ : Fin KK → ℤ) : Fin KK → ℤ :=
  Function.update (Function.update (Function.update (Function.update (Function.update
  (Function.update (Function.update (Function.update (Function.update (Function.update
  (Function.update (Function.update (Function.update (Function.update (Function.update
  (Function.update (Function.update σ CR (σ CR + σ NR)) CI (σ CI + σ NI)) DR (σ DR + σ VR)) DI
    (σ DI + σ VI)) NR 0) NI 0) VR 0) VI 0) PP 0) GR 0) GI 0) MU 0) NU 0) XI 0) OFS
    (σ OFS + σ WW)) NP1 (σ NP1 + σ O1)) LC (σ LC - σ O1)

def cLpost (N : ℕ) (_ : Fin KK → ℤ) : ℕ := 17 * (2 * N + 2)

theorem aspec_lpost : ASpec lpost pT fLpost cLpost := by
  have h := (aspec_add CR CR NR).seq <|
    (aspec_add CI CI NI).seq <|
    (aspec_add DR DR VR).seq <|
    (aspec_add DI DI VI).seq <|
    (aspec_clr NR).seq <|
    (aspec_clr NI).seq <|
    (aspec_clr VR).seq <|
    (aspec_clr VI).seq <|
    (aspec_clr PP).seq <|
    (aspec_clr GR).seq <|
    (aspec_clr GI).seq <|
    (aspec_clr MU).seq <|
    (aspec_clr NU).seq <|
    (aspec_clr XI).seq <|
    (aspec_add OFS OFS WW).seq <|
    (aspec_add NP1 NP1 O1).seq <|
    (aspec_sub LC LC O1)
  refine ASpec.congrF (ASpec.mono h fun N σ _ => ⟨?_, ?_⟩) fun σ => ?_
  · simp only [pT, and_self]
  · simp only [cP, cLpost]; omega
  · funext m
    by_cases hm : m ∈ [CR, CI, DR, DI, NR, NI, VR, VI, PP, GR, GI, MU, NU, XI, OFS, NP1, LC]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp +decide only [fLpost, fAdd, fSub, fClr, Function.update_apply, if_true, if_false]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
      obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := hm
      simp only [fLpost, fAdd, fSub, fClr, Function.update_apply, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, if_false]

/-- **One order of the recurrence.** -/
def lbody : RProg KK := .seq lpre (.seq lprod (.seq (mov CNT KM) (.seq (.loop CNT mbody) lpost)))

/-- The effect of one order. -/
def FLB (Wb W R Ev Km : ℕ) (σ : Fin KK → ℤ) : Fin KK → ℤ :=
  fLpost (fMloop Wb W R Ev Km (fMov CNT KM (fLprod (fLpre σ))))

/-- The cost bound of one order. -/
def BL (Km N : ℕ) : ℕ :=
  3 * (16 * (N + 1) * (2 * N + 2) + 4 * (2 * N + 2)) + mulCost N + 3 * (2 * N + 2) +
    (24 * mulCost N + 2 * (N * (3 * (2 * N + 2))) + 36 * (2 * N + 2)) + (2 * N + 2) +
    (Km * (2 * N + 2 + mB N) + (2 * N + 2)) + 17 * (2 * N + 2)

/-- The per-order scalars `μ_n`, `ν_n`, `ξ_n`. -/
def muS (σI : Fin KK → ℤ) (n : ℕ) : ℤ := σI BMU / ((n + 1 : ℕ) : ℤ)
def nuS (σI : Fin KK → ℤ) (n : ℕ) : ℤ := σI SGN * (σI BNU / ((n + 1 : ℕ) : ℤ))
def xiS (σI : Fin KK → ℤ) (n : ℕ) : ℤ := σI BXI / ((n + 1 : ℕ) : ℤ)

/-- The integer Taylor coefficients computed by the level loop. -/
def gC (σI : Fin KK → ℤ) (R : ℕ) (C0 : Z2 → GaussianInt) : ℕ → Z2 → GaussianInt :=
  fun i => gco R (wdisp (σI ALP) (σI BET)) (muS σI) (nuS σI) (xiS σI) C0 i

/-- The register file at the start of order `n`. -/
def lstate (σI : Fin KK → ℤ) (Wb W R q : ℕ) (C0 : Z2 → GaussianInt) (n : ℕ) : Fin KK → ℤ :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update σI OFS ((Wb * (n * (W * W)) : ℕ) : ℤ)) NP1 ((n + 1 : ℕ) : ℤ))
    LC ((q - n : ℕ) : ℤ)) CR (kv (2 ^ Wb) W R n (fun i k => (gC σI R C0 i k).re))) CI
    (kv (2 ^ Wb) W R n (fun i k => (gC σI R C0 i k).im))) DR
    (kv (2 ^ Wb) W R n (fun i k => (grev (gC σI R C0) i k).re))) DI
    (kv (2 ^ Wb) W R n (fun i k => (grev (gC σI R C0) i k).im))

theorem W_bound6 {R W : ℕ} (hW : 10 * R + 1 ≤ W) : 6 * R * (1 + W) < W * W := by nlinarith

theorem W_bound2 {R W : ℕ} (hW : 10 * R + 1 ≤ W) : 2 * R * (1 + W) < W * W := by nlinarith

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 16000000 in
/-- **The level loop: the integer Taylor recurrence on the TM.** From the register file holding
the packed order-0 data and the constants, the loop over the orders `n < q` ends with the series
registers holding the Kronecker values of the integer Taylor coefficients `gco` of orders `≤ q`
and of their conjugate reflections, at the exact cost `q (2N + 2 + B_L) + 2N + 2`. -/
theorem run_levels (Wb W R q M Km Ev N : ℕ) (σI : Fin KK → ℤ) (C0 : Z2 → GaussianInt)
    (hC0 : ∀ k ∉ box R, C0 k = 0)
    (hKm : Km = (2 * R + 1) * (2 * R + 1)) (hWb : 0 < Wb) (hW : 10 * R + 1 ≤ W)
    (hM : (5 * q + 1) * (W * W) ≤ M) (hEv : Ev = excess (2 ^ Wb) M)
    (hO1 : σI O1 = 1) (hEX : σI EX = Ev) (hZR : σI ZR = 0) (hWB : σI WB = Wb) (hW1 : σI W1 = W)
    (hR2 : σI R2 = ((2 * R + 1 : ℕ) : ℤ)) (hRR : σI RR = R)
    (hD2B : σI D2B = ((Wb * (2 * R * (1 + W)) : ℕ) : ℤ))
    (hC4 : σI C4 = ((Wb * (4 * R * (1 + W)) : ℕ) : ℤ))
    (hWW : σI WW = ((Wb * (W * W) : ℕ) : ℤ))
    (hMSK : σI MSK = ((2 ^ Wb - 1 : ℕ) : ℤ)) (hHLF : σI HLF = ((2 ^ Wb / 2 : ℕ) : ℤ))
    (hKM : σI KM = Km)
    (hBMU : 0 ≤ σI BMU ∧ 2 * σI BMU < 2 ^ N) (hBNU : 0 ≤ σI BNU ∧ 2 * σI BNU < 2 ^ N)
    (hBXI : 0 ≤ σI BXI ∧ 2 * σI BXI < 2 ^ N)
    (hz : ∀ i ∈ [S1, S2, S3, S4, T1, T2, P1R, P1I, CUR, CUI, Q2R, Q2I, Q3R, Q3I, GR, GI, MU, NU, XI, REM, CNT, PP, NR, NI, VR, VI, I1, I2, P0, BC, B5, BN, BV, K1, K2, WK, XT, WCR, WCI, WGR, WGI, TR, TI], σI i = 0)
    (h1N : 1 ≤ N) (hWbN : Wb ≤ N) (hMN : (2 ^ Wb) ^ M ≤ 2 ^ N) (hKmN : 2 * Km < 2 ^ N)
    (hEvN : Ev < 2 ^ N) (hDN : Wb * (2 * R * (1 + W)) ≤ N) (hqN : q + 1 < 2 ^ N)
    (hbC : ∀ i ≤ q, ∀ k ∈ box R, inW Wb (gC σI R C0 i k).re ∧ inW Wb (gC σI R C0 i k).im)
    (hbG : ∀ n < q, ∀ i ≤ 5 * n, ∀ k ∈ box (5 * R),
      inW Wb (xiS σI n * (quin R (trunc' n (gC σI R C0)) (trunc' n (grev (gC σI R C0))) i k).re - nuS σI n * (cub R (trunc' n (gC σI R C0)) (trunc' n (grev (gC σI R C0))) i k).re) ∧
      inW Wb (xiS σI n * (quin R (trunc' n (gC σI R C0)) (trunc' n (grev (gC σI R C0))) i k).im - nuS σI n * (cub R (trunc' n (gC σI R C0)) (trunc' n (grev (gC σI R C0))) i k).im))
    (l : List (RC KK)) (hl : l.length = N)
    (hr : rv l = fun i => tc N (lstate σI Wb W R q C0 0 i)) :
    ∃ l' c, Run (.loop LC lbody) l l' c ∧ l'.length = N ∧
      rv l' = (fun i => tc N (lstate σI Wb W R q C0 q i)) ∧
      c ≤ q * (2 * N + 2 + BL Km N) + (2 * N + 2) := by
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
  have hB : ASpec lbody _ (FLB Wb W R Ev Km) _ :=
    aspec_lpre.seq (aspec_lprod.seq ((aspec_mov CNT KM).seq
      ((aspec_mloop Wb W R M Km Ev hKm hWb).seq aspec_lpost)))
  set Inv : ℕ → (Fin KK → ℤ) → Prop :=
    fun k σ => k ≤ q ∧ σ = lstate σI Wb W R q C0 (q - k) with hInv
  have hj : ∀ k σ, Inv k σ → σ LC = k ∧ (k : ℤ) < 2 ^ N := by
    rintro k σ ⟨hk, rfl⟩
    refine ⟨?_, ?_⟩
    · simp +decide only [lstate, Function.update_apply, if_true, if_false]
      rw [Nat.sub_sub_self hk]
    · have h1 : (k : ℤ) ≤ q := by exact_mod_cast hk
      have h2 : ((q + 1 : ℕ) : ℤ) < 2 ^ N := by exact_mod_cast hqN
      push_cast at h2; omega
  have hWM : Wb * M ≤ N := by
    rw [← pow_mul] at hMN; exact (Nat.pow_le_pow_iff_right (by norm_num)).1 hMN
  obtain ⟨l', c, r, n, v, ⟨-, hfin⟩, k⟩ := aspec_loop hB N (BL Km N) Inv hj (by
      rintro k σ ⟨hk, rfl⟩
      have hnq : q - (k + 1) < q := by omega
      have hk' : q - k = q - (k + 1) + 1 := by omega
      generalize q - (k + 1) = n at hnq hk' ⊢
      set L := lstate σI Wb W R q C0 n with hL
      have hM5 : (5 * n + 1) * (W * W) ≤ M := le_trans (Nat.mul_le_mul_right _ (by omega)) hM
      have hM1 : (n + 1) * (W * W) ≤ M := le_trans (Nat.mul_le_mul_right _ (by omega)) hM5
      have hbCn : ∀ i ≤ n, ∀ k ∈ box R, inW Wb (gC σI R C0 i k).re ∧ inW Wb (gC σI R C0 i k).im :=
        fun i hi k hk => hbC i (by omega) k hk
      have rC := kv_read Wb W R n M (fun i k => (gC σI R C0 i k).re) (by omega) hM1
        (fun i hi k hk => (hbCn i hi k hk).1)
      have rCI := kv_read Wb W R n M (fun i k => (gC σI R C0 i k).im) (by omega) hM1
        (fun i hi k hk => (hbCn i hi k hk).2)
      have rG := kv_read Wb W (5 * R) (5 * n) M
        (fun i k => xiS σI n * (quin R (trunc' n (gC σI R C0)) (trunc' n (grev (gC σI R C0))) i k).re - nuS σI n * (cub R (trunc' n (gC σI R C0)) (trunc' n (grev (gC σI R C0))) i k).re) (by omega) (by simpa [add_comm] using hM5)
        (fun i hi k hk => (hbG n hnq i hi k hk).1)
      have rGI := kv_read Wb W (5 * R) (5 * n) M
        (fun i k => xiS σI n * (quin R (trunc' n (gC σI R C0)) (trunc' n (grev (gC σI R C0))) i k).im - nuS σI n * (cub R (trunc' n (gC σI R C0)) (trunc' n (grev (gC σI R C0))) i k).im) (by omega) (by simpa [add_comm] using hM5)
        (fun i hi k hk => (hbG n hnq i hi k hk).2)
      have hsupp : BoxSupp R (gC σI R C0) := gco_boxSupp R _ _ _ _ C0 hC0
      have hGv := lprod_kv Wb W R n (gC σI R C0) hsupp (fLpre L) (nuS σI n) (xiS σI n)
        (by simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false]) (by simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false]) (by simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false]) (by simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false])
        (by simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, xiS]) (by simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, nuS])
        (by simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, hD2B])
      have f2GR : fMov CNT KM (fLprod (fLpre L)) GR = kv (2 ^ Wb) W (5 * R) (5 * n)
          (fun i k => xiS σI n * (quin R (trunc' n (gC σI R C0)) (trunc' n (grev (gC σI R C0))) i k).re - nuS σI n * (cub R (trunc' n (gC σI R C0)) (trunc' n (grev (gC σI R C0))) i k).re) := by
        rw [← hGv.1]; simp +decide only [fMov, Function.update_apply, if_false]
      have f2GI : fMov CNT KM (fLprod (fLpre L)) GI = kv (2 ^ Wb) W (5 * R) (5 * n)
          (fun i k => xiS σI n * (quin R (trunc' n (gC σI R C0)) (trunc' n (grev (gC σI R C0))) i k).im - nuS σI n * (cub R (trunc' n (gC σI R C0)) (trunc' n (grev (gC σI R C0))) i k).im) := by
        rw [← hGv.2]; simp +decide only [fMov, Function.update_apply, if_false]
      have hLp : ∀ m, m ≠ GR → m ≠ GI → fLprod (fLpre L) m = fLpre L m := fun m h1 h2 => by
        simp only [fLprod, Function.update_apply, h1, h2, if_false]
      have hσ2 : ∀ m, m ≠ CNT → m ≠ GR → m ≠ GI → fMov CNT KM (fLprod (fLpre L)) m = fLpre L m :=
        fun m h1 h2 h3 => by simp only [fMov, fLprod, Function.update_apply, h1, h2, h3, if_false]
      have W6 : 6 * R * (1 + W) < W * W := W_bound6 hW
      have W2 : 2 * R * (1 + W) < W * W := W_bound2 hW
      have hnW : n * (W * W) + W * W + W * W ≤ M := by
        have : (n + 2) * (W * W) ≤ M := le_trans (Nat.mul_le_mul_right _ (by omega)) hM
        rw [show n * (W * W) + W * W + W * W = (n + 2) * (W * W) by ring]; exact this
      refine ⟨⟨?_, ?_, trivial, ?_, trivial⟩, ?_, ?_⟩
      · -- the scalars of the order
        have hn1 : ((n + 1 : ℕ) : ℤ) < 2 ^ N := by
          have : ((q + 1 : ℕ) : ℤ) < 2 ^ N := by exact_mod_cast hqN
          have : ((n + 1 : ℕ) : ℤ) ≤ ((q + 1 : ℕ) : ℤ) := by exact_mod_cast (by omega)
          omega
        refine ⟨h1N, by simp +decide only [hL, lstate, Function.update_apply, if_true, if_false, hO1], by simp +decide only [hL, lstate, Function.update_apply, if_true, if_false]; omega,
          by simp +decide only [hL, lstate, Function.update_apply, if_true, if_false]; exact hn1, by simp +decide only [hL, lstate, Function.update_apply, if_true, if_false]; exact hBMU.1,
          by simp +decide only [hL, lstate, Function.update_apply, if_true, if_false]; exact hBMU.2, by simp +decide only [hL, lstate, Function.update_apply, if_true, if_false]; exact hBNU.1,
          by simp +decide only [hL, lstate, Function.update_apply, if_true, if_false]; exact hBNU.2, by simp +decide only [hL, lstate, Function.update_apply, if_true, if_false]; exact hBXI.1,
          by simp +decide only [hL, lstate, Function.update_apply, if_true, if_false]; exact hBXI.2, by simp +decide only [hL, lstate, Function.update_apply, if_true, if_false, zS1],
          by simp +decide only [hL, lstate, Function.update_apply, if_true, if_false, zS2], by simp +decide only [hL, lstate, Function.update_apply, if_true, if_false, zS3],
          by simp +decide only [hL, lstate, Function.update_apply, if_true, if_false, zS4], by simp +decide only [hL, lstate, Function.update_apply, if_true, if_false, zREM]⟩
      · -- the products
        refine ⟨by simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zS1], by simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zS2], by simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zS3], by simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zS4],
          by simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zT1], by simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zT2], by simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zP1R], by simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zP1I],
          by simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zCUR], by simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zCUI], by simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zQ2R], by simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zQ2I],
          by simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zQ3R], by simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zQ3I], by simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zGR], by simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zGI],
          by simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, hO1], h1N, by simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, hD2B]; positivity,
          by simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, hD2B]; exact_mod_cast hDN⟩
      · -- the mode loop
        refine ⟨by rw [hσ2 O1 (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, hO1],
          by rw [hσ2 EX (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, hEX],
          by rw [hσ2 ZR (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, hZR],
          by rw [hσ2 WB (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, hWB],
          by rw [hσ2 W1 (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, hW1],
          by rw [hσ2 R2 (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, hR2],
          by rw [hσ2 RR (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, hRR],
          by rw [hσ2 D2B (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, hD2B],
          by rw [hσ2 C4 (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, hC4],
          by rw [hσ2 WW (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, hWW],
          ⟨n * (W * W), by rw [hσ2 OFS (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false],
            by omega, by omega⟩,
          by rw [hσ2 MSK (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, hMSK],
          by rw [hσ2 HLF (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, hHLF],
          by rw [hσ2 S1 (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zS1],
          by rw [hσ2 S2 (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zS2],
          by rw [hσ2 S3 (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zS3],
          by rw [hσ2 S4 (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zS4],
          by rw [hσ2 I1 (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zI1],
          by rw [hσ2 I2 (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zI2],
          by rw [hσ2 P0 (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zP0],
          by rw [hσ2 BC (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zBC],
          by rw [hσ2 B5 (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zB5],
          by rw [hσ2 BN (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zBN],
          by rw [hσ2 BV (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zBV],
          by rw [hσ2 K1 (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zK1],
          by rw [hσ2 K2 (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zK2],
          by rw [hσ2 WK (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zWK],
          by rw [hσ2 XT (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zXT],
          by rw [hσ2 WCR (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zWCR],
          by rw [hσ2 WCI (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zWCI],
          by rw [hσ2 WGR (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zWGR],
          by rw [hσ2 WGI (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zWGI],
          by rw [hσ2 TR (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zTR],
          by rw [hσ2 TI (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zTI],
          by rw [hσ2 PP (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zPP],
          (by simp +decide only [fMov, Function.update_apply, if_true]; rw [hLp KM (by decide) (by decide)]; simp +decide only [fLpre, hL, lstate, Function.update_apply, if_true, if_false, hKM]),
          by rw [hσ2 NR (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zNR],
          by rw [hσ2 NI (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zNI],
          by rw [hσ2 VR (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zVR],
          by rw [hσ2 VI (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, zVI],
          h1N, hWbN, hMN, hKmN, hEvN, ?_, ?_, ?_, ?_⟩
        · rw [hσ2 CR (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false]; rw [hEv]
          exact ⟨rC.1, rC.2.1⟩
        · rw [hσ2 CI (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false]; rw [hEv]
          exact ⟨rCI.1, rCI.2.1⟩
        · rw [f2GR, hEv]; exact ⟨rG.1, rG.2.1⟩
        · rw [f2GI, hEv]; exact ⟨rGI.1, rGI.2.1⟩
      · -- the cost
        simp only [cLpre, cLprod, cP, cMloop, cLpost, BL]
        exact le_of_eq (by ring)
      · refine ⟨by omega, ?_⟩
        rw [hk']
        unfold FLB
        have f2CR : fMov CNT KM (fLprod (fLpre L)) CR = kv (2 ^ Wb) W R n (fun i k => (gC σI R C0 i k).re) := by rw [hσ2 CR (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false]
        have f2CI : fMov CNT KM (fLprod (fLpre L)) CI = kv (2 ^ Wb) W R n (fun i k => (gC σI R C0 i k).im) := by rw [hσ2 CI (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false]
        have f2DR : fMov CNT KM (fLprod (fLpre L)) DR = kv (2 ^ Wb) W R n (fun i k => (grev (gC σI R C0) i k).re) := by rw [hσ2 DR (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false]
        have f2DI : fMov CNT KM (fLprod (fLpre L)) DI = kv (2 ^ Wb) W R n (fun i k => (grev (gC σI R C0) i k).im) := by rw [hσ2 DI (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false]
        have f2MU : fMov CNT KM (fLprod (fLpre L)) MU = muS σI n := by rw [hσ2 MU (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, muS]
        have f2ALP : fMov CNT KM (fLprod (fLpre L)) ALP = σI ALP := by rw [hσ2 ALP (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false]
        have f2BET : fMov CNT KM (fLprod (fLpre L)) BET = σI BET := by rw [hσ2 BET (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false]
        have f2OFS : fMov CNT KM (fLprod (fLpre L)) OFS = ((Wb * (n * (W * W)) : ℕ) : ℤ) := by rw [hσ2 OFS (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false]
        have f2WW : fMov CNT KM (fLprod (fLpre L)) WW = ((Wb * (W * W) : ℕ) : ℤ) := by rw [hσ2 WW (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, hWW]
        have f2NP1 : fMov CNT KM (fLprod (fLpre L)) NP1 = ((n + 1 : ℕ) : ℤ) := by rw [hσ2 NP1 (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false]
        have f2O1 : fMov CNT KM (fLprod (fLpre L)) O1 = 1 := by rw [hσ2 O1 (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false, hO1]
        have f2LC : fMov CNT KM (fLprod (fLpre L)) LC = ((q - n : ℕ) : ℤ) := by rw [hσ2 LC (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false]
        have f2REM : fMov CNT KM (fLprod (fLpre L)) REM = 0 := by rw [hσ2 REM (by decide) (by decide) (by decide)]; simp +decide only [fMov, fLpre, hL, lstate, Function.update_apply, if_true, if_false]
        have f2fr : ∀ m, m ≠ CNT → m ≠ GR → m ≠ GI → m ≠ MU → m ≠ NU → m ≠ XI → m ≠ REM → m ≠ OFS → m ≠ NP1 → m ≠ LC → m ≠ CR → m ≠ CI → m ≠ DR → m ≠ DI → fMov CNT KM (fLprod (fLpre L)) m = σI m := by
          intro m a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
          rw [hσ2 m a0 a1 a2]
          simp only [fLpre, hL, lstate, Function.update_apply, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, if_false]
        have hoo : oOf Wb (fMov CNT KM (fLprod (fLpre L))) = n * (W * W) := by
          unfold oOf; rw [f2OFS, Int.toNat_natCast]; exact Nat.mul_div_cancel_left _ hWb
        have LSn := level_sum Wb W R n M Ev (fMov CNT KM (fLprod (fLpre L))) (muS σI) (nuS σI) (xiS σI) C0 (σI ALP)
          (σI BET) f2ALP f2BET hW hM5 hEv f2MU f2CR f2CI f2GR f2GI hbCn (hbG n hnq)
        generalize fMov CNT KM (fLprod (fLpre L)) = σ2 at f2CR f2CI f2DR f2DI f2MU f2ALP f2BET f2OFS f2WW f2NP1 f2O1 f2LC f2REM f2fr hoo LSn ⊢
        funext m
        by_cases hm : m ∈ [CR, CI, DR, DI, OFS, NP1, LC, NR, NI, VR, VI, PP, GR, GI, MU, NU, XI, CNT, REM]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals simp +decide only [fLpost, fMloop, mstate, lstate, Function.update_apply, if_true, if_false, zNR, zNI, zVR, zVI, zPP, zGR, zGI, zMU, zNU, zXI, zCNT, zREM, f2REM, Nat.sub_self, Nat.cast_zero]
          · rw [f2CR, hoo, hKm]; exact LSn.1
          · rw [f2CI, hoo, hKm]; exact LSn.2.1
          · rw [f2DR, hoo, hKm]; exact LSn.2.2.1
          · rw [f2DI, hoo, hKm]; exact LSn.2.2.2
          · rw [f2OFS, f2WW]; push_cast; ring
          · rw [f2NP1, f2O1]; push_cast; ring
          · rw [f2LC, f2O1]; omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
          obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18⟩ := hm
          simp only [fLpost, fMloop, mstate, lstate, Function.update_apply, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, if_false]
          exact f2fr m g17 g12 g13 g14 g15 g16 g18 g4 g5 g6 g0 g1 g2 g3)
    q l _ hl hr ⟨le_rfl, by rw [Nat.sub_self]⟩
  refine ⟨l', c, r, n, ?_, k⟩
  rw [v, hfin, Nat.sub_zero]

end PVNP.Discrete.SweepReg.Ev
