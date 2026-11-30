import PVNP.CrossingSATMatrix
import PVNP.VerifierCrossing

/-!
# The contradiction argument of #101, degree by degree

Issue #101 asks for a contradiction from the assumption that a correct SAT decider runs within
`c (n + 1)^k`. This module records exactly how far the information-transfer premises carry that
argument.

* `sat_no_bound_below_two`: **for every real `k < 2` and every `c`, no single-tape machine decides
  `SAT_dense` with first-answer time at most `c (n + 1)^k` on every input.** The contradiction comes
  from the quadratic crossing bound `CrossingSATMatrix.quadratic_arbitrarily_large`.
* `information_route_frontier`: the same crossing-information premise is carried, at the
  quadratic level, by the verification language `V_SAT`. That language is decided within
  `2(N + 3)²` steps (`VerifierCrossing.crossingInfo_not_superpolynomial`). So no argument whose
  only premise about the language is information transfer across cuts can exclude a bound of
  degree `2` or more.
-/

namespace PVNP.DegreeFrontier

open PVNP.Discrete PVNP.Discrete.SATV PVNP.CrossingSAT PVNP.CrossingSATMatrix

/-- **The contradiction argument succeeds below degree two.** For every real `k < 2` and every
real `c`, no single-tape machine decides `SAT_dense` with first-answer time at most `c (n + 1)^k`
on every input of length `n`. -/
theorem sat_no_bound_below_two {M : TM} {T : ℕ → ℕ} (hM : M.Decides SAT_dense T) (c k : ℝ)
    (hk : k < 2) : ¬ ∀ x : List Bool, (ftime M x : ℝ) ≤ c * ((x.length : ℝ) + 1) ^ k := by
  intro hbound
  set k' := max k 0 with hk'
  have hk'0 : 0 ≤ k' := le_max_right _ _
  have hk'2 : k' < 2 := max_lt hk (by norm_num)
  set B : ℝ := ((384 * symbolBits M : ℕ) : ℝ) with hB
  have hB0 : 0 ≤ B := by positivity
  set C : ℝ := B * |c| * 2 ^ k' + 1 with hC
  have hC1 : 1 ≤ C := by
    have : 0 ≤ B * |c| * 2 ^ k' := by positivity
    linarith
  -- a length beyond which `N^(2 - k') > C`
  set N₀ : ℕ := ⌈C ^ (1 / (2 - k'))⌉₊ + 1 with hN₀
  obtain ⟨x, hx, -, hq⟩ := quadratic_arbitrarily_large hM N₀
  set N : ℝ := (x.length : ℝ) with hNdef
  have hN1 : (1 : ℝ) ≤ N := by
    have : (1 : ℕ) ≤ x.length := le_trans (by omega) hx
    rw [hNdef]; exact_mod_cast this
  have hNpos : 0 < N := by linarith
  -- `N² ≤ B · ftime ≤ B · c (N + 1)^k ≤ B |c| (2N)^{k'}`
  have hq' : N ^ 2 ≤ B * (ftime M x : ℝ) := by
    have := hq
    rw [hB, hNdef]
    exact_mod_cast this
  have hf := hbound x
  have hpow1 : ((x.length : ℝ) + 1) ^ k ≤ ((x.length : ℝ) + 1) ^ k' :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
  have hpow2 : ((x.length : ℝ) + 1) ^ k' ≤ (2 * N) ^ k' :=
    Real.rpow_le_rpow (by linarith) (by linarith) hk'0
  have hfpos : (0 : ℝ) ≤ ftime M x := by positivity
  have hcbound : (ftime M x : ℝ) ≤ |c| * (2 * N) ^ k' := by
    have h1 : c * ((x.length : ℝ) + 1) ^ k ≤ |c| * ((x.length : ℝ) + 1) ^ k :=
      mul_le_mul_of_nonneg_right (le_abs_self c) (Real.rpow_nonneg (by linarith) _)
    have h2 : |c| * ((x.length : ℝ) + 1) ^ k ≤ |c| * (2 * N) ^ k' :=
      mul_le_mul_of_nonneg_left (hpow1.trans hpow2) (abs_nonneg c)
    linarith
  have hmul : (2 * N) ^ k' = 2 ^ k' * N ^ k' := Real.mul_rpow (by norm_num) hNpos.le
  have hmain : N ^ 2 ≤ C * N ^ k' := by
    have hNk : 0 ≤ N ^ k' := Real.rpow_nonneg hNpos.le _
    calc N ^ 2 ≤ B * (ftime M x : ℝ) := hq'
      _ ≤ B * (|c| * (2 * N) ^ k') := mul_le_mul_of_nonneg_left hcbound hB0
      _ = B * |c| * 2 ^ k' * N ^ k' := by rw [hmul]; ring
      _ ≤ C * N ^ k' := by
          apply mul_le_mul_of_nonneg_right _ hNk
          linarith
  -- divide by `N^k'`: `N^(2 - k') ≤ C`
  have hsplit : N ^ (2 : ℝ) = N ^ (2 - k') * N ^ k' := by
    rw [← Real.rpow_add hNpos]; ring_nf
  have hNk'pos : 0 < N ^ k' := Real.rpow_pos_of_pos hNpos _
  have hle : N ^ (2 - k') ≤ C := by
    have h2 : N ^ (2 : ℝ) = N ^ 2 := by exact_mod_cast Real.rpow_natCast N 2
    rw [← h2, hsplit] at hmain
    exact le_of_mul_le_mul_right hmain hNk'pos
  -- but `N > C^(1/(2 - k'))`, so `N^(2 - k') > C`
  have hexp : 0 < 2 - k' := by linarith
  have hroot : C ^ (1 / (2 - k')) < N := by
    have h1 : C ^ (1 / (2 - k')) ≤ (⌈C ^ (1 / (2 - k'))⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈C ^ (1 / (2 - k'))⌉₊ : ℕ) : ℝ) + 1 ≤ N := by
      have : ⌈C ^ (1 / (2 - k'))⌉₊ + 1 ≤ x.length := hx
      rw [hNdef]; exact_mod_cast this
    linarith
  have hCpos : 0 < C := by linarith
  have hgt : C < N ^ (2 - k') := by
    have h3 : (C ^ (1 / (2 - k'))) ^ (2 - k') = C := by
      rw [← Real.rpow_mul hCpos.le, one_div, inv_mul_cancel₀ hexp.ne', Real.rpow_one]
    have h4 : (C ^ (1 / (2 - k'))) ^ (2 - k') < N ^ (2 - k') :=
      Real.rpow_lt_rpow (Real.rpow_nonneg hCpos.le _) hroot hexp
    linarith
  linarith

/-- **The frontier of the information route.** The contradiction succeeds for every degree below
`2`, for every single-tape SAT decider. The crossing-information premise it uses is also carried,
at the quadratic level, by a language decided within `2(N + 3)²` steps. -/
theorem information_route_frontier :
    (∀ (M : TM) (T : ℕ → ℕ), M.Decides SAT_dense T → ∀ c k : ℝ, k < 2 →
      ¬ ∀ x : List Bool, (ftime M x : ℝ) ≤ c * ((x.length : ℝ) + 1) ^ k) ∧
    (∃ L ∈ P_TM, satTM.Decides L (fun N => 2 * (N + 3) ^ 2) ∧
      ∀ n, 1 ≤ n → VerifierCrossing.CrossingInfo L (13 * n + 1) (2 ^ n) (6 * n + 1)) :=
  ⟨fun _ _ hM c k hk => sat_no_bound_below_two hM c k hk,
    VerifierCrossing.crossingInfo_not_superpolynomial⟩

end PVNP.DegreeFrontier
