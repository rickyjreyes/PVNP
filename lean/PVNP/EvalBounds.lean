import PVNP.EvalBudget

/-!
# Word sizes of the integer evaluator

The register programs need every integer they touch to fit in a signed word of `W_b` bits
(`EBd`, and the readout bound of `run_det`). This module derives those bounds from the analytic
side: by `gco_eq_le` the integer coefficient of order `i` is `A Bⁱ` times the Galerkin Taylor
coefficient of the state, `coeff_dom` bounds the latter by `K λⁱ`, and the cubic and quintic
products and the Horner sums are counted term by term.
-/

namespace PVNP.Eval

open Finset PVNP.Torus PVNP.TorusGalerkin PVNP.GalerkinTaylor Complex PVNP.Discrete.SweepReg
open PVNP.Discrete.SweepReg.Ev

theorem card_box (s : ℕ) : ((box s).card : ℝ) = (2 * (s : ℝ) + 1) ^ 2 := by
  rw [box, Finset.card_product, Int.card_Icc]
  have : ((s : ℤ) + 1 - -(s : ℤ)).toNat = 2 * s + 1 := by omega
  rw [this]
  push_cast
  ring

/-- **Entries of a complex Cauchy–Fourier product**, by counting terms. -/
theorem norm_cprod_le (s m : ℕ) {f g : ℕ → Z2 → ℂ} {Mf Mg : ℝ} (hMf : 0 ≤ Mf)
    (hf : ∀ i ≤ m, ∀ j, ‖f i j‖ ≤ Mf) (hg : ∀ i ≤ m, ∀ j, ‖g i j‖ ≤ Mg) :
    ∀ i ≤ m, ∀ k, ‖cprod s f g i k‖ ≤ ((m : ℝ) + 1) * (box s).card * (Mf * Mg) := by
  intro i hi k
  have hMg : 0 ≤ Mg := (norm_nonneg _).trans (hg 0 (Nat.zero_le _) 0)
  unfold cprod
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a ∈ range (i + 1), ‖∑ j ∈ box s, f a j * g (i - a) (k - j)‖
      ≤ ∑ a ∈ range (i + 1), ((box s).card * (Mf * Mg)) := by
        refine Finset.sum_le_sum fun a ha => ?_
        refine (norm_sum_le _ _).trans ?_
        have ha' : a ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
        calc ∑ j ∈ box s, ‖f a j * g (i - a) (k - j)‖ ≤ ∑ j ∈ box s, (Mf * Mg) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [norm_mul]
              exact mul_le_mul (hf a (ha'.trans hi) j) (hg (i - a) (by omega) _) (norm_nonneg _)
                hMf
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((i : ℝ) + 1) * ((box s).card * (Mf * Mg)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ ((m : ℝ) + 1) * (box s).card * (Mf * Mg) := by
        have : (i : ℝ) + 1 ≤ m + 1 := by exact_mod_cast (by omega)
        have h0 : 0 ≤ ((box s).card : ℝ) * (Mf * Mg) := by positivity
        nlinarith

theorem card_box_le {s t : ℕ} (h : s ≤ t) : ((box s).card : ℝ) ≤ (box t).card := by
  exact_mod_cast Finset.card_le_card (box_mono h)

/-- The counting factor of the products of orders `≤ m` on boxes up to `4R`. -/
noncomputable def cfac (m R : ℕ) : ℝ := ((m : ℝ) + 1) * (box (4 * R)).card

theorem norm_cub_le (R m : ℕ) {f r : ℕ → Z2 → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i ≤ m, ∀ j, ‖f i j‖ ≤ M) (hr : ∀ i ≤ m, ∀ j, ‖r i j‖ ≤ M) :
    ∀ i ≤ m, ∀ k, ‖cub R f r i k‖ ≤ cfac m R ^ 2 * M ^ 3 := by
  intro i hi k
  have hc1 := card_box_le (show R ≤ 4 * R by omega)
  have hc2 := card_box_le (show 2 * R ≤ 4 * R by omega)
  have h1 := norm_cprod_le R m hM hf hf
  have hI : 0 ≤ ((m : ℝ) + 1) * (box R).card * (M * M) := by positivity
  have h2 := norm_cprod_le (2 * R) m hI h1 hr i hi k
  unfold cub
  refine h2.trans ?_
  unfold cfac
  have hm : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  have hb0 : (0 : ℝ) ≤ (box R).card := by positivity
  have hb1 : (0 : ℝ) ≤ (box (2 * R)).card := by positivity
  have hM3 : 0 ≤ M ^ 3 := by positivity
  calc ((m : ℝ) + 1) * (box (2 * R)).card * (((m : ℝ) + 1) * (box R).card * (M * M) * M)
      = ((m : ℝ) + 1) ^ 2 * ((box (2 * R)).card * (box R).card) * M ^ 3 := by ring
    _ ≤ ((m : ℝ) + 1) ^ 2 * ((box (4 * R)).card * (box (4 * R)).card) * M ^ 3 := by gcongr
    _ = (((m : ℝ) + 1) * (box (4 * R)).card) ^ 2 * M ^ 3 := by ring

theorem norm_quin_le (R m : ℕ) {f r : ℕ → Z2 → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i ≤ m, ∀ j, ‖f i j‖ ≤ M) (hr : ∀ i ≤ m, ∀ j, ‖r i j‖ ≤ M) :
    ∀ i ≤ m, ∀ k, ‖quin R f r i k‖ ≤ cfac m R ^ 4 * M ^ 5 := by
  intro i hi k
  have hm : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  set c := cfac m R with hc
  have hcs : ∀ s ≤ 4 * R, ((m : ℝ) + 1) * (box s).card ≤ c := fun s hs =>
    mul_le_mul_of_nonneg_left (card_box_le hs) hm
  have hc0 : 0 ≤ c := by rw [hc, cfac]; positivity
  have h1 := norm_cprod_le R m hM hf hf
  have e1 : ∀ i ≤ m, ∀ j, ‖cprod R f f i j‖ ≤ c * M ^ 2 := fun i hi j => by
    refine (h1 i hi j).trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hcs R (by omega)) (by positivity)
  have h2 := norm_cprod_le (2 * R) m (by positivity) e1 hf
  have e2 : ∀ i ≤ m, ∀ j, ‖cprod (2 * R) (cprod R f f) f i j‖ ≤ c ^ 2 * M ^ 3 := fun i hi j => by
    refine (h2 i hi j).trans ?_
    calc ((m : ℝ) + 1) * (box (2 * R)).card * (c * M ^ 2 * M)
        ≤ c * (c * M ^ 2 * M) := mul_le_mul_of_nonneg_right (hcs _ (by omega)) (by positivity)
      _ = c ^ 2 * M ^ 3 := by ring
  have h3 := norm_cprod_le (3 * R) m (by positivity) e2 hr
  have e3 : ∀ i ≤ m, ∀ j, ‖cprod (3 * R) (cprod (2 * R) (cprod R f f) f) r i j‖ ≤
      c ^ 3 * M ^ 4 := fun i hi j => by
    refine (h3 i hi j).trans ?_
    calc ((m : ℝ) + 1) * (box (3 * R)).card * (c ^ 2 * M ^ 3 * M)
        ≤ c * (c ^ 2 * M ^ 3 * M) := mul_le_mul_of_nonneg_right (hcs _ (by omega)) (by positivity)
      _ = c ^ 3 * M ^ 4 := by ring
  have h4 := norm_cprod_le (4 * R) m (by positivity) e3 hr i hi k
  unfold quin
  refine h4.trans ?_
  calc ((m : ℝ) + 1) * (box (4 * R)).card * (c ^ 3 * M ^ 4 * M)
      ≤ c * (c ^ 3 * M ^ 4 * M) := mul_le_mul_of_nonneg_right (hcs _ le_rfl) (by positivity)
    _ = c ^ 4 * M ^ 5 := by ring

theorem inW_of_le {Wb : ℕ} (hWb : 1 ≤ Wb) {v : ℤ} (h : (|v| : ℝ) + 1 ≤ 2 ^ (Wb - 1)) :
    inW Wb v := by
  have e1 : 2 ^ Wb / 2 = 2 ^ (Wb - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, Wb = k + 1 := ⟨Wb - 1, by omega⟩
    rw [pow_succ, Nat.mul_div_cancel _ (by norm_num), Nat.add_sub_cancel]
  have e2 : 2 ^ Wb - 2 ^ (Wb - 1) = 2 ^ (Wb - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, Wb = k + 1 := ⟨Wb - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    omega
  have h' : |v| + 1 ≤ (2 : ℤ) ^ (Wb - 1) := by exact_mod_cast h
  unfold inW
  rw [e1, e2]
  push_cast
  constructor <;> linarith [le_abs_self v, neg_abs_le v]

theorem abs_re_le (z : GaussianInt) : (|z.re| : ℝ) ≤ ‖(z : ℂ)‖ := by
  have := Complex.abs_re_le_norm (z : ℂ)
  rwa [← GaussianInt.intCast_re] at this

theorem abs_im_le (z : GaussianInt) : (|z.im| : ℝ) ≤ ‖(z : ℂ)‖ := by
  have := Complex.abs_im_le_norm (z : ℂ)
  rwa [← GaussianInt.intCast_im] at this

theorem inW_lin {Wb : ℕ} (hWb : 1 ≤ Wb) {x P y Q : ℤ} {a b c d : ℝ} (hx : (|x| : ℝ) ≤ a)
    (hP : (|P| : ℝ) ≤ b) (hy : (|y| : ℝ) ≤ c) (hQ : (|Q| : ℝ) ≤ d)
    (h : a * b + c * d + 1 ≤ 2 ^ (Wb - 1)) : inW Wb (x * P - y * Q) := by
  refine inW_of_le hWb ?_
  push_cast
  have h1 := abs_nonneg (x : ℝ)
  have h2 := abs_nonneg (P : ℝ)
  have h3 := abs_nonneg (y : ℝ)
  have h4 := abs_nonneg (Q : ℝ)
  have e : |(x : ℝ) * P - y * Q| ≤ |(x : ℝ)| * |(P : ℝ)| + |(y : ℝ)| * |(Q : ℝ)| := by
    rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
  have e1 : |(x : ℝ)| * |(P : ℝ)| ≤ a * b := mul_le_mul hx hP h2 (h1.trans hx)
  have e2 : |(y : ℝ)| * |(Q : ℝ)| ≤ c * d := mul_le_mul hy hQ h4 (h3.trans hy)
  linarith

variable {L : ℝ}

/-- **Word sizes of one integer step**, from a bound `K` on the scaled state: every integer
Taylor coefficient is at most `M_c`, the products and the Horner sums are counted from there. -/
theorem ebd_of_bound (hL : 0 < L) (κ β γ : ℝ) (σI : Fin KK → ℤ) (Wb R q : ℕ)
    (C0 : Z2 → GaussianInt) (hC0 : ∀ k ∉ box R, C0 k = 0) {A B dω K Ω Mc : ℝ}
    (hA : 0 < A) (hK : 0 ≤ K) (hΩ : 0 ≤ Ω) (hS : ∀ k ∈ box R, om L κ k ≤ Ω)
    (hu : ‖mkB L R (fun k => (C0 k : ℂ) / A)‖ ≤ K)
    (hW : ∀ k ∈ box R, (wdisp (σI ALP) (σI BET) k : ℝ) = dω * om L κ k)
    (hμ : ∀ n : ℕ, n < q → (muS σI n : ℝ) * ((n : ℝ) + 1) * dω = B)
    (hν : ∀ n : ℕ, n < q → (nuS σI n : ℝ) * ((n : ℝ) + 1) * A ^ 2 = B * β / L ^ 2)
    (hξ : ∀ n : ℕ, n < q → (xiS σI n : ℝ) * ((n : ℝ) + 1) * A ^ 4 = B * γ / L ^ 4)
    (hB : 0 ≤ B)
    (hMc : A * K * (B * PVNP.TaylorMajorant.rate K Ω (|β| * CA L ^ 2) (|γ| * CA L ^ 4) + 1) ^ q
      ≤ Mc)
    (hBX : 0 ≤ σI BXI) (hBN : 0 ≤ σI BNU) (hSG : |σI SGN| ≤ 1) (hHD : 1 ≤ σI HD)
    (hWb : 1 ≤ Wb) (h1 : Mc + 1 ≤ 2 ^ (Wb - 1))
    (h2 : (σI BXI : ℝ) * (cfac (5 * q) R ^ 4 * Mc ^ 5) + σI BNU * (cfac (5 * q) R ^ 2 * Mc ^ 3) + 1 ≤
      2 ^ (Wb - 1))
    (h3 : ((q : ℝ) + 1) * Mc * (σI HD : ℝ) ^ q + 1 ≤ 2 ^ (Wb - 1)) :
    EBd σI Wb R q C0 := by
  set u := mkB L R (fun k => (C0 k : ℂ) / A) with hu_def
  have hus : Supported (box R) u := mkB_supported L R _
  have h0 : ∀ k, (C0 k : ℂ) = (A : ℂ) * co L u k := by
    intro k
    have hA' : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
    rw [hu_def, co_mkB]
    split_ifs with hk
    · field_simp
    · rw [hC0 k hk, GaussianInt.toComplex_zero, mul_zero]
  have hco := gco_eq_le hL κ β γ R hus (wdisp (σI ALP) (σI BET)) (muS σI) (nuS σI) (xiS σI) C0
    A B dω q hW hμ hν hξ h0
  have hdom := coeff_dom hL κ β γ (box R) hK hΩ hS hu
  set lam := PVNP.TaylorMajorant.rate K Ω (|β| * CA L ^ 2) (|γ| * CA L ^ 4) with hlam
  have hlam0 : 0 ≤ lam := rate_nonneg hΩ (by have := CA_nonneg hL; positivity)
    (by have := CA_nonneg hL; positivity)
  have hMc0 : 0 ≤ Mc := le_trans (by positivity) hMc
  -- every integer coefficient is at most `M_c`
  have hg : ∀ i ≤ q, ∀ k, ‖((gC σI R C0 i k : GaussianInt) : ℂ)‖ ≤ Mc := by
    intro i hi k
    have e := hco i hi k
    simp only [gC]
    rw [e, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hB]
    have hc : ‖co L (coeff L κ β γ (box R) u i) k‖ ≤ K * lam ^ i := by
      refine (norm_co_le L _ k).trans ((lp.norm_apply_le_norm (by norm_num) _ k).trans ?_)
      refine (hdom i).trans ?_
      have hw : PVNP.TaylorMajorant.wt i ≤ 1 := by
        unfold PVNP.TaylorMajorant.wt
        rw [div_le_one (by positivity)]
        have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        nlinarith
      have : 0 ≤ K * lam ^ i := by positivity
      calc K * lam ^ i * PVNP.TaylorMajorant.wt i ≤ K * lam ^ i * 1 :=
            mul_le_mul_of_nonneg_left hw this
        _ = K * lam ^ i := mul_one _
    calc A * B ^ i * ‖co L (coeff L κ β γ (box R) u i) k‖ ≤ A * B ^ i * (K * lam ^ i) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
      _ = A * K * (B * lam) ^ i := by ring
      _ ≤ A * K * (B * lam + 1) ^ q := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc (B * lam) ^ i ≤ (B * lam + 1) ^ i := pow_le_pow_left₀ (by positivity) (by linarith) i
            _ ≤ (B * lam + 1) ^ q := pow_le_pow_right₀ (by nlinarith [mul_nonneg hB hlam0]) hi
      _ ≤ Mc := hMc
  have hg' : ∀ i, ∀ k, ‖((trunc' q (gC σI R C0) i k : GaussianInt) : ℂ)‖ ≤ Mc := by
    intro i k
    unfold trunc'
    split_ifs with hi
    · exact hg i hi k
    · simpa using hMc0
  refine ⟨hC0, fun i hi k _ => ⟨inW_of_le hWb ?_, inW_of_le hWb ?_⟩, fun n hn i hi k _ => ?_,
    fun k _ => ⟨inW_of_le hWb ?_, inW_of_le hWb ?_⟩⟩
  · linarith [abs_re_le (gC σI R C0 i k), hg i hi k]
  · linarith [abs_im_le (gC σI R C0 i k), hg i hi k]
  · -- the cubic and quintic products
    have hF : ∀ i ≤ 5 * q, ∀ j, ‖((trunc' n (gC σI R C0) i j : GaussianInt) : ℂ)‖ ≤ Mc := by
      intro i _ j
      unfold trunc'
      split_ifs with h
      · exact hg i (by omega) j
      · simpa using hMc0
    have hG : ∀ i ≤ 5 * q, ∀ j, ‖((trunc' n (grev (gC σI R C0)) i j : GaussianInt) : ℂ)‖ ≤ Mc := by
      intro i _ j
      unfold trunc' grev
      split_ifs with h
      · rw [GaussianInt.toComplex_star, Complex.norm_conj]
        exact hg i (by omega) (-j)
      · simpa using hMc0
    have hq5 := norm_quin_le R (5 * q) hMc0 (f := fun i j => ((trunc' n (gC σI R C0) i j : GaussianInt) : ℂ))
      (r := fun i j => ((trunc' n (grev (gC σI R C0)) i j : GaussianInt) : ℂ)) hF hG i (by omega) k
    have hc3 := norm_cub_le R (5 * q) hMc0 (f := fun i j => ((trunc' n (gC σI R C0) i j : GaussianInt) : ℂ))
      (r := fun i j => ((trunc' n (grev (gC σI R C0)) i j : GaussianInt) : ℂ)) hF hG i (by omega) k
    rw [← map_quin GaussianInt.toComplex] at hq5
    rw [← map_cub GaussianInt.toComplex] at hc3
    have hxi : (|xiS σI n| : ℝ) ≤ σI BXI := by
      have h0' : 0 ≤ xiS σI n := Int.ediv_nonneg hBX (by positivity)
      have h1' : xiS σI n ≤ σI BXI := Int.ediv_le_self _ hBX
      rw [abs_of_nonneg (by exact_mod_cast h0')]
      exact_mod_cast h1'
    have hnu : (|nuS σI n| : ℝ) ≤ σI BNU := by
      have h0' : 0 ≤ σI BNU / ((n + 1 : ℕ) : ℤ) := Int.ediv_nonneg hBN (by positivity)
      have h1' : σI BNU / ((n + 1 : ℕ) : ℤ) ≤ σI BNU := Int.ediv_le_self _ hBN
      have : |nuS σI n| ≤ σI BNU := by
        unfold nuS
        rw [abs_mul, abs_of_nonneg h0']
        nlinarith [abs_nonneg (σI SGN)]
      exact_mod_cast this
    generalize quin R (trunc' n (gC σI R C0)) (trunc' n (grev (gC σI R C0))) i k = P at hq5 ⊢
    generalize cub R (trunc' n (gC σI R C0)) (trunc' n (grev (gC σI R C0))) i k = Q at hc3 ⊢
    generalize xiS σI n = x at hxi ⊢
    generalize nuS σI n = y at hnu ⊢
    exact ⟨inW_lin hWb hxi ((abs_re_le P).trans hq5) hnu ((abs_re_le Q).trans hc3) h2,
      inW_lin hWb hxi ((abs_im_le P).trans hq5) hnu ((abs_im_le Q).trans hc3) h2⟩
  · -- the Horner sums
    have hD1 : (1 : ℝ) ≤ σI HD := by exact_mod_cast hHD
    unfold sRe
    push_cast
    calc |∑ n ∈ range (q + 1), ((gC σI R C0 n k).re : ℝ) * (σI HD : ℝ) ^ (q - n)| + 1
        ≤ ∑ n ∈ range (q + 1), Mc * (σI HD : ℝ) ^ q + 1 := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
          have hnq : n ≤ q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
          rw [abs_mul, abs_pow, abs_of_pos (by linarith : (0 : ℝ) < σI HD)]
          exact mul_le_mul ((abs_re_le _).trans (hg n hnq k))
            (pow_le_pow_right₀ hD1 (Nat.sub_le q n)) (by positivity) hMc0
      _ = ((q : ℝ) + 1) * Mc * (σI HD : ℝ) ^ q + 1 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 ^ (Wb - 1) := h3
  · have hD1 : (1 : ℝ) ≤ σI HD := by exact_mod_cast hHD
    unfold sIm
    push_cast
    calc |∑ n ∈ range (q + 1), ((gC σI R C0 n k).im : ℝ) * (σI HD : ℝ) ^ (q - n)| + 1
        ≤ ∑ n ∈ range (q + 1), Mc * (σI HD : ℝ) ^ q + 1 := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
          have hnq : n ≤ q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
          rw [abs_mul, abs_pow, abs_of_pos (by linarith : (0 : ℝ) < σI HD)]
          exact mul_le_mul ((abs_im_le _).trans (hg n hnq k))
            (pow_le_pow_right₀ hD1 (Nat.sub_le q n)) (by positivity) hMc0
      _ = ((q : ℝ) + 1) * Mc * (σI HD : ℝ) ^ q + 1 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 ^ (Wb - 1) := h3

/-- **Word size of the readout products.** -/
theorem det_hb {Wb R Rh : ℕ} (hWb : 1 ≤ Wb) (C H : Z2 → GaussianInt) {Mc Mh : ℝ}
    (hMc0 : 0 ≤ Mc) (hMh0 : 0 ≤ Mh) (hC : ∀ k, ‖((C k : GaussianInt) : ℂ)‖ ≤ Mc)
    (hH : ∀ k, ‖((H k : GaussianInt) : ℂ)‖ ≤ Mh)
    (hW : ((box (R + Rh)).card : ℝ) * ((box R).card * (Mc * Mh)) * Mc + 1 ≤ 2 ^ (Wb - 1)) :
    ∀ k ∈ box (2 * R + Rh),
      inW Wb (cprod (R + Rh) (cprod R (grev (ord0 C)) (ord0 H)) (ord0 C) 0 k).re := by
  intro k _
  refine inW_of_le hWb ?_
  have hf : ∀ i ≤ 0, ∀ j, ‖((grev (ord0 C) i j : GaussianInt) : ℂ)‖ ≤ Mc := by
    intro i _ j
    unfold grev ord0
    split_ifs
    · rw [GaussianInt.toComplex_star, Complex.norm_conj]; exact hC _
    · simpa using hMc0
  have hh : ∀ i ≤ 0, ∀ j, ‖((ord0 H i j : GaussianInt) : ℂ)‖ ≤ Mh := by
    intro i _ j
    unfold ord0
    split_ifs
    · exact hH _
    · simpa using hMh0
  have hc : ∀ i ≤ 0, ∀ j, ‖((ord0 C i j : GaussianInt) : ℂ)‖ ≤ Mc := by
    intro i _ j
    unfold ord0
    split_ifs
    · exact hC _
    · simpa using hMc0
  have h1 := norm_cprod_le R 0 hMc0 (f := fun i j => ((grev (ord0 C) i j : GaussianInt) : ℂ))
    (g := fun i j => ((ord0 H i j : GaussianInt) : ℂ)) hf hh
  have h1' : ∀ i ≤ 0, ∀ j, ‖((cprod R (grev (ord0 C)) (ord0 H) i j : GaussianInt) : ℂ)‖ ≤
      (box R).card * (Mc * Mh) := by
    intro i hi j
    rw [map_cprod GaussianInt.toComplex]
    have := h1 i hi j
    simpa using this
  have h2 := norm_cprod_le (R + Rh) 0 (by positivity) h1' hc 0 le_rfl k
  rw [← map_cprod GaussianInt.toComplex] at h2
  have := (abs_re_le _).trans h2
  push_cast at this ⊢
  linarith

end PVNP.Eval
