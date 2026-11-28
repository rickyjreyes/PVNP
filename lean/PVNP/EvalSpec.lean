import PVNP.EvalRec

/-!
# Register programs on integer files

`ASpec P pre F C`: from every tape whose registers hold the two's-complement codes of an integer
file `σ` satisfying `pre`, the program `P` keeps the tape length and ends holding the codes of
`F σ`, at cost at most `C`. Specifications compose along `RProg.seq` (`ASpec.seq`) and along
counted loops (`aspec_loop`), so a straight-line program is specified by composing the
specifications of its instructions and evaluating the composite on concrete registers.

The instruction specifications restate the verified register programs (`EvalWords`,
`EvalRec`) on integer files: subtraction, addition, clearing, copying, clean multiplication,
shift by a register, word write, word read (`aspec_crd`: the raw base-`2^{W_b}` digit of
`V + E` at the bit position held in `e`), clean division and the complex product.
-/

namespace PVNP.Discrete.SweepReg

open PVNP.Discrete PVNP.Discrete.Sweep PVNP.Discrete.SweepArith PVNP.Eval

variable {K : ℕ}

/-! ### Programs on integer register files -/

/-- `P` runs from every tape whose registers hold the two's-complement codes of an integer file
`σ` with `pre N σ`; it keeps the length, ends holding the codes of `F σ`, at cost `≤ C N σ`. -/
def ASpec (P : RProg K) (pre : ℕ → (Fin K → ℤ) → Prop) (F : (Fin K → ℤ) → Fin K → ℤ)
    (C : ℕ → (Fin K → ℤ) → ℕ) : Prop :=
  ∀ l σ, rv l = (fun i => tc l.length (σ i)) → pre l.length σ →
    ∃ l' c, Run P l l' c ∧ l'.length = l.length ∧ rv l' = (fun i => tc l.length (F σ i)) ∧
      c ≤ C l.length σ

theorem ASpec.seq {P Q : RProg K} {p₁ p₂ : ℕ → (Fin K → ℤ) → Prop}
    {F₁ F₂ : (Fin K → ℤ) → Fin K → ℤ} {C₁ C₂ : ℕ → (Fin K → ℤ) → ℕ}
    (h₁ : ASpec P p₁ F₁ C₁) (h₂ : ASpec Q p₂ F₂ C₂) :
    ASpec (.seq P Q) (fun N σ => p₁ N σ ∧ p₂ N (F₁ σ)) (fun σ => F₂ (F₁ σ))
      (fun N σ => C₁ N σ + C₂ N (F₁ σ)) := by
  intro l σ hl hp
  obtain ⟨l₁, c₁, r₁, n₁, v₁, k₁⟩ := h₁ l σ hl hp.1
  obtain ⟨l₂, c₂, r₂, n₂, v₂, k₂⟩ := h₂ l₁ (F₁ σ) (by rw [v₁, n₁]) (by rw [n₁]; exact hp.2)
  refine ⟨l₂, c₁ + c₂, Run.seq r₁ r₂, n₂.trans n₁, by rw [v₂, n₁], ?_⟩
  rw [n₁] at k₂
  show c₁ + c₂ ≤ C₁ l.length σ + C₂ l.length (F₁ σ)
  omega

theorem ASpec.mono {P : RProg K} {p p' : ℕ → (Fin K → ℤ) → Prop} {F : (Fin K → ℤ) → Fin K → ℤ}
    {C C' : ℕ → (Fin K → ℤ) → ℕ} (h : ASpec P p F C)
    (hp : ∀ N σ, p' N σ → p N σ ∧ C N σ ≤ C' N σ) : ASpec P p' F C' := by
  intro l σ hl hp'
  obtain ⟨l', c, r, n, v, k⟩ := h l σ hl (hp _ _ hp').1
  exact ⟨l', c, r, n, v, k.trans (hp _ _ hp').2⟩

theorem tc_upd (N : ℕ) (σ : Fin K → ℤ) (i : Fin K) (v : ℤ) :
    Function.update (fun m => tc N (σ m)) i (tc N v) =
      fun m => tc N (Function.update σ i v m) := by
  funext m
  by_cases hm : m = i
  · subst hm; simp
  · simp [hm]

theorem tc_zero' (N : ℕ) : tc N 0 = 0 := by simp [tc]

theorem tc_one' {N : ℕ} (h : 1 ≤ N) : tc N 1 = 1 :=
  tc_nat N 1 (Nat.one_lt_two_pow (by omega))

theorem tc_toNat {N : ℕ} {z : ℤ} (h0 : 0 ≤ z) (h1 : z < 2 ^ N) : tc N z = z.toNat := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  rw [Int.toNat_natCast]
  exact tc_nat N n (by exact_mod_cast h1)

/-! ### The primitive specifications

Effects, preconditions and costs are named, so that composing specifications along `seq` does
not duplicate states under β-reduction. -/

/-- No precondition. -/
def pT (_ : ℕ) (_ : Fin K → ℤ) : Prop := True
/-- The cost of one primitive instruction. -/
def cP (N : ℕ) (_ : Fin K → ℤ) : ℕ := 2 * N + 2

def fSub (i j k : Fin K) (σ : Fin K → ℤ) : Fin K → ℤ := Function.update σ i (σ j - σ k)
def fAdd (i j k : Fin K) (σ : Fin K → ℤ) : Fin K → ℤ := Function.update σ i (σ j + σ k)
def fClr (i : Fin K) (σ : Fin K → ℤ) : Fin K → ℤ := Function.update σ i 0
def fMov (i j : Fin K) (σ : Fin K → ℤ) : Fin K → ℤ := Function.update σ i (σ j)
def fMul (p a b : Fin K) (σ : Fin K → ℤ) : Fin K → ℤ := Function.update σ p (σ a * σ b)
def pMul (x y t : Fin K) (_ : ℕ) (σ : Fin K → ℤ) : Prop := σ x = 0 ∧ σ y = 0 ∧ σ t = 0
def cMul (N : ℕ) (_ : Fin K → ℤ) : ℕ := mulCost N
def fShl (x c : Fin K) (σ : Fin K → ℤ) : Fin K → ℤ :=
  Function.update σ x (σ x * (2 : ℤ) ^ (σ c).toNat)
def pShl (c t o : Fin K) (N : ℕ) (σ : Fin K → ℤ) : Prop :=
  1 ≤ N ∧ σ o = 1 ∧ σ t = 0 ∧ 0 ≤ σ c ∧ σ c ≤ N
def cShl (N : ℕ) (_ : Fin K → ℤ) : ℕ := 3 * (2 * N + 2) + N * (3 * (2 * N + 2))
def fCwr (O w e : Fin K) (σ : Fin K → ℤ) : Fin K → ℤ :=
  Function.update σ O (σ O + σ w * (2 : ℤ) ^ (σ e).toNat)
def pCwr (e t c o : Fin K) (N : ℕ) (σ : Fin K → ℤ) : Prop :=
  1 ≤ N ∧ σ o = 1 ∧ σ t = 0 ∧ σ c = 0 ∧ 0 ≤ σ e ∧ σ e ≤ N
def cCwr (N : ℕ) (_ : Fin K → ℤ) : ℕ := 6 * (2 * N + 2) + N * (3 * (2 * N + 2))
def fCprod (pR pI aR aI bR bI : Fin K) (σ : Fin K → ℤ) : Fin K → ℤ :=
  Function.update (Function.update σ pR (σ aR * σ bR - σ aI * σ bI)) pI
    (σ aR * σ bI + σ aI * σ bR)
def pCprod (t1 t2 x y t : Fin K) (_ : ℕ) (σ : Fin K → ℤ) : Prop :=
  σ t1 = 0 ∧ σ t2 = 0 ∧ σ x = 0 ∧ σ y = 0 ∧ σ t = 0
def cCprod (N : ℕ) (_ : Fin K → ℤ) : ℕ := 4 * mulCost N + 4 * (2 * N + 2)
def fCrd (Wb : ℕ) (t V E e : Fin K) (σ : Fin K → ℤ) : Fin K → ℤ :=
  Function.update σ t ((((σ V + σ E).toNat / 2 ^ (σ e).toNat % 2 ^ Wb : ℕ) : ℤ) - (2 ^ Wb / 2 : ℕ))
def pCrd (Wb M : ℕ) (V E e c mask half o : Fin K) (N : ℕ) (σ : Fin K → ℤ) : Prop :=
  Wb ≤ N ∧ (2 ^ Wb) ^ M ≤ 2 ^ N ∧ 1 ≤ N ∧ 0 ≤ σ E ∧ σ E < 2 ^ N ∧
    0 ≤ σ V + σ E ∧ σ V + σ E < (2 ^ Wb) ^ M ∧ (∃ m, m < M ∧ σ e = ((m * Wb : ℕ) : ℤ)) ∧
    σ mask = ((2 ^ Wb - 1 : ℕ) : ℤ) ∧ σ half = ((2 ^ Wb / 2 : ℕ) : ℤ) ∧ σ o = 1 ∧ σ c = 0
def cCrd (N : ℕ) (_ : Fin K → ℤ) : ℕ := 7 * (2 * N + 2) + N * (3 * (2 * N + 2))
def fCdiv (q r a d : Fin K) (σ : Fin K → ℤ) : Fin K → ℤ :=
  Function.update (Function.update σ q (σ a / σ d)) r (σ a % σ d)
def pCdiv (a d D s f m o : Fin K) (N : ℕ) (σ : Fin K → ℤ) : Prop :=
  1 ≤ N ∧ σ o = 1 ∧ 1 ≤ σ d ∧ σ d < 2 ^ N ∧ 0 ≤ σ a ∧ 2 * σ a < 2 ^ N ∧
    σ D = 0 ∧ σ s = 0 ∧ σ f = 0 ∧ σ m = 0
def cCdiv (N : ℕ) (_ : Fin K → ℤ) : ℕ := 16 * (N + 1) * (2 * N + 2) + 4 * (2 * N + 2)


theorem aspec_sub (i j k : Fin K) :
    ASpec (.prim (.sub i j k)) pT (fSub i j k) cP := by
  intro l σ hl _
  obtain ⟨r, n, v⟩ := run_prim (p := Prim.sub i j k) (by simp) l
  refine ⟨_, _, r, n, ?_, le_rfl⟩
  rw [v]; simp only [Prim.sem, hl, tc_sub_tc, tc_upd]; rfl

theorem aspec_add (i j k : Fin K) :
    ASpec (.prim (.add i j k)) pT (fAdd i j k) cP := by
  intro l σ hl _
  obtain ⟨r, n, v⟩ := run_prim (p := Prim.add i j k) (by simp) l
  refine ⟨_, _, r, n, ?_, le_rfl⟩
  rw [v]; simp only [Prim.sem, hl, tc_add, tc_upd]; rfl

theorem aspec_clr (i : Fin K) :
    ASpec (RProg.clr i) pT (fClr i) cP := by
  intro l σ hl _
  obtain ⟨l', r, n, v⟩ := run_clr i l
  refine ⟨l', _, r, n, ?_, le_rfl⟩
  rw [v, hl, ← tc_zero' l.length, tc_upd]; rfl

theorem aspec_mov (i j : Fin K) :
    ASpec (RProg.mov i j) pT (fMov i j) cP := by
  intro l σ hl _
  obtain ⟨l', r, n, v⟩ := run_mov i j l
  refine ⟨l', _, r, n, ?_, le_rfl⟩
  rw [v, hl]; simp only [tc_upd]; rfl

theorem aspec_mul {p a b x y t : Fin K} (hpx : p ≠ x) (hpy : p ≠ y) (hpt : p ≠ t) (hxy : x ≠ y)
    (hxt : x ≠ t) (hyt : y ≠ t) (hbx : b ≠ x) :
    ASpec (RProg.cmul p a b x y t) (pMul x y t) (fMul p a b) cMul := by
  intro l σ hl ⟨h1, h2, h3⟩
  obtain ⟨l', c, r, n, v, k⟩ := run_cmul hpx hpy hpt hxy hxt hyt hbx l
    (by rw [hl]; simp [h1, tc_zero']) (by rw [hl]; simp [h2, tc_zero'])
    (by rw [hl]; simp [h3, tc_zero'])
  refine ⟨l', c, r, n, ?_, k⟩
  rw [v, hl]; simp only [tc_mul, tc_upd]; rfl

theorem aspec_shl_l {x c t o : Fin K} (hxt : x ≠ t) (hto : t ≠ o) (hxo : x ≠ o) :
    ASpec (RProg.cshl x c t o)
      (fun N σ => 1 ≤ N ∧ σ o = 1 ∧ σ t = 0 ∧ 0 ≤ σ c ∧ σ c < 2 ^ N)
      (fun σ => Function.update σ x (σ x * (2 : ℤ) ^ (σ c).toNat))
      (fun N σ => 3 * (2 * N + 2) + (σ c).toNat * (3 * (2 * N + 2))) := by
  intro l σ hl ⟨hN, ho, ht, hc0, hc1⟩
  have hc : rv l c = (σ c).toNat := by rw [hl]; exact tc_toNat hc0 hc1
  obtain ⟨l', cst, r, n, v, k⟩ := run_cshl hxt hto hxo l (by rw [hl]; simp [ho, tc_one' hN])
    (by rw [hl]; simp [ht, tc_zero'])
  refine ⟨l', cst, r, n, ?_, by rw [hc] at k; exact k⟩
  rw [v, hc, hl]; simp only
  rw [tc_mul_pow, tc_upd]

theorem aspec_cwr_l {O w e t c o : Fin K} (htc : t ≠ c) (hto : t ≠ o) (hco : c ≠ o) (hte : t ≠ e)
    (hOt : O ≠ t) (hOc : O ≠ c) :
    ASpec (RProg.cwr O w e t c o)
      (fun N σ => 1 ≤ N ∧ σ o = 1 ∧ σ t = 0 ∧ σ c = 0 ∧ 0 ≤ σ e ∧ σ e < 2 ^ N)
      (fun σ => Function.update σ O (σ O + σ w * (2 : ℤ) ^ (σ e).toNat))
      (fun N σ => 6 * (2 * N + 2) + (σ e).toNat * (3 * (2 * N + 2))) := by
  intro l σ hl ⟨hN, ho, ht, hc, he0, he1⟩
  obtain ⟨l', cst, r, n, v, k⟩ := run_cwr htc hto hco hte hOt hOc l (σ O) (σ w) (σ e).toNat
    (by rw [hl]) (by rw [hl]) (by rw [hl]; exact tc_toNat he0 he1)
    (by rw [hl]; simp [ho, tc_one' hN]) (by rw [hl]; simp [ht, tc_zero'])
    (by rw [hl]; simp [hc, tc_zero'])
  refine ⟨l', cst, r, n, ?_, k⟩
  rw [v, hl]; simp only [tc_upd]

theorem aspec_cprodC_l {pR pI aR aI bR bI t1 t2 x y t : Fin K}
    (hnd : [pR, pI, t1, t2, x, y, t].Nodup)
    (haR : aR ∉ [pR, t1, t2, x, y, t]) (haI : aI ∉ [pR, t1, t2, x, y, t])
    (hbR : bR ∉ [pR, t1, t2, x, y, t]) (hbI : bI ∉ [pR, t1, t2, x, y, t]) :
    ASpec (RProg.cprodC pR pI aR aI bR bI t1 t2 x y t)
      (fun _ σ => σ t1 = 0 ∧ σ t2 = 0 ∧ σ x = 0 ∧ σ y = 0 ∧ σ t = 0)
      (fun σ => Function.update (Function.update σ pR (σ aR * σ bR - σ aI * σ bI)) pI
        (σ aR * σ bI + σ aI * σ bR))
      (fun N _ => 4 * mulCost N + 4 * (2 * N + 2)) := by
  intro l σ hl ⟨h1, h2, h3, h4, h5⟩
  have z : ∀ i, σ i = 0 → rv l i = 0 := fun i hi => by rw [hl]; simp [hi, tc_zero']
  obtain ⟨l', c, r, n, v, k⟩ := run_cprodC hnd haR haI hbR hbI l (z _ h1) (z _ h2) (z _ h3)
    (z _ h4) (z _ h5) (σ aR) (σ aI) (σ bR) (σ bI) (by rw [hl]) (by rw [hl]) (by rw [hl])
    (by rw [hl])
  refine ⟨l', c, r, n, ?_, k⟩
  rw [v, hl, tc_upd, tc_upd]

/-- Base-`X` digits: `Σ_{p<M} (S / X^p mod X) X^p = S mod X^M`. -/
theorem sum_digits (X S : ℕ) : ∀ M, ∑ p ∈ Finset.range M, S / X ^ p % X * X ^ p = S % X ^ M
  | 0 => by simp [Nat.mod_one]
  | M + 1 => by rw [Finset.sum_range_succ, sum_digits X S M, Nat.mod_pow_succ]; ring

/-- **Word read**: `t` receives the base-`2^{W_b}` digit of `V + E` at the bit position held in
`e`, minus `⌊2^{W_b}/2⌋`. -/
theorem aspec_crd_l {t V E e c mask half o : Fin K} (htc : t ≠ c) (hto : t ≠ o) (hco : c ≠ o)
    (htm : t ≠ mask) (hth : t ≠ half) (hte : t ≠ e) (hcm : c ≠ mask) (hch : c ≠ half)
    (Wb M : ℕ) :
    ASpec (RProg.crd t V E e c mask half o)
      (fun N σ => Wb ≤ N ∧ (2 ^ Wb) ^ M ≤ 2 ^ N ∧ 1 ≤ N ∧ 0 ≤ σ E ∧ σ E < 2 ^ N ∧
        0 ≤ σ V + σ E ∧ σ V + σ E < (2 ^ Wb) ^ M ∧ (∃ m, m < M ∧ σ e = ((m * Wb : ℕ) : ℤ)) ∧
        σ mask = ((2 ^ Wb - 1 : ℕ) : ℤ) ∧ σ half = ((2 ^ Wb / 2 : ℕ) : ℤ) ∧ σ o = 1 ∧ σ c = 0)
      (fun σ => Function.update σ t
        ((((σ V + σ E).toNat / 2 ^ (σ e).toNat % 2 ^ Wb : ℕ) : ℤ) - (2 ^ Wb / 2 : ℕ)))
      (fun N σ => 7 * (2 * N + 2) + (σ e).toNat * (3 * (2 * N + 2))) := by
  intro l σ hl ⟨hWbN, hMN, hN, hE0, hE1, hS0, hS1, ⟨m, hm, he⟩, hmask, hhalf, ho, hc⟩
  have hWM : Wb * M ≤ l.length := by
    rw [← pow_mul] at hMN; exact (Nat.pow_le_pow_iff_right (by norm_num)).1 hMN
  have hmW : m * Wb ≤ l.length := by
    have : m * Wb ≤ M * Wb := Nat.mul_le_mul_right _ hm.le
    rw [Nat.mul_comm M] at this; omega
  have hpw : 2 ^ Wb ≤ 2 ^ l.length := Nat.pow_le_pow_right (by norm_num) hWbN
  set S := (σ V + σ E).toNat with hSdef
  have hSZ : ((S : ℕ) : ℤ) = σ V + σ E := Int.toNat_of_nonneg hS0
  have hSM : S < (2 ^ Wb) ^ M := by
    have : ((S : ℕ) : ℤ) < ((2 ^ Wb) ^ M : ℕ) := by rw [hSZ]; exact_mod_cast hS1
    exact_mod_cast this
  have hEv : rv l E = (σ E).toNat := by rw [hl]; exact tc_toNat hE0 hE1
  obtain ⟨l', cst, r, n, vv, k⟩ := run_crd (V := V) (E := E) htc hto hco htm hth hte hcm hch l
    Wb M m (fun p => S / (2 ^ Wb) ^ p % 2 ^ Wb) (σ V) (fun p => Nat.mod_lt _ (by positivity))
    hWbN hMN hm (by rw [hl])
    (by
      rw [hEv, sum_digits, Nat.mod_eq_of_lt hSM, hSZ, Int.toNat_of_nonneg hE0])
    (by rw [hl]; simp only [he]; exact tc_nat _ _ (lt_of_le_of_lt hmW Nat.lt_two_pow_self))
    (by rw [hl]; simp only [hmask]; exact tc_nat _ _ (by omega))
    (by rw [hl]; simp only [hhalf]; exact tc_nat _ _ (by
      have := Nat.div_le_self (2 ^ Wb) 2; omega))
    (by rw [hl]; simp [ho, tc_one' hN]) (by rw [hl]; simp [hc, tc_zero'])
  have heN : (σ e).toNat = m * Wb := by rw [he, Int.toNat_natCast]
  refine ⟨l', cst, r, n, ?_, by beta_reduce; rw [heN]; exact k⟩
  rw [vv, hl, tc_upd]
  beta_reduce
  rw [heN, ← pow_mul, Nat.mul_comm Wb m]

theorem aspec_cdiv_l {q r a d D s f m o : Fin K}
    (hqr : q ≠ r) (hqD : q ≠ D) (hqs : q ≠ s) (hqf : q ≠ f) (hqm : q ≠ m)
    (hrD : r ≠ D) (hrs : r ≠ s) (hrf : r ≠ f) (hrm : r ≠ m)
    (hDs : D ≠ s) (hDf : D ≠ f) (hDm : D ≠ m) (hsf : s ≠ f) (hsm : s ≠ m) (hfm : f ≠ m)
    (hoq : o ≠ q) (hor : o ≠ r) (hoD : o ≠ D) (hos : o ≠ s) (hof : o ≠ f) (hom : o ≠ m)
    (hdr : d ≠ r) (hdq : d ≠ q) :
    ASpec (RProg.cdiv q r a d D s f m o)
      (fun N σ => 1 ≤ N ∧ σ o = 1 ∧ 1 ≤ σ d ∧ σ d < 2 ^ N ∧ 0 ≤ σ a ∧ 2 * σ a < 2 ^ N ∧
        σ D = 0 ∧ σ s = 0 ∧ σ f = 0 ∧ σ m = 0)
      (fun σ => Function.update (Function.update σ q (σ a / σ d)) r (σ a % σ d))
      (fun N _ => 16 * (N + 1) * (2 * N + 2) + 4 * (2 * N + 2)) := by
  intro l σ hl ⟨hN, ho, hd1, hd2, ha0, ha1, h1, h2, h3, h4⟩
  obtain ⟨A, hA⟩ := Int.eq_ofNat_of_zero_le ha0
  obtain ⟨Dv, hDv⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ σ d)
  rw [hA] at ha1; rw [hDv] at hd1 hd2
  have hA' : A < 2 ^ l.length := by
    have : (2 * A : ℤ) < 2 ^ l.length := ha1
    have h2 : 2 * A < 2 ^ l.length := by exact_mod_cast this
    omega
  have hD' : Dv < 2 ^ l.length := by exact_mod_cast hd2
  have ra : rv l a = A := by rw [hl]; simp only [hA]; exact tc_nat _ _ hA'
  have rd : rv l d = Dv := by rw [hl]; simp only [hDv]; exact tc_nat _ _ hD'
  have z : ∀ i, σ i = 0 → rv l i = 0 := fun i hi => by rw [hl]; simp [hi, tc_zero']
  obtain ⟨l', c, rr, n, v, k⟩ := run_cdiv hqr hqD hqs hqf hqm hrD hrs hrf hrm hDs hDf hDm hsf
    hsm hfm hoq hor hoD hos hof hom hdr hdq l (by rw [hl]; simp [ho, tc_one' hN])
    (by rw [rd]; exact_mod_cast hd1) (by rw [ra]; exact_mod_cast ha1) (z _ h1) (z _ h2)
    (z _ h3) (z _ h4)
  refine ⟨l', c, rr, n, ?_, k⟩
  rw [v, ra, rd, hl]
  beta_reduce
  rw [hA, hDv]
  have e1 : (A / Dv : ℕ) = tc l.length ((A : ℤ) / (Dv : ℤ)) := by
    rw [show ((A : ℤ) / (Dv : ℤ)) = ((A / Dv : ℕ) : ℤ) by push_cast; rfl]
    exact (tc_nat _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) hA')).symm
  have e2 : (A % Dv : ℕ) = tc l.length ((A : ℤ) % (Dv : ℤ)) := by
    rw [show ((A : ℤ) % (Dv : ℤ)) = ((A % Dv : ℕ) : ℤ) by push_cast; rfl]
    exact (tc_nat _ _ (lt_of_le_of_lt (Nat.mod_le _ _) hA')).symm
  rw [e1, e2, tc_upd, tc_upd]

/-! ### Named forms -/

theorem aspec_shl {x c t o : Fin K} (hxt : x ≠ t) (hto : t ≠ o) (hxo : x ≠ o) :
    ASpec (RProg.cshl x c t o) (pShl c t o) (fShl x c) cShl := by
  refine (aspec_shl_l hxt hto hxo).mono fun N σ ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨h1, h2, h3, h4,
    lt_of_le_of_lt h5 (by exact_mod_cast Nat.lt_two_pow_self)⟩, ?_⟩
  have : (σ c).toNat ≤ N := by omega
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ this) _

theorem aspec_cwr {O w e t c o : Fin K} (htc : t ≠ c) (hto : t ≠ o) (hco : c ≠ o) (hte : t ≠ e)
    (hOt : O ≠ t) (hOc : O ≠ c) :
    ASpec (RProg.cwr O w e t c o) (pCwr e t c o) (fCwr O w e) cCwr := by
  refine (aspec_cwr_l htc hto hco hte hOt hOc).mono fun N σ ⟨h1, h2, h3, h4, h5, h6⟩ =>
    ⟨⟨h1, h2, h3, h4, h5, lt_of_le_of_lt h6 (by exact_mod_cast Nat.lt_two_pow_self)⟩, ?_⟩
  have : (σ e).toNat ≤ N := by omega
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ this) _

theorem aspec_cprodC {pR pI aR aI bR bI t1 t2 x y t : Fin K}
    (hnd : [pR, pI, t1, t2, x, y, t].Nodup)
    (haR : aR ∉ [pR, t1, t2, x, y, t]) (haI : aI ∉ [pR, t1, t2, x, y, t])
    (hbR : bR ∉ [pR, t1, t2, x, y, t]) (hbI : bI ∉ [pR, t1, t2, x, y, t]) :
    ASpec (RProg.cprodC pR pI aR aI bR bI t1 t2 x y t) (pCprod t1 t2 x y t)
      (fCprod pR pI aR aI bR bI) cCprod :=
  aspec_cprodC_l hnd haR haI hbR hbI

theorem aspec_crd {t V E e c mask half o : Fin K} (htc : t ≠ c) (hto : t ≠ o) (hco : c ≠ o)
    (htm : t ≠ mask) (hth : t ≠ half) (hte : t ≠ e) (hcm : c ≠ mask) (hch : c ≠ half)
    (Wb M : ℕ) :
    ASpec (RProg.crd t V E e c mask half o) (pCrd Wb M V E e c mask half o) (fCrd Wb t V E e)
      cCrd := by
  refine (aspec_crd_l htc hto hco htm hth hte hcm hch Wb M).mono fun N σ hp => ⟨hp, ?_⟩
  obtain ⟨-, hMN, -, -, -, -, -, ⟨m, hm, he⟩, -⟩ := hp
  have hWM : Wb * M ≤ N := by
    rw [← pow_mul] at hMN; exact (Nat.pow_le_pow_iff_right (by norm_num)).1 hMN
  have : (σ e).toNat ≤ N := by
    rw [he, Int.toNat_natCast]
    have : m * Wb ≤ M * Wb := Nat.mul_le_mul_right _ hm.le
    rw [Nat.mul_comm M] at this; omega
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ this) _

theorem aspec_cdiv {q r a d D s f m o : Fin K}
    (hqr : q ≠ r) (hqD : q ≠ D) (hqs : q ≠ s) (hqf : q ≠ f) (hqm : q ≠ m)
    (hrD : r ≠ D) (hrs : r ≠ s) (hrf : r ≠ f) (hrm : r ≠ m)
    (hDs : D ≠ s) (hDf : D ≠ f) (hDm : D ≠ m) (hsf : s ≠ f) (hsm : s ≠ m) (hfm : f ≠ m)
    (hoq : o ≠ q) (hor : o ≠ r) (hoD : o ≠ D) (hos : o ≠ s) (hof : o ≠ f) (hom : o ≠ m)
    (hdr : d ≠ r) (hdq : d ≠ q) :
    ASpec (RProg.cdiv q r a d D s f m o) (pCdiv a d D s f m o) (fCdiv q r a d) cCdiv :=
  aspec_cdiv_l hqr hqD hqs hqf hqm hrD hrs hrf hrm hDs hDf hDm hsf hsm hfm hoq hor hoD hos hof
    hom hdr hdq

/-! ### Counted loops -/

/-- **Counted loops.** If the counter `j` holds `k` under `Inv k`, and one iteration from a file
satisfying `Inv (k + 1)` satisfies the body's precondition, costs at most `B` and ends in a file
satisfying `Inv k`, then the loop runs `k` iterations and ends in `F^[k] σ`. -/
theorem aspec_loop {j : Fin K} {P : RProg K} {p : ℕ → (Fin K → ℤ) → Prop}
    {F : (Fin K → ℤ) → Fin K → ℤ} {C : ℕ → (Fin K → ℤ) → ℕ} (hP : ASpec P p F C)
    (N B : ℕ) (Inv : ℕ → (Fin K → ℤ) → Prop)
    (hj : ∀ k σ, Inv k σ → σ j = k ∧ (k : ℤ) < 2 ^ N)
    (hs : ∀ k σ, Inv (k + 1) σ → p N σ ∧ C N σ ≤ B ∧ Inv k (F σ)) :
    ∀ k l σ, l.length = N → rv l = (fun i => tc N (σ i)) → Inv k σ →
      ∃ l' c, Run (.loop j P) l l' c ∧ l'.length = N ∧
        rv l' = (fun i => tc N ((F^[k]) σ i)) ∧ Inv 0 (F^[k] σ) ∧
        c ≤ k * (2 * N + 2 + B) + (2 * N + 2) := by
  intro k
  induction k with
  | zero =>
    intro l σ hn hl hI
    have hz : rv l j = 0 := by
      rw [hl]; simp only [(hj 0 σ hI).1, Nat.cast_zero, tc_zero']
    refine ⟨l, _, Run.stop hz, hn, hl, hI, ?_⟩
    rw [hn]; omega
  | succ k ih =>
    intro l σ hn hl hI
    obtain ⟨hj1, hj2⟩ := hj (k + 1) σ hI
    have hz : rv l j ≠ 0 := by
      rw [hl]; simp only [hj1]
      rw [tc_nat N (k + 1) (by exact_mod_cast hj2)]; omega
    obtain ⟨hp, hC, hI'⟩ := hs k σ hI
    obtain ⟨l₁, c₁, r₁, n₁, v₁, k₁⟩ := hP l σ (by rw [hl, hn]) (by rw [hn]; exact hp)
    obtain ⟨l₂, c₂, r₂, n₂, v₂, hI₂, k₂⟩ := ih l₁ (F σ) (by rw [n₁, hn])
      (by rw [v₁, hn]) hI'
    refine ⟨l₂, _, Run.iter hz r₁ r₂, n₂, ?_, ?_, ?_⟩
    · rw [v₂, Function.iterate_succ_apply]
    · rw [Function.iterate_succ_apply]; exact hI₂
    · rw [hn] at k₁ ⊢
      have e : (k + 1) * (2 * N + 2 + B) = k * (2 * N + 2 + B) + (2 * N + 2 + B) :=
        Nat.succ_mul _ _
      omega

end PVNP.Discrete.SweepReg
