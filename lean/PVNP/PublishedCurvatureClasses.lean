import PVNP.SATVerifier
import PVNP.WitnessSizeUniformity
import PVNP.CookLevinUniform

/-!
# Published Part I, Appendix M: the curvature-bounded classes and Lemma M.10

Source: Part I as published (Zenodo record 17743607, PDF of 27 November 2025), Appendix M and
§5.1. The definitions below follow the published text, not the revised repository source.

* §5.1 and App. M.1: the WCT curvature operator `Θ[ψ](y) = −Δψ(y) / (ψ(y) + ε e^{−α|ψ(y)|²})`
  (`theta`), with the discrete Laplacian of the lattice.
* (14): the cumulative curvature functional `Φ(ψ) = Σ_{y ∈ Λ} (|∇ψ(y)|² + |Θ[ψ](y)|²) ΔV`, with cell
  volume `ΔV = 1` (`Phi`).
* Def. M.3: a discrete WCC machine is a finite-state, radius-`r` local rule on a finite lattice
  `Λ_n ⊂ ℤ^d`. Here `d = 1` and `r = 1` (`PVNP.Discrete.WCC`), and `Λ_n` is the window
  `[−T−1, n+T+1]`, which contains the light cone of a run of length `T`.
* App. M.1: the bit-to-configuration encoding is injective, so a realization maps the cell symbols
  injectively to amplitudes, `ψ_t(y) = emb (C_t(y))` (`realize`).
* Def. M.1: `P_WCC` with a polynomial curvature rail (`PcurvPub`). Def. M.2: `NP_WCC` with
  curvature-bounded verifiers (`NPcurvPub`).

Results:
* `Phi_le`: every field with amplitudes of modulus at most `K` and nonnegative real part has
  `Φ ≤ |Λ| · c₀(K, ε, α)`.
* `PcurvPub_eq_P_TM`, `NPcurvPub_eq_NP_TM`: the curvature-bounded classes of Defs. M.1–M.2 are
  exactly `P_TM` and `NP_TM`. This is the published Theorems M.6–M.7 for the curvature-bounded
  classes: the rails exclude nothing.
* `not_lemmaM10`: **published Lemma M.10 is false**, for every polynomial-size formula family. One
  polynomial-time WCC decider of assignment checking, with one injective finite-precision
  realization, keeps its curvature energy below one fixed polynomial at every assignment and time.
* `thmM11_conclusion_iff`, `thmM11_step2_fails`: the conclusion (19) of Theorem M.11 for these
  classes is exactly `P_TM ≠ NP_TM`, and Step 2 of its proof fails. Every language of `P_TM`, in
  particular the supplied-assignment language `L⋆` (17) of any polynomial-time family, lies in
  `PcurvPub`.
* `published_internal_separation_iff`: the published Part I Theorem 5.6 and Part III Theorem 5.3,
  `P_WCC ≠ NP_WCC` for the discrete model, are exactly `P_TM ≠ NP_TM`, equivalently
  `CrossingSAT.SATLowerBound`.

None of this proves or refutes `P_TM ≠ NP_TM`.
-/

namespace PVNP.Discrete.Published

open PVNP.Discrete

/-! ### The published curvature operator and functional -/

/-- The published WCT curvature operator at a lattice site (Part I §5.1, App. M.1). -/
noncomputable def theta (ε α : ℝ) (ψ : ℤ → ℂ) (y : ℤ) : ℂ :=
  -(ψ (y - 1) - 2 * ψ y + ψ (y + 1)) / (ψ y + ((ε * Real.exp (-α * ‖ψ y‖ ^ 2) : ℝ) : ℂ))

/-- The published cumulative curvature functional (14) on the lattice `[a, b] ⊂ ℤ`, `ΔV = 1`. -/
noncomputable def Phi (ε α : ℝ) (ψ : ℤ → ℂ) (a b : ℤ) : ℝ :=
  ∑ y ∈ Finset.Icc a b, (‖ψ (y + 1) - ψ y‖ ^ 2 + ‖theta ε α ψ y‖ ^ 2)

/-- The per-site curvature constant for amplitudes of modulus at most `K`. -/
noncomputable def c0 (ε α K : ℝ) : ℝ := (2 * K) ^ 2 + (4 * K / (ε * Real.exp (-α * K ^ 2))) ^ 2

theorem c0_nonneg (ε α K : ℝ) : 0 ≤ c0 ε α K := by unfold c0; positivity

/-- **Per-site bound.** Amplitudes of modulus at most `K` with nonnegative real part keep the
regularizer `ψ + ε e^{−α|ψ|²}` at least `ε e^{−αK²}` away from `0`. -/
theorem site_le {ε α K : ℝ} (hε : 0 < ε) (hα : 0 ≤ α) (ψ : ℤ → ℂ) (hK : ∀ z, ‖ψ z‖ ≤ K)
    (hre : ∀ z, 0 ≤ (ψ z).re) (y : ℤ) :
    ‖ψ (y + 1) - ψ y‖ ^ 2 + ‖theta ε α ψ y‖ ^ 2 ≤ c0 ε α K := by
  have hK0 : 0 ≤ K := le_trans (norm_nonneg _) (hK 0)
  have hδ : 0 < ε * Real.exp (-α * K ^ 2) := by positivity
  have h1 : ‖ψ (y + 1) - ψ y‖ ≤ 2 * K := by
    calc ‖ψ (y + 1) - ψ y‖ ≤ ‖ψ (y + 1)‖ + ‖ψ y‖ := norm_sub_le _ _
      _ ≤ 2 * K := by linarith [hK (y + 1), hK y]
  have hnum : ‖-(ψ (y - 1) - 2 * ψ y + ψ (y + 1))‖ ≤ 4 * K := by
    rw [norm_neg]
    calc ‖ψ (y - 1) - 2 * ψ y + ψ (y + 1)‖ ≤ ‖ψ (y - 1) - 2 * ψ y‖ + ‖ψ (y + 1)‖ :=
          norm_add_le _ _
      _ ≤ ‖ψ (y - 1)‖ + ‖2 * ψ y‖ + ‖ψ (y + 1)‖ := by gcongr; exact norm_sub_le _ _
      _ = ‖ψ (y - 1)‖ + 2 * ‖ψ y‖ + ‖ψ (y + 1)‖ := by rw [norm_mul]; norm_num
      _ ≤ 4 * K := by linarith [hK (y - 1), hK y, hK (y + 1)]
  have hden : ε * Real.exp (-α * K ^ 2) ≤
      ‖ψ y + ((ε * Real.exp (-α * ‖ψ y‖ ^ 2) : ℝ) : ℂ)‖ := by
    have hexp : Real.exp (-α * K ^ 2) ≤ Real.exp (-α * ‖ψ y‖ ^ 2) := by
      apply Real.exp_le_exp.mpr
      have : ‖ψ y‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hK y) 2
      nlinarith
    calc ε * Real.exp (-α * K ^ 2) ≤ (ψ y).re + ε * Real.exp (-α * ‖ψ y‖ ^ 2) := by
          have := hre y
          nlinarith [mul_le_mul_of_nonneg_left hexp hε.le]
      _ = (ψ y + ((ε * Real.exp (-α * ‖ψ y‖ ^ 2) : ℝ) : ℂ)).re := by
          rw [Complex.add_re, Complex.ofReal_re]
      _ ≤ ‖ψ y + ((ε * Real.exp (-α * ‖ψ y‖ ^ 2) : ℝ) : ℂ)‖ := Complex.re_le_norm _
  have h2 : ‖theta ε α ψ y‖ ≤ 4 * K / (ε * Real.exp (-α * K ^ 2)) := by
    unfold theta
    rw [norm_div]
    exact div_le_div₀ (by positivity) hnum hδ hden
  have h1' : ‖ψ (y + 1) - ψ y‖ ^ 2 ≤ (2 * K) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h2' : ‖theta ε α ψ y‖ ^ 2 ≤ (4 * K / (ε * Real.exp (-α * K ^ 2))) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h2 2
  unfold c0
  linarith

/-- **The curvature functional is at most the lattice size times `c₀`.** -/
theorem Phi_le {ε α K : ℝ} (hε : 0 < ε) (hα : 0 ≤ α) (ψ : ℤ → ℂ) (hK : ∀ z, ‖ψ z‖ ≤ K)
    (hre : ∀ z, 0 ≤ (ψ z).re) {a b : ℤ} (hab : a ≤ b + 1) :
    Phi ε α ψ a b ≤ ((b - a + 1 : ℤ) : ℝ) * c0 ε α K := by
  unfold Phi
  calc ∑ y ∈ Finset.Icc a b, (‖ψ (y + 1) - ψ y‖ ^ 2 + ‖theta ε α ψ y‖ ^ 2)
      ≤ ∑ _y ∈ Finset.Icc a b, c0 ε α K :=
        Finset.sum_le_sum fun y _ => site_le hε hα ψ hK hre y
    _ = ((b - a + 1 : ℤ) : ℝ) * c0 ε α K := by
        rw [Finset.sum_const, nsmul_eq_mul, Int.card_Icc]
        congr 1
        have h := Int.toNat_of_nonneg (show 0 ≤ b + 1 - a by omega)
        rw [← Int.cast_natCast, h]
        push_cast
        ring

/-! ### Finite-precision realizations of discrete WCC machines -/

variable (A : WCC)

/-- A realization of a configuration through an amplitude map of the cell alphabet. -/
def realize (emb : A.S → ℝ) (c : ℤ → A.S) : ℤ → ℂ := fun y => (emb (c y) : ℂ)

/-- The curvature energy of the run on input `x` at time `t`, on the lattice
`Λ = [−T−1, |x|+T+1]` that contains the light cone of `T` steps (`WCC.run_blank_outside`). -/
noncomputable def runPhi (ε α : ℝ) (emb : A.S → ℝ) (T : ℕ) (x : List Bool) (t : ℕ) : ℝ :=
  Phi ε α (realize A emb (A.run (A.init x) t)) (-(T : ℤ) - 1) ((x.length : ℤ) + T + 1)

/-- The standard realization: the `k`-th cell symbol has amplitude `k`. -/
noncomputable def stdEmb : A.S → ℝ := fun s => ((Fintype.equivFin A.S s : ℕ) : ℝ)

theorem stdEmb_injective : Function.Injective (stdEmb A) := by
  intro s s' h
  simp only [stdEmb, Nat.cast_inj] at h
  exact (Fintype.equivFin A.S).injective (Fin.ext h)

theorem stdEmb_nonneg (s : A.S) : 0 ≤ stdEmb A s := Nat.cast_nonneg _

theorem stdEmb_le (s : A.S) : stdEmb A s ≤ Fintype.card A.S := by
  unfold stdEmb
  exact_mod_cast (Fintype.equivFin A.S s).isLt.le

/-- The per-site constant of a machine under the standard realization. -/
noncomputable def cA (ε α : ℝ) : ℝ := c0 ε α (Fintype.card A.S)

/-- **Every run has curvature energy at most the lattice size times `c_A`.** -/
theorem runPhi_le {ε α : ℝ} (hε : 0 < ε) (hα : 0 ≤ α) (T : ℕ) (x : List Bool) (t : ℕ) :
    runPhi A ε α (stdEmb A) T x t ≤ ((x.length : ℝ) + 2 * T + 3) * cA A ε α := by
  unfold runPhi cA
  have h := Phi_le (K := (Fintype.card A.S : ℝ)) hε hα (realize A (stdEmb A) (A.run (A.init x) t))
    (fun z => by
      simp only [realize, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (stdEmb_nonneg A _)]
      exact stdEmb_le A _)
    (fun z => by simp only [realize, Complex.ofReal_re]; exact stdEmb_nonneg A _)
    (a := -(T : ℤ) - 1) (b := (x.length : ℤ) + T + 1) (by omega)
  convert h using 2
  push_cast
  ring

/-! ### The curvature-bounded classes of Definitions M.1 and M.2 -/

/-- **Published Definition M.1**: languages decided in polynomial time by a discrete WCC machine
with an injective finite-precision realization whose curvature energy obeys a polynomial rail at
every step. -/
def PcurvPub (ε α : ℝ) : Set (Set (List Bool)) :=
  {L | ∃ (A : WCC) (p : Polynomial ℕ), A.Decides L (fun n => p.eval n) ∧
    ∃ emb : A.S → ℝ, Function.Injective emb ∧ ∃ K : Polynomial ℕ, ∀ x : List Bool,
      ∀ t ≤ p.eval x.length, runPhi A ε α emb (p.eval x.length) x t ≤ ((K.eval x.length : ℕ) : ℝ)}

/-- **Published Definition M.2**: languages with curvature-bounded polynomial-time verifiers. -/
def NPcurvPub (ε α : ℝ) : Set (Set (List Bool)) := NPOf (PcurvPub ε α)

/-- The polynomial rail achieved by the standard realization. -/
noncomputable def railPoly (ε α : ℝ) (p : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C ⌈cA A ε α⌉₊ * (Polynomial.X + 2 * p + 3)

theorem runPhi_le_rail {ε α : ℝ} (hε : 0 < ε) (hα : 0 ≤ α) (p : Polynomial ℕ) (x : List Bool)
    (t : ℕ) :
    runPhi A ε α (stdEmb A) (p.eval x.length) x t ≤
      (((railPoly A ε α p).eval x.length : ℕ) : ℝ) := by
  have h := runPhi_le A hε hα (p.eval x.length) x t
  have hc : cA A ε α ≤ (⌈cA A ε α⌉₊ : ℝ) := Nat.le_ceil _
  have hc0 : 0 ≤ cA A ε α := c0_nonneg _ _ _
  have hw : (0 : ℝ) ≤ (x.length : ℝ) + 2 * (p.eval x.length : ℕ) + 3 := by positivity
  simp only [railPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_ofNat]
  push_cast
  calc runPhi A ε α (stdEmb A) (p.eval x.length) x t
      ≤ ((x.length : ℝ) + 2 * (p.eval x.length : ℕ) + 3) * cA A ε α := h
    _ ≤ ((x.length : ℝ) + 2 * (p.eval x.length : ℕ) + 3) * (⌈cA A ε α⌉₊ : ℝ) :=
        mul_le_mul_of_nonneg_left hc hw
    _ = (⌈cA A ε α⌉₊ : ℝ) * ((x.length : ℝ) + 2 * ((p.eval x.length : ℕ) : ℝ) + 3) := by ring

/-- **Definition M.1 is `P`: polynomial curvature rails exclude nothing.** -/
theorem PcurvPub_eq_P_TM {ε α : ℝ} (hε : 0 < ε) (hα : 0 ≤ α) : PcurvPub ε α = P_TM := by
  rw [← P_WCC_eq_P_TM]
  ext L
  constructor
  · rintro ⟨A, p, h, -⟩
    exact ⟨A, p, h⟩
  · rintro ⟨A, p, h⟩
    exact ⟨A, p, h, stdEmb A, stdEmb_injective A, railPoly A ε α p,
      fun x t _ => runPhi_le_rail A hε hα p x t⟩

/-- **Definition M.2 is `NP`.** -/
theorem NPcurvPub_eq_NP_TM {ε α : ℝ} (hε : 0 < ε) (hα : 0 ≤ α) : NPcurvPub ε α = NP_TM := by
  unfold NPcurvPub NP_TM
  rw [PcurvPub_eq_P_TM hε hα]

/-! ### Lemma M.10 and Theorem M.11 -/

/-- **Published Lemma M.10** (Part I, App. M.6), for the encoded formulas `fam n` of a family, in its
asymptotic reading. Every polynomial-time discrete WCC decider of assignment checking, under every
injective finite-precision realization, exceeds every polynomial curvature bound at some
assignment and some time, for all large `n`. The published statement puts `∃ n₀` in front of all
machines and bounds, so it implies this reading. -/
def LemmaM10 (ε α : ℝ) (fam : ℕ → List Bool) : Prop :=
  ∀ (A : WCC) (T : Polynomial ℕ), A.Decides SATV.V_SAT (fun m => T.eval m) →
    ∀ emb : A.S → ℝ, Function.Injective emb →
      ∀ p : Polynomial ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ a : List Bool, a.length = n ∧
        ∃ t ≤ T.eval (pair (fam n) a).length,
          ((p.eval n : ℕ) : ℝ) < runPhi A ε α emb (T.eval (pair (fam n) a).length) (pair (fam n) a) t

/-- **Published Lemma M.10 is false** for every family of formulas of polynomial size. Assignment
checking is in `P_TM`, so some polynomial-time WCC decides it, and under the standard
realization its curvature energy stays below one fixed polynomial in `n` at every assignment of
length `n` and every time. -/
theorem not_lemmaM10 {ε α : ℝ} (hε : 0 < ε) (hα : 0 ≤ α) (fam : ℕ → List Bool)
    (s : Polynomial ℕ) (hs : ∀ n, (fam n).length ≤ s.eval n) : ¬ LemmaM10 ε α fam := by
  intro h
  obtain ⟨A, T, hA⟩ : SATV.V_SAT ∈ P_WCC := P_WCC_eq_P_TM ▸ SATV.V_SAT_mem_P_TM
  set N : Polynomial ℕ := 2 * s + 1 + Polynomial.X with hN
  set q : Polynomial ℕ := Polynomial.C ⌈cA A ε α⌉₊ * (N + 2 * T.comp N + 3) with hq
  obtain ⟨n₀, hn⟩ := h A T hA (stdEmb A) (stdEmb_injective A) q
  obtain ⟨a, ha, t, -, hlt⟩ := hn n₀ le_rfl
  set y := pair (fam n₀) a
  have hlen : y.length ≤ N.eval n₀ := by
    simp only [y, pair_length, hN, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, ha]
    have := hs n₀
    omega
  have hT : T.eval y.length ≤ T.eval (N.eval n₀) := eval_mono_nat T hlen
  have hle := runPhi_le A hε hα (T.eval y.length) y t
  have hc : cA A ε α ≤ (⌈cA A ε α⌉₊ : ℝ) := Nat.le_ceil _
  have hc0 : 0 ≤ cA A ε α := c0_nonneg _ _ _
  have hlenR : (y.length : ℝ) ≤ (N.eval n₀ : ℕ) := by exact_mod_cast hlen
  have hTR : ((T.eval y.length : ℕ) : ℝ) ≤ ((T.eval (N.eval n₀) : ℕ) : ℝ) := by exact_mod_cast hT
  have hqe : ((q.eval n₀ : ℕ) : ℝ) =
      (⌈cA A ε α⌉₊ : ℝ) * (((N.eval n₀ : ℕ) : ℝ) + 2 * ((T.eval (N.eval n₀) : ℕ) : ℝ) + 3) := by
    simp only [hq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_comp, Polynomial.eval_ofNat]
    push_cast
    ring
  have hw : (0 : ℝ) ≤ ((N.eval n₀ : ℕ) : ℝ) + 2 * ((T.eval (N.eval n₀) : ℕ) : ℝ) + 3 := by
    positivity
  have key : runPhi A ε α (stdEmb A) (T.eval y.length) y t ≤ ((q.eval n₀ : ℕ) : ℝ) := by
    rw [hqe]
    calc runPhi A ε α (stdEmb A) (T.eval y.length) y t
        ≤ ((y.length : ℝ) + 2 * ((T.eval y.length : ℕ) : ℝ) + 3) * cA A ε α := hle
      _ ≤ (((N.eval n₀ : ℕ) : ℝ) + 2 * ((T.eval (N.eval n₀) : ℕ) : ℝ) + 3) * cA A ε α := by
          apply mul_le_mul_of_nonneg_right _ hc0
          linarith
      _ ≤ (((N.eval n₀ : ℕ) : ℝ) + 2 * ((T.eval (N.eval n₀) : ℕ) : ℝ) + 3) *
            (⌈cA A ε α⌉₊ : ℝ) := mul_le_mul_of_nonneg_left hc hw
      _ = _ := by ring
  linarith

/-- **Theorem M.11, conclusion (19)**, for the curvature-bounded classes of Definitions M.1–M.2:
exactly the classical separation. -/
theorem thmM11_conclusion_iff {ε α : ℝ} (hε : 0 < ε) (hα : 0 ≤ α) :
    PcurvPub ε α ≠ NPcurvPub ε α ↔ P_TM ≠ NP_TM := by
  rw [PcurvPub_eq_P_TM hε hα, NPcurvPub_eq_NP_TM hε hα]

/-- **Step 2 of the proof of Theorem M.11 fails.** Every language of `P_TM` is decided within
polynomial curvature rails. This includes the supplied-assignment language `L⋆` (17) of any
polynomial-time formula family, and assignment checking itself (`V_SAT_mem_PcurvPub`). -/
theorem thmM11_step2_fails {ε α : ℝ} (hε : 0 < ε) (hα : 0 ≤ α) {L : Set (List Bool)}
    (hL : L ∈ P_TM) : L ∈ PcurvPub ε α := by
  rw [PcurvPub_eq_P_TM hε hα]
  exact hL

theorem V_SAT_mem_PcurvPub {ε α : ℝ} (hε : 0 < ε) (hα : 0 ≤ α) : SATV.V_SAT ∈ PcurvPub ε α :=
  thmM11_step2_fails hε hα SATV.V_SAT_mem_P_TM

/-! ### The published internal separation theorems -/

/-- **Published Part I Theorem 5.6 and Part III Theorem 5.3**, `P_WCC ≠ NP_WCC` for the discrete
model (App. M.4, Part II), are exactly the classical separation `P_TM ≠ NP_TM`. -/
theorem published_internal_separation_iff : P_WCC ≠ NP_WCC ↔ P_TM ≠ NP_TM :=
  not_congr p_vs_np_discrete_transfer

/-- The same statement is exactly the SAT lower bound `CrossingSAT.SATLowerBound`. -/
theorem published_internal_separation_iff_SATLowerBound :
    P_WCC ≠ NP_WCC ↔ PVNP.CrossingSAT.SATLowerBound :=
  published_internal_separation_iff.trans PVNP.CookLevin.Gen.satLowerBound_iff_P_ne_NP.symm

end PVNP.Discrete.Published
