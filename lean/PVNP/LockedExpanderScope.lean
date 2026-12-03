import PVNP.InterfaceScope
import PVNP.CircuitCookLevin
import PVNP.TMCircuit
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# I-32 under its published admissibility conditions (#102)

Source: Part I, DOI 10.5281/zenodo.17743607 (published PDF MD5
`4ed0dd9e874a6064d85dfae111069383`), Appendix L: Definition L.2 (admissible encodings, p. 95),
Proposition L.3 (pp. 95–96), Proposition L.6 (p. 99), Lemma L.10, Proposition L.11 and Lemma L.13
(pp. 102–104), Theorem L.14 and Corollary L.15 (pp. 104–105), and the circuit upper bound of
Lemma K.3 (p. 93) and Lemma L.9 (p. 101).

**What the published statements quantify over.** Step 2 of the proof of Proposition L.3 fixes a
3-SAT instance `F_n` and takes as inputs its *assignments*: "For each assignment
`a ∈ {0,1}^{m(n)}`, let `x(a)` be the corresponding input … Let `R_a` denote the decision region in
`Ω` corresponding to '`a` satisfies `F_n`'". Lemma L.13 states the conclusion as
`C_Θ(F_n) ≥ 2^{Ω(n)}` for "a 3-SAT instance `F_n` on `n` variables". The computational task of the
literal statements is therefore the evaluation of a fixed formula, the language
`AssignLang F = {a | a satisfies F_{|a|}}`, not satisfiability. Definition L.2 admits, for each `n`
separately, encoders with (1) a polynomial-size description, (2) Lipschitz/bandlimited traces on a
fixed mesh, and (3) closure under composition and padding. It charges description length, not
running time.

**Results.**
* `assignLang_mem_Ppoly`: for every family of formulas with polynomially many clauses (every
  bounded-degree "locked expander" family has `O(n)` clauses), `AssignLang F ∈ Ppoly`. The
  projection `a ↦ pair (encDense n F_n) a` reduces it to the verifier language
  `V_SAT ∈ P_TM ⊆ Ppoly`. No expansion, locking or cluster property of `F` is used.
* `NUConstDecides`: non-uniform charged constant devices. The amplitude is the indicator of a
  language with polynomial-size circuits, held as the exact spatially constant solution of the
  frozen model (`PhysicalAudit.device_physics`: exact solution, zero curvature energy). They meet
  Definition L.2: (1) the circuit family is a polynomial description, (2) the field is constant
  (`field_lipschitz_zero`: Lipschitz constant `0`; it is the zeroth harmonic), and (3) `Ppoly` is
  closed under composition with projections, which includes padding by dummy variables
  (`CircuitCookLevin.Ppoly_of_projection`).
* `expanderGrowthNU_iff`: in this class the interface hypothesis for a language holds exactly when
  the language is not in `Ppoly`.
* `lockedExpander_literal_false`: **the literal Propositions L.3, L.6 and L.11 are refuted in
  the frozen readout model**, unconditionally, for every formula family with polynomially many
  clauses. For the evaluation problem the manuscript quantifies over, one admissible encoding has
  separator measure `0` at every input and time. The same refutation in the published
  stationary-witness semantics (the functional `E₀`, the operator `Θ`, weak stationary points
  under Dirichlet pin data) is `StationaryWitness.published_L3_refuted`.
* `lemmaL13_inconsistent_with_L9`: any cost measure that obeys the circuit upper bound of
  Lemma L.9 (= the curvature budget of Lemma K.3: polynomial cost for languages with
  polynomial-size circuits) violates the exponential lower bound of Lemma L.13 for every such
  family. Lemma L.13 contradicts Lemma L.9 of the same appendix.
* `not_Ppoly_of_exp_lower_bound`, `theoremL14_transfer`: Lemma L.9 is exactly the compatibility
  hypothesis of Corollary L.15. Under it, the lower bound of Theorem L.14 gives
  `SAT_dense ∉ Ppoly` and `P_TM ≠ NP_TM`, so Theorem L.14 is at least as hard as the classical
  separation and its published proof (through L.13) fails.
* `separator_curvature_deduction`: the published deduction `L.10 ∧ L.11 ⇒ L.13` is valid as a
  deduction. Its conclusion fails because both premises fail: L.10 by
  `SeparatorFrozen.no_uniform_separator_price` and L.11 by `lockedExpander_literal_false`.
* `locked_solutions_agree`, `locked_solutions_card_le_two`: Step 1 as sketched in Props. L.6/L.11
  (a lock on every edge of a connected expander, "flipping one requires simultaneous flips across
  its neighbors") admits at most **two** satisfying assignments, not `2^{Θ(n)}` basins.
  Exponentially many separated solution clusters need hyperedge constraints (for instance parity
  checks of a code with linear distance), not pairwise edge locks.
* `two_mul_card_edges_le`: in a graph of maximum degree `d` on `n` vertices there are at most
  `d n / 2` edges. Step 3 charges `Ω(1)` area per cut edge, so this mechanism yields at most linear
  interface measure, never `2^{γn}`.
* `expanderGrowthNU_SAT_iff`, `expanderGrowthNU_SAT_P_ne_NP`: for dense SAT (formulas as inputs, the
  reading of Theorem L.14 and of `ExpanderInterface.expanderGrowth_SAT_iff`) the non-uniform
  hypothesis is exactly `SAT_dense ∉ Ppoly`, which implies `P_TM ≠ NP_TM`. That reading stays open.

**The two readings.** With formulas as inputs (dense SAT) the interface hypothesis is
`P_TM ≠ NP_TM` for polynomial-time encoders (`ExpanderInterface.expanderGrowth_SAT_iff`) and
`SAT_dense ∉ Ppoly` for polynomial-description encoders (`expanderGrowthNU_SAT_iff`); both are open.
With assignments as inputs, the reading of the published text, the hypothesis is false. The
temporal constant-field counterexample of `InterfaceScope` needed an exponential-time SAT
decider only because it addressed the dense-SAT reading; for the published reading the constant
encoder evaluates a polynomial-size formula, so the published counterexample needs no hardness
assumption at all.
-/

namespace PVNP.LockedExpanderScope

open PVNP.Discrete PVNP.Discrete.SATV PVNP.PartI PVNP.Circuits PVNP.CircuitCookLevin
open PVNP.ExpanderInterface PVNP.PhysicalAudit

/-! ## The literal problem: evaluating a fixed instance on its assignments -/

/-- The inputs of Proposition L.3, Step 2: an assignment `a` of the fixed instance `F_{|a|}` over
the variables `0 … |a|-1`, accepted when it satisfies the instance (dense verifier). -/
def AssignLang (F : ℕ → Formula) : Set (List Bool) :=
  {a | pair (encDense a.length (F a.length)) a ∈ V_SAT}

theorem mem_V_SAT_pair (x w : List Bool) : pair x w ∈ V_SAT ↔ chkFrom w x 0 false true = true := by
  constructor
  · rintro ⟨x', w', h, hc⟩
    obtain ⟨rfl, rfl⟩ := pair_injective h
    exact hc
  · intro h
    exact ⟨x, w, rfl, h⟩

/-- `AssignLang F` is the evaluation of `F_n` at the assignment. -/
theorem mem_assignLang_iff (F : ℕ → Formula) (a : List Bool) (ha : 1 ≤ a.length)
    (hF : ∀ c ∈ F a.length, ∀ l ∈ c, l.1 < a.length) :
    a ∈ AssignLang F ↔ evalFormula (fun i => a.getD i false) (F a.length) = true := by
  show pair _ a ∈ V_SAT ↔ _
  rw [mem_V_SAT_pair, chk_formula a a.length ha rfl (F a.length) hF]

/-- The projection `a ↦ pair (encDense n F_n) a`: constants for the instance, input bits for the
assignment. -/
def assignProj (F : ℕ → Formula) (n : ℕ) : List Proj :=
  (encDense n (F n)).flatMap (fun b => [Proj.c true, Proj.c b]) ++
    Proj.c false :: (List.range n).map Proj.pos

theorem assignProj_ok (F : ℕ → Formula) (n : ℕ) : ∀ p ∈ assignProj F n, p.ok n := by
  intro p hp
  simp only [assignProj, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_map,
    List.mem_range, List.not_mem_nil, or_false] at hp
  rcases hp with ⟨b, -, rfl | rfl⟩ | rfl | ⟨i, hi, rfl⟩
  · trivial
  · trivial
  · trivial
  · exact hi

theorem map_range_getD (x : List Bool) :
    (List.range x.length).map (fun i => x.getD i false) = x := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem?_eq_getElem h2]

theorem assignProj_eval (F : ℕ → Formula) (x : List Bool) :
    (assignProj F x.length).map (Proj.eval fun i => x.getD i false) =
      pair (encDense x.length (F x.length)) x := by
  simp only [assignProj, pair, List.map_append, List.map_flatMap, List.map_cons, List.map_nil,
    Proj.eval, List.map_map]
  congr 2
  exact map_range_getD x

theorem encDense_length (n : ℕ) (F : Formula) : (encDense n F).length = 3 * n * F.length := by
  induction F with
  | nil => simp [encDense]
  | cons c F ih =>
    simp only [encDense, List.flatMap_cons, List.length_append, encClause_length,
      List.length_cons] at ih ⊢
    rw [ih]
    ring

theorem assignProj_length (F : ℕ → Formula) (n : ℕ) :
    (assignProj F n).length = 6 * n * (F n).length + 1 + n := by
  simp only [assignProj, List.length_append, List.length_flatMap, List.length_cons,
    List.length_map, List.length_range, List.length_nil]
  rw [List.map_const', List.sum_replicate, encDense_length]
  simp only [smul_eq_mul]
  ring

/-- **The literal problem has polynomial-size circuits** for every formula family with
polynomially many clauses. -/
theorem assignLang_mem_Ppoly (F : ℕ → Formula) (p : Polynomial ℕ)
    (hF : ∀ n, (F n).length ≤ p.eval n) : AssignLang F ∈ Ppoly := by
  refine Ppoly_of_projection (TMCircuit.P_TM_subset_Ppoly V_SAT_mem_P_TM) (assignProj F)
    (assignProj_ok F) (6 * Polynomial.X * p + Polynomial.X + 1) (fun n => ?_) (fun x => ?_)
  · rw [assignProj_length]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_ofNat]
    have := Nat.mul_le_mul_left (6 * n) (hF n)
    omega
  · rw [assignProj_eval]
    rfl

/-! ## Non-uniform charged constant devices (Definition L.2) -/

/-- Indicator encoders with polynomial-size circuits: the polynomial description of
Definition L.2 (1), chosen separately for every length as the encoders `E ∈ E_n`. -/
def ppolyEnc : Set (List Bool → ℂ) := {A | ∃ L ∈ Ppoly, A = indicatorAmp L}

/-- A non-uniform charged constant device decides `Lang`: its amplitude is the indicator of a
language with polynomial-size circuits, of norm at most `1`, read out at every time. -/
def NUConstDecides (κ β γ : ℝ) (A : List Bool → ℂ) (Lang : Set (List Bool)) : Prop :=
  A ∈ ppolyEnc ∧ ∀ x, ‖A x‖ ≤ 1 ∧ ∀ t : ℝ, (1 / 2 < readout κ β γ (A x) t ↔ x ∈ Lang)

theorem nuConstDecides_mem_Ppoly {κ β γ : ℝ} {A : List Bool → ℂ} {Lang : Set (List Bool)}
    (h : NUConstDecides κ β γ A Lang) : Lang ∈ Ppoly := by
  obtain ⟨⟨L', hL', rfl⟩, hdec⟩ := h
  have : Lang = L' := by
    ext x
    rw [← (hdec x).2 0, ← (indicatorAmp_decides κ β γ L' x).2 0]
  rw [this]
  exact hL'

theorem indicator_nuConstDecides (κ β γ : ℝ) {Lang : Set (List Bool)} (h : Lang ∈ Ppoly) :
    NUConstDecides κ β γ (indicatorAmp Lang) Lang :=
  ⟨⟨Lang, h, rfl⟩, indicatorAmp_decides κ β γ Lang⟩

/-- Every polynomial-time charged constant device is a non-uniform one (`P_TM ⊆ Ppoly`). -/
theorem nuConstDecides_of_constDecides {κ β γ : ℝ} {A : List Bool → ℂ} {Lang : Set (List Bool)}
    (h : ConstDecides κ β γ A Lang) : NUConstDecides κ β γ A Lang := by
  obtain ⟨⟨L', hL', rfl⟩, hdec⟩ := h
  exact ⟨⟨L', TMCircuit.P_TM_subset_Ppoly hL', rfl⟩, hdec⟩

/-- Definition L.2 (2) for these devices: the field is spatially constant, so it is Lipschitz
with constant `0` (and it is the zeroth harmonic on every mesh cell). -/
theorem field_lipschitz_zero (κ β γ : ℝ) (A : ℂ) (t : ℝ) : LipschitzWith 0 (field κ β γ A t) := by
  have h : field κ β γ A t = fun _ => field κ β γ A t (0, 0) :=
    funext fun x => field_const κ β γ A t x (0, 0)
  rw [h]
  exact LipschitzWith.const _

/-- **The interface hypothesis in the non-uniform constant class is exactly `Lang ∉ Ppoly`.** -/
theorem expanderGrowthNU_iff (κ β γ : ℝ) (Lang : Set (List Bool)) :
    ExpanderGrowth (NUConstDecides κ β γ) (fun _ _ => 1) (constTraj κ β γ) Lang ↔
      Lang ∉ Ppoly := by
  constructor
  · rintro ⟨c₀, hc₀, γ', -, hgrow⟩ hP
    obtain ⟨x, -, t, ht⟩ := hgrow _ (indicator_nuConstDecides κ β γ hP) 0
    rw [constTraj, sep_const] at ht
    have hpos : 0 < c₀ * 2 ^ (γ' * x.length) := by positivity
    exact absurd ht (not_le.2 (ENNReal.ofReal_pos.2 hpos))
  · intro hP
    exact ⟨1, one_pos, 1, one_pos, fun A hA => absurd (nuConstDecides_mem_Ppoly hA) hP⟩

/-- **Refutation of the literal Propositions L.3, L.6 and L.11.** For every formula family with
polynomially many clauses, in particular every bounded-degree locked expander family, an admissible
encoding of the evaluation problem has separator measure `0` at every input and time. -/
theorem lockedExpander_literal_false (κ β γ : ℝ) (F : ℕ → Formula) (p : Polynomial ℕ)
    (hF : ∀ n, (F n).length ≤ p.eval n) :
    ¬ ExpanderGrowth (NUConstDecides κ β γ) (fun _ _ => 1) (constTraj κ β γ) (AssignLang F) :=
  fun h => (expanderGrowthNU_iff κ β γ _).1 h (assignLang_mem_Ppoly F p hF)

/-- The witness device of the refutation: it decides the literal problem, and its separator
measure is `0` at every input, time and torus side. -/
theorem lockedExpander_zero_separator (κ β γ : ℝ) (F : ℕ → Formula) (p : Polynomial ℕ)
    (hF : ∀ n, (F n).length ≤ p.eval n) :
    NUConstDecides κ β γ (indicatorAmp (AssignLang F)) (AssignLang F) ∧
      ∀ (L : ℝ) (x : List Bool) (t : ℝ),
        sep L (constTraj κ β γ (indicatorAmp (AssignLang F)) x t) = 0 :=
  ⟨indicator_nuConstDecides κ β γ (assignLang_mem_Ppoly F p hF), fun L _ t => sep_const κ β γ L _ t⟩

/-- **Dense-SAT reading (Theorem L.14).** With formulas as inputs the non-uniform hypothesis is
exactly `SAT_dense ∉ Ppoly`. -/
theorem expanderGrowthNU_SAT_iff (κ β γ : ℝ) :
    ExpanderGrowth (NUConstDecides κ β γ) (fun _ _ => 1) (constTraj κ β γ) SAT_dense ↔
      SAT_dense ∉ Ppoly :=
  expanderGrowthNU_iff κ β γ _

/-- ... and it implies `P_TM ≠ NP_TM`, so it cannot be proved without a classical separation. -/
theorem expanderGrowthNU_SAT_P_ne_NP (κ β γ : ℝ)
    (h : ExpanderGrowth (NUConstDecides κ β γ) (fun _ _ => 1) (constTraj κ β γ) SAT_dense) :
    P_TM ≠ NP_TM :=
  TMCircuit.P_ne_NP_of_not_Ppoly ((expanderGrowthNU_SAT_iff κ β γ).1 h)

/-! ## Lemma L.13 against Lemma K.3 -/

/-- A natural polynomial is at most `q(1) (n+1)^{deg q}`. -/
theorem eval_le_mul_pow (q : Polynomial ℕ) (n : ℕ) :
    q.eval n ≤ q.eval 1 * (n + 1) ^ q.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  simp only [one_pow, mul_one]
  apply Nat.mul_le_mul_left
  calc n ^ i ≤ (n + 1) ^ i := Nat.pow_le_pow_left (Nat.le_succ n) i
    _ ≤ (n + 1) ^ q.natDegree :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

/-- Every natural polynomial is eventually below every exponential `c 2^{γ n}`, `c, γ > 0`. -/
theorem poly_lt_exp (q : Polynomial ℕ) {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    ∃ N : ℕ, ∀ n ≥ N, ((q.eval n : ℕ) : ℝ) < c * 2 ^ (γ * n) := by
  set r : ℝ := (2 : ℝ) ^ γ with hr
  have hr1 : 1 < r := Real.one_lt_rpow (by norm_num) hγ
  have hr0 : 0 < r := by positivity
  set d := q.natDegree
  set S : ℝ := ((q.eval 1 : ℕ) : ℝ) with hS
  have hS0 : 0 ≤ S := by positivity
  have ht : Filter.Tendsto (fun n : ℕ => (S + 1) * (2 : ℝ) ^ d * ((n : ℝ) ^ d / r ^ n))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt d hr1).const_mul ((S + 1) * 2 ^ d)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds hc))
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnN : N ≤ n := le_of_max_le_left hn
  have hrn : 0 < r ^ n := pow_pos hr0 n
  have key := hN n hnN
  rw [mul_div_assoc', div_lt_iff₀ hrn] at key
  have hexp : (2 : ℝ) ^ (γ * (n : ℝ)) = r ^ n := by
    rw [hr, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  rw [hexp]
  have h1 : ((q.eval n : ℕ) : ℝ) ≤ S * ((n : ℝ) + 1) ^ d := by
    have := eval_le_mul_pow q n
    rw [hS]
    exact_mod_cast this
  have h2 : ((n : ℝ) + 1) ^ d ≤ (2 : ℝ) ^ d * (n : ℝ) ^ d := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  have hnd : 0 ≤ (n : ℝ) ^ d := by positivity
  calc ((q.eval n : ℕ) : ℝ) ≤ S * ((n : ℝ) + 1) ^ d := h1
    _ ≤ S * ((2 : ℝ) ^ d * (n : ℝ) ^ d) := mul_le_mul_of_nonneg_left h2 hS0
    _ ≤ (S + 1) * (2 : ℝ) ^ d * (n : ℝ) ^ d := by
      have : 0 ≤ (2 : ℝ) ^ d * (n : ℝ) ^ d := by positivity
      nlinarith
    _ < c * r ^ n := key

/-- **The physical-to-classical transfer of Corollary L.15.** Let `cost L n` be any cost of
deciding `L` at length `n` (for instance `C_Θ` of the length-`n` slice). Lemma L.9 (p. 101; the
"curvature budget" of Lemma K.3) bounds the cost of a function by a fixed polynomial of the size
of any circuit computing it, so it gives the hypothesis `hL9`: languages with polynomial-size
circuits have polynomial cost. This is exactly the compatibility hypothesis of Corollary L.15.
Under it, an exponential lower bound of the form of Theorem L.14 places the language outside
`Ppoly`. -/
theorem not_Ppoly_of_exp_lower_bound (cost : Set (List Bool) → ℕ → ℝ)
    (hL9 : ∀ L ∈ Ppoly, ∃ q : Polynomial ℕ, ∀ n, cost L n ≤ ((q.eval n : ℕ) : ℝ))
    {L : Set (List Bool)}
    (hlb : ∃ c > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ N : ℕ, ∃ n ≥ N,
      c * (2 : ℝ) ^ (γ * (n : ℝ)) ≤ cost L n) :
    L ∉ Ppoly := by
  intro hL
  obtain ⟨c, hc, γ, hγ, h⟩ := hlb
  obtain ⟨q, hq⟩ := hL9 L hL
  obtain ⟨N, hN⟩ := poly_lt_exp q hc hγ
  obtain ⟨n, hn, hle⟩ := h N
  exact absurd (hle.trans (hq n)) (not_le.2 (hN n hn))

/-- **Theorem L.14 under Lemma L.9 is a classical separation.** Its lower bound for dense SAT,
with the paper's own Lemma L.9, gives `SAT_dense ∉ Ppoly` and hence `P_TM ≠ NP_TM`; no further
compatibility hypothesis is needed. So Theorem L.14 cannot be proved without proving
`P_TM ≠ NP_TM`. -/
theorem theoremL14_transfer (cost : Set (List Bool) → ℕ → ℝ)
    (hL9 : ∀ L ∈ Ppoly, ∃ q : Polynomial ℕ, ∀ n, cost L n ≤ ((q.eval n : ℕ) : ℝ))
    (hL14 : ∃ c > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ N : ℕ, ∃ n ≥ N,
      c * (2 : ℝ) ^ (γ * (n : ℝ)) ≤ cost SAT_dense n) :
    SAT_dense ∉ Ppoly ∧ P_TM ≠ NP_TM :=
  ⟨not_Ppoly_of_exp_lower_bound cost hL9 hL14,
    TMCircuit.P_ne_NP_of_not_Ppoly (not_Ppoly_of_exp_lower_bound cost hL9 hL14)⟩

/-- **Lemma L.13 contradicts Lemma L.9.** For the evaluation problem of every formula family with
polynomially many clauses, any cost that obeys Lemma L.9 violates the exponential lower bound of
Lemma L.13 (three pages later in the same appendix). -/
theorem lemmaL13_inconsistent_with_L9 (cost : Set (List Bool) → ℕ → ℝ)
    (hL9 : ∀ L ∈ Ppoly, ∃ q : Polynomial ℕ, ∀ n, cost L n ≤ ((q.eval n : ℕ) : ℝ))
    (F : ℕ → Formula) (p : Polynomial ℕ) (hF : ∀ n, (F n).length ≤ p.eval n) :
    ¬ ∃ c > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ N : ℕ, ∃ n ≥ N,
      c * (2 : ℝ) ^ (γ * (n : ℝ)) ≤ cost (AssignLang F) n :=
  fun h => not_Ppoly_of_exp_lower_bound cost hL9 h (assignLang_mem_Ppoly F p hF)

/-- **The published deduction `L.10 ∧ L.11 ⇒ L.13` is valid.** If every stationary witness obeys
the separator–curvature inequality (L.10) and every admissible encoding has an input all of whose
witnesses have interface measure at least `b` (L.11), then every admissible encoding has an input
all of whose witnesses have curvature energy at least `κ₀ b` (L.13). Both premises fail
(`SeparatorFrozen.no_uniform_separator_price`, `lockedExpander_literal_false`,
`lemmaL13_inconsistent_with_L9`). -/
theorem separator_curvature_deduction {Enc X W : Type*} (energy iface : Enc → X → W → ℝ)
    (wit : Enc → X → Set W) {κ₀ b : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hL10 : ∀ E x ψ, ψ ∈ wit E x → κ₀ * iface E x ψ ≤ energy E x ψ)
    (hL11 : ∀ E, ∃ x, ∀ ψ ∈ wit E x, b ≤ iface E x ψ) :
    ∀ E, ∃ x, ∀ ψ ∈ wit E x, κ₀ * b ≤ energy E x ψ := fun E => by
  obtain ⟨x, hx⟩ := hL11 E
  exact ⟨x, fun ψ hψ => (mul_le_mul_of_nonneg_left (hx ψ hψ) hκ₀).trans (hL10 E x ψ hψ)⟩

/-! ## Step 1 of Propositions L.6 and L.11: locks on the edges of a connected graph -/

section Locks

variable {V : Type*} (G : SimpleGraph V) (R : V → V → Bool → Bool → Prop)

/-- Along a walk, a lock on every edge propagates agreement of two solutions. -/
theorem locked_walk (hR : ∀ u v, G.Adj u v → ∀ x y y', R u v x y → R u v x y' → y = y')
    {a b : V → Bool} (ha : ∀ u v, G.Adj u v → R u v (a u) (a v))
    (hb : ∀ u v, G.Adj u v → R u v (b u) (b v)) :
    ∀ {u v : V} (_ : G.Walk u v), a u = b u → a v = b v := by
  intro u v w
  induction w with
  | nil => exact id
  | cons hadj _ ih =>
    intro hu
    apply ih
    have h2 := hb _ _ hadj
    rw [← hu] at h2
    exact hR _ _ hadj _ _ _ (ha _ _ hadj) h2

/-- **A lock on every edge of a connected graph determines the solution by one vertex.** If each
edge constraint is a lock (the value at one end determines the value at the other: "flipping one
requires simultaneous flips across its neighbors"), two solutions that agree at one vertex agree
everywhere. -/
theorem locked_solutions_agree (hG : G.Connected)
    (hR : ∀ u v, G.Adj u v → ∀ x y y', R u v x y → R u v x y' → y = y')
    {a b : V → Bool} (ha : ∀ u v, G.Adj u v → R u v (a u) (a v))
    (hb : ∀ u v, G.Adj u v → R u v (b u) (b v)) {v₀ : V} (h₀ : a v₀ = b v₀) : a = b := by
  funext v
  obtain ⟨w⟩ := hG.preconnected v₀ v
  exact locked_walk G R hR ha hb w h₀

open Classical in
/-- **Hence at most two satisfying assignments**, against the `2^{Θ(n)}` basins asserted in the
proofs of Propositions L.6 and L.11. -/
theorem locked_solutions_card_le_two [Fintype V] (hG : G.Connected)
    (hR : ∀ u v, G.Adj u v → ∀ x y y', R u v x y → R u v x y' → y = y') :
    (Finset.univ.filter (fun a : V → Bool => ∀ u v, G.Adj u v → R u v (a u) (a v))).card ≤ 2 := by
  obtain ⟨v₀⟩ := hG.nonempty
  calc _ ≤ (Finset.univ : Finset Bool).card := by
        apply Finset.card_le_card_of_injOn (fun a => a v₀) (fun _ _ => Finset.mem_univ _)
        intro a ha b hb hab
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ha hb
        exact locked_solutions_agree G R hG hR ha hb hab
    _ = 2 := rfl

/-- **Bounded degree gives linearly many edges.** With maximum degree `d` on `n` vertices there are
at most `d n / 2` edges, so a charge of `Ω(1)` area per cut edge (Step 3 of Props. L.3/L.6/L.11)
yields at most linear interface measure. -/
theorem two_mul_card_edges_le [Fintype V] [DecidableRel G.Adj] [DecidableEq V] (d : ℕ)
    (hd : ∀ v, G.degree v ≤ d) : 2 * G.edgeFinset.card ≤ d * Fintype.card V := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  calc ∑ v, G.degree v ≤ ∑ _v : V, d := Finset.sum_le_sum fun v _ => hd v
    _ = d * Fintype.card V := by simp [mul_comm]

end Locks

end PVNP.LockedExpanderScope
