import PVNP.TseitinSAT

/-!
# Resolving interactions through the energy landscape: concealment, dimensional lock, width

This module makes the keyed-curvature and dimensional-lock mechanism precise in a setting where it
can be stated without assuming its conclusion. A device learns about a constraint system
only through its *energy landscape*: it may evaluate the number of violated constraints at
configurations of its choice, in adaptive batches. A batch can be a parallel round, the stencil of
a finite difference of any order (position, velocity, acceleration, jerk and so on), or any other
finite set of evaluations. The satisfying assignment, if any, is unknown.

* `Strat`: adaptive batched probing strategies; `cost` counts evaluations, `rounds` counts batches.
* `seen_eq_univ`, `card_le_cost`: **concealment**. If each keyed landscape agrees with a base
  landscape except at its own key, and the decision distinguishes every keyed landscape from the
  base one, then every correct strategy evaluates every configuration.
* `lqc`, `effDim`: landscape query complexity and the **effective interaction dimension**
  `⌊log₂ lqc⌋`. The definition uses no geometry, so it is independent of the spatial dimension.
* `dimensional_lock`: in a medium whose round `r` can evaluate at most `c (r+1)^d` configurations
  (a `d`-dimensional light-cone volume), every correct strategy with `R` rounds satisfies
  `2 ^ effDim ≤ c R^(d+1)`.
* `effDim_needle`: the keyed (needle) landscapes on `n` binary degrees of freedom have effective
  dimension exactly `n`.
* `keyF`, `keyG`, `energy_keyF`, `energy_keyG`: explicit CNF formulas realizing the needle and flat
  landscapes, with `encDense` images inside and outside `SAT_dense`.
* `energy_local`: **local determination**. If every clause has at most `w` literals, mixed finite
  differences of the energy over more than `w` coordinates vanish. Hence the energy is determined
  everywhere by its values on any Hamming ball of radius `w`.
* `mdiff_needle_far`, `mdiff_needle_top`: **keyed curvature, recovered**. The needle landscape's
  mixed differences vanish on every stencil that avoids the key, while its mixed difference of
  full order `n` at the key is `±1`. The keyed structure is an interaction of order `n`, which
  width `w < n` forbids.
* `effDim_width_le`: satisfiability of width-`w` formulas over `n` variables is decided by one
  round of at most `(n+1)^w` evaluations, so their effective dimension is at most `log₂ (n+1)^w`.
* `needle_requires_width`: a needle landscape is realized by no formula of width below `n`.
* `keyed_cost`, `landscape_frontier`: through the landscape alone, the keyed formulas cost `2ⁿ`
  evaluations, while every width-`w` family costs at most `(n+1)^w`.
* `keyF_length`, `keyG_length`, `keyClause_getLast` (section 8, description access): the keyed
  formulas expose both the answer (their clause count) and the key (the polarity of each clause's
  last literal) to a reader of the formula.
* `tseitin_landscape_cost` (section 9): Tseitin formulas on bounded-degree graphs are decided
  through the landscape with polynomially many evaluations.

Every lower bound here concerns landscape access. None is a lower bound for deciders that read the
formula itself; section 8 shows that reading the formula can bypass the concealment completely.
-/

namespace PVNP.LandscapeAccess

open Finset

/-! ## 1. Adaptive batched probing strategies -/

/-- An adaptive batched probing strategy over configurations `X` with landscape values in `R`.
`probe B k` evaluates the landscape on the whole batch `B` and continues with `k` applied to the
observed values. -/
inductive Strat (X R : Type) where
  | done : Bool → Strat X R
  | probe (B : Finset X) (k : (B → R) → Strat X R) : Strat X R

namespace Strat

variable {X R : Type}

/-- The answer of `S` on the landscape `f`. -/
def run (f : X → R) : Strat X R → Bool
  | done b => b
  | probe _ k => run f (k fun x => f x)

/-- Total number of landscape evaluations along the run. -/
def cost (f : X → R) : Strat X R → ℕ
  | done _ => 0
  | probe B k => B.card + cost f (k fun x => f x)

/-- Number of batches (rounds) along the run. -/
def rounds (f : X → R) : Strat X R → ℕ
  | done _ => 0
  | probe _ k => rounds f (k fun x => f x) + 1

/-- Configurations evaluated along the run. -/
def seen [DecidableEq X] (f : X → R) : Strat X R → Finset X
  | done _ => ∅
  | probe B k => B ∪ seen f (k fun x => f x)

/-- `S` evaluates at most `cap r` configurations in round `r`, on every branch. -/
def Capped : (ℕ → ℕ) → Strat X R → Prop
  | _, done _ => True
  | cap, probe B k => B.card ≤ cap 0 ∧ ∀ v, Capped (fun r => cap (r + 1)) (k v)

theorem card_seen_le_cost [DecidableEq X] (f : X → R) (S : Strat X R) :
    (S.seen f).card ≤ S.cost f := by
  induction S with
  | done b => simp [seen, cost]
  | probe B k ih =>
    simp only [seen, cost]
    exact (card_union_le _ _).trans (Nat.add_le_add_left (ih _) _)

/-- A run depends only on the landscape values at the configurations it evaluates. -/
theorem run_eq_of_agree [DecidableEq X] {f g : X → R} (S : Strat X R)
    (h : ∀ x ∈ S.seen f, f x = g x) : S.run g = S.run f ∧ S.seen g = S.seen f := by
  induction S with
  | done b => exact ⟨rfl, rfl⟩
  | probe B k ih =>
    have hB : (fun x : B => g x) = (fun x : B => f x) := by
      funext x
      exact (h x (by simp [seen, x.2])).symm
    have hk := ih (fun x : B => f x) (fun x hx => h x (by simp [seen, hx]))
    simp only [run, seen, hB]
    exact ⟨hk.1, by rw [hk.2]⟩

/-- Cost is at most the sum of the round capacities. -/
theorem cost_le_sum_cap (f : X → R) (S : Strat X R) :
    ∀ cap : ℕ → ℕ, S.Capped cap → S.cost f ≤ ∑ r ∈ range (S.rounds f), cap r := by
  induction S with
  | done b => intro cap _; simp [cost]
  | probe B k ih =>
    intro cap hcap
    obtain ⟨hB, hk⟩ := hcap
    have h := ih (fun x => f x) (fun r => cap (r + 1)) (hk _)
    beta_reduce at h
    simp only [cost, rounds]
    rw [sum_range_succ']
    omega

end Strat

open Strat

/-- Light-cone capacities sum to at most `c R^(d+1)`. -/
theorem sum_lightcone_le (c d R : ℕ) : ∑ r ∈ range R, c * (r + 1) ^ d ≤ c * R ^ (d + 1) := by
  calc ∑ r ∈ range R, c * (r + 1) ^ d ≤ ∑ _r ∈ range R, c * R ^ d := by
        apply sum_le_sum
        intro r hr
        have := mem_range.1 hr
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = c * R ^ (d + 1) := by rw [sum_const, card_range, smul_eq_mul, pow_succ]; ring

/-! ## 2. Concealment -/

section Conceal

variable {X R : Type} [Fintype X] [DecidableEq X]

/-- **Concealment.** Let each keyed landscape `f k` agree with the base landscape `f₀` away from
its key `k`, and let the decision `P` separate every keyed landscape from `f₀`. Then every
strategy that decides `P` on all of them evaluates every configuration when run on `f₀`. -/
theorem seen_eq_univ {f₀ : X → R} {f : X → X → R} (hf : ∀ k x, x ≠ k → f k x = f₀ x)
    {P : (X → R) → Bool} (hP : ∀ k, P (f k) ≠ P f₀) (S : Strat X R)
    (h₀ : S.run f₀ = P f₀) (hk : ∀ k, S.run (f k) = P (f k)) : S.seen f₀ = univ := by
  apply eq_univ_of_forall
  intro k
  by_contra hns
  have hag : ∀ x ∈ S.seen f₀, f₀ x = f k x := fun x hx =>
    (hf k x (by rintro rfl; exact hns hx)).symm
  have hr := (run_eq_of_agree S hag).1
  exact hP k (by rw [← hk k, ← h₀, hr])

/-- The concealment bound in counting form. -/
theorem card_le_cost {f₀ : X → R} {f : X → X → R} (hf : ∀ k x, x ≠ k → f k x = f₀ x)
    {P : (X → R) → Bool} (hP : ∀ k, P (f k) ≠ P f₀) (S : Strat X R)
    (h₀ : S.run f₀ = P f₀) (hk : ∀ k, S.run (f k) = P (f k)) : Fintype.card X ≤ S.cost f₀ := by
  have h := card_seen_le_cost f₀ S
  rwa [seen_eq_univ hf hP S h₀ hk, card_univ] at h

end Conceal

/-! ## 3. Effective interaction dimension and the dimensional lock -/

section Dim

variable {X R : Type}

/-- **Landscape query complexity** of deciding `P` on the family `𝓕`: the least worst-case
number of evaluations of a strategy that is correct on every landscape of `𝓕`. -/
noncomputable def lqc (𝓕 : Set (X → R)) (P : (X → R) → Bool) : ℕ :=
  sInf {c | ∃ S : Strat X R, ∀ f ∈ 𝓕, S.run f = P f ∧ S.cost f ≤ c}

/-- **Effective interaction dimension**: the number of binary degrees of freedom that the
landscape conceals from the decision, `⌊log₂⌋` of the landscape query complexity. -/
noncomputable def effDim (𝓕 : Set (X → R)) (P : (X → R) → Bool) : ℕ :=
  Nat.log 2 (lqc 𝓕 P)

theorem lqc_le {𝓕 : Set (X → R)} {P : (X → R) → Bool} (S : Strat X R) (c : ℕ)
    (hS : ∀ f ∈ 𝓕, S.run f = P f ∧ S.cost f ≤ c) : lqc 𝓕 P ≤ c :=
  Nat.sInf_le ⟨S, hS⟩

theorem two_pow_effDim_le (𝓕 : Set (X → R)) (P : (X → R) → Bool) (h : lqc 𝓕 P ≠ 0) :
    2 ^ effDim 𝓕 P ≤ lqc 𝓕 P :=
  Nat.pow_log_le_self 2 h

/-- **Dimensional lock.** Suppose round `r` of a strategy can evaluate at most `c (r+1)^d`
configurations, as in a `d`-dimensional medium whose light cone after `r` steps has volume at most
`c (r+1)^d`. If the strategy is correct on the family and uses at most `R` rounds on every
landscape of it, then `2 ^ effDim ≤ c R^(d+1)`. -/
theorem dimensional_lock {𝓕 : Set (X → R)} {P : (X → R) → Bool} (S : Strat X R) {c d R : ℕ}
    (hS : ∀ f ∈ 𝓕, S.run f = P f) (hcap : S.Capped fun r => c * (r + 1) ^ d)
    (hR : ∀ f ∈ 𝓕, S.rounds f ≤ R) (hpos : lqc 𝓕 P ≠ 0) :
    2 ^ effDim 𝓕 P ≤ c * R ^ (d + 1) := by
  refine (two_pow_effDim_le 𝓕 P hpos).trans (lqc_le S _ fun f hf => ⟨hS f hf, ?_⟩)
  calc S.cost f ≤ ∑ r ∈ range (S.rounds f), c * (r + 1) ^ d := cost_le_sum_cap f S _ hcap
    _ ≤ c * (S.rounds f) ^ (d + 1) := sum_lightcone_le c d _
    _ ≤ c * R ^ (d + 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hR f hf) _)

end Dim

/-! ## 4. Keyed landscapes on `n` binary degrees of freedom -/

/-- Configurations of `n` binary degrees of freedom. -/
abbrev Cfg (n : ℕ) := Fin n → Bool

/-- The flat landscape: no zero. -/
def flat (n : ℕ) : Cfg n → ℕ := fun _ => 1

/-- The keyed (needle) landscape: flat except for a single zero at `key`. -/
def needle {n : ℕ} (key : Cfg n) : Cfg n → ℕ := fun x => if x = key then 0 else 1

/-- The decision: does the landscape vanish somewhere? -/
def hasZero {n : ℕ} (f : Cfg n → ℕ) : Bool := decide (∃ x, f x = 0)

/-- The keyed family: the flat landscape and every needle. -/
def needles (n : ℕ) : Set (Cfg n → ℕ) := insert (flat n) (Set.range needle)

theorem hasZero_flat (n : ℕ) : hasZero (flat n) = false := by simp [hasZero, flat]

theorem hasZero_needle {n : ℕ} (key : Cfg n) : hasZero (needle key) = true := by
  simp only [hasZero, decide_eq_true_eq]
  exact ⟨key, by simp [needle]⟩

/-- Every strategy that decides the keyed family evaluates all `2ⁿ` configurations on the flat
landscape. This holds for every batching, every parallel schedule and every finite-difference
stencil. -/
theorem needle_cost {n : ℕ} (S : Strat (Cfg n) ℕ) (h₀ : S.run (flat n) = hasZero (flat n))
    (hk : ∀ key, S.run (needle key) = hasZero (needle key)) : 2 ^ n ≤ S.cost (flat n) := by
  have h := card_le_cost (f₀ := flat n) (f := needle)
    (fun k x hx => by simp [needle, flat, hx]) (P := hasZero)
    (fun k => by rw [hasZero_needle, hasZero_flat]; decide) S h₀ hk
  simpa using h

/-- The exhaustive strategy: one round evaluating everything. -/
def exhaustive (n : ℕ) : Strat (Cfg n) ℕ :=
  .probe univ fun v => .done (decide (∃ x : Cfg n, v ⟨x, mem_univ x⟩ = 0))

theorem exhaustive_correct (n : ℕ) (f : Cfg n → ℕ) :
    (exhaustive n).run f = hasZero f ∧ (exhaustive n).cost f = 2 ^ n := by
  simp [exhaustive, Strat.run, Strat.cost, hasZero]

theorem exhaustive_ok (n : ℕ) (𝓕 : Set (Cfg n → ℕ)) :
    ∀ f ∈ 𝓕, (exhaustive n).run f = hasZero f ∧ (exhaustive n).cost f ≤ 2 ^ n := fun f _ =>
  ⟨(exhaustive_correct n f).1, (exhaustive_correct n f).2.le⟩

theorem lqc_needles (n : ℕ) : lqc (needles n) hasZero = 2 ^ n := by
  apply le_antisymm
  · exact lqc_le (exhaustive n) _ (exhaustive_ok n _)
  · obtain ⟨S, hS⟩ : ∃ S : Strat (Cfg n) ℕ, ∀ f ∈ needles n,
        S.run f = hasZero f ∧ S.cost f ≤ lqc (needles n) hasZero :=
      Nat.sInf_mem (s := {c | ∃ S : Strat (Cfg n) ℕ, ∀ f ∈ needles n,
        S.run f = hasZero f ∧ S.cost f ≤ c}) ⟨2 ^ n, exhaustive n, exhaustive_ok n _⟩
    have h0 := hS (flat n) (Set.mem_insert _ _)
    exact (needle_cost S h0.1 fun key =>
      (hS (needle key) (Set.mem_insert_of_mem _ ⟨key, rfl⟩)).1).trans h0.2

/-- **The keyed landscapes have effective interaction dimension exactly `n`.** -/
theorem effDim_needle (n : ℕ) : effDim (needles n) hasZero = n := by
  rw [effDim, lqc_needles, Nat.log_pow (by norm_num)]

/-- **Dimensional lock for the keyed family.** In a medium evaluating at most `c (r+1)^d`
configurations in round `r`, deciding the keyed family takes `R` rounds with `2ⁿ ≤ c R^(d+1)`. -/
theorem needle_dimensional_lock {n c d R : ℕ} (S : Strat (Cfg n) ℕ)
    (hS : ∀ f ∈ needles n, S.run f = hasZero f) (hcap : S.Capped fun r => c * (r + 1) ^ d)
    (hR : ∀ f ∈ needles n, S.rounds f ≤ R) : 2 ^ n ≤ c * R ^ (d + 1) := by
  have h := dimensional_lock S hS hcap hR (by rw [lqc_needles]; positivity)
  rwa [effDim_needle] at h

/-- **Verification takes one evaluation**: checking a proposed configuration `w`. -/
def verify {n : ℕ} (w : Cfg n) : Strat (Cfg n) ℕ :=
  .probe {w} fun v => .done (decide (v ⟨w, mem_singleton_self w⟩ = 0))

theorem verify_correct {n : ℕ} (w : Cfg n) (f : Cfg n → ℕ) :
    (verify w).run f = decide (f w = 0) ∧ (verify w).cost f = 1 := by
  simp [verify, Strat.run, Strat.cost]

/-! ## 5. Energy landscapes of CNF formulas -/

open PVNP.PartI

/-- A configuration extended to all variables (variables `≥ n` read `false`). -/
def ext {n : ℕ} (σ : Cfg n) : ℕ → Bool := fun i => if h : i < n then σ ⟨i, h⟩ else false

theorem ext_val {n : ℕ} (σ : Cfg n) (j : Fin n) : ext σ j = σ j := by simp [ext, j.2]

/-- Indicator of a violated clause. -/
def viol {n : ℕ} (c : Clause) (σ : Cfg n) : ℕ := if clauseViolation (ext σ) c = true then 1 else 0

/-- **Energy landscape** of a formula: the number of clauses the configuration violates. -/
def energy {n : ℕ} (F : Formula) (σ : Cfg n) : ℕ := (F.map fun c => viol c σ).sum

theorem energy_cons {n : ℕ} (c : Clause) (F : Formula) (σ : Cfg n) :
    energy (c :: F) σ = viol c σ + energy F σ := by simp [energy]

theorem energy_append {n : ℕ} (F G : Formula) (σ : Cfg n) :
    energy (F ++ G) σ = energy F σ + energy G σ := by simp [energy]

theorem clauseViolation_eq_true_iff (a : ℕ → Bool) (c : Clause) :
    clauseViolation a c = true ↔ ∀ l ∈ c, evalLiteral a l = false := by
  induction c with
  | nil => simp [clauseViolation]
  | cons l c ih => simp [clauseViolation, ih]

theorem clauseViolation_congr {a b : ℕ → Bool} {c : Clause} (h : ∀ l ∈ c, a l.1 = b l.1) :
    clauseViolation a c = clauseViolation b c := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    simp only [clauseViolation, evalLiteral]
    rw [h l (by simp), ih fun l' hl' => h l' (by simp [hl'])]

theorem evalClause_congr {a b : ℕ → Bool} {c : Clause} (h : ∀ l ∈ c, a l.1 = b l.1) :
    evalClause a c = evalClause b c := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    simp only [evalClause, evalLiteral]
    rw [h l (by simp), ih fun l' hl' => h l' (by simp [hl'])]

theorem evalFormula_eq_true_iff (a : ℕ → Bool) (F : Formula) :
    evalFormula a F = true ↔ ∀ c ∈ F, evalClause a c = true := by
  induction F with
  | nil => simp [evalFormula]
  | cons c F ih => simp [evalFormula, ih]

theorem viol_eq_zero_iff {n : ℕ} (c : Clause) (σ : Cfg n) :
    viol c σ = 0 ↔ evalClause (ext σ) c = true := by
  simp [viol, violation_iff_not_clause]

theorem energy_eq_zero_iff {n : ℕ} (F : Formula) (σ : Cfg n) :
    energy F σ = 0 ↔ evalFormula (ext σ) F = true := by
  rw [evalFormula_eq_true_iff]
  induction F with
  | nil => simp [energy]
  | cons c F ih => rw [energy_cons, Nat.add_eq_zero_iff, viol_eq_zero_iff, ih]; simp

/-- For formulas over the variables `< n`, satisfiability is the existence of a zero of the
energy landscape. -/
theorem sat_iff_exists_zero {n : ℕ} {F : Formula} (hF : ∀ c ∈ F, ∀ l ∈ c, l.1 < n) :
    satisfiable F ↔ ∃ σ : Cfg n, energy F σ = 0 := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun i => a i, ?_⟩
    rw [energy_eq_zero_iff, evalFormula_eq_true_iff]
    rw [evalFormula_eq_true_iff] at ha
    intro c hc
    rw [evalClause_congr (b := a) fun l hl => by simp [ext, hF c hc l hl]]
    exact ha c hc
  · rintro ⟨σ, hσ⟩
    exact ⟨ext σ, (energy_eq_zero_iff F σ).1 hσ⟩

open Classical in
theorem hasZero_energy {n : ℕ} {F : Formula} (hF : ∀ c ∈ F, ∀ l ∈ c, l.1 < n) :
    hasZero (energy (n := n) F) = decide (satisfiable F) := by
  rw [hasZero, decide_eq_decide]
  exact (sat_iff_exists_zero hF).symm

/-! ## 6. Local determination of bounded-width energy landscapes -/

/-- Flip the coordinates in `U`. -/
def flip {n : ℕ} (a : Cfg n) (U : Finset (Fin n)) : Cfg n := fun i => if i ∈ U then !a i else a i

/-- Mixed finite difference of `g` over the coordinates `T`, based at `a`. -/
def mdiff {n : ℕ} (T : Finset (Fin n)) (a : Cfg n) (g : Cfg n → ℤ) : ℤ :=
  ∑ U ∈ T.powerset, (-1) ^ (T.card - U.card) * g (flip a U)

theorem mdiff_add {n : ℕ} (T : Finset (Fin n)) (a : Cfg n) (g h : Cfg n → ℤ) :
    mdiff T a (fun σ => g σ + h σ) = mdiff T a g + mdiff T a h := by
  simp only [mdiff, mul_add, sum_add_distrib]

theorem mdiff_sub {n : ℕ} (T : Finset (Fin n)) (a : Cfg n) (g h : Cfg n → ℤ) :
    mdiff T a (fun σ => g σ - h σ) = mdiff T a g - mdiff T a h := by
  simp only [mdiff, mul_sub, sum_sub_distrib]

/-- A mixed difference over `T` annihilates every function that ignores some coordinate of `T`. -/
theorem mdiff_eq_zero_of_indep {n : ℕ} {T : Finset (Fin n)} {t : Fin n} (ht : t ∈ T)
    (a : Cfg n) {g : Cfg n → ℤ} (hg : ∀ σ τ : Cfg n, (∀ i, i ≠ t → σ i = τ i) → g σ = g τ) :
    mdiff T a g = 0 := by
  obtain ⟨T', htT', rfl⟩ : ∃ T', t ∉ T' ∧ T = insert t T' :=
    ⟨T.erase t, notMem_erase t T, (insert_erase ht).symm⟩
  unfold mdiff
  rw [sum_powerset_insert htT', ← sum_add_distrib]
  apply sum_eq_zero
  intro U hU
  have hUs : U ⊆ T' := mem_powerset.1 hU
  have htU : t ∉ U := fun h => htT' (hUs h)
  have hle : U.card ≤ T'.card := card_le_card hUs
  have hflip : g (flip a (insert t U)) = g (flip a U) :=
    hg _ _ fun i hi => by simp [flip, mem_insert, hi]
  rw [card_insert_of_notMem htT', card_insert_of_notMem htU, hflip,
    show T'.card + 1 - U.card = (T'.card + 1 - (U.card + 1)) + 1 by omega, pow_succ]
  ring

/-- If `g` vanishes at every proper flip, the mixed difference over `T` is the top value. -/
theorem mdiff_eq_top {n : ℕ} (T : Finset (Fin n)) (a : Cfg n) {g : Cfg n → ℤ}
    (h : ∀ U ∈ T.powerset, U ≠ T → g (flip a U) = 0) : mdiff T a g = g (flip a T) := by
  unfold mdiff
  rw [sum_eq_single T (fun U hU hne => by rw [h U hU hne, mul_zero])
    (fun hT => absurd (mem_powerset_self T) hT)]
  simp

/-- A mixed difference depends only on the values at the flips inside `T`. -/
theorem mdiff_congr {n : ℕ} (T : Finset (Fin n)) (a : Cfg n) {g h : Cfg n → ℤ}
    (hgh : ∀ U ⊆ T, g (flip a U) = h (flip a U)) : mdiff T a g = mdiff T a h :=
  sum_congr rfl fun U hU => by rw [hgh U (mem_powerset.1 hU)]

theorem flip_eq_self_iff {n : ℕ} (a : Cfg n) (U : Finset (Fin n)) : flip a U = a ↔ U = ∅ := by
  constructor
  · intro h
    apply eq_empty_of_forall_notMem
    intro i hi
    have := congrFun h i
    simp [flip, hi] at this
  · rintro rfl
    funext i
    simp [flip]

/-- **Keyed curvature, away from the key.** A mixed difference of the needle landscape vanishes
whenever its stencil does not contain the key. -/
theorem mdiff_needle_far {n : ℕ} (key a : Cfg n) {T : Finset (Fin n)} (hT : T.Nonempty)
    (hfar : ∀ U ⊆ T, flip a U ≠ key) : mdiff T a (fun σ => (needle key σ : ℤ)) = 0 := by
  obtain ⟨t, ht⟩ := hT
  rw [mdiff_congr T a (h := fun _ => 1) fun U hU => by simp [needle, hfar U hU]]
  exact mdiff_eq_zero_of_indep ht a fun _ _ _ => rfl

/-- **Keyed curvature, at the key.** The needle landscape's mixed difference of full order `n`,
based at the key, is `-(-1)ⁿ ≠ 0`: the keyed structure is an interaction of order `n`. -/
theorem mdiff_needle_top {n : ℕ} (key : Cfg n) (hn : 1 ≤ n) :
    mdiff univ key (fun σ => (needle key σ : ℤ)) = -(-1) ^ n := by
  have hsplit : (fun σ => (needle key σ : ℤ)) =
      fun σ => (fun _ => (1 : ℤ)) σ - (fun σ => if σ = key then (1 : ℤ) else 0) σ := by
    funext σ
    by_cases h : σ = key <;> simp [needle, h]
  rw [hsplit, mdiff_sub]
  have h1 : mdiff univ key (fun _ => (1 : ℤ)) = 0 :=
    mdiff_eq_zero_of_indep (t := ⟨0, hn⟩) (mem_univ _) key fun _ _ _ => rfl
  have h2 : mdiff univ key (fun σ => if σ = key then (1 : ℤ) else 0) = (-1) ^ n := by
    unfold mdiff
    rw [sum_eq_single ∅ (fun U _ hU => by simp [(flip_eq_self_iff key U).not.2 hU])
      (fun h => absurd (empty_mem_powerset _) h)]
    simp [flip_eq_self_iff]
  rw [h1, h2, zero_sub]

/-- The coordinates a clause reads. -/
def varsOf (n : ℕ) (c : Clause) : Finset (Fin n) := univ.filter fun i => (i : ℕ) ∈ c.map Prod.fst

theorem card_varsOf_le (n : ℕ) (c : Clause) : (varsOf n c).card ≤ c.length := by
  calc (varsOf n c).card ≤ (c.map Prod.fst).toFinset.card := by
        apply card_le_card_of_injOn (fun i : Fin n => (i : ℕ))
        · intro i hi
          simp only [varsOf, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hi
          simpa using hi
        · intro i _ j _ hij
          exact Fin.ext hij
    _ ≤ (c.map Prod.fst).length := List.toFinset_card_le _
    _ = c.length := List.length_map _

theorem viol_congr {n : ℕ} (c : Clause) {σ τ : Cfg n} (h : ∀ i ∈ varsOf n c, σ i = τ i) :
    viol c σ = viol c τ := by
  unfold viol
  rw [clauseViolation_congr (b := ext τ)]
  intro l hl
  by_cases hn : l.1 < n
  · have hm : (⟨l.1, hn⟩ : Fin n) ∈ varsOf n c := by
      simp only [varsOf, mem_filter, mem_univ, true_and]
      exact List.mem_map.2 ⟨l, hl, rfl⟩
    simp [ext, hn, h _ hm]
  · simp [ext, hn]

/-- **Mixed differences of order above the width vanish.** If every clause has at most `w`
literals, the mixed difference of the energy over any `T` with more than `w` coordinates is `0`. -/
theorem mdiff_energy {n w : ℕ} {F : Formula} (hF : ∀ c ∈ F, c.length ≤ w) {T : Finset (Fin n)}
    (hT : w < T.card) (a : Cfg n) : mdiff T a (fun σ => (energy F σ : ℤ)) = 0 := by
  induction F with
  | nil => simp [mdiff, energy]
  | cons c F ih =>
    have hc : c.length ≤ w := hF c (by simp)
    obtain ⟨t, htT, htc⟩ := exists_mem_notMem_of_card_lt_card
      (lt_of_le_of_lt ((card_varsOf_le n c).trans hc) hT)
    have h1 : mdiff T a (fun σ => (viol c σ : ℤ)) = 0 :=
      mdiff_eq_zero_of_indep htT a fun σ τ hστ => by
        show (viol c σ : ℤ) = viol c τ
        rw [viol_congr c fun i hi => hστ i fun hit => htc (hit ▸ hi)]
    have h2 := ih fun c' hc' => hF c' (by simp [hc'])
    simp only [energy_cons, Nat.cast_add]
    rw [mdiff_add, h1, h2, add_zero]

/-- **Local determination.** If two formulas have clauses of at most `w` literals and their
energies agree on the Hamming ball of radius `w` around `a`, their energies agree everywhere. -/
theorem energy_local {n w : ℕ} {F G : Formula} (hF : ∀ c ∈ F, c.length ≤ w)
    (hG : ∀ c ∈ G, c.length ≤ w) (a : Cfg n)
    (hball : ∀ U : Finset (Fin n), U.card ≤ w → energy F (flip a U) = energy G (flip a U))
    (σ : Cfg n) : energy F σ = energy G σ := by
  set g : Cfg n → ℤ := fun σ => (energy F σ : ℤ) - energy G σ with hg
  have key : ∀ m, ∀ U : Finset (Fin n), U.card ≤ m → g (flip a U) = 0 := by
    intro m
    induction m with
    | zero => intro U hU; simp [hg, hball U (by omega)]
    | succ m ih =>
      intro U hU
      by_cases hw : U.card ≤ w
      · simp [hg, hball U hw]
      · have hsub : mdiff U a g = 0 := by
          rw [hg, mdiff_sub, mdiff_energy hF (by omega) a, mdiff_energy hG (by omega) a, sub_zero]
        rw [mdiff_eq_top U a fun V hV hne => ih V (by
          have := card_lt_card (ssubset_of_subset_of_ne (mem_powerset.1 hV) hne)
          omega)] at hsub
        exact hsub
  have hσ : flip a (univ.filter fun i => σ i ≠ a i) = σ := by
    funext i
    simp only [flip, mem_filter, mem_univ, true_and]
    split_ifs with h
    · cases hs : σ i <;> cases ha : a i <;> simp_all
    · exact (not_not.1 h).symm
  have h := key _ (univ.filter fun i => σ i ≠ a i) le_rfl
  rw [hσ] at h
  simp only [hg, sub_eq_zero] at h
  exact_mod_cast h

/-- The Hamming ball of radius `w` around `a`. -/
def ball {n : ℕ} (a : Cfg n) (w : ℕ) : Finset (Cfg n) :=
  (univ.filter fun U : Finset (Fin n) => U.card ≤ w).image (flip a)

theorem flip_mem_ball {n w : ℕ} (a : Cfg n) {U : Finset (Fin n)} (hU : U.card ≤ w) :
    flip a U ∈ ball a w :=
  mem_image.2 ⟨U, by simp [hU], rfl⟩

theorem sum_pow_le (n w : ℕ) : ∑ i ∈ range (w + 1), n ^ i ≤ (n + 1) ^ w := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [sum_range_succ, pow_succ (n + 1)]
    have h1 : n ^ (w + 1) ≤ (n + 1) ^ w * n := by
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    calc ∑ i ∈ range (w + 1), n ^ i + n ^ (w + 1) ≤ (n + 1) ^ w + (n + 1) ^ w * n :=
          Nat.add_le_add ih h1
      _ = (n + 1) ^ w * (n + 1) := by ring

theorem card_ball_le {n : ℕ} (a : Cfg n) (w : ℕ) : (ball a w).card ≤ (n + 1) ^ w := by
  calc (ball a w).card ≤ (univ.filter fun U : Finset (Fin n) => U.card ≤ w).card := card_image_le
    _ ≤ ((range (w + 1)).biUnion fun i => powersetCard i (univ : Finset (Fin n))).card := by
        apply card_le_card
        intro U hU
        simp only [mem_filter, mem_univ, true_and] at hU
        simp only [mem_biUnion, mem_range, mem_powersetCard]
        exact ⟨U.card, by omega, subset_univ U, rfl⟩
    _ ≤ ∑ i ∈ range (w + 1), (powersetCard i (univ : Finset (Fin n))).card := card_biUnion_le
    _ = ∑ i ∈ range (w + 1), n.choose i := by simp [card_powersetCard]
    _ ≤ ∑ i ∈ range (w + 1), n ^ i := sum_le_sum fun i _ => Nat.choose_le_pow n i
    _ ≤ (n + 1) ^ w := sum_pow_le n w

/-- Formulas over the variables `< n` whose clauses have at most `w` literals. -/
def WForm (n w : ℕ) : Set Formula := {F | ∀ c ∈ F, c.length ≤ w ∧ ∀ l ∈ c, l.1 < n}

/-- The energy landscapes of `WForm n w`. -/
def wLand (n w : ℕ) : Set (Cfg n → ℕ) := {f | ∃ F ∈ WForm n w, f = energy F}

open Classical in
/-- One round: evaluate the Hamming ball of radius `w` around `a`, then answer. -/
noncomputable def ballStrat {n : ℕ} (a : Cfg n) (w : ℕ) : Strat (Cfg n) ℕ :=
  .probe (ball a w) fun v => .done (decide (∃ F ∈ WForm n w,
    (∀ y : ball a w, energy F (y : Cfg n) = v y) ∧ ∃ σ : Cfg n, energy F σ = 0))

theorem ballStrat_correct {n w : ℕ} (a : Cfg n) {F : Formula} (hF : F ∈ WForm n w) :
    (ballStrat a w).run (energy F) = hasZero (energy (n := n) F) ∧
      (ballStrat a w).cost (energy F) ≤ (n + 1) ^ w := by
  refine ⟨?_, by simpa [ballStrat, Strat.cost] using card_ball_le a w⟩
  simp only [ballStrat, Strat.run, hasZero]
  rw [decide_eq_decide]
  constructor
  · rintro ⟨G, hG, hag, σ, hσ⟩
    have hall := energy_local (fun c hc => (hG c hc).1) (fun c hc => (hF c hc).1) a
      (fun U hU => hag ⟨flip a U, flip_mem_ball a hU⟩)
    exact ⟨σ, by rw [← hall σ]; exact hσ⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨F, hF, fun _ => rfl, σ, hσ⟩

/-- **Width bound on the effective dimension.** Satisfiability of width-`w` formulas over `n`
variables is decided through the landscape by one round of at most `(n+1)^w` evaluations. -/
theorem lqc_width_le (n w : ℕ) : lqc (wLand n w) hasZero ≤ (n + 1) ^ w := by
  apply lqc_le (ballStrat (fun _ => false) w)
  rintro f ⟨F, hF, rfl⟩
  exact ballStrat_correct _ hF

theorem effDim_width_le (n w : ℕ) : effDim (wLand n w) hasZero ≤ Nat.log 2 ((n + 1) ^ w) :=
  Nat.log_mono_right (lqc_width_le n w)

/-! ## 7. The keyed formulas -/

/-- Clause `i` of the keyed formula: violated exactly when the configuration agrees with `key`
below `i` and differs from it at `i`. -/
def keyClause {n : ℕ} (key : Cfg n) (i : Fin n) : Clause :=
  List.ofFn (fun j : Fin i => ((j : ℕ), !key ⟨j, j.2.trans i.2⟩)) ++ [((i : ℕ), key i)]

/-- The keyed formula. -/
def keyF {n : ℕ} (key : Cfg n) : Formula := List.ofFn (keyClause key)

/-- The clause that blocks the key. -/
def blockClause {n : ℕ} (key : Cfg n) : Clause := List.ofFn fun j : Fin n => ((j : ℕ), !key j)

/-- The blocked keyed formula. -/
def keyG {n : ℕ} (key : Cfg n) : Formula := keyF key ++ [blockClause key]

theorem evalLiteral_ext {n : ℕ} (σ : Cfg n) (j : Fin n) (p : Bool) :
    evalLiteral (ext σ) ((j : ℕ), p) = (σ j == p) := by
  simp [evalLiteral, literalTrue, ext_val]

theorem viol_keyClause {n : ℕ} (key σ : Cfg n) (i : Fin n) :
    clauseViolation (ext σ) (keyClause key i) = true ↔
      (∀ j : Fin n, j < i → σ j = key j) ∧ σ i ≠ key i := by
  rw [clauseViolation_eq_true_iff]
  simp only [keyClause, List.mem_append, List.mem_ofFn, List.mem_singleton]
  constructor
  · intro h
    refine ⟨fun j hj => ?_, ?_⟩
    · have := h ((j : ℕ), !key j) (Or.inl ⟨⟨j, hj⟩, rfl⟩)
      rw [evalLiteral_ext] at this
      cases hs : σ j <;> cases hk : key j <;> simp_all
    · have := h ((i : ℕ), key i) (Or.inr rfl)
      rw [evalLiteral_ext] at this
      simpa using this
  · rintro ⟨hlt, hi⟩ l hl
    rcases hl with ⟨j, rfl⟩ | rfl
    · rw [show ((j : ℕ), !key ⟨j, j.2.trans i.2⟩) = (((⟨j, j.2.trans i.2⟩ : Fin n) : ℕ),
          !key ⟨j, j.2.trans i.2⟩) from rfl, evalLiteral_ext,
        hlt ⟨j, j.2.trans i.2⟩ (Fin.mk_lt_mk.2 j.2)]
      cases key ⟨j, j.2.trans i.2⟩ <;> rfl
    · rw [evalLiteral_ext]
      simpa using hi

theorem viol_blockClause {n : ℕ} (key σ : Cfg n) :
    clauseViolation (ext σ) (blockClause key) = true ↔ σ = key := by
  rw [clauseViolation_eq_true_iff]
  simp only [blockClause, List.mem_ofFn]
  constructor
  · intro h
    funext j
    have := h ((j : ℕ), !key j) ⟨j, rfl⟩
    rw [evalLiteral_ext] at this
    cases hs : σ j <;> cases hk : key j <;> simp_all
  · rintro rfl l ⟨j, rfl⟩
    rw [evalLiteral_ext]
    cases σ j <;> rfl

/-- The keyed formula realizes the needle landscape. -/
theorem energy_keyF {n : ℕ} (key : Cfg n) : energy (keyF key) = needle key := by
  funext σ
  simp only [energy, keyF, List.map_ofFn, List.sum_ofFn, Function.comp_def, viol]
  by_cases hσ : σ = key
  · subst hσ
    simp [needle, viol_keyClause]
  · have hD : (univ.filter fun i => σ i ≠ key i).Nonempty := by
      by_contra hD
      apply hσ
      funext i
      by_contra hi
      exact hD ⟨i, by simp [hi]⟩
    set i₀ := (univ.filter fun i => σ i ≠ key i).min' hD with hi₀
    have hm : σ i₀ ≠ key i₀ := by
      have := min'_mem _ hD
      simp only [mem_filter, mem_univ, true_and] at this
      rw [← hi₀] at this
      exact this
    have hP : ∀ i, ((∀ j : Fin n, j < i → σ j = key j) ∧ σ i ≠ key i) ↔ i = i₀ := by
      intro i
      constructor
      · rintro ⟨hlt, hi⟩
        have hle : i₀ ≤ i := min'_le _ _ (by simp [hi])
        rcases lt_or_eq_of_le hle with h | h
        · exact absurd (hlt i₀ h) hm
        · exact h.symm
      · rintro rfl
        refine ⟨fun j hj => ?_, hm⟩
        by_contra hne
        have h' : i₀ ≤ j := min'_le _ j (by simp [hne])
        exact absurd hj (not_lt.2 h')
    simp only [viol_keyClause, hP, needle, hσ]
    simp

/-- The blocked keyed formula realizes the flat landscape. -/
theorem energy_keyG {n : ℕ} (key : Cfg n) : energy (keyG key) = flat n := by
  funext σ
  rw [keyG, energy_append, energy_keyF]
  simp only [energy, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, viol,
    viol_blockClause, needle, flat]
  split_ifs <;> rfl

theorem keyF_mem {n : ℕ} (key : Cfg n) : keyF key ∈ WForm n n := by
  intro c hc
  simp only [keyF, List.mem_ofFn] at hc
  obtain ⟨i, rfl⟩ := hc
  refine ⟨by simp [keyClause]; omega, fun l hl => ?_⟩
  simp only [keyClause, List.mem_append, List.mem_ofFn, List.mem_singleton] at hl
  rcases hl with ⟨j, rfl⟩ | rfl
  · exact j.2.trans i.2
  · exact i.2

theorem keyG_mem {n : ℕ} (key : Cfg n) : keyG key ∈ WForm n n := by
  intro c hc
  simp only [keyG, List.mem_append, List.mem_singleton] at hc
  rcases hc with hc | rfl
  · exact keyF_mem key c hc
  · refine ⟨by simp [blockClause], fun l hl => ?_⟩
    simp only [blockClause, List.mem_ofFn] at hl
    obtain ⟨j, rfl⟩ := hl
    exact j.2

theorem keyF_sat {n : ℕ} (key : Cfg n) : satisfiable (keyF key) :=
  (sat_iff_exists_zero fun c hc => (keyF_mem key c hc).2).2 ⟨key, by simp [energy_keyF, needle]⟩

theorem keyG_unsat {n : ℕ} (key : Cfg n) : ¬ satisfiable (keyG key) := by
  rw [sat_iff_exists_zero fun c hc => (keyG_mem key c hc).2]
  rintro ⟨σ, hσ⟩
  simp [energy_keyG, flat] at hσ

/-- The keyed formulas are genuine dense-CNF instances, on both sides of `SAT_dense`. -/
theorem keyed_SAT_dense {n : ℕ} (hn : 1 ≤ n) (key : Cfg n) :
    Discrete.SATV.encDense n (keyF key) ∈ Discrete.SATV.SAT_dense ∧
      Discrete.SATV.encDense n (keyG key) ∉ Discrete.SATV.SAT_dense := by
  rw [Discrete.SATV.encDense_mem_SAT_iff n hn _ fun c hc => (keyF_mem key c hc).2,
    Discrete.SATV.encDense_mem_SAT_iff n hn _ fun c hc => (keyG_mem key c hc).2]
  exact ⟨keyF_sat key, keyG_unsat key⟩

open Classical in
/-- **Concealment for the keyed formulas.** A strategy that sees only the energy landscape and
decides satisfiability of every keyed formula and of a blocked one evaluates all `2ⁿ`
configurations on the blocked formula. -/
theorem keyed_cost {n : ℕ} (S : Strat (Cfg n) ℕ) (k₀ : Cfg n)
    (hG : S.run (energy (keyG k₀)) = decide (satisfiable (keyG k₀)))
    (hF : ∀ key : Cfg n, S.run (energy (keyF key)) = decide (satisfiable (keyF key))) :
    2 ^ n ≤ S.cost (energy (keyG k₀)) := by
  rw [energy_keyG]
  apply needle_cost
  · rw [← energy_keyG k₀, hG, hasZero_energy fun c hc => (keyG_mem k₀ c hc).2]
  · intro key
    rw [← energy_keyF key, hF, hasZero_energy fun c hc => (keyF_mem key c hc).2]

/-- **Needles need full width.** A formula whose clauses have at most `w` literals and whose
energy is a needle landscape on `n` variables has `n ≤ w`. -/
theorem needle_requires_width {n w : ℕ} {F : Formula} (hF : ∀ c ∈ F, c.length ≤ w) (key : Cfg n)
    (hE : energy F = needle key) : n ≤ w := by
  by_contra hlt
  push_neg at hlt
  have hH : ∀ c ∈ ([[]] : Formula), c.length ≤ w := by simp
  have hHe : ∀ σ : Cfg n, energy ([[]] : Formula) σ = 1 := by
    intro σ
    simp [energy, viol, clauseViolation]
  let a : Cfg n := fun i => !key i
  have hball : ∀ U : Finset (Fin n), U.card ≤ w →
      energy F (flip a U) = energy ([[]] : Formula) (flip a U) := by
    intro U hU
    rw [hE, hHe]
    have hne : flip a U ≠ key := by
      intro heq
      have hU' : U = univ := by
        apply eq_univ_of_forall
        intro i
        by_contra hi
        have := congrFun heq i
        simp [flip, a, hi] at this
      rw [hU', card_univ, Fintype.card_fin] at hU
      omega
    simp [needle, hne]
  have h := energy_local hF hH a hball key
  rw [hE, hHe] at h
  simp [needle] at h

/-- **Landscape route frontier.** Through the energy landscape alone, satisfiability of width-`w`
formulas over `n` variables costs at most `(n+1)^w` evaluations, while the keyed landscapes, which
width-`n` formulas realize, cost exactly `2ⁿ`. -/
theorem landscape_frontier (n w : ℕ) :
    lqc (wLand n w) hasZero ≤ (n + 1) ^ w ∧ lqc (needles n) hasZero = 2 ^ n ∧
      needles n ⊆ wLand n n := by
  refine ⟨lqc_width_le n w, lqc_needles n, ?_⟩
  rintro f (rfl | ⟨key, rfl⟩)
  · exact ⟨keyG fun _ => false, keyG_mem _, (energy_keyG _).symm⟩
  · exact ⟨keyF key, keyF_mem key, (energy_keyF key).symm⟩

/-! ## 8. Description access -/

theorem keyF_length {n : ℕ} (key : Cfg n) : (keyF key).length = n := by simp [keyF]

theorem keyG_length {n : ℕ} (key : Cfg n) : (keyG key).length = n + 1 := by
  simp [keyG, keyF]

/-- On the keyed formulas, satisfiability is read off the clause count. -/
theorem keyed_sat_iff_length {n : ℕ} (key : Cfg n) :
    (satisfiable (keyF key) ↔ (keyF key).length = n) ∧
      (satisfiable (keyG key) ↔ (keyG key).length = n) := by
  rw [keyF_length, keyG_length]
  exact ⟨iff_of_true (keyF_sat key) rfl, iff_of_false (keyG_unsat key) (by omega)⟩

/-- The key is read off the description: the last literal of clause `i` carries `key i`. -/
theorem keyClause_getLast {n : ℕ} (key : Cfg n) (i : Fin n) :
    (keyClause key i).getLast? = some ((i : ℕ), key i) := by
  simp [keyClause]

/-! ## 9. Tseitin formulas -/

theorem length_of_mem_xorCNF :
    ∀ (I : List ℕ) (c : Bool), ∀ cl ∈ TseitinSAT.xorCNF I c, cl.length = I.length
  | [], c => by cases c <;> simp [TseitinSAT.xorCNF]
  | i :: I, c => by
    intro cl hcl
    simp only [TseitinSAT.xorCNF, List.mem_append, List.mem_map] at hcl
    rcases hcl with ⟨cl', hcl', rfl⟩ | ⟨cl', hcl', rfl⟩
    · simp [length_of_mem_xorCNF I c cl' hcl']
    · simp [length_of_mem_xorCNF I (!c) cl' hcl']

/-- A Tseitin formula on a graph whose listed vertices have at most `Δ` incident edges has clause
width at most `Δ`, over the `|E|` edge variables. -/
theorem tseitin_mem_WForm {V : Type*} [DecidableEq V] (E : List (V × V)) (χ : V → Bool)
    (vs : List V) {Δ : ℕ} (hΔ : ∀ v ∈ vs, (TseitinSAT.incIdx E v).length ≤ Δ) :
    TseitinSAT.tseitinCNF E χ vs ∈ WForm E.length Δ := by
  intro cl hcl
  simp only [TseitinSAT.tseitinCNF, List.mem_flatMap] at hcl
  obtain ⟨v, hv, hcl⟩ := hcl
  refine ⟨by rw [length_of_mem_xorCNF _ _ cl hcl]; exact hΔ v hv, fun l hl => ?_⟩
  exact TseitinSAT.lt_of_mem_incIdx E v _ (TseitinSAT.var_lt_of_mem_xorCNF _ _ cl hcl l hl)

/-- **Tseitin formulas are not concealed.** On bounded-degree graphs, one round of at most
`(|E|+1)^Δ` landscape evaluations decides satisfiability of every Tseitin formula, whatever the
charges. -/
theorem tseitin_landscape_cost {V : Type*} [DecidableEq V] (E : List (V × V)) (vs : List V)
    {Δ : ℕ} (hΔ : ∀ v ∈ vs, (TseitinSAT.incIdx E v).length ≤ Δ) :
    ∃ S : Strat (Cfg E.length) ℕ, ∀ χ : V → Bool,
      S.run (energy (TseitinSAT.tseitinCNF E χ vs)) =
          hasZero (energy (n := E.length) (TseitinSAT.tseitinCNF E χ vs)) ∧
        S.cost (energy (TseitinSAT.tseitinCNF E χ vs)) ≤ (E.length + 1) ^ Δ :=
  ⟨ballStrat (fun _ => false) Δ, fun χ => ballStrat_correct _ (tseitin_mem_WForm E χ vs hΔ)⟩

end PVNP.LandscapeAccess
