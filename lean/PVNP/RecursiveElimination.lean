import PVNP.LandscapeAccess
import PVNP.CircuitCookLevin

/-!
# Recursive interaction resolution: elimination, emergent interactions, and the circuit route

Resolving a constraint system recursively replaces its energy `E` by the effective energy
`E₁(x) = min_z E(x, z)`, one variable at a time. This module studies what the recursion generates
and how it relates to unrestricted SAT deciders.

* `elim`, `elimN`, `hasZero_elim`, `hasZero_elimN`: elimination, iterated elimination, and the fact
  that it never changes whether a zero exists.
* **Emergent interactions** (`starF`, `elim_energy_starF`, `effDim_star_le`, `effDim_elim_star`):
  an explicit family of formulas with at most two literals per clause whose single elimination step
  produces exactly the needle landscapes of `LandscapeAccess`. The effective interaction dimension
  jumps from at most `log₂ (k+2)²` to `k`, mixed differences jump from order `2` to order `k`
  (`mdiff_starF_vanish`, `mdiff_elim_starF`), and every CNF realizing the new energy needs width
  `k` (`emergent_width`). The family itself is trivial to decide (`starF_sat`, `starH_unsat`).
* **Parity merging** (`elim_parity_merge`): eliminating a variable shared by two parity
  constraints replaces them by one parity constraint on the union of their other variables.
* `elimination_dimensional_lock`: a device that resolves the star family by probing its effective
  energy, at most `c (r+1)^d` evaluations in round `r`, needs `R` rounds with `2^k ≤ c R^(d+1)`.
* **Representation growth** (`parity_cnf_length`, `parity_clause_reads_all`): any CNF whose energy
  is the parity landscape on `m` variables has at least `2^(m-1)` clauses, each reading all `m`
  variables. `energy_xorCNF` identifies the energies of the repository's XOR/Tseitin clauses.
* **An explicit cubic family** (`chainF`, `chainF_size`, `elim_chainL`, `chain_effective`,
  `chain_representation_growth`): a formula with at most `8m` clauses of at most three literals.
  Eliminating its `m - 1` interface variables one at a time merges its parity constraints into the
  parity landscape on its `m` free variables, which no CNF with fewer than `2^(m-1)` clauses has.
* **Unrestricted deciders** (`effZero`, `mem_effZero_iff`, `mem_effZero_iff_energy`,
  `effZero_mem_Ppoly`, `satLowerBound_of_effZero_not_Ppoly`): for any polynomial-size formula
  family, even a nonuniform one, the zero set of its effective energy is a projection of
  `SAT_dense`. So a superpolynomial circuit lower bound for such a zero set implies
  `SATLowerBound`, and through the established class equalities `P_WCC ≠ NP_WCC`
  (`wcc_separation_of_effZero_not_Ppoly`).

Growth in interaction order, in CNF size and in landscape concealment does not imply growth in
computational cost. The star's effective zero set is the all-ones test (`mem_effZero_star`), and the
chain's effective energy is a running XOR. None of the results here proves `SATLowerBound`.
-/

namespace PVNP.RecursiveElimination

open Finset PVNP.PartI PVNP.LandscapeAccess

/-! ## 1. Min-elimination -/

/-- **One elimination step**: `E₁(x) = min_z E(x, z)` over the last variable. -/
def elim {n : ℕ} (E : Cfg (n + 1) → ℕ) : Cfg n → ℕ :=
  fun x => min (E (Fin.snoc x false)) (E (Fin.snoc x true))

theorem elim_le {n : ℕ} (E : Cfg (n + 1) → ℕ) (x : Cfg n) (b : Bool) :
    elim E x ≤ E (Fin.snoc x b) := by
  cases b
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem exists_elim_eq {n : ℕ} (E : Cfg (n + 1) → ℕ) (x : Cfg n) :
    ∃ b, elim E x = E (Fin.snoc x b) := by
  rcases min_choice (E (Fin.snoc x false)) (E (Fin.snoc x true)) with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

/-- Elimination never changes whether the energy vanishes somewhere. -/
theorem hasZero_elim {n : ℕ} (E : Cfg (n + 1) → ℕ) : hasZero (elim E) = hasZero E := by
  simp only [hasZero, decide_eq_decide]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨b, hb⟩ := exists_elim_eq E x
    exact ⟨_, hb ▸ hx⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨Fin.init σ, ?_⟩
    have h := elim_le E (Fin.init σ) (σ (Fin.last n))
    rw [Fin.snoc_init_self, hσ] at h
    omega

/-- **Recursive elimination** of the last `k` variables. -/
def elimN {n : ℕ} : (k : ℕ) → (Cfg (n + k) → ℕ) → Cfg n → ℕ
  | 0, E => E
  | k + 1, E => elimN k (elim (n := n + k) E)

theorem hasZero_elimN {n : ℕ} :
    ∀ (k : ℕ) (E : Cfg (n + k) → ℕ), hasZero (elimN k E) = hasZero E
  | 0, _ => rfl
  | k + 1, E => by rw [elimN, hasZero_elimN k, hasZero_elim]

/-! ## 2. Emergent high-order interactions: the star -/

/-- The **star formula** on leaves `a₀, …, a_{k-1}` (variables `0, …, k-1`) and a hub `z`
(variable `k`): the clauses `z ∨ (aᵢ = keyᵢ)` and `¬z`. Every clause has at most two literals. -/
def starF {k : ℕ} (key : Cfg k) : Formula :=
  List.ofFn (fun i : Fin k => [((k : ℕ), true), ((i : ℕ), key i)]) ++ [[((k : ℕ), false)]]

/-- Two opposite unit clauses on the hub. -/
def starH (k : ℕ) : Formula := [[((k : ℕ), true)], [((k : ℕ), false)]]

theorem ext_snoc_last {k : ℕ} (a : Cfg k) (b : Bool) : ext (Fin.snoc a b : Cfg (k + 1)) k = b := by
  have h := ext_val (Fin.snoc a b : Cfg (k + 1)) (Fin.last k)
  rw [Fin.snoc_last, Fin.val_last] at h
  exact h

theorem ext_snoc_castSucc {k : ℕ} (a : Cfg k) (b : Bool) (i : Fin k) :
    ext (Fin.snoc a b : Cfg (k + 1)) i = a i := by
  have h := ext_val (Fin.snoc a b : Cfg (k + 1)) (Fin.castSucc i)
  rw [Fin.snoc_castSucc, Fin.coe_castSucc] at h
  exact h

theorem viol_two {n : ℕ} (σ : Cfg n) (l₁ l₂ : Literal) :
    viol [l₁, l₂] σ = if evalLiteral (ext σ) l₁ = false ∧ evalLiteral (ext σ) l₂ = false then 1
      else 0 := by
  simp only [viol, clauseViolation]
  rcases Bool.eq_false_or_eq_true (evalLiteral (ext σ) l₁) with h₁ | h₁ <;>
    rcases Bool.eq_false_or_eq_true (evalLiteral (ext σ) l₂) with h₂ | h₂ <;> simp [h₁, h₂]

theorem viol_one {n : ℕ} (σ : Cfg n) (l : Literal) :
    viol [l] σ = if evalLiteral (ext σ) l = false then 1 else 0 := by
  simp only [viol, clauseViolation]
  rcases Bool.eq_false_or_eq_true (evalLiteral (ext σ) l) with h | h <;> simp [h]

theorem energy_single {n : ℕ} (c : Clause) (σ : Cfg n) : energy [c] σ = viol c σ := by
  simp [energy]

theorem viol_star_clause {k : ℕ} (key a : Cfg k) (b : Bool) (i : Fin k) :
    viol [((k : ℕ), true), ((i : ℕ), key i)] (Fin.snoc a b : Cfg (k + 1)) =
      if b = false ∧ a i ≠ key i then 1 else 0 := by
  rw [viol_two]
  simp only [evalLiteral, literalTrue, ext_snoc_last, ext_snoc_castSucc]
  cases b <;> cases a i <;> cases key i <;> rfl

theorem viol_hub_neg {k : ℕ} (a : Cfg k) (b : Bool) :
    viol [((k : ℕ), false)] (Fin.snoc a b : Cfg (k + 1)) = if b then 1 else 0 := by
  rw [viol_one]
  simp only [evalLiteral, literalTrue, ext_snoc_last]
  cases b <;> rfl

theorem viol_hub_pos {k : ℕ} (a : Cfg k) (b : Bool) :
    viol [((k : ℕ), true)] (Fin.snoc a b : Cfg (k + 1)) = if b then 0 else 1 := by
  rw [viol_one]
  simp only [evalLiteral, literalTrue, ext_snoc_last]
  cases b <;> rfl

theorem energy_starF_snoc {k : ℕ} (key a : Cfg k) (b : Bool) :
    energy (starF key) (Fin.snoc a b : Cfg (k + 1)) =
      (if b then 0 else (univ.filter fun i => a i ≠ key i).card) + (if b then 1 else 0) := by
  rw [starF, energy_append, energy_single, viol_hub_neg]
  congr 1
  simp only [energy, List.map_ofFn, List.sum_ofFn, Function.comp_def, viol_star_clause]
  cases b
  · simp [Finset.card_filter]
  · simp

/-- **One elimination step turns the star into the needle.** -/
theorem elim_energy_starF {k : ℕ} (key : Cfg k) : elim (energy (starF key)) = needle key := by
  funext a
  simp only [elim, energy_starF_snoc, if_false, if_true, add_zero, zero_add, Bool.false_eq_true]
  by_cases h : a = key
  · subst h
    simp [needle]
  · have hne : (univ.filter fun i => a i ≠ key i).Nonempty := by
      by_contra hD
      apply h
      funext i
      by_contra hi
      exact hD ⟨i, by simp [hi]⟩
    have h1 : 1 ≤ (univ.filter fun i => a i ≠ key i).card := card_pos.2 hne
    simp only [needle, h, if_false]
    omega

theorem energy_starH_snoc {k : ℕ} (a : Cfg k) (b : Bool) :
    energy (starH k) (Fin.snoc a b : Cfg (k + 1)) = 1 := by
  simp only [starH, energy, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    viol_hub_pos, viol_hub_neg]
  cases b <;> rfl

/-- Eliminating the hub of the two opposite units gives the flat landscape. -/
theorem elim_energy_starH (k : ℕ) : elim (energy (starH k)) = flat k := by
  funext a
  simp [elim, energy_starH_snoc, flat]

theorem starF_mem {k : ℕ} (key : Cfg k) : starF key ∈ WForm (k + 1) 2 := by
  intro c hc
  simp only [starF, List.mem_append, List.mem_ofFn, List.mem_singleton] at hc
  rcases hc with ⟨i, rfl⟩ | rfl
  · refine ⟨by simp, fun l hl => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · simp
    · simp only; omega
  · refine ⟨by simp, fun l hl => ?_⟩
    simp only [List.mem_singleton] at hl
    subst hl
    simp

theorem starH_mem (k : ℕ) : starH k ∈ WForm (k + 1) 2 := by
  intro c hc
  simp only [starH, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> exact ⟨by simp, fun l hl => by simp at hl; subst hl; simp⟩

/-- The star family's energy landscapes. -/
def starLand (k : ℕ) : Set (Cfg (k + 1) → ℕ) :=
  insert (energy (starH k)) (Set.range fun key : Cfg k => energy (starF key))

/-- **Elimination maps the star landscapes exactly onto the keyed (needle) family.** -/
theorem elim_starLand (k : ℕ) : elim '' starLand k = needles k := by
  rw [starLand, Set.image_insert_eq, elim_energy_starH, needles, ← Set.range_comp]
  congr 1
  ext f
  simp [Function.comp_def, elim_energy_starF]

/-- Before elimination: the star landscapes have effective dimension at most `log₂ (k+2)²`. -/
theorem effDim_star_le (k : ℕ) : effDim (starLand k) hasZero ≤ Nat.log 2 ((k + 2) ^ 2) := by
  apply Nat.log_mono_right
  apply lqc_le (ballStrat (fun _ => false) 2)
  rintro f (rfl | ⟨key, rfl⟩)
  · exact ballStrat_correct _ (starH_mem k)
  · exact ballStrat_correct _ (starF_mem key)

/-- After one elimination: effective dimension exactly `k`. -/
theorem effDim_elim_star (k : ℕ) : effDim (elim '' starLand k) hasZero = k := by
  rw [elim_starLand, effDim_needle]

/-- Before elimination, every mixed difference of order above `2` vanishes. -/
theorem mdiff_starF_vanish {k : ℕ} (key : Cfg k) {T : Finset (Fin (k + 1))} (hT : 2 < T.card)
    (a : Cfg (k + 1)) : mdiff T a (fun σ => (energy (starF key) σ : ℤ)) = 0 :=
  mdiff_energy (fun c hc => (starF_mem key c hc).1) hT a

/-- After elimination, the mixed difference of full order `k` at the key is `±1`. -/
theorem mdiff_elim_starF {k : ℕ} (key : Cfg k) (hk : 1 ≤ k) :
    mdiff univ key (fun σ => (elim (energy (starF key)) σ : ℤ)) = -(-1) ^ k := by
  rw [elim_energy_starF]
  exact mdiff_needle_top key hk

/-- **The emergent interaction needs full width.** Any CNF whose energy equals the eliminated star
energy has a clause with at least `k` literals. -/
theorem emergent_width {k w : ℕ} (key : Cfg k) {F : Formula} (hw : ∀ c ∈ F, c.length ≤ w)
    (hE : energy (n := k) F = elim (energy (starF key))) : k ≤ w :=
  needle_requires_width hw key (hE.trans (elim_energy_starF key))

/-- **The dimensional lock applies to the effective landscape.** A device that resolves the star
family by probing its effective (eliminated) energy, evaluating at most `c (r+1)^d` configurations
in round `r`, needs `R` rounds with `2^k ≤ c R^(d+1)`. -/
theorem elimination_dimensional_lock {k c d R : ℕ} (S : Strat (Cfg k) ℕ)
    (hS : ∀ f ∈ elim '' starLand k, S.run f = hasZero f) (hcap : S.Capped fun r => c * (r + 1) ^ d)
    (hR : ∀ f ∈ elim '' starLand k, S.rounds f ≤ R) : 2 ^ k ≤ c * R ^ (d + 1) := by
  rw [elim_starLand] at hS hR
  exact needle_dimensional_lock S hS hcap hR

/-- The star family is trivial to decide: every star formula is satisfiable ... -/
theorem starF_sat {k : ℕ} (key : Cfg k) : satisfiable (starF key) := by
  rw [sat_iff_exists_zero fun c hc => (starF_mem key c hc).2]
  exact ⟨Fin.snoc key false, by rw [energy_starF_snoc]; simp⟩

/-- ... and the two opposite units are not. -/
theorem starH_unsat (k : ℕ) : ¬ satisfiable (starH k) := by
  rw [sat_iff_exists_zero fun c hc => (starH_mem k c hc).2]
  rintro ⟨σ, hσ⟩
  rw [← Fin.snoc_init_self σ, energy_starH_snoc] at hσ
  exact one_ne_zero hσ

/-! ## 3. Parity merging under elimination -/

/-- Indicator of a violated parity constraint `b = c`. -/
def par (b c : Bool) : ℕ := if b = c then 0 else 1

theorem min_par_merge (X Y c₁ c₂ : Bool) :
    min (par X c₁ + par Y c₂) (par (!X) c₁ + par (!Y) c₂) = par (xor X Y) (xor c₁ c₂) := by
  cases X <;> cases Y <;> cases c₁ <;> cases c₂ <;> rfl

/-- **Elimination merges parity constraints.** If the eliminated variable `z` occurs in exactly
two parity constraints, `z ⊕ p = c₁` and `z ⊕ q = c₂`, eliminating it leaves the single parity
constraint `p ⊕ q = c₁ ⊕ c₂` on the union of their other variables. -/
theorem elim_parity_merge {n : ℕ} (p q : Cfg n → Bool) (c₁ c₂ : Bool) (r : Cfg n → ℕ) :
    elim (fun σ : Cfg (n + 1) => par (xor (σ (Fin.last n)) (p (Fin.init σ))) c₁ +
        par (xor (σ (Fin.last n)) (q (Fin.init σ))) c₂ + r (Fin.init σ)) =
      fun x => par (xor (p x) (q x)) (xor c₁ c₂) + r x := by
  funext x
  simp only [elim, Fin.snoc_last, Fin.init_snoc, Bool.false_xor, Bool.true_xor]
  rw [min_add_add_right, min_par_merge]

/-! ## 4. Representation growth: the parity landscape needs exponentially many clauses -/

/-- Parity of a configuration, in `ZMod 2`. -/
def par2 {m : ℕ} (σ : Cfg m) : ZMod 2 := ∑ i, TseitinSAT.toZ (σ i)

/-- The parity landscape: `1` exactly where the parity differs from `c`. -/
def parLand {m : ℕ} (c : ZMod 2) (σ : Cfg m) : ℕ := if par2 σ = c then 0 else 1

theorem toZ_not (b : Bool) : TseitinSAT.toZ (!b) = TseitinSAT.toZ b + 1 := by
  cases b <;> decide

theorem par2_flip {m : ℕ} (σ : Cfg m) (i : Fin m) : par2 (LandscapeAccess.flip σ {i}) = par2 σ + 1 := by
  unfold par2
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i)]
  have h1 : ∑ j ∈ univ.erase i, TseitinSAT.toZ (LandscapeAccess.flip σ {i} j) =
      ∑ j ∈ univ.erase i, TseitinSAT.toZ (σ j) :=
    sum_congr rfl fun j hj => by simp [LandscapeAccess.flip, ne_of_mem_erase hj]
  rw [h1]
  simp only [LandscapeAccess.flip, mem_singleton, if_true, toZ_not]
  ring

theorem zmod2_ne : ∀ x c : ZMod 2, x ≠ c ↔ x + 1 = c := by decide

theorem zmod2_add_one_ne : ∀ c : ZMod 2, c + 1 ≠ c := by decide

/-- Half of all configurations have the wrong parity. -/
theorem card_parity_ne {m : ℕ} (hm : 1 ≤ m) (c : ZMod 2) :
    (univ.filter fun σ : Cfg m => ¬ par2 σ = c).card = 2 ^ (m - 1) := by
  set i₀ : Fin m := ⟨0, hm⟩
  have hinv : ∀ σ : Cfg m, LandscapeAccess.flip (LandscapeAccess.flip σ {i₀}) {i₀} = σ := by
    intro σ
    funext j
    by_cases h : j = i₀ <;> simp [LandscapeAccess.flip, h]
  have hbij : (univ.filter fun σ : Cfg m => ¬ par2 σ = c).card =
      (univ.filter fun σ : Cfg m => par2 σ = c).card := by
    refine card_bij (fun σ _ => LandscapeAccess.flip σ {i₀}) ?_ ?_ ?_
    · intro σ hσ
      simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      rw [par2_flip]
      exact (zmod2_ne _ _).1 hσ
    · intro σ₁ _ σ₂ _ h
      have := congrArg (fun τ => LandscapeAccess.flip τ {i₀}) h
      simpa only [hinv] using this
    · intro τ hτ
      refine ⟨LandscapeAccess.flip τ {i₀}, ?_, hinv τ⟩
      simp only [mem_filter, mem_univ, true_and] at hτ ⊢
      rw [par2_flip, hτ]
      exact zmod2_add_one_ne c
  have htot := filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (Cfg m)))
    (fun σ => par2 σ = c)
  rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at htot
  have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  omega

theorem viol_le_one {n : ℕ} (C : Clause) (σ : Cfg n) : viol C σ ≤ 1 := by
  unfold viol
  split_ifs <;> omega

theorem viol_le_energy {n : ℕ} {C : Clause} {F : Formula} (hC : C ∈ F) (σ : Cfg n) :
    viol C σ ≤ energy F σ := by
  unfold energy
  exact List.le_sum_of_mem (List.mem_map.2 ⟨C, hC, rfl⟩)

theorem viol_eq_one_iff {n : ℕ} (C : Clause) (σ : Cfg n) :
    viol C σ = 1 ↔ ∀ l ∈ C, evalLiteral (ext σ) l = false := by
  rw [← clauseViolation_eq_true_iff]
  unfold viol
  split_ifs with h <;> simp [h]

theorem viol_flip_of_not_mem {m : ℕ} (C : Clause) (σ : Cfg m) {i : Fin m}
    (hi : i ∉ varsOf m C) : viol C (LandscapeAccess.flip σ {i}) = viol C σ :=
  viol_congr C fun j hj => by
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    simp [LandscapeAccess.flip, hji]

/-- **Every violated clause of a parity CNF reads every variable.** If a formula's energy is the
parity landscape on `m` variables, then each clause that is violated somewhere mentions all `m`. -/
theorem parity_clause_reads_all {m : ℕ} {F : Formula} {c : ZMod 2}
    (hE : energy F = parLand (m := m) c) {C : Clause} (hC : C ∈ F) {σ : Cfg m}
    (hv : viol C σ = 1) : varsOf m C = univ := by
  apply eq_univ_of_forall
  intro i
  by_contra hi
  have h1 : 1 ≤ energy F σ := hv ▸ viol_le_energy hC σ
  have h2 : 1 ≤ energy F (LandscapeAccess.flip σ {i}) := by
    have := viol_le_energy hC (LandscapeAccess.flip σ {i})
    rwa [viol_flip_of_not_mem C σ hi, hv] at this
  rw [hE] at h1 h2
  simp only [parLand, par2_flip] at h1 h2
  by_cases ha : par2 σ = c
  · simp [ha] at h1
  · by_cases hb : par2 σ + 1 = c
    · simp [hb] at h2
    · exact hb ((zmod2_ne _ _).1 ha)

theorem eq_of_viol {m : ℕ} {C : Clause} (hC : varsOf m C = univ) {σ τ : Cfg m}
    (hσ : viol C σ = 1) (hτ : viol C τ = 1) : σ = τ := by
  rw [viol_eq_one_iff] at hσ hτ
  funext i
  have hi : i ∈ varsOf m C := hC ▸ mem_univ i
  simp only [varsOf, mem_filter, mem_univ, true_and, List.mem_map] at hi
  obtain ⟨l, hl, hli⟩ := hi
  have ha := hσ l hl
  have hb := hτ l hl
  simp only [evalLiteral, literalTrue, hli, ext_val] at ha hb
  cases hs : σ i <;> cases ht : τ i <;> cases l.2 <;> simp_all

theorem sum_viol_le_one {m : ℕ} {F : Formula} {c : ZMod 2} (hE : energy F = parLand (m := m) c)
    {C : Clause} (hC : C ∈ F) : ∑ σ : Cfg m, viol C σ ≤ 1 := by
  by_cases h : ∃ σ : Cfg m, viol C σ = 1
  · obtain ⟨σ₀, h₀⟩ := h
    have hU := parity_clause_reads_all hE hC h₀
    have hzero : ∀ σ, σ ≠ σ₀ → viol C σ = 0 := by
      intro σ hne
      have := viol_le_one C σ
      by_contra h1
      exact hne (eq_of_viol hU (by omega) h₀)
    rw [sum_eq_single σ₀ (fun σ _ hne => hzero σ hne) (fun h => absurd (mem_univ σ₀) h), h₀]
  · push_neg at h
    have h0 : ∀ σ : Cfg m, viol C σ = 0 := fun σ => by
      have := viol_le_one C σ
      have := h σ
      omega
    simp [h0]

theorem sum_energy {m : ℕ} (F : Formula) :
    ∑ σ : Cfg m, energy F σ = (F.map fun C => ∑ σ : Cfg m, viol C σ).sum := by
  induction F with
  | nil => simp [energy]
  | cons C F ih => simp only [energy_cons, sum_add_distrib, List.map_cons, List.sum_cons, ih]

/-- **Exponential CNF size of parity.** Any CNF whose energy is the parity landscape on `m ≥ 1`
variables has at least `2^(m-1)` clauses. -/
theorem parity_cnf_length {m : ℕ} (hm : 1 ≤ m) {F : Formula} {c : ZMod 2}
    (hE : energy F = parLand (m := m) c) : 2 ^ (m - 1) ≤ F.length := by
  have h1 : ∑ σ : Cfg m, energy F σ = 2 ^ (m - 1) := by
    rw [hE, ← card_parity_ne hm c, card_filter]
    exact sum_congr rfl fun σ _ => by simp only [parLand]; split_ifs <;> simp_all
  have h2 : ∑ σ : Cfg m, energy F σ ≤ F.length := by
    rw [sum_energy]
    calc (F.map fun C => ∑ σ : Cfg m, viol C σ).sum ≤ (F.map fun _ => 1).sum :=
          List.sum_le_sum fun C hC => sum_viol_le_one hE hC
      _ = F.length := by simp
  omega

/-- ... and each of its violated clauses has at least `m` literals. -/
theorem parity_clause_length {m : ℕ} {F : Formula} {c : ZMod 2}
    (hE : energy F = parLand (m := m) c) {C : Clause} (hC : C ∈ F) {σ : Cfg m}
    (hv : viol C σ = 1) : m ≤ C.length := by
  have h := card_varsOf_le m C
  rwa [parity_clause_reads_all hE hC hv, card_univ, Fintype.card_fin] at h

/-! ### Energies of the XOR clauses used by the Tseitin formulas -/

theorem energy_map_cons {n : ℕ} (l : Literal) (F : Formula) (σ : Cfg n) :
    energy (F.map (List.cons l)) σ = if evalLiteral (ext σ) l then 0 else energy F σ := by
  induction F with
  | nil => simp [energy]
  | cons C F ih =>
    rw [List.map_cons, energy_cons, energy_cons, ih]
    rcases Bool.eq_false_or_eq_true (evalLiteral (ext σ) l) with h | h <;>
      simp [viol, clauseViolation, h]

/-- The XOR CNF of `⊕_{i ∈ I} xᵢ = c` has energy `1` exactly where the parity is wrong. -/
theorem energy_xorCNF {n : ℕ} (σ : Cfg n) :
    ∀ (I : List ℕ) (c : Bool),
      energy (TseitinSAT.xorCNF I c) σ = par (TseitinSAT.xorB (ext σ) I) c
  | [], c => by
    cases c <;> simp [TseitinSAT.xorCNF, TseitinSAT.xorB, energy, viol, clauseViolation, par]
  | i :: I, c => by
    rw [TseitinSAT.xorCNF, energy_append, energy_map_cons, energy_map_cons, energy_xorCNF σ I c,
      energy_xorCNF σ I (!c)]
    simp only [evalLiteral, literalTrue, TseitinSAT.xorB, par]
    rcases Bool.eq_false_or_eq_true (ext σ i) with h | h <;>
      rcases Bool.eq_false_or_eq_true (TseitinSAT.xorB (ext σ) I) with h' | h' <;>
        cases c <;> simp [h, h']

/-! ## 5. An explicit cubic chain whose effective energy is an `m`-variable parity -/

/-- A configuration read as a sequence, padded with `false`. -/
def yv {j : ℕ} (y : Cfg j) (i : ℕ) : Bool := if h : i < j then y ⟨i, h⟩ else false

theorem yv_snoc_lt {j : ℕ} (y : Cfg j) (b : Bool) {i : ℕ} (hi : i < j) :
    yv (Fin.snoc y b : Cfg (j + 1)) i = yv y i := by
  have h := Fin.snoc_castSucc (α := fun _ => Bool) (p := y) (x := b) ⟨i, hi⟩
  simp only [yv, hi, show i < j + 1 by omega, dif_pos]
  exact h

theorem yv_snoc_self {j : ℕ} (y : Cfg j) (b : Bool) : yv (Fin.snoc y b : Cfg (j + 1)) j = b := by
  have h := Fin.snoc_last (α := fun _ => Bool) (p := y) (x := b)
  simp only [yv, show j < j + 1 by omega, dif_pos]
  exact h

/-- XOR of `f j, f (j+1), …, f (m-1)`. -/
def txor (f : ℕ → Bool) (m j : ℕ) : Bool := ((List.range' j (m - j)).map f).foldr xor false

theorem txor_succ (f : ℕ → Bool) {m j : ℕ} (h : j < m) :
    txor f m j = xor (f j) (txor f m (j + 1)) := by
  unfold txor
  rw [show m - j = (m - (j + 1)) + 1 by omega, List.range'_succ]
  rfl

/-- The constraints `y_{i-1} ⊕ xᵢ ⊕ yᵢ = cᵢ` for `i < j` (with `y_{-1}` absent). -/
def chainSum (x c : ℕ → Bool) {j : ℕ} (y : Cfg j) : ℕ :=
  ∑ i : Fin j, par (xor (if (i : ℕ) = 0 then false else yv y (i - 1)) (xor (x i) (y i))) (c i)

/-- **The chain landscape** with interface variables `y₀ … y_{j-1}` left: the first `j`
constraints and the merged tail `y_{j-1} ⊕ x_j ⊕ … ⊕ x_{m-1} = c_j ⊕ … ⊕ c_{m-1}`. -/
def chainL (x c : ℕ → Bool) (m j : ℕ) (y : Cfg j) : ℕ :=
  chainSum x c y + par (xor (yv y (j - 1)) (txor x m j)) (txor c m j)

theorem chainSum_snoc (x c : ℕ → Bool) {j : ℕ} (y : Cfg j) (b : Bool) :
    chainSum x c (Fin.snoc y b : Cfg (j + 1)) =
      chainSum x c y + par (xor (yv y (j - 1)) (xor (x j) b)) (c j) := by
  unfold chainSum
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [Fin.snoc_castSucc, Fin.coe_castSucc]
    have hp : (if (i : ℕ) = 0 then false else yv (Fin.snoc y b : Cfg (j + 1)) (i - 1)) =
        (if (i : ℕ) = 0 then false else yv y (i - 1)) := by
      split_ifs with h
      · rfl
      · exact yv_snoc_lt y b (by omega)
    rw [hp]
  · rw [Fin.snoc_last, Fin.val_last]
    have hp : (if j = 0 then false else yv (Fin.snoc y b : Cfg (j + 1)) (j - 1)) = yv y (j - 1) := by
      by_cases hj : j = 0
      · subst hj
        simp [yv]
      · rw [if_neg hj, yv_snoc_lt y b (by omega)]
    rw [hp]

theorem chainL_snoc (x c : ℕ → Bool) (m : ℕ) {j : ℕ} (y : Cfg j) (b : Bool) :
    chainL x c m (j + 1) (Fin.snoc y b) =
      chainSum x c y + par (xor (yv y (j - 1)) (xor (x j) b)) (c j) +
        par (xor b (txor x m (j + 1))) (txor c m (j + 1)) := by
  rw [chainL, chainSum_snoc, Nat.add_sub_cancel, yv_snoc_self]

theorem min_chain_merge (S : ℕ) (P X B c₁ c₂ : Bool) :
    min (S + par (xor P (xor X false)) c₁ + par (xor false B) c₂)
        (S + par (xor P (xor X true)) c₁ + par (xor true B) c₂) =
      S + par (xor P (xor X B)) (xor c₁ c₂) := by
  cases P <;> cases X <;> cases B <;> cases c₁ <;> cases c₂ <;> simp [par] <;> omega

/-- **One elimination step merges the last constraint into the tail.** -/
theorem elim_chainL (x c : ℕ → Bool) {m j : ℕ} (hj : j < m) :
    elim (chainL x c m (j + 1)) = chainL x c m j := by
  funext y
  simp only [elim, chainL_snoc]
  rw [min_chain_merge, chainL, txor_succ x hj, txor_succ c hj]

/-- Eliminate every variable of a landscape. -/
def elimAll : (j : ℕ) → (Cfg j → ℕ) → ℕ
  | 0, L => L Fin.elim0
  | j + 1, L => elimAll j (elim L)

/-- Full elimination computes the minimum: it is below every value ... -/
theorem elimAll_le : ∀ (j : ℕ) (L : Cfg j → ℕ) (y : Cfg j), elimAll j L ≤ L y
  | 0, L, y => by rw [elimAll, show y = Fin.elim0 from funext fun i => i.elim0]
  | j + 1, L, y => by
    rw [elimAll]
    calc elimAll j (elim L) ≤ elim L (Fin.init y) := elimAll_le j _ _
      _ ≤ L (Fin.snoc (Fin.init y) (y (Fin.last j))) := elim_le L _ _
      _ = L y := by rw [Fin.snoc_init_self]

/-- ... and it is attained. -/
theorem exists_elimAll_eq : ∀ (j : ℕ) (L : Cfg j → ℕ), ∃ y, L y = elimAll j L
  | 0, L => ⟨Fin.elim0, rfl⟩
  | j + 1, L => by
    obtain ⟨y, hy⟩ := exists_elimAll_eq j (elim L)
    obtain ⟨b, hb⟩ := exists_elim_eq L y
    exact ⟨Fin.snoc y b, by rw [elimAll, ← hy, hb]⟩

/-- **Recursive elimination of the whole chain leaves one parity constraint.** -/
theorem elimAll_chainL (x c : ℕ → Bool) {m : ℕ} :
    ∀ j, j ≤ m → elimAll j (chainL x c m j) = par (txor x m 0) (txor c m 0)
  | 0, _ => by simp [elimAll, chainL, chainSum, yv]
  | j + 1, h => by rw [elimAll, elim_chainL x c (by omega), elimAll_chainL x c j (by omega)]

/-- Clause block `i` of the chain formula (`xᵢ ↦ i`, `yᵢ ↦ m + i`). -/
def chainClauses (c : ℕ → Bool) (m : ℕ) (i : Fin (m - 1)) : Formula :=
  TseitinSAT.xorCNF ((if (i : ℕ) = 0 then [] else [m + i - 1]) ++ [(i : ℕ), m + i]) (c i)

/-- The last clause block: `y_{m-2} ⊕ x_{m-1} = c_{m-1}`. -/
def chainTail (c : ℕ → Bool) (m : ℕ) : Formula :=
  TseitinSAT.xorCNF ((if m - 1 = 0 then [] else [m + (m - 1) - 1]) ++ [m - 1]) (c (m - 1))

/-- **The chain formula** on free variables `x₀ … x_{m-1}` and interface variables
`y₀ … y_{m-2}`. Every clause has at most three literals. -/
def chainF (c : ℕ → Bool) (m : ℕ) : Formula :=
  (List.ofFn (chainClauses c m)).flatten ++ chainTail c m

theorem energy_flatten {n : ℕ} (L : List Formula) (σ : Cfg n) :
    energy L.flatten σ = (L.map fun F => energy F σ).sum := by
  induction L with
  | nil => simp [energy]
  | cons F L ih => rw [List.flatten_cons, energy_append, ih, List.map_cons, List.sum_cons]

theorem xorB_append (α : ℕ → Bool) (A B : List ℕ) :
    TseitinSAT.xorB α (A ++ B) = xor (TseitinSAT.xorB α A) (TseitinSAT.xorB α B) := by
  induction A with
  | nil => simp [TseitinSAT.xorB]
  | cons a A ih => simp [TseitinSAT.xorB, ih]

theorem ext_append_left {m k : ℕ} (x : Cfg m) (y : Cfg k) {i : ℕ} (hi : i < m) :
    LandscapeAccess.ext (Fin.append x y : Cfg (m + k)) i = LandscapeAccess.ext x i := by
  have h := Fin.append_left x y ⟨i, hi⟩
  simp only [LandscapeAccess.ext, hi, show i < m + k by omega, dif_pos]
  exact h

theorem ext_append_right {m k : ℕ} (x : Cfg m) (y : Cfg k) (i : Fin k) :
    LandscapeAccess.ext (Fin.append x y : Cfg (m + k)) (m + i) = y i := by
  have h := Fin.append_right x y i
  simp only [LandscapeAccess.ext, show m + (i : ℕ) < m + k by omega, dif_pos]
  exact h

/-- **The chain formula's energy is the chain landscape.** -/
theorem energy_chainF_append (c : ℕ → Bool) {m : ℕ} (hm : 1 ≤ m) (x : Cfg m) (y : Cfg (m - 1)) :
    energy (chainF c m) (Fin.append x y : Cfg (m + (m - 1))) =
      chainL (LandscapeAccess.ext x) c m (m - 1) y := by
  rw [chainF, energy_append, energy_flatten, List.map_ofFn, List.sum_ofFn, chainL, chainSum]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    simp only [Function.comp_def, chainClauses, energy_xorCNF, xorB_append]
    have hx : LandscapeAccess.ext (Fin.append x y : Cfg (m + (m - 1))) i = LandscapeAccess.ext x i :=
      ext_append_left x y (by omega)
    have hy : LandscapeAccess.ext (Fin.append x y : Cfg (m + (m - 1))) (m + i) = y i :=
      ext_append_right x y i
    have hp : TseitinSAT.xorB (LandscapeAccess.ext (Fin.append x y : Cfg (m + (m - 1))))
        (if (i : ℕ) = 0 then [] else [m + i - 1]) = if (i : ℕ) = 0 then false else yv y (i - 1) := by
      split_ifs with h
      · rfl
      · have h' := ext_append_right x y ⟨(i : ℕ) - 1, by omega⟩
        simp only [TseitinSAT.xorB, Bool.xor_false]
        rw [show m + (i : ℕ) - 1 = m + ((i : ℕ) - 1) by omega, h']
        simp [yv, show (i : ℕ) - 1 < m - 1 by omega]
    simp only [TseitinSAT.xorB, Bool.xor_false, hx, hy, hp]
  · simp only [chainTail, energy_xorCNF, xorB_append]
    have hx : LandscapeAccess.ext (Fin.append x y : Cfg (m + (m - 1))) (m - 1) =
        LandscapeAccess.ext x (m - 1) := ext_append_left x y (by omega)
    have htx : txor (LandscapeAccess.ext x) m (m - 1) = LandscapeAccess.ext x (m - 1) := by
      rw [txor_succ _ (by omega)]
      simp [txor, show m - (m - 1 + 1) = 0 by omega]
    have htc : txor c m (m - 1) = c (m - 1) := by
      rw [txor_succ _ (by omega)]
      simp [txor, show m - (m - 1 + 1) = 0 by omega]
    have hp : TseitinSAT.xorB (LandscapeAccess.ext (Fin.append x y : Cfg (m + (m - 1))))
        (if m - 1 = 0 then [] else [m + (m - 1) - 1]) = yv y (m - 1 - 1) := by
      split_ifs with h
      · simp [TseitinSAT.xorB, yv, h]
      · have h' := ext_append_right x y ⟨m - 1 - 1, by omega⟩
        simp only [TseitinSAT.xorB, Bool.xor_false]
        rw [show m + (m - 1) - 1 = m + (m - 1 - 1) by omega, h']
        simp [yv, show m - 1 - 1 < m - 1 by omega]
    simp only [TseitinSAT.xorB, Bool.xor_false, hx, hp, htx, htc]

theorem toZ_txor (f : ℕ → Bool) (m : ℕ) :
    ∀ d j, m - j = d → TseitinSAT.toZ (txor f m j) = ∑ i ∈ Ico j m, TseitinSAT.toZ (f i)
  | 0, j, h => by
    have ht : txor f m j = false := by
      unfold txor
      rw [h]
      rfl
    rw [ht, Ico_eq_empty_of_le (by omega)]
    rfl
  | d + 1, j, h => by
    rw [txor_succ f (by omega), TseitinSAT.toZ_xor, toZ_txor f m d (j + 1) (by omega),
      sum_eq_sum_Ico_succ_bot (show j < m by omega) (fun i => TseitinSAT.toZ (f i))]

theorem par2_eq_toZ_txor {m : ℕ} (x : Cfg m) :
    par2 x = TseitinSAT.toZ (txor (LandscapeAccess.ext x) m 0) := by
  rw [toZ_txor _ m m 0 (by omega), ← range_eq_Ico, par2,
    ← Fin.sum_univ_eq_sum_range (fun i => TseitinSAT.toZ (LandscapeAccess.ext x i))]
  exact sum_congr rfl fun i _ => by rw [ext_val]

/-- **The chain's effective energy is the parity landscape of its free variables.** Eliminating
the `m - 1` interface variables leaves `[x₀ ⊕ … ⊕ x_{m-1} ≠ c₀ ⊕ … ⊕ c_{m-1}]`. -/
theorem chain_effective {m : ℕ} (hm : 1 ≤ m) (c : ℕ → Bool) :
    (fun x : Cfg m => elimAll (m - 1) fun y => energy (chainF c m) (Fin.append x y)) =
      parLand (TseitinSAT.toZ (txor c m 0)) := by
  funext x
  have h : (fun y : Cfg (m - 1) => energy (chainF c m) (Fin.append x y)) =
      chainL (LandscapeAccess.ext x) c m (m - 1) := funext fun y => energy_chainF_append c hm x y
  rw [h, elimAll_chainL _ _ _ (by omega), par, parLand, par2_eq_toZ_txor]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (congrArg TseitinSAT.toZ h1) h2
  · exact absurd (TseitinSAT.toZ_injective h2) h1
  · rfl

theorem length_xorCNF_le : ∀ (I : List ℕ) (c : Bool), (TseitinSAT.xorCNF I c).length ≤ 2 ^ I.length
  | [], c => by cases c <;> simp [TseitinSAT.xorCNF]
  | i :: I, c => by
    simp only [TseitinSAT.xorCNF, List.length_append, List.length_map, List.length_cons, pow_succ]
    have h1 := length_xorCNF_le I c
    have h2 := length_xorCNF_le I (!c)
    omega

/-- The chain formula is cubic and small: every clause has at most three literals, and there are
at most `8m` clauses. -/
theorem chainF_size (c : ℕ → Bool) {m : ℕ} (hm : 1 ≤ m) :
    (∀ C ∈ chainF c m, C.length ≤ 3) ∧ (chainF c m).length ≤ 8 * m := by
  constructor
  · intro C hC
    simp only [chainF, List.mem_append, List.mem_flatten, List.mem_ofFn] at hC
    rcases hC with ⟨F, ⟨i, rfl⟩, hC⟩ | hC
    · rw [length_of_mem_xorCNF _ _ C hC]
      split_ifs <;> simp
    · rw [length_of_mem_xorCNF _ _ C hC]
      split_ifs <;> simp
  · rw [chainF, List.length_append, List.length_flatten, List.map_ofFn, List.sum_ofFn]
    have hblock : ∀ i : Fin (m - 1), (chainClauses c m i).length ≤ 8 := fun i => by
      refine (length_xorCNF_le _ _).trans ?_
      split_ifs <;> simp
    have htail : (chainTail c m).length ≤ 4 := by
      refine (length_xorCNF_le _ _).trans ?_
      split_ifs <;> simp
    have hsum : ∑ i : Fin (m - 1), (chainClauses c m i).length ≤ ∑ _i : Fin (m - 1), 8 :=
      sum_le_sum fun i _ => hblock i
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Function.comp_def] at hsum ⊢
    omega

/-- **Representation growth from an explicit cubic family.** The chain formula has at most `8m`
clauses of at most three literals, yet any CNF on its `m` free variables whose energy is the
chain's effective energy has at least `2^(m-1)` clauses. -/
theorem chain_representation_growth {m : ℕ} (hm : 1 ≤ m) (c : ℕ → Bool) {F : Formula}
    (hE : energy F = fun x : Cfg m => elimAll (m - 1) fun y => energy (chainF c m) (Fin.append x y)) :
    2 ^ (m - 1) ≤ F.length :=
  parity_cnf_length hm (hE.trans (chain_effective hm c))

/-! ## 6. Unrestricted deciders: effective-energy zero sets and the circuit route -/

open PVNP.Circuits PVNP.CircuitCookLevin PVNP.Discrete.SATV

/-- Unit clauses fixing variables `0, …, |x|-1` to the bits of `x`. -/
def fixUnits (x : List Bool) : Formula :=
  (List.range x.length).map fun i => [(i, x.getD i false)]

/-- **Effective-energy zero set** of a formula family `F`: the inputs `x` that some setting of the
remaining variables of `F |x|` completes to a satisfying assignment. It is the zero set of the
effective energy obtained from `F |x|` by eliminating every variable except the first `|x|`. -/
def effZero (F : ℕ → Formula) : Set (List Bool) := {x | satisfiable (F x.length ++ fixUnits x)}

theorem mem_effZero_iff (F : ℕ → Formula) (x : List Bool) :
    x ∈ effZero F ↔ ∃ a : ℕ → Bool, (∀ i < x.length, a i = x.getD i false) ∧
      evalFormula a (F x.length) = true := by
  simp only [effZero, Set.mem_setOf_eq, satisfiable, TseitinSAT.evalFormula_append,
    Bool.and_eq_true]
  constructor
  · rintro ⟨a, hF, hU⟩
    refine ⟨a, fun i hi => ?_, hF⟩
    rw [evalFormula_eq_true_iff] at hU
    have := hU [(i, x.getD i false)] (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
    simpa [evalClause, evalLiteral, literalTrue] using this
  · rintro ⟨a, hU, hF⟩
    refine ⟨a, hF, ?_⟩
    rw [evalFormula_eq_true_iff]
    intro c hc
    simp only [fixUnits, List.mem_map, List.mem_range] at hc
    obtain ⟨i, hi, rfl⟩ := hc
    simp [evalClause, evalLiteral, literalTrue, hU i hi]

/-- In energy form: `x` is in the zero set exactly when the minimum of the energy over all
completions of `x` is `0`. -/
theorem mem_effZero_iff_energy (F : ℕ → Formula) {V : ℕ} (x : List Bool) (hlen : x.length ≤ V)
    (hvars : ∀ c ∈ F x.length, ∀ l ∈ c, l.1 < V) :
    x ∈ effZero F ↔ ∃ σ : Cfg V, (∀ i < x.length, ext σ i = x.getD i false) ∧
      energy (F x.length) σ = 0 := by
  rw [mem_effZero_iff]
  constructor
  · rintro ⟨a, hU, hF⟩
    refine ⟨fun j => a j, fun i hi => ?_, ?_⟩
    · simp [LandscapeAccess.ext, show i < V by omega, hU i hi]
    · rw [energy_eq_zero_iff, evalFormula_eq_true_iff]
      rw [evalFormula_eq_true_iff] at hF
      intro c hc
      rw [evalClause_congr (b := a) fun l hl => by simp [LandscapeAccess.ext, hvars c hc l hl]]
      exact hF c hc
  · rintro ⟨σ, hU, hF⟩
    exact ⟨ext σ, hU, (energy_eq_zero_iff _ σ).1 hF⟩

theorem encDense_fixUnits (V : ℕ) (x : List Bool) :
    encDense V (fixUnits x) =
      (unitsProj x.length V id).map (Proj.eval fun i => x.getD i false) := by
  simp only [encDense, fixUnits, unitsProj, List.flatMap_map, List.map_flatMap]
  congr 1
  funext i
  exact encClause_unit V i i (fun i => x.getD i false)

/-- **Effective-energy zero sets are projections of `SAT_dense`.** For a family of formulas of
polynomial size over polynomially many variables, uniform or not, polynomial-size circuits for
`SAT_dense` give polynomial-size circuits for the zero set of the effective energy. -/
theorem effZero_mem_Ppoly (hS : SAT_dense ∈ Ppoly) (F : ℕ → Formula) (V : ℕ → ℕ)
    (hV : ∀ n, n < V n) (hvars : ∀ n, ∀ c ∈ F n, ∀ l ∈ c, l.1 < V n)
    (pF pV : Polynomial ℕ) (hF : ∀ n, (F n).length ≤ pF.eval n) (hVp : ∀ n, V n ≤ pV.eval n) :
    effZero F ∈ Ppoly := by
  refine Ppoly_of_projection hS
    (fun n => (encDense (V n) (F n)).map Proj.c ++ unitsProj n (V n) id) ?_
    (Polynomial.C 3 * pV * pF + Polynomial.X * (Polynomial.C 3 * pV)) ?_ ?_
  · intro n p hp
    simp only [List.mem_append, List.mem_map] at hp
    rcases hp with ⟨b, -, rfl⟩ | hp
    · trivial
    · exact unitsProj_ok n (V n) id p hp
  · intro n
    simp only [List.length_append, List.length_map, CrossingSAT.length_encDense,
      length_unitsProj, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    have h1 : 3 * V n * (F n).length ≤ 3 * pV.eval n * pF.eval n :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 3 (hVp n)) (hF n)
    have h2 : n * (3 * V n) ≤ n * (3 * pV.eval n) :=
      Nat.mul_le_mul_left n (Nat.mul_le_mul_left 3 (hVp n))
    omega
  · intro x
    have hmap : ((encDense (V x.length) (F x.length)).map Proj.c ++
        unitsProj x.length (V x.length) id).map (Proj.eval fun i => x.getD i false) =
        encDense (V x.length) (F x.length ++ fixUnits x) := by
      rw [List.map_append, List.map_map, CrossingSAT.encDense_append, encDense_fixUnits]
      congr 1
      simp [Function.comp_def, Proj.eval]
    have hV1 : 1 ≤ V x.length := by have := hV x.length; omega
    rw [hmap, encDense_mem_SAT_iff (V x.length) hV1]
    · rfl
    · intro c hc l hl
      rcases List.mem_append.1 hc with hc | hc
      · exact hvars _ c hc l hl
      · simp only [fixUnits, List.mem_map, List.mem_range] at hc
        obtain ⟨i, hi, rfl⟩ := hc
        simp only [List.mem_singleton] at hl
        subst hl
        have := hV x.length
        simp only
        omega

/-- **The star's effective zero set is trivial.** For the star family with all-true keys, `x` lies
in the zero set of the effective energy exactly when every bit of `x` is `true`, although that
effective energy is the fully concealed needle. -/
theorem mem_effZero_star (x : List Bool) :
    x ∈ effZero (fun n => starF (fun _ : Fin n => true)) ↔ ∀ i < x.length, x.getD i false = true := by
  rw [mem_effZero_iff]
  simp only [starF, evalFormula_eq_true_iff, List.mem_append, List.mem_ofFn, List.mem_singleton]
  constructor
  · rintro ⟨a, hU, hF⟩ i hi
    have hz := hF [((x.length : ℕ), false)] (Or.inr rfl)
    have hc := hF [((x.length : ℕ), true), (i, true)] (Or.inl ⟨⟨i, hi⟩, rfl⟩)
    simp only [evalClause, evalLiteral, literalTrue, Bool.or_false] at hz hc
    rw [← hU i hi]
    cases ha : a x.length <;> cases hb : a i <;> simp_all
  · intro hx
    refine ⟨fun j => if j < x.length then x.getD j false else false, fun i hi => by simp [hi], ?_⟩
    rintro c (⟨i, rfl⟩ | rfl)
    · have h := hx i i.2
      rw [List.getD_eq_getElem _ _ i.2] at h
      simpa [evalClause, evalLiteral, literalTrue] using h
    · simp [evalClause, evalLiteral, literalTrue]

/-- **The circuit route through effective energies.** If, for some polynomial-size formula
family (uniform or not), the zero set of the effective energy has no polynomial-size circuits,
then `SATLowerBound` holds. -/
theorem satLowerBound_of_effZero_not_Ppoly (F : ℕ → Formula) (V : ℕ → ℕ)
    (hV : ∀ n, n < V n) (hvars : ∀ n, ∀ c ∈ F n, ∀ l ∈ c, l.1 < V n)
    (pF pV : Polynomial ℕ) (hF : ∀ n, (F n).length ≤ pF.eval n) (hVp : ∀ n, V n ≤ pV.eval n)
    (h : effZero F ∉ Ppoly) : CrossingSAT.SATLowerBound :=
  TMCircuit.satLowerBound_of_not_Ppoly fun hS =>
    h (effZero_mem_Ppoly hS F V hV hvars pF pV hF hVp)

/-- **Transfer to the original separation.** Through the established class equalities
`P_WCC = P_TM` and `NP_WCC = NP_TM`, the same hypothesis gives `P_WCC ≠ NP_WCC`, the conclusion of
Part I, Theorem 5.6. -/
theorem wcc_separation_of_effZero_not_Ppoly (F : ℕ → Formula) (V : ℕ → ℕ)
    (hV : ∀ n, n < V n) (hvars : ∀ n, ∀ c ∈ F n, ∀ l ∈ c, l.1 < V n)
    (pF pV : Polynomial ℕ) (hF : ∀ n, (F n).length ≤ pF.eval n) (hVp : ∀ n, V n ≤ pV.eval n)
    (h : effZero F ∉ Ppoly) : Discrete.P_WCC ≠ Discrete.NP_WCC := by
  rw [Discrete.P_WCC_eq_P_TM, Discrete.NP_WCC_eq_NP_TM]
  exact CrossingSAT.P_ne_NP_of_satLowerBound
    (satLowerBound_of_effZero_not_Ppoly F V hV hvars pF pV hF hVp h)

end PVNP.RecursiveElimination
