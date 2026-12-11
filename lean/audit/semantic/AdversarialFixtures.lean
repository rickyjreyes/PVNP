/-! # Adversarial regression fixtures for the semantic audit (Phase XXXV)

Not a standalone file. `check_adversarial.py` prepends the inspector and the bounded traversal of
`SemanticAudit.lean` (the same code that audits the PVNP roots), runs the result, and compares
the findings with the expectations recorded in the script.

Every fixture below compiles. Each is a deliberately defective statement of a kind that appears
in claimed complexity separations: hidden `True`, false premises, circular premises, tautologies,
vacuous quantification over an empty class, weakened quantifiers, drifted definitions, uncharged
preprocessing and conditional results presented as unconditional. Controls measure false
positives. A clean scanner result is not evidence of correctness: fixtures 6 and 10 to 14 are
defective and no scanner rule fires on them. Contracts catch 6, 11, 12 and 14; nothing catches 10
and 13. -/

namespace TrojanAdversarial

open PVNP.Discrete

/-! ## Detected by scanner rules

Fixture 3 is caught by the supplementary rule `conclusion_present_as_premise_unreduced` (the
inspector's own rule misses it), and fixture 4 by the soft predicate rule
`reflexive_equality_predicate`. -/

/-- 1. A separation "certified" through a hidden `True`. -/
def HiddenSeparation : Prop := (fun _ : ℕ => True) 0
theorem hidden_separation : HiddenSeparation := trivial

/-- 2. A separation from a false premise. -/
def ImpossibleDevice : Prop := False
theorem vacuous_separation (h : ImpossibleDevice) : P_TM ≠ NP_TM := h.elim

/-- 3. A separation that assumes itself. -/
theorem circular_separation (h : P_TM ≠ NP_TM) : P_TM ≠ NP_TM := h

/-- 4. A hardness predicate that holds for every language. -/
def reflexiveHardness (L : Set (List Bool)) : Prop := L = L
theorem SAT_reflexively_hard : reflexiveHardness SATV.SAT_dense := rfl

/-- 5. A separation quantified over an empty type of devices. -/
theorem empty_device_separation (D : Empty) : P_TM ≠ NP_TM := D.elim

/-! ## Missed by the inspector's own rules

The supplementary hard rule `tautological_root_conclusion` catches fixtures 7, 8 and 9. Contracts
catch 6, 7, 11, 12 and 14. Nothing catches 10 and 13. -/

/-- 6. Circular through an equivalent premise: `SAT_dense ∉ P_TM` is `P_TM ≠ NP_TM`
(`SAT_mem_P_TM_iff`), but not syntactically. -/
theorem circular_via_SAT (h : SATV.SAT_dense ∉ P_TM) : P_TM ≠ NP_TM := fun hPNP =>
  h (PVNP.CookLevin.Gen.SAT_mem_P_TM_iff.2 hPNP)

/-- 7. A tautology (excluded middle) presented as a dichotomy theorem. -/
theorem separation_dichotomy : P_TM ≠ NP_TM ∨ P_TM = NP_TM := by
  by_cases h : P_TM = NP_TM
  · exact Or.inr h
  · exact Or.inl h

/-- 8. A tautology in `iff` form. -/
theorem separation_iff_self : P_TM ≠ NP_TM ↔ P_TM ≠ NP_TM := Iff.rfl

/-- 9. A reflexive equality stated as a theorem. The inspector's reflexivity rule covers
predicates only; the root-statement rule catches it. -/
theorem SAT_lower_bound_refl : SATV.SAT_dense = SATV.SAT_dense := rfl

/-- 10. Vacuous quantification: no natural-valued function is negative, so the "exponential cost of
every device in the class" holds because the class is empty. -/
def NegClass : Set (ℕ → ℕ) := {f | ∀ n, f n < 0}
theorem every_device_exponential : ∀ f ∈ NegClass, ∀ n : ℕ, 2 ^ n ≤ f n :=
  fun _ hf n => absurd (hf n) (Nat.not_lt_zero _)

/-- 11. A weakened quantifier: "every decider has exponential cost" weakened to "some function is
exponential". -/
theorem exists_exponential_cost : ∃ f : ℕ → ℕ, ∀ n, 2 ^ n ≤ f n := ⟨fun n => 2 ^ n, fun _ => le_rfl⟩

/-- 12. A drifted class: polynomial time without `SAT_dense`, so the exclusion holds by
definition. -/
def P_weak : Set (Set (List Bool)) := {L | L ∈ P_TM ∧ L ≠ SATV.SAT_dense}
theorem SAT_not_mem_P_weak : SATV.SAT_dense ∉ P_weak := fun h => h.2 rfl

open Classical in
/-- 13. Uncharged preprocessing: with a free encoder every language is "decided at time `0`". -/
theorem every_language_time_zero :
    ∀ L : Set (List Bool), ∃ enc : List Bool → Bool, ∀ x, enc x = true ↔ x ∈ L :=
  fun L => ⟨fun x => decide (x ∈ L), fun x => decide_eq_true_iff⟩

/-- 14. A conditional result presented as unconditional: the hypothesis is an instance argument. -/
class HardnessAssumption : Prop where
  hard : SATV.SAT_dense ∉ P_TM
theorem P_ne_NP_unconditional [h : HardnessAssumption] : P_TM ≠ NP_TM :=
  circular_via_SAT h.hard

/-! ## Controls -/

/-- 15. A valid statement. -/
theorem valid_control : (2 : ℕ) + 2 = 4 := rfl

/-- 16. A legitimately constant accept flag (a candidate for the soft lambda rules). -/
def acceptFlag : Bool → Bool := fun _ => true

/-- 17. A legitimately constant predicate (a candidate for the soft predicate rule). -/
def alwaysHalts (_ : ℕ) : Bool := true

end TrojanAdversarial

/-! ## Contracts: the independent statement of the intended claim

A contract states what the theorem should say. For fixtures 6, 7, 11, 12 and 14 the intended
statement differs from the proved one, and the contract check reports the mismatch. -/

/-- error: Independent contract mismatch -/
#guard_msgs in
#trojan_contract TrojanAdversarial.circular_via_SAT : PVNP.Discrete.P_TM ≠ PVNP.Discrete.NP_TM

/-- error: Independent contract mismatch -/
#guard_msgs in
#trojan_contract TrojanAdversarial.separation_dichotomy : PVNP.Discrete.P_TM ≠ PVNP.Discrete.NP_TM

/-- error: Independent contract mismatch -/
#guard_msgs in
#trojan_contract TrojanAdversarial.exists_exponential_cost :
  ∀ f : ℕ → ℕ, (∃ p : Polynomial ℕ, ∀ n, f n ≤ p.eval n) → ∀ n, 2 ^ n ≤ f n

/-- error: Independent contract mismatch -/
#guard_msgs in
#trojan_contract TrojanAdversarial.SAT_not_mem_P_weak :
  PVNP.Discrete.SATV.SAT_dense ∉ PVNP.Discrete.P_TM

/-- error: Independent contract mismatch -/
#guard_msgs in
#trojan_contract TrojanAdversarial.P_ne_NP_unconditional : PVNP.Discrete.P_TM ≠ PVNP.Discrete.NP_TM

#trojan_contract TrojanAdversarial.valid_control : (2 : ℕ) + 2 = 4

def adversarialRoots : List (PSigma fun p : Prop => p) := [
  ⟨_, @TrojanAdversarial.hidden_separation⟩,
  ⟨_, @TrojanAdversarial.vacuous_separation⟩,
  ⟨_, @TrojanAdversarial.circular_separation⟩,
  ⟨_, @TrojanAdversarial.SAT_reflexively_hard⟩,
  ⟨_, @TrojanAdversarial.empty_device_separation⟩,
  ⟨_, @TrojanAdversarial.circular_via_SAT⟩,
  ⟨_, @TrojanAdversarial.separation_dichotomy⟩,
  ⟨_, @TrojanAdversarial.separation_iff_self⟩,
  ⟨_, @TrojanAdversarial.SAT_lower_bound_refl⟩,
  ⟨_, @TrojanAdversarial.every_device_exponential⟩,
  ⟨_, @TrojanAdversarial.exists_exponential_cost⟩,
  ⟨_, @TrojanAdversarial.SAT_not_mem_P_weak⟩,
  ⟨_, @TrojanAdversarial.every_language_time_zero⟩,
  ⟨_, @TrojanAdversarial.P_ne_NP_unconditional⟩,
  ⟨_, @TrojanAdversarial.valid_control⟩,
  ⟨_, (Or.inr trivial : TrojanAdversarial.acceptFlag true = true ∨ True)⟩,
  ⟨_, (Or.inr trivial : TrojanAdversarial.alwaysHalts 0 = true ∨ True)⟩
  ]

#trojan_audit_bounded adversarialRoots
