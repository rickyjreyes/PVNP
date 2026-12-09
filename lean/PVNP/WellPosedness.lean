import PVNP.MachineSerialization
import PVNP.SATVerifier
import PVNP.CookLevinUniform

/-!
# Well-posedness of the classical question (registry C13)

This module makes precise, inside the repository's own machine model, in what sense the
classical question `P_TM = NP_TM` is mathematically well posed, and it records the one kind
of unconditional super-polynomial lower bound that the model does support.

**Arithmetical normal form.**  `R c k x` is an explicit total `Bool`-valued function: decode
the bit string `c` as a finite transition table (`decodeTable`, strict), run the table machine
on `x` for `(|x| + 2)^k` steps (`firstWithin`, a forward scan with early exit), and compare
its first answer with brute-force `SAT_dense` membership (`satMem`, which tries every witness
of length `≤ |x|` against the specification checker `chkFrom`).

* `P_eq_NP_iff_exists_forall`:  `P_TM = NP_TM ↔ ∃ c k, ∀ x, R c k x = true`  (Σ₂).
* `P_ne_NP_iff_forall_exists`:  `P_TM ≠ NP_TM ↔ ∀ c k, ∃ x, R c k x = false`  (Π₂).
* `P_ne_NP_iff_forall_exists_nat`: the same with both quantifier blocks over `ℕ`
  (`Rnat`, via `Nat.pair` and the standard `Encodable (List Bool)`).
* `R_nonconstant`: the matrix is not constant (`R` holds at some arguments, fails at others).

The class-level ingredients are `P_TM_eq_tables` (every machine has a serializable table with
the same output stream), `SAT_mem_P_TM_iff` (uniform Cook–Levin, `CookLevinUniform`) and the
domination lemma `eval_le_pow_add_two` (`p.eval n ≤ (n + 2)^(p.eval 1 + p.natDegree)`).

*What "explicit" means here.*  `R`, `Rnat`, `satMem`, `firstWithin` and `diagBool` are
ordinary (not `noncomputable`) definitions by structural recursion and bounded iteration.
They are compiled and evaluated: the `#guard` checks at the end of this file run the compiled
code, and the `decide` examples have the kernel reduce them on concrete inputs.
`#print axioms R` nevertheless lists `Classical.choice`: it enters only through erased proof
fields (the round-trip laws bundled in `Codec`, and `Fintype` instance proofs used by
`TM.ofTable`), not through computational content; `Codec.decodeAll` and `satMem` are
axiom-free.  The primitive recursiveness of `R` in Mathlib's `Primrec` sense is **not**
formalized; the Π₂ classification is the standard meta-level reading of a total explicit
function.

**Consequences for the "ill-posedness" question.**  The statement `P_TM ≠ NP_TM` is
equivalent to an arithmetical Π₂ sentence, so it has a definite truth value in the standard
model of arithmetic and that value is absolute between transitive models of set theory.
Independence from a particular theory, model-dependent (relativized) separations and the
limits of particular proof techniques are therefore distinct from ill-posedness; none of them
makes the question ill posed.  See `pvnp/proofs/phase-xxxiii-well-posedness.md`.

**Unconditional lower bound.**  `diagBool` is an explicit computable characteristic function
(the time-bounded diagonal over table codes, with budget `(n + 2)^n`).

* `hierDiag_not_decided_within`: no single-tape machine decides `hierDiag` within any time
  bound that is eventually `≤ (n + 2)^n`.
* `hierDiag_not_mem_P_TM`: in particular `hierDiag ∉ P_TM`, unconditionally.

This strengthens `PhysicalDiagonal.diagonal_not_mem_P_TM`, whose diagonal language is defined
through unbounded first acceptance and is not shown to be decidable.  It is **not** a
statement about `SAT_dense`: diagonalization relativizes (`RelativizationBarrier`), and no
upper bound for `hierDiag` (which would need a universal machine) is formalized here.
-/

namespace PVNP.WellPosed

open PVNP.Discrete PVNP.Discrete.SATV

/-! ## Brute-force SAT membership -/

/-- All bit strings of length at most `n` (repetitions are harmless). -/
def wordsUpTo : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => [] :: (wordsUpTo n).flatMap (fun w => [false :: w, true :: w])

theorem mem_wordsUpTo : ∀ {n : ℕ} {w : List Bool}, w ∈ wordsUpTo n ↔ w.length ≤ n
  | 0, w => by simp [wordsUpTo]
  | n + 1, [] => by simp [wordsUpTo]
  | n + 1, b :: w => by
    simp only [wordsUpTo, List.mem_cons, List.mem_flatMap, List.length_cons, reduceCtorEq,
      false_or, List.cons.injEq]
    constructor
    · rintro ⟨a, ha, h⟩
      have hw : w = a := by rcases h with h | h <;> simp_all
      subst hw
      exact Nat.succ_le_succ (mem_wordsUpTo.1 ha)
    · intro h
      refine ⟨w, mem_wordsUpTo.2 (Nat.le_of_succ_le_succ h), ?_⟩
      cases b <;> simp

/-- Brute-force membership in `SAT_dense`: try every witness of length `≤ |x|`. -/
def satMem (x : List Bool) : Bool :=
  (wordsUpTo x.length).any (fun w => chkFrom w x 0 false true)

theorem satMem_iff (x : List Bool) : satMem x = true ↔ x ∈ SAT_dense := by
  simp only [satMem, List.any_eq_true, mem_wordsUpTo, SAT_dense, Set.mem_setOf_eq]

/-! ## Bounded first answers -/

/-- Scan the steps `s, s + 1, …, s + fuel` and return the first answer displayed, if any.
Tail recursive with early exit. -/
def scanFrom (out : ℕ → Option Bool) (s : ℕ) : ℕ → Option Bool
  | 0 => out s
  | fuel + 1 =>
    match out s with
    | some b => some b
    | none => scanFrom out (s + 1) fuel

/-- The first answer displayed by `out` among the steps `0, …, T`, if any. -/
def firstWithin (out : ℕ → Option Bool) (T : ℕ) : Option Bool := scanFrom out 0 T

theorem scanFrom_eq_some_iff (out : ℕ → Option Bool) (fuel : ℕ) :
    ∀ (s : ℕ) (b : Bool), scanFrom out s fuel = some b ↔
      ∃ i ≤ fuel, out (s + i) = some b ∧ ∀ j < i, out (s + j) = none := by
  induction fuel with
  | zero =>
    intro s b
    simp only [scanFrom, Nat.le_zero, exists_eq_left, Nat.add_zero, Nat.not_lt_zero,
      IsEmpty.forall_iff, implies_true, and_true]
  | succ fuel ih =>
    intro s b
    simp only [scanFrom]
    cases h : out s with
    | some c =>
      constructor
      · rintro ⟨⟩
        exact ⟨0, Nat.zero_le _, by simpa using h, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      · rintro ⟨i, -, hi, hlt⟩
        rcases Nat.eq_zero_or_pos i with rfl | hpos
        · simp only [Nat.add_zero, h] at hi
          exact hi
        · have := hlt 0 hpos
          simp [h] at this
    | none =>
      rw [ih (s + 1) b]
      constructor
      · rintro ⟨i, hi, hout, hlt⟩
        refine ⟨i + 1, by omega, by rwa [← Nat.add_assoc, Nat.add_right_comm], fun j hj => ?_⟩
        rcases j with _ | j
        · simpa using h
        · have := hlt j (by omega)
          rwa [Nat.add_right_comm, Nat.add_assoc] at this
      · rintro ⟨i, hi, hout, hlt⟩
        rcases i with _ | i
        · simp [h] at hout
        · refine ⟨i, by omega, by rwa [Nat.add_right_comm, Nat.add_assoc], fun j hj => ?_⟩
          have := hlt (j + 1) (by omega)
          rwa [← Nat.add_assoc, Nat.add_right_comm] at this

theorem firstAnswer_mono' {out : ℕ → Option Bool} {T T' : ℕ} {b : Bool}
    (h : FirstAnswer out T b) (hT : T ≤ T') : FirstAnswer out T' b := by
  obtain ⟨s, hs, h1, h2⟩ := h
  exact ⟨s, hs.trans hT, h1, h2⟩

/-- `firstWithin` computes exactly the `FirstAnswer` semantics. -/
theorem firstWithin_eq_some_iff (out : ℕ → Option Bool) (T : ℕ) (b : Bool) :
    firstWithin out T = some b ↔ FirstAnswer out T b := by
  rw [firstWithin, scanFrom_eq_some_iff]
  simp only [Nat.zero_add, FirstAnswer]

/-! ## Polynomial time bounds -/

/-- Every polynomial over `ℕ` is dominated by `(n + 2)^k` for one exponent `k`. -/
theorem eval_le_pow_add_two (p : Polynomial ℕ) (n : ℕ) :
    p.eval n ≤ (n + 2) ^ (p.eval 1 + p.natDegree) := by
  have h1 : p.eval n ≤ p.eval 1 * (n + 1) ^ p.natDegree := by
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range (x := 1), Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    rw [one_pow, mul_one]
    apply Nat.mul_le_mul_left
    calc n ^ i ≤ (n + 1) ^ i := Nat.pow_le_pow_left (Nat.le_succ n) i
      _ ≤ (n + 1) ^ p.natDegree :=
        Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  calc p.eval n ≤ p.eval 1 * (n + 1) ^ p.natDegree := h1
    _ ≤ 2 ^ p.eval 1 * (n + 2) ^ p.natDegree :=
        Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left (by omega) _)
    _ ≤ (n + 2) ^ p.eval 1 * (n + 2) ^ p.natDegree :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = (n + 2) ^ (p.eval 1 + p.natDegree) := (pow_add _ _ _).symm

/-- The time budget `(n + 2)^k`. -/
def budget (k n : ℕ) : ℕ := (n + 2) ^ k

/-- The polynomial `(X + 2)^k` evaluates to the budget. -/
theorem eval_budgetPoly (k n : ℕ) :
    ((Polynomial.X + Polynomial.C 2) ^ k : Polynomial ℕ).eval n = budget k n := by
  simp [budget]

/-! ## The arithmetical matrix -/

/-- On input `x`, the table machine `t` displays within `(|x| + 2)^k` steps a first
answer equal to brute-force `SAT_dense` membership of `x`. -/
def agrees (t : Table) (k : ℕ) (x : List Bool) : Bool :=
  firstWithin ((TM.ofTable t).out x) (budget k x.length) == some (satMem x)

/-- **The matrix of the normal form.**  `R c k x`: the bit string `c` is the canonical
code of a table machine that answers `x ∈ SAT_dense` correctly within `(|x| + 2)^k`
steps.  Malformed codes never satisfy `R`. -/
def R (c : List Bool) (k : ℕ) (x : List Bool) : Bool :=
  match decodeTable c with
  | some t => agrees t k x
  | none => false

theorem agrees_iff (t : Table) (k : ℕ) (x : List Bool) :
    agrees t k x = true ↔ FirstAnswer ((TM.ofTable t).out x) (budget k x.length) (satMem x) := by
  rw [agrees, beq_iff_eq, firstWithin_eq_some_iff]

theorem agrees_iff_decidesAt (t : Table) (k : ℕ) (x : List Bool) :
    agrees t k x = true ↔ DecidesAt ((TM.ofTable t).out x) (budget k x.length) x SAT_dense := by
  rw [agrees_iff]
  constructor
  · intro h
    exact ⟨satMem x, h, satMem_iff x⟩
  · rintro ⟨b, hb, hiff⟩
    have hbx : b = satMem x := Bool.eq_iff_iff.2 (hiff.trans (satMem_iff x).symm)
    exact hbx ▸ hb

/-- The table machines quantified over by the normal form decide `SAT_dense` in
polynomial time exactly when the matrix holds on every input. -/
theorem forall_R_iff (c : List Bool) (k : ℕ) :
    (∀ x, R c k x = true) ↔
      ∃ t, decodeTable c = some t ∧ (TM.ofTable t).Decides SAT_dense (budget k) := by
  cases hc : decodeTable c with
  | none =>
    simp only [R, hc, reduceCtorEq, false_and, exists_false, iff_false, not_forall]
    exact ⟨[], by simp⟩
  | some t =>
    simp only [R, hc, Option.some.injEq, exists_eq_left', TM.Decides, agrees_iff_decidesAt]

/-- **Σ₂ normal form of `SAT_dense ∈ P_TM`.** -/
theorem SAT_dense_mem_P_TM_iff_exists_forall :
    SAT_dense ∈ P_TM ↔ ∃ (c : List Bool) (k : ℕ), ∀ x : List Bool, R c k x = true := by
  constructor
  · intro h
    rw [P_TM_eq_tables] at h
    obtain ⟨t, p, hdec⟩ := h
    refine ⟨encodeTable t, p.eval 1 + p.natDegree, ?_⟩
    rw [forall_R_iff]
    refine ⟨t, encodeTable_decodeTable t, fun x => ?_⟩
    obtain ⟨b, hb, hiff⟩ := hdec x
    exact ⟨b, firstAnswer_mono' hb (eval_le_pow_add_two p x.length), hiff⟩
  · rintro ⟨c, k, h⟩
    obtain ⟨t, -, hdec⟩ := (forall_R_iff c k).1 h
    refine ⟨TM.ofTable t, (Polynomial.X + Polynomial.C 2) ^ k, fun x => ?_⟩
    simp only [eval_budgetPoly]
    exact hdec x

/-! ## Non-vacuity of the matrix -/

/-- The one-state machine that accepts at time `0` on every input. -/
def acceptAll : Table := ⟨1, 2, (0, 0, 1, 0, fun _ _ => none, fun _ => true, fun _ => false)⟩

theorem acceptAll_out (x : List Bool) (s : ℕ) : (TM.ofTable acceptAll).out x s = some true := rfl

theorem R_acceptAll (k : ℕ) (x : List Bool) : R (encodeTable acceptAll) k x = satMem x := by
  have hfw : firstWithin ((TM.ofTable acceptAll).out x) (budget k x.length) = some true :=
    (firstWithin_eq_some_iff _ _ _).2 ⟨0, Nat.zero_le _, acceptAll_out x 0, fun s hs => absurd hs (Nat.not_lt_zero _)⟩
  simp only [R, encodeTable_decodeTable, agrees, hfw]
  cases satMem x <;> rfl

/-- The matrix is not constant: it holds at some arguments and fails at others. -/
theorem R_nonconstant :
    R (encodeTable acceptAll) 0 [] = true ∧ R (encodeTable acceptAll) 0 [true] = false := by
  rw [R_acceptAll, R_acceptAll]
  exact ⟨rfl, rfl⟩

/-! ## The same normal form over `ℕ` -/

/-- The matrix over natural numbers: `a` codes the pair `(machine code, exponent)` and `b`
codes the input, both through the standard `Encodable (List Bool)` and `Nat.pair`.  A number
`a` that does not decode is refuted outright; a number `b` that does not decode is not a
counterexample. -/
def Rnat (a b : ℕ) : Bool :=
  match (Encodable.decode (Nat.unpair a).1 : Option (List Bool)) with
  | none => false
  | some c =>
    match (Encodable.decode b : Option (List Bool)) with
    | none => true
    | some x => R c (Nat.unpair a).2 x

theorem forall_exists_Rnat_iff :
    (∀ a : ℕ, ∃ b : ℕ, Rnat a b = false) ↔
      ∀ (c : List Bool) (k : ℕ), ∃ x : List Bool, R c k x = false := by
  constructor
  · intro h c k
    obtain ⟨b, hb⟩ := h (Nat.pair (Encodable.encode c) k)
    simp only [Rnat, Nat.unpair_pair, Encodable.encodek] at hb
    cases hx : (Encodable.decode b : Option (List Bool)) with
    | none => simp [hx] at hb
    | some x => exact ⟨x, by simpa [hx] using hb⟩
  · intro h a
    cases hc : (Encodable.decode (Nat.unpair a).1 : Option (List Bool)) with
    | none => exact ⟨0, by simp [Rnat, hc]⟩
    | some c =>
      obtain ⟨x, hx⟩ := h c (Nat.unpair a).2
      exact ⟨Encodable.encode x, by simp [Rnat, hc, Encodable.encodek, hx]⟩

/-! ## An unconditional time lower bound for an explicit computable language -/

/-- Split off the self-delimited first component of `pair x w`. -/
def unpairBits : List Bool → List Bool × List Bool
  | true :: b :: rest => (b :: (unpairBits rest).1, (unpairBits rest).2)
  | false :: w => ([], w)
  | _ => ([], [])

theorem pair_cons' (b : Bool) (x w : List Bool) : pair (b :: x) w = true :: b :: pair x w := by
  simp [pair]

theorem unpairBits_pair (x w : List Bool) : unpairBits (pair x w) = (x, w) := by
  induction x with
  | nil => simp [pair, unpairBits]
  | cons b x ih => rw [pair_cons', unpairBits, ih]

theorem length_pair' (x w : List Bool) : (pair x w).length = 2 * x.length + 1 + w.length := by
  induction x with
  | nil => simp [pair]; omega
  | cons b x ih => rw [pair_cons', List.length_cons, List.length_cons, ih, List.length_cons]; ring

/-- The diagonal budget `(n + 2)^n`, which eventually dominates every polynomial. -/
def diagBudget (n : ℕ) : ℕ := (n + 2) ^ n

/-- **The time-bounded diagonal.**  On `y`, decode the table named by the first component
of `y` and output the opposite of "its first answer within `(|y| + 2)^|y|` steps is
*accept*".  This is a total function defined by structural recursion and bounded iteration. -/
def diagBool (y : List Bool) : Bool :=
  match decodeTable (unpairBits y).1 with
  | none => false
  | some t => firstWithin ((TM.ofTable t).out y) (diagBudget y.length) != some true

/-- The language of the time-bounded diagonal. -/
def hierDiag : Set (List Bool) := {y | diagBool y = true}

/-- **Unconditional lower bound.**  No single-tape machine decides `hierDiag` within any
time bound that is eventually at most `(n + 2)^n`. -/
theorem hierDiag_not_decided_within (M : TM) (T : ℕ → ℕ) (N : ℕ)
    (hT : ∀ n, N ≤ n → T n ≤ diagBudget n) : ¬ M.Decides hierDiag T := by
  intro hM
  rw [← M.normalize_decides] at hM
  set t := M.toTable
  set c := encodeTable t
  set n := max N (2 * c.length + 1) with hn
  set y := pair c (List.replicate (n - (2 * c.length + 1)) false) with hy
  have hlen : y.length = n := by
    rw [hy, length_pair', List.length_replicate]
    omega
  have hdecode : decodeTable (unpairBits y).1 = some t := by
    rw [hy, unpairBits_pair]
    exact encodeTable_decodeTable t
  obtain ⟨b, hb, hiff⟩ := hM y
  have hbud : T y.length ≤ diagBudget y.length := hT _ (by rw [hlen]; exact le_max_left _ _)
  have hfw : firstWithin ((TM.ofTable t).out y) (diagBudget y.length) = some b :=
    (firstWithin_eq_some_iff _ _ _).2 (firstAnswer_mono' hb hbud)
  have hmem : y ∈ hierDiag ↔ b = false := by
    show diagBool y = true ↔ b = false
    simp only [diagBool, hdecode, hfw]
    cases b <;> decide
  have := hiff.trans hmem
  cases b <;> simp at this

/-- In particular `hierDiag` is outside `P_TM`; its characteristic function `diagBool` is an
explicit total computable function.  (Diagonalization relativizes, so this argument cannot be
transported to `SAT_dense`; see `RelativizationBarrier`.) -/
theorem hierDiag_not_mem_P_TM : hierDiag ∉ P_TM := by
  rintro ⟨M, p, hM⟩
  refine hierDiag_not_decided_within M (fun n => p.eval n) (p.eval 1 + p.natDegree)
    (fun n hn => ?_) hM
  exact (eval_le_pow_add_two p n).trans (Nat.pow_le_pow_right (by omega) hn)

/-- **Where the diagonal strategy stops (conditional; the premise is open).**  The diagonal is
outside `P_TM` unconditionally, so it would separate the classes if it were in `NP_TM`.  That
premise is open, and no relativizing proof of it exists (meta-level: relative to an oracle that
collapses `P` and `NP` the relativized diagonal lies outside `NP`; cf. `RelativizationBarrier`). -/
theorem P_ne_NP_of_hierDiag_mem_NP_TM (h : hierDiag ∈ NP_TM) : P_TM ≠ NP_TM := by
  intro heq
  rw [← heq] at h
  exact hierDiag_not_mem_P_TM h

/-! ## The classical question in normal form -/

/-- **Σ₂ normal form of `P_TM = NP_TM`.** -/
theorem P_eq_NP_iff_exists_forall :
    P_TM = NP_TM ↔ ∃ (c : List Bool) (k : ℕ), ∀ x : List Bool, R c k x = true := by
  rw [← PVNP.CookLevin.Gen.SAT_mem_P_TM_iff]
  exact SAT_dense_mem_P_TM_iff_exists_forall

/-- **Π₂ normal form of `P_TM ≠ NP_TM`.** -/
theorem P_ne_NP_iff_forall_exists :
    P_TM ≠ NP_TM ↔ ∀ (c : List Bool) (k : ℕ), ∃ x : List Bool, R c k x = false := by
  rw [Ne, P_eq_NP_iff_exists_forall]
  push_neg
  simp only [ne_eq, Bool.not_eq_true]

/-- **Π₂ normal form over `ℕ`.** -/
theorem P_ne_NP_iff_forall_exists_nat :
    P_TM ≠ NP_TM ↔ ∀ a : ℕ, ∃ b : ℕ, Rnat a b = false := by
  rw [forall_exists_Rnat_iff]
  exact P_ne_NP_iff_forall_exists

/-- **Σ₂ normal form over `ℕ`.** -/
theorem P_eq_NP_iff_exists_forall_nat :
    P_TM = NP_TM ↔ ∃ a : ℕ, ∀ b : ℕ, Rnat a b = true := by
  have h := not_congr P_ne_NP_iff_forall_exists_nat
  rw [not_not] at h
  rw [h]
  push_neg
  simp only [ne_eq, Bool.not_eq_false]

/-- The repository's SAT lower-bound target in the same normal form. -/
theorem satLowerBound_iff_forall_exists :
    PVNP.CrossingSAT.SATLowerBound ↔ ∀ (c : List Bool) (k : ℕ), ∃ x, R c k x = false := by
  rw [PVNP.CookLevin.Gen.satLowerBound_iff_P_ne_NP]
  exact P_ne_NP_iff_forall_exists

/-! ## Frozen contracts for the classical definitions

Unfolded textbook statements of every definition the normal form quantifies over, checked by
`rfl`.  A later edit that changes the meaning of the single-tape semantics, of `P_TM`, of
`NP_TM` (witness bound, pairing) or of `SAT_dense` breaks these proofs (definition weakening
and model substitution, lean4-trojan-horse E07/E09).  The meaning of `SAT_dense` as CNF
satisfiability is `encDense_mem_SAT_iff` (`SATVerifier`); robustness of `P_TM` under the
multitape and WCC models is `MultiTape.P_multi_eq_P_TM` and `P_WCC_eq_P_TM`. -/

theorem shift_contract : Dir.L.shift = -1 ∧ Dir.S.shift = 0 ∧ Dir.R.shift = 1 :=
  ⟨rfl, rfl, rfl⟩

theorem step_contract (M : TM) (c : M.Cfg) :
    M.step c = (M.δ c.q (c.tape c.head)).map
      (fun t => ⟨t.1, Function.update c.tape c.head t.2.1, c.head + t.2.2.shift⟩) := rfl

theorem out_contract (M : TM) (x : List Bool) (s : ℕ) :
    M.out x s =
      answerOf (M.acc ((fun c => (M.step c).getD c)^[s]
          ⟨M.start, fun i => if 0 ≤ i ∧ i < x.length then M.inp (x.getD i.toNat false)
            else M.blank, 0⟩).q)
        (M.rej ((fun c => (M.step c).getD c)^[s]
          ⟨M.start, fun i => if 0 ≤ i ∧ i < x.length then M.inp (x.getD i.toNat false)
            else M.blank, 0⟩).q) := rfl

theorem answerOf_contract (a r : Bool) :
    answerOf a r = if a then some true else if r then some false else none := rfl

theorem P_TM_contract : P_TM = {L : Set (List Bool) | ∃ (M : TM) (p : Polynomial ℕ),
    ∀ x : List Bool, ∃ b : Bool,
      (∃ s ≤ p.eval x.length, M.out x s = some b ∧ ∀ s' < s, M.out x s' = none) ∧
      (b = true ↔ x ∈ L)} := rfl

theorem NP_TM_contract : NP_TM = {L : Set (List Bool) | ∃ V ∈ P_TM, ∃ q : Polynomial ℕ,
    ∀ x : List Bool, x ∈ L ↔ ∃ w : List Bool, w.length ≤ q.eval x.length ∧
      x.flatMap (fun b => [true, b]) ++ false :: w ∈ V} := rfl

theorem SAT_dense_contract :
    SAT_dense = {x : List Bool | ∃ w : List Bool, w.length ≤ x.length ∧ chkFrom w x 0 false true = true} :=
  rfl

theorem SATLowerBound_contract : PVNP.CrossingSAT.SATLowerBound ↔ SAT_dense ∉ P_TM := Iff.rfl

/-! ## Evaluation checks

`#guard` runs the compiled code; `decide` has the kernel reduce the definitions. -/

#guard satMem []
#guard !satMem [true]
#guard satMem [true, false, true]
#guard !satMem [false, true, true, true, false, true]
#guard R (encodeTable acceptAll) 2 [true, false, true]
#guard !R (encodeTable acceptAll) 2 [false, true, true, true, false, true]
#guard !R [true] 2 []
#guard !diagBool (pair (encodeTable acceptAll) [])
#guard !diagBool [true]

example : satMem [true, false, true] = true := by decide
example : satMem [false, true, true, true, false, true] = false := by decide
example : R (encodeTable acceptAll) 2 [true, false, true] = true := by decide
example : diagBool (pair (encodeTable acceptAll) []) = false := by decide

end PVNP.WellPosed
