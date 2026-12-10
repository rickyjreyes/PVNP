# Phase XXXIV: I-2, I-16 and I-32 — exact statements, new theorems about the mechanisms, and the one remaining lemma

10 December 2026. Lean modules: `lean/PVNP/InterferenceOrder.lean`, `lean/PVNP/CubeInterface.lean`
and `lean/PVNP/ObligationCore.lean`. Semantic audit: `lean/audit/semantic/`. Registry: C10.15
and C10.16 (new, refuted), C13.7 (new, proved).

**Outcome.** None of I-2, I-16 or I-32 is closed. Classical P versus NP is **not** resolved, and
registry C12 stays 0/1. This phase proves the following, kernel-checked with only `propext`,
`Classical.choice` and `Quot.sound`:

1. **The exact relationship** (`ObligationCore.obligations_core`). Each of I-2, I-16 and I-32 is
   equivalent to `P_TM ≠ NP_TM`, and therefore to each of the others and to the Π₂ sentence of
   Phase XXXIII. This holds for I-2 in reading C and for I-32 in the charged constant class. In
   the non-uniform class, I-32 is equivalent to `SAT_dense ∉ P/poly`, which implies I-16. The
   weakest sufficient statement among the three is I-16, which is `P_TM ≠ NP_TM` itself.
2. **The I-2 mechanism is refuted, and the refutation is sharp** (`InterferenceOrder`). Part I
   proposes to decide satisfiability by coherent superposition of clause fields with an
   interference or intensity readout. Such a device:
   * misclassifies an explicit Tseitin chain formula whenever its readout has degree below the
     number of chain links;
   * decides every chain formula when its readout has degree equal to that number, so the bound
     is exact;
   * needs `q^r · deg P ≥ m` after `r` rounds of degree-`q` nonlinear updates.

   The repository's own language `SAT_dense` has threshold degree at least `m` at length
   `6(m+1)²`.
3. **Neither invariant that Part I proposes as a source of hardness is a lower-bound
   property** (`CubeInterface`). The two invariants are interaction order (I-2) and the separator
   measure of the accepted region (I-32). `PARITY` is in `P_TM`, proved by an explicit compiled
   program, and it has the maximal value of both invariants at every length. So both invariants
   fail the usefulness condition of a natural property **unconditionally**, with no cryptographic
   assumption. The decider-independent cube reading of I-32 holds for `SAT_dense`
   unconditionally, with `c₀ = 1/2` and `γ = 1/3`. It holds for `PARITY` too, so it does not
   separate.

## 1. The three obligations, exactly

Part I is `pvnp/papers/part-i-curvature-bounded-wave-computation/main.tex`.

| | Manuscript statement (verbatim) | Formal reading | Lean |
|---|---|---|---|
| **I-2** | Conjecture "Symbolic Separation Program in Physical WCC" (lines 501–503): "Under one fixed preparation, verification and resource model, there exists a coherent target state in $NP_{\rm st}\setminus P_{\rm st}$." | Reading C: `∃ S, S ∈ NP_TM ∧ S ∉ P_TM`, as a construction model whose states are binary families. `Pst` is `{S \| ∃ m, polyTime m ∧ produces m S}` and equals `P_TM` (`familyModel_Pst`). `NPst` is the set of families with polynomial-size certificates and is `NP_TM` (by `rfl`). | `ObligationCore.I2 := (npFamilyModel.NPst \ npFamilyModel.Pst).Nonempty` |
| **I-16** | `conj:wcc_depth` (lines 1440–1445): "Every uniform deterministic discrete WCC machine deciding the 3-SAT language requires superpolynomial worst-case time on infinitely many input lengths." | `∀ A T, A.Decides SAT_dense T → ∀ p : ℕ[X], ∀ N, ∃ n ≥ N, p(n) < T(n)`. `A` is a radius-one synchronous cellular automaton on `ℤ` with a global accept/reject readout (`Discrete.WCC`). The 3-SAT language is read as `SAT_dense`; the 3-SAT instances are among its inputs (Phase XVIII). | `ObligationCore.I16 := WCCDepth SAT_dense` |
| **I-32** | `prop:locked-expander-full` (lines 2571–2577): "For every permitted decider and encoding of a hard-instance family, there is a worst-case input whose *required* field trajectory incurs separator measure at least $c_0 2^{\gamma n}$ with constants independent of the algorithm." | `∃ c₀ > 0, ∃ γ > 0, ∀ D, Decides D SAT_dense → ∀ N, ∃ x, N ≤ \|x\| ∧ ∃ t, c₀ 2^{γ\|x\|} ≤ sep(field of D on x at t)`. Here `sep` is the one-dimensional Hausdorff measure of the decision interface. | `ObligationCore.I32 κ β γ` (charged constant devices, polynomial-time encoders); `I32NU κ β γ` (encoders with polynomial-size circuits) |

**Quantifiers.** All three are of the form ∀ deciders ∃ a hard input. In I-16 that is i.o.
in the length. In I-32, `c₀` and `γ` come before the deciders. In I-2, the single
existential over families hides the same ∀∃ inside `S ∉ P_TM`. The
alternatives the repository already settled are:
* I-2, reading A (explicit states): false;
* I-2, reading B (unrestricted verification): vacuous, witnessed by a diagonal family
  (`NonconstructibleFamily`);
* I-32, the literal reading with the published locking lemmas: refuted
  (`LockedExpanderScope.lockedExpander_literal_false`).

*Remark (quantifier sharpness, not formalized).* The `i.o.` quantifier in I-16 cannot be
strengthened to "all sufficiently large lengths". `SAT_dense` has no members of length
`≢ 0 (mod 3)`: `chkFrom` reads three bits at a time and rejects a remainder of one or two bits.
So a machine can first compute `|x| mod 3`, which takes `O(|x|)` steps, and reject at once at
those lengths. At lengths `≡ 0 (mod 3)` it runs any decider, for example exhaustive search. Its
worst-case time is then linear at two thirds of all lengths, so the "all sufficiently large
lengths" version of I-16 is false, unconditionally. The `i.o.` form is therefore the right one,
and it is the form the Lean statement uses.

## 2. How the obligations relate

`ObligationCore.obligations_core (κ β γ)`, for every `κ β γ : ℝ`:

```
(I2 ↔ I16) ∧ (I16 ↔ P_TM ≠ NP_TM) ∧ (I32 κ β γ ↔ I16) ∧
(I32NU κ β γ ↔ SAT_dense ∉ P/poly) ∧ (I32NU κ β γ → I16) ∧
(I16 ↔ ∀ c k, ∃ x, R c k x = false)
```

It is assembled from these proved equivalences:
* `NonconstructibleFamily.npFamily_iff_wccDepth`;
* `DepthBarrier.wccDepth_SAT_iff`;
* `ExpanderInterface.expanderGrowth_SAT_iff`;
* `LockedExpanderScope.expanderGrowthNU_SAT_iff`;
* `TMCircuit.satLowerBound_of_not_Ppoly`;
* `CookLevin.Gen.satLowerBound_iff_P_ne_NP`;
* `WellPosed.P_ne_NP_iff_forall_exists`.

* **Equivalent, not independent.** The three obligations are one statement in three
  vocabularies. A proof of any one of them is a proof of `P_TM ≠ NP_TM`. A refutation of any one
  of them is a proof of `P_TM = NP_TM`. The exception is the non-uniform I-32, which is
  stronger: its refutation is only `SAT_dense ∈ P/poly`.
* **Weakest sufficient statement.** I-16, that is `P_TM ≠ NP_TM`. Anything that resolves
  P versus NP in the "≠" direction implies it, so no weaker statement suffices.
* **Open implication.** Whether `I16 → I32NU` is the open question whether `P ≠ NP` implies
  `NP ⊄ P/poly`.

## 3. New results

All declarations below are registered in `lean/audit/AxiomAudit.lean`, imported by
`lean/PVNP.lean`, built by the Lean workflow, and use no `sorry`.

### 3.1 Interaction order and the I-2 mechanism (`PVNP.InterferenceOrder`)

**Interaction order.** A real function on `{0,1}^ι` has order at most `k` (`OrderLE k`) if it
is a finite sum of functions each depending on at most `k` coordinates. Order is closed under
the following operations:
* sums, scalar multiples and negation, with the order unchanged;
* products, where orders add (`OrderLE.mul`);
* powers, where the order is multiplied by the exponent (`OrderLE.pow`);
* composition with maps whose output bits each read at most one input bit (`OrderLE.comp`);
* substitution into a real polynomial of total degree `d`, where the order is multiplied by `d`
  (`OrderLE.eval_mvPolynomial`).

| Declaration | Statement | Kind |
|---|---|---|
| `sgn_flip` | flipping one coordinate negates `sgn x = ∏ᵢ (-1)^{xᵢ}` (phase symmetry) | identity |
| `sum_sgn_mul_eq_zero` | `k < \|ι\| → OrderLE k g → Σₓ sgn x · g x = 0` | orthogonality |
| `not_threshold` | `k < \|ι\| → OrderLE k g → ¬ ∀ x, (sgn x = 1 ↔ θ < g x)` | **unconditional** |
| `sat_chain_iff_sgn` | the Tseitin chain `chain m x` (variables `0…m`, `2m+2` clauses of at most two literals) is satisfiable iff `sgn x = 1` | exact |
| `chain_no_threshold` | if `x ↦ R(chain m x)` has order `k < m`, the threshold `θ < R` misclassifies some chain formula | **unconditional** |
| `WaveDevice.fails`, `WaveDevice.not_decides` | a coherent clause-superposition device misclassifies a chain formula over `m+1` variables whenever its readout polynomial has degree `< m`, so no such device decides satisfiability. The device has arbitrary clause fields `prep p C ∈ ℂ^M`, arbitrary linear evolution `U` and an arbitrary real polynomial readout in the quadratures | **unconditional** |
| `WaveDevice.quadratic_fails` | intensity, interference and phase-gradient readouts (degree 2) already fail on four variables | **unconditional** |
| `chainDevice_decides` | a device of readout degree `m` decides every chain formula over `m+1` variables | tightness |
| `NonlinearDevice.fails` | after `r` rounds of degree-`q` polynomial updates and a degree-`d` readout, a chain formula is misclassified once `q^r d < m`. One explicit Euler step of the frozen equation has `q = 5`, so deciding all chain formulas needs `r ≥ log₅(m/d)` | **unconditional** |
| `SAT_dense_no_threshold` | the slice of `SAT_dense` at length `N = 6(m+1)²` is not a threshold of any real function of order `< m` in its `N` bits | **unconditional** |

The phenomenon underneath is the Minsky–Papert theorem: parity has threshold degree `n`. What
is new here is its exact application to the Part I device class:
* the clause-superposition device is an order-1 map from the chain bits to the field;
* the chain family turns the parity bound into a satisfiability bound;
* the degree bound is exact (`chainDevice_decides`);
* it carries over to nonlinear rounds and to the bit-level language `SAT_dense`.

### 3.2 Both invariants are maximized by a language in `P_TM` (`PVNP.CubeInterface`)

| Declaration | Statement | Kind |
|---|---|---|
| `PARITY_mem_P_TM` | `PARITY ∈ P_TM`, by a 4-register loop program of cost `8n² + 12n + 6`, compiled to a single-tape TM | **unconditional** |
| `PARITY_no_threshold`, `order_lower_bound_in_P` | a language in `P_TM` has maximal threshold degree `n` at every length | **unconditional** |
| `orderAtLeast_not_useful` | for every `d(n) ≤ n`, "threshold degree ≥ d(n)" is not useful against `P/poly` | **unconditional** |
| `PARITY_interface` | `B→(slice PARITY n) = n 2ⁿ`, the maximum | exact |
| `directed_add_twist` | parity duality `B→(f) + B→(f ⊕ PARITY) = n 2ⁿ` (in normalized form, total influence `I(f ⊕ χ) = n − I(f)`) | identity |
| `bigInterface_large` | `B→(f) ≥ 2ⁿ` holds for at least a `2^{-n}` fraction of all `f` on `n ≥ 2` bits, which is largeness with `c = 1`. The proof shows at least half: `f ↦ f ⊕ PARITY` maps the complement injectively into the property. | **unconditional** |
| `bigInterface_not_useful` | the property `B→(f) ≥ 2ⁿ` is not useful against `P/poly` | **unconditional** |
| `cubeGrowth_SAT_dense` | the cube reading of I-32 holds for `SAT_dense` with `c₀ = 1/2`, `γ = 1/3`: at length `3(k+1)`, `2^k` satisfiable words `wordOf (false :: q)` each become unsatisfiable when the first bit is flipped | **unconditional** |
| `cubeGrowth_not_separating` | the cube reading also holds for `PARITY ∈ P_TM` | **unconditional** |

The constructivity condition of a natural property (a `2^{O(n)}`-size circuit that computes the
property from a truth table) is not formalized. It is not needed: usefulness fails outright.

### 3.3 The relationship (`PVNP.ObligationCore`)

`obligations_core`, §2. This module proves no obligation. It fixes the formal statements `I2`,
`I16`, `I32` and `I32NU` and collects the proved equivalences.

## 4. Approaches and their exact obstructions

Each approach was carried out on the mathematics before any Lean was written. Each entry records
the point where it stops. Entries 1 and 2 are new in this phase and formalized. Entries 3–8 were
checked against results already in the repository and are not repeated beyond their stopping
point.

| # | Approach | Target | What is proved | Exact obstruction |
|---|---|---|---|---|
| 1 | Interference order: bound the order a wave readout needs | I-2 | §3.1: bounded-order readouts fail, exactly | Order is not a complexity measure: `PARITY ∈ P_TM` has maximal order (`order_lower_bound_in_P`). A high-order process is ordinary computation, so the bound says *where* the computation must happen, not how long it takes. |
| 2 | Separator measure in the cube | I-32 | §3.2: the cube reading holds for `SAT_dense`; the property is large | Not useful: `PARITY ∈ P_TM` has the maximal measure (`bigInterface_not_useful`, `cubeGrowth_not_separating`). Device readings: constant devices carry no interface (`ExpanderInterface.sep_const`), so the device reading is exactly `SAT_dense ∉ P_TM`. |
| 3 | Depth: causal cone of the radius-one WCC | I-16 | At time `T` every cell depends on a window of `2T+1` input cells. The readout accepts when some cell accepts, so an accepting cell's window certifies membership. A language whose membership certificates have linear size therefore needs `T = Ω(n)`. | Linear only. The other route goes through one-tape machines, which simulate a WCC in time `O(T(n+T))`. Through that simulation, a superlinear WCC bound for SAT needs a super-quadratic one-tape bound. Crossing sequences cap at quadratic one-tape bounds: at most `N` bits cross each of the `N+1` cuts (Phase VIII). |
| 4 | Contradiction from `P_TM = NP_TM` | I-16 | under `P_TM = NP_TM`, SAT search is in polynomial time (`SATDecideNative`) and Kannan's theorem gives `P ⊄ SIZE(n^k)` for each fixed `k` | No contradiction: every derived consequence is consistent with known results. Any contradiction must be non-relativizing, since some oracle collapses `P` and `NP` (`Relativization.relativization_barrier`). |
| 5 | Time-bounded diagonalization | I-16 | `hierDiag ∉ P_TM` (Phase XXXIII) | `hierDiag ∈ NP_TM` is open, and the argument relativizes (C10.12) |
| 6 | Circuit lower bounds via combinatorial invariants | I-32 (NU) | entries 1–2: both manuscript invariants fail usefulness | the natural-proofs barrier (C10.13) is not even reached; a useful property would have to fail on `PARITY` and every other `P_TM` language |
| 7 | Arithmetization | I-16 | Π₂ normal form (Phase XXXIII) | algebrizes (C10.14); gives the form of the question, not its truth value |
| 8 | Quantifier strengthening | I-16 | the a.e. version is false (§1 remark, not formalized) | the i.o. form is already the weakest sufficient form |

**Barrier tests.**
* *Natural proofs.* Entries 1, 2 and 6 were tested against the natural-proofs criteria
  (`NaturalProofsBarrier`). Both manuscript invariants are large, and both fail usefulness
  without any cryptographic premise. So the barrier's exponential-security premise is never
  invoked.
* *Relativization and algebrization.* The device-level theorems of §3.1 concern one explicit
  model. They neither relativize nor algebrize in any meaningful sense, and they carry no
  class-level information.
* *No non-relativizing, non-algebrizing technique* was found that lower-bounds a computation of
  unbounded interaction order. Entries 1–3 show that the wave framework's invariants (order,
  separator measure, causal cone) all reduce to such a computation, which is unrestricted
  polynomial-time computation.

## 5. Per-obligation report

### I-2

* **Statement.** §1: `I2 := (npFamilyModel.NPst \ npFamilyModel.Pst).Nonempty`.
* **New results.**
  * No coherent clause-superposition device decides satisfiability (`WaveDevice.not_decides`).
  * The degree threshold for chain formulas is exactly `m` (`WaveDevice.fails`,
    `chainDevice_decides`).
  * The round bound for nonlinear dynamics (`NonlinearDevice.fails`).
  * `SAT_dense` has threshold degree at least `√(N/6) − 1` (`SAT_dense_no_threshold`).
  * The order invariant is not useful (`orderAtLeast_not_useful`, `order_lower_bound_in_P`).
* **Proof, counterexample or unresolved lemma.**
  * *Counterexample to the mechanism.* For every device, an explicit chain formula is
    misclassified.
  * *The obligation itself.* Unresolved. Its precise remaining lemma is `SAT_dense ∉ P_TM`,
    since `SAT_dense ∈ NPst \ Pst ↔ P_TM ≠ NP_TM` (`npFamily_SAT_iff`).
* **Relation to classical P versus NP.** `I2 ↔ P_TM ≠ NP_TM`.
* **Lean and audit.**
  * Kernel-checked with standard axioms.
  * Contracts: `sat_chain_iff_sgn`, `chain_no_threshold`, `WaveDevice.not_decides`,
    `SAT_dense_no_threshold`, `order_lower_bound_in_P`.
  * No hard finding on any `PVNP` declaration (§6).
* **Remaining obstruction.** A lower bound on interaction order is not a lower bound on time.
  The computation that a high-order readout needs is general computation.

### I-16

* **Statement.** §1: `I16 := WCCDepth SAT_dense`.
* **New results.**
  * I-16 is equivalent to I-2, to the constant-class I-32 and to the Π₂ sentence, and it is the
    weakest of the three obligations (`obligations_core`).
  * The `i.o.` quantifier is sharp (§1 remark, not formalized).
* **Proof, counterexample or unresolved lemma.** Unresolved. The remaining lemma is
  `SAT_dense ∉ P_WCC`, which is `SAT_dense ∉ P_TM`, or equivalently
  `∀ c k, ∃ x, R c k x = false`.
* **Relation to classical P versus NP.** `I16 ↔ P_TM ≠ NP_TM`, and this is the classical
  statement: the WCC classes equal the TM classes (`Discrete.P_WCC_eq_P_TM`).
* **Lean and audit.** `obligations_core` is kernel-checked and its contract is definitionally
  equal to its independent statement.
* **Remaining obstruction.** The causal cone gives linear bounds. Crossing sequences give at most
  quadratic one-tape bounds, which through the one-tape simulation give no superlinear WCC bound.
  Diagonalization relativizes. There is no unconditional superpolynomial lower bound for any
  `NP_TM` language against `P_TM`.

### I-32

* **Statement.** §1: `I32 κ β γ` (constant class) and `I32NU κ β γ` (non-uniform).
* **New results.**
  * The decider-independent cube reading holds for `SAT_dense` with `c₀ = 1/2`, `γ = 1/3`
    (`cubeGrowth_SAT_dense`), and it holds for `PARITY ∈ P_TM` (`cubeGrowth_not_separating`).
  * The property `B→ ≥ 2ⁿ` is large (`bigInterface_large`) and not useful
    (`bigInterface_not_useful`).
  * Parity duality (`directed_add_twist`).
* **Proof, counterexample or unresolved lemma.**
  * *The cube reading.* Proved, but it does not separate.
  * *The constant-class reading.* Unresolved; its lemma is `SAT_dense ∉ P_TM`.
  * *The non-uniform reading.* Unresolved; its lemma is `SAT_dense ∉ P/poly`.
* **Relation to classical P versus NP.**
  * `I32 ↔ P_TM ≠ NP_TM`.
  * `I32NU ↔ SAT_dense ∉ P/poly`, which implies `P_TM ≠ NP_TM`.
* **Lean and audit.** Kernel-checked; the contracts are `bigInterface_large`,
  `bigInterface_not_useful`, `cubeGrowth_SAT_dense`, `cubeGrowth_not_separating` and
  `obligations_core`.
* **Remaining obstruction.**
  * Separator measure is a property of the accepted region, and polynomial-time languages
    maximize it.
  * As a property of the required device trajectory, it is zero for the constant devices that
    decide every `P_TM` language. So the trajectory reading reduces exactly to the time lower
    bound.

## 6. Semantic audit (lean4-trojan-horse methodology)

The driver `lean/audit/semantic/SemanticAudit.lean` (Phase XXXIII) now checks 19 independent
statement contracts and traverses the closure of 50 terminal roots, up from 7 and 29. The 21
new roots are:
* this phase's terminal theorems;
* `NonconstructibleFamily.npFamily_iff_wccDepth` and `ExpanderInterface.expanderGrowth_SAT_iff`,
  which `obligations_core` uses.

The 12 new contracts state their theorems with every repository definition unfolded. Examples:
* satisfiability is stated as `∃ a, evalFormula a F = true`;
* `sgn` is stated as the product `∏ i, if x i then -1 else 1`;
* `OrderLE` is stated as an explicit list of `(Finset, function)` pairs with a dependence
  condition;
* the separator measure is stated as a sum of cardinalities of filtered flip sets.

A changed quantifier, bound or definition therefore fails the check. Two deliberately wrong
contracts were checked locally and rejected with "Independent contract mismatch":
* `k ≤ m` in place of `k < m` in `chain_no_threshold`;
* `par x = false` in `PARITY_mem_P_TM`.

**Results.** These are from a local run on this branch, in 11 min 45 s. `summarize.py` exits 0.

* **Coverage.** 53,572 declarations, none missing, unsafe or partial.
* **Axioms.** Every root reaches only `propext`, `Classical.choice` and `Quot.sound`, or a subset.
* **Contracts.** All 19 are definitionally equal to their independent statements.
* **Hard rules** (`trivial_conclusion`, `empty_or_false_premise`, `conclusion_present_as_premise`):
  the same 128 candidates as in Phase XXXIII (82, 38 and 8), on 122 distinct declarations. All of
  them are Lean core and Mathlib declarations that are trivial by design, such as `trivial`,
  `Set.mem_univ` and `Submonoid.instTop._proof_1`. **None is on a `PVNP` declaration.**
* **Completeness.** The `premises` and `type` phases completed for every declaration. 36 value
  phases completed on the retry. The same 19 value phases as in Phase XXXIII exhausted both
  budgets; none of them is in the three new modules.
* **Lambda-rule candidates on new declarations.** There are 17 findings in 12 declarations, each
  read in context:
  * *In a theorem statement (1 finding).* In `sgn_false`, the lambda `fun _ => false` is the
    all-false assignment. It is concrete data, not an instantiated hypothesis.
  * *In definition bodies (5 findings, 3 definitions).* The base cases `par [] = false` and
    `pre x 0 = false`, and the padding branch of `xN`. None of these definitions is constant.
  * *In proof terms (11 findings, 9 theorems).* A proof cannot change what its theorem states.

  Two further proof-term findings appear because the new roots now reach existing declarations:
  `ExpanderInterface.expanderGrowth_const_iff` and `NaturalProofs.not_Ppoly_of_natural`. The
  `PVNP` total is 267, against 248 before: 264 lambda findings and the same 3 predicate findings
  (`ControlledSAT.bFalse`, `ControlledSAT.bTrue`, `SweepReg.pT`).

**What the audit does not show.** The contracts pin the 19 contracted statements. The meaning of
the remaining definitions, in particular whether `WaveDevice` and `NonlinearDevice` capture the
manuscript's ψ-SAT device, is a reading. Here is that reading:
* `WaveDevice` is the most general linear version: arbitrary clause fields, arbitrary linear
  evolution and an arbitrary polynomial readout.
* `NonlinearDevice` adds any number of rounds of polynomial updates.
* A device outside both, for example one whose number of rounds grows with the input, is not
  covered.
* Such a device has unbounded interaction order. By §3.2, interaction order then implies no time
  bound.

## 7. Registry and inventory

* **C10.15 (new, refuted).** Bounded interaction order as a source of hardness.
* **C10.16 (new, refuted).** The cube separator measure as a source of hardness.
* **C13.7 (new, proved).** The exact relationship (`obligations_core`).
* **Progress bars.** C10 is at 12/16, C13 at 4/7, and C12 stays 0/1.
* **Inventory.** I-2, I-16 and I-32 stay **Open**, with dated notes added; the status counts do
  not change.

## 8. The exact remaining mathematical gap

Exactly one statement remains, unchanged from Phase XXXIII:

> `SAT_dense ∉ P_TM`; equivalently `P_TM ≠ NP_TM`; equivalently `∀ c k, ∃ x, R c k x = false`.

I-2, I-16 and I-32 (constant class) are each this statement (`obligations_core`). The
non-uniform I-32 is the stronger `SAT_dense ∉ P/poly`.

This phase removes two candidate routes to that statement:
* **Interaction order and the separator measure** are maximized by `PARITY ∈ P_TM`. A proof must
  therefore use a property that separates `SAT_dense` from *every* polynomial-time language.
  `PARITY` is one of them, as are the chain-formula deciders.
* **The I-2 wave mechanism.** To decide satisfiability, a device must carry out
  unbounded-order processing, and that is ordinary computation.

A proof of the remaining statement must:
* not relativize;
* not algebrize;
* if it goes through a constructive, large property of truth tables, defeat the
  exponential-security premise of the natural-proofs barrier.

## 9. Verification

Local, with Lean 4.23.0 and Mathlib v4.23.0, on the Lean tree of this branch:
* `lake build PVNP` passed (7,508 jobs). The three modules use no `sorry`, `admit`,
  `native_decide`, `implemented_by`, `extern` or custom axiom. Each compiles with no warning.
* The transitive axiom audit (`audit/check_axioms.py`) passed for all 3,519 registered
  declarations, 33 of them new. Each uses only `propext`, `Classical.choice` and `Quot.sound`, or
  a subset, and no `sorryAx` occurs.
* The semantic audit passed (`summarize.py` exits 0), with the results in §6. One module
  docstring was corrected after both audit runs, and the module was rebuilt.
* Python:
  - `pytest pvnp/tests` passed (100 tests, 1,028 subtests);
  - `progress.py --check` passed, and so did `test_phase_xxxi_progress.py`, which now also checks
    the new registry entries;
  - the release-staging test and the public-release-docs and manuscript-alignment checks passed;
  - the public-release scanner found no matches.
* Dashboard: `build.js --check` is up to date, and `check.js` passes (91 claims: 79 Exact, 3
  Restricted, 5 Refuted, 3 Open, 1 Interpretive). `results.json` registers three supporting
  results of this phase. `check.js` also asserts that I-2, I-16 and I-32 stay Open.

At the pull-request head, the hosted Lean workflow builds the modules, audits all registered
declarations, runs the semantic audit with its 19 contracts and checks the registry.
