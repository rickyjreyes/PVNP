# Phase XXXIII: well-posedness of the classical question, a diagonal lower bound, and the exact remaining gap

9 December 2026. Lean module: `lean/PVNP/WellPosedness.lean` (namespace `PVNP.WellPosed`).
Semantic audit: `lean/audit/semantic/`. Registry: category C13 (new), C10.10–C10.14.

**Outcome.** Classical P versus NP is **not** resolved, and nothing in this phase is progress
toward resolving it (registry C12 stays 0/1). This phase proves, kernel-checked with only
`propext`, `Classical.choice` and `Quot.sound`, that the question as formalized in this
repository is mathematically well posed. It is equivalent to an arithmetical Π₂ sentence with
an explicit total matrix, and its defining notions unfold to their textbook statements. The
phase also proves one unconditional super-polynomial time lower bound, for an explicit
computable diagonal language rather than SAT. It then states exactly where every route in the
repository stops.

## 1. Results

| Declaration | Statement | Kind |
|---|---|---|
| `SAT_dense_mem_P_TM_iff_exists_forall` | `SAT_dense ∈ P_TM ↔ ∃ c k, ∀ x, R c k x = true` | equivalence |
| `P_eq_NP_iff_exists_forall` | `P_TM = NP_TM ↔ ∃ c k, ∀ x, R c k x = true` (Σ₂) | equivalence |
| `P_ne_NP_iff_forall_exists` | `P_TM ≠ NP_TM ↔ ∀ c k, ∃ x, R c k x = false` (Π₂) | equivalence |
| `P_ne_NP_iff_forall_exists_nat`, `P_eq_NP_iff_exists_forall_nat` | the same with both quantifier blocks over `ℕ` (`Rnat`) | equivalence |
| `satLowerBound_iff_forall_exists` | `SATLowerBound ↔ ∀ c k, ∃ x, R c k x = false` | equivalence |
| `R_nonconstant` | `R` holds at some arguments and fails at others | non-vacuity |
| `P_TM_contract`, `NP_TM_contract`, `step_contract`, `out_contract`, `answerOf_contract`, `shift_contract`, `SAT_dense_contract`, `SATLowerBound_contract` | the definitions unfold by `rfl` to their textbook statements | frozen contracts |
| `hierDiag_not_decided_within` | no single-tape TM decides `hierDiag` within any bound that is eventually `≤ (n+2)^n` | **unconditional** lower bound |
| `hierDiag_not_mem_P_TM` | `hierDiag ∉ P_TM` | **unconditional** |
| `P_ne_NP_of_hierDiag_mem_NP_TM` | `hierDiag ∈ NP_TM → P_TM ≠ NP_TM` | **conditional**; the premise is open |

All are in `PVNP.WellPosed`, registered in `lean/audit/AxiomAudit.lean`, imported by
`lean/PVNP.lean` and built by the Lean workflow.

## 2. The normal form

**Matrix.** `R c k x : Bool` does the following.

1. Decode the bit string `c` with the strict parser `decodeTable` (malformed or noncanonical
   codes give `false`).
2. Run the table machine `TM.ofTable t` on `x` and take its first answer among the steps
   `0, …, (|x|+2)^k`. This is `firstWithin`, a forward scan with early exit.
3. Compare that answer with `satMem x`. `satMem` tries every witness `w` with `|w| ≤ |x|`
   against the specification checker `chkFrom`.

The supporting lemmas are:

* `satMem_iff : satMem x = true ↔ x ∈ SAT_dense`;
* `firstWithin_eq_some_iff : firstWithin out T = some b ↔ FirstAnswer out T b`;
* `agrees_iff_decidesAt`: the per-input check is exactly `DecidesAt` at budget `(|x|+2)^k`;
* `forall_R_iff`: `∀ x, R c k x` holds iff `c` decodes to a table that decides `SAT_dense`
  within `(n+2)^k`.

**Theorem.** `SAT_dense ∈ P_TM ↔ ∃ c k, ∀ x, R c k x = true`.

*Proof.*
(→) A decider `M` with bound `p` is replaced by its table `t = M.toTable`, which has the same
output stream (`P_TM_eq_tables`, from `normalize_out`). Put `c = encodeTable t` and
`k = p(1) + deg p`. The domination lemma `eval_le_pow_add_two` gives
`p(n) = Σ aᵢ nⁱ ≤ p(1)·(n+1)^{deg p} ≤ 2^{p(1)}(n+2)^{deg p} ≤ (n+2)^{p(1)+deg p}`.
A first answer within `p(n)` is then also the first answer within `(n+2)^k`.
(←) The decoded table decides `SAT_dense` within the polynomial `(X + 2)^k`. ∎

With the uniform Cook–Levin theorem `SAT_mem_P_TM_iff` (`CookLevinUniform`), this gives the
Σ₂ form of `P_TM = NP_TM` and the Π₂ form of `P_TM ≠ NP_TM`. Over `ℕ`, `a` codes the pair
(machine code, exponent) through `Nat.pair` and the standard `Encodable (List Bool)`, and `b`
codes the input. A number `a` that does not decode is refuted outright, and a number `b` that
does not decode is never a counterexample (`forall_exists_Rnat_iff`).

**What "explicit" means.**
* `R`, `Rnat`, `satMem`, `firstWithin` and `diagBool` are ordinary definitions, not
  `noncomputable`, built by structural recursion and bounded iteration.
* The `#guard` checks at the end of the module run the compiled code during the build. For
  example, `satMem` accepts the code of the clause `(x₀)` and rejects that of `(¬x₀) ∧ (x₀)`.
* The `decide` examples have the kernel reduce the same definitions on concrete inputs.
* `#print axioms R` lists `Classical.choice` nonetheless. It enters only through erased proof
  fields: the round-trip laws bundled in `Codec`, and the `Fintype` instance proofs used by
  `TM.ofTable`. The parser `Codec.decodeAll` and `satMem` are axiom-free, and the compiler
  accepts all of these definitions as computable.
* **Not formalized:** that `R` is primitive recursive in Mathlib's `Primrec` sense. The Π₂
  classification is the standard meta-level reading of a total explicit function (registry
  C13.5, open). A proof needs a finite-tape re-implementation of the machine semantics and
  its equivalence with `TM.step`, since a configuration holds its tape as a function
  `ℤ → Γ`, which has no `Primcodable` instance.

## 3. Is the classical formulation ill-posed?

No. Five notions are often run together. Only the first would make the question ill posed,
and it is excluded here.

1. **Definitional inconsistency or degeneracy.** This would mean the definitions fail to fix a
   proposition, make it true or false by definition, or make it depend on arbitrary choices.
   It is excluded inside the repository's model:
   * The frozen contracts show that `P_TM`, `NP_TM`, the single-tape step and output semantics
     and `SAT_dense` are literally the textbook definitions.
   * `encDense_mem_SAT_iff` ties `SAT_dense` to CNF satisfiability.
   * The question is a Π₂ sentence whose matrix is total and non-constant.
   * Neither class is degenerate. `P_TM ⊆ NP_TM` holds, `SAT_dense ∈ NP_TM`, and
     `hierDiag ∉ P_TM` shows `P_TM` is not the class of all decidable languages.
   * The class is model-robust within the polynomially equivalent family: multitape machines
     (`MultiTape.P_multi_eq_P_TM`), WCC and WCCD automata (`P_WCC_eq_P_TM`, `P_WCCD_eq_P_TM`)
     and flat table machines (`P_TM_eq_tables`).
2. **Independence from a theory.** A Π₂ sentence may be unprovable and irrefutable in a
   particular consistent theory. That is a property of the theory, not of the question. Its
   truth value in the standard model `ℕ` is still determined.
   * Arithmetical sentences are absolute between transitive models of ZF, so forcing cannot
     change the answer.
   * No independence of P versus NP from ZFC or PA is known.
   * Unlike a Π₁ sentence, a Π₂ sentence's independence from a sound theory does not by
     itself decide its truth value.
3. **Undecidability.** Whether a given machine runs in polynomial time is undecidable. That
   concerns classifying individual machines. P versus NP is one sentence, and for one sentence
   "undecidable" can only mean independent of a theory, which is item 2.
4. **Model-dependent separation.** Relative to suitable oracles the relativized classes
   separate or collapse: registry C10.12 is the query-model form, and C10.1 (oracle Turing
   machines) stays analyzed. Restricted physical devices form a strict subclass of `P_TM`
   (`Ev.restricted_ssubset_P_TM`, C8.5).
   * These show that the relativized and restricted questions have different answers.
   * They do not show that the unrelativized classical question lacks one.
   * A restricted-device separation is not classical P versus NP.
5. **Limits of proof techniques.** Relativization, natural proofs (conditional on exponential
   security: C10.13 is the kernel-checked implication) and algebrization (C10.14, query form)
   exclude classes of proofs. They are statements about proofs, not about the truth of the
   sentence.

## 4. An unconditional lower bound, and where it stops

`unpairBits` inverts `pair` (`unpairBits_pair`).

**Definition.** On input `y`, `diagBool y` decodes the first component of `y` as a table `t`.
It returns `true` exactly when `t`'s first answer on `y` within `(|y|+2)^{|y|}` steps is not
*accept*. Malformed codes give `false`. `hierDiag = {y | diagBool y = true}`, and `diagBool`
is a total, compiled, evaluated function.

**Theorem** (`hierDiag_not_decided_within`). Suppose a single-tape machine `M` and a bound
`T` satisfy `T(n) ≤ (n+2)^n` for all `n ≥ N`. Then `M` does not decide `hierDiag` within `T`.

*Proof.*
1. Replace `M` by its table `t` and put `c = encodeTable t`.
2. Pad: `y = pair c 0^m` with `|y| = max(N, 2|c|+1)`, so `y` names `t`.
3. Correctness gives a first answer `b` within `T(|y|) ≤ (|y|+2)^{|y|}`, with
   `b = true ↔ y ∈ hierDiag`.
4. Monotonicity makes `b` the scanned answer, so by definition `y ∈ hierDiag ↔ b = false`.
5. The two equivalences contradict each other. ∎

`hierDiag_not_mem_P_TM` follows because every polynomial is eventually below `(n+2)^n`.

This strengthens `PhysicalDiagonal.diagonal_not_mem_P_TM`. Its diagonal uses unbounded first
acceptance and is not shown to be decidable, whereas `hierDiag` has an explicit computable
characteristic function and is excluded from a time class far larger than `P_TM`.

**Where it stops.** The argument is a diagonalization, so it relativizes (C10.12). It would
give `P_TM ≠ NP_TM` if the diagonal lay in `NP_TM` (`P_ne_NP_of_hierDiag_mem_NP_TM`); this is
a sufficient premise, not an equivalent one. That premise is open, and it already implies the
separation. No relativizing argument can establish it: relative to an oracle that collapses
`P` and `NP`, the relativized diagonal is outside `P` and hence outside `NP`. The upper half of
the time hierarchy, a universal simulator that places `hierDiag` in an explicit time class, is
not formalized (C13.4, open). It would need a sweep program that reads the table code from a
track and looks up each transition by binary comparison. That is engineering on the existing
`Sweep`/`SweepArith` infrastructure, and it does not bear on C12.

## 5. Independent strategies and their exact failure points

| Strategy | What is proved | Exact failure point |
|---|---|---|
| Time-bounded diagonalization (this phase) | `hierDiag ∉ P_TM`, unconditionally | needs `hierDiag ∈ NP_TM`; relativizes (C10.12) |
| Arithmetization (this phase) | Π₂ normal form, well-posedness | gives the form of the question, not its truth value |
| Crossing sequences (Phase VIII) | `Ω(N²/(log N·log|Λ|))` for single-tape SAT deciders; `sat_not_linear_time` | the count yields at most quadratic bounds (at most `N` bits must cross each of `N+1` cuts); both hard families are in `P_TM`; single-tape and multitape time differ polynomially (`MultiTape`), so no super-polynomial bound can come from it |
| Invariants (`InvariantRegression`) | the program is sound; the exact invariant (circuit complexity) gives the target | the last property on admissible families is exactly `SAT_dense ∉ P/poly`, which is stronger than the target; three candidate invariants are refuted |
| Search versus decision (C10.11) | native search-to-decision both ways | the search reading is exactly `P_TM ≠ NP_TM` |
| Physical devices (C7, C8) | `restricted ⊆ P_TM`, strictly; `P_ctrl = P_TM` | the device classes are polynomially equivalent to TMs or contained in `P_TM`, so a device lower bound is at least as hard as the classical one; restricted-device separations are not classical |
| Natural, relativizing, algebrizing arguments (C10.12–C10.14) | query-model and conditional cores | they exclude whole proof classes; no positive route |

## 6. Semantic audit (lean4-trojan-horse methodology)

The inspector from `rickyjreyes/lean4-trojan-horse` at `827819b` is copied verbatim into
`lean/audit/semantic/SemanticAudit.lean`; only the `import Lean` line moves to the top. It
does not depend on this repository. The driver does two things:

* It checks seven independent statement contracts with `#trojan_contract`, failing on any
  mismatch. These catch quantifier drift (E08) on the terminal statements.
* It traverses the union of the transitive closures of 29 terminal roots: the classical core
  and model robustness, this phase's theorems, the manuscript readings of I-2, I-16 and I-32,
  the physical evaluator, embedding and detector transfer, and the barrier cores.

**A bounded traversal.** The inspector's own command, `#trojan_audit`, could not be used on this
bundle, for two reasons that do not concern its checks.
* *Output.* It prints every event with `IO.println`. The elaborator captures a command's
  standard output and reports it as one message when the command ends. A run of
  `#trojan_audit auditRoots` produced no output in 13 minutes. A later captured run was
  inspected with `gdb`: its traversal had finished, and the main thread was still formatting
  the tens of megabytes of captured output as one message (`Lean.Language.reportMessages`)
  15 minutes in.
* *Resources.* It normalizes with `whnf` at transparency `.all`, which also unfolds theorem
  proofs, with no bound. Under a finite `maxHeartbeats` its `try … catch` does not catch the
  heartbeat exception, a runtime exception in Lean 4.23, so the whole command would abort.

The driver therefore adds `#trojan_audit_bounded`. It keeps the same breadth-first traversal and
the same events, and it calls the inspector's per-declaration checks unchanged:
* `inspectTheorem` holds the hard rules;
* `inspectExpr` checks the lambda rules on the type and value;
* `inspectPredicate` checks definitions after unfolding.

Three things differ:
* standard output is redirected, for the traversal, to a file (`SEMANTIC_AUDIT_LOG`) flushed
  after every declaration;
* the checks run in three phases (`premises`, `type`, `value`), each with a fresh budget of
  20,000 thousand heartbeats. The Meta state is restored after each phase, and a phase's events
  are written only if the phase completes;
* a phase that exhausts its budget is retried once under 200,000 thousand heartbeats. A phase
  that fails both attempts is recorded as an `analysis_error` event naming the phase, and the
  traversal continues. Unknown is not zero: these are counted per root.

Heartbeats count allocations rather than time, so the outcome does not depend on the speed of
the machine. The Lean workflow runs the audit after the axiom audit.

`summarize.py` reports, per root, the transitive dependencies, axioms, unknown phases and
candidate findings. It fails on any of the following:
* non-standard axioms;
* missing, unsafe or partial dependencies;
* unfinished audits, an absent contract check, or a contract mismatch;
* unadjudicated hard findings (`trivial_conclusion`, `empty_or_false_premise`,
  `conclusion_present_as_premise`) on `PVNP` declarations;
* an unknown `premises` phase on a `PVNP` theorem.

**Results.** These are from a local run on this branch: 11 minutes, peak memory 8.4 GB. The
Lean workflow runs the same step at the pull-request head, and `summarize.py` exits 0.

* **Coverage.** 53,270 declarations are visited: the union of the closures of the 29 roots,
  together with the bundle's own instance arguments and auxiliary proofs. None is missing,
  unsafe or partial.
* **Axioms.** Every root reaches only `propext`, `Classical.choice` and `Quot.sound`;
  `encDense_mem_SAT_iff` reaches only the last two.
* **Contracts.** All 7 are definitionally equal to their independent statements.
* **Hard rules.** There are 128 candidates: 82 `conclusion_present_as_premise`, 38
  `trivial_conclusion` and 8 `empty_or_false_premise`. All are on Lean core and Mathlib
  declarations that are trivial by design: `trivial`, `Set.mem_univ`, `Set.Subset.refl`,
  `not_false`, `Set.empty_subset`, and instance fields such as `Submonoid.instTop._proof_1`.
  **None is on a `PVNP` declaration**, so nothing needed adjudication and `ADJUDICATED` is
  empty.
* **Completeness.** The `premises` and `type` phases completed for every declaration. The hard
  rules and the lambda rules on statements were therefore evaluated everywhere.
  * 36 value phases exhausted the first budget and completed on the retry.
  * 19 value phases, all of `PVNP` theorems, exhausted both budgets:
    - the evaluator (`SweepReg.Ev`): `ldBody_frame'`, `lprod_cost`, `pre_stA`, `run_mloop`,
      `run_rloop`, `s1_vals`, `st1_vals`, `st4_vals`;
    - `Eval.quin_congr` and `Eval.quin_scale`;
    - `PublishedWCCDepth`: `W_SAT_accepting_long`, `W_SAT_answer`, `W_SAT_decides`;
    - `TorusGalerkin`: `U_galerkin`, `clipped_eq_galerkin`;
    - `Analytic.lift_galerkin_err`, `GalerkinTaylor.fnlCoeff_congr`, `ControlledSAT.run_sat`
      and `TMCircuit.size_tableau`.
  * A value phase applies the lambda rules to a proof term. A proof cannot change what its
    theorem states: the kernel checks it against the type, and every type was inspected.
    These 19 unknowns therefore bound the list of candidates, not the meaning of any
    statement.

| Root (in `PVNP`) | Declarations reached (in `PVNP`) | Unknown value phases (in `PVNP`) |
|---|---|---|
| `Discrete.P_TM_subset_NP_TM` | 12,201 (266) | 0 (0) |
| `Discrete.SATV.SAT_dense_mem_NP_TM` | 12,686 (640) | 0 (0) |
| `Discrete.SATV.encDense_mem_SAT_iff` | 2,166 (48) | 0 (0) |
| `CookLevin.Gen.SAT_mem_P_TM_iff` | 16,855 (4,093) | 0 (0) |
| `CookLevin.Gen.satLowerBound_iff_P_ne_NP` | 16,857 (4,095) | 0 (0) |
| `SATDecideNative.P_ne_NP_iff_no_SAT_search` | 18,572 (5,690) | 0 (0) |
| `MultiTape.P_multi_eq_P_TM` | 12,833 (583) | 0 (0) |
| `Discrete.P_WCC_eq_P_TM` | 12,326 (279) | 0 (0) |
| `Discrete.P_TM_eq_tables` | 2,499 (50) | 0 (0) |
| `WellPosed.P_ne_NP_iff_forall_exists` | 17,042 (4,210) | 0 (0) |
| `WellPosed.P_ne_NP_iff_forall_exists_nat` | 17,389 (4,214) | 0 (0) |
| `WellPosed.hierDiag_not_decided_within` | 2,647 (139) | 0 (0) |
| `WellPosed.hierDiag_not_mem_P_TM` | 4,458 (145) | 0 (0) |
| `PhysicalAudit.diagonal_not_mem_P_TM` | 2,627 (117) | 0 (0) |
| `PublishedWCCDepth.published_conj93` | 17,266 (749) | 4 (4) |
| `PublishedWCCDepth.published_conj93_equivalence_iff` | 22,047 (4,761) | 4 (4) |
| `LockedExpanderScope.expanderGrowthNU_SAT_iff` | 19,360 (58) | 0 (0) |
| `LockedExpanderScope.theoremL14_transfer` | 18,339 (919) | 1 (1) |
| `StationaryWitness.stationaryGrowth_iff` | 34,923 (62) | 0 (0) |
| `InvariantRegression.circuitComplexity_program_iff` | 14,192 (1,426) | 1 (1) |
| `InvariantRegression.program_transfer_admissible` | 13,821 (1,271) | 1 (1) |
| `Discrete.SweepReg.Ev.restricted_subset_P_TM` | 44,448 (2,986) | 14 (14) |
| `Discrete.SweepReg.Ev.restricted_ssubset_P_TM` | 44,486 (3,017) | 14 (14) |
| `PhysicalTMEmbedding.P_ctrl_eq_P_TM` | 18,247 (339) | 0 (0) |
| `DetectorPDE.pde_detector_dynamic` | 41,127 (557) | 2 (2) |
| `DetectorPDE.pde_detector_poly` | 41,258 (620) | 3 (3) |
| `Relativization.relativization_barrier` | 13,464 (88) | 0 (0) |
| `NaturalProofs.no_natural_SAT_proof` | 11,400 (51) | 0 (0) |
| `Algebrization.no_algebraic_OR` | 14,793 (38) | 0 (0) |

**Adjudication of the `PVNP` candidates.** There are 248 findings: 245 of the lambda rules and 3
of the predicate rule. None fails the run, and each was read in context.

* *Predicate rule* (a definition that is constant after unfolding with symbolic inputs): three
  definitions, none of them a hypothesis of a terminal theorem.
  - `ControlledSAT.bFalse` and `ControlledSAT.bTrue` are the gate functions of the
    register-clear and register-set `.bit` instructions in the SAT checker program. They are
    program data.
  - `SweepReg.pT` is documented "No precondition". An `ASpec` with precondition `pT` holds in
    every state. That is the strongest form of the specification, not a vacuous one.
* *Lambda rules in theorem statements*: 13 findings in 8 theorems. Each lambda is concrete data
  in the statement, not a quantified predicate instantiated to make the statement trivial:
  - the all-false marker track of the multitape encoding (`MultiTape.Sim.finish`,
    `finish_core`, `round_core`, `lm_last`);
  - a constant gate (`SweepReg.bitv_false`) and an appended all-false register column
    (`SweepReg.extend_apply`);
  - `Algebrization.extends_zero`: the zero polynomial extends the constant-false function;
  - `WellPosed.forall_R_iff._simp_1_2`, an auxiliary lemma that `simp` generates from
    `exists_false`.
* *Lambda rules in definition bodies*: 72 findings in 36 definitions. The constants are `match`
  arms without fields, which Lean compiles to `fun _ : Unit => false`. Examples are
  `| [] => false` in `PartI.evalClause` and `| none => false` in `WellPosed.R`, where an
  undecodable code rejects. None of these definitions is constant: the predicate rule, which
  unfolds them with symbolic inputs, fires only on the three definitions above.
* *Lambda rules in proof terms*: 160 findings in 94 theorems. They concern proofs, not
  statements.

Candidates on Lean core and Mathlib declarations (1,061 soft findings in 790 declarations) are
counted per root and not reviewed one by one; their hard candidates are listed above.

**What the audit does not show.** It checks the following:
* vacuous premises, trivial conclusions and circular premises, by the hard rules on every
  reached theorem;
* constant predicates and lambdas, by the candidate rules;
* quantifier drift, on the seven contracted statements only;
* the axioms every root rests on.

It does not check that a definition matches the manuscript's intent beyond the seven contracts
and the frozen `rfl` contracts of `WellPosedness`. That remains a reading of the definitions,
recorded in the inventory.

## 7. Registry and inventory

* **C13 (new).** "Foundations: well-posedness and diagonal bounds (not a P vs NP bar)", 3/6.
  C13.1–C13.3 are proved. C13.4 (hierarchy upper half) and C13.5 (`Primrec`) are open, and
  C13.6 (this classification) is analyzed. `progress.py` now expects 13 categories, and C12
  remains the only bar that measures P versus NP.
* **C10.11** changes from analyzed to **refuted**: the search lever collapses to the decision
  question (`SATDecideNative.P_ne_NP_iff_no_SAT_search` and the native search-to-decision
  theorems).
* **C10.12–C10.14 (new, proved).** These are the query-model and conditional cores of the
  three barriers from PR #138, now registered in the axiom audit. C10.1–C10.3 stay analyzed
  because the class-level statements (oracle Turing machines, class-level algebrization) are
  not formalized.
* **C10.10** is refined, with no status change. The Hessian of `ω(ξ) = (|ξ|² − κ)²` on `ℝ²`
  has eigenvalues `4(3|ξ|² − κ)` (radial) and `4(|ξ|² − κ)` (angular). It is degenerate on
  two circles for `κ > 0`, at the origin for `κ = 0`, and **nowhere for `κ < 0`**. The earlier
  analysis (`phase-xxx-spatial-bypass.md` §2) listed the `κ ≥ 0` loci only.
* **C6.3** stays open and off the critical path. The evaluator realises the device's rational
  coefficients exactly and never computes `π` or `C_A` on the machine (Phase XXXII). Its error
  bounds need only the rational upper bound `CA_le : C_A ≤ 6` for `L ≥ 1`.
* **Already closed on `main` before this phase** (re-checked at `2ef1b96`, not re-proved here):
  - the detector transfer from Galerkin systems to the continuum PDE (C1, C2, C7.4; C2.5 is
    `DetectorPDE.pde_detector_dynamic`);
  - signed division (C5.6, `SweepArith.sdiv_certified`);
  - composition of verified sweep programs (C7.8, `Sweep.ProgOn.seq_tm`);
  - resource accounting of the TM embedding (C8.4, `PhysicalTMEmbedding.ctrl_run`).

  In C1–C8 only C6.3 remains open. None of these items bears on C12: they place the physical
  evaluator inside `P_TM` and `P_TM` inside the controlled device class, so device lower
  bounds are at least as hard as classical ones.
* **Inventory:** no status change. I-2, I-16 and I-32 stay Open, and each formalized reading
  is false, vacuous or equivalent to `P_TM ≠ NP_TM` (or, for I-32, to `SAT_dense ∉ P/poly`).

## 8. The exact remaining mathematical gap

The single open statement on which every route in this repository ends is

> `SATLowerBound`, that is `SAT_dense ∉ P_TM`; equivalently `P_TM ≠ NP_TM`;
> equivalently the Π₂ sentence `∀ c k, ∃ x, R c k x = false`.

* Every physical, invariant, crossing-sequence, search and published-conjecture reading in the
  repository is either a restricted-model statement that does not transfer, or a statement
  proved equivalent to this one, or a strictly stronger statement (`SAT_dense ∉ P/poly`).
* The question is well posed. Its answer is a definite fact about `ℕ`.
* No unconditional proof of either answer is known.
* A proof of either answer must avoid all three barriers: it must not relativize, must not
  algebrize, and, if it proceeds through a constructive and large property of truth tables, must
  defeat the exponential-security premise of the natural-proofs barrier.

## 9. Verification

Local, with Lean 4.23.0 and Mathlib v4.23.0, on the Lean tree of this branch:
- `lake build PVNP` passed (7,505 jobs). `PVNP.WellPosedness` uses no `sorry`, `admit`,
  `native_decide`, `implemented_by`, `extern` or custom axiom. Its 9 `#guard` checks run the
  compiled code during the build, and its 4 `decide` examples are kernel reductions.
- The transitive axiom audit (`audit/check_axioms.py`) passed for all 3,486 registered
  declarations in 16 min 21 s. Each uses only `propext`, `Classical.choice` and `Quot.sound`,
  or a subset, and no `sorryAx` occurs. The run preceded two docstring-only edits to
  `WellPosedness.lean`.
- The semantic audit passed (`summarize.py` exits 0), with the results in §6.
- Python:
  - `pytest pvnp/tests` passed (100 tests, 1,028 subtests);
  - `progress.py --check`, the release-staging test, and the public-release-docs and
    manuscript-alignment checks passed;
  - the public-release scanner found no matches.
- Dashboard: `build.js --check` is up to date, and `check.js` passes (91 claims: 79 Exact, 3
  Restricted, 5 Refuted, 3 Open, 1 Interpretive).

At the pull-request head, the hosted workflow builds the modules, audits all registered
declarations, runs the semantic audit and checks the registry.
