# Representation-independent invariants for the SAT lower bound: the program and its tests (4 December 2026)

Lean module: `lean/PVNP/InvariantRegression.lean`.

The circuit route to `CrossingSAT.SATLowerBound` goes through
`RecursiveElimination.satLowerBound_of_effZero_not_Ppoly`. It needs a formula family `F` with
polynomially many clauses over polynomially many variables, the first `n` of which carry the input
(`Admissible`). The effective zero set of `F` is
`effZero F = {x | min_y E_{F_|x|}(x, y) = 0}`, and the route needs it to have no polynomial-size
circuits. This note records an attempt at that step through a semantic invariant `Φ`, and the
regression tests the attempt must pass. No status changes: I-2, I-16 and I-32 stay Open, and
classical `P` versus `NP` remains unresolved.

## The program

An `Invariant` is a function `Φ n : BF n → ℕ` of the truth table alone. It is asked to have three
properties:

1. **Representation invariance.** Every representation of the same function has the same value.
   This holds by construction for every `Invariant`.
2. **Circuit-bounded.** A function on `n` bits computed with `s` gates has
   `Φ ≤ q(n + s)` for one polynomial `q` (`CircuitBounded`).
3. **Superpolynomial** on the slices of an effective zero set (`Superpoly`).

```lean
theorem PVNP.InvariantRegression.not_Ppoly_of_invariant {Φ : Invariant} {L : Set (List Bool)}
    (hΦ : CircuitBounded Φ) (hL : Superpoly Φ L) : L ∉ Ppoly

theorem PVNP.InvariantRegression.program_transfer_admissible {Φ : Invariant}
    (hΦ : CircuitBounded Φ) {F : ℕ → Formula} (hF : Admissible F)
    (h3 : Superpoly Φ (RecursiveElimination.effZero F)) :
    CrossingSAT.SATLowerBound ∧ Discrete.P_WCC ≠ Discrete.NP_WCC
```

The program is sound: (2) and (3) give the lower bound and the original separation through the
existing transfers.

## The exact invariant

Circuit complexity (`circuitComplexity`, the least size of a circuit computing the function) has
properties (1) and (2) (`circuitComplexity_bounded`). Every function has a circuit
(`exists_hasSize`, by a multiplexer on the last input), so (3) for circuit complexity is exactly
superpolynomial circuit size:

```lean
theorem PVNP.InvariantRegression.superpoly_circuitComplexity_iff {L : Set (List Bool)} :
    Superpoly circuitComplexity L ↔ L ∉ Ppoly
```

**Circuit complexity is the strongest candidate.** If some circuit-bounded `Φ` has (3) on `L`, then
`L ∉ Ppoly` (`not_Ppoly_of_invariant`), so circuit complexity has (3) on `L`
(`superpoly_circuitComplexity_iff`). Any successful invariant therefore gives (3) for circuit
complexity, on the same family.

**For this invariant, (3) is the open problem.** Every `P/poly` language and every `NP_TM` language
is the effective zero set of an admissible family (`effZero_of_Ppoly`, `effZero_of_NP_TM`). The
families are the Tseitin CNFs of truncated circuits and of verifier circuits, with the input
variables moved to the front (`tseitinFam`, `mem_effZero_tseitinFam`). Hence:

```lean
theorem PVNP.InvariantRegression.exists_admissible_not_Ppoly_iff :
    (∃ F, Admissible F ∧ RecursiveElimination.effZero F ∉ Ppoly) ↔
      Discrete.SATV.SAT_dense ∉ Ppoly

theorem PVNP.InvariantRegression.circuitComplexity_program_iff :
    (∃ F, Admissible F ∧ Superpoly circuitComplexity (RecursiveElimination.effZero F)) ↔
      Discrete.SATV.SAT_dense ∉ Ppoly
```

So the step left open by the program is `SAT_dense ∉ Ppoly`. It implies `SATLowerBound`
(`TMCircuit.satLowerBound_of_not_Ppoly`) and is not known to follow from it.

Axioms of every theorem in the module: `propext`, `Classical.choice`, `Quot.sound`.

## Regression tests

Each test takes an invariant that a lower-bound argument might use. It gives an admissible family
whose effective zero set has exponential invariant, so (3) holds, but lies in `P/poly`. Property
(2) then fails (`not_bounded_of_fails`), and the failed inference is the step from (3) to a lower
bound.

| Invariant | What it measures | Family | Invariant value | Circuit size | Lean |
|---|---|---|---|---|---|
| `halfResid` | distinct residual functions across the first/second-half partition (rows of the communication matrix) | inner product on `2m` bits | `2^m` (`halfResid_ip`) | `7m + 1` (`ip_hasSize`) | `halfResid_not_bounded`, `halfResid_fails` |
| `minResid` | the least residual count over all balanced partitions; independent of the order of the inputs | universal quadratic form `⊕_{i,j<n} Z_{ij} x_i x_j` on `n + n²` bits, `n = 4m + 4` | `≥ 2^m` across **every** balanced partition (`resid_qf_ge`, `minResid_qf`) | `9n² + 1` (`qf_hasSize`) | `minResid_not_bounded`, `minResid_fails` |
| `mobSupp` | nonzero coefficients of the multilinear (Möbius) expansion: algebraic interaction terms | `OR` on `n` bits | `2ⁿ − 1` (`mobSupp_or`) | `2n + 1` (`or_hasSize`) | `mobSupp_not_bounded`, `mobSupp_fails` |
| auxiliary-free CNF size of the effective energy | clauses of a CNF with no auxiliary variables whose energy is the effective energy | parity chain | `≥ 2^(m−1)` clauses | `≤ 8m` clauses with auxiliaries | `RecursiveElimination.chain_representation_growth` (earlier) |
| state count | the number of residuals across a block `A` | every function | `≤ 2^|A|` | — | `resid_le_two_pow_card` |

The failed inferences:

* **Residual counts.** Many residual functions across a cut force many messages across that cut.
  They do not force many gates, since a gate may read both sides of every cut. Inner product
  defeats the fixed half/half cut.
* **The stronger candidate: every balanced partition.** `minResid` takes the minimum over all
  `C(N, ⌊N/2⌋)` balanced blocks, so no choice of cut or input order helps it.
  `resid_qf_ge` finds, for every balanced block `A`, an inner product of size `m` across `A`.
  If at least `m` of the variables `x_i` lie on each side, a matching `x_i ∈ A`, `x_j ∉ A` with
  `Z_{ij} = 1` and all other `Z = 0` gives it. Otherwise one side holds fewer than `m` of them, and
  the pigeonhole principle on the `Z` variables gives an anchor `x_j = 1` and `m` pairs
  `(x_i, Z_{ij})` with `x_i` on one side of `A` and `Z_{ij}` on the other. The quadratic form
  still has circuits of size `9n² + 1`.
* **Möbius support.** Many interaction terms in the algebraic normal form do not force many
  gates: `OR` has `2ⁿ − 1` terms and `2n + 1` gates.
* **Auxiliary-free size.** The effective zero set quantifies the auxiliary variables away. An
  energy with no auxiliary variables may need exponentially many clauses (parity), while the same
  zero set has a linear CNF with auxiliaries.
* **State counting.** `2ⁿ` distinguishable states need only `n` bits. The residual count across `A`
  is at most `2^|A|` (`resid_le_two_pow_card`), so the logarithm of any such count is at most
  linear in the input length. An argument that charges, at each of the `n` input cuts, the
  logarithm of a residual count therefore yields at most a quadratic bound. The repository's
  crossing-sequence bound for SAT is of this kind, and it is quadratic
  (`CrossingSATMatrix.quadratic_every_budget`).

## The mechanisms of the directive

| Mechanism | How the program accounts for it |
|---|---|
| Representation changes | `Φ` is a function of the truth table (property 1). The effective zero set is defined semantically. |
| Auxiliary variables | `effZero` projects them away. Every test family is a Tseitin family with auxiliary variables (`tseitinFam`); the auxiliary-free measure fails on parity. |
| DAG sharing and fan-out | Property (2) is stated for circuits (`HasSize`): DAGs with unbounded fan-out, not formulas. Every XOR gate of the test circuits reads the running parity and the new term twice (`ipBlock`, `qBlock`). |
| Memoization | A circuit register is a stored intermediate value. `resid_le_two_pow_card` bounds what a cut can carry; the quadratic form's accumulator carries one bit along the evaluation order, not across the input partition. |
| Symbolic computation | A symbolic procedure running in polynomial time is a polynomial-time machine, hence gives polynomial-size circuits (`TMCircuit.P_TM_subset_Ppoly`). Its output representation, such as the algebraic normal form, is measured by `mobSupp`, which fails. |
| Nonlocal strategies | `minResid` minimizes over every balanced partition, so no locality assumption on the computation is made. |
| Elimination orders | `halfResid` depends on the order of the inputs; `minResid` does not. The first `⌊N/2⌋` variables of any elimination order form one of the blocks `minResid` ranges over. |
| Adaptivity | Adaptive polynomial-time strategies are machines, and machines compile to circuits. Property (2) quantifies over all circuits. |
| Algebraic shortcuts | `mobSupp` (`OR`) and the `ZMod 2` computation of the quadratic form (`bz_qAcc`, `qAcc_sparse`): an algebraic representation can be exponentially larger than a circuit. |
| Temporal-for-spatial trade | Circuit size charges every gate once, so time and space are charged together. A machine of time `t` gives circuits of size polynomial in `t`, however it trades space for time. |
| Polynomial-time preparation and readout | They are gates of the same circuit and are charged by property (2). `effZero_of_Ppoly` and `effZero_of_NP_TM` show that admissible families reach every `P/poly` and every `NP_TM` language. |

**Slow SAT machine versus all SAT machines.** The first sentence of published Conjecture 9.3 asks
for one slow machine; it is proved (`PublishedWCCDepth.published_conj93`). The universal statement
for dense SAT is exactly `SAT_dense ∉ P_TM` (`PartISeparation.WCCDepth_iff_not_P_TM`). Property
(2) quantifies over all circuits, which is the universal form. An invariant argument applied to
one slow decider proves nothing about the others.

**Restricted physical interface.** Interface or separator size is not a necessary resource:

* a charged constant device decides `SAT_dense` with separator measure `0` at every time
  (`InterfaceScope.sat_decider_zero_separator`);
* the literal published I-32 propositions are refuted (`LockedExpanderScope.lockedExpander_literal_false`,
  `StationaryWitness.published_L3_refuted`).

`minResid_fails` is the same phenomenon for every balanced cut at once. Those refutations stay
REFUTED.

## Barriers, located in the program

Soundness and property (2) for circuit complexity are proved. All three barriers act on
property (3).

* **Natural proofs.** `halfResid`, `minResid` and `mobSupp` can be computed from the truth table
  in time `2^{O(n)}`, so the properties "`Φ` exceeds a polynomial" are constructive. Where such a
  property is also large it is natural, and `NaturalProofs.no_natural_SAT_proof` rules it out under
  `ExpSecure`. The regression tests do not use that hypothesis: they refute property (2) outright. Circuit complexity is large, but
  computing it from a truth table is the minimum circuit size problem. That problem is not known
  to be solvable in time polynomial in the truth table, so the barrier does not apply to it as
  stated.
* **Relativization.** A diagonal argument against every polynomial-time witness constructor
  relativizes, and Baker–Gill–Solovay give an oracle with `P^A = NP^A`. The repository formalizes
  the separating side (`Relativization.bgs_separation`). Such an argument therefore cannot prove
  I-2, nor property (3) for circuit complexity, which implies it. The program's objects are truth tables of oracle-free circuits, and
  its open step is a statement about explicit functions, not a simulation.
* **Algebrization.** `mobSupp` is the size of the arithmetized (multilinear) representation, and
  `mobSupp_fails` shows that this size is not bounded by circuit size. The repository's
  `Algebrization.no_algebraic_OR` shows that multiquadratic-extension access needs `2ⁿ` queries to
  decide `OR`. Aaronson and Wigderson show that the known arithmetization-based techniques
  algebrize and that no algebrizing argument proves `P ≠ NP`.

## Consequences for I-2, I-16 and I-32

No status change.

* **I-2** (no `FP` function constructs SAT witnesses) is exactly `P_TM ≠ NP_TM`
  (`SATDecideNative.P_ne_NP_iff_no_SAT_search`). The program would prove it only through
  `SAT_dense ∉ Ppoly`, a stronger non-uniform statement, and direct diagonalization relativizes.
  Smallest remaining requirement: `P_TM ≠ NP_TM`.
* **I-16** (every uniform WCC decider of SAT is superpolynomial infinitely often) is exactly
  `SAT_dense ∉ P_TM` (`PartISeparation.WCCDepth_iff_not_P_TM`). The cut-information ceiling above
  limits crossing-sequence and interface arguments to quadratic bounds. The one-tape simulation of
  multitape machines is itself quadratic (`MultiTape.Sim.simulate`), so a quadratic one-tape bound
  is compatible with linear multitape time. Smallest remaining requirement: `P_TM ≠ NP_TM`.
* **I-32.** The literal statements stay REFUTED. In the Definition L.2 class the amended
  hypothesis for dense SAT is exactly `SAT_dense ∉ Ppoly`
  (`LockedExpanderScope.expanderGrowthNU_SAT_iff`). Circuit complexity is the combined resource
  invariant: it charges time and space together and every representation equally. Its property
  (3) is the same statement (`circuitComplexity_program_iff`). Smallest remaining requirement:
  `SAT_dense ∉ Ppoly`.

The terminal declarations `SATLowerBound_proved`, `classical_separation` and `wcc_separation` are
not added: no proof of them is known, and the repository contains no placeholder for them.
