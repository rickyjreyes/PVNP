# Barrier framework and interface scope (issues #100, #102)

**Date:** 1 December 2026
**Base:** `main` at `437df6c`
**Lean modules:** `lean/PVNP/RelativizationBarrier.lean`, `lean/PVNP/NaturalProofsBarrier.lean`,
`lean/PVNP/AlgebrizationBarrier.lean`, `lean/PVNP/LowerBoundFramework.lean`,
`lean/PVNP/InterfaceScope.lean`
**Outcome:** the three classical proof barriers are formalized (in the query, circuit and field
models stated below), the target is shown to be model-invariant, the method-to-barrier matrix is
complete with exact theorem names, and the scope of the I-32 interface hypothesis is settled. The
time-unbounded form of I-32 is refuted unconditionally, and the polynomial-time form is exactly
`SATLowerBound`. `SATLowerBound` itself is **not** proved, and classical `P` versus `NP` remains
unresolved.

## 1. Relativization (`RelativizationBarrier.lean`)

Baker, Gill and Solovay (SIAM J. Comput. 4 (1975)) gave oracles `A`, `B` with `P^A = NP^A` and
`P^B ≠ NP^B`. The model here is adaptive batched query algorithms (`LandscapeAccess.Strat`) on
oracles `List Bool → Bool`. A machine running `B` steps makes at most `B` queries, each of length
at most `B` (`Bounded`). Any polynomial-time oracle Turing machine has this form.

| Theorem | Statement |
|---|---|
| `bgs_separation`, `exists_separating_oracle` | For every sequence of polynomially bounded deterministic algorithms there is an oracle `B` relative to which none of them decides `Lang B = {n : B contains a string of length n}`. |
| `mem_Lang_iff_verify`, `verify_bounded` | `Lang B` has one-query nondeterministic verifiers. |
| `selfOracle_pad`, `collapse` | For every sequence of polynomially bounded nondeterministic algorithms, the self-referential oracle `A` contains `pad i x (q_i(|x|))` exactly when algorithm `i` accepts `x` relative to `A`. So each such language is decided by one deterministic query of length `i + 2|x| + q_i(|x|) + 3`. |
| `relativization_barrier` | Both halves in one statement. |
| `poly_lt_two_pow` | Every `ℕ`-polynomial is eventually below `2ⁿ` (used for the stage lengths). |

**Restriction.** For oracle Turing machines the collapse gives `NP^A ⊆ P^A` once the padding map
`x ↦ pad i x (q_i(|x|))` is shown to be polynomial-time computable. That step is a routine machine
construction. It is not formalized because the repository has no oracle Turing machines. The
separating half needs no such step.

## 2. Natural proofs (`NaturalProofsBarrier.lean`)

Razborov and Rudich (JCSS 55 (1997)). A property `P` of Boolean functions is natural with
constants `(c, d)` if it is large (`2^{2ⁿ} ≤ 2^{cn} · |Pₙ|`) and constructive (circuits of size
`2^{dn}` decide it from the truth table). It is useful against `P/poly` if, for every `e`, its
members have no `n^e`-size circuits at large `n`.

| Theorem | Statement |
|---|---|
| `natural_proofs_barrier` | A natural property useful against `P/poly` and a keyed family with `n^e`-size circuits give a non-adaptive distinguisher (`2ⁿ` queries, `2^{dn}` gates) with advantage `≥ 2^{-cn}`; the family is not `ExpSecure`. |
| `not_Ppoly_of_natural`, `satLowerBound_of_natural` | Soundness of the method: a useful property containing infinitely many slices of `SAT_dense` proves `SAT_dense ∉ Ppoly`, hence `SATLowerBound`. |
| `no_natural_SAT_proof` | If an exponentially secure keyed family with polynomial-size circuits exists, there is no natural property useful against `P/poly`. |

**Assumption.** `ExpSecure` is a cryptographic hypothesis, carried as an explicit premise. It is
stated against non-adaptive distinguishers, a weaker assumption than security against all oracle
circuits, so the theorem is the stronger form. `P ≠ NP` does not imply it.

## 3. Algebrization (`AlgebrizationBarrier.lean`)

Aaronson and Wigderson (ACM TOCT 1 (2009)). A method algebrizes if it survives giving one side a
low-degree extension of the oracle. Their lower bounds rest on a query lemma, proved here over
**every field**.

| Theorem | Statement |
|---|---|
| `exists_vanishing_extension` | For `|Y| < 2ⁿ` points of `F^n` there are a Boolean point `z₀` and a polynomial of degree `≤ 2` in each variable that vanishes on `Y` and extends the indicator of `z₀` (multiquadratic form of AW Lemma 4.2). |
| `coeff_eq_zero_of_cube` | Multilinear polynomials are determined by their values on the cube. |
| `algebraic_query_lower_bound`, `no_algebraic_OR` | No strategy with fewer than `2ⁿ` queries decides, from an arbitrary multiquadratic extension, whether a Boolean function has a `1`. |
| `boolean_certificate` | With Boolean access the same question has one-query certificates. |
| `midpoint_detects`, `mle_extends`, `degreeOf_mle_le` | In characteristic zero the **multilinear** extension at `(1/2, …, 1/2)` is `2^{-n} Σ A`, so one query decides it. The barrier needs multiquadratic extensions. |

**Restriction.** AW's class statements (`NP^A ⊄ P^Ã` by diagonalization, `NP^Ã ⊆ P^A` via a
PSPACE-type oracle) need oracle machines and are cited, not formalized. The query core above is
complete.

**Relevance to WCT.** The WCT field evaluates the energy landscape at continuous amplitudes, an
algebraic extension of the Boolean landscape. For black-box needle landscapes, multiquadratic
extension access still costs `2ⁿ` evaluations. The multilinear extension at the midpoint gives the
landscape average in one evaluation. An averaging physical readout is an arithmetization, and
arithmetization algebrizes.

## 4. The framework (`LowerBoundFramework.lean`)

| Theorem | Statement |
|---|---|
| `target_invariance` | `SATLowerBound ⟺ SAT_dense ∉ M` for `M` = `P_WCC`, `P_disc`, `P_WCCD d`, `P_WCCR r` (`r ≥ 1`), `P_ctrl L κ β γ τ`; and `⟺ P_TM ≠ NP_TM`. |
| `conservation_constrained_iff` | For every `L > 0`: `SATLowerBound ⟺` no controlled cavity array (whose rounds solve the WCT equation and conserve mass and Hamiltonian) decides `SAT_dense` in polynomially many rounds. |
| `transfer_circuit`, `transfer_natural` | Sufficient transfers: a superpolynomial circuit bound for an `NP_TM` language, or a useful property containing infinitely many `SAT_dense` slices. |
| `Separating`, `not_separating_of_mem` | A statement that some `P_TM` language satisfies cannot imply non-membership in `P_TM`. |
| `crossing_not_separating` | The quadratic crossing bound holds for `V_SAT ∈ P_TM`, so it does not separate. |
| `barriers` | Relativization, natural proofs and algebrization in one statement. |

Admissibility of the encoder is necessary: with unrestricted encoders every language is decided
(`WCCGenerality.unrestricted_encoder_trivializes_WCC`, `PhysicalAudit.unrestricted_encoder_trivializes`).

## 5. Method-to-barrier matrix

| Method in this repository | What it proves | Why it cannot give `SATLowerBound` | Exact theorems |
|---|---|---|---|
| Crossing sequences (Hennie) | `Ω(n²/log)` for every single-tape `SAT_dense` decider | Non-separating: `V_SAT ∈ P_TM` satisfies the same bound | `CrossingSATMatrix.quadratic_arbitrarily_large`; `LowerBoundFramework.crossing_not_separating`, `VerifierCrossing.vsat_time_lower_bound_sq`, `SATV.V_SAT_mem_P_TM` |
| Interface activity (WCC) | `Ω(N²/log² N)` activity, or exponential time | Polynomial; an active decider may pay with activity | `InterfaceComplexity.interface_activity`, `ActivityTradeoff.bounded_activity_exponential` |
| Separator measure (I-32) | — | Time-unbounded: refuted (a SAT decider with zero separator measure). Polynomial: equivalent to the target | `InterfaceScope.sat_decider_zero_separator`, `expanderGrowth_SAT_exhaustive_false`, `expanderGrowth_poly_iff` |
| Landscape access, concealment, dimensional lock | `2ⁿ` landscape evaluations for needles | Relativizing: a query bound; also bypassed by reading the formula | `LandscapeAccess.needle_cost`, `dimensional_lock`, `keyed_sat_iff_length`; `Relativization.relativization_barrier` |
| Continuous-amplitude (algebraic) landscape access | `2ⁿ` with multiquadratic extensions | Algebrizing | `Algebrization.no_algebraic_OR`, `midpoint_detects` |
| Recursive elimination, effective zero sets, circuit route | Sufficient transfer from a circuit bound | Natural-proofs barrier for every large constructive property | `RecursiveElimination.satLowerBound_of_effZero_not_Ppoly`; `NaturalProofs.natural_proofs_barrier`, `no_natural_SAT_proof` |
| Interaction order, CNF size, concealment as invariants | Growth in each measure | Each holds for functions with small circuits (star: AND; chain: XOR) | `RecursiveElimination.mem_effZero_star`, `chain_effective` |
| Conservation, interface flux, Hanoi transitions | Path lower bounds for mandated transitions | Equivalent reformulation: every efficient computation conserves | `ConservationCompatibility.conserving_realization`, `hanoi_lower`; `LowerBoundFramework.conservation_constrained_iff` |
| WCC depth (`conj:wcc_depth`) | — | Equivalent reformulation | `PartISeparation.WCCDepth_iff_not_P_TM`, `SATTarget.satLowerBound_iff_wccDepth` |
| Model, encoding, readout changes | — | Target invariant; unrestricted encoders trivialize | `LowerBoundFramework.target_invariance`; `PhysicalAudit.unrestricted_encoder_trivializes` |

## 6. Obligations of #100

| Obligation | Status | Evidence |
|---|---|---|
| Inventory existing barriers | Done | §5; `OracleObstruction` is a computability (not relativization) result |
| Relativization statements | **Proved** (separating oracle); **Restricted** (collapsing oracle: query core proved, `pad ∈ FP` not formalized) | §1 |
| Conditional natural-proofs statement | **Proved** (conditional theorem; `ExpSecure` explicit) | §2 |
| Algebrization statements | **Proved** (query core, every field); **Restricted** (class statements cited) | §3 |
| Machine-invariant measures, transfer lemmas | **Proved** | §4 |
| Which candidate methods fail, restricted vs uniform | **Proved** for each method in §5 | §5 |
| Fourier / proof-complexity / communication infrastructure | Not built: no concrete target needed it | — |

## 7. Obligations of #102

| Obligation | Status | Evidence |
|---|---|---|
| Freeze preparation models; explicit state | **Refuted** (explicit-state reading false) | `DepthBarrier.explicit_no_separation` |
| Counting-only families | **Vacuous**, excluded | `NonconstructibleFamily.unrestricted_family_separation` |
| Decision reading, NP-verified input-indexed families (also physical wavefield families) | **Proved equivalent** to `P_TM ≠ NP_TM`; the separation itself **Open** | `npFamily_separation_iff`, `npFamily_SAT_iff`, `wavefield_separation_iff` |
| Search and unique-witness readings | **Open** in Lean. Classically, search ⟺ `P ≠ NP` for NP-complete relations (self-reducibility), and unique-witness hardness ⟹ `P ≠ NP`; formalizing these needs Turing-machine composition (prefix search), which the repository lacks | cited |
| I-32 with charged constant encoders and temporal computation | **Proved** for every time bound `T` | `InterfaceScope.expanderGrowthT_iff` |
| I-32 time-unbounded scope | **Refuted** unconditionally | `InterfaceScope.sat_decider_zero_separator`, `expanderGrowth_SAT_exhaustive_false` |
| I-32 polynomial-time scope | **Equivalent** to `SATLowerBound`; **Open** | `InterfaceScope.expanderGrowth_poly_iff`, `ExpanderInterface.expanderGrowth_SAT_iff` |
| Necessary interface bound over the full WCC class | **Proved** (polynomial) | `InterfaceComplexity.interface_activity`, `ActivityTradeoff.bounded_activity_exponential` |
| Unrestricted hardness (`SATLowerBound`) | **Open** | — |

## Verification

- Local `lake build` (Lean 4.23.0, Mathlib `v4.23.0`): 7,494 jobs, success.
- Local transitive axiom audit (`lake env lean audit/AxiomAudit.lean`, checked by
  `audit/check_axioms.py`): `axiom audit OK: 3118 declarations, only ['Classical.choice',
  'Quot.sound', 'propext'] (or subsets)`. The 69 new theorems are registered; no `sorryAx` or
  `Lean.ofReduceBool` occurs.
- No `sorry`, `admit`, `native_decide`, `axiom` or `implemented_by` in the five new modules.
- Hosted CI on the exact pull-request head decides the merge.
