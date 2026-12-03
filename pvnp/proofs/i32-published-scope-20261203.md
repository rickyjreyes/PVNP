# I-32 under its published admissibility conditions (3 December 2026)

Issue #102 (I-32), child of #10. Lean modules: `lean/PVNP/LockedExpanderScope.lean` and
`lean/PVNP/StationaryWitness.lean`. This note reconstructs the **original published** statements
of Part I, Appendices K and L. The amended hypothesis of the consolidated manuscript (inventory
row I-32) is treated separately at the end.

## Source

* Part I as published: DOI 10.5281/zenodo.17743607, file `P v. NP.pdf`, 119 pages,
  MD5 `4ed0dd9e874a6064d85dfae111069383` (checked against the Zenodo record on 3 December 2026).
* Statements used, with printed page numbers: equations (8) and (9), Definitions K.1 and K.2
  (pp. 85–86), Lemma K.4 (p. 88), Lemma K.5 (pp. 89–90), Lemma K.3 and its curvature budget (pp. 92–93),
  Lemma L.1 (p. 94), Definition L.2 (p. 95), Proposition L.3 and its proof outline (pp. 95–96),
  Proposition L.6 (p. 99), Lemma L.9 (p. 101), Lemma L.10 (p. 102), Proposition L.11 (p. 103),
  Lemma L.13 and Theorem L.14 (p. 104), Corollary L.15 (p. 105).
* Consolidated manuscript: `pvnp/papers/part-i-curvature-bounded-wave-computation/main.tex`,
  Hypothesis `prop:locked-expander-full`.

## What the published statements quantify over

* **Definition L.2.** `E_n` consists of maps `E : {0,1}^n → B(Ω)` with (1) description length
  `poly(n)`, (2) traces piecewise `C¹` on a fixed mesh with Lipschitz constant `n^{O(1)}`, projected
  onto `K = O(1)` harmonics per cell, and (3) closure under composition and padding. No running
  time is charged, and the encoder is chosen separately for each `n`.
* **Proposition L.3.** There are `c_cut, γ > 0` and a locked expander 3-SAT family `F_n` such that
  for every admissible `E ∈ E_n` some input `x` has `H^{d−1}(∂R_x) ≥ c_cut 2^{γn}`.
* **Its proof, Step 2 (p. 96):** "For each assignment `a ∈ {0,1}^{m(n)}`, let `x(a)` be the
  corresponding input … Let `R_a` denote the decision region in `Ω` corresponding to '`a`
  satisfies `F_n`'." The inputs are the assignments of one fixed instance. The predicate being
  decided is the **evaluation** of `F_n`, not satisfiability.
* **Lemma L.13 (p. 104):** "there exists a 3-SAT instance `F_n` on `n` variables such that
  `C_Θ(F_n) ≥ 2^{Ω(n)}`". This is again the cost of the evaluation function of a fixed formula.
* **Lemma L.9 (p. 101):** "for any Boolean circuit `C` of size `s` computing `f`, there is an
  admissible PWCC/WCT encoding with `C_Θ(f) ≤ c p(s)`".
* **Definitions K.1 and K.2.** The witnesses `Ψ_E(x)` are the weak stationary points of
  `E₀[ψ] = ∫_Ω |∇ψ|² + |Θ[ψ]|²`, with `Θ[ψ] = −∇²ψ / (ψ + ε e^{−α|ψ|²})`, under the boundary data
  `E(x)`: "No dynamics are assumed; only stationarity is used." The cost is
  `C_Θ(f) = inf_E sup_x inf_{ψ ∈ Ψ_E(x)} ‖Θ[ψ]‖²_{L²}`. Pins carry `ψ₀` or `ψ₁` with
  `ψ₁ > ψ₀ > 0` (p. 93).
* **Lemma K.4, Lemma L.1 and Lemma L.10.** `∫_Ω |Θ[ψ]|² ≥ κ₀ H^{d−1}(∂R)` for every stationary
  `ψ` and its two-phase set `R = {V(ψ) ≥ τ}`, with `κ₀ > 0` independent of `n` and `E`, for
  `Ω ⊂ ℝ^d` bounded Lipschitz and `d ∈ {1, 2, 3}`.

## Two semantics

* **Frozen readout model** (`LockedExpanderScope`, building on `PhysicalAudit` and
  `ExpanderInterface`): an indicator amplitude held by the frozen zero-mode dynamics and read out
  over time.
* **Published stationary semantics** (`StationaryWitness`): the actual functional `E₀`, the
  actual operator `Θ`, complex fields on any finite-dimensional real inner product space, any
  domain `Ω`, and weak stationary points under Dirichlet pin data. `IsStationary` requires that
  the first variation `d/ds E₀[ψ + sφ]` exist and vanish at `s = 0` for every `C²` test field `φ`
  with compact support in `Ω`. This test class contains `C_c^∞(Ω)`, so the condition is at least
  as strong as weak stationarity. Decision regions are `{y ∈ Ω : V(ψ(y)) ≥ τ}`, and interfaces
  are `∂R ∩ Ω`. This is the exact embedding requested in the 3 December reconciliation of #102.

## Results (kernel-checked, no hypotheses beyond those displayed)

| Published statement | Lean | Status |
|---|---|---|
| Props. L.3, L.6, L.11, literal reading (inputs = assignments of `F_n`) | `StationaryWitness.published_L3_refuted`, `published_L3_literal_false`, `stationaryGrowth_assignLang_false`; `LockedExpanderScope.lockedExpander_literal_false`, `assignLang_mem_Ppoly` | **Refuted in both semantics**, for every formula family with polynomially many clauses. The charged constant device imposes the pin value `ψ₁` or `ψ₀` on all of `∂Ω`, according to whether the assignment satisfies `F_n`. It meets Definition L.2: (1) its description is a polynomial-size circuit family for the evaluation problem (projection to `V_SAT ∈ P_TM ⊆ Ppoly`); (2) its trace is constant (`constDevice_lipschitz`: Lipschitz constant `0`, the zeroth harmonic on every cell); (3) the class is closed under projections, padding included (`CircuitCookLevin.Ppoly_of_projection`). Every witness, constant or not, reads the correct bit on the boundary (`constDevice_reads`). The constant field is a weak stationary witness (`const_isStationary`; `E₀ ≥ 0` and `E₀[c] = 0`, so it is a global minimizer) with `Θ ≡ 0` and no interface (`constDevice_witness`). No expansion or locking property is used. |
| Lemma K.5 and Lemma L.13 (`C_Θ(F_n) ≥ 2^{Ω(n)}`) | `StationaryWitness.published_L13_refuted`; `LockedExpanderScope.lemmaL13_inconsistent_with_L9` | **Refuted.** In the stationary semantics, directly: every input of the admissible device has a witness with curvature cost `0`, so the min–max of Definition K.2 is `0`. This does not use Lemma L.9. Separately, every cost measure that obeys Lemma L.9 violates the bound of L.13 for every such family. |
| Lemma K.4, Lemma L.1 and Lemma L.10 (separator–curvature inequality) | `StationaryWitness.lemmaL1_refuted`, `lemmaL10_refuted`, `affine_isStationary`, `affine_interface`; earlier `SeparatorFrozen.no_uniform_separator_price` (frozen model) | **Refuted in `d = 1`** (`Ω = (0, 1)`, allowed by `d ∈ {1, 2, 3}`). The affine pin profile `ψ₀ + (ψ₁ − ψ₀)y` with `ψ(0) = ψ₀` and `ψ(1) = ψ₁` is a weak stationary witness with `Θ ≡ 0`. Its two-phase set at the midpoint threshold is `[1/2, 1)` with one interface point, `H⁰ = 1`, both for `V = Re` and for the `[0, 1]`-valued evaluation `clampEval` with Lipschitz constant `1/(ψ₁ − ψ₀)` required by L.10. So `∫|Θ|² ≥ κ₀ H⁰(∂R)` fails for every `κ₀ > 0`. The same profile in one coordinate is a counterexample for `d = 2, 3`; that case is not formalized, because it needs `H^{d−1}` of a hyperplane slice. (Paper argument, not formalized: the 1-D wall energy that defines `κ₀` in the published proof of K.4 has infimum `0`, since stretched profiles have arbitrarily small energy.) |
| Deduction L.10 ∧ L.11 ⇒ L.13 | `LockedExpanderScope.separator_curvature_deduction` | **Valid as a deduction**. Both premises fail (rows above). |
| Step 1 of Props. L.6/L.11 as sketched (a lock gadget on every edge of a connected expander) | `LockedExpanderScope.locked_solutions_agree`, `locked_solutions_card_le_two` | **Refuted**: if the value at one endpoint of every edge determines the value at the other ("flipping one requires simultaneous flips across its neighbors"), two solutions that agree at one vertex agree everywhere, so there are at most **two** satisfying assignments, not `2^{Θ(n)}`. |
| Step 3 counting (`Ω(1)` slab area per cut edge) | `LockedExpanderScope.two_mul_card_edges_le` | A graph of maximum degree `d` on `n` vertices has at most `dn/2` edges, so per-edge charging yields at most linear interface measure. |
| Theorem L.14 and Corollary L.15 | `LockedExpanderScope.not_Ppoly_of_exp_lower_bound`, `theoremL14_transfer` | Lemma L.9 *is* the compatibility hypothesis of Corollary L.15. Under it, the L.14 lower bound gives `SAT_dense ∉ Ppoly` and `P_TM ≠ NP_TM`. **Open**, and at least as hard as the classical separation. Its published proof uses L.13, which fails. |
| Amended Hypothesis `prop:locked-expander-full` (I-32), dense SAT | `LockedExpanderScope.expanderGrowthNU_SAT_iff`, `expanderGrowthNU_SAT_P_ne_NP`; `StationaryWitness.stationaryGrowth_iff`, `stationaryGrowth_SAT_P_ne_NP`, `stationaryGrowth_SAT_iff_unitInterval`; earlier `ExpanderInterface.expanderGrowth_SAT_iff` | **Open**. Frozen model: exactly `SAT_dense ∉ Ppoly` for the Definition L.2 class of constant devices, and exactly `P_TM ≠ NP_TM` for polynomial-time encoders; false for every language in `Ppoly` (`expanderGrowthNU_iff`). Stationary semantics: for an open domain with nonempty boundary, the hypothesis restricted to charged constant devices with a polynomial-size description is exactly `L ∉ Ppoly` (`stationaryGrowth_iff`; the premises are met on `Ω = (0, 1)`, `stationaryGrowth_SAT_iff_unitInterval`). For dense SAT it is exactly `SAT_dense ∉ Ppoly`, and it implies `P_TM ≠ NP_TM`. A proof would give a superpolynomial circuit lower bound for SAT. |

**Which witness defines `R_x`.** Proposition L.3 does not say which witness determines `R_x`.
Its stated consequence `C_Θ(F_n) ≥ κ₀ c_cut 2^{γn}` passes through the inner infimum over
witnesses in Definition K.2, so it needs every witness of the hard input to have a large
interface. That is the reading refuted above (`published_L3_literal_false`). In the weaker
reading, some witness has a large interface. Refuting that reading would require control of every
stationary point of `E₀`; it is not formalized, and that reading does not give the published
consequence. The refutation of K.5 and L.13 does not depend on the reading.

Supporting lemmas: `mem_assignLang_iff` (the literal language is evaluation of `F_n` for formulas
over variables `< n`), `nuConstDecides_of_constDecides` (the polynomial-time constant class is
contained in the non-uniform one), `poly_lt_exp`, `eval_le_mul_pow`. In `StationaryWitness`:
`hasDerivAt_zero_of_sq_bound` (a quadratic bound gives a zero first variation), `density_const_var`
and `density_affine_var` (exact energy densities of the variations), `laplacian_add_smul`,
`laplacian_eq_zero_of_fderiv_const`, `gradSq_real`, `interface_const`, `clampEval_lipschitz`.

## The spatial encoding against the temporal constant-field counterexample

`InterfaceScope.sat_decider_zero_separator` uses an exponential-time decider followed by a constant
field, because it addresses **dense SAT** (formulas as inputs). The published Proposition L.3
decides the **evaluation** of a fixed formula. A polynomial-size circuit computes that
evaluation, so the constant encoder needs no computational assumption at all. It is admissible
under Definition L.2, which charges description length, not time. In the stationary semantics
the constant encoder is a Dirichlet problem with constant pin data. Its constant solution is a
global minimizer of `E₀`, and the boundary condition alone makes every witness read the correct
bit (`StationaryWitness.constDevice_witness`, `constDevice_reads`). The two cases differ in the
problem being decided, not in the encoding: the original spatial argument never involved deciding
satisfiability.

## Locked-expander constructions

* Pairwise edge locks on a connected graph admit at most two solutions (proved above).
* Exponentially many solution clusters with linear Hamming barriers do exist for **hyperedge**
  parity constraints whose solution space is a code of linear distance, for example the expander
  codes of Sipser and Spielman (IEEE Trans. Inf. Theory 42(6), 1996). This would repair Step 1.
  It is standard coding theory and is not formalized here.
* Repairing Step 1 does not repair Step 3. Cluster structure is a property of the solution space,
  that is, of many different inputs. For one input, the decision region of the evaluation problem
  can be constant, so no property of the solution space bounds `H^{d−1}(∂R_x)` from below for
  every admissible encoding. The missing step of the original proof is a quantified, per-input
  geometric transfer, and for the literal problem that transfer is false.

## Exact remaining obstacle

The only readings not refuted are the dense-SAT readings: `SAT_dense ∉ Ppoly` (Definition L.2
class, in the frozen model by `LockedExpanderScope.expanderGrowthNU_SAT_iff` and in the published
stationary semantics by `StationaryWitness.stationaryGrowth_iff`) and `P_TM ≠ NP_TM`
(polynomial-time encoders). Through Lemma L.9, any proof of them, or of
Theorem L.14, gives a superpolynomial circuit lower bound for an NP language. The barrier modules
of #100 (`NaturalProofsBarrier`, `RelativizationBarrier`, `AlgebrizationBarrier`) record which
proof methods are known to fail for that problem. Interface measure supplies no lower bound that
a constant encoder cannot avoid, so it is not a necessary resource for the published problem.

## Classification

* **Proved:** the refutations and transfers above, unconditionally.
* **Refuted:** published Propositions L.3, L.6 and L.11 (literal reading, in the frozen readout
  model and in the published stationary semantics); Lemma K.5 and Lemma L.13 (in the stationary
  semantics directly, and relative to Lemma L.9 for every cost measure); Lemma K.4, Lemma L.1 and
  Lemma L.10 (stationary semantics, `d = 1`); Step 1 of L.6/L.11 as sketched.
* **Open:** the amended I-32 hypothesis for dense SAT and Theorem L.14 (both at least as hard as
  `P_TM ≠ NP_TM`). Classical P versus NP remains unresolved.

The ledger on the unmerged branch `research/published-papers-audit-20261130` lists Props. L.3/L.6/L.11
and Lemma L.13 as unresolved (category U). For the literal reading they are now refuted. That
branch is not modified here.
