# Theorem ↔ manuscript map (revision 2, 2 November 2026)

Every numbered statement of the three PVNP manuscripts is listed here with its Lean counterpart, the
assumptions the Lean statement actually uses, its domain or dimension, its status, and how the formal
statement differs from the manuscript.

**Status vocabulary**

| Status | Meaning |
|---|---|
| **PROVED** | Kernel-checked with no premise that restates the conclusion. |
| **PROVED-R** | Proved for a restricted scope, stated in the row. |
| **COND** | Kernel-checked implication; its premises are explicit and unproved. |
| **REFUTED** | A Lean counterexample to the statement as written. |
| **ANALYTIC** | Paper proof only, not formalized. |
| **OPEN** | Neither proved nor refuted. |

All Lean names are relative to `lean/PVNP/`. "Audit" means the name is listed in
`lean/audit/AxiomAudit.lean`, checked against the repository's allowed
`propext`, `Classical.choice`, and `Quot.sound` axiom policy.

## Part III — *Physical complexity reassessment* (`pvnp/papers/part-iii-physical-complexity-reassessment`)

| Statement | Lean declaration | Lean assumptions | Domain / dimension | Status | Differences |
|---|---|---|---|---|---|
| Prop. `prop:zero_cost` (no universal positive separation cost) | `PartIIIAnalytic.zero_cost_counterexample` | none | arbitrary measure space; Mathlib Laplacian | **REFUTED** (the universal claim) | none |
| Prop. (conditional additive storage) | `Discrete.conditional_additive_storage` | additivity and per-cell bound as premises | `n` disjoint cells | **COND** | algebraic core only |
| Lemma `lem:h2bound` | `PartIIIAnalytic.curvature_cost_le` | integrability of `‖Δψ‖²` | any measure space | **PROVED** | more general than `H²(Ω)` |
| Thm. `thm:disc-equiv` | `Discrete.P_WCC_eq_P_TM`, `NP_WCC_eq_NP_TM`, `P_WCCR_eq_P_TM`, `NP_WCCR_eq_NP_TM`; for `d ≥ 2` only `P_TM_subset_P_WCCD` | radius `r ≥ 1`, origin-marked encoding | `ℤ` with quiescent blank (all fixed radii); `ℤ^(1+d)` inclusion only | **PROVED-R** | finite `Λ_n` with background symbol replaced by `ℤ` with quiescent blank; reverse inclusion for `d ≥ 2` not formalized |
| Thm. `thm:p-in-np` | `Discrete.P_TM_subset_NP_TM`, `P_WCC_subset_NP_WCC` | **none**: the closure premise is eliminated | discrete | **PROVED** (stronger) | explicit pair-parsing verifier machine |
| Prop. (no logical conflict between semantics) | `Discrete.inclusions_do_not_determine` | `NPd` nonempty | abstract classes | **PROVED** | set-theoretic form |
| Prop. `prop:interface` | `Discrete.conditional_interface_bound` | area lower bound and cost/area premise | abstract | **COND** | no geometric measure theory |
| Prop. `prop:assignment-P` | `Discrete.SATV.V_SAT_mem_P_TM` (also `SAT_dense_mem_NP_TM`) | dense CNF encoding | discrete TM | **PROVED** | dense encoding is fixed |
| Thm. `thm:constructibility` | `Discrete.telescoping_bound` | increment bound `K` is a premise | sequences | **COND** | the PDE never supplies `K` |
| Prop. `prop:highfreq` | `PartIIIHighFreq3D.cube_gradient_energy`, `cube_curvature_lower`; 1-D: `PartIIIAnalytic.highfreq_*` | none | periodic cube `(0,2π)³` | **PROVED** | the manuscript's constants |
| Thm. `thm:capacity` | `PartIIIAnalytic.capacity_law` | uniform second-derivative bound | any measure space | **COND** | none |
| Lemma `lem:boundary_variation` | `PartIII.directed_boundary_eq` (+ `PartIIIExtended.*`) | none | Boolean cube | **PROVED** | none |
| Thm. `thm:influence` | `PartIII.total_influence_le_dimension`, `PartIIIExtended.normalized_total_influence_le_n`; sharpness `PartIII.parity_total_influence` | none | Boolean cube | **PROVED** | none |
| Cor. `cor:var` | `PartIII.variation_class_vacuous` | none | Boolean cube | **PROVED** | none |
| Formal-status paragraph: encoder/decoder audit | `PhysicalAudit.unrestricted_encoder_trivializes`, `unrestricted_decoder_trivializes`, `PhysConst_polyEnc_eq_P_TM`, `physical_SAT_lower_bound_is_classical` | exact plane-wave solutions of the frozen PDE | 2-D box | **PROVED** | added in revision 2 |
| Formal-status paragraph: flux inequality, continuum | premise of `TransportCalculus.curvature_time_lower_bound` | flux inequality assumed | continuum | **ANALYTIC** (`wct-pde-transport-bound.md` §3) | not derived in Lean |
| Formal-status paragraph: flux inequality, lattice | `WCTLattice.hasDerivAt_flux`, `flux_bound`, `lattice_flux_inequality`, `lattice_curvature_time_bound` | solution of the lattice ODE; `γ > 0` | discrete torus `ℤ/Nℤ`, any `N, h` | **PROVED** (derived) | `D = ‖(Δ_h+κ)z‖`; constant `Γ` explicit and uniform in `N` |
| Formal-status paragraph: well-posedness | external `ReyesMath.Sobolev.global_wellposed`, `continuous_dependence`, `conservation`; bridge `lean/bridge/MathBridge.lean` | `γ > 0`, data in `H²(ℝ²)` | whole plane `ℝ²` | **PROVED** (external, verified) | not the torus model; see M3-T |
| Formal-status paragraph: uniform constants | `SpectralGap.no_uniform_poincare`, `wirtinger_sharp`; `WCTLattice.bandpass_le_ham`, `TransportCalculus.hamiltonian_controls_bandpass` | none | circles of length `L`; any `N` | **REFUTED** (uniform Poincaré); **PROVED** (uniform bandpass coercivity) | sharp constant `(2π/L)²` |

## Part II — *Discrete WCC ⇄ Turing equivalence* (`pvnp/papers/part-ii-discrete-wcc-turing-equivalence`)

| Statement | Lean declaration | Lean assumptions | Domain / dimension | Status | Differences |
|---|---|---|---|---|---|
| Def. `def:wcc_machine` | three models: `Discrete.WCC` (r = 1), `WCCR` (any `r ≥ 1`), `WCCD d` (`ℤ^(1+d)`) | — | 1-D; `(1+d)`-D | — | infinite quiescent lattice instead of finite `Λ_n`; identity encoding instead of polynomial-time `enc`; global accept/reject flags instead of `dec_n`. Radius 0 is excluded (`P_WCCR_zero`). |
| Lemma `lem:precision-stability` | — | — | — | **ANALYTIC** | — |
| Prop. `prop:local-tm` | `Discrete.TM.toWCC_step_encode` | none | 1-D | **PROVED** | real time (overhead factor 1) |
| Prop. `prop:deterministic-replay` | definitional (`WCC.run` is a function) | — | — | **PROVED** | — |
| Thm. `thm:wave-symbol-isomorphism` | — | compatibility hypothesis | — | **ANALYTIC/COND** | — |
| Prop. `prop:gandy-wcc`, Cor. `cor:gandy-wcc-correspondence` | — | — | — | **ANALYTIC** | — |
| Lemmas `lem:invariant`, `lem:one_step`, `lem:runtime`; Thm. `thm:tm_to_wcc` | `Discrete.TM.toWCC_step_encode`, `TM.toWCC_decides` | none | 1-D, radius 1 | **PROVED** | the Lean simulation is real time, stronger than two WCC steps per TM step |
| Thm. `thm:wcc_to_tm` | `WCC.toTM_decides` (r = 1, time `1+(T+1)(n+2T+5)`); `WCCR.toTM_decides` (any `r`, time `1+(T+1)(n+2r(T+1)+2r+1)`); `WCCDSweep.toTM_decides` (`ℤ^(1+d)`, every `d`, time `(128d+421)(n+2T+3)^(2d+3)`) | none | 1-D every radius; `(1+d)`-D radius-one Moore | **PROVED-R** | D-1 closed 2026-11-05 (`P_WCCD_eq_P_TM`, `NP_WCCD_eq_NP_TM`); new theorem, not attributed to earlier manuscript releases |
| Cor. `cor:pwcc_equals_pturing` | `Discrete.P_WCC_eq_P_TM`, `P_WCCR_eq_P_TM`, `P_WCCR_radius_invariant` | `r ≥ 1` | 1-D | **PROVED-R** | new Remark `rem:verified-scope` restricts the claim |
| Thm. `thm:np_equiv` | `Discrete.NP_WCC_eq_NP_TM`, `NP_WCCR_eq_NP_TM`, `NP_TM_verifier_to_WCC`, `NP_WCC_verifier_to_TM` | explicit witness polynomial, self-delimiting pairing | 1-D | **PROVED-R** | — |
| Lemmas `lem:bandlimit`, `lem:spatial_capacity`, `lem:lane_update_bound`; Thms. `thm:spacetime_capacity`, `thm:channel_capacity`; Prop. `prop:phys_step_ceiling`; Thm. `thm:conditional_np_safety` | counting core: `Packing.complex_receiver_packing`, `FourierTorus.torus2_bandlimited_packing`, `FourierReceiver.receiver_mode_count`, `Packing.capacity_bits_le` | declared receiver class; rest-energy and dimensional-lock hypotheses | bounded cavity / torus | **COND** | "bandwidth preserved" **REFUTED** (`FourierReceiver.cubic_quintic_generates_new_modes`); "packing ⇒ decision bound" **REFUTED** (`DecisionVsEncoding.promoted_bound_false`) |
| Lemma `lem:verifier-encoding` | `Discrete.NP_TM_verifier_to_WCC` | none | 1-D | **PROVED** | — |
| Thm. `thm:uniform-discrete-bijection` | `P_WCC_eq_P_TM`, `NP_WCC_eq_NP_TM` (+ radius-r) | fixed origin-marked encoding | 1-D | **PROVED-R** | for polynomial-time encoders the ⊇ inclusion is trivial (`unrestricted_encoder_trivializes_WCC`, `P_WCC_enc_id`) |
| Prop. `prop:conditional-classical-lift` | `Discrete.p_vs_np_discrete_transfer`, `lower_bound_transfer`, `p_vs_np_radius_transfer` | none | discrete | **PROVED** | — |
| Formal-status paragraph: encoders and advice | `Discrete.unrestricted_encoder_trivializes_WCC`, `advice_bit_trivializes` | none | 1-D | **PROVED** | added in revision 2 |

## Part I — *Curvature-bounded wave computation* (`pvnp/papers/part-i-curvature-bounded-wave-computation`)

| Statement | Lean declaration | Lean assumptions | Domain | Status | Differences |
|---|---|---|---|---|---|
| Prop. (curvature-confinement schema, l. 327); Conj. (symbolic separation, l. 431); Thm. (conditional symbolic separation, l. 510) | `Discrete.curvature_lower_bound_is_classical`, `SATV.SAT_curvature_transfer` | — | discrete | **COND / OPEN** | any discrete curvature lower bound is a classical one |
| Thm. `thm:psi-sat-completeness` | `SATV.encDense_mem_SAT_iff`, `R03.unsatisfied_clause_has_penalty` | dense encoding | finite | **PROVED-R** | penalty-functional form |
| Prop. `lem:dim-lock` (WIN-04) | — | — | `d = 4` | **ANALYTIC** | — |
| Prop. `thm:pwcc-neq-npwcc` (WIN-05) | `Discrete.p_vs_np_discrete_transfer`, `PhysicalAudit.physical_SAT_lower_bound_is_classical` | — | — | **COND** | proved to be at least as hard as P vs NP |
| Prop. `prop:collapse-grammar` (amended) | `PartISeparation.no_nontrivial_invariant_of_common_successor`, `invariant_constant_of_common_successor`; original `trivial_partition_invariant` | shared one-step successor for all state pairs; readout nonconstant | arbitrary observable state set and transition relation | **COND** (implication kernel formalized) | does not prove curvature implies mixing, language triviality, or rule non-identifiability |
| Prop. `prop:charged-encoder-barrier` (amended I-12) | `PartISeparation.PNP_SAT_physically_constant`, `category_error_claim_implies_classical`, `PhysicalAudit.PhysConst_polyEnc_eq_P_TM` | hypothetical P_TM = NP_TM; charged polynomial-time indicator encoders; restricted frozen WCT submodel | discrete input, constant physical field evolution with charged encoder | **COND** (exact implication) | A universal SAT rail obstruction is incompatible with the hypothetical equality in this model; neither P=NP nor P!=NP is proved |
| Prop. `prop:explicit-state-witness-size` (amended I-20) | `PartISeparation.Kc_le`, `high_K_not_poly_witness` | partial decoder admits literal descriptions with overhead c | finite binary state descriptions and polynomial witness budget q(n) | **PROVED** (size obstruction) | Distinct short certificates may exist; physical preparation/verification/decision costs and uniform lower bounds are separate, open obligations |
| Hyp. `hyp:dimensional-lock` | refuted variants: `DecisionVsEncoding.promoted_bound_false`, `PartIIIAnalytic.zero_cost_counterexample` | — | — | **OPEN** (as stated); **REFUTED** (packing form) | — |
| Lemma `lem:local_growth` (amended) | `PartILocality.supp_step_subset`, `supp_iterate_subset`, `support_poly_bound`; counterexamples `linear_growth_false_d2`, `local_growth_needs_quiescence` | quiescent background and finite initial support | `ℤ^d`, any finite d and radius r | **PROVED** | support grows within the radius-rt cone; volume bound `|A|(2rt+1)^d`, not linear in t for d > 1 |
| Lemma `lem:clause_flip` | — | — | — | **ANALYTIC** | — |
| Hyp. `prop:locked-expander-full` (I-32) | `InterfaceScope.expanderGrowthT_iff`, `sat_decider_zero_separator`, `expanderGrowth_SAT_exhaustive_false`, `expanderGrowth_poly_iff`; `ExpanderInterface.expanderGrowth_SAT_iff`; necessary bound `InterfaceComplexity.interface_activity`, `ActivityTradeoff.bounded_activity_exponential`; Definition L.2 class `LockedExpanderScope.expanderGrowthNU_iff`, `expanderGrowthNU_SAT_iff`, `expanderGrowthNU_SAT_P_ne_NP`; stationary semantics `StationaryWitness.stationaryGrowth_iff`, `stationaryGrowth_SAT_P_ne_NP` | charged constant devices with temporal charge `T`; exhaustive-search decider `ControlledSAT.satTM_decides` | frozen torus; separator measure of `∂{Re ψ > 0}` | **REFUTED** (time-unbounded scope); **OPEN** (polynomial scope, equivalent to `SATLowerBound`; polynomial-description scope of Definition L.2, equivalent to `SAT_dense ∉ Ppoly` in the frozen model and in the published stationary semantics) | a `SAT_dense` decider with temporal charge `O(n³2ⁿ)` has separator measure `0`; the activity bound is polynomial |
| Hyp. `prop:locked-expander-full` (I-32), encoding-uniform reading, and the circuit route to `conj:wcc_depth` (I-16): a representation-independent resource invariant | `InvariantRegression.program_transfer_admissible`, `not_Ppoly_of_invariant`, `circuitComplexity_bounded`, `superpoly_circuitComplexity_iff`, `circuitComplexity_program_iff`, `exists_admissible_not_Ppoly_iff`, `effZero_of_Ppoly`, `effZero_of_NP_TM`; regression tests `halfResid_fails`, `minResid_fails`, `resid_qf_ge`, `mobSupp_fails`, `resid_le_two_pow_card` | properties (2) and (3) of the invariant, for the transfer | admissible formula families and their effective zero sets; truth-table invariants | **COND** (program); **REFUTED** (circuit bound for `halfResid`, `minResid`, `mobSupp`) | for circuit complexity, property (3) on some admissible family is exactly `SAT_dense ∉ Ppoly`; the three candidates have exponential value on effective zero sets in `P/poly`. See `invariant-regression-20261204.md` |
| Published Props. L.3, L.6, L.11 (Zenodo 17743607, pp. 95–103), literal reading: inputs are the assignments of a fixed instance `F_n` (proof of L.3, Step 2, p. 96) | `StationaryWitness.published_L3_refuted`, `published_L3_literal_false`, `constDevice_witness`, `constDevice_reads`, `const_isStationary`; `LockedExpanderScope.lockedExpander_literal_false`, `lockedExpander_zero_separator`, `assignLang_mem_Ppoly`, `mem_assignLang_iff`; Step 1 `locked_solutions_card_le_two`; Step 3 `two_mul_card_edges_le` | formula families with polynomially many clauses | published stationary semantics (`E₀`, `Θ`, weak stationary points under Dirichlet pin data, any dimension and domain) and the frozen readout model; constant devices meeting Definition L.2 | **REFUTED** | evaluation of a fixed formula has polynomial-size circuits, so an admissible constant encoder reads correctly from every witness and has a stationary witness with `Θ ≡ 0` and no interface; edge locks on a connected graph allow at most two solutions; bounded degree gives at most `dn/2` cut edges. See `i32-published-scope-20261203.md` |
| Published Lemma K.5, Lemma L.13, Theorem L.14, Corollary L.15 (pp. 89–90, 104–105) | `StationaryWitness.published_L13_refuted`; `LockedExpanderScope.lemmaL13_inconsistent_with_L9`, `theoremL14_transfer`, `not_Ppoly_of_exp_lower_bound`, `separator_curvature_deduction` | none for K.5/L.13 in the stationary semantics; Lemma L.9 (p. 101) as the hypothesis `hL9` on an abstract cost for the transfer | stationary semantics; any cost measure | **REFUTED** (K.5 and L.13); **OPEN** (L.14) | every input of the admissible constant device has a witness with curvature cost `0`, so `C_Θ(F_n) = 0`; independently, L.13 fails for every cost obeying L.9. L.9 is the compatibility hypothesis of L.15, and under it L.14 implies `SAT_dense ∉ Ppoly` and `P_TM ≠ NP_TM`. The deduction `L.10 ∧ L.11 ⇒ L.13` is valid; both premises fail |
| Published Lemma K.4, Lemma L.1, Lemma L.10 (pp. 88, 94, 102): separator–curvature inequality | `StationaryWitness.lemmaL1_refuted`, `lemmaL10_refuted`, `affine_isStationary`, `affine_interface`, `clampEval_lipschitz` | pin data `ψ(0) = ψ₀`, `ψ(1) = ψ₁` | published stationary semantics, `Ω = (0, 1)`, `d = 1` | **REFUTED** (`d = 1`) | the affine pin profile is a weak stationary witness with `Θ ≡ 0` and one interface point (`H⁰ = 1`), so no `κ₀ > 0` works; the same profile is a paper counterexample for `d = 2, 3` |
| Conj. `conj:wcc_depth` | `Discrete.lower_bound_transfer`, `SATV.SAT_dense_mem_NP_TM` | — | discrete | **OPEN** | the conjecture implies `P ≠ NP`; it is equivalent to `P ≠ NP` given Cook–Levin (CL-1) |
| Published Conjecture 9.3 (Zenodo 17743607, p. 28), first sentence: a fixed WCC machine `W_SAT` all of whose accepting trajectories on inputs of size `n` have length `≥ exp(c nᵏ)` for infinitely many `n` | `PublishedWCCDepth.published_conj93`, `W_SAT_answer`, `W_SAT_decides`, `W_SAT_accepting_long`, `W_SAT_accepts_iff`, `mem_SAT_dense_at_length`, `published_conj93_witnessed`; "Equivalently" clause `published_conj93_equivalence_iff`, `published_conj93_second_iff` | none for the first sentence | discrete WCC of Part II (radius one, finite alphabet, quiescent blank) | **PROVED** (first sentence); **OPEN** (second sentence and the asserted equivalence, each exactly `P_TM ≠ NP_TM`) | `W_SAT` runs a delay loop of `2ⁿ − 1` iterations before the exhaustive-search decider; it decides `SAT_dense` and answers every input of length `n` at one step `≥ 2ⁿ`, so `c = log 2`, `k = 1`. One slow machine gives no lower bound for other machines. See `i16-published-scope-20261204.md` |
| I-2, search reading: states encoding SAT witnesses are constructed by a polynomial-time machine of `def:tm` | `SATSearchNative.SAT_search_native`, `SAT_search_of_P_eq_NP`; `SATDecideNative.SAT_dense_mem_P_TM_of_search`, `decide_run`, `decides`, `P_eq_NP_iff_SAT_search`, `P_ne_NP_iff_no_SAT_search`; unique-witness reading `UniqueSAT`, `unique_search_of_P_eq_NP`, `P_ne_NP_of_no_unique_search` | none | manuscript machine `MTM` (Part II `def:tm`), output convention `MTM.Shows` | **PROVED** (equivalence with `P_TM = NP_TM`); **OPEN** (the reading itself, exactly `P_TM ≠ NP_TM`) | search and decision for dense CNF-SAT are equivalent on the native machine in both directions; the unique-witness reading implies `P_TM ≠ NP_TM`, with the converse open. See `native-search-to-decision-20261204.md` and `native-decision-from-search-20261204.md` |
| Part I App. A, proof of Prop. "Uniform symbolic verification" (I-29): "a standard multitape Turing implementation is polynomial-time" | `MultiTape.P_multi_eq_P_TM`, `FP_multi_iff_FP`, `P_multi_subset_P_TM`, `P_TM_subset_P_multi`; `MultiTape.Sim.simulate`, `round`, `init_phase`, `finish`; `ofMTM_run` | none | machines with finitely many tapes (`MultiTape.KTM`) and the manuscript machine `MTM` (Part II `def:tm`) | **PROVED** | a `KTM` halting at time `t` is simulated by an explicit `MTM` within `2t² + (2n + 7)t + 3n + 6` steps with the same answer and output; polynomial-time multitape machines decide exactly `P_TM` and compute exactly `PartIIUniform.FP`. See `multitape-correspondence-20261204.md` |
| Prop. `prop:internal_sep_conditional` | `Discrete.p_vs_np_discrete_transfer` | conjecture `conj:wcc_depth` | discrete | **COND** | — |
| Props. `thm:separator_curvature`, `thm:mass_complexity`, `thm:padding_stability` | `Discrete.conditional_interface_bound`, `telescoping_bound`, `conditional_additive_storage` | explicit premises | abstract | **COND** | — |
| Prop. `thm:np-type-conditional` | `Discrete.curvature_lower_bound_is_classical` | — | — | **COND** | — |
| Prop. `cor:P-neq-NP-conditional` | `Discrete.p_vs_np_discrete_transfer` | — | — | **PROVED** (bridge); no separation | — |
| Thms. `thm:P-equivalence`, `thm:NP-equivalence` | `Discrete.P_WCC_eq_P_TM`, `NP_WCC_eq_NP_TM`, radius-r versions | — | 1-D | **PROVED-R** | — |
| Thm. `thm:supplied-assignment-in-P` | `Discrete.SATV.V_SAT_mem_P_TM` | dense encoding | discrete | **PROVED** | — |
| Prop. `thm:curv-bdd-sep` | `PhysicalAudit.physical_SAT_lower_bound_is_classical` | — | — | **COND** | — |

## Proof barriers (issue #100; not manuscript statements)

| Barrier | Lean declaration | Lean assumptions | Model | Status | Notes |
|---|---|---|---|---|---|
| Relativization, separating oracle (Baker–Gill–Solovay) | `Relativization.bgs_separation`, `exists_separating_oracle` | polynomially bounded query algorithms | adaptive oracle queries | **PROVED** | covers every machine whose oracle access is counted per query |
| Relativization, collapsing oracle | `Relativization.selfOracle_pad`, `collapse`, `relativization_barrier` | polynomially bounded nondeterministic query algorithms | adaptive oracle queries | **PROVED-R** | `NP^A ⊆ P^A` for oracle TMs also needs the padding map in `FP` (not formalized) |
| Natural proofs (Razborov–Rudich) | `NaturalProofs.natural_proofs_barrier`, `no_natural_SAT_proof`; soundness `satLowerBound_of_natural` | `ExpSecure` keyed family with `n^e`-size circuits (explicit premise) | `Circuits` | **COND** | non-adaptive distinguishers |
| Algebrization, query core (Aaronson–Wigderson) | `Algebrization.exists_vanishing_extension`, `algebraic_query_lower_bound`, `no_algebraic_OR`; contrast `midpoint_detects` | none | any field; multiquadratic extensions | **PROVED** | class-level statements cited |
| Model invariance and transfers | `LowerBoundFramework.target_invariance`, `conservation_constrained_iff`, `transfer_circuit`, `transfer_natural`, `crossing_not_separating`, `barriers` | none | repository models | **PROVED** | matrix in `barrier-framework-20261201.md` |

## Foundations: well-posedness and the time-bounded diagonal (Phase XXXIII; not manuscript statements)

| Statement | Lean declaration | Lean assumptions | Model | Status | Notes |
|---|---|---|---|---|---|
| Arithmetical normal form: `P_TM ≠ NP_TM ↔ ∀ c k, ∃ x, R c k x = false` (Π₂), and the Σ₂ form of `P_TM = NP_TM` | `WellPosed.P_ne_NP_iff_forall_exists`, `P_eq_NP_iff_exists_forall`, `P_ne_NP_iff_forall_exists_nat`, `P_eq_NP_iff_exists_forall_nat`, `satLowerBound_iff_forall_exists`, `SAT_dense_mem_P_TM_iff_exists_forall` | none | single-tape TM, table codes | **PROVED** | `R` is a compiled, evaluated Boolean function; `Primrec` is not formalized (C13.5) |
| Non-degeneracy of the formulation | `WellPosed.R_nonconstant`; frozen contracts `P_TM_contract`, `NP_TM_contract`, `step_contract`, `out_contract`, `answerOf_contract`, `shift_contract`, `SAT_dense_contract`, `SATLowerBound_contract` | none | single-tape TM | **PROVED** | the contracts hold by `rfl` |
| Time-bounded diagonal: no single-tape machine decides `hierDiag` within any bound eventually `≤ (n+2)^n` | `WellPosed.hierDiag_not_decided_within`, `hierDiag_not_mem_P_TM` | none | single-tape TM | **PROVED** | unconditional; not about SAT; relativizes; the upper half (C13.4) is open |
| `hierDiag ∈ NP_TM → P_TM ≠ NP_TM` | `WellPosed.P_ne_NP_of_hierDiag_mem_NP_TM` | `hierDiag ∈ NP_TM` | single-tape TM | **COND** | the premise is open and would itself imply the separation |

## I-2, I-16 and I-32: relationship, mechanism and invariants (Phase XXXIV)

| Statement | Lean declaration | Lean assumptions | Model | Status | Notes |
|---|---|---|---|---|---|
| I-2 (NP-verified families) ↔ I-16 ↔ I-32 (charged constant class) ↔ `P_TM ≠ NP_TM` ↔ `∀ c k, ∃ x, R c k x = false`; I-32 (non-uniform) ↔ `SAT_dense ∉ P/poly`, which implies I-16 | `ObligationCore.obligations_core` | none | single-tape TM, discrete WCC, frozen constant devices | **PROVED** | proves no obligation; I-16 is the weakest of the three |
| Coherent clause superposition with a polynomial readout of degree `< m` misclassifies a Tseitin chain formula over `m+1` variables; no such device decides satisfiability | `InterferenceOrder.WaveDevice.fails`, `WaveDevice.not_decides`, `WaveDevice.quadratic_fails` | none | arbitrary clause fields in `ℂ^M`, arbitrary linear evolution, real polynomial readout | **PROVED** | refutes the I-2 mechanism, not I-2 |
| Readout degree `m` decides every chain formula over `m+1` variables | `InterferenceOrder.chainDevice_decides` | none | same | **PROVED** | the degree bound is exact |
| `r` rounds of degree-`q` updates and a degree-`d` readout fail once `q^r d < m` | `InterferenceOrder.NonlinearDevice.fails` | none | polynomial-update dynamics | **PROVED** | one Euler step of the frozen equation has `q = 5` |
| The slice of `SAT_dense` at length `6(m+1)²` has threshold degree `≥ m` | `InterferenceOrder.SAT_dense_no_threshold` | none | bit-level language | **PROVED** | Minsky–Papert phenomenon through Tseitin chains |
| `PARITY ∈ P_TM` has maximal threshold degree and maximal separator measure `n 2ⁿ`; neither property is useful against `P/poly` | `CubeInterface.PARITY_mem_P_TM`, `order_lower_bound_in_P`, `orderAtLeast_not_useful`, `PARITY_interface`, `bigInterface_large`, `bigInterface_not_useful` | none | single-tape TM; Boolean cube | **PROVED** | unconditional; constructivity not formalized |
| Parity duality `B→(f) + B→(f ⊕ PARITY) = n 2ⁿ` | `CubeInterface.directed_add_twist` | none | Boolean cube | **PROVED** | total influence `I(f ⊕ χ) = n − I(f)` |
| Cube reading of I-32 holds for `SAT_dense` (`c₀ = 1/2`, `γ = 1/3`) and for `PARITY` | `CubeInterface.cubeGrowth_SAT_dense`, `cubeGrowth_PARITY`, `cubeGrowth_not_separating` | none | Boolean cube | **PROVED** | does not separate `P_TM` from `NP_TM` |

## Unified dimensional and representation obstruction (Phase XXXV)

| Statement | Lean declaration | Lean assumptions | Model | Status | Notes |
|---|---|---|---|---|---|
| A re-encoding-invariant property separating `SAT_dense` from a nontrivial polynomial-time language exists iff `P_TM ≠ NP_TM` | `RepresentationInvariance.separating_invariant_iff`, `pequiv_of_mem_P_TM`, `mem_P_TM_iff_FP_decide` | none | single-tape TM, Part II FP | **PROVED** | the forward direction is the content; the backward witness is `(· ∉ P_TM)` |
| The cube excess (I-32) and the interaction-order excess (I-2) are not invariant under polynomial-time equivalence | `RepresentationInvariance.cubeExcess_not_invariant`, `orderExcess_not_invariant`, `parity_equiv_firstBit`, `firstBit_interface` | none | Boolean cube | **PROVED** | `PARITY` and `firstBit` are equivalent with different measures |
| Transfer criterion: lower bounds in `R` exclude `P_TM` membership for every language iff `R` is complete | `ResourceTransfer.Rep.transfer_iff`, `Rep.transfer_to_TM_iff`, `Rep.transfer_to_TM_iff_at` | none | any representation with charged cost | **PROVED** | the necessary and sufficient condition |
| Confinement dichotomy: a sound representation is complete with `LowerBound SAT_dense ↔ P_TM ≠ NP_TM`, or has a lower bound for a language of `P_TM` | `ResourceTransfer.Rep.confinement_dichotomy`, `Rep.separating_lowerBound_iff`, `tmRep_poly`, `rdevRep_lowerBound`, `ObstructionGraph.class_dichotomy` | soundness (`Poly ⊆ P_TM`) | any representation | **PROVED** | both branches occur |
| A complete representation with a superpolynomial `SAT_dense` lower bound exists iff `P_TM ≠ NP_TM` | `ResourceTransfer.four_properties_iff`, `P_ne_NP_of_complete_lowerBound` | none | any representation | **PROVED** | registry C9.3 stays open |
| Over a family of sound representations with a complete member, polynomial optimal cost `inf_i C_i` is exactly `P_TM`, and a superpolynomial optimal-cost bound for `SAT_dense` holds iff `P_TM ≠ NP_TM` | `ResourceTransfer.optimal_class`, `optimal_lowerBound_iff` | soundness of every member, one complete member | any admissible family | **PROVED** | the representation-independent bound is the classical question |
| Separator measure of a cell-constant field on `[0,L)²` is at most `2(⌊L/h⌋+1)L` | `GeometricConfinement.sep_le_mesh_real`, `frontier_subset_grid` | `h > 0` | fields `ℝ² → ℂ`, mesh semantics | **PROVED** | independent of the number of configurations |
| Vacuity: with polynomial box and resolution, I-32 holds iff the class has no decider (natural and real exponent) | `GeometricConfinement.growth_iff_of_poly_bound`, `meshGrowth_iff`, `meshGrowthReal_iff`, `mesh_class_decides_PARITY` | polynomial side and inverse spacing | any device class | **PROVED** | non-vacuity witness: the constant class decides `PARITY` |
| Local check systems on `(Fin L)^(D+1)` have single-flip codeword paths of energy `≤ (r+1) q L^D` | `LocalityBarrier.barrier_path`, `grid_barrier`, `grid_slab_pow` | spread `r`, degree `q` | classical check systems | **PROVED** | sublinear `n^(D/(D+1))`; the complete code needs `⌊n/2⌋⌈n/2⌉` (`complete_barrier`) |
| `L ∈ P_TM` iff a one-cell, one-bit, radius-0, dimension-1 uniform machine decides `L` at lattice time 0 | `ResourceTransfer.mem_P_TM_iff_oneBit`, `lattice_zero_infinity`, `P_stat_eq_P_TM` | none | Part II uniform machine | **PROVED** | stationary = dynamic |
| `P_WCCD d` is independent of `d`; `SAT_dense ∉ P_WCCD d ↔ P_TM ≠ NP_TM` | `ResourceTransfer.dimension_invariance`, `SAT_not_mem_WCCD_iff` | none | discrete WCC | **PROVED** | |
| Obstruction graph (conjunction of the above with the uncharged-encoder unsoundness) | `ObstructionGraph.obstruction_graph`, `edge_complete_classes`, `uncharged_encoder_unsound` | none | all models above | **PROVED** | proves no obligation |

## Not claimed anywhere

Classical `P ≠ NP`, a physical `P ≠ NP`, any universal SAT lower bound, and any
curvature-preserving physical realization of the discrete WCC.
