# Published-papers ledger: Parts I–III as published (30 November 2026)

**Specification.** This ledger audits the three papers as published:

| Part | Record | PDF | Pages |
|---|---|---|---|
| I | [Zenodo 17743607](https://doi.org/10.5281/zenodo.17743607) | `P v. NP.pdf`, created 27 November 2025 | 119 |
| II | [Zenodo 17732642](https://doi.org/10.5281/zenodo.17732642) | `pvnp_turing.pdf`, created 27 November 2025 | 36 |
| III | [Zenodo 17783074](https://doi.org/10.5281/zenodo.17783074) | `THE P vs NP PROBLEM IS NOT MATHEMATICAL.pdf`, created 1 December 2025 | 18 |

The papers are not modified. The sources in `pvnp/papers/*/main.tex` are revisions. Their earliest
committed state (`95af126`, 27 October 2026) already replaces published theorems with conditional
statements and dated addenda (for example "WIN-05: conditional physical-WCC separation" in place of
Part I Theorem 5.6). `manuscript-lean-inventory.md` audits those revisions. Its Exact counts
therefore do **not** describe the published papers. This ledger does.

**Categories.** Every published result is placed in exactly one category.
- **E: exact verification.** The published statement, with its own hypotheses, quantifiers and
  definitions, is a kernel-checked theorem. **E(c)** marks a result the paper itself states as a
  conditional; the conditional is verified exactly, and its premises are separate obligations.
- **P: partial verification.** Only a named part, or a corrected, amended or restricted version, is
  kernel-checked. The difference is stated.
- **R: genuine refutation.** The published statement, or the implication it states, is false. A
  kernel-checked counterexample satisfies the published hypotheses (`published-refutations.md`
  gives the hypothesis checks for the new refutations).
- **U: unresolved proof obligation.** No proof and no counterexample exists. The open problem or
  missing step is named.
- **N: no formal statement.** Heuristics, statements of intent, or undefined terms; no proof
  obligation can be extracted.

No percentage in this ledger refers to the revised manuscripts.

## 1. The computational model, and whether `RDev` represents it

| Component | Published papers | Active Lean pathway | `RDev` (PR #128, `EvalBudget.lean:226`) |
|---|---|---|---|
| Configurations | I §5.1: `ψ : Λ → ℂ`, finite `Λ ⊂ ℤ^d`, `d = 2, 3`. I App. M.1: `Cl₁,₃`-valued. I App. M.3, II: finite-state cells `C_t : Λ_n → S`. | `PVNP.Discrete.WCC`, `PartIIUniform.UWCC` (finite state, radius `r`, any `d`) | an `H²` field on the 2-torus |
| Dynamics | I §5.1: any `r`-local update with `E[ψ_t] < ∞`. I App. M.1: "U derived from `L_WCT`", no equation. I App. M.3, II: a finite-state local rule. | the finite-state local rule | the frozen PDE `iψ_t = (Δ+κ)²ψ − β|ψ|²ψ + γ|ψ|⁴ψ`, fixed at the 2 November 2026 model freeze (`physical-model-freeze.md`) from the author's separate WCT software; **not stated in Parts I–III** |
| Curvature | I §5.1, App. M.1: `Θ[ψ] = −Δψ/(ψ + εe^{−α|ψ|²})`. I (14): `Φ = Σ_y |∇ψ|² + |Θ|²`. III Def. 2.1: `C_Θ(ψ) = ∫|Δψ/(ψ+ε)|²`. | `Published.theta`, `Published.Phi`, `Published.PartIII.costIII` (new). Earlier proxies: integer second differences (`DiscreteCurvatureRail`), the revised `Θ_ε` (`PartIIIAnalytic`). | — |
| Encoding | I §5.3: phases `0`/`π` per variable region. I App. M.1: GA rotor phases, injective. I App. M.3: `enc : Σ* → S^{Λ_n}`. I §2.3: clause kernels `χ_i e^{iφ_i}`. | `WCC.init`, UWCC encoders | raw input words, word `2j` in the real part and word `2j+1` in the imaginary part of mode `j` (`EvalBudget.lean:290–298`); **introduced in Phase XXXII** |
| Readout | I §2.3, §4.1: phase locking `∇φ → 0`, `|ψ|² → max`. I App. M.1: an output cell or region. I App. M.3: `dec(C_t)`. | `WCC.outCfg`, UWCC decoders | `Jdet = ∫χ|ψ|²` (`TorusFlux.lean:46`), phase-blind; **introduced in formalization** (Phase VI) |
| Rails | I Def. 5.1: `E < ∞`, `dim_eff ≤ 3`. I App. M.1: `E_WCT ≤ K(n)`, `‖ψ‖ ≤ B(n)`. I Def. M.9: `E_WCT ≤ |x|^k`. | `Published.PcurvPub` (Def. M.1, new) | margins `e^{−poly}`, polynomial horizon |

**Verdict.** `RDev` does not represent the WCC class of the papers. Three of its features were introduced
during formalization: the frozen equation, the phase-blind detector, and the real/imaginary word
packing. The papers' class is the discrete finite-state lattice model of Part I App. M.3 and Part II.
The papers' readouts include phase-sensitive ones. In particular, the logic functional of I §5.3 depends
on absolute phases.
- PR #128 (`restricted_subset_P_TM`) and PR #129 (`restricted_ssubset_P_TM`) hold for `RDev` and
  for nothing wider. The phase obstruction of #129 relies on two of those formalization choices.
- Neither result bears on a claim of Parts I–III.

## 2. The published theorem inventory

### Part I, main text (25 results)

| Result | Cat. | Lean | Note |
|---|---|---|---|
| Prop. 2.1 (schema) | E(c) | `PartISeparation.complexity_schema` | premise (1) open |
| §2.3, §4.1 phase-locking criterion | N | — | limits, evolution and encoding unspecified (formal variants: `SATDynamics.*`) |
| Conj. 4.1 | U | `NonconstructibleFamily.npFamily_separation_iff` | for NP-verified families, exactly `P_TM ≠ NP_TM` |
| Thm. 4.2 | E(c) | `PartISeparation.conditional_symbolic_separation` | premise (2) open |
| §4.3–4.4 classical corollary | E | `P_WCC_eq_P_TM`, `NP_WCC_eq_NP_TM`, `PartISeparation.conditional_bridge_WCC` | premises proved |
| **Thm. 5.3** ψ-SAT completeness | **R** | `Published.PsiSat.published_thm53_false_distinct` | printed score inverts negated literals; the corrected encoding is proved separately (`PartIPsiSat.psi_sat_completeness`) |
| Lemma 5.5 dimensional lock | U | `PartIDimLock.win04_gaussian` | the proof's Sobolev step is refuted; `dim_eff` is undefined; on a finite lattice `E < ∞` always |
| **Thm. 5.6** `P_WCC ≠ NP_WCC` | **U** | `Published.published_internal_separation_iff_SATLowerBound` | exactly `P_TM ≠ NP_TM` |
| Prop. 6.3 | U | `PartISeparation.no_nontrivial_invariant_of_common_successor` | only an amended conditional form is proved |
| Remark after Prop. 6.3 | E | `P_WCC_eq_P_TM`, `Published.PcurvPub_eq_P_TM` | within the rail, `P_WCC = P_Turing` |
| Hyp. 7.1 | U | — | stated as a hypothesis |
| §7.4 charged-encoder barrier | U | `PartISeparation.PNP_SAT_physically_constant` | only an amended conditional form is proved |
| Lemma 9.1 | R | `PartILocality.local_growth_needs_quiescence`, `linear_growth_false_d2` | the amended bound `(2rt+1)^d` is proved |
| Lemma 9.2 | E | `PartILocality.clause_flip_local` | |
| Conj. 9.3 | U | `PartISeparation.WCCDepth_iff_not_P_TM` | exactly `3-SAT ∉ P_TM` |
| Prop. 9.4 | E(c) | `PartISeparation.internal_sep_conditional` | premise: Conj. 9.3 |
| Conj. 10.1 | U | — | |
| Thm. 11.1 | U | — | published hypotheses: finite `H^{d−1}(∂R)` and uniform expansion. The proof uses the separator inequality (refuted, L.1) and interface growth (open, L.3). A conditional variant is `conditional_interface_bound`. |
| Thm. 11.2 | E | `telescoping_bound`, `ManuscriptRemarks.valid_telescoping` | |
| Thm. 11.4 | E | `ManuscriptRemarks.padding_stability` | |
| Prop. 12.1 | R | `PartISeparation.state_separation_not_language_separation` | |
| Prop. 13.1 | R | same | |
| Prop. 14.1 | R | `PartISeparation.accepted_language_not_in_NP_diff_P` | |
| §16.2 universal scope | R | `PartISeparation.universal_scope_counterexample` | |
| Lemma 17.1 | N | — | a statement of intent ("no equivalence theorem is yet claimed") |

### Part I, appendices (32 results)

| Result | Cat. | Lean | Note |
|---|---|---|---|
| Thm. A.1 | P | `SATV.V_SAT_mem_P_TM`, `PartIPsiSat.uniform_symbolic_verification` | the clause check is proved; the overlap and entropy tests against the undefined target `q*_ϕ` are not formalized |
| Lemma A.4 | N | — | heuristic |
| Lemma A.5 | P | `PartIPsiSat.psi_sat_completeness` | proved for the corrected encoding; the published verifier A's tests are not formalized |
| Lemma B.2 | U | — | not formalized (true for finite-state local rules) |
| Lemma E.2 | U | `NonconstructibleFamily.unrestricted_family_separation`, `npFamily_separation_iff` | trivially true with unrestricted verification; with NP verification, exactly `P_TM ≠ NP_TM` |
| Thm. E.3 | U | same | same |
| Thm. E.4 | R | `PartISeparation.state_separation_not_language_separation` | the class inference fails |
| Thm. I.1 | R | same | the class inference fails; the single-input clause is also false (not separately formalized) |
| Lemma K.3 | P | `Published.PcurvPub_eq_P_TM` | proved for finite-precision discrete realizations; the continuum gate stencils are not formalized |
| Lemma K.4 | U | — | not formalized as stated (domain-dependent `κ₀`); the uniform form is L.1 |
| Lemma K.5 | N | — | per instance it is one bit, decided by a constant machine |
| Thm. K.6 | U | `Published.PcurvPub_eq_P_TM` | implies `SAT ∉ P_TM` |
| Lemma L.1 | R | `SeparatorFrozen.no_uniform_separator_price` | |
| Prop. L.3 | U | `ExpanderInterface.expanderGrowth_SAT_iff` | for dense SAT in the charged constant class, exactly `P_TM ≠ NP_TM` |
| Lemma L.4 | E | `ManuscriptRemarks.padding_stability` | |
| Lemma L.5 | U | — | not formalized (continuum elliptic stencils) |
| Prop. L.6 | U | as L.3 | |
| Lemma L.7 | E | as L.4 | |
| Thm. L.8 | E(c) | `curvature_lower_bound_is_classical` | |
| Lemma L.9 | P | as K.3 | |
| Lemma L.10 | R | as L.1 | |
| Prop. L.11 | U | as L.3 | |
| Lemma L.12 | E | as L.4 | |
| Lemma L.13 | U | — | its proof uses L.10 (refuted) and L.11 (open) |
| Thm. L.14 | U | `Published.PcurvPub_eq_P_TM` | implies `SAT ∉ P_TM` |
| Cor. L.15 | E(c) | `PartISeparation.conditional_bridge_WCC` | |
| Thm. M.6 | E | `PartIIUniform.P_disc_eq_P_TM`; `Published.PcurvPub_eq_P_TM` | also for the curvature-bounded class of Def. M.1 |
| Thm. M.7 | E | `PartIIUniform.NP_disc_eq_NP_TM`; `Published.NPcurvPub_eq_NP_TM` | also for Def. M.2 |
| Lemma M.8 | N | — | "exploring the clause-signature space" is undefined; derived from the stated assumptions (i)–(iii) |
| **Lemma M.10** | **R** | `Published.not_lemmaM10` | for every polynomial-size formula family |
| Thm. M.11 | U | `Published.thmM11_conclusion_iff`, `thmM11_step2_fails` | its premise M.10 is refuted, so the implication holds only vacuously; (19) is exactly `P_TM ≠ NP_TM`; Step 2 fails for the Def. M.1 rail (the pure-power rail of Def. M.9 is not formalized) |
| §M.3 toroidal locking | P | `SpatialLocking.sat_iff_locked` | proved for the formalized locking configurations; the published "toroidal ψ-electron structure" is undefined |

### Part II (24 results)

| Result | Cat. | Lean (inventory row) | Note |
|---|---|---|---|
| Lemma 0.1, Prop. 0.2, Prop. 0.3 | E | II-1, II-2, II-3 | |
| Thm. 1.5, Prop. 1.7, Cor. 1.8 | E | II-4, II-6 | |
| Lemma 1.13 | R | II-7 (`rightMTM`) | "all `t ≥ 0`" fails when the head leaves `Λ_n`; the amended form is proved |
| Lemma 1.14 | P | II-8 | amended statement |
| Lemma 1.15, Thm. 1.16 | E | II-9, II-10 | |
| Thm. 1.17, **Cor. 1.18** | P | II-11, II-12 | proved with `T_M(n) ≤ c·max(n,1)^k`. The printed Def. 1.10, `T_M(n) ≤ c nᵏ` for all `n`, makes `P_Turing = {∅, Σ*}` (`PartIITuring.P_Turing_lit_eq`). |
| Thm. 2.5 | E | II-13 | the verifier definition has no `n = 0` defect |
| Lemma 3.4, Lemma 3.7 | E | II-18, II-20 | hypotheses as published |
| Lemma 3.5 | P | II-19 (`PartIIManuscript.spatial_capacity`) | proved for the periodic cube; published for any bounded cavity |
| Thm. 3.8, Thm. 4.1 | P | II-21, II-22 (`spacetime_capacity`) | the lane bound and the independent-lane count are explicit hypotheses |
| Prop. 4.3 | P | II-23 (`phys_step_ceiling`) | the capacity bound is a hypothesis |
| Thm. 4.4 | E(c) | II-24 | |
| Lemma 5.4, Lemma 5.5 | E | II-14, II-10 | |
| Lemma 5.6, Thm. 5.7 | P | II-11, II-15 | as Cor. 1.18 (corrected `P_Turing`) |

### Part III (13 results)

| Result | Cat. | Lean | Note |
|---|---|---|---|
| **Lemma 2.2** | **R** | `Published.PartIII.published_lemma22_false`, `published_lemma22_hyp` | |
| **Prop. 2.3** | **R** | `Published.PartIII.published_prop23_false_sum` | published §2.2 encoding; single-field variant `published_prop23_false` |
| Cor. 2.4 | N | — | rests on Lemma 2.2 |
| §2.4 claim | U | `P_WCC_eq_P_TM`; `published_internal_separation_iff` | its first equality, `P_WCC = P`, is proved; the separation is exactly `P_TM ≠ NP_TM` |
| Thm. 2.5 | U | `published_internal_separation_iff`, `thmM11_conclusion_iff` | exactly `P_TM ≠ NP_TM` |
| Lemma 5.1 | N | — | |
| **Thm. 5.2** | **R** | `Published.PartIII.published_thm52_false_sum`, `published_thm52_false` | the reading with walls inside one connected field is not formalized |
| Thm. 5.3 | U | `published_internal_separation_iff` | exactly `P_TM ≠ NP_TM`; its proof uses Thm. 5.2 |
| Thm. 6.3 | E | `telescoping_bound` (III-13) | |
| Cor. 6.4 | U | — | rests on Thm. 5.2 (refuted); its conclusion implies `P_TM ≠ NP_TM` |
| Cor. 6.5 | N | — | |
| Thm. 7.1 | E | III-6 (`UWCC`) | |
| Thm. 8.4 | N | — | Def. 8.2 is informal |

### Counts by category

| Paper | Results | E | E(c) | P | R | U | N |
|---|---|---|---|---|---|---|---|
| Part I, main text | 25 | 5 | 3 | 0 | 6 | 9 | 2 |
| Part I, appendices | 32 | 5 | 2 | 5 | 5 | 12 | 3 |
| Part II | 24 | 13 | 1 | 9 | 1 | 0 | 0 |
| Part III | 13 | 2 | 0 | 0 | 3 | 4 | 4 |
| **All** | **94** | **25** | **6** | **14** | **15** | **25** | **9** |

These are counts of published results; they are not completion percentages. Every result in E or E(c)
is verified as published. Every central separation claim is in U, and each is exactly, or implies,
`P_TM ≠ NP_TM`.

## 3. The deduction chains and the earliest unresolved step

**Part I, §§4–5 (the main chain to Theorem 5.6).**
1. Thm. 4.2 (conditional) — E(c).
2. Thm. 5.3 — R as printed. The corrected encoding is proved (`psi_sat_completeness`).
3. Membership: SAT ∈ `NP_WCC`. Proved: `SAT_dense_mem_NP_TM` and `NP_WCC_eq_NP_TM`.
4. Lemma 5.5 — U. Its proof is refuted (`win04_gaussian`), and on a finite lattice it can only be
   vacuous.
5. Thm. 5.6, step 2: "certain ψ-SAT instances require … Θ(2ⁿ) … curvature basins … dim_eff > 3, which
   by Lemma 5.5 is forbidden … Hence such instances are not in `P_WCC`." — **U**.

**The earliest unresolved constructive deduction is step 5:** SAT ∉ `P_WCC`. The earlier items are
proved, refuted, or (Conj. 4.1) stated as conjectures. The verified reductions make step 5 exactly one
classical statement:

`SAT ∉ P_WCC` ⟺ `P_WCC ≠ NP_WCC` ⟺ `P_TM ≠ NP_TM` ⟺ `CrossingSAT.SATLowerBound`

The links are `published_internal_separation_iff`, `published_internal_separation_iff_SATLowerBound`,
`CookLevin.Gen.satLowerBound_iff_P_ne_NP` and `SAT_mem_P_TM_iff`, with `P_WCC_eq_P_TM` and
`NP_WCC_eq_NP_TM`.

**Existing verified results that support a completion:**
- The reductions above. Any proof of `CrossingSAT.SATLowerBound` completes step 5, and through it
  Part I Thm. 5.6, Part III Thms. 2.5 and 5.3, and Thm. M.11's conclusion (19).
- The membership half: the corrected ψ-SAT completeness, `SAT_dense ∈ NP_TM`, `V_SAT ∈ P_TM`, and
  Cook–Levin (`SAT_mem_P_TM_iff`).
- The lower-bound machinery. These results are proved but too weak:
  - crossing-sequence splicing and a quadratic one-tape bound for `SAT_dense` (`CrossingSATMatrix`);
  - Boolean circuits with `P_TM ⊆ Ppoly` and `SAT_dense ∉ Ppoly → SATLowerBound`.

**Verified results that exclude the papers' own routes.** None of these can complete step 5 without
first proving `P_TM ≠ NP_TM`:
- the dimensional lock fails (`win04_gaussian`);
- curvature rails exclude nothing (`P_TM_eq_curvature_rail`, `PcurvPub_eq_P_TM`), so every curvature
  lower bound is already a classical one (`curvature_lower_bound_is_classical`);
- the uniform separator price is refuted (`no_uniform_separator_price`);
- expander interface growth is equivalent to `P_TM ≠ NP_TM` (`expanderGrowth_SAT_iff`);
- the state-to-language step is refuted (`state_separation_not_language_separation`);
- Lemma M.10 is refuted (`not_lemmaM10`);
- the Part III witness-curvature lemmas are refuted (R3–R5 of `published-refutations.md`).

**Other chains.**
- Part I App. K–L: K.3/L.9 partial, L.1/L.10 refuted, L.3/L.6/L.11 open, L.13 unproved, K.6/L.14 open.
- Part I App. M: M.6/M.7 exact, M.10 refuted, M.11 unresolved.
- Part III: 2.2, 2.3 and 5.2 refuted; 2.5 and 5.3 unresolved; 6.3 and 7.1 exact.
- Part II: the equivalence chain is verified exactly where the printed definitions are sound (Thm. 1.16,
  Thm. 2.5). It is verified partially where the printed `P_Turing` is degenerate (Cor. 1.18, Thm. 1.17,
  Lemma 5.6, Thm. 5.7) or where Lean restricts the geometry (Lemma 3.5, Thms. 3.8 and 4.1, Prop. 4.3).
  Lemma 1.13 is refuted as printed.

**The faithful verification of the three papers cannot be completed.** Fifteen published results are
false, and the central separation claims are the open classical problem. **Classical P versus NP
remains unresolved.**

## 4. Verification

New modules: `PublishedCurvatureClasses.lean`, `PublishedPartIII.lean` and `PublishedPsiSat.lean`.
They are wired into `PVNP.lean`, the Lean workflow and the axiom audit.

Verification receipt (local, commit `c47e8de`, Lean tree `86ad22a`):
- `lake build` passed (7,483 jobs).
- The transitive axiom audit (`lake env lean audit/AxiomAudit.lean` with `audit/check_axioms.py`)
  covers 2,818 declarations. They use only `propext`, `Classical.choice` and `Quot.sound`, or a subset,
  and there is no `sorryAx`.
- Each new declaration reports `[propext, Classical.choice, Quot.sound]`, except `PsiSat.Funsat_not_sat`
  and `PsiSat.F8_not_sat`, which report `[propext]`.
- The new modules contain no `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by` or `extern`.
- The dashboard checks, `progress.py --check` and the Python suite (99 tests) pass.
