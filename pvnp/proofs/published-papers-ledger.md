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

**Status vocabulary.** *Proved*: the published statement, with its quantifiers, is a kernel-checked
theorem. *Proved (implication)*: a stated conditional is proved and its premises are not.
*Refuted*: the published statement, or the step its proof needs, fails, with a kernel-checked
counterexample. *Open*: the statement is equivalent to, or implies, an open problem, which is named.
*Unproved*: the published proof fails, the statement is not settled, and no counterexample exists.
*Not formalized*: the statement is well posed but not in Lean. *Informal*: no formal statement can be
extracted (undefined terms or heuristics).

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

## 2. Status of every published numbered result

### Part I, main text

| Result | Claim | Lean | Status |
|---|---|---|---|
| Prop. 2.1 | (1) `C(ψ*)` above every poly-time bound, (2) verifiable ⇒ `ψ* ∈ NP^phys \ P^phys` | `PartISeparation.complexity_schema` | Proved (implication); premise (1) open |
| §2.3, §4.1 | SAT ⟺ `∃x_i: ∇φ → 0, |ψ|² → max` under resonance evolution | `SATDynamics.*`, `SpatialLocking.*` (I-3) | Informal (limits, evolution and encoding unspecified) |
| Conj. 4.1 | a verifiable state outside `P^phys_WCC` exists | `NonconstructibleFamily.*` (I-2) | Open (for NP-verified families, exactly `P_TM ≠ NP_TM`) |
| Thm. 4.2 | (1) ∧ (2) ⇒ `P^phys ≠ NP^phys` | `PartISeparation.conditional_symbolic_separation` | Proved (implication); premise (2) open |
| §4.4 | `TM ⇄ WCC^∞` ⇒ `P^∞ = P`, `NP^∞ = NP` | `P_WCC_eq_P_TM`, `NP_WCC_eq_NP_TM`, `conditional_bridge_WCC` | Proved |
| **Thm. 5.3** | `F` sat ⟺ `∃ψ: E_logic[ψ] = 0` ⟺ `∃` stationary `ψ` with `E_logic = 0` | `Published.PsiSat.published_thm53_false` (new) | **Refuted.** The printed negated score equals the positive one (`sPub_neg`), so `ψ ≡ 1` gives `E_logic = 0` for every formula. The corrected encoding of the revised source is proved (`PartIPsiSat.psi_sat_completeness`); its stationarity step fails (`zero_penalty_not_stationary`). |
| Lemma 5.5 | `dim_eff(ψ_t) > 3` ⇒ `E[ψ_t] = ∞` | `PartIDimLock.win04_gaussian` | Refuted (proof). The Sobolev step fails: a Gaussian on `ℝ⁴` has finite `‖∇ψ‖²` and `‖Θ_ε‖²`. On a finite lattice `E` is a finite sum, so the conclusion never holds and the lemma can only be vacuous. |
| **Thm. 5.6** | `P_WCC ≠ NP_WCC` | `Published.published_internal_separation_iff`, `…_iff_SATLowerBound` (new) | **Open: exactly `P_TM ≠ NP_TM`.** The proof needs "Θ(2ⁿ) basins ⇒ `dim_eff > 3`" and Lemma 5.5. |
| Prop. 6.3 | curvature collapse destroys grammar | `PartISeparation.no_nontrivial_invariant_of_common_successor` (I-10) | Unproved (only an amended conditional form is proved) |
| Remark after 6.3 | within the `P_WCC` rail, `P_WCC = P_Turing` | `P_WCC_eq_P_TM`, `Published.PcurvPub_eq_P_TM` (new) | Proved, for the finite-state model and for the curvature-railed class of Def. M.1. The inventory's "Restricted" (I-11) concerns physical classes the remark does not state. |
| Hyp. 7.1 | dimensional lock | — | Open (stated as a hypothesis) |
| §7.4 | charged-encoder physical barrier | `PNP_SAT_physically_constant` (I-12) | Unproved (only an amended conditional form is proved) |
| Lemma 9.1 | `supp C_{t+1} ⊆ (supp C_t)^{+r}`, `|supp C_t| ≤ |supp C_0| + O(rt|∂ supp C_0|)` | `PartILocality.local_growth_needs_quiescence`, `linear_growth_false_d2` | Refuted (it needs a quiescent blank; the linear bound fails for `d = 2`). The amended bound `(2rt+1)^d` is proved. |
| Lemma 9.2 | per-clause flip cost | `PartILocality.clause_flip_local` | Proved |
| Conj. 9.3 | every WCC decider of 3-SAT is superpolynomial | `PartISeparation.WCCDepth_iff_not_P_TM` | Open: exactly `3-SAT ∉ P_TM` |
| Prop. 9.4 | Conj. 9.3 ⇒ `L⋆ ∈ NP_WCC \ P_WCC` | `PartISeparation.internal_sep_conditional` | Proved (implication) |
| Conj. 10.1 | dimensional-lock hypothesis | — | Open (withdrawn in the revision) |
| Thm. 11.1 | separator–curvature inequality under its hypotheses | `conditional_interface_bound` | Proved (implication). Its uniform-price premise is refuted (L.1); its growth premise is open (L.3). |
| Thm. 11.2 | `T_construct ≥ α₀ ∫|Θ|²` | `telescoping_bound`, `ManuscriptRemarks.valid_telescoping` | Proved (bounded increments, trivial start) |
| Thm. 11.4 | padding stability | `ManuscriptRemarks.padding_stability` | Proved |
| Prop. 12.1 | state separation ⇒ language separation | `PartISeparation.state_separation_not_language_separation` | Refuted |
| Prop. 13.1 | the same, in WCT | same | Refuted |
| Prop. 14.1 | conditional reduction ⇒ `L ∈ NP \ P` | `PartISeparation.accepted_language_not_in_NP_diff_P` | Refuted |
| §16.2 | universal scope ⇒ `P ≠ NP` | `PartISeparation.universal_scope_counterexample` | Refuted |
| Lemma 17.1 | polynomial verifier role | `SATV.V_SAT_mem_P_TM`, `PartIPsiSat.uniform_symbolic_verification` | Proved |

### Part I, appendices

| Result | Claim | Lean | Status |
|---|---|---|---|
| Thm. A.1 | `3-SAT ≤_p PWCC-Stability` | `PartIPsiSat.psi_sat_completeness`, `uniform_symbolic_verification` | Proved for the corrected encoding; with the published `E_logic` the reduction fails (Thm. 5.3) |
| Lemma A.4 | non-compressibility | — | Informal (stated as heuristic) |
| Lemma A.5 | clause interference encoding | `PartIPsiSat.psi_sat_completeness` | Proved for the corrected encoding; the published score inverts negated literals |
| Lemma B.2 | one update step is in `NC¹` | — | Not formalized (true for finite-state local rules) |
| Lemma E.2, Thm. E.3 | diagonal non-constructible state of depth `Ω(2ⁿ)` | `NonconstructibleFamily.unrestricted_family_separation`, `universal_scope_counterexample` | Refuted as a separation argument (a diagonal state exists trivially; its use for classes is refuted) |
| Thm. E.4 | depth `Ω(2ⁿ)` ⇒ `ψ* ∉ P_WCC` ⇒ `P_WCC ≠ NP_WCC` | `state_separation_not_language_separation` | Refuted (state-to-language step) |
| Thm. I.1 | an input `x` with no poly-time construction of an accepting configuration; hence `P_WCC ⊊ NP_WCT` | `state_separation_not_language_separation` | Refuted (the class inference). The single-input clause is false (a constant machine writes a fixed configuration), but this is not separately formalized. |
| Lemma K.3, L.9 | circuit of size `s` ⇒ curvature `≤ c p(s)` | `Published.PcurvPub_eq_P_TM` | Proved for finite-precision discrete realizations; the continuum gate-stencil construction is not formalized |
| Lemma K.4 | separator price with a domain-dependent `κ₀` | `SeparatorFrozen.layer_price`, `SeparatorPrice.mesh_price` | Not formalized as stated (its domain-uniform form, L.1, is refuted) |
| Lemma K.5 | a family with `C_Θ(F_n) ≥ 2^{Ω(n)}` | — | Informal (per instance it is one bit, decided by a constant machine); the language form is K.6 |
| Thm. K.6 | `C_Θ(SAT_n) ≥ 2^{Ω(n)}` infinitely often | `Published.PcurvPub_eq_P_TM` | Open: implies `SAT ∉ P_TM` |
| Lemma L.1, L.10 | uniform separator–curvature inequality | `SeparatorFrozen.no_uniform_separator_price` (I-31) | Refuted |
| Prop. L.3, L.6, L.11 | locked-expander interface growth `2^{γn}` | `ExpanderInterface.expanderGrowth_SAT_iff` (I-32) | Open (for dense SAT in the charged constant class, exactly `P_TM ≠ NP_TM`) |
| Lemma L.4, L.7, L.12 | padding preserves the bound | `ManuscriptRemarks.padding_stability`, `superlinear_padding` | Proved (additive padding) |
| Lemma L.5 | gate-stencil margins | — | Not formalized (continuum elliptic stencils) |
| Thm. L.8 | curvature lower bound ⇒ SAT hard for `P_WCC` | `curvature_lower_bound_is_classical` | Proved (implication) |
| Lemma L.13 | `C_Θ(F_n) ≥ 2^{Ω(n)}` infinitely often | — | Unproved (its proof uses L.10, refuted, and L.11, open) |
| Thm. L.14 | no polynomial bounded-curvature realization of `SAT_n` | `Published.PcurvPub_eq_P_TM` | Open: in the discrete realization exactly `SAT ∉ P_TM` |
| Cor. L.15 | conditional link to classical `P ≠ NP` | `conditional_bridge_WCC` (I-35) | Proved (implication) |
| **Thm. M.6, M.7** | `P_WCC = P`, `NP_WCC = NP` | `PartIIUniform.P_disc_eq_P_TM`, `NP_disc_eq_NP_TM`; `Published.PcurvPub_eq_P_TM`, `NPcurvPub_eq_NP_TM` (new, Defs. M.1–M.2) | **Proved**, also for the curvature-bounded classes |
| Lemma M.8 | `C_Θ ≥ 2^{βn}` for machines exploring the clause-signature space | — | Informal ("exploring" undefined; derived from the stated assumptions (i)–(iii)) |
| **Lemma M.10** | every poly-time WCC decider of assignment checking exceeds every polynomial curvature bound | `Published.not_lemmaM10` (new) | **Refuted**, for every polynomial-size formula family |
| **Thm. M.11** | Lemma M.10 ⇒ `L⋆ ∉ P_WCC`, `P_WCC ≠ NP_WCC` (19) | `Published.thmM11_conclusion_iff`, `thmM11_step2_fails` (new) | Proved (implication) with a false premise. (19) is exactly `P_TM ≠ NP_TM` (open). Step 2 fails: `L⋆` is in `P_WCC` under rails for every polynomial-time family. |
| §M.3 text | no toroidal locking configuration ⟺ unsatisfiable | `SpatialLocking.sat_iff_locked` (I-37) | Proved |

### Part II

| Result | Lean (inventory row) | Status |
|---|---|---|
| Lemma 0.1, Prop. 0.2, Prop. 0.3 | II-1, II-2, II-3 | Proved |
| Thm. 1.5, Prop. 1.7, Cor. 1.8 | II-4, II-5, II-6 | Proved |
| Lemma 1.13 | II-7 (`rightMTM`) | Refuted as published ("all `t ≥ 0`" fails once the head leaves `Λ_n`); the amended statement is proved |
| Lemma 1.14 | II-8 | Proved for the amended statement |
| Lemma 1.15, Thm. 1.16, Thm. 1.17, Cor. 1.18 | II-9 to II-12 | Proved |
| Thm. 2.5 | II-13 | Proved |
| Lemma 3.4, 3.5, 3.7, Thm. 3.8 | II-18 to II-21 | Proved (physical identities as explicit hypotheses) |
| Thm. 4.1, Prop. 4.3 | II-22, II-23 | Proved |
| Thm. 4.4 | II-24 | Proved (implication) |
| Lemma 5.4, 5.5, 5.6, Thm. 5.7 | II-14, II-10, II-11, II-15 | Proved |
| Def. of `P_Turing` | II-17 | The published bound `c·n^k` forces `T_M(0) = 0`; the amended definition is used |

### Part III

| Result | Claim | Lean | Status |
|---|---|---|---|
| **Lemma 2.2** | distinct encodings have `ΔC_Θ > 0` | `Published.PartIII.published_lemma22_false` (new) | **Refuted** with the published `C_Θ` (`ψ₀ ≡ 0`, `ψ₁ ≡ 1`) |
| **Prop. 2.3** | every `n`-bit configuration has `C_Θ ≥ c₀ n` | `Published.PartIII.published_prop23_false` (new) | **Refuted** (injective constant-field encoding, cost `0`) |
| Cor. 2.4 | the Turing model is not physically realizable | — | Informal (rests on Lemma 2.2) |
| §2.4 | `P_phys := P_WCC`, `NP_phys := NP_WCC`; `P_WCC = P`, `P_WCC ≠ NP_WCC` | `P_WCC_eq_P_TM`; `published_internal_separation_iff` | First equality proved; the separation is open (exactly `P_TM ≠ NP_TM`) |
| **Thm. 2.5** | under finite curvature capacity, `P ≠ NP` physically | `published_internal_separation_iff`, `Published.thmM11_conclusion_iff` | **Open: exactly `P_TM ≠ NP_TM`** for `P_phys = P_WCC` and for the curvature-bounded classes |
| Lemma 5.1 | domain walls separate variable clusters | — | Informal |
| **Thm. 5.2** | any valid witness of a Locked Expander instance has `C_Θ ≥ 2^{Ω(n)}` | `Published.PartIII.published_thm52_false` (new) | **Refuted** (constant-field representation at cost `0`) |
| **Thm. 5.3** | `P_WCC ≠ NP_WCC` | `published_internal_separation_iff` | **Open: exactly `P_TM ≠ NP_TM`.** The proof uses Thm. 5.2 (refuted) and the state-to-language step (refuted). |
| Thm. 6.3 | `C_Θ(ψ_T) ≤ C_Θ(ψ₀) + T K` | `telescoping_bound`, `ManuscriptRemarks.valid_telescoping` (III-13) | Proved |
| Cor. 6.4 | `F_n ∉ P_WCC` | — | Unproved (rests on Thm. 5.2, refuted); the conclusion implies `P_TM ≠ NP_TM` |
| Cor. 6.5 | the obstruction is topological | — | Informal (rests on Thm. 5.2) |
| Thm. 7.1 | the discrete WCC is Turing-simulable | III-6 (`UWCC`) | Proved |
| Thm. 8.4 | `P_T = NP_T ⇒ P_phys = NP_phys` holds iff ECT | — | Informal (Def. 8.2 is informal). For the formalized classes ECT holds (Thm. 7.1, `PcurvPub_eq_P_TM`) and so does the implication. |

### Counts

These count table rows; some rows group several results.

| Paper | Rows | Proved | Proved (implication) | Refuted | Open | Unproved | Not formalized | Informal |
|---|---|---|---|---|---|---|---|---|
| Part I, main text | 25 | 6 | 4 | 7 | 5 | 2 | 0 | 1 |
| Part I, appendices | 24 | 6 | 3 | 5 | 3 | 1 | 3 | 3 |
| Part II | 11 | 8 | 1 | 1 | 0 | 0 | 0 | 0 |
| Part III | 13 | 2 | 0 | 3 | 2 | 1 | 0 | 4 |

Part II Lemma 1.13 is counted as refuted; its amended form is proved. The Part II row for the
definition of `P_Turing` (amended) sits outside these columns. So does the Part III row for §2.4,
which is mixed: its first equality is proved and its separation is open.

## 3. The deduction chains and the earliest unresolved step

- **Part I, §5.**
  - Thm. 5.3 is refuted as published; its corrected form is proved.
  - Lemma 5.5's proof is refuted.
  - **The earliest unresolved deduction of the papers is the step of Thm. 5.6 "such instances are not in
    `P_WCC`".** It is exactly `SAT ∉ P_WCC`, that is `P_TM ≠ NP_TM`, equivalently
    `CrossingSAT.SATLowerBound` (`published_internal_separation_iff_SATLowerBound`).
  - The paper's route to it is the dimensional lock, which fails at Lemma 5.5.
- **Part I, Appendices K–L.** K.3/L.9 hold for discrete realizations, L.1/L.10 are refuted and L.3/L.11
  are open. L.13 is therefore unproved, and L.14/K.6 are open; each implies `SAT ∉ P_TM`.
- **Part I, Appendix M.** M.6 and M.7 are proved, also for the curvature-bounded classes. M.10 is
  refuted (new). M.11 rests on M.10; its conclusion is exactly `P_TM ≠ NP_TM`.
- **Part III.** Lemma 2.2, Prop. 2.3 and Thm. 5.2 are refuted (new). Thm. 5.3 and Thm. 2.5 are
  exactly `P_TM ≠ NP_TM`. Thm. 6.3 and Thm. 7.1 are proved.
- **Part II** is proved, except Lemma 1.13 and the definition of `P_Turing` as published; their amended
  forms are proved.

Every separation claim of the three papers is either refuted at a named step or equivalent to (or
implies) `P_TM ≠ NP_TM`. No route through the existing infrastructure proves `P_TM ≠ NP_TM`:
- the strongest unconditional bound is quadratic, for one tape (`CrossingSATMatrix`);
- curvature rails exclude nothing (`P_TM_eq_curvature_rail`, `PcurvPub_eq_P_TM`).

**The faithful verification of the three papers cannot be completed.** Some published claims are
false, and the central claim is the open classical problem. **Classical P versus NP remains
unresolved.**

## 4. Verification

New modules: `PublishedCurvatureClasses.lean`, `PublishedPartIII.lean` and `PublishedPsiSat.lean`.
They are wired into `PVNP.lean`, the Lean workflow and the axiom audit.

Verification receipt (local, commit `19a3454`, Lean tree `182469e`):
- `lake build` passed (7,483 jobs).
- The transitive axiom audit (`lake env lean audit/AxiomAudit.lean` with `audit/check_axioms.py`)
  covers 2,811 declarations. They use only `propext`, `Classical.choice` and `Quot.sound`, or a subset,
  and there is no `sorryAx`.
- Each new declaration reports `[propext, Classical.choice, Quot.sound]`, except
  `PsiSat.Funsat_not_sat`, which reports `[propext]`.
- The new modules contain no `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by` or `extern`.
- The dashboard checks, `progress.py --check` and the Python suite (99 tests) pass.
