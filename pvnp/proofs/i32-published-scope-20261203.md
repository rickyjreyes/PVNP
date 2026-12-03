# I-32 under its published admissibility conditions (3 December 2026)

Issue #102 (I-32), child of #10. Lean module: `lean/PVNP/LockedExpanderScope.lean`.
This note reconstructs the **original published** statements of Part I, Appendix L. The amended
hypothesis of the consolidated manuscript (inventory row I-32) is treated separately at the end.

## Source

* Part I as published: DOI 10.5281/zenodo.17743607, file `P v. NP.pdf`, 119 pages,
  MD5 `4ed0dd9e874a6064d85dfae111069383` (checked against the Zenodo record on 3 December 2026).
* Statements used, with printed page numbers: Lemma K.3 and its curvature budget (pp. 92–93),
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

## Results (kernel-checked, no hypotheses beyond those displayed)

| Published statement | Lean | Status |
|---|---|---|
| Props. L.3, L.6, L.11, literal reading (inputs = assignments of `F_n`) | `lockedExpander_literal_false`, `lockedExpander_zero_separator`, `assignLang_mem_Ppoly` | **Refuted** in the frozen-model formalization. For every formula family with polynomially many clauses, the evaluation problem `AssignLang F` has polynomial-size circuits (projection to `V_SAT ∈ P_TM ⊆ Ppoly`). Its indicator device is admissible under Definition L.2: polynomial description, a spatially constant field (`field_lipschitz_zero`), and closure, since `Ppoly` is closed under projections. The device has separator measure `0` at every input and time. No expansion or locking property is used. |
| Lemma L.13 | `lemmaL13_inconsistent_with_L9` | **Refuted relative to Lemma L.9**: every cost measure obeying L.9 violates the L.13 lower bound for every formula family with polynomially many clauses. |
| Deduction L.10 ∧ L.11 ⇒ L.13 | `separator_curvature_deduction` | **Valid as a deduction**. Both premises fail: L.10 (`SeparatorFrozen.no_uniform_separator_price`, earlier) and L.11 (above). |
| Step 1 of Props. L.6/L.11 as sketched (a lock gadget on every edge of a connected expander) | `locked_solutions_agree`, `locked_solutions_card_le_two` | **Refuted**: if the value at one endpoint of every edge determines the value at the other ("flipping one requires simultaneous flips across its neighbors"), two solutions that agree at one vertex agree everywhere, so there are at most **two** satisfying assignments, not `2^{Θ(n)}`. |
| Step 3 counting (`Ω(1)` slab area per cut edge) | `two_mul_card_edges_le` | A graph of maximum degree `d` on `n` vertices has at most `dn/2` edges, so per-edge charging yields at most linear interface measure. |
| Theorem L.14 and Corollary L.15 | `not_Ppoly_of_exp_lower_bound`, `theoremL14_transfer` | Lemma L.9 *is* the compatibility hypothesis of Corollary L.15. Under it, the L.14 lower bound gives `SAT_dense ∉ Ppoly` and `P_TM ≠ NP_TM`. **Open**, and at least as hard as the classical separation. Its published proof uses L.13, which fails. |
| Amended Hypothesis `prop:locked-expander-full` (I-32), dense SAT | `expanderGrowthNU_SAT_iff`, `expanderGrowthNU_SAT_P_ne_NP`; earlier `ExpanderInterface.expanderGrowth_SAT_iff` | **Open**. In the Definition L.2 class of non-uniform constant devices it is exactly `SAT_dense ∉ Ppoly`. In the polynomial-time class it is exactly `P_TM ≠ NP_TM`. It is false for every language in `Ppoly` (`expanderGrowthNU_iff`). |

Supporting lemmas: `mem_assignLang_iff` (the literal language is evaluation of `F_n` for formulas
over variables `< n`), `nuConstDecides_of_constDecides` (the polynomial-time constant class is
contained in the non-uniform one), `poly_lt_exp`, `eval_le_mul_pow`.

## The spatial encoding against the temporal constant-field counterexample

`InterfaceScope.sat_decider_zero_separator` uses an exponential-time decider followed by a constant
field, because it addresses **dense SAT** (formulas as inputs). The published Proposition L.3
decides the **evaluation** of a fixed formula. A polynomial-size circuit computes that
evaluation, so the constant encoder needs no computational assumption at all. It is admissible
under Definition L.2, which charges description length, not time. The two cases differ in the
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
class) and `P_TM ≠ NP_TM` (polynomial-time encoders). Through Lemma L.9, any proof of them, or of
Theorem L.14, gives a superpolynomial circuit lower bound for an NP language. The barrier modules
of #100 (`NaturalProofsBarrier`, `RelativizationBarrier`, `AlgebrizationBarrier`) record which
proof methods are known to fail for that problem. Interface measure supplies no lower bound that
a constant encoder cannot avoid, so it is not a necessary resource for the published problem.

## Classification

* **Proved:** the refutations and transfers above, unconditionally.
* **Refuted:** published Propositions L.3, L.6 and L.11 (literal reading); Lemma L.13 (relative to
  Lemma L.9); Step 1 of L.6/L.11 as sketched.
* **Open:** the amended I-32 hypothesis for dense SAT and Theorem L.14 (both at least as hard as
  `P_TM ≠ NP_TM`). Classical P versus NP remains unresolved.

The ledger on the unmerged branch `research/published-papers-audit-20261130` lists Props. L.3/L.6/L.11
and Lemma L.13 as unresolved (category U). For the literal reading they are now refuted. That
branch is not modified here.
