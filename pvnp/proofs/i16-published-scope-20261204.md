# I-16 as published: Conjecture 9.3 of Part I (4 December 2026)

Issue #102 (child of #10). Lean module: `lean/PVNP/PublishedWCCDepth.lean`. This note
reconstructs the **original published** statement of I-16. The amended conjecture
`conj:wcc_depth` of the consolidated manuscript is the second sentence below, and its status is
unchanged.

## Source

* Part I as published: DOI 10.5281/zenodo.17743607, Section 9.3, p. 28 (Conjecture 9.3), and
  Section 9.4, pp. 28–29 (Proposition 9.4).
* Consolidated manuscript: `pvnp/papers/part-i-curvature-bounded-wave-computation/main.tex`,
  Conjecture `conj:wcc_depth`. The amended text keeps only the universal form ("Every uniform
  deterministic discrete WCC machine deciding the 3-SAT language requires superpolynomial
  worst-case time on infinitely many input lengths").

## The published statement

> **Conjecture 9.3** (WCC constructive–depth lower bound for 3–SAT). There exists a fixed WCC
> machine `W_SAT` and constants `c, k > 0` such that, for infinitely many input lengths `n`, every
> accepting trajectory of `W_SAT` on 3–SAT instances of size `n` has length at least
> `T(n) ≥ exp(c nᵏ)`. Equivalently, `L_SAT` is not decidable in polynomial time by any WCC machine
> obeying the locality and finite–radius constraints of Definition ??.

The two sentences quantify differently:

1. **First sentence:** `∃ W_SAT ∃ c, k > 0 ∃^∞ n ∀` accepting trajectory of `W_SAT` on an
   instance of size `n`: length `≥ exp(c nᵏ)`. One machine is slow on accepted inputs.
2. **Second sentence:** `∀` WCC machines deciding `L_SAT`, the running time is not polynomial.
   Every machine is slow.

The paper calls them equivalent. They are not equivalent as statements. The first is a theorem.
The second is the classical separation.

## Results (kernel-checked)

| Statement | Lean | Status |
|---|---|---|
| First sentence, for dense SAT, in the discrete WCC model of Part II | `PublishedWCCDepth.published_conj93` | **PROVED** |
| Second sentence | `PublishedWCCDepth.published_conj93_second_iff` (`WCCDepth SAT_dense ↔ P_TM ≠ NP_TM`) | **OPEN** (exactly `P_TM ≠ NP_TM`) |
| "Equivalently" (first ⟺ second) | `PublishedWCCDepth.published_conj93_equivalence_iff` | **OPEN** (holds iff `P_TM ≠ NP_TM`) |

**The formal first sentence** (`PublishedConj93 L`) is at least as strong as the published one. The
machine is a `Discrete.WCC`: finite alphabet, radius one, quiescent blank, origin-marked input. It
is additionally required to decide `L`. The bound is required for all inputs of length `n`, not only
3-SAT instances. A trajectory accepts at step `s` when its first answer is `true` at step `s`
(`AcceptsAt`).

**The machine `W_SAT`.** `W_SAT` is the register program `wsatP`, compiled to the single-tape
Turing machine (`SweepReg.decider`) and simulated in real time by a WCC (`TM.toWCC`, with the same
output stream by `TM.toWCC_out`). `wsatP` runs in two parts:

* `delayP` copies `r₁ = 2ⁿ − 1` into `r₃` and counts it down to `0`. It restores every register,
  so the tape returns to the input tape (`run_delay`). Its cost is
  `delayCost n = 3(2n + 2) + (2ⁿ − 1)(4n + 4) + (2n + 2) ≥ 2ⁿ`.
* The exhaustive-search decider `satP` of `ControlledSATRealization` then decides `SAT_dense`.

**Answer times.**

* `decider_answer_exact`: a run of cost `c` ending on the tape `l'` gives the first answer at step
  `c + 2|l'| + 4` exactly, and no answer appears before it.
* `W_SAT_answer`: on every input `x`, `W_SAT` answers `x ∈ SAT_dense` at a single step `s₀`, with
  `2^|x| ≤ s₀ ≤ Twsat |x|`.
* Consequences:
  * `W_SAT_decides`: `W_SAT` decides `SAT_dense` within `Twsat`.
  * `W_SAT_accepts_iff`: it accepts exactly the members of `SAT_dense`.
  * `W_SAT_accepting_long`: every accepting trajectory on an input of length `n` has length at
    least `2ⁿ = exp(n log 2)`. So `c = log 2` and `k = 1` satisfy the first sentence at every `n`.
  * `mem_SAT_dense_at_length`: every length `3k` with `k ≥ 1` carries a satisfiable input, so
    `W_SAT` has accepting trajectories at infinitely many lengths and the bound is not vacuous.
  * `published_conj93_witnessed` states both facts at once: for every `N` there is a length
    `n ≥ N` at which `W_SAT` accepts some input, and every accepting trajectory at that length has
    length at least `exp(n log 2)`.

## What this settles

* The first sentence of the published Conjecture 9.3 is true. Its content is the existence of a
  slow correct machine, which gives no lower bound for any other machine. The heuristic of
  Section 9.3 (a decider must distinguish exponentially many clause signatures) is not captured by
  it.
* The published "Equivalently" asserts a statement that is equivalent to `P_TM ≠ NP_TM`
  (`published_conj93_equivalence_iff`), because its left side is a theorem. Proposition 9.4 uses
  the second sentence ("no polynomial-time WCC machine can decide `L⋆`"), so it remains
  conditional on `P_TM ≠ NP_TM` (`PartISeparation.internal_sep_SAT`).
* I-16 stays Open in the inventory. Its operative content, the second sentence, is exactly
  `P_TM ≠ NP_TM` (`DepthBarrier.wccDepth_SAT_iff`). Classical P versus NP remains unresolved.

## Verification

* `lake env lean PVNP/PublishedWCCDepth.lean`: no errors or warnings.
* Every new declaration depends only on `propext`, `Classical.choice` and `Quot.sound`. They are
  registered in `lean/audit/AxiomAudit.lean`.
* Hosted CI at the exact pull-request head is required before merging.
