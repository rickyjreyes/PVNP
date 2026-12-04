# Native search-to-decision for dense CNF-SAT (4 December 2026)

Issue #102 (child of #10): "distinguish search, unique witness, explicit state and decision".
Lean modules: `lean/PVNP/MTMSubroutine.lean`, `lean/PVNP/SATSelfReduction.lean` and
`lean/PVNP/SATSearchNative.lean`.

## Terminal theorem

```lean
theorem PVNP.SATSearchNative.SAT_search_native (hP : SAT_dense ∈ P_TM) :
    ∃ f : List Bool → List Bool, PartIIUniform.FP f ∧
      ∀ x, x ∈ SAT_dense ↔ ((f x).length ≤ x.length ∧ chkFrom (f x) x 0 false true = true)
```

Every name in the statement is one of the repository's own definitions:

* `P_TM`: languages decided in polynomial time by the ordinary single-tape `Discrete.TM`;
* `PartIIUniform.FP`: functions computed in polynomial time by the manuscript machine
  `PartIITuring.MTM` of Part II, Definition `def:tm`. The output is read from the halting
  configuration in the `MTM.Shows` convention: cells `0, …, |y|−1` hold the input symbols of `y`
  and cell `|y|` is blank. The time bound is a `Polynomial ℕ` in `|x|`;
* `SATV.SAT_dense` and `SATV.chkFrom`: dense CNF-SAT and its checker.

The function `f` is computed by an explicit `MTM`, `searchMTM D`, where `D` is the polynomial-time
decider given by `P_TM_subset_P_Turing`. `searchMTM D` calls `D` as a native subroutine.
Circuits, abstract evaluators and an assumed search-to-decision interface are not used. Axioms:
`propext`, `Classical.choice`, `Quot.sound`.

The reverse implication, from `f` to `SAT_dense ∈ P_TM`, is not formalized on the native
machine. It needs a machine that keeps `x` while running the machine of `f`, so that `f x` can be
checked against `x`.

## Infrastructure (`MTMSubroutine`)

* **Sweeps.** `sweepR` and `sweepL` give one pass of a finite-state transducer (`mealy`) over
  consecutive cells. The tape afterwards is given exactly, and the pass costs one transition per
  cell. `walkL` and `walkR` move the head across cells that are not changed. `mealy_spec` proves an
  invariant and a per-cell relation along a pass. `mealy_lift` relates a pass on a product
  alphabet to a pass on one component.
* **Subroutine calls** (`Call.machine`). The machine is an actual `MTM` built from a host program
  and any `MTM` `D`. Every cell carries a host symbol, a scratch symbol in `D`'s alphabet and a
  dirty flag. A host transition can enter `D`'s start state with a return label. Each step of `D`
  is one step of the composite machine on the scratch track. When `D` halts, the composite machine
  walks to the left end of the dirty interval, wipes it, and returns to the host state selected by
  the label and the answer bit.
* **Call theorem** (`Call.call`). From the configuration in which the scratch track holds `D`'s
  initial tape on `Q`, the composite machine reaches the return state with
  `b = true ↔ D.Accepts Q`. On the way it:
  * leaves the host track unchanged and the scratch track blank with all flags clear;
  * takes at most `5t + 2|Q| + 4` steps, where `t` is the first halting time of `D` on `Q`;
  * never passes through a halting state.

## The search machine (`SATSearchNative`)

Each cell's host record `Rec` has five fields: the input bit `f`, the next input bit `nx`, an
origin mark `org`, a slot value `val` and an answer record `ans`.

1. **Preprocessing** (`preprocess`, `2|x| + 2` steps). Mark cell `0`, walk to the end of the
   input, and copy every input bit into the `nx` field of the previous cell on the way back.
2. **Query pass** (`qStep`, `query_pass`). Write the `k`-th self-reduction query on the scratch
   track, in `D`'s own input symbols:
   * an assigned slot with value `a` becomes `lit(p, q, a)` twice;
   * the first unassigned slot of each clause becomes `p` twice;
   * every other slot is copied.

   The pass also records two flags: whether an unassigned slot exists, and whether an answer cell
   is still free.
3. **Call** (`Call.call`). If both flags are set, run `D` on the scratch track. Otherwise go to
   the output phase.
4. **Update pass** (`uStep`, `upd_pass`). Write the answer `b` into the first unassigned slot of
   every clause and into the first free answer cell.
5. **Output** (`finish`). Copy the answer records to cells `0, 1, …` as input symbols, write a
   blank after them, and halt.

Every pass ends with a walk back to the origin (`retWalk`). One iteration (steps 2–4) takes at
most `7N + 6t_D + 10` steps on an input of length `N` (`iteration`). Here `t_D` bounds the running
time of `D` on queries of length `N`; every query has the length of the input.

The answer prefix only grows (`GInv`), so there are at most `N` iterations (`loop`). Together with
preprocessing and output, the machine halts within

`runBound N t_D = (2N + 2) + N·(7N + 6t_D + 10) + (3N + 3)`

steps on every nonempty input (`run_spec`), and in one step on the empty input (`run_nil`). For a
decider that runs in time `c·max(n,1)ᵏ`, this bound is the polynomial `searchPoly c k`
(`searchMTM_outputs`).

## Correctness

* `mem_SAT_dense_structure`: a nonempty member of `SAT_dense` is `mat n (m+1) P Qb` with `n ≥ 1`.
* `query_closed`: after the assignment prefix `as`, the query written on the scratch track is
  exactly `mat n (m+1) (qP P Qb as) (qQ P Qb as)`. The continuation flag is `|as| < n`.
* `upd_closed`: the update pass turns the tape `rsK x n as` into `rsK x n (as ++ [b])`.
* `query_mem_iff` (self-reduction): the `k`-th query is satisfiable iff some satisfying
  assignment extends the prefix and sets `x_k := true`. `ext_step` and `ext_final` keep this
  invariant, so after `n` answers the prefix is a satisfying assignment.
* `searchMTM_correct`: on every nonempty satisfiable input the machine outputs a satisfying
  assignment of length at most `|x|`.
* `outputs_unique`: a machine has at most one output on each input. This identifies the chosen
  `f x` with the output in `searchMTM_correct`.

## Scope

* The theorem is the search-to-decision direction: polynomial-time decision of `SAT_dense` on the
  ordinary Turing machine gives polynomial-time construction of satisfying assignments on the
  manuscript machine. Hence, if satisfying assignments of dense CNF-SAT cannot be constructed in
  `FP`, then `SAT_dense ∉ P_TM`, and so `P_TM ≠ NP_TM`.
* For I-2, this places the reading in which states encode SAT witnesses ("construction" in Part I,
  Hypothesis 7.1 and Theorem 4.2) relative to the decision readings already analyzed in
  `NonconstructibleFamily`. If no `FP` function constructs a satisfying assignment for every
  satisfiable input, then `P_TM ≠ NP_TM`. Equivalently, `P_TM = NP_TM` gives such an `FP`
  function.
* No inventory status changes. I-2, I-16 and I-32 stay Open, and classical P versus NP remains
  unresolved.

## Verification

* `lake build PVNP` (Lean 4.23.0, Mathlib v4.23.0): 7500 jobs, no errors.
* `lake env lean audit/AxiomAudit.lean` with `audit/check_axioms.py`: every listed declaration,
  including the 34 new ones, depends only on `propext`, `Classical.choice` and `Quot.sound`.
* No `sorry`, `admit` or `axiom` declarations in the new modules.
* Hosted CI at the exact pull-request head is required before merging.
