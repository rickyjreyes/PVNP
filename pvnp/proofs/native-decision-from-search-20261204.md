# Native decision from search for dense CNF-SAT (4 December 2026)

Issue #102 (child of #10): "distinguish search, unique witness, explicit state and decision".
Lean module: `lean/PVNP/SATDecideNative.lean`. This is the reverse of
`SATSearchNative.SAT_search_native` (`native-search-to-decision-20261204.md`), on the same machine
model.

## Terminal theorems

```lean
theorem PVNP.SATDecideNative.SAT_dense_mem_P_TM_of_search {f : List Bool → List Bool}
    (hf : PartIIUniform.FP f)
    (hs : ∀ x ∈ SAT_dense, chkFrom (f x) x 0 false true = true) : SAT_dense ∈ P_TM

theorem PVNP.SATDecideNative.P_eq_NP_iff_SAT_search :
    P_TM = NP_TM ↔ ∃ f : List Bool → List Bool, PartIIUniform.FP f ∧
      ∀ x ∈ SAT_dense, (f x).length ≤ x.length ∧ chkFrom (f x) x 0 false true = true

theorem PVNP.SATDecideNative.P_ne_NP_iff_no_SAT_search :
    P_TM ≠ NP_TM ↔ ¬ ∃ f : List Bool → List Bool, PartIIUniform.FP f ∧
      ∀ x ∈ SAT_dense, (f x).length ≤ x.length ∧ chkFrom (f x) x 0 false true = true
```

Every name in the statements is one of the repository's own definitions, as in the search
direction:

* `P_TM`, `NP_TM`: the classes of the ordinary single-tape `Discrete.TM`;
* `PartIIUniform.FP`: functions computed in polynomial time by the manuscript machine
  `PartIITuring.MTM` of Part II, Definition `def:tm`, with the output read in the `MTM.Shows`
  convention;
* `SATV.SAT_dense` and `SATV.chkFrom`: dense CNF-SAT and its checker.

The first theorem assumes nothing about `f` on unsatisfiable inputs or about the length of its
output. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## The machine (`SATDecideNative.machine M`)

For any `MTM` `M`, `machine M` is an `MTM` with states `St M.Q` and symbols `M.Γ × XC`. Each cell's
record `XC` holds four finite fields: the input bit, an origin mark, a witness cursor and a slot
marker.

1. **Origin** (`init_segment`, 2 steps). Mark cell `0`.
2. **Witness** (`sim_step`, `sim_segment`, `t` steps). Run `M` on the first track, one step for
   each step of `M`. The input stays in the check records. A side flag in the control state
   records whether the head is left or right of the origin. The flag changes only on the origin
   cell (`nextSide`, `SideOK`).
3. **Return** (`seek_segment`, at most `|h| + 2 ≤ t + 2` steps). When `M` halts, walk back to
   the origin. The bound uses `PartIITwoPhase.head_bound`.
4. **Check** (`check_run`, at most `|x|(2|x| + 2) + 3` steps). Evaluate `chkFrom y x 0 false true`
   on the tape, where `y` is the output of `M`. The cursor marks the witness bit `y_j` of the
   current clause position `j`. The marker sits on the third cell of the current slot `s`. For
   each slot (`reach_atNext`), the machine reads `y_j` under the cursor, reads `(p, q, e)` at the
   slot, and updates the clause flag with `lit p q y_j`. Then:
   * if `e = 0` (`after_false`), it moves the cursor to `j + 1`;
   * if `e = 1` (`after_true`, `reject_true`), it checks that cell `j + 1` is blank, that is
     `j + 1 = |y|`, and that the clause flag is set. It then moves the cursor back to cell `0`;
   * a cursor on the blank cell after `y` rejects (`reject_cursor`).

   The marker then moves to the next slot (`adv_next`), unless the input ends (`adv_end`,
   `adv_short`).

   `loop` proves the invariant by strong induction on the number of remaining cells. Write
   `|x| = 3s + r`. From slot `s`, the machine halts within `r(2|x| + 2)` steps, in the state
   given by `chkFrom y (x.drop 3s) j fl`.

By `decide_run`, the machine halts within `2t + |x|(2|x| + 2) + 7` steps and accepts iff
`chkFrom y x 0 false true`. Every part of the check is a transition of the machine: reading the
witness, comparing it with the input, and moving the marks. The construction uses no oracle, no
advice and no uncharged decoding.

## Correctness

* `decides`: if `M` computes `f` within `p`, then `machine M` halts within
  `2p(|x|) + |x|(2|x| + 2) + 7` steps and accepts iff `chkFrom (f x) x 0 false true`.
* `ck_len`: an accepted nonempty code bounds the witness length by `|w| ≤ |x|`, because every
  clause ends with `j + 1 = |w|`. The empty code is accepted and belongs to `SAT_dense`.
  Therefore, if `f` is correct on `SAT_dense`, the accepted set is exactly `SAT_dense`.
* `SAT_dense_mem_P_TM_of_search`: the time bound is a polynomial in `|x|`. `poly_le_cmax` and
  `P_Turing_subset_P_TM` then give `SAT_dense ∈ P_TM`.
* `P_eq_NP_iff_SAT_search` combines this with `CookLevin.Gen.SAT_mem_P_TM_iff` and
  `SATSearchNative.SAT_search_of_P_eq_NP`.

## The unique-witness reading

Issue #102 also asks to separate the unique-witness reading from search and decision.
`UniqueSAT x` says that `x` has exactly one witness of length at most `|x|`.

* `unique_search_of_P_eq_NP`: if `P_TM = NP_TM`, the search function of
  `SAT_search_of_P_eq_NP` finds the witness of every uniquely satisfiable code (`UniqueSAT.mem`).
* `P_ne_NP_of_no_unique_search`: if no `FP` function finds the witness of every uniquely
  satisfiable code, then `P_TM ≠ NP_TM`.

So the unique-witness reading of non-constructibility is at least as strong as `P_TM ≠ NP_TM`.
The converse is open. The known reduction from satisfiability to unique satisfiability
(Valiant–Vazirani) is randomized, and nothing here derandomizes it.

## What this settles

* The search reading of I-2 is exactly `P_TM ≠ NP_TM` (`P_ne_NP_iff_no_SAT_search`). In this
  reading, states encode SAT witnesses that a polynomial-time machine of `def:tm` constructs. It
  is neither weaker nor stronger than the decision readings analysed in `NonconstructibleFamily`.
* For the four readings named in #102: decision and search are both exactly `P_TM ≠ NP_TM`,
  the unique-witness reading implies it, and the explicit-state reading is false
  (`DepthBarrier.explicit_no_separation`).
* I-2 stays Open in the inventory. Every formalized reading is false, vacuous or exactly
  `P_TM ≠ NP_TM`. Classical P versus NP remains unresolved.

## Verification

* `lake env lean PVNP/SATDecideNative.lean`: no errors or warnings.
* The 31 new audited declarations depend only on `propext`, `Classical.choice` and
  `Quot.sound` (`lean/audit/AxiomAudit.lean`).
* Hosted CI at the exact pull-request head is required before merging.
