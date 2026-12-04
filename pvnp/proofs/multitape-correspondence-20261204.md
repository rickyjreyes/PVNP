# Single-tape/multitape correspondence on the manuscript machine (4 December 2026)

Lean module: `lean/PVNP/MultiTape.lean`.

The proof of Part I, Appendix A, Proposition "Uniform symbolic verification" (I-29) ends with
"A standard multitape Turing implementation is polynomial-time". The repository's complexity
classes are defined with single-tape machines: the ordinary `Discrete.TM` for `P_TM`, and the
manuscript machine `PartIITuring.MTM` of Part II, Definition `def:tm`, for `PartIIUniform.FP`.
This note records a machine model with finitely many tapes and its kernel-checked correspondence
with those classes.

## Terminal theorems

```lean
theorem PVNP.MultiTape.P_multi_eq_P_TM : P_multi = P_TM

theorem PVNP.MultiTape.FP_multi_iff_FP (f : List Bool → List Bool) :
    FP_multi f ↔ PartIIUniform.FP f

theorem PVNP.MultiTape.Sim.simulate {x : List Bool} {t : ℕ} (hF : K.FirstHalt x t) :
    ∃ T ≤ 2 * t * t + (2 * x.length + 7) * t + 3 * x.length + 6,
      (machine K).FirstHalt x T ∧
      (((machine K).run ((machine K).init x) T).q = .acc ↔ (K.run (K.init x) t).q = K.qacc) ∧
      ∀ y, K.Shows (K.run (K.init x) t) y →
        (machine K).Shows ((machine K).run ((machine K).init x) T) y
```

Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## The model `KTM ι`

A `KTM ι` has:

* one two-way infinite tape and one head for each index in a finite type `ι`;
* a finite control and a finite tape alphabet, with input symbols `inp 0`, `inp 1` and a blank;
* a total transition function. It reads the symbols under all heads, writes one symbol on every
  tape, and moves every head left, right or not at all (`Dir`).

The input starts on tape `io`, every other tape is blank, and every head starts on cell `0`.
Halting, acceptance and the output convention follow `MTM`: the first entry into `qacc` or `qrej`,
and the output shown on tape `io` in the `MTM.Shows` convention.

* `P_multi`: languages decided by some `KTM (Fin k)` within a polynomial `p(|x|)` of steps.
* `FP_multi`: functions computed by some `KTM (Fin k)` within a polynomial number of steps.

## The simulator `Sim.machine K`

The simulator is an actual `MTM`. Every cell carries:

* the symbols of all tapes at that cell;
* a mark for each head on that cell;
* two boundary flags.

The simulated region `[L, R]` starts as `[−1, max(n, 1)]` and grows by one cell on each side per
simulated step. Every head stays strictly inside the region (`head_bound`), and every tape is blank
outside it (`tape_out`).

1. **Set-up** (`init_phase`, `2·max(n,1) + 1` steps). Mark every head on cell `0`. Put the right
   flag on the first blank cell after the input. Come back to cell `−1`. The control state now holds
   `K`'s state and the symbols under `K`'s heads.
2. **One step of `K`** (`round`, `2(R − L) + 3` steps). The step proceeds as follows.
   * At `L`, the machine sets the left flag and applies `δ`. If `K`'s state is halting, it goes to
     the clean-up instead.
   * A right pass (`wr_cell`) writes every tape under its head and moves the right-moving marks
     one cell. At `R` it drops the carried marks and moves the right flag to `R + 1` (`wr_last`).
   * A left pass (`lm_cell`) moves the left-moving marks and records the symbols under the new
     marks. At `L` it drops the carried marks, completes the read vector and clears the left flag
     (`lm_last`). The next round begins at `L − 1`.
3. **Clean-up** (`finish`, `R − L + 1` steps). One right pass replaces every cell of the region by
   the symbol of tape `io` alone. The simulator then halts in `acc` or `rej`, matching `K`.

The two passes are instances of the general cell-by-cell pass lemmas `passR` and `passL`, which
hold for any `MTM`. Every action is a transition of the simulator's finite control and finite
alphabet: locating the heads, writing, moving marks, extending the region and producing the
output. Nothing is charged outside the step count.

## Correctness

* `rounds`: before `K` halts, round `s` starts in the configuration that encodes `K`'s
  configuration after `s` steps, with region `[−1 − s, max(n,1) + s]`. Rounds `0, …, s − 1` take
  `roundTime (max(n,1)) s = 2s² + (2·max(n,1) + 3)s` steps (`roundTime_eq`).
* `simulate`: if `K` first halts at time `t`, the simulator first halts at a time
  `T ≤ 2t² + (2n + 7)t + 3n + 6`. It accepts iff `K` accepts, and it shows every output that `K`
  shows.
* `ofMTM`: every `MTM` is a one-tape `KTM`. Its runs are the runs of the `MTM` (`ofMTM_run`), so
  it halts, accepts and outputs exactly as the `MTM` does.
* `P_multi_subset_P_TM` uses `simulate`, then `poly_le_cmax` and `P_Turing_subset_P_TM`.
  `P_TM_subset_P_multi` uses `P_TM_subset_P_Turing` and `ofMTM`. `FP_multi_iff_FP` combines
  `simulate` with `sim_bound` in one direction and `ofMTM` in the other.

## Scope

* Machines with finitely many tapes decide exactly the `P_TM` languages and compute exactly the
  `PartIIUniform.FP` functions in polynomial time. A proof step that appeals to a polynomial-time
  multitape implementation, such as the proof of I-29, is therefore sound for the repository's
  single-tape classes.
* This is infrastructure. It changes no inventory status. I-2, I-16 and I-32 stay Open, and
  classical P versus NP remains unresolved.

## Verification

* `lake env lean PVNP/MultiTape.lean`: no errors or warnings.
* The 35 new audited declarations depend only on `propext`, `Classical.choice` and `Quot.sound`
  (`lean/audit/AxiomAudit.lean`).
* Hosted CI at the exact pull-request head is required before merging.
