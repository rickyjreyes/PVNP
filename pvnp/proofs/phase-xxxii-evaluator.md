# Phase XXXII: the restricted continuum evaluator and `P_phys,restricted ⊆ P_TM` (29 November 2026)

New Lean modules (28, with 1,138 registered theorems), all on the branch
`research/phase-xxxii-evaluator-20261128`:

| Layer | Modules |
|---|---|
| Register machine on tracks, compiled to the single-tape TM | `SweepReg`, `SweepRegLib` |
| Integer Taylor recurrence and its Kronecker packing | `EvalKron`, `EvalTaylor`, `EvalWords`, `EvalLevel`, `EvalRec`, `EvalSpec`, `EvalMode`, `EvalOrder` |
| One integration step, the step loop, the readout | `EvalStep`, `EvalInteg`, `EvalReadout` |
| The device class and the analytic error budget | `EvalDevice`, `EvalBudget`, `EvalBounds`, `EvalParams` |
| Setup, loader and bootstrap programs | `EvalSetup`, `EvalStages`, `EvalLoad`, `EvalBoot` |
| The program, its run, the loop invariant | `EvalProg`, `EvalRun`, `EvalLink` |
| The end-to-end theorem, size bounds, the constants | `EvalMain`, `EvalSize`, `EvalChoose` |
| Consequences for the separation conjectures | `EvalSeparation` |

The source revision of the frozen claims is unchanged; the previous merge on `main` is `2b57dc0`.

## Outcome

- **Proved (kernel-checked), registry C7.5, C7.6, C7.7.** Every language decided by a rational
  analytic-input continuum device is decided by a polynomial-time Turing machine
  (`restricted_subset_P_TM`):

  `{Lang | ∃ D : RDev, D.Decides Lang} ⊆ P_TM`.

  The machine is explicit: one register program `evalProg D P cT dT`, compiled to the repository's
  single-tape TM by `mem_P_TM_of_run`. Its constants `P, cT, dT` depend only on the device.
- **The computational equivalence of device and machine** (`restricted_evaluator`). For every
  device `D` deciding `Lang` there are constants and a polynomial `p` such that, on every input
  `x`, the program halts within `p(|x|)` charged steps and its output register is nonzero exactly
  when `x ∈ Lang`, that is, exactly when the device reads above its threshold.
- **Proved, registry C6.6.** The scaled integer Taylor recurrence runs on the TM (`run_levels`)
  and equals the Galerkin Taylor coefficients times the integer scales (`gco_eq_le`).
- **Axioms.** `restricted_subset_P_TM`, `restricted_evaluator` and `eval_run` depend only on
  `propext`, `Classical.choice` and `Quot.sound`.
- **Not proved: the reverse inclusion.** `P_TM ⊆ {Lang | ∃ D : RDev, D.Decides Lang}` would need a
  fixed device to compute every polynomial-time language from the raw input bits. That is
  registry C8 (#103). It was open when this note was written; it is now refuted for `RDev` by the
  phase symmetry of the equation and the detector (`not_P_TM_subset_restricted`, registry C8.5, see
  `phase-xxxii-c8-gauge.md`). The charged zero-mode class of `zeroDev_languages_eq_P_TM`
  reaches `P_TM` only through a polynomial-time encoder that prepares the answer, so it is not
  used here and does not count.
- **I-11 stays Restricted.** The manuscript's physical class (rails, charged encoders, arbitrary
  devices) is broader than `RDev`, and the reverse direction is open.
- **Scope.** `RDev` was introduced during formalization; it is not the WCC class of the published papers (`published-papers-ledger.md`, §1).
- **Classical P versus NP remains unresolved.**

## 1. The device class

A device `D : RDev` (`EvalBudget`) is given by natural and integer constants:

- the torus side `L = 2π ln/ld`, the coefficients `κ = kn/kd`, `β = (bn/bd) L²`,
  `γ = (gn/gd) L⁴` with `gn > 0`;
- a detector `χ = Σ_{k ∈ box Rh} (H_k/Ah) e_k`, with Gaussian-integer `H_k`, `H_{−k} = conj H_k`;
- the threshold `θ = θn/(θd L)`;
- the margin `m(n) = e^{−mc (n+1)^me}/(md L)`, so margins may be exponentially small;
- the horizon `T(n) = tn (n+1)^te / td`, a polynomial;
- the data box `R₀(n) = r0 (n+1)^e0` and the word width `w`.

**The input enters the physics directly.** The input `x` is read in `w`-bit words, and the
Fourier coefficient of the initial datum at the mode `k ∈ box R₀(n)` is
`dat x k = (word(2 idx k) + i word(2 idx k + 1)) / 2^w`. No machine prepares or transforms the
input, and no machine is part of the device.

**`D.Decides Lang`** asks only about the PDE: for every input `x` and every solution `u` of the
frozen equation with `u(0) = u₀(x)`, the detector reads at least `θ + m(|x|)` at time `T(|x|)` on
members and at most `θ − m(|x|)` on non-members.

The definition does not mention machines, costs or the answer. Admissibility is the rational
coefficient field, `γ > 0`, a polynomial horizon and a margin with polynomially many bits.

## 2. The evaluator

`evalProg D P cT dT` (`EvalProg`) runs four phases.

1. **The bootstrap** (`boot`, `run_boot`) extends the tape to
   `Nb(n) = n + cT + dT·n + cT (n+1)^dT` cells, measures `n`, and writes `n + 1`.
2. **The setup** (`setupP`, `run_setup`, `sS_vals`) computes every constant of the integration
   from `n + 1`:
   - the cutoff `R`, the order `q`, the step count `N_st = tn (n+1)^te · N'`, the precision
     exponent `a` and the word width `W_b`, all monomials in `n + 1`;
   - the Kronecker layout, masks and the excess words, by counted loops;
   - `q!`, the recurrence scalars `B_μ, B_ν, B_ξ`, the step denominator `HD` and `HD^q`;
   - the readout constants and the packed detector;
   - the loaded initial data `C₀ = θd 2^{a−w} · words(x)`, packed with its reflection.
3. **The integration loop** (`run_steps`) runs `N_st` rounded Taylor steps of order `q` on the
   packed integer data.
4. **The readout** (`run_det`) forms `Re((D ⋆ H) ⋆ C)(0)` by two Kronecker products, reads the
   centre word, and compares it with the threshold word.

**The setup's register file is the loop invariant** (`bstate_self`, `ebase_of`, `enf_of`). The
integer scalars realise the device's rational coefficients exactly (`wdisp_eq`, `scal_mu`,
`scal_nu`, `scal_xi`, `step_size`). The constant `π` cancels: the dispersion
`(κ − |2πk/L|²)² = (kn ln² − kd ld²|k|²)² / (kd ln²)²` is rational. The algebra constant `C_A`
enters only the error analysis, never the machine. The loaded data is exactly `A · co(u₀(x))`
with `A = θd 2^a` (`data_eq`).

## 3. Correctness, word sizes and cost

**Correctness** (`eval_run`) combines two results.
- The analytic budget (`RDev.eval_correct`, `EvalBudget`). The rounded integer integration stays
  within the readout margin of the PDE solution, and every scaled state stays in the ball of
  radius `K₀(n) + 1`.
- The word-size conditions `WOK`. From the state bound, every integer Taylor coefficient of every
  step is at most `M_c = A K (B λ + 1)^q` (`ebd_of_bound`), and the readout's products fit
  (`det_hb`, `coef_bound`). So the packed words never overflow.

**The size conditions** are `SOK` (setup), `LOK` (loop and readout) and `WOK` (word width).
`exists_params` chooses all constants for every device:
- the integration budget `cR … da` by `budget_exists`;
- the word width `W_b`, from an exponential-polynomial bound on all word sizes (`reb_Etot`);
- the tape constants `cT, dT`, from a monomial bound on all lengths (`npb_Ptot`) and an
  exponential-polynomial bound on all stored values (`neb_Xtot`).

**Cost** (`npb_cost`). The charged step count `evalCost` is the sum of the bootstrap, the setup,
`N_st` integration steps and the readout. It is bounded by `C (n+1)^d`, by closure of monomial
bounds under sums, products and composition (`EvalSize`).

## 4. Theorems

| Theorem | Statement |
|---|---|
| `run_boot` | the bootstrap's tape and register file, and its cost |
| `run_setup`, `sS_vals` | **the setup** runs to the register file `sS` at cost `setupCost`; the values of `sS` |
| `bstate_self`, `ebase_of`, `enf_of` | the setup's register file is the integration loop's invariant |
| `wdisp_eq`, `scal_mu`, `scal_nu`, `scal_xi`, `step_size` | the integer recurrence realises the device's rational coefficients exactly |
| `data_eq`, `Cz_supp`, `coef_bound` | the loaded data is the encoded datum; state bounds bound every coefficient |
| `eval_run` | **the end-to-end evaluator** under the size conditions |
| `exists_params` | **constants exist for every device**, for every input length |
| `npb_cost` | the cost is polynomial |
| `restricted_evaluator` | **device decision = machine decision**, in polynomial time |
| `restricted_subset_P_TM` | **`P_phys,restricted ⊆ P_TM`** |

## 5. Progress (registry)

```
C6   Constants and series on the TM                                               [#################...]  83% (5/6)    60%
C7   End-to-end continuum evaluator, P_phys in P_TM (#99, I-11)                   [####################] 100% (11/11)    95%
C8   P_TM in P_phys: controlled SAT dynamics and TM embedding (#103, I-3, I-37)   [##########..........]  50% (2/4)    35%
C9   Universal separation (I-2, I-16, I-32)                                       [....................]   0% (0/3)     0%
C12  Classical P versus NP                                                        [....................]   0% (0/1)     0%
```

- C6.6 is proved, so C6 moves from 4/6 to 5/6 (subjective 45% → 60%). C6.3 (the constant `C_A`)
  stays open. The evaluator does not need it.
- C7.5, C7.6 and C7.7 are proved, so C7 moves from 8/11 to 11/11 (subjective 70% → 95%). The
  subjective estimate stays below 100% because the class is the rational analytic-input class.
- C8 is unchanged.
- The ledger is unchanged: I-11 stays Restricted.

## 6. Consequences for separation (I-2, I-16, I-32)

- **The proved direction cannot carry a physical lower bound to Turing machines.**
  `restricted_subset_P_TM` says a device is never faster than a Turing machine, up to a
  polynomial. A device in this class that decides SAT would therefore give `SAT ∈ P_TM`, hence
  `P = NP` (with `CookLevin`).
- The manuscript's transfer needs the other direction: hardness of SAT for devices implies
  hardness for Turing machines. That needs `P_TM ⊆ P_phys` without hidden computation (C8, #103).
  It is false for `RDev` (C8.5, `phase-xxxii-c8-gauge.md`) and open for broader classes.
- **Kernel-checked consequences** (`EvalSeparation`):
  - `rdev_SAT_collapse`: a restricted device deciding `SAT_dense` gives `P_TM = NP_TM`;
  - `no_rdev_SAT_of_P_ne_NP`, `no_rdev_SAT_of_SATLowerBound`: under `P_TM ≠ NP_TM`, or under
    `CrossingSAT.SATLowerBound`, no restricted device decides `SAT_dense`;
  - `rdev_SAT_iff`: given the reverse inclusion for the single language `SAT_dense` (the C8
    direction for that one language, as a hypothesis; C8.5 refutes the full inclusion, not this
    instance), a restricted SAT device exists if and only if `P_TM = NP_TM`.

  These are implications between open statements. They settle neither side, and they do not
  count toward C9 or C12.
- **No new separation mechanism.** `CrossingSAT.SATLowerBound` is neither proved nor refuted, no
  verified polynomial-time SAT algorithm is given, and C9 stays at 0/3.
- **Classical P versus NP remains unresolved.**

## 7. Verification

Local receipt for commit `c86e3a5` (Lean tree `4a5dee73dedd01826716d68adb5970e9ca0ab632`):
- `lake build` passed (7,479 jobs).
- Transitive axiom audit: `lake env lean audit/AxiomAudit.lean` with `audit/check_axioms.py` reports
  2,774 declarations, using only `propext`, `Classical.choice` and `Quot.sound`, and no `sorryAx`.
  The 22 auxiliary lemmas whose names end in a prime are not listed: the checker cannot parse such
  names. The principal theorems' audits cover them transitively.
- Statement integrity:
  - the elaborated statements of `restricted_subset_P_TM`, `restricted_evaluator` and
    `rdev_SAT_collapse` were printed and checked;
  - so were the definitions `RDev.Decides`, `RDev.u0`, `RDev.dat` and `P_TM`;
  - `RDev.eval_correct` applies the device hypothesis to the genuine solution given by
    `global_wellposed`, so `Decides` is not vacuous;
  - no `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by`, `unsafe` or `opaque` occurs in
    the new modules.
- Executable checks:
  - `python3 -m unittest discover -s pvnp/tests` ran 99 tests, OK;
  - `node pvnp/dashboard/build.js --check` and `node pvnp/dashboard/check.js` pass;
  - `python3 pvnp/phase_xxxi/progress.py --check` passes.
