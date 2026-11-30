# Registry C8: the phase symmetry of restricted devices (29 November 2026)

Lean module: `lean/PVNP/EvalGauge.lean` (namespace `PVNP.Discrete.SweepReg.Ev`). The device class,
the equation, the encoder and the detector are the ones merged with PR #128 (merge commit
`5ea6466`). Nothing in them is changed, weakened or redefined.

## Outcome

- **Refuted, registry C8.5.** `P_TM ⊆ {Lang | ∃ D : RDev, D.Decides Lang}` is false
  (`not_P_TM_subset_restricted`). The first-bit language `firstBit = {x | x.head? = some true}` is in
  `P_TM` (`firstBit_mem_P_TM`), and no restricted device decides it (`not_decides_firstBit`).
- **Strict inclusion.** `{Lang | ∃ D : RDev, D.Decides Lang} ⊂ P_TM` (`restricted_ssubset_P_TM`),
  combining the refutation with `restricted_subset_P_TM` (PR #128).
- **The class is not empty** (`restricted_class_nonempty`). A device with zero detector, threshold
  `−1/L` and margin `1/L` decides the language of all words (`Dacc_decides_univ`). So the strict
  inclusion does not compare an empty class with `P_TM`.
- **Still open.** C8.3 and C8.4 (charged controlled evolutions and a TM embedding in them), and I-11
  for the manuscript's broader physical class. **Classical P versus NP remains unresolved.**

## The mechanism

1. **Gauge covariance** (`isSolution_unit`). If `u` solves the frozen equation and `‖c‖ = 1`, then
   `t ↦ c • u t` solves it too. The nonlinearity commutes with unit phases (`fnl_unit`, from
   `fnl_eq`, `TorusNonlin.lean:290`). The coefficient map and the field are linear (`co_smul`,
   `TorusH2.lean:338`; `field_smul`, `TorusSeries.lean:222`), and so are Fourier coefficients
   (`fc_const_mul`). `IsSolution` is at `TorusWellPosed.lean:49`.
2. **A phase-blind detector** (`Jdet_unit`). `Jdet L χ v = ∫ Re(field χ) · |field v|²`
   (`TorusFlux.lean:46`) sees only `|ψ|`, for every detector `χ`.
3. **The encoder packs words into real and imaginary parts** (`EvalBudget.lean:290–298`). Word `i`
   is `⌊val x / 2^{iw}⌋ mod 2^w`. The mode with box index `j` gets `(word 2j + i · word (2j+1))/2^w`.
   - Take `x = 1 0^w` (`val x = 1`) and `y = 0^w 1` (`val y = 2^w`), both of length `w + 1`.
   - Then `x` has only word 0 equal to 1, and `y` has only word 1 equal to 1 (`word_gx`, `word_gy`).
   - So `dat y = I • dat x` (`dat_gy`). With `mkB_smul` (`EvalDevice.lean:42`), `u0 y = I • u0 x`
     (`u0_gy`).
4. **No device separates phase-equivalent data** (`decides_gauge`). Let `u` be the global solution
   from `u0 x` (`global_wellposed`, `TorusWellPosed.lean:145`). Then `I • u` is a solution from
   `u0 y`, with the same detector reading at `T(n)`. `Decides` (`EvalBudget.lean:302`) quantifies
   over every solution, so opposite verdicts would give `θ + mg n ≤ θ − mg n`. This contradicts
   `mg_pos`.
5. **The language is easy.** One register primitive (`spread`) puts the parity of the input register
   into an output register. The cost is `2n + 2` and the polynomial bound is `4n + 6`
   (`firstBit_mem_P_TM`, via `SweepReg.mem_P_TM_of_run`).

## Feasibility audit

| Test | Finding |
|---|---|
| high-index sensitivity | Words of index at least `2(2R₀+1)²` are never read (`EvalBudget.lean:292–298`). Not an obstruction for every device, since `R₀` is a device constant. |
| amplification | Not needed for the result. The horizon is polynomial and the margin is `e^{−poly}` (`EvalBudget.lean:286–288`). |
| conservation laws, invariant subspaces | The invariant used is the U(1) gauge orbit. Other invariants were not needed. |
| phase, sign, translation | **Phase: the obstruction** (above). Sign (`c = −1`) gives no input pair, because words are nonnegative. Translation acts on the detector, which is not translation-invariant in general. |
| reversibility | Not needed. |
| finite detector | `Jdet_unit` holds for every detector `χ`. |
| uniform resources | The argument holds for every choice of `w`, `R₀`, `T`, `θ`, `mg` and the equation's coefficients. |
| indistinguishable outputs | Realised by `1 0^w` and `0^w 1`. |

Witness languages:
- **First-bit extraction** (indexed bit 0). Refuted for every device; this is the formalized case.
- **Last-bit extraction.** The same pair differs in its last bit as well. Not separately
  formalized.
- **PARITY and majority.** Both inputs of the pair have one `1`, so this argument does not touch
  these languages. Nothing is claimed about them.

## Scope and limits

- `RDev` is a model introduced during formalization. Its frozen equation, phase-blind detector and real/imaginary packing do not come from Parts I–III, so this result says nothing about the published claims (`published-papers-ledger.md`, §1).
- The obstruction comes from three features together: the gauge-invariant equation, the phase-blind
  detector, and an encoder that writes consecutive words into the real and imaginary parts of one
  mode. A device class that breaks any of them lies outside `RDev` and is not excluded here. The
  encoder is not redesigned (by instruction).
- The only member of the class exhibited here decides `Set.univ`. No device deciding a nonconstant
  language is constructed.
- Not examined: whether some phase-equivalent pair separates instances of `SAT_dense`. If one does,
  the device hypotheses of `EvalSeparation` cannot be met. Separation is outside this session's
  scope.

## Theorems

| Theorem | Statement |
|---|---|
| `fnl_unit`, `fc_const_mul`, `mkB_smul` | the nonlinearity, Fourier coefficients and box data commute with unit phases or constants |
| `isSolution_unit` | **gauge covariance**: `c • u` is a solution when `u` is and `‖c‖ = 1` |
| `Jdet_unit` | **the detector is phase-blind** |
| `decides_gauge` | no device separates two inputs of the same length with `u0 y = c • u0 x`, `‖c‖ = 1` |
| `word_gx`, `word_gy`, `dat_gy`, `u0_gy` | `0^w 1` has `I` times the datum of `1 0^w` |
| `firstBit_mem_P_TM` | first-bit extraction is in `P_TM` |
| `not_decides_firstBit` | no `RDev` decides it |
| `not_P_TM_subset_restricted` | **`¬ P_TM ⊆ {Lang \| ∃ D : RDev, D.Decides Lang}`** |
| `restricted_ssubset_P_TM` | **`{Lang \| ∃ D : RDev, D.Decides Lang} ⊂ P_TM`** |
| `Dacc_decides_univ`, `restricted_class_nonempty` | the class is not empty |

Elaborated statements:

```
not_P_TM_subset_restricted : ¬PVNP.Discrete.P_TM ⊆ {Lang | ∃ D, D.Decides Lang}
restricted_ssubset_P_TM : {Lang | ∃ D, D.Decides Lang} ⊂ PVNP.Discrete.P_TM
restricted_class_nonempty : {Lang | ∃ D, D.Decides Lang}.Nonempty
decides_gauge : ∀ (D : PVNP.Eval.RDev) {Lang : Set (List Bool)}, D.Decides Lang →
  ∀ {x y : List Bool}, x.length = y.length → ∀ {c : ℂ}, ‖c‖ = 1 →
    D.u0 y = c • D.u0 x → (x ∈ Lang ↔ y ∈ Lang)
```

## Progress (registry)

```
C8   P_TM in P_phys: controlled SAT dynamics and TM embedding (#103, I-3, I-37)   [############........]  60% (3/5)    35%
```

C8.5 is new and refuted, so the computed bar moves from 2/4 to 3/5. The subjective estimate is
unchanged: the open obligations C8.3 and C8.4 concern controlled evolutions, which this result does
not reach. Issue #103 stays open. The ledger is unchanged: I-11 stays Restricted.

## Verification

Local, commit `7d03a58` (Lean tree `f2737e4`), on top of `main` at `5ea6466`:
- `lake build` passed (7,480 jobs).
- The transitive axiom audit (`lake env lean audit/AxiomAudit.lean`, then `audit/check_axioms.py`)
  covers 2,789 declarations. They use only `propext`, `Classical.choice` and `Quot.sound`, and there
  is no `sorryAx`.
- Direct `#print axioms` reports `[propext, Classical.choice, Quot.sound]` for:
  `not_P_TM_subset_restricted`, `restricted_ssubset_P_TM`, `restricted_class_nonempty`,
  `not_decides_firstBit`, `firstBit_mem_P_TM`, `decides_gauge`, `u0_gy`, `restricted_subset_P_TM`
  and `restricted_evaluator`.
- Statement checks against the merged definitions:
  - `∀ D : RDev, ¬ D.Decides firstBit`;
  - for every device, `D.u0 (gy D.w) = I • D.u0 (gx D.w)`, the two inputs have equal length, and
    `firstBit` separates them;
  - `restricted_ssubset_P_TM` is `⊆` together with `¬ ⊇`.
- `EvalBudget.lean`, `EvalDevice.lean`, the torus modules, `SweepReg.lean` and `EvalChoose.lean`
  are unchanged against `main`.
- `EvalGauge.lean` contains no `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by` or
  `extern`.
- The dashboard checks (`build.js --check`, `check.js`), `progress.py --check` and the Python suite
  (99 tests) pass.
- Hosted checks are recorded on the pull request.
