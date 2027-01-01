# Representation Invariance, Resource Transfer and Confinement

Equivalence theorems and unconditional obstructions for physical lower-bound programmes.

Richard J. Reyes · ORCID 0009-0005-5975-8718 · Independent Researcher · 2027-01-01

- [LaTeX](main.tex) · [PDF](main.pdf) · [References](references.bib) (the PDF uses the embedded bibliography, which has the same entries)
- [Theorem-fidelity audit](FIDELITY_AUDIT.md) · [Exact Lean statement mapping](theorem-map.json) · [Axiom audit file](verify.lean)
- Lean modules: `RepresentationInvariance`, `ResourceTransfer`, `GeometricConfinement`, `LocalityBarrier`, `ObstructionGraph` (Phase XXXV, commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2`); `CubeInterface`, `ObligationCore` (Phase XXXIV, commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`).
- Source commit `962fadebfe5a969f2a6344e4f820da20fa9a63f3`; Lean/Mathlib v4.23.0.
- Verification receipt reused: https://github.com/rickyjreyes/PVNP/actions/runs/48685048068 (success) at `6e90865be7aaa4ef1665a713dfbb4fbb40a2f3b5`; identical Lean tree. No Lean file was changed; no Lean build was rerun.

## Results, by statement type

**[E] Equivalence theorems** (the equivalence is proved unconditionally; neither side is asserted):
- An invariant property that holds for `SAT_dense` and fails for some nontrivial language of `P_TM` exists ⇔ `P_TM ≠ NP_TM` (`separating_invariant_iff`).
- A complete representation with a superpolynomial lower bound for `SAT_dense` exists ⇔ `P_TM ≠ NP_TM` (`four_properties_iff`). The same holds for the optimal cost over sound families with a complete member (`optimal_lowerBound_iff`), and for a sound representation that separates (`separating_lowerBound_iff`).
- `SAT_dense` lies outside each of eight classes proved equal to `P_TM` ⇔ `P_TM ≠ NP_TM` (`edge_complete_classes`, `SAT_not_mem_WCCD_iff`).
- Obligation core (`obligations_core`): I-2 ⇔ I-16 ⇔ `P_TM ≠ NP_TM` ⇔ I-32, and I-32NU ⇔ `SAT_dense ∉ P/poly`. It also shows I-32NU ⇒ I-16 and gives the Π₂ normal form.

**[U] Unconditional theorems:**
- Nontrivial `P_TM` languages are pairwise polynomial-time equivalent, so invariant properties are constant on them.
- CubeExcess and OrderExcess are not invariant (`PARITY ≡ firstBit`; `B→ = n2ⁿ` versus `2ⁿ`).
- Transfer criterion and confinement dichotomy, with both branches realized (Turing representation; restricted C8 devices with a lower bound for `firstBit ∈ P_TM`).
- Zero lattice cost: every `P_TM` language is decided by a one-cell, one-bit, radius-0 uniform machine at lattice time 0. Stationary = `P_TM`; dimension invariance.
- Mesh separator bound `sep(L,ψ) ≤ 2(⌊L/h⌋+1)L`, and the vacuity principle for I-32.
- Cube interface: `B→(f) + B→(f ⊕ PARITY) = n2ⁿ`; at least half of all functions have `B→ ≥ 2ⁿ`; the property is not useful against P/poly; neither is "threshold degree ≥ d(n)". CubeGrowth holds for `SAT_dense` (c₀ = 1/2, γ = 1/3) and for `PARITY`.
- Sweep theorem: local check systems on `[L]^{D+1}` have single-flip paths with energy ≤ `(r+1)qL^D`. The complete repetition code has barrier `⌊n/2⌋⌈n/2⌉`.

**[R] Restricted model:** edges for the charged constant class (I-32 ⇔ `L ∉ P_TM`; with temporal charge T ⇔ no T-time TM; false for `SAT_dense` with exhaustive charge).

**Register status unchanged:** I-2, I-16, I-32 and SATLowerBound stay **Open**. Nothing here asserts or refutes `P_TM ≠ NP_TM`.

**Not stated (not formalized):** the bandlimited O(KL) separator variant in `phase-xxxv-unified-obstruction.md`, and the constructivity condition of natural proofs.

## Novelty classification (A–E)

D overall.
- The proof techniques are elementary: the trivial reduction inside P, Cook–Levin, contraposition, Hausdorff measure of segments, and a sweep argument.
- The contribution is the exact characterization of what each lower-bound formulation of the programme implies, with machine-checked proofs and explicit constants.
- Parts have known analogues, cited with the precise correspondence:
  - every nontrivial P language is complete under polynomial-time many-one reductions (Arora–Barak);
  - B→ = 2ⁿ·(total influence) (O'Donnell);
  - the usefulness definition is that of Razborov–Rudich;
  - energy barriers of local codes have been studied in the quantum setting (Bravyi–Terhal).
- No priority is claimed for the sweep bound. Companion work on `InvariantRegression` is in PVNP PR 153 and is not duplicated here.

## Review status and provenance

Exposition and PDF prepared. Author review and external review are pending. Private repository: no external release or submission.

Manuscript prepared on 1 January 2027 with Anthropic Claude, used through Claude Code: translation of the formal proofs into prose, LaTeX, literature comparison, fidelity audit. No new mathematics. The formalization commits carry their own authorship and co-author trailers.
