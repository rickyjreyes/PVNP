# Exact Readout Degree for Coherent Clause-Superposition Devices on Tseitin Chain Formulas

Richard J. Reyes · ORCID 0009-0005-5975-8718 · Independent Researcher · 2027-01-01

- [LaTeX](main.tex) · [PDF](main.pdf) · [References](references.bib)
- [Theorem-fidelity audit](FIDELITY_AUDIT.md) (verbatim Lean statements, hypothesis-by-hypothesis comparison, omissions)
- [Exact Lean statement mapping](theorem-map.json) · [Axiom audit file](verify.lean)
- Lean source: `lean/PVNP/InterferenceOrder.lean` (added in `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV, PR 147), plus `CubeInterface.lean` and `SATVerifier.lean` for two cited statements.
- Source commit `962fadebfe5a969f2a6344e4f820da20fa9a63f3`; Lean/Mathlib v4.23.0.
- Verification receipt reused: workflow run https://github.com/rickyjreyes/PVNP/actions/runs/48685048068 (success) at `6e90865be7aaa4ef1665a713dfbb4fbb40a2f3b5`; the Lean trees of `6e90865` and `962fade` are identical. No Lean file was changed and no Lean build was rerun for this manuscript.

**Results (all unconditional; repository kinds preserved).** A coherent clause-superposition device whose readout polynomial has total degree `d` misclassifies a Tseitin chain formula over `m + 1` variables whenever `d < m`, so no such device decides satisfiability, and degree-2 readouts fail on four variables; readout degree `m` suffices for all chain formulas over `m + 1` variables (tightness); `r` rounds of degree-`q` updates with a degree-`d` readout fail once `q^r d < m`; the `N = 6(m+1)^2` slice of `SAT_dense` has threshold degree at least `m`. The mechanism is the Minsky–Papert parity theorem (equivalence shown in §2).

**Scope.** No time lower bound: `PARITY ∈ P_TM` has maximal threshold degree. Obligation I-2 stays Open in the repository register. Bounded-error readouts are not treated.

**Novelty classification (A–E scale of the assignment).** C — a restricted, model-specific result: the device theorems, the exactness construction, the nonlinear-round bound and the `SAT_dense` threshold-degree bound are stated for this device class and this encoding, and their common engine is the Minsky–Papert parity theorem, whose equivalence with the Lean statement is shown in §2 of the paper.

**Review status.** Exposition and PDF prepared; author review and external review pending. No external submission is authorized; the repository is private.

**AI provenance.** Manuscript prepared on 1 January 2027 with Anthropic Claude, used through Claude Code: translation of the formal proofs into prose, LaTeX, literature comparison, fidelity audit. No new mathematics. The 10 December 2026 formalization commit carries its own co-author trailer; earlier research provenance is as recorded in the repository history.

Compile with `pdflatex main.tex` twice in this directory. The bibliography is embedded; `references.bib` holds the same records.
