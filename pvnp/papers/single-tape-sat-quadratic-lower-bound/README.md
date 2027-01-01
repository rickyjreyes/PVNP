# A Quadratic First-Answer Time Lower Bound for Dense CNF Satisfiability on Single-Tape Turing Machines

Richard J. Reyes · ORCID 0009-0005-5975-8718 · Independent Researcher · 2027-01-01

- [LaTeX](main.tex) · [PDF](main.pdf) · [References](references.bib)
- [Theorem-fidelity audit](FIDELITY_AUDIT.md) · [Exact Lean statement mapping](theorem-map.json) · [Axiom audit file](verify.lean)
- Lean sources: `CrossingTrace`, `CrossingHennie`, `CrossingSAT`, `CrossingSATSets`, `CrossingSATMatrix`, `QuadraticHorizon`, `SATVerifier`, `SATTarget`, `VerifierCrossing`, `LowerBoundFramework` (all in `lean/PVNP/`; commit history in Appendix A).
- Source commit `962fadebfe5a969f2a6344e4f820da20fa9a63f3`; Lean/Mathlib v4.23.0.
- Verification receipt reused: https://github.com/rickyjreyes/PVNP/actions/runs/48685048068 (success) at `6e90865be7aaa4ef1665a713dfbb4fbb40a2f3b5`; identical Lean tree. No Lean file was changed; no Lean build was rerun.

**Main result (unconditional).** Every correct single-tape decider `M` of `SAT_dense` has rejected inputs `x` of unbounded length with `|x|^2 ≤ 384 · L_M · ftime_M(x)`, where `L_M = ⌊log₂(3|Λ|+1)⌋ + 1` (`CrossingSATMatrix.quadratic_arbitrarily_large`). For every budget `H ≥ N(L_M+4)` there is a rejected `x` with `H/3 < |x| ≤ H` and `H^2 ≤ 3456 · L_M · ftime_M(x)` (`quadratic_every_budget`). The split- and set-family bounds are also stated exactly.

**Documentation note.** The repository README and `lean/README.md` summarize the single-tape result as `Ω(N²/(log N · log|Λ|))` (the set family). The Lean development already contains the stronger quadratic statement above, which is the main theorem here. The summaries were not edited in this PR.

**Scope.** Fixed-polynomial single-tape lower bounds. The same family has linear-size promise circuits, and the verifier language `V_SAT ∈ P_TM` satisfies a quadratic crossing bound of the same form, so the method cannot separate `P_TM` from `NP_TM`. `SAT_dense ∉ P_TM` (which would give `P_TM ≠ NP_TM`) is not proved.

**Novelty classification (A–E).** D: the technique (Hennie crossing sequences and fooling sets across a padding block) is classical. The statement for this CNF encoding, its explicit constants and the machine-checked proof are the formalization and application. No prior published quadratic single-tape bound for a CNF-SAT encoding was located, and no priority is claimed. CSLib Frontier formalizes a quadratic-over-logarithmic SAT lower bound under its own encoding and decision convention; direct equivalence to the dense encoding and first-answer model has not been established. See the manuscript bibliography.

**Review status.** Exposition and PDF prepared; author review and external review pending. No external submission is authorized; the repository is private.

**AI provenance.** Manuscript prepared on 1 January 2027 with Anthropic Claude, used through Claude Code: translation of the formal proofs into prose, LaTeX, literature comparison, fidelity audit. OpenAI ChatGPT contributed the CSLib comparison and consolidated the overlapping manuscript drafts. No new mathematics. The formalization commits carry their own authorship and co-author trailers.

Compile with `pdflatex main.tex` twice in this directory.
