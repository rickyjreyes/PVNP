# Manuscript review package

[PDF](main.pdf) | [LaTeX](main.tex) | [Exact theorem statements](theorem-map.json)

Source revision: `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (public main source; no new proof changes). This is an author-review draft, not an aiXiv submission or separate release. The existing public release/rights/patent approval gate remains unchanged.

Verification: successful [Lean workflow 48685048068](https://github.com/rickyjreyes/PVNP/actions/runs/48685048068) at `6e90865be7aaa4ef1665a713dfbb4fbb40a2f3b5`. Both commits' complete 312-file Lean subtrees were compared by Git blob ID and are identical. No fresh kernel build or root-specific axiom audit is asserted. The theorem map has 19 source declaration entries, with source signatures copied verbatim (excluding proof bodies), original file and line numbers, and manuscript labels or headings. It is a coverage map for this paper, not a modification of any proof.

Build with `pdflatex -interaction=nonstopmode -halt-on-error main.tex` twice. Existing source results only. Original AI research roles and novelty assessment require author review; OpenAI ChatGPT prepared the exposition.

Compiled PDF: 4 pages. Both LaTeX passes succeeded, with no overfull boxes or unresolved references on the final pass. Every page rendered and inspected; text and page bounds checked.

- PDF SHA-256: `f55f37529b03de459c3047922ad6ba7338cba4e680fb8c4865c846d31e3beb26`
- LaTeX SHA-256: `d16725742b9f3a939670f2cdc73b73e3ced838cf314d768908fe916caf68d49e`
