# Theorem-fidelity audit: Exact Readout Degree for Coherent Clause-Superposition Devices on Tseitin Chain Formulas

Source of truth: the Lean declarations below at commit `962fadebfe5a969f2a6344e4f820da20fa9a63f3`
(private repository `rickyjreyes/PVNP`). Every Lean block is copied verbatim from that tree by
script; the manuscript was written from these statements. No Lean file was changed.

Verification receipt reused: workflow "PVNP Lean supporting theorems", run 48685048068, success,
head `6e90865be7aaa4ef1665a713dfbb4fbb40a2f3b5`; `git diff 6e90865 962fade -- lean/` is empty.

Notation: `Fintype.card ι` is |ι|; `OrderLE k g` is "order at most k" (Definition def:order of the manuscript);
`sgn x = ∏ i, if x i then -1 else 1`; `Formula`/`Clause`/`satisfiable` are the finite-CNF semantics of
`PartIExtended.lean` (literal `(v, s)` true iff `a v = s`). Repository "kind" labels are those of
`pvnp/proofs/phase-xxxiv-final-obligations.md` §3.1–3.2 and are preserved unchanged.

## Lemma (Closure) — manuscript number 2 (label `lem:closure`)

**Repository classification preserved:** closure properties (no repository kind label; Phase XXXIV §3.1 lists them as closure rules)

**Lean declaration** `PVNP.InterferenceOrder.OrderLE.const` — `lean/PVNP/InterferenceOrder.lean`, line 93 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem const (k : ℕ) (c : ℝ) : OrderLE (ι := ι) k (fun _ => c)
```

**Lean declaration** `PVNP.InterferenceOrder.OrderLE.mono` — `lean/PVNP/InterferenceOrder.lean`, line 96 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem mono (hkl : k ≤ l) (hg : OrderLE k g) : OrderLE l g
```

**Lean declaration** `PVNP.InterferenceOrder.OrderLE.add` — `lean/PVNP/InterferenceOrder.lean`, line 100 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem add (hg : OrderLE k g) (hh : OrderLE k h) : OrderLE k (fun x => g x + h x)
```

**Lean declaration** `PVNP.InterferenceOrder.OrderLE.smul` — `lean/PVNP/InterferenceOrder.lean`, line 109 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem smul (c : ℝ) (hg : OrderLE k g) : OrderLE k (fun x => c * g x)
```

**Lean declaration** `PVNP.InterferenceOrder.OrderLE.neg` — `lean/PVNP/InterferenceOrder.lean`, line 121 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem neg (hg : OrderLE k g) : OrderLE k (fun x => - g x)
```

**Lean declaration** `PVNP.InterferenceOrder.OrderLE.sub` — `lean/PVNP/InterferenceOrder.lean`, line 124 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem sub (hg : OrderLE k g) (hh : OrderLE k h) : OrderLE k (fun x => g x - h x)
```

**Lean declaration** `PVNP.InterferenceOrder.OrderLE.mul` — `lean/PVNP/InterferenceOrder.lean`, line 127 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem mul (hg : OrderLE k g) (hh : OrderLE l h) : OrderLE (k + l) (fun x => g x * h x)
```

**Lean declaration** `PVNP.InterferenceOrder.OrderLE.sum` — `lean/PVNP/InterferenceOrder.lean`, line 143 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem sum {β : Type*} (s : Finset β) (f : β → (ι → Bool) → ℝ)
    (hf : ∀ b ∈ s, OrderLE k (f b)) : OrderLE k (fun x => ∑ b ∈ s, f b x)
```

**Lean declaration** `PVNP.InterferenceOrder.OrderLE.pow` — `lean/PVNP/InterferenceOrder.lean`, line 152 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem pow (hg : OrderLE k g) : ∀ n : ℕ, OrderLE (n * k) (fun x => g x ^ n)
```

**Lean declaration** `PVNP.InterferenceOrder.OrderLE.prod` — `lean/PVNP/InterferenceOrder.lean`, line 158 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem prod {β : Type*} (s : Finset β) (f : β → (ι → Bool) → ℝ) (d : β → ℕ)
    (hf : ∀ b ∈ s, OrderLE (d b) (f b)) : OrderLE (∑ b ∈ s, d b) (fun x => ∏ b ∈ s, f b x)
```

**Lean declaration** `PVNP.InterferenceOrder.OrderLE.comp` — `lean/PVNP/InterferenceOrder.lean`, line 169 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem comp {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (φ : (ι' → Bool) → ι → Bool)
    (dep : ι → Finset ι') (hdep : ∀ i, (dep i).card ≤ 1)
    (hφ : ∀ i x y, (∀ j ∈ dep i, x j = y j) → φ x i = φ y i) (hg : OrderLE k g) :
    OrderLE k (fun x => g (φ x))
```

**Lean declaration** `PVNP.InterferenceOrder.OrderLE.eval_mvPolynomial` — `lean/PVNP/InterferenceOrder.lean`, line 308 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem OrderLE.eval_mvPolynomial {σ : Type*} {a : ℕ} (P : MvPolynomial σ ℝ)
    (v : σ → (ι → Bool) → ℝ) (hv : ∀ s, OrderLE a (v s)) :
    OrderLE (a * P.totalDegree) (fun x => MvPolynomial.eval (fun s => v s x) P)
```

| Lean hypothesis | Manuscript hypothesis | Comparison |
|---|---|---|
| `OrderLE k g`, `OrderLE l h` (and `OrderLE k h` for add/sub) | Ord(g) ≤ k, Ord(h) ≤ l; Ord(g′) ≤ k for sums | identical |
| `comp`: `dep i` with `(dep i).card ≤ 1` and `φ x i` determined by `x` on `dep i` | each output coordinate of φ depends on at most one input coordinate | identical (the witness `dep` is implicit in the prose) |
| `eval_mvPolynomial`: `∀ s, OrderLE a (v s)`, `P : MvPolynomial σ ℝ` | Ord(v_s) ≤ a for every variable s; P real polynomial of total degree D | identical; σ arbitrary type in Lean, "variables" in prose |

| Lean conclusion | Manuscript conclusion | Comparison |
|---|---|---|
| orders `k`, `k+l`, `n*k`, `∑ d b`, `k`, `a * P.totalDegree` | same bounds | identical constants |

**Omitted consequences:** None. `OrderLE.of_dependsOn` (a function of ≤k coordinates has order ≤k) is used implicitly in the definition-level remarks.

**Closest literature and exact differences:** Degree of products/compositions of multilinear polynomials; O'Donnell (2014) Ch. 1–2. No new content claimed.

## Lemma (Phase orthogonality) — manuscript number 3 (label `lem:orth`)

**Repository classification preserved:** orthogonality

**Lean declaration** `PVNP.InterferenceOrder.sum_sgn_mul_eq_zero_of_dependsOn` — `lean/PVNP/InterferenceOrder.lean`, line 233 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem sum_sgn_mul_eq_zero_of_dependsOn {J : Finset ι} {h : (ι → Bool) → ℝ}
    (hJ : J.card < Fintype.card ι) (hh : DependsOn J h) : ∑ x, sgn x * h x = 0
```

**Lean declaration** `PVNP.InterferenceOrder.sum_sgn_mul_eq_zero` — `lean/PVNP/InterferenceOrder.lean`, line 250 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem sum_sgn_mul_eq_zero {k : ℕ} {g : (ι → Bool) → ℝ} (hk : k < Fintype.card ι)
    (hg : OrderLE k g) : ∑ x, sgn x * g x = 0
```

| Lean hypothesis | Manuscript hypothesis | Comparison |
|---|---|---|
| `hk : k < Fintype.card ι` | k < |ι| | identical |
| `hg : OrderLE k g` | Ord(g) ≤ k | identical |
| (first lemma) `hJ : J.card < Fintype.card ι`, `DependsOn J h` | h depends on J with |J| < |ι| | identical |

| Lean conclusion | Manuscript conclusion | Comparison |
|---|---|---|
| `∑ x, sgn x * g x = 0` | Σ_x sgn(x) g(x) = 0 | identical |

**Omitted consequences:** None.

**Closest literature and exact differences:** Vanishing of the top Fourier coefficient for degree < n: O'Donnell (2014) Ch. 1 (orthogonality of characters). Proof in manuscript is the Lean single-flip involution.

## Theorem (No weak sign representation; no threshold) — manuscript number 4 (label `thm:nothreshold`)

**Repository classification preserved:** **unconditional** (`not_threshold`)

**Lean declaration** `PVNP.InterferenceOrder.not_weak_sign_rep` — `lean/PVNP/InterferenceOrder.lean`, line 265 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem not_weak_sign_rep {k : ℕ} {f : (ι → Bool) → ℝ} (hk : k < Fintype.card ι)
    (hf : OrderLE k f) (hnn : ∀ x, 0 ≤ sgn x * f x) : ∀ x, sgn x * f x = 0
```

**Lean declaration** `PVNP.InterferenceOrder.not_threshold` — `lean/PVNP/InterferenceOrder.lean`, line 273 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem not_threshold {k : ℕ} {g : (ι → Bool) → ℝ} (hk : k < Fintype.card ι) (hg : OrderLE k g)
    (θ : ℝ) : ¬ ∀ x, (sgn x = 1 ↔ θ < g x)
```

| Lean hypothesis | Manuscript hypothesis | Comparison |
|---|---|---|
| `hk : k < Fintype.card ι` | k < |ι| | identical |
| `hf : OrderLE k f` / `hg : OrderLE k g` | Ord(f), Ord(g) ≤ k | identical |
| `hnn : ∀ x, 0 ≤ sgn x * f x` | sgn(x) f(x) ≥ 0 for all x | identical |
| `θ : ℝ` arbitrary | θ ∈ ℝ arbitrary | identical |

| Lean conclusion | Manuscript conclusion | Comparison |
|---|---|---|
| `∀ x, sgn x * f x = 0` | sgn(x) f(x) = 0 for all x (equivalently f ≡ 0) | identical; the parenthetical equivalent uses only sgn x ∈ {±1} (`sgn_eq_one_or`) |
| `¬ ∀ x, (sgn x = 1 ↔ θ < g x)` | not (∀x: sgn(x) = 1 ⇔ θ < g(x)) | identical |

**Omitted consequences:** None.

**Closest literature and exact differences:** Minsky–Papert, *Perceptrons* (1969), Ch. 3: parity has order |R|. The manuscript (§2) shows that Minsky–Papert order, real multilinear degree and `OrderLE` define the same class, so the strict threshold statement is equivalent to the Minsky–Papert parity theorem. Difference: the Lean `not_weak_sign_rep` is stated for weak sign representations, which is formally stronger than the strict threshold form.

## Lemma (Chain semantics) — manuscript number 6 (label `lem:chain`)

**Repository classification preserved:** exact (`sat_chain_iff_sgn`)

**Lean declaration** `PVNP.InterferenceOrder.eval_link` — `lean/PVNP/InterferenceOrder.lean`, line 394 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem eval_link (a : ℕ → Bool) (i : ℕ) (b : Bool) :
    (evalClause a (eqA i b) = true ∧ evalClause a (eqB i b) = true) ↔
      a (i + 1) = xor (a i) b
```

**Lean declaration** `PVNP.InterferenceOrder.evalFormula_chain` — `lean/PVNP/InterferenceOrder.lean`, line 401 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem evalFormula_chain (m : ℕ) (x : Fin m → Bool) (a : ℕ → Bool) :
    evalFormula a (chain m x) = true ↔
      a 0 = false ∧ a m = false ∧ ∀ i < m, a (i + 1) = xor (a i) (xN x i)
```

**Lean declaration** `PVNP.InterferenceOrder.chain_length` — `lean/PVNP/InterferenceOrder.lean`, line 355 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem chain_length (m : ℕ) (x : Fin m → Bool) : (chain m x).length = 2 * m + 2
```

**Lean declaration** `PVNP.InterferenceOrder.chain_vars_lt` — `lean/PVNP/InterferenceOrder.lean`, line 495 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem chain_vars_lt (m : ℕ) (x : Fin m → Bool) : ∀ c ∈ chain m x, ∀ l ∈ c, l.1 < m + 1
```

**Lean declaration** `PVNP.InterferenceOrder.chainDep_card` — `lean/PVNP/InterferenceOrder.lean`, line 477 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem chainDep_card (m p : ℕ) : (chainDep m p).card ≤ 1
```

**Lean declaration** `PVNP.InterferenceOrder.chain_getD_congr` — `lean/PVNP/InterferenceOrder.lean`, line 490 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem chain_getD_congr (m p : ℕ) (x y : Fin m → Bool) (hxy : ∀ i ∈ chainDep m p, x i = y i) :
    (chain m x).getD p [] = (chain m y).getD p []
```

**Lean declaration** `PVNP.InterferenceOrder.sat_chain_iff_sgn` — `lean/PVNP/InterferenceOrder.lean`, line 468 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem sat_chain_iff_sgn (m : ℕ) (x : Fin m → Bool) :
    satisfiable (chain m x) ↔ sgn x = 1
```

| Lean hypothesis | Manuscript hypothesis | Comparison |
|---|---|---|
| `m : ℕ`, `x : Fin m → Bool`, `a : ℕ → Bool` | m, x ∈ {0,1}^m, assignment a | identical |
| `chain_getD_congr`: `∀ i ∈ chainDep m p, x i = y i` | clause at position p depends on at most one coordinate | identical (with `chainDep_card : (chainDep m p).card ≤ 1`) |

| Lean conclusion | Manuscript conclusion | Comparison |
|---|---|---|
| `eval_link`: both clauses true ↔ `a (i+1) = xor (a i) b` | part (1) | identical |
| `chain_length = 2*m+2`; `chain_vars_lt`: every literal variable `< m+1` | part (2) | identical |
| `satisfiable (chain m x) ↔ sgn x = 1` | part (3) | identical |

**Omitted consequences:** None (`evalFormula_chain` is the intermediate characterization stated inside the proof of (3)).

**Closest literature and exact differences:** Tseitin (1968) parity constraints; the chain is the path instance. Only the satisfiability criterion is used; no proof-complexity claim.

## Theorem (Chain formulas defeat low-order thresholds) — manuscript number 7 (label `thm:chain`)

**Repository classification preserved:** **unconditional**

**Lean declaration** `PVNP.InterferenceOrder.chain_no_threshold` — `lean/PVNP/InterferenceOrder.lean`, line 511 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem chain_no_threshold {m k : ℕ} (hk : k < m) {R : Formula → ℝ}
    (hR : OrderLE k (fun x : Fin m → Bool => R (chain m x))) (θ : ℝ) :
    ∃ x : Fin m → Bool, ¬ (satisfiable (chain m x) ↔ θ < R (chain m x))
```

| Lean hypothesis | Manuscript hypothesis | Comparison |
|---|---|---|
| `hk : k < m` | k < m | identical |
| `R : Formula → ℝ` arbitrary | R maps formulas to ℝ | identical |
| `hR : OrderLE k (fun x => R (chain m x))` | x ↦ R(chain(m,x)) has order ≤ k | identical |
| `θ : ℝ` | every θ | identical |

| Lean conclusion | Manuscript conclusion | Comparison |
|---|---|---|
| `∃ x, ¬ (satisfiable (chain m x) ↔ θ < R (chain m x))` | same | identical |

**Omitted consequences:** None.

**Closest literature and exact differences:** Minsky–Papert, *Perceptrons* (1969), Ch. 3: parity has order |R|. The manuscript (§2) shows that Minsky–Papert order, real multilinear degree and `OrderLE` define the same class, so the strict threshold statement is equivalent to the Minsky–Papert parity theorem. The chain reduction converting the parity bound into a satisfiability bound is specific to this development.

## Lemma (Clausewise functionals have order one) — manuscript number 8 (label `lem:clausewise`)

**Repository classification preserved:** auxiliary (no kind label)

**Lean declaration** `PVNP.InterferenceOrder.order_one_of_clausewise` — `lean/PVNP/InterferenceOrder.lean`, line 522 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem order_one_of_clausewise {m : ℕ} (h : ℕ → Clause → ℝ) :
    OrderLE 1 (fun x : Fin m → Bool => ∑ p ∈ range (2 * m + 2), h p ((chain m x).getD p []))
```

| Lean hypothesis | Manuscript hypothesis | Comparison |
|---|---|---|
| `h : ℕ → Clause → ℝ` arbitrary | h arbitrary | identical |

| Lean conclusion | Manuscript conclusion | Comparison |
|---|---|---|
| `OrderLE 1 (fun x => ∑ p ∈ range (2*m+2), h p ((chain m x).getD p []))` | order ≤ 1 | identical |

**Omitted consequences:** None.

**Closest literature and exact differences:** None specific.

## Lemma (Quadrature and readout order) and Definition (Wave device) — manuscript number 10 (label `lem:quad`)

**Repository classification preserved:** auxiliary (used by the unconditional device theorems)

**Lean declaration** `PVNP.InterferenceOrder.WaveDevice` — `lean/PVNP/InterferenceOrder.lean`, line 541 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
structure WaveDevice where
  /-- Number of complex field modes. -/
  M : ℕ
  /-- Field contributed by the clause `C` at position `p`. -/
  prep : ℕ → Clause → Fin M → ℂ
  /-- Linear evolution. -/
  U : Matrix (Fin M) (Fin M) ℂ
  /-- Readout polynomial in the quadratures of the evolved field. -/
  P : MvPolynomial (Fin M ⊕ Fin M) ℝ
  /-- Acceptance threshold. -/
  θ : ℝ
```

**Lean declaration** `PVNP.InterferenceOrder.WaveDevice.field` — `lean/PVNP/InterferenceOrder.lean`, line 558 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
noncomputable def field (F : Formula) : Fin D.M → ℂ :=
  fun j => ∑ p ∈ range F.length, D.prep p (F.getD p []) j
```

**Lean declaration** `PVNP.InterferenceOrder.WaveDevice.evolved` — `lean/PVNP/InterferenceOrder.lean`, line 562 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
noncomputable def evolved (F : Formula) : Fin D.M → ℂ := D.U.mulVec (D.field F)
```

**Lean declaration** `PVNP.InterferenceOrder.WaveDevice.quad` — `lean/PVNP/InterferenceOrder.lean`, line 565 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
noncomputable def quad (F : Formula) : Fin D.M ⊕ Fin D.M → ℝ :=
  Sum.elim (fun j => (D.evolved F j).re) (fun j => (D.evolved F j).im)
```

**Lean declaration** `PVNP.InterferenceOrder.WaveDevice.readout` — `lean/PVNP/InterferenceOrder.lean`, line 569 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
noncomputable def readout (F : Formula) : ℝ := MvPolynomial.eval (D.quad F) D.P
```

**Lean declaration** `PVNP.InterferenceOrder.WaveDevice.Decides` — `lean/PVNP/InterferenceOrder.lean`, line 572 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
def Decides : Prop := ∀ F : Formula, satisfiable F ↔ D.θ < D.readout F
```

**Lean declaration** `PVNP.InterferenceOrder.WaveDevice.quad_order` — `lean/PVNP/InterferenceOrder.lean`, line 580 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem quad_order (m : ℕ) (s : Fin D.M ⊕ Fin D.M) :
    OrderLE 1 (fun x : Fin m → Bool => D.quad (chain m x) s)
```

**Lean declaration** `PVNP.InterferenceOrder.WaveDevice.readout_order` — `lean/PVNP/InterferenceOrder.lean`, line 595 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem readout_order (m : ℕ) :
    OrderLE D.P.totalDegree (fun x : Fin m → Bool => D.readout (chain m x))
```

| Lean hypothesis | Manuscript hypothesis | Comparison |
|---|---|---|
| structure fields `M`, `prep : ℕ → Clause → Fin M → ℂ`, `U : Matrix (Fin M) (Fin M) ℂ`, `P : MvPolynomial (Fin M ⊕ Fin M) ℝ`, `θ : ℝ` | Definition 8: M, prep, U, P (variables indexed by {re,im} × {1..M}), θ | identical; `Sum.inl j`/`Sum.inr j` are written re/im |
| `field F j = ∑ p ∈ range F.length, prep p (F.getD p []) j` | field(F) = Σ_{p<|F|} prep(p, F_p) | identical |

| Lean conclusion | Manuscript conclusion | Comparison |
|---|---|---|
| `OrderLE 1 (fun x => D.quad (chain m x) s)` | each quadrature has order ≤ 1 | identical |
| `OrderLE D.P.totalDegree (fun x => D.readout (chain m x))` | readout has order ≤ deg P | identical |

**Omitted consequences:** `WaveDevice.evolved_eq` (coordinate formula for the evolved field) is used inside the proof.

**Closest literature and exact differences:** Structurally analogous to the one-query case of the polynomial method (Beals et al. 2001): amplitudes linear in input-dependent terms, measurement quadratic.

## Theorem (Bounded readout degree fails) — manuscript number 11 (label `thm:wave`)

**Repository classification preserved:** **unconditional**

**Lean declaration** `PVNP.InterferenceOrder.WaveDevice.fails` — `lean/PVNP/InterferenceOrder.lean`, line 602 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem fails {m : ℕ} (hm : D.P.totalDegree < m) :
    ∃ x : Fin m → Bool, ¬ (satisfiable (chain m x) ↔ D.θ < D.readout (chain m x))
```

**Lean declaration** `PVNP.InterferenceOrder.WaveDevice.not_decides` — `lean/PVNP/InterferenceOrder.lean`, line 607 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem not_decides : ¬ D.Decides
```

**Lean declaration** `PVNP.InterferenceOrder.WaveDevice.quadratic_fails` — `lean/PVNP/InterferenceOrder.lean`, line 614 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem quadratic_fails (h2 : D.P.totalDegree ≤ 2) :
    ∃ x : Fin 3 → Bool, ¬ (satisfiable (chain 3 x) ↔ D.θ < D.readout (chain 3 x))
```

| Lean hypothesis | Manuscript hypothesis | Comparison |
|---|---|---|
| `D : WaveDevice` arbitrary | arbitrary wave device | identical |
| `hm : D.P.totalDegree < m` | deg P < m | identical |
| `h2 : D.P.totalDegree ≤ 2` | deg P ≤ 2 | identical |

| Lean conclusion | Manuscript conclusion | Comparison |
|---|---|---|
| `∃ x : Fin m → Bool, ¬ (satisfiable (chain m x) ↔ D.θ < D.readout (chain m x))` | part (1) | identical |
| `¬ D.Decides` | part (2): D does not decide satisfiability of all finite formulas | identical |
| `∃ x : Fin 3 → Bool, ¬ (...)` | part (3): misclassification at m = 3 (four variables) | identical |

**Omitted consequences:** None.

**Closest literature and exact differences:** Minsky–Papert, *Perceptrons* (1969), Ch. 3: parity has order |R|. The manuscript (§2) shows that Minsky–Papert order, real multilinear degree and `OrderLE` define the same class, so the strict threshold statement is equivalent to the Minsky–Papert parity theorem. No prior statement for this device class is known to the author; the content beyond Minsky–Papert is the order-1 structure of the clause superposition (Lemma lem:quad) and the chain reduction.

## Theorem (Exactness) — manuscript number 12 (label `thm:tight`)

**Repository classification preserved:** tightness

**Lean declaration** `PVNP.InterferenceOrder.chainDevice` — `lean/PVNP/InterferenceOrder.lean`, line 626 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
noncomputable def chainDevice (m : ℕ) : WaveDevice where
  M := m
  prep p C j := if p = 2 + 2 * j.val then (if C = eqA j.val true then -1 else 1) else 0
  U := 1
  P := ∏ j : Fin m, MvPolynomial.X (Sum.inl j)
  θ := 0
```

**Lean declaration** `PVNP.InterferenceOrder.chainDevice_readout` — `lean/PVNP/InterferenceOrder.lean`, line 655 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem chainDevice_readout (m : ℕ) (x : Fin m → Bool) :
    (chainDevice m).readout (chain m x) = sgn x
```

**Lean declaration** `PVNP.InterferenceOrder.chainDevice_degree` — `lean/PVNP/InterferenceOrder.lean`, line 664 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem chainDevice_degree (m : ℕ) : (chainDevice m).P.totalDegree ≤ m
```

**Lean declaration** `PVNP.InterferenceOrder.chainDevice_decides` — `lean/PVNP/InterferenceOrder.lean`, line 672 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem chainDevice_decides (m : ℕ) :
    (chainDevice m).P.totalDegree ≤ m ∧ ∀ x : Fin m → Bool,
      (satisfiable (chain m x) ↔ (chainDevice m).θ < (chainDevice m).readout (chain m x))
```

| Lean hypothesis | Manuscript hypothesis | Comparison |
|---|---|---|
| `m : ℕ` arbitrary | every m | identical |
| device fields as in `chainDevice` | M = m, prep as stated, U = I, P = ∏ X_{re,j}, θ = 0 | identical (the prose writes `eqA j true` as A_j(1), `1` as I, `Sum.inl j` as re,j) |

| Lean conclusion | Manuscript conclusion | Comparison |
|---|---|---|
| `(chainDevice m).P.totalDegree ≤ m ∧ ∀ x, (satisfiable (chain m x) ↔ (chainDevice m).θ < (chainDevice m).readout (chain m x))` | deg P ≤ m and decides all chains | identical |
| `chainDevice_readout`: readout = `sgn x` | readout = sgn(x) (inside proof) | identical |

**Omitted consequences:** None. The manuscript adds the sentence "degree m is necessary and sufficient on chains", which is the conjunction of Theorems thm:wave(1) and thm:tight and introduces no new claim.

**Closest literature and exact differences:** Exactness of the parity threshold degree (the product of ±1 variables computes parity) — Minsky–Papert Ch. 3; here realized inside the wave-device class.

## Theorem (Nonlinear rounds) and Definition (Nonlinear device) — manuscript number 14 (label `thm:nonlinear`)

**Repository classification preserved:** **unconditional**

**Lean declaration** `PVNP.InterferenceOrder.NonlinearDevice` — `lean/PVNP/InterferenceOrder.lean`, line 685 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
structure NonlinearDevice where
  /-- Number of complex field modes. -/
  M : ℕ
  /-- Field contributed by the clause `C` at position `p`. -/
  prep : ℕ → Clause → Fin M → ℂ
  /-- Number of rounds. -/
  r : ℕ
  /-- Degree bound of each update. -/
  q : ℕ
  /-- The update of round `t`. -/
  step : ℕ → Fin M ⊕ Fin M → MvPolynomial (Fin M ⊕ Fin M) ℝ
  step_deg : ∀ t s, (step t s).totalDegree ≤ q
  /-- Readout polynomial. -/
  P : MvPolynomial (Fin M ⊕ Fin M) ℝ
  /-- Acceptance threshold. -/
  θ : ℝ
```

**Lean declaration** `PVNP.InterferenceOrder.NonlinearDevice.state` — `lean/PVNP/InterferenceOrder.lean`, line 710 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
noncomputable def state (F : Formula) : ℕ → Fin D.M ⊕ Fin D.M → ℝ
  | 0 => D.lin.quad F
  | t + 1 => fun s => MvPolynomial.eval (state F t) (D.step t s)
```

**Lean declaration** `PVNP.InterferenceOrder.NonlinearDevice.readout` — `lean/PVNP/InterferenceOrder.lean`, line 715 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
noncomputable def readout (F : Formula) : ℝ := MvPolynomial.eval (D.state F D.r) D.P
```

**Lean declaration** `PVNP.InterferenceOrder.NonlinearDevice.state_order` — `lean/PVNP/InterferenceOrder.lean`, line 717 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem state_order (m : ℕ) :
    ∀ t s, OrderLE (D.q ^ t) (fun x : Fin m → Bool => D.state (chain m x) t s)
```

**Lean declaration** `PVNP.InterferenceOrder.NonlinearDevice.readout_order` — `lean/PVNP/InterferenceOrder.lean`, line 728 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem readout_order (m : ℕ) :
    OrderLE (D.q ^ D.r * D.P.totalDegree) (fun x : Fin m → Bool => D.readout (chain m x))
```

**Lean declaration** `PVNP.InterferenceOrder.NonlinearDevice.fails` — `lean/PVNP/InterferenceOrder.lean`, line 736 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem fails {m : ℕ} (hm : D.q ^ D.r * D.P.totalDegree < m) :
    ∃ x : Fin m → Bool, ¬ (satisfiable (chain m x) ↔ D.θ < D.readout (chain m x))
```

| Lean hypothesis | Manuscript hypothesis | Comparison |
|---|---|---|
| structure with `step_deg : ∀ t s, (step t s).totalDegree ≤ q` | deg step(t,s) ≤ q for all t, s | identical |
| `hm : D.q ^ D.r * D.P.totalDegree < m` | q^r deg P < m | identical |

| Lean conclusion | Manuscript conclusion | Comparison |
|---|---|---|
| `OrderLE (D.q ^ t) (fun x => D.state (chain m x) t s)` | state order ≤ q^t | identical |
| `OrderLE (D.q ^ D.r * D.P.totalDegree) (...)` | readout order ≤ q^r deg P | identical |
| `∃ x, ¬ (satisfiable (chain m x) ↔ D.θ < D.readout (chain m x))` | misclassification | identical |

**Omitted consequences:** The Euler-step remark (q = 5) is module documentation, not a Lean theorem; the manuscript labels it so (the Remark after Theorem thm:nonlinear).

**Closest literature and exact differences:** Degree composition for iterated polynomial maps; no prior statement for this device class known.

## Theorem (Threshold degree of SAT_dense) — manuscript number 16 (label `thm:dense`)

**Repository classification preserved:** **unconditional**

**Lean declaration** `PVNP.InterferenceOrder.denseLen` — `lean/PVNP/InterferenceOrder.lean`, line 777 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
def denseLen (m : ℕ) : ℕ := 6 * (m + 1) ^ 2
```

**Lean declaration** `PVNP.InterferenceOrder.encDense_chain_length` — `lean/PVNP/InterferenceOrder.lean`, line 779 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem encDense_chain_length (m : ℕ) (x : Fin m → Bool) :
    (encDense (m + 1) (chain m x)).length = denseLen m
```

**Lean declaration** `PVNP.InterferenceOrder.denseBits_congr` — `lean/PVNP/InterferenceOrder.lean`, line 806 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem denseBits_congr (m : ℕ) (t : Fin (denseLen m)) (x y : Fin m → Bool)
    (hxy : ∀ i ∈ chainDep m (t / (3 * (m + 1))), x i = y i) :
    denseBits m x t = denseBits m y t
```

**Lean declaration** `PVNP.InterferenceOrder.SAT_dense_no_threshold` — `lean/PVNP/InterferenceOrder.lean`, line 824 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem SAT_dense_no_threshold (m : ℕ) {k : ℕ} (hk : k < m)
    {g : (Fin (denseLen m) → Bool) → ℝ} (hg : OrderLE k g) (θ : ℝ) :
    ¬ ∀ z : Fin (denseLen m) → Bool, (List.ofFn z ∈ SAT_dense ↔ θ < g z)
```

**Lean declaration** `PVNP.Discrete.SATV.encDense_mem_SAT_iff` — `lean/PVNP/SATVerifier.lean`, line 1062 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem encDense_mem_SAT_iff (n : ℕ) (hn : 1 ≤ n) (F : Formula)
    (hF : ∀ c ∈ F, ∀ l ∈ c, l.1 < n) : encDense n F ∈ SAT_dense ↔ satisfiable F
```

| Lean hypothesis | Manuscript hypothesis | Comparison |
|---|---|---|
| `hk : k < m` | k < m | identical |
| `g : (Fin (denseLen m) → Bool) → ℝ`, `hg : OrderLE k g` | g on {0,1}^N, N = 6(m+1)^2, order ≤ k | identical |
| `θ : ℝ` | every θ | identical |

| Lean conclusion | Manuscript conclusion | Comparison |
|---|---|---|
| `¬ ∀ z, (List.ofFn z ∈ SAT_dense ↔ θ < g z)` | no threshold | identical |
| (documentation) threshold degree ≥ √(N/6) − 1 | Consequently ... ≥ m = √(N/6) − 1 | exact restatement: m = √(N/6) − 1 since N = 6(m+1)^2 |

**Omitted consequences:** None.

**Closest literature and exact differences:** Order-preserving projection reductions preserve threshold degree (the composition rule, Lemma lem:closure(4)); no prior threshold-degree bound for this specific encoding is known to the author.

## Theorem (PARITY ∈ P_TM with maximal threshold degree) — manuscript number 17 (label `thm:parityP`)

**Repository classification preserved:** **unconditional** (Phase XXXIV §3.2)

**Lean declaration** `PVNP.CubeInterface.PARITY_mem_P_TM` — `lean/PVNP/CubeInterface.lean`, line 110 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem PARITY_mem_P_TM : PARITY ∈ P_TM
```

**Lean declaration** `PVNP.CubeInterface.PARITY_no_threshold` — `lean/PVNP/CubeInterface.lean`, line 200 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem PARITY_no_threshold (n : ℕ) {k : ℕ} (hk : k < n) {g : (Fin n → Bool) → ℝ}
    (hg : OrderLE k g) (θ : ℝ) : ¬ ∀ z : Fin n → Bool, (List.ofFn z ∈ PARITY ↔ θ < g z)
```

**Lean declaration** `PVNP.CubeInterface.order_lower_bound_in_P` — `lean/PVNP/CubeInterface.lean`, line 253 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad`, 10 December 2026, Phase XXXIV (repository PR 147)):

```lean
theorem order_lower_bound_in_P : ∃ L ∈ P_TM, ∀ n k, k < n → ∀ g : (Fin n → Bool) → ℝ,
    OrderLE k g → ∀ θ : ℝ, ¬ ∀ z : Fin n → Bool, (List.ofFn z ∈ L ↔ θ < g z)
```

| Lean hypothesis | Manuscript hypothesis | Comparison |
|---|---|---|
| `hk : k < n`, `hg : OrderLE k g`, `θ` | k < n, Ord(g) ≤ k, θ | identical |

| Lean conclusion | Manuscript conclusion | Comparison |
|---|---|---|
| `PARITY ∈ P_TM` | PARITY ∈ P_TM | identical |
| `¬ ∀ z, (List.ofFn z ∈ PARITY ↔ θ < g z)` | no threshold | identical |
| `∃ L ∈ P_TM, ∀ n k, k < n → ∀ g, OrderLE k g → ∀ θ, ¬ ∀ z, (...)` | some language of P_TM has maximal threshold degree at every length | identical |

**Omitted consequences:** The compilation of the register program to a Turing machine (proof of `PARITY_mem_P_TM`, cost `8n² + 12n + 6` per Phase XXXIV §3.2) is cited, not reproduced. The usefulness consequences (`orderAtLeast_not_useful`) are presented in the companion manuscript on representation-invariant obstructions.

**Closest literature and exact differences:** PARITY has linear-size circuits and is in P (textbook); maximal threshold degree is Minsky–Papert.

## Declarations of the cited modules not stated as manuscript results

Every theorem/lemma of the cited modules that is not listed above as a manuscript result is recorded
here with its justification. "Auxiliary" means the declaration is used inside a proof of a listed
result and states no mathematical consequence beyond it. Results of `CubeInterface.lean` not in this
manuscript are presented in the companion manuscript on representation-invariant obstructions
(`pvnp/papers/representation-invariant-obstructions/`).

### `lean/PVNP/InterferenceOrder.lean`

| Declaration | Justification |
|---|---|
| `sum_flatMap_mul` | auxiliary identity for `OrderLE.mul` (sum of a product list) |
| `OrderLE.of_dependsOn` | a function of at most k coordinates has order ≤ k; definition-level, used in closure proofs |
| `flip_ne` | auxiliary lemma used inside the proofs of the stated results |
| `flip_self` | auxiliary lemma used inside the proofs of the stated results |
| `flip_flip` | auxiliary lemma used inside the proofs of the stated results |
| `sgn_flip` | phase symmetry sgn(flip_i x) = −sgn(x); stated in the proof of Lemma 3 |
| `sgn_eq_one_or` | sgn x ∈ {1, −1}; used in Theorem 4 |
| `sgn_false` | sgn(0) = 1; used in Theorem 4 |
| `chain_getD` | auxiliary lemma used inside the proofs of the stated results |
| `chainClause_zero` | auxiliary lemma used inside the proofs of the stated results |
| `chainClause_one` | auxiliary lemma used inside the proofs of the stated results |
| `chainClause_A` | auxiliary lemma used inside the proofs of the stated results |
| `chainClause_B` | auxiliary lemma used inside the proofs of the stated results |
| `evalFormula_eq_true_iff` | auxiliary lemma used inside the proofs of the stated results |
| `sat_chain_iff_pre` | chain satisfiable iff prefix parity pre x m = false; intermediate step of Lemma 5(3) |
| `sgn_eq_pre` | sgn x in terms of prefix parity; intermediate step of Lemma 5(3) |
| `chainClause_congr` | auxiliary lemma used inside the proofs of the stated results |
| `WaveDevice.evolved_eq` | coordinate formula for U·field; used in Lemma 9 |
| `eqA_eq_true_iff` | auxiliary lemma used inside the proofs of the stated results |
| `chainDevice_field` | field of the exact device is (−1)^{x_j}; stated in proof of Theorem 11 |
| `chainDevice_quad` | quadrature of the exact device; stated in proof of Theorem 11 |
| `getD_flatMap_of_length` | auxiliary lemma used inside the proofs of the stated results |
| `ofFn_denseBits` | the bit vector reassembles to the dense encoding; used in Theorem 14 |

### `lean/PVNP/CubeInterface.lean`

| Declaration | Justification |
|---|---|
| `par_of_val_eq_zero` | presented in the companion manuscript on representation-invariant obstructions (CubeInterface results); not needed here |
| `bitv_xor_spr` | presented in the companion manuscript on representation-invariant obstructions (CubeInterface results); not needed here |
| `run_parBody` | presented in the companion manuscript on representation-invariant obstructions (CubeInterface results); not needed here |
| `PARITY_mem_Ppoly` | presented in the companion manuscript on representation-invariant obstructions (CubeInterface results); not needed here |
| `sgn_eq_par` | presented in the companion manuscript on representation-invariant obstructions (CubeInterface results); not needed here |
| `par_flip` | presented in the companion manuscript on representation-invariant obstructions (CubeInterface results); not needed here |
| `slice_PARITY` | presented in the companion manuscript on representation-invariant obstructions (CubeInterface results); not needed here |
| `slice_PARITY_mem_orderAtLeast` | presented in the companion manuscript on representation-invariant obstructions (CubeInterface results); not needed here |
| `orderAtLeast_not_useful` | presented in the companion manuscript on representation-invariant obstructions (CubeInterface results); not needed here |
| `flip_eq` | presented in the companion manuscript on representation-invariant obstructions (CubeInterface results); not needed here |
| `PARITY_interface` | presented in the companion manuscript on representation-invariant obstructions (CubeInterface results); not needed here |
| `twist_twist` | presented in the companion manuscript on representation-invariant obstructions (CubeInterface results); not needed here |
| `directional_add_twist` | presented in the companion manuscript on representation-invariant obstructions (CubeInterface results); not needed here |
| `directed_add_twist` | presented in the companion manuscript on representation-invariant obstructions (CubeInterface results); not needed here |
| `bigInterface_large` | presented in the companion manuscript on representation-invariant obstructions (CubeInterface results); not needed here |
| `slice_PARITY_mem_bigInterface` | presented in the companion manuscript on representation-invariant obstructions (CubeInterface results); not needed here |
| `bigInterface_not_useful` | presented in the companion manuscript on representation-invariant obstructions (CubeInterface results); not needed here |
| `cubeGrowth_PARITY` | presented in the companion manuscript on representation-invariant obstructions (CubeInterface results); not needed here |
| `wordOf_cons` | presented in the companion manuscript on representation-invariant obstructions (CubeInterface results); not needed here |
| `wordOf_length` | presented in the companion manuscript on representation-invariant obstructions (CubeInterface results); not needed here |
| `wordOf_injective` | presented in the companion manuscript on representation-invariant obstructions (CubeInterface results); not needed here |
| `chk_wordOf` | presented in the companion manuscript on representation-invariant obstructions (CubeInterface results); not needed here |
| `wordOf_mem` | presented in the companion manuscript on representation-invariant obstructions (CubeInterface results); not needed here |
| `not_mem_empty_clause` | presented in the companion manuscript on representation-invariant obstructions (CubeInterface results); not needed here |
| `ofFn_cubePt` | presented in the companion manuscript on representation-invariant obstructions (CubeInterface results); not needed here |
| `ofFn_flip_cubePt` | presented in the companion manuscript on representation-invariant obstructions (CubeInterface results); not needed here |
| `SAT_dense_directional` | presented in the companion manuscript on representation-invariant obstructions (CubeInterface results); not needed here |
| `cubeGrowth_SAT_dense` | presented in the companion manuscript on representation-invariant obstructions (CubeInterface results); not needed here |
| `cubeGrowth_not_separating` | presented in the companion manuscript on representation-invariant obstructions (CubeInterface results); not needed here |

## Summary

All manuscript theorems are verbatim translations of the Lean statements: no hypothesis was added,
removed or strengthened, no constant was changed, and every conclusion of each cited declaration
appears in the manuscript. The repository kind labels (unconditional / exact / tightness /
orthogonality) are preserved. Obligation I-2 keeps its register status **Open**; the manuscript
presents the refutation of the clause-superposition mechanism at bounded degree exactly as proved.
