# Theorem-fidelity audit: A Quadratic First-Answer Time Lower Bound for Dense CNF Satisfiability on Single-Tape Turing Machines

Source of truth: the Lean declarations below at commit `962fadebfe5a969f2a6344e4f820da20fa9a63f3`
(private repository `rickyjreyes/PVNP`), copied verbatim by script. No Lean file was changed.

Verification receipt reused: workflow "PVNP Lean supporting theorems", run 48685048068, success, head
`6e90865be7aaa4ef1665a713dfbb4fbb40a2f3b5`; `git diff 6e90865 962fade -- lean/` is empty.

Strength note (protocol item 2). The strongest verified single-tape statement is
`CrossingSATMatrix.quadratic_arbitrarily_large` (`|x|^2 ≤ 384 * symbolBits M * ftime M x` on rejected inputs of
unbounded length) together with `quadratic_every_budget`. The repository README and `lean/README.md` still summarize the
set-family bound `Ω(N²/(log N · log|Λ|))`; the manuscript presents the stronger Lean statement as its main theorem and
also presents the set-family and split-family bounds exactly. Repository status labels: the crossing bounds are
fixed-polynomial unconditional lower bounds; `SATLowerBound` (`SAT_dense ∉ P_TM`) is Open; `P_ne_NP_of_satLowerBound`
is a conditional implication. These labels are preserved.

Notation: `symbolBits M = Nat.log 2 (Fintype.card (M.Λ × Dir) + 1) + 1` is written L_M; `Fintype.card (M.Λ × Dir) = 3|Λ|`.

## Definitions (machine, decision, first-answer time, trace, encoding, correctness) — manuscript number A (label `app:lean`)

**Repository classification preserved:** definitions

**Lean declaration** `PVNP.Discrete.TM` — `lean/PVNP/DiscreteMachines.lean`, line 67 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
structure TM where
  Λ : Type
  Γ : Type
  [finΛ : Fintype Λ]
  [finΓ : Fintype Γ]
  [decΛ : DecidableEq Λ]
  [decΓ : DecidableEq Γ]
  blank : Γ
  inp : Bool → Γ
  start : Λ
  δ : Λ → Γ → Option (Λ × Γ × Dir)
  acc : Λ → Bool
  rej : Λ → Bool
```

**Lean declaration** `PVNP.Discrete.TM.step` — `lean/PVNP/DiscreteMachines.lean`, line 94 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
def step (c : M.Cfg) : Option M.Cfg :=
  (M.δ c.q (c.tape c.head)).map fun t =>
    ⟨t.1, Function.update c.tape c.head t.2.1, c.head + t.2.2.shift⟩
```

**Lean declaration** `PVNP.Discrete.TM.next` — `lean/PVNP/DiscreteMachines.lean`, line 99 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
def next (c : M.Cfg) : M.Cfg := (M.step c).getD c
```

**Lean declaration** `PVNP.Discrete.TM.init` — `lean/PVNP/DiscreteMachines.lean`, line 109 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
def init (x : List Bool) : M.Cfg := ⟨M.start, M.inputTape x, 0⟩
```

**Lean declaration** `PVNP.Discrete.TM.ans` — `lean/PVNP/DiscreteMachines.lean`, line 112 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
def ans (c : M.Cfg) : Option Bool := answerOf (M.acc c.q) (M.rej c.q)
```

**Lean declaration** `PVNP.Discrete.TM.out` — `lean/PVNP/DiscreteMachines.lean`, line 115 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
def out (x : List Bool) (s : ℕ) : Option Bool := M.ans (M.run (M.init x) s)
```

**Lean declaration** `PVNP.Discrete.TM.Decides` — `lean/PVNP/DiscreteMachines.lean`, line 118 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
def Decides (L : Set (List Bool)) (T : ℕ → ℕ) : Prop :=
  ∀ x : List Bool, DecidesAt (M.out x) (T x.length) x L
```

**Lean declaration** `PVNP.Discrete.FirstAnswer` — `lean/PVNP/DiscreteMachines.lean`, line 38 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
def FirstAnswer (out : ℕ → Option Bool) (T : ℕ) (b : Bool) : Prop :=
  ∃ s ≤ T, out s = some b ∧ ∀ s' < s, out s' = none
```

**Lean declaration** `PVNP.Discrete.DecidesAt` — `lean/PVNP/DiscreteMachines.lean`, line 42 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
def DecidesAt (out : ℕ → Option Bool) (T : ℕ) (x : List Bool)
    (L : Set (List Bool)) : Prop :=
  ∃ b : Bool, FirstAnswer out T b ∧ (b = true ↔ x ∈ L)
```

**Lean declaration** `PVNP.CrossingTrace.CrossRight` — `lean/PVNP/CrossingTrace.lean`, line 13 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
def CrossRight (M : TM) (cut : ℤ) (c : M.Cfg) : Prop :=
  c.head < cut ∧ cut ≤ (M.next c).head
```

**Lean declaration** `PVNP.CrossingTrace.CrossLeft` — `lean/PVNP/CrossingTrace.lean`, line 16 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
def CrossLeft (M : TM) (cut : ℤ) (c : M.Cfg) : Prop :=
  cut ≤ c.head ∧ (M.next c).head < cut
```

**Lean declaration** `PVNP.CrossingTrace.event` — `lean/PVNP/CrossingTrace.lean`, line 26 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
def event (M : TM) (cut : ℤ) (c : M.Cfg) : Option (M.Λ × Dir) :=
  if CrossRight M cut c then some ((M.next c).q, .R)
  else if CrossLeft M cut c then some ((M.next c).q, .L)
  else none
```

**Lean declaration** `PVNP.CrossingTrace.trace` — `lean/PVNP/CrossingTrace.lean`, line 57 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
def trace (M : TM) (cut : ℤ) : M.Cfg → Nat → List (M.Λ × Dir)
  | _, 0 => []
  | c, t + 1 =>
      match event M cut c with
      | none => trace M cut (M.next c) t
      | some v => v :: trace M cut (M.next c) t
```

**Lean declaration** `PVNP.CrossingSAT.ftime` — `lean/PVNP/CrossingSAT.lean`, line 211 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
noncomputable def ftime (M : TM) (x : List Bool) : ℕ :=
  if h : ∃ s, M.out x s ≠ none then Nat.find h else 0
```

**Lean declaration** `PVNP.CrossingSAT.dtrace` — `lean/PVNP/CrossingSAT.lean`, line 215 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
noncomputable def dtrace (M : TM) (κ : ℤ) (x : List Bool) : List (M.Λ × Dir) :=
  trace M κ (M.init x) (ftime M x)
```

**Lean declaration** `PVNP.Discrete.SATV.SAT_dense` — `lean/PVNP/SATVerifier.lean`, line 168 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
def SAT_dense : Set (List Bool) :=
  {x | ∃ w : List Bool, w.length ≤ x.length ∧ chkFrom w x 0 false true = true}
```

**Lean declaration** `PVNP.Discrete.SATV.encDense_mem_SAT_iff` — `lean/PVNP/SATVerifier.lean`, line 1062 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
theorem encDense_mem_SAT_iff (n : ℕ) (hn : 1 ≤ n) (F : Formula)
    (hF : ∀ c ∈ F, ∀ l ∈ c, l.1 < n) : encDense n F ∈ SAT_dense ↔ satisfiable F
```

**Lean declaration** `PVNP.SATTarget.Correct` — `lean/PVNP/SATTarget.lean`, line 40 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
def Correct (M : TM) (L : Set (List Bool)) : Prop :=
  ∀ x : List Bool, ∃ T : ℕ, DecidesAt (M.out x) T x L
```

| Lean hypothesis | Manuscript hypothesis | Comparison |
|---|---|---|
| `δ : Λ → Γ → Option (Λ × Γ × Dir)`; halted configuration is a fixed point (`next`) | partial transition; fixed point where undefined | identical |
| `ans = answerOf (acc q) (rej q)` (accept has precedence) | out = true if acc, else false if rej, else none | identical |
| `Decides L T := ∀ x, DecidesAt (M.out x) (T x.length) x L` | decides L within T | identical |
| `Correct M L := ∀ x, ∃ T, DecidesAt (M.out x) T x L` | correct for L | identical |
| `encDense_mem_SAT_iff`: `1 ≤ n`, all variables `< n` | n ≥ 1, variables below n | identical |

| Lean conclusion | Manuscript conclusion | Comparison |
|---|---|---|
| `ftime`: `Nat.find` of first answer, else 0 | least s with an answer, 0 if none | identical |
| `encDense n F ∈ SAT_dense ↔ satisfiable F` | same | identical |

**Omitted consequences:** None.

**Closest literature and exact differences:** Standard single-tape TM (Hennie 1965) with a three-way move set {L, S, R}.

## Theorem (Splicing) and Corollary (Acceptance and rejection splicing) — manuscript number 4 (label `thm:hennie`)

**Repository classification preserved:** unconditional (Phase VIII)

**Lean declaration** `PVNP.CrossingHennie.hennie` — `lean/PVNP/CrossingHennie.lean`, line 353 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
theorem hennie (u v u' v' : List Bool) (hu0 : 0 < u.length) (hu : u'.length = u.length)
    {sx sy : ℕ} {bx by' : Bool}
    (hx : M.out (u ++ v) sx = some bx) (hx0 : ∀ r < sx, M.out (u ++ v) r = none)
    (hy : M.out (u' ++ v') sy = some by') (hy0 : ∀ r < sy, M.out (u' ++ v') r = none)
    (htr : trace M (u.length : ℤ) (M.init (u ++ v)) sx =
      trace M (u.length : ℤ) (M.init (u' ++ v')) sy) :
    ∃ sz ≤ sx + sy, (∀ r < sz, M.out (u ++ v') r = none) ∧
      M.out (u ++ v') sz =
        some (if Even (trace M (u.length : ℤ) (M.init (u ++ v)) sx).length then bx else by')
```

**Lean declaration** `PVNP.CrossingHennie.splice_mem` — `lean/PVNP/CrossingHennie.lean`, line 391 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
theorem splice_mem {L : Set (List Bool)} {T : ℕ → ℕ} (hM : M.Decides L T)
    (u v u' v' : List Bool) (hu0 : 0 < u.length) (hu : u'.length = u.length)
    {sx sy : ℕ}
    (hx : M.out (u ++ v) sx = some true) (hx0 : ∀ r < sx, M.out (u ++ v) r = none)
    (hy : M.out (u' ++ v') sy = some true) (hy0 : ∀ r < sy, M.out (u' ++ v') r = none)
    (htr : trace M (u.length : ℤ) (M.init (u ++ v)) sx =
      trace M (u.length : ℤ) (M.init (u' ++ v')) sy) :
    u ++ v' ∈ L
```

**Lean declaration** `PVNP.CrossingSATSets.splice_nmem` — `lean/PVNP/CrossingSATSets.lean`, line 107 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
theorem splice_nmem (M : TM) {L : Set (List Bool)} {T : ℕ → ℕ} (hM : M.Decides L T)
    (u v u' v' : List Bool) (hu0 : 0 < u.length) (hu : u'.length = u.length)
    {sx sy : ℕ}
    (hx : M.out (u ++ v) sx = some false) (hx0 : ∀ r < sx, M.out (u ++ v) r = none)
    (hy : M.out (u' ++ v') sy = some false) (hy0 : ∀ r < sy, M.out (u' ++ v') r = none)
    (htr : trace M (u.length : ℤ) (M.init (u ++ v)) sx =
      trace M (u.length : ℤ) (M.init (u' ++ v')) sy) :
    u ++ v' ∉ L
```

**Lean declaration** `PVNP.CrossingSATSets.decides_false` — `lean/PVNP/CrossingSATSets.lean`, line 123 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
theorem decides_false {M : TM} {L : Set (List Bool)} {T : ℕ → ℕ} (hM : M.Decides L T)
    {x : List Bool} (hx : x ∉ L) :
    ftime M x ≤ T x.length ∧ M.out x (ftime M x) = some false ∧
      ∀ r < ftime M x, M.out x r = none
```

| Lean hypothesis | Manuscript hypothesis | Comparison |
|---|---|---|
| `hu0 : 0 < u.length`, `hu : u'.length = u.length` | |u| = |u′| ≥ 1 | identical |
| `hx`, `hx0`, `hy`, `hy0` (first answers at s_x, s_y) | first answers b_x at s_x, b_y at s_y | identical |
| `htr` equal traces at cut `u.length` up to s_x, s_y | equal traces at cut |u| | identical |
| `splice_mem`/`splice_nmem`: `hM : M.Decides L T`, answers `some true` / `some false` | M decides L; both answers true / both false | identical |

| Lean conclusion | Manuscript conclusion | Comparison |
|---|---|---|
| `∃ sz ≤ sx + sy, (∀ r < sz, ... = none) ∧ M.out (u ++ v') sz = some (if Even (...).length then bx else by')` | same | identical |
| `u ++ v' ∈ L` / `u ++ v' ∉ L` | same | identical |

**Omitted consequences:** `splice_core` (the induction over crossings) is described in the proof sketch, not restated.

**Closest literature and exact differences:** Hennie (1965), Information and Control 8: splicing of inputs with equal crossing sequences. The Lean statement is the splicing lemma in first-answer form, with the explicit time bound s_z ≤ s_x + s_y, the answer fixed by the parity of the trace length, and no halting assumption.

## Lemma (Crossings per step) — manuscript number 6 (label `lem:count`)

**Repository classification preserved:** auxiliary

**Lean declaration** `PVNP.CrossingSAT.sum_trace_length_le` — `lean/PVNP/CrossingSAT.lean`, line 421 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
theorem sum_trace_length_le (M : TM) (S : Finset ℤ) :
    ∀ (t : ℕ) (c : M.Cfg), ∑ κ ∈ S, (trace M κ c t).length ≤ t
```

| Lean hypothesis | Manuscript hypothesis | Comparison |
|---|---|---|
| `S : Finset ℤ`, `t`, `c` | finite set of cuts, t, c | identical |

| Lean conclusion | Manuscript conclusion | Comparison |
|---|---|---|
| `∑ κ ∈ S, (trace M κ c t).length ≤ t` | same | identical |

**Omitted consequences:** None.

**Closest literature and exact differences:** Hennie (1965).

## Theorem (Fooling-family bound) — manuscript number 7 (label `thm:fooling`)

**Repository classification preserved:** unconditional

**Lean declaration** `PVNP.CrossingSATSets.fooling_time_bound` — `lean/PVNP/CrossingSATSets.lean`, line 45 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
theorem fooling_time_bound {M : TM} {ι : Type*} [Fintype ι] (x : ι → List Bool)
    (cut : ℕ → ℤ) (hcut : Function.Injective cut) {G Tb ℓ : ℕ}
    (htime : ∀ i, ftime M (x i) ≤ Tb)
    (hinj : ∀ j < G, Function.Injective fun i => dtrace M (cut j) (x i))
    (hℓ : 2 * (Fintype.card (M.Λ × Dir) + 1) ^ ℓ ≤ Fintype.card ι) :
    G * ℓ ≤ 2 * Tb
```

| Lean hypothesis | Manuscript hypothesis | Comparison |
|---|---|---|
| `x : ι → List Bool`, `[Fintype ι]` | finite family (x_i) | identical |
| `hcut : Function.Injective cut` | cut injective | identical |
| `htime : ∀ i, ftime M (x i) ≤ Tb` | ftime ≤ T_b | identical |
| `hinj : ∀ j < G, Function.Injective fun i => dtrace M (cut j) (x i)` | injective traces for j < G | identical |
| `hℓ : 2 * (Fintype.card (M.Λ × Dir) + 1) ^ ℓ ≤ Fintype.card ι` | 2(|Λ×Dir|+1)^ℓ ≤ |I| | identical |

| Lean conclusion | Manuscript conclusion | Comparison |
|---|---|---|
| `G * ℓ ≤ 2 * Tb` | Gℓ ≤ 2T_b | identical |

**Omitted consequences:** None. Note: no decision hypothesis is needed in this theorem.

**Closest literature and exact differences:** Kushilevitz–Nisan (1997), Communication Complexity, Ch. 12: one-tape time lower bounds from fooling sets laid out across a padding block. The family here follows that scheme; the manuscript records (i) linear padding and linear information in one SAT encoding, (ii) explicit constants, (iii) first-answer semantics, (iv) machine-checked proof. No published quadratic single-tape bound for a CNF-SAT encoding was located; no priority is claimed.

## Theorem (Split family) — manuscript number 8 (label `thm:split`)

**Repository classification preserved:** unconditional fixed-polynomial lower bound (Phase VIII)

**Lean declaration** `PVNP.CrossingSAT.encSplit_mem_iff` — `lean/PVNP/CrossingSAT.lean`, line 140 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
theorem encSplit_mem_iff (n g : ℕ) (hn : 1 ≤ n) (a b : Bits n) :
    encSplit n g a b ∈ SAT_dense ↔ ∃ z : Bits n, splitThreeSat a b z
```

**Lean declaration** `PVNP.CrossingSAT.dtrace_injective` — `lean/PVNP/CrossingSAT.lean`, line 277 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
theorem dtrace_injective {M : TM} {T : ℕ → ℕ} (hM : M.Decides SAT_dense T) {n g j : ℕ}
    (hn : 1 ≤ n) (hj : j ≤ 3 * n * g) :
    Function.Injective fun a : Bits n =>
      dtrace M (cutAt n j) (encSplit n g a (fun i => !a i))
```

**Lean declaration** `PVNP.CrossingSAT.sat_time_lower_bound` — `lean/PVNP/CrossingSAT.lean`, line 447 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
theorem sat_time_lower_bound {M : TM} {T : ℕ → ℕ} (hM : M.Decides SAT_dense T) {n g ℓ : ℕ}
    (hn : 1 ≤ n) (hℓ : 2 * (Fintype.card (M.Λ × Dir) + 1) ^ ℓ ≤ 2 ^ n) :
    (3 * n * g + 1) * ℓ ≤ 2 * T (3 * n * (2 * n + g))
```

**Lean declaration** `PVNP.CrossingSAT.sat_time_lower_bound_sq` — `lean/PVNP/CrossingSAT.lean`, line 517 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
theorem sat_time_lower_bound_sq {M : TM} {T : ℕ → ℕ} (hM : M.Decides SAT_dense T) {n : ℕ}
    (hn : 1 ≤ n) :
    (3 * n * n + 1) * ((n - 1) / (Nat.log 2 (Fintype.card (M.Λ × Dir) + 1) + 1)) ≤
      2 * T (9 * n * n)
```

**Lean declaration** `PVNP.CrossingSAT.sat_not_linear_time` — `lean/PVNP/CrossingSAT.lean`, line 540 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
theorem sat_not_linear_time {M : TM} {T : ℕ → ℕ} (hM : M.Decides SAT_dense T) (C : ℕ) :
    ∃ N, C * N < T N
```

| Lean hypothesis | Manuscript hypothesis | Comparison |
|---|---|---|
| `hM : M.Decides SAT_dense T` | M decides SAT_dense within T | identical |
| `hn : 1 ≤ n` | n ≥ 1 | identical |
| `hℓ : 2 * (Fintype.card (M.Λ × Dir) + 1) ^ ℓ ≤ 2 ^ n` | same | identical |
| `C : ℕ` (non-linear-time) | every C | identical |

| Lean conclusion | Manuscript conclusion | Comparison |
|---|---|---|
| `(3 * n * g + 1) * ℓ ≤ 2 * T (3 * n * (2 * n + g))` | same | identical |
| `(3 * n * n + 1) * ((n - 1) / (Nat.log 2 (Fintype.card (M.Λ × Dir) + 1) + 1)) ≤ 2 * T (9 * n * n)` | (3n²+1)⌊(n−1)/L_M⌋ ≤ 2T(9n²) | identical |
| `∃ N, C * N < T N` | same | identical |
| `encSplit_mem_iff`: `↔ ∃ z, splitThreeSat a b z` | satisfiable iff a ∩ b = ∅ | identical via `split_three_sat_iff_disjoint` (used in the Lean proof) |

**Omitted consequences:** `diag_mixed`, `hmixed_of_halting`, `encSplit_layout` are intermediate steps (described in the proof).

**Closest literature and exact differences:** Hennie (1965), Information and Control 8: splicing of inputs with equal crossing sequences. The Lean statement is the splicing lemma in first-answer form, with the explicit time bound s_z ≤ s_x + s_y, the answer fixed by the parity of the trace length, and no halting assumption. Kushilevitz–Nisan (1997), Communication Complexity, Ch. 12: one-tape time lower bounds from fooling sets laid out across a padding block. The family here follows that scheme; the manuscript records (i) linear padding and linear information in one SAT encoding, (ii) explicit constants, (iii) first-answer semantics, (iv) machine-checked proof. No published quadratic single-tape bound for a CNF-SAT encoding was located; no priority is claimed.

## Theorem (Set family) — manuscript number 9 (label `thm:sets`)

**Repository classification preserved:** unconditional fixed-polynomial lower bound (Phase VIII)

**Lean declaration** `PVNP.CrossingSATSets.encSet_mem_iff` — `lean/PVNP/CrossingSATSets.lean`, line 242 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
theorem encSet_mem_iff (n g : ℕ) (hn : 1 ≤ n) (S S' : Finset (Pt n)) :
    encSet n g S S' ∈ SAT_dense ↔ ∃ z, z ∈ S ∧ z ∉ S'
```

**Lean declaration** `PVNP.CrossingSATSets.dtraceSet_injective` — `lean/PVNP/CrossingSATSets.lean`, line 319 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
theorem dtraceSet_injective {M : TM} {T : ℕ → ℕ} (hM : M.Decides SAT_dense T) {n g j : ℕ}
    (hn : 1 ≤ n) (hj : j ≤ 3 * n * g) :
    Function.Injective fun S : Finset (Pt n) => dtrace M (cutSet n j) (encSet n g S S)
```

**Lean declaration** `PVNP.CrossingSATSets.sat_time_lower_bound_sets` — `lean/PVNP/CrossingSATSets.lean`, line 331 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
theorem sat_time_lower_bound_sets {M : TM} {T : ℕ → ℕ} (hM : M.Decides SAT_dense T)
    {n g ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 2 * (Fintype.card (M.Λ × Dir) + 1) ^ ℓ ≤ 2 ^ 2 ^ n) :
    (3 * n * g + 1) * ℓ ≤ 2 * T (3 * n * (2 * 2 ^ n + g))
```

**Lean declaration** `PVNP.CrossingSATSets.sat_time_lower_bound_near_sq` — `lean/PVNP/CrossingSATSets.lean`, line 343 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
theorem sat_time_lower_bound_near_sq {M : TM} {T : ℕ → ℕ} (hM : M.Decides SAT_dense T)
    {n : ℕ} (hn : 1 ≤ n) :
    (3 * n * 2 ^ n + 1) * ((2 ^ n - 1) / (Nat.log 2 (Fintype.card (M.Λ × Dir) + 1) + 1)) ≤
      2 * T (9 * n * 2 ^ n)
```

| Lean hypothesis | Manuscript hypothesis | Comparison |
|---|---|---|
| `hM`, `hn : 1 ≤ n` | same | identical |
| `hℓ : 2 * (Fintype.card (M.Λ × Dir) + 1) ^ ℓ ≤ 2 ^ 2 ^ n` | same | identical |

| Lean conclusion | Manuscript conclusion | Comparison |
|---|---|---|
| `(3 * n * g + 1) * ℓ ≤ 2 * T (3 * n * (2 * 2 ^ n + g))` | same | identical |
| `(3 * n * 2 ^ n + 1) * ((2 ^ n - 1) / (Nat.log 2 (...) + 1)) ≤ 2 * T (9 * n * 2 ^ n)` | same | identical |
| `encSet_mem_iff`: `↔ ∃ z, z ∈ S ∧ z ∉ S'` | satisfiable iff S ⊄ S′ | identical |

**Omitted consequences:** The "Ceiling" paragraph (crossing counting certifies at most O(N²)) is module documentation, not a theorem; the manuscript labels it so.

**Closest literature and exact differences:** Kushilevitz–Nisan (1997), Communication Complexity, Ch. 12: one-tape time lower bounds from fooling sets laid out across a padding block. The family here follows that scheme; the manuscript records (i) linear padding and linear information in one SAT encoding, (ii) explicit constants, (iii) first-answer semantics, (iv) machine-checked proof. No published quadratic single-tape bound for a CNF-SAT encoding was located; no priority is claimed.

## Lemma (Semantics and layout) and Theorem (Matrix bound) — manuscript number 12 (label `thm:matrix`)

**Repository classification preserved:** unconditional fixed-polynomial lower bound; strongest single-tape statement of the repository

**Lean declaration** `PVNP.CrossingSATMatrix.instanceWord_mem` — `lean/PVNP/CrossingSATMatrix.lean`, line 103 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
theorem instanceWord_mem (hn : 1 ≤ n) (S U : Matrix n) :
    instanceWord S U ∈ SAT_dense ↔ ∃ e ∈ S, e ∉ U
```

**Lean declaration** `PVNP.CrossingSATMatrix.A` — `lean/PVNP/CrossingSATMatrix.lean`, line 115 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
def A (n : ℕ) := 6*n*2^n
```

**Lean declaration** `PVNP.CrossingSATMatrix.G` — `lean/PVNP/CrossingSATMatrix.lean`, line 116 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
def G (n : ℕ) := 6*n*(n*n+2^n)
```

**Lean declaration** `PVNP.CrossingSATMatrix.N` — `lean/PVNP/CrossingSATMatrix.lean`, line 117 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
def N (n : ℕ) := 2*A n+G n
```

**Lean declaration** `PVNP.CrossingSATMatrix.word_length` — `lean/PVNP/CrossingSATMatrix.lean`, line 125 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
theorem word_length (S U : Matrix n) : (instanceWord S U).length = N n
```

**Lean declaration** `PVNP.CrossingSATMatrix.matrix_time` — `lean/PVNP/CrossingSATMatrix.lean`, line 171 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
theorem matrix_time {M : TM} {T : ℕ → ℕ} (hM : M.Decides SAT_dense T) {n ℓ : ℕ}
    (hn : 1 ≤ n) (hl : 2*(Fintype.card (M.Λ × Dir)+1)^ℓ ≤ 2^(n*2^n)) :
    (G n+1)*ℓ ≤ 2*T (N n)
```

**Lean declaration** `PVNP.CrossingSATMatrix.symbolBits` — `lean/PVNP/CrossingSATMatrix.lean`, line 177 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
def symbolBits (M : TM) := Nat.log 2 (Fintype.card (M.Λ × Dir)+1)+1
```

**Lean declaration** `PVNP.CrossingSATMatrix.quadratic_diagonal` — `lean/PVNP/CrossingSATMatrix.lean`, line 188 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
theorem quadratic_diagonal {M : TM} {T : ℕ → ℕ} (hM : M.Decides SAT_dense T) {n : ℕ}
    (hn : 4 ≤ n) (hm : symbolBits M < n*2^n) :
    ∃ S : Matrix n, (N n)^2 ≤ 384 * symbolBits M * ftime M (instanceWord S S)
```

**Lean declaration** `PVNP.CrossingSATMatrix.quadratic_arbitrarily_large` — `lean/PVNP/CrossingSATMatrix.lean`, line 225 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
theorem quadratic_arbitrarily_large {M : TM} {T : ℕ → ℕ} (hM : M.Decides SAT_dense T) (N₀ : ℕ) :
    ∃ x : List Bool, N₀ ≤ x.length ∧ x ∉ SAT_dense ∧ x.length^2 ≤ 384*symbolBits M*ftime M x
```

| Lean hypothesis | Manuscript hypothesis | Comparison |
|---|---|---|
| `hM : M.Decides SAT_dense T` | M decides SAT_dense within some T | identical |
| `hn : 1 ≤ n` (instanceWord_mem, matrix_time) | n ≥ 1 | identical |
| `hl : 2*(Fintype.card (M.Λ × Dir)+1)^ℓ ≤ 2^(n*2^n)` | same | identical |
| `hn : 4 ≤ n`, `hm : symbolBits M < n*2^n` (quadratic_diagonal) | n ≥ 4, L_M < n2^n | identical |
| `N₀ : ℕ` (quadratic_arbitrarily_large) | every N_0 | identical |

| Lean conclusion | Manuscript conclusion | Comparison |
|---|---|---|
| `instanceWord S U ∈ SAT_dense ↔ ∃ e ∈ S, e ∉ U` | Lemma: satisfiable iff some entry of S not in U | identical |
| `(instanceWord S U).length = N n` | |inst(S,U)| = N_n | identical |
| `(G n+1)*ℓ ≤ 2*T (N n)` | part (1) | identical |
| `∃ S, (N n)^2 ≤ 384 * symbolBits M * ftime M (instanceWord S S)` | part (2) | identical |
| `∃ x, N₀ ≤ x.length ∧ x ∉ SAT_dense ∧ x.length^2 ≤ 384*symbolBits M*ftime M x` | part (3) | identical |

**Omitted consequences:** None. The manuscript adds the reading "T(N) ≥ N²/(384 L_M) for infinitely many N", which follows from part (3) because ftime M x ≤ T |x| (`decides_false`).

**Closest literature and exact differences:** Kushilevitz–Nisan (1997), Communication Complexity, Ch. 12: one-tape time lower bounds from fooling sets laid out across a padding block. The family here follows that scheme; the manuscript records (i) linear padding and linear information in one SAT encoding, (ii) explicit constants, (iii) first-answer semantics, (iv) machine-checked proof. No published quadratic single-tape bound for a CNF-SAT encoding was located; no priority is claimed.

## Theorem (Every budget) — manuscript number 13 (label `thm:budget`)

**Repository classification preserved:** unconditional (Phase XI)

**Lean declaration** `PVNP.CrossingSATMatrix.quadratic_every_budget` — `lean/PVNP/QuadraticHorizon.lean`, line 26 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
theorem quadratic_every_budget {M : TM} (hM : Correct M SAT_dense) (H : ℕ)
    (hH : N (symbolBits M + 4) ≤ H) :
    ∃ x : List Bool, x.length ≤ H ∧ H < 3*x.length ∧ x ∉ SAT_dense ∧
      H^2 ≤ 3456 * symbolBits M * ftime M x
```

| Lean hypothesis | Manuscript hypothesis | Comparison |
|---|---|---|
| `hM : Correct M SAT_dense` | M correct for SAT_dense (no global time bound assumed) | identical |
| `hH : N (symbolBits M + 4) ≤ H` | H ≥ N_{L_M+4} | identical |

| Lean conclusion | Manuscript conclusion | Comparison |
|---|---|---|
| `∃ x, x.length ≤ H ∧ H < 3*x.length ∧ x ∉ SAT_dense ∧ H^2 ≤ 3456 * symbolBits M * ftime M x` | same | identical |

**Omitted consequences:** None.

**Closest literature and exact differences:** Kushilevitz–Nisan (1997), Communication Complexity, Ch. 12: one-tape time lower bounds from fooling sets laid out across a padding block. The family here follows that scheme; the manuscript records (i) linear padding and linear information in one SAT encoding, (ii) explicit constants, (iii) first-answer semantics, (iv) machine-checked proof. No published quadratic single-tape bound for a CNF-SAT encoding was located; no priority is claimed.

## Theorem (Promise circuits) — manuscript number 14 (label `thm:circuit`)

**Repository classification preserved:** unconditional (scope result)

**Lean declaration** `PVNP.CrossingSATMatrix.matrix_promise_circuit` — `lean/PVNP/CrossingSATMatrix.lean`, line 282 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
theorem matrix_promise_circuit {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : BooleanNetwork.Net (Fin (N n)) Unit, C.size ≤ 1+4*(n*2^n) ∧
      ∀ (S U : Matrix n) (x : Fin (N n) → Bool), List.ofFn x = instanceWord S U →
        (C.eval x () = true ↔ List.ofFn x ∈ SAT_dense)
```

| Lean hypothesis | Manuscript hypothesis | Comparison |
|---|---|---|
| `hn : 1 ≤ n` | n ≥ 1 | identical |

| Lean conclusion | Manuscript conclusion | Comparison |
|---|---|---|
| `∃ C : BooleanNetwork.Net (Fin (N n)) Unit, C.size ≤ 1+4*(n*2^n) ∧ ∀ S U x, List.ofFn x = instanceWord S U → (C.eval x () = true ↔ List.ofFn x ∈ SAT_dense)` | same (single layer) | identical; "single-layer" describes the Lean witness `.layer` |

**Omitted consequences:** None.

**Closest literature and exact differences:** Promise problems; none specific.

## Theorem (The method does not separate) — manuscript number 15 (label `thm:vsat`)

**Repository classification preserved:** unconditional (Phase IX; barrier framework)

**Lean declaration** `PVNP.Discrete.SATV.V_SAT` — `lean/PVNP/SATVerifier.lean`, line 165 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
def V_SAT : Set (List Bool) := {y | ∃ x w, y = pair x w ∧ chkFrom w x 0 false true = true}
```

**Lean declaration** `PVNP.Discrete.SATV.satTM_decides` — `lean/PVNP/SATVerifier.lean`, line 860 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
theorem satTM_decides : satTM.Decides V_SAT (fun N => 2 * (N + 3) ^ 2)
```

**Lean declaration** `PVNP.Discrete.SATV.V_SAT_mem_P_TM` — `lean/PVNP/SATVerifier.lean`, line 903 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
theorem V_SAT_mem_P_TM : V_SAT ∈ P_TM
```

**Lean declaration** `PVNP.VerifierCrossing.vsat_time_lower_bound_sq` — `lean/PVNP/VerifierCrossing.lean`, line 229 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
theorem vsat_time_lower_bound_sq {M : TM} {T : ℕ → ℕ} (hM : M.Decides V_SAT T) {n : ℕ}
    (hn : 1 ≤ n) :
    (6 * n + 1) * ((n - 1) / (Nat.log 2 (Fintype.card (M.Λ × Dir) + 1) + 1)) ≤
      2 * T (13 * n + 1)
```

**Lean declaration** `PVNP.LowerBoundFramework.Separating` — `lean/PVNP/LowerBoundFramework.lean`, line 108 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
def Separating (Φ : Set (List Bool) → Prop) : Prop := ∀ Lang, Φ Lang → Lang ∉ P_TM
```

**Lean declaration** `PVNP.LowerBoundFramework.QuadraticCrossing` — `lean/PVNP/LowerBoundFramework.lean`, line 116 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
def QuadraticCrossing (Lang : Set (List Bool)) : Prop :=
  ∀ (M : TM) (T : ℕ → ℕ), M.Decides Lang T → ∀ n, 1 ≤ n →
    (6 * n + 1) * ((n - 1) / (Nat.log 2 (Fintype.card (M.Λ × Dir) + 1) + 1)) ≤ 2 * T (13 * n + 1)
```

**Lean declaration** `PVNP.LowerBoundFramework.crossing_not_separating` — `lean/PVNP/LowerBoundFramework.lean`, line 122 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
theorem crossing_not_separating : ¬ Separating QuadraticCrossing
```

| Lean hypothesis | Manuscript hypothesis | Comparison |
|---|---|---|
| `hM : M.Decides V_SAT T`, `hn : 1 ≤ n` | same | identical |

| Lean conclusion | Manuscript conclusion | Comparison |
|---|---|---|
| `satTM.Decides V_SAT (fun N => 2 * (N + 3) ^ 2)` | decided within 2(N+3)² | identical |
| `(6 * n + 1) * ((n - 1) / (Nat.log 2 (...) + 1)) ≤ 2 * T (13 * n + 1)` | same | identical |
| `¬ Separating QuadraticCrossing` | property holds for a P_TM language and is not separating | identical |

**Omitted consequences:** `crossingInfo_V_SAT`, `vsat_info_quadratic`, `crossingInfo_not_superpolynomial` (VerifierCrossing) restate the same fact in the CrossingInfo vocabulary; not needed.

**Closest literature and exact differences:** Hennie (1965); Kushilevitz–Nisan (1997).

## Proposition (Conditional implication) — manuscript number 16 (label `prop:cond`)

**Repository classification preserved:** conditional implication; SATLowerBound is Open

**Lean declaration** `PVNP.CrossingSAT.SATLowerBound` — `lean/PVNP/CrossingSAT.lean`, line 558 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
def SATLowerBound : Prop := SAT_dense ∉ P_TM
```

**Lean declaration** `PVNP.CrossingSAT.P_ne_NP_of_satLowerBound` — `lean/PVNP/CrossingSAT.lean`, line 569 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
theorem P_ne_NP_of_satLowerBound (h : SATLowerBound) : P_TM ≠ NP_TM
```

**Lean declaration** `PVNP.Discrete.SATV.SAT_dense_mem_NP_TM` — `lean/PVNP/SATVerifier.lean`, line 910 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in Phase VII–XI commits listed in Appendix A of the manuscript):

```lean
theorem SAT_dense_mem_NP_TM : SAT_dense ∈ NP_TM
```

| Lean hypothesis | Manuscript hypothesis | Comparison |
|---|---|---|
| `h : SATLowerBound` | SATLowerBound | identical |

| Lean conclusion | Manuscript conclusion | Comparison |
|---|---|---|
| `P_TM ≠ NP_TM` | P_TM ≠ NP_TM | identical |

**Omitted consequences:** `satLowerBound_iff` (unfolding) not restated.

**Closest literature and exact differences:** Cook–Levin; none needed.

## Declarations of the cited modules not stated as manuscript results

Theorems of the principal modules not stated as manuscript results:

### `lean/PVNP/CrossingHennie.lean`

| Declaration | Justification |
|---|---|
| `onSide_not` | auxiliary lemma of the splicing induction (side bookkeeping, head speed, segment composition) used inside `hennie` |
| `mixS_on` | auxiliary lemma of the splicing induction (side bookkeeping, head speed, segment composition) used inside `hennie` |
| `mixS_off` | auxiliary lemma of the splicing induction (side bookkeeping, head speed, segment composition) used inside `hennie` |
| `run_splice_side` | auxiliary lemma of the splicing induction (side bookkeeping, head speed, segment composition) used inside `hennie` |
| `next_tape_ne` | auxiliary lemma of the splicing induction (side bookkeeping, head speed, segment composition) used inside `hennie` |
| `run_offSide_tape` | auxiliary lemma of the splicing induction (side bookkeeping, head speed, segment composition) used inside `hennie` |
| `ans_with_tape` | auxiliary lemma of the splicing induction (side bookkeeping, head speed, segment composition) used inside `hennie` |
| `run_succ_left` | auxiliary lemma of the splicing induction (side bookkeeping, head speed, segment composition) used inside `hennie` |
| `stay_of_no_event` | auxiliary lemma of the splicing induction (side bookkeeping, head speed, segment composition) used inside `hennie` |
| `cross_of_event` | auxiliary lemma of the splicing induction (side bookkeeping, head speed, segment composition) used inside `hennie` |
| `onSide_after_cross` | auxiliary lemma of the splicing induction (side bookkeeping, head speed, segment composition) used inside `hennie` |
| `stays_side` | auxiliary lemma of the splicing induction (side bookkeeping, head speed, segment composition) used inside `hennie` |
| `trace_nil_events` | auxiliary lemma of the splicing induction (side bookkeeping, head speed, segment composition) used inside `hennie` |
| `trace_cons_events` | auxiliary lemma of the splicing induction (side bookkeeping, head speed, segment composition) used inside `hennie` |
| `splice_core` | auxiliary lemma of the splicing induction (side bookkeeping, head speed, segment composition) used inside `hennie` |
| `inputTape_append_mix` | auxiliary lemma of the splicing induction (side bookkeeping, head speed, segment composition) used inside `hennie` |
| `init_append_mix` | auxiliary lemma of the splicing induction (side bookkeeping, head speed, segment composition) used inside `hennie` |
| `firstAnswer_unique` | auxiliary lemma of the splicing induction (side bookkeeping, head speed, segment composition) used inside `hennie` |

### `lean/PVNP/CrossingSAT.lean`

| Declaration | Justification |
|---|---|
| `evalClause_posC` | auxiliary lemma (encoding layout, clause semantics, trace bookkeeping) used inside the split-family proofs |
| `evalClause_negC` | auxiliary lemma (encoding layout, clause semantics, trace bookkeeping) used inside the split-family proofs |
| `evalClause_tautC` | auxiliary lemma (encoding layout, clause semantics, trace bookkeeping) used inside the split-family proofs |
| `evalFormula_iff` | auxiliary lemma (encoding layout, clause semantics, trace bookkeeping) used inside the split-family proofs |
| `splitFormula_sat_iff` | auxiliary lemma (encoding layout, clause semantics, trace bookkeeping) used inside the split-family proofs |
| `splitFormula_vars` | auxiliary lemma (encoding layout, clause semantics, trace bookkeeping) used inside the split-family proofs |
| `encSplit_diag_mem` | auxiliary lemma (encoding layout, clause semantics, trace bookkeeping) used inside the split-family proofs |
| `length_slotBits` | auxiliary lemma (encoding layout, clause semantics, trace bookkeeping) used inside the split-family proofs |
| `length_encClause` | auxiliary lemma (encoding layout, clause semantics, trace bookkeeping) used inside the split-family proofs |
| `length_encDense` | auxiliary lemma (encoding layout, clause semantics, trace bookkeeping) used inside the split-family proofs |
| `encDense_append` | auxiliary lemma (encoding layout, clause semantics, trace bookkeeping) used inside the split-family proofs |
| `encSplit_layout` | auxiliary lemma (encoding layout, clause semantics, trace bookkeeping) used inside the split-family proofs |
| `length_partA` | auxiliary lemma (encoding layout, clause semantics, trace bookkeeping) used inside the split-family proofs |
| `length_partP` | auxiliary lemma (encoding layout, clause semantics, trace bookkeeping) used inside the split-family proofs |
| `length_partB` | auxiliary lemma (encoding layout, clause semantics, trace bookkeeping) used inside the split-family proofs |
| `length_encSplit` | auxiliary lemma (encoding layout, clause semantics, trace bookkeeping) used inside the split-family proofs |
| `encSplit_split` | auxiliary lemma (encoding layout, clause semantics, trace bookkeeping) used inside the split-family proofs |
| `length_left` | auxiliary lemma (encoding layout, clause semantics, trace bookkeeping) used inside the split-family proofs |
| `ftime_spec` | auxiliary lemma (encoding layout, clause semantics, trace bookkeeping) used inside the split-family proofs |
| `decides_true` | auxiliary lemma (encoding layout, clause semantics, trace bookkeeping) used inside the split-family proofs |
| `diag_mixed` | acceptance splicing specialised to the split family; step of Theorem thm:split |
| `trace_succ_length` | auxiliary lemma (encoding layout, clause semantics, trace bookkeeping) used inside the split-family proofs |
| `trace_add` | auxiliary lemma (encoding layout, clause semantics, trace bookkeeping) used inside the split-family proofs |
| `event_of_step_none` | auxiliary lemma (encoding layout, clause semantics, trace bookkeeping) used inside the split-family proofs |
| `trace_of_step_none` | auxiliary lemma (encoding layout, clause semantics, trace bookkeeping) used inside the split-family proofs |
| `inputTrace_eq_dtrace` | auxiliary lemma (encoding layout, clause semantics, trace bookkeeping) used inside the split-family proofs |
| `eq_of_padded_eq` | auxiliary lemma (encoding layout, clause semantics, trace bookkeeping) used inside the split-family proofs |
| `dtrace_length_le` | auxiliary lemma (encoding layout, clause semantics, trace bookkeeping) used inside the split-family proofs |
| `hmixed_of_halting` | discharges the `hmixed` premise of the older `CrossingDiagonal` module for halting deciders; superseded by `dtrace_injective` in this manuscript |
| `diagonal_capacity_halting` | auxiliary lemma (encoding layout, clause semantics, trace bookkeeping) used inside the split-family proofs |
| `diagonal_capacity` | auxiliary lemma (encoding layout, clause semantics, trace bookkeeping) used inside the split-family proofs |
| `event_ne_none_iff` | auxiliary lemma (encoding layout, clause semantics, trace bookkeeping) used inside the split-family proofs |
| `event_cut_unique` | auxiliary lemma (encoding layout, clause semantics, trace bookkeeping) used inside the split-family proofs |
| `cutAt_injective` | auxiliary lemma (encoding layout, clause semantics, trace bookkeeping) used inside the split-family proofs |
| `satLowerBound_iff` | unfolding of `SATLowerBound`; definitional |

### `lean/PVNP/CrossingSATSets.lean`

| Declaration | Justification |
|---|---|
| `mem_pts` | auxiliary lemma (set-family encoding, layout, lengths) used inside the set-family proofs |
| `length_pts` | auxiliary lemma (set-family encoding, layout, lengths) used inside the set-family proofs |
| `evalClause_exC` | auxiliary lemma (set-family encoding, layout, lengths) used inside the set-family proofs |
| `setFormula_sat_iff` | auxiliary lemma (set-family encoding, layout, lengths) used inside the set-family proofs |
| `setFormula_vars` | auxiliary lemma (set-family encoding, layout, lengths) used inside the set-family proofs |
| `encSet_diag_nmem` | auxiliary lemma (set-family encoding, layout, lengths) used inside the set-family proofs |
| `encSet_layout` | auxiliary lemma (set-family encoding, layout, lengths) used inside the set-family proofs |
| `length_partSA` | auxiliary lemma (set-family encoding, layout, lengths) used inside the set-family proofs |
| `length_partSB` | auxiliary lemma (set-family encoding, layout, lengths) used inside the set-family proofs |
| `length_encSet` | auxiliary lemma (set-family encoding, layout, lengths) used inside the set-family proofs |
| `encSet_split` | auxiliary lemma (set-family encoding, layout, lengths) used inside the set-family proofs |
| `cutSet_injective` | auxiliary lemma (set-family encoding, layout, lengths) used inside the set-family proofs |
| `set_mixed` | rejection splicing specialised to the set family; step of Theorem thm:sets |
| `card_sets` | there are 2^{2^n} sets; used in Theorem thm:sets |

### `lean/PVNP/CrossingSATMatrix.lean`

| Declaration | Justification |
|---|---|
| `rowClause_sem` (private) | auxiliary lemma used inside the matrix-family proofs |
| `exclusive_sem` (private) | auxiliary lemma used inside the matrix-family proofs |
| `formula_sem` (private) | auxiliary lemma used inside the matrix-family proofs |
| `vars` (private) | auxiliary lemma used inside the matrix-family proofs |
| `diagonal` (private) | auxiliary lemma used inside the matrix-family proofs |
| `side_length` (private) | auxiliary lemma used inside the matrix-family proofs |
| `middle_length` (private) | auxiliary lemma used inside the matrix-family proofs |
| `layout` (private) | auxiliary lemma used inside the matrix-family proofs |
| `split_word` (private) | auxiliary lemma used inside the matrix-family proofs |
| `mixed` (private) | auxiliary lemma used inside the matrix-family proofs |
| `matrix_card` (private) | auxiliary lemma used inside the matrix-family proofs |
| `count` (private) | auxiliary lemma used inside the matrix-family proofs |
| `sq_le_exp` (private) | auxiliary lemma used inside the matrix-family proofs |
| `block_port` (private) | auxiliary lemma used inside the matrix-family proofs |
| `row_mark` (private) | auxiliary lemma used inside the matrix-family proofs |
| `side_port` (private) | auxiliary lemma used inside the matrix-family proofs |

## Summary

Each manuscript theorem is the verbatim content of the cited Lean declaration(s); no hypothesis was added
or removed and all constants (3ng+1, 3n(2n+g), 384, 3456, 1+4n2^n, 6n+1, 13n+1, 2(N+3)^2) are unchanged.
The manuscript's main theorem is the strongest verified statement (`quadratic_arbitrarily_large`,
`quadratic_every_budget`), stronger than the set-family summary quoted in the repository README.
`SATLowerBound` remains Open; the conditional implication is stated as such.

## Consolidation follow-up

The parallel manuscript draft (PVNP PR #154, OpenAI ChatGPT) contributes the CSLib Frontier comparison now included in the manuscript and bibliography. The prior-work note is scoped to CSLib’s own encoding and decision conventions. This does not change any theorem statement or verification receipt quoted above.
