# Theorem-fidelity audit: Representation Invariance, Resource Transfer and Confinement

Source of truth: the Lean declarations below at commit `962fadebfe5a969f2a6344e4f820da20fa9a63f3`
(private repository `rickyjreyes/PVNP`), copied verbatim by script. No Lean file was changed.

Verification receipt reused: workflow "PVNP Lean supporting theorems", run 48685048068, success, head
`6e90865be7aaa4ef1665a713dfbb4fbb40a2f3b5` (merge of PR 150, which added most of these modules);
`git diff 6e90865 962fade -- lean/` is empty.

Statement types (manuscript tags, protocol item 4): [U] unconditional theorem; [E] equivalence theorem
with `P_TM ≠ NP_TM` or `SAT_dense ∉ Ppoly` on one side (the equivalence is proved; neither side is
asserted); [R] restricted-model theorem; [C] conditional implication. Register status of I-2, I-16, I-32:
Open (unchanged). Phase XXXIV/XXXV "kind" labels (unconditional / exact / identity) are preserved.

Universe note: theorems quantified over `Rep.{u}` are universe-polymorphic; `obstruction_graph` states
its representation clauses for `Rep.{0}`, and `four_properties_iff` quantifies over `Rep.{1}` (the
universe of `tmRep`). The manuscript says "every representation" / "a representation"; the Theorem
thm:graph text records the lowest-universe restriction explicitly.

## Theorem (Reductions on native machines) and Definition (Reductions and invariance) — manuscript number 4 (label `thm:reductions`)

**Repository classification preserved:** [U]

**Lean declaration** `PVNP.RepresentationInvariance.ManyOne` — `lean/PVNP/RepresentationInvariance.lean`, line 168 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
def ManyOne (L K : Set (List Bool)) : Prop :=
  ∃ f : List Bool → List Bool, FP f ∧ ∀ x, x ∈ L ↔ f x ∈ K
```

**Lean declaration** `PVNP.RepresentationInvariance.PEquiv` — `lean/PVNP/RepresentationInvariance.lean`, line 172 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
def PEquiv (L K : Set (List Bool)) : Prop := ManyOne L K ∧ ManyOne K L
```

**Lean declaration** `PVNP.RepresentationInvariance.Nontrivial` — `lean/PVNP/RepresentationInvariance.lean`, line 175 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
def Nontrivial (L : Set (List Bool)) : Prop := (∃ y, y ∈ L) ∧ ∃ y, y ∉ L
```

**Lean declaration** `PVNP.RepresentationInvariance.Invariant` — `lean/PVNP/RepresentationInvariance.lean`, line 216 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
def Invariant (Φ : Set (List Bool) → Prop) : Prop :=
  ∀ L K, PEquiv L K → (Φ L ↔ Φ K)
```

**Lean declaration** `PVNP.RepresentationInvariance.FP_decide` — `lean/PVNP/RepresentationInvariance.lean`, line 64 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem FP_decide {L : Set (List Bool)} (h : L ∈ P_TM) : FP fun x => [decide (x ∈ L)]
```

**Lean declaration** `PVNP.RepresentationInvariance.mem_P_TM_of_FP_decide` — `lean/PVNP/RepresentationInvariance.lean`, line 119 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem mem_P_TM_of_FP_decide {L : Set (List Bool)} (hL : FP fun x => [decide (x ∈ L)]) :
    L ∈ P_TM
```

**Lean declaration** `PVNP.RepresentationInvariance.mem_P_TM_iff_FP_decide` — `lean/PVNP/RepresentationInvariance.lean`, line 128 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem mem_P_TM_iff_FP_decide (L : Set (List Bool)) :
    L ∈ P_TM ↔ FP fun x => [decide (x ∈ L)]
```

**Lean declaration** `PVNP.RepresentationInvariance.FP_select` — `lean/PVNP/RepresentationInvariance.lean`, line 156 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem FP_select {L : Set (List Bool)} (h : L ∈ P_TM) (y₀ y₁ : List Bool) :
    FP fun x => if x ∈ L then y₁ else y₀
```

**Lean declaration** `PVNP.RepresentationInvariance.mem_P_TM_of_manyOne` — `lean/PVNP/RepresentationInvariance.lean`, line 189 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem mem_P_TM_of_manyOne {L K : Set (List Bool)} (h : ManyOne L K) (hK : K ∈ P_TM) :
    L ∈ P_TM
```

**Lean declaration** `PVNP.RepresentationInvariance.manyOne_of_mem_P_TM` — `lean/PVNP/RepresentationInvariance.lean`, line 201 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem manyOne_of_mem_P_TM {L K : Set (List Bool)} (hL : L ∈ P_TM) (hK : Nontrivial K) :
    ManyOne L K
```

**Lean declaration** `PVNP.RepresentationInvariance.pequiv_of_mem_P_TM` — `lean/PVNP/RepresentationInvariance.lean`, line 208 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem pequiv_of_mem_P_TM {L K : Set (List Bool)} (hL : L ∈ P_TM) (hK : K ∈ P_TM)
    (hLn : Nontrivial L) (hKn : Nontrivial K) : PEquiv L K
```

| Lean hypothesis | Manuscript hypothesis | Comparison |
|---|---|---|
| `h : L ∈ P_TM` / `hL : FP fun x => [decide (x ∈ L)]` | L ∈ P_TM / characteristic bit in FP | identical |
| `h : ManyOne L K`, `hK : K ∈ P_TM` | L ≤ K, K ∈ P_TM | identical |
| `hL : L ∈ P_TM`, `hK : Nontrivial K` | L ∈ P_TM, K nontrivial | identical |

| Lean conclusion | Manuscript conclusion | Comparison |
|---|---|---|
| `L ∈ P_TM ↔ FP fun x => [decide (x ∈ L)]` | part (1) | identical |
| `FP fun x => if x ∈ L then y₁ else y₀` | selection in FP | identical |
| `L ∈ P_TM` | part (2) | identical |
| `ManyOne L K`; `PEquiv L K` | part (3) | identical |

**Omitted consequences:** `FP_sel`, `ManyOne.trans`, `PEquiv.symm/trans` are auxiliary.

**Closest literature and exact differences:** Arora–Barak (2009): P-completeness is defined under log-space reductions because under polynomial-time many-one reductions every nontrivial P language is complete; part (3) is that statement for this machine model, with the same one-line reduction (shown in the manuscript).

## Theorem (Invariance–separation) — manuscript number 5 (label `thm:invsep`)

**Repository classification preserved:** [U] parts (1),(2); [E] part (3)

**Lean declaration** `PVNP.RepresentationInvariance.invariant_const_on_P` — `lean/PVNP/RepresentationInvariance.lean`, line 220 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem invariant_const_on_P {Φ : Set (List Bool) → Prop} (hΦ : Invariant Φ)
    {L K : Set (List Bool)} (hL : L ∈ P_TM) (hK : K ∈ P_TM) (hLn : Nontrivial L)
    (hKn : Nontrivial K) : Φ L ↔ Φ K
```

**Lean declaration** `PVNP.RepresentationInvariance.notMem_P_TM_invariant` — `lean/PVNP/RepresentationInvariance.lean`, line 247 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem notMem_P_TM_invariant : Invariant fun L => L ∉ P_TM
```

**Lean declaration** `PVNP.RepresentationInvariance.P_ne_NP_of_invariant` — `lean/PVNP/RepresentationInvariance.lean`, line 239 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem P_ne_NP_of_invariant {Φ : Set (List Bool) → Prop} (hΦ : Invariant Φ)
    (hSAT : Φ SATV.SAT_dense) {L₀ : Set (List Bool)} (hL₀ : L₀ ∈ P_TM) (hn : Nontrivial L₀)
    (hL₀Φ : ¬ Φ L₀) : P_TM ≠ NP_TM
```

**Lean declaration** `PVNP.RepresentationInvariance.separating_invariant_iff` — `lean/PVNP/RepresentationInvariance.lean`, line 253 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem separating_invariant_iff :
    (∃ Φ : Set (List Bool) → Prop, Invariant Φ ∧ Φ SATV.SAT_dense ∧
      ∃ L₀ ∈ P_TM, Nontrivial L₀ ∧ ¬ Φ L₀) ↔ P_TM ≠ NP_TM
```

**Lean declaration** `PVNP.RepresentationInvariance.SAT_dense_nontrivial` — `lean/PVNP/RepresentationInvariance.lean`, line 226 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem SAT_dense_nontrivial : Nontrivial SATV.SAT_dense
```

**Lean declaration** `PVNP.RepresentationInvariance.PARITY_nontrivial` — `lean/PVNP/RepresentationInvariance.lean`, line 230 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem PARITY_nontrivial : Nontrivial CubeInterface.PARITY
```

**Lean declaration** `PVNP.CookLevin.Gen.SAT_mem_P_TM_iff` — `lean/PVNP/CookLevinUniform.lean`, line 125 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem SAT_mem_P_TM_iff : SAT_dense ∈ P_TM ↔ P_TM = NP_TM
```

| Lean hypothesis | Manuscript hypothesis | Comparison |
|---|---|---|
| `hΦ : Invariant Φ`, `hL`, `hK`, nontriviality | Φ invariant; L, K nontrivial in P_TM | identical |
| `hSAT : Φ SAT_dense`, `hL₀ : L₀ ∈ P_TM`, `hn : Nontrivial L₀`, `¬ Φ L₀` | same | identical |

| Lean conclusion | Manuscript conclusion | Comparison |
|---|---|---|
| `Φ L ↔ Φ K` | constant on nontrivial P_TM languages | identical |
| `Invariant fun L => L ∉ P_TM` | non-membership invariant | identical |
| `P_TM ≠ NP_TM` | part (2) | identical |
| `(∃ Φ, Invariant Φ ∧ Φ SAT_dense ∧ ∃ L₀ ∈ P_TM, Nontrivial L₀ ∧ ¬ Φ L₀) ↔ P_TM ≠ NP_TM` | part (3) | identical |
| `SAT_mem_P_TM_iff : SAT_dense ∈ P_TM ↔ P_TM = NP_TM` | Cook–Levin, used in the proof | identical |

**Omitted consequences:** None.

**Closest literature and exact differences:** Relativization (Baker–Gill–Solovay 1975), natural proofs (Razborov–Rudich 1997), algebrization (Aaronson–Wigderson 2009) classify proof techniques; this theorem instead characterizes what a lower bound in a given representation implies. No equivalence with a published statement is claimed.

## Theorem (The interface and order measures are not invariant) and Definition (Cube measures) — manuscript number 6 (label `thm:noninv`)

**Repository classification preserved:** [U]

**Lean declaration** `PVNP.RepresentationInvariance.CubeExcess` — `lean/PVNP/RepresentationInvariance.lean`, line 304 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
def CubeExcess (L : Set (List Bool)) : Prop :=
  ∃ n, 2 ^ n < PartIII.directedBoundaryCount (NaturalProofs.slice L n)
```

**Lean declaration** `PVNP.RepresentationInvariance.HasThreshold` — `lean/PVNP/RepresentationInvariance.lean`, line 329 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
def HasThreshold (L : Set (List Bool)) (n k : ℕ) : Prop :=
  ∃ (g : (Fin n → Bool) → ℝ) (θ : ℝ), InterferenceOrder.OrderLE k g ∧
    ∀ z : Fin n → Bool, (List.ofFn z ∈ L ↔ θ < g z)
```

**Lean declaration** `PVNP.RepresentationInvariance.OrderExcess` — `lean/PVNP/RepresentationInvariance.lean`, line 354 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
def OrderExcess (L : Set (List Bool)) : Prop := ∃ n, ¬ HasThreshold L n 1
```

**Lean declaration** `PVNP.RepresentationInvariance.parity_equiv_firstBit` — `lean/PVNP/RepresentationInvariance.lean`, line 267 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem parity_equiv_firstBit : PEquiv CubeInterface.PARITY SweepReg.Ev.firstBit
```

**Lean declaration** `PVNP.RepresentationInvariance.firstBit_interface` — `lean/PVNP/RepresentationInvariance.lean`, line 280 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem firstBit_interface (n : ℕ) :
    PartIII.directedBoundaryCount (NaturalProofs.slice SweepReg.Ev.firstBit (n + 1)) =
      2 ^ (n + 1)
```

**Lean declaration** `PVNP.RepresentationInvariance.cubeExcess_PARITY` — `lean/PVNP/RepresentationInvariance.lean`, line 307 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem cubeExcess_PARITY : CubeExcess CubeInterface.PARITY
```

**Lean declaration** `PVNP.RepresentationInvariance.not_cubeExcess_firstBit` — `lean/PVNP/RepresentationInvariance.lean`, line 312 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem not_cubeExcess_firstBit : ¬ CubeExcess SweepReg.Ev.firstBit
```

**Lean declaration** `PVNP.RepresentationInvariance.cubeExcess_not_invariant` — `lean/PVNP/RepresentationInvariance.lean`, line 325 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem cubeExcess_not_invariant : ¬ Invariant CubeExcess
```

**Lean declaration** `PVNP.RepresentationInvariance.firstBit_threshold` — `lean/PVNP/RepresentationInvariance.lean`, line 334 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem firstBit_threshold (n : ℕ) : HasThreshold SweepReg.Ev.firstBit n 1
```

**Lean declaration** `PVNP.RepresentationInvariance.orderExcess_PARITY` — `lean/PVNP/RepresentationInvariance.lean`, line 356 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem orderExcess_PARITY : OrderExcess CubeInterface.PARITY
```

**Lean declaration** `PVNP.RepresentationInvariance.orderExcess_not_invariant` — `lean/PVNP/RepresentationInvariance.lean`, line 361 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem orderExcess_not_invariant : ¬ Invariant OrderExcess
```

**Lean declaration** `PVNP.CubeInterface.PARITY_interface` — `lean/PVNP/CubeInterface.lean`, line 263 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem PARITY_interface (n : ℕ) : directedBoundaryCount (NaturalProofs.slice PARITY n) = n * 2 ^ n
```

| Lean hypothesis | Manuscript hypothesis | Comparison |
|---|---|---|
| none beyond `n : ℕ` | every n | identical |

| Lean conclusion | Manuscript conclusion | Comparison |
|---|---|---|
| `PEquiv PARITY firstBit` | PAR ≡ FB | identical |
| `directedBoundaryCount (slice firstBit (n + 1)) = 2 ^ (n + 1)` | B→(FB_{n+1}) = 2^{n+1} | identical |
| `directedBoundaryCount (slice PARITY n) = n * 2 ^ n` | B→(PAR_n) = n2^n | identical |
| `HasThreshold firstBit n 1` for all n; `OrderExcess PARITY` (witness n = 2) | same | identical |
| `¬ Invariant CubeExcess`, `¬ Invariant OrderExcess` | neither invariant | identical |

**Omitted consequences:** `slice_firstBit` auxiliary.

**Closest literature and exact differences:** Total influence (O'Donnell 2014, Ch. 2): B→(f) = 2^n I(f).

## Theorem (Transfer criterion) and Definition (Representation) — manuscript number 7 (label `thm:transfer`)

**Repository classification preserved:** [U]

**Lean declaration** `PVNP.ResourceTransfer.Rep` — `lean/PVNP/ResourceTransfer.lean`, line 67 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
structure Rep : Type (u + 1) where
  Dev : Type u
  Decides : Dev → Set (List Bool) → Prop
  cost : Dev → ℕ → ℕ
```

**Lean declaration** `PVNP.ResourceTransfer.Rep.Poly` — `lean/PVNP/ResourceTransfer.lean`, line 77 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
def Poly : Set (Set (List Bool)) :=
  {L | ∃ D, R.Decides D L ∧ ∃ p : Polynomial ℕ, ∀ n, R.cost D n ≤ p.eval n}
```

**Lean declaration** `PVNP.ResourceTransfer.Rep.Sound` — `lean/PVNP/ResourceTransfer.lean`, line 81 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
def Sound : Prop := R.Poly ⊆ P_TM
```

**Lean declaration** `PVNP.ResourceTransfer.Rep.Complete` — `lean/PVNP/ResourceTransfer.lean`, line 84 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
def Complete : Prop := P_TM ⊆ R.Poly
```

**Lean declaration** `PVNP.ResourceTransfer.Rep.LowerBound` — `lean/PVNP/ResourceTransfer.lean`, line 87 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
def LowerBound (L : Set (List Bool)) : Prop :=
  ∀ D, R.Decides D L → ∀ p : Polynomial ℕ, ∃ n, p.eval n < R.cost D n
```

**Lean declaration** `PVNP.ResourceTransfer.Rep.lowerBound_iff` — `lean/PVNP/ResourceTransfer.lean`, line 90 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem lowerBound_iff (L : Set (List Bool)) : R.LowerBound L ↔ L ∉ R.Poly
```

**Lean declaration** `PVNP.ResourceTransfer.Rep.transfer_iff` — `lean/PVNP/ResourceTransfer.lean`, line 95 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem transfer_iff : (∀ L, R.LowerBound L → S.LowerBound L) ↔ S.Poly ⊆ R.Poly
```

**Lean declaration** `PVNP.ResourceTransfer.Rep.transfer_to_TM_iff` — `lean/PVNP/ResourceTransfer.lean`, line 101 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem transfer_to_TM_iff : (∀ L, R.LowerBound L → L ∉ P_TM) ↔ R.Complete
```

**Lean declaration** `PVNP.ResourceTransfer.Rep.transfer_to_TM_iff_at` — `lean/PVNP/ResourceTransfer.lean`, line 106 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem transfer_to_TM_iff_at (L : Set (List Bool)) :
    (R.LowerBound L → L ∉ P_TM) ↔ (L ∈ P_TM → L ∈ R.Poly)
```

| Lean hypothesis | Manuscript hypothesis | Comparison |
|---|---|---|
| `R S : Rep.{u}`, `L` | representations R, S; language L | identical |

| Lean conclusion | Manuscript conclusion | Comparison |
|---|---|---|
| `R.LowerBound L ↔ L ∉ R.Poly` | first sentence | identical |
| `(∀ L, R.LowerBound L → S.LowerBound L) ↔ S.Poly ⊆ R.Poly` | second | identical |
| `(∀ L, R.LowerBound L → L ∉ P_TM) ↔ R.Complete` | third | identical |
| `(R.LowerBound L → L ∉ P_TM) ↔ (L ∈ P_TM → L ∈ R.Poly)` | fourth | identical |

**Omitted consequences:** None.

**Closest literature and exact differences:** Simulation-based transfer of lower bounds is standard in complexity theory; no specific statement claimed.

## Theorem (Confinement dichotomy) — manuscript number 8 (label `thm:dichotomy`)

**Repository classification preserved:** [U] part (1) (its first branch contains an equivalence); [E] part (2)

**Lean declaration** `PVNP.ResourceTransfer.Rep.confinement_dichotomy` — `lean/PVNP/ResourceTransfer.lean`, line 113 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem confinement_dichotomy (hS : R.Sound) :
    (R.Poly = P_TM ∧ (R.LowerBound SATV.SAT_dense ↔ P_TM ≠ NP_TM)) ∨
      ∃ L₀ ∈ P_TM, R.LowerBound L₀
```

**Lean declaration** `PVNP.ResourceTransfer.Rep.separating_lowerBound_iff` — `lean/PVNP/ResourceTransfer.lean`, line 127 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem separating_lowerBound_iff (hS : R.Sound) :
    ((∀ L ∈ P_TM, ¬ R.LowerBound L) ∧ R.LowerBound SATV.SAT_dense) ↔
      R.Complete ∧ P_TM ≠ NP_TM
```

| Lean hypothesis | Manuscript hypothesis | Comparison |
|---|---|---|
| `hS : R.Sound` | R sound | identical |

| Lean conclusion | Manuscript conclusion | Comparison |
|---|---|---|
| `(R.Poly = P_TM ∧ (R.LowerBound SAT_dense ↔ P_TM ≠ NP_TM)) ∨ ∃ L₀ ∈ P_TM, R.LowerBound L₀` | part (1) | identical |
| `((∀ L ∈ P_TM, ¬ R.LowerBound L) ∧ R.LowerBound SAT_dense) ↔ R.Complete ∧ P_TM ≠ NP_TM` | part (2) | identical |

**Omitted consequences:** None.

**Closest literature and exact differences:** Relativization (Baker–Gill–Solovay 1975), natural proofs (Razborov–Rudich 1997), algebrization (Aaronson–Wigderson 2009) classify proof techniques; this theorem instead characterizes what a lower bound in a given representation implies. No equivalence with a published statement is claimed.

## Theorem (Both branches occur) — manuscript number 9 (label `thm:branches`)

**Repository classification preserved:** [U]

**Lean declaration** `PVNP.ResourceTransfer.tmRep` — `lean/PVNP/ResourceTransfer.lean`, line 149 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
def tmRep : Rep.{1} where
  Dev := TM × (ℕ → ℕ)
  Decides D L := D.1.Decides L D.2
  cost D := D.2
```

**Lean declaration** `PVNP.ResourceTransfer.tmRep_poly` — `lean/PVNP/ResourceTransfer.lean`, line 160 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem tmRep_poly : tmRep.Poly = P_TM
```

**Lean declaration** `PVNP.ResourceTransfer.rdevRep` — `lean/PVNP/ResourceTransfer.lean`, line 169 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
def rdevRep : Rep.{0} where
  Dev := PVNP.Eval.RDev
  Decides D L := D.Decides L
  cost _ _ := 0
```

**Lean declaration** `PVNP.ResourceTransfer.rdevRep_sound` — `lean/PVNP/ResourceTransfer.lean`, line 175 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem rdevRep_sound : rdevRep.Sound
```

**Lean declaration** `PVNP.ResourceTransfer.rdevRep_lowerBound` — `lean/PVNP/ResourceTransfer.lean`, line 181 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem rdevRep_lowerBound :
    SweepReg.Ev.firstBit ∈ P_TM ∧ rdevRep.LowerBound SweepReg.Ev.firstBit
```

| Lean hypothesis | Manuscript hypothesis | Comparison |
|---|---|---|
| none | none | identical |

| Lean conclusion | Manuscript conclusion | Comparison |
|---|---|---|
| `tmRep.Poly = P_TM` | Poly = P_TM | identical |
| `rdevRep.Sound` | sound | identical |
| `firstBit ∈ P_TM ∧ rdevRep.LowerBound firstBit` | same | identical |

**Omitted consequences:** `decides_mono` auxiliary.

**Closest literature and exact differences:** None specific.

## Theorem (Four-property programme and optimal cost) — manuscript number 10 (label `thm:four`)

**Repository classification preserved:** [E] (four_properties_iff, optimal_lowerBound_iff); [U] (optimal_class)

**Lean declaration** `PVNP.ResourceTransfer.P_ne_NP_of_complete_lowerBound` — `lean/PVNP/ResourceTransfer.lean`, line 263 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem P_ne_NP_of_complete_lowerBound {R : Rep.{u}} (hC : R.Complete)
    (hSAT : R.LowerBound SATV.SAT_dense) : P_TM ≠ NP_TM
```

**Lean declaration** `PVNP.ResourceTransfer.four_properties_iff` — `lean/PVNP/ResourceTransfer.lean`, line 270 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem four_properties_iff :
    (∃ R : Rep.{1}, R.Complete ∧ R.LowerBound SATV.SAT_dense) ↔ P_TM ≠ NP_TM
```

**Lean declaration** `PVNP.ResourceTransfer.optimal_class` — `lean/PVNP/ResourceTransfer.lean`, line 288 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem optimal_class {ι : Sort*} (R : ι → Rep.{u}) (hS : ∀ i, (R i).Sound)
    (hC : ∃ i, (R i).Complete) : (⋃ i, (R i).Poly) = P_TM
```

**Lean declaration** `PVNP.ResourceTransfer.optimal_lowerBound_iff` — `lean/PVNP/ResourceTransfer.lean`, line 298 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem optimal_lowerBound_iff {ι : Sort*} (R : ι → Rep.{u}) (hS : ∀ i, (R i).Sound)
    (hC : ∃ i, (R i).Complete) :
    (∀ i, (R i).LowerBound SATV.SAT_dense) ↔ P_TM ≠ NP_TM
```

| Lean hypothesis | Manuscript hypothesis | Comparison |
|---|---|---|
| `hS : ∀ i, (R i).Sound`, `hC : ∃ i, (R i).Complete` | family of sound representations with a complete member | identical |

| Lean conclusion | Manuscript conclusion | Comparison |
|---|---|---|
| `(∃ R : Rep.{1}, R.Complete ∧ R.LowerBound SAT_dense) ↔ P_TM ≠ NP_TM` | first sentence | identical up to the universe annotation (see preamble) |
| `(⋃ i, (R i).Poly) = P_TM` | optimal class | identical |
| `(∀ i, (R i).LowerBound SAT_dense) ↔ P_TM ≠ NP_TM` | optimal lower bound | identical |

**Omitted consequences:** None.

**Closest literature and exact differences:** Relativization (Baker–Gill–Solovay 1975), natural proofs (Razborov–Rudich 1997), algebrization (Aaronson–Wigderson 2009) classify proof techniques; this theorem instead characterizes what a lower bound in a given representation implies. No equivalence with a published statement is claimed.

## Theorem (Zero lattice cost and dimension) — manuscript number 11 (label `thm:lattice`)

**Repository classification preserved:** [U]; SAT_not_mem_WCCD_iff [E]

**Lean declaration** `PVNP.ResourceTransfer.OneBitDecider` — `lean/PVNP/ResourceTransfer.lean`, line 189 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
def OneBitDecider (W : UWCC) (L : Set (List Bool)) : Prop :=
  W.d = 1 ∧ W.r = 0 ∧ W.w = 1 ∧ (∀ n, W.Λ n = {0}) ∧
    ∀ x, ∃ b, W.dec x.length (W.cfg x 0) = some b ∧ (b = true ↔ x ∈ L)
```

**Lean declaration** `PVNP.ResourceTransfer.mem_P_TM_iff_oneBit` — `lean/PVNP/ResourceTransfer.lean`, line 196 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem mem_P_TM_iff_oneBit (L : Set (List Bool)) : L ∈ P_TM ↔ ∃ W, OneBitDecider W L
```

**Lean declaration** `PVNP.ResourceTransfer.lattice_zero_infinity` — `lean/PVNP/ResourceTransfer.lean`, line 212 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem lattice_zero_infinity (L : Set (List Bool)) :
    (∃ W, OneBitDecider W L) ∨ L ∉ P_disc
```

**Lean declaration** `PVNP.ResourceTransfer.P_stat` — `lean/PVNP/ResourceTransfer.lean`, line 219 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
def P_stat : Set (Set (List Bool)) :=
  {L | ∃ W : UWCC, ∀ x, ∃ b, W.dec x.length (W.cfg x 0) = some b ∧ (b = true ↔ x ∈ L)}
```

**Lean declaration** `PVNP.ResourceTransfer.P_stat_eq_P_disc` — `lean/PVNP/ResourceTransfer.lean`, line 224 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem P_stat_eq_P_disc : P_stat = P_disc
```

**Lean declaration** `PVNP.ResourceTransfer.P_stat_eq_P_TM` — `lean/PVNP/ResourceTransfer.lean`, line 235 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem P_stat_eq_P_TM : P_stat = P_TM
```

**Lean declaration** `PVNP.ResourceTransfer.dimension_invariance` — `lean/PVNP/ResourceTransfer.lean`, line 241 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem dimension_invariance (d d' : ℕ) : P_WCCD d = P_WCCD d'
```

**Lean declaration** `PVNP.ResourceTransfer.SAT_not_mem_WCCD_iff` — `lean/PVNP/ResourceTransfer.lean`, line 246 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem SAT_not_mem_WCCD_iff (d : ℕ) : SATV.SAT_dense ∉ P_WCCD d ↔ P_TM ≠ NP_TM
```

| Lean hypothesis | Manuscript hypothesis | Comparison |
|---|---|---|
| `L`, `d d'` | every L, d | identical |

| Lean conclusion | Manuscript conclusion | Comparison |
|---|---|---|
| `L ∈ P_TM ↔ ∃ W, OneBitDecider W L` with `W.d = 1 ∧ W.r = 0 ∧ W.w = 1 ∧ (∀ n, W.Λ n = {0}) ∧ ...` | part (1) | identical ("one-bit state codes" is `W.w = 1`) |
| `(∃ W, OneBitDecider W L) ∨ L ∉ P_disc` | second sentence of (1) | identical |
| `P_stat = P_TM` | part (2) | identical |
| `P_WCCD d = P_WCCD d'`; `SAT_dense ∉ P_WCCD d ↔ P_TM ≠ NP_TM` | part (3) | identical |

**Omitted consequences:** None.

**Closest literature and exact differences:** None specific.

## Theorem (Class dichotomy and its edges) — manuscript number 12 (label `thm:classes`)

**Repository classification preserved:** [U] (1),(3),(4); [E] (2)

**Lean declaration** `PVNP.ObstructionGraph.sat_not_mem_iff_of_eq` — `lean/PVNP/ObstructionGraph.lean`, line 46 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem sat_not_mem_iff_of_eq {C : Set (Set (List Bool))} (hC : C = P_TM) :
    SATV.SAT_dense ∉ C ↔ P_TM ≠ NP_TM
```

**Lean declaration** `PVNP.ObstructionGraph.class_dichotomy` — `lean/PVNP/ObstructionGraph.lean`, line 53 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem class_dichotomy (C : Set (Set (List Bool))) (hS : C ⊆ P_TM) :
    (C = P_TM ∧ (SATV.SAT_dense ∉ C ↔ P_TM ≠ NP_TM)) ∨
      ((∃ L₀ ∈ P_TM, L₀ ∉ C) ∧ ¬ LowerBoundFramework.Separating (· ∉ C))
```

**Lean declaration** `PVNP.ObstructionGraph.edge_complete_classes` — `lean/PVNP/ObstructionGraph.lean`, line 66 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem edge_complete_classes (d r : ℕ) (hr : 1 ≤ r) (L κ β γ τ : ℝ) :
    (SATV.SAT_dense ∉ P_WCC ↔ P_TM ≠ NP_TM) ∧
    (SATV.SAT_dense ∉ PartIIUniform.P_disc ↔ P_TM ≠ NP_TM) ∧
    (SATV.SAT_dense ∉ P_stat ↔ P_TM ≠ NP_TM) ∧
    (SATV.SAT_dense ∉ P_WCCD d ↔ P_TM ≠ NP_TM) ∧
    (SATV.SAT_dense ∉ P_WCCR r ↔ P_TM ≠ NP_TM) ∧
    (SATV.SAT_dense ∉ PhysicalTMEmbedding.P_ctrl L κ β γ τ ↔ P_TM ≠ NP_TM) ∧
    (SATV.SAT_dense ∉ PhysicalAudit.PhysConst κ β γ PhysicalAudit.polyEnc ↔ P_TM ≠ NP_TM) ∧
    (SATV.SAT_dense ∉ P_curvRail ↔ P_TM ≠ NP_TM)
```

**Lean declaration** `PVNP.ObstructionGraph.edge_restricted` — `lean/PVNP/ObstructionGraph.lean`, line 84 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem edge_restricted :
    (∃ L₀ ∈ P_TM, L₀ ∉ {Lang | ∃ D : PVNP.Eval.RDev, D.Decides Lang}) ∧
      ¬ LowerBoundFramework.Separating (· ∉ {Lang | ∃ D : PVNP.Eval.RDev, D.Decides Lang})
```

**Lean declaration** `PVNP.ObstructionGraph.uncharged_encoder_unsound` — `lean/PVNP/ObstructionGraph.lean`, line 100 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem uncharged_encoder_unsound : ¬ P_WCC_enc Set.univ ⊆ P_TM
```

| Lean hypothesis | Manuscript hypothesis | Comparison |
|---|---|---|
| `hS : C ⊆ P_TM` | C ⊆ P_TM | identical |
| `d r : ℕ`, `hr : 1 ≤ r`, `L κ β γ τ : ℝ` | d, r ≥ 1, real parameters | identical |

| Lean conclusion | Manuscript conclusion | Comparison |
|---|---|---|
| `(C = P_TM ∧ (SAT_dense ∉ C ↔ P_TM ≠ NP_TM)) ∨ ((∃ L₀ ∈ P_TM, L₀ ∉ C) ∧ ¬ Separating (· ∉ C))` | part (1) | identical |
| eight conjuncts `SAT_dense ∉ X ↔ P_TM ≠ NP_TM` | part (2), eight named classes | identical |
| `(∃ L₀ ∈ P_TM, L₀ ∉ {Lang | ∃ D : RDev, D.Decides Lang}) ∧ ¬ Separating (...)` | part (3) | identical |
| `¬ P_WCC_enc Set.univ ⊆ P_TM` | part (4) | identical |

**Omitted consequences:** None.

**Closest literature and exact differences:** Relativization (Baker–Gill–Solovay 1975), natural proofs (Razborov–Rudich 1997), algebrization (Aaronson–Wigderson 2009) classify proof techniques; this theorem instead characterizes what a lower bound in a given representation implies. No equivalence with a published statement is claimed.

## Theorem (Mesh separator bound) — manuscript number 13 (label `thm:mesh`)

**Repository classification preserved:** [U]

**Lean declaration** `PVNP.ExpanderInterface.sep` — `lean/PVNP/ExpanderInterfaceBarrier.lean`, line 43 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
noncomputable def sep (L : ℝ) (ψ : ℝ × ℝ → ℂ) : ℝ≥0∞ :=
  μH[1] (toE '' (frontier (region ψ) ∩ box L))
```

**Lean declaration** `PVNP.ExpanderInterface.ExpanderGrowth` — `lean/PVNP/ExpanderInterfaceBarrier.lean`, line 49 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
def ExpanderGrowth {Dev : Type*} (Decides : Dev → Set (List Bool) → Prop) (side : Dev → ℕ → ℝ)
    (traj : Dev → List Bool → ℝ → ℝ × ℝ → ℂ) (Lang : Set (List Bool)) : Prop :=
  ∃ c₀ > 0, ∃ γ > 0, ∀ D, Decides D Lang → ∀ N : ℕ, ∃ x : List Bool, N ≤ x.length ∧
    ∃ t : ℝ, ENNReal.ofReal (c₀ * 2 ^ (γ * x.length)) ≤ sep (side D x.length) (traj D x t)
```

**Lean declaration** `PVNP.GeometricConfinement.CellConst` — `lean/PVNP/GeometricConfinement.lean`, line 82 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
def CellConst (h : ℝ) (ψ : ℝ × ℝ → ℂ) : Prop :=
  ∀ i j : ℤ, ∀ p ∈ cell h i j, ∀ q ∈ cell h i j, (0 < (ψ p).re ↔ 0 < (ψ q).re)
```

**Lean declaration** `PVNP.GeometricConfinement.frontier_subset_grid` — `lean/PVNP/GeometricConfinement.lean`, line 101 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem frontier_subset_grid {h : ℝ} (hh : 0 < h) {ψ : ℝ × ℝ → ℂ} (hψ : CellConst h ψ) :
    frontier (region ψ) ⊆ grid h
```

**Lean declaration** `PVNP.GeometricConfinement.sep_le_mesh` — `lean/PVNP/GeometricConfinement.lean`, line 161 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem sep_le_mesh {h : ℝ} (hh : 0 < h) (L : ℝ) {ψ : ℝ × ℝ → ℂ} (hψ : CellConst h ψ) :
    sep L ψ ≤ 2 * ((⌊L / h⌋₊ + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal L
```

**Lean declaration** `PVNP.GeometricConfinement.sep_le_mesh_real` — `lean/PVNP/GeometricConfinement.lean`, line 166 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem sep_le_mesh_real {h : ℝ} (hh : 0 < h) (L : ℝ) {ψ : ℝ × ℝ → ℂ} (hψ : CellConst h ψ) :
    sep L ψ ≤ ENNReal.ofReal (2 * ((⌊L / h⌋₊ : ℝ) + 1) * L)
```

| Lean hypothesis | Manuscript hypothesis | Comparison |
|---|---|---|
| `hh : 0 < h` | h > 0 | identical |
| `hψ : CellConst h ψ` | ψ cell-constant with spacing h | identical |
| `L : ℝ` | box side L | identical |

| Lean conclusion | Manuscript conclusion | Comparison |
|---|---|---|
| `sep L ψ ≤ 2 * ((⌊L / h⌋₊ + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal L` | sep(L,ψ) ≤ 2(⌊L/h⌋+1)L | identical (for L ≥ 0; for L < 0 both sides are 0 in ENNReal, matching `ofReal`) |
| `sep L ψ ≤ ENNReal.ofReal (2 * ((⌊L / h⌋₊ : ℝ) + 1) * L)` | real form | identical |

**Omitted consequences:** Grid lemmas (`hausdorff_hsegment`, `grid_inter_box`, `hausdorff_gridSegs`, ...) are auxiliary. The bandlimited (trigonometric-polynomial) variant is in `phase-xxxv-unified-obstruction.md` and is NOT formalized; the manuscript does not state it.

**Closest literature and exact differences:** Hausdorff-measure bound for unions of segments; none specific.

## Theorem (Vacuity principle) — manuscript number 14 (label `thm:vacuity`)

**Repository classification preserved:** [U]

**Lean declaration** `PVNP.GeometricConfinement.growth_iff_of_poly_bound` — `lean/PVNP/GeometricConfinement.lean`, line 179 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem growth_iff_of_poly_bound {Dev : Type*} (Decides : Dev → Set (List Bool) → Prop)
    (side : Dev → ℕ → ℝ) (traj : Dev → List Bool → ℝ → ℝ × ℝ → ℂ) (Lang : Set (List Bool))
    (hb : ∀ D, Decides D Lang → ∃ q : Polynomial ℕ, ∀ x t,
      sep (side D x.length) (traj D x t) ≤ ENNReal.ofReal ((q.eval x.length : ℕ) : ℝ)) :
    ExpanderGrowth Decides side traj Lang ↔ ¬ ∃ D, Decides D Lang
```

**Lean declaration** `PVNP.GeometricConfinement.ExpanderGrowthReal` — `lean/PVNP/GeometricConfinement.lean`, line 248 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
def ExpanderGrowthReal {Dev : Type*} (Decides : Dev → Set (List Bool) → Prop)
    (side : Dev → ℕ → ℝ) (traj : Dev → List Bool → ℝ → ℝ × ℝ → ℂ) (Lang : Set (List Bool)) :
    Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ γ : ℝ, 0 < γ ∧ ∀ D, Decides D Lang → ∀ N : ℕ, ∃ x : List Bool,
    N ≤ x.length ∧ ∃ t : ℝ,
      ENNReal.ofReal (c₀ * (2 : ℝ) ^ (γ * x.length)) ≤ sep (side D x.length) (traj D x t)
```

**Lean declaration** `PVNP.GeometricConfinement.expanderGrowth_toReal` — `lean/PVNP/GeometricConfinement.lean`, line 255 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem expanderGrowth_toReal {Dev : Type*} {Decides : Dev → Set (List Bool) → Prop}
    {side : Dev → ℕ → ℝ} {traj : Dev → List Bool → ℝ → ℝ × ℝ → ℂ} {Lang : Set (List Bool)}
    (h : ExpanderGrowth Decides side traj Lang) : ExpanderGrowthReal Decides side traj Lang
```

**Lean declaration** `PVNP.GeometricConfinement.growthReal_iff_of_poly_bound` — `lean/PVNP/GeometricConfinement.lean`, line 265 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem growthReal_iff_of_poly_bound {Dev : Type*} (Decides : Dev → Set (List Bool) → Prop)
    (side : Dev → ℕ → ℝ) (traj : Dev → List Bool → ℝ → ℝ × ℝ → ℂ) (Lang : Set (List Bool))
    (hb : ∀ D, Decides D Lang → ∃ q : Polynomial ℕ, ∀ x t,
      sep (side D x.length) (traj D x t) ≤ ENNReal.ofReal ((q.eval x.length : ℕ) : ℝ)) :
    ExpanderGrowthReal Decides side traj Lang ↔ ¬ ∃ D, Decides D Lang
```

**Lean declaration** `PVNP.GeometricConfinement.mesh_bound_arith` — `lean/PVNP/GeometricConfinement.lean`, line 197 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem mesh_bound_arith {s m Q : ℝ} (hm : 0 < m) (hs : s ≤ Q) (hinv : m⁻¹ ≤ Q) :
    2 * ((⌊s / m⌋₊ : ℝ) + 1) * s ≤ 2 * (Q * Q + 1) * Q
```

**Lean declaration** `PVNP.GeometricConfinement.mesh_poly_bound` — `lean/PVNP/GeometricConfinement.lean`, line 214 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem mesh_poly_bound {Dev : Type*} (Decides : Dev → Set (List Bool) → Prop)
    (side : Dev → ℕ → ℝ) (traj : Dev → List Bool → ℝ → ℝ × ℝ → ℂ) (mesh : Dev → ℕ → ℝ)
    (Lang : Set (List Bool))
    (hmesh : ∀ D, Decides D Lang → ∃ q : Polynomial ℕ, ∀ n,
      0 < mesh D n ∧ side D n ≤ q.eval n ∧ (mesh D n)⁻¹ ≤ q.eval n)
    (hcell : ∀ D, Decides D Lang → ∀ x t, CellConst (mesh D x.length) (traj D x t)) :
    ∀ D, Decides D Lang → ∃ q : Polynomial ℕ, ∀ x t,
      sep (side D x.length) (traj D x t) ≤ ENNReal.ofReal ((q.eval x.length : ℕ) : ℝ)
```

**Lean declaration** `PVNP.GeometricConfinement.meshGrowth_iff` — `lean/PVNP/GeometricConfinement.lean`, line 235 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem meshGrowth_iff {Dev : Type*} (Decides : Dev → Set (List Bool) → Prop)
    (side : Dev → ℕ → ℝ) (traj : Dev → List Bool → ℝ → ℝ × ℝ → ℂ) (mesh : Dev → ℕ → ℝ)
    (Lang : Set (List Bool))
    (hmesh : ∀ D, Decides D Lang → ∃ q : Polynomial ℕ, ∀ n,
      0 < mesh D n ∧ side D n ≤ q.eval n ∧ (mesh D n)⁻¹ ≤ q.eval n)
    (hcell : ∀ D, Decides D Lang → ∀ x t, CellConst (mesh D x.length) (traj D x t)) :
    ExpanderGrowth Decides side traj Lang ↔ ¬ ∃ D, Decides D Lang
```

**Lean declaration** `PVNP.GeometricConfinement.meshGrowthReal_iff` — `lean/PVNP/GeometricConfinement.lean`, line 282 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem meshGrowthReal_iff {Dev : Type*} (Decides : Dev → Set (List Bool) → Prop)
    (side : Dev → ℕ → ℝ) (traj : Dev → List Bool → ℝ → ℝ × ℝ → ℂ) (mesh : Dev → ℕ → ℝ)
    (Lang : Set (List Bool))
    (hmesh : ∀ D, Decides D Lang → ∃ q : Polynomial ℕ, ∀ n,
      0 < mesh D n ∧ side D n ≤ q.eval n ∧ (mesh D n)⁻¹ ≤ q.eval n)
    (hcell : ∀ D, Decides D Lang → ∀ x t, CellConst (mesh D x.length) (traj D x t)) :
    ExpanderGrowthReal Decides side traj Lang ↔ ¬ ∃ D, Decides D Lang
```

| Lean hypothesis | Manuscript hypothesis | Comparison |
|---|---|---|
| `hb : ∀ D, Decides D Lang → ∃ q : Polynomial ℕ, ∀ x t, sep (...) ≤ ENNReal.ofReal (q.eval x.length)` | polynomial interface bound for every decider | identical |
| `hmesh : ∀ D, Decides D Lang → ∃ q, ∀ n, 0 < mesh D n ∧ side D n ≤ q.eval n ∧ (mesh D n)⁻¹ ≤ q.eval n`; `hcell` | polynomial side and inverse spacing; cell-constant fields | identical |

| Lean conclusion | Manuscript conclusion | Comparison |
|---|---|---|
| `ExpanderGrowth ... ↔ ¬ ∃ D, Decides D Lang` (and `ExpanderGrowthReal`) | Growth ⇔ no decider, both forms | identical |
| `expanderGrowth_toReal` | frozen form implies published form | identical |

**Omitted consequences:** None.

**Closest literature and exact differences:** None specific.

## Theorem (Edges and non-vacuity) — manuscript number 15 (label `thm:meshedges`)

**Repository classification preserved:** [R] (charged constant class)

**Lean declaration** `PVNP.ExpanderInterface.ConstDecides` — `lean/PVNP/ExpanderInterfaceBarrier.lean`, line 98 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
def ConstDecides (κ β γ : ℝ) (A : List Bool → ℂ) (Lang : Set (List Bool)) : Prop :=
  A ∈ polyEnc ∧ ∀ x, ‖A x‖ ≤ 1 ∧ ∀ t : ℝ, (1 / 2 < readout κ β γ (A x) t ↔ x ∈ Lang)
```

**Lean declaration** `PVNP.ExpanderInterface.constTraj` — `lean/PVNP/ExpanderInterfaceBarrier.lean`, line 102 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
noncomputable def constTraj (κ β γ : ℝ) (A : List Bool → ℂ) (x : List Bool) (t : ℝ) :
    ℝ × ℝ → ℂ :=
  field κ β γ (A x) t
```

**Lean declaration** `PVNP.GeometricConfinement.cellConst_constTraj` — `lean/PVNP/GeometricConfinement.lean`, line 295 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem cellConst_constTraj (κ β γ : ℝ) (A : List Bool → ℂ) (h : ℝ) (x : List Bool) (t : ℝ) :
    CellConst h (constTraj κ β γ A x t)
```

**Lean declaration** `PVNP.GeometricConfinement.expanderGrowth_const_iff_vacuity` — `lean/PVNP/GeometricConfinement.lean`, line 301 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem expanderGrowth_const_iff_vacuity (κ β γ : ℝ) (Lang : Set (List Bool)) :
    ExpanderGrowth (ConstDecides κ β γ) (fun _ _ => 1) (constTraj κ β γ) Lang ↔ Lang ∉ P_TM
```

**Lean declaration** `PVNP.GeometricConfinement.expanderGrowthT_iff_vacuity` — `lean/PVNP/GeometricConfinement.lean`, line 311 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem expanderGrowthT_iff_vacuity (κ β γ : ℝ) (T : ℕ → ℕ) (Lang : Set (List Bool)) :
    ExpanderGrowth (InterfaceScope.ConstDecidesT κ β γ T) (fun _ _ => 1) (constTraj κ β γ) Lang ↔
      ¬ ∃ M : TM, M.Decides Lang T
```

**Lean declaration** `PVNP.GeometricConfinement.expanderGrowth_SAT_exhaustive_false_vacuity` — `lean/PVNP/GeometricConfinement.lean`, line 321 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem expanderGrowth_SAT_exhaustive_false_vacuity (κ β γ : ℝ) :
    ¬ ExpanderGrowth (InterfaceScope.ConstDecidesT κ β γ ControlledSAT.Tsat) (fun _ _ => 1)
      (constTraj κ β γ) SATV.SAT_dense
```

**Lean declaration** `PVNP.GeometricConfinement.mesh_class_decides_PARITY` — `lean/PVNP/GeometricConfinement.lean`, line 328 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem mesh_class_decides_PARITY (κ β γ : ℝ) :
    ConstDecides κ β γ (indicatorAmp CubeInterface.PARITY) CubeInterface.PARITY ∧
      ∀ x t, CellConst 1 (constTraj κ β γ (indicatorAmp CubeInterface.PARITY) x t)
```

**Lean declaration** `PVNP.ObstructionGraph.edge_interface` — `lean/PVNP/ObstructionGraph.lean`, line 108 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem edge_interface (κ β γ : ℝ) (Lang : Set (List Bool)) (T : ℕ → ℕ) :
    (ExpanderInterface.ExpanderGrowth (ExpanderInterface.ConstDecides κ β γ) (fun _ _ => 1)
      (ExpanderInterface.constTraj κ β γ) Lang ↔ Lang ∉ P_TM) ∧
    (ExpanderInterface.ExpanderGrowth (InterfaceScope.ConstDecidesT κ β γ T) (fun _ _ => 1)
      (ExpanderInterface.constTraj κ β γ) Lang ↔ ¬ ∃ M : TM, M.Decides Lang T) ∧
    ¬ ExpanderInterface.ExpanderGrowth (InterfaceScope.ConstDecidesT κ β γ ControlledSAT.Tsat)
      (fun _ _ => 1) (ExpanderInterface.constTraj κ β γ) SATV.SAT_dense
```

| Lean hypothesis | Manuscript hypothesis | Comparison |
|---|---|---|
| `κ β γ : ℝ`, `Lang`, `T : ℕ → ℕ` | parameters, language, temporal charge | identical |

| Lean conclusion | Manuscript conclusion | Comparison |
|---|---|---|
| `ExpanderGrowth (ConstDecides κ β γ) (fun _ _ => 1) (constTraj κ β γ) Lang ↔ Lang ∉ P_TM` | first | identical |
| `... ConstDecidesT κ β γ T ... ↔ ¬ ∃ M : TM, M.Decides Lang T` | second | identical |
| `¬ ExpanderGrowth (... ControlledSAT.Tsat ...) SAT_dense` | third | identical |
| `ConstDecides κ β γ (indicatorAmp PARITY) PARITY ∧ ∀ x t, CellConst 1 (...)` | non-vacuity | identical |

**Omitted consequences:** None.

**Closest literature and exact differences:** None specific.

## Theorem (Maximality, duality, largeness, non-usefulness) — manuscript number 16 (label `thm:cube`)

**Repository classification preserved:** [U]; PARITY_interface exact; directed_add_twist identity (Phase XXXIV §3.2)

**Lean declaration** `PVNP.CubeInterface.PARITY` — `lean/PVNP/CubeInterface.lean`, line 56 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad` (Phase XXXIV, PR 147)):

```lean
def PARITY : Set (List Bool) := {x | par x = true}
```

**Lean declaration** `PVNP.CubeInterface.PARITY_mem_P_TM` — `lean/PVNP/CubeInterface.lean`, line 110 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad` (Phase XXXIV, PR 147)):

```lean
theorem PARITY_mem_P_TM : PARITY ∈ P_TM
```

**Lean declaration** `PVNP.CubeInterface.PARITY_mem_Ppoly` — `lean/PVNP/CubeInterface.lean`, line 173 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad` (Phase XXXIV, PR 147)):

```lean
theorem PARITY_mem_Ppoly : PARITY ∈ PVNP.Circuits.Ppoly
```

**Lean declaration** `PVNP.CubeInterface.PARITY_no_threshold` — `lean/PVNP/CubeInterface.lean`, line 200 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad` (Phase XXXIV, PR 147)):

```lean
theorem PARITY_no_threshold (n : ℕ) {k : ℕ} (hk : k < n) {g : (Fin n → Bool) → ℝ}
    (hg : OrderLE k g) (θ : ℝ) : ¬ ∀ z : Fin n → Bool, (List.ofFn z ∈ PARITY ↔ θ < g z)
```

**Lean declaration** `PVNP.CubeInterface.directed_add_twist` — `lean/PVNP/CubeInterface.lean`, line 292 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad` (Phase XXXIV, PR 147)):

```lean
theorem directed_add_twist {n : ℕ} (f : BF n) :
    directedBoundaryCount f + directedBoundaryCount (twist f) = n * 2 ^ n
```

**Lean declaration** `PVNP.CubeInterface.BigInterface` — `lean/PVNP/CubeInterface.lean`, line 299 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad` (Phase XXXIV, PR 147)):

```lean
def BigInterface : ∀ n, Set (BF n) := fun n => {f | 2 ^ n ≤ directedBoundaryCount f}
```

**Lean declaration** `PVNP.CubeInterface.bigInterface_large` — `lean/PVNP/CubeInterface.lean`, line 303 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad` (Phase XXXIV, PR 147)):

```lean
theorem bigInterface_large (n : ℕ) (hn : 2 ≤ n) :
    2 ^ (2 ^ n) ≤ 2 ^ (1 * n) * count BigInterface n
```

**Lean declaration** `PVNP.CubeInterface.bigInterface_not_useful` — `lean/PVNP/CubeInterface.lean`, line 336 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad` (Phase XXXIV, PR 147)):

```lean
theorem bigInterface_not_useful : ¬ UsefulPpoly BigInterface
```

**Lean declaration** `PVNP.CubeInterface.OrderAtLeast` — `lean/PVNP/CubeInterface.lean`, line 233 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad` (Phase XXXIV, PR 147)):

```lean
def OrderAtLeast (d : ℕ → ℕ) : ∀ n, Set (BF n) := fun n =>
  {f | ∀ k < d n, ∀ g : (Fin n → Bool) → ℝ, OrderLE k g → ∀ θ : ℝ, ¬ ∀ x, (f x = true ↔ θ < g x)}
```

**Lean declaration** `PVNP.CubeInterface.orderAtLeast_not_useful` — `lean/PVNP/CubeInterface.lean`, line 246 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad` (Phase XXXIV, PR 147)):

```lean
theorem orderAtLeast_not_useful (d : ℕ → ℕ) (hd : ∀ n, d n ≤ n) :
    ¬ UsefulPpoly (OrderAtLeast d)
```

**Lean declaration** `PVNP.CubeInterface.order_lower_bound_in_P` — `lean/PVNP/CubeInterface.lean`, line 253 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad` (Phase XXXIV, PR 147)):

```lean
theorem order_lower_bound_in_P : ∃ L ∈ P_TM, ∀ n k, k < n → ∀ g : (Fin n → Bool) → ℝ,
    OrderLE k g → ∀ θ : ℝ, ¬ ∀ z : Fin n → Bool, (List.ofFn z ∈ L ↔ θ < g z)
```

| Lean hypothesis | Manuscript hypothesis | Comparison |
|---|---|---|
| `hn : 2 ≤ n` (largeness) | n ≥ 2 | identical |
| `hd : ∀ n, d n ≤ n` | d(n) ≤ n | identical |

| Lean conclusion | Manuscript conclusion | Comparison |
|---|---|---|
| `PARITY ∈ P_TM`; `PARITY ∈ Ppoly` | part (1); used in (4) | identical |
| `directedBoundaryCount f + directedBoundaryCount (twist f) = n * 2 ^ n` | part (2) | identical (`twist f = f ⊕ PARITY_n`) |
| `2 ^ (2 ^ n) ≤ 2 ^ (1 * n) * count BigInterface n` | part (3) | identical; "at least half" is what the proof shows (Phase XXXIV doc) |
| `¬ UsefulPpoly BigInterface`; `¬ UsefulPpoly (OrderAtLeast d)` | part (4) | identical |
| `∃ L ∈ P_TM, ∀ n k, k < n → ∀ g, OrderLE k g → ∀ θ, ¬ ∀ z, (...)` | part (4), last clause | identical |

**Omitted consequences:** Register-program lemmas (`par_of_val_eq_zero`, `bitv_xor_spr`, `run_parBody`) are auxiliary to `PARITY_mem_P_TM`.

**Closest literature and exact differences:** Razborov–Rudich (1997) usefulness (definition matches `UsefulPpoly`); O'Donnell (2014) total influence; Minsky–Papert parity order.

## Theorem (Decider-independent reading of I-32) — manuscript number 17 (label `thm:cubegrowth`)

**Repository classification preserved:** [U]

**Lean declaration** `PVNP.CubeInterface.CubeGrowth` — `lean/PVNP/CubeInterface.lean`, line 345 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad` (Phase XXXIV, PR 147)):

```lean
def CubeGrowth (L : Set (List Bool)) : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ γ : ℝ, 0 < γ ∧ ∀ N : ℕ, ∃ n ≥ N,
    c₀ * (2 : ℝ) ^ (γ * n) ≤ (directedBoundaryCount (NaturalProofs.slice L n) : ℝ)
```

**Lean declaration** `PVNP.CubeInterface.wordOf` — `lean/PVNP/CubeInterface.lean`, line 356 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad` (Phase XXXIV, PR 147)):

```lean
def wordOf (qs : List Bool) : List Bool := qs.flatMap fun q => [true, q, true]
```

**Lean declaration** `PVNP.CubeInterface.wordOf_mem` — `lean/PVNP/CubeInterface.lean`, line 387 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad` (Phase XXXIV, PR 147)):

```lean
theorem wordOf_mem (q : Bool) (qs : List Bool) : wordOf (q :: qs) ∈ SAT_dense
```

**Lean declaration** `PVNP.CubeInterface.not_mem_empty_clause` — `lean/PVNP/CubeInterface.lean`, line 391 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad` (Phase XXXIV, PR 147)):

```lean
theorem not_mem_empty_clause (rest : List Bool) : false :: false :: true :: rest ∉ SAT_dense
```

**Lean declaration** `PVNP.CubeInterface.SAT_dense_directional` — `lean/PVNP/CubeInterface.lean`, line 429 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad` (Phase XXXIV, PR 147)):

```lean
theorem SAT_dense_directional (k : ℕ) :
    2 ^ k ≤ directionalBoundaryCount (NaturalProofs.slice PVNP.Discrete.SATV.SAT_dense (3 * (k + 1)))
      ⟨0, by omega⟩
```

**Lean declaration** `PVNP.CubeInterface.cubeGrowth_SAT_dense` — `lean/PVNP/CubeInterface.lean`, line 451 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad` (Phase XXXIV, PR 147)):

```lean
theorem cubeGrowth_SAT_dense : CubeGrowth PVNP.Discrete.SATV.SAT_dense
```

**Lean declaration** `PVNP.CubeInterface.cubeGrowth_PARITY` — `lean/PVNP/CubeInterface.lean`, line 349 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad` (Phase XXXIV, PR 147)):

```lean
theorem cubeGrowth_PARITY : CubeGrowth PARITY
```

**Lean declaration** `PVNP.CubeInterface.cubeGrowth_not_separating` — `lean/PVNP/CubeInterface.lean`, line 471 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad` (Phase XXXIV, PR 147)):

```lean
theorem cubeGrowth_not_separating : ∃ L ∈ P_TM, CubeGrowth L
```

| Lean hypothesis | Manuscript hypothesis | Comparison |
|---|---|---|
| `k : ℕ` | k | identical |

| Lean conclusion | Manuscript conclusion | Comparison |
|---|---|---|
| `2 ^ k ≤ directionalBoundaryCount (slice SAT_dense (3 * (k + 1))) ⟨0, _⟩` | the 2^k points in the proof | identical |
| `CubeGrowth SAT_dense` (c₀ = 1/2, γ = 1/3) | same constants | identical |
| `CubeGrowth PARITY`; `∃ L ∈ P_TM, CubeGrowth L` | same | identical |

**Omitted consequences:** `wordOf_*`, `cubePt` lemmas auxiliary.

**Closest literature and exact differences:** None specific.

## Theorem (Sweep theorem) — manuscript number 18 (label `thm:sweep`)

**Repository classification preserved:** [U]

**Lean declaration** `PVNP.LocalityBarrier.CheckSystem` — `lean/PVNP/LocalityBarrier.lean`, line 48 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
structure CheckSystem (V ι : Type*) where
  supp : ι → Finset V
  check : ι → (V → Bool) → Bool
  isLocal : ∀ c x y, (∀ v ∈ supp c, x v = y v) → check c x = check c y
```

**Lean declaration** `PVNP.LocalityBarrier.CheckSystem.energy` — `lean/PVNP/LocalityBarrier.lean`, line 60 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
def energy (x : V → Bool) : ℕ := (univ.filter fun c => S.check c x = false).card
```

**Lean declaration** `PVNP.LocalityBarrier.CheckSystem.IsCodeword` — `lean/PVNP/LocalityBarrier.lean`, line 63 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
def IsCodeword (x : V → Bool) : Prop := ∀ c, S.check c x = true
```

**Lean declaration** `PVNP.LocalityBarrier.energy_hybrid_le` — `lean/PVNP/LocalityBarrier.lean`, line 94 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem energy_hybrid_le (S : CheckSystem V ι) (π : V → ℕ) (r q w : ℕ)
    (hspread : ∀ c, ∀ u ∈ S.supp c, ∀ v ∈ S.supp c, π v ≤ π u + r)
    (hdeg : ∀ v, (univ.filter fun c => v ∈ S.supp c).card ≤ q)
    (hslab : ∀ s, (univ.filter fun v => π v = s).card ≤ w)
    {a b : V → Bool} (ha : S.IsCodeword a) (hb : S.IsCodeword b)
    {A : Finset V} {s : ℕ} (hlow : ∀ v, π v < s → v ∈ A) (hhigh : ∀ v ∈ A, π v ≤ s) :
    S.energy (hybrid a b A) ≤ (r + 1) * w * q
```

**Lean declaration** `PVNP.LocalityBarrier.barrier_path` — `lean/PVNP/LocalityBarrier.lean`, line 218 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem barrier_path (S : CheckSystem V ι) (π : V → ℕ) (r q w : ℕ)
    (hspread : ∀ c, ∀ u ∈ S.supp c, ∀ v ∈ S.supp c, π v ≤ π u + r)
    (hdeg : ∀ v, (univ.filter fun c => v ∈ S.supp c).card ≤ q)
    (hslab : ∀ s, (univ.filter fun v => π v = s).card ≤ w)
    {a b : V → Bool} (ha : S.IsCodeword a) (hb : S.IsCodeword b) :
    ∃ (m : ℕ) (x : ℕ → V → Bool), x 0 = a ∧ x m = b ∧
      (∀ k < m, ∃ v, ∀ u, u ≠ v → x k u = x (k + 1) u) ∧
      ∀ k, S.energy (x k) ≤ (r + 1) * w * q
```

**Lean declaration** `PVNP.LocalityBarrier.grid_slab_card` — `lean/PVNP/LocalityBarrier.lean`, line 246 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem grid_slab_card (D L s : ℕ) :
    (univ.filter fun v : Fin (D + 1) → Fin L => (v 0 : ℕ) = s).card ≤ L ^ D
```

**Lean declaration** `PVNP.LocalityBarrier.grid_barrier` — `lean/PVNP/LocalityBarrier.lean`, line 272 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem grid_barrier {D L : ℕ} {ι : Type*} [Fintype ι] (S : CheckSystem (Fin (D + 1) → Fin L) ι)
    (r q : ℕ) (hspread : ∀ c, ∀ u ∈ S.supp c, ∀ v ∈ S.supp c, (v 0 : ℕ) ≤ (u 0 : ℕ) + r)
    (hdeg : ∀ v, (univ.filter fun c => v ∈ S.supp c).card ≤ q)
    {a b : (Fin (D + 1) → Fin L) → Bool} (ha : S.IsCodeword a) (hb : S.IsCodeword b) :
    ∃ (m : ℕ) (x : ℕ → (Fin (D + 1) → Fin L) → Bool), x 0 = a ∧ x m = b ∧
      (∀ k < m, ∃ v, ∀ u, u ≠ v → x k u = x (k + 1) u) ∧
      ∀ k, S.energy (x k) ≤ (r + 1) * L ^ D * q
```

**Lean declaration** `PVNP.LocalityBarrier.grid_slab_pow` — `lean/PVNP/LocalityBarrier.lean`, line 283 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem grid_slab_pow (D L : ℕ) : (L ^ D) ^ (D + 1) = (L ^ (D + 1)) ^ D
```

| Lean hypothesis | Manuscript hypothesis | Comparison |
|---|---|---|
| `hspread : ∀ c, ∀ u ∈ S.supp c, ∀ v ∈ S.supp c, π v ≤ π u + r` | π-spread ≤ r | identical |
| `hdeg : ∀ v, (univ.filter fun c => v ∈ S.supp c).card ≤ q` | degree ≤ q | identical |
| `hslab : ∀ s, (univ.filter fun v => π v = s).card ≤ w` | slab size ≤ w | identical |
| `ha : S.IsCodeword a`, `hb : S.IsCodeword b` | a, b codewords | identical |

| Lean conclusion | Manuscript conclusion | Comparison |
|---|---|---|
| `∃ m x, x 0 = a ∧ x m = b ∧ (∀ k < m, ∃ v, ∀ u, u ≠ v → x k u = x (k + 1) u) ∧ ∀ k, S.energy (x k) ≤ (r + 1) * w * q` | path of single flips with energy ≤ (r+1)wq | identical (a step may also leave x unchanged, as in Lean) |
| grid: `... ≤ (r + 1) * L ^ D * q` | (r+1)qL^D | identical |
| `(L ^ D) ^ (D + 1) = (L ^ (D + 1)) ^ D` | L^D = n^{D/(D+1)} | identical |

**Omitted consequences:** Sweep-order lemmas auxiliary.

**Closest literature and exact differences:** Energy barriers of local codes (e.g. Bravyi–Terhal 2009, quantum stabilizer setting). No equivalence with a published statement is claimed.

## Theorem (Non-local contrast) — manuscript number 19 (label `thm:complete`)

**Repository classification preserved:** [U]

**Lean declaration** `PVNP.LocalityBarrier.completeCode` — `lean/PVNP/LocalityBarrier.lean`, line 290 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
def completeCode (n : ℕ) : CheckSystem (Fin n) (Fin n × Fin n) where
  supp p := {p.1, p.2}
  check p x := x p.1 == x p.2
  isLocal p x y h := by
    rw [h p.1 (by simp), h p.2 (by simp)]
```

**Lean declaration** `PVNP.LocalityBarrier.complete_barrier` — `lean/PVNP/LocalityBarrier.lean`, line 338 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem complete_barrier (n m : ℕ) (x : ℕ → Fin n → Bool) (h0 : x 0 = fun _ => false)
    (hm : x m = fun _ => true) (hstep : ∀ k < m, ∃ v, ∀ u, u ≠ v → x k u = x (k + 1) u) :
    ∃ k ≤ m, n / 2 * (n - n / 2) ≤ (completeCode n).energy (x k)
```

**Lean declaration** `PVNP.LocalityBarrier.completeCode_spread` — `lean/PVNP/LocalityBarrier.lean`, line 366 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem completeCode_spread (n : ℕ) :
    ∀ c, ∀ u ∈ (completeCode n).supp c, ∀ v ∈ (completeCode n).supp c,
      (v : ℕ) ≤ (u : ℕ) + (n - 1)
```

**Lean declaration** `PVNP.LocalityBarrier.completeCode_witness` — `lean/PVNP/LocalityBarrier.lean`, line 375 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem completeCode_witness (n : ℕ) (hn : 1 ≤ n) :
    (completeCode n).IsCodeword (fun _ => false) ∧ (completeCode n).IsCodeword (fun _ => true) ∧
      (fun _ : Fin n => false) ≠ fun _ => true
```

| Lean hypothesis | Manuscript hypothesis | Comparison |
|---|---|---|
| `h0 : x 0 = fun _ => false`, `hm : x m = fun _ => true`, single-flip steps | path from all-false to all-true | identical |
| `hn : 1 ≤ n` (witness) | n ≥ 1 | identical |

| Lean conclusion | Manuscript conclusion | Comparison |
|---|---|---|
| `∃ k ≤ m, n / 2 * (n - n / 2) ≤ (completeCode n).energy (x k)` | same | identical |
| spread `n - 1` | spread n − 1 | identical |
| constant words are distinct codewords | same | identical |

**Omitted consequences:** None. (The degree of the complete code is not a Lean statement and is not stated in the manuscript.)

**Closest literature and exact differences:** None specific.

## Theorem (Obligation core) — manuscript number 20 (label `thm:core`)

**Repository classification preserved:** [E]; I32NU → I16 [U]

**Lean declaration** `PVNP.ObligationCore.I2` — `lean/PVNP/ObligationCore.lean`, line 44 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad` (Phase XXXIV, PR 147)):

```lean
def I2 : Prop := (npFamilyModel.NPst \ npFamilyModel.Pst).Nonempty
```

**Lean declaration** `PVNP.ObligationCore.I16` — `lean/PVNP/ObligationCore.lean`, line 47 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad` (Phase XXXIV, PR 147)):

```lean
def I16 : Prop := WCCDepth SATV.SAT_dense
```

**Lean declaration** `PVNP.ObligationCore.I32` — `lean/PVNP/ObligationCore.lean`, line 50 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad` (Phase XXXIV, PR 147)):

```lean
def I32 (κ β γ : ℝ) : Prop :=
  ExpanderGrowth (ConstDecides κ β γ) (fun _ _ => 1) (constTraj κ β γ) SATV.SAT_dense
```

**Lean declaration** `PVNP.ObligationCore.I32NU` — `lean/PVNP/ObligationCore.lean`, line 54 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad` (Phase XXXIV, PR 147)):

```lean
def I32NU (κ β γ : ℝ) : Prop :=
  ExpanderGrowth (NUConstDecides κ β γ) (fun _ _ => 1) (constTraj κ β γ) SATV.SAT_dense
```

**Lean declaration** `PVNP.ObligationCore.obligations_core` — `lean/PVNP/ObligationCore.lean`, line 58 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `b8ee5ffc5819c1d21404fa7a2187847233de9bad` (Phase XXXIV, PR 147)):

```lean
theorem obligations_core (κ β γ : ℝ) :
    (I2 ↔ I16) ∧ (I16 ↔ P_TM ≠ NP_TM) ∧ (I32 κ β γ ↔ I16) ∧
      (I32NU κ β γ ↔ SATV.SAT_dense ∉ PVNP.Circuits.Ppoly) ∧ (I32NU κ β γ → I16) ∧
      (I16 ↔ ∀ (c : List Bool) (k : ℕ), ∃ x : List Bool, PVNP.WellPosed.R c k x = false)
```

| Lean hypothesis | Manuscript hypothesis | Comparison |
|---|---|---|
| `κ β γ : ℝ` | all κ, β, γ | identical |

| Lean conclusion | Manuscript conclusion | Comparison |
|---|---|---|
| `(I2 ↔ I16) ∧ (I16 ↔ P_TM ≠ NP_TM) ∧ (I32 κ β γ ↔ I16) ∧ (I32NU κ β γ ↔ SAT_dense ∉ Ppoly) ∧ (I32NU κ β γ → I16) ∧ (I16 ↔ ∀ c k, ∃ x, R c k x = false)` | same six conjuncts | identical |

**Omitted consequences:** None.

**Closest literature and exact differences:** None specific.

## Theorem (Obstruction graph) — manuscript number 21 (label `thm:graph`)

**Repository classification preserved:** conjunction of [U] and [E] statements

**Lean declaration** `PVNP.ObstructionGraph.edge_not_invariant` — `lean/PVNP/ObstructionGraph.lean`, line 120 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem edge_not_invariant : ¬ Invariant CubeExcess ∧ ¬ Invariant OrderExcess
```

**Lean declaration** `PVNP.ObstructionGraph.obstruction_graph` — `lean/PVNP/ObstructionGraph.lean`, line 127 at `962fadebfe5a969f2a6344e4f820da20fa9a63f3` (introduced in commit `521c8ea3b6e16cfdafc5e75a3c8af8ef8aaaadf2` (Phase XXXV, PR 150)):

```lean
theorem obstruction_graph :
    -- G4: a separating representation-independent property exists iff `P_TM ≠ NP_TM`
    ((∃ Φ : Set (List Bool) → Prop, Invariant Φ ∧ Φ SATV.SAT_dense ∧
        ∃ L₀ ∈ P_TM, RepresentationInvariance.Nontrivial L₀ ∧ ¬ Φ L₀) ↔ P_TM ≠ NP_TM) ∧
    -- G4 edges: the I-32 and I-2 measures are representation-dependent
    (¬ Invariant CubeExcess ∧ ¬ Invariant OrderExcess) ∧
    -- G1 with costs: transfer criterion and dichotomy for every representation
    (∀ R : Rep.{0}, (∀ L, R.LowerBound L → L ∉ P_TM) ↔ R.Complete) ∧
    (∀ R : Rep.{0}, R.Sound → (R.Poly = P_TM ∧ (R.LowerBound SATV.SAT_dense ↔ P_TM ≠ NP_TM)) ∨
      ∃ L₀ ∈ P_TM, R.LowerBound L₀) ∧
    -- both branches occur
    tmRep.Poly = P_TM ∧ (SweepReg.Ev.firstBit ∈ P_TM ∧ rdevRep.LowerBound SweepReg.Ev.firstBit) ∧
    -- zero lattice cost, stationary = dynamic, dimension invariance
    (∀ L, L ∈ P_TM ↔ ∃ W, OneBitDecider W L) ∧ P_stat = P_TM ∧
    (∀ d, SATV.SAT_dense ∉ P_WCCD d ↔ P_TM ≠ NP_TM) ∧
    -- G2: an uncharged encoder is unsound
    ¬ P_WCC_enc Set.univ ⊆ P_TM
```

| Lean hypothesis | Manuscript hypothesis | Comparison |
|---|---|---|
| none | none | identical |

| Lean conclusion | Manuscript conclusion | Comparison |
|---|---|---|
| ten conjuncts (see Lean block) | the manuscript lists the same ten conjuncts, with the `Rep.{0}` restriction stated | identical |

**Omitted consequences:** None.

**Closest literature and exact differences:** Relativization (Baker–Gill–Solovay 1975), natural proofs (Razborov–Rudich 1997), algebrization (Aaronson–Wigderson 2009) classify proof techniques; this theorem instead characterizes what a lower bound in a given representation implies. No equivalence with a published statement is claimed.

## Declarations of the cited modules not stated as manuscript results

Every theorem of the seven converted modules that is not listed above is recorded here. Adjacent
modules not converted in this manuscript: `InvariantRegression` (semantic-invariant programme; manuscript
in repository PR 153, cited, not duplicated); `RelativizationBarrier`, `NaturalProofsBarrier`,
`AlgebrizationBarrier`, `LowerBoundFramework.barriers` (technique barriers, family F7 of Phase XXXV;
a separate topic); `WellPosedness` (the Π₂ normal form, used here only through `obligations_core`);
`LockedExpanderScope`, `InterfaceScope`, `ExpanderInterface` (earlier I-32 results re-derived here
through the vacuity principle). These are outside the starting points of this manuscript and are not
suppressed: they remain documented in `pvnp/proofs/`.

### `lean/PVNP/RepresentationInvariance.lean`

| Declaration | Justification |
|---|---|
| `FP_sel` | selection between two fixed words; step of FP_select |
| `ManyOne.trans` | auxiliary lemma used inside the proofs of the stated results |
| `PEquiv.symm` | auxiliary lemma used inside the proofs of the stated results |
| `PEquiv.trans` | auxiliary lemma used inside the proofs of the stated results |
| `firstBit_nontrivial` | used for parity_equiv_firstBit |
| `slice_firstBit` | auxiliary lemma used inside the proofs of the stated results |

### `lean/PVNP/ResourceTransfer.lean`

| Declaration | Justification |
|---|---|
| `decides_mono` | monotonicity of TM decision in the time bound; auxiliary for tmRep_poly |

### `lean/PVNP/GeometricConfinement.lean`

| Declaration | Justification |
|---|---|
| `hausdorff_hsegment` | auxiliary geometric lemma (cells, grid segments, Hausdorff measure) used in sep_le_mesh |
| `isOpen_cell` | auxiliary geometric lemma (cells, grid segments, Hausdorff measure) used in sep_le_mesh |
| `mem_cell_of_not_grid` | auxiliary geometric lemma (cells, grid segments, Hausdorff measure) used in sep_le_mesh |
| `grid_index` | auxiliary geometric lemma (cells, grid segments, Hausdorff measure) used in sep_le_mesh |
| `grid_inter_box` | auxiliary geometric lemma (cells, grid segments, Hausdorff measure) used in sep_le_mesh |
| `hausdorff_gridSegs` | auxiliary geometric lemma (cells, grid segments, Hausdorff measure) used in sep_le_mesh |

### `lean/PVNP/CubeInterface.lean`

| Declaration | Justification |
|---|---|
| `par_of_val_eq_zero` | auxiliary lemma (register program, slices, twist, wordOf encoding) used in the stated results |
| `bitv_xor_spr` | auxiliary lemma (register program, slices, twist, wordOf encoding) used in the stated results |
| `run_parBody` | auxiliary lemma (register program, slices, twist, wordOf encoding) used in the stated results |
| `sgn_eq_par` | auxiliary lemma (register program, slices, twist, wordOf encoding) used in the stated results |
| `par_flip` | auxiliary lemma (register program, slices, twist, wordOf encoding) used in the stated results |
| `slice_PARITY` | auxiliary lemma (register program, slices, twist, wordOf encoding) used in the stated results |
| `slice_PARITY_mem_orderAtLeast` | auxiliary lemma (register program, slices, twist, wordOf encoding) used in the stated results |
| `flip_eq` | auxiliary lemma (register program, slices, twist, wordOf encoding) used in the stated results |
| `twist_twist` | auxiliary lemma (register program, slices, twist, wordOf encoding) used in the stated results |
| `directional_add_twist` | auxiliary lemma (register program, slices, twist, wordOf encoding) used in the stated results |
| `slice_PARITY_mem_bigInterface` | auxiliary lemma (register program, slices, twist, wordOf encoding) used in the stated results |
| `wordOf_cons` | auxiliary lemma (register program, slices, twist, wordOf encoding) used in the stated results |
| `wordOf_length` | auxiliary lemma (register program, slices, twist, wordOf encoding) used in the stated results |
| `wordOf_injective` | auxiliary lemma (register program, slices, twist, wordOf encoding) used in the stated results |
| `chk_wordOf` | auxiliary lemma (register program, slices, twist, wordOf encoding) used in the stated results |
| `ofFn_cubePt` | auxiliary lemma (register program, slices, twist, wordOf encoding) used in the stated results |
| `ofFn_flip_cubePt` | auxiliary lemma (register program, slices, twist, wordOf encoding) used in the stated results |

### `lean/PVNP/LocalityBarrier.lean`

| Declaration | Justification |
|---|---|
| `CheckSystem.energy_codeword` | auxiliary lemma (hybrids, sweep order, weights) used in the stated results |
| `hybrid_empty` | auxiliary lemma (hybrids, sweep order, weights) used in the stated results |
| `hybrid_univ` | auxiliary lemma (hybrids, sweep order, weights) used in the stated results |
| `hybrid_insert` | auxiliary lemma (hybrids, sweep order, weights) used in the stated results |
| `sweep_sandwich` | auxiliary lemma (hybrids, sweep order, weights) used in the stated results |
| `sweep_succ` | auxiliary lemma (hybrids, sweep order, weights) used in the stated results |
| `sweep_card` | auxiliary lemma (hybrids, sweep order, weights) used in the stated results |
| `sweep_full` | auxiliary lemma (hybrids, sweep order, weights) used in the stated results |
| `completeCode_const` | auxiliary lemma (hybrids, sweep order, weights) used in the stated results |
| `completeCode_energy_ge` | auxiliary lemma (hybrids, sweep order, weights) used in the stated results |
| `weight_succ_le` | auxiliary lemma (hybrids, sweep order, weights) used in the stated results |

### `lean/PVNP/ObligationCore.lean`

| Declaration | Justification |
|---|---|

### `lean/PVNP/ObstructionGraph.lean`

| Declaration | Justification |
|---|---|

## Summary

Every manuscript theorem is the verbatim content of the cited declarations, with the statement type
made explicit. No equivalence theorem is presented as a separation, and no unconditional theorem is
presented as conditional. The unformalized bandlimited variant of the mesh bound is not stated.
I-2, I-16 and I-32 remain Open.
