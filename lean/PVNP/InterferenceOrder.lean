import PVNP.SATVerifier

/-!
# Interference order: bounded-order wave readouts cannot decide satisfiability

Part I, "Symbolic Separation Program" (I-2), proposes to decide satisfiability from a coherent
superposition of clause fields, `ψ = Σᵢ ψᵢ`, through "constructive or destructive interference" and
a "phase-gradient and local-intensity test". This module proves that no readout of bounded
interaction order can do this, whatever the clause fields, the linear evolution, the detectors and
the threshold.

**Interaction order.** A real function of `m` Boolean coordinates has order at most `k`
(`OrderLE k`) if it is a finite sum of functions each depending on at most `k` coordinates.
Order is preserved by sums, scalar multiples and composition with maps whose output bits depend
on at most one input bit each; it is at most additive under products (`OrderLE.mul`).

**Phase symmetry.** Flipping one coordinate negates the parity character
`sgn x = ∏ᵢ (-1)^{xᵢ}` (`sgn_flip`). A function that ignores some coordinate is therefore
orthogonal to `sgn`, and so is every function of order below `m` (`sum_sgn_mul_eq_zero`). Hence no
such function is a threshold for parity, not even weakly (`not_weak_sign_rep`, `not_threshold`).

**Tseitin chains.** `chain m x` is a CNF over the variables `0 … m` with `2m + 2` clauses of at
most two literals: `y₀ = 0`, `y_{i+1} = yᵢ ⊕ xᵢ` for `i < m`, and `y_m = 0`. It is satisfiable
iff `x` has even parity (`sat_chain_iff_sgn`). The clause at each position depends on at most one
bit of `x`.

**Results.**
* `chain_no_threshold`: if `x ↦ R (chain m x)` has order `k < m`, the threshold `θ < R` misclassifies
  some chain formula.
* `WaveDevice.fails`: a coherent clause-superposition device (`WaveDevice`) misclassifies some
  chain formula over `m + 1` variables whenever its readout polynomial has total degree below
  `m`. Clause `C` at position `p` contributes an arbitrary vector `prep p C` of complex mode
  amplitudes; the field evolves by an arbitrary matrix; the readout is any real polynomial in the
  real and imaginary parts of the evolved modes, compared with any threshold. Hence no such device
  decides satisfiability (`WaveDevice.not_decides`).
* `WaveDevice.quadratic_fails`: intensity, interference and phase-gradient readouts have degree two
  and already fail on chain formulas over four variables (`m = 3`).
* `chainDevice_decides`: the bound is exact. A device of readout degree `m` decides every chain
  formula over `m + 1` variables.
* `NonlinearDevice.fails`: after `r` rounds of polynomial updates of degree at most `q` and a
  readout of degree `d`, the device misclassifies a chain formula once `q^r · d < m`.
* `SAT_dense_no_threshold`: for the repository's language `SAT_dense`, the slice at length
  `6(m + 1)²` is not a threshold of any real function of order below `m` in its input bits. So its
  sign-representation order is at least `√(N/6) − 1`.

**What this does and does not show.** The order of a readout is a restricted resource. A
polynomial-time Turing machine computes parity (`CubeInterface.PARITY_mem_P_TM`), and the charged
constant devices decide exactly `P_TM` (`PhysicalModelAudit.PhysConst_polyEnc_eq_P_TM`; for the
controlled class, `PhysicalTMEmbedding.P_ctrl_eq_P_TM`). So the theorems say where the computation must
happen: in a process of unbounded interaction order, which is computation in the ordinary sense.
They give no lower bound on time and they do not bear on `P_TM ≠ NP_TM`. Parity has
linear-size circuits and maximal order, so interaction order is not a lower-bound property against
polynomial-size circuits.
-/

namespace PVNP.InterferenceOrder

open Finset

/-! ## Interaction order -/

section Order

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `g` depends only on the coordinates in `J`. -/
def DependsOn (J : Finset ι) (g : (ι → Bool) → ℝ) : Prop :=
  ∀ x y : ι → Bool, (∀ i ∈ J, x i = y i) → g x = g y

/-- `g` has interaction order at most `k`: it is a finite sum of functions, each depending on at
most `k` coordinates. -/
def OrderLE (k : ℕ) (g : (ι → Bool) → ℝ) : Prop :=
  ∃ L : List (Finset ι × ((ι → Bool) → ℝ)),
    (∀ p ∈ L, p.1.card ≤ k ∧ DependsOn p.1 p.2) ∧ ∀ x, g x = (L.map fun p => p.2 x).sum

theorem sum_flatMap_mul {α β : Type*} (L : List α) (M : List β) (a : α → ℝ) (b : β → ℝ) :
    (L.flatMap fun p => M.map fun q => a p * b q).sum = (L.map a).sum * (M.map b).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons, add_mul,
      List.sum_map_mul_left]

namespace OrderLE

variable {k l : ℕ} {g h : (ι → Bool) → ℝ}

theorem of_dependsOn {J : Finset ι} (hJ : J.card ≤ k) (hg : DependsOn J g) : OrderLE k g :=
  ⟨[(J, g)], by simpa using ⟨hJ, hg⟩, fun x => by simp⟩

theorem const (k : ℕ) (c : ℝ) : OrderLE (ι := ι) k (fun _ => c) :=
  of_dependsOn (J := ∅) (by simp) (fun _ _ _ => rfl)

theorem mono (hkl : k ≤ l) (hg : OrderLE k g) : OrderLE l g := by
  obtain ⟨L, hL, hgL⟩ := hg
  exact ⟨L, fun p hp => ⟨(hL p hp).1.trans hkl, (hL p hp).2⟩, hgL⟩

theorem add (hg : OrderLE k g) (hh : OrderLE k h) : OrderLE k (fun x => g x + h x) := by
  obtain ⟨L, hL, hgL⟩ := hg
  obtain ⟨M, hM, hhM⟩ := hh
  refine ⟨L ++ M, fun p hp => ?_, fun x => ?_⟩
  · rcases List.mem_append.1 hp with hp | hp
    · exact hL p hp
    · exact hM p hp
  · simp [hgL, hhM, List.map_append, List.sum_append]

theorem smul (c : ℝ) (hg : OrderLE k g) : OrderLE k (fun x => c * g x) := by
  obtain ⟨L, hL, hgL⟩ := hg
  refine ⟨L.map (fun p => (p.1, fun x => c * p.2 x)), fun p hp => ?_, fun x => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    refine ⟨(hL q hq).1, fun x y hxy => ?_⟩
    simp only
    rw [(hL q hq).2 x y hxy]
  · show c * g x = _
    rw [hgL x, List.map_map]
    simp only [Function.comp_def]
    rw [List.sum_map_mul_left]

theorem neg (hg : OrderLE k g) : OrderLE k (fun x => - g x) := by
  simpa using smul (-1) hg

theorem sub (hg : OrderLE k g) (hh : OrderLE k h) : OrderLE k (fun x => g x - h x) := by
  simpa [sub_eq_add_neg] using add hg (neg hh)

theorem mul (hg : OrderLE k g) (hh : OrderLE l h) : OrderLE (k + l) (fun x => g x * h x) := by
  obtain ⟨L, hL, hgL⟩ := hg
  obtain ⟨M, hM, hhM⟩ := hh
  refine ⟨L.flatMap (fun p => M.map (fun q => (p.1 ∪ q.1, fun x => p.2 x * q.2 x))),
    fun r hr => ?_, fun x => ?_⟩
  · obtain ⟨p, hp, hr⟩ := List.mem_flatMap.1 hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
    refine ⟨(card_union_le _ _).trans (Nat.add_le_add (hL p hp).1 (hM q hq).1),
      fun x y hxy => ?_⟩
    simp only
    rw [(hL p hp).2 x y (fun i hi => hxy i (mem_union_left _ hi)),
      (hM q hq).2 x y (fun i hi => hxy i (mem_union_right _ hi))]
  · show g x * h x = _
    rw [hgL x, hhM x, ← sum_flatMap_mul, List.map_flatMap]
    simp [List.map_map, Function.comp_def]

theorem sum {β : Type*} (s : Finset β) (f : β → (ι → Bool) → ℝ)
    (hf : ∀ b ∈ s, OrderLE k (f b)) : OrderLE k (fun x => ∑ b ∈ s, f b x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (ι := ι) k 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact add (hf a (mem_insert_self a s)) (ih (fun b hb => hf b (mem_insert_of_mem hb)))

theorem pow (hg : OrderLE k g) : ∀ n : ℕ, OrderLE (n * k) (fun x => g x ^ n)
  | 0 => by simpa using const (ι := ι) 0 1
  | n + 1 => by
    have := mul (pow hg n) hg
    simpa [pow_succ, Nat.succ_mul] using this

theorem prod {β : Type*} (s : Finset β) (f : β → (ι → Bool) → ℝ) (d : β → ℕ)
    (hf : ∀ b ∈ s, OrderLE (d b) (f b)) : OrderLE (∑ b ∈ s, d b) (fun x => ∏ b ∈ s, f b x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (ι := ι) 0 1
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul (hf a (mem_insert_self a s)) (ih (fun b hb => hf b (mem_insert_of_mem hb)))

/-- Composition with a map whose output coordinates each depend on at most one input coordinate
preserves order. -/
theorem comp {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (φ : (ι' → Bool) → ι → Bool)
    (dep : ι → Finset ι') (hdep : ∀ i, (dep i).card ≤ 1)
    (hφ : ∀ i x y, (∀ j ∈ dep i, x j = y j) → φ x i = φ y i) (hg : OrderLE k g) :
    OrderLE k (fun x => g (φ x)) := by
  obtain ⟨L, hL, hgL⟩ := hg
  refine ⟨L.map (fun p => (p.1.biUnion dep, fun x => p.2 (φ x))), fun r hr => ?_, fun x => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, fun x y hxy => ?_⟩
    · calc (p.1.biUnion dep).card ≤ ∑ i ∈ p.1, (dep i).card := card_biUnion_le
        _ ≤ ∑ _i ∈ p.1, 1 := sum_le_sum fun i _ => hdep i
        _ = p.1.card := by simp
        _ ≤ k := (hL p hp).1
    · exact (hL p hp).2 (φ x) (φ y)
        (fun i hi => hφ i x y (fun j hj => hxy j (mem_biUnion.2 ⟨i, hi, hj⟩)))
  · show g (φ x) = _
    rw [hgL (φ x), List.map_map]
    rfl

end OrderLE

/-! ## Phase symmetry: the parity character is orthogonal to every function of lower order -/

/-- The parity character `x ↦ ∏ᵢ (-1)^{xᵢ}`. -/
def sgn (x : ι → Bool) : ℝ := ∏ i, if x i then -1 else 1

/-- Flip coordinate `i`. -/
def flip (i : ι) (x : ι → Bool) : ι → Bool := Function.update x i (!x i)

theorem flip_ne (i : ι) (x : ι → Bool) {j : ι} (h : j ≠ i) : flip i x j = x j := by
  simp [flip, Function.update_of_ne h]

theorem flip_self (i : ι) (x : ι → Bool) : flip i x i = !x i := by
  simp [flip]

theorem flip_flip (i : ι) (x : ι → Bool) : flip i (flip i x) = x := by
  funext j
  by_cases h : j = i
  · subst h
    simp [flip_self]
  · rw [flip_ne i _ h, flip_ne i _ h]

/-- Flipping coordinate `i`, as a permutation of the cube. -/
def flipEquiv (i : ι) : (ι → Bool) ≃ (ι → Bool) := ⟨flip i, flip i, flip_flip i, flip_flip i⟩

theorem sgn_flip (i : ι) (x : ι → Bool) : sgn (flip i x) = - sgn x := by
  unfold sgn
  rw [← mul_prod_erase univ (fun j => if flip i x j then (-1 : ℝ) else 1) (mem_univ i),
    ← mul_prod_erase univ (fun j => if x j then (-1 : ℝ) else 1) (mem_univ i)]
  rw [prod_congr rfl (fun j hj => by rw [flip_ne i x (ne_of_mem_erase hj)])]
  simp only [flip_self]
  cases x i <;> simp

theorem sgn_eq_one_or (x : ι → Bool) : sgn x = 1 ∨ sgn x = -1 := by
  unfold sgn
  apply Finset.prod_induction _ (fun r : ℝ => r = 1 ∨ r = -1)
  · rintro a b (rfl | rfl) (rfl | rfl) <;> norm_num
  · simp
  · intro i _
    cases x i <;> simp

theorem sgn_false : sgn (fun _ : ι => false) = 1 := by
  simp [sgn]

/-- A function that ignores some coordinate is orthogonal to the parity character. -/
theorem sum_sgn_mul_eq_zero_of_dependsOn {J : Finset ι} {h : (ι → Bool) → ℝ}
    (hJ : J.card < Fintype.card ι) (hh : DependsOn J h) : ∑ x, sgn x * h x = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, i ∉ J := by
    by_contra hc
    push_neg at hc
    have hsub : (univ : Finset ι) ⊆ J := fun i _ => hc i
    have := card_le_card hsub
    rw [card_univ] at this
    omega
  have hinv : ∀ x, h (flip i x) = h x := fun x =>
    hh _ _ (fun j hj => flip_ne i x (fun e => hi (e ▸ hj)))
  have key := Equiv.sum_comp (flipEquiv i) (fun x => sgn x * h x)
  simp only [flipEquiv, Equiv.coe_fn_mk, sgn_flip, hinv, neg_mul, sum_neg_distrib] at key
  linarith

/-- **Phase orthogonality.** Every function of order below the dimension is orthogonal to the
parity character. -/
theorem sum_sgn_mul_eq_zero {k : ℕ} {g : (ι → Bool) → ℝ} (hk : k < Fintype.card ι)
    (hg : OrderLE k g) : ∑ x, sgn x * g x = 0 := by
  obtain ⟨L, hL, hgL⟩ := hg
  simp_rw [hgL]
  clear hgL
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib]
    rw [sum_sgn_mul_eq_zero_of_dependsOn (lt_of_le_of_lt (hL p (by simp)).1 hk)
      (hL p (by simp)).2, ih (fun q hq => hL q (by simp [hq]))]
    simp

/-- **No weak sign representation.** If `sgn · f ≥ 0` everywhere for a function of order below
the dimension, then `sgn · f = 0` everywhere. -/
theorem not_weak_sign_rep {k : ℕ} {f : (ι → Bool) → ℝ} (hk : k < Fintype.card ι)
    (hf : OrderLE k f) (hnn : ∀ x, 0 ≤ sgn x * f x) : ∀ x, sgn x * f x = 0 := by
  have hsum := sum_sgn_mul_eq_zero hk hf
  intro x
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hnn x)).1 hsum x (mem_univ x)

/-- **No threshold for parity of lower order.** No threshold of a function of order below the
dimension separates even from odd parity. -/
theorem not_threshold {k : ℕ} {g : (ι → Bool) → ℝ} (hk : k < Fintype.card ι) (hg : OrderLE k g)
    (θ : ℝ) : ¬ ∀ x, (sgn x = 1 ↔ θ < g x) := by
  intro h
  have hf : OrderLE k (fun x => g x - θ) := hg.sub (OrderLE.const k θ)
  have hnn : ∀ x, 0 ≤ sgn x * (g x - θ) := by
    intro x
    rcases sgn_eq_one_or x with h1 | h1
    · rw [h1]
      have := (h x).1 h1
      linarith
    · rw [h1]
      have : ¬ θ < g x := fun hlt => by
        have := (h x).2 hlt
        rw [h1] at this
        norm_num at this
      push_neg at this
      linarith
  have h0 := not_weak_sign_rep hk hf hnn (fun _ => false)
  rw [sgn_false, one_mul] at h0
  have := (h _).1 sgn_false
  linarith

end Order


/-! ## Polynomials of bounded-order functions -/

section Poly

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Evaluating a real polynomial of total degree `D` at functions of order at most `a` gives a
function of order at most `a * D`. -/
theorem OrderLE.eval_mvPolynomial {σ : Type*} {a : ℕ} (P : MvPolynomial σ ℝ)
    (v : σ → (ι → Bool) → ℝ) (hv : ∀ s, OrderLE a (v s)) :
    OrderLE (a * P.totalDegree) (fun x => MvPolynomial.eval (fun s => v s x) P) := by
  classical
  have key : ∀ d ∈ P.support, OrderLE (a * P.totalDegree)
      (fun x => MvPolynomial.coeff d P * ∏ s ∈ d.support, v s x ^ d s) := by
    intro d hd
    refine OrderLE.smul _ (OrderLE.mono ?_ (OrderLE.prod d.support (fun s x => v s x ^ d s)
      (fun s => d s * a) (fun s _ => (hv s).pow (d s))))
    calc ∑ s ∈ d.support, d s * a = a * (d.sum fun _ e => e) := by
          rw [Finsupp.sum, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun s _ => Nat.mul_comm _ _)
      _ ≤ a * P.totalDegree := Nat.mul_le_mul_left a (MvPolynomial.le_totalDegree hd)
  have := OrderLE.sum P.support _ key
  simpa [MvPolynomial.eval_eq] using this

end Poly

/-! ## Tseitin chains: satisfiability is parity -/

section Chain

open PVNP.PartI

/-- First clause of the link `y_{i+1} = yᵢ ⊕ b`. -/
def eqA (i : ℕ) (b : Bool) : Clause := [(i, b), (i + 1, true)]

/-- Second clause of the link `y_{i+1} = yᵢ ⊕ b`. -/
def eqB (i : ℕ) (b : Bool) : Clause := [(i, !b), (i + 1, false)]

/-- The bits of `x`, extended by `false` beyond `m`. -/
def xN {m : ℕ} (x : Fin m → Bool) (j : ℕ) : Bool := if h : j < m then x ⟨j, h⟩ else false

/-- Clause at position `p` of the chain formula: `y₀ = 0`, then `y_m = 0`, then the two clauses
of each link `y_{i+1} = yᵢ ⊕ xᵢ`. -/
def chainClause (m : ℕ) (x : Fin m → Bool) (p : ℕ) : Clause :=
  if p = 0 then [(0, false)]
  else if p = 1 then [(m, false)]
  else if (p - 2) / 2 < m then
    (if (p - 2) % 2 = 0 then eqA ((p - 2) / 2) (xN x ((p - 2) / 2))
      else eqB ((p - 2) / 2) (xN x ((p - 2) / 2)))
  else []

/-- **Tseitin chain formula** over variables `0 … m` with `2m + 2` clauses of width at most two.
It is satisfiable iff `x` has even parity (`sat_chain_iff_sgn`). -/
def chain (m : ℕ) (x : Fin m → Bool) : Formula := (List.range (2 * m + 2)).map (chainClause m x)

theorem chain_length (m : ℕ) (x : Fin m → Bool) : (chain m x).length = 2 * m + 2 := by
  simp [chain]

theorem chain_getD (m : ℕ) (x : Fin m → Bool) (p : ℕ) :
    (chain m x).getD p [] = if p < 2 * m + 2 then chainClause m x p else [] := by
  unfold chain
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  split_ifs with h
  · rw [List.getElem?_range h]
    rfl
  · rw [List.getElem?_eq_none (by simpa using h)]
    rfl

theorem chainClause_zero (m : ℕ) (x : Fin m → Bool) : chainClause m x 0 = [(0, false)] := by
  simp [chainClause]

theorem chainClause_one (m : ℕ) (x : Fin m → Bool) : chainClause m x 1 = [(m, false)] := by
  simp [chainClause]

theorem chainClause_A (m : ℕ) (x : Fin m → Bool) (i : ℕ) (hi : i < m) :
    chainClause m x (2 + 2 * i) = eqA i (xN x i) := by
  have h1 : (2 + 2 * i - 2) / 2 = i := by omega
  have h2 : (2 + 2 * i - 2) % 2 = 0 := by omega
  simp only [chainClause, h1, h2]
  rw [if_neg (by omega), if_neg (by omega), if_pos hi, if_pos trivial]

theorem chainClause_B (m : ℕ) (x : Fin m → Bool) (i : ℕ) (hi : i < m) :
    chainClause m x (3 + 2 * i) = eqB i (xN x i) := by
  have h1 : (3 + 2 * i - 2) / 2 = i := by omega
  have h2 : (3 + 2 * i - 2) % 2 = 1 := by omega
  simp only [chainClause, h1, h2]
  rw [if_neg (by omega), if_neg (by omega), if_pos hi, if_neg (by omega)]

theorem evalFormula_eq_true_iff (a : ℕ → Bool) (F : Formula) :
    evalFormula a F = true ↔ ∀ c ∈ F, evalClause a c = true := by
  induction F with
  | nil => simp [evalFormula]
  | cons c F ih => simp [evalFormula, ih]

theorem eval_link (a : ℕ → Bool) (i : ℕ) (b : Bool) :
    (evalClause a (eqA i b) = true ∧ evalClause a (eqB i b) = true) ↔
      a (i + 1) = xor (a i) b := by
  simp only [evalClause, eqA, eqB, evalLiteral, literalTrue]
  cases a i <;> cases a (i + 1) <;> cases b <;> decide

/-- The chain formula says `y₀ = 0`, `y_m = 0` and `y_{i+1} = yᵢ ⊕ xᵢ`. -/
theorem evalFormula_chain (m : ℕ) (x : Fin m → Bool) (a : ℕ → Bool) :
    evalFormula a (chain m x) = true ↔
      a 0 = false ∧ a m = false ∧ ∀ i < m, a (i + 1) = xor (a i) (xN x i) := by
  rw [evalFormula_eq_true_iff]
  simp only [chain, List.mem_map, List.mem_range, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  constructor
  · intro H
    refine ⟨?_, ?_, fun i hi => ?_⟩
    · have := H 0 (by omega)
      rw [chainClause_zero] at this
      simpa [evalClause, evalLiteral, literalTrue] using this
    · have := H 1 (by omega)
      rw [chainClause_one] at this
      simpa [evalClause, evalLiteral, literalTrue] using this
    · have hA := H (2 + 2 * i) (by omega)
      have hB := H (3 + 2 * i) (by omega)
      rw [chainClause_A m x i hi] at hA
      rw [chainClause_B m x i hi] at hB
      exact (eval_link a i _).1 ⟨hA, hB⟩
  · rintro ⟨h0, hm, hstep⟩ p hp
    rcases Nat.lt_or_ge p 2 with hp2 | hp2
    · interval_cases p
      · rw [chainClause_zero]
        simp [evalClause, evalLiteral, literalTrue, h0]
      · rw [chainClause_one]
        simp [evalClause, evalLiteral, literalTrue, hm]
    · obtain ⟨i, hi, rfl | rfl⟩ : ∃ i, i < m ∧ (p = 2 + 2 * i ∨ p = 3 + 2 * i) :=
        ⟨(p - 2) / 2, by omega, by omega⟩
      · rw [chainClause_A m x i hi]
        exact ((eval_link a i _).2 (hstep i hi)).1
      · rw [chainClause_B m x i hi]
        exact ((eval_link a i _).2 (hstep i hi)).2

/-- Prefix parities of `x`. -/
def pre {m : ℕ} (x : Fin m → Bool) : ℕ → Bool
  | 0 => false
  | j + 1 => xor (pre x j) (xN x j)

theorem sat_chain_iff_pre (m : ℕ) (x : Fin m → Bool) :
    satisfiable (chain m x) ↔ pre x m = false := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨h0, hm, hstep⟩ := (evalFormula_chain m x a).1 ha
    have hpre : ∀ j ≤ m, a j = pre x j := by
      intro j hj
      induction j with
      | zero => simpa [pre] using h0
      | succ j ih => rw [hstep j (by omega), ih (by omega), pre]
    rw [← hpre m le_rfl, hm]
  · intro h
    exact ⟨pre x, (evalFormula_chain m x _).2 ⟨rfl, h, fun i _ => rfl⟩⟩

theorem sgn_eq_pre (m : ℕ) (x : Fin m → Bool) : sgn x = if pre x m then -1 else 1 := by
  have key : ∀ j, (∏ i ∈ range j, (if xN x i then (-1 : ℝ) else 1)) =
      if pre x j then -1 else 1 := by
    intro j
    induction j with
    | zero => simp [pre]
    | succ j ih =>
      rw [prod_range_succ, ih, pre]
      cases pre x j <;> cases xN x j <;> norm_num
  rw [← key m, sgn, ← Fin.prod_univ_eq_prod_range (fun i => if xN x i then (-1 : ℝ) else 1) m]
  refine prod_congr rfl (fun i _ => ?_)
  simp [xN, i.isLt]

/-- **The chain formula is satisfiable iff `x` has even parity.** -/
theorem sat_chain_iff_sgn (m : ℕ) (x : Fin m → Bool) :
    satisfiable (chain m x) ↔ sgn x = 1 := by
  rw [sat_chain_iff_pre, sgn_eq_pre]
  cases pre x m <;> norm_num

/-- Coordinates of `x` that the clause at position `p` reads: at most one. -/
def chainDep (m p : ℕ) : Finset (Fin m) :=
  if h : (p - 2) / 2 < m then {⟨(p - 2) / 2, h⟩} else ∅

theorem chainDep_card (m p : ℕ) : (chainDep m p).card ≤ 1 := by
  unfold chainDep
  split <;> simp

theorem chainClause_congr (m p : ℕ) (x y : Fin m → Bool) (hxy : ∀ i ∈ chainDep m p, x i = y i) :
    chainClause m x p = chainClause m y p := by
  have h : xN x ((p - 2) / 2) = xN y ((p - 2) / 2) := by
    unfold xN
    split
    · next h => exact hxy _ (by simp [chainDep, h])
    · rfl
  simp only [chainClause, h]

theorem chain_getD_congr (m p : ℕ) (x y : Fin m → Bool) (hxy : ∀ i ∈ chainDep m p, x i = y i) :
    (chain m x).getD p [] = (chain m y).getD p [] := by
  rw [chain_getD, chain_getD, chainClause_congr m p x y hxy]

/-- Every literal of a chain formula uses a variable `≤ m`. -/
theorem chain_vars_lt (m : ℕ) (x : Fin m → Bool) : ∀ c ∈ chain m x, ∀ l ∈ c, l.1 < m + 1 := by
  intro c hc l hl
  simp only [chain, List.mem_map, List.mem_range] at hc
  obtain ⟨p, -, rfl⟩ := hc
  unfold chainClause at hl
  split_ifs at hl with h0 h1 h2 h3
  · simp at hl; simp [hl]
  · simp at hl; simp [hl]
  · simp only [eqA, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> simp <;> omega
  · simp only [eqB, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> simp <;> omega
  · simp at hl

/-- **Main theorem.** If the readout `x ↦ R (chain m x)` has interaction order `k < m`, then
the threshold test `θ < R` misclassifies some chain formula. -/
theorem chain_no_threshold {m k : ℕ} (hk : k < m) {R : Formula → ℝ}
    (hR : OrderLE k (fun x : Fin m → Bool => R (chain m x))) (θ : ℝ) :
    ∃ x : Fin m → Bool, ¬ (satisfiable (chain m x) ↔ θ < R (chain m x)) := by
  by_contra hcon
  push_neg at hcon
  refine not_threshold (by simpa using hk) hR θ (fun x => ?_)
  rw [← sat_chain_iff_sgn]
  exact hcon x

/-- A readout built from the clauses one position at a time has order at most one on the chain
cube. -/
theorem order_one_of_clausewise {m : ℕ} (h : ℕ → Clause → ℝ) :
    OrderLE 1 (fun x : Fin m → Bool => ∑ p ∈ range (2 * m + 2), h p ((chain m x).getD p [])) :=
  OrderLE.sum _ _ (fun p _ => OrderLE.of_dependsOn (chainDep_card m p)
    (fun x y hxy => congrArg (h p) (chain_getD_congr m p x y hxy)))

end Chain

/-! ## Coherent clause-superposition devices -/

section Device

open PVNP.PartI

/-- **A coherent clause-superposition device** (Part I, ψ-SAT). Clause `C` at position `p`
contributes the field `prep p C` on `M` complex modes, the clause fields add coherently, the
arbitrary linear map `U` evolves the sum, and the readout is the real polynomial `P` in the real
parts (`Sum.inl j`) and imaginary parts (`Sum.inr j`) of the evolved modes. The device accepts when
the readout exceeds `θ`. Intensities `|ψⱼ|²`, interference cross terms `Re(ψ̄ᵢψⱼ)` and
phase-gradient numerators `Im(ψ̄ⱼψⱼ₊₁)` are polynomials of degree two. -/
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

namespace WaveDevice

variable (D : WaveDevice)

/-- Coherent superposition of the clause fields. -/
noncomputable def field (F : Formula) : Fin D.M → ℂ :=
  fun j => ∑ p ∈ range F.length, D.prep p (F.getD p []) j

/-- Evolved field. -/
noncomputable def evolved (F : Formula) : Fin D.M → ℂ := D.U.mulVec (D.field F)

/-- Quadratures of the evolved field. -/
noncomputable def quad (F : Formula) : Fin D.M ⊕ Fin D.M → ℝ :=
  Sum.elim (fun j => (D.evolved F j).re) (fun j => (D.evolved F j).im)

/-- Real readout. -/
noncomputable def readout (F : Formula) : ℝ := MvPolynomial.eval (D.quad F) D.P

/-- The device decides satisfiability of all finite CNF formulas. -/
def Decides : Prop := ∀ F : Formula, satisfiable F ↔ D.θ < D.readout F

theorem evolved_eq (F : Formula) (i : Fin D.M) :
    D.evolved F i = ∑ p ∈ range F.length, ∑ j, D.U i j * D.prep p (F.getD p []) j := by
  simp only [evolved, Matrix.mulVec, dotProduct, field, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Each quadrature of the evolved field has order one on the chain cube. -/
theorem quad_order (m : ℕ) (s : Fin D.M ⊕ Fin D.M) :
    OrderLE 1 (fun x : Fin m → Bool => D.quad (chain m x) s) := by
  rcases s with i | i
  · have h := order_one_of_clausewise (m := m)
      (fun p C => (∑ j, D.U i j * D.prep p C j).re)
    refine (show (fun x : Fin m → Bool => D.quad (chain m x) (Sum.inl i)) = _ from ?_) ▸ h
    funext x
    simp only [quad, Sum.elim_inl, evolved_eq, chain_length, Complex.re_sum]
  · have h := order_one_of_clausewise (m := m)
      (fun p C => (∑ j, D.U i j * D.prep p C j).im)
    refine (show (fun x : Fin m → Bool => D.quad (chain m x) (Sum.inr i)) = _ from ?_) ▸ h
    funext x
    simp only [quad, Sum.elim_inr, evolved_eq, chain_length, Complex.im_sum]

/-- The readout has order at most the degree of the readout polynomial on the chain cube. -/
theorem readout_order (m : ℕ) :
    OrderLE D.P.totalDegree (fun x : Fin m → Bool => D.readout (chain m x)) := by
  have := OrderLE.eval_mvPolynomial D.P (fun s x => D.quad (chain m x) s) (fun s => D.quad_order m s)
  simpa [readout] using this

/-- **No coherent clause-superposition device with a readout polynomial of degree `d` decides
the chain formulas over `m + 1 > d + 1` variables.** -/
theorem fails {m : ℕ} (hm : D.P.totalDegree < m) :
    ∃ x : Fin m → Bool, ¬ (satisfiable (chain m x) ↔ D.θ < D.readout (chain m x)) :=
  chain_no_threshold hm (D.readout_order m) D.θ

/-- **No coherent clause-superposition device decides satisfiability.** -/
theorem not_decides : ¬ D.Decides := by
  intro h
  obtain ⟨x, hx⟩ := D.fails (Nat.lt_succ_self D.P.totalDegree)
  exact hx (h _)

/-- Intensity, interference and phase-gradient readouts have degree two, and already fail on
chain formulas over four variables. -/
theorem quadratic_fails (h2 : D.P.totalDegree ≤ 2) :
    ∃ x : Fin 3 → Bool, ¬ (satisfiable (chain 3 x) ↔ D.θ < D.readout (chain 3 x)) :=
  D.fails (by omega)

end WaveDevice

/-! ### Tightness: degree `m` suffices for chain formulas -/

theorem eqA_eq_true_iff (i : ℕ) (b : Bool) : eqA i b = eqA i true ↔ b = true := by
  cases b <;> simp [eqA]

/-- The device that reads the polarity of each link into its own mode and multiplies the modes. -/
noncomputable def chainDevice (m : ℕ) : WaveDevice where
  M := m
  prep p C j := if p = 2 + 2 * j.val then (if C = eqA j.val true then -1 else 1) else 0
  U := 1
  P := ∏ j : Fin m, MvPolynomial.X (Sum.inl j)
  θ := 0

theorem chainDevice_field (m : ℕ) (x : Fin m → Bool) (j : Fin m) :
    (chainDevice m).field (chain m x) j = if x j then -1 else 1 := by
  have hj := j.isLt
  unfold WaveDevice.field
  rw [chain_length, Finset.sum_eq_single (2 + 2 * j.val)]
  · rw [chain_getD, if_pos (by omega), chainClause_A m x j.val hj]
    show (if 2 + 2 * j.val = 2 + 2 * j.val then
      (if eqA j.val (xN x j.val) = eqA j.val true then (-1 : ℂ) else 1) else 0) = _
    have hx : xN x j.val = x j := by simp [xN, hj]
    rw [if_pos rfl, hx]
    cases h : x j <;> simp [eqA_eq_true_iff]
  · intro p _ hp
    simp [chainDevice, hp]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

theorem chainDevice_quad (m : ℕ) (x : Fin m → Bool) (j : Fin m) :
    (chainDevice m).quad (chain m x) (Sum.inl j) = if x j then -1 else 1 := by
  show ((chainDevice m).U.mulVec ((chainDevice m).field (chain m x)) j).re = _
  rw [show (chainDevice m).U = 1 from rfl, Matrix.one_mulVec, chainDevice_field]
  cases x j <;> simp

theorem chainDevice_readout (m : ℕ) (x : Fin m → Bool) :
    (chainDevice m).readout (chain m x) = sgn x := by
  show MvPolynomial.eval ((chainDevice m).quad (chain m x))
    (∏ j : Fin m, MvPolynomial.X (Sum.inl j)) = sgn x
  rw [MvPolynomial.eval_prod]
  unfold sgn
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [MvPolynomial.eval_X, chainDevice_quad]

theorem chainDevice_degree (m : ℕ) : (chainDevice m).P.totalDegree ≤ m := by
  calc (chainDevice m).P.totalDegree
      ≤ ∑ j : Fin m, (MvPolynomial.X (R := ℝ) (Sum.inl j : Fin m ⊕ Fin m)).totalDegree :=
        MvPolynomial.totalDegree_finset_prod _ _
    _ = m := by simp [MvPolynomial.totalDegree_X]

/-- **The bound is exact.** A device whose readout polynomial has degree `m` decides every chain
formula over `m + 1` variables; by `WaveDevice.fails`, degree below `m` does not. -/
theorem chainDevice_decides (m : ℕ) :
    (chainDevice m).P.totalDegree ≤ m ∧ ∀ x : Fin m → Bool,
      (satisfiable (chain m x) ↔ (chainDevice m).θ < (chainDevice m).readout (chain m x)) := by
  refine ⟨chainDevice_degree m, fun x => ?_⟩
  rw [sat_chain_iff_sgn, chainDevice_readout, show (chainDevice m).θ = 0 from rfl]
  rcases sgn_eq_one_or x with h | h <;> rw [h] <;> norm_num

/-! ### Nonlinear dynamics: rounds of polynomial updates -/

/-- **A nonlinear clause-superposition device.** The clause fields add coherently as in
`WaveDevice`; then `r` rounds update the real state (the quadratures of the field) by polynomial
maps of degree at most `q`; then a polynomial `P` is compared with `θ`. One explicit Euler step of
the frozen equation `i ψ_t = (Δ + κ)² ψ − β |ψ|² ψ + γ |ψ|⁴ ψ` is such an update with `q = 5`. -/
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

namespace NonlinearDevice

variable (D : NonlinearDevice)

/-- The linear part: superposition of the clause fields. -/
noncomputable def lin : WaveDevice := ⟨D.M, D.prep, 1, 0, 0⟩

/-- The real state after `t` rounds. -/
noncomputable def state (F : Formula) : ℕ → Fin D.M ⊕ Fin D.M → ℝ
  | 0 => D.lin.quad F
  | t + 1 => fun s => MvPolynomial.eval (state F t) (D.step t s)

/-- Real readout. -/
noncomputable def readout (F : Formula) : ℝ := MvPolynomial.eval (D.state F D.r) D.P

theorem state_order (m : ℕ) :
    ∀ t s, OrderLE (D.q ^ t) (fun x : Fin m → Bool => D.state (chain m x) t s)
  | 0, s => by simpa [state] using D.lin.quad_order m s
  | t + 1, s => by
    have h := OrderLE.eval_mvPolynomial (D.step t s) (fun s' x => D.state (chain m x) t s')
      (fun s' => state_order m t s')
    refine OrderLE.mono ?_ (by simpa [state] using h)
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ (D.step_deg t s)

/-- After `r` rounds of degree-`q` updates, a degree-`d` readout has order at most `q^r d`. -/
theorem readout_order (m : ℕ) :
    OrderLE (D.q ^ D.r * D.P.totalDegree) (fun x : Fin m → Bool => D.readout (chain m x)) := by
  have := OrderLE.eval_mvPolynomial D.P (fun s x => D.state (chain m x) D.r s)
    (fun s => D.state_order m D.r s)
  simpa [readout] using this

/-- **Round lower bound.** If `q^r · deg P < m`, the device misclassifies a chain formula over
`m + 1` variables. Deciding all of them needs `q^r · deg P ≥ m`, so `r ≥ log_q (m / deg P)`. -/
theorem fails {m : ℕ} (hm : D.q ^ D.r * D.P.totalDegree < m) :
    ∃ x : Fin m → Bool, ¬ (satisfiable (chain m x) ↔ D.θ < D.readout (chain m x)) :=
  chain_no_threshold hm (D.readout_order m) D.θ

end NonlinearDevice

end Device

/-! ## The bit-level language `SAT_dense` -/

section Dense

open PVNP.PartI PVNP.Discrete.SATV

theorem getD_flatMap_of_length {α β : Type*} (f : α → List β) (B : ℕ)
    (hf : ∀ a, (f a).length = B) (a₀ : α) (d : β) :
    ∀ (L : List α) (t : ℕ), t < B * L.length →
      (L.flatMap f).getD t d = (f (L.getD (t / B) a₀)).getD (t % B) d
  | [], t, ht => by simp at ht
  | a :: L, t, ht => by
    have hB : 0 < B := by
      rcases Nat.eq_zero_or_pos B with h | h
      · subst h
        simp at ht
      · exact h
    rw [List.flatMap_cons]
    by_cases htB : t < B
    · rw [List.getD_append _ _ _ _ (by rw [hf]; exact htB), Nat.div_eq_of_lt htB,
        Nat.mod_eq_of_lt htB]
      simp
    · push_neg at htB
      have ht' : t - B < B * L.length := by
        rw [List.length_cons, Nat.mul_succ] at ht
        generalize B * L.length = K at ht ⊢
        omega
      rw [List.getD_append_right _ _ _ _ (by rw [hf]; exact htB), hf,
        getD_flatMap_of_length f B hf a₀ d L (t - B) ht', Nat.div_eq_sub_div hB htB,
        Nat.mod_eq_sub_mod htB]
      simp

/-- Length of the dense encodings of the chain formulas. -/
def denseLen (m : ℕ) : ℕ := 6 * (m + 1) ^ 2

theorem encDense_chain_length (m : ℕ) (x : Fin m → Bool) :
    (encDense (m + 1) (chain m x)).length = denseLen m := by
  have h : ∀ F : Formula, (encDense (m + 1) F).length = 3 * (m + 1) * F.length := by
    intro F
    induction F with
    | nil => simp [encDense]
    | cons c F ih =>
      simp only [encDense, List.flatMap_cons, List.length_append, encClause_length] at ih ⊢
      rw [ih, List.length_cons]
      ring
  rw [h, chain_length, denseLen]
  ring

/-- The input bits of the dense encoding of `chain m x`. -/
def denseBits (m : ℕ) (x : Fin m → Bool) : Fin (denseLen m) → Bool :=
  fun t => (encDense (m + 1) (chain m x)).getD t false

theorem ofFn_denseBits (m : ℕ) (x : Fin m → Bool) :
    List.ofFn (denseBits m x) = encDense (m + 1) (chain m x) := by
  apply List.ext_getElem
  · rw [List.length_ofFn, encDense_chain_length]
  · intro t h1 h2
    rw [List.getElem_ofFn]
    show (encDense (m + 1) (chain m x)).getD t false = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

/-- Each input bit of the dense encoding reads at most one bit of `x`. -/
theorem denseBits_congr (m : ℕ) (t : Fin (denseLen m)) (x y : Fin m → Bool)
    (hxy : ∀ i ∈ chainDep m (t / (3 * (m + 1))), x i = y i) :
    denseBits m x t = denseBits m y t := by
  have ht : ∀ z : Fin m → Bool, (t : ℕ) < 3 * (m + 1) * (chain m z).length := by
    intro z
    have h := t.isLt
    rw [chain_length]
    unfold denseLen at h
    nlinarith
  unfold denseBits encDense
  rw [getD_flatMap_of_length (encClause (m + 1)) (3 * (m + 1)) (encClause_length (m + 1)) []
      false _ _ (ht x),
    getD_flatMap_of_length (encClause (m + 1)) (3 * (m + 1)) (encClause_length (m + 1)) []
      false _ _ (ht y),
    chain_getD_congr m _ x y hxy]

/-- **The slice of `SAT_dense` at length `6(m + 1)²` has threshold degree at least `m`.** No real
function of order below `m` in the `6(m + 1)²` input bits is a threshold for membership. -/
theorem SAT_dense_no_threshold (m : ℕ) {k : ℕ} (hk : k < m)
    {g : (Fin (denseLen m) → Bool) → ℝ} (hg : OrderLE k g) (θ : ℝ) :
    ¬ ∀ z : Fin (denseLen m) → Bool, (List.ofFn z ∈ SAT_dense ↔ θ < g z) := by
  intro H
  have hcomp : OrderLE k (fun x : Fin m → Bool => g (denseBits m x)) :=
    OrderLE.comp (denseBits m) (fun t => chainDep m (t / (3 * (m + 1))))
      (fun _ => chainDep_card m _) (fun t x y hxy => denseBits_congr m t x y hxy) hg
  refine not_threshold (by simpa using hk) hcomp θ (fun x => ?_)
  rw [← sat_chain_iff_sgn, ← encDense_mem_SAT_iff (m + 1) (by omega) (chain m x)
    (chain_vars_lt m x), ← ofFn_denseBits]
  exact H _

end Dense

end PVNP.InterferenceOrder
