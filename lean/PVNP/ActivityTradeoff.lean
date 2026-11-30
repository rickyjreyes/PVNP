import PVNP.InterfaceComplexity

/-!
# Time–activity tradeoff for every WCC deciding SAT (#101, #10, #102)

`InterfaceComplexity.interface_activity` says that, at the set-family lengths, a WCC deciding
`SAT_dense` must change its interface records many times. Read the other way, the same theorem
bounds what a decider with little activity must spend in time.

* **Tradeoff** (`activity_time_tradeoff`). Suppose every antichain instance has total interface
  activity below `(3ng + 1)(m + 1)/2`. Then `2^(2ⁿ⁻¹) < 2(m + 2)((T(N) + 2)|S|²)^(m+1)` at
  `N = 3n(2·2ⁿ + g)`.
* **Bounded activity** (`bounded_activity_exponential`). Suppose every interface in the padding
  changes at most `c` times on the antichain instances. Then
  `2^(2ⁿ⁻¹) < 2(2c + 2)((T(9n·2ⁿ) + 2)|S|²)^(2c+1)`. For a fixed automaton (`|S|` constant) and
  bounded `c`, this forces time `2^(Ω(2ⁿ)) = 2^(Ω(N / log N))`.
* **Cells pay for interfaces** (`nchg_pair_le`, `nchg_wtrace_le`, `interface_le_cells`). A change
  of an interface record is a change of one of its two cells, so the interface activity over `G`
  cuts is at most twice the cell activity of the `G + 1` adjacent cells.
* **The controller's mass exchange** (`ctrl_mass_exchange`). In a controlled cavity array
  (`PhysicalTMEmbedding`), every change of a cell moves the cavity mass by at least the level
  separation `δ` (`mass_ctrl`, `lvar_map_ge`). So every controlled array that decides
  `SAT_dense`, whatever the parameters of the frozen equation, moves total mass at least
  `δ(3ng + 1)(m + 1)/4` near the padding before it answers. With `g = 2ⁿ` this is
  `Ω(δ N² / (log N · log((T(N) + 2)|S|²)))`.

**Scope.** Every decider must pay either near-quadratic activity or exponential time. A
polynomial-time decider may pay with activity, so nothing here shows `SAT_dense ∉ P_WCC`. The
superpolynomial statement `CrossingSAT.SATLowerBound` (registry C9.1) remains open.
-/

namespace PVNP.ActivityTradeoff

open PVNP.Discrete PVNP.Discrete.SATV PVNP.CrossingSATSets PVNP.InterfaceComplexity

variable {A : WCC}

/-- **Time–activity tradeoff.** Let a WCC with state set `S` decide `SAT_dense` within `T`. If every
diagonal instance of the half-size antichain has total interface activity below
`(3ng + 1)(m + 1)/2` over the cuts in the padding, then
`2^(2ⁿ⁻¹) < 2 (m + 2) ((T(N) + 2)|S|²)^(m+1)` at the length `N = 3n(2·2ⁿ + g)`.
Low interface activity forces exponential time or exponentially many states. -/
theorem activity_time_tradeoff {T : ℕ → ℕ} (hA : A.Decides SAT_dense T) {n g m : ℕ} (hn : 1 ≤ n)
    (hlow : ∀ S : Finset (Pt n), S.card = 2 ^ (n - 1) →
      2 * ∑ j ∈ Finset.range (3 * n * g + 1), nchg (wtrace A (cutSet n j) (encSet n g S S)) <
        (3 * n * g + 1) * (m + 1)) :
    2 ^ 2 ^ (n - 1) <
      2 * ((m + 2) * ((T (3 * n * (2 * 2 ^ n + g)) + 2) * Fintype.card (A.S × A.S)) ^ (m + 1)) := by
  by_contra h
  push_neg at h
  obtain ⟨S, hS, hact⟩ := interface_activity hA hn (h.trans (choose_half_ge hn))
  exact absurd hact (not_le.2 (hlow S hS))

/-- **Bounded interface activity forces exponential time.** If every interface in the padding
changes at most `c` times on every antichain instance (with padding `g = 2ⁿ`, so
`N = 9n·2ⁿ`), then `2^(2ⁿ⁻¹) < 2(2c + 2)((T(N) + 2)|S|²)^(2c+1)`. -/
theorem bounded_activity_exponential {T : ℕ → ℕ} (hA : A.Decides SAT_dense T) {n c : ℕ}
    (hn : 1 ≤ n)
    (hc : ∀ S : Finset (Pt n), S.card = 2 ^ (n - 1) → ∀ j < 3 * n * 2 ^ n + 1,
      nchg (wtrace A (cutSet n j) (encSet n (2 ^ n) S S)) ≤ c) :
    2 ^ 2 ^ (n - 1) <
      2 * ((2 * c + 2) * ((T (9 * n * 2 ^ n) + 2) * Fintype.card (A.S × A.S)) ^ (2 * c + 1)) := by
  have h := activity_time_tradeoff (g := 2 ^ n) (m := 2 * c) hA hn (fun S hS => by
    have hsum : ∑ j ∈ Finset.range (3 * n * 2 ^ n + 1),
        nchg (wtrace A (cutSet n j) (encSet n (2 ^ n) S S)) ≤ (3 * n * 2 ^ n + 1) * c := by
      calc ∑ j ∈ Finset.range (3 * n * 2 ^ n + 1), nchg (wtrace A (cutSet n j) (encSet n (2 ^ n) S S))
          ≤ ∑ _j ∈ Finset.range (3 * n * 2 ^ n + 1), c :=
            Finset.sum_le_sum fun j hj => hc S hS j (Finset.mem_range.1 hj)
        _ = (3 * n * 2 ^ n + 1) * c := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hpos : 0 < 3 * n * 2 ^ n + 1 := by omega
    calc 2 * ∑ j ∈ Finset.range (3 * n * 2 ^ n + 1),
          nchg (wtrace A (cutSet n j) (encSet n (2 ^ n) S S))
        ≤ 2 * ((3 * n * 2 ^ n + 1) * c) := Nat.mul_le_mul_left _ hsum
      _ < (3 * n * 2 ^ n + 1) * (2 * c + 1) := by nlinarith)
  have e : 3 * n * (2 * 2 ^ n + 2 ^ n) = 9 * n * 2 ^ n := by ring
  rw [e] at h
  simpa [show 2 * c + 2 = 2 * c + 2 from rfl] using h

/-! ### Interface activity is paid by cell activity -/

section Cells

variable (A)

/-- The state trace of cell `i` up to the first answer. -/
noncomputable def ctrace (i : ℤ) (x : List Bool) : List A.S :=
  (List.range (wft A x + 1)).map fun t => A.run (A.init x) t i

variable {A}

/-- A change of a pair is a change of one of its components. -/
theorem nchg_pair_le {β α γ : Type*} [DecidableEq α] [DecidableEq γ] (f : β → α) (g : β → γ) :
    ∀ l : List β, nchg (l.map fun b => (f b, g b)) ≤ nchg (l.map f) + nchg (l.map g)
  | [] => by simp [nchg]
  | [_] => by simp [nchg]
  | a :: b :: l => by
    have ih := nchg_pair_le f g (b :: l)
    simp only [List.map_cons, nchg] at ih ⊢
    by_cases h1 : f a = f b <;> by_cases h2 : g a = g b <;> simp [h1, h2, Prod.ext_iff] at ih ⊢ <;> omega

/-- The interface trace at a cut is paid by the traces of its two cells. -/
theorem nchg_wtrace_le (k : ℤ) (x : List Bool) :
    nchg (wtrace A k x) ≤ nchg (ctrace A (k - 1) x) + nchg (ctrace A k x) := by
  unfold wtrace ctrace rec
  exact nchg_pair_le (fun t => A.run (A.init x) t (k - 1)) (fun t => A.run (A.init x) t k) _

/-- **Interface activity is at most twice the cell activity** of the cells adjacent to the cuts
`K₀, …, K₀ + G − 1`. -/
theorem interface_le_cells (K₀ : ℤ) (G : ℕ) (x : List Bool) :
    ∑ j ∈ Finset.range G, nchg (wtrace A (K₀ + j) x) ≤
      2 * ∑ i ∈ Finset.range (G + 1), nchg (ctrace A (K₀ - 1 + i) x) := by
  set b : ℕ → ℕ := fun i => nchg (ctrace A (K₀ - 1 + i) x) with hb
  have h1 : ∀ j : ℕ, nchg (wtrace A (K₀ + (j : ℤ)) x) ≤ b j + b (j + 1) := by
    intro j
    have := nchg_wtrace_le (A := A) (K₀ + j) x
    simp only [hb]
    rw [show K₀ - 1 + (j : ℤ) = K₀ + j - 1 by ring, show K₀ - 1 + ((j + 1 : ℕ) : ℤ) = K₀ + j by
      push_cast; ring]
    exact this
  have hs1 : ∑ j ∈ Finset.range G, b j ≤ ∑ i ∈ Finset.range (G + 1), b i := by
    rw [Finset.sum_range_succ]; omega
  have hs2 : ∑ j ∈ Finset.range G, b (j + 1) ≤ ∑ i ∈ Finset.range (G + 1), b i := by
    rw [Finset.sum_range_succ']; omega
  calc ∑ j ∈ Finset.range G, nchg (wtrace A (K₀ + j) x)
      ≤ ∑ j ∈ Finset.range G, (b j + b (j + 1)) := Finset.sum_le_sum fun j _ => h1 j
    _ = ∑ j ∈ Finset.range G, b j + ∑ j ∈ Finset.range G, b (j + 1) := Finset.sum_add_distrib
    _ ≤ 2 * ∑ i ∈ Finset.range (G + 1), b i := by omega

end Cells

/-! ### The controller's mass exchange in a controlled cavity array -/

/-- Total variation of a list of reals: the sum of the absolute jumps. -/
noncomputable def lvar : List ℝ → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: l => |b - a| + lvar (b :: l)

/-- **Separated values pay for every change.** If distinct values are at distance at least `δ`
after `f`, the total variation of `l.map f` is at least `δ` times the number of changes of `l`. -/
theorem lvar_map_ge {α : Type*} [DecidableEq α] (f : α → ℝ) (δ : ℝ)
    (hsep : ∀ s s', s ≠ s' → δ ≤ |f s - f s'|) :
    ∀ l : List α, δ * (nchg l : ℝ) ≤ lvar (l.map f)
  | [] => by simp [nchg, lvar]
  | [_] => by simp [nchg, lvar]
  | a :: b :: l => by
    have ih := lvar_map_ge f δ hsep (b :: l)
    simp only [List.map_cons, nchg, lvar] at ih ⊢
    by_cases hab : a = b
    · subst hab
      simp only [if_true, zero_add, sub_self, abs_zero]
      linarith
    · have hs := hsep b a (Ne.symm hab)
      simp only [hab, if_false]
      push_cast
      linarith

section Physical

open PhysicalTMEmbedding PVNP.Torus PVNP.WCTSATDevice

variable (L κ β γ τ : ℝ)

/-- The mass of cavity `i` at round `t` is the squared amplitude of its decoded state. -/
theorem mass_ctrl (D : CtrlDev) (x : List Bool) (t : ℕ) (i : ℤ) :
    mass L (mode L 0 (ctrl L κ β γ τ D.E x t i)) = (D.E.emb (D.A.run (D.A.init x) t i)) ^ 2 := by
  rw [mass_mode, ctrl_run, amp, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The masses of cavity `i` over the rounds up to the first answer. -/
noncomputable def massTrace (D : CtrlDev) (x : List Bool) (i : ℤ) : List ℝ :=
  (List.range (wft D.A x + 1)).map fun t => mass L (mode L 0 (ctrl L κ β γ τ D.E x t i))

theorem massTrace_eq (D : CtrlDev) (x : List Bool) (i : ℤ) :
    massTrace L κ β γ τ D x i = (ctrace D.A i x).map fun s => (D.E.emb s) ^ 2 := by
  unfold massTrace ctrace
  rw [List.map_map]
  congr 1
  funext t
  exact mass_ctrl L κ β γ τ D x t i

/-- **Mass exchanged by the controller.** Let a controlled cavity array with mass-level separation
`δ` decide `SAT_dense` within `T` rounds, for any parameters of the frozen equation. Let
`(T(N) + 2)|S|² ≤ 2^b` and `(m + 1)(b + 1) + 1 ≤ 2ⁿ⁻¹`. Then on some antichain instance of length
`N = 3n(2·2ⁿ + g)`, the total variation of the cavity masses next to the padding, up to the first
answer, is at least `δ (3ng + 1)(m + 1)/4`. This is the mass the controller must move. With
`g = 2ⁿ`, it is `Ω(δ N² / (log N · log((T(N) + 2)|S|²)))`. -/
theorem ctrl_mass_exchange (D : CtrlDev) {T : ℕ → ℕ} (hD : D.Decides L κ β γ τ SAT_dense T)
    {n g m b : ℕ} (hn : 1 ≤ n)
    (hb : (T (3 * n * (2 * 2 ^ n + g)) + 2) * Fintype.card (D.A.S × D.A.S) ≤ 2 ^ b)
    (hm : (m + 1) * (b + 1) + 1 ≤ 2 ^ (n - 1)) :
    ∃ S : Finset (Pt n), S.card = 2 ^ (n - 1) ∧
      D.E.δ * ((3 * n * g + 1) * (m + 1) : ℕ) ≤
        4 * ∑ i ∈ Finset.range (3 * n * g + 2),
          lvar (massTrace L κ β γ τ D (encSet n g S S) (((3 * n * 2 ^ n : ℕ) : ℤ) - 1 + i)) := by
  have hA : D.A.Decides SAT_dense T := by
    intro x
    have hx := hD x
    rwa [show out L κ β γ τ D.E x = D.A.out x from funext (out_eq L κ β γ τ D.E x)] at hx
  obtain ⟨S, hS, hact⟩ := interface_activity_bits hA hn hb hm
  refine ⟨S, hS, ?_⟩
  set x := encSet n g S S
  set K₀ : ℤ := ((3 * n * 2 ^ n : ℕ) : ℤ)
  have hcut : ∀ j : ℕ, cutSet n j = K₀ + j := fun j => by simp [cutSet, K₀]
  have hcells := interface_le_cells (A := D.A) K₀ (3 * n * g + 1) x
  simp only [← hcut] at hcells
  have hvar : ∀ i ∈ Finset.range (3 * n * g + 1 + 1),
      D.E.δ * (nchg (ctrace D.A (K₀ - 1 + i) x) : ℝ) ≤
        lvar (massTrace L κ β γ τ D x (K₀ - 1 + i)) := by
    intro i _
    rw [massTrace_eq]
    exact lvar_map_ge (fun s => (D.E.emb s) ^ 2) D.E.δ (fun s s' h => D.E.hsep s s' h) _
  have hsumvar := Finset.sum_le_sum hvar
  rw [← Finset.mul_sum] at hsumvar
  have hδ : 0 ≤ D.E.δ := D.E.hδ.le
  have hact' : (((3 * n * g + 1) * (m + 1) : ℕ) : ℝ) ≤
      2 * ((∑ j ∈ Finset.range (3 * n * g + 1), nchg (wtrace D.A (cutSet n j) x) : ℕ) : ℝ) := by
    exact_mod_cast hact
  have hcells' : ((∑ j ∈ Finset.range (3 * n * g + 1), nchg (wtrace D.A (cutSet n j) x) : ℕ) : ℝ) ≤
      2 * ((∑ i ∈ Finset.range (3 * n * g + 1 + 1), nchg (ctrace D.A (K₀ - 1 + i) x) : ℕ) : ℝ) := by
    exact_mod_cast hcells
  push_cast at hact' hcells' hsumvar ⊢
  have e : 3 * n * g + 1 + 1 = 3 * n * g + 2 := by ring
  rw [e] at hsumvar hcells'
  have h1 : (3 * (n : ℝ) * g + 1) * (m + 1) ≤
      4 * ∑ i ∈ Finset.range (3 * n * g + 2), (nchg (ctrace D.A (K₀ - 1 + i) x) : ℝ) := by
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hδ
  linarith

end Physical

end PVNP.ActivityTradeoff
