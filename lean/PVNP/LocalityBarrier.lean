import Mathlib

/-!
# Locality caps constraint-violation barriers in fixed dimension (#102, I-32)

Issue #102 asks whether the exponentially many separated "locked" basins of Part I,
Propositions L.6 and L.11, can come from a positive-rate code with linear distance and a proven
*local violation barrier*: every path of single flips between two solutions must pass through a
configuration violating `Ω(n)` constraints. `LockedExpanderScope.locked_solutions_card_le_two`
shows that pairwise edge locks give at most two solutions, so the mechanism needs hyperedge
checks. This module proves that, whatever the checks are, **geometric locality in a fixed
dimension forbids linear barriers**.

**Setting.** A `CheckSystem` on Boolean variables `V` is a family of checks; each check reads only
the variables of its support. The energy of a configuration is its number of violated checks, and
a codeword violates none. A sweep coordinate `π : V → ℕ` measures position along one axis.

* `energy_hybrid_le`: let every check have `π`-spread at most `r`, every variable lie in at most `q`
  checks, and every slab `{v | π v = s}` have at most `w` variables. For any two codewords `a`, `b`
  and any set `A` of variables sandwiched between `{π < s}` and `{π ≤ s}`, the hybrid that agrees
  with `b` on `A` and with `a` elsewhere violates at most `(r+1) w q` checks. A violated check must
  read variables on both sides of the sweep front, so all its variables lie within `r` of it.
* `barrier_path`: **sweep theorem.** Any two codewords are joined by a path of single flips along
  which every configuration violates at most `(r+1) w q` checks.
* `grid_barrier`: on the grid `[L]^(D+1)` (`n = L^(D+1)` variables) with checks of spread at most
  `r` along the first axis and degree at most `q`, the barrier between any two codewords is at most
  `(r+1) q L^D = (r+1) q n^(1 - 1/(D+1))`. In spatial dimension `d` the barrier is
  `O(n^(1 - 1/d))`, which is sublinear: `O(n^(2/3))` in three dimensions.
* `complete_barrier`: the bound is not an artefact of the counting. The repetition code with an
  equality check on every ordered pair of `n` variables (a non-local system, spread `n - 1`,
  degree `2n`) has barrier at least `⌊n/2⌋ ⌈n/2⌉`: every single-flip path from the all-false to the
  all-true word passes through weight `⌊n/2⌋`.

**Consequence for I-32.** A medium whose locks are geometrically local in dimension `d` cannot
separate any two of its locked solutions by more than `O(n^(1-1/d))` violated locks. Linear
barriers (expander or good LDPC codes) require checks whose range or degree grows polynomially in
`n`, i.e. non-local constraints. The locked-expander basins of Propositions L.6 and L.11 therefore
cannot be realized by a bounded-range local medium in dimension `d ≤ 3`. The statement is
unconditional and independent of `P` versus `NP`; it constrains the mechanism, not the language.
-/

namespace PVNP.LocalityBarrier

open Finset

/-- A constraint system on Boolean variables `V` with checks `ι`. Each check reads only the
variables in its support. -/
structure CheckSystem (V ι : Type*) where
  supp : ι → Finset V
  check : ι → (V → Bool) → Bool
  isLocal : ∀ c x y, (∀ v ∈ supp c, x v = y v) → check c x = check c y

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]

namespace CheckSystem

variable (S : CheckSystem V ι)

/-- The number of violated checks. -/
def energy (x : V → Bool) : ℕ := (univ.filter fun c => S.check c x = false).card

/-- A codeword satisfies every check. -/
def IsCodeword (x : V → Bool) : Prop := ∀ c, S.check c x = true

omit [Fintype V] [DecidableEq V] in
theorem energy_codeword {x : V → Bool} (hx : S.IsCodeword x) : S.energy x = 0 := by
  unfold energy
  rw [card_eq_zero, filter_eq_empty_iff]
  intro c _
  simp [hx c]

end CheckSystem

omit [Fintype V] in
/-- The hybrid configuration: `b` on `A`, `a` elsewhere. -/
def hybrid (a b : V → Bool) (A : Finset V) : V → Bool := fun v => if v ∈ A then b v else a v

omit [Fintype V] in
theorem hybrid_empty (a b : V → Bool) : hybrid a b ∅ = a := by
  funext v; simp [hybrid]

theorem hybrid_univ (a b : V → Bool) : hybrid a b univ = b := by
  funext v; simp [hybrid]

omit [Fintype V] in
/-- Hybrids of `A` and `insert v A` differ at most at `v`. -/
theorem hybrid_insert (a b : V → Bool) (A : Finset V) (v u : V) (hu : u ≠ v) :
    hybrid a b A u = hybrid a b (insert v A) u := by
  simp [hybrid, mem_insert, hu]

/-- **The sweep-front bound.** Under spread `r`, degree `q` and slab size `w`, every hybrid of two
codewords whose switched set is sandwiched between `{π < s}` and `{π ≤ s}` violates at most
`(r+1) w q` checks. -/
theorem energy_hybrid_le (S : CheckSystem V ι) (π : V → ℕ) (r q w : ℕ)
    (hspread : ∀ c, ∀ u ∈ S.supp c, ∀ v ∈ S.supp c, π v ≤ π u + r)
    (hdeg : ∀ v, (univ.filter fun c => v ∈ S.supp c).card ≤ q)
    (hslab : ∀ s, (univ.filter fun v => π v = s).card ≤ w)
    {a b : V → Bool} (ha : S.IsCodeword a) (hb : S.IsCodeword b)
    {A : Finset V} {s : ℕ} (hlow : ∀ v, π v < s → v ∈ A) (hhigh : ∀ v ∈ A, π v ≤ s) :
    S.energy (hybrid a b A) ≤ (r + 1) * w * q := by
  classical
  set U : Finset V := univ.filter fun u => π u ≤ s ∧ s ≤ π u + r with hUdef
  have hbad : (univ.filter fun c => S.check c (hybrid a b A) = false) ⊆
      U.biUnion fun u => univ.filter fun c => u ∈ S.supp c := by
    intro c hc
    simp only [mem_filter, mem_univ, true_and] at hc
    have h1 : ∃ u ∈ S.supp c, u ∈ A := by
      by_contra h
      push_neg at h
      have he : S.check c (hybrid a b A) = S.check c a :=
        S.isLocal c _ _ fun v hv => by simp [hybrid, h v hv]
      rw [he, ha c] at hc
      exact Bool.noConfusion hc
    have h2 : ∃ v ∈ S.supp c, v ∉ A := by
      by_contra h
      push_neg at h
      have he : S.check c (hybrid a b A) = S.check c b :=
        S.isLocal c _ _ fun v hv => by simp [hybrid, h v hv]
      rw [he, hb c] at hc
      exact Bool.noConfusion hc
    obtain ⟨u, hu, huA⟩ := h1
    obtain ⟨v, hv, hvA⟩ := h2
    have hsv : s ≤ π v := by
      by_contra hlt
      exact hvA (hlow v (by omega))
    have hsp := hspread c u hu v hv
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, hUdef]
    exact ⟨u, ⟨hhigh u huA, by omega⟩, hu⟩
  have hU : U.card ≤ (r + 1) * w := by
    have hsub : U ⊆ (Icc (s - r) s).biUnion fun t => univ.filter fun v => π v = t := by
      intro u hu
      simp only [hUdef, mem_filter, mem_univ, true_and] at hu
      simp only [mem_biUnion, mem_Icc, mem_filter, mem_univ, true_and]
      exact ⟨π u, ⟨by omega, hu.1⟩, rfl⟩
    calc U.card ≤ _ := card_le_card hsub
      _ ≤ ∑ t ∈ Icc (s - r) s, (univ.filter fun v => π v = t).card := card_biUnion_le
      _ ≤ ∑ _t ∈ Icc (s - r) s, w := sum_le_sum fun t _ => hslab t
      _ = (Icc (s - r) s).card * w := by rw [sum_const, smul_eq_mul]
      _ ≤ (r + 1) * w := Nat.mul_le_mul_right _ (by rw [Nat.card_Icc]; omega)
  calc S.energy (hybrid a b A) ≤ _ := card_le_card hbad
    _ ≤ ∑ u ∈ U, (univ.filter fun c => u ∈ S.supp c).card := card_biUnion_le
    _ ≤ ∑ _u ∈ U, q := sum_le_sum fun u _ => hdeg u
    _ = U.card * q := by rw [sum_const, smul_eq_mul]
    _ ≤ (r + 1) * w * q := Nat.mul_le_mul_right _ hU

/-! ## The sweep -/

section Sweep

variable (π : V → ℕ)

/-- Add a variable of least sweep coordinate among those not yet switched. -/
noncomputable def sweepStep (A : Finset V) : Finset V :=
  if h : (univ \ A).Nonempty then insert (Classical.choose ((univ \ A).exists_min_image π h)) A
  else A

/-- The switched sets of the sweep. -/
noncomputable def sweep : ℕ → Finset V
  | 0 => ∅
  | k + 1 => sweepStep π (sweep k)

/-- Every switched set of the sweep is sandwiched at some front position. -/
theorem sweep_sandwich (k : ℕ) :
    ∃ s, (∀ v, π v < s → v ∈ sweep π k) ∧ ∀ v ∈ sweep π k, π v ≤ s := by
  induction k with
  | zero => exact ⟨0, fun v hv => absurd hv (Nat.not_lt_zero _), fun v hv => by simp [sweep] at hv⟩
  | succ k ih =>
    obtain ⟨s, hlow, hhigh⟩ := ih
    simp only [sweep, sweepStep]
    split_ifs with h
    · obtain ⟨hmem, hmin⟩ := Classical.choose_spec ((univ \ sweep π k).exists_min_image π h)
      set m := Classical.choose ((univ \ sweep π k).exists_min_image π h)
      have hmA : m ∉ sweep π k := (mem_sdiff.1 hmem).2
      have hsm : s ≤ π m := by
        by_contra hlt
        exact hmA (hlow m (by omega))
      refine ⟨π m, fun v hv => ?_, fun v hv => ?_⟩
      · by_cases hvA : v ∈ sweep π k
        · exact mem_insert_of_mem hvA
        · exact absurd (hmin v (mem_sdiff.2 ⟨mem_univ v, hvA⟩)) (not_le.2 hv)
      · rcases mem_insert.1 hv with rfl | hvA
        · exact le_rfl
        · exact (hhigh v hvA).trans hsm
    · exact ⟨s, hlow, hhigh⟩

/-- Consecutive switched sets differ by at most one variable. -/
theorem sweep_succ (k : ℕ) :
    sweep π (k + 1) = sweep π k ∨ ∃ v ∉ sweep π k, sweep π (k + 1) = insert v (sweep π k) := by
  simp only [sweep, sweepStep]
  split_ifs with h
  · exact Or.inr ⟨_, (mem_sdiff.1 (Classical.choose_spec
      ((univ \ sweep π k).exists_min_image π h)).1).2, rfl⟩
  · exact Or.inl rfl

/-- The sweep switches one new variable per step until every variable is switched. -/
theorem sweep_card (k : ℕ) (hk : k ≤ Fintype.card V) : (sweep π k).card = k := by
  induction k with
  | zero => simp [sweep]
  | succ k ih =>
    have hk' := ih (by omega)
    simp only [sweep, sweepStep]
    have hne : (univ \ sweep π k).Nonempty := by
      rw [nonempty_iff_ne_empty, Ne, sdiff_eq_empty_iff_subset]
      intro hsub
      have := card_le_card hsub
      rw [card_univ] at this
      omega
    rw [dif_pos hne, card_insert_of_notMem
      (mem_sdiff.1 (Classical.choose_spec ((univ \ sweep π k).exists_min_image π hne)).1).2, hk']

theorem sweep_full : sweep π (Fintype.card V) = univ :=
  eq_univ_of_card _ (sweep_card π _ le_rfl)

end Sweep

/-- **Sweep theorem.** Under spread `r`, degree `q` and slab size `w`, any two codewords are joined
by a path of single flips along which every configuration violates at most `(r+1) w q` checks. -/
theorem barrier_path (S : CheckSystem V ι) (π : V → ℕ) (r q w : ℕ)
    (hspread : ∀ c, ∀ u ∈ S.supp c, ∀ v ∈ S.supp c, π v ≤ π u + r)
    (hdeg : ∀ v, (univ.filter fun c => v ∈ S.supp c).card ≤ q)
    (hslab : ∀ s, (univ.filter fun v => π v = s).card ≤ w)
    {a b : V → Bool} (ha : S.IsCodeword a) (hb : S.IsCodeword b) :
    ∃ (m : ℕ) (x : ℕ → V → Bool), x 0 = a ∧ x m = b ∧
      (∀ k < m, ∃ v, ∀ u, u ≠ v → x k u = x (k + 1) u) ∧
      ∀ k, S.energy (x k) ≤ (r + 1) * w * q := by
  classical
  refine ⟨Fintype.card V, fun k => hybrid a b (sweep π k), hybrid_empty a b, ?_, ?_, ?_⟩
  · show hybrid a b (sweep π (Fintype.card V)) = b
    rw [sweep_full, hybrid_univ]
  · intro k _
    rcases sweep_succ π k with h | ⟨v, -, h⟩
    · obtain ⟨v⟩ : Nonempty V := ⟨Classical.choice (by
        by_contra hV
        rw [not_nonempty_iff] at hV
        have := Fintype.card_eq_zero (α := V)
        omega)⟩
      exact ⟨v, fun u _ => by simp only [h]⟩
    · exact ⟨v, fun u hu => by simp only [h]; exact hybrid_insert a b _ v u hu⟩
  · intro k
    obtain ⟨s, hlow, hhigh⟩ := sweep_sandwich π k
    exact energy_hybrid_le S π r q w hspread hdeg hslab ha hb hlow hhigh

/-! ## Grids of fixed dimension -/

/-- A slab of the grid `[L]^(D+1)` orthogonal to the first axis has at most `L^D` points. -/
theorem grid_slab_card (D L s : ℕ) :
    (univ.filter fun v : Fin (D + 1) → Fin L => (v 0 : ℕ) = s).card ≤ L ^ D := by
  classical
  by_cases hs : s < L
  · have hsub : (univ.filter fun v : Fin (D + 1) → Fin L => (v 0 : ℕ) = s) ⊆
        (univ : Finset (Fin D → Fin L)).image fun u => Fin.cons (⟨s, hs⟩ : Fin L) u := by
      intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv
      simp only [mem_image, mem_univ, true_and]
      refine ⟨Fin.tail v, ?_⟩
      conv_rhs => rw [← Fin.cons_self_tail v]
      congr 1
      exact Fin.ext hv.symm
    calc _ ≤ _ := card_le_card hsub
      _ ≤ (univ : Finset (Fin D → Fin L)).card := card_image_le
      _ = L ^ D := by simp
  · have hempty : (univ.filter fun v : Fin (D + 1) → Fin L => (v 0 : ℕ) = s) = ∅ := by
      rw [filter_eq_empty_iff]
      intro v _ hv
      exact hs (hv ▸ (v 0).isLt)
    simp [hempty]

/-- **Dimension caps the barrier.** On the grid `[L]^(D+1)` (`n = L^(D+1)` variables), if every
check has spread at most `r` along the first axis and every variable lies in at most `q` checks,
then any two codewords are joined by a single-flip path violating at most `(r+1) q L^D` checks at
every step: `O(n^(1 - 1/(D+1)))`, sublinear in `n` in every fixed dimension. -/
theorem grid_barrier {D L : ℕ} {ι : Type*} [Fintype ι] (S : CheckSystem (Fin (D + 1) → Fin L) ι)
    (r q : ℕ) (hspread : ∀ c, ∀ u ∈ S.supp c, ∀ v ∈ S.supp c, (v 0 : ℕ) ≤ (u 0 : ℕ) + r)
    (hdeg : ∀ v, (univ.filter fun c => v ∈ S.supp c).card ≤ q)
    {a b : (Fin (D + 1) → Fin L) → Bool} (ha : S.IsCodeword a) (hb : S.IsCodeword b) :
    ∃ (m : ℕ) (x : ℕ → (Fin (D + 1) → Fin L) → Bool), x 0 = a ∧ x m = b ∧
      (∀ k < m, ∃ v, ∀ u, u ≠ v → x k u = x (k + 1) u) ∧
      ∀ k, S.energy (x k) ≤ (r + 1) * L ^ D * q :=
  barrier_path S (fun v => (v 0 : ℕ)) r q (L ^ D) hspread hdeg (grid_slab_card D L) ha hb

/-- The barrier bound in terms of the number of variables `n = L^(D+1)`:
`(L^D)^(D+1) = n^D`, i.e. `L^D = n^(D/(D+1))`. -/
theorem grid_slab_pow (D L : ℕ) : (L ^ D) ^ (D + 1) = (L ^ (D + 1)) ^ D := by
  rw [← pow_mul, ← pow_mul, mul_comm]

/-! ## A non-local contrast: the complete repetition code -/

/-- Equality checks on every ordered pair of `n` variables. Its codewords are the two constant
words. -/
def completeCode (n : ℕ) : CheckSystem (Fin n) (Fin n × Fin n) where
  supp p := {p.1, p.2}
  check p x := x p.1 == x p.2
  isLocal p x y h := by
    rw [h p.1 (by simp), h p.2 (by simp)]

theorem completeCode_const (n : ℕ) (b : Bool) : (completeCode n).IsCodeword fun _ => b := by
  intro p; simp [completeCode]

/-- The number of `true` coordinates. -/
def weight {n : ℕ} (x : Fin n → Bool) : ℕ := (univ.filter fun i => x i = true).card

/-- A configuration of weight `t` violates at least `t (n - t)` pair checks. -/
theorem completeCode_energy_ge {n : ℕ} (x : Fin n → Bool) :
    weight x * (n - weight x) ≤ (completeCode n).energy x := by
  classical
  set T := univ.filter fun i => x i = true
  set F := univ.filter fun i => x i = false
  have hF : F.card = n - weight x := by
    have hc := filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (Fin n)))
      (fun i => x i = true)
    simp only [card_univ, Fintype.card_fin, Bool.not_eq_true] at hc
    simp only [weight, F]
    omega
  have hsub : T ×ˢ F ⊆ univ.filter fun p => (completeCode n).check p x = false := by
    intro p hp
    simp only [mem_product, T, F, mem_filter, mem_univ, true_and] at hp
    simp [completeCode, hp.1, hp.2]
  calc weight x * (n - weight x) = (T ×ˢ F).card := by rw [card_product, hF]; rfl
    _ ≤ _ := card_le_card hsub

/-- One flip changes the weight by at most one. -/
theorem weight_succ_le {n : ℕ} {x y : Fin n → Bool} (v : Fin n) (h : ∀ u, u ≠ v → x u = y u) :
    weight y ≤ weight x + 1 := by
  classical
  unfold weight
  calc (univ.filter fun i => y i = true).card
      ≤ (insert v (univ.filter fun i => x i = true)).card := by
        apply card_le_card
        intro u hu
        simp only [mem_filter, mem_univ, true_and] at hu
        by_cases huv : u = v
        · simp [huv]
        · simp [mem_insert, huv, h u huv, hu]
    _ ≤ _ := card_insert_le _ _

/-- **Quadratic barrier for the non-local code.** Every single-flip path from the all-false to the
all-true word passes through a configuration violating at least `⌊n/2⌋ (n - ⌊n/2⌋)` checks. -/
theorem complete_barrier (n m : ℕ) (x : ℕ → Fin n → Bool) (h0 : x 0 = fun _ => false)
    (hm : x m = fun _ => true) (hstep : ∀ k < m, ∃ v, ∀ u, u ≠ v → x k u = x (k + 1) u) :
    ∃ k ≤ m, n / 2 * (n - n / 2) ≤ (completeCode n).energy (x k) := by
  classical
  have hwm : n / 2 ≤ weight (x m) := by
    rw [hm]; simp [weight]; omega
  have hex : ∃ k, n / 2 ≤ weight (x k) := ⟨m, hwm⟩
  set k := Nat.find hex with hk
  have hkm : k ≤ m := Nat.find_min' hex hwm
  have hge : n / 2 ≤ weight (x k) := Nat.find_spec hex
  have heq : weight (x k) = n / 2 := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0, h0] at hge ⊢
      simp only [weight, Bool.false_eq_true, filter_false, card_empty] at hge ⊢
      omega
    · have hlt : weight (x (k - 1)) < n / 2 := by
        have := Nat.find_min hex (show k - 1 < k by omega)
        omega
      obtain ⟨v, hv⟩ := hstep (k - 1) (by omega)
      have hle := weight_succ_le v hv
      rw [show k - 1 + 1 = k by omega] at hle
      omega
  refine ⟨k, hkm, ?_⟩
  have := completeCode_energy_ge (x k)
  rwa [heq] at this

/-- The complete code has spread `n - 1` under the identity sweep coordinate and degree at most
`2n`: the sweep bound `(r+1) w q = 2n²` applies to it and is within a factor `8` of its barrier. -/
theorem completeCode_spread (n : ℕ) :
    ∀ c, ∀ u ∈ (completeCode n).supp c, ∀ v ∈ (completeCode n).supp c,
      (v : ℕ) ≤ (u : ℕ) + (n - 1) := by
  intro c u _ v _
  have := v.isLt
  omega

/-- **Non-vacuity witness.** The two constant words of the complete code are distinct codewords
for `n ≥ 1`, so the barrier statements quantify over a nonempty set of codeword pairs. -/
theorem completeCode_witness (n : ℕ) (hn : 1 ≤ n) :
    (completeCode n).IsCodeword (fun _ => false) ∧ (completeCode n).IsCodeword (fun _ => true) ∧
      (fun _ : Fin n => false) ≠ fun _ => true := by
  refine ⟨completeCode_const n false, completeCode_const n true, fun h => ?_⟩
  have := congrFun h ⟨0, hn⟩
  exact Bool.noConfusion this

end PVNP.LocalityBarrier
