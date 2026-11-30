import PVNP.WCCDepthLowerBound
import PVNP.CrossingSATSets

/-!
# Interface complexity of every WCC deciding SAT (#102, #10)

Every WCC that decides `SAT_dense` must change the states at its interfaces many times.
* The **interface record** at a cut `k` is the pair of states of the cells `k − 1` and `k` (`rec`).
* Its **trace** is the sequence of records up to the first answer (`wtrace`).
* Its **activity** is the number of changes in the trace (`nchg`).

This module proves a near-quadratic lower bound on the total interface activity over the cuts in
the padding, for every WCC decider. It carries the crossing-sequence method of `CrossingSATSets`,
proved there for single-tape machines, to Part I's cellular model.

* **Splicing at a cut** (`splice`). Suppose two inputs have the same interface records at a cut
  before time `τ`. Then the input made of the left part of one and the right part of the other
  runs, up to `τ`, as the corresponding halves of their runs.
* **Comparability** (`trace_comparable`). The set family `encSet n g S S'` is satisfiable iff
  `S ⊄ S'`. If the unsatisfiable diagonal instances `(S, S)` and `(S', S')` have equal traces at a
  cut in the padding, then `S ⊆ S'` or `S' ⊆ S`. The reason is the OR readout: the rejecting cell
  lies on one side of the cut, so one of the two hybrids rejects.
* **Injectivity** (`trace_injective`) on the antichain of half-size sets (`Half n`). The antichain
  has `C(2ⁿ, 2ⁿ⁻¹) ≥ 2^(2ⁿ⁻¹)` members (`choose_half_ge`).
* **Counting** (`runCode_injOn`). A list with at most `m` changes and length at most `L` is
  determined by its run-length code, and there are at most `(m + 2)((L + 1)|α|)^(m+1)` codes.
* **Double counting** (`fooling_activity_bound`). Traces that are injective at `G` cuts force some
  input whose total activity is at least `G(m + 1)/2`.
* **The bound** (`interface_activity`, `interface_activity_bits`). Let a WCC with state set `S`
  decide `SAT_dense` within `T`. If `(T(N) + 2)|S|² ≤ 2^b` and `(m + 1)(b + 1) + 1 ≤ 2ⁿ⁻¹`, then
  some antichain instance of length `N = 3n(2·2ⁿ + g)` has total interface activity at least
  `(3ng + 1)(m + 1)/2`. With `g = 2ⁿ`, this is `Ω(N² / (log N · log((T(N) + 2)|S|²)))`.

**Scope.** For polynomial-time deciders the bound is `Ω(N² / log² N)`, a fixed polynomial in `N`.
It bounds interface activity, not time. It does not show `SAT_dense ∉ P_WCC`. The superpolynomial
statement `CrossingSAT.SATLowerBound` (registry C9.1) is not proved here and remains open.
-/

namespace PVNP.InterfaceComplexity

open PVNP.Discrete

/-! ### Run-length encoding -/

section RLE

variable {α : Type*} [DecidableEq α]

/-- The number of changes of a list: indices `i + 1` with `l[i + 1] ≠ l[i]`. -/
def nchg : List α → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: l => (if a = b then 0 else 1) + nchg (b :: l)

/-- Run-length encoding: a list of `(length, value)` runs. -/
def rle : List α → List (ℕ × α)
  | [] => []
  | a :: l =>
    match rle l with
    | [] => [(1, a)]
    | (r, b) :: rs => if a = b then (r + 1, b) :: rs else (1, a) :: (r, b) :: rs

/-- Decoding of a run-length encoding. -/
def unrle (rs : List (ℕ × α)) : List α := rs.flatMap fun p => List.replicate p.1 p.2

theorem rle_eq_nil_iff (l : List α) : rle l = [] ↔ l = [] := by
  cases l with
  | nil => simp [rle]
  | cons a l =>
    simp only [rle, reduceCtorEq, iff_false]
    split
    · simp
    · split <;> simp

/-- The first run carries the head of the list. -/
theorem rle_head (a : α) (l : List α) : ∃ r rs, rle (a :: l) = (r, a) :: rs := by
  simp only [rle]
  split
  · exact ⟨1, [], rfl⟩
  · split
    · rename_i r b rs _ h
      subst h
      exact ⟨r + 1, rs, rfl⟩
    · exact ⟨1, _, rfl⟩

theorem unrle_rle : ∀ l : List α, unrle (rle l) = l
  | [] => by simp [rle, unrle]
  | a :: l => by
    have ih := unrle_rle l
    simp only [rle]
    split
    · rename_i h
      rw [h] at ih
      simp [unrle] at ih ⊢
      exact ih
    · rename_i r b rs h
      rw [h] at ih
      split
      · rename_i hab
        subst hab
        simp only [unrle, List.flatMap_cons] at ih ⊢
        rw [List.replicate_succ, List.cons_append, ih]
      · simp only [unrle, List.flatMap_cons] at ih ⊢
        rw [List.replicate_one, List.singleton_append, ih]

theorem rle_cons_of (a : α) {l : List α} {r : ℕ} {b : α} {rs : List (ℕ × α)}
    (h : rle l = (r, b) :: rs) :
    rle (a :: l) = if a = b then (r + 1, b) :: rs else (1, a) :: (r, b) :: rs := by
  simp only [rle, h]

theorem length_rle_le : ∀ l : List α, (rle l).length ≤ nchg l + 1
  | [] => by simp [rle]
  | [a] => by simp [rle, nchg]
  | a :: b :: l => by
    have ih := length_rle_le (b :: l)
    obtain ⟨r, rs, h⟩ := rle_head b l
    rw [rle_cons_of a h]
    rw [h] at ih
    simp only [nchg]
    split_ifs with hab <;> simp at ih ⊢ <;> omega

theorem rle_fst_le : ∀ (l : List α), ∀ p ∈ rle l, p.1 ≤ l.length
  | [] => by simp [rle]
  | a :: l => by
    have ih := rle_fst_le l
    intro p hp
    simp only [rle] at hp
    split at hp
    · simp at hp; subst hp; simp
    · rename_i r b rs h
      rw [h] at ih
      split at hp
      · simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · have := ih (r, b) (by simp); simp; omega
        · have := ih p (by simp [hp]); simp; omega
      · simp only [List.mem_cons] at hp
        rcases hp with rfl | rfl | hp
        · simp
        · have := ih (r, b) (by simp); simp; omega
        · have := ih p (by simp [hp]); simp; omega

end RLE

/-! ### Counting lists with few changes -/

section Count

variable {α : Type*} [DecidableEq α] [Inhabited α]

/-- The padded run code of a list: the number of runs and the runs themselves, with lengths
truncated at `L` (no truncation happens for lists of length at most `L`). -/
def runCode (m L : ℕ) (l : List α) : Fin (m + 2) × (Fin (m + 1) → Fin (L + 1) × α) :=
  (⟨min (rle l).length (m + 1), by omega⟩, fun i =>
    match (rle l)[i.val]? with
    | some p => (⟨min p.1 L, by omega⟩, p.2)
    | none => (0, default))

/-- **Lists with at most `m` changes and length at most `L` are determined by their run code.** -/
theorem runCode_injOn (m L : ℕ) {l l' : List α} (hl : nchg l ≤ m) (hl' : nchg l' ≤ m)
    (hL : l.length ≤ L) (hL' : l'.length ≤ L) (h : runCode m L l = runCode m L l') : l = l' := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [runCode, Fin.mk.injEq] at h1 h2
  have hr := length_rle_le l
  have hr' := length_rle_le l'
  have hlen : (rle l).length = (rle l').length := by
    rw [min_eq_left (by omega), min_eq_left (by omega)] at h1; exact h1
  have hrle : rle l = rle l' := by
    apply List.ext_getElem hlen
    intro i hi hi'
    have hi2 : i < m + 1 := by omega
    have e := congrFun h2 ⟨i, hi2⟩
    simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] at e
    have hb := rle_fst_le l _ (List.getElem_mem hi)
    have hb' := rle_fst_le l' _ (List.getElem_mem hi')
    simp only [Prod.mk.injEq, Fin.mk.injEq] at e
    rw [min_eq_left (by omega), min_eq_left (by omega)] at e
    exact Prod.ext e.1 e.2
  rw [← unrle_rle l, ← unrle_rle l', hrle]

end Count

/-! ### Double counting over cuts -/

/-- **Fooling-family activity bound.** Let traces `tr j i` (cut `j < G`, input `i`) have length
at most `L` and be injective in `i` at every cut. If `2 (m + 2) ((L + 1) |α|)^{m+1} ≤ |ι|`, some
input has total change count at least `G (m + 1) / 2` over the `G` cuts. -/
theorem fooling_activity_bound {α ι : Type*} [DecidableEq α] [Fintype α] [Inhabited α]
    [Fintype ι] (tr : ℕ → ι → List α) {G L m : ℕ}
    (hlen : ∀ j < G, ∀ i, (tr j i).length ≤ L)
    (hinj : ∀ j < G, Function.Injective (tr j))
    (hF : 2 * ((m + 2) * ((L + 1) * Fintype.card α) ^ (m + 1)) ≤ Fintype.card ι) :
    ∃ i, G * (m + 1) ≤ 2 * ∑ j ∈ Finset.range G, nchg (tr j i) := by
  classical
  set B := (m + 2) * ((L + 1) * Fintype.card α) ^ (m + 1) with hB
  set F := Fintype.card ι with hFdef
  have hBcard : Fintype.card (Fin (m + 2) × (Fin (m + 1) → Fin (L + 1) × α)) = B := by
    simp [Fintype.card_prod, Fintype.card_fin, hB]
  -- at each cut, few inputs have few changes
  have hcol : ∀ j ∈ Finset.range G,
      (m + 1) * F ≤ (m + 1) * B + ∑ i, nchg (tr j i) := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    set few := (Finset.univ : Finset ι).filter fun i => nchg (tr j i) ≤ m
    have hfew : few.card ≤ B := by
      have hmap : Set.InjOn (fun i => runCode m L (tr j i)) few := by
        intro i hi i' hi' h
        have hi1 := (Finset.mem_filter.1 hi).2
        have hi1' := (Finset.mem_filter.1 hi').2
        exact hinj j hj' (runCode_injOn m L hi1 hi1' (hlen j hj' i) (hlen j hj' i') h)
      have := Finset.card_le_card_of_injOn _ (fun i _ => Finset.mem_univ _) hmap
      rw [Finset.card_univ, hBcard] at this
      exact this
    have hsplit := Finset.filter_card_add_filter_neg_card_eq_card
      (s := (Finset.univ : Finset ι)) (fun i => nchg (tr j i) ≤ m)
    rw [Finset.card_univ] at hsplit
    have hmany : (m + 1) * ((Finset.univ : Finset ι).filter fun i => ¬ nchg (tr j i) ≤ m).card ≤
        ∑ i, nchg (tr j i) := by
      calc (m + 1) * ((Finset.univ : Finset ι).filter fun i => ¬ nchg (tr j i) ≤ m).card
          = ∑ i ∈ (Finset.univ : Finset ι).filter (fun i => ¬ nchg (tr j i) ≤ m), (m + 1) := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ i ∈ (Finset.univ : Finset ι).filter (fun i => ¬ nchg (tr j i) ≤ m), nchg (tr j i) :=
            Finset.sum_le_sum fun i hi => by have := (Finset.mem_filter.1 hi).2; omega
        _ ≤ ∑ i, nchg (tr j i) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => Nat.zero_le _)
    calc (m + 1) * F = (m + 1) * few.card +
          (m + 1) * ((Finset.univ : Finset ι).filter fun i => ¬ nchg (tr j i) ≤ m).card := by
          rw [← mul_add, hsplit]
      _ ≤ (m + 1) * B + ∑ i, nchg (tr j i) := add_le_add (Nat.mul_le_mul_left _ hfew) hmany
  -- sum over the cuts
  have htot : G * ((m + 1) * F) ≤ G * ((m + 1) * B) + ∑ i, ∑ j ∈ Finset.range G, nchg (tr j i) := by
    have h1 := Finset.sum_le_sum hcol
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, smul_eq_mul, Finset.sum_comm] at h1
    exact h1
  by_contra hno
  push_neg at hno
  have hsmall : ∀ i, 2 * ∑ j ∈ Finset.range G, nchg (tr j i) + 1 ≤ G * (m + 1) :=
    fun i => by have := hno i; omega
  have hsum : 2 * ∑ i, ∑ j ∈ Finset.range G, nchg (tr j i) + F ≤ F * (G * (m + 1)) := by
    have := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset ι)) => hsmall i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    exact this
  have hFpos : 0 < F := by
    have : 0 < 2 * B := by
      have : 0 < (L + 1) * Fintype.card α := by
        have : 0 < Fintype.card α := Fintype.card_pos
        positivity
      positivity
    omega
  -- 2 · G(m+1)F ≤ 2 · G(m+1)B + 2 Σ ≤ G(m+1)F + F G(m+1) − F
  have hBF : 2 * B ≤ F := hF
  have e1 : 2 * (G * ((m + 1) * F)) ≤ 2 * (G * ((m + 1) * B)) + (F * (G * (m + 1)) - F) := by
    omega
  have e2 : 2 * (G * ((m + 1) * B)) ≤ G * ((m + 1) * F) := by
    calc 2 * (G * ((m + 1) * B)) = G * ((m + 1) * (2 * B)) := by ring
      _ ≤ G * ((m + 1) * F) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hBF)
  have e3 : F * (G * (m + 1)) = G * ((m + 1) * F) := by ring
  omega

/-! ### Interface records of a WCC -/

section WCCTrace

open PVNP.Discrete.SATV PVNP.CrossingSAT PVNP.CrossingSATSets PVNP.CrossingHennie
  PVNP.WCCDepthBound

variable (A : WCC)

/-- The first time the WCC displays an answer on `x` (`0` if it never does). -/
noncomputable def wft (x : List Bool) : ℕ := by
  classical
  exact if h : ∃ s, A.out x s ≠ none then Nat.find h else 0

/-- The interface record at the cut `k`: the states of the two cells adjacent to it. -/
def rec (k : ℤ) (x : List Bool) (t : ℕ) : A.S × A.S :=
  (A.run (A.init x) t (k - 1), A.run (A.init x) t k)

/-- The interface trace at the cut `k`, up to the first answer. -/
noncomputable def wtrace (k : ℤ) (x : List Bool) : List (A.S × A.S) :=
  (List.range (wft A x + 1)).map (rec A k x)

theorem length_wtrace (k : ℤ) (x : List Bool) : (wtrace A k x).length = wft A x + 1 := by
  simp [wtrace]

variable {A}

theorem wft_spec {L : Set (List Bool)} {T : ℕ → ℕ} (hA : A.Decides L T) (x : List Bool) :
    A.out x (wft A x) ≠ none ∧ (∀ s < wft A x, A.out x s = none) ∧ wft A x ≤ T x.length := by
  classical
  obtain ⟨b, ⟨s, hs, hsb, hpre⟩, -⟩ := hA x
  have hex : ∃ s, A.out x s ≠ none := ⟨s, by rw [hsb]; simp⟩
  have hsne : A.out x s ≠ none := by rw [hsb]; simp
  simp only [wft, dif_pos hex]
  refine ⟨Nat.find_spec hex, fun s' hs' => ?_, ?_⟩
  · by_contra hne; exact Nat.find_min hex hs' hne
  · have := Nat.find_min' hex hsne; omega

/-- On a non-member, the answer at the first-answer time is `false`. -/
theorem out_wft_nmem {L : Set (List Bool)} {T : ℕ → ℕ} (hA : A.Decides L T) {x : List Bool}
    (hx : x ∉ L) : A.out x (wft A x) = some false := by
  obtain ⟨hne, hpre, -⟩ := wft_spec hA x
  obtain ⟨b', hb'⟩ := Option.ne_none_iff_exists'.1 hne
  obtain ⟨b, hb, hiff⟩ := hA x
  have e := firstAnswer_unique hb hb' hpre
  rw [hb', ← e]
  cases b
  · rfl
  · exact absurd (hiff.1 rfl) hx

theorem out_false_iff (x : List Bool) (t : ℕ) :
    A.out x t = some false ↔
      (∀ i, A.acc (A.run (A.init x) t i) = false) ∧ ∃ i, A.rej (A.run (A.init x) t i) = true := by
  classical
  simp only [WCC.out, WCC.outCfg, answerOf]
  by_cases ha : ∃ i, A.acc (A.run (A.init x) t i) = true
  · have hl : ¬ ((∀ i, A.acc (A.run (A.init x) t i) = false) ∧
        ∃ i, A.rej (A.run (A.init x) t i) = true) := by
      rintro ⟨h, -⟩
      obtain ⟨i, hi⟩ := ha
      rw [h i] at hi
      exact Bool.false_ne_true hi
    simp only [hl, iff_false]
    simp [ha]
  · push_neg at ha
    have ha' : ∀ i, A.acc (A.run (A.init x) t i) = false := fun i => by simpa using ha i
    by_cases hr : ∃ i, A.rej (A.run (A.init x) t i) = true
    · simp [ha, hr]
    · simp [ha, hr]

/-- **Splicing at a cut.** If the interface records of `x` and `y` at the cut `k` agree before
time `τ`, and `z` starts as `x` left of `k` and as `y` right of it, then up to time `τ` the run of
`z` is the run of `x` left of `k` and the run of `y` right of it. -/
theorem splice (k : ℤ) {x y z : List Bool}
    (hzl : ∀ i < k, A.init z i = A.init x i) (hzr : ∀ i, k ≤ i → A.init z i = A.init y i)
    (τ : ℕ) (hrec : ∀ t < τ, rec A k x t = rec A k y t) :
    ∀ t ≤ τ, (∀ i < k, A.run (A.init z) t i = A.run (A.init x) t i) ∧
      (∀ i, k ≤ i → A.run (A.init z) t i = A.run (A.init y) t i) := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨fun i hi => by simpa [WCC.run] using hzl i hi,
      fun i hi => by simpa [WCC.run] using hzr i hi⟩
  | succ t ih =>
    intro ht
    obtain ⟨hl, hr⟩ := ih (by omega)
    have hrt := hrec t (by omega)
    simp only [rec, Prod.mk.injEq] at hrt
    obtain ⟨hr1, hr2⟩ := hrt
    constructor
    · intro i hi
      rw [A.run_succ, A.run_succ]
      simp only [WCC.step]
      rw [hl (i - 1) (by omega), hl i hi]
      by_cases hik : i + 1 < k
      · rw [hl (i + 1) hik]
      · have e : i + 1 = k := by omega
        rw [e, hr k le_rfl, ← hr2]
    · intro i hi
      rw [A.run_succ, A.run_succ]
      simp only [WCC.step]
      rw [hr i hi, hr (i + 1) (by omega)]
      by_cases hik : k ≤ i - 1
      · rw [hr (i - 1) hik]
      · have e : i - 1 = k - 1 := by omega
        rw [e, hl (k - 1) (by omega), hr1]

end WCCTrace

/-! ### The antichain set family -/

section SetFamily

open PVNP.Discrete.SATV PVNP.CrossingSAT PVNP.CrossingSATSets PVNP.CrossingHennie
  PVNP.WCCDepthBound

variable {A : WCC}

theorem getD_setLeft (n g : ℕ) (S S' S'' : Finset (Pt n)) (j : ℕ)
    (hj : j < 3 * n * 2 ^ n + 3 * n * g) :
    (encSet n g S S').getD j false = (encSet n g S S'').getD j false := by
  have hA : (partSA S ++ partP n g).length = 3 * n * 2 ^ n + 3 * n * g := by
    rw [List.length_append, length_partSA, length_partP]
  rw [encSet_layout, encSet_layout,
    List.getD_append (partSA S ++ partP n g) (partSB S') false j (by omega),
    List.getD_append (partSA S ++ partP n g) (partSB S'') false j (by omega)]

theorem getD_setRight (n g : ℕ) (S S'' S' : Finset (Pt n)) (j : ℕ) (hj : 3 * n * 2 ^ n ≤ j) :
    (encSet n g S S').getD j false = (encSet n g S'' S').getD j false := by
  have hA : (partSA S).length = 3 * n * 2 ^ n := length_partSA S
  have hA' : (partSA S'').length = 3 * n * 2 ^ n := length_partSA S''
  rw [encSet_layout, encSet_layout, List.append_assoc, List.append_assoc,
    List.getD_append_right (partSA S) (partP n g ++ partSB S') false j (by omega),
    List.getD_append_right (partSA S'') (partP n g ++ partSB S') false j (by omega), hA, hA']

theorem init_setLeft (n g j : ℕ) (hj : j ≤ 3 * n * g) (S S' S'' : Finset (Pt n)) :
    ∀ i < cutSet n j, A.init (encSet n g S S') i = A.init (encSet n g S S'') i := by
  intro i hi
  refine init_agree A (by rw [length_encSet, length_encSet]) (lo := i) (hi := i)
    (fun k hk1 hk2 => getD_setLeft n g S S' S'' k ?_) i le_rfl le_rfl
  unfold cutSet at hi
  generalize 3 * n * 2 ^ n = P at hi ⊢
  generalize 3 * n * g = Q at hj ⊢
  omega

theorem init_setRight (n g j : ℕ) (S S'' S' : Finset (Pt n)) :
    ∀ i, cutSet n j ≤ i → A.init (encSet n g S S') i = A.init (encSet n g S'' S') i := by
  intro i hi
  refine init_agree A (by rw [length_encSet, length_encSet]) (lo := i) (hi := i)
    (fun k hk1 hk2 => getD_setRight n g S S'' S' k ?_) i le_rfl le_rfl
  unfold cutSet at hi
  generalize 3 * n * 2 ^ n = P at hi ⊢
  omega

/-- A first answer `false` makes the input a non-member. -/
theorem nmem_of_first_false {L : Set (List Bool)} {T : ℕ → ℕ} (hA : A.Decides L T)
    {w : List Bool} {m : ℕ} (hpre : ∀ s < m, A.out w s = none) (hm : A.out w m = some false) :
    w ∉ L := by
  obtain ⟨b, hb, hiff⟩ := hA w
  have e := firstAnswer_unique hb hm hpre
  intro hw
  have := hiff.2 hw
  rw [e] at this
  exact Bool.false_ne_true this

/-- **Equal interface traces of two diagonal instances force comparable sets.** If the
(unsatisfiable) instances `(S, S)` and `(S', S')` have equal interface traces at a cut in the
padding, then `S ⊆ S'` or `S' ⊆ S`. Both hybrids `(S, S')` and `(S', S)` run as the halves of
the two diagonal runs up to their common first-answer time. The rejecting cell of `(S, S)` lies
on one side of the cut, so one hybrid rejects, and the hybrid `(S, S')` is satisfiable unless
`S ⊆ S'`. -/
theorem trace_comparable {T : ℕ → ℕ} (hA : A.Decides SAT_dense T) {n g j : ℕ} (hn : 1 ≤ n)
    (hj : j ≤ 3 * n * g) (S S' : Finset (Pt n))
    (h : wtrace A (cutSet n j) (encSet n g S S) = wtrace A (cutSet n j) (encSet n g S' S')) :
    S ⊆ S' ∨ S' ⊆ S := by
  classical
  set k := cutSet n j with hk
  set x := encSet n g S S with hx
  set y := encSet n g S' S' with hy
  have hlen := congrArg List.length h
  rw [length_wtrace, length_wtrace] at hlen
  have hm : wft A x = wft A y := by omega
  have hrec : ∀ t < wft A x + 1, rec A k x t = rec A k y t := by
    unfold wtrace at h
    rw [← hm] at h
    intro t ht
    exact List.map_inj_left.1 h t (List.mem_range.2 ht)
  set m := wft A x with hmdef
  -- the two hybrids
  have hz := splice (A := A) k (x := x) (y := y) (z := encSet n g S S')
    (init_setLeft n g j hj S S' S) (init_setRight n g j S S' S') m
    (fun t ht => hrec t (by omega))
  have hz' := splice (A := A) k (x := y) (y := x) (z := encSet n g S' S)
    (init_setLeft n g j hj S' S S') (init_setRight n g j S' S S) m
    (fun t ht => (hrec t (by omega)).symm)
  -- the diagonal runs
  have hxn : x ∉ SAT_dense := encSet_diag_nmem n g hn S
  have hyn : y ∉ SAT_dense := encSet_diag_nmem n g hn S'
  obtain ⟨-, hxpre, -⟩ := wft_spec hA x
  obtain ⟨-, hypre, -⟩ := wft_spec hA y
  have hxm : A.out x m = some false := out_wft_nmem hA hxn
  have hym : A.out y m = some false := by rw [hm]; exact out_wft_nmem hA hyn
  have hypre' : ∀ s < m, A.out y s = none := fun s hs => hypre s (by omega)
  rw [out_false_iff] at hxm hym
  obtain ⟨hxacc, p, hp⟩ := hxm
  obtain ⟨hyacc, -⟩ := hym
  -- silence of both hybrids before `m`
  have hsil : ∀ s < m, A.out (encSet n g S S') s = none ∧ A.out (encSet n g S' S) s = none := by
    intro s hs
    have hxs := (out_none_iff A x s).1 (hxpre s hs)
    have hys := (out_none_iff A y s).1 (hypre' s hs)
    obtain ⟨hzl, hzr⟩ := hz s hs.le
    obtain ⟨hzl', hzr'⟩ := hz' s hs.le
    constructor
    · rw [out_none_iff]
      intro i
      by_cases hi : i < k
      · rw [hzl i hi]; exact hxs i
      · rw [hzr i (by omega)]; exact hys i
    · rw [out_none_iff]
      intro i
      by_cases hi : i < k
      · rw [hzl' i hi]; exact hys i
      · rw [hzr' i (by omega)]; exact hxs i
  obtain ⟨hzl, hzr⟩ := hz m le_rfl
  obtain ⟨hzl', hzr'⟩ := hz' m le_rfl
  by_cases hpk : p < k
  · -- the hybrid `(S, S')` rejects
    left
    have hrej : A.out (encSet n g S S') m = some false := by
      rw [out_false_iff]
      refine ⟨fun i => ?_, p, by rw [hzl p hpk]; exact hp⟩
      by_cases hi : i < k
      · rw [hzl i hi]; exact hxacc i
      · rw [hzr i (by omega)]; exact hyacc i
    have hn' := nmem_of_first_false hA (fun s hs => (hsil s hs).1) hrej
    rw [encSet_mem_iff n g hn] at hn'
    intro w hw
    by_contra hw'
    exact hn' ⟨w, hw, hw'⟩
  · -- the hybrid `(S', S)` rejects
    right
    have hrej : A.out (encSet n g S' S) m = some false := by
      rw [out_false_iff]
      refine ⟨fun i => ?_, p, by rw [hzr' p (by omega)]; exact hp⟩
      by_cases hi : i < k
      · rw [hzl' i hi]; exact hyacc i
      · rw [hzr' i (by omega)]; exact hxacc i
    have hn' := nmem_of_first_false hA (fun s hs => (hsil s hs).2) hrej
    rw [encSet_mem_iff n g hn] at hn'
    intro w hw
    by_contra hw'
    exact hn' ⟨w, hw, hw'⟩

/-- The antichain of half-size sets of points. -/
abbrev Half (n : ℕ) := {S : Finset (Pt n) // S.card = 2 ^ (n - 1)}

/-- **Injective interface traces** on the antichain, at every cut in the padding. -/
theorem trace_injective {T : ℕ → ℕ} (hA : A.Decides SAT_dense T) {n g j : ℕ} (hn : 1 ≤ n)
    (hj : j ≤ 3 * n * g) :
    Function.Injective fun S : Half n => wtrace A (cutSet n j) (encSet n g S.1 S.1) := by
  intro S S' h
  rcases trace_comparable hA hn hj S.1 S'.1 h with h1 | h1
  · exact Subtype.ext (Finset.eq_of_subset_of_card_le h1 (by rw [S.2, S'.2]))
  · exact (Subtype.ext (Finset.eq_of_subset_of_card_le h1 (by rw [S.2, S'.2]))).symm

theorem card_half (n : ℕ) : Fintype.card (Half n) = (2 ^ n).choose (2 ^ (n - 1)) := by
  rw [Fintype.card_finset_len]
  simp [Pt]

/-- **Interface activity of every WCC deciding SAT.** Let a WCC decide `SAT_dense` within `T`, and
let `m` satisfy `2 (m + 2) ((T(N) + 2) |S|²)^{m+1} ≤ C(2ⁿ, 2ⁿ⁻¹)`, where `N = 3n(2·2ⁿ + g)` is
the length of the set-family instances and `|S|` the number of states. Then some diagonal
instance `(S, S)` with `|S| = 2ⁿ⁻¹` has total interface activity, the number of changes of the
interface records summed over the `3ng + 1` cuts in the padding up to the first answer, at least
`(3ng + 1)(m + 1)/2`. -/
theorem interface_activity {T : ℕ → ℕ} (hA : A.Decides SAT_dense T) {n g m : ℕ} (hn : 1 ≤ n)
    (hF : 2 * ((m + 2) * ((T (3 * n * (2 * 2 ^ n + g)) + 2) * Fintype.card (A.S × A.S)) ^ (m + 1))
      ≤ (2 ^ n).choose (2 ^ (n - 1))) :
    ∃ S : Finset (Pt n), S.card = 2 ^ (n - 1) ∧
      (3 * n * g + 1) * (m + 1) ≤
        2 * ∑ j ∈ Finset.range (3 * n * g + 1), nchg (wtrace A (cutSet n j) (encSet n g S S)) := by
  classical
  haveI : Inhabited (A.S × A.S) := ⟨(A.blank, A.blank)⟩
  obtain ⟨S, hS⟩ := fooling_activity_bound (α := A.S × A.S) (ι := Half n)
    (fun j S => wtrace A (cutSet n j) (encSet n g S.1 S.1)) (G := 3 * n * g + 1)
    (L := T (3 * n * (2 * 2 ^ n + g)) + 1) (m := m)
    (fun j _ S => by
      rw [length_wtrace]
      have := (wft_spec hA (encSet n g S.1 S.1)).2.2
      rw [length_encSet] at this
      omega)
    (fun j hj => trace_injective hA hn (by omega))
    (by rw [card_half]; exact hF)
  exact ⟨S.1, S.2, hS⟩

/-! ### The bit-length form -/

theorem two_mul_le_two_pow : ∀ M : ℕ, 1 ≤ M → 2 * M ≤ 2 ^ M
  | 0, h => absurd h (by norm_num)
  | 1, _ => by norm_num
  | M + 2, _ => by
    have ih := two_mul_le_two_pow (M + 1) (by omega)
    rw [pow_succ]
    omega

/-- `2^M ≤ C(2M, M)`. -/
theorem two_pow_le_centralBinom (M : ℕ) : 2 ^ M ≤ Nat.centralBinom M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have h4 := Nat.four_pow_le_two_mul_self_mul_centralBinom M hM
    have h2 := two_mul_le_two_pow M hM
    have hpos : 0 < 2 ^ M := Nat.two_pow_pos M
    have e : 4 ^ M = 2 ^ M * 2 ^ M := by rw [← mul_pow]; norm_num
    rw [e] at h4
    have : 2 ^ M * 2 ^ M ≤ 2 ^ M * Nat.centralBinom M :=
      h4.trans (Nat.mul_le_mul_right _ h2)
    exact Nat.le_of_mul_le_mul_left this hpos

theorem choose_half_ge {n : ℕ} (hn : 1 ≤ n) : 2 ^ 2 ^ (n - 1) ≤ (2 ^ n).choose (2 ^ (n - 1)) := by
  have e : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  rw [e, ← Nat.centralBinom_eq_two_mul_choose]
  exact two_pow_le_centralBinom _

/-- **Interface activity, bit-length form.** Let a WCC with state set `S` decide `SAT_dense`
within `T`, and let `b` bound the bit length of `(T(N) + 2)|S|²`, with `N = 3n(2·2ⁿ + g)`. Then for
every `m` with `(m + 1)(b + 1) + 1 ≤ 2ⁿ⁻¹`, some diagonal instance of the antichain has total
interface activity at least `(3ng + 1)(m + 1)/2`. With `g = 2ⁿ` (`N = 9n2ⁿ`) and
`m + 1 = ⌊(2ⁿ⁻¹ − 1)/(b + 1)⌋` this is `Ω(N² / (log N · log((T(N) + 2)|S|²)))`. -/
theorem interface_activity_bits {T : ℕ → ℕ} (hA : A.Decides SAT_dense T) {n g m b : ℕ}
    (hn : 1 ≤ n)
    (hb : (T (3 * n * (2 * 2 ^ n + g)) + 2) * Fintype.card (A.S × A.S) ≤ 2 ^ b)
    (hm : (m + 1) * (b + 1) + 1 ≤ 2 ^ (n - 1)) :
    ∃ S : Finset (Pt n), S.card = 2 ^ (n - 1) ∧
      (3 * n * g + 1) * (m + 1) ≤
        2 * ∑ j ∈ Finset.range (3 * n * g + 1), nchg (wtrace A (cutSet n j) (encSet n g S S)) := by
  apply interface_activity hA hn
  set K := (T (3 * n * (2 * 2 ^ n + g)) + 2) * Fintype.card (A.S × A.S)
  have h1 : m + 2 ≤ 2 ^ (m + 1) := Nat.lt_two_pow_self
  have h2 : K ^ (m + 1) ≤ (2 ^ b) ^ (m + 1) := Nat.pow_le_pow_left hb _
  calc 2 * ((m + 2) * K ^ (m + 1)) ≤ 2 * (2 ^ (m + 1) * (2 ^ b) ^ (m + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
    _ = 2 ^ ((m + 1) * (b + 1) + 1) := by
        rw [← pow_mul, ← pow_add, ← pow_succ']
        congr 1
        ring
    _ ≤ 2 ^ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) hm
    _ ≤ (2 ^ n).choose (2 ^ (n - 1)) := choose_half_ge hn
  exact le_rfl

end SetFamily

end PVNP.InterfaceComplexity
