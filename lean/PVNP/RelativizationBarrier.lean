import PVNP.LandscapeAccess

/-!
# The relativization barrier in the query model (#100)

Baker, Gill and Solovay (SIAM J. Comput. 4 (1975) 431–442) showed that there are oracles `A`
and `B` with `P^A = NP^A` and `P^B ≠ NP^B`. A proof method that works unchanged when every
machine is given the same oracle (a *relativizing* method) therefore cannot settle `P` versus
`NP` in either direction.

This module proves both oracle constructions for **uniform polynomial query algorithms**: the
adaptive batched strategies `Strat` of `LandscapeAccess`, with queries to an oracle
`O : List Bool → Bool`. A Turing machine running for `B` steps with an oracle tape induces such
a strategy that makes at most `B` queries, each of length at most `B` (`Bounded`). Between
queries the strategies may compute anything, so lower bounds proved here are lower bounds on
oracle *access*, and they apply to every machine model whose oracle access is charged in this way.

**The separating oracle (the `P^B ≠ NP^B` half), proved.** `bgs_separation`: for every sequence
`D i` of deterministic algorithms with polynomial bounds `p i` (any enumeration of polynomial-time
oracle machines is such a sequence), the diagonal oracle `diagOracle p D` defeats every `D i` on
the test language `Lang O = {n | O contains a string of length n}`. The same language has
one-query verifiers (`verify_run`, `verify_bounded`): a nondeterministic algorithm guesses the
string and queries it.

**The collapsing oracle (the `P^A = NP^A` half), query core proved.** `selfOracle_pad`: for every
sequence `N i` of nondeterministic algorithms with polynomial bounds `q i`, the self-referential
oracle `selfOracle q N` contains the padded word `pad i x (q i |x|)` exactly when `N i` accepts
`x` relative to the same oracle. So every language accepted by a member of the family is decided
by the one-query deterministic strategy `verify (pad i x t)` (`collapse`), whose single query has
length `i + 2|x| + t + 3` (`length_pad`). The definition is well founded because every query of
`N i` on `x` is shorter than the padded word (`upto`, `upto_eq_self`).

**Scope.** The collapse gives `NP^A ⊆ P^A` for oracle Turing machines once the padding map
`x ↦ pad i x (q i |x|)` is known to be polynomial-time computable. That routine machine
construction is not formalized here (the repository has no oracle Turing machines); it is the
only step of Baker–Gill–Solovay's `P^A = NP^A` half outside this module. The separation half is
complete for every machine whose oracle access is bounded as in `Bounded`.

**Consequence for this repository.** The landscape-access lower bounds (`LandscapeAccess.needle_cost`,
`LandscapeAccess.effDim_needle`, `RecursiveElimination.elimination_dimensional_lock`) are query
lower bounds of exactly the separating kind. Relative to the collapsing oracle every
nondeterministic query problem of the family costs one query, so these arguments cannot by
themselves separate `P_TM` from `NP_TM`.
-/

namespace PVNP.Relativization

open PVNP.LandscapeAccess Finset

/-- An oracle: a set of binary strings, given by its indicator. -/
abbrev Oracle := List Bool → Bool

/-- Adaptive batched oracle query algorithms. -/
abbrev QStrat := Strat (List Bool) Bool

/-- `S` makes at most `B` queries, each of length at most `B`, on every oracle. An oracle Turing
machine that runs for `B` steps satisfies this, since every query is written on its query tape. -/
def Bounded (B : ℕ) (S : QStrat) : Prop :=
  ∀ O : Oracle, S.cost O ≤ B ∧ ∀ q ∈ S.seen O, q.length ≤ B

/-! ## Polynomials stay below `2ⁿ` -/

/-- A natural-coefficient polynomial is eventually smaller than `2ⁿ`. -/
theorem poly_lt_two_pow (p : Polynomial ℕ) : ∃ N, ∀ n ≥ N, p.eval n < 2 ^ n := by
  set d := p.natDegree
  set A := p.eval 1
  have hbound : ∀ n ≥ 1, p.eval n ≤ A * n ^ d := by
    intro n hn
    rw [Polynomial.eval_eq_sum_range, show A = p.eval 1 from rfl, Polynomial.eval_eq_sum_range,
      Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    rw [one_pow, mul_one]
    exact Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)).const_mul
    ((A : ℝ) + 1)
  rw [mul_zero] at ht
  have hev : ∀ᶠ n : ℕ in Filter.atTop, ((A : ℝ) + 1) * ((n : ℝ) ^ d / 2 ^ n) < 1 :=
    ht.eventually (gt_mem_nhds one_pos)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max N 1, fun n hn => ?_⟩
  have h1 := hN n (le_of_max_le_left hn)
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  rw [← mul_div_assoc, div_lt_one hpos] at h1
  have h3 : ((A * n ^ d : ℕ) : ℝ) < 2 ^ n := by
    have : ((A * n ^ d : ℕ) : ℝ) ≤ ((A : ℝ) + 1) * (n : ℝ) ^ d := by
      push_cast
      have : (0 : ℝ) ≤ (n : ℝ) ^ d := by positivity
      nlinarith
    exact lt_of_le_of_lt this h1
  have h4 : A * n ^ d < 2 ^ n := by exact_mod_cast h3
  exact lt_of_le_of_lt (hbound n hn1) h4

/-! ## Strings of a given length -/

/-- All binary strings of length `m`. -/
def strs (m : ℕ) : Finset (List Bool) := (univ : Finset (Fin m → Bool)).image List.ofFn

theorem card_strs (m : ℕ) : (strs m).card = 2 ^ m := by
  rw [strs, card_image_of_injective _ List.ofFn_injective, card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

theorem length_of_mem_strs {m : ℕ} {w : List Bool} (h : w ∈ strs m) : w.length = m := by
  obtain ⟨f, -, rfl⟩ := mem_image.1 h
  exact List.length_ofFn

/-- Fewer than `2^m` strings miss some string of length `m`. -/
theorem exists_fresh (m : ℕ) (s : Finset (List Bool)) (h : s.card < 2 ^ m) :
    ∃ w : List Bool, w.length = m ∧ w ∉ s := by
  rw [← card_strs m] at h
  obtain ⟨w, hw, hws⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨w, length_of_mem_strs hw, hws⟩

/-! ## One-query verification -/

/-- Query the single string `w` and accept iff it lies in the oracle. -/
def verify (w : List Bool) : QStrat :=
  Strat.probe {w} fun v => Strat.done (v ⟨w, Finset.mem_singleton_self w⟩)

theorem verify_run (O : Oracle) (w : List Bool) : (verify w).run O = O w := rfl

theorem verify_bounded (w : List Bool) : Bounded (w.length + 1) (verify w) := by
  intro O
  refine ⟨by simp [verify, Strat.cost], fun q hq => ?_⟩
  simp only [verify, Strat.seen, Finset.union_empty, Finset.mem_singleton] at hq
  subst hq
  omega

/-- The test language of Baker, Gill and Solovay: the lengths at which `O` contains a string. -/
def Lang (O : Oracle) : Set ℕ := {n | ∃ w : List Bool, w.length = n ∧ O w = true}

/-- `Lang O` has one-query nondeterministic verifiers: guess `w` and query it. -/
theorem mem_Lang_iff_verify (O : Oracle) (n : ℕ) :
    n ∈ Lang O ↔ ∃ w : List Bool, w.length = n ∧ (verify w).run O = true := Iff.rfl

/-! ## The separating oracle -/

section Separation

variable (p : ℕ → Polynomial ℕ) (D : ℕ → ℕ → QStrat)

/-- A threshold beyond which `p i` stays below `2ⁿ`. -/
noncomputable def thr (i : ℕ) : ℕ := Classical.choose (poly_lt_two_pow (p i))

theorem thr_spec (i n : ℕ) (h : thr p i ≤ n) : (p i).eval n < 2 ^ n :=
  Classical.choose_spec (poly_lt_two_pow (p i)) n h

/-- The diagonalization lengths: stage `i + 1` lies beyond every query of stage `i`. -/
noncomputable def len : ℕ → ℕ
  | 0 => thr p 0
  | i + 1 => max (thr p (i + 1)) (max (len i) ((p i).eval (len i)) + 1)

theorem thr_le_len (i : ℕ) : thr p i ≤ len p i := by
  cases i with
  | zero => exact le_rfl
  | succ i => exact le_max_left _ _

theorem len_lt_succ (i : ℕ) : len p i < len p (i + 1) := by
  show len p i < max _ _
  have := le_max_left (len p i) ((p i).eval (len p i))
  omega

theorem eval_lt_len_succ (i : ℕ) : (p i).eval (len p i) < len p (i + 1) := by
  show _ < max _ _
  have := le_max_right (len p i) ((p i).eval (len p i))
  omega

theorem len_strictMono : StrictMono (len p) := strictMono_nat_of_lt_succ (len_lt_succ p)

theorem le_len (i : ℕ) : i ≤ len p i := (len_strictMono p).id_le i

/-- Every later stage lies beyond the queries of stage `i`. -/
theorem eval_lt_len {i k : ℕ} (h : i < k) : (p i).eval (len p i) < len p k :=
  lt_of_lt_of_le (eval_lt_len_succ p i) ((len_strictMono p).monotone h)

/-- The oracle containing exactly the strings of `c`. -/
def orc (c : List (List Bool)) : Oracle := fun x => decide (x ∈ c)

open Classical in
/-- The string added at stage `i`, given the strings `c` chosen before: none if `D i` accepts
`len i`, and otherwise a string of length `len i` that `D i` does not query. -/
noncomputable def pick (i : ℕ) (c : List (List Bool)) : List (List Bool) :=
  if (D i (len p i)).run (orc c) = true then []
  else if h : ∃ w : List Bool, w.length = len p i ∧ w ∉ (D i (len p i)).seen (orc c) then
    [Classical.choose h]
  else []

/-- The strings chosen before stage `j`. -/
noncomputable def chosen : ℕ → List (List Bool)
  | 0 => []
  | i + 1 => chosen i ++ pick p D i (chosen i)

/-- The diagonal oracle. A chosen string of length `ℓ` is chosen at a stage below `ℓ + 1`. -/
noncomputable def diagOracle : Oracle := fun x => decide (x ∈ chosen p D (x.length + 1))

theorem mem_chosen {j : ℕ} {x : List Bool} :
    x ∈ chosen p D j ↔ ∃ k < j, x ∈ pick p D k (chosen p D k) := by
  induction j with
  | zero => simp [chosen]
  | succ j ih =>
    simp only [chosen, List.mem_append, ih]
    constructor
    · rintro (⟨k, hk, hx⟩ | hx)
      · exact ⟨k, by omega, hx⟩
      · exact ⟨j, by omega, hx⟩
    · rintro ⟨k, hk, hx⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact Or.inl ⟨k, hk, hx⟩
      · exact Or.inr hx

theorem spec_of_mem_pick {k : ℕ} {c : List (List Bool)} {x : List Bool}
    (h : x ∈ pick p D k c) :
    x.length = len p k ∧ x ∉ (D k (len p k)).seen (orc c) ∧
      (D k (len p k)).run (orc c) = false := by
  unfold pick at h
  split_ifs at h with h1 h2
  · simp at h
  · simp only [List.mem_singleton] at h
    subst h
    exact ⟨(Classical.choose_spec h2).1, (Classical.choose_spec h2).2, by simpa using h1⟩
  · simp at h

theorem mem_diag_of_mem_pick {k : ℕ} {x : List Bool} (h : x ∈ pick p D k (chosen p D k)) :
    diagOracle p D x = true := by
  have hl := (spec_of_mem_pick p D h).1
  simp only [diagOracle, decide_eq_true_eq]
  exact (mem_chosen p D).2 ⟨k, by have := le_len p k; omega, h⟩

/-- `D i` runs on the final oracle as on the oracle of its own stage. -/
theorem run_diag (hD : ∀ i n, Bounded ((p i).eval n) (D i n)) (i : ℕ) :
    (D i (len p i)).run (diagOracle p D) = (D i (len p i)).run (orc (chosen p D i)) := by
  have key : ∀ x ∈ (D i (len p i)).seen (orc (chosen p D i)),
      orc (chosen p D i) x = diagOracle p D x := by
    intro x hx
    have hxlen : x.length ≤ (p i).eval (len p i) := (hD i (len p i) (orc (chosen p D i))).2 x hx
    by_cases hc : x ∈ chosen p D i
    · obtain ⟨k, -, hxk⟩ := (mem_chosen p D).1 hc
      rw [mem_diag_of_mem_pick p D hxk]
      simp [orc, hc]
    · have hnot : x ∉ chosen p D (x.length + 1) := by
        intro hm
        obtain ⟨k, -, hxk⟩ := (mem_chosen p D).1 hm
        obtain ⟨hl, hseen, -⟩ := spec_of_mem_pick p D hxk
        rcases lt_trichotomy k i with hki | rfl | hik
        · exact hc ((mem_chosen p D).2 ⟨k, hki, hxk⟩)
        · exact hseen hx
        · have := eval_lt_len p hik
          omega
      simp [orc, diagOracle, hc, hnot]
  exact (Strat.run_eq_of_agree _ key).1

/-- When `D i` rejects at its stage, a fresh string is chosen. -/
theorem exists_mem_pick (hD : ∀ i n, Bounded ((p i).eval n) (D i n)) {i : ℕ}
    {c : List (List Bool)} (h : (D i (len p i)).run (orc c) = false) :
    ∃ w, w ∈ pick p D i c := by
  have hex : ∃ w : List Bool, w.length = len p i ∧ w ∉ (D i (len p i)).seen (orc c) := by
    apply exists_fresh
    calc ((D i (len p i)).seen (orc c)).card ≤ (D i (len p i)).cost (orc c) :=
          Strat.card_seen_le_cost _ _
      _ ≤ (p i).eval (len p i) := (hD i (len p i) (orc c)).1
      _ < 2 ^ len p i := thr_spec p i _ (thr_le_len p i)
  refine ⟨Classical.choose hex, ?_⟩
  unfold pick
  rw [if_neg (by simp [h]), dif_pos hex]
  exact List.mem_singleton_self _

/-- The test language at the stage lengths: `len i ∈ Lang` iff stage `i` chose a string. -/
theorem len_mem_iff (i : ℕ) :
    len p i ∈ Lang (diagOracle p D) ↔ ∃ w, w ∈ pick p D i (chosen p D i) := by
  constructor
  · rintro ⟨w, hw, hO⟩
    simp only [diagOracle, decide_eq_true_eq] at hO
    obtain ⟨k, -, hwk⟩ := (mem_chosen p D).1 hO
    have hk : k = i := (len_strictMono p).injective ((spec_of_mem_pick p D hwk).1.symm.trans hw)
    subst hk
    exact ⟨w, hwk⟩
  · rintro ⟨w, hw⟩
    exact ⟨w, (spec_of_mem_pick p D hw).1, mem_diag_of_mem_pick p D hw⟩

/-- **Baker–Gill–Solovay, separating oracle.** Every algorithm of the sequence answers wrongly
on the test language of the diagonal oracle at its own stage length. -/
theorem bgs_separation (hD : ∀ i n, Bounded ((p i).eval n) (D i n)) (i : ℕ) :
    ((D i (len p i)).run (diagOracle p D) = true ↔ len p i ∉ Lang (diagOracle p D)) := by
  rw [run_diag p D hD i, len_mem_iff]
  cases hr : (D i (len p i)).run (orc (chosen p D i)) with
  | false =>
    obtain ⟨w, hw⟩ := exists_mem_pick p D hD hr
    simp only [Bool.false_eq_true, false_iff, not_not]
    exact ⟨w, hw⟩
  | true =>
    have hnil : pick p D i (chosen p D i) = [] := by
      unfold pick
      rw [if_pos hr]
    simp [hnil]

/-- **An oracle separating polynomial query determinism from one-query nondeterminism.** No
member of a sequence of polynomially bounded deterministic algorithms decides the test language
of the diagonal oracle, although that language has one-query verifiers (`mem_Lang_iff_verify`). -/
theorem exists_separating_oracle (hD : ∀ i n, Bounded ((p i).eval n) (D i n)) :
    ∃ O : Oracle, ∀ i, ¬ ∀ n, ((D i n).run O = true ↔ n ∈ Lang O) := by
  refine ⟨diagOracle p D, fun i h => ?_⟩
  have h1 := bgs_separation p D hD i
  have h2 := h (len p i)
  tauto

end Separation

/-! ## The collapsing oracle -/

/-- Pair encoding of a word: `b ↦ 1b`, terminated by `00`. -/
def enc : List Bool → List Bool
  | [] => [false, false]
  | b :: x => true :: b :: enc x

/-- The padded word `1^i 0 ⟨x⟩ 1^t` naming machine `i`, input `x` and time `t`. -/
def pad (i : ℕ) (x : List Bool) (t : ℕ) : List Bool :=
  List.replicate i true ++ false :: (enc x ++ List.replicate t true)

theorem enc_append_inj : ∀ {x x' r r' : List Bool}, enc x ++ r = enc x' ++ r' → x = x' ∧ r = r'
  | [], [], r, r', h => by simpa [enc] using h
  | [], _ :: _, _, _, h => by simp [enc] at h
  | _ :: _, [], _, _, h => by simp [enc] at h
  | b :: x, b' :: x', r, r', h => by
    simp only [enc, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨hb, h⟩ := h
    obtain ⟨hx, hr⟩ := enc_append_inj h
    exact ⟨by rw [hb, hx], hr⟩

theorem replicate_false_inj : ∀ {i i' : ℕ} {r r' : List Bool},
    List.replicate i true ++ false :: r = List.replicate i' true ++ false :: r' → i = i' ∧ r = r'
  | 0, 0, r, r', h => by simpa using h
  | 0, _ + 1, _, _, h => by simp [List.replicate_succ] at h
  | _ + 1, 0, _, _, h => by simp [List.replicate_succ] at h
  | i + 1, i' + 1, r, r', h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨h1, h2⟩ := replicate_false_inj h
    exact ⟨by rw [h1], h2⟩

theorem pad_inj {i i' : ℕ} {x x' : List Bool} {t t' : ℕ} (h : pad i x t = pad i' x' t') :
    i = i' ∧ x = x' ∧ t = t' := by
  obtain ⟨hi, h⟩ := replicate_false_inj h
  obtain ⟨hx, h⟩ := enc_append_inj h
  exact ⟨hi, hx, by simpa using congrArg List.length h⟩

theorem length_enc (x : List Bool) : (enc x).length = 2 * x.length + 2 := by
  induction x with
  | nil => rfl
  | cons b x ih => simp only [enc, List.length_cons, ih]; ring

theorem length_pad (i : ℕ) (x : List Bool) (t : ℕ) :
    (pad i x t).length = i + 2 * x.length + t + 3 := by
  simp only [pad, List.length_append, List.length_replicate, List.length_cons, length_enc]
  ring

section Collapse

variable (q : ℕ → Polynomial ℕ) (N : ℕ → List Bool → List Bool → QStrat)

/-- The defining clause at `s` relative to `O`: `s` names machine `i`, input `x` and its time
bound, and some witness of length at most the time bound makes `N i` accept `x`. -/
def Clause (O : Oracle) (s : List Bool) : Prop :=
  ∃ i x, s = pad i x ((q i).eval x.length) ∧
    ∃ w : List Bool, w.length ≤ (q i).eval x.length ∧ (N i x w).run O = true

open Classical in
/-- The self-referential oracle on strings shorter than `m`, by recursion on `m`. -/
noncomputable def upto : ℕ → Oracle
  | 0 => fun _ => false
  | m + 1 => fun s => if s.length < m then upto m s else decide (s.length = m ∧ Clause q N (upto m) s)

/-- The self-referential (collapsing) oracle. -/
noncomputable def selfOracle : Oracle := fun s => upto q N (s.length + 1) s

theorem upto_stable (m : ℕ) : ∀ (k : ℕ) (s : List Bool), s.length < m →
    upto q N (m + k) s = upto q N m s := by
  intro k
  induction k with
  | zero => intro s _; rfl
  | succ k ih =>
    intro s hs
    rw [← Nat.add_assoc]
    simp only [upto]
    rw [if_pos (by omega), ih s hs]

theorem upto_eq_self (m : ℕ) (s : List Bool) (hs : s.length < m) :
    upto q N m s = selfOracle q N s := by
  obtain ⟨k, rfl⟩ : ∃ k, m = s.length + 1 + k := ⟨m - (s.length + 1), by omega⟩
  exact upto_stable q N (s.length + 1) k s (by omega)

/-- **Baker–Gill–Solovay, collapsing oracle (query core).** The self-referential oracle contains
the padded word of `(i, x)` exactly when `N i` accepts `x` relative to the same oracle. -/
theorem selfOracle_pad (hN : ∀ i x w, Bounded ((q i).eval x.length) (N i x w)) (i : ℕ)
    (x : List Bool) :
    selfOracle q N (pad i x ((q i).eval x.length)) = true ↔
      ∃ w : List Bool, w.length ≤ (q i).eval x.length ∧ (N i x w).run (selfOracle q N) = true := by
  set t := (q i).eval x.length with ht
  set s := pad i x t with hs
  have hlen : t < s.length := by rw [hs, length_pad]; omega
  have hrun : ∀ w, (N i x w).run (upto q N s.length) = (N i x w).run (selfOracle q N) := by
    intro w
    refine (Strat.run_eq_of_agree _ fun y hy => ?_).1
    have hy' : y.length ≤ t := (hN i x w (selfOracle q N)).2 y hy
    exact (upto_eq_self q N s.length y (by omega)).symm
  show upto q N (s.length + 1) s = true ↔ _
  simp only [upto, lt_irrefl, if_false, decide_eq_true_eq, true_and]
  constructor
  · rintro ⟨i', x', hs', w, hw, hr⟩
    obtain ⟨rfl, rfl, -⟩ := pad_inj hs'
    exact ⟨w, hw, (hrun w) ▸ hr⟩
  · rintro ⟨w, hw, hr⟩
    exact ⟨i, x, rfl, w, hw, (hrun w).symm ▸ hr⟩

/-- **Collapse.** Relative to the self-referential oracle, every language accepted by a member
of the nondeterministic family is decided by one deterministic query, of length
`i + 2|x| + q_i(|x|) + 3`. -/
theorem collapse (hN : ∀ i x w, Bounded ((q i).eval x.length) (N i x w)) (i : ℕ)
    (x : List Bool) :
    ((verify (pad i x ((q i).eval x.length))).run (selfOracle q N) = true ↔
      ∃ w : List Bool, w.length ≤ (q i).eval x.length ∧ (N i x w).run (selfOracle q N) = true) ∧
    Bounded ((q i).eval x.length + i + 2 * x.length + 4) (verify (pad i x ((q i).eval x.length))) := by
  refine ⟨by rw [verify_run]; exact selfOracle_pad q N hN i x, fun O => ?_⟩
  obtain ⟨h1, h2⟩ := verify_bounded (pad i x ((q i).eval x.length)) O
  rw [length_pad] at h1 h2
  exact ⟨by omega, fun y hy => by have := h2 y hy; omega⟩

end Collapse

/-! ## The barrier -/

/-- **Relativization barrier, query form.** Both halves at once: for any sequences of polynomially
bounded deterministic algorithms `D` and nondeterministic algorithms `N`, there is an oracle
relative to which no `D i` decides a language with one-query verifiers, and an oracle relative
to which every language accepted by an `N i` is decided by a single deterministic query. -/
theorem relativization_barrier (p : ℕ → Polynomial ℕ) (D : ℕ → ℕ → QStrat)
    (hD : ∀ i n, Bounded ((p i).eval n) (D i n)) (q : ℕ → Polynomial ℕ)
    (N : ℕ → List Bool → List Bool → QStrat)
    (hN : ∀ i x w, Bounded ((q i).eval x.length) (N i x w)) :
    (∃ B : Oracle, ∀ i, ¬ ∀ n, ((D i n).run B = true ↔ n ∈ Lang B)) ∧
    (∃ A : Oracle, ∀ i x, ((verify (pad i x ((q i).eval x.length))).run A = true ↔
      ∃ w : List Bool, w.length ≤ (q i).eval x.length ∧ (N i x w).run A = true)) :=
  ⟨exists_separating_oracle p D hD, ⟨selfOracle q N, fun i x => (collapse q N hN i x).1⟩⟩

end PVNP.Relativization
