import PVNP.SATVerifier

/-!
# Self-reducibility of dense CNF-SAT

`SATV.SAT_dense` is the language of dense CNF codes `x` for which some assignment `w` with
`|w| ≤ |x|` passes the checker `chkFrom`.  This file gives the exact structure of its members and
the substitution identity used by the native search procedure (`PVNP.SATSearchNative`).

* `mat n m P Qb` is the dense code of `m` clauses over `n` variables.  Clause `c` contains the
  literal `xⱼ` iff `P c j` and the literal `¬xⱼ` iff `Qb c j`.
* `chk_mat`: for `|w| = n ≥ 1`, the checker accepts `w` on `mat n m P Qb` iff every clause
  contains a literal made true by `w`.
* `chk_mat_len`: if there is at least one clause, every accepted `w` has length exactly `n`.
* `mem_SAT_dense_structure`: every nonempty member of `SAT_dense` equals `mat n (m+1) P Qb` for
  some `n ≥ 1`.
* `getD_mat'`: the bit of `mat n m P Qb` at each position.
* `query_mem_iff` (self-reduction): suppose the slot of each variable `j < k` is replaced by two
  copies of `lit(P c j, Qb c j, aⱼ)`, and the slot of variable `k` by two copies of `P c k`.  The
  result is satisfiable iff some satisfying assignment of the original formula extends `a` and
  sets `x_k := true`.
* `ext_step`, `ext_final`: the greedy invariant.  If a satisfying extension of the prefix `a`
  exists, the answer to the query keeps one, and a full-length prefix with this property is
  itself a satisfying assignment.
-/

namespace PVNP.Discrete.SATV

/-! ## Clause matrices -/

/-- Slot `j` of a clause over the variables `0, …, n-1`. -/
def slot3 (n : ℕ) (P Qb : ℕ → Bool) (j : ℕ) : List Bool := [P j, Qb j, decide (j + 1 = n)]

/-- One clause: the slots `0, …, n-1`. -/
def row (n : ℕ) (P Qb : ℕ → Bool) : List Bool := (List.range n).flatMap (slot3 n P Qb)

/-- The dense code of `m` clauses over `n` variables. -/
def mat (n m : ℕ) (P Qb : ℕ → ℕ → Bool) : List Bool :=
  (List.range m).flatMap fun c => row n (P c) (Qb c)

theorem mat_zero (n : ℕ) (P Qb : ℕ → ℕ → Bool) : mat n 0 P Qb = [] := rfl

theorem mat_succ (n m : ℕ) (P Qb : ℕ → ℕ → Bool) :
    mat n (m + 1) P Qb =
      row n (P 0) (Qb 0) ++ mat n m (fun c => P (c + 1)) (fun c => Qb (c + 1)) := by
  simp only [mat, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]

theorem length_flatMap_range {α : Type*} (f : ℕ → List α) (s : ℕ) (hf : ∀ j, (f j).length = s) :
    ∀ k : ℕ, ((List.range k).flatMap f).length = s * k
  | 0 => by simp
  | k + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, length_flatMap_range f s hf k]
    simp [hf, Nat.mul_succ]

theorem length_row (n : ℕ) (P Qb : ℕ → Bool) : (row n P Qb).length = 3 * n :=
  length_flatMap_range _ 3 (fun _ => rfl) n

theorem length_mat (n m : ℕ) (P Qb : ℕ → ℕ → Bool) : (mat n m P Qb).length = 3 * n * m :=
  length_flatMap_range _ (3 * n) (fun _ => length_row _ _ _) m

theorem getD_flatMap_range {α : Type*} (f : ℕ → List α) (s : ℕ) (hf : ∀ j, (f j).length = s)
    (d : α) : ∀ (k j r : ℕ), j < k → r < s →
      ((List.range k).flatMap f).getD (s * j + r) d = (f j).getD r d
  | 0, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | k + 1, j, r, hj, hr => by
    rw [List.range_succ, List.flatMap_append]
    have hlen := length_flatMap_range f s hf k
    by_cases hjk : j < k
    · have h1 : s * j + r < s * k := by
        have : s * (j + 1) ≤ s * k := Nat.mul_le_mul_left s (by omega)
        rw [Nat.mul_succ] at this
        omega
      rw [List.getD_append _ _ _ _ (by omega), getD_flatMap_range f s hf d k j r hjk hr]
    · have hjk' : j = k := by omega
      subst hjk'
      rw [List.getD_append_right _ _ _ _ (by omega), hlen]
      simp

/-- Bit `i` of `mat n m P Qb`, by position. -/
def matBit (n : ℕ) (P Qb : ℕ → ℕ → Bool) (i : ℕ) : Bool :=
  if i % 3 = 0 then P (i / 3 / n) (i / 3 % n)
  else if i % 3 = 1 then Qb (i / 3 / n) (i / 3 % n)
  else decide (i / 3 % n + 1 = n)

theorem getD_mat (n m : ℕ) (P Qb : ℕ → ℕ → Bool) {c j r : ℕ} (hc : c < m) (hj : j < n)
    (hr : r < 3) :
    (mat n m P Qb).getD (3 * n * c + (3 * j + r)) false = (slot3 n (P c) (Qb c) j).getD r false := by
  rw [mat, getD_flatMap_range _ (3 * n) (fun _ => length_row _ _ _) false m c _ hc
    (by omega), row, getD_flatMap_range _ 3 (fun _ => rfl) false n j r hj hr]

theorem getD_mat' (n m : ℕ) (P Qb : ℕ → ℕ → Bool) (hn : 1 ≤ n) {i : ℕ} (hi : i < 3 * n * m) :
    (mat n m P Qb).getD i false = matBit n P Qb i := by
  have ht : i / 3 < n * m := by
    rw [Nat.div_lt_iff_lt_mul (by norm_num)]
    calc i < 3 * n * m := hi
      _ = n * m * 3 := by ring
  have hc : i / 3 / n < m := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    calc i / 3 < n * m := ht
      _ = m * n := by ring
  have hj : i / 3 % n < n := Nat.mod_lt _ (by omega)
  have hi' : i = 3 * n * (i / 3 / n) + (3 * (i / 3 % n) + i % 3) := by
    have h1 := Nat.div_add_mod i 3
    have h2 := Nat.div_add_mod (i / 3) n
    calc i = 3 * (i / 3) + i % 3 := h1.symm
      _ = 3 * (n * (i / 3 / n) + i / 3 % n) + i % 3 := by rw [h2]
      _ = _ := by ring
  rw [hi', getD_mat n m P Qb hc hj (Nat.mod_lt _ (by norm_num))]
  have hdiv : (3 * n * (i / 3 / n) + (3 * (i / 3 % n) + i % 3)) / 3 = i / 3 := by rw [← hi']
  have hmod : (3 * n * (i / 3 / n) + (3 * (i / 3 % n) + i % 3)) % 3 = i % 3 := by rw [← hi']
  rw [matBit, hmod, hdiv]
  have : i % 3 < 3 := Nat.mod_lt _ (by norm_num)
  rcases (by omega : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2) with h | h | h <;> simp [h, slot3]

/-! ## The checker on clause matrices -/

theorem chk_row (w : List Bool) (n : ℕ) (P Qb : ℕ → Bool) (rest : List Bool)
    (hw : w.length = n) : ∀ d j fl atB, j + (d + 1) = n →
      chkFrom w ((List.range' j (d + 1)).flatMap (slot3 n P Qb) ++ rest) j fl atB =
        ((fl || (List.range' j (d + 1)).any (fun i => lit (P i) (Qb i) (w.getD i false))) &&
          chkFrom w rest 0 false true) := by
  intro d
  induction d with
  | zero =>
    intro j fl atB hj
    simp only [zero_add, List.range'_one, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      slot3, List.cons_append, List.nil_append]
    rw [chk_cons3, if_pos (by omega), if_pos (by simp; omega)]
    simp [show j + 1 = w.length by omega]
  | succ d ih =>
    intro j fl atB hj
    rw [List.range'_succ, List.flatMap_cons, List.append_assoc]
    simp only [slot3, List.cons_append, List.nil_append]
    rw [chk_cons3, if_pos (by omega), if_neg (by simp; omega), ih (j + 1) _ false (by omega)]
    simp [List.any_cons, Bool.or_assoc]

theorem chk_row_len (w : List Bool) (n : ℕ) (P Qb : ℕ → Bool) (rest : List Bool) :
    ∀ d j fl atB, j + (d + 1) = n →
      chkFrom w ((List.range' j (d + 1)).flatMap (slot3 n P Qb) ++ rest) j fl atB = true →
        w.length = n := by
  intro d
  induction d with
  | zero =>
    intro j fl atB hj h
    simp only [zero_add, List.range'_one, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      slot3, List.cons_append, List.nil_append] at h
    rw [chk_cons3] at h
    split_ifs at h with h1 h2
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega
    · simp at h2; omega
  | succ d ih =>
    intro j fl atB hj h
    rw [List.range'_succ, List.flatMap_cons, List.append_assoc] at h
    simp only [slot3, List.cons_append, List.nil_append] at h
    rw [chk_cons3] at h
    split_ifs at h with h1 h2
    · simp at h2; omega
    · exact ih (j + 1) _ false (by omega) h

/-- **The checker on a clause matrix**: every clause has a true literal. -/
theorem chk_mat (w : List Bool) (n : ℕ) (hn : 1 ≤ n) (hw : w.length = n) :
    ∀ (m : ℕ) (P Qb : ℕ → ℕ → Bool), chkFrom w (mat n m P Qb) 0 false true =
      decide (∀ c < m, ∃ j < n, lit (P c j) (Qb c j) (w.getD j false) = true)
  | 0, P, Qb => by simp [mat_zero, chkFrom]
  | m + 1, P, Qb => by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [mat_succ, row, List.range_eq_range', chk_row w (n' + 1) (P 0) (Qb 0) _ hw n' 0 false true
      (by omega), chk_mat w (n' + 1) hn hw m]
    apply Bool.eq_iff_iff.2
    simp only [Bool.false_or, Bool.and_eq_true, List.any_eq_true, List.mem_range'_1,
      decide_eq_true_eq]
    constructor
    · rintro ⟨⟨j, hj, h⟩, hrest⟩ c hc
      rcases c with _ | c
      · exact ⟨j, by omega, h⟩
      · exact hrest c (by omega)
    · intro h
      obtain ⟨j, hj, hj'⟩ := h 0 (by omega)
      exact ⟨⟨j, by omega, hj'⟩, fun c hc => h (c + 1) (by omega)⟩

/-- With at least one clause, only assignments of length exactly `n` are accepted. -/
theorem chk_mat_len (w : List Bool) (n m : ℕ) (hn : 1 ≤ n) (P Qb : ℕ → ℕ → Bool)
    (h : chkFrom w (mat n (m + 1) P Qb) 0 false true = true) : w.length = n := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [mat_succ, row, List.range_eq_range'] at h
  exact chk_row_len w (n' + 1) (P 0) (Qb 0) _ n' 0 false true (by omega) h

/-- Peeling one clause off a list accepted by the checker. -/
theorem chk_peel (w : List Bool) :
    ∀ (d j : ℕ) (fl atB : Bool) (l : List Bool), j + (d + 1) = w.length →
      (l ≠ [] ∨ atB = false) → chkFrom w l j fl atB = true →
      ∃ (P Qb : ℕ → Bool) (rest : List Bool),
        l = (List.range' j (d + 1)).flatMap (slot3 w.length P Qb) ++ rest ∧
        chkFrom w rest 0 false true = true := by
  intro d
  induction d with
  | zero =>
    intro j fl atB l hj hne h
    match l, hne, h with
    | [], hne, h => simp at hne; simp [chkFrom, hne] at h
    | [_], _, h => simp [chkFrom] at h
    | [_, _], _, h => simp [chkFrom] at h
    | p :: q :: e :: rest, _, h =>
      rw [chk_cons3] at h
      split_ifs at h with h1 h2
      · simp only [Bool.and_eq_true] at h
        refine ⟨fun _ => p, fun _ => q, rest, ?_, h.2⟩
        have he : e = true := by simpa using h2
        subst he
        simp [slot3, show j + 1 = w.length by omega]
      · exfalso
        match rest, h with
        | [], h => simp [chkFrom] at h
        | [_], h => simp [chkFrom] at h
        | [_, _], h => simp [chkFrom] at h
        | _ :: _ :: _ :: _, h => rw [chk_cons3, if_neg (by omega)] at h; exact Bool.false_ne_true h
  | succ d ih =>
    intro j fl atB l hj hne h
    match l, hne, h with
    | [], hne, h => simp at hne; simp [chkFrom, hne] at h
    | [_], _, h => simp [chkFrom] at h
    | [_, _], _, h => simp [chkFrom] at h
    | p :: q :: e :: rest, _, h =>
      rw [chk_cons3] at h
      split_ifs at h with h1 h2
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        omega
      · obtain ⟨P, Qb, rest', hr, hc⟩ := ih (j + 1) _ false rest (by omega) (Or.inr rfl) h
        refine ⟨Function.update P j p, Function.update Qb j q, rest', ?_, hc⟩
        have he : e = false := by simpa using h2
        subst he
        have hcongr : (List.range' (j + 1) (d + 1)).flatMap
            (slot3 w.length (Function.update P j p) (Function.update Qb j q)) =
            (List.range' (j + 1) (d + 1)).flatMap (slot3 w.length P Qb) := by
          apply List.flatMap_congr
          intro i hi
          rw [List.mem_range'_1] at hi
          simp [slot3, Function.update_of_ne (show i ≠ j by omega)]
        rw [List.range'_succ, List.flatMap_cons, List.append_assoc, hcongr, ← hr]
        simp [slot3, show j + 1 ≠ w.length by omega]

theorem chk_structure (w : List Bool) (hw : 1 ≤ w.length) :
    ∀ (L : ℕ) (x : List Bool), x.length ≤ L → x ≠ [] → chkFrom w x 0 false true = true →
      ∃ (m : ℕ) (P Qb : ℕ → ℕ → Bool), x = mat w.length (m + 1) P Qb
  | 0, x, hL, hne, _ => absurd (List.length_eq_zero_iff.1 (by omega)) hne
  | L + 1, x, hL, hne, h => by
    obtain ⟨P, Qb, rest, hx, hr⟩ :=
      chk_peel w (w.length - 1) 0 false true x (by omega) (Or.inl hne) h
    have hrow : (List.range' 0 (w.length - 1 + 1)).flatMap (slot3 w.length P Qb) =
        row w.length P Qb := by
      rw [row, List.range_eq_range', show w.length - 1 + 1 = w.length by omega]
    rw [hrow] at hx
    by_cases hrest : rest = []
    · subst hrest
      refine ⟨0, fun _ => P, fun _ => Qb, ?_⟩
      rw [hx, mat_succ, mat_zero, List.append_nil]
    · have hlen := length_row w.length P Qb
      obtain ⟨m, P', Qb', hm⟩ := chk_structure w hw L rest
        (by rw [hx, List.length_append] at hL; omega) hrest hr
      refine ⟨m + 1, fun c => if c = 0 then P else P' (c - 1),
        fun c => if c = 0 then Qb else Qb' (c - 1), ?_⟩
      rw [hx, mat_succ (m := m + 1), hm]
      simp

/-- **Structure of `SAT_dense`.**  A nonempty member is a clause matrix with `n ≥ 1` variables and
at least one clause. -/
theorem mem_SAT_dense_structure {x : List Bool} (hx : x ∈ SAT_dense) (hne : x ≠ []) :
    ∃ (n m : ℕ) (P Qb : ℕ → ℕ → Bool), 1 ≤ n ∧ x = mat n (m + 1) P Qb := by
  obtain ⟨w, -, hw⟩ := hx
  have h1 : 1 ≤ w.length := by
    by_contra h0
    have hw0 : w = [] := List.length_eq_zero_iff.1 (by omega)
    subst hw0
    match x, hne, hw with
    | [_], _, h => simp [chkFrom] at h
    | [_, _], _, h => simp [chkFrom] at h
    | _ :: _ :: _ :: _, _, h => rw [chk_cons3, if_neg (by simp)] at h; exact Bool.false_ne_true h
  obtain ⟨m, P, Qb, h⟩ := chk_structure w h1 x.length x le_rfl hne hw
  exact ⟨w.length, m, P, Qb, h1, h⟩

/-! ## Substitution -/

theorem lit_same (b a : Bool) : lit b b a = b := by cases a <;> cases b <;> rfl

theorem lit_true (p q : Bool) : lit p q true = p := by cases p <;> cases q <;> rfl

theorem chk_mat_congr {w w' : List Bool} {n m : ℕ} {P Qb P' Qb' : ℕ → ℕ → Bool} (hn : 1 ≤ n)
    (hw : w.length = n) (hw' : w'.length = n)
    (h : ∀ c < m, ∀ j < n, lit (P c j) (Qb c j) (w.getD j false) =
      lit (P' c j) (Qb' c j) (w'.getD j false)) :
    chkFrom w (mat n m P Qb) 0 false true = chkFrom w' (mat n m P' Qb') 0 false true := by
  rw [chk_mat w n hn hw, chk_mat w' n hn hw']
  congr 1
  apply propext
  constructor
  · intro H c hc
    obtain ⟨j, hj, hj'⟩ := H c hc
    exact ⟨j, hj, (h c hc j hj) ▸ hj'⟩
  · intro H c hc
    obtain ⟨j, hj, hj'⟩ := H c hc
    exact ⟨j, hj, (h c hc j hj).symm ▸ hj'⟩

/-- Occurrence bits of the `k`-th query: variables `j < k` fixed to `aⱼ`, variable `k` to `true`. -/
def qP (P Qb : ℕ → ℕ → Bool) (a : List Bool) (c j : ℕ) : Bool :=
  if j < a.length then lit (P c j) (Qb c j) (a.getD j false) else P c j

def qQ (P Qb : ℕ → ℕ → Bool) (a : List Bool) (c j : ℕ) : Bool :=
  if j < a.length then lit (P c j) (Qb c j) (a.getD j false)
  else if j = a.length then P c j else Qb c j

/-- Some satisfying assignment of `x` (of length `n`) extends the prefix `a`. -/
def Ext (x : List Bool) (n : ℕ) (a : List Bool) : Prop :=
  ∃ w : List Bool, w.length = n ∧ (∀ j < a.length, w.getD j false = a.getD j false) ∧
    chkFrom w x 0 false true = true

theorem lit_query {P Qb : ℕ → ℕ → Bool} {a w : List Bool} {c j : ℕ}
    (hpre : j < a.length → w.getD j false = a.getD j false)
    (hk : j = a.length → w.getD j false = true) (v : List Bool)
    (hv : a.length < j → v.getD j false = w.getD j false) :
    lit (P c j) (Qb c j) (w.getD j false) = lit (qP P Qb a c j) (qQ P Qb a c j) (v.getD j false) := by
  unfold qP qQ
  by_cases h1 : j < a.length
  · rw [if_pos h1, if_pos h1, lit_same, hpre h1]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : j = a.length
    · rw [if_pos h2, lit_same, hk h2, lit_true]
    · rw [if_neg h2, hv (by omega)]

/-- **Self-reduction.**  The `k`-th query (`k = |a| < n`) is satisfiable iff some satisfying
assignment extends `a` and sets `x_k := true`. -/
theorem query_mem_iff {n m : ℕ} (hn : 1 ≤ n) (P Qb : ℕ → ℕ → Bool) (a : List Bool)
    (ha : a.length < n) :
    mat n (m + 1) (qP P Qb a) (qQ P Qb a) ∈ SAT_dense ↔
      ∃ w : List Bool, w.length = n ∧ (∀ j < a.length, w.getD j false = a.getD j false) ∧
        w.getD a.length false = true ∧ chkFrom w (mat n (m + 1) P Qb) 0 false true = true := by
  constructor
  · rintro ⟨v, -, hv⟩
    have hvl := chk_mat_len v n m hn _ _ hv
    set w := (List.range n).map fun j =>
      if j < a.length then a.getD j false else if j = a.length then true else v.getD j false
      with hwdef
    have hwl : w.length = n := by simp [hwdef]
    have hwj : ∀ j < n, w.getD j false =
        if j < a.length then a.getD j false else if j = a.length then true else v.getD j false := by
      intro j hj
      simp [hwdef, hj]
    have hpre : ∀ j < a.length, w.getD j false = a.getD j false := fun j hj => by
      rw [hwj j (by omega), if_pos hj]
    have hk : w.getD a.length false = true := by
      rw [hwj _ ha, if_neg (lt_irrefl _), if_pos rfl]
    refine ⟨w, hwl, hpre, hk, ?_⟩
    rw [chk_mat_congr (P' := qP P Qb a) (Qb' := qQ P Qb a) (w' := v) hn hwl hvl
      (fun c _ j hj => lit_query (hpre j) (fun h => h ▸ hk) v (fun hlt => by
        rw [hwj j hj, if_neg (by omega), if_neg (by omega)]))]
    exact hv
  · rintro ⟨w, hwl, hpre, hk, hw⟩
    refine ⟨w, ?_, ?_⟩
    · rw [hwl, length_mat]
      calc n ≤ 3 * n := by omega
        _ ≤ 3 * n * (m + 1) := Nat.le_mul_of_pos_right _ (by omega)
    · rw [← chk_mat_congr (P := P) (Qb := Qb) (w := w) hn hwl hwl
        (fun c _ j _ => lit_query (hpre j) (fun h => h ▸ hk) w (fun _ => rfl))]
      exact hw

/-- The greedy invariant holds initially for every member. -/
theorem ext_init {n m : ℕ} (hn : 1 ≤ n) (P Qb : ℕ → ℕ → Bool)
    (hx : mat n (m + 1) P Qb ∈ SAT_dense) : Ext (mat n (m + 1) P Qb) n [] := by
  obtain ⟨w, -, hw⟩ := hx
  exact ⟨w, chk_mat_len w n m hn P Qb hw, fun j hj => absurd hj (Nat.not_lt_zero _), hw⟩

/-- **Greedy step.**  Answering the `k`-th query preserves the invariant. -/
theorem ext_step {n m : ℕ} (hn : 1 ≤ n) (P Qb : ℕ → ℕ → Bool) (a : List Bool)
    (ha : a.length < n) (hext : Ext (mat n (m + 1) P Qb) n a) (b : Bool)
    (hb : b = true ↔ mat n (m + 1) (qP P Qb a) (qQ P Qb a) ∈ SAT_dense) :
    Ext (mat n (m + 1) P Qb) n (a ++ [b]) := by
  have happ : ∀ (w : List Bool), (∀ j < a.length, w.getD j false = a.getD j false) →
      w.getD a.length false = b → ∀ j < (a ++ [b]).length, w.getD j false = (a ++ [b]).getD j false := by
    intro w hpre hk j hj
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hja : j < a.length
    · rw [List.getD_append _ _ _ _ hja, hpre j hja]
    · have hj' : j = a.length := by omega
      subst hj'
      rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, hk]
      rfl
  cases b with
  | true =>
    obtain ⟨w, hwl, hpre, hk, hw⟩ := (query_mem_iff hn P Qb a ha).1 (hb.1 rfl)
    exact ⟨w, hwl, happ w hpre hk, hw⟩
  | false =>
    obtain ⟨w, hwl, hpre, hw⟩ := hext
    have hk : w.getD a.length false = false := by
      cases hwk : w.getD a.length false
      · rfl
      · exact absurd (hb.2 ((query_mem_iff hn P Qb a ha).2 ⟨w, hwl, hpre, hwk, hw⟩))
          Bool.false_ne_true
    exact ⟨w, hwl, happ w hpre hk, hw⟩

/-- **Greedy end.**  A full-length prefix with a satisfying extension is satisfying. -/
theorem ext_final {x : List Bool} {n : ℕ} {a : List Bool} (ha : a.length = n) (h : Ext x n a) :
    chkFrom a x 0 false true = true := by
  obtain ⟨w, hwl, hpre, hw⟩ := h
  have hwa : w = a := by
    apply List.ext_getElem (by omega)
    intro j h1 h2
    have := hpre j h2
    rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
  rwa [← hwa]

end PVNP.Discrete.SATV
