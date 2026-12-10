import PVNP.InterferenceOrder
import PVNP.NaturalProofsBarrier
import PVNP.SweepRegLib
import PVNP.PartIIIExtended

/-!
# The I-2 and I-32 invariants are not useful lower-bound properties

The two invariants that Part I proposes as sources of hardness are
* the **interaction order** that a wave readout needs (I-2, `InterferenceOrder`), and
* the **separator measure** of the accepted region (I-32, `prop:locked-expander-full`). In the
  Boolean cube it is the directed boundary count `B→(f)` of Part III
  (`PVNP.PartIII.directedBoundaryCount`).

This module tests both against the natural-proofs criteria (`NaturalProofsBarrier`) and against
uniform time. Both fail usefulness unconditionally, with no cryptographic assumption.

**A polynomial-time language that maximises both invariants.** `PARITY` (odd number of ones) is
decided by a register program of cost `O(n²)`, compiled to a single-tape Turing machine
(`PARITY_mem_P_TM`). Every slice of `PARITY` has the maximal threshold degree `n`
(`PARITY_no_threshold`) and the maximal separator measure `n 2ⁿ` (`PARITY_interface`).

**I-2.** For every bound `d n ≤ n`, the property "threshold degree at least `d n`" contains a slice
of `PARITY` at every length, so it is not useful against `P/poly` (`orderAtLeast_not_useful`).
Lower bounds on interaction order, however large, do not imply superpolynomial time
(`order_lower_bound_in_P`).

**I-32 in the cube.**
* `directed_add_twist`: parity duality `B→(f) + B→(f ⊕ PARITY) = n 2ⁿ`.
* `bigInterface_large`: the property `B→(f) ≥ 2ⁿ` holds for at least half of all functions on
  `n ≥ 2` bits, which is the largeness condition with constant `c = 1`.
* `bigInterface_not_useful`: the property is not useful against `P/poly`.
* `cubeGrowth_SAT_dense`: the decider-independent reading of I-32 holds for `SAT_dense`
  unconditionally, with `c₀ = 1/2` and `γ = 1/3`.
* `cubeGrowth_PARITY`: it also holds for `PARITY ∈ P_TM`, so it does not separate `P_TM` from
  `NP_TM` (`cubeGrowth_not_separating`).

The constructivity condition of a natural property (a circuit of size `2^{O(n)}` that computes
the property from a truth table) is not formalized here. It is not needed: usefulness already
fails.
-/

namespace PVNP.CubeInterface

open Finset PVNP.Discrete PVNP.Discrete.SweepReg PVNP.Discrete.SweepArith
open PVNP.InterferenceOrder PVNP.NaturalProofs PVNP.PartIII

/-! ## The parity language -/

/-- Parity of a bit list. -/
def par : List Bool → Bool
  | [] => false
  | b :: l => xor b (par l)

/-- The words with an odd number of ones. -/
def PARITY : Set (List Bool) := {x | par x = true}

theorem par_of_val_eq_zero : ∀ r : List Bool, SweepArith.val r = 0 → par r = false
  | [], _ => rfl
  | b :: r, h => by
    simp only [SweepArith.val] at h
    have hb : b = false := by cases b <;> simp_all
    have hr : SweepArith.val r = 0 := by subst hb; simpa using h
    simp [par, hb, par_of_val_eq_zero r hr]

/-! ## A register program for parity -/

/-- All ones on `N` bits if `b`, else zero. -/
def spr (N : ℕ) (b : Bool) : ℕ := if b then 2 ^ N - 1 else 0

theorem bitv_xor_spr (N : ℕ) (p b : Bool) :
    bitv (fun u v => xor u v) N (spr N p) (spr N b) = spr N (xor p b) := by
  unfold bitv
  have h : (List.ofFn fun t : Fin N => xor ((spr N p).testBit t) ((spr N b).testBit t)) =
      List.replicate N (xor p b) := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp, fun c hc => ?_⟩
    obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hc
    cases p <;> cases b <;> simp [spr, Nat.testBit_two_pow_sub_one, t.isLt]
  rw [h, val_replicate]
  rfl

/-- One round: `r₃ := spread r₀`, `r₂ := r₂ ⊕ r₃`, `r₀ := ⌊r₀ / 2⌋`. -/
def parBody : RProg 4 :=
  .seq (.prim (.spread 3 0)) (.seq (.prim (.bit 2 2 3 fun u v => xor u v)) (.prim (.shr 0 0)))

/-- `while r₀ ≠ 0 do parBody`. -/
def parProg : RProg 4 := .loop 0 parBody

theorem run_parBody (l : List (RC 4)) :
    ∃ l' c, Run parBody l l' c ∧ c ≤ 3 * (2 * l.length + 2) ∧ l'.length = l.length ∧
      rv l' 0 = rv l 0 / 2 ∧
      rv l' 2 = bitv (fun u v => xor u v) l.length (rv l 2)
        (if rv l 0 % 2 = 1 then 2 ^ l.length - 1 else 0) := by
  obtain ⟨r1, len1, rv1⟩ := run_prim (p := .spread 3 0) (by intro h; cases h) l
  obtain ⟨r2, len2, rv2⟩ := run_prim (p := .bit 2 2 3 fun u v => xor u v) (by intro h; cases h)
    ((Prim.spread 3 0).apply l)
  obtain ⟨r3, len3, rv3⟩ := run_prim (p := .shr 0 0) (by intro h; cases h)
    ((Prim.bit 2 2 3 fun u v => xor u v).apply ((Prim.spread 3 0).apply l))
  refine ⟨_, _, Run.seq r1 (Run.seq r2 r3), ?_, ?_, ?_, ?_⟩
  · rw [len2, len1]
    omega
  · rw [len3, len2, len1]
  · rw [rv3, rv2, rv1]
    simp [Prim.sem]
  · rw [rv3, rv2, rv1, len2, len1]
    simp [Prim.sem]

/-- **`PARITY` is in `P_TM`.** The compiled register program runs in time `8n² + 12n + 6`. -/
theorem PARITY_mem_P_TM : PARITY ∈ P_TM := by
  refine mem_P_TM_of_run parProg 2 PARITY
    (8 * Polynomial.X ^ 2 + 12 * Polynomial.X + 6) fun x => ?_
  set N := x.length with hN
  let I : ℕ → List (RC 4) → Prop := fun k l => l.length = N ∧ ∃ (r : List Bool) (p : Bool),
    r.length ≤ k ∧ rv l 0 = SweepArith.val r ∧ rv l 2 = spr N p ∧ xor p (par r) = par x
  let Q : List (RC 4) → Prop := fun l => l.length = N ∧ rv l 2 = spr N (par x)
  have hloop := run_loop (j := 0) (P := parBody) N (3 * (2 * N + 2)) I Q
    (fun k l h => h.1)
    (fun l h => by
      obtain ⟨-, r, p, hr, h0, -⟩ := h
      rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hr)] at h0
      simpa [SweepArith.val] using h0)
    (fun k l h hz => by
      obtain ⟨hl, r, p, -, h0, h2, hp⟩ := h
      refine ⟨hl, ?_⟩
      rw [h0] at hz
      rw [par_of_val_eq_zero r hz, Bool.xor_false] at hp
      rw [h2, hp])
    (fun k l h hz => by
      obtain ⟨hl, r, p, hr, h0, h2, hp⟩ := h
      obtain ⟨l', c, hrun, hc, hl', h0', h2'⟩ := run_parBody l
      rcases r with _ | ⟨b, r⟩
      · exact absurd (by simpa [SweepArith.val] using h0) hz
      refine ⟨l', c, hrun, by rw [← hl]; exact hc, ⟨by rw [hl', hl], r, xor p b,
        by simpa using hr, ?_, ?_, ?_⟩⟩
      · rw [h0', h0]
        simp only [SweepArith.val]
        rcases b with _ | _ <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
      · rw [h2', h2, hl, h0]
        have hs : (if SweepArith.val (b :: r) % 2 = 1 then 2 ^ N - 1 else 0) = spr N b := by
          simp only [SweepArith.val, spr]
          cases b <;> simp
        rw [hs, bitv_xor_spr]
      · rw [← hp]
        simp only [par]
        cases p <;> cases b <;> simp)
  have hI : I N (x.map rlift) := by
    refine ⟨by simp [hN], x, false, le_of_eq hN.symm, ?_, ?_, by simp⟩
    · rw [rv_input]
      rfl
    · rw [rv_input]
      simp [spr]
  obtain ⟨l', c, hrun, ⟨hl', h2⟩, hc⟩ := hloop N _ hI
  refine ⟨l', c, hrun, ?_, ?_⟩
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    rw [hl']
    nlinarith
  · rw [h2]
    show spr N (par x) ≠ 0 ↔ par x = true
    cases hx : par x
    · simp [spr]
    · have hpos : 1 ≤ N := by
        rcases x with _ | ⟨b, x⟩
        · simp [par] at hx
        · simp [hN]
      have : 2 ≤ 2 ^ N := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hpos
      simp [spr]
      omega

theorem PARITY_mem_Ppoly : PARITY ∈ PVNP.Circuits.Ppoly :=
  PVNP.TMCircuit.P_TM_subset_Ppoly PARITY_mem_P_TM

/-! ## Slices of `PARITY` -/

theorem sgn_eq_par : ∀ {n : ℕ} (x : Fin n → Bool),
    sgn x = if par (List.ofFn x) then -1 else 1
  | 0, x => by simp [sgn, par]
  | n + 1, x => by
    have ih := sgn_eq_par (fun i : Fin n => x i.succ)
    unfold sgn at ih ⊢
    rw [Fin.prod_univ_succ, ih, List.ofFn_succ, par]
    cases x 0 <;> cases par (List.ofFn fun i : Fin n => x i.succ) <;> norm_num

theorem par_flip {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    par (List.ofFn (PVNP.InterferenceOrder.flip i x)) = !par (List.ofFn x) := by
  have h := sgn_flip i x
  rw [sgn_eq_par, sgn_eq_par] at h
  cases h1 : par (List.ofFn (PVNP.InterferenceOrder.flip i x)) <;>
    cases h2 : par (List.ofFn x) <;> simp_all <;> norm_num at h

theorem slice_PARITY {n : ℕ} (x : Fin n → Bool) : NaturalProofs.slice PARITY n x = par (List.ofFn x) := by
  unfold NaturalProofs.slice PARITY
  cases h : par (List.ofFn x) <;> simp [h]

/-- **Every slice of `PARITY` has the maximal threshold degree.** No real function of order
below `n` is a threshold for odd parity on `n` bits. -/
theorem PARITY_no_threshold (n : ℕ) {k : ℕ} (hk : k < n) {g : (Fin n → Bool) → ℝ}
    (hg : OrderLE k g) (θ : ℝ) : ¬ ∀ z : Fin n → Bool, (List.ofFn z ∈ PARITY ↔ θ < g z) := by
  intro H
  have hf : OrderLE k (fun z => θ - g z) := (OrderLE.const k θ).sub hg
  have hnn : ∀ z, 0 ≤ sgn z * (θ - g z) := by
    intro z
    rw [sgn_eq_par]
    cases hz : par (List.ofFn z)
    · have : ¬ θ < g z := fun h => by
        have := (H z).2 h
        simp [PARITY, hz] at this
      simp only [Bool.false_eq_true, if_false, one_mul]
      linarith [not_lt.1 this]
    · have : θ < g z := (H z).1 hz
      simp only [if_true]
      linarith
  have hz := not_weak_sign_rep (by simpa using hk) hf hnn
  let z₀ : Fin n → Bool := PVNP.InterferenceOrder.flip ⟨0, by omega⟩ fun _ => false
  have hodd : sgn z₀ = -1 := by
    rw [sgn_flip, sgn_false]
  have hpar : par (List.ofFn z₀) = true := by
    have := sgn_eq_par z₀
    rw [hodd] at this
    cases hp : par (List.ofFn z₀)
    · rw [hp] at this
      norm_num at this
    · rfl
  have hlt : θ < g z₀ := (H z₀).1 hpar
  have := hz z₀
  rw [hodd] at this
  linarith

/-- The property "threshold degree at least `d n`". -/
def OrderAtLeast (d : ℕ → ℕ) : ∀ n, Set (BF n) := fun n =>
  {f | ∀ k < d n, ∀ g : (Fin n → Bool) → ℝ, OrderLE k g → ∀ θ : ℝ, ¬ ∀ x, (f x = true ↔ θ < g x)}

theorem slice_PARITY_mem_orderAtLeast (d : ℕ → ℕ) (hd : ∀ n, d n ≤ n) (n : ℕ) :
    NaturalProofs.slice PARITY n ∈ OrderAtLeast d n := by
  intro k hk g hg θ H
  refine PARITY_no_threshold n (lt_of_lt_of_le hk (hd n)) hg θ (fun z => ?_)
  rw [← H z, slice_PARITY]
  rfl

/-- **The I-2 invariant is not useful.** For every bound `d n ≤ n`, the property "threshold degree
at least `d n`" contains a slice of the polynomial-time language `PARITY` at every length, so it
is not useful against `P/poly`. -/
theorem orderAtLeast_not_useful (d : ℕ → ℕ) (hd : ∀ n, d n ≤ n) :
    ¬ UsefulPpoly (OrderAtLeast d) := fun hU =>
  not_Ppoly_of_natural hU (fun N => ⟨N, le_rfl, slice_PARITY_mem_orderAtLeast d hd N⟩)
    PARITY_mem_Ppoly

/-- **Interaction-order lower bounds do not imply superpolynomial time.** A language in `P_TM`
has maximal threshold degree at every length. -/
theorem order_lower_bound_in_P : ∃ L ∈ P_TM, ∀ n k, k < n → ∀ g : (Fin n → Bool) → ℝ,
    OrderLE k g → ∀ θ : ℝ, ¬ ∀ z : Fin n → Bool, (List.ofFn z ∈ L ↔ θ < g z) :=
  ⟨PARITY, PARITY_mem_P_TM, fun n _ hk _ hg θ => PARITY_no_threshold n hk hg θ⟩

/-! ## The separator measure in the cube -/

theorem flip_eq {n : ℕ} (x : Assignment n) (i : Fin n) :
    PVNP.PartIII.flip x i = PVNP.InterferenceOrder.flip i x := rfl

/-- **`PARITY` has the maximal separator measure `n 2ⁿ`.** -/
theorem PARITY_interface (n : ℕ) : directedBoundaryCount (NaturalProofs.slice PARITY n) = n * 2 ^ n := by
  have h : ∀ i : Fin n, directionalBoundaryCount (NaturalProofs.slice PARITY n) i = 2 ^ n := by
    intro i
    unfold directionalBoundaryCount
    rw [Finset.filter_true_of_mem (fun x _ => by
      rw [slice_PARITY, slice_PARITY, flip_eq, par_flip]
      cases par (List.ofFn x) <;> simp)]
    simp
  simp [directedBoundaryCount, h]

/-- The parity twist of a Boolean function. -/
def twist {n : ℕ} (f : BF n) : BF n := fun x => xor (f x) (par (List.ofFn x))

theorem twist_twist {n : ℕ} (f : BF n) : twist (twist f) = f := by
  funext x
  simp [twist]

theorem directional_add_twist {n : ℕ} (f : BF n) (i : Fin n) :
    directionalBoundaryCount f i + directionalBoundaryCount (twist f) i = 2 ^ n := by
  unfold directionalBoundaryCount
  have h : (univ.filter fun x : Assignment n => twist f x ≠ twist f (PVNP.PartIII.flip x i)) =
      univ.filter fun x : Assignment n => ¬ (f x ≠ f (PVNP.PartIII.flip x i)) := by
    refine Finset.filter_congr fun x _ => ?_
    simp only [twist, flip_eq, par_flip]
    cases f x <;> cases f (PVNP.InterferenceOrder.flip i x) <;> cases par (List.ofFn x) <;> simp
  rw [h, Finset.filter_card_add_filter_neg_card_eq_card]
  simp

/-- **Parity duality**: `B→(f) + B→(f ⊕ PARITY) = n 2ⁿ`. -/
theorem directed_add_twist {n : ℕ} (f : BF n) :
    directedBoundaryCount f + directedBoundaryCount (twist f) = n * 2 ^ n := by
  unfold directedBoundaryCount
  rw [← Finset.sum_add_distrib]
  simp [directional_add_twist]

/-- The I-32 property in the cube: separator measure at least `2ⁿ`. -/
def BigInterface : ∀ n, Set (BF n) := fun n => {f | 2 ^ n ≤ directedBoundaryCount f}

/-- **Largeness.** At least half of all functions on `n ≥ 2` bits have separator measure at
least `2ⁿ`. -/
theorem bigInterface_large (n : ℕ) (hn : 2 ≤ n) :
    2 ^ (2 ^ n) ≤ 2 ^ (1 * n) * count BigInterface n := by
  classical
  have hcard : (univ : Finset (BF n)).card = 2 ^ (2 ^ n) := by simp
  have hsplit := Finset.filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (BF n)))
    (fun f => f ∈ BigInterface n)
  have hle : (univ.filter fun f : BF n => ¬ f ∈ BigInterface n).card ≤
      (univ.filter fun f : BF n => f ∈ BigInterface n).card := by
    refine Finset.card_le_card_of_injOn twist (fun f hf => ?_) (fun f _ g _ h => ?_)
    · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, BigInterface, not_le] at hf ⊢
      have hd := directed_add_twist f
      have : 2 * 2 ^ n ≤ n * 2 ^ n := Nat.mul_le_mul_right _ hn
      omega
    · simpa [twist_twist] using congrArg twist h
  have hc : count BigInterface n = (univ.filter fun f : BF n => f ∈ BigInterface n).card := by
    unfold count
    congr
  have h2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [one_mul, hc]
  calc 2 ^ (2 ^ n) = _ := (hcard ▸ hsplit).symm
    _ ≤ 2 * (univ.filter fun f : BF n => f ∈ BigInterface n).card := by omega
    _ ≤ 2 ^ n * (univ.filter fun f : BF n => f ∈ BigInterface n).card :=
      Nat.mul_le_mul_right _ h2

theorem slice_PARITY_mem_bigInterface (n : ℕ) (hn : 1 ≤ n) :
    NaturalProofs.slice PARITY n ∈ BigInterface n := by
  show 2 ^ n ≤ directedBoundaryCount (NaturalProofs.slice PARITY n)
  rw [PARITY_interface]
  exact Nat.le_mul_of_pos_left _ hn

/-- **The I-32 invariant is not useful against `P/poly`.** -/
theorem bigInterface_not_useful : ¬ UsefulPpoly BigInterface := fun hU =>
  not_Ppoly_of_natural hU (fun N => ⟨N + 1, by omega, slice_PARITY_mem_bigInterface _ (by omega)⟩)
    PARITY_mem_Ppoly

/-! ## The decider-independent reading of I-32 -/

/-- **Cube reading of I-32**: the accepted region of the slice at infinitely many lengths `n` has
separator measure at least `c₀ 2^{γ n}`. The measure belongs to the language, so it is the same
for every decider. -/
def CubeGrowth (L : Set (List Bool)) : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ γ : ℝ, 0 < γ ∧ ∀ N : ℕ, ∃ n ≥ N,
    c₀ * (2 : ℝ) ^ (γ * n) ≤ (directedBoundaryCount (NaturalProofs.slice L n) : ℝ)

theorem cubeGrowth_PARITY : CubeGrowth PARITY := by
  refine ⟨1, one_pos, 1, one_pos, fun N => ⟨N + 1, by omega, ?_⟩⟩
  rw [PARITY_interface, one_mul, one_mul, Real.rpow_natCast]
  push_cast
  nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) (N + 1)]

/-- Words whose clauses are the single slots `(1, q, 1)`. -/
def wordOf (qs : List Bool) : List Bool := qs.flatMap fun q => [true, q, true]

theorem wordOf_cons (q : Bool) (qs : List Bool) :
    wordOf (q :: qs) = true :: q :: true :: wordOf qs := rfl

theorem wordOf_length (qs : List Bool) : (wordOf qs).length = 3 * qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [wordOf_cons]
    simp [ih]
    ring

theorem wordOf_injective : ∀ {qs qs' : List Bool}, wordOf qs = wordOf qs' → qs = qs'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [wordOf] at h
  | _ :: _, [], h => by simp [wordOf] at h
  | q :: qs, q' :: qs', h => by
    rw [wordOf_cons, wordOf_cons] at h
    simp only [List.cons.injEq, true_and] at h
    rw [h.1, wordOf_injective h.2]

open PVNP.Discrete.SATV in
theorem chk_wordOf (qs : List Bool) : chkFrom [true] (wordOf qs) 0 false true = true := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [wordOf_cons, chk_cons3]
    simp [lit, ih]

open PVNP.Discrete.SATV in
theorem wordOf_mem (q : Bool) (qs : List Bool) : wordOf (q :: qs) ∈ SAT_dense :=
  ⟨[true], by simp only [wordOf_length, List.length_cons, List.length_nil]; omega, chk_wordOf _⟩

open PVNP.Discrete.SATV in
theorem not_mem_empty_clause (rest : List Bool) : false :: false :: true :: rest ∉ SAT_dense := by
  rintro ⟨w, -, hw⟩
  rw [chk_cons3] at hw
  split_ifs at hw <;> simp_all [lit]

/-- Cube points: the word `(1, 0, 1)(1, q₀, 1)…(1, q_{k-1}, 1)`. -/
def cubePt (k : ℕ) (q : Fin k → Bool) : Fin (3 * (k + 1)) → Bool :=
  fun t => (wordOf (false :: List.ofFn q)).getD t false

theorem ofFn_cubePt (k : ℕ) (q : Fin k → Bool) :
    List.ofFn (cubePt k q) = wordOf (false :: List.ofFn q) := by
  apply List.ext_getElem
  · rw [List.length_ofFn, wordOf_length]
    simp
  · intro t h1 h2
    rw [List.getElem_ofFn]
    show (wordOf (false :: List.ofFn q)).getD t false = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

theorem ofFn_flip_cubePt (k : ℕ) (q : Fin k → Bool) :
    List.ofFn (PVNP.PartIII.flip (cubePt k q) ⟨0, by omega⟩) =
      false :: false :: true :: wordOf (List.ofFn q) := by
  apply List.ext_getElem
  · rw [List.length_ofFn]
    simp [wordOf_length]
    ring
  · intro t h1 h2
    rw [List.getElem_ofFn]
    rcases t with _ | s
    · show (Function.update (cubePt k q) ⟨0, _⟩ (!cubePt k q ⟨0, _⟩)) ⟨0, _⟩ = _
      rw [Function.update_self]
      simp [cubePt, wordOf_cons]
    · show (Function.update (cubePt k q) ⟨0, _⟩ (!cubePt k q ⟨0, _⟩)) ⟨s + 1, _⟩ = _
      rw [Function.update_of_ne (by simp [Fin.ext_iff])]
      simp only [cubePt, wordOf_cons, List.getD_cons_succ, List.getElem_cons_succ]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h2),
        Option.getD_some]

theorem SAT_dense_directional (k : ℕ) :
    2 ^ k ≤ directionalBoundaryCount (NaturalProofs.slice PVNP.Discrete.SATV.SAT_dense (3 * (k + 1)))
      ⟨0, by omega⟩ := by
  classical
  unfold directionalBoundaryCount
  have hk : (univ : Finset (Fin k → Bool)).card = 2 ^ k := by simp
  rw [← hk]
  refine Finset.card_le_card_of_injOn (cubePt k) (fun q _ => ?_) (fun q _ q' _ h => ?_)
  · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
    unfold NaturalProofs.slice
    rw [ofFn_flip_cubePt, ofFn_cubePt]
    have h1 := wordOf_mem false (List.ofFn q)
    have h2 := not_mem_empty_clause (wordOf (List.ofFn q))
    simp [h1, h2]
  · have := congrArg List.ofFn h
    rw [ofFn_cubePt, ofFn_cubePt] at this
    have h' := wordOf_injective this
    simp only [List.cons.injEq, true_and] at h'
    exact List.ofFn_injective h'

/-- **The cube reading of I-32 holds for `SAT_dense`**, unconditionally, with `c₀ = 1/2` and
`γ = 1/3`. -/
theorem cubeGrowth_SAT_dense : CubeGrowth PVNP.Discrete.SATV.SAT_dense := by
  refine ⟨1 / 2, by norm_num, 1 / 3, by norm_num, fun N => ⟨3 * (N + 1), by omega, ?_⟩⟩
  have hdir := SAT_dense_directional N
  have hsum : directionalBoundaryCount (NaturalProofs.slice PVNP.Discrete.SATV.SAT_dense (3 * (N + 1)))
      ⟨0, by omega⟩ ≤ directedBoundaryCount (NaturalProofs.slice PVNP.Discrete.SATV.SAT_dense (3 * (N + 1))) :=
    Finset.single_le_sum (f := fun i => directionalBoundaryCount
      (NaturalProofs.slice PVNP.Discrete.SATV.SAT_dense (3 * (N + 1))) i) (fun _ _ => Nat.zero_le _)
      (mem_univ _)
  have hexp : (1 / 3 : ℝ) * ((3 * (N + 1) : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hexp, Real.rpow_natCast]
  have hcast : ((2 ^ N : ℕ) : ℝ) ≤
      (directedBoundaryCount (NaturalProofs.slice PVNP.Discrete.SATV.SAT_dense (3 * (N + 1))) : ℝ) := by
    exact_mod_cast hdir.trans hsum
  push_cast at hcast
  rw [pow_succ]
  linarith

/-- **The cube reading of I-32 does not separate**: it holds for a language in `P_TM`. -/
theorem cubeGrowth_not_separating : ∃ L ∈ P_TM, CubeGrowth L :=
  ⟨PARITY, PARITY_mem_P_TM, cubeGrowth_PARITY⟩

end PVNP.CubeInterface
