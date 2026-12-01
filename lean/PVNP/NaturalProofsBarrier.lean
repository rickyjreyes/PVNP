import PVNP.TMCircuit

/-!
# The natural-proofs barrier (#100)

Razborov and Rudich (J. Comput. Syst. Sci. 55 (1997) 24–35) observed that the known circuit
lower bounds are proved through a property `P` of Boolean functions that is

* **large**: a `2^{-O(n)}` fraction of all functions on `n` bits has the property;
* **constructive**: whether a function has the property can be decided from its truth table by
  circuits of size `2^{O(n)}`, i.e. polynomial in the truth-table length;
* **useful against `P/poly`**: no function with the property has polynomial-size circuits.

They proved that such a property breaks every pseudorandom function family with polynomial-size
circuits: test the property on the truth table. A pseudorandom function never passes, since it
has small circuits; a random function passes with probability at least `2^{-O(n)}`.

This module proves both directions in the repository's circuit model (`Circuits`).

* `natural_proofs_barrier`: a natural property useful against `P/poly` and a keyed family with
  `n^e`-size circuits yield a non-adaptive distinguisher with `2ⁿ` queries, a `2^{dn}`-gate
  circuit and advantage at least `2^{-cn}`. So the family is not exponentially secure
  (`ExpSecure`). The security notion is stated against non-adaptive distinguishers only; this
  is a weaker assumption than security against all oracle circuits of the same size, so the
  theorem is the stronger form.
* `not_Ppoly_of_natural`, `satLowerBound_of_natural`: soundness of the method. A property useful
  against `P/poly` that contains infinitely many slices of `SAT_dense` proves
  `SAT_dense ∉ Ppoly`, hence `SATLowerBound` (`TMCircuit.satLowerBound_of_not_Ppoly`).
* `no_natural_SAT_proof`: the barrier for the circuit route to `SATLowerBound`. If an
  exponentially secure keyed family with polynomial-size circuits exists, no natural property
  useful against `P/poly` exists, whatever the language it is applied to.

**Assumptions.** `ExpSecure` is a cryptographic hypothesis, carried as an explicit premise and
never asserted. It is not a consequence of `P ≠ NP`; it is stronger (it implies one-way functions).
-/

namespace PVNP.NaturalProofs

open PVNP.Circuits Finset

/-- Boolean functions on `n` bits. -/
abbrev BF (n : ℕ) := (Fin n → Bool) → Bool

/-- Circuit inputs from a point of the cube. -/
def toIn {n : ℕ} (x : Fin n → Bool) : ℕ → Bool := fun i => if h : i < n then x ⟨i, h⟩ else false

/-- `f` is computed by a circuit with at most `s` gates. -/
def HasSize {n : ℕ} (f : BF n) (s : ℕ) : Prop :=
  ∃ (α : Type) (C : Circuit α), C.size ≤ s ∧ ∀ x, C.eval (toIn x) = f x

theorem HasSize.mono {n : ℕ} {f : BF n} {s t : ℕ} (h : HasSize f s) (hst : s ≤ t) : HasSize f t := by
  obtain ⟨α, C, hC, hf⟩ := h
  exact ⟨α, C, hC.trans hst, hf⟩

/-- The `i`-th point of the cube: the binary digits of `i`. -/
def pt (n i : ℕ) : Fin n → Bool := fun j => Nat.testBit i j

/-- The truth table of `f` as circuit inputs: input `i < 2ⁿ` carries `f (pt n i)`. -/
def tt {n : ℕ} (f : BF n) : ℕ → Bool := fun i => if i < 2 ^ n then f (pt n i) else false

/-! ## Distinguishers and advantage -/

/-- A non-adaptive distinguisher for functions on `n` bits: it queries the points `qs` and feeds
the answers, in order, to the circuit `C`. -/
structure NADist (n : ℕ) where
  qs : List (Fin n → Bool)
  α : Type
  C : Circuit α

/-- The output of `D` with oracle `g`. -/
def NADist.out {n : ℕ} (D : NADist n) (g : BF n) : Bool :=
  D.C.eval fun i => if i < D.qs.length then g (D.qs.getD i fun _ => false) else false

/-- The probability that a Boolean event holds on a finite uniform sample space. -/
noncomputable def prob {Ω : Type} [Fintype Ω] (E : Ω → Bool) : ℚ :=
  ((univ.filter fun w => E w = true).card : ℚ) / Fintype.card Ω

/-- The advantage of `D` in telling a random key of `F` from a uniformly random function. -/
noncomputable def adv {n : ℕ} {K : Type} [Fintype K] (D : NADist n) (F : K → BF n) : ℚ :=
  |prob (fun k => D.out (F k)) - prob (fun g : BF n => D.out g)|

/-- **Exponential pseudorandomness.** For every `c`, at all large `n`, distinguishers with at most
`2^{cn}` queries and `2^{cn}` gates have advantage below `2^{-cn}`. -/
def ExpSecure {K : ℕ → Type} [∀ n, Fintype (K n)] (F : ∀ n, K n → BF n) : Prop :=
  ∀ c : ℕ, ∃ n₀, ∀ n ≥ n₀, ∀ D : NADist n, D.qs.length ≤ 2 ^ (c * n) →
    D.C.size ≤ 2 ^ (c * n) → adv D (F n) < 1 / 2 ^ (c * n)

/-! ## Natural properties -/

open Classical in
/-- The number of functions on `n` bits with property `P`. -/
noncomputable def count (P : ∀ n, Set (BF n)) (n : ℕ) : ℕ := (univ.filter fun f : BF n => f ∈ P n).card

/-- `P` is natural with largeness constant `c` and constructivity constant `d`. -/
structure Natural (P : ∀ n, Set (BF n)) (c d : ℕ) : Prop where
  /-- at least a `2^{-cn}` fraction of all functions has the property -/
  large : ∃ n₀, ∀ n ≥ n₀, 2 ^ (2 ^ n) ≤ 2 ^ (c * n) * count P n
  /-- circuits of size `2^{dn}` decide the property from the truth table -/
  constructive : ∃ n₀, ∀ n ≥ n₀, ∃ (α : Type) (C : Circuit α), C.size ≤ 2 ^ (d * n) ∧
    ∀ f : BF n, C.eval (tt f) = true ↔ f ∈ P n

/-- `P` is useful against `P/poly`: for every `e`, at all large `n`, no function with the property
has a circuit of size `n^e`. -/
def UsefulPpoly (P : ∀ n, Set (BF n)) : Prop :=
  ∀ e : ℕ, ∃ n₀, ∀ n ≥ n₀, ∀ f ∈ P n, ¬ HasSize f (n ^ e)

/-- The truth-table distinguisher: query every point of the cube, then run `C`. -/
def ttDist {n : ℕ} {α : Type} (C : Circuit α) : NADist n :=
  ⟨(List.range (2 ^ n)).map (pt n), α, C⟩

theorem ttDist_out {n : ℕ} {α : Type} (C : Circuit α) (g : BF n) :
    (ttDist (n := n) C).out g = C.eval (tt g) := by
  simp only [NADist.out, ttDist, List.length_map, List.length_range]
  congr 1
  funext i
  by_cases hi : i < 2 ^ n
  · rw [if_pos hi, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
      List.getElem_range]
    simp [tt, hi]
  · simp [tt, hi]

/-- **Razborov–Rudich.** A natural property useful against `P/poly` breaks every keyed family
whose functions have `n^e`-size circuits. -/
theorem natural_proofs_barrier {P : ∀ n, Set (BF n)} {c d : ℕ} (hP : Natural P c d)
    (hU : UsefulPpoly P) {K : ℕ → Type} [∀ n, Fintype (K n)] (F : ∀ n, K n → BF n) (e : ℕ)
    (hF : ∀ n k, HasSize (F n k) (n ^ e)) : ¬ ExpSecure F := by
  classical
  intro hsec
  obtain ⟨n₁, hl⟩ := hP.large
  obtain ⟨n₂, hc⟩ := hP.constructive
  obtain ⟨n₃, hu⟩ := hU e
  obtain ⟨n₄, hs⟩ := hsec (c + d + 1)
  set n := max (max n₁ n₂) (max n₃ n₄)
  obtain ⟨α, C, hCsize, hC⟩ := hc n (by omega)
  set D : NADist n := ttDist C
  -- every key fails the test
  have hkey : ∀ k, D.out (F n k) = false := by
    intro k
    rw [ttDist_out]
    by_contra h
    rw [Bool.not_eq_false] at h
    exact hu n (by omega) (F n k) ((hC _).1 h) (hF n k)
  have hprobK : prob (fun k => D.out (F n k)) = 0 := by
    simp [prob, hkey]
  -- a random function passes with probability `count / 2^(2^n)`
  have hfilt : (univ.filter fun g : BF n => D.out g = true) = univ.filter fun g => g ∈ P n :=
    Finset.filter_congr fun g _ => by rw [ttDist_out]; exact hC g
  have hcard : Fintype.card (BF n) = 2 ^ (2 ^ n) := by simp
  have hprobR : prob (fun g : BF n => D.out g) = (count P n : ℚ) / 2 ^ (2 ^ n) := by
    simp only [prob, hfilt, hcard, count]
    push_cast
    rfl
  have hadv : adv D (F n) = (count P n : ℚ) / 2 ^ (2 ^ n) := by
    rw [adv, hprobK, hprobR, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
  -- largeness: the advantage is at least `2^{-cn}`
  have hlarge : (1 : ℚ) / 2 ^ (c * n) ≤ (count P n : ℚ) / 2 ^ (2 ^ n) := by
    have h := hl n (by omega)
    rw [le_div_iff₀ (by positivity), div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    have : ((2 ^ (2 ^ n) : ℕ) : ℚ) ≤ ((2 ^ (c * n) * count P n : ℕ) : ℚ) := by exact_mod_cast h
    push_cast at this
    linarith
  -- the distinguisher is within the security budget
  have hq : D.qs.length ≤ 2 ^ ((c + d + 1) * n) := by
    simp only [D, ttDist, List.length_map, List.length_range]
    exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hsz : D.C.size ≤ 2 ^ ((c + d + 1) * n) :=
    hCsize.trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
  have hsec' := hs n (by omega) D hq hsz
  rw [hadv] at hsec'
  have hmono : (1 : ℚ) / 2 ^ ((c + d + 1) * n) ≤ 1 / 2 ^ (c * n) :=
    one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by nlinarith))
  linarith

/-! ## Soundness of the method and the barrier for `SAT_dense` -/

open Classical in
/-- The slice of a language at length `n`. -/
noncomputable def slice (L : Set (List Bool)) (n : ℕ) : BF n := fun x => decide (List.ofFn x ∈ L)

theorem getD_ofFn {n : ℕ} (x : Fin n → Bool) (i : ℕ) : (List.ofFn x).getD i false = toIn x i := by
  unfold toIn
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_ofFn]
  · rw [List.getD_eq_default _ _ (by simpa using h)]

/-- A polynomial size bound is eventually below `n^(deg + 1)`. -/
theorem eval_le_pow (p : Polynomial ℕ) {n : ℕ} (hn : 1 ≤ n) (hp : p.eval 1 ≤ n) :
    p.eval n ≤ n ^ (p.natDegree + 1) := by
  have hbound : p.eval n ≤ p.eval 1 * n ^ p.natDegree := by
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range (x := 1), Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    rw [one_pow, mul_one]
    exact Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  calc p.eval n ≤ p.eval 1 * n ^ p.natDegree := hbound
    _ ≤ n * n ^ p.natDegree := Nat.mul_le_mul_right _ hp
    _ = n ^ (p.natDegree + 1) := by ring

/-- Languages in `Ppoly` have slices with circuits of size `n^e` for one `e`. -/
theorem slice_hasSize_of_Ppoly {L : Set (List Bool)} (hL : L ∈ Ppoly) :
    ∃ e n₀, ∀ n ≥ n₀, HasSize (slice L n) (n ^ e) := by
  classical
  obtain ⟨p, hp⟩ := hL
  refine ⟨p.natDegree + 1, max 1 (p.eval 1), fun n hn => ?_⟩
  obtain ⟨α, C, hsize, hdec⟩ := hp n
  refine ⟨α, C, hsize.trans (eval_le_pow p (by omega) (by omega)), fun x => ?_⟩
  have h := hdec (List.ofFn x) List.length_ofFn
  simp only [getD_ofFn] at h
  rw [slice, Bool.eq_iff_iff, decide_eq_true_iff]
  exact h

/-- **Soundness.** A property useful against `P/poly` that contains infinitely many slices of `L`
proves `L ∉ Ppoly`. -/
theorem not_Ppoly_of_natural {P : ∀ n, Set (BF n)} (hU : UsefulPpoly P) {L : Set (List Bool)}
    (hio : ∀ N, ∃ n ≥ N, slice L n ∈ P n) : L ∉ Ppoly := by
  intro hL
  obtain ⟨e, n₀, he⟩ := slice_hasSize_of_Ppoly hL
  obtain ⟨n₃, hu⟩ := hU e
  obtain ⟨n, hn, hmem⟩ := hio (max n₀ n₃)
  exact hu n (by omega) _ hmem (he n (by omega))

/-- A useful property containing infinitely many slices of `SAT_dense` proves `SATLowerBound`. -/
theorem satLowerBound_of_natural {P : ∀ n, Set (BF n)} (hU : UsefulPpoly P)
    (hio : ∀ N, ∃ n ≥ N, slice PVNP.Discrete.SATV.SAT_dense n ∈ P n) :
    PVNP.CrossingSAT.SATLowerBound :=
  PVNP.TMCircuit.satLowerBound_of_not_Ppoly (not_Ppoly_of_natural hU hio)

/-- **The barrier for natural proofs of `SATLowerBound`.** If some keyed family with
polynomial-size circuits is exponentially secure, then no natural property is useful against
`P/poly`; in particular none proves `SATLowerBound` through `satLowerBound_of_natural`. -/
theorem no_natural_SAT_proof {K : ℕ → Type} [∀ n, Fintype (K n)] (F : ∀ n, K n → BF n) (e : ℕ)
    (hF : ∀ n k, HasSize (F n k) (n ^ e)) (hsec : ExpSecure F) :
    ¬ ∃ (P : ∀ n, Set (BF n)) (c d : ℕ), Natural P c d ∧ UsefulPpoly P := by
  rintro ⟨P, c, d, hP, hU⟩
  exact natural_proofs_barrier hP hU F e hF hsec

end PVNP.NaturalProofs
