import PVNP.RecursiveElimination
import PVNP.NaturalProofsBarrier
import PVNP.RelativizationBarrier

/-!
# Representation-independent invariants for effective zero sets: the program and its tests

The circuit route to `SATLowerBound` (`RecursiveElimination.satLowerBound_of_effZero_not_Ppoly`)
needs an admissible formula family `F` (polynomially many clauses over polynomially many
variables, `Admissible`) whose effective zero set `effZero F = {x | min_y E_{F_|x|}(x, y) = 0}`
has no polynomial-size circuits. A natural way to attempt this is through a **semantic invariant**
`Φ` of Boolean functions with three properties:

1. `Φ` depends only on the function, so every representation of the same function has the same
   value. Every `Invariant` below has this property by construction: it is a function of the
   truth table.
2. `Φ` is polynomially bounded on circuits: a function computed by a circuit with `s` gates on
   `n` inputs has `Φ ≤ q(n + s)` for one polynomial `q` (`CircuitBounded`).
3. `Φ` grows superpolynomially on the slices of an effective zero set (`Superpoly`).

**The program is sound** (`not_Ppoly_of_invariant`, `program_transfer_admissible`): (2) and (3)
give `effZero F ∉ Ppoly`, hence `SATLowerBound` and `P_WCC ≠ NP_WCC` through the existing
transfers.

**The exact invariant.** Circuit complexity satisfies (1) and (2) (`circuitComplexity_bounded`).
For it, (3) is exactly superpolynomial circuit size (`superpoly_circuitComplexity_iff`, which uses
a circuit for every function, `exists_hasSize`). Every `P/poly` language and every `NP_TM`
language is the effective zero set of an admissible family (`effZero_of_Ppoly`,
`effZero_of_NP_TM`, through the Tseitin encoding with the input variables moved to the front,
`mem_effZero_tseitinFam`). So (3) for circuit complexity on some admissible family holds iff
`SAT_dense ∉ Ppoly` (`circuitComplexity_program_iff`, `exists_admissible_not_Ppoly_iff`). For this
invariant the remaining step of the program is the open problem itself.

**The regression tests.** Each test gives an invariant that a lower-bound argument might use, and
an admissible family whose effective zero set has exponential invariant (so (3) holds) but lies
in `P/poly`. So property (2) fails (`not_bounded_of_fails`), and the inference from (3) to a lower
bound breaks at (2).

* `halfResid`: the number of distinct residual functions across the balanced partition into the
  first and second half (the rows of the communication matrix; operational distinguishability).
  Binary inner product has `2^m` residuals on `2m` inputs (`halfResid_ip`) and circuits of size
  `7m + 1` (`ip_hasSize`): `halfResid_not_bounded`, `halfResid_fails`.
* `minResid`: the residual count across the worst balanced partition, which does not depend on the
  order of the inputs. The universal quadratic form `⊕_{i,j<n} Z_{ij} x_i x_j` on `n + n²` inputs
  has at least `2^m` residuals across every balanced partition when `n = 4m + 4` (`resid_qf_ge`:
  a matching, or an anchor found by the pigeonhole principle, gives an inner product of size `m`
  across the partition). It has circuits of size `9n² + 1` (`qf_hasSize`):
  `minResid_not_bounded`, `minResid_fails`.
* `mobSupp`: the number of nonzero coefficients of the multilinear (Möbius) expansion, i.e. the
  algebraic interaction terms. `OR` has `2ⁿ − 1` of them (`mobSupp_or`) and circuits of size
  `2n + 1` (`or_hasSize`): `mobSupp_not_bounded`, `mobSupp_fails`.
* State counting: the residual count across `A` is at most `2^|A|` (`resid_le_two_pow_card`).
  `2^n` distinguishable states need only `n` bits, and the logarithm of any such count is at most
  linear.
* The auxiliary-free CNF size of the effective energy is the repository's earlier test:
  `RecursiveElimination.chain_representation_growth` (parity needs `2^(m−1)` clauses) against the
  linear XOR chain.

None of this proves `SATLowerBound`. That statement and classical `P` versus `NP` remain open.
-/

namespace PVNP.InvariantRegression

open PVNP.Circuits PVNP.NaturalProofs PVNP.PartI Finset

/-! ## 1. The invariant program -/

/-- A **truth-table invariant**: a function of the Boolean function alone. Every representation
of the same function (circuit, formula, constraint system, physical device) has the same value. -/
abbrev Invariant := ∀ n, BF n → ℕ

/-- **Property (2).** The invariant is polynomially bounded on circuits: a function on `n` bits
computed with `s` gates has invariant at most `q(n + s)`. -/
def CircuitBounded (Φ : Invariant) : Prop :=
  ∃ q : Polynomial ℕ, ∀ (n : ℕ) (f : BF n) (s : ℕ), HasSize f s → Φ n f ≤ q.eval (n + s)

/-- **Property (3).** The invariant of the slices of `L` is not bounded by any polynomial. -/
def Superpoly (Φ : Invariant) (L : Set (List Bool)) : Prop :=
  ∀ q : Polynomial ℕ, ∃ n, q.eval n < Φ n (slice L n)

/-- **Soundness of the program.** A circuit-bounded invariant that is superpolynomial on the
slices of `L` shows that `L` has no polynomial-size circuits. -/
theorem not_Ppoly_of_invariant {Φ : Invariant} {L : Set (List Bool)} (hΦ : CircuitBounded Φ)
    (hL : Superpoly Φ L) : L ∉ Ppoly := by
  intro hP
  obtain ⟨q, hq⟩ := hΦ
  obtain ⟨e, n₀, he⟩ := slice_hasSize_of_Ppoly hP
  set K := ∑ n ∈ range n₀, Φ n (slice L n)
  obtain ⟨n, hn⟩ := hL (q.comp (Polynomial.X + Polynomial.X ^ e) + Polynomial.C K)
  simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_pow,
    Polynomial.eval_C] at hn
  by_cases h : n₀ ≤ n
  · have := hq n _ _ (he n h)
    omega
  · have : Φ n (slice L n) ≤ K :=
      Finset.single_le_sum (f := fun n => Φ n (slice L n)) (fun _ _ => Nat.zero_le _)
        (mem_range.2 (by omega))
    omega

/-- **Transfer of the program.** For a polynomial-size formula family, a circuit-bounded invariant
that is superpolynomial on its effective zero set proves `SATLowerBound` and the original
separation `P_WCC ≠ NP_WCC`. -/
theorem program_transfer {Φ : Invariant} (hΦ : CircuitBounded Φ) (F : ℕ → Formula) (V : ℕ → ℕ)
    (hV : ∀ n, n < V n) (hvars : ∀ n, ∀ c ∈ F n, ∀ l ∈ c, l.1 < V n)
    (pF pV : Polynomial ℕ) (hF : ∀ n, (F n).length ≤ pF.eval n) (hVp : ∀ n, V n ≤ pV.eval n)
    (h3 : Superpoly Φ (RecursiveElimination.effZero F)) :
    CrossingSAT.SATLowerBound ∧ Discrete.P_WCC ≠ Discrete.NP_WCC :=
  ⟨RecursiveElimination.satLowerBound_of_effZero_not_Ppoly F V hV hvars pF pV hF hVp
      (not_Ppoly_of_invariant hΦ h3),
    RecursiveElimination.wcc_separation_of_effZero_not_Ppoly F V hV hvars pF pV hF hVp
      (not_Ppoly_of_invariant hΦ h3)⟩

/-- Circuit complexity: the least size of a circuit computing the function. Every function has a
circuit (`exists_hasSize`), so the infimum is attained (`circuitComplexity_spec`). -/
noncomputable def circuitComplexity : Invariant := fun _ f => sInf {s | HasSize f s}

/-- **Property (2) is satisfiable.** Circuit complexity is circuit-bounded, with `q = X`. For this
invariant property (3) on `effZero F` is the target statement itself. -/
theorem circuitComplexity_bounded : CircuitBounded circuitComplexity :=
  ⟨Polynomial.X, fun n f s h => by
    simp only [circuitComplexity, Polynomial.eval_X]
    exact (Nat.sInf_le h).trans (Nat.le_add_left s n)⟩

/-- An invariant that exceeds `2^m` on functions with circuits of size `p(m)` (for a polynomial
`p` and `m` inputs `a m`, with `a` polynomial too) is not circuit-bounded. -/
theorem not_bounded_of_family {Φ : Invariant} (a : ℕ → ℕ) (g : ∀ m, BF (a m))
    (pa ps : Polynomial ℕ) (ha : ∀ m, a m ≤ pa.eval m) (hs : ∀ m, HasSize (g m) (ps.eval m))
    (hg : ∀ m, 2 ^ m ≤ Φ (a m) (g m)) : ¬ CircuitBounded Φ := by
  rintro ⟨q, hq⟩
  obtain ⟨N, hN⟩ := Relativization.poly_lt_two_pow (q.comp (pa + ps))
  have h1 := hq (a N) (g N) _ (hs N)
  have h2 : q.eval (a N + ps.eval N) ≤ (q.comp (pa + ps)).eval N := by
    rw [Polynomial.eval_comp, Polynomial.eval_add]
    exact Circuits.poly_eval_mono q (Nat.add_le_add_right (ha N) _)
  have := hN N le_rfl
  have := hg N
  omega

/-! ## 2. Circuits from gate lists -/

/-- The circuit on registers `0, …, len − 1` with gate `g k` at register `k`, where gate `k`
reads only registers below `k`. -/
def ofGates (g : ℕ → Gate ℕ) (len out : ℕ) (hg : ∀ k < len, ∀ b ∈ (g k).args, b < k) :
    Circuit ℕ where
  gate k := if k < len then g k else .const false
  rank k := k
  wf := by
    intro a b hb
    by_cases ha : a < len
    · rw [if_pos ha] at hb
      exact hg a ha b hb
    · rw [if_neg ha] at hb
      simp [Gate.args] at hb
  regs := List.range len
  triv := by
    intro a ha
    rw [if_neg (by simpa using ha)]
  out := out

section OfGates

variable {g : ℕ → Gate ℕ} {len out : ℕ} {hg : ∀ k < len, ∀ b ∈ (g k).args, b < k}

theorem ofGates_size : (ofGates g len out hg).size = len := by
  simp [Circuit.size, ofGates]

theorem ofGates_val (X : ℕ → Bool) {k : ℕ} (hk : k < len) :
    (ofGates g len out hg).val X k = (g k).eval ((ofGates g len out hg).val X) X := by
  rw [Circuit.val_eq]
  simp only [ofGates, if_pos hk]

end OfGates

/-! ## 3. Two linear-size circuit families -/

/-- `OR` of `n` bits. -/
def orF (n : ℕ) : BF n := fun x => decide (∃ i, x i = true)

/-- Register `0` is `false`; register `2k + 1` reads input `k`; register `2k + 2` is the `OR` of
registers `2k` and `2k + 1`. -/
def orGate (k : ℕ) : Gate ℕ :=
  if k = 0 then .const false else if k % 2 = 1 then .inp (k / 2) else .or (k - 2) (k - 1)

theorem orGate_args (k : ℕ) : ∀ b ∈ (orGate k).args, b < k := by
  intro b hb
  unfold orGate at hb
  split_ifs at hb
  all_goals simp [Gate.args] at hb
  all_goals omega

/-- The `OR` circuit with `2n + 1` registers. -/
def orCirc (n : ℕ) : Circuit ℕ := ofGates orGate (2 * n + 1) (2 * n) (fun k _ => orGate_args k)

theorem orCirc_val_eq (n : ℕ) (X : ℕ → Bool) {k : ℕ} (hk : k < 2 * n + 1) :
    (orCirc n).val X k = (orGate k).eval ((orCirc n).val X) X :=
  ofGates_val X hk

theorem orCirc_val (n : ℕ) (X : ℕ → Bool) :
    ∀ j ≤ n, (orCirc n).val X (2 * j) = decide (∃ i < j, X i = true) := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [orCirc_val_eq n X (by omega)]
    simp [orGate, Gate.eval]
  | succ j ih =>
    intro hj
    have g2 : orGate (2 * (j + 1)) = .or (2 * j) (2 * j + 1) := by
      unfold orGate
      rw [if_neg (by omega), if_neg (by omega)]
      congr 1
    have g1 : orGate (2 * j + 1) = .inp j := by
      unfold orGate
      rw [if_neg (by omega), if_pos (by omega)]
      congr 1
      omega
    rw [orCirc_val_eq n X (by omega), g2]
    simp only [Gate.eval]
    rw [ih (by omega), orCirc_val_eq n X (by omega), g1]
    simp only [Gate.eval]
    rcases Bool.eq_false_or_eq_true (X j) with hx | hx
    · rw [hx, Bool.or_true]
      exact (decide_eq_true ⟨j, by omega, hx⟩).symm
    · rw [hx, Bool.or_false, decide_eq_decide]
      constructor
      · rintro ⟨i, hi, h⟩
        exact ⟨i, by omega, h⟩
      · rintro ⟨i, hi, h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact ⟨i, hi, h⟩
        · rw [hx] at h
          exact absurd h (by simp)

/-- **`OR` has linear-size circuits.** -/
theorem or_hasSize (n : ℕ) : HasSize (orF n) (2 * n + 1) := by
  refine ⟨ℕ, orCirc n, by simp [orCirc, ofGates_size], fun x => ?_⟩
  show (orCirc n).val (toIn x) (2 * n) = orF n x
  rw [orCirc_val n (toIn x) n le_rfl, orF, decide_eq_decide]
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨⟨i, hi⟩, by simpa [toIn, hi] using h⟩
  · rintro ⟨i, h⟩
    exact ⟨i, i.2, by simpa [toIn, i.2] using h⟩

/-- Running parity of `X j ∧ X (m + j)` over `j < J`. -/
def ipAcc (X : ℕ → Bool) (m : ℕ) : ℕ → Bool
  | 0 => false
  | j + 1 => xor (ipAcc X m j) (X j && X (m + j))

/-- **Binary inner product** on `2m` bits: the parity of `x_j ∧ x_{m+j}` over `j < m`. -/
def ipF (m : ℕ) : BF (2 * m) := fun x => ipAcc (toIn x) m m

/-- Block `q` of the inner-product circuit occupies registers `7q + 1, …, 7q + 7`: the inputs `q`
and `m + q`, their `AND` `t`, and `XOR(r, t) = (r ∨ t) ∧ ¬(r ∧ t)` with the running parity `r` in
register `7q`. -/
def ipBlock (m q : ℕ) : ℕ → Gate ℕ
  | 0 => .inp q
  | 1 => .inp (m + q)
  | 2 => .and (7 * q + 1) (7 * q + 2)
  | 3 => .or (7 * q) (7 * q + 3)
  | 4 => .and (7 * q) (7 * q + 3)
  | 5 => .not (7 * q + 5)
  | 6 => .and (7 * q + 4) (7 * q + 6)
  | _ => .const false

/-- Register `0` is `false`; register `7q + r + 1` is gate `r` of block `q`. -/
def ipGate (m k : ℕ) : Gate ℕ :=
  if k = 0 then .const false else ipBlock m ((k - 1) / 7) ((k - 1) % 7)

theorem ipGate_block (m j r : ℕ) {k : ℕ} (hk : k = 7 * j + r + 1) (hr : r < 7) :
    ipGate m k = ipBlock m j r := by
  subst hk
  unfold ipGate
  rw [if_neg (by omega), show (7 * j + r + 1 - 1) / 7 = j by omega,
    show (7 * j + r + 1 - 1) % 7 = r by omega]

theorem ipGate_args (m k : ℕ) : ∀ b ∈ (ipGate m k).args, b < k := by
  intro b hb
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [ipGate, Gate.args] at hb
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 7 ∧ k = 7 * q + r + 1 :=
    ⟨(k - 1) / 7, (k - 1) % 7, Nat.mod_lt _ (by norm_num), by omega⟩
  rw [ipGate_block m q r rfl hr] at hb
  interval_cases r
  all_goals simp [ipBlock, Gate.args] at hb
  all_goals omega

/-- The inner-product circuit with `7m + 1` registers. -/
def ipCirc (m : ℕ) : Circuit ℕ := ofGates (ipGate m) (7 * m + 1) (7 * m) (fun k _ => ipGate_args m k)

theorem ipCirc_val_eq (m : ℕ) (X : ℕ → Bool) {k : ℕ} (hk : k < 7 * m + 1) :
    (ipCirc m).val X k = (ipGate m k).eval ((ipCirc m).val X) X :=
  ofGates_val X hk

theorem ipCirc_val (m : ℕ) (X : ℕ → Bool) :
    ∀ j ≤ m, (ipCirc m).val X (7 * j) = ipAcc X m j := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [ipCirc_val_eq m X (by omega)]
    simp [ipGate, ipAcc, Gate.eval]
  | succ j ih =>
    intro hj
    have v : ∀ r, r < 7 → (ipCirc m).val X (7 * j + r + 1)
        = (ipBlock m j r).eval ((ipCirc m).val X) X := by
      intro r hr
      rw [ipCirc_val_eq m X (by omega), ipGate_block m j r rfl hr]
    have h1 : (ipCirc m).val X (7 * j + 1) = X j := v 0 (by norm_num)
    have h2 : (ipCirc m).val X (7 * j + 2) = X (m + j) := v 1 (by norm_num)
    have h3 : (ipCirc m).val X (7 * j + 3) = (X j && X (m + j)) := by
      rw [v 2 (by norm_num)]; simp only [ipBlock, Gate.eval]; rw [h1, h2]
    have h4 : (ipCirc m).val X (7 * j + 4) = (ipAcc X m j || (X j && X (m + j))) := by
      rw [v 3 (by norm_num)]; simp only [ipBlock, Gate.eval]; rw [ih (by omega), h3]
    have h5 : (ipCirc m).val X (7 * j + 5) = (ipAcc X m j && (X j && X (m + j))) := by
      rw [v 4 (by norm_num)]; simp only [ipBlock, Gate.eval]; rw [ih (by omega), h3]
    have h6 : (ipCirc m).val X (7 * j + 6) = !(ipAcc X m j && (X j && X (m + j))) := by
      rw [v 5 (by norm_num)]; simp only [ipBlock, Gate.eval]; rw [h5]
    rw [show 7 * (j + 1) = 7 * j + 6 + 1 by ring, v 6 (by norm_num)]
    simp only [ipBlock, Gate.eval]
    rw [h4, h6, ipAcc]
    cases ipAcc X m j <;> cases (X j && X (m + j)) <;> rfl

/-- **Binary inner product has linear-size circuits.** -/
theorem ip_hasSize (m : ℕ) : HasSize (ipF m) (7 * m + 1) := by
  refine ⟨ℕ, ipCirc m, by simp [ipCirc, ofGates_size], fun x => ?_⟩
  show (ipCirc m).val (toIn x) (7 * m) = ipF m x
  rw [ipCirc_val m (toIn x) m le_rfl]
  rfl

/-! ## 4. Residual counts: operational distinguishability across a partition -/

/-- The **residual** of `f` at `w` for the block `A`: the function obtained by fixing the
coordinates in `A` to their values in `w`. -/
def residual {n : ℕ} (A : Finset (Fin n)) (f : BF n) (w : Fin n → Bool) :
    (Fin n → Bool) → Bool :=
  fun y => f (A.piecewise w y)

/-- **Residual count** across `(A, Aᶜ)`: the number of distinct residual functions, i.e. the number
of distinct rows of the communication matrix of `f` for this partition. -/
def resid {n : ℕ} (A : Finset (Fin n)) (f : BF n) : ℕ :=
  (univ.image (residual A f)).card

/-- The first `⌊n/2⌋` coordinates. -/
def lowHalf (n : ℕ) : Finset (Fin n) := univ.filter fun i => i.val < n / 2

/-- **Candidate invariant**: the residual count across the balanced partition into the first and
the second half of the coordinates. -/
def halfResid : Invariant := fun n f => resid (lowHalf n) f

/-- The point with first coordinates `a` and all other coordinates `false`. -/
def extLow (m : ℕ) (a : Fin m → Bool) : Fin (2 * m) → Bool :=
  fun i => if h : i.val < m then a ⟨i, h⟩ else false

/-- The point whose only `true` coordinate is `m + i`. -/
def unitHigh (m : ℕ) (i : Fin m) : Fin (2 * m) → Bool := fun j => decide (j.val = m + i.val)

theorem ipAcc_probe (m : ℕ) (a : Fin m → Bool) (i : Fin m) (X : ℕ → Bool)
    (hlow : ∀ k (hk : k < m), X k = a ⟨k, hk⟩) (hhigh : ∀ k < m, X (m + k) = decide (k = i.val)) :
    ∀ J ≤ m, ipAcc X m J = (decide (i.val < J) && a i) := by
  intro J
  induction J with
  | zero => intro _; simp [ipAcc]
  | succ J ih =>
    intro hJ
    rw [ipAcc, ih (by omega), hlow J (by omega), hhigh J (by omega)]
    by_cases h : J = i.val
    · subst h
      simp
    · have e : decide (i.val < J + 1) = decide (i.val < J) := by
        rw [decide_eq_decide]; omega
      rw [e, decide_eq_false h, Bool.and_false, Bool.xor_false]

/-- Fixing the first half to `a` and probing the second half at the unit vector `m + i` returns
`a i`. -/
theorem ip_residual_probe (m : ℕ) (a : Fin m → Bool) (i : Fin m) :
    residual (lowHalf (2 * m)) (ipF m) (extLow m a) (unitHigh m i) = a i := by
  have hm : 2 * m / 2 = m := by omega
  unfold residual ipF
  rw [ipAcc_probe m a i _ ?_ ?_ m le_rfl]
  · simp [i.2]
  · intro k hk
    have hk2 : k < 2 * m := by omega
    simp [toIn, hk2, Finset.piecewise, lowHalf, hm, hk, extLow]
  · intro k hk
    have hk2 : m + k < 2 * m := by omega
    have hk3 : ¬ m + k < m := by omega
    simp [toIn, hk2, Finset.piecewise, lowHalf, hm, hk3, unitHigh]

/-- **Inner product has `2^m` residuals** across the balanced partition of its `2m` inputs. -/
theorem halfResid_ip (m : ℕ) : 2 ^ m ≤ halfResid (2 * m) (ipF m) := by
  have hinj : Function.Injective
      (fun a : Fin m → Bool => residual (lowHalf (2 * m)) (ipF m) (extLow m a)) := by
    intro a a' h
    funext i
    have := congrFun h (unitHigh m i)
    simpa only [ip_residual_probe] using this
  have hsub : (univ.image fun a : Fin m → Bool => residual (lowHalf (2 * m)) (ipF m) (extLow m a))
      ⊆ univ.image (residual (lowHalf (2 * m)) (ipF m)) := by
    intro r hr
    obtain ⟨a, -, rfl⟩ := mem_image.1 hr
    exact mem_image.2 ⟨extLow m a, mem_univ _, rfl⟩
  have := card_le_card hsub
  rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at this
  exact this

/-- **`2^n` distinguishable states need only `n` bits.** The residual count across `A` is at most
`2^|A|`, because a residual is determined by the `|A|` bits it fixes. So the logarithm of any count
of distinguishable residual systems is at most linear in the number of inputs. -/
theorem resid_le_two_pow_card {n : ℕ} (A : Finset (Fin n)) (f : BF n) :
    resid A f ≤ 2 ^ A.card := by
  let extA : (A → Bool) → Fin n → Bool := fun r i => if h : i ∈ A then r ⟨i, h⟩ else false
  have hsub : univ.image (residual A f) ⊆
      univ.image fun r : A → Bool => residual A f (extA r) := by
    intro g hg
    obtain ⟨w, -, rfl⟩ := mem_image.1 hg
    refine mem_image.2 ⟨fun i => w i, mem_univ _, ?_⟩
    funext y
    simp only [residual]
    congr 1
    funext i
    by_cases hi : i ∈ A
    · rw [piecewise_eq_of_mem _ _ _ hi, piecewise_eq_of_mem _ _ _ hi]
      simp [extA, hi]
    · rw [piecewise_eq_of_notMem _ _ _ hi, piecewise_eq_of_notMem _ _ _ hi]
  calc resid A f ≤ (univ.image fun r : A → Bool => residual A f (extA r)).card :=
        card_le_card hsub
    _ ≤ (univ : Finset (A → Bool)).card := card_image_le
    _ = 2 ^ A.card := by rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

/-- **Regression test 1 (residual distinguishability).** The residual count across a balanced
partition is not polynomially bounded on circuits: inner product has `2^m` residuals and `7m + 1`
gates. -/
theorem halfResid_not_bounded : ¬ CircuitBounded halfResid :=
  not_bounded_of_family (fun m => 2 * m) ipF (Polynomial.C 2 * Polynomial.X)
    (Polynomial.C 7 * Polynomial.X + 1) (fun m => by simp)
    (fun m => by simpa using ip_hasSize m) halfResid_ip

/-! ## 5. Möbius support: algebraic interaction terms -/

/-- The indicator point of a set of coordinates. -/
def ind {n : ℕ} (T : Finset (Fin n)) : Fin n → Bool := fun i => decide (i ∈ T)

/-- The **Möbius coefficient** of `f` at `S`: the coefficient of `∏_{i ∈ S} x_i` in the unique
multilinear polynomial over `ℤ` that agrees with `f` on `{0, 1}ⁿ`. -/
def mob {n : ℕ} (f : BF n) (S : Finset (Fin n)) : ℤ :=
  ∑ T ∈ S.powerset, (-1) ^ (S.card - T.card) * (if f (ind T) then 1 else 0)

/-- **Candidate invariant**: the number of algebraic interaction terms, i.e. of nonzero Möbius
coefficients. -/
def mobSupp : Invariant := fun _ f => (univ.filter fun S => mob f S ≠ 0).card

theorem sum_powerset_sign {n : ℕ} (S : Finset (Fin n)) :
    ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) = if S = ∅ then 1 else 0 := by
  have h : ∀ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) = (-1) ^ S.card * (-1) ^ T.card := by
    intro T hT
    have hle := card_le_card (mem_powerset.1 hT)
    rw [← pow_add]
    have e : S.card + T.card = (S.card - T.card) + 2 * T.card := by omega
    rw [e, pow_add, pow_mul]
    simp
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum, Finset.sum_powerset_neg_one_pow_card]
  split_ifs with hS
  · subst hS
    simp
  · simp

/-- The Möbius coefficients of `OR`: `0` at `∅` and `±1` everywhere else. -/
theorem mob_or {n : ℕ} (S : Finset (Fin n)) :
    mob (orF n) S = (if S = ∅ then 1 else 0) - (-1) ^ S.card := by
  have hor : ∀ T : Finset (Fin n), orF n (ind T) = decide (T ≠ ∅) := by
    intro T
    simp only [orF, ind, decide_eq_true_eq, decide_eq_decide]
    rw [← Finset.nonempty_iff_ne_empty]
    rfl
  have hsplit : ∀ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) * (if orF n (ind T) then 1 else 0)
      = (-1) ^ (S.card - T.card) - (if T = ∅ then (-1) ^ (S.card - T.card) else 0) := by
    intro T _
    rw [hor]
    by_cases hT : T = ∅ <;> simp [hT]
  unfold mob
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, sum_powerset_sign,
    Finset.sum_ite_eq' S.powerset ∅ (fun T => (-1 : ℤ) ^ (S.card - T.card))]
  simp

/-- **`OR` has `2ⁿ − 1` interaction terms.** -/
theorem mobSupp_or (n : ℕ) : mobSupp n (orF n) = 2 ^ n - 1 := by
  have h : (univ.filter fun S : Finset (Fin n) => mob (orF n) S ≠ 0) = univ.erase ∅ := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_erase, and_true, mob_or]
    by_cases hS : S = ∅
    · subst hS
      simp
    · simp only [hS, if_false, zero_sub, ne_eq, neg_eq_zero, not_false_eq_true, iff_true]
      exact pow_ne_zero _ (by norm_num)
  show (univ.filter fun S : Finset (Fin n) => mob (orF n) S ≠ 0).card = 2 ^ n - 1
  rw [h, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_finset, Fintype.card_fin]

/-- **Regression test 2 (algebraic interaction terms).** The number of interaction terms is not
polynomially bounded on circuits: `OR` has `2ⁿ − 1` terms and `2n + 1` gates. -/
theorem mobSupp_not_bounded : ¬ CircuitBounded mobSupp := by
  refine not_bounded_of_family (fun m => m + 1) (fun m => orF (m + 1)) (Polynomial.X + 1)
    (Polynomial.C 2 * Polynomial.X + 3) (fun m => by simp) (fun m => ?_) (fun m => ?_)
  · have h := or_hasSize (m + 1)
    rw [show 2 * (m + 1) + 1 = 2 * m + 3 by ring] at h
    simpa using h
  · show 2 ^ m ≤ mobSupp (m + 1) (orF (m + 1))
    rw [mobSupp_or, pow_succ]
    have := Nat.one_le_two_pow (n := m)
    omega

/-! ## 6. Truncated circuits, and a circuit for every function -/

section Trunc

variable {α : Type}

/-- The gate with every input gate `inp i`, `i ≥ n`, replaced by the constant `false`. -/
def truncGate (n : ℕ) : Gate α → Gate α
  | .const b => .const b
  | .inp i => if i < n then .inp i else .const false
  | .not a => .not a
  | .and a b => .and a b
  | .or a b => .or a b

theorem truncGate_args (n : ℕ) (g : Gate α) : (truncGate n g).args = g.args := by
  cases g <;> simp only [truncGate]
  split_ifs <;> rfl

/-- The inputs with every input outside `[0, n)` read as `false`. -/
def cut (n : ℕ) (X : ℕ → Bool) : ℕ → Bool := fun i => if i < n then X i else false

theorem truncGate_eval (n : ℕ) (v : α → Bool) (X : ℕ → Bool) (g : Gate α) :
    (truncGate n g).eval v X = g.eval v (cut n X) := by
  cases g <;> simp only [truncGate, Gate.eval, cut]
  split_ifs <;> rfl

/-- The circuit `C` with every input gate `inp i`, `i ≥ n`, replaced by the constant `false`. -/
def trunc (n : ℕ) (C : Circuit α) : Circuit α where
  gate a := truncGate n (C.gate a)
  rank := C.rank
  wf a b hb := C.wf a b (by simpa only [truncGate_args] using hb)
  regs := C.regs
  triv a ha := by simp only [C.triv a ha]; rfl
  out := C.out

theorem trunc_val (n : ℕ) (C : Circuit α) (X : ℕ → Bool) (a : α) :
    (trunc n C).val X a = C.val (cut n X) a := by
  induction h : C.rank a using Nat.strong_induction_on generalizing a with
  | _ r ih =>
    rw [Circuit.val_eq, C.val_eq]
    show (truncGate n (C.gate a)).eval ((trunc n C).val X) X = _
    rw [truncGate_eval]
    apply Gate.eval_congr
    intro b hb
    exact ih (C.rank b) (h ▸ C.wf a b hb) b rfl

theorem trunc_eval (n : ℕ) (C : Circuit α) (X : ℕ → Bool) :
    (trunc n C).eval X = C.eval (cut n X) :=
  trunc_val n C X C.out

/-- The truncated circuit reads only the inputs `0, …, n − 1`. -/
theorem trunc_inp (n : ℕ) (C : Circuit α) (a : α) (i : ℕ) (h : (trunc n C).gate a = .inp i) :
    i < n := by
  change truncGate n (C.gate a) = .inp i at h
  generalize C.gate a = g at h
  cases g with
  | const b => simp [truncGate] at h
  | inp j =>
    by_cases hj : j < n
    · simp only [truncGate, if_pos hj, Gate.inp.injEq] at h
      omega
    · simp [truncGate, hj] at h
  | not b => simp [truncGate] at h
  | and b c => simp [truncGate] at h
  | or b c => simp [truncGate] at h

end Trunc

theorem cut_merge (x : List Bool) (W : ℕ → Bool) :
    cut x.length (CircuitCookLevin.merge x.length x W) = fun i => x.getD i false := by
  funext i
  simp only [cut, CircuitCookLevin.merge]
  split_ifs with h
  · rfl
  · exact (List.getD_eq_default _ _ (by omega)).symm

theorem cut_toIn {n : ℕ} (x : Fin (n + 1) → Bool) : cut n (toIn x) = toIn (Fin.init x) := by
  funext i
  simp only [cut, toIn, Fin.init]
  split_ifs <;> first | rfl | omega

/-- The one-register circuit with constant output `b`. -/
def constCirc (b : Bool) : Circuit Unit where
  gate _ := .const b
  rank _ := 0
  wf _ _ h := by simp [Gate.args] at h
  regs := [()]
  triv a h := by cases a; exact absurd (List.mem_singleton_self _) h
  out := ()

/-- The five registers that `mux` adds. -/
inductive MuxReg
  | sel | nsel | hi | lo | out
  deriving DecidableEq

/-- Rank offsets of the added registers. -/
def MuxReg.idx : MuxReg → ℕ
  | .sel => 0 | .nsel => 1 | .hi => 2 | .lo => 3 | .out => 4

section Mux

variable {α₀ α₁ : Type} (n : ℕ) (C₀ : Circuit α₀) (C₁ : Circuit α₁)

/-- Gates of the **Shannon step**: the truncated circuits `C₀` and `C₁`, and
`(x_n ∧ C₁) ∨ (¬x_n ∧ C₀)`. -/
def muxGate : (α₀ ⊕ α₁) ⊕ MuxReg → Gate ((α₀ ⊕ α₁) ⊕ MuxReg)
  | .inl (.inl a) => (truncGate n (C₀.gate a)).map (Sum.inl ∘ Sum.inl)
  | .inl (.inr b) => (truncGate n (C₁.gate b)).map (Sum.inl ∘ Sum.inr)
  | .inr .sel => .inp n
  | .inr .nsel => .not (.inr .sel)
  | .inr .hi => .and (.inr .sel) (.inl (.inr C₁.out))
  | .inr .lo => .and (.inr .nsel) (.inl (.inl C₀.out))
  | .inr .out => .or (.inr .hi) (.inr .lo)

/-- Ranks of the Shannon step. -/
def muxRank : (α₀ ⊕ α₁) ⊕ MuxReg → ℕ
  | .inl (.inl a) => C₀.rank a
  | .inl (.inr b) => C₁.rank b
  | .inr r => C₀.rank C₀.out + C₁.rank C₁.out + 1 + r.idx

theorem muxGate_wf : ∀ a, ∀ b ∈ (muxGate n C₀ C₁ a).args, muxRank C₀ C₁ b < muxRank C₀ C₁ a := by
  rintro ((a | b) | r) c hc
  · simp only [muxGate, Gate.args_map, truncGate_args, List.mem_map, Function.comp_apply] at hc
    obtain ⟨a', ha', rfl⟩ := hc
    exact C₀.wf a a' ha'
  · simp only [muxGate, Gate.args_map, truncGate_args, List.mem_map, Function.comp_apply] at hc
    obtain ⟨b', hb', rfl⟩ := hc
    exact C₁.wf b b' hb'
  · cases r <;> simp [muxGate, Gate.args] at hc
    all_goals rcases hc with rfl | rfl
    all_goals simp [muxRank, MuxReg.idx]
    all_goals omega

/-- **The Shannon step.** -/
def mux : Circuit ((α₀ ⊕ α₁) ⊕ MuxReg) where
  gate := muxGate n C₀ C₁
  rank := muxRank C₀ C₁
  wf := muxGate_wf n C₀ C₁
  regs := C₀.regs.map (Sum.inl ∘ Sum.inl) ++ C₁.regs.map (Sum.inl ∘ Sum.inr) ++
    [.inr .sel, .inr .nsel, .inr .hi, .inr .lo, .inr .out]
  triv := by
    rintro ((a | b) | r) h
    · have ha : a ∉ C₀.regs := fun ha => h (by simp [ha])
      simp only [muxGate, C₀.triv a ha, truncGate, Gate.map]
    · have hb : b ∉ C₁.regs := fun hb => h (by simp [hb])
      simp only [muxGate, C₁.triv b hb, truncGate, Gate.map]
    · exact absurd (by cases r <;> simp) h
  out := .inr .out

theorem mux_eval (X : ℕ → Bool) :
    (mux n C₀ C₁).eval X = if X n then C₁.eval (cut n X) else C₀.eval (cut n X) := by
  have e₀ : ∀ a, (mux n C₀ C₁).val X (Sum.inl (Sum.inl a)) = C₀.val (cut n X) a := fun a =>
    (Circuit.val_embed (trunc n C₀) (mux n C₀ C₁) (Sum.inl ∘ Sum.inl) (fun _ => rfl) X a).trans
      (trunc_val n C₀ X a)
  have e₁ : ∀ b, (mux n C₀ C₁).val X (Sum.inl (Sum.inr b)) = C₁.val (cut n X) b := fun b =>
    (Circuit.val_embed (trunc n C₁) (mux n C₀ C₁) (Sum.inl ∘ Sum.inr) (fun _ => rfl) X b).trans
      (trunc_val n C₁ X b)
  have hsel : (mux n C₀ C₁).val X (.inr .sel) = X n := Circuit.val_inp _ X rfl
  have hnsel : (mux n C₀ C₁).val X (.inr .nsel) = !X n := by
    rw [Circuit.val_not _ X rfl, hsel]
  have hhi : (mux n C₀ C₁).val X (.inr .hi) = (X n && C₁.eval (cut n X)) := by
    rw [Circuit.val_and _ X rfl, hsel, e₁]; rfl
  have hlo : (mux n C₀ C₁).val X (.inr .lo) = (!X n && C₀.eval (cut n X)) := by
    rw [Circuit.val_and _ X rfl, hnsel, e₀]; rfl
  show (mux n C₀ C₁).val X (.inr .out) = _
  rw [Circuit.val_or _ X rfl, hhi, hlo]
  cases X n <;> simp

theorem mux_size : (mux n C₀ C₁).size = C₀.size + C₁.size + 5 := by
  simp [mux, Circuit.size]
  omega

end Mux

/-- **Every Boolean function has a circuit** (Shannon expansion on the last input). -/
theorem exists_hasSize : ∀ (n : ℕ) (f : BF n), ∃ s, HasSize f s := by
  intro n
  induction n with
  | zero =>
    intro f
    refine ⟨1, Unit, constCirc (f Fin.elim0), by simp [constCirc, Circuit.size], fun x => ?_⟩
    rw [Circuit.eval, Circuit.val_const _ _ rfl]
    congr 1
    funext i
    exact i.elim0
  | succ n ih =>
    intro f
    obtain ⟨-, α₀, C₀, -, h₀⟩ := ih fun y => f (Fin.snoc y false)
    obtain ⟨-, α₁, C₁, -, h₁⟩ := ih fun y => f (Fin.snoc y true)
    refine ⟨(mux n C₀ C₁).size, _, mux n C₀ C₁, le_rfl, fun x => ?_⟩
    rw [mux_eval, cut_toIn, h₀, h₁]
    have hx : toIn x n = x (Fin.last n) := by simp [toIn, Fin.last]
    rw [hx]
    conv_rhs => rw [← Fin.snoc_init_self x]
    cases x (Fin.last n) <;> rfl

theorem circuitComplexity_spec {n : ℕ} (f : BF n) : HasSize f (circuitComplexity n f) := by
  obtain ⟨s, hs⟩ := exists_hasSize n f
  exact Nat.sInf_mem (s := {s | HasSize f s}) ⟨s, hs⟩

/-- `L ∈ Ppoly` exactly when its slices have circuits of polynomially bounded size. -/
theorem mem_Ppoly_iff_slices {L : Set (List Bool)} :
    L ∈ Ppoly ↔ ∃ q : Polynomial ℕ, ∀ n, HasSize (slice L n) (q.eval n) := by
  classical
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p, fun n => ?_⟩
    obtain ⟨α, C, hsize, hdec⟩ := hp n
    refine ⟨α, C, hsize, fun x => ?_⟩
    have h := hdec (List.ofFn x) List.length_ofFn
    simp only [getD_ofFn] at h
    rw [NaturalProofs.slice, Bool.eq_iff_iff, decide_eq_true_iff]
    exact h
  · rintro ⟨q, hq⟩
    refine ⟨q, fun n => ?_⟩
    obtain ⟨α, C, hsize, hC⟩ := hq n
    refine ⟨α, C, hsize, fun x hx => ?_⟩
    subst hx
    have hX : (fun i => x.getD i false) = toIn x.get := by
      funext i
      rw [← getD_ofFn, List.ofFn_get]
    rw [hX, hC, NaturalProofs.slice, decide_eq_true_iff, List.ofFn_get]

/-- **Property (3) for circuit complexity is exactly superpolynomial circuit size.** -/
theorem superpoly_circuitComplexity_iff {L : Set (List Bool)} :
    Superpoly circuitComplexity L ↔ L ∉ Ppoly := by
  refine ⟨not_Ppoly_of_invariant circuitComplexity_bounded, fun hL q => ?_⟩
  by_contra h
  push_neg at h
  exact hL (mem_Ppoly_iff_slices.2 ⟨q, fun n => (circuitComplexity_spec _).mono (h n)⟩)

/-! ## 7. Effective zero sets of circuit families -/

/-- Renaming the variables of a formula. -/
def renameF (ρ : ℕ → ℕ) (F : Formula) : Formula := F.map fun c => c.map fun l => (ρ l.1, l.2)

theorem evalClause_rename (σ : ℕ → Bool) (ρ : ℕ → ℕ) (c : Clause) :
    evalClause σ (c.map fun l => (ρ l.1, l.2)) = evalClause (σ ∘ ρ) c := by
  induction c with
  | nil => rfl
  | cons l c ih => simp only [List.map_cons, evalClause, ih]; rfl

theorem evalFormula_renameF (σ : ℕ → Bool) (ρ : ℕ → ℕ) (F : Formula) :
    evalFormula σ (renameF ρ F) = evalFormula (σ ∘ ρ) F := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    simp only [renameF, List.map_cons, evalFormula] at ih ⊢
    rw [evalClause_rename, ih]

/-- Exchange the variable blocks `[0, R)` and `[R, R + n)`. -/
def swapV (R n v : ℕ) : ℕ := if v < R then v + n else if v < R + n then v - R else v

/-- The inverse exchange. -/
def swapV' (R n w : ℕ) : ℕ := if w < n then w + R else if w < n + R then w - n else w

theorem swapV'_swapV (R n v : ℕ) : swapV' R n (swapV R n v) = v := by
  unfold swapV swapV'
  split_ifs <;> omega

section TseitinFam

open CircuitCookLevin

variable {β : ℕ → Type} [∀ n, DecidableEq (β n)] (D : ∀ n, Circuit (β n))

/-- The formula family of a circuit family: the Tseitin CNF of `D n` with the variables of the
inputs `0, …, n − 1` moved to `0, …, n − 1`. The other inputs of `D n` remain existential. -/
def tseitinFam (n : ℕ) : Formula := renameF (swapV ((D n).regs.length + 1) n) (tseitin (D n))

/-- **Effective zero set of a circuit family**: the inputs that some setting of the remaining
circuit inputs makes the circuit accept. -/
theorem mem_effZero_tseitinFam (x : List Bool) :
    x ∈ RecursiveElimination.effZero (tseitinFam D) ↔
      ∃ W : ℕ → Bool, (D x.length).eval (merge x.length x W) = true := by
  rw [RecursiveElimination.mem_effZero_iff, ← tseitin_sat_iff (D x.length) x.length x]
  set n := x.length
  set R := (D n).regs.length + 1
  have hin : ∀ i < n, swapV R n (inV (D n) i) = i := by
    intro i hi
    simp only [swapV, inV, R]
    split_ifs <;> omega
  have hin' : ∀ i < n, swapV' R n i = inV (D n) i := by
    intro i hi
    simp only [swapV', inV, R, if_pos hi]
    omega
  constructor
  · rintro ⟨a, hU, hF⟩
    refine ⟨a ∘ swapV R n, ?_⟩
    rw [TseitinSAT.evalFormula_append, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · rw [tseitinFam, evalFormula_renameF] at hF
      exact hF
    · rw [LandscapeAccess.evalFormula_eq_true_iff]
      intro c hc
      simp only [units, List.mem_map, List.mem_range] at hc
      obtain ⟨i, hi, rfl⟩ := hc
      simp [evalClause, evalLiteral, literalTrue, hin i hi, hU i hi]
  · rintro ⟨σ, hσ⟩
    rw [TseitinSAT.evalFormula_append, Bool.and_eq_true] at hσ
    refine ⟨σ ∘ swapV' R n, fun i hi => ?_, ?_⟩
    · have hu := (LandscapeAccess.evalFormula_eq_true_iff σ _).1 hσ.2
        [(inV (D n) i, x.getD i false)] (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
      simp only [evalClause, evalLiteral, literalTrue, Bool.or_false, beq_iff_eq] at hu
      simp only [Function.comp_apply, hin' i hi]
      exact hu
    · rw [tseitinFam, evalFormula_renameF]
      have : (σ ∘ swapV' R n) ∘ swapV R n = σ := funext fun v => by
        simp only [Function.comp_apply, swapV'_swapV]
      rw [this]
      exact hσ.1

theorem tseitinFam_vars (n Imax : ℕ) (hn : n ≤ Imax)
    (hinp : ∀ a ∈ (D n).regs, ∀ i, (D n).gate a = .inp i → i < Imax) :
    ∀ c ∈ tseitinFam D n, ∀ l ∈ c, l.1 < (D n).regs.length + 1 + Imax := by
  intro c hc l hl
  simp only [tseitinFam, renameF, List.mem_map] at hc
  obtain ⟨c₀, hc₀, rfl⟩ := hc
  obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.1 hl
  have h := tseitin_vars (D n) Imax n hn hinp [] c₀ (List.mem_append_left _ hc₀) l₀ hl₀
  simp only [swapV]
  split_ifs <;> omega

theorem length_tseitinFam (n : ℕ) : (tseitinFam D n).length ≤ 3 * (D n).regs.length + 2 := by
  rw [tseitinFam, renameF, List.length_map]
  exact length_tseitin (D n)

end TseitinFam

/-- **Admissible constraint families**: polynomially many clauses over polynomially many
variables, the first `n` of which carry the input. These are the families of
`RecursiveElimination.satLowerBound_of_effZero_not_Ppoly`. -/
def Admissible (F : ℕ → Formula) : Prop :=
  ∃ (V : ℕ → ℕ) (pF pV : Polynomial ℕ), (∀ n, n < V n) ∧
    (∀ n, ∀ c ∈ F n, ∀ l ∈ c, l.1 < V n) ∧ (∀ n, (F n).length ≤ pF.eval n) ∧
      ∀ n, V n ≤ pV.eval n

/-- The program on admissible families: (2) and (3) give `SATLowerBound` and `P_WCC ≠ NP_WCC`. -/
theorem program_transfer_admissible {Φ : Invariant} (hΦ : CircuitBounded Φ) {F : ℕ → Formula}
    (hF : Admissible F) (h3 : Superpoly Φ (RecursiveElimination.effZero F)) :
    CrossingSAT.SATLowerBound ∧ Discrete.P_WCC ≠ Discrete.NP_WCC := by
  obtain ⟨V, pF, pV, hV, hvars, hFl, hVp⟩ := hF
  exact program_transfer hΦ F V hV hvars pF pV hFl hVp h3

theorem effZero_mem_Ppoly_of_admissible (hS : Discrete.SATV.SAT_dense ∈ Ppoly)
    {F : ℕ → Formula} (hF : Admissible F) : RecursiveElimination.effZero F ∈ Ppoly := by
  obtain ⟨V, pF, pV, hV, hvars, hFl, hVp⟩ := hF
  exact RecursiveElimination.effZero_mem_Ppoly hS F V hV hvars pF pV hFl hVp

/-- **Every `P/poly` language is the effective zero set of an admissible family**: the Tseitin
CNFs of its truncated circuits. -/
theorem effZero_of_Ppoly {L : Set (List Bool)} (hL : L ∈ Ppoly) :
    ∃ F, Admissible F ∧ RecursiveElimination.effZero F = L := by
  classical
  obtain ⟨p, hp⟩ := hL
  choose α C hsize hdec using hp
  refine ⟨tseitinFam fun n => trunc n (C n),
    ⟨fun n => (C n).regs.length + 1 + n, Polynomial.C 3 * p + 2, p + 1 + Polynomial.X,
      fun n => by dsimp only; omega, fun n => ?_, fun n => ?_, fun n => ?_⟩, ?_⟩
  · exact tseitinFam_vars (fun n => trunc n (C n)) n n le_rfl
      (fun a _ i h => trunc_inp n (C n) a i h)
  · have h1 := length_tseitinFam (fun n => trunc n (C n)) n
    have h2 := hsize n
    simp only [Circuit.size] at h2
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_ofNat]
    change _ ≤ 3 * (C n).regs.length + 2 at h1
    omega
  · have h2 := hsize n
    simp only [Circuit.size] at h2
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
    omega
  · ext x
    rw [mem_effZero_tseitinFam]
    constructor
    · rintro ⟨W, hW⟩
      rw [trunc_eval, cut_merge] at hW
      exact (hdec x.length x rfl).1 hW
    · intro hx
      refine ⟨fun _ => false, ?_⟩
      rw [trunc_eval, cut_merge]
      exact (hdec x.length x rfl).2 hx

/-- **Every `NP_TM` language is the effective zero set of an admissible family**: the Tseitin
CNFs of its verifier circuits (`CircuitCookLevin.verCirc`). -/
theorem effZero_of_NP_TM {L : Set (List Bool)} (hL : L ∈ Discrete.NP_TM) :
    ∃ F, Admissible F ∧ RecursiveElimination.effZero F = L := by
  obtain ⟨V, ⟨MV, p, hV⟩, q, hL⟩ := hL
  let D : ℕ → Circuit ((ℕ × TMCircuit.WN MV) ⊕ ℕ) :=
    fun n => CircuitCookLevin.verCirc MV p n (q.eval n)
  let TQp : Polynomial ℕ := p.comp (2 * Polynomial.X + 1 + q)
  let Rbp : Polynomial ℕ :=
    (q + 1) * ((TQp + 1) * (2 * TQp + 3) * Polynomial.C (TMCircuit.cM MV)) + (q + 2)
  have hR : ∀ n, (D n).regs.length ≤ Rbp.eval n := by
    intro n
    have := CircuitCookLevin.verCirc_size_le MV p n (q.eval n)
    simp only [Rbp, TQp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_ofNat]
    exact this
  refine ⟨tseitinFam D, ⟨fun n => (D n).regs.length + 1 + (n + q.eval n),
    Polynomial.C 3 * Rbp + 2, Rbp + 1 + (Polynomial.X + q),
      fun n => by dsimp only; omega, fun n => ?_, fun n => ?_, fun n => ?_⟩, ?_⟩
  · exact tseitinFam_vars D n (n + q.eval n) (by omega)
      (fun a _ i h => CircuitCookLevin.verCirc_inp MV p n _ a i h)
  · have h1 := length_tseitinFam D n
    have h2 := hR n
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_ofNat]
    omega
  · have h2 := hR n
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
    omega
  · ext x
    rw [mem_effZero_tseitinFam]
    exact (CircuitCookLevin.mem_iff_verCirc MV p x.length hV hL x rfl).symm

/-- **The target of the program is exactly non-uniform hardness of `NP`.** Some admissible
family has an effective zero set without polynomial-size circuits iff `SAT_dense ∉ Ppoly`. -/
theorem exists_admissible_not_Ppoly_iff :
    (∃ F, Admissible F ∧ RecursiveElimination.effZero F ∉ Ppoly) ↔
      Discrete.SATV.SAT_dense ∉ Ppoly := by
  constructor
  · rintro ⟨F, hF, hnot⟩ hS
    exact hnot (effZero_mem_Ppoly_of_admissible hS hF)
  · intro hS
    obtain ⟨F, hF, hEq⟩ := effZero_of_NP_TM Discrete.SATV.SAT_dense_mem_NP_TM
    exact ⟨F, hF, hEq ▸ hS⟩

/-- **The program with the exact invariant.** Circuit complexity satisfies (1) and (2)
(`circuitComplexity_bounded`), and (3) on some admissible family holds iff `SAT_dense ∉ Ppoly`.
So, for this invariant, the remaining step of the program is the open problem itself. -/
theorem circuitComplexity_program_iff :
    (∃ F, Admissible F ∧ Superpoly circuitComplexity (RecursiveElimination.effZero F)) ↔
      Discrete.SATV.SAT_dense ∉ Ppoly := by
  simp only [superpoly_circuitComplexity_iff]
  exact exists_admissible_not_Ppoly_iff

/-! ## 8. The regression tests on admissible families -/

/-- An invariant at least `2^m` on the slices at lengths `a m ≤ pa(m)` is superpolynomial. -/
theorem superpoly_of_family {Φ : Invariant} {L : Set (List Bool)} (a : ℕ → ℕ)
    (pa : Polynomial ℕ) (ha : ∀ m, a m ≤ pa.eval m)
    (hg : ∀ m, 2 ^ m ≤ Φ (a m) (slice L (a m))) : Superpoly Φ L := by
  intro q
  obtain ⟨N, hN⟩ := Relativization.poly_lt_two_pow (q.comp pa)
  refine ⟨a N, ?_⟩
  have h1 := hN N le_rfl
  rw [Polynomial.eval_comp] at h1
  have h2 := Circuits.poly_eval_mono q (ha N)
  have h3 := hg N
  omega

/-- **The failed inference.** If (3) holds for `Φ` on an admissible family whose effective zero
set nevertheless has polynomial-size circuits, then `Φ` violates (2). -/
theorem not_bounded_of_fails {Φ : Invariant}
    (h : ∃ F, Admissible F ∧ Superpoly Φ (RecursiveElimination.effZero F) ∧
      RecursiveElimination.effZero F ∈ Ppoly) : ¬ CircuitBounded Φ := by
  rintro hΦ
  obtain ⟨F, -, h3, hP⟩ := h
  exact not_Ppoly_of_invariant hΦ h3 hP

theorem ipCirc_eval (m : ℕ) (x : Fin (2 * m) → Bool) : (ipCirc m).eval (toIn x) = ipF m x := by
  show (ipCirc m).val (toIn x) (7 * m) = ipF m x
  rw [ipCirc_val m (toIn x) m le_rfl]
  rfl

theorem orCirc_eval (n : ℕ) (x : Fin n → Bool) : (orCirc n).eval (toIn x) = orF n x := by
  show (orCirc n).val (toIn x) (2 * n) = orF n x
  rw [orCirc_val n (toIn x) n le_rfl, orF, decide_eq_decide]
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨⟨i, hi⟩, by simpa [toIn, hi] using h⟩
  · rintro ⟨i, h⟩
    exact ⟨i, i.2, by simpa [toIn, i.2] using h⟩

/-- The language of the inner-product circuits: inner product of the first `2⌊n/2⌋` bits. -/
def ipLang : Set (List Bool) := {x | (ipCirc (x.length / 2)).eval (fun i => x.getD i false) = true}

/-- The language of the `OR` circuits. -/
def orLang : Set (List Bool) := {x | (orCirc x.length).eval (fun i => x.getD i false) = true}

theorem ipLang_mem_Ppoly : ipLang ∈ Ppoly :=
  ⟨Polynomial.C 7 * Polynomial.X + 1, fun n => ⟨ℕ, ipCirc (n / 2), by
    simp only [ipCirc, ofGates_size, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one]
    omega, fun x hx => by subst hx; exact Iff.rfl⟩⟩

theorem orLang_mem_Ppoly : orLang ∈ Ppoly :=
  ⟨Polynomial.C 2 * Polynomial.X + 1, fun n => ⟨ℕ, orCirc n, by
    simp only [orCirc, ofGates_size, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one]
    omega, fun x hx => by subst hx; exact Iff.rfl⟩⟩

theorem slice_ipLang (m : ℕ) : slice ipLang (2 * m) = ipF m := by
  classical
  funext x
  rw [NaturalProofs.slice, Bool.eq_iff_iff, decide_eq_true_iff]
  show (ipCirc ((List.ofFn x).length / 2)).eval (fun i => (List.ofFn x).getD i false) = true ↔ _
  simp only [List.length_ofFn, getD_ofFn, show 2 * m / 2 = m by omega]
  rw [ipCirc_eval]

theorem slice_orLang (n : ℕ) : slice orLang n = orF n := by
  classical
  funext x
  rw [NaturalProofs.slice, Bool.eq_iff_iff, decide_eq_true_iff]
  show (orCirc (List.ofFn x).length).eval (fun i => (List.ofFn x).getD i false) = true ↔ _
  simp only [List.length_ofFn, getD_ofFn]
  rw [orCirc_eval]

/-- **Regression test 1 on admissible families.** The Tseitin family of the inner-product circuits
is admissible, its effective zero set has residual count `2^m` across the balanced partition at
length `2m`, and that set lies in `P/poly`. -/
theorem halfResid_fails : ∃ F, Admissible F ∧ Superpoly halfResid (RecursiveElimination.effZero F) ∧
    RecursiveElimination.effZero F ∈ Ppoly := by
  obtain ⟨F, hF, hEq⟩ := effZero_of_Ppoly ipLang_mem_Ppoly
  refine ⟨F, hF, ?_, hEq ▸ ipLang_mem_Ppoly⟩
  rw [hEq]
  refine superpoly_of_family (fun m => 2 * m) (Polynomial.C 2 * Polynomial.X) (fun m => by simp)
    fun m => ?_
  rw [slice_ipLang]
  exact halfResid_ip m

/-- **Regression test 2 on admissible families.** The Tseitin family of the `OR` circuits is
admissible, its effective zero set has `2ⁿ − 1` interaction terms at length `n`, and that set lies
in `P/poly`. -/
theorem mobSupp_fails : ∃ F, Admissible F ∧ Superpoly mobSupp (RecursiveElimination.effZero F) ∧
    RecursiveElimination.effZero F ∈ Ppoly := by
  obtain ⟨F, hF, hEq⟩ := effZero_of_Ppoly orLang_mem_Ppoly
  refine ⟨F, hF, ?_, hEq ▸ orLang_mem_Ppoly⟩
  rw [hEq]
  refine superpoly_of_family (fun m => m + 1) (Polynomial.X + 1) (fun m => by simp) fun m => ?_
  rw [slice_orLang, mobSupp_or, pow_succ]
  have := Nat.one_le_two_pow (n := m)
  omega

/-! ## 9. Every balanced partition: the universal quadratic form -/

/-- **Candidate invariant**: the residual count across the *worst* balanced partition, i.e. the
minimum over all blocks of `⌊n/2⌋` coordinates. Unlike `halfResid`, it does not depend on the order
of the coordinates. -/
noncomputable def minResid : Invariant :=
  fun n f => sInf {r | ∃ A : Finset (Fin n), A.card = n / 2 ∧ resid A f = r}

theorem le_minResid {n k : ℕ} {f : BF n}
    (h : ∀ A : Finset (Fin n), A.card = n / 2 → k ≤ resid A f) : k ≤ minResid n f := by
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := n / 2)
    (by rw [card_univ, Fintype.card_fin]; omega)
  show k ≤ sInf {r | ∃ A : Finset (Fin n), A.card = n / 2 ∧ resid A f = r}
  refine le_csInf ⟨resid A f, A, hA, rfl⟩ ?_
  rintro r ⟨B, hB, rfl⟩
  exact h B hB

/-- **Fooling-set bound.** If `k` data bits `a` placed on the block `A` can each be read back by a
probe placed on the complement, the residual count is at least `2^k`. -/
theorem resid_ge_of_probe {n k : ℕ} (A : Finset (Fin n)) (f : BF n)
    (w : (Fin k → Bool) → Fin n → Bool) (y : Fin k → Fin n → Bool)
    (h : ∀ a t, residual A f (w a) (y t) = a t) : 2 ^ k ≤ resid A f := by
  have hinj : Function.Injective fun a => residual A f (w a) := by
    intro a a' haa
    funext t
    have := congrFun haa (y t)
    simp only at this
    rwa [h, h] at this
  have hsub : (univ.image fun a : Fin k → Bool => residual A f (w a)) ⊆
      univ.image (residual A f) := by
    intro r hr
    obtain ⟨a, -, rfl⟩ := mem_image.1 hr
    exact mem_image.2 ⟨w a, mem_univ _, rfl⟩
  have := card_le_card hsub
  rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at this
  exact this

/-- The fooling-set bound for a family of points `g a t` whose coordinates in `A` depend only on
`a` and whose other coordinates depend only on `t`. -/
theorem resid_ge_of_point {N k : ℕ} (A : Finset (Fin N)) (f : BF N)
    (g : (Fin k → Bool) → Fin k → ℕ → Bool)
    (hA : ∀ a t t' (v : Fin N), v ∈ A → g a t v = g a t' v)
    (hB : ∀ a a' t (v : Fin N), v ∉ A → g a t v = g a' t v)
    (h : ∀ a t, f (fun v => g a t v) = a t) : 2 ^ k ≤ resid A f := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact resid_ge_of_probe A f (fun _ _ => false) (fun t => t.elim0) (fun _ t => t.elim0)
  · refine resid_ge_of_probe A f (fun a v => g a ⟨0, hk⟩ v) (fun t v => g (fun _ => false) t v)
      (fun a t => ?_)
    have hpt : A.piecewise (fun v : Fin N => g a ⟨0, hk⟩ v)
        (fun v : Fin N => g (fun _ => false) t v) = fun v : Fin N => g a t v := by
      funext v
      by_cases hv : v ∈ A
      · rw [piecewise_eq_of_mem _ _ _ hv]
        exact hA a _ t v hv
      · rw [piecewise_eq_of_notMem _ _ _ hv]
        exact hB _ a t v hv
    unfold residual
    rw [hpt]
    exact h a t

/-- Term `k` of the universal quadratic form: `Z_{k/n, k%n} ∧ x_{k/n} ∧ x_{k%n}`, with `x_i` in
input `i` and `Z_{ij}` in input `n + (n i + j)`. -/
def qTerm (X : ℕ → Bool) (n k : ℕ) : Bool := X (n + k) && X (k / n) && X (k % n)

/-- Running parity of the terms `k < K`. -/
def qAcc (X : ℕ → Bool) (n : ℕ) : ℕ → Bool
  | 0 => false
  | K + 1 => xor (qAcc X n K) (qTerm X n K)

/-- **The universal quadratic form** on `n + n²` bits: `⊕_{i,j<n} Z_{ij} x_i x_j`. Every quadratic
form in `x` is a restriction of it. -/
def qf (n : ℕ) : BF (n + n * n) := fun v => qAcc (toIn v) n (n * n)

/-- Block `q` of the quadratic-form circuit occupies registers `9q + 1, …, 9q + 9`: the inputs
`Z`, `x_i`, `x_j` of term `q`, their conjunction `t`, and `XOR(r, t)` with the running parity `r`
in register `9q`. -/
def qBlock (n q : ℕ) : ℕ → Gate ℕ
  | 0 => .inp (n + q)
  | 1 => .inp (q / n)
  | 2 => .inp (q % n)
  | 3 => .and (9 * q + 1) (9 * q + 2)
  | 4 => .and (9 * q + 4) (9 * q + 3)
  | 5 => .or (9 * q) (9 * q + 5)
  | 6 => .and (9 * q) (9 * q + 5)
  | 7 => .not (9 * q + 7)
  | 8 => .and (9 * q + 6) (9 * q + 8)
  | _ => .const false

/-- Register `0` is `false`; register `9q + r + 1` is gate `r` of block `q`. -/
def qGate (n k : ℕ) : Gate ℕ :=
  if k = 0 then .const false else qBlock n ((k - 1) / 9) ((k - 1) % 9)

theorem qGate_block (n j r : ℕ) {k : ℕ} (hk : k = 9 * j + r + 1) (hr : r < 9) :
    qGate n k = qBlock n j r := by
  subst hk
  unfold qGate
  rw [if_neg (by omega), show (9 * j + r + 1 - 1) / 9 = j by omega,
    show (9 * j + r + 1 - 1) % 9 = r by omega]

theorem qGate_args (n k : ℕ) : ∀ b ∈ (qGate n k).args, b < k := by
  intro b hb
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [qGate, Gate.args] at hb
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 9 ∧ k = 9 * q + r + 1 :=
    ⟨(k - 1) / 9, (k - 1) % 9, Nat.mod_lt _ (by norm_num), by omega⟩
  rw [qGate_block n q r rfl hr] at hb
  interval_cases r
  all_goals simp [qBlock, Gate.args] at hb
  all_goals omega

/-- The quadratic-form circuit with `9n² + 1` registers. -/
def qCirc (n : ℕ) : Circuit ℕ :=
  ofGates (qGate n) (9 * (n * n) + 1) (9 * (n * n)) (fun k _ => qGate_args n k)

theorem qCirc_val_eq (n : ℕ) (X : ℕ → Bool) {k : ℕ} (hk : k < 9 * (n * n) + 1) :
    (qCirc n).val X k = (qGate n k).eval ((qCirc n).val X) X :=
  ofGates_val X hk

theorem qCirc_val (n : ℕ) (X : ℕ → Bool) :
    ∀ j ≤ n * n, (qCirc n).val X (9 * j) = qAcc X n j := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [qCirc_val_eq n X (by omega)]
    simp [qGate, qAcc, Gate.eval]
  | succ j ih =>
    intro hj
    have v : ∀ r, r < 9 → (qCirc n).val X (9 * j + r + 1)
        = (qBlock n j r).eval ((qCirc n).val X) X := by
      intro r hr
      rw [qCirc_val_eq n X (by omega), qGate_block n j r rfl hr]
    have h1 : (qCirc n).val X (9 * j + 1) = X (n + j) := v 0 (by norm_num)
    have h2 : (qCirc n).val X (9 * j + 2) = X (j / n) := v 1 (by norm_num)
    have h3 : (qCirc n).val X (9 * j + 3) = X (j % n) := v 2 (by norm_num)
    have h4 : (qCirc n).val X (9 * j + 4) = (X (n + j) && X (j / n)) := by
      rw [v 3 (by norm_num)]; simp only [qBlock, Gate.eval]; rw [h1, h2]
    have h5 : (qCirc n).val X (9 * j + 5) = qTerm X n j := by
      rw [v 4 (by norm_num)]; simp only [qBlock, Gate.eval, qTerm]; rw [h4, h3]
    have h6 : (qCirc n).val X (9 * j + 6) = (qAcc X n j || qTerm X n j) := by
      rw [v 5 (by norm_num)]; simp only [qBlock, Gate.eval]; rw [ih (by omega), h5]
    have h7 : (qCirc n).val X (9 * j + 7) = (qAcc X n j && qTerm X n j) := by
      rw [v 6 (by norm_num)]; simp only [qBlock, Gate.eval]; rw [ih (by omega), h5]
    have h8 : (qCirc n).val X (9 * j + 8) = !(qAcc X n j && qTerm X n j) := by
      rw [v 7 (by norm_num)]; simp only [qBlock, Gate.eval]; rw [h7]
    rw [show 9 * (j + 1) = 9 * j + 8 + 1 by ring, v 8 (by norm_num)]
    simp only [qBlock, Gate.eval]
    rw [h6, h8, qAcc]
    cases qAcc X n j <;> cases qTerm X n j <;> rfl

theorem qCirc_eval (n : ℕ) (v : Fin (n + n * n) → Bool) : (qCirc n).eval (toIn v) = qf n v := by
  show (qCirc n).val (toIn v) (9 * (n * n)) = qf n v
  rw [qCirc_val n (toIn v) (n * n) le_rfl]
  rfl

/-- **The universal quadratic form has circuits of size `9n² + 1`**, linear in its `n + n²`
inputs. -/
theorem qf_hasSize (n : ℕ) : HasSize (qf n) (9 * (n * n) + 1) :=
  ⟨ℕ, qCirc n, by simp [qCirc, ofGates_size], qCirc_eval n⟩

/-- Bits as elements of `ZMod 2`. -/
def bz (b : Bool) : ZMod 2 := if b then 1 else 0

theorem bz_xor (a b : Bool) : bz (xor a b) = bz a + bz b := by
  cases a <;> cases b <;> decide

theorem bz_injective : Function.Injective bz := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem bz_qAcc (X : ℕ → Bool) (n : ℕ) :
    ∀ K, bz (qAcc X n K) = ∑ k ∈ range K, bz (qTerm X n k)
  | 0 => by simp [qAcc, bz]
  | K + 1 => by rw [qAcc, bz_xor, bz_qAcc X n K, sum_range_succ]

/-- **Sparse evaluation.** If every `Z` outside `S` is `false`, only the terms in `S` count. -/
theorem qAcc_sparse (X : ℕ → Bool) (n : ℕ) (S : Finset ℕ) (hS : S ⊆ range (n * n))
    (hZ : ∀ k < n * n, k ∉ S → X (n + k) = false) :
    bz (qAcc X n (n * n)) = ∑ k ∈ S, bz (qTerm X n k) := by
  rw [bz_qAcc]
  symm
  apply sum_subset hS
  intro k hk hkS
  simp [qTerm, hZ k (mem_range.1 hk) hkS, bz]

theorem qAcc_congr {X Y : ℕ → Bool} {n : ℕ} (h : ∀ i < n + n * n, X i = Y i) :
    ∀ K ≤ n * n, qAcc X n K = qAcc Y n K
  | 0, _ => rfl
  | K + 1, hK => by
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp at hK
      · exact hn
    have h1 : K / n < n := (Nat.div_lt_iff_lt_mul hn).2 (by omega)
    have h2 : K % n < n := Nat.mod_lt _ hn
    rw [qAcc, qAcc, qAcc_congr h K (by omega), qTerm, qTerm, h (n + K) (by omega),
      h (K / n) (by omega), h (K % n) (by omega)]

theorem qf_point (n : ℕ) (G : ℕ → Bool) : qf n (fun v => G v) = qAcc G n (n * n) := by
  unfold qf
  refine qAcc_congr (fun i hi => ?_) _ le_rfl
  simp [toIn, hi]

theorem pair_div {n i j : ℕ} (hj : j < n) : (n * i + j) / n = i := by
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero]

theorem pair_mod {n i j : ℕ} (hj : j < n) : (n * i + j) % n = j := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

theorem pair_lt {n i j : ℕ} (hi : i < n) (hj : j < n) : n * i + j < n * n := by
  have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hi)
  rw [Nat.mul_succ] at this
  omega

theorem div_add_mod_eq {n k k' : ℕ} (h1 : k / n = k' / n) (h2 : k % n = k' % n) : k = k' := by
  rw [← Nat.div_add_mod k n, ← Nat.div_add_mod k' n, h1, h2]

/-! ### Counting -/

theorem card_filter_div_eq_le {n : ℕ} (hn : 0 < n) (i : ℕ) (S : Finset ℕ) :
    (S.filter fun k => k / n = i).card ≤ n := by
  refine (card_le_card_of_injOn (fun k => k % n) (t := range n) ?_ ?_).trans (card_range n).le
  · intro k _
    exact mem_range.2 (Nat.mod_lt _ hn)
  · intro k hk k' hk' h
    exact div_add_mod_eq ((mem_filter.1 hk).2.trans (mem_filter.1 hk').2.symm) h

theorem card_le_of_div_mem {n : ℕ} (hn : 0 < n) (S X : Finset ℕ) (hX : ∀ k ∈ S, k / n ∈ X) :
    S.card ≤ n * X.card :=
  (card_le_mul_card_image (f := fun k => k / n) S n
    fun i _ => card_filter_div_eq_le hn i S).trans
    (Nat.mul_le_mul_left n (card_le_card fun i hi => by
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hi
      exact hX k hk))

theorem card_filter_diag_le {n : ℕ} (hn : 0 < n) (S : Finset ℕ) (hS : S ⊆ range (n * n)) :
    (S.filter fun k => k / n = k % n).card ≤ n := by
  refine (card_le_card_of_injOn (fun k => k / n) (t := range n) ?_ ?_).trans (card_range n).le
  · intro k hk
    exact mem_range.2 ((Nat.div_lt_iff_lt_mul hn).2
      (mem_range.1 (hS (mem_filter.1 hk).1)))
  · intro k hk k' hk' h
    have h1 := (mem_filter.1 hk).2
    have h2 := (mem_filter.1 hk').2
    exact div_add_mod_eq h (h1.symm.trans (h.trans h2))

/-- `m` distinct elements of a set with at least `m` elements. -/
theorem exists_enum {m : ℕ} (X : Finset ℕ) (h : m ≤ X.card) :
    ∃ ι : Fin m → ℕ, Function.Injective ι ∧ ∀ t, ι t ∈ X := by
  obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq h
  exact ⟨fun t => T.orderEmbOfFin hTc t, (T.orderEmbOfFin hTc).injective,
    fun t => hT (T.orderEmbOfFin_mem hTc t)⟩

/-- **Anchor extraction** (pigeonhole on the remainder `k % n`). -/
theorem exists_anchor {n m : ℕ} (hn : 0 < n) (P : Finset ℕ) (hcard : n * m ≤ P.card) :
    ∃ j < n, ∃ κ : Fin m → ℕ, Function.Injective κ ∧ ∀ t, κ t ∈ P ∧ κ t % n = j := by
  obtain ⟨j, hj, hfib⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (s := P)
    (t := range n) (f := fun k => k % n) (fun k _ => mem_range.2 (Nat.mod_lt _ hn))
    ⟨0, mem_range.2 hn⟩ (by rw [card_range]; exact hcard)
  obtain ⟨κ, hκ, hmem⟩ := exists_enum _ hfib
  exact ⟨j, mem_range.1 hj, κ, hκ, fun t => mem_filter.1 (hmem t)⟩

/-! ### The three cases -/

section Cases

variable {n m : ℕ} (A : Finset (Fin (n + n * n))) (Aℕ : Finset ℕ)
  (hmem : ∀ v : Fin (n + n * n), v ∈ A ↔ (v : ℕ) ∈ Aℕ)
include hmem

/-- **Case 1.** An anchor `j` and `m` terms `κ t` whose variable `x_{κ t / n}` lies in `A` and
whose variable `Z_{κ t}` does not. Fixing `x_j = 1` and all other `Z = 0` leaves the inner
product of `(x_{κ t / n})_t` (in `A`) with `(Z_{κ t})_t` (outside `A`). -/
theorem resid_case_anchorZ (j : ℕ) (hj : j < n) (κ : Fin m → ℕ) (hκ : Function.Injective κ)
    (hlt : ∀ t, κ t < n * n) (hmod : ∀ t, κ t % n = j) (hne : ∀ t, κ t / n ≠ j)
    (hxA : ∀ t, κ t / n ∈ Aℕ) (hzB : ∀ t, n + κ t ∉ Aℕ) : 2 ^ m ≤ resid A (qf n) := by
  classical
  have hn : 0 < n := by omega
  let g : (Fin m → Bool) → Fin m → ℕ → Bool := fun a t i =>
    if i < n then (decide (i = j) || decide (∃ t', κ t' / n = i ∧ a t' = true))
    else decide (i = n + κ t)
  refine resid_ge_of_point A (qf n) g ?_ ?_ ?_
  · intro a t t' v hv
    rw [hmem] at hv
    simp only [g]
    split_ifs with h
    · rfl
    · have h1 : (v : ℕ) ≠ n + κ t := fun he => hzB t (he ▸ hv)
      have h2 : (v : ℕ) ≠ n + κ t' := fun he => hzB t' (he ▸ hv)
      simp [h1, h2]
  · intro a a' t v hv
    rw [hmem] at hv
    simp only [g]
    split_ifs with h
    · have h3 : ∀ t', κ t' / n ≠ (v : ℕ) := fun t' he => hv (he ▸ hxA t')
      simp [h3]
    · rfl
  · intro a t
    apply bz_injective
    rw [qf_point, qAcc_sparse (g a t) n {κ t} (singleton_subset_iff.2 (mem_range.2 (hlt t)))
      (fun k _ hk => ?_), sum_singleton]
    · have hdiv : κ t / n < n := (Nat.div_lt_iff_lt_mul hn).2 (hlt t)
      have hex : (∃ t', κ t' / n = κ t / n ∧ a t' = true) ↔ a t = true := by
        constructor
        · rintro ⟨t', h1, h2⟩
          rwa [hκ (div_add_mod_eq h1 ((hmod t').trans (hmod t).symm))] at h2
        · intro h
          exact ⟨t, rfl, h⟩
      have e1 : g a t (n + κ t) = true := by
        simp only [g]
        rw [if_neg (by omega)]
        simp
      have e2 : g a t (κ t / n) = a t := by
        simp only [g]
        rw [if_pos hdiv, decide_eq_false (hne t), Bool.false_or]
        exact Bool.eq_iff_iff.2 (by rw [decide_eq_true_iff]; exact hex)
      have e3 : g a t (κ t % n) = true := by
        rw [hmod t]
        simp only [g]
        rw [if_pos hj]
        simp
      rw [qTerm, e1, e2, e3]
      simp
    · have hk' : k ≠ κ t := fun h => hk (mem_singleton.2 h)
      simp only [g]
      rw [if_neg (by omega)]
      simp [hk']

/-- **Case 2.** An anchor `j` and `m` terms `κ t` whose variable `x_{κ t / n}` lies outside `A`
and whose variable `Z_{κ t}` lies in `A`: the inner product of `(Z_{κ t})_t` (in `A`) with
`(x_{κ t / n})_t` (outside `A`). -/
theorem resid_case_anchorX (j : ℕ) (hj : j < n) (κ : Fin m → ℕ) (hκ : Function.Injective κ)
    (hlt : ∀ t, κ t < n * n) (hmod : ∀ t, κ t % n = j) (hne : ∀ t, κ t / n ≠ j)
    (hxB : ∀ t, κ t / n ∉ Aℕ) (hzA : ∀ t, n + κ t ∈ Aℕ) : 2 ^ m ≤ resid A (qf n) := by
  classical
  have hn : 0 < n := by omega
  have hdiv : ∀ t, κ t / n < n := fun t => (Nat.div_lt_iff_lt_mul hn).2 (hlt t)
  have hdinj : ∀ t t', κ t' / n = κ t / n ↔ t' = t := fun t t' =>
    ⟨fun h => hκ (div_add_mod_eq h ((hmod t').trans (hmod t).symm)), fun h => h ▸ rfl⟩
  let g : (Fin m → Bool) → Fin m → ℕ → Bool := fun a t i =>
    if i < n then (decide (i = j) || decide (i = κ t / n))
    else decide (∃ t', i = n + κ t' ∧ a t' = true)
  refine resid_ge_of_point A (qf n) g ?_ ?_ ?_
  · intro a t t' v hv
    rw [hmem] at hv
    simp only [g]
    split_ifs with h
    · have h1 : (v : ℕ) ≠ κ t / n := fun he => hxB t (he ▸ hv)
      have h2 : (v : ℕ) ≠ κ t' / n := fun he => hxB t' (he ▸ hv)
      simp [h1, h2]
    · rfl
  · intro a a' t v hv
    rw [hmem] at hv
    simp only [g]
    split_ifs with h
    · rfl
    · have h3 : ∀ t', (v : ℕ) ≠ n + κ t' := fun t' he => hv (he ▸ hzA t')
      simp [h3]
  · intro a t
    apply bz_injective
    rw [qf_point, qAcc_sparse (g a t) n (univ.image κ)
      (fun k hk => by obtain ⟨t', -, rfl⟩ := mem_image.1 hk; exact mem_range.2 (hlt t'))
      (fun k _ hk => ?_), sum_image (fun t₁ _ t₂ _ h => hκ h)]
    · have hterm : ∀ t', bz (qTerm (g a t) n (κ t')) = if t = t' then bz (a t) else 0 := by
        intro t'
        have e1 : g a t (n + κ t') = a t' := by
          simp only [g]
          rw [if_neg (by omega)]
          refine Bool.eq_iff_iff.2 ?_
          rw [decide_eq_true_iff]
          constructor
          · rintro ⟨t'', h1, h2⟩
            rwa [hκ (by omega : κ t' = κ t'')] 
          · intro h
            exact ⟨t', rfl, h⟩
        have e2 : g a t (κ t' / n) = decide (t' = t) := by
          simp only [g]
          rw [if_pos (hdiv t'), decide_eq_false (hne t'), Bool.false_or]
          exact Bool.eq_iff_iff.2 (by rw [decide_eq_true_iff, decide_eq_true_iff]; exact hdinj t t')
        have e3 : g a t (κ t' % n) = true := by
          rw [hmod t']
          simp only [g]
          rw [if_pos hj]
          simp
        rw [qTerm, e1, e2, e3, Bool.and_true]
        by_cases htt : t = t'
        · subst htt
          simp [bz]
        · have : t' ≠ t := Ne.symm htt
          simp [bz, this, htt]
      rw [sum_congr rfl fun t' _ => hterm t', sum_ite_eq, if_pos (mem_univ _)]
    · have hk' : ∀ t', k ≠ κ t' := fun t' h => hk (mem_image.2 ⟨t', mem_univ _, h.symm⟩)
      simp only [g]
      rw [if_neg (by omega)]
      simp only [decide_eq_false_iff_not, not_exists, not_and]
      intro t' h
      exact absurd (by omega : k = κ t') (hk' t')

/-- **Case 3.** `m` variables `x_{ι t}` in `A` and `m` variables `x_{η t}` outside `A`. Fixing
`Z_{ι t, η t} = 1` and all other `Z = 0` leaves the inner product of `(x_{ι t})_t` with
`(x_{η t})_t`. -/
theorem resid_case_match (ι η : Fin m → ℕ) (hι : Function.Injective ι)
    (hη : Function.Injective η) (hιlt : ∀ t, ι t < n) (hηlt : ∀ t, η t < n)
    (hιA : ∀ t, ι t ∈ Aℕ) (hηB : ∀ t, η t ∉ Aℕ) : 2 ^ m ≤ resid A (qf n) := by
  classical
  let κ : Fin m → ℕ := fun t => n * ι t + η t
  have hκdiv : ∀ t, κ t / n = ι t := fun t => pair_div (hηlt t)
  have hκmod : ∀ t, κ t % n = η t := fun t => pair_mod (hηlt t)
  have hκ : Function.Injective κ := fun t t' h => hι (by rw [← hκdiv t, ← hκdiv t', h])
  have hιη : ∀ t t', ι t ≠ η t' := fun t t' h => hηB t' (h ▸ hιA t)
  let g : (Fin m → Bool) → Fin m → ℕ → Bool := fun a t i =>
    if i < n then (decide (∃ t', ι t' = i ∧ a t' = true) || decide (η t = i))
    else decide (∃ t', i = n + κ t')
  refine resid_ge_of_point A (qf n) g ?_ ?_ ?_
  · intro a t t' v hv
    rw [hmem] at hv
    simp only [g]
    split_ifs with h
    · have h1 : η t ≠ (v : ℕ) := fun he => hηB t (he ▸ hv)
      have h2 : η t' ≠ (v : ℕ) := fun he => hηB t' (he ▸ hv)
      simp [h1, h2]
    · rfl
  · intro a a' t v hv
    rw [hmem] at hv
    simp only [g]
    split_ifs with h
    · have h3 : ∀ t', ι t' ≠ (v : ℕ) := fun t' he => hv (he ▸ hιA t')
      simp [h3]
    · rfl
  · intro a t
    apply bz_injective
    rw [qf_point, qAcc_sparse (g a t) n (univ.image κ)
      (fun k hk => by
        obtain ⟨t', -, rfl⟩ := mem_image.1 hk
        exact mem_range.2 (pair_lt (hιlt t') (hηlt t')))
      (fun k _ hk => ?_), sum_image (fun t₁ _ t₂ _ h => hκ h)]
    · have hterm : ∀ t', bz (qTerm (g a t) n (κ t')) = if t = t' then bz (a t) else 0 := by
        intro t'
        have e1 : g a t (n + κ t') = true := by
          simp only [g]
          rw [if_neg (by omega)]
          simp only [decide_eq_true_iff]
          exact ⟨t', rfl⟩
        have e2 : g a t (κ t' / n) = a t' := by
          rw [hκdiv t']
          simp only [g]
          rw [if_pos (hιlt t'), decide_eq_false (hιη t' t).symm, Bool.or_false]
          refine Bool.eq_iff_iff.2 ?_
          rw [decide_eq_true_iff]
          constructor
          · rintro ⟨t'', h1, h2⟩
            rwa [hι h1] at h2
          · intro h
            exact ⟨t', rfl, h⟩
        have e3 : g a t (κ t' % n) = decide (t = t') := by
          rw [hκmod t']
          simp only [g]
          rw [if_pos (hηlt t')]
          have h4 : ¬ ∃ t'', ι t'' = η t' ∧ a t'' = true := fun ⟨t'', h, _⟩ => hιη t'' t' h
          rw [decide_eq_false h4, Bool.false_or]
          exact Bool.eq_iff_iff.2 (by rw [decide_eq_true_iff, decide_eq_true_iff]; exact hη.eq_iff)
        rw [qTerm, e1, e2, e3, Bool.true_and]
        by_cases htt : t = t'
        · subst htt
          simp [bz]
        · simp [bz, htt]
      rw [sum_congr rfl fun t' _ => hterm t', sum_ite_eq, if_pos (mem_univ _)]
    · have hk' : ∀ t', k ≠ κ t' := fun t' h => hk (mem_image.2 ⟨t', mem_univ _, h.symm⟩)
      simp only [g]
      rw [if_neg (by omega)]
      simp only [decide_eq_false_iff_not, not_exists]
      intro t' h
      exact hk' t' (by omega)

end Cases

/-- **Every balanced partition of the universal quadratic form has at least `2^m` residuals**
(`n = 4m + 4`). If at least `m` of the variables `x_i` lie on each side, a matching gives an
inner product of size `m`. Otherwise one side holds fewer than `m` of them, and the
pigeonhole principle on the `Z` variables gives an anchor `j` and an inner product of size `m`
between `x` variables on one side and `Z` variables on the other. -/
theorem resid_qf_ge {n m : ℕ} (hn : n = 4 * m + 4) (A : Finset (Fin (n + n * n)))
    (hA : A.card = (n + n * n) / 2) : 2 ^ m ≤ resid A (qf n) := by
  classical
  have hn0 : 0 < n := by omega
  set Aℕ : Finset ℕ := A.map Fin.valEmbedding with hAℕ
  have hmem : ∀ v : Fin (n + n * n), v ∈ A ↔ (v : ℕ) ∈ Aℕ := by
    intro v
    rw [hAℕ, Finset.mem_map]
    constructor
    · intro hv
      exact ⟨v, hv, rfl⟩
    · rintro ⟨w, hw, hwv⟩
      rwa [← Fin.ext hwv]
  have hAsub : Aℕ ⊆ range (n + n * n) := by
    intro i hi
    rw [hAℕ, Finset.mem_map] at hi
    obtain ⟨w, -, rfl⟩ := hi
    exact mem_range.2 w.2
  have hAcard : Aℕ.card = (n + n * n) / 2 := by rw [hAℕ, card_map, hA]
  have hAeq : (range (n + n * n)).filter (· ∈ Aℕ) = Aℕ := by
    ext i
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hAsub h, h⟩⟩
  have hAside : ((range n).filter (· ∈ Aℕ)).card +
      ((range (n * n)).filter fun k => n + k ∈ Aℕ).card = (n + n * n) / 2 := by
    have h := congrArg Finset.card hAeq
    rw [card_filter, sum_range_add, hAcard] at h
    rw [card_filter, card_filter]
    exact h
  have hBside : ((range n).filter (· ∉ Aℕ)).card +
      ((range (n * n)).filter fun k => n + k ∉ Aℕ).card = n + n * n - (n + n * n) / 2 := by
    have h := filter_card_add_filter_neg_card_eq_card (s := range (n + n * n)) (· ∈ Aℕ)
    rw [hAeq, hAcard, card_range] at h
    have h2 : ((range (n + n * n)).filter (· ∉ Aℕ)).card = ((range n).filter (· ∉ Aℕ)).card +
        ((range (n * n)).filter fun k => n + k ∉ Aℕ).card := by
      rw [card_filter, card_filter, card_filter, sum_range_add]
    omega
  have hnn : n * n = 4 * (n * m) + 4 * n := by rw [hn]; ring
  set xa := ((range n).filter (· ∈ Aℕ)).card with hxa
  set xb := ((range n).filter (· ∉ Aℕ)).card with hxb
  by_cases hB : xb + 1 ≤ m
  · -- Few `x` variables outside `A`: anchor with data `x` in `A` and probes `Z` outside `A`.
    set ZB := (range (n * n)).filter fun k => n + k ∉ Aℕ with hZB
    set P := ZB.filter fun k => k / n ∈ Aℕ ∧ k / n ≠ k % n with hP
    have hZBsub : ZB ⊆ range (n * n) := filter_subset _ _
    have hcover : ZB ⊆ P ∪ ((ZB.filter fun k => k / n ∉ Aℕ) ∪
        (ZB.filter fun k => k / n = k % n)) := by
      intro k hk
      by_cases h1 : k / n ∈ Aℕ
      · by_cases h2 : k / n = k % n
        · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨hk, h2⟩))
        · exact mem_union_left _ (mem_filter.2 ⟨hk, h1, h2⟩)
      · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨hk, h1⟩))
    have hQ1 : (ZB.filter fun k => k / n ∉ Aℕ).card ≤ n * xb :=
      card_le_of_div_mem hn0 _ _ fun k hk => by
        have hk' := mem_filter.1 hk
        exact mem_filter.2 ⟨mem_range.2 ((Nat.div_lt_iff_lt_mul hn0).2
          (mem_range.1 (hZBsub hk'.1))), hk'.2⟩
    have hQ2 := card_filter_diag_le hn0 ZB hZBsub
    have hZcount : ZB.card ≤ P.card + n * xb + n := by
      have h0 := card_le_card hcover
      have h1 := card_union_le P ((ZB.filter fun k => k / n ∉ Aℕ) ∪
        (ZB.filter fun k => k / n = k % n))
      have h2 := card_union_le (ZB.filter fun k => k / n ∉ Aℕ)
        (ZB.filter fun k => k / n = k % n)
      omega
    have hmul : n * (xb + 1) ≤ n * m := Nat.mul_le_mul_left n hB
    rw [Nat.mul_add, Nat.mul_one] at hmul
    have hcount : n * m ≤ P.card := by omega
    obtain ⟨j, hj, κ, hκ, hκP⟩ := exists_anchor hn0 P hcount
    have hPt : ∀ t, κ t ∈ ZB ∧ (κ t / n ∈ Aℕ ∧ κ t / n ≠ κ t % n) := fun t =>
      mem_filter.1 (hκP t).1
    refine resid_case_anchorZ A Aℕ hmem j hj κ hκ (fun t => mem_range.1 (hZBsub (hPt t).1))
      (fun t => (hκP t).2) (fun t => ?_) (fun t => (hPt t).2.1)
      (fun t => (mem_filter.1 (hPt t).1).2)
    rw [← (hκP t).2]
    exact (hPt t).2.2
  · by_cases hA' : xa + 1 ≤ m
    · -- Few `x` variables in `A`: anchor with data `Z` in `A` and probes `x` outside `A`.
      set ZA := (range (n * n)).filter fun k => n + k ∈ Aℕ with hZA
      set P := ZA.filter fun k => k / n ∉ Aℕ ∧ k / n ≠ k % n with hP
      have hZAsub : ZA ⊆ range (n * n) := filter_subset _ _
      have hcover : ZA ⊆ P ∪ ((ZA.filter fun k => k / n ∈ Aℕ) ∪
          (ZA.filter fun k => k / n = k % n)) := by
        intro k hk
        by_cases h1 : k / n ∈ Aℕ
        · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨hk, h1⟩))
        · by_cases h2 : k / n = k % n
          · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨hk, h2⟩))
          · exact mem_union_left _ (mem_filter.2 ⟨hk, h1, h2⟩)
      have hQ1 : (ZA.filter fun k => k / n ∈ Aℕ).card ≤ n * xa :=
        card_le_of_div_mem hn0 _ _ fun k hk => by
          have hk' := mem_filter.1 hk
          exact mem_filter.2 ⟨mem_range.2 ((Nat.div_lt_iff_lt_mul hn0).2
            (mem_range.1 (hZAsub hk'.1))), hk'.2⟩
      have hQ2 := card_filter_diag_le hn0 ZA hZAsub
      have hZcount : ZA.card ≤ P.card + n * xa + n := by
        have h0 := card_le_card hcover
        have h1 := card_union_le P ((ZA.filter fun k => k / n ∈ Aℕ) ∪
          (ZA.filter fun k => k / n = k % n))
        have h2 := card_union_le (ZA.filter fun k => k / n ∈ Aℕ)
          (ZA.filter fun k => k / n = k % n)
        omega
      have hmul : n * (xa + 1) ≤ n * m := Nat.mul_le_mul_left n hA'
      rw [Nat.mul_add, Nat.mul_one] at hmul
      have hcount : n * m ≤ P.card := by omega
      obtain ⟨j, hj, κ, hκ, hκP⟩ := exists_anchor hn0 P hcount
      have hPt : ∀ t, κ t ∈ ZA ∧ (κ t / n ∉ Aℕ ∧ κ t / n ≠ κ t % n) := fun t =>
        mem_filter.1 (hκP t).1
      refine resid_case_anchorX A Aℕ hmem j hj κ hκ (fun t => mem_range.1 (hZAsub (hPt t).1))
        (fun t => (hκP t).2) (fun t => ?_) (fun t => (hPt t).2.1)
        (fun t => (mem_filter.1 (hPt t).1).2)
      rw [← (hκP t).2]
      exact (hPt t).2.2
    · -- At least `m` variables `x` on each side: a matching.
      obtain ⟨ι, hι, hιm⟩ := exists_enum (m := m) ((range n).filter (· ∈ Aℕ)) (by omega)
      obtain ⟨η, hη, hηm⟩ := exists_enum (m := m) ((range n).filter (· ∉ Aℕ)) (by omega)
      exact resid_case_match A Aℕ hmem ι η hι hη (fun t => mem_range.1 (mem_filter.1 (hιm t)).1)
        (fun t => mem_range.1 (mem_filter.1 (hηm t)).1) (fun t => (mem_filter.1 (hιm t)).2)
        (fun t => (mem_filter.1 (hηm t)).2)

theorem minResid_qf (m : ℕ) :
    2 ^ m ≤ minResid ((4 * m + 4) + (4 * m + 4) * (4 * m + 4)) (qf (4 * m + 4)) :=
  le_minResid fun A hA => resid_qf_ge rfl A hA

/-- **Regression test 3 (residuals across every balanced partition).** The residual count of the
worst balanced partition is not polynomially bounded on circuits: the universal quadratic form
on `N = n + n²` inputs has at least `2^((n−4)/4)` residuals across every balanced partition and
circuits of size `9n² + 1 ≤ 9N + 1`. -/
theorem minResid_not_bounded : ¬ CircuitBounded minResid :=
  not_bounded_of_family (fun m => (4 * m + 4) + (4 * m + 4) * (4 * m + 4))
    (fun m => qf (4 * m + 4))
    ((Polynomial.C 4 * Polynomial.X + 4) +
      (Polynomial.C 4 * Polynomial.X + 4) * (Polynomial.C 4 * Polynomial.X + 4))
    (Polynomial.C 9 * ((Polynomial.C 4 * Polynomial.X + 4) * (Polynomial.C 4 * Polynomial.X + 4)) + 1)
    (fun m => by simp) (fun m => (qf_hasSize _).mono (by simp)) minResid_qf

/-- The language of the quadratic-form circuits: at length `N`, the universal quadratic form on
the first `s + s²` bits, `s = ⌊√N⌋`. -/
def quadLang : Set (List Bool) :=
  {x | (qCirc (Nat.sqrt x.length)).eval (fun i => x.getD i false) = true}

theorem quadLang_mem_Ppoly : quadLang ∈ Ppoly :=
  ⟨Polynomial.C 9 * Polynomial.X + 1, fun n => ⟨ℕ, qCirc (Nat.sqrt n), by
    simp only [qCirc, ofGates_size, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one]
    have := Nat.sqrt_le n
    omega, fun x hx => by subst hx; exact Iff.rfl⟩⟩

theorem slice_quadLang (n : ℕ) : slice quadLang (n + n * n) = qf n := by
  classical
  funext x
  rw [NaturalProofs.slice, Bool.eq_iff_iff, decide_eq_true_iff]
  show (qCirc (Nat.sqrt (List.ofFn x).length)).eval (fun i => (List.ofFn x).getD i false) = true ↔ _
  have hs : Nat.sqrt (n + n * n) = n := by
    rw [add_comm]
    exact Nat.sqrt_add_eq n (by omega)
  simp only [List.length_ofFn, getD_ofFn, hs]
  rw [qCirc_eval]

/-- **Regression test 3 on admissible families.** The Tseitin family of the quadratic-form circuits
is admissible, its effective zero set has `2^m` residuals across every balanced partition at length
`(4m+4) + (4m+4)²`, and that set lies in `P/poly`. -/
theorem minResid_fails : ∃ F, Admissible F ∧ Superpoly minResid (RecursiveElimination.effZero F) ∧
    RecursiveElimination.effZero F ∈ Ppoly := by
  obtain ⟨F, hF, hEq⟩ := effZero_of_Ppoly quadLang_mem_Ppoly
  refine ⟨F, hF, ?_, hEq ▸ quadLang_mem_Ppoly⟩
  rw [hEq]
  refine superpoly_of_family (fun m => (4 * m + 4) + (4 * m + 4) * (4 * m + 4))
    ((Polynomial.C 4 * Polynomial.X + 4) +
      (Polynomial.C 4 * Polynomial.X + 4) * (Polynomial.C 4 * Polynomial.X + 4))
    (fun m => by simp) fun m => ?_
  rw [slice_quadLang]
  exact minResid_qf m

end PVNP.InvariantRegression
