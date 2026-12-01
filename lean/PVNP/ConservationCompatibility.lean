import PVNP.RecursiveElimination
import PVNP.WCTLattice
import PVNP.PhysicalTMEmbedding

/-!
# Conservation, interface compatibility and mandatory transitions

This module tests the conservation mechanism (Stokes' theorem, local conservation, compatible
interface fluxes, recursive mandatory transitions) against the separation target.

**Conservation from the WCT equations.** `WCTLattice.hasDerivAt_flux` is the discrete divergence
identity for the lattice WCT system: the rate of change of the mass detected by a weight `w` is
`2 Im⟨[A, w] z, A z⟩`, a commutator supported where `w` jumps, i.e. on the boundary of the
subdomain. `mass_conserved` and `ham_conserved` are the global laws.

* `J_add_compl`, `flux_compatible`: the boundary fluxes into a subdomain and into its complement
  cancel exactly along every solution, which is interface compatibility.
* `J_partition`, `flux_partition`: for any partition of unity into subdomain weights, the boundary
  fluxes sum to zero; internal fluxes cancel and global conservation is the sum of local balances.
* `conserving_realization`: every language in `P_TM` is decided in polynomially many rounds by a
  controlled cavity array each of whose rounds is an exact solution of the WCT equation, and so
  conserves mass and Hamiltonian. Conservation and compatibility hold along every efficient
  computation; by themselves they cannot force superpolynomial cost.

**Mandatory transitions.** `HMove` is the Tower-of-Hanoi admissibility rule: one disk moves, and
no smaller disk sits on its source or target peg.

* `hanoi_lower`: every admissible path that moves `k` disks from one peg to another makes at least
  `2^k - 1` moves. The proof derives the recurrence `D_k ≥ 2 D_{k-1} + 1` from the constraints: when
  the largest disk moves, every smaller disk must sit on the third peg, a mandatory intermediate
  configuration.

The recurrence bounds the length of admissible paths of a fixed move system. It says nothing about
the cost of deciding a question about that system, since a decision procedure is not a path of the
system. `SATLowerBound` is not proved here.
-/

namespace PVNP.ConservationCompatibility

open Finset

/-! ## 1. Interface compatibility for the lattice WCT system -/

section Lattice

open PVNP.WCTLattice

variable {N : ℕ} [NeZero N]

/-- The detected masses of complementary subdomains add up to the total mass. -/
theorem J_add_compl (w : ZMod N → ℝ) (u : Fld N) : J w u + J (fun j => 1 - w j) u = mass u := by
  simp only [J, mass, nsq, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- **Interface compatibility.** Along every solution of the lattice WCT system, the boundary flux
into a subdomain and the boundary flux into its complement cancel exactly. -/
theorem flux_compatible {a b β γ : ℝ} (w : ZMod N → ℝ) {z : ℝ → Fld N} (hz : IsSol a b β γ z)
    (t : ℝ) :
    2 * (ip (comm a w (z t)) (Aop a b (z t))).im +
      2 * (ip (comm a (fun j => 1 - w j) (z t)) (Aop a b (z t))).im = 0 := by
  have hsum := (hasDerivAt_flux w hz t).add (hasDerivAt_flux (fun j => 1 - w j) hz t)
  have heq : ((fun s => J w (z s)) + fun s => J (fun j => 1 - w j) (z s)) = fun s => mass (z s) :=
    funext fun s => by rw [Pi.add_apply]; exact J_add_compl w (z s)
  rw [heq] at hsum
  exact hsum.unique (hasDerivAt_mass hz t)

/-- Detected masses of a partition of unity add up to the total mass. -/
theorem J_partition {ι : Type*} (s : Finset ι) (w : ι → ZMod N → ℝ)
    (hw : ∀ j, ∑ i ∈ s, w i j = 1) (u : Fld N) : ∑ i ∈ s, J (w i) u = mass u := by
  simp only [J, mass, nsq]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [← sum_mul, hw j, one_mul]

/-- **Internal fluxes cancel.** For any partition of unity into subdomain weights, the boundary
fluxes of the subdomains sum to zero along every solution: global conservation is exactly the sum
of the local balances. -/
theorem flux_partition {a b β γ : ℝ} {ι : Type*} (s : Finset ι) (w : ι → ZMod N → ℝ)
    (hw : ∀ j, ∑ i ∈ s, w i j = 1) {z : ℝ → Fld N} (hz : IsSol a b β γ z) (t : ℝ) :
    ∑ i ∈ s, 2 * (ip (comm a (w i) (z t)) (Aop a b (z t))).im = 0 := by
  have hsum := HasDerivAt.sum (u := s) (A := fun i x => J (w i) (z x))
    fun i _ => hasDerivAt_flux (w i) hz t
  have heq : (∑ i ∈ s, (fun i x => J (w i) (z x)) i) = fun x => mass (z x) :=
    funext fun x => by rw [Finset.sum_apply]; exact J_partition s w hw (z x)
  rw [heq] at hsum
  exact hsum.unique (hasDerivAt_mass hz t)

end Lattice

/-! ## 2. Every efficient computation is a conserving evolution -/

section Realization

open PVNP.PhysicalTMEmbedding PVNP.WCTSATDevice PVNP.Torus PVNP.Discrete

/-- **Conservation is satisfied by every efficient computation.** Every language in `P_TM` is
decided in polynomially many rounds by a controlled cavity array each of whose rounds is an exact
solution of the WCT equation; along each round, mass and Hamiltonian are conserved. -/
theorem conserving_realization (L κ β γ τ : ℝ) (hL : 0 < L) {Lang : Set (List Bool)}
    (h : Lang ∈ P_TM) :
    ∃ (D : CtrlDev) (p : Polynomial ℕ), D.Decides L κ β γ τ Lang (fun n => p.eval n) ∧
      ∀ (x : List Bool) (k : ℕ) (i : ℤ) (t : ℝ),
        IsSolution L κ β γ (zeroMode L κ β γ (ctrl L κ β γ τ D.E x k i)) ∧
        mass L (zeroMode L κ β γ (ctrl L κ β γ τ D.E x k i) t) =
          mass L (zeroMode L κ β γ (ctrl L κ β γ τ D.E x k i) 0) ∧
        ham L κ β γ (zeroMode L κ β γ (ctrl L κ β γ τ D.E x k i) t) =
          ham L κ β γ (zeroMode L κ β γ (ctrl L κ β γ τ D.E x k i) 0) := by
  rw [← P_ctrl_eq_P_TM L κ β γ τ] at h
  obtain ⟨D, p, hD⟩ := h
  refine ⟨D, p, hD, fun x k i t => ?_⟩
  have hs := (round_isSolution L κ β γ τ hL D.E x k i).1
  exact ⟨hs, conservation hL hs t⟩

end Realization

/-! ## 3. Mandatory transitions: the recurrence `D_k ≥ 2 D_{k-1} + 1` -/

/-- Configurations of `k` disks on three pegs (disk `0` is the smallest). -/
abbrev HState (k : ℕ) := Fin k → Fin 3

/-- An admissible move: exactly one disk `d` changes peg, and no smaller disk sits on its source
or on its target peg. -/
def HMove {k : ℕ} (s t : HState k) : Prop :=
  ∃ d, (∀ e, e ≠ d → t e = s e) ∧ t d ≠ s d ∧ ∀ e, e < d → s e ≠ s d ∧ s e ≠ t d

/-- A lazy step: stay, or make an admissible move. -/
def HLazy {k : ℕ} (s t : HState k) : Prop := t = s ∨ HMove s t

/-- Number of actual moves of the path `f` during the steps `[i, j)`. -/
def moves {k : ℕ} (f : ℕ → HState k) (i j : ℕ) : ℕ :=
  ((Ico i j).filter fun t => f (t + 1) ≠ f t).card

theorem moves_split {k : ℕ} (f : ℕ → HState k) {i m j : ℕ} (him : i ≤ m) (hmj : m ≤ j) :
    moves f i j = moves f i m + moves f m j := by
  unfold moves
  rw [← Ico_union_Ico_eq_Ico him hmj, filter_union, card_union_of_disjoint]
  exact disjoint_filter_filter (Ico_disjoint_Ico_consecutive i m j)

theorem moves_step {k : ℕ} (f : ℕ → HState k) {i j : ℕ} (hij : i < j) (hc : f (i + 1) ≠ f i) :
    moves f i j = moves f (i + 1) j + 1 := by
  rw [moves_split f (Nat.le_succ i) hij, add_comm]
  congr 1
  unfold moves
  rw [Nat.Ico_succ_singleton, filter_singleton, if_pos hc, card_singleton]

/-- The third peg. -/
def third (p b : Fin 3) : Fin 3 := -(p + b)

theorem eq_third : ∀ p b x : Fin 3, p ≠ b → x ≠ p → x ≠ b → x = third p b := by
  unfold third; decide

theorem third_ne_left : ∀ p b : Fin 3, p ≠ b → third p b ≠ p := by
  unfold third; decide

theorem third_ne_right : ∀ p b : Fin 3, p ≠ b → third p b ≠ b := by
  unfold third; decide

/-- Forgetting the largest disk keeps a lazy step lazy. -/
theorem lazy_init {k : ℕ} {s t : HState (k + 1)} (h : HLazy s t) :
    HLazy (Fin.init s) (Fin.init t) := by
  rcases h with rfl | ⟨d, hother, hd, hsmall⟩
  · exact Or.inl rfl
  · by_cases hdl : d = Fin.last k
    · left
      funext e
      exact hother _ (by rw [hdl]; exact Fin.castSucc_ne_last e)
    · obtain ⟨d', rfl⟩ := Fin.exists_castSucc_eq.2 hdl
      right
      refine ⟨d', fun e he => hother _ fun h => he (Fin.castSucc_injective _ h), hd,
        fun e he => hsmall _ (Fin.castSucc_lt_castSucc_iff.2 he)⟩

theorem moves_init_le {k : ℕ} (f : ℕ → HState (k + 1)) (i j : ℕ) :
    moves (fun t => Fin.init (f t)) i j ≤ moves f i j := by
  unfold moves
  apply card_le_card
  intro t ht
  simp only [mem_filter] at ht ⊢
  exact ⟨ht.1, fun h => ht.2 (by rw [h])⟩

/-- A peg position that never changes on `[i, m)` keeps its initial value. -/
theorem const_of_no_change (β : ℕ → Fin 3) {i : ℕ} :
    ∀ m, i ≤ m → (∀ t, i ≤ t → t < m → β (t + 1) = β t) → β m = β i := by
  intro m him
  induction m, him using Nat.le_induction with
  | base => intro _; rfl
  | succ m hm ih =>
    intro h
    rw [h m hm (Nat.lt_succ_self m), ih fun t h1 h2 => h t h1 (by omega)]

/-- When the largest disk moves, every smaller disk sits on the third peg. -/
theorem init_const_of_big_move {k : ℕ} {s t : HState (k + 1)} (h : HLazy s t)
    (hb : t (Fin.last k) ≠ s (Fin.last k)) :
    Fin.init s = (fun _ => third (s (Fin.last k)) (t (Fin.last k))) ∧ Fin.init t = Fin.init s := by
  rcases h with h | ⟨d, hother, hd, hsmall⟩
  · exact absurd (by rw [h]) hb
  · have hdl : d = Fin.last k := by
      by_contra hne
      exact hb (hother _ fun h => hne h.symm)
    subst hdl
    refine ⟨funext fun e => ?_, funext fun e => hother _ (Fin.castSucc_ne_last e)⟩
    have := hsmall (Fin.castSucc e) (Fin.castSucc_lt_last e)
    exact eq_third _ _ _ (fun h => hb h.symm) this.1 this.2

/-- **Tower-of-Hanoi lower bound.** Every admissible (lazy) path that moves `k` disks from peg `p`
to a different peg `q` makes at least `2^k - 1` moves. The induction step is the recurrence
`D_{k+1} ≥ 2 D_k + 1`, derived from the mandatory intermediate configuration at the first and the
last move of the largest disk. -/
theorem hanoi_lower : ∀ (k : ℕ) (f : ℕ → HState k) (i j : ℕ) (p q : Fin 3), i ≤ j →
    (∀ t, i ≤ t → t < j → HLazy (f t) (f (t + 1))) → f i = (fun _ => p) →
    f j = (fun _ => q) → p ≠ q → 2 ^ k - 1 ≤ moves f i j
  | 0, _, _, _, _, _, _, _, _, _, _ => by simp
  | k + 1, f, i, j, p, q, hij, hlazy, hfi, hfj, hpq => by
    set β : ℕ → Fin 3 := fun t => f t (Fin.last k) with hβ
    set g : ℕ → HState k := fun t => Fin.init (f t) with hg
    have hgl : ∀ t, i ≤ t → t < j → HLazy (g t) (g (t + 1)) := fun t h1 h2 =>
      lazy_init (hlazy t h1 h2)
    have hβi : β i = p := by simp [hβ, hfi]
    have hβj : β j = q := by simp [hβ, hfj]
    -- the largest disk moves somewhere in `[i, j)`
    have hex : ∃ t, i ≤ t ∧ t < j ∧ β (t + 1) ≠ β t := by
      by_contra hno
      push_neg at hno
      have := const_of_no_change β j hij fun t h1 h2 => hno t h1 h2
      exact hpq (hβi ▸ hβj ▸ this.symm)
    classical
    -- first move of the largest disk
    obtain ⟨h1i, h1j, h1c⟩ := Nat.find_spec hex
    set t₁ := Nat.find hex with ht₁
    have hbefore : β t₁ = p := by
      rw [← hβi]
      exact const_of_no_change β t₁ h1i fun t h1 h2 => by
        by_contra hne
        exact Nat.find_min hex h2 ⟨h1, by omega, hne⟩
    -- last move of the largest disk
    set S := (Ico i j).filter fun t => β (t + 1) ≠ β t with hS
    have hSne : S.Nonempty := ⟨t₁, by simp [hS, h1i, h1j, h1c]⟩
    set t₂ := S.max' hSne with ht₂
    have ht₂S : t₂ ∈ S := max'_mem S hSne
    simp only [hS, mem_filter, mem_Ico] at ht₂S
    obtain ⟨⟨h2i, h2j⟩, h2c⟩ := ht₂S
    have h12 : t₁ ≤ t₂ := le_max' S t₁ (by simp [hS, h1i, h1j, h1c])
    have hafter : β (t₂ + 1) = q := by
      rw [← hβj]
      exact (const_of_no_change β j (by omega) fun t h1 h2 => by
        by_contra hne
        have : t ≤ t₂ := le_max' S t (by simp [hS, hne]; omega)
        omega).symm
    -- mandatory intermediate configurations
    obtain ⟨hg₁, -⟩ := init_const_of_big_move (hlazy t₁ h1i h1j) h1c
    obtain ⟨hg₂, hg₂'⟩ := init_const_of_big_move (hlazy t₂ h2i h2j) h2c
    have hpb : β t₁ ≠ β (t₁ + 1) := fun h => h1c h.symm
    have hab : β t₂ ≠ β (t₂ + 1) := fun h => h2c h.symm
    -- the smaller disks travel twice
    have hA := hanoi_lower k g i t₁ p (third (β t₁) (β (t₁ + 1))) h1i
      (fun t h1 h2 => hgl t h1 (by omega)) (by simp [hg, hfi]; rfl) hg₁
      (by rw [← hbefore]; exact (third_ne_left _ _ hpb).symm)
    have hB := hanoi_lower k g (t₂ + 1) j (third (β t₂) (β (t₂ + 1))) q (by omega)
      (fun t h1 h2 => hgl t (by omega) h2) (by simp only [hg]; rw [hg₂', hg₂]) (by simp [hg, hfj]; rfl)
      (by rw [← hafter]; exact third_ne_right _ _ hab)
    have hA' := hA.trans (moves_init_le f i t₁)
    have hB' := hB.trans (moves_init_le f (t₂ + 1) j)
    have hfc : f (t₁ + 1) ≠ f t₁ := fun h => h1c (by simp [hβ, h])
    rw [moves_split f h1i (le_of_lt h1j), moves_step f h1j hfc]
    have hmono := moves_split f (show t₁ + 1 ≤ t₂ + 1 by omega) (show t₂ + 1 ≤ j by omega)
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]
    omega

end PVNP.ConservationCompatibility
