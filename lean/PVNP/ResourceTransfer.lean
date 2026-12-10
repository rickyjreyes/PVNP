import PVNP.RepresentationInvariance
import PVNP.EvalGauge
import PVNP.WCCDSweepMain

/-!
# When does a lower bound in one representation transfer? (#100, #101)

A **representation** of computation (`Rep`) is a type of devices, the languages they decide, and a
charged cost at each input length. Its polynomial class `Poly` is the set of languages decided at
polynomially bounded cost. A **lower bound** for `L` (`LowerBound`) says that every decider of `L`
exceeds every polynomial at some length.

**Transfer criterion.**
* `transfer_iff`: lower bounds in `R` imply lower bounds in `S`, for every language, exactly when
  `Poly S ⊆ Poly R`: every polynomial-cost device of `S` has a polynomial-cost counterpart in `R`.
* `transfer_to_TM_iff`: lower bounds in `R` imply `L ∉ P_TM`, for every language, exactly when `R`
  is **complete** (`P_TM ⊆ Poly R`).
* `transfer_to_TM_iff_at`: for a single language the condition is `L ∈ P_TM → L ∈ Poly R`.

These are short, and the content is in the instances: a lower bound transfers only through a
simulation of every polynomial-time machine at polynomial cost.

**Confinement dichotomy.** `confinement_dichotomy`: if `R` is **sound** (`Poly R ⊆ P_TM`, as every
physically confined model of Part II is, by its capacity bounds), then either
* `R` is complete, `Poly R = P_TM`, and the lower bound for `SAT_dense` in `R` is equivalent to
  `P_TM ≠ NP_TM`; or
* some language of `P_TM` has a lower bound in `R`, so lower bounds in `R` do not separate.
There is no third case. Both cases occur: `tmRep` (native Turing machines with their time bound)
is sound and complete (`tmRep_poly`), and `rdevRep` (the restricted devices of registry C8) is
sound and has a lower bound for the polynomial-time language `firstBit` (`rdevRep_lowerBound`).

**The lattice side of the uniform model carries no cost.** `mem_P_TM_iff_oneBit`: a language is in
`P_TM` exactly when a uniform machine of Part II with **one cell holding one bit, radius `0`, in
dimension `1`**, decides it at **lattice time `0`**. So in the uniform model every resource of the
medium (dimension, volume, bits, radius, time on the lattice) is minimal for every polynomial-time
language, and no other language has a polynomial uniform device at all (`lattice_zero_infinity`).
The computation is carried by the encoder, whose time is charged as Turing time. In particular
stationary decision (lattice time `0`) and dynamic decision (polynomial lattice time) give the same
class (`P_stat_eq_P_disc`, `P_stat_eq_P_TM`). A resource
functional of the medium alone therefore carries no information beyond membership in `P_TM`, and a
functional that charges the encoder is Turing time up to polynomial factors.

**Dimension.** `dimension_invariance`: the polynomial class of the discrete `d`-dimensional model
is the same for every `d`, so `SAT_dense` is outside it in one dimension exactly when it is outside
it in every dimension, exactly when `P_TM ≠ NP_TM` (`SAT_not_mem_WCCD_iff`).

**The four-property programme.** `four_properties_iff`: a complete representation with a
superpolynomial lower bound for `SAT_dense` exists exactly when `P_TM ≠ NP_TM`. The invariant
sought in registry C9.3 is therefore at least as strong as the classical question.

**The optimal cost.** `optimal_class`, `optimal_lowerBound_iff`: over a family of sound
representations with one complete member, the languages of polynomial optimal cost
`inf_i C_{R i}` are exactly `P_TM`, and a superpolynomial lower bound on the optimal cost of
`SAT_dense` holds exactly when `P_TM ≠ NP_TM`.
-/

namespace PVNP.ResourceTransfer

open PVNP.Discrete PVNP.PartIIUniform PVNP.RepresentationInvariance

universe u

/-! ## 1. Representations -/

/-- A representation of computation: devices, the languages they decide, and a charged cost at
each input length. -/
structure Rep : Type (u + 1) where
  Dev : Type u
  Decides : Dev → Set (List Bool) → Prop
  cost : Dev → ℕ → ℕ

namespace Rep

variable (R S : Rep.{u})

/-- The languages decided at polynomially bounded cost. -/
def Poly : Set (Set (List Bool)) :=
  {L | ∃ D, R.Decides D L ∧ ∃ p : Polynomial ℕ, ∀ n, R.cost D n ≤ p.eval n}

/-- Every language decided at polynomial cost is in `P_TM`. -/
def Sound : Prop := R.Poly ⊆ P_TM

/-- Every language of `P_TM` is decided at polynomial cost. -/
def Complete : Prop := P_TM ⊆ R.Poly

/-- A superpolynomial lower bound: every decider of `L` exceeds every polynomial at some length. -/
def LowerBound (L : Set (List Bool)) : Prop :=
  ∀ D, R.Decides D L → ∀ p : Polynomial ℕ, ∃ n, p.eval n < R.cost D n

theorem lowerBound_iff (L : Set (List Bool)) : R.LowerBound L ↔ L ∉ R.Poly := by
  simp only [LowerBound, Poly, Set.mem_setOf_eq, not_exists, not_and, not_forall, not_le]

/-- **Transfer criterion.** Lower bounds in `R` imply lower bounds in `S`, for every language,
exactly when every language of polynomial cost in `S` has polynomial cost in `R`. -/
theorem transfer_iff : (∀ L, R.LowerBound L → S.LowerBound L) ↔ S.Poly ⊆ R.Poly := by
  simp only [lowerBound_iff]
  exact ⟨fun h L hS => by_contra fun hR => h L hR hS, fun h L hR hS => hR (h hS)⟩

/-- **Transfer to Turing machines.** Lower bounds in `R` exclude membership in `P_TM`, for every
language, exactly when `R` is complete. -/
theorem transfer_to_TM_iff : (∀ L, R.LowerBound L → L ∉ P_TM) ↔ R.Complete := by
  simp only [lowerBound_iff]
  exact ⟨fun h L hP => by_contra fun hR => h L hR hP, fun h L hR hP => hR (h hP)⟩

/-- **Transfer for one language.** -/
theorem transfer_to_TM_iff_at (L : Set (List Bool)) :
    (R.LowerBound L → L ∉ P_TM) ↔ (L ∈ P_TM → L ∈ R.Poly) := by
  rw [lowerBound_iff]
  exact ⟨fun h hP => by_contra fun hR => h hR hP, fun h hR hP => hR (h hP)⟩

/-- **Confinement dichotomy.** A sound representation is either complete, and then its lower bound
for `SAT_dense` is equivalent to `P_TM ≠ NP_TM`, or it has a lower bound for a language of `P_TM`. -/
theorem confinement_dichotomy (hS : R.Sound) :
    (R.Poly = P_TM ∧ (R.LowerBound SATV.SAT_dense ↔ P_TM ≠ NP_TM)) ∨
      ∃ L₀ ∈ P_TM, R.LowerBound L₀ := by
  by_cases hC : R.Complete
  · have hEq : R.Poly = P_TM := Set.Subset.antisymm hS hC
    refine Or.inl ⟨hEq, ?_⟩
    rw [R.lowerBound_iff, hEq]
    exact ⟨fun h hPNP => h (CookLevin.Gen.SAT_mem_P_TM_iff.2 hPNP),
      fun h hSAT => h (CookLevin.Gen.SAT_mem_P_TM_iff.1 hSAT)⟩
  · obtain ⟨L₀, hL₀, hn⟩ := Set.not_subset.1 hC
    exact Or.inr ⟨L₀, hL₀, (R.lowerBound_iff L₀).2 hn⟩

/-- In a sound representation, a lower bound that separates (holds for no language of `P_TM`) and
holds for `SAT_dense` exists exactly when the representation is complete and `P_TM ≠ NP_TM`. -/
theorem separating_lowerBound_iff (hS : R.Sound) :
    ((∀ L ∈ P_TM, ¬ R.LowerBound L) ∧ R.LowerBound SATV.SAT_dense) ↔
      R.Complete ∧ P_TM ≠ NP_TM := by
  constructor
  · rintro ⟨hsep, hSAT⟩
    have hC : R.Complete := fun L hL => by
      by_contra hn
      exact hsep L hL ((R.lowerBound_iff L).2 hn)
    rcases R.confinement_dichotomy hS with ⟨-, hiff⟩ | ⟨L₀, hL₀, hlb⟩
    · exact ⟨hC, hiff.1 hSAT⟩
    · exact absurd hlb (hsep L₀ hL₀)
  · rintro ⟨hC, hne⟩
    have hEq : R.Poly = P_TM := Set.Subset.antisymm hS hC
    refine ⟨fun L hL hlb => ((R.lowerBound_iff L).1 hlb) (hEq ▸ hL), ?_⟩
    rw [R.lowerBound_iff, hEq]
    exact fun hSAT => hne (CookLevin.Gen.SAT_mem_P_TM_iff.1 hSAT)

end Rep

/-! ## 2. Both cases of the dichotomy occur -/

/-- Native Turing machines with a declared time bound; the cost is the bound. -/
def tmRep : Rep.{1} where
  Dev := TM × (ℕ → ℕ)
  Decides D L := D.1.Decides L D.2
  cost D := D.2

theorem decides_mono {M : TM} {L : Set (List Bool)} {T T' : ℕ → ℕ} (h : M.Decides L T)
    (hT : ∀ n, T n ≤ T' n) : M.Decides L T' := fun x => by
  obtain ⟨b, ⟨s, hs, hout, hfirst⟩, hb⟩ := h x
  exact ⟨b, ⟨s, hs.trans (hT _), hout, hfirst⟩, hb⟩

/-- **The Turing representation is sound and complete.** -/
theorem tmRep_poly : tmRep.Poly = P_TM := by
  ext L
  constructor
  · rintro ⟨⟨M, T⟩, hD, p, hp⟩
    exact ⟨M, p, decides_mono hD hp⟩
  · rintro ⟨M, p, hM⟩
    exact ⟨⟨M, fun n => p.eval n⟩, hM, p, fun _ => le_rfl⟩

/-- The restricted devices of registry C8 (`EvalGauge`), at zero charged cost. -/
def rdevRep : Rep.{0} where
  Dev := PVNP.Eval.RDev
  Decides D L := D.Decides L
  cost _ _ := 0

/-- The restricted representation is sound. -/
theorem rdevRep_sound : rdevRep.Sound := by
  rintro L ⟨D, hD, -⟩
  exact SweepReg.Ev.restricted_subset_P_TM ⟨D, hD⟩

/-- **The restricted representation has a lower bound for a polynomial-time language**: no
restricted device decides `firstBit ∈ P_TM`, so its lower bounds do not separate. -/
theorem rdevRep_lowerBound :
    SweepReg.Ev.firstBit ∈ P_TM ∧ rdevRep.LowerBound SweepReg.Ev.firstBit :=
  ⟨SweepReg.Ev.firstBit_mem_P_TM, fun D hD => absurd hD (SweepReg.Ev.not_decides_firstBit D)⟩

/-! ## 3. The lattice of the uniform model carries no cost -/

/-- A uniform machine of Part II with one cell holding one bit, radius `0`, in dimension `1`, that
has decided `L` at lattice time `0`. -/
def OneBitDecider (W : UWCC) (L : Set (List Bool)) : Prop :=
  W.d = 1 ∧ W.r = 0 ∧ W.w = 1 ∧ (∀ n, W.Λ n = {0}) ∧
    ∀ x, ∃ b, W.dec x.length (W.cfg x 0) = some b ∧ (b = true ↔ x ∈ L)

open Classical in
/-- **Zero lattice cost.** A language is in `P_TM` exactly when a one-cell, one-bit, radius-`0`
uniform machine in dimension `1` decides it at lattice time `0`. -/
theorem mem_P_TM_iff_oneBit (L : Set (List Bool)) : L ∈ P_TM ↔ ∃ W, OneBitDecider W L := by
  constructor
  · intro h
    refine ⟨bitCell L (FP_decide h), rfl, rfl, rfl, fun _ => rfl, fun x =>
      ⟨decide (x ∈ L), ?_, decide_eq_true_iff⟩⟩
    show some ((bitCell L (FP_decide h)).init x 0) = _
    simp [UWCC.init, bitCell]
  · rintro ⟨W, -, -, -, -, hW⟩
    apply P_disc_subset_P_TM
    refine ⟨W, 0, fun x => ?_⟩
    obtain ⟨b, hb, hbL⟩ := hW x
    exact ⟨0, Nat.zero_le _, fun s hs => absurd hs (Nat.not_lt_zero _), b, hb, hbL⟩

/-- **Zero–infinity law.** For every language, either a minimal uniform device (one cell, one bit,
radius `0`, dimension `1`, lattice time `0`) decides it, or no uniform device decides it in
polynomial lattice time. -/
theorem lattice_zero_infinity (L : Set (List Bool)) :
    (∃ W, OneBitDecider W L) ∨ L ∉ P_disc := by
  by_cases h : L ∈ P_disc
  · exact Or.inl ((mem_P_TM_iff_oneBit L).1 (P_disc_subset_P_TM h))
  · exact Or.inr h

/-- Languages decided by some uniform machine at lattice time `0`: stationary decision. -/
def P_stat : Set (Set (List Bool)) :=
  {L | ∃ W : UWCC, ∀ x, ∃ b, W.dec x.length (W.cfg x 0) = some b ∧ (b = true ↔ x ∈ L)}

/-- **Stationary and dynamic decision coincide** in the uniform model: every language decided in
polynomial lattice time is decided at lattice time `0`. -/
theorem P_stat_eq_P_disc : P_stat = P_disc := by
  ext L
  constructor
  · rintro ⟨W, hW⟩
    refine ⟨W, 0, fun x => ?_⟩
    obtain ⟨b, hb, hbL⟩ := hW x
    exact ⟨0, Nat.zero_le _, fun s hs => absurd hs (Nat.not_lt_zero _), b, hb, hbL⟩
  · intro h
    obtain ⟨W, hW⟩ := (mem_P_TM_iff_oneBit L).1 (P_disc_subset_P_TM h)
    exact ⟨W, hW.2.2.2.2⟩

theorem P_stat_eq_P_TM : P_stat = P_TM := P_stat_eq_P_disc.trans P_disc_eq_P_TM

/-! ## 4. Dimension -/

/-- **Dimension invariance.** The polynomial class of the discrete model does not depend on the
spatial dimension. -/
theorem dimension_invariance (d d' : ℕ) : P_WCCD d = P_WCCD d' := by
  rw [P_WCCD_eq_P_TM, P_WCCD_eq_P_TM]

/-- In every dimension, `SAT_dense` is outside the polynomial class exactly when
`P_TM ≠ NP_TM`. -/
theorem SAT_not_mem_WCCD_iff (d : ℕ) : SATV.SAT_dense ∉ P_WCCD d ↔ P_TM ≠ NP_TM := by
  rw [P_WCCD_eq_P_TM]
  exact ⟨fun h hPNP => h (CookLevin.Gen.SAT_mem_P_TM_iff.2 hPNP),
    fun h hS => h (CookLevin.Gen.SAT_mem_P_TM_iff.1 hS)⟩

/-! ## 5. The four-property programme (registry C9.3)

Registry C9.3 asks for a measure on deciders that is (1) defined for every uniform decider,
independently of representation; (2) polynomially bounded for some decider of each language in
`P`; (3) superpolynomial for every SAT decider; and (4) not reducible by definition to running
time. Read as a representation, (1) is `Rep`, (2) is `Complete` and (3) is `LowerBound` for
`SAT_dense`. Properties (2) and (3) already prove `P_TM ≠ NP_TM`, without soundness. Conversely,
if `P_TM ≠ NP_TM`, running time (`tmRep`) has (1)–(3). Property (4) can only exclude witnesses, so
it cannot make the programme weaker than the classical question. -/

/-- **Properties (2) and (3) prove the separation.** A complete representation in which every
decider of `SAT_dense` exceeds every polynomial gives `P_TM ≠ NP_TM`. -/
theorem P_ne_NP_of_complete_lowerBound {R : Rep.{u}} (hC : R.Complete)
    (hSAT : R.LowerBound SATV.SAT_dense) : P_TM ≠ NP_TM := fun hPNP =>
  (R.transfer_to_TM_iff.2 hC) SATV.SAT_dense hSAT (CookLevin.Gen.SAT_mem_P_TM_iff.2 hPNP)

/-- **The four-property programme is the classical question.** A complete representation with a
superpolynomial lower bound for `SAT_dense` exists if and only if `P_TM ≠ NP_TM`. The witness for
the converse is `tmRep`, whose cost is running time, which property (4) excludes. -/
theorem four_properties_iff :
    (∃ R : Rep.{1}, R.Complete ∧ R.LowerBound SATV.SAT_dense) ↔ P_TM ≠ NP_TM := by
  constructor
  · rintro ⟨R, hC, hSAT⟩
    exact P_ne_NP_of_complete_lowerBound hC hSAT
  · intro hne
    refine ⟨tmRep, fun L hL => by rw [tmRep_poly]; exact hL, (tmRep.lowerBound_iff _).2 ?_⟩
    rw [tmRep_poly]
    exact fun hS => hne (CookLevin.Gen.SAT_mem_P_TM_iff.1 hS)

/-! ## 6. The optimal cost over an admissible family

For a family of representations `R i`, the optimal cost `C_*(L) = inf_i C_{R i}(L)` is polynomial
exactly when `L` lies in some `(R i).Poly`. A lower bound on the optimal cost,
`inf_i C_{R i}(L) ≥ g(n)` with `g` superpolynomial, is a lower bound in every member. -/

/-- **The optimal class.** If every member of the family is sound and one is complete, the
languages of polynomial optimal cost are exactly `P_TM`. -/
theorem optimal_class {ι : Sort*} (R : ι → Rep.{u}) (hS : ∀ i, (R i).Sound)
    (hC : ∃ i, (R i).Complete) : (⋃ i, (R i).Poly) = P_TM := by
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset fun i => hS i
  · obtain ⟨i, hi⟩ := hC
    exact Set.Subset.trans hi (Set.subset_iUnion (fun j => (R j).Poly) i)

/-- **A representation-independent lower bound is the classical question.** If every member of
the family is sound and one is complete, `SAT_dense` has a superpolynomial lower bound in every
member exactly when `P_TM ≠ NP_TM`. -/
theorem optimal_lowerBound_iff {ι : Sort*} (R : ι → Rep.{u}) (hS : ∀ i, (R i).Sound)
    (hC : ∃ i, (R i).Complete) :
    (∀ i, (R i).LowerBound SATV.SAT_dense) ↔ P_TM ≠ NP_TM := by
  simp only [Rep.lowerBound_iff]
  constructor
  · intro hL hPNP
    have hmem : SATV.SAT_dense ∈ ⋃ i, (R i).Poly := by
      rw [optimal_class R hS hC]
      exact CookLevin.Gen.SAT_mem_P_TM_iff.2 hPNP
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hmem
    exact hL i hi
  · intro hne i hi
    exact hne (CookLevin.Gen.SAT_mem_P_TM_iff.1 (hS i hi))

end PVNP.ResourceTransfer
