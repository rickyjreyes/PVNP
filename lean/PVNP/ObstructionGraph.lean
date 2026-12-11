import PVNP.ResourceTransfer
import PVNP.GeometricConfinement
import PVNP.LocalityBarrier
import PVNP.LowerBoundFramework
import PVNP.DiscreteCurvatureRail
import PVNP.PhysicalDiagonal

/-!
# The obstruction graph (Phase XXXV, #100, #101, #102)

The obstructions found in Phases I–XXXIV were proved one model at a time. This module states the
general theorems once and proves the earlier obstructions as instances, so that each edge of the
dependency graph is a theorem.

**General theorems** (nodes `G1`–`G5`).
* `G1` `class_dichotomy`: a class of languages inside `P_TM` either equals `P_TM`, and then
  `SAT_dense` is outside it exactly when `P_TM ≠ NP_TM`, or misses a language of `P_TM`, and then
  exclusion from it does not separate. (`ResourceTransfer.Rep.confinement_dichotomy` is the form
  with explicit costs.)
* `G2` an unsound class (one that decides a language outside `P_TM` at the charged cost) gives no
  upper-bound guarantee: `uncharged_encoder_unsound`.
* `G3` the vacuity principle `GeometricConfinement.growth_iff_of_poly_bound`.
* `G4` the invariance–separation theorem `RepresentationInvariance.separating_invariant_iff`.
* `G5` the locality barrier `LocalityBarrier.grid_barrier`.

**Edges** (an earlier obstruction as an instance of a general theorem).
* `G1`, complete branch: the discrete, uniform, stationary, `d`-dimensional, radius-`r`,
  controlled-physical, constant-device and curvature-rail classes (`edge_complete_classes`).
* `G1`, incomplete branch: the restricted devices of registry C8 (`edge_restricted`).
* `G2`: the unrestricted encoder of `WCCGenerality` decides the diagonal language
  (`uncharged_encoder_unsound`).
* `G3`: the constant and temporally charged I-32 classes (`GeometricConfinement`,
  `edge_interface`).
* `G4`: the cube interface (I-32) and interaction order (I-2) are not invariant
  (`edge_not_invariant`).

`obstruction_graph` collects the general theorems and the edges in one statement.
-/

namespace PVNP.ObstructionGraph

open PVNP.Discrete PVNP.ResourceTransfer PVNP.RepresentationInvariance PVNP.GeometricConfinement

/-! ## G1. The class dichotomy -/

theorem sat_not_mem_iff_of_eq {C : Set (Set (List Bool))} (hC : C = P_TM) :
    SATV.SAT_dense ∉ C ↔ P_TM ≠ NP_TM := by
  rw [hC]
  exact ⟨fun h hPNP => h (CookLevin.Gen.SAT_mem_P_TM_iff.2 hPNP),
    fun h hS => h (CookLevin.Gen.SAT_mem_P_TM_iff.1 hS)⟩

/-- **Class dichotomy.** -/
theorem class_dichotomy (C : Set (Set (List Bool))) (hS : C ⊆ P_TM) :
    (C = P_TM ∧ (SATV.SAT_dense ∉ C ↔ P_TM ≠ NP_TM)) ∨
      ((∃ L₀ ∈ P_TM, L₀ ∉ C) ∧ ¬ LowerBoundFramework.Separating (· ∉ C)) := by
  by_cases hC : P_TM ⊆ C
  · have hEq : C = P_TM := Set.Subset.antisymm hS hC
    exact Or.inl ⟨hEq, sat_not_mem_iff_of_eq hEq⟩
  · obtain ⟨L₀, hL₀, hn⟩ := Set.not_subset.1 hC
    exact Or.inr ⟨⟨L₀, hL₀, hn⟩, LowerBoundFramework.not_separating_of_mem hL₀ hn⟩

/-! ## Edges into G1 -/

/-- **Complete branch.** Every model class proved equal to `P_TM` in Parts I–III falls in the first
case of the dichotomy: its lower bound for `SAT_dense` is the classical question. -/
theorem edge_complete_classes (d r : ℕ) (hr : 1 ≤ r) (L κ β γ τ : ℝ) :
    (SATV.SAT_dense ∉ P_WCC ↔ P_TM ≠ NP_TM) ∧
    (SATV.SAT_dense ∉ PartIIUniform.P_disc ↔ P_TM ≠ NP_TM) ∧
    (SATV.SAT_dense ∉ P_stat ↔ P_TM ≠ NP_TM) ∧
    (SATV.SAT_dense ∉ P_WCCD d ↔ P_TM ≠ NP_TM) ∧
    (SATV.SAT_dense ∉ P_WCCR r ↔ P_TM ≠ NP_TM) ∧
    (SATV.SAT_dense ∉ PhysicalTMEmbedding.P_ctrl L κ β γ τ ↔ P_TM ≠ NP_TM) ∧
    (SATV.SAT_dense ∉ PhysicalAudit.PhysConst κ β γ PhysicalAudit.polyEnc ↔ P_TM ≠ NP_TM) ∧
    (SATV.SAT_dense ∉ P_curvRail ↔ P_TM ≠ NP_TM) :=
  ⟨sat_not_mem_iff_of_eq P_WCC_eq_P_TM, sat_not_mem_iff_of_eq PartIIUniform.P_disc_eq_P_TM,
    sat_not_mem_iff_of_eq P_stat_eq_P_TM, sat_not_mem_iff_of_eq (P_WCCD_eq_P_TM d),
    sat_not_mem_iff_of_eq (P_WCCR_eq_P_TM hr),
    sat_not_mem_iff_of_eq (PhysicalTMEmbedding.P_ctrl_eq_P_TM L κ β γ τ),
    sat_not_mem_iff_of_eq (PhysicalAudit.PhysConst_polyEnc_eq_P_TM κ β γ),
    sat_not_mem_iff_of_eq P_TM_eq_curvature_rail⟩

/-- **Incomplete branch.** The restricted devices of registry C8 form a class inside `P_TM` that
misses `firstBit ∈ P_TM`, so exclusion from it does not separate. -/
theorem edge_restricted :
    (∃ L₀ ∈ P_TM, L₀ ∉ {Lang | ∃ D : PVNP.Eval.RDev, D.Decides Lang}) ∧
      ¬ LowerBoundFramework.Separating (· ∉ {Lang | ∃ D : PVNP.Eval.RDev, D.Decides Lang}) := by
  rcases class_dichotomy _ SweepReg.Ev.restricted_subset_P_TM with ⟨hEq, -⟩ | h
  · exfalso
    have hmem : SweepReg.Ev.firstBit ∈ {Lang | ∃ D : PVNP.Eval.RDev, D.Decides Lang} := by
      rw [hEq]
      exact SweepReg.Ev.firstBit_mem_P_TM
    obtain ⟨D, hD⟩ := hmem
    exact SweepReg.Ev.not_decides_firstBit D hD
  · exact h

/-! ## G2. Uncharged resources -/

/-- **An uncharged encoder is unsound.** With an unrestricted encoder the WCC class contains every
language, including the diagonal language outside `P_TM`. -/
theorem uncharged_encoder_unsound : ¬ P_WCC_enc Set.univ ⊆ P_TM := fun h =>
  PhysicalAudit.diagonal_not_mem_P_TM
    (h (unrestricted_encoder_trivializes_WCC ▸ Set.mem_univ PhysicalAudit.diagonalLanguage))

/-! ## Edges into G3 and G4 -/

/-- **Interface edges.** The constant I-32 class and the temporally charged classes are instances of
the vacuity principle; with exponential temporal charge the hypothesis fails for `SAT_dense`. -/
theorem edge_interface (κ β γ : ℝ) (Lang : Set (List Bool)) (T : ℕ → ℕ) :
    (ExpanderInterface.ExpanderGrowth (ExpanderInterface.ConstDecides κ β γ) (fun _ _ => 1)
      (ExpanderInterface.constTraj κ β γ) Lang ↔ Lang ∉ P_TM) ∧
    (ExpanderInterface.ExpanderGrowth (InterfaceScope.ConstDecidesT κ β γ T) (fun _ _ => 1)
      (ExpanderInterface.constTraj κ β γ) Lang ↔ ¬ ∃ M : TM, M.Decides Lang T) ∧
    ¬ ExpanderInterface.ExpanderGrowth (InterfaceScope.ConstDecidesT κ β γ ControlledSAT.Tsat)
      (fun _ _ => 1) (ExpanderInterface.constTraj κ β γ) SATV.SAT_dense :=
  ⟨expanderGrowth_const_iff_vacuity κ β γ Lang, expanderGrowthT_iff_vacuity κ β γ T Lang,
    expanderGrowth_SAT_exhaustive_false_vacuity κ β γ⟩

/-- **Representation edges.** The I-32 cube interface and the I-2 interaction order are not
invariant under polynomial-time equivalence. -/
theorem edge_not_invariant : ¬ Invariant CubeExcess ∧ ¬ Invariant OrderExcess :=
  ⟨cubeExcess_not_invariant, orderExcess_not_invariant⟩

/-! ## The graph -/

/-- **The obstruction graph.** The general theorems G1, G3 (mesh form), G4 and the zero lattice
cost law, with the edges above. -/
theorem obstruction_graph :
    -- G4: a separating representation-independent property exists iff `P_TM ≠ NP_TM`
    ((∃ Φ : Set (List Bool) → Prop, Invariant Φ ∧ Φ SATV.SAT_dense ∧
        ∃ L₀ ∈ P_TM, RepresentationInvariance.Nontrivial L₀ ∧ ¬ Φ L₀) ↔ P_TM ≠ NP_TM) ∧
    -- G4 edges: the I-32 and I-2 measures are representation-dependent
    (¬ Invariant CubeExcess ∧ ¬ Invariant OrderExcess) ∧
    -- G1 with costs: transfer criterion and dichotomy for every representation
    (∀ R : Rep.{0}, (∀ L, R.LowerBound L → L ∉ P_TM) ↔ R.Complete) ∧
    (∀ R : Rep.{0}, R.Sound → (R.Poly = P_TM ∧ (R.LowerBound SATV.SAT_dense ↔ P_TM ≠ NP_TM)) ∨
      ∃ L₀ ∈ P_TM, R.LowerBound L₀) ∧
    -- both branches occur
    tmRep.Poly = P_TM ∧ (SweepReg.Ev.firstBit ∈ P_TM ∧ rdevRep.LowerBound SweepReg.Ev.firstBit) ∧
    -- zero lattice cost, stationary = dynamic, dimension invariance
    (∀ L, L ∈ P_TM ↔ ∃ W, OneBitDecider W L) ∧ P_stat = P_TM ∧
    (∀ d, SATV.SAT_dense ∉ P_WCCD d ↔ P_TM ≠ NP_TM) ∧
    -- G2: an uncharged encoder is unsound
    ¬ P_WCC_enc Set.univ ⊆ P_TM :=
  ⟨separating_invariant_iff, edge_not_invariant, fun R => R.transfer_to_TM_iff,
    fun R hS => R.confinement_dichotomy hS, tmRep_poly, rdevRep_lowerBound, mem_P_TM_iff_oneBit,
    P_stat_eq_P_TM, SAT_not_mem_WCCD_iff, uncharged_encoder_unsound⟩

end PVNP.ObstructionGraph
