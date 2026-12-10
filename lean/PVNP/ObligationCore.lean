import PVNP.NonconstructibleFamily
import PVNP.LockedExpanderScope
import PVNP.WellPosedness

/-!
# I-2, I-16 and I-32: exact statements and how they relate

The three remaining core obligations of Part I, in the formal readings the repository fixes:

* **I-2** (Part I, "Symbolic Separation Program"): "Under one fixed preparation, verification and
  resource model, there exists a coherent target state in `NP_st \ P_st`." Reading C, the
  NP-verified family model of `NonconstructibleFamily`, is `I2`. Reading A (explicit states) is
  false and reading B (unrestricted families) is vacuous (`NonconstructibleFamily`).
* **I-16** (`conj:wcc_depth`): "Every uniform deterministic discrete WCC machine deciding the 3-SAT
  language requires superpolynomial worst-case time on infinitely many input lengths." This is
  `I16`.
* **I-32** (`prop:locked-expander-full`): "For every permitted decider and encoding of a
  hard-instance family, there is a worst-case input whose required field trajectory incurs
  separator measure at least `c₀ 2^{γn}` with constants independent of the algorithm." In the
  charged constant device class this is `I32 κ β γ`; with polynomial-size advice encoders it is
  `I32NU κ β γ`. The literal reading with the published locking lemmas is refuted
  (`LockedExpanderScope.lockedExpander_literal_false`). The decider-independent cube reading holds
  unconditionally and does not separate (`CubeInterface.cubeGrowth_SAT_dense`,
  `CubeInterface.cubeGrowth_not_separating`).

**`obligations_core`.** `I2`, `I16` and `I32 κ β γ` are each equivalent to `P_TM ≠ NP_TM`, hence
to each other, and to the Π₂ sentence `∀ c k, ∃ x, R c k x = false` (`WellPosedness`).
`I32NU κ β γ` is equivalent to `SAT_dense ∉ P/poly` and implies `I16`.

So the weakest of the three is `I16`, which is `P_TM ≠ NP_TM` itself. No statement weaker than
`P_TM ≠ NP_TM` resolves `P` versus `NP`. Whether `I16` implies `I32NU` is the open question whether
`P ≠ NP` implies `NP ⊄ P/poly`.

This module only collects proved equivalences. It proves none of the obligations.
-/

namespace PVNP.ObligationCore

open PVNP.Discrete PVNP.PartISeparation PVNP.NonconstructibleFamily PVNP.ExpanderInterface
open PVNP.LockedExpanderScope

/-- **I-2**, reading C: a coherent target family in `NP_st \ P_st` of the NP-verified family
model. -/
def I2 : Prop := (npFamilyModel.NPst \ npFamilyModel.Pst).Nonempty

/-- **I-16**, `conj:wcc_depth` for dense 3-SAT. -/
def I16 : Prop := WCCDepth SATV.SAT_dense

/-- **I-32**, `prop:locked-expander-full` in the charged constant device class. -/
def I32 (κ β γ : ℝ) : Prop :=
  ExpanderGrowth (ConstDecides κ β γ) (fun _ _ => 1) (constTraj κ β γ) SATV.SAT_dense

/-- **I-32**, non-uniform: encoders with polynomial-size circuits. -/
def I32NU (κ β γ : ℝ) : Prop :=
  ExpanderGrowth (NUConstDecides κ β γ) (fun _ _ => 1) (constTraj κ β γ) SATV.SAT_dense

/-- **The exact relationship of I-2, I-16 and I-32 to `P_TM ≠ NP_TM`.** -/
theorem obligations_core (κ β γ : ℝ) :
    (I2 ↔ I16) ∧ (I16 ↔ P_TM ≠ NP_TM) ∧ (I32 κ β γ ↔ I16) ∧
      (I32NU κ β γ ↔ SATV.SAT_dense ∉ PVNP.Circuits.Ppoly) ∧ (I32NU κ β γ → I16) ∧
      (I16 ↔ ∀ (c : List Bool) (k : ℕ), ∃ x : List Bool, PVNP.WellPosed.R c k x = false) := by
  have h16 : I16 ↔ P_TM ≠ NP_TM := DepthBarrier.wccDepth_SAT_iff
  have hNU : I32NU κ β γ ↔ SATV.SAT_dense ∉ PVNP.Circuits.Ppoly := expanderGrowthNU_SAT_iff κ β γ
  refine ⟨npFamily_iff_wccDepth, h16, (expanderGrowth_SAT_iff κ β γ).trans h16.symm, hNU,
    fun h => h16.2 ?_, h16.trans PVNP.WellPosed.P_ne_NP_iff_forall_exists⟩
  exact PVNP.CookLevin.Gen.satLowerBound_iff_P_ne_NP.1
    (PVNP.TMCircuit.satLowerBound_of_not_Ppoly (hNU.1 h))

end PVNP.ObligationCore
