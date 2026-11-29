import PVNP.EvalChoose
import PVNP.CookLevinUniform

/-!
# Restricted devices and the separation conjectures

`restricted_subset_P_TM` carries upper bounds from devices to Turing machines. So a rational
analytic-input device that decides dense SAT collapses `NP_TM` to `P_TM`. Equivalently, classical
separation (or the SAT lower bound `CrossingSAT.SATLowerBound`) forbids every such device.

The other direction (hardness of SAT for devices implies hardness for Turing machines) would need
`P_TM ⊆ P_phys` without hidden computation. That is registry C8 (#103), and it is not proved here.
-/

namespace PVNP.Discrete.SweepReg.Ev

open PVNP.Eval PVNP.Discrete PVNP.Discrete.SATV PVNP.CookLevin.Gen

/-- **A restricted device deciding dense SAT gives `P_TM = NP_TM`.** -/
theorem rdev_SAT_collapse (D : RDev) (hD : D.Decides SAT_dense) : P_TM = NP_TM :=
  SAT_mem_P_TM_iff.mp (restricted_subset_P_TM ⟨D, hD⟩)

/-- **Under classical separation no restricted device decides dense SAT.** -/
theorem no_rdev_SAT_of_P_ne_NP (h : P_TM ≠ NP_TM) (D : RDev) : ¬ D.Decides SAT_dense :=
  fun hD => h (rdev_SAT_collapse D hD)

/-- **The SAT lower bound forbids every restricted SAT device.** -/
theorem no_rdev_SAT_of_SATLowerBound (h : PVNP.CrossingSAT.SATLowerBound) (D : RDev) :
    ¬ D.Decides SAT_dense :=
  no_rdev_SAT_of_P_ne_NP (satLowerBound_iff_P_ne_NP.mp h) D

/-- **Existence of a restricted SAT device is equivalent to `P_TM = NP_TM`, given the reverse
inclusion for dense SAT.** The hypothesis `hrev` asks for a device deciding `SAT_dense` whenever
`SAT_dense ∈ P_TM`; it is the open direction C8 specialised to one language. -/
theorem rdev_SAT_iff (hrev : SAT_dense ∈ P_TM → ∃ D : RDev, D.Decides SAT_dense) :
    (∃ D : RDev, D.Decides SAT_dense) ↔ P_TM = NP_TM :=
  ⟨fun ⟨D, hD⟩ => rdev_SAT_collapse D hD, fun h => hrev (SAT_mem_P_TM_iff.mpr h)⟩

end PVNP.Discrete.SweepReg.Ev
