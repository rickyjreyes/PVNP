import PVNP.ExpanderInterfaceBarrier
import PVNP.ControlledSATRealization
import PVNP.ActivityTradeoff

/-!
# I-32: the scope of the interface hypothesis, with temporal computation charged (#102)

Part I, Hypothesis `prop:locked-expander-full`: every permitted decider of a hard-instance family
has a worst-case input whose field trajectory has separator measure at least `c₀ 2^{γn}`.

`ExpanderInterfaceBarrier` studied the charged constant devices whose amplitude bit is computed in
**polynomial** time. In that class the hypothesis for `SAT_dense` is equivalent to `P_TM ≠ NP_TM`.
Under separation that class contains no `SAT_dense` decider at all, so the universal statement
holds vacuously (Phase XXIII). This module removes the vacuity by charging the temporal computation
instead of bounding it in advance.

* `ConstDecidesT κ β γ T`: the amplitude bit is computed by an ordinary Turing machine within `T`
  steps (charged temporal computation) and then held as a spatially constant field, read out at
  every time.
* `expanderGrowthT_iff`: for **every** time bound `T`, the hypothesis in this class holds exactly
  when no Turing machine decides the language within `T`.
* `expanderGrowth_SAT_exhaustive_false`, `sat_decider_zero_separator`: **refutation of the
  time-unbounded scope.** The exhaustive-search machine of `ControlledSATRealization` decides
  `SAT_dense` within `Tsat n = O(n³ 2ⁿ)` steps, so a charged constant device decides `SAT_dense`,
  and its field has separator measure `0` at every time on every torus. Separator measure is
  therefore not a necessary resource for deciding `SAT_dense`: the computation can be temporal.
  This holds unconditionally.
* `expanderGrowth_poly_iff`: with polynomial time charges the hypothesis for every polynomial is
  exactly `SATLowerBound`, i.e. `P_TM ≠ NP_TM`, which stays open.

A genuinely necessary interface bound that covers temporal computation is the activity bound
for every WCC deciding `SAT_dense`, of any running time (`InterfaceComplexity.interface_activity`,
`ActivityTradeoff.bounded_activity_exponential`). There, every decider pays either near-quadratic
interface activity or exponential time. It is a polynomial bound, not a superpolynomial one.
-/

namespace PVNP.InterfaceScope

open PVNP.ExpanderInterface PVNP.PhysicalAudit PVNP.Discrete

/-- A charged constant device with temporal charge `T`: a Turing machine decides `Lang` within `T`,
the amplitude is the resulting indicator, held constant in space and read out at every time. -/
def ConstDecidesT (κ β γ : ℝ) (T : ℕ → ℕ) (A : List Bool → ℂ) (Lang : Set (List Bool)) : Prop :=
  (∃ M : TM, M.Decides Lang T) ∧ A = indicatorAmp Lang ∧
    ∀ x, ‖A x‖ ≤ 1 ∧ ∀ t : ℝ, (1 / 2 < readout κ β γ (A x) t ↔ x ∈ Lang)

theorem constDecidesT_of_TM (κ β γ : ℝ) {T : ℕ → ℕ} {Lang : Set (List Bool)}
    (h : ∃ M : TM, M.Decides Lang T) : ConstDecidesT κ β γ T (indicatorAmp Lang) Lang :=
  ⟨h, rfl, indicatorAmp_decides κ β γ Lang⟩

/-- **The hypothesis for every temporal charge.** In the class with charge `T`, the interface
hypothesis for `Lang` holds exactly when no Turing machine decides `Lang` within `T`. -/
theorem expanderGrowthT_iff (κ β γ : ℝ) (T : ℕ → ℕ) (Lang : Set (List Bool)) :
    ExpanderGrowth (ConstDecidesT κ β γ T) (fun _ _ => 1) (constTraj κ β γ) Lang ↔
      ¬ ∃ M : TM, M.Decides Lang T := by
  constructor
  · rintro ⟨c₀, hc₀, γ', -, hgrow⟩ hM
    obtain ⟨x, -, t, ht⟩ := hgrow _ (constDecidesT_of_TM κ β γ hM) 0
    rw [constTraj, sep_const] at ht
    have hpos : 0 < c₀ * 2 ^ (γ' * x.length) := by positivity
    exact absurd ht (not_le.2 (ENNReal.ofReal_pos.2 hpos))
  · intro hM
    exact ⟨1, one_pos, 1, one_pos, fun A hA => absurd hA.1 hM⟩

/-- **A `SAT_dense` decider with no spatial interface**, unconditionally: the exhaustive-search
device decides `SAT_dense` with temporal charge `Tsat`, and its separator measure is `0` at every
input, time and torus side. -/
theorem sat_decider_zero_separator (κ β γ : ℝ) :
    ConstDecidesT κ β γ ControlledSAT.Tsat (indicatorAmp SATV.SAT_dense) SATV.SAT_dense ∧
      ∀ (L : ℝ) (x : List Bool) (t : ℝ),
        sep L (constTraj κ β γ (indicatorAmp SATV.SAT_dense) x t) = 0 :=
  ⟨constDecidesT_of_TM κ β γ ⟨_, ControlledSAT.satTM_decides⟩,
    fun L _ t => sep_const κ β γ L _ t⟩

/-- **The time-unbounded scope is refuted.** With exponential temporal charge, the interface
hypothesis fails for `SAT_dense`. -/
theorem expanderGrowth_SAT_exhaustive_false (κ β γ : ℝ) :
    ¬ ExpanderGrowth (ConstDecidesT κ β γ ControlledSAT.Tsat) (fun _ _ => 1) (constTraj κ β γ)
      SATV.SAT_dense :=
  fun h => (expanderGrowthT_iff κ β γ _ _).1 h ⟨_, ControlledSAT.satTM_decides⟩

/-- **With polynomial temporal charges the hypothesis is the open target.** It holds for every
polynomial charge exactly when `SATLowerBound` holds. -/
theorem expanderGrowth_poly_iff (κ β γ : ℝ) :
    (∀ p : Polynomial ℕ, ExpanderGrowth (ConstDecidesT κ β γ (fun n => p.eval n))
      (fun _ _ => 1) (constTraj κ β γ) SATV.SAT_dense) ↔ CrossingSAT.SATLowerBound := by
  rw [CrossingSAT.satLowerBound_iff]
  constructor
  · intro h M p hM
    exact (expanderGrowthT_iff κ β γ _ _).1 (h p) ⟨M, hM⟩
  · intro h p
    exact (expanderGrowthT_iff κ β γ _ _).2 fun ⟨M, hM⟩ => h M p hM

end PVNP.InterfaceScope
