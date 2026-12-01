import PVNP.CookLevinUniform
import PVNP.ComplexityEquivalence
import PVNP.PartIIUniformEquiv
import PVNP.WCCDSweepMain
import PVNP.WCCRadius
import PVNP.WCCGenerality
import PVNP.PhysicalTMEmbedding
import PVNP.VerifierCrossing
import PVNP.ConservationCompatibility
import PVNP.RelativizationBarrier
import PVNP.NaturalProofsBarrier
import PVNP.AlgebrizationBarrier

/-!
# A representation-invariant lower-bound framework and its barriers (#100)

This module states what a lower bound for `SAT_dense` must establish so that it does not depend
on the machine model, the encoding, the preparation or the readout. It also classifies which
proof methods can and cannot establish it.

**1. The target is model-invariant** (`target_invariance`). `SATLowerBound` (`SAT_dense ∉ P_TM`)
is equivalent to `SAT_dense ∉ M` for every admissible polynomial-time model `M` of the repository:
discrete WCC (`P_WCC`), the uniform Part II model (`P_disc`), `d`-dimensional and radius-`r`
cellular models, and controlled cavity arrays whose rounds solve the WCT equation (`P_ctrl`).
It is also equivalent to `P_TM ≠ NP_TM`. Admissibility of the encoder is necessary: with
unrestricted encoders every language is decided (`WCCGenerality.unrestricted_encoder_trivializes_WCC`),
which is the representation escape route the admissibility conditions exclude.

**2. Sufficient transfers** (`transfer_circuit`, `transfer_natural`). A superpolynomial circuit
lower bound for `SAT_dense` (or for any `NP_TM` language), or a property useful against `P/poly`
that contains infinitely many slices of `SAT_dense`, proves `SATLowerBound`.

**3. When a lower-bound statement separates** (`Separating`, `not_separating_of_mem`). A
statement about languages that holds for some language in `P_TM` cannot imply non-membership in
`P_TM`. `crossing_not_separating`: the quadratic crossing-sequence bound that the repository
proves for every `SAT_dense` decider has the same form as the bound it proves for the verifier
language `V_SAT`, which is in `P_TM`. Restricted lower bounds of this kind are therefore not
transfers to the uniform separation, whatever their size within the restricted measure.

**4. Barriers** (`barriers`). Every proof of `SATLowerBound` must avoid three known obstacles:
* *relativization* (`Relativization.relativization_barrier`): query arguments hold relative to
  every oracle, and both answers occur relative to some oracle;
* *natural proofs* (`NaturalProofs.no_natural_SAT_proof`): if exponentially secure keyed
  families with polynomial-size circuits exist, no natural property is useful against `P/poly`;
* *algebrization* (`Algebrization.no_algebraic_OR`): access to multiquadratic extensions does
  not reduce the `2ⁿ` query cost of finding a `1`.

The method-to-barrier matrix with the exact theorem for each method of the repository is in
`pvnp/proofs/barrier-framework-20261201.md`.

Nothing here proves `SATLowerBound`; it remains open, as does classical `P` versus `NP`.
-/

namespace PVNP.LowerBoundFramework

open PVNP.Discrete PVNP.Discrete.SATV

/-! ## 1. Model invariance of the target -/

/-- **Model invariance.** `SATLowerBound` is the same statement in every admissible polynomial-time
model of the repository, and it is equivalent to `P_TM ≠ NP_TM`. -/
theorem target_invariance (d r : ℕ) (hr : 1 ≤ r) (L κ β γ τ : ℝ) :
    (CrossingSAT.SATLowerBound ↔ SAT_dense ∉ P_WCC) ∧
    (CrossingSAT.SATLowerBound ↔ SAT_dense ∉ PartIIUniform.P_disc) ∧
    (CrossingSAT.SATLowerBound ↔ SAT_dense ∉ P_WCCD d) ∧
    (CrossingSAT.SATLowerBound ↔ SAT_dense ∉ P_WCCR r) ∧
    (CrossingSAT.SATLowerBound ↔ SAT_dense ∉ PhysicalTMEmbedding.P_ctrl L κ β γ τ) ∧
    (CrossingSAT.SATLowerBound ↔ P_TM ≠ NP_TM) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, CookLevin.Gen.satLowerBound_iff_P_ne_NP⟩
  · rw [P_WCC_eq_P_TM]; rfl
  · rw [PartIIUniform.P_disc_eq_P_TM]; rfl
  · rw [P_WCCD_eq_P_TM]; rfl
  · rw [P_WCCR_eq_P_TM hr]; rfl
  · rw [PhysicalTMEmbedding.P_ctrl_eq_P_TM]; rfl

/-- **Conservation does not restrict the class.** For every language in `P_TM` and all physical
constants with `L > 0`, a controlled cavity array decides it in polynomially many rounds whose
dynamics conserve mass and Hamiltonian. A conservation-constrained lower bound for `SAT_dense`
is therefore the same statement as `SATLowerBound`. -/
theorem conservation_constrained_iff (L κ β γ τ : ℝ) (hL : 0 < L) :
    CrossingSAT.SATLowerBound ↔
      ¬ ∃ (D : PhysicalTMEmbedding.CtrlDev) (p : Polynomial ℕ),
        D.Decides L κ β γ τ SAT_dense (fun n => p.eval n) := by
  constructor
  · rintro h ⟨D, p, hD⟩
    exact h ((PhysicalTMEmbedding.P_ctrl_eq_P_TM L κ β γ τ) ▸ ⟨D, p, hD⟩)
  · intro h hS
    obtain ⟨D, p, hD, -⟩ := ConservationCompatibility.conserving_realization L κ β γ τ hL hS
    exact h ⟨D, p, hD⟩

/-! ## 2. Sufficient transfers -/

/-- **Circuit transfer.** A superpolynomial circuit lower bound for some `NP_TM` language proves
`SATLowerBound`. -/
theorem transfer_circuit {Lang : Set (List Bool)} (hL : Lang ∈ NP_TM)
    (hc : Lang ∉ Circuits.Ppoly) : CrossingSAT.SATLowerBound :=
  CircuitCookLevin.satLowerBound_of_NP_not_Ppoly ⟨Lang, hL, hc⟩

/-- **Natural-property transfer.** A property useful against `P/poly` containing infinitely many
slices of `SAT_dense` proves `SATLowerBound`. -/
theorem transfer_natural {P : ∀ n, Set (NaturalProofs.BF n)} (hU : NaturalProofs.UsefulPpoly P)
    (hio : ∀ N, ∃ n ≥ N, NaturalProofs.slice SAT_dense n ∈ P n) : CrossingSAT.SATLowerBound :=
  NaturalProofs.satLowerBound_of_natural hU hio

/-! ## 3. When a lower-bound statement separates -/

/-- A statement about languages *separates* if every language satisfying it lies outside `P_TM`. -/
def Separating (Φ : Set (List Bool) → Prop) : Prop := ∀ Lang, Φ Lang → Lang ∉ P_TM

/-- A statement satisfied by some language of `P_TM` does not separate. -/
theorem not_separating_of_mem {Φ : Set (List Bool) → Prop} {L₀ : Set (List Bool)}
    (h₀ : L₀ ∈ P_TM) (hΦ : Φ L₀) : ¬ Separating Φ := fun h => h L₀ hΦ h₀

/-- The quadratic crossing-sequence bound: every single-tape decider within `T` satisfies
`(6n + 1)⌊(n − 1)/ℓ⌋ ≤ 2T(13n + 1)`, with `ℓ = ⌊log₂(|Λ × Dir| + 1)⌋ + 1`. -/
def QuadraticCrossing (Lang : Set (List Bool)) : Prop :=
  ∀ (M : TM) (T : ℕ → ℕ), M.Decides Lang T → ∀ n, 1 ≤ n →
    (6 * n + 1) * ((n - 1) / (Nat.log 2 (Fintype.card (M.Λ × Dir) + 1) + 1)) ≤ 2 * T (13 * n + 1)

/-- **The crossing-sequence method does not separate.** The verifier language `V_SAT ∈ P_TM`
satisfies the quadratic crossing bound. -/
theorem crossing_not_separating : ¬ Separating QuadraticCrossing :=
  not_separating_of_mem V_SAT_mem_P_TM fun _ _ hM _ hn =>
    VerifierCrossing.vsat_time_lower_bound_sq hM hn

/-! ## 4. The three barriers in one statement -/

/-- **Barriers.** (i) Relativization: for polynomially bounded deterministic and nondeterministic
query algorithms there are a separating oracle and a collapsing oracle. (ii) Natural proofs: an
exponentially secure keyed family with `n^e`-size circuits excludes every natural property useful
against `P/poly`. (iii) Algebrization: with fewer than `2ⁿ` queries to a multiquadratic extension,
no strategy decides whether a Boolean function has a `1`. -/
theorem barriers
    (p : ℕ → Polynomial ℕ) (D : ℕ → ℕ → Relativization.QStrat)
    (hD : ∀ i n, Relativization.Bounded ((p i).eval n) (D i n))
    (q : ℕ → Polynomial ℕ) (N : ℕ → List Bool → List Bool → Relativization.QStrat)
    (hN : ∀ i x w, Relativization.Bounded ((q i).eval x.length) (N i x w))
    {K : ℕ → Type} [∀ n, Fintype (K n)] (Fk : ∀ n, K n → NaturalProofs.BF n) (e : ℕ)
    (hFk : ∀ n k, NaturalProofs.HasSize (Fk n k) (n ^ e))
    {F : Type} [Field F] [DecidableEq F] {m : ℕ} :
    ((∃ B : Relativization.Oracle, ∀ i, ¬ ∀ n,
        ((D i n).run B = true ↔ n ∈ Relativization.Lang B)) ∧
      (∃ A : Relativization.Oracle, ∀ i x,
        ((Relativization.verify (Relativization.pad i x ((q i).eval x.length))).run A = true ↔
          ∃ w : List Bool, w.length ≤ (q i).eval x.length ∧ (N i x w).run A = true))) ∧
    (NaturalProofs.ExpSecure Fk →
      ¬ ∃ (P : ∀ n, Set (NaturalProofs.BF n)) (c d : ℕ),
        NaturalProofs.Natural P c d ∧ NaturalProofs.UsefulPpoly P) ∧
    (∀ S : LandscapeAccess.Strat (Fin m → F) F, S.cost (fun _ => 0) < 2 ^ m →
      ¬ ∀ (A : (Fin m → Bool) → Bool) (P : MvPolynomial (Fin m) F),
        Algebrization.MultiQuadratic P → Algebrization.Extends P A →
          (S.run (fun y => MvPolynomial.eval y P) = true ↔ ∃ z, A z = true)) :=
  ⟨Relativization.relativization_barrier p D hD q N hN,
    NaturalProofs.no_natural_SAT_proof Fk e hFk,
    fun S hS => Algebrization.no_algebraic_OR S hS⟩

end PVNP.LowerBoundFramework
