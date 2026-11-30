import PVNP.WCTSATDevice
import PVNP.NonconstructibleFamily
import PVNP.SpatialToroidalLocking
import PVNP.DiscreteCurvatureRail

/-!
# Turing computation embedded in a controlled frozen-PDE cavity array (#103, registry C8.4)

A **controlled cavity array** is a family of WCT cavities, one for each lattice site `i ∈ ℤ`. Each
cavity is the torus `T_L²` and carries the frozen equation
`i ψ_t = (Δ + κ)² ψ − β |ψ|² ψ + γ |ψ|⁴ ψ`. The evolution proceeds in rounds of physical duration
`τ`:

1. **Free flow.** Every cavity evolves for time `τ` under the frozen equation. Cavities hold
   zero-mode states, and the flow of a zero mode `mode L 0 c` is the exact solution
   `zeroMode L κ β γ c` (`WCTSATDevice.zeroMode_isSolution`). It preserves the mass `‖c‖²`
   (`WCTSATDevice.mass_zeroMode`).
2. **Control.** A controller measures the mass of each cavity and decodes the nearest of finitely
   many mass levels `emb(s)²`, separated by `δ > 0`. It applies one fixed local rule
   `rule : S → S → S → S` to the decoded symbols of each cavity and its two neighbours, and resets
   every cavity to the zero mode of the new symbol's amplitude.

The encoding of inputs is language-independent: input bits become amplitude levels through the
discrete machine's own input convention. The controller is a fixed finite table; it never
contains an answer. The evolution between controls is the frozen equation itself, separated from
the control.

Results:
* `ctrl_run`: after `k` rounds the array holds exactly the zero modes of the `k`-th configuration
  of the discrete WCC run (`WCC.run`).
* `round_isSolution`: within every round, every cavity follows an exact solution of the frozen
  equation.
* `ctrl_run_noisy`, `out_noisy`: decoding is exact under adversarial measurement errors below
  `δ/2` in every round and at the readout, at a precision independent of the input length.
* `P_ctrl_eq_P_TM`: the languages decided in polynomially many rounds by controlled cavity arrays
  are exactly `P_TM`. Both directions are explicit.
* `resources`: every resource is charged. In round `k` on an input of length `n`:
  - the controller makes `ctrlCost n k = n + 2k + 3` table lookups, and a controller that makes only
    these lookups produces the run (`roundW_ctrl`, `card_window`);
  - the total mass is at most `(n + 2k + 1) K²` (`mass_window_le`);
  - each free flow conserves its cavity's energy (`ham_zeroMode`), and the total absolute energy is
    at most `(n + 2k + 1) Emax` (`energy_window_le`);
  - the curvature budget of every free flow is `0` (`WCTSATDevice.budget_zeroMode`);
  - the physical time is `kτ`, and the readout precision is `δ/2`.

  Cavities outside the light cone hold mass and energy `0` (`mass_outside`, `ham_outside`).

Scope: the free flow acts as memory (it preserves the mass of every zero mode), and the logic is
carried by the local controller. An embedding in which the uncontrolled flow performs the logic is
not claimed here. Correct SAT readout additionally needs a machine deciding SAT, which this module
does not construct.
-/

namespace PVNP.PhysicalTMEmbedding

open PVNP.Torus PVNP.WCTSATDevice PVNP.Discrete

/-! ### Mass levels and decoding -/

variable (A : WCC)

/-- An amplitude assignment for the cell symbols, with mass levels separated by `δ > 0`. -/
structure Levels where
  emb : A.S → ℝ
  δ : ℝ
  hδ : 0 < δ
  hsep : ∀ s s', s ≠ s' → δ ≤ |emb s ^ 2 - emb s' ^ 2|

variable {A}

/-- Nearest-level decoding of a measured mass. -/
noncomputable def Levels.dec (E : Levels A) (m : ℝ) : A.S := by
  classical
  exact if h : ∃ s, |m - E.emb s ^ 2| < E.δ / 2 then h.choose else A.blank

/-- **Robust decoding.** A measured mass within `δ/2` of a level decodes to that level's symbol. -/
theorem Levels.dec_of_near (E : Levels A) {m : ℝ} {s : A.S} (hm : |m - E.emb s ^ 2| < E.δ / 2) :
    E.dec m = s := by
  classical
  have hex : ∃ s, |m - E.emb s ^ 2| < E.δ / 2 := ⟨s, hm⟩
  unfold Levels.dec
  rw [dif_pos hex]
  by_contra hne
  have h1 := hex.choose_spec
  have h2 := E.hsep _ _ hne
  have : |E.emb hex.choose ^ 2 - E.emb s ^ 2| < E.δ := by
    calc |E.emb hex.choose ^ 2 - E.emb s ^ 2|
        = |(m - E.emb s ^ 2) - (m - E.emb hex.choose ^ 2)| := by ring_nf
      _ ≤ |m - E.emb s ^ 2| + |m - E.emb hex.choose ^ 2| := abs_sub _ _
      _ < E.δ / 2 + E.δ / 2 := add_lt_add hm h1
      _ = E.δ := by ring
  linarith

theorem Levels.dec_level (E : Levels A) (s : A.S) : E.dec (E.emb s ^ 2) = s :=
  E.dec_of_near (by simp [E.hδ])

/-! ### The controlled evolution -/

variable (L κ β γ τ : ℝ)

/-- One round. Every cavity, holding the zero mode of amplitude `a i`, flows for time `τ`. Its mass
is measured with error `e i` and decoded, and the controller applies the local rule. -/
noncomputable def round (E : Levels A) (e : ℤ → ℝ) (a : ℤ → ℂ) : ℤ → ℂ := fun i =>
  let d : ℤ → A.S := fun j => E.dec (mass L (zeroMode L κ β γ (a j) τ) + e j)
  (E.emb (A.rule (d (i - 1)) (d i) (d (i + 1))) : ℂ)

/-- The amplitudes of a configuration. -/
def amp (E : Levels A) (c : ℤ → A.S) : ℤ → ℂ := fun i => (E.emb (c i) : ℂ)

/-- The controlled run with measurement errors `noise k` in round `k`. -/
noncomputable def ctrlNoisy (E : Levels A) (noise : ℕ → ℤ → ℝ) (x : List Bool) : ℕ → ℤ → ℂ
  | 0 => amp E (A.init x)
  | k + 1 => round L κ β γ τ E (noise k) (ctrlNoisy E noise x k)

/-- The controlled run with exact measurements. -/
noncomputable def ctrl (E : Levels A) (x : List Bool) : ℕ → ℤ → ℂ :=
  ctrlNoisy L κ β γ τ E (fun _ _ => 0) x

/-- One round maps the amplitudes of a configuration to the amplitudes of its successor, under
measurement errors below `δ/2`. -/
theorem round_amp (E : Levels A) {e : ℤ → ℝ} (he : ∀ j, |e j| < E.δ / 2) (c : ℤ → A.S) :
    round L κ β γ τ E e (amp E c) = amp E (A.step c) := by
  funext i
  have hd : ∀ j, E.dec (mass L (zeroMode L κ β γ ((E.emb (c j) : ℝ) : ℂ) τ) + e j) = c j := by
    intro j
    apply E.dec_of_near
    rw [mass_zeroMode, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simpa using he j
  simp only [round, amp, hd, WCC.step]

/-- **Noisy runs equal the discrete run.** Under measurement errors below `δ/2` in every round, the
array holds exactly the amplitudes of the `k`-th configuration of the discrete WCC run. -/
theorem ctrl_run_noisy (E : Levels A) (noise : ℕ → ℤ → ℝ) (hn : ∀ k j, |noise k j| < E.δ / 2)
    (x : List Bool) (k : ℕ) :
    ctrlNoisy L κ β γ τ E noise x k = amp E (A.run (A.init x) k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ctrlNoisy, ih, round_amp L κ β γ τ E (hn k), WCC.run_succ]

/-- **The controlled run is the discrete run.** -/
theorem ctrl_run (E : Levels A) (x : List Bool) (k : ℕ) :
    ctrl L κ β γ τ E x k = amp E (A.run (A.init x) k) :=
  ctrl_run_noisy L κ β γ τ E _ (fun _ _ => by simp [E.hδ]) x k

/-- **Every round is the frozen equation.** Within round `k`, cavity `i` follows the exact solution
of the frozen equation that starts at the zero mode it holds. -/
theorem round_isSolution (hL : 0 < L) (E : Levels A) (x : List Bool) (k : ℕ) (i : ℤ) :
    IsSolution L κ β γ (zeroMode L κ β γ (ctrl L κ β γ τ E x k i)) ∧
      zeroMode L κ β γ (ctrl L κ β γ τ E x k i) 0 =
        mode L 0 (E.emb (A.run (A.init x) k i)) := by
  refine ⟨zeroMode_isSolution hL _, ?_⟩
  rw [NonconstructibleFamily.zeroMode_zero, ctrl_run]
  rfl

/-! ### Readout and decisions -/

/-- The readout after round `k`: decode the measured masses and apply the machine's output
convention to the decoded configuration. -/
noncomputable def out (E : Levels A) (x : List Bool) (k : ℕ) : Option Bool :=
  A.outCfg fun i => E.dec (mass L (zeroMode L κ β γ (ctrl L κ β γ τ E x k i) τ))

theorem out_eq (E : Levels A) (x : List Bool) (k : ℕ) :
    out L κ β γ τ E x k = A.out x k := by
  unfold out WCC.out
  congr 1
  funext i
  rw [ctrl_run, amp, mass_zeroMode, Complex.norm_real, Real.norm_eq_abs, sq_abs, E.dec_level]

/-- **Robust readout.** Under measurement errors below `δ/2` in every round and at the readout, the
decoded output after round `k` is the machine's output. -/
theorem out_noisy (E : Levels A) (noise : ℕ → ℤ → ℝ) (hn : ∀ k j, |noise k j| < E.δ / 2)
    (e : ℤ → ℝ) (he : ∀ j, |e j| < E.δ / 2) (x : List Bool) (k : ℕ) :
    A.outCfg (fun i =>
        E.dec (mass L (zeroMode L κ β γ (ctrlNoisy L κ β γ τ E noise x k i) τ) + e i)) =
      A.out x k := by
  unfold WCC.out
  congr 1
  funext i
  rw [ctrl_run_noisy L κ β γ τ E noise hn, amp]
  apply E.dec_of_near
  rw [mass_zeroMode, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simpa using he i

/-- A controlled cavity array: a local rule (the discrete machine) with separated mass levels. -/
structure CtrlDev where
  A : WCC
  E : Levels A

/-- The array `D` decides `Lang` within `T(n)` rounds. -/
def CtrlDev.Decides (D : CtrlDev) (Lang : Set (List Bool)) (T : ℕ → ℕ) : Prop :=
  ∀ x : List Bool, DecidesAt (out L κ β γ τ D.E x) (T x.length) x Lang

/-- Languages decided in polynomially many rounds by controlled cavity arrays. -/
def P_ctrl : Set (Set (List Bool)) :=
  {Lang | ∃ (D : CtrlDev) (p : Polynomial ℕ), D.Decides L κ β γ τ Lang (fun n => p.eval n)}

/-- The standard levels: the blank has amplitude `0`, the `j`-th other symbol amplitude `j + 1`. -/
noncomputable def stdLevels (A : WCC) : Levels A where
  emb := fun s => if s = A.blank then 0 else ((Fintype.equivFin A.S s : ℕ) : ℝ) + 1
  δ := 1
  hδ := one_pos
  hsep := by
    intro s s' hne
    have key : ∀ a b : ℕ, a ≠ b → (1 : ℝ) ≤ |(a : ℝ) ^ 2 - (b : ℝ) ^ 2| := by
      intro a b hab
      rcases Nat.lt_or_gt_of_ne hab with h | h
      · have : a ^ 2 < b ^ 2 := Nat.pow_lt_pow_left h (by norm_num)
        have h' : (a : ℝ) ^ 2 + 1 ≤ (b : ℝ) ^ 2 := by exact_mod_cast this
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      · have : b ^ 2 < a ^ 2 := Nat.pow_lt_pow_left h (by norm_num)
        have h' : (b : ℝ) ^ 2 + 1 ≤ (a : ℝ) ^ 2 := by exact_mod_cast this
        rw [abs_of_nonneg (by linarith)]
        linarith
    have hidx : ∀ t : A.S, t ≠ A.blank →
        ((Fintype.equivFin A.S t : ℕ) : ℝ) + 1 = (((Fintype.equivFin A.S t : ℕ) + 1 : ℕ) : ℝ) := by
      intro t _; push_cast; ring
    by_cases hs : s = A.blank <;> by_cases hs' : s' = A.blank
    · exact absurd (hs.trans hs'.symm) hne
    · simp only [hs, hs', if_true, if_false]
      rw [hidx s' hs', show ((0 : ℝ)) = ((0 : ℕ) : ℝ) by simp]
      exact key _ _ (by omega)
    · simp only [hs, hs', if_true, if_false]
      rw [hidx s hs, show ((0 : ℝ)) = ((0 : ℕ) : ℝ) by simp]
      exact key _ _ (by omega)
    · simp only [hs, hs', if_false]
      rw [hidx s hs, hidx s' hs']
      apply key
      intro h
      apply hne
      apply (Fintype.equivFin A.S).injective
      exact Fin.ext (by omega)

/-- **Controlled cavity arrays decide exactly `P_TM`.** `P_TM ⊆ P_ctrl` embeds any polynomial-time
machine through `P_WCC_eq_P_TM` with the standard levels. `P_ctrl ⊆ P_TM` holds because the
readout of every array equals the output of its discrete machine (`out_eq`). -/
theorem P_ctrl_eq_P_TM : P_ctrl L κ β γ τ = P_TM := by
  rw [← P_WCC_eq_P_TM]
  ext Lang
  constructor
  · rintro ⟨D, p, h⟩
    refine ⟨D.A, p, fun x => ?_⟩
    have hx := h x
    unfold CtrlDev.Decides at hx
    simpa only [show out L κ β γ τ D.E x = D.A.out x from funext (out_eq L κ β γ τ D.E x)] using hx
  · rintro ⟨A, p, h⟩
    refine ⟨⟨A, stdLevels A⟩, p, fun x => ?_⟩
    show DecidesAt (out L κ β γ τ (stdLevels A) x) _ x Lang
    rw [show out L κ β γ τ (stdLevels A) x = A.out x from funext (out_eq L κ β γ τ _ x)]
    exact h x

/-! ### Resources -/

/-- Outside the light cone every cavity holds the blank's zero mode, which has mass `0` under the
standard levels. -/
theorem mass_outside (A : WCC) (x : List Bool) (k : ℕ) (i : ℤ)
    (hi : i < -(k : ℤ) ∨ (x.length : ℤ) + k < i) :
    mass L (mode L 0 (ctrl L κ β γ τ (stdLevels A) x k i)) = 0 := by
  rw [mass_mode, ctrl_run, amp, A.run_blank_outside x k i hi]
  simp [stdLevels]

/-- The largest amplitude of the standard levels. -/
noncomputable def Kmax (A : WCC) : ℝ := (Fintype.card A.S : ℝ)

theorem amp_le (A : WCC) (s : A.S) : |(stdLevels A).emb s| ≤ Kmax A := by
  unfold Kmax stdLevels
  dsimp only
  split_ifs
  · simp
  · rw [abs_of_nonneg (by positivity)]
    have := (Fintype.equivFin A.S s).isLt
    have h : ((Fintype.equivFin A.S s : ℕ) : ℝ) + 1 ≤ (Fintype.card A.S : ℝ) := by
      exact_mod_cast this
    exact h

/-- The light cone `[−k, n + k]` has `n + 2k + 1` cavities. -/
theorem card_cone (n k : ℕ) :
    ((Finset.Icc (-(k : ℤ)) ((n : ℤ) + k)).card : ℝ) = (n : ℝ) + 2 * k + 1 := by
  rw [Int.card_Icc]
  have h := Int.toNat_of_nonneg (show 0 ≤ (n : ℤ) + k + 1 - -(k : ℤ) by omega)
  rw [← Int.cast_natCast, h]
  push_cast
  ring

/-- **Total mass is polynomial.** At round `k` on an input of length `n`, the cavities of the light
cone `[−k, n + k]` hold total mass at most `(n + 2k + 1) K²`, and all others hold mass `0`. -/
theorem mass_window_le (A : WCC) (x : List Bool) (k : ℕ) :
    ∑ i ∈ Finset.Icc (-(k : ℤ)) ((x.length : ℤ) + k),
        mass L (mode L 0 (ctrl L κ β γ τ (stdLevels A) x k i)) ≤
      ((x.length : ℝ) + 2 * k + 1) * Kmax A ^ 2 := by
  have hterm : ∀ i, mass L (mode L 0 (ctrl L κ β γ τ (stdLevels A) x k i)) ≤ Kmax A ^ 2 := by
    intro i
    rw [mass_mode, ctrl_run, amp, Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (amp_le A _) 2
  calc ∑ i ∈ Finset.Icc (-(k : ℤ)) ((x.length : ℤ) + k),
        mass L (mode L 0 (ctrl L κ β γ τ (stdLevels A) x k i))
      ≤ ∑ _i ∈ Finset.Icc (-(k : ℤ)) ((x.length : ℤ) + k), Kmax A ^ 2 :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = ((x.length : ℝ) + 2 * k + 1) * Kmax A ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, card_cone]

/-- **The free flow conserves each cavity's energy.** A cavity holding amplitude `c` has the
Hamiltonian `hstar(‖c‖²)` at every time (`SpatialLocking.ham_mode`). -/
theorem ham_zeroMode (hL : 0 < L) (c : ℂ) (t : ℝ) :
    ham L κ β γ (zeroMode L κ β γ c t) = SpatialLocking.hstar L κ β γ (‖c‖ ^ 2) := by
  rw [zeroMode, SpatialLocking.ham_mode hL, norm_amp]

/-- Outside the light cone every cavity holds energy `0` under the standard levels. -/
theorem ham_outside (hL : 0 < L) (A : WCC) (x : List Bool) (k : ℕ) (i : ℤ) (t : ℝ)
    (hi : i < -(k : ℤ) ∨ (x.length : ℤ) + k < i) :
    ham L κ β γ (zeroMode L κ β γ (ctrl L κ β γ τ (stdLevels A) x k i) t) = 0 := by
  rw [ham_zeroMode L κ β γ hL, ctrl_run, amp, A.run_blank_outside x k i hi]
  simp [stdLevels, SpatialLocking.hstar]

/-- The energy scale of the standard levels: the sum of the absolute level energies. It depends on
the machine and the equation's coefficients, not on the input. -/
noncomputable def Emax (A : WCC) : ℝ :=
  ∑ s, |SpatialLocking.hstar L κ β γ ((stdLevels A).emb s ^ 2)|

theorem ham_cell_le (hL : 0 < L) (A : WCC) (x : List Bool) (k : ℕ) (i : ℤ) (t : ℝ) :
    |ham L κ β γ (zeroMode L κ β γ (ctrl L κ β γ τ (stdLevels A) x k i) t)| ≤ Emax L κ β γ A := by
  rw [ham_zeroMode L κ β γ hL, ctrl_run, amp, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact Finset.single_le_sum
    (f := fun s => |SpatialLocking.hstar L κ β γ ((stdLevels A).emb s ^ 2)|)
    (fun s _ => abs_nonneg _) (Finset.mem_univ _)

/-- **Total energy is polynomial.** At every time of round `k`, the cavities of the light cone hold
total absolute energy at most `(n + 2k + 1) Emax`, and all others hold energy `0`. -/
theorem energy_window_le (hL : 0 < L) (A : WCC) (x : List Bool) (k : ℕ) (t : ℝ) :
    ∑ i ∈ Finset.Icc (-(k : ℤ)) ((x.length : ℤ) + k),
        |ham L κ β γ (zeroMode L κ β γ (ctrl L κ β γ τ (stdLevels A) x k i) t)| ≤
      ((x.length : ℝ) + 2 * k + 1) * Emax L κ β γ A := by
  calc ∑ i ∈ Finset.Icc (-(k : ℤ)) ((x.length : ℤ) + k),
        |ham L κ β γ (zeroMode L κ β γ (ctrl L κ β γ τ (stdLevels A) x k i) t)|
      ≤ ∑ _i ∈ Finset.Icc (-(k : ℤ)) ((x.length : ℤ) + k), Emax L κ β γ A :=
        Finset.sum_le_sum fun i _ => ham_cell_le L κ β γ τ hL A x k i t
    _ = ((x.length : ℝ) + 2 * k + 1) * Emax L κ β γ A := by
        rw [Finset.sum_const, nsmul_eq_mul, card_cone]

/-- The cavities `[−k−1, n+k+1]` that the controller looks up in round `k`. -/
def window (n k : ℕ) : Finset ℤ := Finset.Icc (-(k : ℤ) - 1) ((n : ℤ) + k + 1)

/-- The controller's table lookups in round `k` on an input of length `n`. -/
def ctrlCost (n k : ℕ) : ℕ := n + 2 * k + 3

theorem card_window (n k : ℕ) : (window n k).card = ctrlCost n k := by
  rw [window, Int.card_Icc, ctrlCost]
  omega

/-- The windowed controller of round `k`: it looks up only the cavities of `window n k`, and sets
every other cavity to the blank's amplitude without a lookup. -/
noncomputable def roundW (E : Levels A) (n k : ℕ) (a : ℤ → ℂ) : ℤ → ℂ := fun i =>
  if i ∈ window n k then round L κ β γ τ E (fun _ => 0) a i else (E.emb A.blank : ℂ)

/-- **The controller cost is exact.** The windowed controller, which makes `ctrlCost n k` table
lookups in round `k` (`card_window`), produces the controlled run. -/
theorem roundW_ctrl (E : Levels A) (x : List Bool) (k : ℕ) :
    roundW L κ β γ τ E x.length k (ctrl L κ β γ τ E x k) = ctrl L κ β γ τ E x (k + 1) := by
  funext i
  unfold roundW
  split_ifs with hi
  · rfl
  · rw [ctrl_run, amp, A.run_blank_outside x (k + 1) i ?_]
    simp only [window, Finset.mem_Icc, not_and_or, not_le] at hi
    push_cast
    omega

/-- **Resources within a time bound.** Let the standard array run for `T` rounds.
* The windowed controller produces the run, with at most `T (n + 2T + 3)` table lookups in all.
* At every round `k ≤ T`, the total mass is at most `(n + 2T + 1) K²`, and the total absolute
  energy is at most `(n + 2T + 1) Emax`.
* Every free flow has curvature budget `0`.
* The readout precision is `δ/2 = 1/2`, independent of `n`. -/
theorem resources_time (hL : 0 < L) (A : WCC) (T : ℕ) (x : List Bool) :
    (∀ k, roundW L κ β γ τ (stdLevels A) x.length k (ctrl L κ β γ τ (stdLevels A) x k) =
        ctrl L κ β γ τ (stdLevels A) x (k + 1)) ∧
      (∑ k ∈ Finset.range T, (window x.length k).card) ≤ T * (x.length + 2 * T + 3) ∧
      (∀ k ≤ T, ∑ i ∈ Finset.Icc (-(k : ℤ)) ((x.length : ℤ) + k),
        mass L (mode L 0 (ctrl L κ β γ τ (stdLevels A) x k i)) ≤
          ((x.length : ℝ) + 2 * (T : ℕ) + 1) * Kmax A ^ 2) ∧
      (∀ k ≤ T, ∀ t, ∑ i ∈ Finset.Icc (-(k : ℤ)) ((x.length : ℤ) + k),
        |ham L κ β γ (zeroMode L κ β γ (ctrl L κ β γ τ (stdLevels A) x k i) t)| ≤
          ((x.length : ℝ) + 2 * (T : ℕ) + 1) * Emax L κ β γ A) ∧
      (∀ k i, (∫ t in (0 : ℝ)..τ,
        ‖Dc L (zeroMode L κ β γ (ctrl L κ β γ τ (stdLevels A) x k i) t)‖ ^ 2) = 0) ∧
      (stdLevels A).δ / 2 = 1 / 2 := by
  refine ⟨fun k => roundW_ctrl L κ β γ τ _ x k, ?_, fun k hk => ?_, fun k hk t => ?_,
    fun k i => budget_zeroMode L κ β γ _ τ, by simp [stdLevels]⟩
  · calc ∑ k ∈ Finset.range T, (window x.length k).card
        ≤ ∑ _k ∈ Finset.range T, (x.length + 2 * T + 3) :=
          Finset.sum_le_sum fun k hk => by
            rw [card_window, ctrlCost]
            have := Finset.mem_range.mp hk
            omega
      _ = T * (x.length + 2 * T + 3) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  · refine (mass_window_le L κ β γ τ A x k).trans ?_
    have hk' : (k : ℝ) ≤ (T : ℕ) := by exact_mod_cast hk
    have hK : 0 ≤ Kmax A ^ 2 := sq_nonneg _
    nlinarith
  · refine (energy_window_le L κ β γ τ hL A x k t).trans ?_
    have hk' : (k : ℝ) ≤ (T : ℕ) := by exact_mod_cast hk
    have hE : 0 ≤ Emax L κ β γ A := Finset.sum_nonneg fun s _ => abs_nonneg _
    nlinarith

/-- **Polynomial resources.** If `A` decides `Lang` in time `p`, then the standard array decides
`Lang` within `p(n)` rounds and physical time `p(n) τ`. The windowed controller produces the run and
makes at most `p(n) (n + 2p(n) + 3)` table lookups in all. At every round the total mass is at most
`(n + 2p(n) + 1) K²` and the total absolute energy at most `(n + 2p(n) + 1) Emax`. Every free flow
has curvature budget `0`, and the readout precision `δ/2 = 1/2` does not depend on `n`. -/
theorem resources (hL : 0 < L) (A : WCC) (p : Polynomial ℕ) (x : List Bool) :
    (∀ k, roundW L κ β γ τ (stdLevels A) x.length k (ctrl L κ β γ τ (stdLevels A) x k) =
        ctrl L κ β γ τ (stdLevels A) x (k + 1)) ∧
      (∑ k ∈ Finset.range (p.eval x.length), (window x.length k).card) ≤
        p.eval x.length * (x.length + 2 * p.eval x.length + 3) ∧
      (∀ k ≤ p.eval x.length, ∑ i ∈ Finset.Icc (-(k : ℤ)) ((x.length : ℤ) + k),
        mass L (mode L 0 (ctrl L κ β γ τ (stdLevels A) x k i)) ≤
          ((x.length : ℝ) + 2 * (p.eval x.length : ℕ) + 1) * Kmax A ^ 2) ∧
      (∀ k ≤ p.eval x.length, ∀ t, ∑ i ∈ Finset.Icc (-(k : ℤ)) ((x.length : ℤ) + k),
        |ham L κ β γ (zeroMode L κ β γ (ctrl L κ β γ τ (stdLevels A) x k i) t)| ≤
          ((x.length : ℝ) + 2 * (p.eval x.length : ℕ) + 1) * Emax L κ β γ A) ∧
      (∀ k i, (∫ t in (0 : ℝ)..τ,
        ‖Dc L (zeroMode L κ β γ (ctrl L κ β γ τ (stdLevels A) x k i) t)‖ ^ 2) = 0) ∧
      (stdLevels A).δ / 2 = 1 / 2 :=
  resources_time L κ β γ τ hL A (p.eval x.length) x

end PVNP.PhysicalTMEmbedding
