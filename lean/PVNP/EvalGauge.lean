import PVNP.EvalChoose

/-!
# The phase symmetry of restricted devices (registry C8)

The frozen equation `i ψ_t = (Δ + κ)² ψ − β |ψ|² ψ + γ |ψ|⁴ ψ` is invariant under `ψ ↦ c ψ` for
every unit complex number `c` (`isSolution_unit`), and the detector `Jdet = ∫ χ |ψ|²` only sees
`|ψ|` (`Jdet_unit`). So no device separates two inputs of the same length whose encoded data
differ by a unit phase (`decides_gauge`).

The encoder of `RDev` stores the even input words in real parts and the odd words in imaginary
parts. The inputs `1 0^w` and `0^w 1` (with `w` the word width) therefore give the data `a` and
`I • a` (`u0_gy`). The words whose first bit is `1` form a language that one register primitive
decides (`firstBit_mem_P_TM`). No restricted device decides it (`not_decides_firstBit`), so
`P_TM ⊄ {Lang | ∃ D : RDev, D.Decides Lang}`. With `restricted_subset_P_TM`, the device class is
a strict subclass of `P_TM` (`restricted_ssubset_P_TM`).

This is a property of the class as defined: the exact device structure, encoder, equation and
detector of `EvalBudget`. It is not an inference from a failed simulation. Neither the equation
nor the admissibility conditions are changed here.
-/

namespace PVNP.Discrete.SweepReg.Ev

open PVNP.Eval PVNP.Discrete PVNP.Discrete.SweepArith PVNP.Discrete.SweepReg
open PVNP.Torus
open Complex (I)

/-! ### Gauge covariance of the equation and phase-blindness of the detector -/

/-- The nonlinearity commutes with unit phases. -/
theorem fnl_unit (β γ : ℝ) {c : ℂ} (hc : ‖c‖ = 1) (z : ℂ) :
    fnl β γ (c * z) = c * fnl β γ z := by
  rw [fnl_eq, fnl_eq, norm_mul, hc, one_mul]
  ring

/-- Fourier coefficients commute with constant factors. -/
theorem fc_const_mul (L : ℝ) (c : ℂ) (f : ℝ × ℝ → ℂ) (k : Z2) :
    fc L (fun x => c * f x) k = c * fc L f k := by
  unfold fc
  simp_rw [mul_assoc]
  rw [MeasureTheory.integral_const_mul]
  ring

/-- **Gauge covariance**: a unit phase times a solution is a solution. -/
theorem isSolution_unit {L κ β γ : ℝ} {u : ℝ → ℓ2} (hu : IsSolution L κ β γ u) {c : ℂ}
    (hc : ‖c‖ = 1) : IsSolution L κ β γ (fun t => c • u t) := by
  obtain ⟨hcont, hder⟩ := hu
  refine ⟨hcont.const_smul c, fun t k => ?_⟩
  have e : (fun x => fnl β γ (field L (co L (c • u t)) x)) =
      fun x => c * fnl β γ (field L (co L (u t)) x) := by
    funext x
    rw [co_smul, field_smul, fnl_unit β γ hc]
  show HasDerivAt (fun s => co L (c • u s) k)
    (-I * ((om L κ k : ℂ) * co L (c • u t) k +
      fc L (fun x => fnl β γ (field L (co L (c • u t)) x)) k)) t
  rw [e, fc_const_mul]
  simp only [co_smul, Pi.smul_apply, smul_eq_mul]
  convert (hder t k).const_mul c using 1
  ring

/-- **The detector is phase-blind.** -/
theorem Jdet_unit (L : ℝ) (χ v : ℓ2) {c : ℂ} (hc : ‖c‖ = 1) :
    Jdet L χ (c • v) = Jdet L χ v := by
  unfold Jdet
  simp only [co_smul, field_smul, norm_mul, hc, one_mul]

/-- The box datum is linear in its coefficients. -/
theorem mkB_smul (L : ℝ) (R : ℕ) (c : ℂ) (a : Z2 → ℂ) :
    mkB L R (c • a) = c • mkB L R a := by
  unfold mkB
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← lp.single_smul]
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-! ### No device separates gauge-equivalent data -/

/-- **No restricted device separates two inputs of the same length whose encoded data differ by a
unit phase.** The solution from the first datum is the global solution of `global_wellposed`;
its phase-rotated copy is a solution from the second datum with the same detector value, and the
margin `mg > 0` forbids opposite verdicts. -/
theorem decides_gauge (D : RDev) {Lang : Set (List Bool)} (hD : D.Decides Lang)
    {x y : List Bool} (hl : x.length = y.length) {c : ℂ} (hc : ‖c‖ = 1)
    (hxy : D.u0 y = c • D.u0 x) : x ∈ Lang ↔ y ∈ Lang := by
  obtain ⟨u, ⟨hu0, hu⟩, -⟩ := global_wellposed (κ := D.κ) (β := D.β) D.L_pos D.γ_pos (D.u0 x)
  have hv0 : (fun t => c • u t) 0 = D.u0 y := by
    simp only [hu0, hxy]
  have hx := hD x u hu0 hu
  have hy := hD y (fun t => c • u t) hv0 (isSolution_unit hu hc)
  simp only [Jdet_unit _ _ _ hc, ← hl] at hy
  have hm := D.mg_pos x.length
  constructor
  · intro hxL
    by_contra hyL
    linarith [hx.1 hxL, hy.2 hyL]
  · intro hyL
    by_contra hxL
    linarith [hy.1 hyL, hx.2 hxL]

/-! ### The two inputs `1 0^w` and `0^w 1` -/

/-- The input `1 0^w`. -/
def gx (w : ℕ) : List Bool := true :: List.replicate w false

/-- The input `0^w 1`. -/
def gy (w : ℕ) : List Bool := List.replicate w false ++ [true]

theorem length_gx_gy (w : ℕ) : (gx w).length = (gy w).length := by
  simp [gx, gy]

theorem val_replicate_false (n : ℕ) : val (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, val, ih]

theorem val_gx (w : ℕ) : val (gx w) = 1 := by
  simp [gx, val, val_replicate_false]

theorem val_gy (w : ℕ) : val (gy w) = 2 ^ w := by
  simp [gy, val_append, val_replicate_false, val]

/-- The words of `1 0^w`: the word `0` is `1`, all others vanish. -/
theorem word_gx (D : RDev) (i : ℕ) : D.word (gx D.w) i = if i = 0 then 1 else 0 := by
  have hw := D.hw
  unfold RDev.word
  rw [val_gx]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [Nat.mod_eq_of_lt (Nat.one_lt_two_pow hw.ne')]
  · rw [if_neg hi.ne', Nat.div_eq_of_lt (Nat.one_lt_two_pow (Nat.mul_pos hi hw).ne'),
      Nat.zero_mod]

/-- The words of `0^w 1`: the word `1` is `1`, all others vanish. -/
theorem word_gy (D : RDev) (i : ℕ) : D.word (gy D.w) i = if i = 1 then 1 else 0 := by
  have hw := D.hw
  unfold RDev.word
  rw [val_gy]
  rcases i with _ | _ | i
  · simp
  · simp [Nat.div_self (Nat.two_pow_pos D.w), Nat.mod_eq_of_lt (Nat.one_lt_two_pow hw.ne')]
  · have hlt : D.w < (i + 1 + 1) * D.w :=
      calc D.w < 2 * D.w := by omega
        _ ≤ (i + 1 + 1) * D.w := Nat.mul_le_mul_right _ (by omega)
    rw [if_neg (by omega), Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hlt),
      Nat.zero_mod]

/-- The encoder sends `0^w 1` to `I` times the datum of `1 0^w`, mode by mode. -/
theorem dat_gy (D : RDev) : D.dat (gy D.w) = I • D.dat (gx D.w) := by
  funext k
  simp only [RDev.dat, ← length_gx_gy, word_gx, word_gy, Pi.smul_apply, smul_eq_mul]
  rcases Nat.eq_zero_or_pos (RDev.idx (D.R0 (gx D.w).length) k) with hj | hj
  · simp only [hj]
    simp
    ring
  · have h1 : 2 * RDev.idx (D.R0 (gx D.w).length) k ≠ 1 := by omega
    have h3 : 2 * RDev.idx (D.R0 (gx D.w).length) k ≠ 0 := by omega
    simp [h1, h3]

/-- **The encoded data of `0^w 1` and `1 0^w` differ by the phase `I`.** -/
theorem u0_gy (D : RDev) : D.u0 (gy D.w) = I • D.u0 (gx D.w) := by
  unfold RDev.u0
  rw [← length_gx_gy, dat_gy, mkB_smul]

/-! ### The first-bit language -/

/-- The words whose first bit is `1`. -/
def firstBit : Set (List Bool) := {x | x.head? = some true}

theorem val_mod_two_iff (x : List Bool) : val x % 2 = 1 ↔ x ∈ firstBit := by
  cases x with
  | nil => simp [firstBit, val]
  | cons b l => cases b <;> simp [firstBit, val, Nat.add_mod]

/-- **The first-bit language is in `P_TM`**: one primitive spreads the parity of the input
register over an output register, at cost `2n + 2`. -/
theorem firstBit_mem_P_TM : firstBit ∈ P_TM := by
  refine mem_P_TM_of_run (K := 2) (.prim (.spread 1 0)) 1 firstBit
    (4 * Polynomial.X + 6) fun x => ⟨_, _, Run.prim _ _, ?_, ?_⟩
  · rw [Prim.cost_of _ (by simp), Prim.apply_length_of _ (by simp)]
    simp
    omega
  · have e0 : rv (x.map (rlift (K := 2))) 0 = val x := by
      rw [rv_input]
      rfl
    rw [spread_rv, Function.update_self, e0, List.length_map, ← val_mod_two_iff]
    have hlt := val_lt x
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => by omega⟩
    · simp [h]

/-! ### Strict inclusion -/

/-- **No restricted device decides the first-bit language.** The inputs `1 0^w` and `0^w 1` have
the same length and data differing by the phase `I`, but only the first is in the language. -/
theorem not_decides_firstBit (D : RDev) : ¬ D.Decides firstBit := by
  intro hD
  have hw := D.hw
  have hx : gx D.w ∈ firstBit := rfl
  have hy : gy D.w ∉ firstBit := by
    obtain ⟨w', hw'⟩ : ∃ w', D.w = w' + 1 := ⟨D.w - 1, by omega⟩
    simp [firstBit, gy, hw', List.replicate_succ]
  exact hy ((decides_gauge D hD (length_gx_gy D.w) Complex.norm_I (u0_gy D)).mp hx)

/-- **Registry C8 fails for the restricted device class**: a language of `P_TM` (first-bit
extraction) is decided by no `RDev`. -/
theorem not_P_TM_subset_restricted : ¬ P_TM ⊆ {Lang | ∃ D : RDev, D.Decides Lang} := by
  intro h
  obtain ⟨D, hD⟩ := h firstBit_mem_P_TM
  exact not_decides_firstBit D hD

/-- **The restricted device class is a strict subclass of `P_TM`.** -/
theorem restricted_ssubset_P_TM : {Lang | ∃ D : RDev, D.Decides Lang} ⊂ P_TM :=
  ⟨restricted_subset_P_TM, not_P_TM_subset_restricted⟩

/-! ### The class is not empty

So the strict inclusion does not compare an empty class with `P_TM`. -/

/-- A device with zero detector, threshold `−1/L` and margin `1/L`. -/
def Dacc : RDev where
  ln := 1
  ld := 1
  kn := 0
  kd := 1
  bn := 0
  bd := 1
  gn := 1
  gd := 1
  Rh := 0
  H := fun _ => 0
  Ah := 1
  θn := -1
  θd := 1
  md := 1
  mc := 0
  me := 0
  tn := 1
  td := 1
  te := 0
  r0 := 0
  e0 := 0
  w := 1
  hln := one_pos
  hld := one_pos
  hkd := one_pos
  hbd := one_pos
  hgn := one_pos
  hgd := one_pos
  hAh := one_pos
  hθd := one_pos
  hmd := one_pos
  htn := one_pos
  htd := one_pos
  hw := one_pos
  hH := fun _ _ => rfl
  hHerm := fun _ => (star_zero _).symm

/-- The zero detector reads zero. -/
theorem Jdet_zero (L : ℝ) (v : ℓ2) : Jdet L 0 v = 0 := by
  unfold Jdet
  simp [co_zero, PVNP.Torus.field]

/-- `Dacc` decides the language of all words. -/
theorem Dacc_decides_univ : Dacc.Decides Set.univ := by
  have hχ : Dacc.χ = 0 := by
    have e : (fun k : Z2 => (Dacc.H k : ℂ) / ((Dacc.Ah : ℝ) : ℂ)) =
        (0 : ℂ) • fun _ : Z2 => (0 : ℂ) := by
      funext k
      simp [Dacc]
    rw [RDev.χ, e, mkB_smul, zero_smul]
  intro x u _ _
  refine ⟨fun _ => ?_, fun h => absurd (Set.mem_univ x) h⟩
  rw [hχ, Jdet_zero]
  have hL := Dacc.L_pos
  simp only [RDev.θ, RDev.mg, Dacc]
  push_cast
  simp only [zero_mul, neg_zero, Real.exp_zero, one_mul]
  rw [neg_div, neg_add_cancel]

/-- **The restricted device class is not empty.** -/
theorem restricted_class_nonempty : {Lang | ∃ D : RDev, D.Decides Lang}.Nonempty :=
  ⟨Set.univ, Dacc, Dacc_decides_univ⟩

end PVNP.Discrete.SweepReg.Ev
