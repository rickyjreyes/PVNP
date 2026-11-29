import PVNP.EvalSetup

/-!
# The setup stages of the evaluator

The registers `NV … WD2` hold the setup's working values. `st1` computes the polynomial
parameters (cutoff, order, steps, precision exponent, word width, data box) and the derived
geometry of the Kronecker layout from `n + 1`.
-/

namespace PVNP.Discrete.SweepReg.Ev

open PVNP.Discrete PVNP.Discrete.Sweep PVNP.Discrete.SweepArith PVNP.Discrete.SweepReg RProg
open PVNP.Eval
open PVNP.Torus (Z2)

abbrev INP : Fin KK := 0
abbrev MRK : Fin KK := 1
abbrev NV : Fin KK := 101
abbrev NN : Fin KK := 102
abbrev CTR : Fin KK := 103
abbrev TA : Fin KK := 104
abbrev TB : Fin KK := 105
abbrev TC3 : Fin KK := 106
abbrev AEX : Fin KK := 107
abbrev AA : Fin KK := 108
abbrev A2 : Fin KK := 109
abbrev A4 : Fin KK := 110
abbrev QF : Fin KK := 111
abbrev NPR : Fin KK := 112
abbrev XX : Fin KK := 113
abbrev MM : Fin KK := 114
abbrev MW : Fin KK := 115
abbrev HW : Fin KK := 116
abbrev SCL : Fin KK := 117
abbrev E1 : Fin KK := 118
abbrev R0R : Fin KK := 119
abbrev R02 : Fin KK := 120
abbrev OF0 : Fin KK := 121
abbrev KM0 : Fin KK := 122
abbrev WBW : Fin KK := 123
abbrev W2 : Fin KK := 124
abbrev WD1 : Fin KK := 125
abbrev WD2 : Fin KK := 126

/-- The evaluator's monomial constants. -/
structure EvC where
  cR : ℕ
  dR : ℕ
  cN : ℕ
  dN : ℕ
  cq : ℕ
  dq : ℕ
  ca : ℕ
  da : ℕ
  cW : ℕ
  dW : ℕ

/-- `t := c · r_{NV}^d`. -/
def mono (t : Fin KK) (c d : ℕ) : List SInstr :=
  [SInstr.pow t NV d, SInstr.cst TB c, SInstr.mul t t TB, SInstr.clr TB]

open SInstr in
/-- **Stage 1**: the polynomial parameters and the layout. -/
def st1 (D : RDev) (P : EvC) : List SInstr :=
  mono RR P.cR P.dR ++ mono QQ P.cq P.dq ++ mono NPR P.cN P.dN ++ mono AEX P.ca P.da ++
  mono WB P.cW P.dW ++ mono R0R D.r0 D.e0 ++ mono SC D.tn D.te ++
  [mul SC SC NPR, add R2 RR RR, add R2 R2 O1, cst TA 10, mul W1 RR TA, add W1 W1 O1, clr TA,
   mul KM R2 R2, mul W2 W1 W1, add QP1 QQ O1,
   cst TA 5, mul TA QQ TA, add TA TA O1, mul MM TA W2, clr TA,
   mul WBB WB W2, mov WW WBB,
   add D2B RR RR, add TA W1 O1, mul D2B D2B TA, mul D2B WB D2B, add C4 D2B D2B,
   cst TB D.Rh, add TB TB RR, add TB TB RR, mul TB TB TA, mul PCEN WB TB, clr TA, clr TB,
   add R02 R0R R0R, add R02 R02 O1, mul KM0 R02 R02,
   sub TA RR R0R, add TB W1 O1, mul TA TA TB, mul OF0 WB TA, clr TA, clr TB,
   mul WBW WB W1, cst WD1 D.w, add WD2 WD1 WD1]

set_option maxHeartbeats 8000000 in
theorem st1_vals (D : RDev) (P : EvC) (σ : Fin KK → ℤ) (ν : ℤ) (hO : σ O1 = 1) (hNV : σ NV = ν)
    (hTA : σ TA = 0) (hTB : σ TB = 0) :
    let τ := SL.eff (st1 D P) σ
    τ RR = P.cR * ν ^ P.dR ∧ τ QQ = P.cq * ν ^ P.dq ∧ τ NPR = P.cN * ν ^ P.dN ∧
    τ AEX = P.ca * ν ^ P.da ∧ τ WB = P.cW * ν ^ P.dW ∧ τ R0R = D.r0 * ν ^ D.e0 ∧
    τ SC = D.tn * ν ^ D.te * (P.cN * ν ^ P.dN) ∧ τ TA = 0 ∧ τ TB = 0 ∧
    τ R2 = 2 * τ RR + 1 ∧ τ W1 = 10 * τ RR + 1 ∧ τ KM = τ R2 * τ R2 ∧ τ W2 = τ W1 * τ W1 ∧
    τ QP1 = τ QQ + 1 ∧ τ MM = (5 * τ QQ + 1) * τ W2 ∧ τ WBB = τ WB * τ W2 ∧ τ WW = τ WBB ∧
    τ D2B = τ WB * (2 * τ RR * (1 + τ W1)) ∧ τ C4 = τ WB * (4 * τ RR * (1 + τ W1)) ∧
    τ PCEN = τ WB * ((2 * τ RR + D.Rh) * (1 + τ W1)) ∧ τ R02 = 2 * τ R0R + 1 ∧
    τ KM0 = τ R02 * τ R02 ∧ τ OF0 = τ WB * ((τ RR - τ R0R) * (1 + τ W1)) ∧
    τ WBW = τ WB * τ W1 ∧ τ WD1 = D.w ∧ τ WD2 = 2 * D.w ∧ τ O1 = 1 := by
  intro τ
  simp +decide only [τ, st1, mono, List.cons_append, List.nil_append, SL.eff, SInstr.eff, fAdd,
    fSub, fMul, fMov, fClr, Function.update_apply, if_true, if_false, hO, hNV, hTA, hTB]
  repeat' constructor
  all_goals ring

open SInstr in
/-- `t := a + sign(z)·b`. -/
def addSgn (t a b : Fin KK) (z : ℤ) : List SInstr := if 0 ≤ z then [SInstr.add t a b] else [SInstr.sub t a b]

open SInstr in
/-- `t := z` for a compile-time integer `z`. -/
def setInt (t : Fin KK) (z : ℤ) : List SInstr :=
  if 0 ≤ z then [SInstr.cst t z.toNat] else [SInstr.cst t z.natAbs, SInstr.sub t ZR t]

/-- **Stage 2a**: powers of two, masks and the integer scale. -/
def st2a (D : RDev) : List SInstr :=
  [SInstr.cst XX 1, SInstr.shl XX WB, SInstr.sub MSK XX O1, SInstr.sub TA WB O1,
   SInstr.cst HLF 1, SInstr.shl HLF TA, SInstr.clr TA, SInstr.cst TA 1, SInstr.shl TA WBB,
   SInstr.sub MSB TA O1, SInstr.clr TA, SInstr.sub TB WBB O1, SInstr.cst HLB 1,
   SInstr.shl HLB TB, SInstr.clr TB, SInstr.cst AA D.θd, SInstr.shl AA AEX,
   SInstr.mul A2 AA AA, SInstr.mul A4 A2 A2, SInstr.add TA AEX AEX,
   SInstr.cst TB (D.θd * D.Ah), SInstr.shl TB TA]

/-- **Stage 2b**: the readout constants and the loader's word constants. -/
def st2b (D : RDev) : List SInstr :=
  [SInstr.mul TC3 TC3 TB, SInstr.add THN HLF TC3, SInstr.clr TC3, SInstr.clr TA, SInstr.clr TB, SInstr.mov THD O1, SInstr.mov OFD HLF,
   SInstr.mov ZQ XX, SInstr.cst TA 1, SInstr.cst TB D.w, SInstr.shl TA TB, SInstr.sub MW TA O1,
   SInstr.clr TA, SInstr.sub TB TB O1, SInstr.cst HW 1, SInstr.shl HW TB, SInstr.clr TB,
   SInstr.cst TB D.w, SInstr.sub TB AEX TB, SInstr.cst SCL D.θd, SInstr.shl SCL TB,
   SInstr.clr TB]

/-- **Stage 2**: stage 2a, the threshold, stage 2b and the signed device constants. -/
def st2 (D : RDev) : List SInstr :=
  st2a D ++ setInt TC3 D.θn ++ st2b D ++ setInt SGN (Int.sign D.bn) ++
    setInt ALP (D.kn * D.ln ^ 2) ++ [SInstr.cst BET (D.kd * D.ld ^ 2)]

theorem addSgn_eff (t a b : Fin KK) (z : ℤ) (σ : Fin KK → ℤ) :
    SL.eff (addSgn t a b z) σ = Function.update σ t (σ a + (if 0 ≤ z then σ b else -σ b)) := by
  unfold addSgn
  split_ifs <;> simp [SL.eff, SInstr.eff, fAdd, fSub, sub_eq_add_neg]

theorem setInt_eff (t : Fin KK) (z : ℤ) (ht : t ≠ ZR) (_hO : t ≠ O1) (σ : Fin KK → ℤ)
    (h1 : σ O1 = 1) (hz : σ ZR = 0) : SL.eff (setInt t z) σ = Function.update σ t z := by
  unfold setInt
  split_ifs with h
  · simp only [SL.eff, SInstr.eff, h1, mul_one]
    rw [Int.toNat_of_nonneg h]
  · have hz' : ((z.natAbs : ℕ) : ℤ) = -z := by rw [Int.natCast_natAbs, abs_of_neg (by omega)]
    funext m
    simp only [SL.eff, SInstr.eff, fSub, Function.update_apply, if_neg (Ne.symm ht)]
    split_ifs <;> simp_all
    rw [abs_of_neg h]; ring

set_option maxHeartbeats 8000000 in
theorem st2_vals (D : RDev) (σ : Fin KK → ℤ) (Wb Wq a : ℕ) (hO : σ O1 = 1) (hZR : σ ZR = 0)
    (hWB : σ WB = Wb) (hWBB : σ WBB = Wq) (hAEX : σ AEX = a) (hTA : σ TA = 0) (hTB : σ TB = 0)
    (hWb : 1 ≤ Wb) (hWq : 1 ≤ Wq) (hw : 1 ≤ D.w) (haw : D.w ≤ a) :
    let τ := SL.eff (st2 D) σ
    τ XX = 2 ^ Wb ∧ τ MSK = 2 ^ Wb - 1 ∧ τ HLF = 2 ^ (Wb - 1) ∧ τ MSB = 2 ^ Wq - 1 ∧
    τ HLB = 2 ^ (Wq - 1) ∧ τ AA = D.θd * 2 ^ a ∧ τ A2 = τ AA * τ AA ∧ τ A4 = τ A2 * τ A2 ∧
    τ THN = τ HLF + D.θn * (D.θd * D.Ah * 2 ^ (2 * a)) ∧ τ THD = 1 ∧ τ OFD = τ HLF ∧ τ ZQ = τ XX ∧
    τ MW = 2 ^ D.w - 1 ∧ τ HW = 2 ^ (D.w - 1) ∧ τ SCL = D.θd * 2 ^ (a - D.w) ∧
    τ SGN = Int.sign D.bn ∧ τ ALP = D.kn * D.ln ^ 2 ∧ τ BET = D.kd * D.ld ^ 2 ∧
    τ TA = 0 ∧ τ TB = 0 ∧ τ TC3 = 0 := by
  intro τ
  have e1 : ((Wb : ℤ) - 1).toNat = Wb - 1 := by omega
  have e2 : ((Wq : ℤ) - 1).toNat = Wq - 1 := by omega
  have e3 : ((a : ℤ) + a).toNat = 2 * a := by omega
  have e4 : ((D.w : ℤ) - 1).toNat = D.w - 1 := by omega
  have e5 : ((a : ℤ) - D.w).toNat = a - D.w := by omega
  simp only [τ, st2]
  rw [SL.eff_append, SL.eff_append, SL.eff_append, SL.eff_append, SL.eff_append]
  set σ1 := SL.eff (st2a D) σ with hσ1
  have v1 : σ1 XX = 2 ^ Wb ∧ σ1 MSK = 2 ^ Wb - 1 ∧ σ1 HLF = 2 ^ (Wb - 1) ∧
      σ1 MSB = 2 ^ Wq - 1 ∧ σ1 HLB = 2 ^ (Wq - 1) ∧ σ1 AA = D.θd * 2 ^ a ∧
      σ1 A2 = σ1 AA * σ1 AA ∧ σ1 A4 = σ1 A2 * σ1 A2 ∧
      σ1 TB = D.θd * D.Ah * 2 ^ (2 * a) ∧ σ1 O1 = 1 ∧ σ1 ZR = 0 ∧ σ1 AEX = a := by
    simp +decide only [hσ1, st2a, SL.eff, SInstr.eff, fAdd, fSub, fMul, fClr, fShl,
      Function.update_apply, if_true, if_false, hO, hZR, hWB, hWBB, hAEX, hTA, hTB, mul_one,
      Int.toNat_natCast, e1, e2, e3]
    repeat' constructor
    all_goals first | rfl | (push_cast; ring_nf)
  obtain ⟨v1a, v1b, v1c, v1d, v1e, v1f, v1g, v1h, v1i, v1j, v1k, v1m⟩ := v1
  rw [setInt_eff TC3 _ (by decide) (by decide) σ1 v1j v1k]
  set σ2 := Function.update σ1 TC3 D.θn with hσ2
  set σ3 := SL.eff (st2b D) σ2 with hσ3
  have v3 : σ3 THN = σ1 HLF + D.θn * (D.θd * D.Ah * 2 ^ (2 * a)) ∧ σ3 THD = 1 ∧
      σ3 OFD = σ1 HLF ∧ σ3 ZQ = σ1 XX ∧ σ3 MW = 2 ^ D.w - 1 ∧ σ3 HW = 2 ^ (D.w - 1) ∧
      σ3 SCL = D.θd * 2 ^ (a - D.w) ∧ σ3 TA = 0 ∧ σ3 TB = 0 ∧ σ3 TC3 = 0 ∧ σ3 O1 = 1 ∧
      σ3 ZR = 0 ∧ σ3 XX = σ1 XX ∧ σ3 MSK = σ1 MSK ∧ σ3 HLF = σ1 HLF ∧ σ3 MSB = σ1 MSB ∧
      σ3 HLB = σ1 HLB ∧ σ3 AA = σ1 AA ∧ σ3 A2 = σ1 A2 ∧ σ3 A4 = σ1 A4 := by
    simp +decide only [hσ3, hσ2, st2b, SL.eff, SInstr.eff, fAdd, fSub, fMul, fMov, fClr, fShl,
      Function.update_apply, if_true, if_false, v1i, v1j, v1k, v1m, mul_one, Int.toNat_natCast,
      e4, e5]
    repeat' constructor
    all_goals first | rfl | (push_cast; ring_nf)
  obtain ⟨v3a, v3b, v3c, v3d, v3e, v3f, v3g, v3h, v3i, v3j, v3k, v3l, w1, w2, w3, w4, w5, w6, w7,
    w8⟩ := v3
  rw [setInt_eff SGN _ (by decide) (by decide) σ3 v3k v3l]
  rw [setInt_eff ALP _ (by decide) (by decide) _
    (by rw [Function.update_apply, if_neg (by decide)]; exact v3k)
    (by rw [Function.update_apply, if_neg (by decide)]; exact v3l)]
  simp +decide only [SL.eff, SInstr.eff, Function.update_apply, if_true, if_false, v3a, v3b, v3c,
    v3d, v3e, v3f, v3g, v3h, v3i, v3j, v3k, w1, w2, w3, w4, w5, w6, w7, w8, v1a, v1b, v1c,
    v1d, v1e, v1f, v1g, v1h]
  repeat' constructor
  all_goals first | rfl | (push_cast; ring_nf)

/-! ### The counted loops of the setup -/

/-- Horner accumulation `E ↦ E X + h`. -/
def hornE (X h E : ℤ) : ℕ → ℤ
  | 0 => E
  | i + 1 => hornE X h E i * X + h

theorem hornE_zero_eq (X h : ℤ) : ∀ i, hornE X h 0 i = ∑ p ∈ Finset.range i, h * X ^ p
  | 0 => by simp [hornE]
  | i + 1 => by
    rw [hornE, hornE_zero_eq X h i, Finset.sum_range_succ', Finset.sum_mul]
    simp only [pow_zero, mul_one, pow_succ]
    congr 1
    exact Finset.sum_congr rfl fun p _ => by ring

theorem hornE_excess (Wb i : ℕ) :
    hornE ((2 ^ Wb : ℕ) : ℤ) ((2 ^ Wb / 2 : ℕ) : ℤ) 0 i = (excess (2 ^ Wb) i : ℤ) := by
  rw [hornE_zero_eq, excess]
  push_cast
  rfl

theorem iter_ex (t : Fin KK) (htC : t ≠ CTR) (htX : t ≠ XX) (htH : t ≠ HLF) (htO : t ≠ O1)
    (σ : Fin KK → ℤ) (hO : σ O1 = 1) : ∀ i,
    (repG CTR [SInstr.mul t t XX, SInstr.add t t HLF])^[i] σ t = hornE (σ XX) (σ HLF) (σ t) i ∧
    (repG CTR [SInstr.mul t t XX, SInstr.add t t HLF])^[i] σ CTR = σ CTR - i ∧
    ∀ m, m ≠ t → m ≠ CTR → (repG CTR [SInstr.mul t t XX, SInstr.add t t HLF])^[i] σ m = σ m
  | 0 => by simp [hornE]
  | i + 1 => by
    obtain ⟨h1, h2, h3⟩ := iter_ex t htC htX htH htO σ hO i
    rw [Function.iterate_succ_apply']
    set τ := (repG CTR [SInstr.mul t t XX, SInstr.add t t HLF])^[i] σ
    have hX := h3 XX (Ne.symm htX) (by decide)
    have hH := h3 HLF (Ne.symm htH) (by decide)
    have hO' := h3 O1 (Ne.symm htO) (by decide)
    refine ⟨?_, ?_, fun m hm1 hm2 => ?_⟩
    · simp only [repG, List.cons_append, List.nil_append, SL.eff, SInstr.eff, fMul, fAdd, fSub,
        Function.update_apply, if_neg htC, if_true, if_neg (Ne.symm htH)]
      rw [h1, hX, hH, hornE]
    · simp only [repG, List.cons_append, List.nil_append, SL.eff, SInstr.eff, fMul, fAdd, fSub,
        Function.update_apply, if_true, if_neg (Ne.symm htC),
        if_neg (Ne.symm htO)]
      rw [h2, hO', hO]; push_cast; ring
    · simp only [repG, List.cons_append, List.nil_append, SL.eff, SInstr.eff, fMul, fAdd, fSub,
        Function.update_apply, if_neg hm1, if_neg hm2]
      exact h3 m hm1 hm2

theorem iter_pow (t b : Fin KK) (htC : t ≠ CTR) (htb : t ≠ b) (hbC : b ≠ CTR) (htO : t ≠ O1)
    (σ : Fin KK → ℤ) (hO : σ O1 = 1) : ∀ i,
    (repG CTR [SInstr.mul t t b])^[i] σ t = σ t * σ b ^ i ∧
    (repG CTR [SInstr.mul t t b])^[i] σ CTR = σ CTR - i ∧
    ∀ m, m ≠ t → m ≠ CTR → (repG CTR [SInstr.mul t t b])^[i] σ m = σ m
  | 0 => by simp
  | i + 1 => by
    obtain ⟨h1, h2, h3⟩ := iter_pow t b htC htb hbC htO σ hO i
    rw [Function.iterate_succ_apply']
    set τ := (repG CTR [SInstr.mul t t b])^[i] σ
    have hb := h3 b (Ne.symm htb) hbC
    have hO' := h3 O1 (Ne.symm htO) (by decide)
    refine ⟨?_, ?_, fun m hm1 hm2 => ?_⟩
    · simp only [repG, List.cons_append, List.nil_append, SL.eff, SInstr.eff, fMul, fSub,
        Function.update_apply, if_neg htC, if_true]
      rw [h1, hb]; ring
    · simp only [repG, List.cons_append, List.nil_append, SL.eff, SInstr.eff, fMul, fSub,
        Function.update_apply, if_true, if_neg (Ne.symm htC),
        if_neg (Ne.symm htO)]
      rw [h2, hO', hO]; push_cast; ring
    · simp only [repG, List.cons_append, List.nil_append, SL.eff, SInstr.eff, fMul, fSub,
        Function.update_apply, if_neg hm1, if_neg hm2]
      exact h3 m hm1 hm2

theorem iter_fact (σ : Fin KK → ℤ) (hO : σ O1 = 1) (c : ℕ) (hc : σ CTR = c) : ∀ i, i ≤ c →
    (repG CTR [SInstr.mul QF QF CTR])^[i] σ QF = σ QF * (c.descFactorial i : ℤ) ∧
    (repG CTR [SInstr.mul QF QF CTR])^[i] σ CTR = c - i ∧
    ∀ m, m ≠ QF → m ≠ CTR → (repG CTR [SInstr.mul QF QF CTR])^[i] σ m = σ m
  | 0, _ => by simp [hc]
  | i + 1, hi => by
    obtain ⟨h1, h2, h3⟩ := iter_fact σ hO c hc i (by omega)
    rw [Function.iterate_succ_apply']
    set τ := (repG CTR [SInstr.mul QF QF CTR])^[i] σ
    have hO' := h3 O1 (by decide) (by decide)
    refine ⟨?_, ?_, fun m hm1 hm2 => ?_⟩
    · simp only [repG, List.cons_append, List.nil_append, SL.eff, SInstr.eff, fMul, fSub,
        Function.update_apply, if_neg (show QF ≠ CTR by decide), if_true]
      rw [h1, h2, Nat.descFactorial_succ]
      push_cast [Nat.cast_sub (by omega : i ≤ c)]
      ring
    · simp only [repG, List.cons_append, List.nil_append, SL.eff, SInstr.eff, fMul, fSub,
        Function.update_apply, if_true, if_neg (show CTR ≠ QF by decide),
        if_neg (show O1 ≠ QF by decide)]
      rw [h2, hO', hO]; push_cast; ring
    · simp only [repG, List.cons_append, List.nil_append, SL.eff, SInstr.eff, fMul, fSub,
        Function.update_apply, if_neg hm1, if_neg hm2]
      exact h3 m hm1 hm2

/-! ### The stages between the loops -/

/-- The dispersion denominator `d_ω = (kd ln²)²`. -/
def dwN (D : RDev) : ℕ := (D.kd * D.ln ^ 2) ^ 2

def st3a : List SInstr := [SInstr.clr EX, SInstr.mov CTR MM]
def st3b : List SInstr := [SInstr.clr TA, SInstr.mov CTR W2]
def st3c : List SInstr := [SInstr.sub CBK HLB TA, SInstr.clr TA, SInstr.mov CTR QQ, SInstr.cst QF 1]

/-- **Stage 4**: the scalars of the recurrence and the Horner base. -/
def st4 (D : RDev) : List SInstr :=
  [SInstr.cst TB (D.bd * D.gd), SInstr.mul TA QF TB, SInstr.mul BMU TA A4, SInstr.clr TA,
   SInstr.clr TB, SInstr.cst TB (dwN D * D.gd * D.bn.natAbs), SInstr.mul TA QF TB,
   SInstr.mul BNU TA A2, SInstr.clr TA, SInstr.clr TB, SInstr.cst TB (dwN D * D.bd * D.gn),
   SInstr.mul BXI QF TB, SInstr.clr TB, SInstr.cst TB (dwN D * D.td), SInstr.mul TA BMU TB,
   SInstr.mul HD TA NPR, SInstr.clr TA, SInstr.clr TB, SInstr.cst HDQ 1, SInstr.mov CTR QQ]

/-- **Stage 5**: the rounding offset `OFF = ZQ · D + ⌊D/2⌋`. -/
def st5 : List SInstr :=
  [SInstr.mul TA ZQ HDQ, SInstr.cst TB 2, SInstr.div TC3 REM HDQ TB, SInstr.clr REM,
   SInstr.add OFF TA TC3, SInstr.clr TA, SInstr.clr TB, SInstr.clr TC3]

theorem st3a_vals (σ : Fin KK → ℤ) :
    SL.eff st3a σ EX = 0 ∧ SL.eff st3a σ CTR = σ MM := by
  simp +decide only [st3a, SL.eff, SInstr.eff, fClr, fMov, Function.update_apply, if_true,
    if_false]

theorem st3b_vals (σ : Fin KK → ℤ) :
    SL.eff st3b σ TA = 0 ∧ SL.eff st3b σ CTR = σ W2 := by
  simp +decide only [st3b, SL.eff, SInstr.eff, fClr, fMov, Function.update_apply, if_true,
    if_false]

theorem st3c_vals (σ : Fin KK → ℤ) (hO : σ O1 = 1) :
    SL.eff st3c σ CBK = σ HLB - σ TA ∧ SL.eff st3c σ TA = 0 ∧ SL.eff st3c σ CTR = σ QQ ∧
      SL.eff st3c σ QF = 1 := by
  simp +decide only [st3c, SL.eff, SInstr.eff, fClr, fMov, fSub, Function.update_apply, if_true,
    if_false, hO]

theorem st4_vals (D : RDev) (σ : Fin KK → ℤ) (hO : σ O1 = 1) :
    let τ := SL.eff (st4 D) σ
    τ BMU = σ QF * (D.bd * D.gd) * σ A4 ∧ τ BNU = σ QF * (dwN D * D.gd * D.bn.natAbs) * σ A2 ∧
    τ BXI = σ QF * (dwN D * D.bd * D.gn) ∧
    τ HD = σ QF * (D.bd * D.gd) * σ A4 * (dwN D * D.td) * σ NPR ∧ τ HDQ = 1 ∧ τ CTR = σ QQ ∧
    τ TA = 0 ∧ τ TB = 0 := by
  intro τ
  simp +decide only [τ, st4, SL.eff, SInstr.eff, fClr, fMov, fMul, Function.update_apply,
    if_true, if_false, hO, mul_one]
  repeat' constructor

theorem st5_vals (σ : Fin KK → ℤ) (hO : σ O1 = 1) :
    let τ := SL.eff st5 σ
    τ OFF = σ ZQ * σ HDQ + σ HDQ / 2 ∧ τ REM = 0 ∧ τ TA = 0 ∧ τ TB = 0 ∧ τ TC3 = 0 := by
  intro τ
  simp +decide only [τ, st5, SL.eff, SInstr.eff, fClr, fAdd, fMul, fCdiv, Function.update_apply,
    if_true, if_false, hO, mul_one]
  repeat' constructor

/-! ### The detector packing -/

/-- The packing of one detector mode `m` of `box Rh`. -/
def detBlk (D : RDev) (m : ℕ) : List SInstr :=
  [SInstr.cst TA (m % (2 * D.Rh + 1)), SInstr.mul TA TA WB, SInstr.cst TB (m / (2 * D.Rh + 1)),
   SInstr.mul TB TB WBW, SInstr.add TA TA TB, SInstr.cst TC3 (D.H (modeOf D.Rh m)).re.natAbs,
   SInstr.shl TC3 TA] ++ addSgn CHR CHR TC3 (D.H (modeOf D.Rh m)).re ++
  [SInstr.cst TC3 (D.H (modeOf D.Rh m)).im.natAbs, SInstr.shl TC3 TA] ++
  addSgn CHI CHI TC3 (D.H (modeOf D.Rh m)).im ++ [SInstr.clr TA, SInstr.clr TB, SInstr.clr TC3]

/-- **The detector packing**, all modes of `box Rh`. -/
def detL (D : RDev) : List SInstr :=
  (List.range ((2 * D.Rh + 1) * (2 * D.Rh + 1))).flatMap (detBlk D)

/-- The bit position of detector mode `m`. -/
def dpos (D : RDev) (Wb W m : ℕ) : ℕ := Wb * (m % (2 * D.Rh + 1) + W * (m / (2 * D.Rh + 1)))

theorem signed_abs (z X : ℤ) :
    (if 0 ≤ z then (z.natAbs : ℤ) * X else -((z.natAbs : ℤ) * X)) = z * X := by
  split_ifs with h
  · rw [Int.natCast_natAbs, abs_of_nonneg h]
  · rw [Int.natCast_natAbs, abs_of_neg (not_le.1 h)]; ring

set_option maxHeartbeats 4000000 in
theorem detBlk_eff (D : RDev) (m Wb W : ℕ) (σ : Fin KK → ℤ) (hO : σ O1 = 1)
    (hWB : σ WB = Wb) (hWBW : σ WBW = Wb * W) (hTA : σ TA = 0) (hTB : σ TB = 0)
    (hTC : σ TC3 = 0) :
    SL.eff (detBlk D m) σ = Function.update (Function.update σ CHR
      (σ CHR + (D.H (modeOf D.Rh m)).re * 2 ^ dpos D Wb W m)) CHI
      (σ CHI + (D.H (modeOf D.Rh m)).im * 2 ^ dpos D Wb W m) := by
  unfold detBlk dpos
  generalize D.H (modeOf D.Rh m) = z
  generalize m % (2 * D.Rh + 1) = i1
  generalize m / (2 * D.Rh + 1) = i2
  have hp : ((i1 : ℤ) * Wb + (i2 : ℤ) * (Wb * W)).toNat = Wb * (i1 + W * i2) := by
    rw [show ((i1 : ℤ) * Wb + (i2 : ℤ) * (Wb * W)) = ((Wb * (i1 + W * i2) : ℕ) : ℤ) by
      push_cast; ring]
    exact Int.toNat_natCast _
  rw [SL.eff_append, SL.eff_append, SL.eff_append, SL.eff_append, addSgn_eff, addSgn_eff]
  funext r
  simp +decide only [SL.eff, SInstr.eff, fMul, fAdd, fShl, fClr, Function.update_apply, if_true,
    if_false, hO, hWB, hWBW, hTA, hTB, hTC, mul_one, hp]
  simp only [signed_abs]
  split_ifs <;> first | rfl | (subst_vars; simp_all +decide)

theorem detL_eff_aux (D : RDev) (Wb W : ℕ) (σ : Fin KK → ℤ) (hO : σ O1 = 1)
    (hWB : σ WB = Wb) (hWBW : σ WBW = Wb * W) (hTA : σ TA = 0) (hTB : σ TB = 0)
    (hTC : σ TC3 = 0) : ∀ k,
    SL.eff ((List.range k).flatMap (detBlk D)) σ = Function.update (Function.update σ CHR
      (σ CHR + ∑ m ∈ Finset.range k, (D.H (modeOf D.Rh m)).re * 2 ^ dpos D Wb W m)) CHI
      (σ CHI + ∑ m ∈ Finset.range k, (D.H (modeOf D.Rh m)).im * 2 ^ dpos D Wb W m)
  | 0 => by
    funext r; simp only [List.range_zero, List.flatMap_nil, SL.eff, Finset.range_zero,
      Finset.sum_empty, add_zero, Function.update_apply]
    split_ifs <;> subst_vars <;> rfl
  | k + 1 => by
    rw [List.range_succ, List.flatMap_append, SL.eff_append, detL_eff_aux D Wb W σ hO hWB hWBW
      hTA hTB hTC k]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [detBlk_eff D k Wb W _ (by simp +decide [hO]) (by simp +decide [hWB])
      (by simp +decide [hWBW]) (by simp +decide [hTA]) (by simp +decide [hTB])
      (by simp +decide [hTC])]
    funext r
    simp +decide only [Function.update_apply, if_true, if_false, Finset.sum_range_succ]
    split_ifs <;> first | rfl | ring

theorem dpos_eq (D : RDev) (Wb W m : ℕ) : dpos D Wb W m = Wb * ex W D.Rh 0 (modeOf D.Rh m) := by
  rw [ex_modeOf W D.Rh D.Rh 0 m le_rfl, dpos]
  simp

/-- **The detector packing writes the packed detector.** -/
theorem detL_kv (D : RDev) (Wb W : ℕ) (σ : Fin KK → ℤ) (hO : σ O1 = 1)
    (hWB : σ WB = Wb) (hWBW : σ WBW = Wb * W) (hTA : σ TA = 0) (hTB : σ TB = 0)
    (hTC : σ TC3 = 0) (hCR : σ CHR = 0) (hCI : σ CHI = 0) :
    SL.eff (detL D) σ = Function.update (Function.update σ CHR
      (kv (2 ^ Wb) W D.Rh 0 (fun i k => (ord0 D.H i k).re))) CHI
      (kv (2 ^ Wb) W D.Rh 0 (fun i k => (ord0 D.H i k).im)) := by
  have e1 : ∑ m ∈ Finset.range ((2 * D.Rh + 1) * (2 * D.Rh + 1)),
      (D.H (modeOf D.Rh m)).re * 2 ^ dpos D Wb W m =
      ∑ p ∈ Finset.range ((2 * D.Rh + 1) * (2 * D.Rh + 1)),
        (ord0 D.H 0 (modeOf D.Rh p)).re * ((2 ^ Wb : ℕ) : ℤ) ^ ex W D.Rh 0 (modeOf D.Rh p) :=
    Finset.sum_congr rfl fun m _ => by
      simp only [ord0, if_true, dpos_eq]; rw [pow_ex]
  have e2 : ∑ m ∈ Finset.range ((2 * D.Rh + 1) * (2 * D.Rh + 1)),
      (D.H (modeOf D.Rh m)).im * 2 ^ dpos D Wb W m =
      ∑ p ∈ Finset.range ((2 * D.Rh + 1) * (2 * D.Rh + 1)),
        (ord0 D.H 0 (modeOf D.Rh p)).im * ((2 ^ Wb : ℕ) : ℤ) ^ ex W D.Rh 0 (modeOf D.Rh p) :=
    Finset.sum_congr rfl fun m _ => by
      simp only [ord0, if_true, dpos_eq]; rw [pow_ex]
  rw [detL, detL_eff_aux D Wb W σ hO hWB hWBW hTA hTB hTC, hCR, hCI, zero_add, zero_add,
    kv_zero_eq, kv_zero_eq, sum_box_eq, sum_box_eq, e1, e2]

/-! ### Preconditions -/

/-- Arithmetic-only instructions: their preconditions only ask for zero scratch registers. -/
def SInstr.easy : SInstr → Prop
  | .shl _ _ => False
  | .div _ _ _ _ => False
  | .crd _ _ _ _ _ _ _ _ => False
  | .cwr _ _ _ => False
  | _ => True

theorem SInstr.ok_tgt (i : SInstr) (h : i.ok) : ∀ t ∈ i.tgt, t ∉ SInstr.rsv := by
  cases i <;> simp only [SInstr.ok, SInstr.tgt] at h ⊢ <;>
    first | exact h | (intro t ht; simp at ht; subst ht; exact h.1) |
      (intro t ht; simp at ht; rcases ht with rfl | rfl; exacts [h.1, h.2.1])

theorem SL.pre_easy : ∀ (l : List SInstr), (∀ i ∈ l, i.ok ∧ i.easy) → ∀ (N : ℕ) (σ : Fin KK → ℤ),
    σ S1 = 0 → σ S2 = 0 → σ S3 = 0 → SL.pre l N σ
  | [], _, _, _, _, _, _ => trivial
  | i :: l, h, N, σ, h1, h2, h3 => by
    obtain ⟨hok, he⟩ := h i (List.mem_cons_self ..)
    have ht := SInstr.ok_tgt i hok
    have fr : ∀ m ∈ SInstr.rsv, i.eff σ m = σ m := fun m hm =>
      SInstr.eff_frame i (fun hmt => ht m hmt hm) σ
    refine ⟨?_, SL.pre_easy l (fun j hj => h j (List.mem_cons_of_mem _ hj)) N _
      (by rw [fr S1 (by simp [SInstr.rsv]), h1]) (by rw [fr S2 (by simp [SInstr.rsv]), h2])
      (by rw [fr S3 (by simp [SInstr.rsv]), h3])⟩
    cases i <;> simp only [SInstr.easy] at he <;> trivial

theorem setInt_pre (t : Fin KK) (z : ℤ) (N : ℕ) (σ : Fin KK → ℤ) : SL.pre (setInt t z) N σ := by
  unfold setInt
  split_ifs <;> simp [SL.pre, SInstr.pre, pT]

set_option maxHeartbeats 8000000 in
theorem st2a_pre (D : RDev) (N Wb Wq a : ℕ) (σ : Fin KK → ℤ) (hO : σ O1 = 1) (hS1 : σ S1 = 0)
    (hS2 : σ S2 = 0) (hS3 : σ S3 = 0) (hWB : σ WB = Wb) (hWBB : σ WBB = Wq) (hAEX : σ AEX = a)
    (h1N : 1 ≤ N) (hWb : 1 ≤ Wb) (hWbN : Wb ≤ N) (hWq : 1 ≤ Wq) (hWqN : Wq ≤ N)
    (ha2 : 2 * a ≤ N) : SL.pre (st2a D) N σ := by
  simp +decide only [st2a, SL.pre, SInstr.pre, SInstr.eff, pShl, pMul, pT, fAdd, fSub,
    fMul, fClr, fShl, Function.update_apply, if_true, if_false, hO, hS1, hS2, hS3, hWB, hWBB, hAEX,
    mul_one, true_and, and_true]
  omega

set_option maxHeartbeats 8000000 in
theorem st2b_pre (D : RDev) (N a : ℕ) (σ : Fin KK → ℤ) (hO : σ O1 = 1) (hS1 : σ S1 = 0)
    (hS2 : σ S2 = 0) (hS3 : σ S3 = 0) (hAEX : σ AEX = a) (h1N : 1 ≤ N) (hw : 1 ≤ D.w)
    (hwN : D.w ≤ N) (haw : D.w ≤ a) (haN : a ≤ N) : SL.pre (st2b D) N σ := by
  simp +decide only [st2b, SL.pre, SInstr.pre, SInstr.eff, pShl, pMul, pT, fAdd, fSub,
    fMul, fClr, fMov, fShl, Function.update_apply, if_true, if_false, hO, hS1, hS2, hS3, hAEX,
    mul_one, true_and, and_true]
  omega

theorem st2_pre (D : RDev) (N Wb Wq a : ℕ) (σ : Fin KK → ℤ) (hO : σ O1 = 1) (hS1 : σ S1 = 0)
    (hS2 : σ S2 = 0) (hS3 : σ S3 = 0) (hZR : σ ZR = 0) (hWB : σ WB = Wb) (hWBB : σ WBB = Wq)
    (hAEX : σ AEX = a) (h1N : 1 ≤ N) (hWb : 1 ≤ Wb) (hWbN : Wb ≤ N) (hWq : 1 ≤ Wq)
    (hWqN : Wq ≤ N) (ha2 : 2 * a ≤ N) (hw : 1 ≤ D.w) (hwN : D.w ≤ N) (haw : D.w ≤ a) :
    SL.pre (st2 D) N σ := by
  have fr1 : ∀ m ∈ [O1, S1, S2, S3, ZR, AEX], SL.eff (st2a D) σ m = σ m := by
    intro m hm
    refine SL.eff_frame _ ?_ σ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp +decide [st2a, SL.tgt, SInstr.tgt]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at fr1
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fr1
  simp only [st2, SL.pre_append, SL.eff_append]
  refine ⟨⟨⟨⟨⟨st2a_pre D N Wb Wq a σ hO hS1 hS2 hS3 hWB hWBB hAEX h1N hWb hWbN hWq hWqN ha2,
    setInt_pre _ _ _ _⟩, ?_⟩, setInt_pre _ _ _ _⟩, setInt_pre _ _ _ _⟩, ?_⟩
  · rw [setInt_eff TC3 _ (by decide) (by decide) _ (by rw [f1, hO]) (by rw [f5, hZR])]
    exact st2b_pre D N a _ (by simp +decide [f1, hO]) (by simp +decide [f2, hS1])
      (by simp +decide [f3, hS2]) (by simp +decide [f4, hS3]) (by simp +decide [f6, hAEX]) h1N hw hwN
      haw (by omega)
  · simp [SL.pre, SInstr.pre, pT]

theorem st5_pre (N : ℕ) (σ : Fin KK → ℤ) (hO : σ O1 = 1) (hS1 : σ S1 = 0) (hS2 : σ S2 = 0)
    (hS3 : σ S3 = 0) (hS4 : σ S4 = 0) (h2N : 2 ≤ N) (hH0 : 0 ≤ σ HDQ)
    (hH2 : 2 * σ HDQ < 2 ^ N) : SL.pre st5 N σ := by
  have h4 : (2 : ℤ) < 2 ^ N := by
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ < 2 ^ N := pow_lt_pow_right₀ (by norm_num) (by omega)
  simp +decide only [st5, SL.pre, SInstr.pre, SInstr.eff, pMul, pCdiv, pT, fMul,
    Function.update_apply, if_true, if_false, hO, hS1, hS2, hS3, hS4, mul_one, true_and, and_true]
  exact ⟨by omega, by omega, hH0, hH2⟩

set_option maxHeartbeats 4000000 in
theorem detBlk_pre (D : RDev) (m Wb W N : ℕ) (σ : Fin KK → ℤ) (hO : σ O1 = 1) (hS1 : σ S1 = 0)
    (hS2 : σ S2 = 0) (hS3 : σ S3 = 0) (hWB : σ WB = Wb) (hWBW : σ WBW = Wb * W)
    (h1N : 1 ≤ N) (hp : dpos D Wb W m ≤ N) : SL.pre (detBlk D m) N σ := by
  unfold detBlk dpos at *
  generalize D.H (modeOf D.Rh m) = z
  generalize m % (2 * D.Rh + 1) = i1 at hp
  generalize m / (2 * D.Rh + 1) = i2 at hp
  simp only [SL.pre_append, SL.eff_append]
  have hp' : ((i1 : ℤ) * Wb + (i2 : ℤ) * (Wb * W)) ≤ N := by
    have : ((i1 : ℤ) * Wb + (i2 : ℤ) * (Wb * W)) = ((Wb * (i1 + W * i2) : ℕ) : ℤ) := by
      push_cast; ring
    rw [this]; exact_mod_cast hp
  have hp0 : 0 ≤ ((i1 : ℤ) * Wb + (i2 : ℤ) * (Wb * W)) := by positivity
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp +decide only [SL.pre, SInstr.pre, SInstr.eff, pShl, pMul, pT, fMul, fAdd,
      Function.update_apply, if_true, if_false, hO, hS1, hS2, hS3, hWB, hWBW, mul_one, true_and,
      and_true]
    exact ⟨h1N, hp0, hp'⟩
  · unfold addSgn; split_ifs <;> simp [SL.pre, SInstr.pre, pT]
  · rw [addSgn_eff]
    simp +decide only [SL.pre, SL.eff, SInstr.pre, SInstr.eff, pShl, pT, fMul, fAdd,
      fShl, Function.update_apply, if_true, if_false, hO, hS1, hWB, hWBW, mul_one,
      true_and, and_true]
    exact ⟨h1N, hp0, hp'⟩
  · unfold addSgn; split_ifs <;> simp [SL.pre, SInstr.pre, pT]
  · simp [SL.pre, SInstr.pre, pT]

theorem detL_pre (D : RDev) (Wb W N : ℕ) (σ : Fin KK → ℤ) (hO : σ O1 = 1) (hS1 : σ S1 = 0)
    (hS2 : σ S2 = 0) (hS3 : σ S3 = 0) (hWB : σ WB = Wb) (hWBW : σ WBW = Wb * W)
    (hTA : σ TA = 0) (hTB : σ TB = 0) (hTC : σ TC3 = 0) (h1N : 1 ≤ N)
    (hp : ∀ m < (2 * D.Rh + 1) * (2 * D.Rh + 1), dpos D Wb W m ≤ N) :
    SL.pre (detL D) N σ := by
  have aux : ∀ k, k ≤ (2 * D.Rh + 1) * (2 * D.Rh + 1) →
      SL.pre ((List.range k).flatMap (detBlk D)) N σ := by
    intro k
    induction k with
    | zero => intro _; simp [SL.pre, pT]
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.flatMap_append, SL.pre_append]
      refine ⟨ih (by omega), ?_⟩
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [detL_eff_aux D Wb W σ hO hWB hWBW hTA hTB hTC k]
      exact detBlk_pre D k Wb W N _ (by simp +decide [hO]) (by simp +decide [hS1])
        (by simp +decide [hS2]) (by simp +decide [hS3]) (by simp +decide [hWB])
        (by simp +decide [hWBW]) h1N (hp k (by omega))
  exact aux _ le_rfl

end PVNP.Discrete.SweepReg.Ev
