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

end PVNP.Discrete.SweepReg.Ev
