import PVNP.EvalBoot

/-!
# The evaluator program

The complete register program of the restricted evaluator: the bootstrap, the setup (stages,
counted loops, detector packing and loader), the integration loop and the detector readout. This
file defines the program, its integer register effect during the setup, and the values of the
registers after the setup.
-/

namespace PVNP.Discrete.SweepReg.Ev

open PVNP.Discrete PVNP.Discrete.Sweep PVNP.Discrete.SweepArith PVNP.Discrete.SweepReg RProg
open PVNP.Eval
open PVNP.Torus (Z2)

/-! ### The loops and blocks of the setup -/

def bL1 : List SInstr := [SInstr.mul EX EX XX, SInstr.add EX EX HLF]
def bL2 : List SInstr := [SInstr.mul TA TA XX, SInstr.add TA TA HLF]
def bL3 : List SInstr := [SInstr.mul QF QF CTR]
def bL4 : List SInstr := [SInstr.mul HDQ HDQ HD]
def stA (D : RDev) (P : EvC) : List SInstr := st1 D P ++ st2 D ++ st3a
def stE (D : RDev) : List SInstr := st5 ++ detL D ++ [SInstr.mov CNT KM0]
def stF : List SInstr := [SInstr.clr PP, SInstr.mul OFS QQ WW, SInstr.mov NP1 QP1]

/-- **The setup**: parameters, constants, powers, factorial, detector and loader. -/
def setupP (D : RDev) (P : EvC) : RProg KK :=
  .seq (SL.prog (stA D P)) <| .seq (rep CTR bL1) <| .seq (SL.prog st3b) <|
  .seq (rep CTR bL2) <| .seq (SL.prog st3c) <| .seq (rep CTR bL3) <|
  .seq (SL.prog (st4 D)) <| .seq (rep CTR bL4) <| .seq (SL.prog (stE D)) <|
  .seq (rep CNT (ldBody D.w 0)) (SL.prog stF)

/-- **The evaluator program** of the device `D` with the polynomial constants `P, cT, dT`. -/
def evalProg (D : RDev) (P : EvC) (cT dT : ℕ) : RProg KK :=
  .seq (boot cT dT) <| .seq (setupP D P) <| .seq (.loop SC istep) det

/-! ### The polynomial parameters -/

namespace EvC

variable (P : EvC) (n : ℕ)

def R : ℕ := P.cR * (n + 1) ^ P.dR
def q : ℕ := P.cq * (n + 1) ^ P.dq
def Np : ℕ := P.cN * (n + 1) ^ P.dN
def a : ℕ := P.ca * (n + 1) ^ P.da
def Wb : ℕ := P.cW * (n + 1) ^ P.dW
def W : ℕ := 10 * P.R n + 1
def Mv : ℕ := (5 * P.q n + 1) * (P.W n * P.W n)

end EvC

/-! ### Frames of the loops -/

theorem repG_frame (c : Fin KK) (body : List SInstr) {m : Fin KK} (hm : m ∉ SL.tgt body)
    (hmc : m ≠ c) : ∀ (i : ℕ) (σ : Fin KK → ℤ), (repG c body)^[i] σ m = σ m
  | 0, _ => rfl
  | i + 1, σ => by
    rw [Function.iterate_succ_apply', ← repG_frame c body hm hmc i σ]
    generalize (repG c body)^[i] σ = τ
    rw [repG, SL.eff_append,
      SL.eff_frame [SInstr.sub c c O1] (by simp [SL.tgt, SInstr.tgt, hmc]), SL.eff_frame body hm]

/-! ### The integer effect of the setup -/

section States

variable (D : RDev) (P : EvC) (x : List Bool)

def s1 : Fin KK → ℤ := SL.eff (stA D P) (σB x)
def s2 : Fin KK → ℤ := (repG CTR bL1)^[P.Mv x.length] (s1 D P x)
def s3 : Fin KK → ℤ := SL.eff st3b (s2 D P x)
def s4 : Fin KK → ℤ := (repG CTR bL2)^[P.W x.length * P.W x.length] (s3 D P x)
def s5 : Fin KK → ℤ := SL.eff st3c (s4 D P x)
def s6 : Fin KK → ℤ := (repG CTR bL3)^[P.q x.length] (s5 D P x)
def s7 : Fin KK → ℤ := SL.eff (st4 D) (s6 D P x)
def s8 : Fin KK → ℤ := (repG CTR bL4)^[P.q x.length] (s7 D P x)
def s9 : Fin KK → ℤ := SL.eff (stE D) (s8 D P x)
def s10 : Fin KK → ℤ :=
  (repG CNT (ldBody D.w 0))^[(2 * D.R0 x.length + 1) * (2 * D.R0 x.length + 1)] (s9 D P x)
/-- The register file after the setup. -/
def sS : Fin KK → ℤ := SL.eff stF (s10 D P x)

end States

/-! ### Target sets of the blocks -/

theorem SL.tgt_append (l₁ l₂ : List SInstr) : SL.tgt (l₁ ++ l₂) = SL.tgt l₁ ++ SL.tgt l₂ := by
  induction l₁ with
  | nil => rfl
  | cons i l ih => simp only [List.cons_append, SL.tgt, ih, List.append_assoc]

theorem SL.eff_frame' (l : List SInstr) (S : List (Fin KK)) (hS : ∀ r ∈ SL.tgt l, r ∈ S)
    {m : Fin KK} (hm : m ∉ S) (σ : Fin KK → ℤ) : SL.eff l σ m = σ m :=
  SL.eff_frame l (fun h => hm (hS m h)) σ

def T_st1 : List (Fin KK) := [RR, TB, QQ, NPR, AEX, WB, R0R, SC, R2, TA, W1, KM, W2, QP1, MM,
  WBB, WW, D2B, C4, PCEN, R02, KM0, OF0, WBW, WD1, WD2]
def T_st2 : List (Fin KK) := [XX, MSK, TA, HLF, MSB, TB, HLB, AA, A2, A4, TC3, THN, THD, OFD, ZQ,
  MW, HW, SCL, SGN, ALP, BET]

set_option maxRecDepth 8000 in
theorem tgt_st1 (D : RDev) (P : EvC) : ∀ r ∈ SL.tgt (st1 D P), r ∈ T_st1 := by
  intro r hr
  simp only [st1, mono, SL.tgt, SInstr.tgt, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [T_st1, List.mem_cons, List.not_mem_nil, or_false]
  repeat' (obtain rfl | hr := hr; · decide)

theorem tgt_setInt (t : Fin KK) (z : ℤ) : ∀ r ∈ SL.tgt (setInt t z), r = t := by
  unfold setInt
  split_ifs <;> simp [SL.tgt, SInstr.tgt]

theorem tgt_st2 (D : RDev) : ∀ r ∈ SL.tgt (st2 D), r ∈ T_st2 := by
  intro r hr
  simp only [st2, SL.tgt_append, List.mem_append] at hr
  rcases hr with ((((h | h) | h) | h) | h) | h
  · revert r; simp +decide [st2a, SL.tgt, SInstr.tgt, T_st2]
  · rw [tgt_setInt _ _ r h]; decide
  · revert r; simp +decide [st2b, SL.tgt, SInstr.tgt, T_st2]
  · rw [tgt_setInt _ _ r h]; decide
  · rw [tgt_setInt _ _ r h]; decide
  · revert r; simp +decide [SL.tgt, SInstr.tgt, T_st2]

theorem tgt_detBlk (D : RDev) (m : ℕ) :
    ∀ r ∈ SL.tgt (detBlk D m), r ∈ [TA, TB, TC3, CHR, CHI] := by
  intro r hr
  simp only [detBlk, SL.tgt_append, List.mem_append] at hr
  have hs : ∀ (t a b : Fin KK) (z : ℤ), ∀ r ∈ SL.tgt (addSgn t a b z), r = t := by
    intro t a b z r hr
    unfold addSgn at hr
    split_ifs at hr <;> simpa [SL.tgt, SInstr.tgt] using hr
  rcases hr with (((h | h) | h) | h) | h
  · revert r; simp +decide [SL.tgt, SInstr.tgt]
  · rw [hs _ _ _ _ r h]; decide
  · revert r; simp +decide [SL.tgt, SInstr.tgt]
  · rw [hs _ _ _ _ r h]; decide
  · revert r; simp +decide

theorem tgt_detL (D : RDev) : ∀ r ∈ SL.tgt (detL D), r ∈ [TA, TB, TC3, CHR, CHI] := by
  unfold detL
  generalize (List.range ((2 * D.Rh + 1) * (2 * D.Rh + 1))) = l
  induction l with
  | nil => simp [SL.tgt]
  | cons m l ih =>
    intro r hr
    rw [List.flatMap_cons, SL.tgt_append, List.mem_append] at hr
    rcases hr with h | h
    · exact tgt_detBlk D m r h
    · exact ih r h

def T_stE : List (Fin KK) := [TA, TB, TC3, REM, OFF, CHR, CHI, CNT]

theorem tgt_stE (D : RDev) : ∀ r ∈ SL.tgt (stE D), r ∈ T_stE := by
  intro r hr
  simp only [stE, SL.tgt_append, List.mem_append] at hr
  rcases hr with (h | h) | h
  · revert r; simp +decide
  · have := tgt_detL D r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
  · revert r; simp +decide

theorem tgt_st4 (D : RDev) : ∀ r ∈ SL.tgt (st4 D), r ∈ [TB, TA, BMU, BNU, BXI, HD, HDQ, CTR] := by
  simp +decide [st4, SL.tgt, SInstr.tgt]

theorem tgt_ld (w M : ℕ) : ∀ r ∈ SL.tgt (ldBody w M), r ∈ ldRegs := by
  simp +decide [ldBody, SL.tgt, SInstr.tgt, ldRegs]

/-! ### The registers after the first block -/

theorem cast_two_pow_div_two {k : ℕ} (h : 1 ≤ k) : ((2 ^ k / 2 : ℕ) : ℤ) = 2 ^ (k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
  push_cast
  simp

theorem cast_two_pow_sub_one (k : ℕ) : ((2 ^ k - 1 : ℕ) : ℤ) = 2 ^ k - 1 := by
  rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring

theorem σB_zero (x : List Bool) {m : Fin KK} (h1 : m ≠ INP) (h2 : m ≠ MRK) (h3 : m ≠ O1)
    (h4 : m ≠ NN) (h5 : m ≠ NV) : σB x m = 0 := by
  simp [σB, h1, h2, h3, h4, h5]

def T1all : List (Fin KK) := T_st1 ++ T_st2 ++ [EX, CTR, INP, MRK, O1, NN, NV]

/-- The register values after the first block. -/
structure V1 (D : RDev) (P : EvC) (n v : ℕ) (σ : Fin KK → ℤ) : Prop where
  O1 : σ O1 = 1
  ZR : σ ZR = 0
  INP : σ INP = v
  RR : σ RR = P.R n
  QQ : σ QQ = P.q n
  NPR : σ NPR = P.Np n
  AEX : σ AEX = P.a n
  WB : σ WB = P.Wb n
  R0R : σ R0R = D.R0 n
  SC : σ SC = D.Nst n (P.Np n)
  R2 : σ R2 = ((2 * P.R n + 1 : ℕ) : ℤ)
  W1 : σ W1 = P.W n
  KM : σ KM = (((2 * P.R n + 1) * (2 * P.R n + 1) : ℕ) : ℤ)
  W2 : σ W2 = ((P.W n * P.W n : ℕ) : ℤ)
  QP1 : σ QP1 = ((P.q n + 1 : ℕ) : ℤ)
  MM : σ MM = P.Mv n
  WBB : σ WBB = ((P.Wb n * (P.W n * P.W n) : ℕ) : ℤ)
  WW : σ WW = ((P.Wb n * (P.W n * P.W n) : ℕ) : ℤ)
  D2B : σ D2B = ((P.Wb n * (2 * P.R n * (1 + P.W n)) : ℕ) : ℤ)
  C4 : σ C4 = ((P.Wb n * (4 * P.R n * (1 + P.W n)) : ℕ) : ℤ)
  PCEN : σ PCEN = ((P.Wb n * ((2 * P.R n + D.Rh) * (1 + P.W n)) : ℕ) : ℤ)
  R02 : σ R02 = 2 * (D.R0 n : ℤ) + 1
  KM0 : σ KM0 = (((2 * D.R0 n + 1) * (2 * D.R0 n + 1) : ℕ) : ℤ)
  OF0 : σ OF0 = (P.Wb n : ℤ) * (((P.R n - D.R0 n) * (1 + P.W n) : ℕ) : ℤ)
  WBW : σ WBW = (P.Wb n : ℤ) * (P.W n : ℤ)
  WD1 : σ WD1 = D.w
  WD2 : σ WD2 = 2 * (D.w : ℤ)
  XX : σ XX = 2 ^ P.Wb n
  MSK : σ MSK = ((2 ^ P.Wb n - 1 : ℕ) : ℤ)
  HLF : σ HLF = ((2 ^ P.Wb n / 2 : ℕ) : ℤ)
  MSB : σ MSB = ((2 ^ (P.Wb n * (P.W n * P.W n)) - 1 : ℕ) : ℤ)
  HLB : σ HLB = ((2 ^ (P.Wb n * (P.W n * P.W n)) / 2 : ℕ) : ℤ)
  AA : σ AA = D.θd * 2 ^ P.a n
  A2 : σ A2 = (D.θd * 2 ^ P.a n) ^ 2
  A4 : σ A4 = (D.θd * 2 ^ P.a n) ^ 4
  THN : σ THN = ((2 ^ P.Wb n / 2 : ℕ) : ℤ) + D.θn * (D.θd * D.Ah * 2 ^ (2 * P.a n))
  THD : σ THD = 1
  OFD : σ OFD = ((2 ^ P.Wb n / 2 : ℕ) : ℤ)
  ZQ : σ ZQ = 2 ^ P.Wb n
  MW : σ MW = 2 ^ D.w - 1
  HW : σ HW = 2 ^ (D.w - 1)
  SCL : σ SCL = D.θd * 2 ^ (P.a n - D.w)
  SGN : σ SGN = Int.sign D.bn
  ALP : σ ALP = D.kn * D.ln ^ 2
  BET : σ BET = D.kd * D.ld ^ 2
  TA : σ TA = 0
  TB : σ TB = 0
  TC3 : σ TC3 = 0
  EX : σ EX = 0
  CTR : σ CTR = P.Mv n
  fr : ∀ m ∉ T1all, σ m = 0

set_option maxHeartbeats 8000000 in
theorem s1_vals (D : RDev) (P : EvC) (x : List Bool) (hwa : D.w ≤ P.a x.length)
    (hWb : 1 ≤ P.Wb x.length) (hR0 : D.R0 x.length ≤ P.R x.length) :
    V1 D P x.length (val x) (s1 D P x) := by
  set n := x.length with hn
  have hO : σB x O1 = 1 := by simp +decide [σB]
  have hNV : σB x NV = (n : ℤ) + 1 := by simp +decide [σB, hn]
  have hTA : σB x TA = 0 := by simp +decide [σB]
  have hTB : σB x TB = 0 := by simp +decide [σB]
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19,
    e20, e21, e22, e23, e24, e25, e26, e27⟩ := st1_vals D P (σB x) _ hO hNV hTA hTB
  set t1 := SL.eff (st1 D P) (σB x) with ht1
  have f1 : ∀ m ∉ T_st1, t1 m = σB x m := fun m hm => SL.eff_frame' _ _ (tgt_st1 D P) hm _
  have hW1 : 1 ≤ P.W n := by simp [EvC.W]
  have hWq : 1 ≤ P.Wb n * (P.W n * P.W n) := by
    have : 1 ≤ P.W n * P.W n := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  have hZR1 : t1 ZR = 0 := by rw [f1 ZR (by decide)]; simp +decide [σB]
  have hWB1 : t1 WB = ((P.Wb n : ℕ) : ℤ) := by rw [e5]; simp [EvC.Wb]
  have hWBB1 : t1 WBB = ((P.Wb n * (P.W n * P.W n) : ℕ) : ℤ) := by
    rw [e16, e13, e11, e5, e1]; simp [EvC.Wb, EvC.W, EvC.R]
  have hAEX1 : t1 AEX = ((P.a n : ℕ) : ℤ) := by rw [e4]; simp [EvC.a]
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19,
    g20, g21⟩ := st2_vals D t1 (P.Wb n) (P.Wb n * (P.W n * P.W n)) (P.a n) e27 hZR1 hWB1 hWBB1
      hAEX1 e8 e9 hWb hWq D.hw hwa
  set t2 := SL.eff (st2 D) t1 with ht2
  have f2 : ∀ m ∉ T_st2, t2 m = t1 m := fun m hm => SL.eff_frame' _ _ (tgt_st2 D) hm _
  have hs1 : s1 D P x = SL.eff st3a t2 := by rw [ht2, ht1]; simp only [s1, stA, SL.eff_append]
  have f3 : ∀ m ∉ [EX, CTR], SL.eff st3a t2 m = t2 m := fun m hm =>
    SL.eff_frame' _ [EX, CTR] (by simp +decide) hm _
  obtain ⟨h3a, h3b⟩ := st3a_vals t2
  have L2 : ∀ m ∉ [EX, CTR], s1 D P x m = t2 m := fun m hm => by rw [hs1]; exact f3 m hm
  have L1 : ∀ m, m ∉ T_st2 → m ∉ [EX, CTR] → s1 D P x m = t1 m := fun m h1 h2 => by
    rw [L2 m h2, f2 m h1]
  have hWb' := cast_two_pow_div_two hWb
  have hWq' := cast_two_pow_div_two hWq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (rw [L1 _ (by decide) (by decide)]
       simp only [e1, e2, e3, e4, e5, e6, e7, e10, e11, e12, e13, e14, e15, e16, e17, e18,
         e19, e20, e21, e22, e23, e24, e25, e26, e27]
       all_goals first
         | rfl
         | (simp only [EvC.R, EvC.q, EvC.Np, EvC.a, EvC.Wb, EvC.W, EvC.Mv, RDev.R0, RDev.Nst]
            push_cast
            ring1))
    | (rw [L2 _ (by decide)]
       simp only [g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18,
         g19, g20, g21, hWb', hWq', cast_two_pow_sub_one]
       all_goals ring1)
    | (rw [L1 _ (by decide) (by decide), f1 _ (by decide)]; simp +decide [σB])
    | (rw [L1 _ (by decide) (by decide), e23, e5, e1, e6, e11, e1]
       push_cast [Nat.cast_sub hR0]
       simp only [EvC.R, EvC.Wb, EvC.W, RDev.R0]
       push_cast
       ring1)
    | (rw [hs1, h3a])
    | (rw [hs1, h3b, f2 _ (by decide), e15, e13, e11, e2, e1]
       simp only [EvC.R, EvC.q, EvC.W, EvC.Mv]
       push_cast
       ring1)
    | (intro m hm
       have h1 : m ∉ T_st1 := fun h => hm (List.mem_append_left _ (List.mem_append_left _ h))
       have h2 : m ∉ T_st2 := fun h => hm (List.mem_append_left _ (List.mem_append_right _ h))
       have h3 : ∀ r ∈ [EX, CTR, INP, MRK, O1, NN, NV], m ≠ r := fun r hr h =>
         hm (List.mem_append_right _ (h ▸ hr))
       rw [L1 m h2 (fun h => by
           simp only [List.mem_cons, List.not_mem_nil, or_false] at h
           rcases h with h | h
           · exact h3 EX (by simp) h
           · exact h3 CTR (by simp) h), f1 m h1]
       exact σB_zero x (h3 _ (by simp)) (h3 _ (by simp)) (h3 _ (by simp)) (h3 _ (by simp))
         (h3 _ (by simp)))

/-! ### The registers after the setup -/

theorem nm_of_sub {S T : List (Fin KK)} {m : Fin KK} (hST : ∀ r ∈ S, r ∈ T) (hm : m ∉ T) :
    m ∉ S := fun h => hm (hST m h)

theorem ne_of_mem' {T : List (Fin KK)} {m r : Fin KK} (hr : r ∈ T) (hm : m ∉ T) : m ≠ r :=
  fun h => hm (h ▸ hr)

/-- The integer initial data written by the loader. -/
def Cz (D : RDev) (P : EvC) (n v : ℕ) : Z2 → GaussianInt :=
  Cini D.w (D.R0 n) v (D.θd * 2 ^ (P.a n - D.w))

/-- The zero registers of the integration loop. -/
def zRegs : List (Fin KK) := [S1, S2, S3, S4, T1, T2, P1R, P1I, CUR, CUI, Q2R, Q2I, Q3R, Q3I, GR,
  GI, MU, NU, XI, REM, CNT, PP, NR, NI, VR, VI, I1, I2, P0, BC, B5, BN, BV, K1, K2, WK, XT, WCR, WCI,
  WGR, WGI, TR, TI, SR, SI, POS, IC, YT, YT2]

/-- The register values after the setup. -/
structure VS (D : RDev) (P : EvC) (n v : ℕ) (σ : Fin KK → ℤ) : Prop where
  O1 : σ O1 = 1
  ZR : σ ZR = 0
  EX : σ EX = (excess (2 ^ P.Wb n) (P.Mv n) : ℕ)
  WB : σ WB = P.Wb n
  W1 : σ W1 = P.W n
  R2 : σ R2 = ((2 * P.R n + 1 : ℕ) : ℤ)
  RR : σ RR = P.R n
  D2B : σ D2B = ((P.Wb n * (2 * P.R n * (1 + P.W n)) : ℕ) : ℤ)
  C4 : σ C4 = ((P.Wb n * (4 * P.R n * (1 + P.W n)) : ℕ) : ℤ)
  WW : σ WW = ((P.Wb n * (P.W n * P.W n) : ℕ) : ℤ)
  MSK : σ MSK = ((2 ^ P.Wb n - 1 : ℕ) : ℤ)
  HLF : σ HLF = ((2 ^ P.Wb n / 2 : ℕ) : ℤ)
  KM : σ KM = (((2 * P.R n + 1) * (2 * P.R n + 1) : ℕ) : ℤ)
  QQ : σ QQ = P.q n
  QP1 : σ QP1 = ((P.q n + 1 : ℕ) : ℤ)
  WBB : σ WBB = ((P.Wb n * (P.W n * P.W n) : ℕ) : ℤ)
  MSB : σ MSB = ((2 ^ (P.Wb n * (P.W n * P.W n)) - 1 : ℕ) : ℤ)
  HLB : σ HLB = ((2 ^ (P.Wb n * (P.W n * P.W n)) / 2 : ℕ) : ℤ)
  CBK : σ CBK = ((2 ^ (P.Wb n * (P.W n * P.W n)) / 2 : ℕ) : ℤ) -
    (excess (2 ^ P.Wb n) (P.W n * P.W n) : ℤ)
  ZQ : σ ZQ = 2 ^ P.Wb n
  BMU : σ BMU = ((P.q n).factorial : ℤ) * (D.bd * D.gd) * (D.θd * 2 ^ P.a n) ^ 4
  BNU : σ BNU = ((P.q n).factorial : ℤ) * (dwN D * D.gd * D.bn.natAbs) * (D.θd * 2 ^ P.a n) ^ 2
  BXI : σ BXI = ((P.q n).factorial : ℤ) * (dwN D * D.bd * D.gn)
  HD : σ HD = ((P.q n).factorial : ℤ) * (D.bd * D.gd) * (D.θd * 2 ^ P.a n) ^ 4 *
    (dwN D * D.td) * P.Np n
  HDQ : σ HDQ = σ Ev.HD ^ P.q n
  OFF : σ OFF = σ Ev.ZQ * σ Ev.HDQ + σ Ev.HDQ / 2
  SGN : σ SGN = Int.sign D.bn
  ALP : σ ALP = D.kn * D.ln ^ 2
  BET : σ BET = D.kd * D.ld ^ 2
  CHR : σ CHR = kv (2 ^ P.Wb n) (P.W n) D.Rh 0 (fun i k => (ord0 D.H i k).re)
  CHI : σ CHI = kv (2 ^ P.Wb n) (P.W n) D.Rh 0 (fun i k => (ord0 D.H i k).im)
  PCEN : σ PCEN = ((P.Wb n * ((2 * P.R n + D.Rh) * (1 + P.W n)) : ℕ) : ℤ)
  THD : σ THD = 1
  OFD : σ OFD = ((2 ^ P.Wb n / 2 : ℕ) : ℤ)
  THN : σ THN = ((2 ^ P.Wb n / 2 : ℕ) : ℤ) + D.θn * (D.θd * D.Ah * 2 ^ (2 * P.a n))
  SC : σ SC = D.Nst n (P.Np n)
  OFS : σ OFS = ((P.Wb n * (P.q n * (P.W n * P.W n)) : ℕ) : ℤ)
  NP1 : σ NP1 = ((P.q n + 1 : ℕ) : ℤ)
  LC : σ LC = 0
  CR : σ CR = kv (2 ^ P.Wb n) (P.W n) (P.R n) 0 (fun i k => (ord0 (Cz D P n v) i k).re)
  CI : σ CI = kv (2 ^ P.Wb n) (P.W n) (P.R n) 0 (fun i k => (ord0 (Cz D P n v) i k).im)
  DR : σ DR = kv (2 ^ P.Wb n) (P.W n) (P.R n) 0 (fun i k => (grev (ord0 (Cz D P n v)) i k).re)
  DI : σ DI = kv (2 ^ P.Wb n) (P.W n) (P.R n) 0 (fun i k => (grev (ord0 (Cz D P n v)) i k).im)
  hz : ∀ m ∈ zRegs, σ m = 0


/-! ### Frames of the setup blocks -/

section Frames

variable (D : RDev) (P : EvC) (x : List Bool)

theorem fr11 : ∀ m ∉ [PP, OFS, NP1], sS D P x m = s10 D P x m := fun m hm =>
  SL.eff_frame' _ [PP, OFS, NP1] (by simp +decide) hm _
theorem fr10 : ∀ m ∉ ldRegs, s10 D P x m = s9 D P x m := fun m hm =>
  repG_frame _ _ (fun h => hm (tgt_ld D.w 0 m h)) (fun h => hm (h ▸ by decide)) _ _
theorem fr9 : ∀ m ∉ T_stE, s9 D P x m = s8 D P x m := fun _ hm =>
  SL.eff_frame' _ _ (tgt_stE D) hm _
theorem fr8 : ∀ m, m ≠ HDQ → m ≠ CTR → s8 D P x m = s7 D P x m := fun m h1 h2 =>
  repG_frame _ _ (by simp [bL4, SL.tgt, SInstr.tgt, h1]) h2 _ _
theorem fr7 : ∀ m ∉ [TB, TA, BMU, BNU, BXI, HD, HDQ, CTR], s7 D P x m = s6 D P x m :=
  fun _ hm => SL.eff_frame' _ _ (tgt_st4 D) hm _
theorem fr6 : ∀ m, m ≠ QF → m ≠ CTR → s6 D P x m = s5 D P x m := fun m h1 h2 =>
  repG_frame _ _ (by simp [bL3, SL.tgt, SInstr.tgt, h1]) h2 _ _
theorem fr5 : ∀ m ∉ [CBK, TA, CTR, QF], s5 D P x m = s4 D P x m := fun m hm =>
  SL.eff_frame' _ _ (by simp +decide) hm _
theorem fr4 : ∀ m, m ≠ TA → m ≠ CTR → s4 D P x m = s3 D P x m := fun m h1 h2 =>
  repG_frame _ _ (by simp [bL2, SL.tgt, SInstr.tgt, h1]) h2 _ _
theorem fr3 : ∀ m ∉ [TA, CTR], s3 D P x m = s2 D P x m := fun m hm =>
  SL.eff_frame' _ _ (by simp +decide) hm _
theorem fr2 : ∀ m, m ≠ EX → m ≠ CTR → s2 D P x m = s1 D P x m := fun m h1 h2 =>
  repG_frame _ _ (by simp [bL1, SL.tgt, SInstr.tgt, h1]) h2 _ _

end Frames

set_option maxHeartbeats 16000000 in
theorem sS_vals (D : RDev) (P : EvC) (x : List Bool) (hwa : D.w ≤ P.a x.length)
    (hWb : 1 ≤ P.Wb x.length) (hR0 : D.R0 x.length ≤ P.R x.length) :
    VS D P x.length (val x) (sS D P x) := by
  set n := x.length with hn
  have V := s1_vals D P x hwa hWb hR0
  -- the frames of the later blocks
  have F11 := fr11 D P x
  have F10 := fr10 D P x
  have F9 := fr9 D P x
  have F8 := fr8 D P x
  have F7 := fr7 D P x
  have F6 := fr6 D P x
  have F5 := fr5 D P x
  have F4 := fr4 D P x
  have F3 := fr3 D P x
  have F2 := fr2 D P x
  -- the registers that the later blocks leave unchanged
  have M3 : ∀ m ∉ [EX, CTR, TA], s3 D P x m = s1 D P x m := fun m hm => by
    rw [F3 m (nm_of_sub (by decide) hm), F2 m (ne_of_mem' (by decide) hm) (ne_of_mem' (by decide) hm)]
  have M4 : ∀ m ∉ [EX, CTR, TA], s4 D P x m = s1 D P x m := fun m hm => by
    rw [F4 m (ne_of_mem' (by decide) hm) (ne_of_mem' (by decide) hm), M3 m hm]
  have M5 : ∀ m ∉ [EX, CTR, TA, CBK, QF], s5 D P x m = s1 D P x m := fun m hm => by
    rw [F5 m (nm_of_sub (by decide) hm), M4 m (nm_of_sub (by decide) hm)]
  have M6 : ∀ m ∉ [EX, CTR, TA, CBK, QF], s6 D P x m = s1 D P x m := fun m hm => by
    rw [F6 m (ne_of_mem' (by decide) hm) (ne_of_mem' (by decide) hm), M5 m hm]
  have M7 : ∀ m ∉ [EX, CTR, TA, CBK, QF, TB, BMU, BNU, BXI, HD, HDQ], s7 D P x m = s1 D P x m :=
    fun m hm => by rw [F7 m (nm_of_sub (by decide) hm), M6 m (nm_of_sub (by decide) hm)]
  have M8 : ∀ m ∉ [EX, CTR, TA, CBK, QF, TB, BMU, BNU, BXI, HD, HDQ], s8 D P x m = s1 D P x m :=
    fun m hm => by rw [F8 m (ne_of_mem' (by decide) hm) (ne_of_mem' (by decide) hm), M7 m hm]
  -- the later blocks, read back from the end
  have L9 : ∀ m ∉ ldRegs ++ [PP, OFS, NP1], sS D P x m = s9 D P x m := fun m hm => by
    rw [F11 m (nm_of_sub (by decide) hm), F10 m (nm_of_sub (by decide) hm)]
  have L8 : ∀ m ∉ T_stE ++ ldRegs ++ [PP, OFS, NP1], sS D P x m = s8 D P x m := fun m hm => by
    rw [L9 m (nm_of_sub (by decide) hm), F9 m (nm_of_sub (by decide) hm)]
  have L7 : ∀ m ∉ [HDQ, CTR] ++ T_stE ++ ldRegs ++ [PP, OFS, NP1], sS D P x m = s7 D P x m :=
    fun m hm => by
      rw [L8 m (nm_of_sub (by decide) hm),
        F8 m (ne_of_mem' (by decide) hm) (ne_of_mem' (by decide) hm)]
  have L5 : ∀ m ∉ [CBK, TA, CTR, QF, TB, BMU, BNU, BXI, HD, HDQ] ++ T_stE ++ ldRegs ++
      [PP, OFS, NP1], sS D P x m = s5 D P x m := fun m hm => by
    rw [L7 m (nm_of_sub (by decide) hm), F7 m (nm_of_sub (by decide) hm),
      F6 m (ne_of_mem' (by decide) hm) (ne_of_mem' (by decide) hm)]
  have L1 : ∀ m ∉ [EX, CTR, TA, CBK, QF, TB, BMU, BNU, BXI, HD, HDQ] ++ T_stE ++ ldRegs ++
      [PP, OFS, NP1], sS D P x m = s1 D P x m := fun m hm => by
    rw [L8 m (nm_of_sub (by decide) hm), M8 m (nm_of_sub (by decide) hm)]
  -- loop 1: the excess of the packed words
  have a1 : s2 D P x EX = hornE (s1 D P x XX) (s1 D P x HLF) (s1 D P x EX) (P.Mv n) :=
    (iter_ex EX (by decide) (by decide) (by decide) (by decide) (s1 D P x) V.O1 (P.Mv n)).1
  have hXX : s1 D P x XX = ((2 ^ P.Wb n : ℕ) : ℤ) := by rw [V.XX]; push_cast; rfl
  have b2EX : s2 D P x EX = (excess (2 ^ P.Wb n) (P.Mv n) : ℕ) := by
    rw [a1, hXX, V.HLF, V.EX, hornE_excess]
  -- stage 3b and loop 2
  obtain ⟨b3TA, b3CTR⟩ := st3b_vals (s2 D P x)
  have hO3 : s3 D P x O1 = 1 := by rw [M3 _ (by decide), V.O1]
  have a4 : s4 D P x TA = hornE (s3 D P x XX) (s3 D P x HLF) (s3 D P x TA) (P.W n * P.W n) :=
    (iter_ex TA (by decide) (by decide) (by decide) (by decide) (s3 D P x) hO3 _).1
  have a4c : s4 D P x CTR = s3 D P x CTR - (P.W n * P.W n : ℕ) :=
    (iter_ex TA (by decide) (by decide) (by decide) (by decide) (s3 D P x) hO3 _).2.1
  have b4TA : s4 D P x TA = (excess (2 ^ P.Wb n) (P.W n * P.W n) : ℕ) := by
    rw [a4, M3 _ (by decide), M3 _ (by decide), hXX, V.HLF, show s3 D P x TA = 0 from b3TA,
      hornE_excess]
  -- stage 3c and loop 3
  have hO4 : s4 D P x O1 = 1 := by rw [M4 _ (by decide), V.O1]
  obtain ⟨b5CBK, b5TA, b5CTR, b5QF⟩ := st3c_vals (s4 D P x) hO4
  have hO5 : s5 D P x O1 = 1 := by rw [M5 _ (by decide), V.O1]
  have hc5 : s5 D P x CTR = (P.q n : ℕ) := by
    rw [show s5 D P x CTR = s4 D P x QQ from b5CTR, M4 _ (by decide), V.QQ]
  obtain ⟨a6, a6c, -⟩ := iter_fact (s5 D P x) hO5 (P.q n) hc5 (P.q n) le_rfl
  have b6QF : s6 D P x QF = ((P.q n).factorial : ℤ) := by
    rw [show s6 D P x QF = _ from a6, show s5 D P x QF = 1 from b5QF, Nat.descFactorial_self,
      one_mul]
  -- stage 4 and loop 4
  have hO6 : s6 D P x O1 = 1 := by rw [M6 _ (by decide), V.O1]
  obtain ⟨b7BMU, b7BNU, b7BXI, b7HD, b7HDQ, b7CTR, -, -⟩ := st4_vals D (s6 D P x) hO6
  have hO7 : s7 D P x O1 = 1 := by rw [M7 _ (by decide), V.O1]
  have a8 : s8 D P x HDQ = s7 D P x HDQ * s7 D P x HD ^ P.q n :=
    (iter_pow HDQ HD (by decide) (by decide) (by decide) (by decide) (s7 D P x) hO7 _).1
  have b8HD : s8 D P x HD = s7 D P x HD := F8 _ (by decide) (by decide)
  -- stage 5, the detector and the loader counter
  have hO8 : s8 D P x O1 = 1 := by rw [M8 _ (by decide), V.O1]
  obtain ⟨u1OFF, u1REM, u1TA, u1TB, u1TC⟩ := st5_vals (s8 D P x) hO8
  set u1 := SL.eff st5 (s8 D P x) with hu1
  have Fu1 : ∀ m ∉ [TA, TB, TC3, REM, OFF], u1 m = s8 D P x m := fun m hm =>
    SL.eff_frame' _ _ (by simp +decide) hm _
  have hdet := detL_kv D (P.Wb n) (P.W n) u1 (by rw [Fu1 _ (by decide), hO8])
    (by rw [Fu1 _ (by decide), M8 _ (by decide), V.WB])
    (by rw [Fu1 _ (by decide), M8 _ (by decide), V.WBW]) u1TA u1TB u1TC
    (by rw [Fu1 _ (by decide), M8 _ (by decide), V.fr _ (by decide)])
    (by rw [Fu1 _ (by decide), M8 _ (by decide), V.fr _ (by decide)])
  have hs9 : s9 D P x = SL.eff [SInstr.mov CNT KM0] (SL.eff (detL D) u1) := by
    rw [hu1]; simp only [s9, stE, SL.eff_append]
  have G9 : ∀ m, m ≠ CNT → s9 D P x m = SL.eff (detL D) u1 m := fun m hm => by
    rw [hs9]; simp only [SL.eff, SInstr.eff, fMov, Function.update_apply, if_neg hm]
  have b9CNT : s9 D P x CNT = SL.eff (detL D) u1 KM0 := by
    rw [hs9]; simp only [SL.eff, SInstr.eff, fMov, Function.update_apply, if_true]
  have G9u : ∀ m, m ≠ CNT → m ≠ CHR → m ≠ CHI → s9 D P x m = u1 m := fun m h1 h2 h3 => by
    rw [G9 m h1, hdet, Function.update_apply, if_neg h3, Function.update_apply, if_neg h2]
  -- the loader
  have hS9 : ∀ m ∉ [EX, CTR, TA, CBK, QF, TB, BMU, BNU, BXI, HD, HDQ] ++ T_stE,
      s9 D P x m = s1 D P x m := fun m hm => by
    rw [G9u m (ne_of_mem' (by decide) hm) (ne_of_mem' (by decide) hm) (ne_of_mem' (by decide) hm),
      Fu1 m (nm_of_sub (by decide) hm), M8 m (nm_of_sub (by decide) hm)]
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, -⟩ := ldIter D.w 0 (D.R0 n) (P.R n) (P.W n) (P.Wb n) (val x)
    (D.θd * 2 ^ (P.a n - D.w)) (s9 D P x) D.hw hR0 (by rw [hS9 _ (by decide), V.O1])
    (by rw [hS9 _ (by decide), V.ZR]) (by rw [hS9 _ (by decide), V.fr _ (by decide)])
    (by rw [hS9 _ (by decide), V.R02]) (by rw [hS9 _ (by decide), V.W1])
    (by rw [hS9 _ (by decide), V.WB]) (by rw [hS9 _ (by decide), V.OF0])
    (by rw [hS9 _ (by decide), V.D2B]) (by rw [hS9 _ (by decide), V.WD2])
    (by rw [hS9 _ (by decide), V.WD1]) (by rw [hS9 _ (by decide), V.HW])
    (by rw [hS9 _ (by decide), V.SCL]) (by rw [hS9 _ (by decide), V.INP])
    (by
      intro m hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rw [hS9 _ (by decide), V.fr _ (by decide)])
    _ le_rfl
  -- the final block
  have dPP : sS D P x PP = 0 := by
    simp +decide only [sS, stF, SL.eff, SInstr.eff, fClr, fMul, fMov, Function.update_apply,
      if_true, if_false]
  have dOFS : sS D P x OFS = s10 D P x QQ * s10 D P x WW := by
    simp +decide only [sS, stF, SL.eff, SInstr.eff, fClr, fMul, fMov, Function.update_apply,
      if_true, if_false]
  have dNP1 : sS D P x NP1 = s10 D P x QP1 := by
    simp +decide only [sS, stF, SL.eff, SInstr.eff, fClr, fMul, fMov, Function.update_apply,
      if_true, if_false]
  have h10 : ∀ m ∉ [EX, CTR, TA, CBK, QF, TB, BMU, BNU, BXI, HD, HDQ] ++ T_stE ++ ldRegs,
      s10 D P x m = s1 D P x m := fun m hm => by
    rw [F10 m (nm_of_sub (by decide) hm), hS9 m (nm_of_sub (by decide) hm)]
  have hCR9 : s9 D P x CR = 0 := by rw [hS9 _ (by decide), V.fr _ (by decide)]
  have hCI9 : s9 D P x CI = 0 := by rw [hS9 _ (by decide), V.fr _ (by decide)]
  have hDR9 : s9 D P x DR = 0 := by rw [hS9 _ (by decide), V.fr _ (by decide)]
  have hDI9 : s9 D P x DI = 0 := by rw [hS9 _ (by decide), V.fr _ (by decide)]
  obtain ⟨k1, k2, k3, k4⟩ := ld_kv D.w (D.R0 n) (P.R n) (P.W n) (P.Wb n) (val x)
    (D.θd * 2 ^ (P.a n - D.w)) hR0
  have hz9 : ∀ m ∈ [I1, I2, P0, BV, E1, WCR, WCI, XT, YT, YT2], s10 D P x m = 0 := c7
  have hCNT : s10 D P x CNT = 0 := by
    have e : s10 D P x CNT = s9 D P x CNT - ((2 * D.R0 n + 1) * (2 * D.R0 n + 1) : ℕ) := c6
    rw [e, b9CNT, hdet, Function.update_apply, if_neg (by decide), Function.update_apply,
      if_neg (by decide), Fu1 _ (by decide), M8 _ (by decide), V.KM0, sub_self]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [L1 O1 (by decide), V.O1]
  · rw [L1 ZR (by decide), V.ZR]
  · rw [L5 EX (by decide), F5 EX (by decide), F4 EX (by decide) (by decide), F3 EX (by decide),
      b2EX]
  · rw [L1 WB (by decide), V.WB]
  · rw [L1 W1 (by decide), V.W1]
  · rw [L1 R2 (by decide), V.R2]
  · rw [L1 RR (by decide), V.RR]
  · rw [L1 D2B (by decide), V.D2B]
  · rw [L1 C4 (by decide), V.C4]
  · rw [L1 WW (by decide), V.WW]
  · rw [L1 MSK (by decide), V.MSK]
  · rw [L1 HLF (by decide), V.HLF]
  · rw [L1 KM (by decide), V.KM]
  · rw [L1 QQ (by decide), V.QQ]
  · rw [L1 QP1 (by decide), V.QP1]
  · rw [L1 WBB (by decide), V.WBB]
  · rw [L1 MSB (by decide), V.MSB]
  · rw [L1 HLB (by decide), V.HLB]
  · rw [L7 CBK (by decide), F7 CBK (by decide), F6 CBK (by decide) (by decide),
      show s5 D P x CBK = _ from b5CBK, M4 HLB (by decide), b4TA, V.HLB]
  · rw [L1 ZQ (by decide), V.ZQ]
  · rw [L7 BMU (by decide), show s7 D P x BMU = _ from b7BMU, b6QF, M6 A4 (by decide), V.A4]
  · rw [L7 BNU (by decide), show s7 D P x BNU = _ from b7BNU, b6QF, M6 A2 (by decide), V.A2]
  · rw [L7 BXI (by decide), show s7 D P x BXI = _ from b7BXI, b6QF]
  · rw [L7 HD (by decide), show s7 D P x HD = _ from b7HD, b6QF, M6 A4 (by decide), V.A4,
      M6 NPR (by decide), V.NPR]
  · rw [L8 HDQ (by decide), a8, L7 HD (by decide), show s7 D P x HDQ = 1 from b7HDQ, one_mul]
  · rw [L9 OFF (by decide), G9u OFF (by decide) (by decide) (by decide),
      show u1 OFF = _ from u1OFF, L8 ZQ (by decide), L8 HDQ (by decide)]
  · rw [L1 SGN (by decide), V.SGN]
  · rw [L1 ALP (by decide), V.ALP]
  · rw [L1 BET (by decide), V.BET]
  · rw [L9 CHR (by decide), G9 CHR (by decide), hdet, Function.update_apply, if_neg (by decide),
      Function.update_apply, if_pos rfl]
  · rw [L9 CHI (by decide), G9 CHI (by decide), hdet, Function.update_apply, if_pos rfl]
  · rw [L1 PCEN (by decide), V.PCEN]
  · rw [L1 THD (by decide), V.THD]
  · rw [L1 OFD (by decide), V.OFD]
  · rw [L1 THN (by decide), V.THN]
  · rw [L1 SC (by decide), V.SC]
  · rw [dOFS, h10 QQ (by decide), h10 WW (by decide), V.QQ, V.WW]; push_cast; ring
  · rw [dNP1, h10 QP1 (by decide), V.QP1]
  · rw [L1 LC (by decide), V.fr _ (by decide)]
  · rw [F11 CR (by decide), show s10 D P x CR = _ from c1, hCR9, zero_add, k1]; rfl
  · rw [F11 CI (by decide), show s10 D P x CI = _ from c3, hCI9, zero_add, k2]; rfl
  · rw [F11 DR (by decide), show s10 D P x DR = _ from c2, hDR9, zero_add, k3]; rfl
  · rw [F11 DI (by decide), show s10 D P x DI = _ from c4, hDI9, zero_add, k4]; rfl
  · intro m hm
    simp only [zRegs, List.mem_cons, List.not_mem_nil, or_false] at hm
    repeat' (obtain rfl | hm := hm; · first
      | (rw [L1 _ (by decide), V.fr _ (by decide)])
      | (rw [F11 _ (by decide)]; exact hz9 _ (by decide))
      | (rw [F11 _ (by decide)]; exact hCNT)
      | exact dPP
      | (rw [L9 REM (by decide), G9u REM (by decide) (by decide) (by decide)]; exact u1REM))

end PVNP.Discrete.SweepReg.Ev
