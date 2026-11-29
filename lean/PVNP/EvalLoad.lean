import PVNP.EvalStages

/-!
# The loader

The loader reads the input as `w`-bit words and writes the scaled initial data into the packed
data registers of the evaluator: for the data mode `j` of `box R₀` (row-major), the words `2j`
and `2j + 1` give the real and imaginary parts; the real and imaginary parts are written at the
position of the mode in the packed layout of `box R` (registers `CR, CI`) and, conjugated, at the
position of the reflected mode (registers `DR, DI`).
-/

namespace PVNP.Discrete.SweepReg.Ev

open PVNP.Discrete PVNP.Discrete.Sweep PVNP.Discrete.SweepArith PVNP.Discrete.SweepReg RProg
open PVNP.Eval
open PVNP.Torus (Z2)

/-- **One pass of the loader** for the data mode `j = PP`. -/
def ldBody (w M : ℕ) : List SInstr :=
  [SInstr.div I2 I1 PP R02, SInstr.mul P0 W1 I2, SInstr.add P0 P0 I1, SInstr.mul P0 WB P0,
   SInstr.add P0 P0 OF0, SInstr.sub BV D2B P0, SInstr.mul E1 PP WD2,
   SInstr.crd WCR INP ZR E1 MW HW w M, SInstr.add WCR WCR HW, SInstr.mul XT WCR SCL,
   SInstr.cwr CR XT P0, SInstr.cwr DR XT BV, SInstr.add E1 E1 WD1,
   SInstr.crd WCI INP ZR E1 MW HW w M, SInstr.add WCI WCI HW, SInstr.mul YT WCI SCL,
   SInstr.cwr CI YT P0, SInstr.sub YT2 ZR YT, SInstr.cwr DI YT2 BV, SInstr.add PP PP O1,
   SInstr.clr I1, SInstr.clr I2, SInstr.clr P0, SInstr.clr BV, SInstr.clr E1, SInstr.clr WCR,
   SInstr.clr WCI, SInstr.clr XT, SInstr.clr YT, SInstr.clr YT2]

/-- The `i`-th `w`-bit word of `v`. -/
def wd (v w i : ℕ) : ℕ := v / 2 ^ (i * w) % 2 ^ w

theorem ex_add_neg {W s : ℕ} {k : Z2} (hk : k ∈ box s) :
    ex W s 0 k + ex W s 0 (-k) = 2 * s * (1 + W) := by
  rw [mem_box] at hk
  simp only [ex, Prod.fst_neg, Prod.snd_neg, zero_mul, zero_add]
  have h1 : (k.1 + s).toNat + (-k.1 + s).toNat = 2 * s := by omega
  have h2 : (k.2 + s).toNat + (-k.2 + s).toNat = 2 * s := by omega
  calc (k.1 + s).toNat + W * (k.2 + s).toNat + ((-k.1 + s).toNat + W * (-k.2 + s).toNat)
      = ((k.1 + s).toNat + (-k.1 + s).toNat) + W * ((k.2 + s).toNat + (-k.2 + s).toNat) := by ring
    _ = 2 * s * (1 + W) := by rw [h1, h2]; ring

set_option maxHeartbeats 8000000 in
/-- **One pass of the loader.** -/
theorem ldPass (w M R0 R W Wb j v : ℕ) (sc : ℤ) (τ : Fin KK → ℤ) (hw : 1 ≤ w) (hRR : R0 ≤ R)
    (hj : j < (2 * R0 + 1) * (2 * R0 + 1))
    (hO : τ O1 = 1) (hZR : τ ZR = 0) (hPP : τ PP = j) (hR02 : τ R02 = 2 * R0 + 1)
    (hW1 : τ W1 = W) (hWB : τ WB = Wb) (hOF : τ OF0 = Wb * ((R - R0) * (1 + W) : ℕ))
    (hD2B : τ D2B = ((Wb * (2 * R * (1 + W)) : ℕ) : ℤ)) (hWD2 : τ WD2 = 2 * w)
    (hWD1 : τ WD1 = w) (hHW : τ HW = 2 ^ (w - 1)) (hSC : τ SCL = sc) (hIN : τ INP = v)
    (h0 : ∀ m ∈ [I1, I2, P0, BV, E1, WCR, WCI, XT, YT, YT2], τ m = 0) :
    let τ' := SL.eff (ldBody w M) τ
    τ' CR = τ CR + sc * wd v w (2 * j) * 2 ^ (Wb * ex W R 0 (modeOf R0 j)) ∧
    τ' DR = τ DR + sc * wd v w (2 * j) * 2 ^ (Wb * ex W R 0 (-modeOf R0 j)) ∧
    τ' CI = τ CI + sc * wd v w (2 * j + 1) * 2 ^ (Wb * ex W R 0 (modeOf R0 j)) ∧
    τ' DI = τ DI + -(sc * wd v w (2 * j + 1)) * 2 ^ (Wb * ex W R 0 (-modeOf R0 j)) ∧
    τ' PP = j + 1 ∧ (∀ m ∈ [I1, I2, P0, BV, E1, WCR, WCI, XT, YT, YT2], τ' m = 0) := by
  intro τ'
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h0 ⊢
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10⟩ := h0
  have hk : modeOf R0 j ∈ box R := box_mono hRR (modeOf_mem R0 j hj)
  have g1 : ((v : ℤ) + 0).toNat = v := by simp
  have g2 : ((j : ℤ) * (2 * (w : ℤ))).toNat = 2 * j * w := by
    rw [show (j : ℤ) * (2 * (w : ℤ)) = ((2 * j * w : ℕ) : ℤ) by push_cast; ring]
    exact Int.toNat_natCast _
  have g3 : ((j : ℤ) * (2 * (w : ℤ)) + (w : ℤ)).toNat = (2 * j + 1) * w := by
    rw [show (j : ℤ) * (2 * (w : ℤ)) + (w : ℤ) = (((2 * j + 1) * w : ℕ) : ℤ) by push_cast; ring]
    exact Int.toNat_natCast _
  have g4 : (((2 ^ w / 2 : ℕ)) : ℤ) = 2 ^ (w - 1) := by
    obtain ⟨u, rfl⟩ : ∃ u, w = u + 1 := ⟨w - 1, by omega⟩
    rw [pow_succ, Nat.mul_div_cancel _ (by norm_num), Nat.add_sub_cancel]; push_cast; rfl
  have g5 : ((Wb : ℤ) * ((W : ℤ) * ((j : ℤ) / (2 * (R0 : ℤ) + 1)) + (j : ℤ) % (2 * (R0 : ℤ) + 1)) +
      (Wb : ℤ) * (((R - R0) * (1 + W) : ℕ) : ℤ)) = ((Wb * ex W R 0 (modeOf R0 j) : ℕ) : ℤ) := by
    rw [ex_modeOf W R R0 0 j hRR]
    push_cast [Nat.cast_sub hRR]
    ring
  have hex := ex_add_neg (W := W) hk
  have g6 : (((Wb * (2 * R * (1 + W)) : ℕ) : ℤ) - ((Wb : ℤ) * ((W : ℤ) * ((j : ℤ) /
      (2 * (R0 : ℤ) + 1)) + (j : ℤ) % (2 * (R0 : ℤ) + 1)) + (Wb : ℤ) * (((R - R0) * (1 + W) : ℕ) :
      ℤ))) = ((Wb * ex W R 0 (-modeOf R0 j) : ℕ) : ℤ) := by
    rw [g5, ← hex]; push_cast; ring
  simp +decide only [τ', ldBody, SL.eff, SInstr.eff, fCdiv, fMul, fAdd, fSub, fCrd, fCwr, fClr,
    Function.update_apply, if_true, if_false, hO, hZR, hPP, hR02, hW1, hWB, hOF, hD2B, hWD2,
    hWD1, hHW, hSC, hIN, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10]
  rw [g1, g2, g3, g4, g6, g5, Int.toNat_natCast, Int.toNat_natCast]
  refine ⟨by unfold wd; ring, by unfold wd; ring, by unfold wd; ring, by unfold wd; ring, ?_⟩
  repeat' constructor

/-- The registers the loader writes. -/
def ldRegs : List (Fin KK) := [CR, DR, CI, DI, PP, CNT, I1, I2, P0, BV, E1, WCR, WCI, XT, YT, YT2]

theorem ldBody_frame (w M : ℕ) (τ : Fin KK → ℤ) {m : Fin KK} (hm : m ∉ ldRegs) :
    SL.eff (ldBody w M) τ m = τ m := by
  refine SL.eff_frame _ ?_ τ
  simp only [ldRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
  simp only [ldBody, SL.tgt, SInstr.tgt, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false, not_or]
  tauto

theorem ldBody_frame' (w M : ℕ) (τ : Fin KK → ℤ) : SL.eff (ldBody w M) τ CNT = τ CNT :=
  SL.eff_frame _ (by simp +decide [ldBody, SL.tgt, SInstr.tgt]) τ

set_option maxHeartbeats 8000000 in
/-- **The loader loop after `i` passes.** -/
theorem ldIter (w M R0 R W Wb v : ℕ) (sc : ℤ) (σ : Fin KK → ℤ) (hw : 1 ≤ w) (hRR : R0 ≤ R)
    (hO : σ O1 = 1) (hZR : σ ZR = 0) (hPP : σ PP = 0) (hR02 : σ R02 = 2 * R0 + 1)
    (hW1 : σ W1 = W) (hWB : σ WB = Wb) (hOF : σ OF0 = Wb * ((R - R0) * (1 + W) : ℕ))
    (hD2B : σ D2B = ((Wb * (2 * R * (1 + W)) : ℕ) : ℤ)) (hWD2 : σ WD2 = 2 * w)
    (hWD1 : σ WD1 = w) (hHW : σ HW = 2 ^ (w - 1)) (hSC : σ SCL = sc) (hIN : σ INP = v)
    (h0 : ∀ m ∈ [I1, I2, P0, BV, E1, WCR, WCI, XT, YT, YT2], σ m = 0) :
    ∀ i, i ≤ (2 * R0 + 1) * (2 * R0 + 1) →
      let τ := (repG CNT (ldBody w M))^[i] σ
      τ CR = σ CR + ∑ j ∈ Finset.range i, sc * wd v w (2 * j) * 2 ^ (Wb * ex W R 0 (modeOf R0 j)) ∧
      τ DR = σ DR + ∑ j ∈ Finset.range i,
        sc * wd v w (2 * j) * 2 ^ (Wb * ex W R 0 (-modeOf R0 j)) ∧
      τ CI = σ CI + ∑ j ∈ Finset.range i,
        sc * wd v w (2 * j + 1) * 2 ^ (Wb * ex W R 0 (modeOf R0 j)) ∧
      τ DI = σ DI + ∑ j ∈ Finset.range i,
        -(sc * wd v w (2 * j + 1)) * 2 ^ (Wb * ex W R 0 (-modeOf R0 j)) ∧
      τ PP = i ∧ τ CNT = σ CNT - i ∧
      (∀ m ∈ [I1, I2, P0, BV, E1, WCR, WCI, XT, YT, YT2], τ m = 0) ∧
      (∀ m, m ∉ ldRegs → τ m = σ m)
  | 0, _ => by
    refine ⟨by simp, by simp, by simp, by simp, by simp [hPP], by simp, ?_, fun _ _ => rfl⟩
    simpa using h0
  | i + 1, hi => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ :=
      ldIter w M R0 R W Wb v sc σ hw hRR hO hZR hPP hR02 hW1 hWB hOF hD2B hWD2 hWD1 hHW hSC hIN h0
        i (by omega)
    simp only [Function.iterate_succ_apply']
    set τ := (repG CNT (ldBody w M))^[i] σ with hτ
    have f : ∀ m, m ∉ ldRegs → τ m = σ m := a8
    have p := ldPass w M R0 R W Wb i v sc τ hw hRR (by omega)
      (by rw [f O1 (by decide)]; exact hO) (by rw [f ZR (by decide)]; exact hZR) a5
      (by rw [f R02 (by decide)]; exact hR02) (by rw [f W1 (by decide)]; exact hW1)
      (by rw [f WB (by decide)]; exact hWB) (by rw [f OF0 (by decide)]; exact hOF)
      (by rw [f D2B (by decide)]; exact hD2B) (by rw [f WD2 (by decide)]; exact hWD2)
      (by rw [f WD1 (by decide)]; exact hWD1) (by rw [f HW (by decide)]; exact hHW)
      (by rw [f SCL (by decide)]; exact hSC) (by rw [f INP (by decide)]; exact hIN) a7
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := p
    have hO' : SL.eff (ldBody w M) τ O1 = 1 := by
      rw [ldBody_frame w M τ (by decide), f O1 (by decide), hO]
    have hC : SL.eff (ldBody w M) τ CNT = τ CNT := ldBody_frame' w M τ
    have G : ∀ m, m ≠ CNT → repG CNT (ldBody w M) τ m = SL.eff (ldBody w M) τ m := by
      intro m hm
      simp only [repG, SL.eff_append, SL.eff, SInstr.eff, fSub, Function.update_apply, if_neg hm]
    have GC : repG CNT (ldBody w M) τ CNT = τ CNT - 1 := by
      simp only [repG, SL.eff_append, SL.eff, SInstr.eff, fSub, Function.update_apply, if_true]
      rw [hC, hO']
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun m hm => ?_⟩
    · rw [G CR (by decide), p1, a1, Finset.sum_range_succ]; ring
    · rw [G DR (by decide), p2, a2, Finset.sum_range_succ]; ring
    · rw [G CI (by decide), p3, a3, Finset.sum_range_succ]; ring
    · rw [G DI (by decide), p4, a4, Finset.sum_range_succ]; ring
    · rw [G PP (by decide), p5]; push_cast; ring
    · rw [GC, a6]; push_cast; ring
    · intro m hm
      have hmC : m ≠ CNT := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [G m hmC]; exact p6 m hm
    · have hmC : m ≠ CNT := by
        intro h; apply hm; rw [h]; simp [ldRegs]
      rw [G m hmC, ldBody_frame w M τ hm, f m hm]

/-- The integer initial data written by the loader. -/
def Cini (w R0 v : ℕ) (sc : ℤ) : Z2 → GaussianInt := fun k =>
  if k ∈ box R0 then ⟨sc * wd v w (2 * RDev.idx R0 k), sc * wd v w (2 * RDev.idx R0 k + 1)⟩ else 0

theorem idx_modeOf (R0 j : ℕ) (_hj : j < (2 * R0 + 1) * (2 * R0 + 1)) :
    RDev.idx R0 (modeOf R0 j) = j := by
  simp only [RDev.idx, modeOf]
  have h1 : j % (2 * R0 + 1) < 2 * R0 + 1 := Nat.mod_lt _ (by omega)
  have e1 : (((j % (2 * R0 + 1) : ℕ) : ℤ) - R0 + R0).toNat = j % (2 * R0 + 1) := by
    rw [sub_add_cancel, Int.toNat_natCast]
  have e2 : (((j / (2 * R0 + 1) : ℕ) : ℤ) - R0 + R0).toNat = j / (2 * R0 + 1) := by
    rw [sub_add_cancel, Int.toNat_natCast]
  rw [e1, e2]
  exact Nat.mod_add_div j (2 * R0 + 1)

/-- **The loaded registers are the packed initial data and their reflection.** -/
theorem ld_kv (w R0 R W Wb v : ℕ) (sc : ℤ) (hRR : R0 ≤ R) :
    (∑ j ∈ Finset.range ((2 * R0 + 1) * (2 * R0 + 1)),
        sc * wd v w (2 * j) * 2 ^ (Wb * ex W R 0 (modeOf R0 j)) =
      kv (2 ^ Wb) W R 0 (fun i k => (ord0 (Cini w R0 v sc) i k).re)) ∧
    (∑ j ∈ Finset.range ((2 * R0 + 1) * (2 * R0 + 1)),
        sc * wd v w (2 * j + 1) * 2 ^ (Wb * ex W R 0 (modeOf R0 j)) =
      kv (2 ^ Wb) W R 0 (fun i k => (ord0 (Cini w R0 v sc) i k).im)) ∧
    (∑ j ∈ Finset.range ((2 * R0 + 1) * (2 * R0 + 1)),
        sc * wd v w (2 * j) * 2 ^ (Wb * ex W R 0 (-modeOf R0 j)) =
      kv (2 ^ Wb) W R 0 (fun i k => (grev (ord0 (Cini w R0 v sc)) i k).re)) ∧
    (∑ j ∈ Finset.range ((2 * R0 + 1) * (2 * R0 + 1)),
        -(sc * wd v w (2 * j + 1)) * 2 ^ (Wb * ex W R 0 (-modeOf R0 j)) =
      kv (2 ^ Wb) W R 0 (fun i k => (grev (ord0 (Cini w R0 v sc)) i k).im)) := by
  have hsub : box R0 ⊆ box R := box_mono hRR
  -- reindex the loader's sums over `box R₀`, then extend to `box R`
  have key : ∀ (F : Z2 → ℤ), (∀ k ∉ box R0, F k = 0) →
      ∑ j ∈ Finset.range ((2 * R0 + 1) * (2 * R0 + 1)), F (modeOf R0 j) = ∑ k ∈ box R, F k := by
    intro F hF
    rw [← sum_box_eq R0 F]
    exact Finset.sum_subset hsub fun k _ hk => hF k hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [kv_zero_eq, ← key (fun k => (ord0 (Cini w R0 v sc) 0 k).re * ((2 ^ Wb : ℕ) : ℤ) ^ ex W R 0 k)
      (fun k hk => by simp [ord0, Cini, hk])]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    simp only [ord0, Cini, if_true, if_pos (modeOf_mem R0 j hj'), idx_modeOf R0 j hj', pow_ex]
  · rw [kv_zero_eq, ← key (fun k => (ord0 (Cini w R0 v sc) 0 k).im * ((2 ^ Wb : ℕ) : ℤ) ^ ex W R 0 k)
      (fun k hk => by simp [ord0, Cini, hk])]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    simp only [ord0, Cini, if_true, if_pos (modeOf_mem R0 j hj'), idx_modeOf R0 j hj', pow_ex]
  · have e : ∑ k ∈ box R, (grev (ord0 (Cini w R0 v sc)) 0 k).re * ((2 ^ Wb : ℕ) : ℤ) ^ ex W R 0 k =
        ∑ k ∈ box R, (Cini w R0 v sc k).re * ((2 ^ Wb : ℕ) : ℤ) ^ ex W R 0 (-k) := by
      rw [← Ev.sum_box_neg R]
      exact Finset.sum_congr rfl fun k _ => by simp [grev, ord0]
    rw [kv_zero_eq, e, ← key (fun k => (Cini w R0 v sc k).re * ((2 ^ Wb : ℕ) : ℤ) ^ ex W R 0 (-k))
      (fun k hk => by simp [Cini, hk])]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    simp only [Cini, if_pos (modeOf_mem R0 j hj'), idx_modeOf R0 j hj', pow_ex]
  · have e : ∑ k ∈ box R, (grev (ord0 (Cini w R0 v sc)) 0 k).im * ((2 ^ Wb : ℕ) : ℤ) ^ ex W R 0 k =
        ∑ k ∈ box R, -(Cini w R0 v sc k).im * ((2 ^ Wb : ℕ) : ℤ) ^ ex W R 0 (-k) := by
      rw [← Ev.sum_box_neg R]
      exact Finset.sum_congr rfl fun k _ => by simp [grev, ord0]
    rw [kv_zero_eq, e, ← key (fun k => -(Cini w R0 v sc k).im * ((2 ^ Wb : ℕ) : ℤ) ^ ex W R 0 (-k))
      (fun k hk => by simp [Cini, hk])]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    simp only [Cini, if_pos (modeOf_mem R0 j hj'), idx_modeOf R0 j hj', pow_ex]

set_option maxHeartbeats 8000000 in
/-- **The preconditions of one loader pass.** -/
theorem ldPass_pre (w M R0 R W Wb j v N : ℕ) (τ : Fin KK → ℤ) (hw : 1 ≤ w) (hRR : R0 ≤ R)
    (hj : j < (2 * R0 + 1) * (2 * R0 + 1))
    (hO : τ O1 = 1) (hZR : τ ZR = 0) (hPP : τ PP = j) (hR02 : τ R02 = 2 * R0 + 1)
    (hW1 : τ W1 = W) (hWB : τ WB = Wb) (hOF : τ OF0 = Wb * ((R - R0) * (1 + W) : ℕ))
    (hD2B : τ D2B = ((Wb * (2 * R * (1 + W)) : ℕ) : ℤ)) (hWD2 : τ WD2 = 2 * w)
    (hWD1 : τ WD1 = w) (hHW : τ HW = 2 ^ (w - 1)) (hMW : τ MW = 2 ^ w - 1) (hIN : τ INP = v)
    (hS1 : τ S1 = 0) (hS2 : τ S2 = 0) (hS3 : τ S3 = 0) (hS4 : τ S4 = 0)
    (h0 : ∀ m ∈ [I1, I2, P0, BV, E1, WCR, WCI, XT, YT, YT2], τ m = 0)
    (h1N : 1 ≤ N) (hR0N : 2 * R0 + 1 < 2 ^ N) (hjN : 2 * j < 2 ^ N) (hwN : w ≤ N)
    (hMN : (2 ^ w) ^ M ≤ 2 ^ N) (hvM : v < (2 ^ w) ^ M) (hjM : 2 * j + 1 < M)
    (hp1 : Wb * ex W R 0 (modeOf R0 j) ≤ N) (hp2 : Wb * ex W R 0 (-modeOf R0 j) ≤ N) :
    SL.pre (ldBody w M) N τ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h0
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10⟩ := h0
  have hk : modeOf R0 j ∈ box R := box_mono hRR (modeOf_mem R0 j hj)
  have hex := ex_add_neg (W := W) hk
  have g4 : (((2 ^ w / 2 : ℕ)) : ℤ) = 2 ^ (w - 1) := by
    obtain ⟨u, rfl⟩ : ∃ u, w = u + 1 := ⟨w - 1, by omega⟩
    rw [pow_succ, Nat.mul_div_cancel _ (by norm_num), Nat.add_sub_cancel]; push_cast; rfl
  have g7 : (((2 ^ w - 1 : ℕ)) : ℤ) = 2 ^ w - 1 := by
    rw [Nat.cast_sub (Nat.one_le_two_pow)]; push_cast; rfl
  have g5 : ((Wb : ℤ) * ((W : ℤ) * ((j : ℤ) / (2 * (R0 : ℤ) + 1)) + (j : ℤ) % (2 * (R0 : ℤ) + 1)) +
      (Wb : ℤ) * (((R - R0) * (1 + W) : ℕ) : ℤ)) = ((Wb * ex W R 0 (modeOf R0 j) : ℕ) : ℤ) := by
    rw [ex_modeOf W R R0 0 j hRR]
    push_cast [Nat.cast_sub hRR]
    ring
  have g6 : (((Wb * (2 * R * (1 + W)) : ℕ) : ℤ) - ((Wb : ℤ) * ((W : ℤ) * ((j : ℤ) /
      (2 * (R0 : ℤ) + 1)) + (j : ℤ) % (2 * (R0 : ℤ) + 1)) + (Wb : ℤ) * (((R - R0) * (1 + W) : ℕ) :
      ℤ))) = ((Wb * ex W R 0 (-modeOf R0 j) : ℕ) : ℤ) := by
    rw [g5, ← hex]; push_cast; ring
  have hv0 : ((v : ℤ) + 0) = ((v : ℕ) : ℤ) := by ring
  simp +decide only [ldBody, SL.pre, SInstr.pre, SInstr.eff, pCdiv, pCrd, pCwr, pMul, pT, fCdiv,
    fMul, fAdd, fSub, fCrd, fCwr, Function.update_apply, if_true, if_false, hO, hZR, hPP,
    hR02, hW1, hWB, hOF, hD2B, hWD2, hWD1, hHW, hMW, hIN, hS1, hS2, hS3, hS4, z1, z2, z3, z4, z5,
    z6, z7, z8, z9, true_and, and_true]
  rw [g6, g5]
  have hv' : (v : ℤ) + 0 < (2 ^ w) ^ M := by rw [add_zero]; exact_mod_cast hvM
  exact ⟨⟨h1N, by omega, by exact_mod_cast hR0N, by positivity, by exact_mod_cast hjN⟩,
    ⟨hwN, hMN, h1N, by positivity, by positivity, hv', ⟨2 * j, by omega, by push_cast; ring⟩,
      g7.symm, g4.symm⟩,
    ⟨h1N, by positivity, by exact_mod_cast hp1⟩, ⟨h1N, by positivity, by exact_mod_cast hp2⟩,
    ⟨hwN, hMN, h1N, by positivity, by positivity, hv', ⟨2 * j + 1, hjM, by push_cast; ring⟩,
      g7.symm, g4.symm⟩,
    ⟨h1N, by positivity, by exact_mod_cast hp1⟩, h1N, by positivity, by exact_mod_cast hp2⟩

end PVNP.Discrete.SweepReg.Ev
