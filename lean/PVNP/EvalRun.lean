import PVNP.EvalProg

/-!
# The run of the setup

The setup program runs from the bootstrap's register file to the register file `sS`, on a tape of
any length `N` large enough for the evaluator's words, at an explicit polynomial cost.
-/

namespace PVNP.Discrete.SweepReg.Ev

open PVNP.Discrete PVNP.Discrete.Sweep PVNP.Discrete.SweepArith PVNP.Discrete.SweepReg RProg
open PVNP.Eval
open PVNP.Torus (Z2)

/-! ### Well-formedness of the blocks -/

set_option maxRecDepth 8000 in
theorem ok_st1 (D : RDev) (P : EvC) : ∀ i ∈ st1 D P, i.ok ∧ i.easy := by
  intro i hi
  simp only [st1, mono, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hi
  repeat' (obtain rfl | hi := hi; · simp +decide [SInstr.ok, SInstr.easy, SInstr.tgt, SInstr.rsv])

theorem ok_setInt (t : Fin KK) (z : ℤ) (ht : t ∉ SInstr.rsv) : ∀ i ∈ setInt t z, i.ok := by
  unfold setInt
  split_ifs <;> simp [SInstr.ok, SInstr.tgt, ht]

theorem ok_st2 (D : RDev) : ∀ i ∈ st2 D, i.ok := by
  intro i hi
  simp only [st2, List.mem_append] at hi
  rcases hi with ((((h | h) | h) | h) | h) | h
  · revert i; simp +decide [st2a, SInstr.ok, SInstr.tgt, SInstr.rsv]
  · exact ok_setInt _ _ (by decide) i h
  · revert i; simp +decide [st2b, SInstr.ok, SInstr.tgt, SInstr.rsv]
  · exact ok_setInt _ _ (by decide) i h
  · exact ok_setInt _ _ (by decide) i h
  · revert i; simp +decide [SInstr.ok, SInstr.tgt, SInstr.rsv]

theorem ok_stA (D : RDev) (P : EvC) : ∀ i ∈ stA D P, i.ok := by
  intro i hi
  simp only [stA, List.mem_append] at hi
  rcases hi with (h | h) | h
  · exact (ok_st1 D P i h).1
  · exact ok_st2 D i h
  · revert i; simp +decide [st3a, SInstr.ok, SInstr.tgt, SInstr.rsv]

theorem ok_detBlk (D : RDev) (m : ℕ) : ∀ i ∈ detBlk D m, i.ok := by
  intro i hi
  have hs : ∀ (t a b : Fin KK) (z : ℤ), t ∉ SInstr.rsv → ∀ i ∈ addSgn t a b z, i.ok := by
    intro t a b z ht i hi
    unfold addSgn at hi
    split_ifs at hi <;> simp only [List.mem_singleton] at hi <;> subst hi <;>
      simp [SInstr.ok, SInstr.tgt, ht]
  simp only [detBlk, List.mem_append] at hi
  rcases hi with (((h | h) | h) | h) | h
  · revert i; simp +decide [SInstr.ok, SInstr.tgt, SInstr.rsv]
  · exact hs _ _ _ _ (by decide) i h
  · revert i; simp +decide [SInstr.ok, SInstr.tgt, SInstr.rsv]
  · exact hs _ _ _ _ (by decide) i h
  · revert i; simp +decide [SInstr.ok, SInstr.tgt, SInstr.rsv]

theorem ok_detL (D : RDev) : ∀ i ∈ detL D, i.ok := by
  intro i hi
  simp only [detL, List.mem_flatMap] at hi
  obtain ⟨m, -, hm⟩ := hi
  exact ok_detBlk D m i hm

theorem ok_stE (D : RDev) : ∀ i ∈ stE D, i.ok := by
  intro i hi
  simp only [stE, List.mem_append] at hi
  rcases hi with (h | h) | h
  · revert i; simp +decide [st5, SInstr.ok, SInstr.tgt, SInstr.rsv]
  · exact ok_detL D i h
  · revert i; simp +decide [SInstr.ok, SInstr.tgt, SInstr.rsv]

theorem ok_st4 (D : RDev) : ∀ i ∈ st4 D, i.ok ∧ i.easy := by
  simp +decide [st4, SInstr.ok, SInstr.easy, SInstr.tgt, SInstr.rsv]

set_option maxRecDepth 8000 in
theorem ok_ld (w M : ℕ) : ∀ i ∈ ldBody w M, i.ok := by
  intro i hi
  simp only [ldBody, List.mem_cons, List.not_mem_nil, or_false] at hi
  repeat' (obtain rfl | hi := hi; · simp +decide [SInstr.ok])

theorem ok_easy_small : (∀ i ∈ bL1, i.ok ∧ i.easy) ∧ (∀ i ∈ bL2, i.ok ∧ i.easy) ∧
    (∀ i ∈ bL3, i.ok ∧ i.easy) ∧ (∀ i ∈ bL4, i.ok ∧ i.easy) ∧ (∀ i ∈ st3a, i.ok ∧ i.easy) ∧
    (∀ i ∈ st3b, i.ok ∧ i.easy) ∧ (∀ i ∈ st3c, i.ok ∧ i.easy) ∧ (∀ i ∈ stF, i.ok ∧ i.easy) ∧
    (∀ i ∈ [SInstr.mov CNT KM0], i.ok ∧ i.easy) := by
  simp +decide [bL1, bL2, bL3, bL4, st3a, st3b, st3c, stF, SInstr.ok, SInstr.easy, SInstr.tgt,
    SInstr.rsv]

/-! ### Runs of blocks -/

theorem run_SL (l : List SInstr) (hok : ∀ i ∈ l, i.ok) {N : ℕ} {σ : Fin KK → ℤ}
    (hp : SL.pre l N σ) (lt : List (RC KK)) (hl : lt.length = N)
    (hr : rv lt = fun i => tc N (σ i)) :
    ∃ l' c, Run (SL.prog l) lt l' c ∧ l'.length = N ∧ rv l' = (fun i => tc N (SL.eff l σ i)) ∧
      c ≤ SL.wt l * SInstr.cI N := by
  subst hl
  obtain ⟨l', c, r, n, v, k⟩ := SL.spec l hok lt σ hr hp
  exact ⟨l', c, r, n, v, k.trans (SL.cost_le l _ σ)⟩

theorem run_rep' (c : Fin KK) (body : List SInstr) (hok : ∀ i ∈ body, i.ok) (hcr : c ∉ SInstr.rsv)
    (hc : c ∉ SL.tgt body) (hO : O1 ∉ SL.tgt body) (N k : ℕ) (σ : Fin KK → ℤ) (h1 : σ O1 = 1)
    (hck : σ c = k) (hk : (k : ℤ) < 2 ^ N)
    (hpre : ∀ j < k, SL.pre body N ((repG c body)^[j] σ))
    (l : List (RC KK)) (hl : l.length = N) (hr : rv l = fun i => tc N (σ i)) :
    ∃ l' cst, Run (rep c body) l l' cst ∧ l'.length = N ∧
      rv l' = (fun i => tc N ((repG c body)^[k] σ i)) ∧
      cst ≤ k * (2 * N + 2 + SL.wt (body ++ [SInstr.sub c c O1]) * SInstr.cI N) + (2 * N + 2) :=
  run_rep c body hok hcr hc hO N _ k σ h1 hck hk (fun j hj => ⟨hpre j hj, SL.cost_le _ _ _⟩) l hl hr

/-! ### Registers untouched by the setup blocks -/

section Untouched

variable (D : RDev) (P : EvC) (x : List Bool)

theorem m3 : ∀ m ∉ [EX, CTR, TA], s3 D P x m = s1 D P x m := fun m hm => by
  rw [fr3 D P x m (nm_of_sub (by decide) hm),
    fr2 D P x m (ne_of_mem' (by decide) hm) (ne_of_mem' (by decide) hm)]
theorem m4 : ∀ m ∉ [EX, CTR, TA], s4 D P x m = s1 D P x m := fun m hm => by
  rw [fr4 D P x m (ne_of_mem' (by decide) hm) (ne_of_mem' (by decide) hm), m3 D P x m hm]
theorem m5 : ∀ m ∉ [EX, CTR, TA, CBK, QF], s5 D P x m = s1 D P x m := fun m hm => by
  rw [fr5 D P x m (nm_of_sub (by decide) hm), m4 D P x m (nm_of_sub (by decide) hm)]
theorem m6 : ∀ m ∉ [EX, CTR, TA, CBK, QF], s6 D P x m = s1 D P x m := fun m hm => by
  rw [fr6 D P x m (ne_of_mem' (by decide) hm) (ne_of_mem' (by decide) hm), m5 D P x m hm]
theorem m7 : ∀ m ∉ [EX, CTR, TA, CBK, QF, TB, BMU, BNU, BXI, HD, HDQ],
    s7 D P x m = s1 D P x m := fun m hm => by
  rw [fr7 D P x m (nm_of_sub (by decide) hm), m6 D P x m (nm_of_sub (by decide) hm)]
theorem m8 : ∀ m ∉ [EX, CTR, TA, CBK, QF, TB, BMU, BNU, BXI, HD, HDQ],
    s8 D P x m = s1 D P x m := fun m hm => by
  rw [fr8 D P x m (ne_of_mem' (by decide) hm) (ne_of_mem' (by decide) hm), m7 D P x m hm]
theorem m9 : ∀ m ∉ [EX, CTR, TA, CBK, QF, TB, BMU, BNU, BXI, HD, HDQ] ++ T_stE,
    s9 D P x m = s1 D P x m := fun m hm => by
  rw [fr9 D P x m (nm_of_sub (by decide) hm), m8 D P x m (nm_of_sub (by decide) hm)]
theorem m10 : ∀ m ∉ [EX, CTR, TA, CBK, QF, TB, BMU, BNU, BXI, HD, HDQ] ++ T_stE ++ ldRegs,
    s10 D P x m = s1 D P x m := fun m hm => by
  rw [fr10 D P x m (nm_of_sub (by decide) hm), m9 D P x m (nm_of_sub (by decide) hm)]
theorem m2 : ∀ m ∉ [EX, CTR], s2 D P x m = s1 D P x m := fun m hm =>
  fr2 D P x m (ne_of_mem' (by decide) hm) (ne_of_mem' (by decide) hm)

end Untouched

/-! ### The size conditions and the cost of the setup -/

/-- The integer step denominator `HD`. -/
def HDv (D : RDev) (P : EvC) (n : ℕ) : ℕ :=
  (P.q n).factorial * (D.bd * D.gd) * (D.θd * 2 ^ P.a n) ^ 4 * (dwN D * D.td) * P.Np n

/-- The number of words of the loader's input window. -/
def Mld (D : RDev) (n : ℕ) : ℕ := n + 2 * ((2 * D.R0 n + 1) * (2 * D.R0 n + 1)) + 1

/-- **The size conditions of the setup** on the tape length `N`. -/
structure SOK (D : RDev) (P : EvC) (n N : ℕ) : Prop where
  h2N : 2 ≤ N
  hwa : D.w ≤ P.a n
  hWb : 1 ≤ P.Wb n
  hR0 : D.R0 n ≤ P.R n
  hRh : D.Rh ≤ P.R n
  hWq : P.Wb n * (P.W n * P.W n) ≤ N
  ha : 2 * P.a n ≤ N
  hMv : P.Mv n < 2 ^ N
  hq : P.q n < 2 ^ N
  hK0 : 2 * ((2 * D.R0 n + 1) * (2 * D.R0 n + 1)) < 2 ^ N
  hHD : 2 * HDv D P n ^ P.q n < 2 ^ N
  hld : D.w * Mld D n ≤ N

/-- The cost bound of the setup. -/
def setupCost (D : RDev) (P : EvC) (n N : ℕ) : ℕ :=
  SL.wt (stA D P) * SInstr.cI N +
  (P.Mv n * (2 * N + 2 + SL.wt (bL1 ++ [SInstr.sub CTR CTR O1]) * SInstr.cI N) + (2 * N + 2)) +
  SL.wt st3b * SInstr.cI N +
  (P.W n * P.W n * (2 * N + 2 + SL.wt (bL2 ++ [SInstr.sub CTR CTR O1]) * SInstr.cI N) +
    (2 * N + 2)) +
  SL.wt st3c * SInstr.cI N +
  (P.q n * (2 * N + 2 + SL.wt (bL3 ++ [SInstr.sub CTR CTR O1]) * SInstr.cI N) + (2 * N + 2)) +
  SL.wt (st4 D) * SInstr.cI N +
  (P.q n * (2 * N + 2 + SL.wt (bL4 ++ [SInstr.sub CTR CTR O1]) * SInstr.cI N) + (2 * N + 2)) +
  SL.wt (stE D) * SInstr.cI N +
  ((2 * D.R0 n + 1) * (2 * D.R0 n + 1) *
    (2 * N + 2 + SL.wt (ldBody D.w 0 ++ [SInstr.sub CNT CNT O1]) * SInstr.cI N) + (2 * N + 2)) +
  SL.wt stF * SInstr.cI N

/-! ### The preconditions of the first block -/

set_option maxHeartbeats 8000000 in
theorem pre_stA (D : RDev) (P : EvC) (x : List Bool) (N : ℕ) (h : SOK D P x.length N) :
    SL.pre (stA D P) N (σB x) := by
  set n := x.length with hn
  have hO : σB x O1 = 1 := by simp +decide [σB]
  have hNV : σB x NV = (n : ℤ) + 1 := by simp +decide [σB, hn]
  have hTA : σB x TA = 0 := by simp +decide [σB]
  have hTB : σB x TB = 0 := by simp +decide [σB]
  obtain ⟨e1, -, -, e4, e5, -, -, -, -, -, e11, -, e13, -, -, e16, -, -, -, -, -, -, -, -, -, -,
    e27⟩ := st1_vals D P (σB x) _ hO hNV hTA hTB
  set t1 := SL.eff (st1 D P) (σB x) with ht1
  have f1 : ∀ m ∉ T_st1, t1 m = σB x m := fun m hm => SL.eff_frame' _ _ (tgt_st1 D P) hm _
  have hW1 : 1 ≤ P.W n := by simp [EvC.W]
  have hWW : 1 ≤ P.W n * P.W n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hWq : 1 ≤ P.Wb n * (P.W n * P.W n) := by nlinarith [h.hWb]
  have hWbN : P.Wb n ≤ N := le_trans (Nat.le_mul_of_pos_right _ hWW) h.hWq
  have hwN : D.w ≤ N := le_trans (Nat.le_mul_of_pos_right _ (by simp [Mld])) h.hld
  rw [stA, SL.pre_append, SL.pre_append, SL.eff_append]
  refine ⟨⟨SL.pre_easy _ (ok_st1 D P) N _ (by simp +decide [σB]) (by simp +decide [σB])
    (by simp +decide [σB]), ?_⟩, ?_⟩
  · exact st2_pre D N (P.Wb n) (P.Wb n * (P.W n * P.W n)) (P.a n) t1 e27
      (by rw [f1 _ (by decide)]; simp +decide [σB]) (by rw [f1 _ (by decide)]; simp +decide [σB])
      (by rw [f1 _ (by decide)]; simp +decide [σB]) (by rw [f1 _ (by decide)]; simp +decide [σB])
      (by rw [e5]; simp [EvC.Wb]) (by rw [e16, e13, e11, e5, e1]; simp [EvC.Wb, EvC.W, EvC.R])
      (by rw [e4]; simp [EvC.a]) (by have := h.h2N; omega) h.hWb hWbN hWq h.hWq h.ha D.hw hwN
      h.hwa
  · have f2 : ∀ m ∉ T_st2, SL.eff (st2 D) t1 m = t1 m := fun m hm =>
      SL.eff_frame' _ _ (tgt_st2 D) hm _
    refine SL.pre_easy _ ok_easy_small.2.2.2.2.1 N _ ?_ ?_ ?_ <;>
      rw [f2 _ (by decide), f1 _ (by decide)] <;> simp +decide [σB]

/-! ### The run of the setup -/

theorem ld_prog_eq (w M : ℕ) : rep CNT (ldBody w M) = rep CNT (ldBody w 0) := rfl
theorem ld_eff_eq (w M : ℕ) : repG CNT (ldBody w M) = repG CNT (ldBody w 0) := rfl
theorem ld_wt_eq (w M : ℕ) : SL.wt (ldBody w M ++ [SInstr.sub CNT CNT O1]) =
    SL.wt (ldBody w 0 ++ [SInstr.sub CNT CNT O1]) := rfl
theorem ld_tgt_eq (w M : ℕ) : SL.tgt (ldBody w M) = SL.tgt (ldBody 0 0) := rfl

set_option maxHeartbeats 32000000 in
/-- **The run of the setup.** -/
theorem run_setup (D : RDev) (P : EvC) (x : List Bool) (N : ℕ) (h : SOK D P x.length N)
    (l : List (RC KK)) (hl : l.length = N) (hr : rv l = fun i => tc N (σB x i)) :
    ∃ l' c, Run (setupP D P) l l' c ∧ l'.length = N ∧ rv l' = (fun i => tc N (sS D P x i)) ∧
      c ≤ setupCost D P x.length N := by
  set n := x.length with hn
  have V := s1_vals D P x h.hwa h.hWb h.hR0
  have VS' := sS_vals D P x h.hwa h.hWb h.hR0
  obtain ⟨okb1, okb2, okb3, okb4, -, ok3b, ok3c, okF, okmov⟩ := ok_easy_small
  have hW1 : 1 ≤ P.W n := by simp [EvC.W]
  have hWW1 : 1 ≤ P.W n * P.W n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hWW : P.W n * P.W n ≤ N := le_trans (Nat.le_mul_of_pos_left _ h.hWb) h.hWq
  have hNlt : N < 2 ^ N := Nat.lt_two_pow_self
  have S1z : ∀ m ∈ [S1, S2, S3, S4], s1 D P x m = 0 := by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> exact V.fr _ (by decide)
  -- block A
  obtain ⟨l1, c1, r1, n1, v1, k1⟩ := run_SL (stA D P) (ok_stA D P) (pre_stA D P x N h) l hl hr
  -- loop 1
  obtain ⟨l2, c2, r2, n2, v2, k2⟩ := run_rep' CTR bL1 (fun i hi => (okb1 i hi).1) (by decide)
    (by decide) (by decide) N (P.Mv n) (s1 D P x) V.O1 V.CTR (by exact_mod_cast h.hMv)
    (fun j _ => SL.pre_easy _ okb1 N _
      (by rw [repG_frame _ _ (by decide) (by decide)]; exact S1z _ (by simp))
      (by rw [repG_frame _ _ (by decide) (by decide)]; exact S1z _ (by simp))
      (by rw [repG_frame _ _ (by decide) (by decide)]; exact S1z _ (by simp))) l1 n1 v1
  -- block 3b
  obtain ⟨l3, c3, r3, n3, v3, k3⟩ := run_SL st3b (fun i hi => (ok3b i hi).1)
    (SL.pre_easy _ ok3b N (s2 D P x) (by rw [m2 D P x _ (by decide)]; exact S1z _ (by simp))
      (by rw [m2 D P x _ (by decide)]; exact S1z _ (by simp))
      (by rw [m2 D P x _ (by decide)]; exact S1z _ (by simp))) l2 n2 v2
  -- loop 2
  have c3CTR : s3 D P x CTR = ((P.W n * P.W n : ℕ) : ℤ) := by
    rw [show s3 D P x CTR = s2 D P x W2 from (st3b_vals _).2, m2 D P x _ (by decide), V.W2]
  obtain ⟨l4, c4, r4, n4, v4, k4⟩ := run_rep' CTR bL2 (fun i hi => (okb2 i hi).1) (by decide)
    (by decide) (by decide) N (P.W n * P.W n) (s3 D P x)
    (by rw [m3 D P x _ (by decide)]; exact V.O1) c3CTR
    (by exact_mod_cast lt_of_le_of_lt hWW hNlt)
    (fun j _ => SL.pre_easy _ okb2 N _
      (by rw [repG_frame _ _ (by decide) (by decide), m3 D P x _ (by decide)]; exact S1z _ (by simp))
      (by rw [repG_frame _ _ (by decide) (by decide), m3 D P x _ (by decide)]; exact S1z _ (by simp))
      (by rw [repG_frame _ _ (by decide) (by decide), m3 D P x _ (by decide)]; exact S1z _ (by simp)))
    l3 n3 v3
  -- block 3c
  obtain ⟨l5, c5, r5, n5, v5, k5⟩ := run_SL st3c (fun i hi => (ok3c i hi).1)
    (SL.pre_easy _ ok3c N (s4 D P x) (by rw [m4 D P x _ (by decide)]; exact S1z _ (by simp))
      (by rw [m4 D P x _ (by decide)]; exact S1z _ (by simp))
      (by rw [m4 D P x _ (by decide)]; exact S1z _ (by simp))) l4 n4 v4
  -- loop 3
  have c5CTR : s5 D P x CTR = (P.q n : ℕ) := by
    rw [show s5 D P x CTR = s4 D P x QQ from
      (st3c_vals _ (by rw [m4 D P x _ (by decide)]; exact V.O1)).2.2.1, m4 D P x _ (by decide),
      V.QQ]
  obtain ⟨l6, c6, r6, n6, v6, k6⟩ := run_rep' CTR bL3 (fun i hi => (okb3 i hi).1) (by decide)
    (by decide) (by decide) N (P.q n) (s5 D P x)
    (by rw [m5 D P x _ (by decide)]; exact V.O1) c5CTR (by exact_mod_cast h.hq)
    (fun j _ => SL.pre_easy _ okb3 N _
      (by rw [repG_frame _ _ (by decide) (by decide), m5 D P x _ (by decide)]; exact S1z _ (by simp))
      (by rw [repG_frame _ _ (by decide) (by decide), m5 D P x _ (by decide)]; exact S1z _ (by simp))
      (by rw [repG_frame _ _ (by decide) (by decide), m5 D P x _ (by decide)]; exact S1z _ (by simp)))
    l5 n5 v5
  -- block 4
  obtain ⟨l7, c7, r7, n7, v7, k7⟩ := run_SL (st4 D) (fun i hi => (ok_st4 D i hi).1)
    (SL.pre_easy _ (ok_st4 D) N (s6 D P x) (by rw [m6 D P x _ (by decide)]; exact S1z _ (by simp))
      (by rw [m6 D P x _ (by decide)]; exact S1z _ (by simp))
      (by rw [m6 D P x _ (by decide)]; exact S1z _ (by simp))) l6 n6 v6
  -- loop 4
  have c7CTR : s7 D P x CTR = (P.q n : ℕ) := by
    rw [show s7 D P x CTR = s6 D P x QQ from
      (st4_vals D _ (by rw [m6 D P x _ (by decide)]; exact V.O1)).2.2.2.2.2.1,
      m6 D P x _ (by decide), V.QQ]
  obtain ⟨l8, c8, r8, n8, v8, k8⟩ := run_rep' CTR bL4 (fun i hi => (okb4 i hi).1) (by decide)
    (by decide) (by decide) N (P.q n) (s7 D P x)
    (by rw [m7 D P x _ (by decide)]; exact V.O1) c7CTR (by exact_mod_cast h.hq)
    (fun j _ => SL.pre_easy _ okb4 N _
      (by rw [repG_frame _ _ (by decide) (by decide), m7 D P x _ (by decide)]; exact S1z _ (by simp))
      (by rw [repG_frame _ _ (by decide) (by decide), m7 D P x _ (by decide)]; exact S1z _ (by simp))
      (by rw [repG_frame _ _ (by decide) (by decide), m7 D P x _ (by decide)]; exact S1z _ (by simp)))
    l7 n7 v7
  -- block E: stage 5, the detector and the loader counter
  have hO8 : s8 D P x O1 = 1 := by rw [m8 D P x _ (by decide)]; exact V.O1
  have S8 : ∀ m ∈ [S1, S2, S3, S4], s8 D P x m = 0 := fun m hm => by
    have hm' : m ∉ [EX, CTR, TA, CBK, QF, TB, BMU, BNU, BXI, HD, HDQ] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> decide
    rw [m8 D P x m hm']; exact S1z m hm
  have hHDQ8 : s8 D P x HDQ = ((HDv D P n ^ P.q n : ℕ) : ℤ) := by
    have e : sS D P x HDQ = s8 D P x HDQ := by
      rw [fr11 D P x _ (by decide), fr10 D P x _ (by decide), fr9 D P x _ (by decide)]
    rw [← e, VS'.HDQ, VS'.HD]; simp only [HDv]; push_cast; rfl
  obtain ⟨-, -, u1TA, u1TB, u1TC⟩ := st5_vals (s8 D P x) hO8
  set u1 := SL.eff st5 (s8 D P x) with hu1
  have Fu1 : ∀ m ∉ [TA, TB, TC3, REM, OFF], u1 m = s8 D P x m := fun m hm =>
    SL.eff_frame' _ _ (by simp +decide) hm _
  have hdpos : ∀ m < (2 * D.Rh + 1) * (2 * D.Rh + 1), dpos D (P.Wb n) (P.W n) m ≤ N := by
    intro m hm
    have h1 : m % (2 * D.Rh + 1) ≤ 2 * D.Rh := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
    have h2 : m / (2 * D.Rh + 1) ≤ 2 * D.Rh :=
      Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr hm)
    have h3 := W_bound2 (R := P.R n) (W := P.W n) (by simp [EvC.W])
    have hRh := h.hRh
    unfold dpos
    calc P.Wb n * (m % (2 * D.Rh + 1) + P.W n * (m / (2 * D.Rh + 1))) ≤
          P.Wb n * (P.W n * P.W n) := by
          apply Nat.mul_le_mul_left
          have h4 : P.W n * (m / (2 * D.Rh + 1)) ≤ P.W n * (2 * P.R n) :=
            Nat.mul_le_mul_left _ (by omega)
          nlinarith
      _ ≤ N := h.hWq
  have hpE : SL.pre (stE D) N (s8 D P x) := by
    rw [stE, SL.pre_append, SL.pre_append, SL.eff_append]
    refine ⟨⟨st5_pre N _ hO8 (S8 _ (by simp)) (S8 _ (by simp)) (S8 _ (by simp)) (S8 _ (by simp))
      h.h2N (by rw [hHDQ8]; exact Int.natCast_nonneg _)
      (by rw [hHDQ8, Nat.cast_pow]; have := h.hHD; zify at this; exact this), ?_⟩, ?_⟩
    · exact detL_pre D (P.Wb n) (P.W n) N u1 (by rw [Fu1 _ (by decide), hO8])
        (by rw [Fu1 _ (by decide)]; exact S8 _ (by simp))
        (by rw [Fu1 _ (by decide)]; exact S8 _ (by simp))
        (by rw [Fu1 _ (by decide)]; exact S8 _ (by simp))
        (by rw [Fu1 _ (by decide), m8 D P x _ (by decide), V.WB])
        (by rw [Fu1 _ (by decide), m8 D P x _ (by decide), V.WBW]) u1TA u1TB u1TC
        (by have := h.h2N; omega) hdpos
    · have Fd : ∀ m ∉ [TA, TB, TC3, CHR, CHI], SL.eff (detL D) u1 m = u1 m := fun m hm =>
        SL.eff_frame' _ _ (tgt_detL D) hm _
      refine SL.pre_easy _ okmov N _ ?_ ?_ ?_ <;>
        rw [Fd _ (by decide), Fu1 _ (by decide)] <;> exact S8 _ (by simp)
  obtain ⟨l9, c9, r9, n9, v9, k9⟩ := run_SL (stE D) (ok_stE D) hpE l8 n8 v8
  -- loop 5: the loader
  have c9CNT : s9 D P x CNT = (((2 * D.R0 n + 1) * (2 * D.R0 n + 1) : ℕ) : ℤ) := by
    have e : s9 D P x CNT = SL.eff (detL D) u1 KM0 := by
      rw [hu1]
      simp only [s9, stE, SL.eff_append, SL.eff, SInstr.eff, fMov, Function.update_apply, if_true]
    rw [e, SL.eff_frame' _ _ (tgt_detL D) (by decide), Fu1 _ (by decide), m8 D P x _ (by decide),
      V.KM0]
  have hS9 := m9 D P x
  set K := (2 * D.R0 n + 1) * (2 * D.R0 n + 1) with hK
  have hpre5 : ∀ j < K,
      SL.pre (ldBody D.w (Mld D n)) N ((repG CNT (ldBody D.w (Mld D n)))^[j] (s9 D P x)) := by
    intro j hj
    obtain ⟨-, -, -, -, d5, -, d7, d8⟩ := ldIter D.w (Mld D n) (D.R0 n) (P.R n) (P.W n) (P.Wb n)
      (val x) (D.θd * 2 ^ (P.a n - D.w)) (s9 D P x) D.hw h.hR0
      (by rw [hS9 _ (by decide), V.O1]) (by rw [hS9 _ (by decide), V.ZR])
      (by rw [hS9 _ (by decide), V.fr _ (by decide)]) (by rw [hS9 _ (by decide), V.R02])
      (by rw [hS9 _ (by decide), V.W1]) (by rw [hS9 _ (by decide), V.WB])
      (by rw [hS9 _ (by decide), V.OF0]) (by rw [hS9 _ (by decide), V.D2B])
      (by rw [hS9 _ (by decide), V.WD2]) (by rw [hS9 _ (by decide), V.WD1])
      (by rw [hS9 _ (by decide), V.HW]) (by rw [hS9 _ (by decide), V.SCL])
      (by rw [hS9 _ (by decide), V.INP])
      (by
        intro m hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rw [hS9 _ (by decide), V.fr _ (by decide)])
      j hj.le
    set τ := (repG CNT (ldBody D.w (Mld D n)))^[j] (s9 D P x) with hτ
    have T : ∀ m ∉ [EX, CTR, TA, CBK, QF, TB, BMU, BNU, BXI, HD, HDQ] ++ T_stE ++ ldRegs,
        τ m = s1 D P x m := fun m hm => by
      rw [d8 m (nm_of_sub (by decide) hm), hS9 m (nm_of_sub (by decide) hm)]
    have hk0 := modeOf_mem (D.R0 n) j hj
    have hkR : modeOf (D.R0 n) j ∈ box (P.R n) := box_mono h.hR0 hk0
    have hW2 : 2 * P.R n + 1 ≤ P.W n := by simp [EvC.W]; omega
    have hex1 := ex_lt (q := 0) (n := 0) hkR hW2 le_rfl
    have hex2 := ex_lt (q := 0) (n := 0) (neg_mem_box hkR) hW2 le_rfl
    have hwM : D.w * Mld D n ≤ N := h.hld
    have hMpos : n < Mld D n := by simp [Mld]; omega
    have hwn : n ≤ D.w * Mld D n := le_trans hMpos.le (Nat.le_mul_of_pos_left _ D.hw)
    have hK0 := h.hK0
    have hKle : 2 * D.R0 n + 1 ≤ K := Nat.le_mul_of_pos_right _ (by omega)
    exact ldPass_pre D.w (Mld D n) (D.R0 n) (P.R n) (P.W n) (P.Wb n) j (val x) N τ D.hw h.hR0 hj
      (by rw [T _ (by decide), V.O1]) (by rw [T _ (by decide), V.ZR]) d5
      (by rw [T _ (by decide), V.R02]) (by rw [T _ (by decide), V.W1])
      (by rw [T _ (by decide), V.WB]) (by rw [T _ (by decide), V.OF0])
      (by rw [T _ (by decide), V.D2B]) (by rw [T _ (by decide), V.WD2])
      (by rw [T _ (by decide), V.WD1]) (by rw [T _ (by decide), V.HW])
      (by rw [T _ (by decide), V.MW]) (by rw [T _ (by decide), V.INP])
      (by rw [T _ (by decide)]; exact S1z _ (by simp)) (by rw [T _ (by decide)]; exact S1z _ (by simp))
      (by rw [T _ (by decide)]; exact S1z _ (by simp)) (by rw [T _ (by decide)]; exact S1z _ (by simp))
      d7 (by have := h.h2N; omega) (by omega) (by omega)
      (le_trans (Nat.le_mul_of_pos_right _ (by simp [Mld])) hwM)
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) hwM)
      (by
        calc val x < 2 ^ n := val_lt x
          _ ≤ 2 ^ (D.w * Mld D n) := Nat.pow_le_pow_right (by norm_num) hwn
          _ = (2 ^ D.w) ^ Mld D n := by rw [pow_mul])
      (by simp [Mld]; omega)
      (le_trans (Nat.mul_le_mul_left _ (by simpa using hex1.le)) h.hWq)
      (le_trans (Nat.mul_le_mul_left _ (by simpa using hex2.le)) h.hWq)
  obtain ⟨l10, c10, r10, n10, v10, k10⟩ := run_rep' CNT (ldBody D.w (Mld D n)) (ok_ld _ _)
    (by decide) (by rw [ld_tgt_eq]; decide) (by rw [ld_tgt_eq]; decide) N K (s9 D P x)
    (by rw [hS9 _ (by decide), V.O1]) c9CNT (by exact_mod_cast lt_of_le_of_lt (by omega) h.hK0)
    hpre5 l9 n9 v9
  rw [ld_prog_eq] at r10
  rw [ld_eff_eq] at v10
  rw [ld_wt_eq] at k10
  -- block F
  obtain ⟨l11, c11, r11, n11, v11, k11⟩ := run_SL stF (fun i hi => (okF i hi).1)
    (SL.pre_easy _ okF N (s10 D P x)
      (by rw [m10 D P x _ (by decide)]; exact S1z _ (by simp))
      (by rw [m10 D P x _ (by decide)]; exact S1z _ (by simp))
      (by rw [m10 D P x _ (by decide)]; exact S1z _ (by simp))) l10 n10 v10
  refine ⟨l11, _, Run.seq r1 (Run.seq r2 (Run.seq r3 (Run.seq r4 (Run.seq r5 (Run.seq r6
    (Run.seq r7 (Run.seq r8 (Run.seq r9 (Run.seq r10 r11))))))))), n11, v11, ?_⟩
  unfold setupCost
  rw [← hK]
  omega

end PVNP.Discrete.SweepReg.Ev
