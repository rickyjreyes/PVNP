import PVNP.EvalLoad

/-!
# The bootstrap of the evaluator

From the input tape (`r₀ = val x`, `r₁ = 2ⁿ − 1`) the bootstrap extends the tape by a fixed amount,
computes `n` (`bitLen`) and `n + 1`, extends the tape `dT` times by `n` cells, so that the register
width covers `cT (n+1)^dT`, computes that number and extends the tape by it. Afterwards every
register holds its value exactly on a tape of polynomial length.
-/

namespace PVNP.Discrete.SweepReg.Ev

open PVNP.Discrete PVNP.Discrete.Sweep PVNP.Discrete.SweepArith PVNP.Discrete.SweepReg RProg
open PVNP.Eval
open PVNP.Torus (Z2)

/-- Append `k` cells. -/
def extN : ℕ → RProg KK
  | 0 => RProg.mov O1 O1
  | k + 1 => .seq (.prim .extend) (extN k)

theorem rv_nop (l : List (RC KK)) :
    ∃ l', Run (RProg.mov O1 O1) l l' (2 * l.length + 2) ∧ l'.length = l.length ∧ rv l' = rv l := by
  obtain ⟨l', r, n, v⟩ := run_mov O1 O1 l
  refine ⟨l', r, n, ?_⟩
  rw [v]; funext m; simp only [Function.update_apply]; split_ifs with h <;> [rw [h]; rfl]

theorem run_extN : ∀ (k : ℕ) (l : List (RC KK)), ∃ l' c, Run (extN k) l l' c ∧
    l'.length = l.length + k ∧ rv l' = rv l ∧ c ≤ (k + 1) * (2 * (l.length + k) + 3)
  | 0, l => by
    obtain ⟨l', r, n, v⟩ := rv_nop l
    exact ⟨l', _, r, by omega, v, by omega⟩
  | k + 1, l => by
    obtain ⟨l', c, r, n, v, hc⟩ := run_extN k (Prim.extend.apply l)
    refine ⟨l', _, Run.seq (Run.prim .extend l) r, ?_, ?_, ?_⟩
    · rw [n, extend_length]; ring
    · rw [v, extend_rv]
    · rw [extend_cost]; rw [extend_length] at hc; nlinarith

/-- Extend by `r_{NN}` cells, `k` times. -/
def extRep : ℕ → RProg KK
  | 0 => RProg.mov O1 O1
  | k + 1 => .seq (.seq (RProg.mov CTR NN) (RProg.extendBy CTR O1)) (extRep k)

theorem run_extRep (n : ℕ) : ∀ (k : ℕ) (l : List (RC KK)), rv l NN = n → rv l O1 = 1 →
    rv l CTR = 0 → ∃ l' c, Run (extRep k) l l' c ∧ l'.length = l.length + k * n ∧ rv l' = rv l ∧
      c ≤ (k + 1) * ((n + 2) * (6 * (l.length + k * n) + 9))
  | 0, l, _, _, _ => by
    obtain ⟨l', r, n', v⟩ := rv_nop l
    exact ⟨l', _, r, by omega, v, by nlinarith⟩
  | k + 1, l, hN, hO, hC => by
    obtain ⟨l1, r1, n1, v1⟩ := run_mov CTR NN l
    obtain ⟨l2, c2, r2, n2, z2, f2, k2⟩ := run_extendBy (c := CTR) (o := O1) (by decide) n l1
      (by rw [v1]; simp [hN]) (by rw [v1, Function.update_apply, if_neg (by decide)]; exact hO)
    have v2 : rv l2 = rv l := by
      funext m
      by_cases hm : m = CTR
      · rw [hm, z2, hC]
      · rw [f2 m hm, v1, Function.update_apply, if_neg hm]
    obtain ⟨l3, c3, r3, n3, v3, k3⟩ := run_extRep n k l2 (by rw [v2, hN]) (by rw [v2, hO])
      (by rw [v2, hC])
    refine ⟨l3, _, Run.seq (Run.seq r1 r2) r3, ?_, by rw [v3, v2], ?_⟩
    · rw [n3, n2, n1]; ring
    · rw [n2, n1] at k3
      rw [n1] at k2
      have e : l.length + n + k * n = l.length + (k + 1) * n := by ring
      rw [e] at k3
      set X := (n + 2) * (6 * (l.length + (k + 1) * n) + 9) with hXd
      have hA : (n + 1) * (6 * (l.length + n) + 9) ≤ (n + 1) * (6 * (l.length + (k + 1) * n) + 9) :=
        Nat.mul_le_mul_left _ (by nlinarith)
      have hB : 2 * l.length + 2 ≤ 6 * (l.length + (k + 1) * n) + 9 := by omega
      have hC' : 2 * l.length + 2 + c2 ≤ X := by
        rw [hXd]; nlinarith
      calc 2 * l.length + 2 + c2 + c3 ≤ X + (k + 1) * X := by omega
        _ = (k + 1 + 1) * X := by ring

theorem mono_eff (t : Fin KK) (c d : ℕ) (σ : Fin KK → ℤ) (hO : σ O1 = 1) (hTB : σ TB = 0)
    (htB : t ≠ TB) (htN : t ≠ NV) (htO : t ≠ O1) :
    SL.eff (mono t c d) σ = Function.update σ t (c * σ NV ^ d) := by
  funext m
  simp only [mono, SL.eff, SInstr.eff, fMul, fClr, Function.update_apply,
    if_neg (Ne.symm htB), hO, if_true]
  split_ifs with h1 h2 <;> subst_vars <;> simp_all; ring

theorem mono_ok (t : Fin KK) (c d : ℕ) (ht : t ∉ SInstr.rsv) (htN : t ≠ NV) :
    ∀ i ∈ mono t c d, i.ok ∧ i.easy := by
  intro i hi
  simp only [mono, List.mem_cons, List.not_mem_nil, or_false] at hi
  simp only [SInstr.rsv, List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
  rcases hi with rfl | rfl | rfl | rfl <;>
    simp +decide [SInstr.ok, SInstr.easy, SInstr.tgt, SInstr.rsv, ht, htN]

/-- The bootstrap. -/
def boot (cT dT : ℕ) : RProg KK :=
  .seq (extN cT) <| .seq (.prim (.one O1)) <| .seq (RProg.bitLen NN TA MRK O1) <|
  .seq (RProg.clr TA) <| .seq (.prim (.add NV NN O1)) <| .seq (extRep dT) <|
  .seq (SL.prog (mono CTR cT dT)) (RProg.extendBy CTR O1)

/-- The register file after the bootstrap. -/
def σB (x : List Bool) : Fin KK → ℤ :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (fun _ => 0) INP (val x)) MRK ((2 ^ x.length - 1 : ℕ) : ℤ)) O1 1) NN x.length) NV
    (x.length + 1)

/-- The tape length after the bootstrap. -/
def Nb (cT dT n : ℕ) : ℕ := n + cT + dT * n + cT * (n + 1) ^ dT

/-- The cost bound of the bootstrap. -/
def bootCost (cT dT n : ℕ) : ℕ :=
  (cT + 1) * (2 * (n + cT) + 3) + 3 * (2 * (n + cT) + 2) + (n + 2) * (3 * (2 * (n + cT) + 2)) +
    (dT + 1) * ((n + 2) * (6 * (n + cT + dT * n) + 9)) +
    SL.wt (mono CTR cT dT) * SInstr.cI (n + cT + dT * n) +
    (cT * (n + 1) ^ dT + 1) * (6 * Nb cT dT n + 9)

theorem pow_lt_two_pow (n d : ℕ) : (n + 1) ^ d ≤ 2 ^ (n * d) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_two_pow_self) d

theorem σB_bound (x : List Bool) (m : Fin KK) : 0 ≤ σB x m ∧ σB x m < 2 * 2 ^ x.length := by
  have h3 : (x.length : ℤ) + 1 ≤ 2 ^ x.length := by exact_mod_cast Nat.lt_two_pow_self
  have h4 : (val x : ℤ) < 2 ^ x.length := by exact_mod_cast val_lt x
  have h5 : (1 : ℤ) ≤ 2 ^ x.length := one_le_pow₀ (by norm_num)
  have h6 : (((2 ^ x.length - 1 : ℕ) : ℤ)) = 2 ^ x.length - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
  simp only [σB, Function.update_apply]
  split_ifs <;> (try simp only [h6]) <;> constructor <;> omega

theorem tc_σB (x : List Bool) (N : ℕ) (hN : x.length + 1 ≤ N) (m : Fin KK) :
    tc N (σB x m) = (σB x m).toNat := by
  obtain ⟨h0, h1⟩ := σB_bound x m
  refine tc_toNat h0 (lt_of_lt_of_le h1 ?_)
  calc (2 : ℤ) * 2 ^ x.length = 2 ^ (x.length + 1) := by ring
    _ ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hN

set_option maxHeartbeats 4000000 in
/-- **The bootstrap**: on the input tape it ends on a tape of length `Nb` with `σB x`. -/
theorem run_boot (cT dT : ℕ) (hc : 1 ≤ cT) (x : List Bool) :
    ∃ l' c, Run (boot cT dT) (x.map rlift) l' c ∧ l'.length = Nb cT dT x.length ∧
      rv l' = (fun i => tc (Nb cT dT x.length) (σB x i)) ∧ c ≤ bootCost cT dT x.length := by
  set n := x.length with hn
  have hl0 : (x.map rlift : List (RC KK)).length = n := by simp [hn]
  -- extend by `cT`
  obtain ⟨l1, c1, r1, n1, v1, k1⟩ := run_extN cT (x.map rlift)
  rw [hl0] at n1 k1
  have hv0 := rv_input (K := KK) x
  -- the unit
  obtain ⟨r2, n2, v2⟩ := run_prim (p := Prim.one O1) (by simp) l1
  set l2 := (Prim.one O1).apply l1
  have hlt : 1 < 2 ^ (n + cT) := Nat.one_lt_two_pow (by omega)
  have hv2 : ∀ m, rv l2 m = if m = O1 then 1 else rv (x.map rlift) m := by
    intro m
    rw [v2]
    simp only [Prim.sem, Function.update_apply, n1, Nat.mod_eq_of_lt hlt, v1]
  -- `n`
  obtain ⟨l3, c3, r3, n3, v3, f3, k3⟩ := run_bitLen (b := NN) (t := TA) (src := MRK) (o := O1)
    (by decide) (by decide) (by decide) l2 n (by rw [hv2, if_neg (by decide), hv0]; simp [hn])
    (by rw [hv2, if_pos rfl])
  obtain ⟨l4, r4, n4, v4⟩ := run_clr TA l3
  obtain ⟨r5, n5, v5⟩ := run_prim (p := Prim.add NV NN O1) (by simp) l4
  set l5 := (Prim.add NV NN O1).apply l4
  have hlen5 : l5.length = n + cT := by rw [n5, n4, n3, n2, n1]
  have hnv : n + 1 < 2 ^ (n + cT) := by
    calc n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
      _ < 2 ^ (n + cT) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  -- the register values after the first five steps
  have hv5 : ∀ m, rv l5 m = (σB x m).toNat := by
    intro m
    rw [v5]
    simp only [Prim.sem, Function.update_apply]
    rw [v4, n4]
    by_cases h1 : m = NV
    · subst h1
      rw [if_pos rfl]
      simp only [Function.update_apply, if_neg (show NN ≠ TA by decide),
        if_neg (show O1 ≠ TA by decide), v3, f3 O1 (by decide) (by decide), hv2, if_true]
      rw [n3, n2, n1, Nat.mod_eq_of_lt hnv]
      simp [σB, hn]
    rw [if_neg h1, Function.update_apply]
    by_cases h2 : m = TA
    · subst h2; simp +decide [σB]
    rw [if_neg h2]
    by_cases hmN : m = NN
    · subst hmN; rw [v3]; simp +decide [σB, hn]
    rw [f3 m hmN h2, hv2]
    by_cases hmO : m = O1
    · subst hmO; simp +decide [σB]
    rw [if_neg hmO, hv0]
    by_cases h0 : m.val = 0
    · have : m = INP := Fin.ext h0
      subst this; simp +decide [σB]
    by_cases h1' : m.val = 1
    · have : m = MRK := Fin.ext h1'
      subst this
      simp +decide only [σB, Function.update_apply, Int.toNat_natCast, if_true, if_false]
    rw [if_neg h0, if_neg h1']
    have hm0 : m ≠ INP := fun h => h0 (by rw [h]; rfl)
    have hm1 : m ≠ MRK := fun h => h1' (by rw [h]; rfl)
    simp [σB, hm0, hm1, hmO, hmN, h1]
  -- extend by `n`, `dT` times
  obtain ⟨l6, c6, r6, n6, v6, k6⟩ := run_extRep n dT l5 (by rw [hv5]; simp +decide [σB, hn])
    (by rw [hv5]; simp +decide [σB]) (by rw [hv5]; simp +decide [σB])
  rw [hlen5] at n6 k6
  -- the monomial
  have hmok := mono_ok CTR cT dT (by decide) (by decide)
  have hP := SL.spec (mono CTR cT dT) (fun i hi => (hmok i hi).1)
  have hN7 : n + 1 ≤ n + cT + dT * n := by omega
  obtain ⟨l7, c7, r7, n7, v7, k7⟩ := hP l6 (σB x)
    (by funext i; rw [v6, hv5, n6, tc_σB x _ (by rw [← hn]; exact hN7)])
    (SL.pre_easy _ hmok _ _ (by simp +decide [σB]) (by simp +decide [σB]) (by simp +decide [σB]))
  rw [n6] at n7 v7 k7
  rw [mono_eff CTR cT dT (σB x) (by simp +decide [σB]) (by simp +decide [σB]) (by decide)
    (by decide) (by decide)] at v7
  -- extend by the monomial
  have hmono : cT * (n + 1) ^ dT < 2 ^ (n + cT + dT * n) := by
    calc cT * (n + 1) ^ dT < 2 ^ cT * 2 ^ (n * dT) :=
          Nat.mul_lt_mul_of_lt_of_le Nat.lt_two_pow_self (pow_lt_two_pow n dT) (by positivity)
      _ = 2 ^ (cT + n * dT) := by rw [pow_add]
      _ ≤ 2 ^ (n + cT + dT * n) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hNV : σB x NV = n + 1 := by simp +decide [σB, hn]
  obtain ⟨l8, c8, r8, n8, v8, f8, k8⟩ := run_extendBy (c := CTR) (o := O1) (by decide)
    (cT * (n + 1) ^ dT) l7
    (by rw [v7]; beta_reduce; rw [Function.update_apply, if_pos rfl, hNV]; exact_mod_cast tc_nat _ _ hmono)
    (by rw [v7]; beta_reduce; rw [Function.update_apply, if_neg (by decide)]; simp +decide [σB, tc_one' (show 1 ≤ n + cT + dT * n by omega)])
  rw [n7] at n8 k8
  have hNb : n + cT + dT * n + cT * (n + 1) ^ dT = Nb cT dT n := rfl
  rw [hNb] at n8 k8
  refine ⟨l8, _, Run.seq r1 <| Run.seq r2 <| Run.seq r3 <| Run.seq r4 <| Run.seq r5 <|
    Run.seq r6 <| Run.seq r7 r8, n8, ?_, ?_⟩
  · funext i
    by_cases hi : i = CTR
    · subst hi; rw [v8]; simp +decide [σB, tc_zero']
    · rw [f8 i hi, v7]; beta_reduce
      rw [Function.update_apply, if_neg hi, tc_σB x _ (by omega),
        tc_σB x _ (by rw [Nb]; omega)]
  · have hc7 := SL.cost_le (mono CTR cT dT) (n + cT + dT * n) (σB x)
    rw [n2, n1] at k3
    rw [n3, n2, n1] at r4
    simp only [n4, n3, n2, n1] at r5 ⊢
    unfold bootCost
    omega

end PVNP.Discrete.SweepReg.Ev
