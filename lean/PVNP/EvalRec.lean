import PVNP.EvalWords

/-!
# The integer Taylor recurrence as a register program

The evaluator keeps the Taylor series of the Fourier array and of its conjugate reflection as
Kronecker values (`EvalKron.kv`) in register pairs, in two's complement. One order of the
recurrence needs the cubic and quintic Cauchy–Fourier products of the series computed so far;
each is a product of Kronecker values (`EvalKron.kv_mul`), so it costs a fixed number of big
multiplications.

* `run_cprodC`, `run_cprodG`: the complex product of register pairs (integers, Gaussian integers).
* `lprod`, `run_lprod`: the products of one order, `G := ξ C³D² − ν 2^d C²D`, with the cubic
  product shifted by `2^d` to the offset of the quintic one (`EvalKron.kv_offset`).
-/

namespace PVNP.Discrete.SweepReg

open PVNP.Discrete PVNP.Discrete.Sweep PVNP.Discrete.SweepArith

variable {K : ℕ}

/-- The cost bound of one clean multiplication. -/
def mulCost (N : ℕ) : ℕ := (N + 5) * (6 * (2 * N + 2))

/-- **The complex product on register pairs**, in two's complement: if the inputs hold the codes
of `xR + i xI` and `yR + i yI`, the outputs hold the codes of the real and imaginary parts of
their product, and nothing else changes. -/
theorem run_cprodC {pR pI aR aI bR bI t1 t2 x y t : Fin K}
    (hnd : [pR, pI, t1, t2, x, y, t].Nodup)
    (haR : aR ∉ [pR, t1, t2, x, y, t]) (haI : aI ∉ [pR, t1, t2, x, y, t])
    (hbR : bR ∉ [pR, t1, t2, x, y, t]) (hbI : bI ∉ [pR, t1, t2, x, y, t])
    (l : List (RC K)) (h1 : rv l t1 = 0) (h2 : rv l t2 = 0) (hx : rv l x = 0) (hy : rv l y = 0)
    (ht : rv l t = 0) (xR xI yR yI : ℤ) (hxR : rv l aR = tc l.length xR)
    (hxI : rv l aI = tc l.length xI) (hyR : rv l bR = tc l.length yR)
    (hyI : rv l bI = tc l.length yI) :
    ∃ l' c, Run (RProg.cprodC pR pI aR aI bR bI t1 t2 x y t) l l' c ∧ l'.length = l.length ∧
      rv l' = Function.update (Function.update (rv l) pR (tc l.length (xR * yR - xI * yI))) pI
        (tc l.length (xR * yI + xI * yR)) ∧
      c ≤ 4 * mulCost l.length + 4 * (2 * l.length + 2) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hnd haR haI hbR hbI
  obtain ⟨⟨hpRpI, hpRt1, hpRt2, hpRx, hpRy, hpRt⟩, ⟨hpIt1, hpIt2, hpIx, hpIy, hpIt⟩,
    ⟨ht1t2, ht1x, ht1y, ht1t⟩, ⟨ht2x, ht2y, ht2t⟩, ⟨hxy, hxt⟩, hyt⟩ := hnd
  obtain ⟨haR1, haR2, haR3, haR4, haR5, haR6⟩ := haR
  obtain ⟨haI1, haI2, haI3, haI4, haI5, haI6⟩ := haI
  obtain ⟨hbR1, hbR2, hbR3, hbR4, hbR5, hbR6⟩ := hbR
  obtain ⟨hbI1, hbI2, hbI3, hbI4, hbI5, hbI6⟩ := hbI
  set N := l.length
  -- t1 := aR bR
  obtain ⟨l1, c1, r1, n1, v1, k1⟩ := run_cmul ht1x ht1y ht1t hxy hxt hyt hbR4 l hx hy ht
  -- t2 := aI bI
  obtain ⟨l2, c2, r2, n2, v2, k2⟩ := run_cmul ht2x ht2y ht2t hxy hxt hyt hbI4 l1
    (by simp [v1, Ne.symm ht1x, hx])
    (by simp [v1, Ne.symm ht1y, hy])
    (by simp [v1, Ne.symm ht1t, ht])
  -- pR := t1 − t2
  obtain ⟨r3, n3, v3⟩ := run_prim (p := Prim.sub pR t1 t2) (by simp) l2
  set l3 := (Prim.sub pR t1 t2).apply l2
  -- t1 := aR bI ; t2 := aI bR
  obtain ⟨l4, c4, r4, n4, v4, k4⟩ := run_cmul ht1x ht1y ht1t hxy hxt hyt hbI4 l3
    (by simp [v3, v2, v1, Prim.sem, Function.update_apply, Ne.symm ht1x, Ne.symm ht2x,
      Ne.symm hpRx, hx])
    (by simp [v3, v2, v1, Prim.sem, Function.update_apply, Ne.symm ht1y, Ne.symm ht2y,
      Ne.symm hpRy, hy])
    (by simp [v3, v2, v1, Prim.sem, Function.update_apply, Ne.symm ht1t, Ne.symm ht2t,
      Ne.symm hpRt, ht])
  obtain ⟨l5, c5, r5, n5, v5, k5⟩ := run_cmul ht2x ht2y ht2t hxy hxt hyt hbR4 l4
    (by simp [v4, v3, v2, v1, Prim.sem, Function.update_apply, Ne.symm ht1x, Ne.symm ht2x,
      Ne.symm hpRx, hx])
    (by simp [v4, v3, v2, v1, Prim.sem, Function.update_apply, Ne.symm ht1y, Ne.symm ht2y,
      Ne.symm hpRy, hy])
    (by simp [v4, v3, v2, v1, Prim.sem, Function.update_apply, Ne.symm ht1t, Ne.symm ht2t,
      Ne.symm hpRt, ht])
  -- pI := t1 + t2, then clear the temporaries
  obtain ⟨r6, n6, v6⟩ := run_prim (p := Prim.add pI t1 t2) (by simp) l5
  set l6 := (Prim.add pI t1 t2).apply l5
  obtain ⟨l7, r7, n7, v7⟩ := run_clr t1 l6
  obtain ⟨l8, r8, n8, v8⟩ := run_clr t2 l7
  have hl2 : l2.length = N := by rw [n2, n1]
  have hl3 : l3.length = N := by rw [n3, hl2]
  have hl4 : l4.length = N := by rw [n4, hl3]
  have hl5 : l5.length = N := by rw [n5, hl4]
  have hl6 : l6.length = N := by rw [n6, hl5]
  refine ⟨l8, _, Run.seq (Run.seq (Run.seq r1 r2) r3) (Run.seq (Run.seq (Run.seq r4 r5) r6)
    (Run.seq r7 r8)), by rw [n8, n7, hl6], ?_, ?_⟩
  · rw [v8, v7, v6, hl5, v5, hl4, v4, hl3, v3, hl2, v2, n1, v1]
    have eR : ∀ u v : ℕ, u = tc N xR → v = tc N yR → u * v % 2 ^ N = tc N (xR * yR) := by
      intro u v hu hv; rw [hu, hv, tc_mul]
    funext m
    by_cases hm2 : m = t2
    · subst hm2
      simp [Function.update_apply, Ne.symm hpIt2, Ne.symm hpRt2, h2]
    by_cases hm1 : m = t1
    · subst hm1
      simp [Function.update_apply, Ne.symm hpIt1, Ne.symm hpRt1, h1, hm2]
    by_cases hmI : m = pI
    · subst hmI
      simp only [Prim.sem, Function.update_apply, hm1, hm2, if_false, ht1t2,
        Ne.symm ht1t2, haR2, haR3, haI2, haI3, hbR2, hbR3, hbI2, hbI3, haR1, haI1, hbR1, hbI1,
        if_true]
      rw [hxR, hyI, hxI, hyR, tc_mul, tc_mul, tc_add]
    by_cases hmR : m = pR
    · subst hmR
      simp only [Prim.sem, Function.update_apply, hm1, hm2, hmI, if_false, ht1t2,
        Ne.symm ht1t2, haR2, haR3, haI2, haI3, hbR2, hbR3, hbI2, hbI3, if_true]
      rw [hxR, hyR, hxI, hyI, tc_mul, tc_mul, tc_sub_tc]
    simp [Prim.sem, Function.update_apply, hm1, hm2, hmI, hmR]
  · have k1' : c1 ≤ mulCost N := k1
    have k2' : c2 ≤ mulCost N := by have := k2; rw [n1] at this; exact this
    have k4' : c4 ≤ mulCost N := by have := k4; rw [hl3] at this; exact this
    have k5' : c5 ≤ mulCost N := by have := k5; rw [hl4] at this; exact this
    rw [hl2, hl5, hl6, n7, hl6]
    omega

theorem gre_mul (z w : GaussianInt) : (z * w).re = z.re * w.re - z.im * w.im := by
  rw [Zsqrtd.re_mul]; ring

theorem gim_mul (z w : GaussianInt) : (z * w).im = z.re * w.im + z.im * w.re := by
  rw [Zsqrtd.im_mul]

/-- **The complex product on register pairs, for Gaussian integers.** -/
theorem run_cprodG {pR pI aR aI bR bI t1 t2 x y t : Fin K}
    (hnd : [pR, pI, t1, t2, x, y, t].Nodup)
    (haR : aR ∉ [pR, t1, t2, x, y, t]) (haI : aI ∉ [pR, t1, t2, x, y, t])
    (hbR : bR ∉ [pR, t1, t2, x, y, t]) (hbI : bI ∉ [pR, t1, t2, x, y, t])
    (l : List (RC K)) (h1 : rv l t1 = 0) (h2 : rv l t2 = 0) (hx : rv l x = 0) (hy : rv l y = 0)
    (ht : rv l t = 0) (z w : GaussianInt) (hzR : rv l aR = tc l.length z.re)
    (hzI : rv l aI = tc l.length z.im) (hwR : rv l bR = tc l.length w.re)
    (hwI : rv l bI = tc l.length w.im) :
    ∃ l' c, Run (RProg.cprodC pR pI aR aI bR bI t1 t2 x y t) l l' c ∧ l'.length = l.length ∧
      rv l' = Function.update (Function.update (rv l) pR (tc l.length (z * w).re)) pI
        (tc l.length (z * w).im) ∧
      c ≤ 4 * mulCost l.length + 4 * (2 * l.length + 2) := by
  obtain ⟨l', c, hr, hn, hv, hc⟩ := run_cprodC hnd haR haI hbR hbI l h1 h2 hx hy ht
    z.re z.im w.re w.im hzR hzI hwR hwI
  exact ⟨l', c, hr, hn, by rw [hv, gre_mul, gim_mul], hc⟩

end PVNP.Discrete.SweepReg

namespace PVNP.Discrete.SweepReg.Ev

open PVNP.Discrete PVNP.Discrete.Sweep PVNP.Discrete.SweepArith PVNP.Discrete.SweepReg

/-- The evaluator's register count. Registers `0` and `1` hold the input and its marker. -/
abbrev KK : ℕ := 128

/-! Scratch and temporaries: zero between operations. -/
abbrev S1 : Fin KK := 2
abbrev S2 : Fin KK := 3
abbrev S3 : Fin KK := 4
abbrev S4 : Fin KK := 5
abbrev T1 : Fin KK := 6
abbrev T2 : Fin KK := 7
/-! Constants. -/
abbrev O1 : Fin KK := 8
abbrev EX : Fin KK := 9
abbrev MSK : Fin KK := 10
abbrev HLF : Fin KK := 11
abbrev ZR : Fin KK := 12
abbrev WB : Fin KK := 13
abbrev WD : Fin KK := 14
abbrev W1 : Fin KK := 15
abbrev M1 : Fin KK := 16
abbrev RR : Fin KK := 17
abbrev FB : Fin KK := 18
abbrev D2B : Fin KK := 19
abbrev D4B : Fin KK := 20
abbrev NFB : Fin KK := 21
abbrev ALP : Fin KK := 22
abbrev BET : Fin KK := 23
abbrev MU : Fin KK := 24
abbrev NU : Fin KK := 25
abbrev XI : Fin KK := 26
/-! The series of Taylor coefficients and its conjugate reflection. -/
abbrev CR : Fin KK := 27
abbrev CI : Fin KK := 28
abbrev DR : Fin KK := 29
abbrev DI : Fin KK := 30
/-! Products of one order. -/
abbrev P1R : Fin KK := 31
abbrev P1I : Fin KK := 32
abbrev CUR : Fin KK := 33
abbrev CUI : Fin KK := 34
abbrev Q2R : Fin KK := 35
abbrev Q2I : Fin KK := 36
abbrev Q3R : Fin KK := 37
abbrev Q3I : Fin KK := 38
abbrev GR : Fin KK := 39
abbrev GI : Fin KK := 40
/-! The mode loop. -/
abbrev CNT : Fin KK := 41
abbrev PP : Fin KK := 42
abbrev I1 : Fin KK := 43
abbrev I2 : Fin KK := 44
abbrev JB : Fin KK := 45
abbrev BC : Fin KK := 46
abbrev B5 : Fin KK := 47
abbrev BN : Fin KK := 48
abbrev BV : Fin KK := 49
abbrev WCR : Fin KK := 50
abbrev WCI : Fin KK := 51
abbrev WGR : Fin KK := 52
abbrev WGI : Fin KK := 53
abbrev K1 : Fin KK := 54
abbrev K2 : Fin KK := 55
abbrev WK : Fin KK := 56
abbrev TR : Fin KK := 57
abbrev TI : Fin KK := 58
abbrev XT : Fin KK := 59



open RProg

/-- Scratch, temporaries and product registers hold zero. -/
def Clean (σ : Fin KK → ℕ) : Prop :=
  σ S1 = 0 ∧ σ S2 = 0 ∧ σ S3 = 0 ∧ σ S4 = 0 ∧ σ T1 = 0 ∧ σ T2 = 0 ∧
  σ P1R = 0 ∧ σ P1I = 0 ∧ σ CUR = 0 ∧ σ CUI = 0 ∧ σ Q2R = 0 ∧ σ Q2I = 0 ∧ σ Q3R = 0 ∧
  σ Q3I = 0 ∧ σ GR = 0 ∧ σ GI = 0

/-- **The products of one order**: `G := ξ ((((C C) C) D) D) − ν 2^{d} ((C C) D)` on `GR, GI`. -/
def lprod : RProg KK :=
  .seq (cprodC P1R P1I CR CI CR CI T1 T2 S1 S2 S3) <|
  .seq (cprodC CUR CUI P1R P1I DR DI T1 T2 S1 S2 S3) <|
  .seq (cprodC Q2R Q2I P1R P1I CR CI T1 T2 S1 S2 S3) <|
  .seq (cprodC Q3R Q3I Q2R Q2I DR DI T1 T2 S1 S2 S3) <|
  .seq (cprodC GR GI Q3R Q3I DR DI T1 T2 S1 S2 S3) <|
  .seq (cshl CUR D2B S1 O1) <| .seq (cshl CUI D2B S1 O1) <|
  .seq (cmul CUR NU CUR S1 S2 S3) <| .seq (cmul CUI NU CUI S1 S2 S3) <|
  .seq (cmul GR XI GR S1 S2 S3) <| .seq (cmul GI XI GI S1 S2 S3) <|
  .seq (.prim (.sub GR GR CUR)) <| .seq (.prim (.sub GI GI CUI)) <|
  .seq (clr P1R) <| .seq (clr P1I) <| .seq (clr CUR) <| .seq (clr CUI) <|
  .seq (clr Q2R) <| .seq (clr Q2I) <| .seq (clr Q3R) (clr Q3I)

/-- The cost arithmetic of the level products. -/
theorem lprod_cost {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 Mc P B : ℕ}
    (h1 : a1 ≤ 4 * Mc + 4 * B) (h2 : a2 ≤ 4 * Mc + 4 * B) (h3 : a3 ≤ 4 * Mc + 4 * B)
    (h4 : a4 ≤ 4 * Mc + 4 * B) (h5 : a5 ≤ 4 * Mc + 4 * B) (h6 : a6 ≤ 3 * B + P)
    (h7 : a7 ≤ 3 * B + P) (h8 : a8 ≤ Mc) (h9 : a9 ≤ Mc) (h10 : a10 ≤ Mc) (h11 : a11 ≤ Mc) :
    a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + (a8 + (a9 + (a10 + (a11 + (B + (B + (B + (B +
      (B + (B + (B + (B + (B + B))))))))))))))))))) ≤ 24 * Mc + 2 * P + 36 * B := by
  omega

theorem run_lprod (l : List (RC KK)) (hc : Clean (rv l)) (c d : GaussianInt) (nu xi : ℤ)
    (d2b : ℕ) (hCR : rv l CR = tc l.length c.re) (hCI : rv l CI = tc l.length c.im)
    (hDR : rv l DR = tc l.length d.re) (hDI : rv l DI = tc l.length d.im)
    (hNU : rv l NU = tc l.length nu) (hXI : rv l XI = tc l.length xi) (hD : rv l D2B = d2b)
    (hO : rv l O1 = 1) :
    ∃ l' cst, Run lprod l l' cst ∧ l'.length = l.length ∧
      rv l' = Function.update (Function.update (rv l) GR
        (tc l.length (xi * (c * c * c * d * d).re - nu * (c * c * d).re * 2 ^ d2b))) GI
        (tc l.length (xi * (c * c * c * d * d).im - nu * (c * c * d).im * 2 ^ d2b)) ∧
      cst ≤ 24 * mulCost l.length + 2 * (d2b * (3 * (2 * l.length + 2))) +
        36 * (2 * l.length + 2) := by
  obtain ⟨hS1, hS2, hS3, hS4, hT1, hT2, hP1R, hP1I, hCUR, hCUI, hQ2R, hQ2I, hQ3R, hQ3I, hGR,
    hGI⟩ := hc
  -- 1. P1 := C C
  obtain ⟨l1, c1, r1, n1, v1, k1⟩ := run_cprodG (pR := P1R) (pI := P1I) (aR := CR) (aI := CI)
    (bR := CR) (bI := CI) (t1 := T1) (t2 := T2) (x := S1) (y := S2) (t := S3) (by decide)
    (by decide) (by decide) (by decide) (by decide) l hT1 hT2 hS1 hS2 hS3 c c hCR hCI hCR hCI
  -- 2. CU := P1 D
  obtain ⟨l2, c2, r2, n2, v2, k2⟩ := run_cprodG (pR := CUR) (pI := CUI) (aR := P1R) (aI := P1I)
    (bR := DR) (bI := DI) (t1 := T1) (t2 := T2) (x := S1) (y := S2) (t := S3) (by decide)
    (by decide) (by decide) (by decide) (by decide) l1
    (by rw [v1]; simp +decide [hT1]) (by rw [v1]; simp +decide [hT2])
    (by rw [v1]; simp +decide [hS1]) (by rw [v1]; simp +decide [hS2])
    (by rw [v1]; simp +decide [hS3]) (c * c) d
    (by rw [v1, n1]; simp +decide) (by rw [v1, n1]; simp +decide)
    (by rw [v1, n1]; simp +decide [hDR]) (by rw [v1, n1]; simp +decide [hDI])
  -- 3. Q2 := P1 C
  obtain ⟨l3, c3, r3, n3, v3, k3⟩ := run_cprodG (pR := Q2R) (pI := Q2I) (aR := P1R) (aI := P1I)
    (bR := CR) (bI := CI) (t1 := T1) (t2 := T2) (x := S1) (y := S2) (t := S3) (by decide)
    (by decide) (by decide) (by decide) (by decide) l2
    (by rw [v2, v1]; simp +decide [hT1]) (by rw [v2, v1]; simp +decide [hT2])
    (by rw [v2, v1]; simp +decide [hS1]) (by rw [v2, v1]; simp +decide [hS2])
    (by rw [v2, v1]; simp +decide [hS3]) (c * c) c
    (by rw [v2, v1, n2, n1]; simp +decide) (by rw [v2, v1, n2, n1]; simp +decide)
    (by rw [v2, v1, n2, n1]; simp +decide [hCR]) (by rw [v2, v1, n2, n1]; simp +decide [hCI])
  -- 4. Q3 := Q2 D
  obtain ⟨l4, c4, r4, n4, v4, k4⟩ := run_cprodG (pR := Q3R) (pI := Q3I) (aR := Q2R) (aI := Q2I)
    (bR := DR) (bI := DI) (t1 := T1) (t2 := T2) (x := S1) (y := S2) (t := S3) (by decide)
    (by decide) (by decide) (by decide) (by decide) l3
    (by rw [v3, v2, v1]; simp +decide [hT1]) (by rw [v3, v2, v1]; simp +decide [hT2])
    (by rw [v3, v2, v1]; simp +decide [hS1]) (by rw [v3, v2, v1]; simp +decide [hS2])
    (by rw [v3, v2, v1]; simp +decide [hS3]) (c * c * c) d
    (by rw [v3, v2, v1, n3, n2, n1]; simp +decide) (by rw [v3, v2, v1, n3, n2, n1]; simp +decide)
    (by rw [v3, v2, v1, n3, n2, n1]; simp +decide [hDR])
    (by rw [v3, v2, v1, n3, n2, n1]; simp +decide [hDI])
  -- 5. G := Q3 D (the quintic product)
  obtain ⟨l5, c5, r5, n5, v5, k5⟩ := run_cprodG (pR := GR) (pI := GI) (aR := Q3R) (aI := Q3I)
    (bR := DR) (bI := DI) (t1 := T1) (t2 := T2) (x := S1) (y := S2) (t := S3) (by decide)
    (by decide) (by decide) (by decide) (by decide) l4
    (by rw [v4, v3, v2, v1]; simp +decide [hT1]) (by rw [v4, v3, v2, v1]; simp +decide [hT2])
    (by rw [v4, v3, v2, v1]; simp +decide [hS1]) (by rw [v4, v3, v2, v1]; simp +decide [hS2])
    (by rw [v4, v3, v2, v1]; simp +decide [hS3]) (c * c * c * d) d
    (by rw [v4, v3, v2, v1, n4, n3, n2, n1]; simp +decide)
    (by rw [v4, v3, v2, v1, n4, n3, n2, n1]; simp +decide)
    (by rw [v4, v3, v2, v1, n4, n3, n2, n1]; simp +decide [hDR])
    (by rw [v4, v3, v2, v1, n4, n3, n2, n1]; simp +decide [hDI])
  have hl5 : l5.length = l.length := by rw [n5, n4, n3, n2, n1]
  have hσ5 : rv l5 = Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (rv l) P1R (tc l.length (c * c).re)) P1I (tc l.length (c * c).im)) CUR
      (tc l.length (c * c * d).re)) CUI (tc l.length (c * c * d).im)) Q2R
      (tc l.length (c * c * c).re)) Q2I (tc l.length (c * c * c).im)) Q3R
      (tc l.length (c * c * c * d).re)) Q3I (tc l.length (c * c * c * d).im)) GR
      (tc l.length (c * c * c * d * d).re)) GI (tc l.length (c * c * c * d * d).im) := by
    rw [v5, v4, v3, v2, v1, n4, n3, n2, n1]
  -- 6–7. shift the cubic product to the quintic offset
  obtain ⟨l6, c6, r6, n6, v6, k6⟩ := run_cshl (x := CUR) (c := D2B) (t := S1) (o := O1)
    (by decide) (by decide) (by decide) l5 (by rw [hσ5]; simp +decide [hO])
    (by rw [hσ5]; simp +decide [hS1])
  obtain ⟨l7, c7, r7, n7, v7, k7⟩ := run_cshl (x := CUI) (c := D2B) (t := S1) (o := O1)
    (by decide) (by decide) (by decide) l6 (by rw [v6, hσ5]; simp +decide [hO])
    (by rw [v6, hσ5]; simp +decide [hS1])
  -- 8–11. scale by ν and ξ
  obtain ⟨l8, c8, r8, n8, v8, k8⟩ := run_cmul (p := CUR) (a := NU) (b := CUR) (x := S1) (y := S2)
    (t := S3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) l7 (by rw [v7, v6, hσ5]; simp +decide [hS1])
    (by rw [v7, v6, hσ5]; simp +decide [hS2]) (by rw [v7, v6, hσ5]; simp +decide [hS3])
  obtain ⟨l9, c9, r9, n9, v9, k9⟩ := run_cmul (p := CUI) (a := NU) (b := CUI) (x := S1) (y := S2)
    (t := S3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) l8 (by rw [v8, v7, v6, hσ5]; simp +decide [hS1])
    (by rw [v8, v7, v6, hσ5]; simp +decide [hS2]) (by rw [v8, v7, v6, hσ5]; simp +decide [hS3])
  obtain ⟨l10, c10, r10, n10, v10, k10⟩ := run_cmul (p := GR) (a := XI) (b := GR) (x := S1)
    (y := S2) (t := S3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) l9 (by rw [v9, v8, v7, v6, hσ5]; simp +decide [hS1])
    (by rw [v9, v8, v7, v6, hσ5]; simp +decide [hS2])
    (by rw [v9, v8, v7, v6, hσ5]; simp +decide [hS3])
  obtain ⟨l11, c11, r11, n11, v11, k11⟩ := run_cmul (p := GI) (a := XI) (b := GI) (x := S1)
    (y := S2) (t := S3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) l10 (by rw [v10, v9, v8, v7, v6, hσ5]; simp +decide [hS1])
    (by rw [v10, v9, v8, v7, v6, hσ5]; simp +decide [hS2])
    (by rw [v10, v9, v8, v7, v6, hσ5]; simp +decide [hS3])
  -- 12–13. G := ξ Q5 − ν 2^d CU
  obtain ⟨r12, n12, v12⟩ := run_prim (p := Prim.sub GR GR CUR) (by simp) l11
  obtain ⟨r13, n13, v13⟩ := run_prim (p := Prim.sub GI GI CUI) (by simp)
    ((Prim.sub GR GR CUR).apply l11)
  set l13 := (Prim.sub GI GI CUI).apply ((Prim.sub GR GR CUR).apply l11)
  -- 14–21. clear the products
  obtain ⟨l14, r14, n14, v14⟩ := run_clr P1R l13
  obtain ⟨l15, r15, n15, v15⟩ := run_clr P1I l14
  obtain ⟨l16, r16, n16, v16⟩ := run_clr CUR l15
  obtain ⟨l17, r17, n17, v17⟩ := run_clr CUI l16
  obtain ⟨l18, r18, n18, v18⟩ := run_clr Q2R l17
  obtain ⟨l19, r19, n19, v19⟩ := run_clr Q2I l18
  obtain ⟨l20, r20, n20, v20⟩ := run_clr Q3R l19
  obtain ⟨l21, r21, n21, v21⟩ := run_clr Q3I l20
  set N := l.length with hN
  have hl6 : l6.length = N := by rw [n6, hl5]
  have hl7 : l7.length = N := by rw [n7, hl6]
  have hl8 : l8.length = N := by rw [n8, hl7]
  have hl9 : l9.length = N := by rw [n9, hl8]
  have hl10 : l10.length = N := by rw [n10, hl9]
  have hl11 : l11.length = N := by rw [n11, hl10]
  have hl13 : l13.length = N := by rw [n13, n12, hl11]
  have hD5 : rv l5 D2B = d2b := by rw [hσ5]; simp +decide [hD]
  have e6 : rv l6 = Function.update (rv l5) CUR (tc N ((c * c * d).re * 2 ^ d2b)) := by
    rw [v6, hl5, hD5]
    congr 1
    rw [hσ5]; simp +decide [tc_mul_pow]
  have hD6 : rv l6 D2B = d2b := by rw [e6]; simp +decide [hD5]
  have e7 : rv l7 = Function.update (rv l6) CUI (tc N ((c * c * d).im * 2 ^ d2b)) := by
    rw [v7, hl6, hD6]
    congr 1
    rw [e6, hσ5]; simp +decide [tc_mul_pow]
  have e8 : rv l8 = Function.update (rv l7) CUR (tc N (nu * ((c * c * d).re * 2 ^ d2b))) := by
    rw [v8, hl7]
    congr 1
    rw [e7, e6, hσ5]; simp +decide [hNU, tc_mul]
  have e9 : rv l9 = Function.update (rv l8) CUI (tc N (nu * ((c * c * d).im * 2 ^ d2b))) := by
    rw [v9, hl8]
    congr 1
    rw [e8, e7, e6, hσ5]; simp +decide [hNU, tc_mul]
  have e10 : rv l10 = Function.update (rv l9) GR (tc N (xi * (c * c * c * d * d).re)) := by
    rw [v10, hl9]
    congr 1
    rw [e9, e8, e7, e6, hσ5]; simp +decide [hXI, tc_mul]
  have e11 : rv l11 = Function.update (rv l10) GI (tc N (xi * (c * c * c * d * d).im)) := by
    rw [v11, hl10]
    congr 1
    rw [e10, e9, e8, e7, e6, hσ5]; simp +decide [hXI, tc_mul]
  have e12 : rv ((Prim.sub GR GR CUR).apply l11) = Function.update (rv l11) GR
      (tc N (xi * (c * c * c * d * d).re - nu * (c * c * d).re * 2 ^ d2b)) := by
    rw [v12, hl11]
    simp only [Prim.sem]
    congr 1
    rw [e11, e10, e9, e8]; simp +decide [tc_sub_tc, mul_assoc]
  have e13 : rv l13 = Function.update (rv ((Prim.sub GR GR CUR).apply l11)) GI
      (tc N (xi * (c * c * c * d * d).im - nu * (c * c * d).im * 2 ^ d2b)) := by
    rw [v13, n12, hl11]
    simp only [Prim.sem]
    congr 1
    rw [e12, e11, e10, e9]; simp +decide [tc_sub_tc, mul_assoc]
  refine ⟨l21, _, Run.seq r1 (Run.seq r2 (Run.seq r3 (Run.seq r4 (Run.seq r5 (Run.seq r6
    (Run.seq r7 (Run.seq r8 (Run.seq r9 (Run.seq r10 (Run.seq r11 (Run.seq r12 (Run.seq r13
    (Run.seq r14 (Run.seq r15 (Run.seq r16 (Run.seq r17 (Run.seq r18 (Run.seq r19
    (Run.seq r20 r21))))))))))))))))))), ?_, ?_, ?_⟩
  · rw [n21, n20, n19, n18, n17, n16, n15, n14, hl13]
  · rw [v21, v20, v19, v18, v17, v16, v15, v14, e13, e12, e11, e10, e9, e8, e7, e6, hσ5]
    funext m
    by_cases h1 : m = P1R
    · subst h1; simp +decide [hP1R]
    by_cases h2 : m = P1I
    · subst h2; simp +decide [hP1I]
    by_cases h3 : m = CUR
    · subst h3; simp +decide [hCUR]
    by_cases h4 : m = CUI
    · subst h4; simp +decide [hCUI]
    by_cases h5 : m = Q2R
    · subst h5; simp +decide [hQ2R]
    by_cases h6 : m = Q2I
    · subst h6; simp +decide [hQ2I]
    by_cases h7 : m = Q3R
    · subst h7; simp +decide [hQ3R]
    by_cases h8 : m = Q3I
    · subst h8; simp +decide [hQ3I]
    by_cases h9 : m = GR
    · subst h9; simp +decide
    by_cases h10 : m = GI
    · subst h10; simp +decide
    simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  · have k2' : c2 ≤ 4 * mulCost N + 4 * (2 * N + 2) := by have := k2; rwa [n1] at this
    have k3' : c3 ≤ 4 * mulCost N + 4 * (2 * N + 2) := by have := k3; rwa [n2, n1] at this
    have k4' : c4 ≤ 4 * mulCost N + 4 * (2 * N + 2) := by
      have := k4; rwa [n3, n2, n1] at this
    have k5' : c5 ≤ 4 * mulCost N + 4 * (2 * N + 2) := by
      have := k5; rwa [n4, n3, n2, n1] at this
    have k6' : c6 ≤ 3 * (2 * N + 2) + d2b * (3 * (2 * N + 2)) := by
      have := k6; rwa [hl5, hD5] at this
    have k7' : c7 ≤ 3 * (2 * N + 2) + d2b * (3 * (2 * N + 2)) := by
      have := k7; rwa [hl6, hD6] at this
    have k8' : c8 ≤ mulCost N := by have := k8; rwa [hl7] at this
    have k9' : c9 ≤ mulCost N := by have := k9; rwa [hl8] at this
    have k10' : c10 ≤ mulCost N := by have := k10; rwa [hl9] at this
    have k11' : c11 ≤ mulCost N := by have := k11; rwa [hl10] at this
    rw [n20, n19, n18, n17, n16, n15, n14, hl13, n12, hl11]
    exact lprod_cost k1 k2' k3' k4' k5' k6' k7' k8' k9' k10' k11'

end PVNP.Discrete.SweepReg.Ev
