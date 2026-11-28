import PVNP.EvalParams

/-!
# Straight-line register programs for the evaluator's setup

`SI` is a small instruction set (addition, subtraction, multiplication, left shift, division,
copy, clear) whose macros share the scratch registers `S1 … S4` and the unit `O1`. `SL.spec`
proves once, by induction on the list, that a straight-line list of such instructions runs with
the composed effect and the summed cost; `rep` repeats a straight-line body a counted number of
times. The setup of the evaluator is assembled from these.
-/

namespace PVNP.Discrete.SweepReg.Ev

open PVNP.Discrete PVNP.Discrete.Sweep PVNP.Discrete.SweepArith PVNP.Discrete.SweepReg RProg
open PVNP.Eval
open PVNP.Torus (Z2)

/-- `t := t + k · r_{O1}`. -/
def addN (t : Fin KK) : ℕ → RProg KK
  | 0 => RProg.mov O1 O1
  | k + 1 => .seq (.prim (.add t t O1)) (addN t k)

/-- `t := t · r_b^k`. -/
def mulN (t b : Fin KK) : ℕ → RProg KK
  | 0 => RProg.mov O1 O1
  | k + 1 => .seq (cmul t t b S1 S2 S3) (mulN t b k)

theorem aspec_nop : ASpec (RProg.mov O1 O1 : RProg KK) pT (fun σ => σ) cP :=
  ASpec.congrF (aspec_mov O1 O1) fun σ => by
    funext m
    simp only [fMov, Function.update_apply]
    split_ifs with h <;> simp [h]

theorem aspec_addN (t : Fin KK) (ht : t ≠ O1) : ∀ k : ℕ,
    ASpec (addN t k) pT (fun σ => Function.update σ t (σ t + k * σ O1)) (fun N _ => (k + 1) * (2 * N + 2))
  | 0 => (ASpec.congrF aspec_nop fun σ => by simp).mono fun N σ _ => ⟨trivial, by simp [cP]⟩
  | k + 1 => by
    refine (ASpec.congrF ((aspec_add t t O1).seq (aspec_addN t ht k)) fun σ => ?_).mono
      fun N σ _ => ⟨⟨trivial, trivial⟩, le_of_eq (by simp only [cP]; ring)⟩
    funext m
    simp only [fAdd, Function.update_apply, if_neg (Ne.symm ht)]
    split_ifs <;> simp_all; ring

theorem aspec_mulN (t b : Fin KK) (htb : t ≠ b) (h1 : t ≠ S1) (h2 : t ≠ S2) (h3 : t ≠ S3)
    (hb : b ≠ S1) : ∀ k : ℕ,
    ASpec (mulN t b k) (pMul S1 S2 S3) (fun σ => Function.update σ t (σ t * σ b ^ k))
      (fun N _ => k * mulCost N + (2 * N + 2))
  | 0 => (ASpec.congrF aspec_nop fun σ => by simp).mono fun N σ _ => ⟨trivial, by simp [cP]⟩
  | k + 1 => by
    refine (ASpec.congrF ((aspec_mul h1 h2 h3 (by decide) (by decide) (by decide) hb).seq
      (aspec_mulN t b htb h1 h2 h3 hb k)) fun σ => ?_).mono
      fun N σ hp => ⟨⟨hp, ?_⟩, le_of_eq (by simp only [cMul]; ring)⟩
    · funext m
      simp only [fMul, Function.update_apply, if_neg (Ne.symm htb)]
      split_ifs <;> simp_all; ring
    · obtain ⟨a1, a2, a3⟩ := hp
      refine ⟨?_, ?_, ?_⟩ <;> simp only [fMul, Function.update_apply] <;>
        simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, a1, a2, a3]

/-- The straight-line instructions. -/
inductive SInstr
  | add (t a b : Fin KK)
  | sub (t a b : Fin KK)
  | mul (t a b : Fin KK)
  | shl (t s : Fin KK)
  | div (q r a d : Fin KK)
  | mov (t a : Fin KK)
  | clr (t : Fin KK)
  /-- Read the word at bit `e` of `V + E` (offset binary, width `Wb`, at most `M` words). -/
  | crd (t V E e mask half : Fin KK) (Wb M : ℕ)
  /-- Add `w · 2^e` to `O`. -/
  | cwr (O w e : Fin KK)
  /-- `t := c`. -/
  | cst (t : Fin KK) (c : ℕ)
  /-- `t := r_b^k`. -/
  | pow (t b : Fin KK) (k : ℕ)

namespace SInstr

def prog : SInstr → RProg KK
  | add t a b => .prim (.add t a b)
  | sub t a b => .prim (.sub t a b)
  | mul t a b => cmul t a b S1 S2 S3
  | shl t s => cshl t s S1 O1
  | div q r a d => cdiv q r a d S1 S2 S3 S4 O1
  | mov t a => RProg.mov t a
  | clr t => RProg.clr t
  | crd t V E e mask half _ _ => RProg.crd t V E e S1 mask half O1
  | cwr O w e => RProg.cwr O w e S1 S2 O1
  | cst t c => .seq (RProg.clr t) (addN t c)
  | pow t b k => .seq (.seq (RProg.clr t) (addN t 1)) (mulN t b k)

def eff : SInstr → (Fin KK → ℤ) → Fin KK → ℤ
  | add t a b => fAdd t a b
  | sub t a b => fSub t a b
  | mul t a b => fMul t a b
  | shl t s => fShl t s
  | div q r a d => fCdiv q r a d
  | mov t a => fMov t a
  | clr t => fClr t
  | crd t V E e _ _ Wb _ => fCrd Wb t V E e
  | cwr O w e => fCwr O w e
  | cst t c => fun σ => Function.update σ t (c * σ O1)
  | pow t b k => fun σ => Function.update σ t (σ O1 * σ b ^ k)

def pre : SInstr → ℕ → (Fin KK → ℤ) → Prop
  | mul _ _ _ => pMul S1 S2 S3
  | shl _ s => pShl s S1 O1
  | div _ _ a d => pCdiv a d S1 S2 S3 S4 O1
  | crd _ V E e mask half Wb M => pCrd Wb M V E e S1 mask half O1
  | cwr _ _ e => pCwr e S1 S2 O1
  | pow _ _ _ => pMul S1 S2 S3
  | _ => pT

def cost : SInstr → ℕ → (Fin KK → ℤ) → ℕ
  | mul _ _ _ => cMul
  | shl _ _ => cShl
  | div _ _ _ _ => cCdiv
  | crd _ _ _ _ _ _ _ _ => cCrd
  | cwr _ _ _ => cCwr
  | cst _ c => fun N _ => (c + 2) * (2 * N + 2)
  | pow _ _ k => fun N _ => 3 * (2 * N + 2) + (k * mulCost N + (2 * N + 2))
  | _ => cP

/-- The cost weight of an instruction. -/
def wt : SInstr → ℕ
  | cst _ c => c + 2
  | pow _ _ k => k + 4
  | _ => 1

/-- The reserved registers: the scratch of the macros and the unit. -/
def rsv : List (Fin KK) := [S1, S2, S3, S4, O1]

/-- The registers an instruction writes. -/
def tgt : SInstr → List (Fin KK)
  | add t _ _ => [t]
  | sub t _ _ => [t]
  | mul t _ _ => [t]
  | shl t _ => [t]
  | div q r _ _ => [q, r]
  | mov t _ => [t]
  | clr t => [t]
  | crd t _ _ _ _ _ _ _ => [t]
  | cwr O _ _ => [O]
  | cst t _ => [t]
  | pow t _ _ => [t]

/-- Well-formedness: no reserved register is written, and the macro side conditions hold. -/
def ok : SInstr → Prop
  | mul t _ b => t ∉ rsv ∧ b ≠ S1
  | div q r _ d => q ∉ rsv ∧ r ∉ rsv ∧ q ≠ r ∧ d ≠ r ∧ d ≠ q
  | crd t _ _ e mask half _ _ => t ∉ rsv ∧ t ≠ mask ∧ t ≠ half ∧ t ≠ e ∧ mask ≠ S1 ∧ half ≠ S1
  | cwr O _ e => O ∉ rsv ∧ e ≠ S1
  | pow t b _ => t ∉ rsv ∧ t ≠ b ∧ b ≠ S1
  | i => ∀ t ∈ i.tgt, t ∉ rsv

theorem spec (i : SInstr) (h : i.ok) : ASpec i.prog i.pre i.eff i.cost := by
  cases i with
  | add t a b => exact aspec_add t a b
  | sub t a b => exact aspec_sub t a b
  | mul t a b =>
    obtain ⟨h1, h2⟩ := h
    simp only [rsv, List.mem_cons, List.not_mem_nil, or_false, not_or] at h1
    exact aspec_mul h1.1 h1.2.1 h1.2.2.1 (by decide) (by decide) (by decide) h2
  | shl t s =>
    have h1 := h t (by simp [tgt])
    simp only [rsv, List.mem_cons, List.not_mem_nil, or_false, not_or] at h1
    exact aspec_shl h1.1 (by decide) h1.2.2.2.2
  | div q r a d =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    simp only [rsv, List.mem_cons, List.not_mem_nil, or_false, not_or] at h1 h2
    exact aspec_cdiv h3 h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h2.1 h2.2.1 h2.2.2.1 h2.2.2.2.1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Ne.symm h1.2.2.2.2) (Ne.symm h2.2.2.2.2) (by decide) (by decide) (by decide) (by decide)
      h4 h5
  | mov t a => exact aspec_mov t a
  | clr t => exact aspec_clr t
  | crd t V E e mask half Wb M =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    simp only [rsv, List.mem_cons, List.not_mem_nil, or_false, not_or] at h1
    exact aspec_crd h1.1 h1.2.2.2.2 (by decide) h2 h3 h4 (Ne.symm h5) (Ne.symm h6) Wb M
  | cwr O w e =>
    obtain ⟨h1, h2⟩ := h
    simp only [rsv, List.mem_cons, List.not_mem_nil, or_false, not_or] at h1
    exact aspec_cwr (by decide) (by decide) (by decide) (Ne.symm h2) h1.1 h1.2.1
  | cst t c =>
    have h1 := h t (by simp [tgt])
    simp only [rsv, List.mem_cons, List.not_mem_nil, or_false, not_or] at h1
    refine (ASpec.congrF ((aspec_clr t).seq (aspec_addN t h1.2.2.2.2 c)) fun σ => ?_).mono
      fun N σ _ => ⟨⟨trivial, trivial⟩, le_of_eq (by simp only [cP, cost]; ring)⟩
    funext m
    simp only [eff, fClr, Function.update_apply]
    split_ifs <;> simp_all
  | pow t b k =>
    obtain ⟨h1, h2, h3⟩ := h
    simp only [rsv, List.mem_cons, List.not_mem_nil, or_false, not_or] at h1
    refine (ASpec.congrF (((aspec_clr t).seq (aspec_addN t h1.2.2.2.2 1)).seq
      (aspec_mulN t b h2 h1.1 h1.2.1 h1.2.2.1 h3 k)) fun σ => ?_).mono
      fun N σ hp => ⟨⟨⟨trivial, trivial⟩, ?_⟩, le_of_eq (by simp only [cP, cost]; ring)⟩
    · funext m
      simp only [eff, fClr, Function.update_apply]
      split_ifs <;> simp_all
    · obtain ⟨a1, a2, a3⟩ := hp
      refine ⟨?_, ?_, ?_⟩ <;> simp only [fClr, Function.update_apply] <;>
        simp [Ne.symm h1.1, Ne.symm h1.2.1, Ne.symm h1.2.2.1, a1, a2, a3]

/-- An instruction leaves every register it does not write unchanged. -/
theorem eff_frame (i : SInstr) {m : Fin KK} (hm : m ∉ i.tgt) (σ : Fin KK → ℤ) : i.eff σ m = σ m := by
  cases i <;> simp only [tgt, List.mem_cons, List.not_mem_nil, or_false, not_or] at hm <;>
    simp [eff, fAdd, fSub, fMul, fShl, fCdiv, fMov, fClr, fCrd, fCwr, hm]

/-- The cost of every instruction is at most `cI N`. -/
def cI (N : ℕ) : ℕ := 20 * (N + 5) * (2 * N + 2)

theorem cost_le (i : SInstr) (N : ℕ) (σ : Fin KK → ℤ) : i.cost N σ ≤ i.wt * cI N := by
  have hb : 2 * N + 2 ≤ cI N := by unfold cI; nlinarith
  have hm : mulCost N ≤ cI N := by unfold cI mulCost; nlinarith
  cases i
  case cst t c => simp only [cost, wt]; exact Nat.mul_le_mul_left _ hb
  case pow t b k => simp only [cost, wt]; have := Nat.mul_le_mul_left k hm; nlinarith
  all_goals simp only [cost, wt, cP, cMul, cShl, cCdiv, cCrd, cCwr, mulCost, cI]; nlinarith

end SInstr

/-! ### Straight-line lists -/

namespace SL

def prog : List SInstr → RProg KK
  | [] => RProg.mov O1 O1
  | i :: l => .seq i.prog (prog l)

def eff : List SInstr → (Fin KK → ℤ) → Fin KK → ℤ
  | [] => fun σ => σ
  | i :: l => fun σ => eff l (i.eff σ)

def pre : List SInstr → ℕ → (Fin KK → ℤ) → Prop
  | [] => pT
  | i :: l => fun N σ => i.pre N σ ∧ pre l N (i.eff σ)

def cost : List SInstr → ℕ → (Fin KK → ℤ) → ℕ
  | [] => cP
  | i :: l => fun N σ => i.cost N σ + cost l N (i.eff σ)

theorem spec : ∀ l : List SInstr, (∀ i ∈ l, i.ok) → ASpec (prog l) (pre l) (eff l) (cost l)
  | [], _ => ASpec.congrF (aspec_mov O1 O1) fun σ => by
      funext m
      simp only [fMov, Function.update_apply, eff]
      split_ifs with h <;> simp [h]
  | i :: l, h => (SInstr.spec i (h i (List.mem_cons_self ..))).seq
      (spec l fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem eff_append (l₁ l₂ : List SInstr) (σ : Fin KK → ℤ) :
    eff (l₁ ++ l₂) σ = eff l₂ (eff l₁ σ) := by
  induction l₁ generalizing σ with
  | nil => rfl
  | cons i l ih => exact ih (i.eff σ)

theorem pre_append (l₁ l₂ : List SInstr) (N : ℕ) (σ : Fin KK → ℤ) :
    pre (l₁ ++ l₂) N σ ↔ pre l₁ N σ ∧ pre l₂ N (eff l₁ σ) := by
  induction l₁ generalizing σ with
  | nil => simp [pre, pT, eff]
  | cons i l ih =>
    simp only [List.cons_append, pre, eff]
    rw [ih]
    tauto

/-- The total cost weight of a list. -/
def wt : List SInstr → ℕ
  | [] => 1
  | i :: l => i.wt + wt l

theorem cost_le (l : List SInstr) (N : ℕ) (σ : Fin KK → ℤ) :
    cost l N σ ≤ wt l * SInstr.cI N := by
  induction l generalizing σ with
  | nil => simp [cost, wt, cP, SInstr.cI]; nlinarith
  | cons i l ih =>
    simp only [cost, wt]
    have := SInstr.cost_le i N σ
    have := ih (i.eff σ)
    nlinarith

/-- The registers a list writes. -/
def tgt : List SInstr → List (Fin KK)
  | [] => []
  | i :: l => i.tgt ++ tgt l

theorem eff_frame (l : List SInstr) {m : Fin KK} (hm : m ∉ tgt l) (σ : Fin KK → ℤ) :
    eff l σ m = σ m := by
  induction l generalizing σ with
  | nil => rfl
  | cons i l ih =>
    simp only [tgt, List.mem_append, not_or] at hm
    simp only [eff]
    rw [ih hm.2, SInstr.eff_frame i hm.1]

end SL

/-! ### Blocks -/

/-- `t := c`. -/
def cstL (t : Fin KK) (c : ℕ) : List SInstr := SInstr.clr t :: List.replicate c (SInstr.add t t O1)

theorem eff_rep_add (t : Fin KK) (ht : t ≠ O1) :
    ∀ (c : ℕ) (σ : Fin KK → ℤ), σ O1 = 1 →
      SL.eff (List.replicate c (SInstr.add t t O1)) σ = Function.update σ t (σ t + c)
  | 0, σ, _ => by simp [SL.eff]
  | c + 1, σ, h1 => by
    simp only [List.replicate_succ, SL.eff]
    have h1' : (SInstr.eff (SInstr.add t t O1) σ) O1 = 1 := by
      simp [SInstr.eff, fAdd, Ne.symm ht, h1]
    rw [eff_rep_add t ht c _ h1']
    funext m
    simp only [SInstr.eff, fAdd, Function.update_apply]
    split_ifs <;> simp_all; ring

theorem cstL_eff (t : Fin KK) (c : ℕ) (ht : t ≠ O1) (σ : Fin KK → ℤ) (h1 : σ O1 = 1) :
    SL.eff (cstL t c) σ = Function.update σ t c := by
  simp only [cstL, SL.eff]
  rw [eff_rep_add t ht c _ (by simp [SInstr.eff, fClr, Ne.symm ht, h1])]
  funext m
  simp [SInstr.eff, fClr, Function.update_apply]
  split_ifs <;> simp_all

theorem cstL_pre (t : Fin KK) (c : ℕ) (N : ℕ) (σ : Fin KK → ℤ) : SL.pre (cstL t c) N σ := by
  simp only [cstL, SL.pre]
  refine ⟨trivial, ?_⟩
  generalize SInstr.eff (SInstr.clr t) σ = τ
  induction c generalizing τ with
  | zero => trivial
  | succ c ih => exact ⟨trivial, ih _⟩

theorem cstL_ok (t : Fin KK) (c : ℕ) (ht : t ∉ SInstr.rsv) : ∀ i ∈ cstL t c, i.ok := by
  intro i hi
  simp only [cstL, List.mem_cons, List.mem_replicate] at hi
  rcases hi with rfl | ⟨-, rfl⟩ <;> simpa [SInstr.ok, SInstr.tgt] using ht

theorem cstL_length (t : Fin KK) (c : ℕ) : (cstL t c).length = c + 1 := by simp [cstL]

theorem cstL_tgt (t : Fin KK) (c : ℕ) : ∀ m ∈ SL.tgt (cstL t c), m = t := by
  intro m hm
  simp only [cstL, SL.tgt, SInstr.tgt, List.cons_append, List.nil_append, List.mem_cons] at hm
  rcases hm with rfl | hm
  · rfl
  · induction c with
    | zero => simp [SL.tgt] at hm
    | succ c ih =>
      simp only [List.replicate_succ, SL.tgt, SInstr.tgt, List.cons_append, List.nil_append,
        List.mem_cons] at hm
      rcases hm with rfl | hm
      · rfl
      · exact ih hm

/-! ### Counted repetition -/

/-- Repeat `body` while the counter `c` is nonzero, decrementing it after each pass. -/
def rep (c : Fin KK) (body : List SInstr) : RProg KK :=
  .loop c (SL.prog (body ++ [SInstr.sub c c O1]))

/-- One pass of a repetition. -/
def repG (c : Fin KK) (body : List SInstr) : (Fin KK → ℤ) → Fin KK → ℤ :=
  SL.eff (body ++ [SInstr.sub c c O1])

theorem repG_ctr (c : Fin KK) (body : List SInstr) (hcO : c ≠ O1) (hc : c ∉ SL.tgt body)
    (hO : O1 ∉ SL.tgt body) (σ : Fin KK → ℤ) (h1 : σ O1 = 1) : ∀ i, (repG c body)^[i] σ c = σ c - i ∧
      (repG c body)^[i] σ O1 = 1
  | 0 => by simp [h1]
  | i + 1 => by
    obtain ⟨ih1, ih2⟩ := repG_ctr c body hcO hc hO σ h1 i
    rw [Function.iterate_succ_apply']
    set τ := (repG c body)^[i] σ
    have e1 : repG c body τ c = τ c - 1 := by
      simp only [repG, SL.eff_append, SL.eff, SInstr.eff, fSub]
      rw [Function.update_apply, if_pos rfl, SL.eff_frame body hc, SL.eff_frame body hO, ih2]
    have e2 : repG c body τ O1 = 1 := by
      simp only [repG, SL.eff_append, SL.eff, SInstr.eff, fSub]
      rw [Function.update_apply, if_neg (Ne.symm hcO), SL.eff_frame body hO, ih2]
    refine ⟨?_, e2⟩
    rw [e1, ih1]
    push_cast
    ring

/-- **Counted repetition.** From a file with counter `k`, the loop runs `k` passes. -/
theorem run_rep (c : Fin KK) (body : List SInstr) (hok : ∀ i ∈ body, i.ok) (hcr : c ∉ SInstr.rsv)
    (hc : c ∉ SL.tgt body) (hO : O1 ∉ SL.tgt body) (N B k : ℕ) (σ : Fin KK → ℤ) (h1 : σ O1 = 1)
    (hck : σ c = k) (hk : (k : ℤ) < 2 ^ N)
    (hpre : ∀ j < k, SL.pre body N ((repG c body)^[j] σ) ∧
      SL.cost (body ++ [SInstr.sub c c O1]) N ((repG c body)^[j] σ) ≤ B)
    (l : List (RC KK)) (hl : l.length = N) (hr : rv l = fun i => tc N (σ i)) :
    ∃ l' cst, Run (rep c body) l l' cst ∧ l'.length = N ∧
      rv l' = (fun i => tc N ((repG c body)^[k] σ i)) ∧ cst ≤ k * (2 * N + 2 + B) + (2 * N + 2) := by
  have hok' : ∀ i ∈ body ++ [SInstr.sub c c O1], i.ok := by
    intro i hi
    rw [List.mem_append] at hi
    rcases hi with hi | hi
    · exact hok i hi
    · simp only [List.mem_singleton] at hi
      subst hi
      intro t ht
      simp only [SInstr.tgt, List.mem_singleton] at ht
      rw [ht]; exact hcr
  have hP := SL.spec _ hok'
  have hcO : c ≠ O1 := by
    intro h; apply hcr; rw [h]; simp [SInstr.rsv]
  have hctr := repG_ctr c body hcO hc hO σ h1
  obtain ⟨l', cst, r, hn, hv, -, hcst⟩ := aspec_loop hP N B
    (fun j τ => j ≤ k ∧ τ = (repG c body)^[k - j] σ)
    (fun j τ ⟨hj, hτ⟩ => by
      refine ⟨?_, lt_of_le_of_lt (by exact_mod_cast hj : (j : ℤ) ≤ k) hk⟩
      rw [hτ, (hctr _).1, hck]; omega)
    (fun j τ ⟨hj, hτ⟩ => by
      have hj' : k - (j + 1) < k := by omega
      obtain ⟨hp, hcB⟩ := hpre (k - (j + 1)) hj'
      refine ⟨?_, ?_, by omega, ?_⟩
      · rw [hτ, SL.pre_append]
        exact ⟨hp, trivial, trivial⟩
      · rw [hτ]; exact hcB
      · rw [hτ]
        show repG c body ((repG c body)^[k - (j + 1)] σ) = (repG c body)^[k - j] σ
        rw [← Function.iterate_succ_apply' (repG c body)]
        congr 1; omega)
    k l σ hl hr ⟨le_rfl, by simp⟩
  exact ⟨l', cst, r, hn, hv, hcst⟩

end PVNP.Discrete.SweepReg.Ev
