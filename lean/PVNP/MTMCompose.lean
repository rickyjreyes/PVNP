import PVNP.PartIIUniform

/-!
Sequential composition on the native two-way, single-head MTM of def:tm.
Two independent alphabet tracks share the physical head; an origin marker
and finite side flag permit return to zero without an integer-coordinate oracle.
The input and final output use the existing MTM.Shows convention (a binary
prefix followed by a blank, with no assumption about garbage elsewhere).
-/
namespace PVNP.PartIITuring.MTM

/-- Every cell beyond the initial input and the visited head range remains blank. -/
theorem compose_blank_right (M : MTM) (x : List Bool) :
    ∀ (t : ℕ) (i : ℤ), (x.length : ℤ) + t ≤ i →
      (M.run (M.init x) t).tape i = M.blank
  | 0, i, hi => by
    exact M.inputTape_blank (Or.inr (by omega))
  | t + 1, i, hi => by
    have hh := PVNP.PartIITwoPhase.head_bound M x t
    rw [abs_le] at hh
    have hne : i ≠ (M.run (M.init x) t).head := by omega
    rw [M.run_succ]
    simp only [MTM.step, Function.update_of_ne hne]
    exact compose_blank_right M x t i (by omega)

/-- Native output size bound, with no assumption on the head position or garbage. -/
theorem compose_shows_length (M : MTM) {x y : List Bool} {t : ℕ}
    (h : M.Shows (M.run (M.init x) t) y) : y.length ≤ x.length + t := by
  by_contra hn
  have hi : x.length + t < y.length := by omega
  have hb := compose_blank_right M x t (↑(x.length + t) : ℤ) (by push_cast; omega)
  exact M.inp_ne_blank _ ((h.1 (x.length + t) hi).symm.trans hb)

theorem compose_outputs_length (M : MTM) {x y : List Bool} {B : ℕ}
    (h : M.Outputs x y B) : y.length ≤ x.length + B := by
  obtain ⟨t, ht, _, hy⟩ := h
  have := compose_shows_length M hy
  omega

namespace Composition

variable (M N : MTM)

inductive Q (A B : Type) where
  | mark | enterFirst
  | first (q : A) (left : Bool)
  | seekInL | seekInR | copyIn | rewindIn | enterSecond
  | second (q : B) (left : Bool)
  | seekOutL | seekOutR | copyOut | done
  deriving DecidableEq, Fintype

abbrev Sym := M.Γ × N.Γ × Bool
abbrev State := Q M.Q N.Q

def bit (A : MTM) (a : A.Γ) : Bool := decide (a = A.inp true)

@[simp] theorem bit_inp (A : MTM) (b : Bool) : bit A (A.inp b) = b := by
  cases b
  · have h : A.inp false ≠ A.inp true := fun h => Bool.noConfusion (A.inp_inj h)
    simp [bit, h]
  · simp [bit]

/-- One copy transition, not a whole-word host-language operation. -/
def copyInδ (a : Sym M N) : State M N × Sym M N × Mv :=
  if a.1 = M.blank then
    if a.2.2 then (.enterSecond, a, .R) else (.rewindIn, a, .L)
  else (.copyIn, (a.1, N.inp (bit M a.1), a.2.2), .R)

/-- Final output is normalized to the composite's actual input alphabet. -/
def copyOutδ (a : Sym M N) : State M N × Sym M N × Mv :=
  if a.2.1 = N.blank then (.done, (M.blank, N.blank, false), .R)
  else (.copyOut, (M.inp (bit N a.2.1), N.blank, false), .R)

def delta : State M N → Sym M N → State M N × Sym M N × Mv
  | .mark, a => (.enterFirst, (a.1, a.2.1, true), .R)
  | .enterFirst, a => (.first M.q0 false, a, .L)
  | .first q s, a =>
    if q = M.qacc ∨ q = M.qrej then
      if a.2.2 then copyInδ M N a
      else if s then (.seekInR, a, .R) else (.seekInL, a, .L)
    else
      let d := M.δ q a.1
      (.first d.1 (if a.2.2 then decide (d.2.2 = .L) else s),
        (d.2.1, a.2.1, a.2.2), d.2.2)
  | .seekInL, a => if a.2.2 then copyInδ M N a else (.seekInL, a, .L)
  | .seekInR, a => if a.2.2 then copyInδ M N a else (.seekInR, a, .R)
  | .copyIn, a => copyInδ M N a
  | .rewindIn, a => if a.2.2 then (.enterSecond, a, .R) else (.rewindIn, a, .L)
  | .enterSecond, a => (.second N.q0 false, a, .L)
  | .second q s, a =>
    if q = N.qacc ∨ q = N.qrej then
      if a.2.2 then copyOutδ M N a
      else if s then (.seekOutR, a, .R) else (.seekOutL, a, .L)
    else
      let d := N.δ q a.2.1
      (.second d.1 (if a.2.2 then decide (d.2.2 = .L) else s),
        (a.1, d.2.1, a.2.2), d.2.2)
  | .seekOutL, a => if a.2.2 then copyOutδ M N a else (.seekOutL, a, .L)
  | .seekOutR, a => if a.2.2 then copyOutδ M N a else (.seekOutR, a, .R)
  | .copyOut, a => copyOutδ M N a
  | .done, a => (.done, a, .R)

/-- The actual composed native MTM. No uncharged tape transfer in its transition table. -/
def machine : MTM where
  Q := State M N
  Γ := Sym M N
  blank := (M.blank, N.blank, false)
  inp b := (M.inp b, N.blank, false)
  inp_inj := fun _ _ h => M.inp_inj (congrArg Prod.fst h)
  inp_ne_blank := fun b h => M.inp_ne_blank b (congrArg Prod.fst h)
  δ := delta M N
  q0 := .mark
  qacc := .done
  qrej := .done

theorem machine_step (c : (machine M N).Cfg) :
    (machine M N).step c =
      ⟨Function.update c.tape c.head (delta M N c.q (c.tape c.head)).2.1,
        c.head + (delta M N c.q (c.tape c.head)).2.2.shift,
        (delta M N c.q (c.tape c.head)).1⟩ := rfl

/-- Transfer invariant after exactly k symbols: only those target cells have been written. -/
def loaded (c : M.Cfg) (y : List Bool) (k : ℕ) (i : ℤ) : Sym M N :=
  (c.tape i, if 0 ≤ i ∧ i < (k : ℤ) then N.inp (y.getD i.toNat false) else N.blank,
    decide (i = 0))

theorem loaded_succ (c : M.Cfg) (y : List Bool) (k : ℕ) :
    Function.update (loaded M N c y k) (k : ℤ)
      (c.tape (k : ℤ), N.inp (y.getD k false), decide ((k : ℤ) = 0)) =
      loaded M N c y (k + 1) := by
  funext i
  by_cases hi : i = (k : ℤ)
  · subst i
    simp [loaded]
  · have he : (0 ≤ i ∧ i < ((k + 1 : ℕ) : ℤ)) ↔ (0 ≤ i ∧ i < (k : ℤ)) := by
      push_cast
      omega
    simp only [Function.update_of_ne hi, loaded, he]

theorem copyIn_step (c : M.Cfg) (y : List Bool) (h : M.Shows c y)
    (k : ℕ) (hk : k < y.length) :
    (machine M N).step ⟨loaded M N c y k, (k : ℤ), .copyIn⟩ =
      ⟨loaded M N c y (k + 1), (k + 1 : ℕ), .copyIn⟩ := by
  rw [machine_step]
  have hr : loaded M N c y k (k : ℤ) =
      (c.tape (k : ℤ), N.blank, decide ((k : ℤ) = 0)) := by simp [loaded]
  simp only [hr, delta, copyInδ]
  have hb : c.tape (k : ℤ) ≠ M.blank :=
    fun he => M.inp_ne_blank _ ((h.1 k hk).symm.trans he)
  rw [if_neg hb]
  have hbit : bit M (c.tape (k : ℤ)) = y.getD k false := by
    rw [h.1 k hk, bit_inp]
  simp only [hbit, Mv.shift]
  rw [loaded_succ]
  push_cast
  rfl

/-- Exact charged scan from origin: k native transitions copy k bits. -/
theorem copyIn_run (c : M.Cfg) (y : List Bool) (h : M.Shows c y) :
    ∀ k : ℕ, k ≤ y.length →
      (machine M N).run ⟨loaded M N c y 0, 0, .copyIn⟩ k =
        ⟨loaded M N c y k, (k : ℤ), .copyIn⟩
  | 0, _ => rfl
  | k + 1, hk => by
    rw [MTM.run_succ, copyIn_run c y h k (by omega)]
    exact copyIn_step M N c y h k (by omega)

/-- At the end of the scan the target track is exactly the standalone input
on ALL integer cells, including negative positions and garbage past the delimiter. -/
theorem loaded_target (c : M.Cfg) (y : List Bool) (i : ℤ) :
    (loaded M N c y y.length i).2.1 = N.inputTape y i := rfl

theorem copyIn_target (c : M.Cfg) (y : List Bool) (h : M.Shows c y) (i : ℤ) :
    (((machine M N).run ⟨loaded M N c y 0, 0, .copyIn⟩ y.length).tape i).2.1 =
      (N.init y).tape i := by
  rw [copyIn_run M N c y h y.length le_rfl]
  exact loaded_target M N c y i

end Composition
end PVNP.PartIITuring.MTM
