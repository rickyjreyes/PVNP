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

/-- Cells strictly left of the head's possible visited window remain blank.
Together with the right-side bound this accounts for native tape storage,
including garbage rather than only the output prefix. -/
theorem compose_blank_left (M : MTM) (x : List Bool) :
    ∀ (t : ℕ) (i : ℤ), i < -(t : ℤ) →
      (M.run (M.init x) t).tape i = M.blank
  | 0, i, hi => by
    exact M.inputTape_blank (Or.inl (by omega))
  | t + 1, i, hi => by
    have hh := PVNP.PartIITwoPhase.head_bound M x t
    rw [abs_le] at hh
    have hne : i ≠ (M.run (M.init x) t).head := by omega
    rw [M.run_succ]
    simp only [MTM.step, Function.update_of_ne hne]
    exact compose_blank_left M x t i (by omega)

/-- At every time up to B, all nonblank cells lie in the fixed window
[-B, |x|+B), of width |x|+2B. The head itself is bounded by B by
PartIITwoPhase.head_bound. Applies to the composed machine's finite
product alphabet and to both component machines without assumptions on
intermediate garbage. -/
theorem compose_memory_window (M : MTM) (x : List Bool) (B t : ℕ)
    (ht : t ≤ B) (i : ℤ)
    (hi : (M.run (M.init x) t).tape i ≠ M.blank) :
    -(B : ℤ) ≤ i ∧ i < (x.length : ℤ) + B := by
  constructor
  · by_contra h
    exact hi (compose_blank_left M x t i (by omega))
  · by_contra h
    exact hi (compose_blank_right M x t i (by omega))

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
  | seekInL | seekInR | enterCopyIn | copyIn | rewindIn | enterSecond
  | second (q : B) (left : Bool)
  | seekOutL | seekOutR | enterCopyOut | copyOut | done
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
      if a.2.2 then (.enterCopyIn, a, .R)
      else if s then (.seekInR, a, .R) else (.seekInL, a, .L)
    else
      let d := M.δ q a.1
      (.first d.1 (if a.2.2 then decide (d.2.2 = .L) else s),
        (d.2.1, a.2.1, a.2.2), d.2.2)
  | .seekInL, a => if a.2.2 then (.enterCopyIn, a, .R) else (.seekInL, a, .L)
  | .seekInR, a => if a.2.2 then (.enterCopyIn, a, .R) else (.seekInR, a, .R)
  | .enterCopyIn, a => (.copyIn, a, .L)
  | .copyIn, a => copyInδ M N a
  | .rewindIn, a => if a.2.2 then (.enterSecond, a, .R) else (.rewindIn, a, .L)
  | .enterSecond, a => (.second N.q0 false, a, .L)
  | .second q s, a =>
    if q = N.qacc ∨ q = N.qrej then
      if a.2.2 then (.enterCopyOut, a, .R)
      else if s then (.seekOutR, a, .R) else (.seekOutL, a, .L)
    else
      let d := N.δ q a.2.1
      (.second d.1 (if a.2.2 then decide (d.2.2 = .L) else s),
        (a.1, d.2.1, a.2.2), d.2.2)
  | .seekOutL, a => if a.2.2 then (.enterCopyOut, a, .R) else (.seekOutL, a, .L)
  | .seekOutR, a => if a.2.2 then (.enterCopyOut, a, .R) else (.seekOutR, a, .R)
  | .enterCopyOut, a => (.copyOut, a, .L)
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
  push_cast <;> rfl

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

/-- A charged segment that has not halted at any earlier transition. -/
def Segment (C : MTM) (a b : C.Cfg) (t : ℕ) : Prop :=
  C.run a t = b ∧ ∀ j < t, ¬ C.Halting (C.run a j).q

namespace Segment

theorem zero (C : MTM) (a : C.Cfg) : Segment C a a 0 :=
  ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩

theorem one {C : MTM} {a b : C.Cfg} (h : C.step a = b)
    (hn : ¬ C.Halting a.q) : Segment C a b 1 := by
  refine ⟨h, ?_⟩
  intro j hj
  have he : j = 0 := by omega
  subst j
  exact hn

theorem append {C : MTM} {a b c : C.Cfg} {t u : ℕ}
    (h : Segment C a b t) (g : Segment C b c u) : Segment C a c (t + u) := by
  refine ⟨by rw [C.run_add, h.1, g.1], ?_⟩
  intro j hj
  by_cases ht : j < t
  · exact h.2 j ht
  · have he : j = t + (j - t) := by omega
    rw [he, C.run_add, h.1]
    exact g.2 (j - t) (by omega)

end Segment

theorem halting_iff (q : State M N) : (machine M N).Halting q ↔ q = .done := by
  change (q = Q.done ∨ q = Q.done) ↔ q = Q.done
  simp

def cfg (T : ℤ → Sym M N) (h : ℤ) (q : State M N) : (machine M N).Cfg :=
  ⟨T, h, q⟩

theorem update_read (T : ℤ → Sym M N) (h : ℤ) :
    Function.update T h (T h) = T := by
  funext i
  by_cases hi : i = h
  · subst i
    simp
  · simp [hi, Function.update_of_ne]

theorem keep_step (T : ℤ → Sym M N) (h : ℤ) (q q' : State M N) (d : Mv)
    (he : delta M N q (T h) = (q', T h, d)) :
    (machine M N).step (cfg M N T h q) = cfg M N T (h + d.shift) q' := by
  simp only [machine_step, cfg, he, update_read]

theorem keep_segment (T : ℤ → Sym M N) (h : ℤ) (q q' : State M N) (d : Mv)
    (he : delta M N q (T h) = (q', T h, d)) (hn : q ≠ Q.done) :
    Segment (machine M N) (cfg M N T h q) (cfg M N T (h + d.shift) q') 1 :=
  Segment.one (keep_step M N T h q q' d he) (by
    change ¬ (machine M N).Halting q
    rwa [halting_iff])

/-- Two physical moves implement a control-state change at the origin. -/
theorem bounce (T : ℤ → Sym M N) (q e dest : State M N)
    (hq : delta M N q (T 0) = (e, T 0, .R))
    (he : delta M N e (T 1) = (dest, T 1, .L))
    (hnq : q ≠ Q.done) (hne : e ≠ Q.done) :
    Segment (machine M N) (cfg M N T 0 q) (cfg M N T 0 dest) 2 := by
  have h1 := keep_segment M N T 0 q e .R hq hnq
  have h2 := keep_segment M N T 1 e dest .L he hne
  simp only [Mv.shift, zero_add] at h1 h2
  have hz : (1 : ℤ) + -1 = 0 := by omega
  rw [hz] at h2
  exact Segment.append h1 h2

theorem walkLeft (T : ℤ → Sym M N) (q e dest : State M N)
    (h0 : delta M N q (T 0) = (e, T 0, .R))
    (hpos : ∀ i : ℤ, 0 < i → delta M N q (T i) = (q, T i, .L))
    (he : delta M N e (T 1) = (dest, T 1, .L))
    (hnq : q ≠ Q.done) (hne : e ≠ Q.done) :
    ∀ k : ℕ, Segment (machine M N) (cfg M N T k q) (cfg M N T 0 dest) (k + 2)
  | 0 => bounce M N T q e dest h0 he hnq hne
  | k + 1 => by
    have h1 := keep_segment M N T ((k + 1 : ℕ) : ℤ) q q .L
      (hpos _ (by omega)) hnq
    have hh : ((k + 1 : ℕ) : ℤ) + Mv.L.shift = (k : ℤ) := by
      simp [Mv.shift]
    rw [hh] at h1
    have h2 := walkLeft T q e dest h0 hpos he hnq hne k
    have ht := Segment.append h1 h2
    rwa [show 1 + (k + 2) = k + 1 + 2 by omega] at ht

theorem walkRight (T : ℤ → Sym M N) (q e dest : State M N)
    (h0 : delta M N q (T 0) = (e, T 0, .R))
    (hneg : ∀ i : ℤ, i < 0 → delta M N q (T i) = (q, T i, .R))
    (he : delta M N e (T 1) = (dest, T 1, .L))
    (hnq : q ≠ Q.done) (hne : e ≠ Q.done) :
    ∀ k : ℕ, Segment (machine M N) (cfg M N T (-(k : ℤ)) q) (cfg M N T 0 dest) (k + 2)
  | 0 => by simpa using bounce M N T q e dest h0 he hnq hne
  | k + 1 => by
    have h1 := keep_segment M N T (-((k + 1 : ℕ) : ℤ)) q q .R
      (hneg _ (by omega)) hnq
    have hh : -((k + 1 : ℕ) : ℤ) + Mv.R.shift = -(k : ℤ) := by
      simp [Mv.shift]
    rw [hh] at h1
    have h2 := walkRight T q e dest h0 hneg he hnq hne k
    have ht := Segment.append h1 h2
    rwa [show 1 + (k + 2) = k + 1 + 2 by omega] at ht

/-- General head return: the initial state takes one step into a walking state;
the marker is checked locally. The bound does not assume a zero output head. -/
theorem seekOrigin (T : ℤ → Sym M N) (p : ℤ) (B : ℕ)
    (q l r e dest : State M N)
    (hp : |p| ≤ (B : ℤ))
    (hs : delta M N q (T p) =
      if p = 0 then (e, T p, .R) else if p < 0 then (r, T p, .R) else (l, T p, .L))
    (hl0 : delta M N l (T 0) = (e, T 0, .R))
    (hr0 : delta M N r (T 0) = (e, T 0, .R))
    (hl : ∀ i : ℤ, 0 < i → delta M N l (T i) = (l, T i, .L))
    (hr : ∀ i : ℤ, i < 0 → delta M N r (T i) = (r, T i, .R))
    (he : delta M N e (T 1) = (dest, T 1, .L))
    (hnq : q ≠ Q.done) (hnl : l ≠ Q.done) (hnr : r ≠ Q.done) (hne : e ≠ Q.done) :
    ∃ k ≤ B, Segment (machine M N) (cfg M N T p q) (cfg M N T 0 dest) (k + 2) := by
  by_cases h0 : p = 0
  · subst p
    exact ⟨0, Nat.zero_le _, bounce M N T q e dest (by simpa using hs) he hnq hne⟩
  · by_cases hn : p < 0
    · let k := (-p).toNat
      have hk : 0 < k := by dsimp [k]; omega
      have hkb : k ≤ B := by
        have hh := (abs_le.1 hp).1
        dsimp [k]
        omega
      have h1 := keep_segment M N T p q r .R (by simpa [h0, hn] using hs) hnq
      have hp' : p + Mv.R.shift = -((k - 1 : ℕ) : ℤ) := by
        simp only [Mv.shift]
        dsimp [k]
        omega
      rw [hp'] at h1
      have ht := Segment.append h1 (walkRight M N T r e dest hr0 hr he hnr hne (k-1))
      refine ⟨k, hkb, ?_⟩
      rwa [show 1 + (k - 1 + 2) = k + 2 by omega] at ht
    · let k := p.toNat
      have hk : 0 < k := by dsimp [k]; omega
      have hkb : k ≤ B := by
        have hh := (abs_le.1 hp).2
        dsimp [k]
        omega
      have h1 := keep_segment M N T p q l .L (by simpa [h0, hn] using hs) hnq
      have hp' : p + Mv.L.shift = ((k - 1 : ℕ) : ℤ) := by
        simp only [Mv.shift]
        dsimp [k]
        omega
      rw [hp'] at h1
      have ht := Segment.append h1 (walkLeft M N T l e dest hl0 hl he hnl hne (k-1))
      refine ⟨k, hkb, ?_⟩
      rwa [show 1 + (k - 1 + 2) = k + 2 by omega] at ht

/-- Independent tape tracks and an immutable origin marker during simulation. -/
def dualTape (T : ℤ → M.Γ) (U : ℤ → N.Γ) (i : ℤ) : Sym M N :=
  (T i, U i, decide (i = 0))

@[simp] theorem dualTape_at (T : ℤ → M.Γ) (U : ℤ → N.Γ) (i : ℤ) :
    dualTape M N T U i = (T i, U i, decide (i = 0)) := rfl

theorem dual_write_first (T : ℤ → M.Γ) (U : ℤ → N.Γ) (h : ℤ) (a : M.Γ) :
    Function.update (dualTape M N T U) h (a, U h, decide (h = 0)) =
      dualTape M N (Function.update T h a) U := by
  funext i
  by_cases hi : i = h
  · subst i
    simp
  · simp [hi, Function.update_of_ne]

theorem dual_write_second (T : ℤ → M.Γ) (U : ℤ → N.Γ) (h : ℤ) (a : N.Γ) :
    Function.update (dualTape M N T U) h (T h, a, decide (h = 0)) =
      dualTape M N T (Function.update U h a) := by
  funext i
  by_cases hi : i = h
  · subst i
    simp
  · simp [hi, Function.update_of_ne]

def firstCfg (c : M.Cfg) (s : Bool) : (machine M N).Cfg :=
  cfg M N (dualTape M N c.tape (fun _ => N.blank)) c.head (.first c.q s)

def secondCfg (T : ℤ → M.Γ) (c : N.Cfg) (s : Bool) : (machine M N).Cfg :=
  cfg M N (dualTape M N T c.tape) c.head (.second c.q s)

def SideOK (h : ℤ) (s : Bool) : Prop := h ≠ 0 → s = decide (h < 0)
def nextSide (h : ℤ) (d : Mv) (s : Bool) : Bool :=
  if decide (h = 0) then decide (d = .L) else s

theorem nextSide_ok (h : ℤ) (d : Mv) (s : Bool) (hs : SideOK h s) :
    SideOK (h + d.shift) (nextSide h d s) := by
  intro hn
  by_cases h0 : h = 0
  · subst h
    cases d <;> simp [nextSide, Mv.shift]
  · have he : (h < 0) = (h + d.shift < 0) := propext (by
      cases d <;> simp only [Mv.shift] at hn ⊢ <;> omega)
    simp [nextSide, h0, hs h0, he]

theorem first_step (c : M.Cfg) (s : Bool) (hn : ¬ M.Halting c.q) :
    (machine M N).step (firstCfg M N c s) =
      firstCfg M N (M.step c) (nextSide c.head (M.δ c.q (c.tape c.head)).2.2 s) := by
  have h : ¬ (c.q = M.qacc ∨ c.q = M.qrej) := hn
  rw [machine_step]
  simp only [firstCfg, cfg, dualTape_at, delta, if_neg h, MTM.step, nextSide, dual_write_first]

theorem second_step (T : ℤ → M.Γ) (c : N.Cfg) (s : Bool) (hn : ¬ N.Halting c.q) :
    (machine M N).step (secondCfg M N T c s) =
      secondCfg M N T (N.step c) (nextSide c.head (N.δ c.q (c.tape c.head)).2.2 s) := by
  have h : ¬ (c.q = N.qacc ∨ c.q = N.qrej) := hn
  rw [machine_step]
  simp only [secondCfg, cfg, dualTape_at, delta, if_neg h, MTM.step, nextSide, dual_write_second]

theorem first_segment (x : List Bool) {B : ℕ} (h : M.FirstHalt x B) :
    ∀ t ≤ B, ∃ s,
      Segment (machine M N) (firstCfg M N (M.init x) false)
        (firstCfg M N (M.run (M.init x) t) s) t ∧
      SideOK (M.run (M.init x) t).head s
  | 0, _ => ⟨false, Segment.zero _ _, by simp [SideOK, MTM.init, MTM.run]⟩
  | t + 1, ht => by
    obtain ⟨s, hs, hside⟩ := first_segment x h t (by omega)
    let c := M.run (M.init x) t
    let s' := nextSide c.head (M.δ c.q (c.tape c.head)).2.2 s
    have hstep : Segment (machine M N) (firstCfg M N c s)
        (firstCfg M N (M.step c) s') 1 :=
      Segment.one (first_step M N c s (h.2 t (by omega))) (by
        simp [firstCfg, cfg, halting_iff])
    refine ⟨s', ?_, ?_⟩
    · rw [MTM.run_succ]
      exact Segment.append hs hstep
    · rw [MTM.run_succ]
      exact nextSide_ok c.head _ s hside

theorem second_segment (T : ℤ → M.Γ) (y : List Bool) {B : ℕ} (h : N.FirstHalt y B) :
    ∀ t ≤ B, ∃ s,
      Segment (machine M N) (secondCfg M N T (N.init y) false)
        (secondCfg M N T (N.run (N.init y) t) s) t ∧
      SideOK (N.run (N.init y) t).head s
  | 0, _ => ⟨false, Segment.zero _ _, by simp [SideOK, MTM.init, MTM.run]⟩
  | t + 1, ht => by
    obtain ⟨s, hs, hside⟩ := second_segment T y h t (by omega)
    let c := N.run (N.init y) t
    let s' := nextSide c.head (N.δ c.q (c.tape c.head)).2.2 s
    have hstep : Segment (machine M N) (secondCfg M N T c s)
        (secondCfg M N T (N.step c) s') 1 :=
      Segment.one (second_step M N T c s (h.2 t (by omega))) (by
        simp [secondCfg, cfg, halting_iff])
    refine ⟨s', ?_, ?_⟩
    · rw [MTM.run_succ]
      exact Segment.append hs hstep
    · rw [MTM.run_succ]
      exact nextSide_ok c.head _ s hside

theorem native_init (x : List Bool) (i : ℤ) :
    (machine M N).inputTape x i = (M.inputTape x i, N.blank, false) := by
  unfold MTM.inputTape
  split_ifs <;> rfl

theorem init_segment (x : List Bool) :
    Segment (machine M N) ((machine M N).init x) (firstCfg M N (M.init x) false) 2 := by
  let T := dualTape M N (M.inputTape x) (fun _ => N.blank)
  have h1 : (machine M N).step ((machine M N).init x) = cfg M N T 1 .enterFirst := by
    rw [machine_step]
    change (⟨Function.update ((machine M N).inputTape x) 0
      (delta M N .mark ((machine M N).inputTape x 0)).2.1,
      0 + (delta M N .mark ((machine M N).inputTape x 0)).2.2.shift,
      (delta M N .mark ((machine M N).inputTape x 0)).1⟩ : (machine M N).Cfg) = _
    rw [native_init]
    simp only [delta, Mv.shift, zero_add, cfg]
    congr 1
    funext i
    by_cases hi : i = 0
    · subst i
      simp [T]
    · simp [hi, native_init, T, Function.update_of_ne]
  have h2 := keep_segment M N T 1 .enterFirst (.first M.q0 false) .L rfl (by simp)
  have h0 : ¬ (machine M N).Halting ((machine M N).init x).q := by
    rw [halting_iff]
    change Q.mark ≠ Q.done
    simp
  have hh : (1 : ℤ) + Mv.L.shift = 0 := by decide
  rw [hh] at h2
  exact Segment.append (Segment.one h1 h0) h2

theorem seekIn (c : M.Cfg) (s : Bool) (B : ℕ) (hh : M.Halting c.q)
    (hside : SideOK c.head s) (hb : |c.head| ≤ (B : ℤ)) :
    ∃ k ≤ B, Segment (machine M N) (firstCfg M N c s)
      (cfg M N (dualTape M N c.tape (fun _ => N.blank)) 0 .copyIn) (k + 2) := by
  have hH : c.q = M.qacc ∨ c.q = M.qrej := hh
  refine seekOrigin M N (dualTape M N c.tape (fun _ => N.blank)) c.head B
    (.first c.q s) .seekInL .seekInR .enterCopyIn .copyIn hb ?_ ?_ ?_ ?_ ?_ ?_
      (by simp) (by simp) (by simp) (by simp)
  · by_cases h0 : c.head = 0
    · simp [delta, hH, h0]
    · by_cases hn : c.head < 0 <;> simp [delta, hH, h0, hn, hside h0]
  · simp [delta]
  · simp [delta]
  · intro i hi
    simp [delta, show i ≠ 0 by omega]
  · intro i hi
    simp [delta, show i ≠ 0 by omega]
  · rfl

theorem seekOut (T : ℤ → M.Γ) (c : N.Cfg) (s : Bool) (B : ℕ)
    (hh : N.Halting c.q) (hside : SideOK c.head s) (hb : |c.head| ≤ (B : ℤ)) :
    ∃ k ≤ B, Segment (machine M N) (secondCfg M N T c s)
      (cfg M N (dualTape M N T c.tape) 0 .copyOut) (k + 2) := by
  have hH : c.q = N.qacc ∨ c.q = N.qrej := hh
  refine seekOrigin M N (dualTape M N T c.tape) c.head B
    (.second c.q s) .seekOutL .seekOutR .enterCopyOut .copyOut hb ?_ ?_ ?_ ?_ ?_ ?_
      (by simp) (by simp) (by simp) (by simp)
  · by_cases h0 : c.head = 0
    · simp [delta, hH, h0]
    · by_cases hn : c.head < 0 <;> simp [delta, hH, h0, hn, hside h0]
  · simp [delta]
  · simp [delta]
  · intro i hi
    simp [delta, show i ≠ 0 by omega]
  · intro i hi
    simp [delta, show i ≠ 0 by omega]
  · rfl

theorem loaded_zero (c : M.Cfg) (y : List Bool) :
    loaded M N c y 0 = dualTape M N c.tape (fun _ => N.blank) := by
  funext i
  have hn : ¬ (0 ≤ i ∧ i < (0 : ℤ)) := by omega
  simp [loaded, hn]

theorem loaded_full (c : M.Cfg) (y : List Bool) :
    loaded M N c y y.length = dualTape M N c.tape (N.inputTape y) := rfl

/-- Rewind after the delimiter. Both the empty and nonempty words are charged. -/
theorem copyIn_rewind (c : M.Cfg) (y : List Bool) (h : M.Shows c y) :
    Segment (machine M N)
      (cfg M N (loaded M N c y y.length) y.length .copyIn)
      (cfg M N (loaded M N c y y.length) 0 (.second N.q0 false)) (y.length + 2) := by
  let T := loaded M N c y y.length
  have hm (i : ℤ) : (T i).2.2 = decide (i = 0) := rfl
  have hb : (T (y.length : ℤ)).1 = M.blank := h.2
  have h0 : delta M N .rewindIn (T 0) = (.enterSecond, T 0, .R) := by
    simp [delta, hm]
  have hpos (i : ℤ) (hi : 0 < i) :
      delta M N .rewindIn (T i) = (.rewindIn, T i, .L) := by
    simp [delta, hm, show i ≠ 0 by omega]
  have he : delta M N .enterSecond (T 1) = (.second N.q0 false, T 1, .L) := rfl
  by_cases hz : y.length = 0
  · have hb0 : (T 0).1 = M.blank := by simpa [hz] using hb
    have hd : delta M N .copyIn (T 0) = (.enterSecond, T 0, .R) := by
      simp [delta, copyInδ, hb0, hm]
    have hs := bounce M N T .copyIn .enterSecond (.second N.q0 false) hd he (by simp) (by simp)
    simpa only [T, hz, Nat.cast_zero, Nat.zero_add] using hs
  · have hn : (y.length : ℤ) ≠ 0 := by omega
    have hd : delta M N .copyIn (T (y.length : ℤ)) = (.rewindIn, T y.length, .L) := by
      have hnil : y ≠ [] := by
        intro he
        exact hz (by simp [he])
      simp [delta, copyInδ, hb, hm, hn, hnil]
    have hs := keep_segment M N T y.length .copyIn .rewindIn .L hd (by simp)
    have hp : (y.length : ℤ) + Mv.L.shift = ((y.length - 1 : ℕ) : ℤ) := by
      simp only [Mv.shift]
      omega
    rw [hp] at hs
    have hr := walkLeft M N T .rewindIn .enterSecond (.second N.q0 false)
      h0 hpos he (by simp) (by simp) (y.length - 1)
    have ht := Segment.append hs hr
    rwa [show 1 + (y.length - 1 + 2) = y.length + 2 by omega] at ht

/-- Entire transfer including delimiter detection and initialization. The endpoint
is the second machine's full standalone input tape, on all of ℤ. -/
theorem transfer_segment (c : M.Cfg) (y : List Bool) (h : M.Shows c y) :
    Segment (machine M N)
      (cfg M N (dualTape M N c.tape (fun _ => N.blank)) 0 .copyIn)
      (secondCfg M N c.tape (N.init y) false) (y.length + (y.length + 2)) := by
  have hs : Segment (machine M N) (cfg M N (loaded M N c y 0) 0 .copyIn)
      (cfg M N (loaded M N c y y.length) y.length .copyIn) y.length := by
    refine ⟨copyIn_run M N c y h y.length le_rfl, ?_⟩
    intro j hj
    change ¬ (machine M N).Halting
      ((machine M N).run ⟨loaded M N c y 0, 0, .copyIn⟩ j).q
    rw [copyIn_run M N c y h j (by omega)]
    simp [halting_iff]
  have ht := Segment.append hs (copyIn_rewind M N c y h)
  rw [loaded_zero, loaded_full] at ht
  exact ht

/-- Output normalization: overwrite the public track only at visited prefix
cells, not by replacing an entire tape in a transition. -/
def normalized (T : ℤ → M.Γ) (c : N.Cfg) (z : List Bool) (k : ℕ) (i : ℤ) : Sym M N :=
  if 0 ≤ i ∧ i < (k : ℤ) then (M.inp (z.getD i.toNat false), N.blank, false)
  else dualTape M N T c.tape i

theorem normalized_zero (T : ℤ → M.Γ) (c : N.Cfg) (z : List Bool) :
    normalized M N T c z 0 = dualTape M N T c.tape := by
  funext i
  have hn : ¬ (0 ≤ i ∧ i < (0 : ℤ)) := by omega
  simp [normalized, hn]

theorem normalized_succ (T : ℤ → M.Γ) (c : N.Cfg) (z : List Bool) (k : ℕ) :
    Function.update (normalized M N T c z k) (k : ℤ)
      (M.inp (z.getD k false), N.blank, false) = normalized M N T c z (k+1) := by
  funext i
  by_cases hi : i = (k : ℤ)
  · subst i
    simp [normalized]
  · have he : (0 ≤ i ∧ i < ((k+1 : ℕ) : ℤ)) ↔ (0 ≤ i ∧ i < (k : ℤ)) := by
      push_cast
      omega
    simp only [Function.update_of_ne hi, normalized, he]

theorem copyOut_step (T : ℤ → M.Γ) (c : N.Cfg) (z : List Bool) (h : N.Shows c z)
    (k : ℕ) (hk : k < z.length) :
    (machine M N).step (cfg M N (normalized M N T c z k) k .copyOut) =
      cfg M N (normalized M N T c z (k+1)) (k+1 : ℕ) .copyOut := by
  rw [machine_step]
  have hr : normalized M N T c z k (k : ℤ) = dualTape M N T c.tape k := by
    simp [normalized]
  simp only [cfg, hr, dualTape_at, delta, copyOutδ]
  have hb : c.tape (k : ℤ) ≠ N.blank :=
    fun he => N.inp_ne_blank _ ((h.1 k hk).symm.trans he)
  rw [if_neg hb]
  have hbit : bit N (c.tape (k : ℤ)) = z.getD k false := by
    rw [h.1 k hk, bit_inp]
  simp only [hbit, Mv.shift]
  rw [normalized_succ]
  push_cast <;> rfl

theorem copyOut_segment (T : ℤ → M.Γ) (c : N.Cfg) (z : List Bool) (h : N.Shows c z) :
    ∀ k ≤ z.length, Segment (machine M N)
      (cfg M N (normalized M N T c z 0) 0 .copyOut)
      (cfg M N (normalized M N T c z k) k .copyOut) k
  | 0, _ => Segment.zero _ _
  | k+1, hk => by
    have hs := copyOut_segment T c z h k (by omega)
    have ht := Segment.one (copyOut_step M N T c z h k (by omega)) (by
      simp [cfg, halting_iff])
    exact Segment.append hs ht

def finalTape (T : ℤ → M.Γ) (c : N.Cfg) (z : List Bool) : ℤ → Sym M N :=
  Function.update (normalized M N T c z z.length) (z.length : ℤ) (M.blank, N.blank, false)

theorem final_shows (T : ℤ → M.Γ) (c : N.Cfg) (z : List Bool) :
    (machine M N).Shows (cfg M N (finalTape M N T c z) (z.length+1 : ℕ) .done) z := by
  constructor
  · intro i hi
    have hne : (i : ℤ) ≠ (z.length : ℤ) := by omega
    have hi' : 0 ≤ (i : ℤ) ∧ (i : ℤ) < (z.length : ℤ) := by omega
    change finalTape M N T c z i = (M.inp (z.getD i false), N.blank, false)
    simp [finalTape, Function.update_of_ne hne, normalized, hi']
  · change finalTape M N T c z z.length = (M.blank, N.blank, false)
    simp [finalTape]

theorem finish_segment (T : ℤ → M.Γ) (c : N.Cfg) (z : List Bool) (h : N.Shows c z) :
    ∃ e, Segment (machine M N) (cfg M N (dualTape M N T c.tape) 0 .copyOut) e
      (z.length+1) ∧ (machine M N).Shows e z ∧ (machine M N).Halting e.q := by
  let e := cfg M N (finalTape M N T c z) (z.length+1 : ℕ) .done
  have hs := copyOut_segment M N T c z h z.length le_rfl
  rw [normalized_zero] at hs
  have hf : (machine M N).step
      (cfg M N (normalized M N T c z z.length) z.length .copyOut) = e := by
    rw [machine_step]
    have hr : normalized M N T c z z.length (z.length : ℤ) =
        dualTape M N T c.tape z.length := by simp [normalized]
    simp only [cfg, hr, dualTape_at, delta, copyOutδ, h.2, if_pos rfl, Mv.shift, e, finalTape]
    push_cast <;> rfl
  have ht := Segment.one hf (by simp [cfg, halting_iff])
  exact ⟨e, Segment.append hs ht, final_shows M N T c z, by simp [e, cfg, halting_iff]⟩

/-- Native first-halt correctness, including both component simulations, both
head returns, both tape scans and the output delimiter. -/
theorem exact_outputs {x y z : List Bool} {t u : ℕ}
    (h₁ : M.FirstHalt x t) (hy : M.Shows (M.run (M.init x) t) y)
    (h₂ : N.FirstHalt y u) (hz : N.Shows (N.run (N.init y) u) z) :
    (machine M N).Outputs x z (2*t + 2*u + 2*y.length + z.length + 9) := by
  let c := M.run (M.init x) t
  let d := N.run (N.init y) u
  obtain ⟨s, hs, hside⟩ := first_segment M N x h₁ t le_rfl
  obtain ⟨a, ha, hret⟩ := seekIn M N c s t h₁.1 hside (PVNP.PartIITwoPhase.head_bound M x t)
  have hin := transfer_segment M N c y hy
  obtain ⟨r, hr, hrside⟩ := second_segment M N c.tape y h₂ u le_rfl
  obtain ⟨b, hb, hback⟩ := seekOut M N c.tape d r u h₂.1 hrside
    (PVNP.PartIITwoPhase.head_bound N y u)
  obtain ⟨e, he, hout, hhalt⟩ := finish_segment M N c.tape d z hz
  have hpath := Segment.append
    (Segment.append
      (Segment.append
        (Segment.append
          (Segment.append
            (Segment.append (init_segment M N x) hs) hret) hin) hr) hback) he
  refine ⟨_, ?_, ⟨?_, hpath.2⟩, ?_⟩
  · omega
  · rw [hpath.1]
    exact hhalt
  · rw [hpath.1]
    exact hout

/-- A uniform bound in the original input length and the component budgets.
No hypothesis constrains the size of the intermediate or final representation. -/
theorem outputs_compose {x y z : List Bool} {B C : ℕ}
    (h₁ : M.Outputs x y B) (h₂ : N.Outputs y z C) :
    (machine M N).Outputs x z (3*x.length + 5*B + 3*C + 9) := by
  obtain ⟨t, ht, hf, hy⟩ := h₁
  obtain ⟨u, hu, hg, hz⟩ := h₂
  have hm := compose_shows_length M hy
  have hn := compose_shows_length N hz
  obtain ⟨v, hv, hh, hw⟩ := exact_outputs M N hf hy hg hz
  exact ⟨v, by omega, hh, hw⟩

noncomputable def compositionPoly (p q : Polynomial ℕ) : Polynomial ℕ :=
  3 * Polynomial.X + 5 * p + 3 * q.comp (Polynomial.X + p) + 9

theorem computes_compose {f g : List Bool → List Bool} {p q : Polynomial ℕ}
    (hf : M.ComputesIn f p) (hg : N.ComputesIn g q) :
    (machine M N).ComputesIn (g ∘ f) (compositionPoly p q) := by
  intro x
  have hlen := compose_outputs_length M (hf x)
  have hq := PVNP.Discrete.eval_mono_nat q hlen
  obtain ⟨t, ht, hh, hw⟩ := outputs_compose M N (hf x) (hg (f x))
  refine ⟨t, ?_, hh, hw⟩
  simp only [compositionPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_comp, Polynomial.eval_X]
  omega

end Composition
end PVNP.PartIITuring.MTM

namespace PVNP.PartIIUniform
open PVNP.PartIITuring

/-- Closure of the repository's existing FP definition, witnessed by the
explicit native machine rather than an abstract function composition. -/
theorem FP_compose {f g : List Bool → List Bool} (hf : FP f) (hg : FP g) : FP (g ∘ f) := by
  obtain ⟨M, p, hM⟩ := hf
  obtain ⟨N, q, hN⟩ := hg
  exact ⟨MTM.Composition.machine M N, MTM.Composition.compositionPoly p q,
    MTM.Composition.computes_compose M N hM hN⟩

end PVNP.PartIIUniform
