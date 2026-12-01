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
  by_cases hi : i = h <;> simp [hi, Function.update_of_ne]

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
  by_cases hi : i = h <;> simp [hi, Function.update_of_ne]

theorem dual_write_second (T : ℤ → M.Γ) (U : ℤ → N.Γ) (h : ℤ) (a : N.Γ) :
    Function.update (dualTape M N T U) h (T h, a, decide (h = 0)) =
      dualTape M N T (Function.update U h a) := by
  funext i
  by_cases hi : i = h <;> simp [hi, Function.update_of_ne]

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
  simp only [firstCfg, cfg, machine_step, dualTape_at, delta, if_neg h,
    MTM.step, nextSide, dual_write_first]

theorem second_step (T : ℤ → M.Γ) (c : N.Cfg) (s : Bool) (hn : ¬ N.Halting c.q) :
    (machine M N).step (secondCfg M N T c s) =
      secondCfg M N T (N.step c) (nextSide c.head (N.δ c.q (c.tape c.head)).2.2 s) := by
  have h : ¬ (c.q = N.qacc ∨ c.q = N.qrej) := hn
  simp only [secondCfg, cfg, machine_step, dualTape_at, delta, if_neg h,
    MTM.step, nextSide, dual_write_second]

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
    by_cases hi : i = 0 <;> simp [hi, native_init, T, Function.update_of_ne]
  have h2 := keep_segment M N T 1 .enterFirst (.first M.q0 false) .L rfl (by simp)
  have h0 : ¬ (machine M N).Halting ((machine M N).init x).q := by
    rw [halting_iff]
    change Q.mark ≠ Q.done
    simp
  have hh : (1 : ℤ) + Mv.L.shift = 0 := by decide
  rw [hh] at h2
  exact Segment.append (Segment.one h1 h0) h2

end Composition
end PVNP.PartIITuring.MTM
