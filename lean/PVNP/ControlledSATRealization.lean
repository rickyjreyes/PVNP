import PVNP.SweepRegLib
import PVNP.SATVerifier
import PVNP.TMtoWCC
import PVNP.PhysicalTMEmbedding

/-!
# A charged controlled evolution with SAT and UNSAT readout (#103, registry C8.3)

Registry C8.3 asks for a charged controlled evolution whose readout is correct on satisfiable and
on unsatisfiable formulas, and that contains no precomputed answer. This module builds one: the
controlled cavity array of `PhysicalTMEmbedding`, running an exhaustive-search decider of
`SATV.SAT_dense`.

* **The decider** (`satP`). It is a register program of `SweepReg` with 24 registers. For every
  witness length `m ≤ n` and every value `v < 2^m`, it runs a checker of `SATV.chkFrom` on the
  candidate `wit v m`, and ORs the verdict into register `FOUND = 9`.
  - The checker reads one slot `(p, q, e)` of the input per iteration (`slot_sem`, `slot_step`).
  - It keeps the clause flag, the clause-boundary flag and an `ok` flag as all-ones/zero masks
    (`msk`).
  - It resets the witness cursor and its marker at every clause end (`run_slots`, `run_check`).
  - The enumeration loops are `run_inner` (values) and `run_outer` (lengths).
* **Correctness and cost** (`run_sat`). On every input `x`, the program ends with
  `FOUND ≠ 0 ↔ x ∈ SAT_dense` (`mem_SAT_dense_iff`). It does so after at most `Tsat |x|` charged
  transitions, where `Tsat n = (n+1)(2n+4)(2ⁿ(34n+37)+8) + 12n + 25`.
* **Machines.**
  - `satTM_decides`: the compiled single-tape Turing machine `(decider satP 9).toTM` decides
    `SAT_dense` within `Tsat` steps (`SweepReg.decider_firstAnswer`).
  - `satWCC_decides`: so does its real-time cellular automaton (`TM.toWCC_decides`).
* **The controlled SAT device** (`satDev`). It is the controlled cavity array of `satWCC`.
  - `satDev_decides`: for every choice of the equation's parameters, it reads out membership in
    `SAT_dense` correctly on every input within `Tsat n` rounds.
  - `satDev_formula`: on the dense encoding of a Part I formula, the readout is the formula's
    satisfiability (`SATV.encDense_mem_SAT_iff`).
  - The controller is the fixed rule table of `satWCC`. It is the same for every input and
    contains no answer.
  - Every round is the exact frozen flow followed by the charged control (`PhysicalTMEmbedding`).
  - `satDev_resources`: every resource is charged within the `Tsat n` rounds.

Scope: the time is exponential, `Tsat n = O(n³ 2ⁿ)`. This is not a polynomial-time SAT algorithm,
and it has no bearing on P versus NP. As in C8.4, the free flow acts as memory and the charged
controller carries the logic.
-/

namespace PVNP.ControlledSAT

open PVNP.Discrete PVNP.Discrete.Sweep PVNP.Discrete.SweepArith PVNP.Discrete.SweepReg
open PVNP.Torus PVNP.WCTSATDevice

/-! ### Masks -/

/-- The `N`-bit mask of a Boolean: all ones or zero. -/
def msk (N : ℕ) (b : Bool) : ℕ := if b then 2 ^ N - 1 else 0

theorem testBit_msk (N : ℕ) (b : Bool) (t : ℕ) :
    (msk N b).testBit t = (b && decide (t < N)) := by
  cases b <;> simp [msk, Nat.testBit_two_pow_sub_one]

theorem msk_lt (N : ℕ) (b : Bool) : msk N b < 2 ^ N := by
  cases b
  · exact Nat.two_pow_pos N
  · exact Nat.sub_lt (Nat.two_pow_pos N) one_pos

theorem msk_ne_zero {N : ℕ} (hN : 1 ≤ N) (b : Bool) : msk N b ≠ 0 ↔ b = true := by
  cases b
  · simp [msk]
  · have : 2 ≤ 2 ^ N := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN
    simp only [msk, if_true, iff_true]
    omega

theorem spread_msk (N : ℕ) (b : Bool) (l : List Bool) :
    (if val (b :: l) % 2 = 1 then 2 ^ N - 1 else 0) = msk N b := by
  cases b <;> simp [val, msk, Nat.add_mul_mod_self_left]

theorem ite_msk (N : ℕ) (p : Prop) [Decidable p] :
    (if p then 2 ^ N - 1 else 0) = msk N (decide p) := by
  by_cases h : p <;> simp [msk, h]

theorem spread_of_msk {N : ℕ} (hN : 1 ≤ N) (b : Bool) :
    (if msk N b % 2 = 1 then 2 ^ N - 1 else 0) = msk N b := by
  cases b
  · simp [msk]
  · have h2 : 2 ≤ 2 ^ N := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN
    have : (2 ^ N - 1) % 2 = 1 := by
      have e : 2 ^ N = 2 * 2 ^ (N - 1) := by
        rw [← pow_succ']; congr 1; omega
      omega
    simp [msk, this]

/-- The bitwise map of two masks is the mask of the map. -/
theorem bitv_msk (op : Bool → Bool → Bool) (N : ℕ) (a b : Bool) :
    bitv op N (msk N a) (msk N b) = msk N (op a b) := by
  unfold bitv
  have e : (List.ofFn fun t : Fin N => op ((msk N a).testBit t) ((msk N b).testBit t)) =
      List.replicate N (op a b) := by
    apply List.ext_getElem
    · simp
    · intro t h1 _
      have ht : t < N := by simpa using h1
      simp [testBit_msk]
  rw [e, val_replicate]
  rfl

/-- Selection by a mask: `e ∧ v`. -/
theorem bitv_sel (N : ℕ) (e : Bool) {v : ℕ} (hv : v < 2 ^ N) :
    bitv (fun a b => a && b) N (msk N e) v = if e then v else 0 := by
  unfold bitv
  cases e
  · have : (List.ofFn fun t : Fin N => ((msk N false).testBit t && v.testBit t)) =
        List.replicate N false := by
      apply List.ext_getElem
      · simp
      · intro t h1 _
        simp [testBit_msk]
    rw [this, val_replicate]
    simp
  · conv_rhs => rw [if_pos rfl, ← Nat.mod_eq_of_lt hv, ← val_ofFn_testBit v N]
    congr 1
    apply List.ext_getElem
    · simp
    · intro t h1 _
      simp [testBit_msk]

/-- Selection by a negated mask: `¬e ∧ v`. -/
theorem bitv_selN (N : ℕ) (e : Bool) {v : ℕ} (hv : v < 2 ^ N) :
    bitv (fun a b => !a && b) N (msk N e) v = if e then 0 else v := by
  unfold bitv
  cases e
  · conv_rhs => rw [if_neg (by simp), ← Nat.mod_eq_of_lt hv, ← val_ofFn_testBit v N]
    congr 1
    apply List.ext_getElem
    · simp
    · intro t h1 _
      simp [testBit_msk]
  · have : (List.ofFn fun t : Fin N => (!(msk N true).testBit t && v.testBit t)) =
        List.replicate N false := by
      apply List.ext_getElem
      · simp
      · intro t h1 _
        simp [testBit_msk]
    rw [this, val_replicate]
    simp

theorem bitv_or_zero_right (N : ℕ) {v : ℕ} (hv : v < 2 ^ N) :
    bitv (fun a b => a || b) N v 0 = v := by
  unfold bitv
  conv_rhs => rw [← Nat.mod_eq_of_lt hv, ← val_ofFn_testBit v N]
  congr 1
  apply List.ext_getElem
  · simp
  · intro t _ _
    simp

theorem bitv_or_zero_left (N : ℕ) {v : ℕ} (hv : v < 2 ^ N) :
    bitv (fun a b => a || b) N 0 v = v := by
  unfold bitv
  conv_rhs => rw [← Nat.mod_eq_of_lt hv, ← val_ofFn_testBit v N]
  congr 1
  apply List.ext_getElem
  · simp
  · intro t _ _
    simp

theorem bitv_lt (op : Bool → Bool → Bool) (N a b : ℕ) : bitv op N a b < 2 ^ N := by
  unfold bitv
  have h := val_lt (List.ofFn fun t : Fin N => op (a.testBit t) (b.testBit t))
  simpa using h

/-! ### Straight-line blocks -/

variable {K : ℕ}

/-- Is an instruction the tape extension? -/
def isExt : Prim K → Bool
  | .extend => true
  | _ => false

/-- A straight-line block of instructions. -/
def blk : Prim K → List (Prim K) → RProg K
  | p, [] => .prim p
  | p, q :: ps => .seq (.prim p) (blk q ps)

/-- The effect of a list of instructions on the register values, on a tape of length `N`. -/
def semB (N : ℕ) : List (Prim K) → (Fin K → ℕ) → Fin K → ℕ
  | [], σ => σ
  | p :: ps, σ => semB N ps (p.sem N σ)

theorem ne_extend_of {p : Prim K} (h : isExt p = false) : p ≠ Prim.extend := by
  rintro rfl
  simp [isExt] at h

/-- **Blocks**: a block of `k` instructions without extension costs `k (2N + 2)`, keeps the tape
length, and acts on the register values by `semB`. -/
theorem run_blk : ∀ (p : Prim K) (ps : List (Prim K)),
    ((p :: ps).all fun q => !isExt q) = true →
    ∀ l : List (RC K), ∃ l', Run (blk p ps) l l' ((ps.length + 1) * (2 * l.length + 2)) ∧
      l'.length = l.length ∧ rv l' = semB l.length (p :: ps) (rv l)
  | p, [], hp, l => by
    have hp' : isExt p = false := by simpa using hp
    obtain ⟨hr, hn, hv⟩ := run_prim (ne_extend_of hp') l
    exact ⟨_, by simpa using hr, hn, by simpa [semB] using hv⟩
  | p, q :: ps, hp, l => by
    have hp' : isExt p = false := by
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hp
      exact hp.1
    have hrest : ((q :: ps).all fun q => !isExt q) = true := by
      simp only [List.all_cons, Bool.and_eq_true] at hp ⊢
      exact hp.2
    obtain ⟨hr, hn, hv⟩ := run_prim (ne_extend_of hp') l
    obtain ⟨l', hr', hn', hv'⟩ := run_blk q ps hrest (p.apply l)
    refine ⟨l', ?_, by rw [hn', hn], ?_⟩
    · have h := Run.seq hr hr'
      rw [hn] at h
      convert h using 1
      simp only [List.length_cons]
      ring
    · rw [hv', hn, hv]
      rfl

/-! ### Bits of list values -/

theorem val_cons_mod (b : Bool) (l : List Bool) : val (b :: l) % 2 = b.toNat := by
  cases b <;> simp [val, Nat.add_mul_mod_self_left]

theorem val_cons_div (b : Bool) (l : List Bool) : val (b :: l) / 2 = val l := by
  cases b <;> simp [val]; omega

@[simp] theorem decide_val_cons_mod (b : Bool) (l : List Bool) :
    decide (val (b :: l) % 2 = 1) = b := by
  cases b <;> simp [val, Nat.add_mul_mod_self_left]

theorem pow_sub_one_div_two (r : ℕ) : (2 ^ (r + 1) - 1) / 2 = 2 ^ r - 1 := by
  have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  rw [pow_succ]
  omega

theorem pow_sub_one_div_four (r : ℕ) : (2 ^ r - 1) / 4 = 0 ↔ r < 3 := by
  constructor
  · intro h
    by_contra hr
    have : 2 ^ 3 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · intro hr
    interval_cases r <;> rfl

theorem pow_sub_one_odd {r : ℕ} : (2 ^ r - 1) % 2 = 1 ↔ 1 ≤ r := by
  constructor
  · intro h
    by_contra hr
    have : r = 0 := by omega
    subst this
    simp at h
  · intro hr
    have e : 2 ^ r = 2 * 2 ^ (r - 1) := by
      rw [← pow_succ']; congr 1; omega
    have : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow
    omega

/-! ### Frames -/

theorem sem_frame (p : Prim K) (N : ℕ) (σ : Fin K → ℕ) {r : Fin K} (hr : p.tgt ≠ some r) :
    p.sem N σ r = σ r := by
  have hne : ∀ i : Fin K, some i ≠ some r → r ≠ i := fun i h e => h (by rw [e])
  cases p with
  | sub i j k => exact Function.update_of_ne (hne i hr) _ _
  | add i j k => exact Function.update_of_ne (hne i hr) _ _
  | shl i j => exact Function.update_of_ne (hne i hr) _ _
  | shr i j => exact Function.update_of_ne (hne i hr) _ _
  | bit i j k op => exact Function.update_of_ne (hne i hr) _ _
  | spread i j => exact Function.update_of_ne (hne i hr) _ _
  | lt i j k => exact Function.update_of_ne (hne i hr) _ _
  | one i => exact Function.update_of_ne (hne i hr) _ _
  | extend => rfl

/-- All targets of a list of instructions are registers of index at least `a`. -/
def tgtGe (a : ℕ) (ps : List (Prim K)) : Bool :=
  ps.all fun p => match p.tgt with
    | some t => decide (a ≤ t.val)
    | none => true

theorem semB_frame (N a : ℕ) : ∀ (ps : List (Prim K)), tgtGe a ps = true →
    ∀ (σ : Fin K → ℕ) (r : Fin K), r.val < a → semB N ps σ r = σ r
  | [], _, σ, r, _ => rfl
  | p :: ps, h, σ, r, hr => by
    simp only [tgtGe, List.all_cons, Bool.and_eq_true] at h
    rw [semB, semB_frame N a ps h.2 _ r hr]
    apply sem_frame
    intro he
    rw [he] at h
    have := h.1
    simp only [decide_eq_true_eq] at this
    omega

/-! ### One slot of the checker -/

abbrev bAnd : Bool → Bool → Bool := fun a b => a && b
abbrev bOr : Bool → Bool → Bool := fun a b => a || b
abbrev bAndN : Bool → Bool → Bool := fun a b => !a && b
abbrev bLitN : Bool → Bool → Bool := fun q a => q && !a
abbrev bImp : Bool → Bool → Bool := fun e u => !e || u
abbrev bFst : Bool → Bool → Bool := fun a _ => a
abbrev bFalse : Bool → Bool → Bool := fun _ _ => false
abbrev bTrue : Bool → Bool → Bool := fun _ _ => true

theorem bitv_true (N a b : ℕ) : bitv bTrue N a b = msk N true := by
  unfold bitv
  have : (List.ofFn fun _ : Fin N => true) = List.replicate N true := by
    rw [List.eq_replicate_iff]; simp
  rw [this, val_replicate]
  rfl

/-- The instructions after the first one of the slot body. Registers: `X = 10`, `XL = 11`,
`W = 12`, `WL = 13`, `FL = 14`, `AT = 15`, `OK = 16`, `LC = 17`, scratch `P, Q, E, A, T, U` =
`18 … 23`; it reads `ONE = 2`, `M = 4`, `V = 6`. -/
def slotT : List (Prim 24) :=
  [.shr 10 10, .spread 19 10, .shr 10 10, .spread 20 10, .shr 10 10,
   .shr 11 11, .shr 11 11, .shr 11 11,
   .spread 21 12, .spread 22 13, .bit 16 16 22 bAnd,
   .bit 22 18 21 bAnd, .bit 23 19 21 bLitN, .bit 22 22 23 bOr, .bit 14 14 22 bOr,
   .shr 22 13, .lt 23 22 2, .bit 23 23 14 bAnd, .bit 23 20 23 bImp, .bit 16 16 23 bAnd,
   .bit 15 20 20 bFst, .shr 12 12, .shr 13 13,
   .bit 22 20 6 bAnd, .bit 12 20 12 bAndN, .bit 12 12 22 bOr,
   .bit 22 20 4 bAnd, .bit 13 20 13 bAndN, .bit 13 13 22 bOr,
   .bit 14 20 14 bAndN, .shr 17 11, .shr 17 17]

/-- The slot body as a list. -/
def slotB : List (Prim 24) := Prim.spread 18 10 :: slotT

theorem slotB_tgt : tgtGe 10 slotB = true := by decide

theorem pow_three_div (r : ℕ) : (2 ^ (r + 3) - 1) / 2 / 2 / 2 = 2 ^ r - 1 := by
  rw [show r + 3 = ((r + 1) + 1) + 1 by ring, pow_sub_one_div_two, pow_sub_one_div_two,
    pow_sub_one_div_two]

/-- **Symbolic execution of one slot.** -/
theorem slot_sem (N : ℕ) (σ : Fin 24 → ℕ) (p q e : Bool) (rest : List Bool)
    (hX : σ 10 = val (p :: q :: e :: rest)) (hXL : σ 11 = 2 ^ (rest.length + 3) - 1)
    (h2 : σ 2 = 1) (fl ok : Bool) (hFL : σ 14 = msk N fl) (hOK : σ 16 = msk N ok) :
    semB N slotB σ 10 = val rest ∧ semB N slotB σ 11 = 2 ^ rest.length - 1 ∧
      semB N slotB σ 17 = (2 ^ rest.length - 1) / 2 / 2 ∧
      semB N slotB σ 15 = msk N e ∧
      semB N slotB σ 14 = msk N (!e && (fl || ((p && decide (σ 12 % 2 = 1)) ||
        (q && !decide (σ 12 % 2 = 1))))) ∧
      semB N slotB σ 16 = msk N (ok && decide (σ 13 % 2 = 1) && (!e || (decide (σ 13 < 2) &&
        (fl || ((p && decide (σ 12 % 2 = 1)) || (q && !decide (σ 12 % 2 = 1))))))) ∧
      (σ 12 / 2 < 2 ^ N → σ 6 < 2 ^ N → semB N slotB σ 12 = if e then σ 6 else σ 12 / 2) ∧
      (σ 13 / 2 < 2 ^ N → σ 4 < 2 ^ N → semB N slotB σ 13 = if e then σ 4 else σ 13 / 2) := by
  have hX3 : σ 10 / 2 / 2 / 2 = val rest := by rw [hX, val_cons_div, val_cons_div, val_cons_div]
  have hXL3 : σ 11 / 2 / 2 / 2 = 2 ^ rest.length - 1 := by rw [hXL, pow_three_div]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [semB, slotB, slotT, Prim.sem, hX3]
  · simp [semB, slotB, slotT, Prim.sem, hXL3]
  · simp [semB, slotB, slotT, Prim.sem, hXL3]
  · simp [semB, slotB, slotT, Prim.sem, hX, val_cons_div, spread_msk, bitv_msk]
  · simp [semB, slotB, slotT, Prim.sem, hX, val_cons_div, bitv_msk, ite_msk, hFL,
      bAnd, bOr, bAndN, bLitN]
  · simp [semB, slotB, slotT, Prim.sem, hX, val_cons_div, bitv_msk, ite_msk, hFL,
      hOK, h2, bAnd, bOr, bAndN, bLitN, bImp]
  · intro h12 h6
    simp [semB, slotB, slotT, Prim.sem, hX, val_cons_div, spread_msk, bitv_sel, bitv_selN, h12, h6]
    cases e <;> simp [bitv_or_zero_left, bitv_or_zero_right, h12, h6]
  · intro h13 h4
    simp [semB, slotB, slotT, Prim.sem, hX, val_cons_div, spread_msk, bitv_sel, bitv_selN, h13, h4]
    cases e <;> simp [bitv_or_zero_left, bitv_or_zero_right, h13, h4]

/-! ### The checker state and one slot step -/

theorem val_drop_cons {w : List Bool} {j : ℕ} (hj : j < w.length) :
    w.drop j = w.getD j false :: w.drop (j + 1) := by
  rw [List.drop_eq_getElem_cons hj, List.getD_eq_getElem _ _ hj]

theorem val_drop_lt (w : List Bool) (j : ℕ) : val (w.drop j) < 2 ^ (w.length - j) := by
  have h := val_lt (w.drop j)
  rwa [List.length_drop] at h

theorem pow_sub_one_lt_two (r : ℕ) : 2 ^ r - 1 < 2 ↔ r ≤ 1 := by
  constructor
  · intro h
    by_contra hr
    have : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · intro hr
    interval_cases r <;> norm_num

/-- The registers of the slot loop encode the checker state `(rest, j, fl, atB, ok)` for the
witness `w`: `X = val rest`, `XL = 2^|rest| − 1`, the flags as masks, and, while `ok` holds, the
witness cursor `W = val (w.drop j)` with its marker `WL = 2^{|w| − j} − 1`. -/
def SlotEnc (N : ℕ) (w : List Bool) (σ : Fin 24 → ℕ) (rest : List Bool) (j : ℕ)
    (fl atB ok : Bool) : Prop :=
  σ 10 = val rest ∧ σ 11 = 2 ^ rest.length - 1 ∧ σ 14 = msk N fl ∧ σ 15 = msk N atB ∧
    σ 16 = msk N ok ∧
    (ok = true → j ≤ w.length ∧ σ 12 = val (w.drop j) ∧ σ 13 = 2 ^ (w.length - j) - 1)

/-- **One slot.** The slot body maps an encoding of `(p :: q :: e :: rest, j, fl, atB, ok)` to an
encoding of the checker's next state, and `ok ∧ chkFrom` is invariant. -/
theorem slot_step (N : ℕ) (w : List Bool) (hwN : w.length < N) (σ : Fin 24 → ℕ)
    (h2 : σ 2 = 1) (h4 : σ 4 = 2 ^ w.length - 1) (h6 : σ 6 = val w)
    (p q e : Bool) (rest : List Bool) (j : ℕ) (fl atB ok : Bool)
    (hS : SlotEnc N w σ (p :: q :: e :: rest) j fl atB ok) :
    ∃ j' fl' atB' ok', SlotEnc N w (semB N slotB σ) rest j' fl' atB' ok' ∧
      (ok && SATV.chkFrom w (p :: q :: e :: rest) j fl atB) =
        (ok' && SATV.chkFrom w rest j' fl' atB') ∧
      semB N slotB σ 17 = (2 ^ rest.length - 1) / 2 / 2 := by
  obtain ⟨hX, hXL, hFL, hAT, hOK, hW⟩ := hS
  have hXL' : σ 11 = 2 ^ (rest.length + 3) - 1 := by rw [hXL]; simp
  obtain ⟨s10, s11, s17, s15, s14, s16, s12, s13⟩ :=
    slot_sem N σ p q e rest hX hXL' h2 fl ok hFL hOK
  have hpow : 2 ^ w.length < 2 ^ N := Nat.pow_lt_pow_right (by norm_num) hwN
  have b6 : σ 6 < 2 ^ N := by rw [h6]; exact lt_trans (val_lt w) hpow
  have b4 : σ 4 < 2 ^ N := by rw [h4]; omega
  refine ⟨if e then 0 else j + 1,
    !e && (fl || ((p && decide (σ 12 % 2 = 1)) || (q && !decide (σ 12 % 2 = 1)))), e,
    ok && decide (σ 13 % 2 = 1) && (!e || (decide (σ 13 < 2) &&
      (fl || ((p && decide (σ 12 % 2 = 1)) || (q && !decide (σ 12 % 2 = 1)))))),
    ⟨s10, s11, s14, s15, s16, ?_⟩, ?_, s17⟩
  · intro hok'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok'
    obtain ⟨⟨hok, hodd⟩, -⟩ := hok'
    obtain ⟨hjm, hw12, hw13⟩ := hW hok
    have hjlt : j < w.length := by
      rw [hw13, pow_sub_one_odd] at hodd
      omega
    have b12 : σ 12 / 2 < 2 ^ N := by
      rw [hw12]
      have := val_drop_lt w j
      have : 2 ^ (w.length - j) ≤ 2 ^ w.length := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have b13 : σ 13 / 2 < 2 ^ N := by
      rw [hw13]
      have : 2 ^ (w.length - j) ≤ 2 ^ w.length := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [s12 b12 b6, s13 b13 b4]
    cases e
    · simp only [Bool.false_eq_true, if_false]
      refine ⟨by omega, ?_, ?_⟩
      · rw [hw12, val_drop_cons hjlt, val_cons_div]
      · rw [hw13, show w.length - j = (w.length - (j + 1)) + 1 by omega, pow_sub_one_div_two]
    · simp only [if_true, Nat.sub_zero, List.drop_zero]
      exact ⟨Nat.zero_le _, h6, h4⟩
  · cases ok
    · simp
    · obtain ⟨hjm, hw12, hw13⟩ := hW rfl
      by_cases hj : j < w.length
      · have ha : decide (σ 12 % 2 = 1) = w.getD j false := by
          rw [hw12, val_drop_cons hj, decide_val_cons_mod]
        have hodd : decide (σ 13 % 2 = 1) = true := by
          rw [hw13, decide_eq_true_eq, pow_sub_one_odd]
          omega
        have hlt2 : decide (σ 13 < 2) = decide (j + 1 = w.length) := by
          rw [hw13]
          apply decide_eq_decide.2
          rw [pow_sub_one_lt_two]
          omega
        rw [ha, hodd, hlt2]
        simp only [SATV.chkFrom, if_pos hj, SATV.lit]
        cases e <;> simp
      · have hjm' : j = w.length := by omega
        have hodd : decide (σ 13 % 2 = 1) = false := by
          rw [hw13, hjm', Nat.sub_self]
          simp
        rw [hodd]
        simp only [SATV.chkFrom, if_neg hj]
        simp

/-! ### The slot loop -/

/-- The slot body as a program. -/
def slotP : RProg 24 := blk (.spread 18 10) slotT

theorem slotB_ok : (slotB.all fun q => !isExt q) = true := by decide

/-- The slot-loop invariant: at most `k` iterations remain. -/
def SlotInv (N : ℕ) (x w : List Bool) (σ0 : Fin 24 → ℕ) (k : ℕ) (l : List (RC 24)) : Prop :=
  l.length = N ∧ (∀ r : Fin 24, r.val < 10 → rv l r = σ0 r) ∧
    ∃ rest j fl atB ok, SlotEnc N w (rv l) rest j fl atB ok ∧ rest.length / 3 ≤ k ∧
      rv l 17 = (2 ^ rest.length - 1) / 2 / 2 ∧
      SATV.chkFrom w x 0 false true = (ok && SATV.chkFrom w rest j fl atB)

/-- The state after the slot loop: fewer than three bits remain. -/
def SlotOut (N : ℕ) (x w : List Bool) (σ0 : Fin 24 → ℕ) (l : List (RC 24)) : Prop :=
  l.length = N ∧ (∀ r : Fin 24, r.val < 10 → rv l r = σ0 r) ∧
    ∃ rest j fl atB ok, SlotEnc N w (rv l) rest j fl atB ok ∧ rest.length < 3 ∧
      SATV.chkFrom w x 0 false true = (ok && SATV.chkFrom w rest j fl atB)

theorem div4_eq_zero_iff (r : ℕ) : (2 ^ r - 1) / 2 / 2 = 0 ↔ r < 3 := by
  rw [Nat.div_div_eq_div_mul]
  exact pow_sub_one_div_four r

/-- **The slot loop** runs the checker over the whole input. -/
theorem run_slots (N : ℕ) (x w : List Bool) (hwN : w.length < N) (σ0 : Fin 24 → ℕ)
    (h2 : σ0 2 = 1) (h4 : σ0 4 = 2 ^ w.length - 1) (h6 : σ0 6 = val w) :
    ∀ k (l : List (RC 24)), SlotInv N x w σ0 k l →
      ∃ l' c, Run (.loop 17 slotP) l l' c ∧ SlotOut N x w σ0 l' ∧
        c ≤ k * (2 * N + 2 + 33 * (2 * N + 2)) + (2 * N + 2) := by
  apply run_loop N (33 * (2 * N + 2)) (SlotInv N x w σ0) (SlotOut N x w σ0)
  · exact fun k l h => h.1
  · intro l h
    obtain ⟨-, -, rest, j, fl, atB, ok, -, hk, h17, -⟩ := h
    rw [h17, div4_eq_zero_iff]
    omega
  · intro k l h hz
    obtain ⟨hl, hfr, rest, j, fl, atB, ok, hS, -, h17, hchk⟩ := h
    rw [h17, div4_eq_zero_iff] at hz
    exact ⟨hl, hfr, rest, j, fl, atB, ok, hS, hz, hchk⟩
  · intro k l h hnz
    obtain ⟨hl, hfr, rest, j, fl, atB, ok, hS, hk, h17, hchk⟩ := h
    rw [h17] at hnz
    have h3 : 3 ≤ rest.length := by
      by_contra hc
      exact hnz ((div4_eq_zero_iff _).2 (by omega))
    obtain ⟨p, q, e, rest', rfl⟩ : ∃ p q e rest', rest = p :: q :: e :: rest' := by
      match rest, h3 with
      | p :: q :: e :: rest', _ => exact ⟨p, q, e, rest', rfl⟩
    obtain ⟨l', hr, hn, hv⟩ := run_blk (.spread 18 10) slotT slotB_ok l
    have hv' : rv l' = semB N slotB (rv l) := by rw [hv, hl]; rfl
    have hσ2 : rv l 2 = 1 := by rw [hfr 2 (by decide)]; exact h2
    have hσ4 : rv l 4 = 2 ^ w.length - 1 := by rw [hfr 4 (by decide)]; exact h4
    have hσ6 : rv l 6 = val w := by rw [hfr 6 (by decide)]; exact h6
    obtain ⟨j', fl', atB', ok', hS', hrel, h17'⟩ :=
      slot_step N w hwN (rv l) hσ2 hσ4 hσ6 p q e rest' j fl atB ok hS
    refine ⟨l', _, hr, ?_, ?_⟩
    · rw [hl]; simp [slotT]
    · refine ⟨by rw [hn, hl], fun r hr' => ?_, rest', j', fl', atB', ok', ?_, ?_, ?_, ?_⟩
      · rw [hv', semB_frame N 10 slotB slotB_tgt _ r hr']
        exact hfr r hr'
      · rw [hv']; exact hS'
      · simp only [List.length_cons] at hk
        omega
      · rw [hv']; exact h17'
      · rw [hchk, hrel]

/-! ### Checking one candidate witness -/

/-- Initialization: `X := x`, `XL := 2^n − 1`, `W := V`, `WL := M`, `FL := 0`, `AT := OK := 1…1`,
`LC := XL / 4`. -/
def initT : List (Prim 24) :=
  [.bit 11 1 1 bFst, .bit 12 6 6 bFst, .bit 13 4 4 bFst, .bit 14 14 14 bFalse,
   .bit 15 15 15 bTrue, .bit 16 16 16 bTrue, .shr 17 11, .shr 17 17]

def initB : List (Prim 24) := Prim.bit 10 0 0 bFst :: initT

/-- The verdict: `FOUND := FOUND ∨ (XL = 0 ∧ OK ∧ AT)`. -/
def finT : List (Prim 24) := [.bit 22 22 16 bAnd, .bit 22 22 15 bAnd, .bit 9 9 22 bOr]

def finB : List (Prim 24) := Prim.lt 22 11 2 :: finT

/-- **The checker** of one candidate witness `w` (value in `V = 6`, marker `M = 4`). -/
def checkP : RProg 24 :=
  .seq (blk (.bit 10 0 0 bFst) initT) (.seq (.loop 17 slotP) (blk (.lt 22 11 2) finT))

theorem chkFrom_short (w : List Bool) (j : ℕ) (fl atB : Bool) (rest : List Bool)
    (h : rest.length < 3) :
    SATV.chkFrom w rest j fl atB = (decide (2 ^ rest.length - 1 < 1) && atB) := by
  match rest, h with
  | [], _ => simp [SATV.chkFrom]
  | [_], _ => simp [SATV.chkFrom]
  | [_, _], _ => simp [SATV.chkFrom]

/-- **Checking one candidate.** On a tape of length `N > |x|, |w|` whose registers hold the input
`x`, its marker, the unit, the witness `w` and its marker, `checkP` ORs
`chkFrom w x 0 false true` into `FOUND = 9` and keeps the registers below `9`. -/
theorem run_check (N : ℕ) (x w : List Bool) (hx : x.length < N) (hwN : w.length < N)
    (l : List (RC 24)) (hl : l.length = N)
    (h0 : rv l 0 = val x) (h1 : rv l 1 = 2 ^ x.length - 1) (h2 : rv l 2 = 1)
    (h4 : rv l 4 = 2 ^ w.length - 1) (h6 : rv l 6 = val w) (found : Bool)
    (h9 : rv l 9 = msk N found) :
    ∃ l' c, Run checkP l l' c ∧ l'.length = N ∧ (∀ r : Fin 24, r.val < 9 → rv l' r = rv l r) ∧
      rv l' 9 = msk N (found || SATV.chkFrom w x 0 false true) ∧
      c ≤ (x.length + 1) * (34 * (2 * N + 2)) := by
  have hpx : 2 ^ x.length < 2 ^ N := Nat.pow_lt_pow_right (by norm_num) hx
  have hpw : 2 ^ w.length < 2 ^ N := Nat.pow_lt_pow_right (by norm_num) hwN
  have b0 : val x < 2 ^ N := lt_trans (val_lt x) hpx
  have b1 : 2 ^ x.length - 1 < 2 ^ N := by omega
  have b4 : 2 ^ w.length - 1 < 2 ^ N := by omega
  have b6 : val w < 2 ^ N := lt_trans (val_lt w) hpw
  obtain ⟨l1, hr1, hn1, hv1⟩ := run_blk (.bit 10 0 0 bFst) initT (by decide) l
  have hv1' : rv l1 = semB N initB (rv l) := by rw [hv1, hl]; rfl
  have e10 : rv l1 10 = val x := by
    rw [hv1']; simp [semB, initB, initT, Prim.sem, bitv_fst, h0, Nat.mod_eq_of_lt b0]
  have e11 : rv l1 11 = 2 ^ x.length - 1 := by
    rw [hv1']; simp [semB, initB, initT, Prim.sem, bitv_fst, h1, Nat.mod_eq_of_lt b1]
  have e12 : rv l1 12 = val w := by
    rw [hv1']; simp [semB, initB, initT, Prim.sem, bitv_fst, h6, Nat.mod_eq_of_lt b6]
  have e13 : rv l1 13 = 2 ^ w.length - 1 := by
    rw [hv1']; simp [semB, initB, initT, Prim.sem, bitv_fst, h4, Nat.mod_eq_of_lt b4]
  have e14 : rv l1 14 = msk N false := by
    rw [hv1']; simp [semB, initB, initT, Prim.sem, bitv_false, msk]
  have e15 : rv l1 15 = msk N true := by
    rw [hv1']; simp [semB, initB, initT, Prim.sem, bitv_true]
  have e16 : rv l1 16 = msk N true := by
    rw [hv1']; simp [semB, initB, initT, Prim.sem, bitv_true]
  have e17 : rv l1 17 = (2 ^ x.length - 1) / 2 / 2 := by
    rw [hv1']; simp [semB, initB, initT, Prim.sem, bitv_fst, h1, Nat.mod_eq_of_lt b1]
  have hI : SlotInv N x w (rv l) (x.length / 3) l1 := by
    refine ⟨by rw [hn1, hl], fun r hr => ?_, x, 0, false, true, true,
      ⟨e10, e11, e14, e15, e16, fun _ => ⟨Nat.zero_le _, by simpa using e12, by simpa using e13⟩⟩,
      le_rfl, e17, by simp⟩
    rw [hv1', semB_frame N 10 initB (by decide) _ r hr]
  obtain ⟨l2, c2, hr2, hout, hc2⟩ := run_slots N x w hwN (rv l) h2 h4 h6 _ l1 hI
  obtain ⟨hl2, hfr2, rest, j, fl, atB, ok, hS2, hrest, hchk⟩ := hout
  obtain ⟨l3, hr3, hn3, hv3⟩ := run_blk (.lt 22 11 2) finT (by decide) l2
  have hv3' : rv l3 = semB N finB (rv l2) := by rw [hv3, hl2]; rfl
  refine ⟨l3, _, Run.seq hr1 (Run.seq hr2 hr3), by rw [hn3, hl2], fun r hr => ?_, ?_, ?_⟩
  · rw [hv3', semB_frame N 9 finB (by decide) _ r hr, hfr2 r (by omega)]
  · obtain ⟨-, sXL, -, sAT, sOK, -⟩ := hS2
    have h9' : rv l2 9 = msk N found := by rw [hfr2 9 (by decide)]; exact h9
    have h2' : rv l2 2 = 1 := by rw [hfr2 2 (by decide)]; exact h2
    rw [hv3', hchk, chkFrom_short w j fl atB rest hrest]
    simp [semB, finB, finT, Prim.sem, sXL, sOK, sAT, h9', h2', ite_msk, bitv_msk]
    cases ok <;> cases atB <;> simp
  · rw [hl, hl2]
    simp only [initT, finT, List.length_cons, List.length_nil]
    have hdiv : x.length / 3 ≤ x.length := Nat.div_le_self _ _
    have hm : x.length / 3 * (2 * N + 2 + 33 * (2 * N + 2)) ≤ x.length * (34 * (2 * N + 2)) := by
      calc x.length / 3 * (2 * N + 2 + 33 * (2 * N + 2))
          = x.length / 3 * (34 * (2 * N + 2)) := by ring
        _ ≤ x.length * (34 * (2 * N + 2)) := Nat.mul_le_mul_right _ hdiv
    have he : (x.length + 1) * (34 * (2 * N + 2)) = x.length * (34 * (2 * N + 2)) + 34 * (2 * N + 2) := by
      ring
    omega

/-! ### Enumerating the witnesses of one length -/

/-- The candidate witness of length `m` with value `v`. -/
def wit (v m : ℕ) : List Bool := List.ofFn fun t : Fin m => v.testBit t

theorem wit_length (v m : ℕ) : (wit v m).length = m := by simp [wit]

theorem val_wit {v m : ℕ} (hv : v < 2 ^ m) : val (wit v m) = v := by
  rw [wit, val_ofFn_testBit, Nat.mod_eq_of_lt hv]

theorem wit_val (w : List Bool) : wit (val w) w.length = w := by
  apply List.ext_getElem
  · simp [wit]
  · intro t h1 h2
    simp only [wit, List.getElem_ofFn]
    rw [testBit_val, List.getD_eq_getElem _ _ h2]

/-- The inner loop body: check `wit V m`, then `V := V + 1` and `VC := [V < M1]`. -/
def innerP : RProg 24 := .seq checkP (blk (.add 6 6 2) [.lt 8 6 5])

/-- The inner-loop invariant: at most `k` candidates of length `m` remain. -/
def InnerInv (N : ℕ) (x : List Bool) (m : ℕ) (σ0 : Fin 24 → ℕ) (found0 : Prop) (k : ℕ)
    (l : List (RC 24)) : Prop :=
  l.length = N ∧ (∀ r : Fin 24, r.val < 6 → rv l r = σ0 r) ∧ rv l 7 = σ0 7 ∧
    ∃ v b, v + k = 2 ^ m ∧ rv l 6 = v ∧ rv l 8 = msk N (decide (v < 2 ^ m)) ∧
      rv l 9 = msk N b ∧
      (b = true ↔ found0 ∨ ∃ v' < v, SATV.chkFrom (wit v' m) x 0 false true = true)

/-- After the inner loop: every candidate of length `m` has been checked. -/
def InnerOut (N : ℕ) (x : List Bool) (m : ℕ) (σ0 : Fin 24 → ℕ) (found0 : Prop)
    (l : List (RC 24)) : Prop :=
  l.length = N ∧ (∀ r : Fin 24, r.val < 6 → rv l r = σ0 r) ∧ rv l 7 = σ0 7 ∧
    ∃ b, rv l 9 = msk N b ∧
      (b = true ↔ found0 ∨ ∃ v' < 2 ^ m, SATV.chkFrom (wit v' m) x 0 false true = true)

theorem msk_eq_zero {N : ℕ} (hN : 1 ≤ N) (b : Bool) : msk N b = 0 ↔ b = false := by
  have := msk_ne_zero hN b
  cases b <;> simp_all

/-- **The inner loop** checks every candidate witness of length `m`. -/
theorem run_inner (N : ℕ) (x : List Bool) (hx : x.length < N) (m : ℕ) (hm : m < N)
    (σ0 : Fin 24 → ℕ) (h0 : σ0 0 = val x) (h1 : σ0 1 = 2 ^ x.length - 1) (h2 : σ0 2 = 1)
    (h4 : σ0 4 = 2 ^ m - 1) (h5 : σ0 5 = 2 ^ m) (found0 : Prop) :
    ∀ k (l : List (RC 24)), InnerInv N x m σ0 found0 k l →
      ∃ l' c, Run (.loop 8 innerP) l l' c ∧ InnerOut N x m σ0 found0 l' ∧
        c ≤ k * (2 * N + 2 + ((x.length + 1) * (34 * (2 * N + 2)) + 2 * (2 * N + 2))) +
          (2 * N + 2) := by
  have hN : 1 ≤ N := by omega
  have hpm : 2 ^ m < 2 ^ N := Nat.pow_lt_pow_right (by norm_num) hm
  apply run_loop N ((x.length + 1) * (34 * (2 * N + 2)) + 2 * (2 * N + 2))
    (InnerInv N x m σ0 found0) (InnerOut N x m σ0 found0)
  · exact fun k l h => h.1
  · intro l h
    obtain ⟨-, -, -, v, b, hv, -, h8, -⟩ := h
    rw [h8, msk_eq_zero hN]
    simp only [decide_eq_false_iff_not, not_lt]
    omega
  · intro k l h hz
    obtain ⟨hl, hfr, h7, v, b, hv, h6, h8, h9, hb⟩ := h
    rw [h8, msk_eq_zero hN] at hz
    simp only [decide_eq_false_iff_not, not_lt] at hz
    have hv' : v = 2 ^ m := by omega
    subst hv'
    exact ⟨hl, hfr, h7, b, h9, hb⟩
  · intro k l h hnz
    obtain ⟨hl, hfr, h7, v, b, hv, h6, h8, h9, hb⟩ := h
    rw [h8, msk_ne_zero hN, decide_eq_true_eq] at hnz
    have hwl : (wit v m).length < N := by rw [wit_length]; exact hm
    obtain ⟨l1, c1, hr1, hl1, hfr1, h91, hc1⟩ :=
      run_check N x (wit v m) hx hwl l hl
        (by rw [hfr 0 (by decide)]; exact h0) (by rw [hfr 1 (by decide)]; exact h1)
        (by rw [hfr 2 (by decide)]; exact h2)
        (by rw [hfr 4 (by decide), wit_length]; exact h4)
        (by rw [h6, val_wit hnz]) b h9
    obtain ⟨l2, hr2, hn2, hv2⟩ := run_blk (.add 6 6 2) [.lt 8 6 5] (by decide) l1
    rw [hl1] at hv2
    have e6 : rv l1 6 = v := by rw [hfr1 6 (by decide)]; exact h6
    have e2 : rv l1 2 = 1 := by rw [hfr1 2 (by decide), hfr 2 (by decide)]; exact h2
    have e5 : rv l1 5 = 2 ^ m := by rw [hfr1 5 (by decide), hfr 5 (by decide)]; exact h5
    have hv1 : v + 1 < 2 ^ N := by omega
    refine ⟨l2, _, Run.seq hr1 hr2, ?_, ⟨by rw [hn2, hl1], fun r hr => ?_, ?_, v + 1,
      b || SATV.chkFrom (wit v m) x 0 false true, by omega, ?_, ?_, ?_, ?_⟩⟩
    · rw [hl1]
      simp only [List.length_cons, List.length_nil]
      omega
    · rw [hv2]
      have : r ≠ 6 ∧ r ≠ 8 := by
        constructor <;> intro e <;> subst e <;> simp at hr
      simp only [semB, Prim.sem, Function.update_of_ne this.2, Function.update_of_ne this.1]
      rw [hfr1 r (by omega)]
      exact hfr r hr
    · rw [hv2]
      simp only [semB, Prim.sem]
      simp
      rw [hfr1 7 (by decide)]
      exact h7
    · rw [hv2]
      simp [semB, Prim.sem, e6, e2, Nat.mod_eq_of_lt hv1]
    · rw [hv2]
      simp [semB, Prim.sem, e6, e2, e5, Nat.mod_eq_of_lt hv1, ite_msk]
    · rw [hv2]
      simp [semB, Prim.sem]
      exact h91
    · rw [Bool.or_eq_true, hb]
      constructor
      · rintro ((h | ⟨v', hv', hc⟩) | hc)
        · exact Or.inl h
        · exact Or.inr ⟨v', by omega, hc⟩
        · exact Or.inr ⟨v, by omega, hc⟩
      · rintro (h | ⟨v', hv', hc⟩)
        · exact Or.inl (Or.inl h)
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hv' with h' | h'
          · exact Or.inl (Or.inr ⟨v', h', hc⟩)
          · subst h'; exact Or.inr hc

/-! ### Enumerating all witness lengths -/

/-- The outer loop body: `V := 0`, `M1 := M + 1`, `VC := [V < M1]`, the inner loop, then
`M := 2M + 1` and `MC := [M < N1]`. -/
def outerP : RProg 24 :=
  .seq (blk (.bit 6 6 6 bFalse) [.add 5 4 2, .lt 8 6 5])
    (.seq (.loop 8 innerP) (blk (.shl 4 4) [.add 4 4 2, .lt 7 4 3]))

/-- The outer-loop invariant: lengths `m' < m` are done, at most `k` remain. -/
def OuterInv (N : ℕ) (x : List Bool) (k : ℕ) (l : List (RC 24)) : Prop :=
  l.length = N ∧ rv l 0 = val x ∧ rv l 1 = 2 ^ x.length - 1 ∧ rv l 2 = 1 ∧
    rv l 3 = 2 ^ x.length ∧
    ∃ m b, m + k = x.length + 1 ∧ rv l 4 = 2 ^ m - 1 ∧ rv l 7 = msk N (decide (m ≤ x.length)) ∧
      rv l 9 = msk N b ∧
      (b = true ↔ ∃ m' < m, ∃ v < 2 ^ m', SATV.chkFrom (wit v m') x 0 false true = true)

/-- After the outer loop: every candidate of every length `m ≤ |x|` has been checked. -/
def OuterOut (N : ℕ) (x : List Bool) (l : List (RC 24)) : Prop :=
  l.length = N ∧ ∃ b, rv l 9 = msk N b ∧
    (b = true ↔ ∃ m' < x.length + 1, ∃ v < 2 ^ m', SATV.chkFrom (wit v m') x 0 false true = true)

theorem pow_sub_one_lt_pow (a b : ℕ) : 2 ^ a - 1 < 2 ^ b ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hab
    have : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at this
    have : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    omega
  · intro h
    have : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) h
    have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    omega

/-- The cost bound of one inner-loop body. -/
def costIn (n N : ℕ) : ℕ := (n + 1) * (34 * (2 * N + 2)) + 2 * (2 * N + 2)

/-- The cost bound of one outer-loop body. -/
def costOut (n N : ℕ) : ℕ := 2 ^ n * (2 * N + 2 + costIn n N) + 7 * (2 * N + 2)

/-- **The outer loop** checks every candidate witness of every length `m ≤ |x|`. -/
theorem run_outer (N : ℕ) (x : List Bool) (hN : N = x.length + 1) :
    ∀ k (l : List (RC 24)), OuterInv N x k l →
      ∃ l' c, Run (.loop 7 outerP) l l' c ∧ OuterOut N x l' ∧
        c ≤ k * (2 * N + 2 + costOut x.length N) + (2 * N + 2) := by
  have hN1 : 1 ≤ N := by omega
  apply run_loop N (costOut x.length N) (OuterInv N x) (OuterOut N x)
  · exact fun k l h => h.1
  · intro l h
    obtain ⟨-, -, -, -, -, m, b, hm, -, h7, -⟩ := h
    rw [h7, msk_eq_zero hN1]
    simp only [decide_eq_false_iff_not, not_le]
    omega
  · intro k l h hz
    obtain ⟨hl, -, -, -, -, m, b, hm, -, h7, h9, hb⟩ := h
    rw [h7, msk_eq_zero hN1] at hz
    simp only [decide_eq_false_iff_not, not_le] at hz
    have hm' : m = x.length + 1 := by omega
    subst hm'
    exact ⟨hl, b, h9, hb⟩
  · intro k l h hnz
    obtain ⟨hl, h0, h1, h2, h3, m, b, hm, h4, h7, h9, hb⟩ := h
    rw [h7, msk_ne_zero hN1, decide_eq_true_eq] at hnz
    have hpm : 2 ^ m ≤ 2 ^ x.length := Nat.pow_le_pow_right (by norm_num) hnz
    have hpn : 2 ^ x.length < 2 ^ N := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hpm1 : 2 ^ (m + 1) ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hone : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    -- the first block
    obtain ⟨l1, hr1, hn1, hv1⟩ := run_blk (.bit 6 6 6 bFalse) [.add 5 4 2, .lt 8 6 5] (by decide) l
    rw [hl] at hv1
    have hm1 : 2 ^ m - 1 + 1 = 2 ^ m := Nat.sub_add_cancel hone
    have f : ∀ r : Fin 24, r ≠ 5 → r ≠ 6 → r ≠ 8 → rv l1 r = rv l r := by
      intro r a b c
      rw [hv1]
      simp only [semB, Prim.sem, Function.update_of_ne a, Function.update_of_ne b,
        Function.update_of_ne c]
    have e5 : rv l1 5 = 2 ^ m := by
      rw [hv1]; simp [semB, Prim.sem, h4, h2, hm1, Nat.mod_eq_of_lt (lt_of_le_of_lt hpm hpn)]
    have e6 : rv l1 6 = 0 := by
      rw [hv1]; simp [semB, Prim.sem, bitv_false]
    have e8 : rv l1 8 = msk N (decide (0 < 2 ^ m)) := by
      rw [hv1]
      simp [semB, Prim.sem, h4, h2, hm1, Nat.mod_eq_of_lt (lt_of_le_of_lt hpm hpn), bitv_false,
        msk]
    have hI : InnerInv N x m (rv l1) (∃ m' < m, ∃ v < 2 ^ m',
        SATV.chkFrom (wit v m') x 0 false true = true) (2 ^ m) l1 := by
      refine ⟨by rw [hn1, hl], fun r _ => rfl, rfl, 0, b, by omega, e6, e8, ?_, ?_⟩
      · rw [f 9 (by decide) (by decide) (by decide)]; exact h9
      · rw [hb]; simp
    obtain ⟨l2, c2, hr2, hout, hc2⟩ := run_inner N x (by omega) m (by omega) (rv l1)
      (by rw [f 0 (by decide) (by decide) (by decide)]; exact h0)
      (by rw [f 1 (by decide) (by decide) (by decide)]; exact h1)
      (by rw [f 2 (by decide) (by decide) (by decide)]; exact h2)
      (by rw [f 4 (by decide) (by decide) (by decide)]; exact h4) e5 _ (2 ^ m) l1 hI
    obtain ⟨hl2, hfr2, h72, b', h92, hb'⟩ := hout
    -- the second block
    obtain ⟨l3, hr3, hn3, hv3⟩ := run_blk (.shl 4 4) [.add 4 4 2, .lt 7 4 3] (by decide) l2
    rw [hl2] at hv3
    have g : ∀ r : Fin 24, r ≠ 4 → r ≠ 7 → rv l3 r = rv l2 r := by
      intro r a c
      rw [hv3]
      simp only [semB, Prim.sem, Function.update_of_ne a, Function.update_of_ne c]
    have q4 : rv l2 4 = 2 ^ m - 1 := by
      rw [hfr2 4 (by decide), f 4 (by decide) (by decide) (by decide)]; exact h4
    have q2 : rv l2 2 = 1 := by
      rw [hfr2 2 (by decide), f 2 (by decide) (by decide) (by decide)]; exact h2
    have q3 : rv l2 3 = 2 ^ x.length := by
      rw [hfr2 3 (by decide), f 3 (by decide) (by decide) (by decide)]; exact h3
    have hsh : 2 * (2 ^ m - 1) % 2 ^ N = 2 ^ (m + 1) - 2 := by
      rw [Nat.mod_eq_of_lt (by rw [pow_succ] at hpm1; omega), pow_succ]; omega
    have hadd : (2 ^ (m + 1) - 2 + 1) % 2 ^ N = 2 ^ (m + 1) - 1 := by
      have : 2 ≤ 2 ^ (m + 1) := by rw [pow_succ]; omega
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have e4 : rv l3 4 = 2 ^ (m + 1) - 1 := by
      rw [hv3]; simp [semB, Prim.sem, q4, q2, hsh, hadd]
    have e7 : rv l3 7 = msk N (decide (m + 1 ≤ x.length)) := by
      rw [hv3]
      simp [semB, Prim.sem, q4, q2, q3, hsh, hadd, ite_msk, pow_sub_one_lt_pow]
    refine ⟨l3, _, Run.seq hr1 (Run.seq hr2 hr3), ?_, ⟨by rw [hn3, hl2], ?_, ?_, ?_, ?_,
      m + 1, b', by omega, e4, e7, ?_, ?_⟩⟩
    · -- cost
      rw [hl, hl2]
      simp only [List.length_cons, List.length_nil]
      have hk : 2 ^ m * (2 * N + 2 + costIn x.length N) ≤
          2 ^ x.length * (2 * N + 2 + costIn x.length N) := Nat.mul_le_mul_right _ hpm
      simp only [costOut, costIn] at hk ⊢
      omega
    · rw [g 0 (by decide) (by decide), hfr2 0 (by decide), f 0 (by decide) (by decide) (by decide)]
      exact h0
    · rw [g 1 (by decide) (by decide), hfr2 1 (by decide), f 1 (by decide) (by decide) (by decide)]
      exact h1
    · rw [g 2 (by decide) (by decide)]; exact q2
    · rw [g 3 (by decide) (by decide)]; exact q3
    · rw [g 9 (by decide) (by decide)]; exact h92
    · rw [hb']
      constructor
      · rintro (⟨m', hm', v, hv, hc⟩ | ⟨v, hv, hc⟩)
        · exact ⟨m', by omega, v, hv, hc⟩
        · exact ⟨m, by omega, v, hv, hc⟩
      · rintro ⟨m', hm', v, hv, hc⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hm' with h' | h'
        · exact Or.inl ⟨m', h', v, hv, hc⟩
        · subst h'; exact Or.inr ⟨v, hv, hc⟩

/-! ### The decider -/

/-- Setup after the extension: `ONE := 1`, `N1 := IN1 + 1 = 2^n`, `MC := [M < N1]`. -/
def setupT : List (Prim 24) := [.add 3 1 2, .lt 7 4 3]

/-- **The exhaustive-search decider of `SAT_dense`** as a register program. It extends the tape by
one cell, and then checks every candidate witness of every length `m ≤ n`. The answer register is
`FOUND = 9`. -/
def satP : RProg 24 := .seq (.prim .extend) (.seq (blk (.one 2) setupT) (.loop 7 outerP))

/-- `SAT_dense` as a search over lengths and values. -/
theorem mem_SAT_dense_iff (x : List Bool) :
    x ∈ SATV.SAT_dense ↔
      ∃ m < x.length + 1, ∃ v < 2 ^ m, SATV.chkFrom (wit v m) x 0 false true = true := by
  constructor
  · rintro ⟨w, hw, hc⟩
    exact ⟨w.length, by omega, val w, val_lt w, by rw [wit_val]; exact hc⟩
  · rintro ⟨m, hm, v, -, hc⟩
    exact ⟨wit v m, by rw [wit_length]; omega, hc⟩

/-- **The time bound** of the decider on inputs of length `n`: exponential, `O(n² 2ⁿ · n)`. -/
def Tsat (n : ℕ) : ℕ := (n + 1) * (2 * n + 4) * (2 ^ n * (34 * n + 37) + 8) + 12 * n + 25

theorem costOut_eq (n : ℕ) :
    (n + 1) * (2 * (n + 1) + 2 + costOut n (n + 1)) =
      (n + 1) * (2 * n + 4) * (2 ^ n * (34 * n + 37) + 8) := by
  simp only [costOut, costIn]
  ring

/-- **Every input has a run** of the decider, with the answer `x ∈ SAT_dense` in `FOUND` and cost
within `Tsat`. -/
theorem run_sat (x : List Bool) :
    ∃ l' c, Run satP (x.map rlift) l' c ∧ l'.length = x.length + 1 ∧
      (rv l' 9 ≠ 0 ↔ x ∈ SATV.SAT_dense) ∧ c + 2 * l'.length + 4 ≤ Tsat x.length := by
  have hl0 : (x.map (rlift (K := 24))).length = x.length := List.length_map _
  have hr0 := rv_input (K := 24) x
  have hr1 := Run.prim (Prim.extend (K := 24)) (x.map rlift)
  rw [extend_cost] at hr1
  have hn1 : (Prim.extend.apply (x.map (rlift (K := 24)))).length = x.length + 1 := by
    rw [extend_length, hl0]
  have hv1 : rv (Prim.extend.apply (x.map (rlift (K := 24)))) = rv (x.map rlift) := extend_rv _
  obtain ⟨l2, hr2, hn2, hv2⟩ := run_blk (.one 2) setupT (by decide)
    (Prim.extend.apply (x.map (rlift (K := 24))))
  rw [hn1, hv1] at hv2
  have hpn : 2 ^ x.length < 2 ^ (x.length + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hone : 1 ≤ 2 ^ x.length := Nat.one_le_two_pow
  have h1N : 1 < 2 ^ (x.length + 1) := by
    have : 2 ≤ 2 ^ (x.length + 1) := by rw [pow_succ]; omega
    omega
  have hsub : 2 ^ x.length - 1 + 1 = 2 ^ x.length := Nat.sub_add_cancel hone
  have hI : OuterInv (x.length + 1) x (x.length + 1) l2 := by
    refine ⟨by rw [hn2, hn1], ?_, ?_, ?_, ?_, 0, false, by omega, ?_, ?_, ?_, by simp⟩
    · rw [hv2]; simp [semB, setupT, Prim.sem, hr0]
    · rw [hv2]; simp [semB, setupT, Prim.sem, hr0]
    · rw [hv2]; simp [semB, setupT, Prim.sem, Nat.mod_eq_of_lt h1N]
    · rw [hv2]; simp [semB, setupT, Prim.sem, hr0, Nat.mod_eq_of_lt h1N, hsub, Nat.mod_eq_of_lt hpn]
    · rw [hv2]; simp [semB, setupT, Prim.sem, hr0]
    · rw [hv2]
      simp [semB, setupT, Prim.sem, hr0, Nat.mod_eq_of_lt h1N, hsub, Nat.mod_eq_of_lt hpn, msk]
    · rw [hv2]; simp [semB, setupT, Prim.sem, hr0, msk]
  obtain ⟨l3, c3, hr3, hout, hc3⟩ := run_outer (x.length + 1) x rfl (x.length + 1) l2 hI
  obtain ⟨hl3, b, h9, hb⟩ := hout
  refine ⟨l3, _, Run.seq hr1 (Run.seq hr2 hr3), hl3, ?_, ?_⟩
  · rw [h9, msk_ne_zero (by omega), hb, mem_SAT_dense_iff]
  · rw [hl0, hn1, hl3]
    simp only [setupT, List.length_cons, List.length_nil]
    have he := costOut_eq x.length
    unfold Tsat
    omega

/-- **An exhaustive-search Turing machine decides `SAT_dense`** within `Tsat n` steps. -/
theorem satTM_decides : (decider satP 9).toTM.Decides SATV.SAT_dense Tsat := by
  intro x
  obtain ⟨l', c, hr, -, hiff, hc⟩ := run_sat x
  refine ⟨decide (rv l' 9 ≠ 0), firstAnswer_mono (decider_firstAnswer satP 9 x hr) (by omega), ?_⟩
  rw [decide_eq_true_iff]
  exact hiff

/-- The cellular automaton of the decider (real-time simulation, `TM.toWCC`). -/
def satWCC : WCC := (decider satP 9).toTM.toWCC

theorem satWCC_decides : satWCC.Decides SATV.SAT_dense Tsat :=
  TM.toWCC_decides _ satTM_decides

/-! ### The controlled SAT device -/

open PhysicalTMEmbedding in
/-- **The controlled SAT device**: the controlled cavity array of `satWCC` with the standard
levels. Its controller is the fixed rule table of `satWCC`; it does not depend on the input. -/
noncomputable def satDev : CtrlDev := ⟨satWCC, stdLevels satWCC⟩

open PhysicalTMEmbedding in
/-- **C8.3: SAT and UNSAT readout.** For all equation parameters, the controlled SAT device reads
out membership in `SAT_dense` correctly on every input of length `n` within `Tsat n` rounds. -/
theorem satDev_decides (L κ β γ τ : ℝ) : satDev.Decides L κ β γ τ SATV.SAT_dense Tsat := by
  intro x
  show DecidesAt (out L κ β γ τ (stdLevels satWCC) x) _ x _
  rw [show out L κ β γ τ (stdLevels satWCC) x = satWCC.out x from
    funext (out_eq L κ β γ τ _ x)]
  exact satWCC_decides x

open PhysicalTMEmbedding in
/-- **Formulas.** For every Part I formula `F` with variables below `n ≥ 1`, the readout of the
controlled SAT device on the dense encoding of `F`, within `Tsat` rounds, is the satisfiability of
`F`. -/
theorem satDev_formula (L κ β γ τ : ℝ) {n : ℕ} (hn : 1 ≤ n) (F : PVNP.PartI.Formula)
    (hF : ∀ c ∈ F, ∀ l ∈ c, l.1 < n) :
    ∃ b, FirstAnswer (out L κ β γ τ satDev.E (SATV.encDense n F))
        (Tsat (SATV.encDense n F).length) b ∧ (b = true ↔ PVNP.PartI.satisfiable F) := by
  obtain ⟨b, hb, hiff⟩ := satDev_decides L κ β γ τ (SATV.encDense n F)
  exact ⟨b, hb, hiff.trans (SATV.encDense_mem_SAT_iff n hn F hF)⟩

open PhysicalTMEmbedding in
/-- **The charged resources of the controlled SAT device** on an input of length `n`, within its
`Tsat n` rounds (`PhysicalTMEmbedding.resources_time`).
* The windowed controller produces the run, with at most `Tsat n (n + 2 Tsat n + 3)` table
  lookups.
* At every round, mass and absolute energy are at most `(n + 2 Tsat n + 1)` times the device
  constants `K²` and `Emax`.
* Every free flow has curvature budget `0`.
* The readout precision is `1/2`. -/
theorem satDev_resources (L κ β γ τ : ℝ) (hL : 0 < L) (x : List Bool) :
    (∀ k, roundW L κ β γ τ satDev.E x.length k (ctrl L κ β γ τ satDev.E x k) =
        ctrl L κ β γ τ satDev.E x (k + 1)) ∧
      (∑ k ∈ Finset.range (Tsat x.length), (window x.length k).card) ≤
        Tsat x.length * (x.length + 2 * Tsat x.length + 3) ∧
      (∀ k ≤ Tsat x.length, ∑ i ∈ Finset.Icc (-(k : ℤ)) ((x.length : ℤ) + k),
        mass L (mode L 0 (ctrl L κ β γ τ satDev.E x k i)) ≤
          ((x.length : ℝ) + 2 * (Tsat x.length : ℕ) + 1) * Kmax satWCC ^ 2) ∧
      (∀ k ≤ Tsat x.length, ∀ t, ∑ i ∈ Finset.Icc (-(k : ℤ)) ((x.length : ℤ) + k),
        |ham L κ β γ (zeroMode L κ β γ (ctrl L κ β γ τ satDev.E x k i) t)| ≤
          ((x.length : ℝ) + 2 * (Tsat x.length : ℕ) + 1) * Emax L κ β γ satWCC) ∧
      (∀ k i, (∫ t in (0 : ℝ)..τ,
        ‖Dc L (zeroMode L κ β γ (ctrl L κ β γ τ satDev.E x k i) t)‖ ^ 2) = 0) ∧
      satDev.E.δ / 2 = 1 / 2 :=
  resources_time L κ β γ τ hL satWCC (Tsat x.length) x

end PVNP.ControlledSAT

