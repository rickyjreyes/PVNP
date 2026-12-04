import PVNP.ControlledSATRealization
import PVNP.DepthBarrier
import PVNP.SATSelfReduction

/-!
# Conjecture 9.3 of Part I as published (I-16)

Part I as published (DOI 10.5281/zenodo.17743607), Section 9.3, p. 28:

> **Conjecture 9.3** (WCC constructive–depth lower bound for 3–SAT). There exists a fixed WCC
> machine `W_SAT` and constants `c, k > 0` such that, for infinitely many input lengths `n`, every
> accepting trajectory of `W_SAT` on 3–SAT instances of size `n` has length at least
> `T(n) ≥ exp(c nᵏ)`.  Equivalently, `L_SAT` is not decidable in polynomial time by any WCC machine
> obeying the locality and finite–radius constraints of Definition ??.

The two sentences have different quantifiers.  The first asks for **one** machine whose accepting
runs are long.  The second says that **every** WCC machine deciding `L_SAT` takes superpolynomial
time.

* **First sentence: proved** (`published_conj93`), in the discrete WCC model of Part II
  (`Discrete.WCC`: finite alphabet, radius one, quiescent blank, origin-marked input).  The
  machine `W_SAT` decides `SAT_dense` (`W_SAT_decides`).  On every input of every length `n` it
  gives its first answer at exactly one step, and that step is at least `2ⁿ` (`W_SAT_answer`).
  So `c = log 2` and `k = 1` work for every `n`.  The machine runs a delay loop of `2ⁿ − 1`
  iterations and then the exhaustive-search decider of `ControlledSATRealization`.  Every length
  `3k` with `k ≥ 1` carries a satisfiable input (`mem_SAT_dense_at_length`), so the bound is not
  vacuous: `W_SAT` has accepting trajectories at infinitely many lengths, and all of them are
  long (`W_SAT_accepting_long`).
* **Second sentence:** it is `PartISeparation.WCCDepth SAT_dense`, which is exactly
  `P_TM ≠ NP_TM` (`DepthBarrier.wccDepth_SAT_iff`).  Open.
* **The word "Equivalently".**  The first sentence is a theorem, so the asserted equivalence holds
  iff `P_TM ≠ NP_TM` (`published_conj93_equivalence_iff`).  The first sentence bounds the running
  time of one deliberately slow machine.  It gives no lower bound for any other machine.

The compiled decider is the repository's single-tape Turing machine (`SweepReg.decider`), and the
WCC simulates it in real time with the same output stream (`TM.toWCC_out`).  Every step is charged:
the answer time is exact (`decider_answer_exact`), not just bounded.
-/

namespace PVNP.PublishedWCCDepth

open PVNP.Discrete PVNP.Discrete.Sweep PVNP.Discrete.SweepArith PVNP.Discrete.SweepReg
open PVNP.ControlledSAT PVNP.PartISeparation

/-! ## Exact answer times of compiled programs -/

/-- **Exact answer time** of a compiled sweep program: the first answer appears at step `C + 2`,
and no answer appears before. -/
theorem toTM_answer_exact (P : Prog) (x : List Bool) {a : Bool} {C : ℕ}
    (h : P.Halts (P.start, x.map P.lift) a C) :
    P.toTM.out x (C + 2) = some a ∧ ∀ s < C + 2, P.toTM.out x s = none := by
  obtain ⟨T, hT, hinit⟩ := P.init_run x
  obtain ⟨⟨i, b, T₁, hpre⟩, ⟨T₂, hfin⟩⟩ := P.halts_run h T hT
  have hpos := h.pos
  refine ⟨?_, ?_⟩
  · simp only [TM.out]
    rw [show C + 2 = 2 + C by ring, TM.run_add, hinit]
    simp only at hfin
    rw [hfin]
    cases a <;> simp [TM.ans, Prog.toTM, answerOf]
  · have hprev : 0 < C + 2 → P.toTM.ans (P.toTM.run (P.toTM.init x) (C + 2 - 1)) = none := by
      intro _
      rw [show C + 2 - 1 = 2 + (C - 1) by omega, TM.run_add, hinit]
      simp only at hpre
      rw [hpre]
      simp [TM.ans, Prog.toTM, answerOf]
    intro m hm
    exact TM.none_before P.toTM P.answering_halts _ hprev m hm

/-- **Exact answer time of a register-program decider.**  A run of cost `c` ending on the tape
`l'` gives the first answer at step `c + 2|l'| + 4` exactly. -/
theorem decider_answer_exact {K : ℕ} (P : RProg K) (j : Fin K) (x : List Bool)
    {l' : List (RC K)} {c : ℕ} (h : Run P (x.map rlift) l' c) :
    (decider P j).toTM.out x (c + (2 * l'.length + 2) + 2) = some (decide (rv l' j ≠ 0)) ∧
      ∀ s < c + (2 * l'.length + 2) + 2, (decider P j).toTM.out x s = none := by
  have hf := compile_first h
  have hh := ProgOn.seq_halts_of_first (compile P).1 (ansProg j) (compile P).2 hf (ans_step j l')
  rw [ans_cost] at hh
  have hl : x.map (decider P j).lift = x.map rlift := by
    show x.map (compile P).1.lift = _
    rw [compile_lift]
  have hh' : (decider P j).Halts ((decider P j).start, x.map (decider P j).lift)
      (decide (rv l' j ≠ 0)) (c + (2 * l'.length + 2)) := by
    rw [hl]; exact hh
  exact toTM_answer_exact _ x hh'

/-! ## A delay loop -/

/-- Equal-length bit lists with equal values are equal. -/
theorem val_inj : ∀ {a b : List Bool}, a.length = b.length → val a = val b → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: a, y :: b, h, hv => by
    simp only [val] at hv
    have hxy : x = y := by
      have h2 := congrArg (· % 2) hv
      simp only at h2
      cases x <;> cases y <;> simp_all <;> omega
    subst hxy
    have : val a = val b := by omega
    rw [val_inj (by simpa using h) this]

/-- A register tape is determined by its length and its register values. -/
theorem tape_eq_of_rv {K : ℕ} {l l' : List (RC K)} (hl : l.length = l'.length)
    (hv : ∀ m, rv l m = rv l' m) : l = l' := by
  have hcol : ∀ m, l.map (fun x => x m) = l'.map (fun x => x m) := fun m =>
    val_inj (by simp [hl]) (hv m)
  apply List.ext_getElem hl
  intro i h1 h2
  funext m
  have := congrArg (fun t => t[i]?) (hcol m)
  simp only [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    Option.map_some, Option.some.injEq] at this
  exact this

/-- The countdown `while r₃ ≠ 0 do r₃ := r₃ − r₂`. -/
def countdown : RProg 24 := .loop 3 (.prim (.sub 3 3 2))

/-- **The countdown runs `k` iterations** when `r₃ = k` and `r₂ = 1`, at cost
`k (4N + 4) + 2N + 2` on a tape of length `N`. -/
theorem run_countdown :
    ∀ (k : ℕ) (l : List (RC 24)), rv l 3 = k → (k ≠ 0 → rv l 2 = 1) →
      ∃ l', Run countdown l l' (k * (4 * l.length + 4) + (2 * l.length + 2)) ∧
        l'.length = l.length ∧ rv l' = Function.update (rv l) 3 0
  | 0, l, h3, _ => by
    refine ⟨l, ?_, rfl, ?_⟩
    · simpa using (Run.stop (P := .prim (.sub 3 3 2)) h3 : Run countdown l l _)
    · funext m
      by_cases hm : m = 3
      · subst hm; rw [Function.update_self, h3]
      · rw [Function.update_of_ne hm]
  | k + 1, l, h3, h2 => by
    have h2' := h2 (by omega)
    set l1 := (Prim.sub (3 : Fin 24) 3 2).apply l with hl1
    have hlen1 : l1.length = l.length := Prim.apply_length_of _ (by simp) l
    have hrv1 : rv l1 = Function.update (rv l) 3 k := by
      rw [hl1, sub_rv, h3, h2']
      congr 1
      have hlt : k + 1 < 2 ^ l.length := h3 ▸ rv_lt l 3
      rw [show ((k + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = ((k : ℕ) : ℤ) by push_cast; ring]
      unfold tc
      rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (show k < 2 ^ l.length by omega))]
      simp
    have h31 : rv l1 3 = k := by rw [hrv1, Function.update_self]
    have h21 : k ≠ 0 → rv l1 2 = 1 := fun _ => by
      rw [hrv1, Function.update_of_ne (by decide)]; exact h2'
    obtain ⟨l', hr, hlen, hrv⟩ := run_countdown k l1 h31 h21
    refine ⟨l', ?_, by rw [hlen, hlen1], ?_⟩
    · have hc : Run (.prim (.sub 3 3 2)) l l1 (2 * l.length + 2) := by
        have := Run.prim (Prim.sub (3 : Fin 24) 3 2) l
        rwa [Prim.cost_of _ (by simp)] at this
      have hit := Run.iter (j := 3) (by rw [h3]; omega) hc hr
      rw [hlen1] at hit
      convert hit using 1
      ring
    · rw [hrv, hrv1, Function.update_idem]

/-- The delay program: `r₂ := 1`, `r₃ := r₁ = 2ⁿ − 1`, count `r₃` down to `0`, then `r₂ := 0`. -/
def delayP : RProg 24 :=
  .seq (.prim (.one 2)) (.seq (.prim (.bit 3 1 1 fun p _ => p)) (.seq countdown (.prim (.sub 2 2 2))))

/-- The cost of the delay on an input of length `n`. -/
def delayCost (n : ℕ) : ℕ := 3 * (2 * n + 2) + ((2 ^ n - 1) * (4 * n + 4) + (2 * n + 2))

theorem two_pow_le_delayCost (n : ℕ) : 2 ^ n ≤ delayCost n := by
  unfold delayCost
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2 : (2 ^ n - 1) * 4 ≤ (2 ^ n - 1) * (4 * n + 4) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- **The delay returns the input tape unchanged** after cost `delayCost n ≥ 2ⁿ`. -/
theorem run_delay (x : List Bool) :
    Run delayP (x.map (rlift (K := 24))) (x.map rlift) (delayCost x.length) := by
  set l0 := x.map (rlift (K := 24)) with hl0
  have hn : l0.length = x.length := List.length_map _
  have r0 := rv_input (K := 24) x
  -- `r₂ := 1`
  set l1 := (Prim.one (2 : Fin 24)).apply l0 with hl1
  have hlen1 : l1.length = x.length := by rw [hl1, Prim.apply_length_of _ (by simp), hn]
  have hrv1 : rv l1 = Function.update (rv l0) 2 (1 % 2 ^ x.length) := by rw [hl1, one_rv, hn]
  have hc1 : Run (.prim (.one 2)) l0 l1 (2 * x.length + 2) := by
    have := Run.prim (Prim.one (2 : Fin 24)) l0
    rwa [Prim.cost_of _ (by simp), hn] at this
  -- `r₃ := r₁`
  set l2 := (Prim.bit (3 : Fin 24) 1 1 fun p _ => p).apply l1 with hl2
  have hlen2 : l2.length = x.length := by rw [hl2, Prim.apply_length_of _ (by simp), hlen1]
  have hrv2 : rv l2 = Function.update (rv l1) 3 (2 ^ x.length - 1) := by
    rw [hl2, bit_rv]
    congr 1
    have : val (l1.map fun y => y 1) = rv l1 1 := rfl
    rw [this, hrv1, Function.update_of_ne (by decide), r0]
    simp
  have hc2 : Run (.prim (.bit 3 1 1 fun p _ => p)) l1 l2 (2 * x.length + 2) := by
    have := Run.prim (Prim.bit (3 : Fin 24) 1 1 fun p _ => p) l1
    rwa [Prim.cost_of _ (by simp), hlen1] at this
  -- the countdown
  have h3 : rv l2 3 = 2 ^ x.length - 1 := by rw [hrv2, Function.update_self]
  have h2 : 2 ^ x.length - 1 ≠ 0 → rv l2 2 = 1 := by
    intro hne
    rw [hrv2, Function.update_of_ne (by decide), hrv1, Function.update_self]
    have : x.length ≠ 0 := by
      intro h0; rw [h0] at hne; simp at hne
    exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow this)
  obtain ⟨l3, hc3, hlen3, hrv3⟩ := run_countdown _ l2 h3 h2
  rw [hlen2] at hc3
  -- `r₂ := 0`
  set l4 := (Prim.sub (2 : Fin 24) 2 2).apply l3 with hl4
  have hlen4 : l4.length = x.length := by
    rw [hl4, Prim.apply_length_of _ (by simp), hlen3, hlen2]
  have hrv4 : rv l4 = Function.update (rv l3) 2 0 := by
    rw [hl4, sub_rv, sub_self]
    rfl
  have hc4 : Run (.prim (.sub 2 2 2)) l3 l4 (2 * x.length + 2) := by
    have := Run.prim (Prim.sub (2 : Fin 24) 2 2) l3
    rwa [Prim.cost_of _ (by simp), hlen3, hlen2] at this
  -- the tape is restored
  have heq : l4 = l0 := by
    apply tape_eq_of_rv (by rw [hlen4, hn])
    intro m
    rw [hrv4, hrv3, hrv2, hrv1]
    by_cases hm2 : m = 2
    · subst hm2; rw [Function.update_self, r0]; simp
    by_cases hm3 : m = 3
    · subst hm3
      rw [Function.update_of_ne (by decide), Function.update_self, r0]; simp
    rw [Function.update_of_ne hm2, Function.update_of_ne hm3, Function.update_of_ne hm3,
      Function.update_of_ne hm2]
  have hrun := Run.seq hc1 (Run.seq hc2 (Run.seq hc3 hc4))
  rw [heq] at hrun
  convert hrun using 1
  unfold delayCost
  ring

/-! ## The machine `W_SAT` -/

/-- The program of `W_SAT`: the delay, then the exhaustive-search decider. -/
def wsatP : RProg 24 := .seq delayP satP

/-- **The machine `W_SAT`** of Conjecture 9.3: a discrete WCC (radius one, finite alphabet,
quiescent blank), the real-time simulation of the compiled decider of `wsatP`. -/
def W_SAT : WCC := (decider wsatP 9).toTM.toWCC

/-- The time bound of `W_SAT`: the delay plus the exhaustive search. -/
def Twsat (n : ℕ) : ℕ := delayCost n + Tsat n

/-- **Answer time of `W_SAT`.**  On every input `x`, the first answer `b` of `W_SAT` is the
membership of `x` in `SAT_dense`.  It appears at a step `s₀` with `2^|x| ≤ s₀ ≤ Twsat |x|`, and
no answer appears before. -/
theorem W_SAT_answer (x : List Bool) :
    ∃ s₀ b, (b = true ↔ x ∈ SATV.SAT_dense) ∧ 2 ^ x.length ≤ s₀ ∧ s₀ ≤ Twsat x.length ∧
      W_SAT.out x s₀ = some b ∧ ∀ s < s₀, W_SAT.out x s = none := by
  obtain ⟨l', c, hr, -, hiff, hc⟩ := run_sat x
  have hrun : Run wsatP (x.map rlift) l' (delayCost x.length + c) :=
    Run.seq (run_delay x) hr
  obtain ⟨hans, hnone⟩ := decider_answer_exact wsatP 9 x hrun
  have hout : W_SAT.out x = (decider wsatP 9).toTM.out x := TM.toWCC_out _ x
  refine ⟨delayCost x.length + c + (2 * l'.length + 2) + 2, decide (rv l' 9 ≠ 0),
    by rw [decide_eq_true_iff]; exact hiff, ?_, ?_, by rw [hout, hans], ?_⟩
  · have := two_pow_le_delayCost x.length
    omega
  · unfold Twsat
    omega
  · intro s hs
    rw [hout]
    exact hnone s hs

/-- `W_SAT` decides `SAT_dense` within `Twsat`. -/
theorem W_SAT_decides : W_SAT.Decides SATV.SAT_dense Twsat := by
  intro x
  obtain ⟨s₀, b, hb, -, hle, hans, hnone⟩ := W_SAT_answer x
  exact ⟨b, ⟨s₀, hle, hans, hnone⟩, hb⟩

/-- `A` accepts `x` at step `s`: its first answer on `x` is `true` and appears at step `s`.  The
run up to step `s` is the accepting trajectory, of length `s`. -/
def AcceptsAt (A : WCC) (x : List Bool) (s : ℕ) : Prop :=
  A.out x s = some true ∧ ∀ s' < s, A.out x s' = none

/-- **Every accepting trajectory of `W_SAT` is long**: on an input of length `n` it has length at
least `2ⁿ`. -/
theorem W_SAT_accepting_long (x : List Bool) (s : ℕ) (h : AcceptsAt W_SAT x s) :
    2 ^ x.length ≤ s := by
  obtain ⟨s₀, b, -, hlo, -, hans, hnone⟩ := W_SAT_answer x
  rcases lt_trichotomy s s₀ with hs | hs | hs
  · have h1 := h.1
    rw [hnone s hs] at h1; exact absurd h1 (by simp)
  · omega
  · rw [h.2 s₀ hs] at hans; exact absurd hans (by simp)

/-- `W_SAT` accepts exactly the members of `SAT_dense`, each at one step. -/
theorem W_SAT_accepts_iff (x : List Bool) : (∃ s, AcceptsAt W_SAT x s) ↔ x ∈ SATV.SAT_dense := by
  obtain ⟨s₀, b, hb, -, -, hans, hnone⟩ := W_SAT_answer x
  constructor
  · rintro ⟨s, hs1, hs2⟩
    rcases lt_trichotomy s s₀ with hs | hs | hs
    · rw [hnone s hs] at hs1; exact absurd hs1 (by simp)
    · subst hs; rw [hans] at hs1; exact hb.1 (Option.some.inj hs1)
    · rw [hs2 s₀ hs] at hans; exact absurd hans (by simp)
  · intro hx
    exact ⟨s₀, by rw [hans, hb.2 hx], hnone⟩

/-- **Satisfiable inputs at every length `3k`**, `k ≥ 1`: one clause containing every positive
literal. -/
theorem mem_SAT_dense_at_length (k : ℕ) (hk : 1 ≤ k) :
    ∃ x : List Bool, x.length = 3 * k ∧ x ∈ SATV.SAT_dense := by
  refine ⟨SATV.mat k 1 (fun _ _ => true) (fun _ _ => false), by
    rw [SATV.length_mat]; ring, List.replicate k true, ?_, ?_⟩
  · rw [List.length_replicate, SATV.length_mat]
    nlinarith
  · rw [SATV.chk_mat _ k hk (List.length_replicate ..)]
    simp only [decide_eq_true_eq]
    intro c _
    refine ⟨0, hk, ?_⟩
    rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]
    rfl

/-! ## Conjecture 9.3 as published -/

/-- **Conjecture 9.3 of Part I, first sentence, as published**, for the language `L` of `L_SAT`:
a fixed WCC machine (here required, in addition, to decide `L`) and constants `c, k > 0` such that
for infinitely many lengths `n` every accepting trajectory on an input of length `n` has length at
least `exp(c nᵏ)`.  Quantifying over all inputs of length `n` covers the 3-SAT instances among
them. -/
def PublishedConj93 (L : Set (List Bool)) : Prop :=
  ∃ (A : WCC) (T : ℕ → ℕ), A.Decides L T ∧ ∃ c k : ℝ, 0 < c ∧ 0 < k ∧
    ∀ N : ℕ, ∃ n ≥ N, ∀ x : List Bool, x.length = n → ∀ s : ℕ, AcceptsAt A x s →
      Real.exp (c * (n : ℝ) ^ k) ≤ s

/-- **The first sentence of Conjecture 9.3 holds** for dense SAT, with `c = log 2`, `k = 1` and
every length `n`. -/
theorem published_conj93 : PublishedConj93 SATV.SAT_dense := by
  refine ⟨W_SAT, Twsat, W_SAT_decides, Real.log 2, 1, Real.log_pos (by norm_num), one_pos,
    fun N => ⟨N, le_rfl, fun x hx s hs => ?_⟩⟩
  have h := W_SAT_accepting_long x s hs
  rw [hx] at h
  rw [Real.rpow_one, mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  exact_mod_cast h

/-- **The bound is not vacuous.**  For every `N` there is a length `n ≥ N` at which `W_SAT`
accepts some input, and every accepting trajectory at that length has length at least
`exp(n log 2)`. -/
theorem published_conj93_witnessed (N : ℕ) :
    ∃ n ≥ N, (∃ x : List Bool, x.length = n ∧ ∃ s, AcceptsAt W_SAT x s) ∧
      ∀ x : List Bool, x.length = n → ∀ s : ℕ, AcceptsAt W_SAT x s →
        Real.exp (Real.log 2 * (n : ℝ) ^ (1 : ℝ)) ≤ s := by
  obtain ⟨x, hx, hmem⟩ := mem_SAT_dense_at_length (N + 1) (by omega)
  refine ⟨3 * (N + 1), by omega, ⟨x, hx, (W_SAT_accepts_iff x).2 hmem⟩, fun z hz s hs => ?_⟩
  have h := W_SAT_accepting_long z s hs
  rw [hz] at h
  rw [Real.rpow_one, mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  exact_mod_cast h

/-- **The asserted equivalence** ("Equivalently, `L_SAT` is not decidable in polynomial time by
any WCC machine") holds iff `P_TM ≠ NP_TM`: the first sentence is a theorem, and the second
sentence is `WCCDepth SAT_dense`. -/
theorem published_conj93_equivalence_iff :
    (PublishedConj93 SATV.SAT_dense ↔ WCCDepth SATV.SAT_dense) ↔ P_TM ≠ NP_TM := by
  rw [← DepthBarrier.wccDepth_SAT_iff]
  exact ⟨fun h => h.1 published_conj93, fun h => ⟨fun _ => h, fun _ => published_conj93⟩⟩

/-- The second sentence of Conjecture 9.3 is exactly `P_TM ≠ NP_TM`. -/
theorem published_conj93_second_iff : WCCDepth SATV.SAT_dense ↔ P_TM ≠ NP_TM :=
  DepthBarrier.wccDepth_SAT_iff

end PVNP.PublishedWCCDepth
