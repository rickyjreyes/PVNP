# Refutations of published results: statements, hypotheses, counterexamples (30 November 2026)

Source texts: the published PDFs.

| Part | Record | PDF created | Pages |
|---|---|---|---|
| I | Zenodo 17743607 | 27 November 2025 | 119 |
| III | Zenodo 17783074 | 1 December 2025 | 18 |

Quotations are transcribed from those PDFs; only line breaks and typesetting are normalized. The
manuscripts are not modified.

For each result:
1. the published statement, with every hypothesis it uses and the context it relies on;
2. the Lean statement (namespaces `PVNP.Published.PsiSat`, `PVNP.Discrete.Published` and
   `PVNP.Published.PartIII`);
3. the explicit counterexample;
4. a check of every published hypothesis against the counterexample;
5. the deduction that gives the contradiction;
6. the modelling choices and what is not covered.

Every Lean declaration below depends only on `propext`, `Classical.choice` and `Quot.sound` (or a
subset). The receipt is in `published-papers-ledger.md` §4.

---

## R1. Part I, Theorem 5.3 (ψ-SAT Completeness)

**Published text (§5.3–5.4).** "Let F be a CNF formula with variables x₁, …, xₙ and clauses
C₁, …, Cₘ. Each variable x_k is assigned a region R_k ⊂ Λ. Boolean values are encoded by phase:
x_k = 1 ⟺ arg(ψ|R_k) = 0, x_k = 0 ⟺ arg(ψ|R_k) = π. For each clause C_j = (ℓ_{j1} ∨ ℓ_{j2} ∨ ℓ_{j3})
define V_j = Σ_{k=1}^{3} w_{jk}(1 − s(ℓ_{jk})), where s(ℓ) = (1 + cos(arg(ψ_{var(ℓ)}) − ϕ(ℓ)))/2 if ℓ is
a positive literal, s(ℓ) = (1 − cos(arg(ψ_{var(ℓ)}) − ϕ(ℓ)))/2 if ℓ is a negated literal, and ϕ(ℓ) = 0
for positive literals, ϕ(ℓ) = π for negated literals. Define the logic functional
E_logic[ψ] = Σ_{j=1}^{m} V_j."

"**Theorem 5.3 (ψ-SAT Completeness).** For any CNF formula F, the following statements are
equivalent: 1. F is satisfiable. 2. There exists a configuration ψ such that E_logic[ψ] = 0. 3. There
exists a stationary point ψ of E[ψ] with E_logic[ψ] = 0."

Context (§5.1): "Let Λ ⊂ ℤ^d be a finite lattice with d = 2 or d = 3. A WCC configuration is a field
ψ : Λ → ℂ."

**Hypotheses.**
- (h1) F is a CNF formula whose clauses are written with three literals.
- (h2) Each variable x_k has a region R_k ⊂ Λ, with Λ ⊂ ℤ^d finite, d ∈ {2, 3}.
- (h3) A configuration is a field ψ : Λ → ℂ. E_logic depends on ψ only through the region phases
  θ_k = arg(ψ|R_k).
- (h4) The weights w_{jk} are given. No condition on them is stated; the result below holds for all
  real weights.

**Lean statement.**
```
def cl (s₀ s₁ s₂ : Bool) : Clause3 := ![⟨0, s₀⟩, ⟨1, s₁⟩, ⟨2, s₂⟩]
def F8 : CNF3 := [cl true true true, cl true true false, …, cl false false false]   -- 8 clauses
noncomputable def sPub (θ : ℕ → ℝ) (l : Lit) : ℝ :=
  if l.pos then (1 + Real.cos (θ l.v - phiPub l)) / 2 else (1 - Real.cos (θ l.v - phiPub l)) / 2
noncomputable def VPub (w : Fin 3 → ℝ) (θ : ℕ → ℝ) (c : Clause3) : ℝ := ∑ k, w k * (1 - sPub θ (c k))
noncomputable def ElogicPub (w : Clause3 → Fin 3 → ℝ) (θ : ℕ → ℝ) (F : CNF3) : ℝ :=
  (F.map fun c => VPub (w c) θ c).sum
theorem sPub_neg (θ : ℕ → ℝ) (v : ℕ) : sPub θ ⟨v, false⟩ = sPub θ ⟨v, true⟩
theorem ElogicPub_zero (w : Clause3 → Fin 3 → ℝ) (F : CNF3) : ElogicPub w (fun _ => 0) F = 0
theorem F8_not_sat : ¬ Sat F8
theorem published_thm53_false_distinct :
    ¬ Sat F8 ∧ ∀ w : Clause3 → Fin 3 → ℝ, ElogicPub w (fun _ => 0) F8 = 0
```
Here `phiPub l = 0` for positive literals and `π` for negated ones, as printed. `Sat F` is
`∃ a : ℕ → Bool, ∀ c ∈ F, clauseVal a c = true`.

**Counterexample.**
- F8 = ⋀ over (s₀, s₁, s₂) ∈ {+, −}³ of (x₀^{s₀} ∨ x₁^{s₁} ∨ x₂^{s₂}): the eight clauses on three
  distinct variables.
- Any finite Λ ⊂ ℤ² with three disjoint nonempty regions R₀, R₁, R₂, for example Λ = {0, …, 2}² with
  R_k = {(k, 0)}.
- The field ψ ≡ 1 on Λ, and any weights.

**Hypothesis check.**
- (h1) F8 is a CNF formula, and each clause has exactly three literals on distinct variables.
- (h2) The regions R_k exist as above, with d = 2.
- (h3) ψ ≡ 1 is a field Λ → ℂ. It is constant and nonzero on each region, so arg(ψ|R_k) = 0 is well
  defined and θ ≡ 0.
- (h4) The result holds for every choice of weights.

**Deduction.**
- cos(θ − π) = −cos θ, so the printed negated score is s(¬x) = (1 − cos(θ − π))/2 = (1 + cos θ)/2 =
  s(x) (`sPub_neg`).
- At θ ≡ 0 every score is 1 (`sPub_zero`), so every V_j = Σ_k w_{jk}·0 = 0 and E_logic[ψ] = 0
  (`ElogicPub_zero`). Statement 2 holds for F8.
- F8 is unsatisfiable (`F8_not_sat`): an assignment a falsifies the clause with signs
  (¬a(x₀), ¬a(x₁), ¬a(x₂)). Statement 1 fails.
- So 2 ⇒ 1 fails, and Theorem 5.3 is false.

**Notes.**
- The function `ElogicPub_zero` holds for every formula, so the defect does not depend on F8.
- Statement 3 also holds for F8, which breaks 3 ⇒ 1 as well. ψ ≡ 1 has ∇ψ = 0 and Δψ = 0, so the
  geometric terms of E vanish and, with E_logic = 0, E attains its minimum there. This step is not
  formalized, because §5.1 leaves V_F unspecified.
- The revised repository source replaces the printed encoding with the sign η_ℓ cos θ and the
  product V_j = ∏_k(1 − s(ℓ_{jk})). For that different definition, `PartIPsiSat.psi_sat_completeness`
  proves 1 ⟺ 2.

---

## R2. Part I, Lemma M.10 (Curvature lower bound for locked expander SAT)

**Published text (App. M.6).** "**Lemma M.10.** There exist constants β > 0 and n₀ ∈ ℕ such that for
all n ≥ n₀ the following holds. Consider any WCC machine M that, on input (F_n, α), decides whether α
satisfies F_n in time polynomial in n (under the discrete WCC model), and assume that M is realized by
a WCT evolution ψ^t_{F_n,α} obeying the standard WCT rails (finite propagation, finite precision,
locality). Then for every polynomial bound p(n) there exists some satisfying or non-satisfying
assignment α and some time t along the computation on (F_n, α) such that
E_WCT[ψ^t_{F_n,α}] > p(n). (18)"

Context:
- App. M.6: "a fixed locked expander family of 3-SAT instances {F_n}_{n≥1} as constructed earlier
  (each F_n has size Θ(n), …)".
- Def. M.9: "E_WCT is the WCT curvature energy functional".
- App. M.1: "Θ[ψ] is the WCT curvature operator (e.g. discrete Laplacian divided by g(ψ))".
- App. M.2 (14): "Φ(ψ) := Σ_{y∈Λ_n} (|∇ψ(y)|² + |Θ[ψ](y)|²) ΔV".
- §5.1: Θ[ψ] = −Δψ/(ψ + εe^{−α|ψ|²}).
- Def. M.3 (discrete WCC machine): finite Λ_n ⊂ ℤ^d with |Λ_n| ≤ p(n), a finite state set S,
  radius r, local rule U : S^{N_r} → S, enc and dec.
- App. M.1: the encoding of bit strings is injective.

**Hypotheses.**
- (h1) n ≥ n₀, for the constants β, n₀ the lemma asserts.
- (h2) M is a discrete WCC machine (Def. M.3).
- (h3) On input (F_n, α), M decides whether α satisfies F_n within time polynomial in n.
- (h4) M is realized by an evolution ψ^t obeying finite propagation, finite precision and locality.
- (h5) {F_n} is the fixed family, with size(F_n) = Θ(n).

**Lean statement.**
```
noncomputable def theta (ε α : ℝ) (ψ : ℤ → ℂ) (y : ℤ) : ℂ :=
  -(ψ (y - 1) - 2 * ψ y + ψ (y + 1)) / (ψ y + ((ε * Real.exp (-α * ‖ψ y‖ ^ 2) : ℝ) : ℂ))
noncomputable def Phi (ε α : ℝ) (ψ : ℤ → ℂ) (a b : ℤ) : ℝ :=
  ∑ y ∈ Finset.Icc a b, (‖ψ (y + 1) - ψ y‖ ^ 2 + ‖theta ε α ψ y‖ ^ 2)
noncomputable def runPhi (ε α : ℝ) (emb : A.S → ℝ) (T : ℕ) (x : List Bool) (t : ℕ) : ℝ :=
  Phi ε α (realize A emb (A.run (A.init x) t)) (-(T : ℤ) - 1) ((x.length : ℤ) + T + 1)
def LemmaM10 (ε α : ℝ) (fam : ℕ → List Bool) : Prop :=
  ∀ (A : WCC) (T : Polynomial ℕ), A.Decides SATV.V_SAT (fun m => T.eval m) →
    ∀ emb : A.S → ℝ, Function.Injective emb →
      ∀ p : Polynomial ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ a : List Bool, a.length = n ∧
        ∃ t ≤ T.eval (pair (fam n) a).length,
          ((p.eval n : ℕ) : ℝ) < runPhi A ε α emb (T.eval (pair (fam n) a).length) (pair (fam n) a) t
theorem not_lemmaM10 {ε α : ℝ} (hε : 0 < ε) (hα : 0 ≤ α) (fam : ℕ → List Bool)
    (s : Polynomial ℕ) (hs : ∀ n, (fam n).length ≤ s.eval n) : ¬ LemmaM10 ε α fam
```
- The published statement has the form ∃ n₀, ∀ n ≥ n₀, ∀ M, ∀ p, ∃ α, t. `LemmaM10` is the weaker
  form ∀ M, ∀ p, ∃ n₀, ∀ n ≥ n₀, ∃ α, t, which the published form implies. So `¬ LemmaM10` refutes
  the published statement.
- `fam n` is the input encoding of F_n.
- `V_SAT` is the assignment-checking language of `SATVerifier`: pairs (x, w) such that w satisfies
  the formula encoded by x. Its membership in `P_TM` is `SATV.V_SAT_mem_P_TM`.

**Counterexample.**
- M is a discrete WCC that decides `V_SAT` in polynomial time T. It exists because `V_SAT ∈ P_TM`
  and `P_WCC = P_TM` (`P_WCC_eq_P_TM`).
- The realization is `stdEmb`: the k-th cell symbol has amplitude k ∈ {0, …, |S| − 1}.
- Λ_n is the window [−T(N) − 1, N + T(N) + 1] for input length N.
- The bound is q(n) = ⌈c_A⌉(N(n) + 2T(N(n)) + 3), where N(n) = 2s(n) + 1 + n bounds the input length,
  c_A = (2K)² + (4K/(εe^{−αK²}))², and K = |S|.

**Hypothesis check.**
- (h1) The construction works for every n, so for every n ≥ n₀ and every β, n₀.
- (h2) M is a finite-state radius-1 machine on ℤ¹: Def. M.3 with d = 1 and r = 1. The window has
  |Λ_n| = N + 2T(N) + 3, a polynomial. The input cells are the encoding and the accepting or
  rejecting cells are the decoding.
- (h3) M decides `V_SAT` on every input, in particular on pair(F_n, α), within T(N) steps. Here
  N ≤ N(n) is polynomial in n.
- (h4) Finite precision: `stdEmb` takes finitely many values and is injective (`stdEmb_injective`).
  Locality: the update is a radius-1 rule. Finite propagation: a run of t steps stays blank outside
  [−t, N + t] (`WCC.run_blank_outside`), so Λ_n contains the whole computation.
- (h5) A family of size Θ(n) has a polynomial-length encoding, which gives `hs`. The theorem holds
  for every polynomial-size family, the locked expander family included.

**Deduction.**
- Every amplitude has modulus at most K and nonnegative real part. So the regularizer
  ψ + εe^{−α|ψ|²} has modulus at least εe^{−αK²}, |Δψ| ≤ 4K and |∇ψ| ≤ 2K. Each site therefore
  contributes at most c_A (`site_le`), and Φ ≤ |Λ_n|·c_A (`Phi_le`, `runPhi_le`).
- At every assignment α of length n and every time t, E_WCT[ψ^t] ≤ (N + 2T(N) + 3)c_A ≤ q(n). Here
  T(N) ≤ T(N(n)) by monotonicity (`eval_mono_nat`).
- Take p = q in (18). Then (18) demands some α, t with E_WCT > q(n), which is impossible.

**Notes.**
- E_WCT is formalized as the functional (14) with the §5.1 operator, the 1-D Laplacian and ΔV = 1.
  M.10 lists only three rails, and the "U derived from L_WCT" of App. M.1 is not specified anywhere
  in the paper, so the counterexample needs no Lagrangian.
- If E_WCT also carried a site potential bounded on the realization's finitely many values, the
  bound would stay polynomial. That extension is not in the Lean statement.
- For d = 2 or 3 (§5.1), the 1-D chain sits on a line of ℤ^d. The extra difference terms are
  bounded in the same way, but this is not formalized.

**Theorem M.11, Step 2.**
- Published: "Suppose, for contradiction, that L⋆ ∈ P_WCC under physical curvature rails …".
- Its contradiction comes from Lemma M.10, which is false.
- Moreover, `thmM11_step2_fails` shows that every language of `P_TM` lies in `PcurvPub`: polynomial
  time with a polynomial curvature bound K(|x|), as in Def. M.1. This includes L⋆ for every
  polynomial-time family. So L⋆ ∉ P_WCC fails for the polynomial rail of Def. M.1.
- For the pure-power rail E_WCT ≤ |x|^k of Def. M.9, a rescaled realization would be needed. That is
  not formalized.

---

## R3. Part III, Lemma 2.2 (Distinguishability Requires Curvature)

**Published text (§2.1).**
- "A logical state b ∈ {0, 1} must be represented by a physical field configuration
  ψ_b : Ω ⊂ ℝ³ → ℂ. For two symbols to be reliably distinguishable, the corresponding physical states
  must satisfy ‖ψ₀ − ψ₁‖_{H¹(Ω)} > 0."
- "**Definition 2.1.** … ΔC_Θ(ψ₀, ψ₁) := C_Θ(ψ₁ − ψ₀) = ∫_Ω |Δ(ψ₁ − ψ₀)/((ψ₁ − ψ₀) + ϵ)|² dx."
- "**Lemma 2.2.** If two logical symbols 0 and 1 are encoded in physically distinct states, then
  ΔC_Θ(ψ₀, ψ₁) > 0."
- The proof claims: "If ψ₀ ≠ ψ₁ in H¹(Ω), then Δ(ψ₁ − ψ₀) is not identically zero."

**Hypotheses.**
- (h1) ψ₀, ψ₁ : Ω ⊂ ℝ³ → ℂ.
- (h2) ‖ψ₀ − ψ₁‖_{H¹(Ω)} > 0.
- (h3) ε > 0, with C_Θ as in Definition 2.1.

**Lean statement.**
```
noncomputable def costIII (μ : Measure E) (ε : ℝ) (ψ : E → ℂ) : ENNReal :=
  ∫⁻ x, ENNReal.ofReal (‖laplacian ψ x / (ψ x + ε)‖ ^ 2) ∂μ
theorem published_lemma22_false (μ : Measure E) (ε : ℝ) :
    (∀ x : E, (fun _ : E => (1 : ℂ)) x ≠ (fun _ : E => (0 : ℂ)) x) ∧
      costIII μ ε ((fun _ : E => (1 : ℂ)) - fun _ : E => (0 : ℂ)) = 0
theorem published_lemma22_hyp (μ : Measure E) (hμ : μ Set.univ ≠ 0) :
    ∫⁻ x, ENNReal.ofReal (‖(fun _ : E => (1 : ℂ)) x - (fun _ : E => (0 : ℂ)) x‖ ^ 2) ∂μ ≠ 0
```
Here E is any finite-dimensional real inner product space, `EuclideanSpace ℝ (Fin 3)` included, and μ
is any measure. `laplacian` is Mathlib's Laplacian.

**Counterexample.** Ω is a bounded domain of positive volume, for example the unit cube, with
ψ₀ ≡ 0 and ψ₁ ≡ 1.

**Hypothesis check.**
- (h1) Both are fields Ω → ℂ.
- (h2) ‖ψ₁ − ψ₀‖²_{L²(Ω)} = vol(Ω) > 0 (`published_lemma22_hyp`, with μ the Lebesgue measure on Ω).
  The gradient of a constant vanishes, so ‖ψ₁ − ψ₀‖_{H¹(Ω)} = vol(Ω)^{1/2} > 0. The two fields also
  differ at every point.
- (h3) The result holds for every ε.

**Deduction.** Δ(ψ₁ − ψ₀) = Δ1 = 0, so the integrand is |0/(1 + ε)|² = 0 everywhere and
ΔC_Θ(ψ₀, ψ₁) = 0 (`costIII_const`). This contradicts ΔC_Θ > 0. The proof's claimed step fails because
the difference of two distinct states can be harmonic.

---

## R4. Part III, Proposition 2.3 (Bit Storage Requires Linear Curvature)

**Published text (§2.2).**
- "Let a witness string w = (b₁, …, bₙ) ∈ {0, 1}ⁿ be physically encoded as a set of spatially
  separated field regions ψ_w = ψ_{b₁} ⊕ ··· ⊕ ψ_{bₙ}. Distinct memory locations require distinct
  spatial regions; therefore the curvature of the full configuration is at least the sum of the
  curvature cost of the individual distinctions: C_Θ(ψ_w) ≥ Σ_{i=1}^{n} ΔC_Θ(ψ₀, ψ₁) ≍ n·c₀, for some
  fixed c₀ > 0 determined by the physical representation of a bit."
- "**Proposition 2.3.** Every physically encoded n-bit configuration satisfies C_Θ(ψ_w) ≥ c₀ n."

**Hypotheses.**
- (h1) w ∈ {0, 1}ⁿ, n ≥ 1.
- (h2) The encoding is ψ_w = ψ_{b₁} ⊕ ··· ⊕ ψ_{bₙ} on spatially separated regions, one region per
  bit, with distinguishable bit fields ψ₀, ψ₁ (§2.1).
- (h3) c₀ > 0 is "determined by the physical representation of a bit". The claim is that for this
  representation some c₀ > 0 works for every n and w.

**Lean statement.**
```
def sumEnc (n : ℕ) (w : Fin n → Bool) : Fin n → E → ℂ := fun i _ => if w i then 1 else 0
noncomputable def costSum (μ : Measure E) (ε : ℝ) {n : ℕ} (ψ : Fin n → E → ℂ) : ENNReal :=
  ∑ i, costIII μ ε (ψ i)
theorem published_prop23_false_sum [Nonempty E] (μ : Measure E) (ε : ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (sumEnc (E := E) n) ∧
      ∀ w, costSum μ ε (sumEnc n w) < ENNReal.ofReal (c₀ * n)
```
`costSum` defines the cost of a configuration on n separated regions as the sum of the regions'
costs. C_Θ is the integral of a local density, so on a disjoint union of regions it is the sum of the
regional integrals.

**Counterexample.** The bit representation is that of R3, ψ₀ ≡ 0 and ψ₁ ≡ 1. The encoding ψ_w places
ψ_{b_i} on the i-th region.

**Hypothesis check.**
- (h1) Every n ≥ 1 and every w is covered.
- (h2) The encoding is exactly the published direct sum on n separated regions. The bit fields are
  distinguishable (R3). Distinct strings give distinct configurations (`sumEnc_injective`).
- (h3) For this bit representation the proposition needs some c₀ > 0. The theorem refutes every
  c₀ > 0.

**Deduction.** Each region carries a constant field, so its cost is 0, and C_Θ(ψ_w) = 0
(`costSum_sumEnc`). This is below c₀ n for every c₀ > 0 and n ≥ 1, so the proposition fails. The
displayed lower bound C_Θ(ψ_w) ≥ Σ ΔC_Θ(ψ₀, ψ₁) gives only 0 here, because ΔC_Θ(ψ₀, ψ₁) = 0 (R3).

**Single-field variant.** `published_prop23_false` gives the same conclusion for the encoding of w as
one constant field on one domain, equal to the index of w, which is injective. It covers readers who
take "physically encoded" to mean one field on one domain.

---

## R5. Part III, Theorem 5.2 (The Geometric Lower Bound)

**Published text (§4–5).**
- "**Definition 4.1.** For a configuration ψ ∈ H¹(Ω), the curvature energy is defined as:
  C_Θ(ψ) = ∫_Ω |∇²ψ/(ψ + ϵ)|² dx."
- "**Lemma 5.1.** To embed the logical structure of F_n into a continuous field ψ ∈ ℝ³, distinct
  logical variable clusters must be separated by physical domain walls to prevent phase collapse."
- "**Theorem 5.2.** For the Locked Expander family F_n, any physically valid configuration ψ*
  representing a satisfying assignment satisfies: C_Θ(ψ*) ≥ 2^{Ω(n)}."

**Hypotheses.**
- (h1) F_n belongs to the Locked Expander family and has a satisfying assignment a (otherwise the
  claim is vacuous).
- (h2) ψ* is a configuration in H¹(Ω) on a domain Ω ⊂ ℝ³ (Definition 4.1).
- (h3) ψ* represents a. The paper's notion of a physically encoded witness is §2.2's, with the
  distinguishability criterion of §2.1.
- "Physically valid" is not defined in Part III. Lemma 5.1's walls are an asserted property, not a
  hypothesis of Theorem 5.2.

**Lean statement.**
```
theorem published_thm52_false_sum [Nonempty E] (μ : Measure E) (ε : ℝ) {c γ : ℝ} (hc : 0 < c)
    (n : ℕ) :
    Function.Injective (sumEnc (E := E) n) ∧
      ∀ w, costSum μ ε (sumEnc n w) < ENNReal.ofReal (c * Real.rpow 2 (γ * n))
theorem published_thm52_false [Nonempty E] (μ : Measure E) (ε : ℝ) {c γ : ℝ} (hc : 0 < c) (n : ℕ) :
    Function.Injective (constEnc (E := E) n) ∧
      ∀ w, costIII μ ε (constEnc n w) < ENNReal.ofReal (c * Real.rpow 2 (γ * n))
```

**Counterexamples.** For any F_n and any satisfying assignment a:
- (i) the §2.2 encoding of a, `sumEnc`;
- (ii) the single constant field on a connected bounded domain Ω equal to the index of a, `constEnc`.

**Hypothesis check.**
- (h1) Both work for every formula and every assignment, so in particular for every satisfying
  assignment of every Locked Expander instance.
- (h2) On a bounded Ω, constants lie in H¹(Ω) with zero gradient. In (ii) the domain is connected and
  the field is continuous, even smooth.
- (h3) Both encodings are injective (`sumEnc_injective`, `constEnc_injective`), so ψ* determines a.
  The bit fields are distinguishable (R3).

**Deduction.** In both cases C_Θ(ψ*) = 0 < c·2^{γn} for every c, γ > 0, so no bound
C_Θ(ψ*) ≥ 2^{Ω(n)} holds. The proof's step 1 concerns the whole solution space ("shattered into
exponentially many isolated clusters"). A single witness configuration encodes one assignment, n
bits, and need not embed the other clusters.

**Not covered.** A reading of "physically valid" that requires domain walls between variable regions
inside one connected field is not formalized. With walls of fixed width and cross-section, each wall
contributes a bounded cost, so the total would be O(n), not 2^{Ω(n)}. That construction is not in
Lean.
