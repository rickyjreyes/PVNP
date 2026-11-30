import PVNP.PartIPsiSat

/-!
# Published Part I, §5.3–5.4: the ψ-SAT encoding as printed

Source: Part I as published (Zenodo record 17743607, PDF of 27 November 2025), §5.3–5.4.

The published encoding sets `x_k = 1 ⟺ arg ψ|_{R_k} = 0` and `x_k = 0 ⟺ arg ψ|_{R_k} = π`. For a clause
`C_j = (ℓ_{j1} ∨ ℓ_{j2} ∨ ℓ_{j3})` it defines `V_j = Σ_k w_{jk} (1 − s(ℓ_{jk}))`, with
* `s(ℓ) = (1 + cos(arg ψ_{var(ℓ)} − φ(ℓ)))/2` for a positive literal,
* `s(ℓ) = (1 − cos(arg ψ_{var(ℓ)} − φ(ℓ)))/2` for a negated literal,
* `φ(ℓ) = 0` for positive and `φ(ℓ) = π` for negated literals,

and `E_logic = Σ_j V_j`. Theorem 5.3 claims: `F` is satisfiable ⟺ some `ψ` has `E_logic[ψ] = 0` ⟺
some stationary `ψ` has `E_logic[ψ] = 0`.

As printed, the negated score applies the inversion twice. Since `cos(θ − π) = −cos θ`,
`s(¬x) = (1 + cos θ)/2 = s(x)` (`sPub_neg`). So the field with all phases `0` makes every score `1`
and every penalty `0`, for every formula and all weights (`ElogicPub_zero`). An unsatisfiable formula
therefore has `E_logic = 0`, and **Theorem 5.3 is false as published** (`published_thm53_false`).

The revised repository source and `PartIPsiSat` use a corrected encoding: the sign `η_ℓ cos θ` and the
product `V_j = ∏_k (1 − s(ℓ_{jk}))`. For that encoding, `PartIPsiSat.psi_sat_completeness` proves the
equivalence. The correction is a different definition. It does not verify the published one.
-/

namespace PVNP.Published.PsiSat

open PVNP.PartIPsiSat

/-- The published phase offset `φ(ℓ)`: `0` for positive and `π` for negated literals. -/
noncomputable def phiPub (l : Lit) : ℝ := if l.pos then 0 else Real.pi

/-- The published truth score of a literal (§5.3), as printed. -/
noncomputable def sPub (θ : ℕ → ℝ) (l : Lit) : ℝ :=
  if l.pos then (1 + Real.cos (θ l.v - phiPub l)) / 2 else (1 - Real.cos (θ l.v - phiPub l)) / 2

/-- The published clause penalty `V_j = Σ_k w_{jk} (1 − s(ℓ_{jk}))`. -/
noncomputable def VPub (w : Fin 3 → ℝ) (θ : ℕ → ℝ) (c : Clause3) : ℝ :=
  ∑ k, w k * (1 - sPub θ (c k))

/-- The published logic functional `E_logic = Σ_j V_j`, with clause weights `w c`. -/
noncomputable def ElogicPub (w : Clause3 → Fin 3 → ℝ) (θ : ℕ → ℝ) (F : CNF3) : ℝ :=
  (F.map fun c => VPub (w c) θ c).sum

/-- **The printed negated score equals the positive one.** -/
theorem sPub_neg (θ : ℕ → ℝ) (v : ℕ) : sPub θ ⟨v, false⟩ = sPub θ ⟨v, true⟩ := by
  simp only [sPub, phiPub, Bool.false_eq_true, if_false, if_true, sub_zero, Real.cos_sub_pi]
  ring

/-- With all phases `0`, every published score is `1`. -/
theorem sPub_zero (l : Lit) : sPub (fun _ => 0) l = 1 := by
  cases hl : l.pos <;> simp [sPub, phiPub, hl, Real.cos_neg, Real.cos_pi]

/-- **With all phases `0` the published logic functional vanishes, for every formula and all
weights.** -/
theorem ElogicPub_zero (w : Clause3 → Fin 3 → ℝ) (F : CNF3) : ElogicPub w (fun _ => 0) F = 0 := by
  unfold ElogicPub
  have h : (fun c => VPub (w c) (fun _ => 0) c) = fun _ => (0 : ℝ) := by
    funext c
    simp [VPub, sPub_zero]
  rw [h]
  simp

/-- The unsatisfiable formula `(x₀ ∨ x₀ ∨ x₀) ∧ (¬x₀ ∨ ¬x₀ ∨ ¬x₀)`. -/
def Funsat : CNF3 := [fun _ => ⟨0, true⟩, fun _ => ⟨0, false⟩]

theorem Funsat_not_sat : ¬ Sat Funsat := by
  rintro ⟨a, ha⟩
  have h1 := ha _ (List.mem_cons_self ..)
  have h2 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [clauseVal, litVal, if_true, Bool.false_eq_true, if_false, Bool.or_self] at h1 h2
  rw [h1] at h2
  exact absurd h2 (by decide)

/-- **Published Theorem 5.3 is false as printed.** An unsatisfiable formula has a phase field, all
phases `0` (the field `ψ ≡ 1`), with published `E_logic = 0` for every choice of weights. So
"`F` satisfiable ⟺ `∃ ψ, E_logic[ψ] = 0`" fails. -/
theorem published_thm53_false :
    ∃ F : CNF3, ¬ Sat F ∧ ∃ θ : ℕ → ℝ, ∀ w : Clause3 → Fin 3 → ℝ, ElogicPub w θ F = 0 :=
  ⟨Funsat, Funsat_not_sat, fun _ => 0, fun w => ElogicPub_zero w Funsat⟩

/-- The clause `(ℓ₀ ∨ ℓ₁ ∨ ℓ₂)` on the three distinct variables `x₀, x₁, x₂` with signs `s₀, s₁, s₂`. -/
def cl (s₀ s₁ s₂ : Bool) : Clause3 := ![⟨0, s₀⟩, ⟨1, s₁⟩, ⟨2, s₂⟩]

/-- All eight sign patterns on `x₀, x₁, x₂`. Every clause has three distinct variables, and the
formula is unsatisfiable: an assignment falsifies the clause whose signs are its negation. -/
def F8 : CNF3 :=
  [cl true true true, cl true true false, cl true false true, cl true false false,
    cl false true true, cl false true false, cl false false true, cl false false false]

theorem F8_not_sat : ¬ Sat F8 := by
  rintro ⟨a, ha⟩
  have hc : ∀ s₀ s₁ s₂ : Bool, clauseVal a (cl s₀ s₁ s₂) = true := by
    intro s₀ s₁ s₂
    apply ha
    cases s₀ <;> cases s₁ <;> cases s₂ <;> simp [F8]
  have h := hc (!a 0) (!a 1) (!a 2)
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
    simp [clauseVal, litVal, cl, h0, h1, h2] at h

/-- **Published Theorem 5.3 fails on a standard 3-CNF formula**, whose eight clauses each have three
distinct variables: it is unsatisfiable, yet `ψ ≡ 1` gives published `E_logic = 0` for all weights. -/
theorem published_thm53_false_distinct :
    ¬ Sat F8 ∧ ∀ w : Clause3 → Fin 3 → ℝ, ElogicPub w (fun _ => 0) F8 = 0 :=
  ⟨F8_not_sat, fun w => ElogicPub_zero w F8⟩

end PVNP.Published.PsiSat
