import PVNP.EvalLink

/-!
# Polynomial and exponential-polynomial size bounds

`NPB f`: `f n ≤ c (n+1)^d`; `NEB f`: `f n ≤ 2^(c (n+1)^d)`; `REB f` the real version. These
classes are closed under the operations that build the evaluator's word sizes and tape length.
-/

namespace PVNP.Discrete.SweepReg.Ev

open PVNP.Eval

/-- A monomial bound. -/
def NPB (f : ℕ → ℕ) : Prop := ∃ c d : ℕ, ∀ n, f n ≤ c * (n + 1) ^ d

/-- An exponential-polynomial bound. -/
def NEB (f : ℕ → ℕ) : Prop := ∃ c d : ℕ, ∀ n, f n ≤ 2 ^ (c * (n + 1) ^ d)

/-- A real exponential-polynomial bound. -/
def REB (f : ℕ → ℝ) : Prop := ∃ c d : ℕ, ∀ n, f n ≤ (2 : ℝ) ^ (c * (n + 1) ^ d)

theorem nu_pow_le (n : ℕ) {d e : ℕ} (h : d ≤ e) : (n + 1) ^ d ≤ (n + 1) ^ e :=
  Nat.pow_le_pow_right (by omega) h

theorem one_le_nu_pow (n d : ℕ) : 1 ≤ (n + 1) ^ d := Nat.one_le_pow _ _ (by omega)

namespace NPB

theorem const (c : ℕ) : NPB (fun _ => c) := ⟨c, 0, fun n => by simp⟩

theorem mono' (c d : ℕ) : NPB (fun n => c * (n + 1) ^ d) := ⟨c, d, fun _ => le_rfl⟩

theorem id : NPB (fun n => n) := ⟨1, 1, fun n => by simp⟩

theorem le {f g : ℕ → ℕ} (h : ∀ n, f n ≤ g n) (hg : NPB g) : NPB f := by
  obtain ⟨c, d, hc⟩ := hg; exact ⟨c, d, fun n => (h n).trans (hc n)⟩

theorem add {f g : ℕ → ℕ} (hf : NPB f) (hg : NPB g) : NPB (fun n => f n + g n) := by
  obtain ⟨a, d, ha⟩ := hf; obtain ⟨b, e, hb⟩ := hg
  refine ⟨a + b, max d e, fun n => ?_⟩
  have h1 := nu_pow_le n (le_max_left d e); have h2 := nu_pow_le n (le_max_right d e)
  calc f n + g n ≤ a * (n + 1) ^ d + b * (n + 1) ^ e := Nat.add_le_add (ha n) (hb n)
    _ ≤ a * (n + 1) ^ max d e + b * (n + 1) ^ max d e :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
    _ = (a + b) * (n + 1) ^ max d e := by ring

theorem mul {f g : ℕ → ℕ} (hf : NPB f) (hg : NPB g) : NPB (fun n => f n * g n) := by
  obtain ⟨a, d, ha⟩ := hf; obtain ⟨b, e, hb⟩ := hg
  refine ⟨a * b, d + e, fun n => ?_⟩
  calc f n * g n ≤ (a * (n + 1) ^ d) * (b * (n + 1) ^ e) := Nat.mul_le_mul (ha n) (hb n)
    _ = a * b * (n + 1) ^ (d + e) := by ring

theorem pow {f : ℕ → ℕ} (hf : NPB f) (k : ℕ) : NPB (fun n => f n ^ k) := by
  induction k with
  | zero => exact le (fun n => by simp) (const 1)
  | succ k ih => exact le (fun n => by rw [pow_succ]) (mul ih hf)

theorem comp {f g : ℕ → ℕ} (hf : NPB f) (hg : NPB g) (hmono : Monotone f) :
    NPB (fun n => f (g n)) := by
  obtain ⟨a, d, ha⟩ := hf; obtain ⟨b, e, hb⟩ := hg
  refine ⟨a * (b + 1) ^ d, e * d, fun n => ?_⟩
  calc f (g n) ≤ f (b * (n + 1) ^ e) := hmono (hb n)
    _ ≤ a * (b * (n + 1) ^ e + 1) ^ d := ha _
    _ ≤ a * ((b + 1) * (n + 1) ^ e) ^ d := by
        apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
        have := one_le_nu_pow n e; nlinarith
    _ = a * (b + 1) ^ d * (n + 1) ^ (e * d) := by rw [mul_pow, ← pow_mul]; ring

end NPB

namespace NEB

theorem of_npb {f : ℕ → ℕ} (hf : NPB f) : NEB f := by
  obtain ⟨c, d, h⟩ := hf; exact ⟨c, d, fun n => (h n).trans Nat.lt_two_pow_self.le⟩

theorem const (c : ℕ) : NEB (fun _ => c) := of_npb (NPB.const c)

theorem le {f g : ℕ → ℕ} (h : ∀ n, f n ≤ g n) (hg : NEB g) : NEB f := by
  obtain ⟨c, d, hc⟩ := hg; exact ⟨c, d, fun n => (h n).trans (hc n)⟩

theorem add {f g : ℕ → ℕ} (hf : NEB f) (hg : NEB g) : NEB (fun n => f n + g n) := by
  obtain ⟨a, d, ha⟩ := hf; obtain ⟨b, e, hb⟩ := hg
  refine ⟨a + b + 1, max d e, fun n => ?_⟩
  have h1 := nu_pow_le n (le_max_left d e); have h2 := nu_pow_le n (le_max_right d e)
  have h0 := one_le_nu_pow n (max d e)
  have hA : a * (n + 1) ^ d ≤ (a + b) * (n + 1) ^ max d e := by nlinarith
  have hB : b * (n + 1) ^ e ≤ (a + b) * (n + 1) ^ max d e := by nlinarith
  have hC : (a + b) * (n + 1) ^ max d e + 1 ≤ (a + b + 1) * (n + 1) ^ max d e := by nlinarith
  calc f n + g n ≤ 2 ^ (a * (n + 1) ^ d) + 2 ^ (b * (n + 1) ^ e) := Nat.add_le_add (ha n) (hb n)
    _ ≤ 2 ^ ((a + b) * (n + 1) ^ max d e) + 2 ^ ((a + b) * (n + 1) ^ max d e) :=
        Nat.add_le_add (Nat.pow_le_pow_right (by norm_num) hA)
          (Nat.pow_le_pow_right (by norm_num) hB)
    _ = 2 ^ ((a + b) * (n + 1) ^ max d e + 1) := by rw [pow_succ]; ring
    _ ≤ 2 ^ ((a + b + 1) * (n + 1) ^ max d e) := Nat.pow_le_pow_right (by norm_num) hC

theorem mul {f g : ℕ → ℕ} (hf : NEB f) (hg : NEB g) : NEB (fun n => f n * g n) := by
  obtain ⟨a, d, ha⟩ := hf; obtain ⟨b, e, hb⟩ := hg
  refine ⟨a + b, max d e, fun n => ?_⟩
  have h1 := nu_pow_le n (le_max_left d e); have h2 := nu_pow_le n (le_max_right d e)
  calc f n * g n ≤ 2 ^ (a * (n + 1) ^ d) * 2 ^ (b * (n + 1) ^ e) := Nat.mul_le_mul (ha n) (hb n)
    _ = 2 ^ (a * (n + 1) ^ d + b * (n + 1) ^ e) := by rw [pow_add]
    _ ≤ 2 ^ ((a + b) * (n + 1) ^ max d e) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

theorem pow {f g : ℕ → ℕ} (hf : NEB f) (hg : NPB g) : NEB (fun n => f n ^ g n) := by
  obtain ⟨a, d, ha⟩ := hf; obtain ⟨b, e, hb⟩ := hg
  refine ⟨a * b, d + e, fun n => ?_⟩
  calc f n ^ g n ≤ (2 ^ (a * (n + 1) ^ d)) ^ g n := Nat.pow_le_pow_left (ha n) _
    _ = 2 ^ (a * (n + 1) ^ d * g n) := by rw [← pow_mul]
    _ ≤ 2 ^ (a * (n + 1) ^ d * (b * (n + 1) ^ e)) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (hb n))
    _ = 2 ^ (a * b * (n + 1) ^ (d + e)) := by ring_nf

theorem two_pow {g : ℕ → ℕ} (hg : NPB g) : NEB (fun n => 2 ^ g n) := by
  obtain ⟨b, e, hb⟩ := hg; exact ⟨b, e, fun n => Nat.pow_le_pow_right (by norm_num) (hb n)⟩

theorem fact {g : ℕ → ℕ} (hg : NPB g) : NEB (fun n => (g n).factorial) :=
  le (fun n => Nat.factorial_le_pow (g n)) (pow (of_npb hg) hg)

theorem lt_two_pow {f : ℕ → ℕ} (hf : NEB f) : ∃ c d : ℕ, ∀ n N, c * (n + 1) ^ d < N → f n < 2 ^ N := by
  obtain ⟨c, d, h⟩ := hf
  exact ⟨c, d, fun n N hN => lt_of_le_of_lt (h n) (Nat.pow_lt_pow_right (by norm_num) hN)⟩

end NEB

namespace REB

theorem le {f g : ℕ → ℝ} (h : ∀ n, f n ≤ g n) (hg : REB g) : REB f := by
  obtain ⟨c, d, hc⟩ := hg; exact ⟨c, d, fun n => (h n).trans (hc n)⟩

theorem of_neb {f : ℕ → ℕ} (hf : NEB f) : REB (fun n => (f n : ℝ)) := by
  obtain ⟨c, d, h⟩ := hf; exact ⟨c, d, fun n => by beta_reduce; exact_mod_cast h n⟩

theorem of_pbr {f : ℕ → ℝ} (hf : PBR f) : REB f := by
  obtain ⟨c, d, -, h⟩ := PBR.nat_bound hf
  refine ⟨c, d, fun n => (h n).trans ?_⟩
  exact_mod_cast Nat.lt_two_pow_self.le

theorem const (r : ℝ) : REB (fun _ => r) := of_pbr (PBR.const r)

theorem add {f g : ℕ → ℝ} (hf : REB f) (hg : REB g) : REB (fun n => f n + g n) := by
  obtain ⟨a, d, ha⟩ := hf; obtain ⟨b, e, hb⟩ := hg
  obtain ⟨c, m, hc⟩ := NEB.add (f := fun n => 2 ^ (a * (n + 1) ^ d))
    (g := fun n => 2 ^ (b * (n + 1) ^ e)) (NEB.two_pow (NPB.mono' a d)) (NEB.two_pow (NPB.mono' b e))
  refine ⟨c, m, fun n => ?_⟩
  have := hc n
  calc f n + g n ≤ (2 : ℝ) ^ (a * (n + 1) ^ d) + 2 ^ (b * (n + 1) ^ e) := add_le_add (ha n) (hb n)
    _ ≤ 2 ^ (c * (n + 1) ^ m) := by exact_mod_cast this

theorem mul {f g : ℕ → ℝ} (hf : REB f) (hg : REB g) (h0g : ∀ n, 0 ≤ g n) :
    REB (fun n => f n * g n) := by
  obtain ⟨a, d, ha⟩ := hf; obtain ⟨b, e, hb⟩ := hg
  obtain ⟨c, m, hc⟩ := NEB.mul (f := fun n => 2 ^ (a * (n + 1) ^ d))
    (g := fun n => 2 ^ (b * (n + 1) ^ e)) (NEB.two_pow (NPB.mono' a d)) (NEB.two_pow (NPB.mono' b e))
  refine ⟨c, m, fun n => ?_⟩
  have := hc n
  calc f n * g n ≤ (2 : ℝ) ^ (a * (n + 1) ^ d) * 2 ^ (b * (n + 1) ^ e) :=
        mul_le_mul (ha n) (hb n) (h0g n) (by positivity)
    _ ≤ 2 ^ (c * (n + 1) ^ m) := by exact_mod_cast this

theorem pow {f : ℕ → ℝ} {g : ℕ → ℕ} (hf : REB f) (h0 : ∀ n, 0 ≤ f n) (hg : NPB g) :
    REB (fun n => f n ^ g n) := by
  obtain ⟨a, d, ha⟩ := hf
  obtain ⟨c, m, hc⟩ := NEB.pow (f := fun n => 2 ^ (a * (n + 1) ^ d)) (NEB.two_pow (NPB.mono' a d)) hg
  refine ⟨c, m, fun n => ?_⟩
  have := hc n
  calc f n ^ g n ≤ ((2 : ℝ) ^ (a * (n + 1) ^ d)) ^ g n := pow_le_pow_left₀ (h0 n) (ha n) _
    _ ≤ 2 ^ (c * (n + 1) ^ m) := by exact_mod_cast this

theorem two_pow_ge {f : ℕ → ℝ} (hf : REB f) :
    ∃ c d : ℕ, ∀ n W, c * (n + 1) ^ d ≤ W → f n ≤ (2 : ℝ) ^ W := by
  obtain ⟨c, d, h⟩ := hf
  exact ⟨c, d, fun n W hW => (h n).trans (pow_le_pow_right₀ (by norm_num) hW)⟩

end REB

end PVNP.Discrete.SweepReg.Ev
