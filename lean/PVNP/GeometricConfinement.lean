import PVNP.InterfaceScope
import PVNP.LockedExpanderScope
import PVNP.CubeInterface

/-!
# Confinement bounds the interface from above: the vacuity principle for I-32 (#102)

I-32 (`prop:locked-expander-full`) asks that every device deciding a language have, at infinitely
many input lengths, a field whose decision interface has Euclidean length at least `c₀ 2^{γ n}`
inside its box (`ExpanderInterface.ExpanderGrowth`, frozen separator `sep`). This module proves that
a confined device cannot meet such a bound, whatever language it decides, and derives what the
hypothesis then says.

**Mesh bound.** `sep_le_mesh`: if the decision region of a field is constant on the open cells of a
square mesh of spacing `h > 0` (the field of a device sampled on that mesh and extended cell by
cell), its interface in the box of side `L` lies on the grid lines (`frontier_subset_grid`) and has
length at most `2 (⌊L/h⌋ + 1) L`. The bound depends only on the box and the mesh. It does not depend
on the number of inputs, of configurations, or on any expansion of a constraint graph.

**Vacuity principle.** `growth_iff_of_poly_bound`: if the separator measure of every decider of a
language is bounded by a polynomial of the input length, the growth hypothesis holds exactly when
the class has no decider of the language. Exponential interface is then attainable by no device of
the class, and the hypothesis is a statement about which languages the class decides, not about
geometry.

**Mesh semantics.** `meshGrowth_iff` (and `meshGrowthReal_iff` for the published real exponent;
the frozen `ExpanderGrowth` takes `γ ∈ ℕ`, which is stronger, `expanderGrowth_toReal`): for devices with polynomially bounded box side and inverse
mesh spacing, I-32 holds exactly when no such device decides the language. An exponential interface
needs an exponential box or an exponentially fine mesh, that is, exponential physical resources.

**Dependency edges.** The earlier I-32 results are instances of the principle (their fields are
constant in space, so the a priori bound is `0`):
* `expanderGrowth_const_iff_vacuity` re-derives `ExpanderInterface.expanderGrowth_const_iff`;
* `expanderGrowthT_iff_vacuity` re-derives `InterfaceScope.expanderGrowthT_iff` for every temporal charge,
  and with it the time-unbounded refutation `expanderGrowth_SAT_exhaustive_false`.

**Non-vacuity.** `mesh_class_decides_PARITY`: the constant class satisfies the mesh hypotheses
with `h = 1` and side `1`, and it decides `PARITY`, a language with the maximal cube interface.

The bandlimited reading of Definition L.2 (fields that are trigonometric polynomials of degree at
most `K` on the box) satisfies a bound of the same kind, `O(K L)` per unit of box side, by the
Banach indicatrix and the root count of one-variable trigonometric polynomials. That proof is in
`pvnp/proofs/phase-xxxv-unified-obstruction.md` and is not formalized here.
-/

namespace PVNP.GeometricConfinement

open PVNP.SeparatorFrozen PVNP.ExpanderInterface PVNP.PhysicalAudit PVNP.Discrete MeasureTheory
open scoped ENNReal

/-! ## 1. Segments -/

/-- A horizontal segment of length `L` has Euclidean length `L`. -/
theorem hausdorff_hsegment (t₀ L : ℝ) :
    μH[1] (toE '' (Set.Ico 0 L ×ˢ {t₀})) = ENNReal.ofReal L := by
  have hiso : Isometry (fun y : ℝ => toE (y, t₀)) := by
    apply Isometry.of_dist_eq
    intro y y'
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp [toE, Real.dist_eq, Real.sqrt_sq_eq_abs]
  have himg : toE '' (Set.Ico 0 L ×ˢ {t₀}) = (fun y : ℝ => toE (y, t₀)) '' Set.Ico 0 L := by
    ext p
    simp only [Set.mem_image, Set.mem_prod, Set.mem_singleton_iff, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨ha, rfl⟩, rfl⟩
      exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, t₀, ⟨ha, rfl⟩, rfl⟩
  rw [himg, hiso.hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_real,
    Real.volume_Ico, sub_zero]

/-! ## 2. Mesh fields -/

/-- The open cell `(ih, (i+1)h) × (jh, (j+1)h)` of the mesh of spacing `h`. -/
def cell (h : ℝ) (i j : ℤ) : Set (ℝ × ℝ) :=
  Set.Ioo (i * h) ((i + 1) * h) ×ˢ Set.Ioo (j * h) ((j + 1) * h)

theorem isOpen_cell (h : ℝ) (i j : ℤ) : IsOpen (cell h i j) :=
  isOpen_Ioo.prod isOpen_Ioo

/-- The decision region of `ψ` is constant on every open cell of the mesh of spacing `h`. -/
def CellConst (h : ℝ) (ψ : ℝ × ℝ → ℂ) : Prop :=
  ∀ i j : ℤ, ∀ p ∈ cell h i j, ∀ q ∈ cell h i j, (0 < (ψ p).re ↔ 0 < (ψ q).re)

/-- The grid lines of the mesh of spacing `h`. -/
def grid (h : ℝ) : Set (ℝ × ℝ) := {p | ∃ i : ℤ, p.1 = i * h} ∪ {p | ∃ j : ℤ, p.2 = j * h}

theorem mem_cell_of_not_grid {h : ℝ} (hh : 0 < h) {p : ℝ × ℝ} (hp : p ∉ grid h) :
    p ∈ cell h ⌊p.1 / h⌋ ⌊p.2 / h⌋ := by
  simp only [grid, Set.mem_union, Set.mem_setOf_eq, not_or, not_exists] at hp
  have key : ∀ a : ℝ, (∀ i : ℤ, ¬ a = i * h) →
      (⌊a / h⌋ : ℝ) * h < a ∧ a < ((⌊a / h⌋ : ℝ) + 1) * h := by
    intro a ha
    have hf : (⌊a / h⌋ : ℝ) * h ≤ a := (le_div_iff₀ hh).1 (Int.floor_le (a / h))
    exact ⟨lt_of_le_of_ne hf (fun he => ha _ he.symm),
      (div_lt_iff₀ hh).1 (Int.lt_floor_add_one (a / h))⟩
  simp only [cell, Set.mem_prod, Set.mem_Ioo]
  exact ⟨key _ hp.1, key _ hp.2⟩

/-- **The decision interface of a mesh field lies on the grid lines.** -/
theorem frontier_subset_grid {h : ℝ} (hh : 0 < h) {ψ : ℝ × ℝ → ℂ} (hψ : CellConst h ψ) :
    frontier (region ψ) ⊆ grid h := by
  intro p hp
  obtain ⟨hcl, hint⟩ : p ∈ closure (region ψ) ∧ p ∉ interior (region ψ) := hp
  by_contra hg
  have hc := mem_cell_of_not_grid hh hg
  by_cases hreg : 0 < (ψ p).re
  · exact hint (mem_interior.2 ⟨_, fun q hq => (hψ _ _ q hq p hc).2 hreg, isOpen_cell _ _ _, hc⟩)
  · obtain ⟨q, hqU, hqr⟩ := (mem_closure_iff.1 hcl) _ (isOpen_cell _ _ _) hc
    exact hreg ((hψ _ _ q hqU p hc).1 hqr)

/-- The vertical and horizontal grid segments that meet the box of side `L`. -/
def gridSegs (h L : ℝ) : Set (ℝ × ℝ) :=
  (⋃ i ∈ Finset.range (⌊L / h⌋₊ + 1), {(i : ℝ) * h} ×ˢ Set.Ico 0 L) ∪
    ⋃ j ∈ Finset.range (⌊L / h⌋₊ + 1), Set.Ico 0 L ×ˢ {(j : ℝ) * h}

theorem grid_index {h L a : ℝ} (hh : 0 < h) {i : ℤ} (hai : a = i * h) (ha0 : 0 ≤ a)
    (haL : a < L) : ∃ k ∈ Finset.range (⌊L / h⌋₊ + 1), a = (k : ℝ) * h := by
  have hi0 : (0 : ℝ) ≤ i := by
    by_contra hneg
    have := mul_neg_of_neg_of_pos (not_le.1 hneg) hh
    linarith
  have hcast : ((i.toNat : ℕ) : ℝ) = (i : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast hi0)
  refine ⟨i.toNat, ?_, by rw [hcast, hai]⟩
  rw [Finset.mem_range, Nat.lt_add_one_iff]
  apply Nat.le_floor
  rw [le_div_iff₀ hh, hcast]
  linarith

theorem grid_inter_box {h : ℝ} (hh : 0 < h) (L : ℝ) : grid h ∩ box L ⊆ gridSegs h L := by
  rintro p ⟨hg, hb⟩
  simp only [box, Set.mem_prod, Set.mem_Ico] at hb
  obtain ⟨⟨h10, h1L⟩, ⟨h20, h2L⟩⟩ := hb
  rcases hg with ⟨i, hi⟩ | ⟨j, hj⟩
  · obtain ⟨k, hk, hak⟩ := grid_index hh hi h10 h1L
    left
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Ico]
    exact ⟨k, hk, hak, h20, h2L⟩
  · obtain ⟨k, hk, hak⟩ := grid_index hh hj h20 h2L
    right
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Ico]
    exact ⟨k, hk, ⟨h10, h1L⟩, hak⟩

theorem hausdorff_gridSegs (h L : ℝ) :
    μH[1] (toE '' gridSegs h L) ≤ 2 * ((⌊L / h⌋₊ + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal L := by
  unfold gridSegs
  rw [Set.image_union, Set.image_iUnion₂, Set.image_iUnion₂]
  have hv := measure_biUnion_finset_le (μ := μH[1]) (Finset.range (⌊L / h⌋₊ + 1))
    (fun i : ℕ => toE '' ({(i : ℝ) * h} ×ˢ Set.Ico 0 L))
  have hw := measure_biUnion_finset_le (μ := μH[1]) (Finset.range (⌊L / h⌋₊ + 1))
    (fun j : ℕ => toE '' (Set.Ico 0 L ×ˢ {(j : ℝ) * h}))
  simp only [hausdorff_segment, hausdorff_hsegment, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hv hw
  calc _ ≤ _ := measure_union_le _ _
    _ ≤ _ := add_le_add hv hw
    _ = _ := by ring

/-- **Mesh separator bound.** A field whose decision region is constant on the open cells of a
mesh of spacing `h > 0` has separator measure at most `2 (⌊L/h⌋ + 1) L` in the box of side `L`. -/
theorem sep_le_mesh {h : ℝ} (hh : 0 < h) (L : ℝ) {ψ : ℝ × ℝ → ℂ} (hψ : CellConst h ψ) :
    sep L ψ ≤ 2 * ((⌊L / h⌋₊ + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal L :=
  (measure_mono (Set.image_mono ((Set.inter_subset_inter_left _
    (frontier_subset_grid hh hψ)).trans (grid_inter_box hh L)))).trans (hausdorff_gridSegs h L)

theorem sep_le_mesh_real {h : ℝ} (hh : 0 < h) (L : ℝ) {ψ : ℝ × ℝ → ℂ} (hψ : CellConst h ψ) :
    sep L ψ ≤ ENNReal.ofReal (2 * ((⌊L / h⌋₊ : ℝ) + 1) * L) := by
  refine (sep_le_mesh hh L hψ).trans (le_of_eq ?_)
  have h2 : (2 * ((⌊L / h⌋₊ : ℝ) + 1)) = ((2 * (⌊L / h⌋₊ + 1) : ℕ) : ℝ) := by push_cast; ring
  rw [ENNReal.ofReal_mul (by positivity), h2, ENNReal.ofReal_natCast]
  push_cast
  ring

/-! ## 3. The vacuity principle -/

/-- **Vacuity principle.** If the separator measure of every decider of `Lang` in a class is bounded
by a natural polynomial of the input length, the growth hypothesis I-32 holds for the class exactly
when no device of the class decides `Lang`. -/
theorem growth_iff_of_poly_bound {Dev : Type*} (Decides : Dev → Set (List Bool) → Prop)
    (side : Dev → ℕ → ℝ) (traj : Dev → List Bool → ℝ → ℝ × ℝ → ℂ) (Lang : Set (List Bool))
    (hb : ∀ D, Decides D Lang → ∃ q : Polynomial ℕ, ∀ x t,
      sep (side D x.length) (traj D x t) ≤ ENNReal.ofReal ((q.eval x.length : ℕ) : ℝ)) :
    ExpanderGrowth Decides side traj Lang ↔ ¬ ∃ D, Decides D Lang := by
  constructor
  · rintro ⟨c₀, hc₀, γ, hγ, hgrow⟩ ⟨D, hD⟩
    obtain ⟨q, hq⟩ := hb D hD
    obtain ⟨N, hN⟩ := LockedExpanderScope.poly_lt_exp q hc₀ (by exact_mod_cast hγ : (0 : ℝ) < γ)
    obtain ⟨x, hx, t, ht⟩ := hgrow D hD N
    have h1 := ht.trans (hq x t)
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    have h2 := hN _ hx
    rw [← Nat.cast_mul, Real.rpow_natCast] at h2
    exact absurd h1 (not_le.2 h2)
  · intro hno
    exact ⟨1, one_pos, 1, one_pos, fun D hD => absurd ⟨D, hD⟩ hno⟩

theorem mesh_bound_arith {s m Q : ℝ} (hm : 0 < m) (hs : s ≤ Q) (hinv : m⁻¹ ≤ Q) :
    2 * ((⌊s / m⌋₊ : ℝ) + 1) * s ≤ 2 * (Q * Q + 1) * Q := by
  have hQ0 : 0 ≤ Q := le_trans (inv_nonneg.2 hm.le) hinv
  have hf0 : (0 : ℝ) ≤ (⌊s / m⌋₊ : ℝ) + 1 := by positivity
  rcases le_or_gt s 0 with hs0 | hs0
  · have h1 : 0 ≤ 2 * (Q * Q + 1) * Q := by positivity
    nlinarith
  · have hfl : (⌊s / m⌋₊ : ℝ) ≤ s / m := Nat.floor_le (div_nonneg hs0.le hm.le)
    have hsm : s / m ≤ Q * Q := by
      rw [div_eq_mul_inv]
      exact mul_le_mul hs hinv (inv_nonneg.2 hm.le) hQ0
    have h3 : ((⌊s / m⌋₊ : ℝ) + 1) * s ≤ (Q * Q + 1) * Q :=
      mul_le_mul (by linarith) hs hs0.le (by positivity)
    linarith

/-- Mesh fields with polynomially bounded box side and inverse spacing have polynomially bounded
separator measure. -/
theorem mesh_poly_bound {Dev : Type*} (Decides : Dev → Set (List Bool) → Prop)
    (side : Dev → ℕ → ℝ) (traj : Dev → List Bool → ℝ → ℝ × ℝ → ℂ) (mesh : Dev → ℕ → ℝ)
    (Lang : Set (List Bool))
    (hmesh : ∀ D, Decides D Lang → ∃ q : Polynomial ℕ, ∀ n,
      0 < mesh D n ∧ side D n ≤ q.eval n ∧ (mesh D n)⁻¹ ≤ q.eval n)
    (hcell : ∀ D, Decides D Lang → ∀ x t, CellConst (mesh D x.length) (traj D x t)) :
    ∀ D, Decides D Lang → ∃ q : Polynomial ℕ, ∀ x t,
      sep (side D x.length) (traj D x t) ≤ ENNReal.ofReal ((q.eval x.length : ℕ) : ℝ) := by
  intro D hD
  obtain ⟨q, hq⟩ := hmesh D hD
  refine ⟨2 * (q * q + 1) * q, fun x t => ?_⟩
  obtain ⟨hpos, hside, hinv⟩ := hq x.length
  refine (sep_le_mesh_real hpos _ (hcell D hD x t)).trans (ENNReal.ofReal_le_ofReal ?_)
  have := mesh_bound_arith hpos hside hinv
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_ofNat]
  push_cast
  linarith

/-- **I-32 under mesh semantics is vacuous.** For devices whose fields are constant on the open
cells of a mesh, with box side and inverse mesh spacing bounded by a polynomial of the input
length, the growth hypothesis holds exactly when no such device decides the language. -/
theorem meshGrowth_iff {Dev : Type*} (Decides : Dev → Set (List Bool) → Prop)
    (side : Dev → ℕ → ℝ) (traj : Dev → List Bool → ℝ → ℝ × ℝ → ℂ) (mesh : Dev → ℕ → ℝ)
    (Lang : Set (List Bool))
    (hmesh : ∀ D, Decides D Lang → ∃ q : Polynomial ℕ, ∀ n,
      0 < mesh D n ∧ side D n ≤ q.eval n ∧ (mesh D n)⁻¹ ≤ q.eval n)
    (hcell : ∀ D, Decides D Lang → ∀ x t, CellConst (mesh D x.length) (traj D x t)) :
    ExpanderGrowth Decides side traj Lang ↔ ¬ ∃ D, Decides D Lang :=
  growth_iff_of_poly_bound Decides side traj Lang
    (mesh_poly_bound Decides side traj mesh Lang hmesh hcell)

/-- The growth hypothesis with a real exponent `γ > 0`, as in the published statement. The frozen
`ExpanderGrowth` quantifies `γ` over the natural numbers (so `γ ≥ 1`) and implies this form
(`expanderGrowth_toReal`). -/
def ExpanderGrowthReal {Dev : Type*} (Decides : Dev → Set (List Bool) → Prop)
    (side : Dev → ℕ → ℝ) (traj : Dev → List Bool → ℝ → ℝ × ℝ → ℂ) (Lang : Set (List Bool)) :
    Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ γ : ℝ, 0 < γ ∧ ∀ D, Decides D Lang → ∀ N : ℕ, ∃ x : List Bool,
    N ≤ x.length ∧ ∃ t : ℝ,
      ENNReal.ofReal (c₀ * (2 : ℝ) ^ (γ * x.length)) ≤ sep (side D x.length) (traj D x t)

theorem expanderGrowth_toReal {Dev : Type*} {Decides : Dev → Set (List Bool) → Prop}
    {side : Dev → ℕ → ℝ} {traj : Dev → List Bool → ℝ → ℝ × ℝ → ℂ} {Lang : Set (List Bool)}
    (h : ExpanderGrowth Decides side traj Lang) : ExpanderGrowthReal Decides side traj Lang := by
  obtain ⟨c₀, hc₀, γ, hγ, hg⟩ := h
  refine ⟨c₀, hc₀, γ, by exact_mod_cast hγ, fun D hD N => ?_⟩
  obtain ⟨x, hx, t, ht⟩ := hg D hD N
  refine ⟨x, hx, t, ?_⟩
  rwa [← Nat.cast_mul, Real.rpow_natCast]

/-- **Vacuity principle, published exponent.** -/
theorem growthReal_iff_of_poly_bound {Dev : Type*} (Decides : Dev → Set (List Bool) → Prop)
    (side : Dev → ℕ → ℝ) (traj : Dev → List Bool → ℝ → ℝ × ℝ → ℂ) (Lang : Set (List Bool))
    (hb : ∀ D, Decides D Lang → ∃ q : Polynomial ℕ, ∀ x t,
      sep (side D x.length) (traj D x t) ≤ ENNReal.ofReal ((q.eval x.length : ℕ) : ℝ)) :
    ExpanderGrowthReal Decides side traj Lang ↔ ¬ ∃ D, Decides D Lang := by
  constructor
  · rintro ⟨c₀, hc₀, γ, hγ, hgrow⟩ ⟨D, hD⟩
    obtain ⟨q, hq⟩ := hb D hD
    obtain ⟨N, hN⟩ := LockedExpanderScope.poly_lt_exp q hc₀ hγ
    obtain ⟨x, hx, t, ht⟩ := hgrow D hD N
    have h1 := ht.trans (hq x t)
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    exact absurd h1 (not_le.2 (hN _ hx))
  · intro hno
    exact ⟨1, one_pos, 1, one_pos, fun D hD => absurd ⟨D, hD⟩ hno⟩

/-- **I-32 under mesh semantics, published exponent.** -/
theorem meshGrowthReal_iff {Dev : Type*} (Decides : Dev → Set (List Bool) → Prop)
    (side : Dev → ℕ → ℝ) (traj : Dev → List Bool → ℝ → ℝ × ℝ → ℂ) (mesh : Dev → ℕ → ℝ)
    (Lang : Set (List Bool))
    (hmesh : ∀ D, Decides D Lang → ∃ q : Polynomial ℕ, ∀ n,
      0 < mesh D n ∧ side D n ≤ q.eval n ∧ (mesh D n)⁻¹ ≤ q.eval n)
    (hcell : ∀ D, Decides D Lang → ∀ x t, CellConst (mesh D x.length) (traj D x t)) :
    ExpanderGrowthReal Decides side traj Lang ↔ ¬ ∃ D, Decides D Lang :=
  growthReal_iff_of_poly_bound Decides side traj Lang
    (mesh_poly_bound Decides side traj mesh Lang hmesh hcell)

/-! ## 4. Dependency edges and non-vacuity -/

/-- Constant fields are cell-wise constant on every mesh. -/
theorem cellConst_constTraj (κ β γ : ℝ) (A : List Bool → ℂ) (h : ℝ) (x : List Bool) (t : ℝ) :
    CellConst h (constTraj κ β γ A x t) := fun _ _ p _ q _ => by
  rw [constTraj, field_const κ β γ (A x) t p q]

/-- **Dependency edge.** `ExpanderInterface.expanderGrowth_const_iff` is an instance of the
vacuity principle. -/
theorem expanderGrowth_const_iff_vacuity (κ β γ : ℝ) (Lang : Set (List Bool)) :
    ExpanderGrowth (ConstDecides κ β γ) (fun _ _ => 1) (constTraj κ β γ) Lang ↔ Lang ∉ P_TM := by
  rw [meshGrowth_iff _ _ _ (fun _ _ => 1) Lang
    (fun _ _ => ⟨1, fun _ => ⟨one_pos, by simp, by simp⟩⟩)
    (fun D _ x t => cellConst_constTraj κ β γ D 1 x t)]
  exact ⟨fun h hP => h ⟨_, indicator_constDecides κ β γ hP⟩,
    fun h ⟨_, hD⟩ => h (constDecides_mem_P_TM hD)⟩

/-- **Dependency edge.** `InterfaceScope.expanderGrowthT_iff` is an instance of the vacuity
principle, for every temporal charge `T`. -/
theorem expanderGrowthT_iff_vacuity (κ β γ : ℝ) (T : ℕ → ℕ) (Lang : Set (List Bool)) :
    ExpanderGrowth (InterfaceScope.ConstDecidesT κ β γ T) (fun _ _ => 1) (constTraj κ β γ) Lang ↔
      ¬ ∃ M : TM, M.Decides Lang T := by
  rw [meshGrowth_iff _ _ _ (fun _ _ => 1) Lang
    (fun _ _ => ⟨1, fun _ => ⟨one_pos, by simp, by simp⟩⟩)
    (fun D _ x t => cellConst_constTraj κ β γ D 1 x t)]
  exact ⟨fun h hM => h ⟨_, InterfaceScope.constDecidesT_of_TM κ β γ hM⟩,
    fun h ⟨_, hD⟩ => h hD.1⟩

/-- The time-unbounded refutation, through the vacuity principle. -/
theorem expanderGrowth_SAT_exhaustive_false_vacuity (κ β γ : ℝ) :
    ¬ ExpanderGrowth (InterfaceScope.ConstDecidesT κ β γ ControlledSAT.Tsat) (fun _ _ => 1)
      (constTraj κ β γ) SATV.SAT_dense :=
  fun h => (expanderGrowthT_iff_vacuity κ β γ _ _).1 h ⟨_, ControlledSAT.satTM_decides⟩

/-- **Non-vacuity.** The constant class meets the mesh hypotheses (spacing `1`, side `1`) and
decides `PARITY`, whose slices have the maximal cube interface `n 2ⁿ`. -/
theorem mesh_class_decides_PARITY (κ β γ : ℝ) :
    ConstDecides κ β γ (indicatorAmp CubeInterface.PARITY) CubeInterface.PARITY ∧
      ∀ x t, CellConst 1 (constTraj κ β γ (indicatorAmp CubeInterface.PARITY) x t) :=
  ⟨indicator_constDecides κ β γ CubeInterface.PARITY_mem_P_TM,
    fun x t => cellConst_constTraj κ β γ _ 1 x t⟩

end PVNP.GeometricConfinement
