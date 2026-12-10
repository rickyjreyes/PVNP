# Phase XXXV — Unified dimensional and representation obstruction

Issues: #100, #101, #102 (all remain open). Obligations: I-2, I-16, I-32.
Base: `main` at `47ae501` (Phase XXXIV, PR #147), which follows the requested starting point
`8167af1` (Phase XXXIII, PR #146). The request called this work "Phase XXXIV"; that label was
already used by PR #147, so this work is Phase XXXV.

**Status in one paragraph.** No obligation is closed. `P_TM ≠ NP_TM` is not claimed and its
status is unchanged. What is new is an explanation, with formal proofs, of why the dimensional,
geometric, interface, encoding and resource obstructions of Phases I–XXXIV recur. Every proposed
lower bound is a property of a *representation* (a device class, an encoding, a field). Three
theorems then decide its fate:

* *Invariance–separation* (`separating_invariant_iff`). A property that is invariant under
  polynomial-time re-encoding and separates `SAT_dense` from one nontrivial polynomial-time
  language exists exactly when `P_TM ≠ NP_TM`. No representation-independent invariant is weaker
  than the classical question.
* *Confinement dichotomy* (`confinement_dichotomy`, `class_dichotomy`). In a sound
  representation (polynomial cost implies polynomial time), a lower bound either fails to
  separate, because the representation misses a polynomial-time language, or it is equivalent to
  `P_TM ≠ NP_TM`.
* *Vacuity principle* (`growth_iff_of_poly_bound`). When confinement bounds a geometric measure
  from above by a polynomial, an exponential lower bound on that measure holds exactly when the
  class decides nothing.

Two corollaries answer the representation-independent questions directly. Over a family of sound
representations with one complete member, a superpolynomial lower bound on the optimal cost
`inf_r C_r(SAT_dense)` holds exactly when `P_TM ≠ NP_TM` (`optimal_lowerBound_iff`). The invariant
sought in registry C9.3 exists exactly when `P_TM ≠ NP_TM` (`four_properties_iff`).

The geometric measures proposed for I-2 and I-32 are not invariant (`cubeExcess_not_invariant`,
`orderExcess_not_invariant`). The I-32 interface of a mesh field is bounded by the mesh, not by
the number of configurations (`sep_le_mesh_real`). Local constraint systems in a fixed dimension
cannot have linear energy barriers (`grid_barrier`). The lattice of the uniform model carries no
cost at all (`mem_P_TM_iff_oneBit`).

The smallest remaining statement is the classical one, `SAT_dense ∉ P_TM`, equivalently
`∀ c k, ∃ x, R c k x = false` (`WellPosed.P_ne_NP_iff_forall_exists`).

## 1. The original dimensional hypothesis, reconstructed

Sources: the Part I and Part II manuscripts in `pvnp/papers/`, and the WCT repositories
`dimension`, `wct-pde` and `wct-lean`.

**Part II (`part-ii-discrete-wcc-turing-equivalence`, §§ on physical resources).**
`lem:bandlimit` bounds the wavenumber, `k_max ≤ C₁ E_max/(ħc)`; it is conditional on a sharp
cutoff. `lem:spatial_capacity` bounds the lanes, `N_lanes ≤ C₂ V k³`. `lem:lane_update_bound` and
`thm:spacetime_capacity` give `N_updates ≤ C₄ V T k⁴ = K V T E⁴`. `def:poly_resource_wct`,
`rem:poly_resources` and `prop:phys_step_ceiling` define polynomial resources.
`thm:conditional_np_safety` *assumes* `P ≠ NP` (its hypothesis (iii)). Every one of these is an
**upper bound**: it shows that a physically confined device can be simulated, which is soundness.
None of them is a lower bound.

**Part I (`part-i-curvature-bounded-wave-computation`).** `def:effective-dimension`; WIN-04
(`lem:dim-lock`, a Gaussian on ℝ⁴; formalized as `PartIDimLock`); WIN-05; `sec:dim-lock`, where
the claim that an explicit state is a short witness is withdrawn; `prop:locked-expander-full`
(I-32) and `lem:separator-price` with their addenda; the verified mesh price
(`SeparatorPrice.mesh_price`, a lower bound on curvature energy from cut faces); WIN-06.

**WCT repositories.** `dimension` (DS-01: in `d < 4`, `H² ⊂ L∞`; the endpoint `d = 4` fails; the
repository states "not a proof"), `wct-pde` (solvers) and `wct-lean` (Master Equation 4,
"Dimensional Stability Inequality `n ≤ 3`"; its `THEOREMS.md` states "These statements do not prove
polynomial complexity"). They contain physical stability claims only, and no computational
complexity claim.

So the computational dimensional hypothesis is this. Confinement to `d ≤ 3` with bounded energy,
bandwidth and volume makes the medium simulable in polynomial time (Part II, proved as upper
bounds). The *converse* direction, that confinement forces exponential cost for hard problems,
appears only as I-32 (`prop:locked-expander-full`), I-2 (interaction order) and the dimensional
lock of Part I.

## 2. Classification of the obstructions

Every obstruction proved in Phases I–XXXIV falls into one of seven families. The families are
defined by which general theorem of § 3 explains them.

| Family | Mechanism | General theorem | Representative Lean results |
|---|---|---|---|
| F1 incompleteness | the model misses a polynomial-time language, so its lower bounds hold for a language in `P_TM` | G1, incomplete branch | `restricted_ssubset_P_TM`, `not_decides_firstBit` (C8 devices), `PARITY_no_threshold` (I-2 order), `cubeGrowth_PARITY`, `locked_solutions_card_le_two`, `WaveDevice.not_decides` |
| F2 unsoundness | a resource is not charged (encoder, decoder, advice, description, precision), so every language becomes cheap | G2 | `unrestricted_encoder_trivializes_WCC`, `advice_bit_trivializes`, `unrestricted_decoder_trivializes`, `indicatorAmp_decides`, `uncharged_encoder_unsound` |
| F3 sound and complete | the polynomial class is `P_TM`, so the lower bound for `SAT_dense` is `P_TM ≠ NP_TM` | G1, complete branch | `target_invariance`, `P_TM_eq_curvature_rail`, `PhysConst_polyEnc_eq_P_TM`, `P_ctrl_eq_P_TM`, `P_WCCD_eq_P_TM`, `P_stat_eq_P_TM`, `expanderGrowth_SAT_iff`, `obligations_core` |
| F4 temporal bypass | time is not charged, so the cost moves into time | G2 and G3 | `sat_decider_zero_separator`, `expanderGrowth_SAT_exhaustive_false`, `mem_P_TM_iff_oneBit` |
| F5 literal refutations | the published statement is false as written | G3 (vacuity) or direct counterexample | `published_L3_refuted`, `lemmaL1_refuted`, `stationaryGrowth_iff` |
| F6 nonuniform | the bound is per length with the description charged: a circuit lower bound | G1 for `P/poly` | `expanderGrowthNU_SAT_iff`, `circuitComplexity_program_iff` |
| F7 technique barriers | relativization, natural proofs, algebrization | G4 and the barrier modules | `relativization_barrier`, `no_natural_SAT_proof`, `no_algebraic_OR`, `needle_dimensional_lock` versus `keyClause_getLast` |

**Equivalences, instances, independence.**

* F1, F3 and F6 are the three branches of one statement, the class dichotomy G1, applied to the
  uniform class (F1, F3) and to `P/poly` (F6).
* F4 is an instance of F2 (time is the uncharged resource) and, for interfaces, of G3.
* F5 instances are independent of each other: each is a counterexample to one literal statement.
* F7 is independent of F1–F6. It concerns proof techniques, not models: a proof that relativizes
  cannot separate (`relativization_barrier`), even in a sound and complete model.
* The black-box dimensional lock (`needle_dimensional_lock`, `2ⁿ ≤ c R^{d+1}` in the query
  model of `LandscapeAccess`) is the one genuine lower bound, and it is F7: it holds in the
  query model, and description access removes it (`keyClause_getLast`).

## 3. General theorems

### G4 — Invariance–separation (`PVNP.RepresentationInvariance`)

**Reductions.** `ManyOne L K` holds when some `f ∈ FP` (native machines of Part II) satisfies
`x ∈ L ↔ f x ∈ K`. `PEquiv` is reduction both ways. A property `Φ` of languages is `Invariant`
when `PEquiv L K → (Φ L ↔ Φ K)`.

**Lemma 1** (`mem_P_TM_iff_FP_decide`). `L ∈ P_TM ↔ (x ↦ [1_L(x)]) ∈ FP`.
*Proof.* (→) The answer writer of Part II (`answerWriter_outputs`) runs the decider and writes
the answer bit within `2T + 2` steps. (←) The one-cell uniform machine `bitCell` whose encoder is
the given machine decides `L` at lattice time `0`; `P_disc ⊆ P_TM` (Part II) gives `L ∈ P_TM`. ∎

**Lemma 2** (`manyOne_of_mem_P_TM`). If `L ∈ P_TM` and `K` is nontrivial, then `L` reduces to `K`.
*Proof.* Pick `y₁ ∈ K` and `y₀ ∉ K`. The map `x ↦ if x ∈ L then y₁ else y₀` is the answer writer
composed with the bounded-prefix writer (`FP_select`, `FP_compose`). ∎

**Theorem G4** (`separating_invariant_iff`). There is an invariant `Φ` with `Φ SAT_dense` and
`¬ Φ L₀` for some nontrivial `L₀ ∈ P_TM` if and only if `P_TM ≠ NP_TM`.
*Proof.* (→) If `P_TM = NP_TM`, then `SAT_dense ∈ P_TM` (`SAT_mem_P_TM_iff`). `SAT_dense` and
`L₀` are both nontrivial languages in `P_TM`, so by Lemma 2 they are `PEquiv`, and invariance
gives `Φ L₀`. (←) Take `Φ := (· ∉ P_TM)`. It is invariant because `P_TM` is closed under
reductions (`mem_P_TM_of_manyOne`). It holds for `SAT_dense` exactly when `P_TM ≠ NP_TM`, and it
fails for `PARITY`. ∎

The backward direction is not a definition chosen to make the theorem true. It shows that the
search for a separating invariant *is* the search for a proof of `P_TM ≠ NP_TM`. The forward
direction is the content: any invariant that separates already proves the separation.

**Theorem G4′** (`cubeExcess_not_invariant`, `orderExcess_not_invariant`). `PARITY` and
`firstBit` are polynomially equivalent (`parity_equiv_firstBit`). The cube interface of the
slices is `n 2ⁿ` for `PARITY` (`PARITY_interface`) and `2ⁿ` for `firstBit` (`firstBit_interface`,
only the first direction separates). Every slice of `firstBit` is a threshold of order `1`
(`firstBit_threshold`), and the order-2 slice of `PARITY` has no threshold of order `1`
(`PARITY_no_threshold`). So "some slice has interface above `2ⁿ`" and "some slice needs order at
least `2`" are not invariant. The invariants proposed for I-32 and I-2 measure a representation,
not a problem.

### G1 — Transfer criterion and confinement dichotomy (`PVNP.ResourceTransfer`, `PVNP.ObstructionGraph`)

A representation `R` (`Rep`) has devices, a decision relation and a cost `cost D n`.
`Poly R` is the set of languages decided at polynomially bounded cost. `LowerBound R L` means that
every decider of `L` exceeds every polynomial at some length.

* `transfer_iff`: `(∀ L, LowerBound R L → LowerBound S L) ↔ Poly S ⊆ Poly R`.
* `transfer_to_TM_iff`: lower bounds in `R` exclude `P_TM` membership for every language exactly
  when `P_TM ⊆ Poly R` (completeness). For one language: `L ∈ P_TM → L ∈ Poly R`.

These statements are short. They are the necessary and sufficient condition that was asked for:
a lower bound transfers to the whole admissible class only through a polynomial-cost simulation
of every polynomial-time machine in the representation where it was proved.

**Theorem G1** (`confinement_dichotomy`). If `Poly R ⊆ P_TM`, then either `Poly R = P_TM` and
`LowerBound R SAT_dense ↔ P_TM ≠ NP_TM`, or some `L₀ ∈ P_TM` has `LowerBound R L₀`.
`separating_lowerBound_iff`: a separating lower bound for `SAT_dense` in a sound representation
exists exactly when the representation is complete and `P_TM ≠ NP_TM`.

Both branches occur: `tmRep_poly` (Turing machines with their time bound, sound and complete) and
`rdevRep_lowerBound` (the restricted devices of registry C8, sound, with a lower bound for
`firstBit ∈ P_TM`). `class_dichotomy` is the same statement for a class of languages, and
`edge_complete_classes` places eight model classes of Parts I–III in the complete branch.

**The optimal cost over an admissible family** (`optimal_class`, `optimal_lowerBound_iff`). Let
`(R_i)` be a family of representations, each sound, with at least one complete member. The
languages whose optimal cost `C_*(L) = inf_i C_{R_i}(L)` is polynomial are exactly `P_TM`. A bound
`inf_i C_{R_i}(SAT_dense) ≥ g(n)` with `g` superpolynomial, that is, `LowerBound` in every member,
holds iff `P_TM ≠ NP_TM`. This is the representation-independent bound asked for in item 3, and it
is the classical question.
*Proof.* `⋃_i Poly(R_i) ⊆ P_TM` by soundness, and `P_TM ⊆ Poly(R_j)` for the complete member. If
`SAT_dense` had polynomial cost in some member, soundness would put it in `P_TM`, so
`P_TM = NP_TM`. Conversely, if `P_TM = NP_TM`, then `SAT_dense ∈ P_TM ⊆ Poly(R_j)`. ∎

**The four-property programme of registry C9.3** (`P_ne_NP_of_complete_lowerBound`,
`four_properties_iff`). C9.3 asks for a measure with four properties:
1. defined for every uniform decider, independently of representation;
2. polynomially bounded for some decider of each language in `P`;
3. superpolynomial for every SAT decider;
4. not reducible by definition to running time.

In the `Rep` reading, property 2 is completeness and property 3 is `LowerBound SAT_dense`.
Properties 2 and 3 together give `P_TM ≠ NP_TM`, with no soundness assumption. Conversely, if
`P_TM ≠ NP_TM`, running time (`tmRep`) has properties 1–3. Property 4 only excludes witnesses. C9.3
is therefore at least as strong as the classical question, and it stays open.

**Why physical confinement gives soundness and nothing more.** Part II's capacity bounds are
upper bounds: polynomial `V, T, E` give polynomially many updates, hence a polynomial-time
simulation, hence `Poly ⊆ P_TM`. A one-dimensional medium simulates a Turing machine with linear
overhead, so confinement never breaks completeness (`P_WCCD_eq_P_TM` for every `d`,
`dimension_invariance`). A confined model is therefore in the complete branch, where its lower
bound for `SAT_dense` is the classical question.

### G3 — The vacuity principle and the mesh bound (`PVNP.GeometricConfinement`)

**Theorem (mesh bound,** `sep_le_mesh_real`**).** Let `ψ : ℝ² → ℂ` have decision region
`{Re ψ > 0}` constant on every open cell `(ih,(i+1)h) × (jh,(j+1)h)`, `h > 0`. Then
`μH¹(frontier{Re ψ > 0} ∩ [0,L)²) ≤ 2(⌊L/h⌋ + 1) L`.
*Proof.* A point off the grid lines lies in an open cell. If the point is in the region, the cell
is inside the region, so the point is interior. Otherwise the cell misses the region, so the
point is not in its closure. Either way it is not on the frontier (`frontier_subset_grid`). The
grid lines meeting the box are at most `⌊L/h⌋ + 1` vertical and `⌊L/h⌋ + 1` horizontal segments
of length `L` (`grid_inter_box`), each of Hausdorff measure `L` (`hausdorff_segment`,
`hausdorff_hsegment`, by isometry). Subadditivity gives the bound. ∎

The bound depends on the box and the mesh only: not on the number of inputs, on the number of
configurations, or on any expansion property of a constraint graph. This answers the instruction
not to infer exponential interface measure from exponentially many configurations or from graph
expansion: an exponential interface needs `L/h ≥ 2^{Ω(n)}/L`, that is, an exponential box or an
exponentially fine mesh.

**Theorem G3** (`growth_iff_of_poly_bound`). If every decider of `L` in a class has separator
measure at most `q(|x|)` for a natural polynomial `q`, then `ExpanderGrowth` for the class holds
iff no device of the class decides `L`. *Proof.* A decider would give
`c₀ 2^{γ|x|} ≤ q(|x|)` at arbitrarily long inputs, contradicting `poly_lt_exp`. With no decider,
the statement holds vacuously. ∎

`meshGrowth_iff` combines the two for devices with polynomially bounded box side and inverse mesh
spacing. The frozen `ExpanderGrowth` takes `γ ∈ ℕ`, so `γ ≥ 1`, which is stronger than the
published real `γ > 0`. `ExpanderGrowthReal`, `expanderGrowth_toReal` and `meshGrowthReal_iff`
show that the conclusion does not depend on this choice.

Dependency edges: `expanderGrowth_const_iff_vacuity` re-derives `expanderGrowth_const_iff`, and
`expanderGrowthT_iff_vacuity` re-derives `expanderGrowthT_iff` for every temporal charge `T`. Both are
the case `q = 0` (constant fields). `expanderGrowth_SAT_exhaustive_false_vacuity` follows.
`mesh_class_decides_PARITY` shows the hypotheses are satisfiable by a class that decides `PARITY`.

**Bandlimited reading (paper proof, not formalized).** Suppose instead that the fields of
Definition L.2 are trigonometric polynomials of degree at most `K` in each variable with period
`L`. Let `u = Re ψ ≢ 0`. The frontier of `{u > 0}` lies in the zero set `Z(u)`. By Łojasiewicz's
structure theorem, `Z(u)` is a finite union of analytic arcs and points in the closed box. For an
arc, length is at most the total variation of `x` plus that of `y`. By the Banach indicatrix,
these are `∫ #(γ ∩ {x = s}) ds` and `∫ #(γ ∩ {y = t}) dt`. Arcs meet only at finitely many
points, so summing over arcs gives
`μH¹(Z(u) ∩ box) ≤ ∫₀^L #(Z ∩ {x = s}) ds + ∫₀^L #(Z ∩ {y = t}) dt`. For all but at most `2K`
values of `s`, `u(s,·)` is a nonzero trigonometric polynomial of degree `≤ K` (the exceptional
`s` are common zeros of its `y`-coefficients, themselves trigonometric polynomials of degree
`≤ K` in `s`), so it has at most `2K` zeros in a period. The exceptional values form a null set,
and an arc inside an exceptional line is counted by the other integral. The same holds for
horizontal lines. So `μH¹(Z(u) ∩ box) ≤ 2K L + 2K L = 4 K L`. With Part II's bandlimit, the degree
in a period is `K ≤ k_max L/(2π)` and `k_max ≲ E/(ħc)`, so the interface is at most
`(2/π) k_max L²`. That is polynomial in energy and size, and G3 applies again. If `u ≡ 0`, the
region is empty.

### G5 — The locality barrier (`PVNP.LocalityBarrier`)

A check system on variables `V` has checks `c` with support `supp c` and a local predicate.
`energy x` is the number of violated checks. Codewords have energy `0`.

**Theorem** (`barrier_path`, `grid_barrier`). Let `π : V → ℕ` spread each support over at most
`r + 1` consecutive values, let each variable lie in at most `q` supports, and let each slab
`π = s` contain at most `w` variables. Then any two codewords are joined by a path that flips one
variable at a time, and every state on it has energy at most `(r + 1) w q`. On the grid
`(Fin L)^{D+1}` with `π` the first coordinate, `w = L^D`. So the barrier is at most
`(r + 1) q n^{D/(D+1)}` in terms of `n = L^{D+1}` variables, which is sublinear.
*Proof.* Sweep the variables in order of `π` (`sweep`, `sweep_full`). At each step, the hybrid
state agrees with the target below the sweep front and with the source above it
(`sweep_sandwich`). A violated check must meet both sides, so it meets the slab at the front
or the `r` slabs after it. There are at most `(r + 1) w` such variables, each in at most `q`
checks (`energy_hybrid_le`). ∎

**Contrast** (`complete_barrier`, `completeCode_witness`). The complete-graph code (all pairwise
equalities) needs energy `⌊n/2⌋ ⌈n/2⌉` on every single-flip path between the two constant
codewords. So linear and quadratic barriers exist without locality, and locality removes them.

Consequence for I-32. A locked-expander basin with a linear violation barrier, as in the locking
picture of `prop:locked-expander-full`, cannot be realized by a bounded-range medium in any fixed
dimension. This is unconditional. Like the mesh bound, it is an upper bound on a geometric
quantity, not a lower bound on computation.

### Zero lattice cost and stationary = dynamic (`PVNP.ResourceTransfer`)

**Theorem** (`mem_P_TM_iff_oneBit`). `L ∈ P_TM` iff a uniform machine of Part II with **one
cell, one bit, radius 0, dimension 1** decides `L` at **lattice time 0**.
`lattice_zero_infinity`: every language has such a minimal device, or no polynomial uniform
device at all. `P_stat_eq_P_disc`, `P_stat_eq_P_TM`: stationary decision (time `0`) and dynamic
decision (polynomial time) give the same class.

This is the formal *spatial-to-temporal bypass* of item 4. It keeps the spatial dimension fixed
(`d = 1`) and the volume polynomial (one cell). It handles exponentially many configurations
without instantiating them simultaneously, it moves all computation into time (the encoder, a
charged polynomial-time machine), and it keeps the admissibility conditions of `def:wcc_machine`
(polynomial-time encoder, decoder and lattice maps). It refutes, unconditionally, every
proposition asserting that a confined uniform device needs growing volume, bits, radius or
lattice time for some polynomial-time language, including languages with maximal interface or
order (`PARITY`). It also refutes the reading of the dimensional lock as a lower bound on devices
rather than on simultaneous instantiation. A resource functional of the medium alone carries no
information beyond membership in `P_TM`. A functional that charges the encoder is Turing time up
to polynomial factors.

## 4. Resource functionals and trade-offs (item 3)

Let `Φ = T^α V^β E^γ B^δ` over a model whose resources include time `T`, volume `V`, energy
`E` and description or precision bits `B`.

1. **Time-blind functionals are trivial** (`α = 0`). Exhaustive search decides `SAT_dense` with
   polynomial `V, E, B` and exponential `T` (`satTM_decides`, `sat_decider_zero_separator`:
   interface `0`). So `inf Φ(SAT)` is polynomial, unconditionally. Any lower bound from such a
   `Φ` is false (`expanderGrowth_SAT_exhaustive_false`).
2. **Charged time, sound and complete model** (`α > 0`). By G1, `inf Φ(SAT_dense)` is
   superpolynomial iff `P_TM ≠ NP_TM`.
3. **The three readings of `inf_{r ∈ 𝓡} Φ(r, f_n)`**: uniform families (G1: the classical
   question); per length with the description charged (a circuit lower bound, `SAT_dense ∉ P/poly`:
   `expanderGrowthNU_SAT_iff`); per length with the description uncharged (false for every
   language: table lookup, `indicatorAmp`, `advice_bit_trivializes`).
4. **Does reducing one resource force another up?** For polynomial-time languages, no: all
   medium resources can be `O(1)` at once (`mem_P_TM_iff_oneBit`), with polynomial encoder time.
   Two unconditional trade-offs remain, and neither gives a lower bound for `SAT_dense`. The first
   is the light-cone bound (a standard remark, not formalized here): in dimension `d` with
   propagation radius `r`, the cell read at time `T` depends on at most `(2rT + 1)^d` cells, so a
   decision that depends on `V` cells needs `T ≥ (V^{1/d} − 1)/(2r)` steps. Exponential volume
   therefore costs exponential time.
   The second is Part II's capacity bound `N_updates ≤ K V T E⁴`, so energy and volume–time
   trade polynomially. Neither applies to a device that does not use exponential volume, and
   exhaustive search does not.

No functional proposed in Parts I–III achieves separation without one of: an uncharged resource
(F2), a restricted model (F1), or the classical question itself (F3).

## 5. Bypass attempts (item 4)

| Attempt | Preserves | Outcome | Refutes / obstruction |
|---|---|---|---|
| one-bit stationary device (`bitCell`) | `d = 1`, `V = 1`, admissibility, no simultaneous instantiation | succeeds for every `L ∈ P_TM` | any volume, bit, radius or lattice-time lower bound for a polynomial-time language in the uniform model; the "explicit state is a short witness" reading (already withdrawn in `sec:dim-lock`) |
| exhaustive search with uncharged time | `d`, `V` poly, interface `0` | decides `SAT_dense` | the time-blind reading of I-32 (`expanderGrowth_SAT_exhaustive_false`) |
| description access to the needle | query-model admissibility | finds the needle in `O(n)` | transfer of `needle_dimensional_lock` to description-access devices (relativization, F7) |
| simultaneous instantiation of `2ⁿ` configurations in polynomial volume | fixed `d` | fails | capacity (`lem:spatial_capacity`) and packing (`needle_dimensional_lock`): it needs exponential `V` or `k` |
| exponential interface with a polynomial mesh | Definition L.2 mesh | fails | `sep_le_mesh_real`: the interface is at most `2(⌊L/h⌋+1)L` |
| linear-barrier locked basin in a local medium | fixed `d`, range `r` | fails | `grid_barrier`: barrier `≤ (r+1) q n^{D/(D+1)}` |

## 6. Issue #102: I-2 and I-32 against the original definitions

* **Stationary-witness semantics** (`StationaryWitness`): the published L.3 is refuted
  (`published_L3_refuted`). With stationary decision, `P_stat = P_TM` (`P_stat_eq_P_TM`), so the
  stationary and dynamic readings are equivalent at polynomial resolution.
* **Mesh, rail and closure (Definition L.2):** under the mesh semantics with polynomial box and
  resolution, I-32 holds exactly when no admissible device decides the language
  (`meshGrowth_iff`). For a class that decides every polynomial-time language, this is
  `SAT_dense ∉` the class, which for a sound class is the classical question (G1).
* **Bandlimit:** the same conclusion, by the paper proof in § 3 (not formalized).
* **Positive-rate codes with linear distance; local violation barriers:** in a local medium of
  fixed dimension, no code, whatever its rate or distance, has a linear energy barrier
  (`grid_barrier`). Non-local codes can (`complete_barrier`).
* **Per-input interface lower bounds:** at most polynomial for mesh and bandlimited fields
  (`sep_le_mesh_real`; § 3). A per-input exponential bound needs exponential physical resources.
* **Topological and information-theoretic invariants:** off the grid lines, a mesh region in the
  box is a union of at most `(⌊L/h⌋+1)²` open cells (`CellConst`). The field is unconstrained on
  the grid lines, so no bound on components follows without a further hypothesis. One bit per
  input suffices for stationary decision (`mem_P_TM_iff_oneBit`). Neither is invariant under re-encoding (G4′), and an invariant one
  would be the classical question (G4).
* **I-2 (interaction order):** not invariant (`orderExcess_not_invariant`). Maximal order occurs in
  `P_TM` (`PARITY_no_threshold`).

**Result for #102.** There is no counterexample inside Definition L.2 to the *equivalence*
"I-32 ⟺ `P_TM ≠ NP_TM`": that equivalence stands (`obligations_core`). There is an unconditional
theorem that the *geometric* content of I-32 is empty under the mesh semantics (`meshGrowth_iff`),
and, by the paper proof, under the bandlimited semantics. Its remaining content is exactly class
non-membership. The exact remaining statement is `SAT_dense ∉ P_TM`.

## 7. Issues #100 and #101: universal transfer

The simulation theorems in both directions (`tmRep_poly`, `mem_P_TM_iff_oneBit`,
`P_stat_eq_P_TM`, `dimension_invariance`, `edge_complete_classes`, and `target_invariance` of
Phase XXX) preserve polynomial resources. A lower bound proved in any of these models would
transfer to unrestricted uniform deterministic computation, because each is sound and complete.
None is proved, and by G1 none can be proved without proving `P_TM ≠ NP_TM`. The diagonal
language `hierDiag` is outside `P_TM` (`hierDiag_not_mem_P_TM`, Phase XXXIII) but is not shown to
be in `NP_TM`. Exclusion from `P_TM` is not membership in `NP_TM`, and no separation follows.

## 8. Outcomes

* **A. Universal invariant.** The representation-independent invariant at polynomial resolution
  is membership in `P_TM` itself. All sound and complete models have polynomial class `P_TM`, and
  over any admissible family the languages of polynomial optimal cost are `P_TM`
  (`optimal_class`). By G4, any invariant that separates `SAT_dense` from a nontrivial
  polynomial-time language is equivalent to `P_TM ≠ NP_TM`. A superpolynomial bound on the
  optimal cost `inf_r C_r(SAT_dense)` is likewise equivalent to it (`optimal_lowerBound_iff`), as
  is the C9.3 invariant (`four_properties_iff`). The invariant exists, but whether it separates is
  the open question, and no weaker invariant can separate.
* **B. Unified obstruction.** Proved: G1 (dichotomy), G3 (vacuity), G4 (invariance–separation),
  G5 (locality), and the graph `obstruction_graph`, with the earlier obstructions as instances
  (`edge_*`). Assumptions: soundness of the model (Part II capacity) for G1; a polynomial a priori
  bound for G3; locality and fixed dimension for G5.
* **C. Restricted geometric results** (independent of P vs NP, unconditional): the mesh interface
  bound, the locality barrier, zero lattice cost and stationary = dynamic. They are upper bounds
  on geometric quantities, and they concern restricted devices.
* **D. Counterexamples.** The one-bit stationary device refutes volume, bit and lattice-time
  readings of the dimensional hypothesis. The time-uncharged exhaustive device refutes the
  time-blind I-32. The mesh bound shows that I-32 holds only vacuously under mesh semantics with
  polynomial resources.
* **E. Exact unresolved obstruction.** `SAT_dense ∉ P_TM`, equivalently
  `∀ c k, ∃ x, R c k x = false`. A proof must be non-relativizing (`relativization_barrier`), and
  so cannot come from the black-box lock alone. It must avoid the natural-proofs route; the cube
  interface is large and fails usefulness unconditionally (`bigInterface_not_useful`). It must be
  non-algebrizing (`no_algebraic_OR`).

## 9. Semantic audit (lean4-trojan-horse)

**New terminal theorems.** All new modules are in the axiom audit (standard axioms only) and in
the semantic audit roots (22 new roots, 72 in all). Seven independent contracts restate the main
theorems with the new definitions unfolded: `separating_invariant_iff`, `mem_P_TM_iff_oneBit`,
`sep_le_mesh_real`, `Rep.confinement_dichotomy`, `grid_barrier`, `four_properties_iff` and
`complete_barrier` (26 contracts in all). Non-vacuity witnesses:
`completeCode_witness`, `mesh_class_decides_PARITY`, `tmRep_poly`, `rdevRep_lowerBound`,
`parity_equiv_firstBit`. Possible circularity: `separating_invariant_iff`, `four_properties_iff`
and `optimal_lowerBound_iff` have `P_TM ≠ NP_TM` on one side of an `iff`. It is not assumed. The
backward directions use witnesses stated openly: the invariant `(· ∉ P_TM)`, the representation
`tmRep`, and the soundness hypothesis of the family. The forward directions are the substantive
ones. These theorems are equivalences. They say what a separation through an invariant, a
complete representation or an optimal cost would have to prove, and none of them proves one.

**Adversarial regression suite** (`lean/audit/semantic/AdversarialFixtures.lean`,
`check_adversarial.py`, run in CI). It contains 14 defective statements and 3 controls. All of
them compile. They are checked by the same inspector and bounded traversal as the PVNP roots.

| Result | Count | Fixtures |
|---|---|---|
| caught by scanner rules | 8 | hidden `True`, false premise, circular premise behind a negated conclusion, reflexive hardness predicate, empty device type, excluded-middle tautology, `iff` self-tautology, reflexive equality theorem |
| missed by the scanner, caught by contracts | 4 | circular through an equivalent premise (`SAT_dense ∉ P_TM ⊢ P_TM ≠ NP_TM`), weakened quantifier, drifted class, conditional presented as unconditional (instance hypothesis) |
| caught by nothing (false negatives) | 2 | vacuous quantification over an empty class, uncharged preprocessing |
| controls: true negatives | 1 | valid theorem `2 + 2 = 4` with matching contract |
| controls: soft false positives | 2 | legitimate constant accept flag and constant predicate (soft lambda and predicate rules) |
| hard false positives / inconclusive | 0 / 0 | — |

The excluded-middle fixture is also caught by its contract, which `#guard_msgs` enforces when the
fixture file compiles.

**First scanner defect: circularity behind a negation.** The inspector's
`conclusion_present_as_premise` missed `(h : P_TM ≠ NP_TM) : P_TM ≠ NP_TM`.
`forallTelescopeReducing` splits the negated conclusion into a premise `P_TM = NP_TM` and the
conclusion `False`, so the circular premise is never compared with `P_TM ≠ NP_TM`. Every circular
separation claim has this negated shape. The same splitting explains why `vacuous_separation`
reports a redundant `conclusion_present_as_premise` beside `empty_or_false_premise`: both sides
reduce to `False`. The PVNP traversal adds `conclusion_present_as_premise_unreduced`, which
compares the premises with the conclusion as written, up to reducible unfolding. It is soft, so it
reports without failing the audit. The PVNP copy of the inspector is otherwise unchanged. The fix
belongs upstream: [lean4-trojan-horse PR #12](https://github.com/rickyjreyes/lean4-trojan-horse/pull/12),
merged as `a091e8a`, adds the second comparison to `conclusion_present_as_premise` itself, at `.all`
transparency, and reports it once per theorem. Its fixtures are `assumedNegation`,
`assumedNegationAlias` (the conclusion is a definition that unfolds to the negated premise) and the
control `negationValid`. The upstream inspector before that merge misses both negated fixtures; the
patched one catches both. The PVNP copy keeps the soft supplementary rule and has not adopted the
upstream hard rule: adopting it requires a new full run of the semantic audit, which this phase
did not make.

**Second scanner defect: tautologies.** The inspector tests a theorem's conclusion for a literal
`True` only. Three fixtures state tautologies and passed it: `P ↔ P`, `SAT_dense = SAT_dense` and
`P_TM ≠ NP_TM ∨ P_TM = NP_TM`. The PVNP traversal adds `tautological_root_conclusion`, a hard rule.
It checks the listed terminal statements only, not their dependencies, where library lemmas such
as `Iff.refl`, `rfl` and `em` legitimately have these forms. It reports a statement whose
conclusion, after its premises, is `a ↔ a`, `a = a`, `a ∨ ¬ a` or `¬ a ∨ a`. The two sides are
compared syntactically. The first version compared them with `isDefEq` at reducible transparency,
and the control `2 + 2 = 4` caught a hard false positive: `isDefEq` evaluates numerals at every
transparency, so it reported `2 + 2 = 4` as `a = a`. Only the negation is unfolded, so `≠` and
`∉` count as negations. A long root list elaborates into nested `have` chunks, so the rule collects
the entries by walking the whole value. Its first version followed `List.cons`, found no entries in
`auditRoots`, and reported nothing. `summarize.py` therefore fails unless the rule reports a
positive number of entries checked; it checks all 72 PVNP roots and reports none. Upstream main has
since added a broader check (`reflexive_equality_predicate` and `reflexive_iff_predicate` on every
theorem conclusion, at `.all` transparency). That check also reports `rfl`-provable statements:
it flags upstream's own control `Fixtures.valid`, whose statement unfolds to `0 = 0`.

**The remaining false negatives are not syntactic.** Vacuous quantification `∀ f ∈ S, …` is a
defect exactly when `S` is empty, and emptiness of a definable class is undecidable in general.
The defence is an explicit non-vacuity witness; the new classes of this phase come with the
witnesses listed at the start of this section. Uncharged preprocessing is a property of the cost accounting of a model, not of the
shape of a statement. The defence is G2 (`uncharged_encoder_unsound`) together with contracts that
state the resource accounting. No scanner rule replaces either defence.

**The 19 inconclusive value-phase checks.** These are the proof-body checks that exhausted both
budgets in Phase XXXIV (`lift_galerkin_err`, `run_sat`, `ldBody_frame'`, `lprod_cost`, `pre_stA`,
`run_mloop`, `run_rloop`, `s1_vals`, `st1_vals`, `st4_vals`, `quin_congr`, `quin_scale`,
`fnlCoeff_congr`, `W_SAT_accepting_long`, `W_SAT_answer`, `W_SAT_decides`, `size_tableau`,
`U_galerkin`, `clipped_eq_galerkin`). They are value-phase checks: the `.all`-transparency `whnf`
of `inspectExpr` on large proof terms. See § 9.1 for the result of the third budget tier.

**What the audit does not show.** Compilation, standard axioms and a clean scanner report do not
establish mathematical correctness. Two of the fourteen defective fixtures pass every automatic
check, and four more are caught only because a contract states what the theorem should say. The
contracts and the paper derivations in this document are the independent checks.

### 9.1 Third budget tier

The traversal now gives a value phase that exhausts `retryBudget` (200,000) a third attempt under
`finalBudget` (2,000,000). A phase that fails that attempt too stays an `analysis_error`. It then
gets a structural check, a walk over the proof term without normalization, under `nodeBudget`.
The structural check is weaker and does not make the phase known.

Probe of the 19 value phases under the final budget (local, one process):

| Result | Declarations (time) |
|---|---|
| complete (10) | `size_tableau` (10.0 s), `ldBody_frame'` (14.2 s), `W_SAT_decides` (23.2 s), `W_SAT_accepting_long` (23.8 s), `W_SAT_answer` (23.8 s), `run_sat` (27.9 s), `lprod_cost` (43.6 s), `fnlCoeff_congr` (60.2 s), `lift_galerkin_err` (62.5 s), `clipped_eq_galerkin` (114.8 s) |
| budget exhausted (9) | `run_mloop` (87.7 s), `run_rloop` (91.1 s), `st1_vals` (104.1 s), `quin_scale` (106.8 s), `quin_congr` (108.0 s), `st4_vals` (108.8 s), `pre_stA` (114.5 s), `s1_vals` (116.9 s), `U_galerkin` (124.2 s) |

The structural check completes for all 19, in under 1 s each. Findings are soft only:

* `run_sat`: `constant_false_lambda` and `constant_false_lambda_normalized` in the value phase, and
  the structural `constant_false_lambda`. The structural walk finds exactly one constant-false
  lambda. It is an argument of `funext`, so it is one side of an equation between functions.
* `s1_vals`: the structural `constant_false_lambda`. The one constant-false lambda is the motive
  `fun _ => False` of an `Or.casesOn` elimination.

Both are proof-term constructions. A proof term cannot change the statement it proves, so a
constant lambda inside a proof is not a Trojan in the sense of the semantic audit. No hard rule
fires on any of the 19.

**Full run** of the final audit code (local; the traversal took 38 minutes):

* 57,787 declarations were visited from the bundle `auditRoots`. The bundle has 72 terminal
  statements. `summarize.py` lists 81 theorem roots, because it also counts 9 auxiliary
  constants of the bundle: six `auditRoots._proof_n`, `PVNP.Torus.ℓ2._proof_1`,
  `Real.instIsStrictOrderedRing` and `fact_one_le_two_ennreal`. Every root reaches only the
  standard axioms.
* All 26 contracts are definitionally equal. The root-statement rule checked 72 statements and
  reported none.
* No `PVNP` declaration has a hard finding or a `conclusion_present_as_premise_unreduced` finding.
* 46 phases completed on retry, 10 of them under the final budget. These are exactly the 10 that
  completed in the probe.
* 9 value phases stay unknown. These are exactly the 9 that exhausted the final budget in the
  probe, here after 105–149 s each. All 9 structural checks complete. The only finding among
  them is the soft structural `constant_false_lambda` of `s1_vals`.
* `summarize.py` exits 0.

The first full run with this code reported one contract mismatch, for `grid_barrier`. The
statement was correct: `example : ⟨contract⟩ := @grid_barrier` type-checks. The contract named
the universe `u_1`, but the declaration's universe parameter is `u_3`, because the module's
section variables `{V ι : Type*}` take `u_1` and `u_2`. `#trojan_contract` compares the stored
type, whose universe parameters are named, so the names must agree. After the fix, the contract
section was re-run on its own, and 26 of 26 contracts are definitionally equal. The figures above
combine that run with the traversal events of the full run; the traversal does not read the
contracts. Hosted CI runs the whole audit at the exact head of the pull request.

### 9.2 Local verification

* `lake build PVNP`: 7,513 jobs, success. The new modules compile without warnings.
* Axiom audit (`audit/AxiomAudit.lean`, `check_axioms.py`): 3,614 declarations, 95 of them new,
  only `propext`, `Classical.choice` and `Quot.sound`.
* Semantic audit: § 9.1.
* Adversarial suite (`check_adversarial.py`): passes. 8 caught by scanner rules, 4 more by
  contracts, 2 by nothing; controls 1 true negative, 2 soft false positives, 0 hard false
  positives; 0 inconclusive.
* Upstream (`lean4-trojan-horse` PR #12, merged as `a091e8a`, whose tree equals its head `767e13c`):
  locally at that head the fixtures and 69 unit tests pass, and the contract and taxonomy
  benchmarks, which use synthetic fixtures only, report 2 + 2 and 10 + 10 correct verdicts with no
  false positive or false negative; the hosted workflows (fixtures, tests, benchmarks, contract and
  source witness, census) passed at `767e13c`.
