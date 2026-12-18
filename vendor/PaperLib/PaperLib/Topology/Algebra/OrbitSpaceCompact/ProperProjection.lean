module

public import Mathlib.Topology.Instances.Rat
public import TauCeti.Topology.ContinuousMap.Precomp

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Group.ZPow
import TauCeti.GroupTheory.GroupAction.Orbit.IntUnits
import TauCeti.Topology.Maps.Proper.Basic

/-!
# Properness of Orbit Space Projections for Compact Group Actions

This module develops the orbital core operator `PaperLib.MulAction.orbitCore` for scalar, monoid,
and group actions, establishes closedness of saturations, openness of orbital cores, and properness
of the orbit quotient projection `Quotient.mk (MulAction.orbitRel G X)` for continuous actions of
compact groups `G` without assuming continuity of group inversion or separation axioms on `X`,
derives the resulting compact-open mapping space homeomorphism and equivalences for compactness,
$\sigma$-compactness, and the Lindelöf property on `MulAction.orbitRel.Quotient G X`, and exhibits
domain-authentic positive and negative witnesses on $\mathbb{R}$.

## Main declarations

- `PaperLib.MulAction.orbitCore`, `PaperLib.MulAction.orbitCore_iInter`,
  `PaperLib.MulAction.iUnion_smul_subset_iff_subset_orbitCore`,
  `PaperLib.MulAction.orbitCore_eq_self_iff`, `PaperLib.MulAction.compl_orbitCore`: the orbital
  core $\{x \in X \mid \forall g \in G,\, g \cdot x \in U\}$ of a subset $U \subseteq X$, together
  with its indexed intersection, saturation Galois adjunction, invariance fixed-point,
  complement–saturation duality, and `Set.kernImage` APIs.
- `PaperLib.MulAction.isCompact_orbit`, `PaperLib.MulAction.isClosed_orbit_of_t2Space`:
  compactness and Hausdorff closedness of orbits under continuous actions of compact spaces.
- `PaperLib.MulAction.isClosed_biUnion_smul_of_compactSpace`,
  `PaperLib.MulAction.isClosedMap_quotientMk_of_compactSpace`,
  `PaperLib.MulAction.isOpen_orbitCore`, `PaperLib.MulAction.exists_isOpen_orbit_subset`,
  `PaperLib.MulAction.isProperMap_quotientMk_of_compactSpace`: closed saturations, open orbital
  cores, invariant open neighborhoods of orbits, and properness of the orbit projection for
  continuous actions of compact groups without `[ContinuousInv G]`.
- `PaperLib.ContinuousMap.orbitRelQuotientHomeomorph`: compact-open homeomorphism between
  `C(MulAction.orbitRel.Quotient G X, Y)` and the subspace of continuous maps `C(X, Y)` factoring
  through the orbit projection.
- `PaperLib.IsProperMap.isLindelof_preimage`, `PaperLib.IsProperMap.lindelofSpace`: pullback of
  Lindelöf sets and spaces along proper maps without separation axioms.
- `PaperLib.MulAction.isCompact_preimage_quotientMk_iff`,
  `PaperLib.MulAction.isCompact_iff_exists_isCompact_image_quotientMk`,
  `PaperLib.MulAction.compactSpace_orbitRelQuotient_iff`,
  `PaperLib.MulAction.sigmaCompactSpace_orbitRelQuotient_iff`,
  `PaperLib.MulAction.lindelofSpace_orbitRelQuotient_iff`,
  `PaperLib.MulAction.weaklyLocallyCompactSpace_orbitRelQuotient`,
  `PaperLib.MulAction.locallyCompactSpace_orbitRelQuotient`: compactness, $\sigma$-compactness,
  Lindelöf, and local compactness transfers between $X$ and `MulAction.orbitRel.Quotient G X`.
- `PaperLib.MulAction.nontrivial_orbitRelQuotient_units_int_real`,
  `PaperLib.MulAction.isProperMap_quotientMk_units_int_real`,
  `PaperLib.MulAction.orbitCore_units_int_Ioo`,
  `PaperLib.AddAction.not_isProperMap_quotientMk_int_real`,
  `PaperLib.AddAction.not_isClosedMap_quotientMk_rat_real`,
  `PaperLib.AddAction.not_isProperMap_quotientMk_rat_real`: domain-authentic positive and negative
  witnesses on $\mathbb{R}$.

## Source correspondence

- `\label{sec:proper_projection}`: `PaperLib.MulAction.orbitCore`,
  `PaperLib.MulAction.isClosedMap_quotientMk_of_compactSpace`,
  `PaperLib.MulAction.isProperMap_quotientMk_of_compactSpace`,
  `PaperLib.ContinuousMap.orbitRelQuotientHomeomorph`,
  `PaperLib.MulAction.compactSpace_orbitRelQuotient_iff`,
  `PaperLib.MulAction.sigmaCompactSpace_orbitRelQuotient_iff`,
  `PaperLib.MulAction.lindelofSpace_orbitRelQuotient_iff`
- `\label{def:orbit_core_and_saturation}`: `PaperLib.MulAction.orbitCore`,
  `PaperLib.MulAction.orbitCore_def`, `PaperLib.MulAction.mem_orbitCore_iff`
- `\label{lem:orbit_core_basic}`: `PaperLib.MulAction.orbitCore_univ`,
  `PaperLib.MulAction.orbitCore_empty`, `PaperLib.MulAction.orbitCore_inter`,
  `PaperLib.MulAction.orbitCore_iInter`, `PaperLib.MulAction.orbitCore_mono`,
  `PaperLib.MulAction.orbitCore_eq_iInter_preimage`,
  `PaperLib.MulAction.mem_orbitCore_iff_orbit_subset`,
  `PaperLib.MulAction.iUnion_smul_subset_iff_subset_orbitCore`,
  `PaperLib.MulAction.orbitCore_subset`, `PaperLib.MulAction.smul_mem_orbitCore`,
  `PaperLib.MulAction.orbitCore_idem`, `PaperLib.MulAction.subset_orbitCore_iff`,
  `PaperLib.MulAction.orbitCore_eq_self_iff`, `PaperLib.MulAction.orbitCore_eq_iInter_smul`,
  `PaperLib.MulAction.compl_orbitCore`, `PaperLib.MulAction.preimage_kernImage_quotientMk`,
  `PaperLib.MulAction.image_orbitCore_eq_kernImage_quotientMk`
- `\label{thm:compact_orbit_closed_proper_projection}`: `PaperLib.MulAction.isCompact_orbit`,
  `PaperLib.MulAction.isClosed_orbit_of_t2Space`,
  `PaperLib.MulAction.isClosed_biUnion_smul_of_compactSpace`,
  `PaperLib.MulAction.isClosedMap_quotientMk_of_compactSpace`,
  `PaperLib.MulAction.isOpen_orbitCore`, `PaperLib.MulAction.exists_isOpen_orbit_subset`,
  `PaperLib.MulAction.isProperMap_quotientMk_of_compactSpace`,
  `PaperLib.ContinuousMap.orbitRelQuotientHomeomorph`,
  `PaperLib.ContinuousMap.orbitRelQuotientHomeomorph_def`,
  `PaperLib.ContinuousMap.orbitRelQuotientHomeomorph_apply`,
  `PaperLib.ContinuousMap.orbitRelQuotientHomeomorph_symm_apply_mk`
- `\label{thm:compact_sigma_compact_lindelof_orbit_space}`:
  `PaperLib.IsProperMap.isLindelof_preimage`, `PaperLib.IsProperMap.lindelofSpace`,
  `PaperLib.MulAction.isCompact_preimage_quotientMk_iff`,
  `PaperLib.MulAction.isCompact_iff_exists_isCompact_image_quotientMk`,
  `PaperLib.MulAction.compactSpace_orbitRelQuotient_iff`,
  `PaperLib.MulAction.sigmaCompactSpace_orbitRelQuotient_iff`,
  `PaperLib.MulAction.lindelofSpace_orbitRelQuotient_iff`,
  `PaperLib.MulAction.weaklyLocallyCompactSpace_orbitRelQuotient`,
  `PaperLib.MulAction.locallyCompactSpace_orbitRelQuotient`
- `\label{prop:proper_projection_non_tautology}`:
  `PaperLib.MulAction.nontrivial_orbitRelQuotient_units_int_real`,
  `PaperLib.MulAction.isProperMap_quotientMk_units_int_real`,
  `PaperLib.MulAction.orbitCore_units_int_Ioo`,
  `PaperLib.AddAction.instAddActionIntReal`, `PaperLib.AddAction.vadd_int_real_def`,
  `PaperLib.AddAction.instContinuousVAddIntReal`, `PaperLib.AddAction.instAddActionRatReal`,
  `PaperLib.AddAction.vadd_rat_real_def`, `PaperLib.AddAction.instContinuousVAddRatReal`,
  `PaperLib.AddAction.not_isProperMap_quotientMk_int_real`,
  `PaperLib.AddAction.not_isClosedMap_quotientMk_rat_real`,
  `PaperLib.AddAction.not_isProperMap_quotientMk_rat_real`
-/

public section

open Filter Function Set Topology
open scoped Pointwise

namespace PaperLib.MulAction

open _root_.MulAction

section OrbitCoreSMul

/-- The orbital core `{x ∈ X | ∀ g : G, g • x ∈ U}` of a subset `U ⊆ X` under a scalar action
of `G` on `X`, consisting of all points whose `G`-translates remain inside `U`. -/
@[expose] def orbitCore (G : Type*) {X : Type*} [SMul G X] (U : Set X) : Set X :=
  {x : X | ∀ g : G, g • x ∈ U}

/-- Explicit set-comprehension characterization of `PaperLib.MulAction.orbitCore`. -/
theorem orbitCore_def (G : Type*) {X : Type*} [SMul G X] (U : Set X) :
    orbitCore G U = {x : X | ∀ g : G, g • x ∈ U} :=
  rfl

/-- Under any scalar action of `G` on `X`, the orbital core of `Set.univ` is `Set.univ`. -/
@[simp, grind =]
theorem orbitCore_univ (G : Type*) {X : Type*} [SMul G X] :
    orbitCore G (Set.univ : Set X) = Set.univ := by
  ext x
  simp [orbitCore_def]

/-- Under a scalar action of a nonempty type `G` on `X`, the orbital core of `∅` is `∅`. -/
@[simp, grind =]
theorem orbitCore_empty (G : Type*) {X : Type*} [SMul G X] [Nonempty G] :
    orbitCore G (∅ : Set X) = ∅ := by
  ext x
  simp [orbitCore_def]

variable {G X : Type*} [SMul G X]

/-- Membership characterization for `PaperLib.MulAction.orbitCore`: a point `x` lies in
`PaperLib.MulAction.orbitCore G U` if and only if `g • x ∈ U` for every `g : G`. -/
@[grind =]
theorem mem_orbitCore_iff {U : Set X} {x : X} :
    x ∈ orbitCore G U ↔ ∀ g : G, g • x ∈ U :=
  Iff.rfl

/-- Under a scalar action of `G` on `X`, `PaperLib.MulAction.orbitCore G` commutes with binary
intersections. -/
@[simp, grind =]
theorem orbitCore_inter (U V : Set X) :
    orbitCore G (U ∩ V) = orbitCore G U ∩ orbitCore G V := by
  ext x
  simp [mem_orbitCore_iff, forall_and]

/-- Under a scalar action of `G` on `X`, `PaperLib.MulAction.orbitCore G` commutes with arbitrary
indexed intersections. -/
@[simp, grind =]
theorem orbitCore_iInter {ι : Sort*} (U : ι → Set X) :
    orbitCore G (⋂ i, U i) = ⋂ i, orbitCore G (U i) := by
  ext x
  simp only [mem_orbitCore_iff, mem_iInter]
  exact forall_comm

/-- Monotonicity of `PaperLib.MulAction.orbitCore` with respect to set inclusion. -/
theorem orbitCore_mono {U V : Set X} (hUV : U ⊆ V) :
    orbitCore G U ⊆ orbitCore G V :=
  fun _ hx g ↦ hUV (hx g)

/-- The orbital core of `U` equals the intersection of the preimages `(g • ·) ⁻¹' U`. -/
theorem orbitCore_eq_iInter_preimage (U : Set X) :
    orbitCore G U = ⋂ g : G, (g • ·) ⁻¹' U := by
  ext x
  simp [mem_orbitCore_iff]

/-- A point belongs to `PaperLib.MulAction.orbitCore G U` if and only if its `G`-orbit is
contained in `U`. -/
theorem mem_orbitCore_iff_orbit_subset {U : Set X} {x : X} :
    x ∈ orbitCore G U ↔ orbit G x ⊆ U :=
  Set.range_subset_iff.symm

/-- Galois adjunction between `G`-saturation and the orbital core under a scalar action: the
saturation `⋃ g : G, g • S` is contained in `U` if and only if `S` is contained in
`PaperLib.MulAction.orbitCore G U`. -/
theorem iUnion_smul_subset_iff_subset_orbitCore {S U : Set X} :
    (⋃ g : G, g • S) ⊆ U ↔ S ⊆ orbitCore G U :=
  ⟨fun h _ hx g ↦ h (mem_iUnion_of_mem g (smul_mem_smul_set hx)),
    fun h ↦ iUnion_subset fun g ↦ smul_set_subset_iff.mpr fun _ hx ↦ h hx g⟩

end OrbitCoreSMul

section OrbitCoreMonoid

variable {M X : Type*} [Monoid M] [_root_.MulAction M X]

/-- For a monoid action, the orbital core of `U` is contained in `U`. -/
theorem orbitCore_subset {U : Set X} : orbitCore M U ⊆ U :=
  fun x hx ↦ one_smul M x ▸ hx 1

/-- The orbital core `PaperLib.MulAction.orbitCore M U` is closed under scalar multiplication by
`M`. -/
theorem smul_mem_orbitCore {U : Set X} {x : X} (m : M) (hx : x ∈ orbitCore M U) :
    m • x ∈ orbitCore M U :=
  fun g ↦ mul_smul g m x ▸ hx (g * m)

/-- For a monoid action of `M` on `X`, the orbital core operator `PaperLib.MulAction.orbitCore M`
is idempotent. -/
@[simp, grind =]
theorem orbitCore_idem (U : Set X) :
    orbitCore M (orbitCore M U) = orbitCore M U :=
  Subset.antisymm orbitCore_subset fun _ hx m ↦ smul_mem_orbitCore m hx

/-- An `M`-invariant subset `s ⊆ X` is contained in `PaperLib.MulAction.orbitCore M U` if and
only if it is contained in `U`. -/
theorem subset_orbitCore_iff {s U : Set X} (hs : ∀ m : M, ∀ x ∈ s, m • x ∈ s) :
    s ⊆ orbitCore M U ↔ s ⊆ U :=
  ⟨fun h ↦ h.trans orbitCore_subset, fun h _ hx m ↦ h (hs m _ hx)⟩

/-- Under a monoid action, a subset `U ⊆ X` equals `PaperLib.MulAction.orbitCore M U` if and only
if `U` is closed under scalar multiplication by `M`. -/
theorem orbitCore_eq_self_iff {U : Set X} :
    orbitCore M U = U ↔ ∀ m : M, ∀ x ∈ U, m • x ∈ U :=
  ⟨fun h m _ hx ↦ mem_orbitCore_iff.mp (h.symm ▸ hx) m,
    fun h ↦ Subset.antisymm orbitCore_subset fun x hx m ↦ h m x hx⟩

end OrbitCoreMonoid

section OrbitCoreGroup

variable {G X : Type*} [Group G] [_root_.MulAction G X]

/-- For a group action, the orbital core of `U` equals the intersection `⋂ g : G, g • U` of all
pointwise `G`-translates of `U`. -/
theorem orbitCore_eq_iInter_smul (U : Set X) :
    orbitCore G U = ⋂ g : G, g • U := by
  ext x
  simp only [mem_orbitCore_iff, mem_iInter, mem_smul_set_iff_inv_smul_mem]
  exact ⟨fun h g ↦ h g⁻¹, fun h g ↦ inv_inv g ▸ h g⁻¹⟩

/-- For a group action, the complement of `PaperLib.MulAction.orbitCore G U` equals the
`G`-saturation `⋃ g : G, g • Uᶜ` of the complement of `U`. -/
theorem compl_orbitCore (U : Set X) :
    (orbitCore G U)ᶜ = ⋃ g : G, g • Uᶜ := by
  ext x
  simp only [mem_compl_iff, mem_orbitCore_iff, not_forall, mem_iUnion,
    mem_smul_set_iff_inv_smul_mem]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by simpa only [inv_inv] using hg⟩, fun ⟨g, hg⟩ ↦ ⟨g⁻¹, hg⟩⟩

/-- Pulling the kernel image of `U` along the orbit projection back to `X` recovers
`PaperLib.MulAction.orbitCore G U`. -/
theorem preimage_kernImage_quotientMk (U : Set X) :
    Quotient.mk (orbitRel G X) ⁻¹' Set.kernImage (Quotient.mk (orbitRel G X)) U =
      orbitCore G U := by
  refine Subset.antisymm (fun x hx g ↦ ?_) (fun x hx ↦ ?_)
  · have hsub : Quotient.mk (orbitRel G X) ⁻¹' {Quotient.mk (orbitRel G X) x} ⊆ U :=
      Set.subset_kernImage_iff.mp (singleton_subset_iff.mpr hx)
    exact hsub (orbitRel.Quotient.quotient_smul_eq (g := g) (a := x))
  · change Quotient.mk (orbitRel G X) x ∈ Set.kernImage (Quotient.mk (orbitRel G X)) U
    refine singleton_subset_iff.mp (Set.subset_kernImage_iff.mpr fun y hy ↦ ?_)
    obtain ⟨g, rfl⟩ := Quotient.exact hy
    exact hx g

/-- Pushing `PaperLib.MulAction.orbitCore G U` to the orbit quotient produces the kernel image of
`U` along the orbit projection. -/
theorem image_orbitCore_eq_kernImage_quotientMk (U : Set X) :
    Quotient.mk (orbitRel G X) '' orbitCore G U =
      Set.kernImage (Quotient.mk (orbitRel G X)) U := by
  rw [← preimage_kernImage_quotientMk, Quotient.mk_surjective.image_preimage]

end OrbitCoreGroup

section CompactOrbit

variable {M X : Type*} [SMul M X] [TopologicalSpace M] [CompactSpace M] [TopologicalSpace X]
  [ContinuousSMul M X]

/-- Under a continuous scalar action of a compact space `M` on `X`, every orbit is compact. -/
theorem isCompact_orbit (x : X) : IsCompact (orbit M x) :=
  isCompact_range (continuous_id.smul continuous_const)

/-- Under a continuous scalar action of a compact space `M` on a Hausdorff space `X`, every orbit
is closed. -/
theorem isClosed_orbit_of_t2Space [T2Space X] (x : X) : IsClosed (orbit M x) :=
  (isCompact_orbit x).isClosed

end CompactOrbit

section ProperOrbitProjection

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X]
  [_root_.MulAction G X] [ContinuousSMul G X]

/-- If a compact group `G` acts continuously on a topological space `X` (without assuming
continuity of inversion on `G` or separation on `X`), the `G`-saturation `⋃ g : G, g • F` of any
closed subset `F ⊆ X` is closed. -/
theorem isClosed_biUnion_smul_of_compactSpace {F : Set X} (hF : IsClosed F) :
    IsClosed (⋃ g : G, g • F) := by
  have heq : (⋃ g : G, g • F) = Prod.snd '' ((fun gx : G × X ↦ gx.1 • gx.2) ⁻¹' F) := by
    ext x
    simp only [mem_iUnion, mem_smul_set_iff_inv_smul_mem, mem_image, Prod.exists, mem_preimage,
      exists_eq_right]
    exact ⟨fun ⟨g, hg⟩ ↦ ⟨g⁻¹, hg⟩,
      fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by simpa only [inv_inv] using hg⟩⟩
  rw [heq]
  exact isClosedMap_snd_of_compactSpace _ (hF.preimage continuous_smul)

/-- For a continuous action of a compact group `G` on `X` (without assuming `[ContinuousInv G]` or
separation on `X`), the orbit projection `Quotient.mk (MulAction.orbitRel G X)` is a closed
map. -/
theorem isClosedMap_quotientMk_of_compactSpace :
    IsClosedMap (Quotient.mk (orbitRel G X)) := by
  intro F hF
  rw [← isOpenQuotientMap_quotientMk.isQuotientMap.isClosed_preimage]
  have hpre : Quotient.mk (orbitRel G X) ⁻¹' (Quotient.mk (orbitRel G X) '' F) =
      ⋃ g : G, (g • ·) '' F :=
    quotient_preimage_image_eq_union_mul F
  rw [hpre]
  simpa only [image_smul] using isClosed_biUnion_smul_of_compactSpace hF

/-- For a continuous action of a compact group `G` on `X`, the orbital core
`PaperLib.MulAction.orbitCore G U` of any open subset `U ⊆ X` is open. -/
theorem isOpen_orbitCore {U : Set X} (hU : IsOpen U) : IsOpen (orbitCore G U) := by
  rw [← isClosed_compl_iff, compl_orbitCore]
  exact isClosed_biUnion_smul_of_compactSpace hU.isClosed_compl

/-- Every open neighborhood `U` of an orbit `MulAction.orbit G x` under a continuous action of a
compact group `G` contains a `G`-invariant open subset `W` with `MulAction.orbit G x ⊆ W ⊆ U`. -/
theorem exists_isOpen_orbit_subset {x : X} {U : Set X} (hU : IsOpen U) (hx : orbit G x ⊆ U) :
    ∃ W : Set X, IsOpen W ∧ (∀ g : G, ∀ y ∈ W, g • y ∈ W) ∧ orbit G x ⊆ W ∧ W ⊆ U :=
  ⟨orbitCore G U, isOpen_orbitCore hU, fun g _ hy ↦ smul_mem_orbitCore g hy,
    (subset_orbitCore_iff fun g _ hy ↦ mem_orbit_of_mem_orbit g hy).mpr hx, orbitCore_subset⟩

/-- For a continuous action of a compact group `G` on `X` (without assuming `[ContinuousInv G]` or
separation on `X`), the orbit projection `Quotient.mk (MulAction.orbitRel G X)` is a proper
map. -/
theorem isProperMap_quotientMk_of_compactSpace :
    IsProperMap (Quotient.mk (orbitRel G X)) := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨continuous_quotient_mk', isClosedMap_quotientMk_of_compactSpace, fun q ↦ ?_⟩
  induction q using Quotient.inductionOn with | h y =>
  have hfib : Quotient.mk (orbitRel G X) ⁻¹' {Quotient.mk (orbitRel G X) y} = orbit G y := by
    ext x
    simp [Quotient.eq, orbitRel_apply]
  rw [hfib]
  exact isCompact_orbit y

end ProperOrbitProjection

end PaperLib.MulAction

namespace PaperLib.ContinuousMap

open _root_.ContinuousMap

section OrbitRelQuotientHomeomorph

variable (G : Type*) {X Y : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [ContinuousSMul G X]

/-- Homeomorphism for the compact-open topologies between `C(MulAction.orbitRel.Quotient G X, Y)`
and the subspace of continuous maps in `C(X, Y)` that factor through the orbit projection
`Quotient.mk (MulAction.orbitRel G X)`. -/
@[expose] noncomputable def orbitRelQuotientHomeomorph :
    C(MulAction.orbitRel.Quotient G X, Y) ≃ₜ
      {g : C(X, Y) // Function.FactorsThrough g (Quotient.mk (MulAction.orbitRel G X))} :=
  homeomorphFactorsThrough ⟨Quotient.mk (MulAction.orbitRel G X), continuous_quotient_mk'⟩
    PaperLib.MulAction.isProperMap_quotientMk_of_compactSpace Quotient.mk_surjective

/-- Explicit characterization of `PaperLib.ContinuousMap.orbitRelQuotientHomeomorph` via
`ContinuousMap.homeomorphFactorsThrough`. -/
theorem orbitRelQuotientHomeomorph_def :
    orbitRelQuotientHomeomorph G (X := X) (Y := Y) =
      homeomorphFactorsThrough ⟨Quotient.mk (MulAction.orbitRel G X), continuous_quotient_mk'⟩
        PaperLib.MulAction.isProperMap_quotientMk_of_compactSpace Quotient.mk_surjective :=
  rfl

variable {G}

/-- Evaluation of `PaperLib.ContinuousMap.orbitRelQuotientHomeomorph`: it sends a continuous map
on the orbit quotient to its precomposition with the orbit projection. -/
@[simp, grind =]
theorem orbitRelQuotientHomeomorph_apply (f : C(MulAction.orbitRel.Quotient G X, Y)) :
    (orbitRelQuotientHomeomorph G f : C(X, Y)) =
      f.comp ⟨Quotient.mk (MulAction.orbitRel G X), continuous_quotient_mk'⟩ := by
  rw [orbitRelQuotientHomeomorph_def, homeomorphFactorsThrough_apply]

/-- Evaluating the inverse of `PaperLib.ContinuousMap.orbitRelQuotientHomeomorph` at an orbit
class `Quotient.mk (MulAction.orbitRel G X) x` recovers `g.1 x`. -/
@[simp, grind =]
theorem orbitRelQuotientHomeomorph_symm_apply_mk
    (g : {g : C(X, Y) // Function.FactorsThrough g (Quotient.mk (MulAction.orbitRel G X))})
    (x : X) :
    (orbitRelQuotientHomeomorph G).symm g (Quotient.mk (MulAction.orbitRel G X) x) = g.1 x := by
  rw [orbitRelQuotientHomeomorph_def]
  exact homeomorphFactorsThrough_symm_apply_comp
    ⟨Quotient.mk (MulAction.orbitRel G X), continuous_quotient_mk'⟩
    PaperLib.MulAction.isProperMap_quotientMk_of_compactSpace Quotient.mk_surjective g x

end OrbitRelQuotientHomeomorph

end PaperLib.ContinuousMap

namespace PaperLib.IsProperMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

/-- The preimage of a Lindelöf set along a proper map is Lindelöf, without separation axioms. -/
theorem isLindelof_preimage (hf : _root_.IsProperMap f) {K : Set Y} (hK : IsLindelof K) :
    IsLindelof (f ⁻¹' K) := by
  intro ℱ hne hcnt hℱ
  have hmap : Filter.map f ℱ ≤ 𝓟 K := by
    rwa [map_le_iff_le_comap, comap_principal]
  obtain ⟨y, hyK, hy⟩ := hK hmap
  obtain ⟨x, rfl, hx⟩ := hf.clusterPt_of_mapClusterPt hy
  exact ⟨x, hyK, hx⟩

/-- The domain of a proper map to a Lindelöf space is Lindelöf, without separation axioms. -/
theorem lindelofSpace [LindelofSpace Y] (hf : _root_.IsProperMap f) : LindelofSpace X :=
  ⟨by
    simpa only [Set.preimage_univ] using
      PaperLib.IsProperMap.isLindelof_preimage hf isLindelof_univ⟩

end PaperLib.IsProperMap

namespace PaperLib.MulAction

open _root_.MulAction

section CompactnessEquivalences

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X]
  [_root_.MulAction G X] [ContinuousSMul G X]

/-- Under a continuous action of a compact group `G`, the preimage of `K` in `X` under the orbit
projection is compact if and only if `K` is compact in `MulAction.orbitRel.Quotient G X`. -/
@[simp, grind =]
theorem isCompact_preimage_quotientMk_iff {K : Set (orbitRel.Quotient G X)} :
    IsCompact (Quotient.mk (orbitRel G X) ⁻¹' K) ↔ IsCompact K := by
  refine ⟨fun h ↦ ?_, isProperMap_quotientMk_of_compactSpace.isCompact_preimage⟩
  have himg : IsCompact
      (Quotient.mk (orbitRel G X) '' (Quotient.mk (orbitRel G X) ⁻¹' K)) :=
    h.image (continuous_quotient_mk' (s := orbitRel G X))
  rwa [Quotient.mk_surjective.image_preimage] at himg

/-- A subset `K` of `MulAction.orbitRel.Quotient G X` under a continuous action of a compact group
`G` is compact if and only if it is the image of a compact subset `L ⊆ X`. -/
theorem isCompact_iff_exists_isCompact_image_quotientMk {K : Set (orbitRel.Quotient G X)} :
    IsCompact K ↔ ∃ L : Set X, IsCompact L ∧ Quotient.mk (orbitRel G X) '' L = K := by
  refine ⟨fun hK ↦ ⟨Quotient.mk (orbitRel G X) ⁻¹' K,
    isCompact_preimage_quotientMk_iff.mpr hK, Quotient.mk_surjective.image_preimage K⟩, ?_⟩
  rintro ⟨L, hL, rfl⟩
  exact hL.image continuous_quotient_mk'

/-- For a continuous action of a compact group `G` on `X`, the orbit quotient
`MulAction.orbitRel.Quotient G X` is compact if and only if `X` is compact. -/
theorem compactSpace_orbitRelQuotient_iff :
    CompactSpace (orbitRel.Quotient G X) ↔ CompactSpace X :=
  ⟨fun _ ↦ (isProperMap_quotientMk_of_compactSpace (G := G) (X := X)).compactSpace,
    fun _ ↦ inferInstance⟩

/-- For a continuous action of a compact group `G` on `X`, the orbit quotient
`MulAction.orbitRel.Quotient G X` is $\sigma$-compact if and only if `X` is $\sigma$-compact. -/
theorem sigmaCompactSpace_orbitRelQuotient_iff :
    SigmaCompactSpace (orbitRel.Quotient G X) ↔ SigmaCompactSpace X := by
  refine ⟨fun _ ↦ (isProperMap_quotientMk_of_compactSpace (G := G) (X := X)).sigmaCompactSpace,
    fun _ ↦ ?_⟩
  rw [← isSigmaCompact_univ_iff, ← Quotient.mk_surjective.range_eq]
  exact isSigmaCompact_range continuous_quotient_mk'

/-- For a continuous action of a compact group `G` on `X`, the orbit quotient
`MulAction.orbitRel.Quotient G X` is Lindelöf if and only if `X` is Lindelöf. -/
theorem lindelofSpace_orbitRelQuotient_iff :
    LindelofSpace (orbitRel.Quotient G X) ↔ LindelofSpace X :=
  ⟨fun _ ↦ PaperLib.IsProperMap.lindelofSpace
      (isProperMap_quotientMk_of_compactSpace (G := G) (X := X)),
    fun _ ↦ inferInstance⟩

end CompactnessEquivalences

section LocallyCompact

variable {G X : Type*} [Group G] [TopologicalSpace X] [_root_.MulAction G X]
  [ContinuousConstSMul G X]

/-- The orbit quotient of a weakly locally compact space by a group acting by homeomorphisms is
weakly locally compact. -/
theorem weaklyLocallyCompactSpace_orbitRelQuotient [WeaklyLocallyCompactSpace X] :
    WeaklyLocallyCompactSpace (orbitRel.Quotient G X) :=
  isOpenQuotientMap_quotientMk.weaklyLocallyCompactSpace

/-- The orbit quotient of a locally compact space by a group acting by homeomorphisms is locally
compact. -/
theorem locallyCompactSpace_orbitRelQuotient [LocallyCompactSpace X] :
    LocallyCompactSpace (orbitRel.Quotient G X) :=
  isOpenQuotientMap_quotientMk.locallyCompactSpace

end LocallyCompact

section PositiveWitnesses

/-- The orbit space `MulAction.orbitRel.Quotient ℤˣ ℝ` of the sign action of `ℤˣ` on `ℝ` is
nontrivial. -/
theorem nontrivial_orbitRelQuotient_units_int_real : Nontrivial (orbitRel.Quotient ℤˣ ℝ) := by
  refine ⟨Quotient.mk (orbitRel ℤˣ ℝ) 0, Quotient.mk (orbitRel ℤˣ ℝ) 1, fun h ↦ ?_⟩
  have horb := orbitRel_intUnits_iff.mp (Quotient.exact h)
  norm_num at horb

/-- Positive properness witness: the sign action of the compact group `ℤˣ` on `ℝ` induces a proper
orbit projection `ℝ → MulAction.orbitRel.Quotient ℤˣ ℝ`. -/
theorem isProperMap_quotientMk_units_int_real :
    IsProperMap (Quotient.mk (orbitRel ℤˣ ℝ)) :=
  isProperMap_quotientMk_of_compactSpace

/-- Explicit orbital core calculation for the sign action of `ℤˣ` on `ℝ`: the `ℤˣ`-core of
`(-1, 2)` is the symmetric open interval `(-1, 1)`. -/
theorem orbitCore_units_int_Ioo :
    orbitCore ℤˣ (Set.Ioo (-1 : ℝ) 2) = Set.Ioo (-1 : ℝ) 1 := by
  ext x
  simp only [mem_orbitCore_iff, mem_Ioo]
  constructor
  · intro hx
    have h1 := hx 1
    have hm1 := hx (-1)
    simp only [one_smul, Units.smul_def, Units.val_neg, Units.val_one, zsmul_eq_mul,
      Int.cast_neg, Int.cast_one, neg_one_mul] at h1 hm1
    exact ⟨h1.1, by linarith⟩
  · rintro ⟨hx1, hx2⟩ u
    obtain rfl | rfl := Int.units_eq_one_or u
    · simp only [one_smul]
      exact ⟨hx1, by linarith⟩
    · simp only [Units.smul_def, Units.val_neg, Units.val_one, zsmul_eq_mul, Int.cast_neg,
        Int.cast_one, neg_one_mul]
      exact ⟨by linarith, by linarith⟩

end PositiveWitnesses

end PaperLib.MulAction

namespace PaperLib.AddAction

open _root_.AddAction

/-- Scoped additive translation action of `ℤ` on `ℝ` given by `n +ᵥ x = (n : ℝ) + x`. -/
noncomputable scoped instance instAddActionIntReal : _root_.AddAction ℤ ℝ :=
  _root_.AddAction.compHom ℝ (Int.castAddHom ℝ)

/-- Explicit formula for the scoped translation action of `ℤ` on `ℝ`. -/
theorem vadd_int_real_def (n : ℤ) (x : ℝ) : n +ᵥ x = (n : ℝ) + x :=
  rfl

/-- Joint continuity of the scoped translation action of `ℤ` on `ℝ`. -/
scoped instance instContinuousVAddIntReal : ContinuousVAdd ℤ ℝ where
  continuous_vadd :=
    (continuous_of_discreteTopology.comp continuous_fst).add continuous_snd

/-- Scoped additive translation action of `ℚ` on `ℝ` given by `q +ᵥ x = (q : ℝ) + x`. -/
noncomputable scoped instance instAddActionRatReal : _root_.AddAction ℚ ℝ :=
  _root_.AddAction.compHom ℝ (Rat.castHom ℝ).toAddMonoidHom

/-- Explicit formula for the scoped translation action of `ℚ` on `ℝ`. -/
theorem vadd_rat_real_def (q : ℚ) (x : ℝ) : q +ᵥ x = (q : ℝ) + x :=
  rfl

/-- Joint continuity of the scoped translation action of `ℚ` on `ℝ`. -/
scoped instance instContinuousVAddRatReal : ContinuousVAdd ℚ ℝ where
  continuous_vadd :=
    (Rat.continuous_coe_real.comp continuous_fst).add continuous_snd

/-- Negative witness: for the non-compact discrete group `ℤ` acting continuously by translation on
`ℝ`, the orbit projection `ℝ → AddAction.orbitRel.Quotient ℤ ℝ` is not proper because its fibers
are unbounded. -/
theorem not_isProperMap_quotientMk_int_real :
    ¬ IsProperMap (Quotient.mk (orbitRel ℤ ℝ)) := by
  intro h
  have hcomp : IsCompact
      (Quotient.mk (orbitRel ℤ ℝ) ⁻¹' {Quotient.mk (orbitRel ℤ ℝ) (0 : ℝ)}) :=
    h.isCompact_preimage isCompact_singleton
  obtain ⟨B, hB⟩ := hcomp.bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt B
  have hmem : (n : ℝ) ∈ Quotient.mk (orbitRel ℤ ℝ) ⁻¹'
      {Quotient.mk (orbitRel ℤ ℝ) (0 : ℝ)} := by
    simp only [mem_preimage, mem_singleton_iff, Quotient.eq, orbitRel_apply, mem_orbit_iff]
    exact ⟨(n : ℤ), by simp [vadd_int_real_def]⟩
  exact (not_le_of_gt hn) (hB hmem)

/-- Negative witness: for the non-compact group `ℚ` acting continuously by translation on `ℝ`, the
orbit projection `ℝ → AddAction.orbitRel.Quotient ℚ ℝ` is not even a closed map because the
`ℚ`-saturation of `{0}` is dense yet omits irrational numbers. -/
theorem not_isClosedMap_quotientMk_rat_real :
    ¬ IsClosedMap (Quotient.mk (orbitRel ℚ ℝ)) := by
  intro h
  have hcl : IsClosed
      (Quotient.mk (orbitRel ℚ ℝ) ⁻¹' (Quotient.mk (orbitRel ℚ ℝ) '' {(0 : ℝ)})) :=
    (h {(0 : ℝ)} isClosed_singleton).preimage continuous_quotient_mk'
  have heq : Quotient.mk (orbitRel ℚ ℝ) ⁻¹'
      (Quotient.mk (orbitRel ℚ ℝ) '' {(0 : ℝ)}) = Set.range ((↑) : ℚ → ℝ) := by
    ext x
    simp [Quotient.eq, orbitRel_apply, mem_orbit_iff, vadd_rat_real_def]
  rw [heq] at hcl
  have huniv : Set.range ((↑) : ℚ → ℝ) = Set.univ :=
    hcl.closure_eq.symm.trans Rat.denseRange_cast.closure_eq
  obtain ⟨z, hz, -, -⟩ := exists_irrational_btwn (zero_lt_one' ℝ)
  exact hz (huniv ▸ mem_univ z)

/-- Negative witness: for the non-compact group `ℚ` acting continuously by translation on `ℝ`, the
orbit projection `ℝ → AddAction.orbitRel.Quotient ℚ ℝ` is not proper because it fails to be a
closed map. -/
theorem not_isProperMap_quotientMk_rat_real :
    ¬ IsProperMap (Quotient.mk (orbitRel ℚ ℝ)) :=
  fun h ↦ not_isClosedMap_quotientMk_rat_real h.isClosedMap

end PaperLib.AddAction
