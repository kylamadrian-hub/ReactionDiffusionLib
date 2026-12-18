module

public import PaperLib.Topology.Metrizable.HilbertCube
public import Mathlib.Topology.TietzeExtension
public import TauCeti.Topology.MetricSpace.Kuratowski

import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Absolute Retracts, Absolute Extensors, and Dugundji's Extension Theorem

This module develops topological retracts, subset retracts, absolute extensors for metrizable
spaces ($\mathrm{AE}(\mathcal{M})$), and absolute retracts for metrizable spaces
($\mathrm{AR}(\mathcal{M})$) in infinite-dimensional topology:

1. **Topological and subset retracts** (`TopologicalSpace.IsRetract`,
   `TopologicalSpace.IsSubsetRetract`): inclusion-retraction pairs, subset retractions, section
   embeddings, product closure, hereditary topological invariants, and witnesses.
2. **Absolute extensors and Borsuk's absolute retracts**: $\mathrm{AE}(\mathcal{M})$ and
   $\mathrm{AR}(\mathcal{M})$ predicates, retract/homeomorphism/product stability, subset-retract
   characterization, and `TietzeExtension` bridge.
3. **Dugundji's extension theorem**: cross-universe continuous extension with convex-hull image
   containment from closed subsets of metrizable spaces into nonempty convex subsets of locally
   convex real vector spaces.
4. **Wojdysławski's closed-in-convex-hull isometric embedding**: closed embedding of any metric
   space $Y$ into the convex hull of its `TauCeti.kuratowskiEmbedding` image in
   $Y \to_b \mathbb{R}$.
5. **Borsuk–Dugundji characterization and Hilbert-cube equivalences**: equivalence of
   $\mathrm{AR}(\mathcal{M})$ with metrizable $\mathrm{AE}(\mathcal{M})$, cross-universe retract and
   product closure, metrizable convex-subset realizations, and compact characterizations via
   `TopologicalSpace.HilbertCube` and `TietzeExtension`.

## Main declarations

- `TopologicalSpace.IsRetract`, `TopologicalSpace.isRetract_iff`,
  `TopologicalSpace.IsSubsetRetract`, `TopologicalSpace.isSubsetRetract_iff`: space-level and
  subset retract predicates.
- `TopologicalSpace.IsAbsoluteExtensorForMetrizable`,
  `TopologicalSpace.isAbsoluteExtensorForMetrizable_iff`: absolute extensor property for metrizable
  spaces.
- `TopologicalSpace.IsAbsoluteRetractForMetrizable`,
  `TopologicalSpace.isAbsoluteRetractForMetrizable_iff`,
  `TopologicalSpace.isAbsoluteRetractForMetrizable_iff_isSubsetRetract_range`: Borsuk's absolute
  retract property and its closed-image subset-retract characterization.
- `TopologicalSpace.dugundji_extension_of_convex`, `TopologicalSpace.dugundji_extension_space`:
  Dugundji's extension theorem with convex-hull range containment for locally convex real
  topological vector spaces.
- `TopologicalSpace.isClosed_preimage_range_kuratowskiEmbedding_convexHull`,
  `TopologicalSpace.isClosedEmbedding_kuratowskiEmbedding_convexHull`: Wojdysławski's
  closed-in-convex-hull embedding theorem for `TauCeti.kuratowskiEmbedding`.
- `TopologicalSpace.IsAbsoluteRetractForMetrizable.exists_extension`,
  `TopologicalSpace.isAbsoluteRetractForMetrizable_iff_isAbsoluteExtensorForMetrizable`:
  the Borsuk–Dugundji theorem identifying $\mathrm{AR}(\mathcal{M})$ with metrizable
  $\mathrm{AE}(\mathcal{M})$ and establishing cross-universe extension.
- `TopologicalSpace.isAbsoluteRetractForMetrizable_iff_isRetract_hilbertCube`,
  `TopologicalSpace.isAbsoluteRetractForMetrizable_iff_tietzeExtension`: characterizations of
  compact metrizable absolute retracts via `TopologicalSpace.HilbertCube` and `TietzeExtension`.
-/

@[expose] public section

open BoundedContinuousFunction Filter Function Metric Set Topology
open scoped Uniformity

universe u v w

namespace TopologicalSpace

/-! ### 1. Topological and Subset Retracts -/

/-- A topological space $Y$ is a retract of a topological space $X$ if there exist continuous maps
$i : C(Y, X)$ and $r : C(X, Y)$ satisfying $r \circ i = \mathrm{id}_Y$. -/
def IsRetract (Y : Type*) [TopologicalSpace Y] (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ (i : C(Y, X)) (r : C(X, Y)), r.comp i = ContinuousMap.id Y

/-- Definitional characterization of `TopologicalSpace.IsRetract` via continuous inclusion and
retraction maps. -/
@[grind =]
lemma isRetract_iff {Y : Type*} [TopologicalSpace Y] {X : Type*} [TopologicalSpace X] :
    IsRetract Y X ↔ ∃ (i : C(Y, X)) (r : C(X, Y)), r.comp i = ContinuousMap.id Y :=
  Iff.rfl

/-- A subset $s$ of a topological space $X$ (equipped with the subspace topology) is a subset
retract of $X$ if there exists a continuous map $r : C(X, s)$ fixing $s$ pointwise, i.e.
$r(x) = x$ for every $x \in s$. -/
def IsSubsetRetract {X : Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  ∃ r : C(X, s), ∀ x : s, r x = x

/-- Definitional characterization of `TopologicalSpace.IsSubsetRetract` via continuous retractions
fixing the subspace pointwise. -/
@[grind =]
lemma isSubsetRetract_iff {X : Type*} [TopologicalSpace X] {s : Set X} :
    IsSubsetRetract s ↔ ∃ r : C(X, s), ∀ x : s, r x = x :=
  Iff.rfl

/-- Every subset retract $s \subseteq X$ is a topological retract of $X$ via subtype inclusion. -/
theorem IsSubsetRetract.isRetract {X : Type*} [TopologicalSpace X] {s : Set X}
    (h : IsSubsetRetract s) : IsRetract ↥s X :=
  let ⟨r, hr⟩ := h
  ⟨⟨Subtype.val, continuous_subtype_val⟩, r, ContinuousMap.ext hr⟩

/-- Every subset retract of a Hausdorff ($T_2$) topological space is closed. -/
theorem IsSubsetRetract.isClosed_of_t2Space {X : Type*} [TopologicalSpace X] [T2Space X]
    {s : Set X} (h : IsSubsetRetract s) : IsClosed s := by
  obtain ⟨r, hr⟩ := h
  have h_eq : s = {x : X | (r x : X) = x} :=
    Set.ext fun x ↦ ⟨fun hx ↦ congrArg Subtype.val (hr ⟨x, hx⟩), fun hx ↦ hx ▸ (r x).2⟩
  rw [h_eq]
  exact isClosed_eq (continuous_subtype_val.comp r.continuous) continuous_id

/-- For any continuous maps $i : C(Y, X)$ and $r : C(X, Y)$ satisfying $r \circ i = \mathrm{id}_Y$,
the section $i$ is a topological embedding. -/
theorem isEmbedding_of_comp_eq_id {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {i : C(Y, X)} {r : C(X, Y)} (h : r.comp i = ContinuousMap.id Y) :
    Topology.IsEmbedding i :=
  Function.LeftInverse.isEmbedding (fun y ↦ congr($(h) y)) r.continuous i.continuous

/-- For any continuous maps $i : C(Y, X)$ and $r : C(X, Y)$ into a Hausdorff space $X$ satisfying
$r \circ i = \mathrm{id}_Y$, the range $i(Y)$ is closed in $X$. -/
theorem isClosed_range_of_comp_eq_id {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [T2Space X] {i : C(Y, X)} {r : C(X, Y)} (h : r.comp i = ContinuousMap.id Y) :
    IsClosed (Set.range i) := by
  have h_eq : Set.range i = {x : X | i (r x) = x} := by
    ext x
    exact ⟨by rintro ⟨y, rfl⟩; exact congrArg i congr($(h) y), fun hx ↦ ⟨r x, hx⟩⟩
  rw [h_eq]
  exact isClosed_eq (i.continuous.comp r.continuous) continuous_id

/-- For any continuous maps $i : C(Y, X)$ and $r : C(X, Y)$ into a Hausdorff space $X$ satisfying
$r \circ i = \mathrm{id}_Y$, the section $i$ is a closed topological embedding. -/
theorem isClosedEmbedding_of_comp_eq_id {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [T2Space X] {i : C(Y, X)} {r : C(X, Y)} (h : r.comp i = ContinuousMap.id Y) :
    Topology.IsClosedEmbedding i :=
  ⟨isEmbedding_of_comp_eq_id h, isClosed_range_of_comp_eq_id h⟩

/-- For any continuous maps $i : C(Y, X)$ and $r : C(X, Y)$ satisfying $r \circ i = \mathrm{id}_Y$,
the image $i(Y)$ is a subset retract of $X$. -/
theorem isSubsetRetract_range_of_comp_eq_id {Y X : Type*} [TopologicalSpace Y]
    [TopologicalSpace X] {i : C(Y, X)} {r : C(X, Y)} (h : r.comp i = ContinuousMap.id Y) :
    IsSubsetRetract (Set.range i) := by
  refine ⟨⟨fun x ↦ ⟨i (r x), mem_range_self (r x)⟩,
    (i.continuous.comp r.continuous).subtype_mk _⟩, ?_⟩
  rintro ⟨_, y, rfl⟩
  exact Subtype.ext (congrArg i congr($(h) y))

/-- Every topological space is a retract of itself via the identity map. -/
@[simp]
theorem IsRetract.refl (X : Type*) [TopologicalSpace X] : IsRetract X X :=
  ⟨ContinuousMap.id X, ContinuousMap.id X, rfl⟩

/-- Transitivity of topological retracts: if $Z$ is a retract of $Y$ and $Y$ is a retract of $X$,
then $Z$ is a retract of $X$. -/
theorem IsRetract.trans {Z : Type*} [TopologicalSpace Z] {Y : Type*} [TopologicalSpace Y]
    {X : Type*} [TopologicalSpace X] (hZY : IsRetract Z Y) (hYX : IsRetract Y X) :
    IsRetract Z X := by
  obtain ⟨i₁, r₁, hr₁⟩ := hZY
  obtain ⟨i₂, r₂, hr₂⟩ := hYX
  exact ⟨i₂.comp i₁, r₁.comp r₂, ContinuousMap.ext fun z ↦
    (congrArg r₁ congr($(hr₂) (i₁ z))).trans congr($(hr₁) z)⟩

/-- If $Y$ is homeomorphic to $X$, then $Y$ is a retract of $X$. -/
theorem IsRetract.of_homeomorph {Y : Type*} [TopologicalSpace Y] {X : Type*} [TopologicalSpace X]
    (e : Y ≃ₜ X) : IsRetract Y X :=
  ⟨(e : C(Y, X)), (e.symm : C(X, Y)), by ext y; simp⟩

/-- Homeomorphisms on both factors preserve `TopologicalSpace.IsRetract`. -/
theorem isRetract_congr {Y₁ Y₂ X₁ X₂ : Type*} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    [TopologicalSpace X₁] [TopologicalSpace X₂] (eY : Y₁ ≃ₜ Y₂) (eX : X₁ ≃ₜ X₂) :
    IsRetract Y₁ X₁ ↔ IsRetract Y₂ X₂ :=
  ⟨fun h ↦ (IsRetract.of_homeomorph eY.symm).trans (h.trans (IsRetract.of_homeomorph eX)),
   fun h ↦ (IsRetract.of_homeomorph eY).trans (h.trans (IsRetract.of_homeomorph eX.symm))⟩

/-- Binary Cartesian products preserve `TopologicalSpace.IsRetract`. -/
theorem IsRetract.prod {Y₁ : Type*} [TopologicalSpace Y₁] {X₁ : Type*} [TopologicalSpace X₁]
    {Y₂ : Type*} [TopologicalSpace Y₂] {X₂ : Type*} [TopologicalSpace X₂]
    (h₁ : IsRetract Y₁ X₁) (h₂ : IsRetract Y₂ X₂) :
    IsRetract (Y₁ × Y₂) (X₁ × X₂) := by
  obtain ⟨i₁, r₁, hr₁⟩ := h₁
  obtain ⟨i₂, r₂, hr₂⟩ := h₂
  refine ⟨i₁.prodMap i₂, r₁.prodMap r₂, ?_⟩
  ext ⟨y₁, y₂⟩
  · exact congr($(hr₁) y₁)
  · exact congr($(hr₂) y₂)

/-- Arbitrary indexed Cartesian products preserve `TopologicalSpace.IsRetract`. -/
theorem IsRetract.pi {ι : Type*} {Y : ι → Type*} {X : ι → Type*}
    [∀ a, TopologicalSpace (Y a)] [∀ a, TopologicalSpace (X a)]
    (h : ∀ a, IsRetract (Y a) (X a)) :
    IsRetract (∀ a, Y a) (∀ a, X a) := by
  choose i r hr using h
  refine ⟨⟨fun y a ↦ i a (y a),
      continuous_pi fun a ↦ (i a).continuous.comp (continuous_apply a)⟩,
    ⟨fun x a ↦ r a (x a),
      continuous_pi fun a ↦ (r a).continuous.comp (continuous_apply a)⟩,
    ContinuousMap.ext fun y ↦ funext fun a ↦ congr($(hr a) (y a))⟩

/-- A retract of a nonempty topological space is nonempty. -/
theorem IsRetract.nonempty {Y : Type*} [TopologicalSpace Y] {X : Type*} [TopologicalSpace X]
    [Nonempty X] (h : IsRetract Y X) : Nonempty Y :=
  let ⟨_, r, _⟩ := h
  Nonempty.map r inferInstance

/-- If a nonempty topological space $Y$ is a retract of $X$, then $X$ is nonempty. -/
theorem IsRetract.nonempty_right {Y : Type*} [TopologicalSpace Y] {X : Type*}
    [TopologicalSpace X] [Nonempty Y] (h : IsRetract Y X) : Nonempty X :=
  let ⟨i, _, _⟩ := h
  Nonempty.map i inferInstance

/-- A retract of a compact topological space is compact. -/
theorem IsRetract.compactSpace {Y : Type*} [TopologicalSpace Y] {X : Type*} [TopologicalSpace X]
    [CompactSpace X] (h : IsRetract Y X) : CompactSpace Y :=
  let ⟨i, r, hri⟩ := h
  (show Function.Surjective r from fun y ↦ ⟨i y, congr($(hri) y)⟩).compactSpace r.continuous

/-- A retract of a connected topological space is connected. -/
theorem IsRetract.connectedSpace {Y : Type*} [TopologicalSpace Y] {X : Type*}
    [TopologicalSpace X] [ConnectedSpace X] (h : IsRetract Y X) : ConnectedSpace Y :=
  let ⟨i, r, hri⟩ := h
  (show Function.Surjective r from fun y ↦ ⟨i y, congr($(hri) y)⟩).connectedSpace r.continuous

/-- A retract of a path-connected topological space is path-connected. -/
theorem IsRetract.pathConnectedSpace {Y : Type*} [TopologicalSpace Y] {X : Type*}
    [TopologicalSpace X] [PathConnectedSpace X] (h : IsRetract Y X) : PathConnectedSpace Y :=
  let ⟨i, r, hri⟩ := h
  (show Function.Surjective r from fun y ↦ ⟨i y, congr($(hri) y)⟩).pathConnectedSpace r.continuous

/-- A retract of a Hausdorff ($T_2$) topological space is Hausdorff. -/
theorem IsRetract.t2Space {Y : Type*} [TopologicalSpace Y] {X : Type*} [TopologicalSpace X]
    [T2Space X] (h : IsRetract Y X) : T2Space Y :=
  let ⟨_, _, hri⟩ := h
  (isEmbedding_of_comp_eq_id hri).t2Space

/-- A retract of a metrizable space is metrizable, since the right-invertible inclusion is a
topological embedding. -/
theorem IsRetract.metrizableSpace {Y : Type*} [TopologicalSpace Y] {X : Type*}
    [TopologicalSpace X] [MetrizableSpace X] (h : IsRetract Y X) : MetrizableSpace Y :=
  let ⟨_, _, hri⟩ := h
  (isEmbedding_of_comp_eq_id hri).metrizableSpace

/-- A retract of a `TietzeExtension` space satisfies `TietzeExtension`. -/
theorem IsRetract.tietzeExtension {Y : Type v} [TopologicalSpace Y] {X : Type w}
    [TopologicalSpace X] [TietzeExtension.{u, w} X] (h : IsRetract Y X) :
    TietzeExtension.{u, v} Y :=
  let ⟨i, r, hri⟩ := h
  TietzeExtension.of_retract i r hri

/-- Positive concrete witness: the closed unit interval $[0, 1]$ is a subset retract of
$\mathbb{R}$ via clamping projection `Set.projIcc`. -/
theorem isSubsetRetract_unitInterval_real : IsSubsetRetract (Set.Icc (0 : ℝ) 1) :=
  ⟨⟨Set.projIcc 0 1 zero_le_one, continuous_projIcc⟩,
   fun x ↦ Set.projIcc_of_mem zero_le_one x.2⟩

/-- Negative concrete witness: the open unit interval $(0, 1)$ is not a subset retract of
$\mathbb{R}$. -/
theorem not_isSubsetRetract_Ioo_real : ¬ IsSubsetRetract (Set.Ioo (0 : ℝ) 1) := by
  intro h
  have h0 : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (zero_ne_one' ℝ)]
    exact Set.left_mem_Icc.mpr zero_le_one
  rw [h.isClosed_of_t2Space.closure_eq] at h0
  exact lt_irrefl 0 h0.1

/-- Nontrivial positive witness for `TopologicalSpace.IsSubsetRetract`. -/
theorem exists_nontrivial_isSubsetRetract :
    ∃ (X : Type) (tX : TopologicalSpace X) (s : Set X),
      Nontrivial X ∧ Nontrivial ↥s ∧ @IsSubsetRetract X tX s :=
  ⟨ℝ, inferInstance, Set.Icc (0 : ℝ) 1, inferInstance,
   ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩,
    fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩,
   isSubsetRetract_unitInterval_real⟩

/-- Nontrivial negative witness for `TopologicalSpace.IsSubsetRetract`. -/
theorem exists_nontrivial_not_isSubsetRetract :
    ∃ (X : Type) (tX : TopologicalSpace X) (s : Set X),
      Nontrivial X ∧ Nontrivial ↥s ∧ ¬ @IsSubsetRetract X tX s :=
  ⟨ℝ, inferInstance, Set.Ioo (0 : ℝ) 1, inferInstance,
   ⟨⟨1 / 4, by norm_num⟩, ⟨1 / 2, by norm_num⟩,
    fun h ↦ by have hv := congrArg Subtype.val h; norm_num at hv⟩,
   not_isSubsetRetract_Ioo_real⟩

/-- Positive concrete witness: the unit interval $[0, 1]$ is a retract of $\mathbb{R}$ via clamping
projection `Set.projIcc`. -/
theorem isRetract_unitInterval_real : IsRetract (Set.Icc (0 : ℝ) 1) ℝ :=
  isSubsetRetract_unitInterval_real.isRetract

/-- Negative concrete witness: the discrete two-point space `Bool` is not a retract of the
connected unit interval $[0, 1]$. -/
theorem not_isRetract_bool_unitInterval : ¬ IsRetract Bool (Set.Icc (0 : ℝ) 1) := by
  rintro ⟨i, r, hri⟩
  have : PreconnectedSpace (Set.Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  exact Bool.noConfusion ((congr($(hri) true)).symm.trans
    ((r.continuous.isConst_of_preconnectedSpace _ _).trans congr($(hri) false)))

/-- Nontrivial positive witness for `TopologicalSpace.IsRetract`. -/
theorem exists_nontrivial_isRetract :
    ∃ (Y X : Type) (tY : TopologicalSpace Y) (tX : TopologicalSpace X),
      Nontrivial Y ∧ Nontrivial X ∧ @IsRetract Y tY X tX :=
  ⟨Set.Icc (0 : ℝ) 1, ℝ, inferInstance, inferInstance,
   ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩,
    fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩,
   inferInstance, isRetract_unitInterval_real⟩

/-- Nontrivial negative witness for `TopologicalSpace.IsRetract`. -/
theorem exists_nontrivial_not_isRetract :
    ∃ (Y X : Type) (tY : TopologicalSpace Y) (tX : TopologicalSpace X),
      Nontrivial Y ∧ Nontrivial X ∧ ¬ @IsRetract Y tY X tX :=
  ⟨Bool, Set.Icc (0 : ℝ) 1, inferInstance, inferInstance, inferInstance,
   ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩,
    fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩,
   not_isRetract_bool_unitInterval⟩

/-! ### 2. Absolute Extensors and Absolute Retracts for Metrizable Spaces -/

/-- A topological space $Y$ in `Type v` is an absolute extensor for metrizable spaces
($\mathrm{AE}(\mathcal{M})$) if every continuous map $f : C(s, Y)$ defined on a closed subset $s$
of a metrizable space $Z$ in `Type v` extends to a global continuous map $F : C(Z, Y)$ with
$F|_s = f$. -/
def IsAbsoluteExtensorForMetrizable (Y : Type v) [TopologicalSpace Y] : Prop :=
  ∀ (Z : Type v) [TopologicalSpace Z] [MetrizableSpace Z] (s : Set Z),
    IsClosed s → ∀ f : C(s, Y), ∃ F : C(Z, Y), F.restrict s = f

/-- Definitional characterization of `TopologicalSpace.IsAbsoluteExtensorForMetrizable`. -/
@[grind =]
lemma isAbsoluteExtensorForMetrizable_iff (Y : Type v) [TopologicalSpace Y] :
    IsAbsoluteExtensorForMetrizable Y ↔
      ∀ (Z : Type v) [TopologicalSpace Z] [MetrizableSpace Z] (s : Set Z),
        IsClosed s → ∀ f : C(s, Y), ∃ F : C(Z, Y), F.restrict s = f :=
  Iff.rfl

/-- Every absolute extensor for metrizable spaces is nonempty, witnessed by extending the unique
continuous map on the empty closed subset of `ULift Unit`. -/
theorem IsAbsoluteExtensorForMetrizable.nonempty {Y : Type v} [TopologicalSpace Y]
    (hY : IsAbsoluteExtensorForMetrizable Y) : Nonempty Y := by
  let f₀ : C((∅ : Set (ULift.{v} Unit)), Y) :=
    ⟨fun x ↦ False.elim x.2, continuous_of_discreteTopology⟩
  obtain ⟨F, _⟩ := hY (ULift.{v} Unit) ∅ isClosed_empty f₀
  exact ⟨F ⟨()⟩⟩

/-- Retracts within `Type v` preserve `TopologicalSpace.IsAbsoluteExtensorForMetrizable`. -/
theorem IsAbsoluteExtensorForMetrizable.of_retract {Y X : Type v} [TopologicalSpace Y]
    [TopologicalSpace X] (hX : IsAbsoluteExtensorForMetrizable X) (hYX : IsRetract Y X) :
    IsAbsoluteExtensorForMetrizable Y := by
  obtain ⟨i, r, hri⟩ := hYX
  intro Z _ _ s hs f
  obtain ⟨G, hG⟩ := hX Z s hs (i.comp f)
  exact ⟨r.comp G, ContinuousMap.ext fun z ↦
    (congrArg r congr($(hG) z)).trans congr($(hri) (f z))⟩

/-- Homeomorphisms within `Type v` preserve `TopologicalSpace.IsAbsoluteExtensorForMetrizable`. -/
theorem IsAbsoluteExtensorForMetrizable.of_homeomorph {X Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (hX : IsAbsoluteExtensorForMetrizable X) :
    IsAbsoluteExtensorForMetrizable Y :=
  hX.of_retract (IsRetract.of_homeomorph e.symm)

/-- Homeomorphic spaces in `Type v` simultaneously satisfy or fail
`TopologicalSpace.IsAbsoluteExtensorForMetrizable`. -/
theorem isAbsoluteExtensorForMetrizable_congr {X Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IsAbsoluteExtensorForMetrizable X ↔ IsAbsoluteExtensorForMetrizable Y :=
  ⟨IsAbsoluteExtensorForMetrizable.of_homeomorph e,
   IsAbsoluteExtensorForMetrizable.of_homeomorph e.symm⟩

/-- Binary products preserve `TopologicalSpace.IsAbsoluteExtensorForMetrizable`. -/
theorem IsAbsoluteExtensorForMetrizable.prod {X Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (hX : IsAbsoluteExtensorForMetrizable X)
    (hY : IsAbsoluteExtensorForMetrizable Y) :
    IsAbsoluteExtensorForMetrizable (X × Y) := by
  intro Z _ _ s hs f
  obtain ⟨F₁, hF₁⟩ := hX Z s hs (ContinuousMap.fst.comp f)
  obtain ⟨F₂, hF₂⟩ := hY Z s hs (ContinuousMap.snd.comp f)
  refine ⟨F₁.prodMk F₂, ?_⟩
  ext z
  · exact congr(Prod.fst ($(hF₁) z, $(hF₂) z))
  · exact congr(Prod.snd ($(hF₁) z, $(hF₂) z))

/-- Arbitrary `Type v`-indexed products preserve
`TopologicalSpace.IsAbsoluteExtensorForMetrizable`. -/
theorem IsAbsoluteExtensorForMetrizable.pi {ι : Type v} {Y : ι → Type v}
    [∀ i, TopologicalSpace (Y i)] (hY : ∀ i, IsAbsoluteExtensorForMetrizable (Y i)) :
    IsAbsoluteExtensorForMetrizable (∀ i, Y i) := by
  intro Z _ _ s hs f
  choose F hF using fun i ↦ hY i Z s hs ((ContinuousMap.eval i).comp f)
  exact ⟨ContinuousMap.pi F, ContinuousMap.ext fun z ↦ funext fun i ↦ congr($(hF i) z)⟩

/-- Every `TietzeExtension.{v, v}` space is an absolute extensor for metrizable spaces in `Type v`,
since every metrizable space is normal. -/
theorem IsAbsoluteExtensorForMetrizable.of_tietzeExtension {Y : Type v} [TopologicalSpace Y]
    [TietzeExtension.{v, v} Y] : IsAbsoluteExtensorForMetrizable Y := by
  intro Z _ _ s hs f
  let : MetricSpace Z := metrizableSpaceMetric Z
  exact f.exists_restrict_eq hs

/-- Borsuk's canonical definition of an absolute retract for metrizable spaces
($\mathrm{AR}(\mathcal{M})$): $Y$ is metrizable and every closed topological embedding
$e : Y \to Z$ into a metrizable space $Z$ in `Type v` admits a continuous retraction
$r : C(Z, Y)$ satisfying $r(e(y)) = y$ for all $y \in Y$. -/
def IsAbsoluteRetractForMetrizable (Y : Type v) [TopologicalSpace Y] : Prop :=
  MetrizableSpace Y ∧
    ∀ (Z : Type v) [TopologicalSpace Z] [MetrizableSpace Z] (e : Y → Z),
      Topology.IsClosedEmbedding e → ∃ r : C(Z, Y), ∀ y : Y, r (e y) = y

/-- Definitional characterization of `TopologicalSpace.IsAbsoluteRetractForMetrizable`. -/
@[grind =]
lemma isAbsoluteRetractForMetrizable_iff (Y : Type v) [TopologicalSpace Y] :
    IsAbsoluteRetractForMetrizable Y ↔
      MetrizableSpace Y ∧
        ∀ (Z : Type v) [TopologicalSpace Z] [MetrizableSpace Z] (e : Y → Z),
          Topology.IsClosedEmbedding e → ∃ r : C(Z, Y), ∀ y : Y, r (e y) = y :=
  Iff.rfl

/-- Subset-retraction characterization of `TopologicalSpace.IsAbsoluteRetractForMetrizable`: $Y$ is
an absolute retract for metrizable spaces if and only if $Y$ is metrizable and for every metrizable
space $Z$ in `Type v` and every closed topological embedding $e : Y \to Z$, the closed image $e(Y)$
is a subset retract of $Z$. -/
theorem isAbsoluteRetractForMetrizable_iff_isSubsetRetract_range (Y : Type v)
    [TopologicalSpace Y] :
    IsAbsoluteRetractForMetrizable Y ↔
      MetrizableSpace Y ∧
        ∀ (Z : Type v) [TopologicalSpace Z] [MetrizableSpace Z] (e : Y → Z),
          Topology.IsClosedEmbedding e → IsSubsetRetract (Set.range e) := by
  refine ⟨fun ⟨hmet, hY⟩ ↦ ⟨hmet, fun Z _ _ e he ↦ ?_⟩,
    fun ⟨hmet, hY⟩ ↦ ⟨hmet, fun Z _ _ e he ↦ ?_⟩⟩
  · obtain ⟨r, hr⟩ := hY Z e he
    exact isSubsetRetract_range_of_comp_eq_id (i := ⟨e, he.continuous⟩) (r := r)
      (ContinuousMap.ext hr)
  · obtain ⟨r, hr⟩ := hY Z e he
    let e_homeo : Y ≃ₜ Set.range e := he.isEmbedding.toHomeomorph
    exact ⟨(e_homeo.symm : C(Set.range e, Y)).comp r, fun y ↦
      (congrArg e_homeo.symm (hr (e_homeo y))).trans (e_homeo.symm_apply_apply y)⟩

/-- Every absolute retract for metrizable spaces is metrizable. -/
theorem IsAbsoluteRetractForMetrizable.metrizableSpace {Y : Type v} [TopologicalSpace Y]
    (hY : IsAbsoluteRetractForMetrizable Y) : MetrizableSpace Y :=
  hY.1

/-- Every absolute retract for metrizable spaces is nonempty, since an empty space embeds as a
closed subset into the nonempty metrizable space `ULift Unit`, which admits no map back. -/
theorem IsAbsoluteRetractForMetrizable.nonempty {Y : Type v} [TopologicalSpace Y]
    (hY : IsAbsoluteRetractForMetrizable Y) : Nonempty Y := by
  by_contra h_empty
  rw [not_nonempty_iff] at h_empty
  have he : Topology.IsClosedEmbedding (isEmptyElim : Y → ULift.{v} Unit) :=
    Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      continuous_of_discreteTopology (fun y ↦ isEmptyElim y) fun s _ ↦ by
        have h_eq : isEmptyElim '' s = (∅ : Set (ULift.{v} Unit)) :=
          Set.eq_empty_of_forall_notMem fun _ ⟨y, _, _⟩ ↦ isEmptyElim y
        exact h_eq ▸ isClosed_empty
  obtain ⟨r, _⟩ := hY.2 (ULift.{v} Unit) isEmptyElim he
  exact isEmptyElim (r ⟨()⟩)

/-- Every metrizable absolute extensor for metrizable spaces is an absolute retract for metrizable
spaces. -/
theorem isAbsoluteRetractForMetrizable_of_metrizableSpace_of_extensor {Y : Type v}
    [TopologicalSpace Y] [MetrizableSpace Y] (hY : IsAbsoluteExtensorForMetrizable Y) :
    IsAbsoluteRetractForMetrizable Y := by
  refine ⟨inferInstance, fun Z _ _ e he ↦ ?_⟩
  let e_homeo : Y ≃ₜ Set.range e := he.isEmbedding.toHomeomorph
  obtain ⟨r, hr⟩ := hY Z (Set.range e) he.isClosed_range (e_homeo.symm : C(Set.range e, Y))
  exact ⟨r, fun y ↦ congr($(hr) (e_homeo y)).trans (e_homeo.symm_apply_apply y)⟩

/-- Concrete negative witness: the discrete two-point space `Bool` is not an absolute extensor for
metrizable spaces. -/
theorem not_isAbsoluteExtensorForMetrizable_bool :
    ¬ IsAbsoluteExtensorForMetrizable Bool := by
  intro hBool
  let e : Bool → Set.Icc (0 : ℝ) 1 := fun b ↦
    if b then ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ else ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  have hinj : Function.Injective e := by
    rintro (_ | _) (_ | _) h
    · rfl
    · exact False.elim (zero_ne_one (congrArg Subtype.val h))
    · exact False.elim (zero_ne_one (congrArg Subtype.val h).symm)
    · rfl
  obtain ⟨r, hr⟩ :=
    (isAbsoluteRetractForMetrizable_of_metrizableSpace_of_extensor hBool).2 _ e
      (continuous_of_discreteTopology.isClosedEmbedding hinj)
  exact not_isRetract_bool_unitInterval
    ⟨⟨e, continuous_of_discreteTopology⟩, r, ContinuousMap.ext hr⟩

/-- Domain-authentic nontrivial positive witness for
`TopologicalSpace.IsAbsoluteExtensorForMetrizable`. -/
theorem exists_nontrivial_isAbsoluteExtensorForMetrizable :
    ∃ (Y : Type) (tY : TopologicalSpace Y),
      Nontrivial Y ∧ @IsAbsoluteExtensorForMetrizable Y tY :=
  ⟨ℝ, inferInstance, inferInstance, IsAbsoluteExtensorForMetrizable.of_tietzeExtension⟩

/-- Domain-authentic nontrivial negative witness for
`TopologicalSpace.IsAbsoluteExtensorForMetrizable`. -/
theorem exists_nontrivial_not_isAbsoluteExtensorForMetrizable :
    ∃ (Y : Type) (tY : TopologicalSpace Y),
      Nontrivial Y ∧ ¬ @IsAbsoluteExtensorForMetrizable Y tY :=
  ⟨Bool, inferInstance, inferInstance, not_isAbsoluteExtensorForMetrizable_bool⟩

/-! ### 3. Dugundji's Extension Theorem -/

/-- **Dugundji's extension theorem (convex subset form)**: for any metrizable space $Z$, closed
subset $s \subseteq Z$, locally convex real topological vector space $E$, nonempty convex subset
$C \subseteq E$, and continuous map $f : C(s, C)$, there exists a global continuous extension
$F : C(Z, C)$ satisfying $F|_s = f$ and $F(Z) \subseteq \mathrm{conv}(f(s))$ whenever $s$ is
nonempty. Universe levels of $Z$ and $E$ are independent. -/
theorem dugundji_extension_of_convex {Z : Type u} [TopologicalSpace Z] [MetrizableSpace Z]
    {s : Set Z} (hs : IsClosed s) {E : Type w} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] {C : Set E} (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C)
    (f : C(s, C)) :
    ∃ F : C(Z, C), F.restrict s = f ∧
      (s.Nonempty → Subtype.val '' Set.range F ⊆ convexHull ℝ (Subtype.val '' Set.range f)) := by
  classical
  let : MetricSpace Z := metrizableSpaceMetric Z
  rcases s.eq_empty_or_nonempty with rfl | hs_ne
  · obtain ⟨c₀, hc₀⟩ := hC_ne
    exact ⟨ContinuousMap.const Z ⟨c₀, hc₀⟩, by ext ⟨z, hz⟩; exact False.elim hz,
      fun hne ↦ False.elim (Set.not_nonempty_empty hne)⟩
  · let U : Set Z := sᶜ
    have hU_open : IsOpen U := hs.isOpen_compl
    have hu_pos : ∀ u : ↥U, 0 < infDist u.1 s :=
      fun u ↦ (hs.notMem_iff_infDist_pos hs_ne).mp u.2
    let V : ↥U → Set ↥U := fun u ↦ ball u ((1 / 3) * infDist u.1 s)
    have hV_open : ∀ u : ↥U, IsOpen (V u) := fun _ ↦ isOpen_ball
    have hV_cov : (univ : Set ↥U) ⊆ ⋃ u : ↥U, V u := fun u _ ↦
      mem_iUnion.mpr ⟨u, mem_ball_self (by positivity [hu_pos u])⟩
    obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ V hV_open hV_cov
    have hex_a : ∀ u : ↥U, ∃ a : ↥s, dist u.1 a.1 < 2 * infDist u.1 s := fun u ↦ by
      have hlt : infDist u.1 s < 2 * infDist u.1 s := by linarith [hu_pos u]
      obtain ⟨y, hys, hy⟩ := (infDist_lt_iff hs_ne).mp hlt
      exact ⟨⟨y, hys⟩, hy⟩
    choose a ha using hex_a
    let g : ↥U → C := fun z ↦
      ⟨∑ᶠ u : ↥U, ρ u z • (f (a u)).1,
        ρ.finsum_smul_mem_convex (g := fun u _ ↦ (f (a u)).1) (mem_univ z)
          (fun u _ ↦ (f (a u)).2) hC_conv⟩
    have hg_cont : Continuous g :=
      (hρ.continuous_finsum_smul hV_open (g := fun u _ ↦ (f (a u)).1)
        (fun _ ↦ continuousOn_const)).subtype_mk _
    let F_fun : Z → C := fun z ↦ if hz : z ∈ s then f ⟨z, hz⟩ else g ⟨z, hz⟩
    have hF_mem : ∀ z (hz : z ∈ s), F_fun z = f ⟨z, hz⟩ := fun _ hz ↦ dite_eq_left hz
    have hF_notMem : ∀ z (hz : z ∉ s), F_fun z = g ⟨z, hz⟩ := fun _ hz ↦ dite_eq_right hz
    have hF_cont : Continuous F_fun := by
      rw [continuous_iff_continuousAt]
      intro z₀
      by_cases hz₀ : z₀ ∈ s
      · rw [ContinuousAt, tendsto_subtype_rng, hF_mem z₀ hz₀,
          (LocallyConvexSpace.convex_basis (𝕜 := ℝ) (f ⟨z₀, hz₀⟩).1).tendsto_right_iff]
        rintro W ⟨hW_nhds, hW_conv⟩
        have hf_cont : ContinuousAt (fun y : ↥s ↦ (f y).1) ⟨z₀, hz₀⟩ :=
          continuous_subtype_val.continuousAt.comp f.continuous.continuousAt
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (hf_cont.preimage_mem_nhds hW_nhds)
        filter_upwards [ball_mem_nhds z₀ (show 0 < δ / 6 by positivity)] with z hz_ball
        rw [mem_ball] at hz_ball
        by_cases hzs : z ∈ s
        · rw [hF_mem z hzs, id_eq]
          apply hδ
          rw [mem_ball, Subtype.dist_eq]
          linarith
        · rw [hF_notMem z hzs, id_eq]
          change ∑ᶠ u : ↥U, ρ u (⟨z, hzs⟩ : ↥U) • (f (a u)).1 ∈ W
          refine ρ.finsum_smul_mem_convex (g := fun u _ ↦ (f (a u)).1)
            (mem_univ (⟨z, hzs⟩ : ↥U)) (fun u hu_ne ↦ ?_) hW_conv
          have hu_mem : (⟨z, hzs⟩ : ↥U) ∈ V u := hρ u (subset_closure hu_ne)
          rw [mem_ball, Subtype.dist_eq, dist_comm] at hu_mem
          have hinf_le : infDist u.1 s ≤ dist u.1 z + dist z z₀ :=
            (infDist_le_dist_of_mem hz₀).trans (dist_triangle u.1 z z₀)
          have htri : dist (a u).1 z₀ ≤ dist u.1 (a u).1 + dist u.1 z + dist z z₀ := by
            calc dist (a u).1 z₀ ≤ dist (a u).1 u.1 + dist u.1 z₀ := dist_triangle _ _ _
              _ ≤ dist (a u).1 u.1 + (dist u.1 z + dist z z₀) :=
                add_le_add_right (dist_triangle _ _ _) _
              _ = dist u.1 (a u).1 + dist u.1 z + dist z z₀ := by
                rw [dist_comm (a u).1 u.1]
                ring
          apply hδ
          rw [mem_ball, Subtype.dist_eq]
          linarith [ha u]
      · have h_sub : ContinuousOn F_fun U :=
          continuousOn_iff_continuous_domRestrict.mpr
            (hg_cont.congr fun ⟨z, hz⟩ ↦ (hF_notMem z hz).symm)
        exact h_sub.continuousAt (hU_open.mem_nhds hz₀)
    refine ⟨⟨F_fun, hF_cont⟩, ContinuousMap.ext fun ⟨z, hz⟩ ↦ hF_mem z hz, ?_⟩
    rintro - _ ⟨_, ⟨z, rfl⟩, rfl⟩
    change (F_fun z).1 ∈ convexHull ℝ (Subtype.val '' Set.range f)
    by_cases hzs : z ∈ s
    · rw [hF_mem z hzs]
      exact subset_convexHull ℝ _ ⟨f ⟨z, hzs⟩, ⟨⟨z, hzs⟩, rfl⟩, rfl⟩
    · rw [hF_notMem z hzs]
      exact ρ.finsum_smul_mem_convex (g := fun u _ ↦ (f (a u)).1) (mem_univ (⟨z, hzs⟩ : ↥U))
        (fun u _ ↦ subset_convexHull ℝ _ ⟨f (a u), ⟨a u, rfl⟩, rfl⟩)
        (convex_convexHull ℝ _)

/-- **Dugundji's extension theorem (ambient locally convex space form)**: every continuous map
$f : C(s, E)$ from a closed subset $s$ of a metrizable space $Z$ into a locally convex real
topological vector space $E$ extends to a global continuous map $F : C(Z, E)$ satisfying $F|_s = f$
and $F(Z) \subseteq \mathrm{conv}(f(s))$ whenever $s$ is nonempty. -/
theorem dugundji_extension_space {Z : Type u} [TopologicalSpace Z] [MetrizableSpace Z]
    {s : Set Z} (hs : IsClosed s) {E : Type w} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] (f : C(s, E)) :
    ∃ F : C(Z, E), F.restrict s = f ∧ (s.Nonempty → Set.range F ⊆ convexHull ℝ (Set.range f)) := by
  let f_univ : C(s, (univ : Set E)) :=
    ⟨fun z ↦ ⟨f z, mem_univ _⟩, f.continuous.subtype_mk _⟩
  obtain ⟨F_univ, hF, hF_range⟩ :=
    dugundji_extension_of_convex hs ⟨0, mem_univ 0⟩ convex_univ f_univ
  refine ⟨⟨fun z ↦ (F_univ z).1, continuous_subtype_val.comp F_univ.continuous⟩,
    ContinuousMap.ext fun z ↦ congrArg Subtype.val congr($(hF) z), fun hne ↦ ?_⟩
  have hf_eq : Subtype.val '' Set.range f_univ = Set.range f := by ext x; simp [f_univ]
  rintro _ ⟨z, rfl⟩
  exact hf_eq ▸ hF_range hne (mem_image_of_mem Subtype.val (mem_range_self z))

/-- Every nonempty convex subset of a locally convex real topological vector space is an absolute
extensor for metrizable spaces. -/
theorem isAbsoluteExtensorForMetrizable_of_convex {E : Type v} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] {C : Set E} (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C) :
    IsAbsoluteExtensorForMetrizable C :=
  fun _ _ _ _ hs f ↦
    let ⟨F, hF, _⟩ := dugundji_extension_of_convex hs hC_ne hC_conv f
    ⟨F, hF⟩

/-- Every locally convex real topological vector space is an absolute extensor for metrizable
spaces. -/
theorem isAbsoluteExtensorForMetrizable_of_locallyConvexSpace (E : Type v) [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] :
    IsAbsoluteExtensorForMetrizable E :=
  fun _ _ _ _ hs f ↦
    let ⟨F, hF, _⟩ := dugundji_extension_space hs f
    ⟨F, hF⟩

/-! ### 4. Wojdysławski's Closed-in-Convex-Hull Isometric Embedding -/

private lemma sum_smul_apply_bcf {Y : Type v} [MetricSpace Y] {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (z : ι → Y →ᵇ ℝ) (y' : Y) :
    (∑ i ∈ s, w i • z i) y' = ∑ i ∈ s, w i * z i y' := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, add_apply, smul_apply, smul_eq_mul, ih]

/-- **Wojdysławski's closedness lemma**: for every metric space $Y$ and basepoint $y_0 \in Y$, the
range of `TauCeti.kuratowskiEmbedding` is relatively closed inside its convex hull in
$Y \to_b \mathbb{R}$. -/
theorem isClosed_preimage_range_kuratowskiEmbedding_convexHull {Y : Type v} [MetricSpace Y]
    (y₀ : Y) :
    IsClosed
      ((Subtype.val : ↥(convexHull ℝ (range (TauCeti.kuratowskiEmbedding y₀))) → (Y →ᵇ ℝ)) ⁻¹'
        range (TauCeti.kuratowskiEmbedding y₀)) := by
  classical
  rw [← closure_subset_iff_isClosed]
  rintro ⟨g_val, hg_hull⟩ hg
  rw [convexHull_eq] at hg_hull
  obtain ⟨ι, t, w, z, hw_nonneg, hw_sum, hz_mem, hz_eq⟩ := hg_hull
  rw [t.centerMass_eq_of_sum_1 z hw_sum] at hz_eq
  have hex_pos : ∃ i₀ ∈ t, 0 < w i₀ := by
    by_contra! hle
    have hzero : ∑ i ∈ t, w i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ le_antisymm (hle i hi) (hw_nonneg i hi)
    linarith
  obtain ⟨i₀, hi₀_mem, hwi₀_pos⟩ := hex_pos
  have hex_y : ∀ i : ι, ∃ y : Y, i ∈ t → z i = TauCeti.kuratowskiEmbedding y₀ y := fun i ↦ by
    by_cases hi : i ∈ t
    · obtain ⟨y, hy⟩ := hz_mem i hi
      exact ⟨y, fun _ ↦ hy.symm⟩
    · exact ⟨y₀, fun h ↦ absurd h hi⟩
  choose y hz_i using hex_y
  suffices h_eq : g_val = TauCeti.kuratowskiEmbedding y₀ (y i₀) from ⟨y i₀, h_eq.symm⟩
  by_contra hne
  have hd_pos : 0 < dist g_val (TauCeti.kuratowskiEmbedding y₀ (y i₀)) := dist_pos.mpr hne
  let ε : ℝ := (w i₀ * dist g_val (TauCeti.kuratowskiEmbedding y₀ (y i₀))) / (2 * (1 + w i₀))
  obtain ⟨g', ⟨y', hy'⟩, hg'_dist⟩ := Metric.mem_closure_iff.mp hg ε (by positivity)
  rw [Subtype.dist_eq, ← hy'] at hg'_dist
  have h_eval : (g_val - TauCeti.kuratowskiEmbedding y₀ y') y' = ∑ i ∈ t, w i * dist (y i) y' := by
    rw [sub_apply, ← hz_eq, sum_smul_apply_bcf, TauCeti.kuratowskiEmbedding_apply, dist_self,
      zero_sub, sub_neg_eq_add, ← one_mul (dist y₀ y'), ← hw_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hz_i i hi, TauCeti.kuratowskiEmbedding_apply]
    ring
  have h_bound : w i₀ * dist (y i₀) y' ≤ dist g_val (TauCeti.kuratowskiEmbedding y₀ y') := by
    have h1 : w i₀ * dist (y i₀) y' ≤ ∑ i ∈ t, w i * dist (y i) y' :=
      Finset.single_le_sum (fun i hi ↦ mul_nonneg (hw_nonneg i hi) dist_nonneg) hi₀_mem
    have h2 : ∑ i ∈ t, w i * dist (y i) y' ≤ ‖g_val - TauCeti.kuratowskiEmbedding y₀ y'‖ := by
      have h_norm :=
        BoundedContinuousFunction.norm_coe_le_norm (g_val - TauCeti.kuratowskiEmbedding y₀ y') y'
      rw [Real.norm_eq_abs, h_eval] at h_norm
      exact (le_abs_self _).trans h_norm
    rw [← dist_eq_norm] at h2
    exact h1.trans h2
  have h_tri : dist g_val (TauCeti.kuratowskiEmbedding y₀ (y i₀)) ≤
      dist g_val (TauCeti.kuratowskiEmbedding y₀ y') + dist (y i₀) y' := by
    rw [dist_comm (y i₀) y', ← (TauCeti.isometry_kuratowskiEmbedding y₀).dist_eq y' (y i₀)]
    exact dist_triangle g_val (TauCeti.kuratowskiEmbedding y₀ y')
      (TauCeti.kuratowskiEmbedding y₀ (y i₀))
  have h_mul : w i₀ * dist g_val (TauCeti.kuratowskiEmbedding y₀ (y i₀)) ≤
      (1 + w i₀) * dist g_val (TauCeti.kuratowskiEmbedding y₀ y') := by nlinarith
  have h_lt : (1 + w i₀) * dist g_val (TauCeti.kuratowskiEmbedding y₀ y') < (1 + w i₀) * ε :=
    mul_lt_mul_of_pos_left hg'_dist (by positivity)
  have h_eps_eq :
      (1 + w i₀) * ε = (w i₀ * dist g_val (TauCeti.kuratowskiEmbedding y₀ (y i₀))) / 2 := by
    dsimp [ε]
    field_simp
  linarith [mul_pos hwi₀_pos hd_pos]

/-- **Wojdysławski's embedding theorem**: for every metric space $Y$ and basepoint $y_0 \in Y$,
codomain-restricting `TauCeti.kuratowskiEmbedding` to the convex hull of its range yields a closed
topological embedding of $Y$ into a convex subset of the Banach space $Y \to_b \mathbb{R}$. -/
theorem isClosedEmbedding_kuratowskiEmbedding_convexHull {Y : Type v} [MetricSpace Y] (y₀ : Y) :
    Topology.IsClosedEmbedding
      (fun y : Y ↦ (⟨TauCeti.kuratowskiEmbedding y₀ y,
        subset_convexHull ℝ _ (mem_range_self y)⟩ :
          ↥(convexHull ℝ (Set.range (TauCeti.kuratowskiEmbedding y₀))))) := by
  let φ : Y → ↥(convexHull ℝ (Set.range (TauCeti.kuratowskiEmbedding y₀))) :=
    fun y ↦ ⟨TauCeti.kuratowskiEmbedding y₀ y, subset_convexHull ℝ _ (mem_range_self y)⟩
  have hemb : IsEmbedding φ :=
    IsEmbedding.subtypeVal.of_comp_iff.mp (TauCeti.isometry_kuratowskiEmbedding y₀).isEmbedding
  have hrange : Set.range φ =
      (Subtype.val : ↥(convexHull ℝ (range (TauCeti.kuratowskiEmbedding y₀))) → (Y →ᵇ ℝ)) ⁻¹'
        range (TauCeti.kuratowskiEmbedding y₀) := by
    ext ⟨g, hg⟩
    simp only [mem_range, mem_preimage, φ, Subtype.mk.injEq]
  refine ⟨hemb, ?_⟩
  rw [hrange]
  exact isClosed_preimage_range_kuratowskiEmbedding_convexHull y₀

/-! ### 5. Borsuk–Dugundji Characterization and Closure Laws -/

/-- **Borsuk–Dugundji cross-universe extension theorem**: if $Y$ (`Type v`) is an absolute retract
for metrizable spaces, then for every universe `u`, every metrizable space $Z$ (`Type u`), every
closed subset $s \subseteq Z$, and every continuous map $f : C(s, Y)$, there exists a global
continuous extension $F : C(Z, Y)$ satisfying $F|_s = f$. -/
theorem IsAbsoluteRetractForMetrizable.exists_extension {Y : Type v} [TopologicalSpace Y]
    (hY : IsAbsoluteRetractForMetrizable Y) {Z : Type u} [TopologicalSpace Z] [MetrizableSpace Z]
    {s : Set Z} (hs : IsClosed s) (f : C(s, Y)) :
    ∃ F : C(Z, Y), F.restrict s = f := by
  have hY_met : MetrizableSpace Y := hY.metrizableSpace
  obtain ⟨y₀⟩ := hY.nonempty
  let : MetricSpace Y := metrizableSpaceMetric Y
  let C : Set (Y →ᵇ ℝ) := convexHull ℝ (Set.range (TauCeti.kuratowskiEmbedding y₀))
  let e : Y → ↥C := fun y ↦
    ⟨TauCeti.kuratowskiEmbedding y₀ y, subset_convexHull ℝ _ (mem_range_self y)⟩
  have he_closed : Topology.IsClosedEmbedding e :=
    isClosedEmbedding_kuratowskiEmbedding_convexHull y₀
  obtain ⟨r, hr⟩ := hY.2 ↥C e he_closed
  have hC_ne : C.Nonempty :=
    ⟨TauCeti.kuratowskiEmbedding y₀ y₀, subset_convexHull ℝ _ (mem_range_self y₀)⟩
  let e_map : C(Y, ↥C) := ⟨e, he_closed.continuous⟩
  obtain ⟨G, hG, -⟩ :=
    dugundji_extension_of_convex hs hC_ne (convex_convexHull ℝ _) (e_map.comp f)
  exact ⟨r.comp G, ContinuousMap.ext fun z ↦ (congrArg r congr($(hG) z)).trans (hr (f z))⟩

/-- **Borsuk–Dugundji characterization**: a topological space $Y$ is an absolute retract for
metrizable spaces if and only if $Y$ is metrizable and an absolute extensor for metrizable spaces.
-/
theorem isAbsoluteRetractForMetrizable_iff_isAbsoluteExtensorForMetrizable (Y : Type v)
    [TopologicalSpace Y] :
    IsAbsoluteRetractForMetrizable Y ↔
      MetrizableSpace Y ∧ IsAbsoluteExtensorForMetrizable Y :=
  ⟨fun hY ↦ ⟨hY.metrizableSpace, fun _ _ _ _ hs f ↦ hY.exists_extension hs f⟩,
   fun ⟨hmet, hext⟩ ↦
     @isAbsoluteRetractForMetrizable_of_metrizableSpace_of_extensor Y _ hmet hext⟩

/-- Cross-universe retract stability: any retract $X$ (`Type u`) of an absolute retract for
metrizable spaces $Y$ (`Type v`) is an absolute retract for metrizable spaces. -/
theorem IsAbsoluteRetractForMetrizable.of_retract {X : Type u} [TopologicalSpace X]
    {Y : Type v} [TopologicalSpace Y] (hY : IsAbsoluteRetractForMetrizable Y)
    (hXY : IsRetract X Y) : IsAbsoluteRetractForMetrizable X := by
  have : MetrizableSpace Y := hY.metrizableSpace
  have hX_met : MetrizableSpace X := hXY.metrizableSpace
  rw [isAbsoluteRetractForMetrizable_iff_isAbsoluteExtensorForMetrizable]
  refine ⟨hX_met, fun Z _ _ s hs f ↦ ?_⟩
  obtain ⟨i, r, hri⟩ := hXY
  obtain ⟨G, hG⟩ := hY.exists_extension hs (i.comp f)
  exact ⟨r.comp G, ContinuousMap.ext fun z ↦
    (congrArg r congr($(hG) z)).trans congr($(hri) (f z))⟩

/-- Cross-universe homeomorphism transfer for `TopologicalSpace.IsAbsoluteRetractForMetrizable`. -/
theorem IsAbsoluteRetractForMetrizable.of_homeomorph {X : Type u} [TopologicalSpace X]
    {Y : Type v} [TopologicalSpace Y] (hX : IsAbsoluteRetractForMetrizable X) (e : X ≃ₜ Y) :
    IsAbsoluteRetractForMetrizable Y :=
  hX.of_retract (IsRetract.of_homeomorph e.symm)

/-- Homeomorphic spaces across arbitrary universes simultaneously satisfy or fail
`TopologicalSpace.IsAbsoluteRetractForMetrizable`. -/
theorem isAbsoluteRetractForMetrizable_congr {X : Type u} [TopologicalSpace X]
    {Y : Type v} [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IsAbsoluteRetractForMetrizable X ↔ IsAbsoluteRetractForMetrizable Y :=
  ⟨fun h ↦ h.of_homeomorph e, fun h ↦ h.of_homeomorph e.symm⟩

/-- Binary Cartesian products across arbitrary universes preserve
`TopologicalSpace.IsAbsoluteRetractForMetrizable`. -/
theorem IsAbsoluteRetractForMetrizable.prod {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (hX : IsAbsoluteRetractForMetrizable X)
    (hY : IsAbsoluteRetractForMetrizable Y) :
    IsAbsoluteRetractForMetrizable (X × Y) := by
  have : MetrizableSpace X := hX.metrizableSpace
  have : MetrizableSpace Y := hY.metrizableSpace
  rw [isAbsoluteRetractForMetrizable_iff_isAbsoluteExtensorForMetrizable]
  refine ⟨inferInstance, fun Z _ _ s hs f ↦ ?_⟩
  obtain ⟨F₁, hF₁⟩ := hX.exists_extension hs (ContinuousMap.fst.comp f)
  obtain ⟨F₂, hF₂⟩ := hY.exists_extension hs (ContinuousMap.snd.comp f)
  refine ⟨F₁.prodMk F₂, ?_⟩
  ext z
  · exact congr(Prod.fst ($(hF₁) z, $(hF₂) z))
  · exact congr(Prod.snd ($(hF₁) z, $(hF₂) z))

/-- Countable products across an arbitrary index universe preserve
`TopologicalSpace.IsAbsoluteRetractForMetrizable`. -/
theorem IsAbsoluteRetractForMetrizable.countable_pi {ι : Type*} [Countable ι] {Y : ι → Type v}
    [∀ i, TopologicalSpace (Y i)] (hY : ∀ i, IsAbsoluteRetractForMetrizable (Y i)) :
    IsAbsoluteRetractForMetrizable (∀ i, Y i) := by
  have : ∀ i, MetrizableSpace (Y i) := fun i ↦ (hY i).metrizableSpace
  have : PseudoMetrizableSpace (∀ i, Y i) := by
    let : ∀ i, UniformSpace (Y i) := fun i ↦ pseudoMetrizableSpaceUniformity (Y i)
    have : ∀ i, 𝓤[pseudoMetrizableSpaceUniformity (Y i)].IsCountablyGenerated :=
      fun i ↦ pseudoMetrizableSpaceUniformity_countably_generated (Y i)
    infer_instance
  rw [isAbsoluteRetractForMetrizable_iff_isAbsoluteExtensorForMetrizable]
  refine ⟨inferInstance, fun Z _ _ s hs f ↦ ?_⟩
  choose F hF using fun i ↦ (hY i).exists_extension hs ((ContinuousMap.eval i).comp f)
  exact ⟨ContinuousMap.pi F, ContinuousMap.ext fun z ↦ funext fun i ↦ congr($(hF i) z)⟩

/-- Every nonempty metrizable convex subset of a locally convex real topological vector space is an
absolute retract for metrizable spaces. -/
theorem isAbsoluteRetractForMetrizable_of_convex {E : Type v} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] {C : Set E} [MetrizableSpace ↥C]
    (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C) :
    IsAbsoluteRetractForMetrizable C :=
  isAbsoluteRetractForMetrizable_of_metrizableSpace_of_extensor
    (isAbsoluteExtensorForMetrizable_of_convex hC_ne hC_conv)

/-- Every metrizable locally convex real topological vector space is an absolute retract for
metrizable spaces. -/
theorem isAbsoluteRetractForMetrizable_of_locallyConvexSpace (E : Type v) [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [MetrizableSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] :
    IsAbsoluteRetractForMetrizable E :=
  isAbsoluteRetractForMetrizable_of_metrizableSpace_of_extensor
    (isAbsoluteExtensorForMetrizable_of_locallyConvexSpace E)

/-- Every real normed vector space is an absolute retract for metrizable spaces. -/
theorem isAbsoluteRetractForMetrizable_of_normedSpace (E : Type v) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : IsAbsoluteRetractForMetrizable E :=
  isAbsoluteRetractForMetrizable_of_locallyConvexSpace E

/-- The compact unit interval $[0, 1]$ satisfies `TietzeExtension.{u, 0}` for every universe `u`. -/
theorem tietzeExtension_unitInterval : TietzeExtension.{u, 0} (Set.Icc (0 : ℝ) 1) :=
  isRetract_unitInterval_real.tietzeExtension

/-- The Hilbert cube $\mathbb{N} \to [0, 1]$ satisfies `TietzeExtension.{u, 0}` for every universe
`u`. -/
theorem tietzeExtension_hilbertCube : TietzeExtension.{u, 0} HilbertCube := by
  have : TietzeExtension.{u, 0} (Set.Icc (0 : ℝ) 1) := tietzeExtension_unitInterval
  exact Pi.instTietzeExtension

/-- The compact unit interval $[0, 1]$ is an absolute retract for metrizable spaces. -/
theorem isAbsoluteRetractForMetrizable_unitInterval :
    IsAbsoluteRetractForMetrizable (Set.Icc (0 : ℝ) 1) :=
  isAbsoluteRetractForMetrizable_of_convex
    ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ (convex_Icc 0 1)

/-- The Hilbert cube $\mathbb{N} \to [0, 1]$ is an absolute retract for metrizable spaces. -/
theorem isAbsoluteRetractForMetrizable_hilbertCube :
    IsAbsoluteRetractForMetrizable HilbertCube :=
  IsAbsoluteRetractForMetrizable.countable_pi fun _ ↦ isAbsoluteRetractForMetrizable_unitInterval

/-- **Hilbert-cube retract characterization of compact absolute retracts**: a compact metrizable
space $Y$ is an absolute retract for metrizable spaces if and only if $Y$ is a retract of
`TopologicalSpace.HilbertCube`. -/
theorem isAbsoluteRetractForMetrizable_iff_isRetract_hilbertCube (Y : Type v)
    [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y] :
    IsAbsoluteRetractForMetrizable Y ↔ IsRetract Y HilbertCube := by
  refine ⟨fun hY ↦ ?_,
    fun hret ↦ isAbsoluteRetractForMetrizable_hilbertCube.of_retract hret⟩
  have : SecondCountableTopology Y := inferInstance
  obtain ⟨j, hj⟩ := exists_isEmbedding_hilbertCube Y
  have hj_closed : Topology.IsClosedEmbedding j :=
    ⟨hj, (isCompact_range hj.continuous).isClosed⟩
  let j_homeo : Y ≃ₜ Set.range j := hj.toHomeomorph
  obtain ⟨r, hr⟩ := hY.exists_extension hj_closed.isClosed_range
    (j_homeo.symm : C(Set.range j, Y))
  exact ⟨⟨j, hj.continuous⟩, r, ContinuousMap.ext fun y ↦
    congr($(hr) (j_homeo y)).trans (j_homeo.symm_apply_apply y)⟩

/-- **Tietze characterization of compact metrizable absolute retracts**: a compact metrizable space
$Y$ (`Type v`) is an absolute retract for metrizable spaces if and only if $Y$ satisfies
`TietzeExtension.{u, v}` for an arbitrary universe `u`. -/
theorem isAbsoluteRetractForMetrizable_iff_tietzeExtension (Y : Type v)
    [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y] :
    IsAbsoluteRetractForMetrizable Y ↔ TietzeExtension.{u, v} Y := by
  rw [isAbsoluteRetractForMetrizable_iff_isRetract_hilbertCube]
  refine ⟨fun hret ↦ ?_, fun htietze ↦ ?_⟩
  · have : TietzeExtension.{u, 0} HilbertCube := tietzeExtension_hilbertCube
    exact hret.tietzeExtension
  · have : SecondCountableTopology Y := inferInstance
    obtain ⟨j, hj⟩ := exists_isEmbedding_hilbertCube Y
    have hj_closed : Topology.IsClosedEmbedding j :=
      ⟨hj, (isCompact_range hj.continuous).isClosed⟩
    let U : Type u := ULift.{u} HilbertCube
    let eU : HilbertCube ≃ₜ U := Homeomorph.ulift.symm
    have he_closed : Topology.IsClosedEmbedding (eU ∘ j) :=
      eU.isClosedEmbedding.comp hj_closed
    let : MetricSpace HilbertCube := metrizableSpaceMetric HilbertCube
    have : MetrizableSpace U := eU.symm.isEmbedding.metrizableSpace
    let : MetricSpace U := metrizableSpaceMetric U
    obtain ⟨g, hg⟩ := (ContinuousMap.id Y).exists_extension he_closed
    exact ⟨⟨j, hj.continuous⟩, g.comp (eU : C(HilbertCube, U)),
      ContinuousMap.ext fun y ↦ congr($(hg) y)⟩

/-- Concrete infinite-dimensional Fréchet space example: the countable product $\mathbb{N} \to
\mathbb{R}$ is an absolute retract for metrizable spaces. -/
theorem isAbsoluteRetractForMetrizable_pi_nat_real :
    IsAbsoluteRetractForMetrizable (ℕ → ℝ) :=
  IsAbsoluteRetractForMetrizable.countable_pi fun _ ↦
    isAbsoluteRetractForMetrizable_of_normedSpace ℝ

/-- Concrete negative theorem: the discrete two-point space `Bool` is not an absolute retract for
metrizable spaces. -/
theorem not_isAbsoluteRetractForMetrizable_bool :
    ¬ IsAbsoluteRetractForMetrizable Bool :=
  fun h ↦ not_isAbsoluteExtensorForMetrizable_bool
    ((isAbsoluteRetractForMetrizable_iff_isAbsoluteExtensorForMetrizable Bool).mp h).2

/-- Domain-authentic nontrivial positive witness for
`TopologicalSpace.IsAbsoluteRetractForMetrizable`. -/
theorem exists_nontrivial_isAbsoluteRetractForMetrizable :
    ∃ (Y : Type) (tY : TopologicalSpace Y),
      Nontrivial Y ∧ @IsAbsoluteRetractForMetrizable Y tY :=
  ⟨HilbertCube, inferInstance, nontrivial_hilbertCube,
   isAbsoluteRetractForMetrizable_hilbertCube⟩

/-- Domain-authentic nontrivial negative witness for
`TopologicalSpace.IsAbsoluteRetractForMetrizable`. -/
theorem exists_nontrivial_not_isAbsoluteRetractForMetrizable :
    ∃ (Y : Type) (tY : TopologicalSpace Y),
      Nontrivial Y ∧ ¬ @IsAbsoluteRetractForMetrizable Y tY :=
  ⟨Bool, inferInstance, inferInstance, not_isAbsoluteRetractForMetrizable_bool⟩

end TopologicalSpace
