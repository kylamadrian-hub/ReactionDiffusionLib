module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Topology.Order.OrderClosed

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Ordered Banach Spaces, Cones, Faces, Ideals, and Automatic Continuity

This module develops foundational Layer 3 infrastructure for ordered real vector and Banach spaces:
generating and normal cones, faces of positive cones, positive and bipositive linear maps, lattice
ideals in vector lattices, the Andô–Krein–Šmulian bounded positive decomposition theorem via Baire
category, and automatic boundedness and continuity of positive linear maps from ordered Banach
spaces with closed generating cones into ordered seminormed spaces with normal cones.

## Main declarations

- `IsGeneratingCone`, `isGeneratingCone_def`, `isGeneratingCone_iff`,
  `IsGeneratingCone.of_lattice`, `IsGeneratingCone.of_interior_nonneg_nonempty`,
  `isGeneratingCone_real`, `exists_partialOrder_not_isGeneratingCone_real`: generating cones and
  non-vacuity witnesses.
- `IsNormalCone`, `isNormalCone_def`, `isNormalCone_iff`, `isNormalCone_iff_exists_one_le`,
  `IsNormalCone.norm_le_of_le_of_le`, `IsNormalCone.of_hasSolidNorm`, `isNormalCone_real`,
  `exists_partialOrder_not_isNormalCone_prod_real`: normal cones and non-vacuity witnesses.
- `orderClosedTopology_iff_isClosed_nonneg`: equivalence between `OrderClosedTopology` and
  closedness of the positive cone in a topological ordered additive group.
- `IsConeFace`, `isConeFace_def`, `isConeFace_iff_add`, `isConeFace_iff_orderInterval`,
  `IsConeFace.zero_mem`, `IsConeFace.add_mem`, `IsConeFace.smul_mem`, `IsConeFace.convex`,
  `IsConeFace.mem_of_nonneg_of_le`, `isConeFace_nonneg`, `isConeFace_singleton_zero`,
  `not_isConeFace_diag_nonneg_pi_fin_two`: cone faces and equivalent characterizations.
- `IsPositiveLinearMap`, `isPositiveLinearMap_def`, `isPositiveLinearMap_iff`,
  `IsPositiveLinearMap.monotone`, `IsPositiveLinearMap.comp`, `isPositiveLinearMap_id`,
  `not_isPositiveLinearMap_neg_id_real`, `IsBipositiveLinearMap`, `isBipositiveLinearMap_def`,
  `isBipositiveLinearMap_iff`, `IsBipositiveLinearMap.isPositiveLinearMap`,
  `IsBipositiveLinearMap.le_iff`, `IsBipositiveLinearMap.injective`,
  `IsBipositiveLinearMap.comp`, `isBipositiveLinearMap_id`,
  `not_isBipositiveLinearMap_zero_real`: positive and bipositive linear maps.
- `IsLatticeIdeal`, `isLatticeIdeal_def`, `isLatticeIdeal_iff`, `isLatticeIdeal_iff_isSolid`,
  `IsLatticeIdeal.abs_mem`, `IsLatticeIdeal.sup_mem`, `IsLatticeIdeal.inf_mem`,
  `IsLatticeIdeal.isConeFace_nonneg`, `isLatticeIdeal_iff_abs_mem_and_orderInterval`,
  `isLatticeIdeal_bot`, `isLatticeIdeal_top`, `not_isLatticeIdeal_diag_pi_fin_two`,
  `IsBipositiveLinearMap.map_abs_of_isConeFace`, `IsBipositiveLinearMap.map_sup_of_isConeFace`,
  `IsBipositiveLinearMap.map_inf_of_isConeFace`,
  `IsBipositiveLinearMap.isLatticeIdeal_range_of_isConeFace`: lattice ideals and face-bipositive
  lattice homomorphisms.
- `exists_decomp_norm_le_of_isGeneratingCone`,
  `LinearMap.exists_norm_apply_le_of_isPositiveLinearMap`,
  `LinearMap.continuous_of_isPositiveLinearMap`,
  `LinearMap.toContinuousLinearMapOfIsPositive`: Andô–Krein–Šmulian bounded decomposition and
  automatic continuity of positive linear maps.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Pointwise

/-! ### Generating Cones, Normal Cones, and Closed Cones -/

section ConePredicates

/-- A preordered additive commutative group `X` has a *generating cone* if every element `x : X`
can be written as a difference `x = y - z` of two nonnegative elements `0 ≤ y` and `0 ≤ z`. -/
def IsGeneratingCone (X : Type*) [AddCommGroup X] [Preorder X] : Prop :=
  ∀ x : X, ∃ y z : X, 0 ≤ y ∧ 0 ≤ z ∧ x = y - z

theorem isGeneratingCone_def (X : Type*) [AddCommGroup X] [Preorder X] :
    IsGeneratingCone X = ∀ x : X, ∃ y z : X, 0 ≤ y ∧ 0 ≤ z ∧ x = y - z := rfl

@[simp, grind =]
theorem isGeneratingCone_iff (X : Type*) [AddCommGroup X] [Preorder X] :
    IsGeneratingCone X ↔ ∀ x : X, ∃ y z : X, 0 ≤ y ∧ 0 ≤ z ∧ x = y - z := Iff.rfl

/-- Every lattice-ordered abelian group has a generating positive cone via `x = x⁺ - x⁻`. -/
theorem IsGeneratingCone.of_lattice (X : Type*) [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] : IsGeneratingCone X :=
  fun x ↦ ⟨x⁺, x⁻, posPart_nonneg x, negPart_nonneg x, (posPart_sub_negPart x).symm⟩

/-- If the positive cone of an ordered real normed space has nonempty interior, then the cone is
generating. -/
theorem IsGeneratingCone.of_interior_nonneg_nonempty {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [Preorder X] [PosSMulMono ℝ X]
    (hne : (interior {x : X | 0 ≤ x}).Nonempty) : IsGeneratingCone X := by
  obtain ⟨u, hu⟩ := hne
  have hu0 : 0 ≤ u := interior_subset hu
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior u hu
  intro x
  obtain ⟨t, ht0, htr⟩ : ∃ t : ℝ, 0 < t ∧ t * ‖x‖ < r := by
    refine ⟨r / (2 * (‖x‖ + 1)), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (‖x‖ + 1))]
    nlinarith [norm_nonneg x]
  have hmem : u + t • x ∈ ball u r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    exact htr
  have hux0 : 0 ≤ u + t • x := interior_subset (hball hmem)
  refine ⟨t⁻¹ • (u + t • x), t⁻¹ • u, smul_nonneg (inv_nonneg.mpr ht0.le) hux0,
    smul_nonneg (inv_nonneg.mpr ht0.le) hu0, ?_⟩
  rw [smul_add, add_sub_cancel_left, inv_smul_smul₀ ht0.ne']

/-- The standard real line `ℝ` has a generating positive cone. -/
theorem isGeneratingCone_real : IsGeneratingCone ℝ :=
  IsGeneratingCone.of_lattice ℝ

/-- On the nontrivial real vector space `ℝ` equipped with the discrete partial order (`x ≤ y ↔
x = y`), the positive cone `{0}` is not generating. -/
theorem exists_partialOrder_not_isGeneratingCone_real :
    ∃ po : PartialOrder ℝ, ¬ @IsGeneratingCone ℝ _ po.toPreorder := by
  let po : PartialOrder ℝ :=
    { le := Eq
      lt := fun _ _ ↦ False
      le_refl := fun _ ↦ rfl
      le_trans := fun _ _ _ ↦ Eq.trans
      le_antisymm := fun _ _ h _ ↦ h
      lt_iff_le_not_ge := fun a b ↦ by simp [eq_comm] }
  refine ⟨po, fun hgen ↦ ?_⟩
  obtain ⟨y, z, hy, hz, h1⟩ := hgen 1
  change (0 : ℝ) = y at hy
  change (0 : ℝ) = z at hz
  rw [← hy, ← hz, sub_zero] at h1
  exact one_ne_zero h1

/-- A seminormed preordered additive group `X` has a *normal cone* if there exists `C > 0` such
that `0 ≤ x ≤ y` implies `‖x‖ ≤ C * ‖y‖` for all `x, y : X`. -/
def IsNormalCone (X : Type*) [SeminormedAddCommGroup X] [Preorder X] : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x y : X, 0 ≤ x → x ≤ y → ‖x‖ ≤ C * ‖y‖

theorem isNormalCone_def (X : Type*) [SeminormedAddCommGroup X] [Preorder X] :
    IsNormalCone X = ∃ C : ℝ, 0 < C ∧ ∀ x y : X, 0 ≤ x → x ≤ y → ‖x‖ ≤ C * ‖y‖ := rfl

@[simp, grind =]
theorem isNormalCone_iff (X : Type*) [SeminormedAddCommGroup X] [Preorder X] :
    IsNormalCone X ↔ ∃ C : ℝ, 0 < C ∧ ∀ x y : X, 0 ≤ x → x ≤ y → ‖x‖ ≤ C * ‖y‖ := Iff.rfl

/-- Normality of a cone is equivalent to the existence of a normality constant `M ≥ 1`. -/
theorem isNormalCone_iff_exists_one_le (X : Type*) [SeminormedAddCommGroup X] [Preorder X] :
    IsNormalCone X ↔ ∃ M : ℝ, 1 ≤ M ∧ ∀ x y : X, 0 ≤ x → x ≤ y → ‖x‖ ≤ M * ‖y‖ :=
  ⟨fun ⟨C, _, hC⟩ ↦ ⟨max C 1, le_max_right C 1, fun x y hx hxy ↦
      (hC x y hx hxy).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg y))⟩,
    fun ⟨M, hM, h⟩ ↦ ⟨M, zero_lt_one.trans_le hM, h⟩⟩

/-- In a seminormed ordered additive group with a normal cone, order intervals are uniformly
norm-bounded: there exists `M > 0` such that `x ≤ y ≤ z` implies `‖y‖ ≤ M * (‖x‖ + ‖z‖)`. -/
theorem IsNormalCone.norm_le_of_le_of_le {X : Type*} [SeminormedAddCommGroup X] [Preorder X]
    [IsOrderedAddMonoid X] (hnorm : IsNormalCone X) :
    ∃ M : ℝ, 0 < M ∧ ∀ x y z : X, x ≤ y → y ≤ z → ‖y‖ ≤ M * (‖x‖ + ‖z‖) := by
  obtain ⟨C, hC, h⟩ := hnorm
  refine ⟨C + 1, by linarith, fun x y z hxy hyz ↦ ?_⟩
  have h1 : ‖y - x‖ ≤ C * ‖z - x‖ :=
    h (y - x) (z - x) (sub_nonneg.mpr hxy) (sub_le_sub_right hyz x)
  have h2 : ‖z - x‖ ≤ ‖x‖ + ‖z‖ := (norm_sub_le z x).trans_eq (add_comm _ _)
  calc ‖y‖ = ‖x + (y - x)‖ := by rw [add_sub_cancel]
    _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le x (y - x)
    _ ≤ ‖x‖ + C * (‖x‖ + ‖z‖) := add_le_add_right (h1.trans (mul_le_mul_of_nonneg_left h2 hC.le)) _
    _ ≤ (C + 1) * (‖x‖ + ‖z‖) := by nlinarith [norm_nonneg z]

/-- Every normed lattice-ordered group with a solid norm has a normal cone (with constant `1`). -/
theorem IsNormalCone.of_hasSolidNorm (X : Type*) [NormedAddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [HasSolidNorm X] : IsNormalCone X :=
  ⟨1, zero_lt_one, fun _ _ hx hxy ↦ by
    rw [one_mul]
    exact HasSolidNorm.solid (abs_le_abs_of_nonneg hx hxy)⟩

/-- The standard real line `ℝ` has a normal positive cone. -/
theorem isNormalCone_real : IsNormalCone ℝ :=
  IsNormalCone.of_hasSolidNorm ℝ

/-- The lexicographic partial order on `ℝ × ℝ` makes the positive cone non-normal, showing
`IsNormalCone` is nontrivial. -/
theorem exists_partialOrder_not_isNormalCone_prod_real :
    ∃ po : PartialOrder (ℝ × ℝ), ¬ @IsNormalCone (ℝ × ℝ) _ po.toPreorder := by
  let po : PartialOrder (ℝ × ℝ) := PartialOrder.lift toLex toLex.injective
  refine ⟨po, fun ⟨C, _, hC⟩ ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have h0le : @LE.le (ℝ × ℝ) po.toPreorder.toLE (0, 0) (0, (n : ℝ)) :=
    Prod.Lex.right 0 (Nat.cast_nonneg n)
  have hle1 : @LE.le (ℝ × ℝ) po.toPreorder.toLE (0, (n : ℝ)) (1, 0) :=
    Prod.Lex.left _ _ zero_lt_one
  have hbound := hC (0, (n : ℝ)) (1, 0) h0le hle1
  have hn1 : ‖((0 : ℝ), (n : ℝ))‖ = (n : ℝ) := by simp [Prod.norm_def]
  have hn2 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  rw [hn1, hn2, mul_one] at hbound
  linarith

/-- In a topological ordered additive group, `OrderClosedTopology X` holds if and only if the
positive cone `{x : X | 0 ≤ x}` is closed. -/
theorem orderClosedTopology_iff_isClosed_nonneg {X : Type*} [TopologicalSpace X]
    [AddCommGroup X] [IsTopologicalAddGroup X] [Preorder X] [IsOrderedAddMonoid X] :
    OrderClosedTopology X ↔ IsClosed {x : X | 0 ≤ x} := by
  refine ⟨fun _ ↦ isClosed_Ici, fun hclosed ↦ ⟨?_⟩⟩
  have heq : {p : X × X | p.1 ≤ p.2} = (fun p : X × X ↦ p.2 - p.1) ⁻¹' {x : X | 0 ≤ x} := by
    ext ⟨a, b⟩; simp [sub_nonneg]
  rw [heq]
  exact hclosed.preimage (continuous_snd.sub continuous_fst)

end ConePredicates

/-! ### Cone Faces, Positive and Bipositive Maps, and Lattice Ideals -/

section FacesAndIdeals

/-- A subset `F` of an ordered real vector space `X` is a *face* of the positive cone `X_+` if it
is a nonempty convex cone contained in `{x | 0 ≤ x}` satisfying the facial absorption property
`0 ≤ x → 0 ≤ y → x + y ∈ F → x ∈ F`. -/
def IsConeFace {X : Type*} [AddCommGroup X] [Preorder X] [Module ℝ X] (F : Set X) : Prop :=
  F.Nonempty ∧ F ⊆ {x : X | 0 ≤ x} ∧ Convex ℝ F ∧
    (∀ c : ℝ, 0 ≤ c → ∀ x ∈ F, c • x ∈ F) ∧
    (∀ x y : X, 0 ≤ x → 0 ≤ y → x + y ∈ F → x ∈ F)

theorem isConeFace_def {X : Type*} [AddCommGroup X] [Preorder X] [Module ℝ X] (F : Set X) :
    IsConeFace F =
      (F.Nonempty ∧ F ⊆ {x : X | 0 ≤ x} ∧ Convex ℝ F ∧
        (∀ c : ℝ, 0 ≤ c → ∀ x ∈ F, c • x ∈ F) ∧
        (∀ x y : X, 0 ≤ x → 0 ≤ y → x + y ∈ F → x ∈ F)) := rfl

section ConeFaceAPI

variable {X : Type*} [AddCommGroup X] [Preorder X] [Module ℝ X]

theorem IsConeFace.nonempty {F : Set X} (hF : IsConeFace F) : F.Nonempty := hF.1

theorem IsConeFace.subset_nonneg {F : Set X} (hF : IsConeFace F) : F ⊆ {x : X | 0 ≤ x} := hF.2.1

theorem IsConeFace.convex {F : Set X} (hF : IsConeFace F) : Convex ℝ F := hF.2.2.1

theorem IsConeFace.smul_mem {F : Set X} (hF : IsConeFace F) {c : ℝ} (hc : 0 ≤ c) {x : X}
    (hx : x ∈ F) : c • x ∈ F := hF.2.2.2.1 c hc x hx

theorem IsConeFace.zero_mem {F : Set X} (hF : IsConeFace F) : (0 : X) ∈ F := by
  obtain ⟨x, hx⟩ := hF.nonempty
  simpa using hF.smul_mem le_rfl hx

theorem IsConeFace.add_mem {F : Set X} (hF : IsConeFace F) {x y : X} (hx : x ∈ F) (hy : y ∈ F) :
    x + y ∈ F := by
  have hmid : (2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • y ∈ F :=
    hF.convex hx hy (by norm_num) (by norm_num) (by norm_num)
  have h2 := hF.smul_mem (c := (2 : ℝ)) (by norm_num) hmid
  rwa [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul, one_smul] at h2

theorem IsConeFace.mem_left_of_add_mem {F : Set X} (hF : IsConeFace F) {x y : X}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ∈ F) : x ∈ F :=
  hF.2.2.2.2 x y hx hy hxy

/-- Characterization of `IsConeFace` using additive closure instead of convexity. -/
theorem isConeFace_iff_add (F : Set X) :
    IsConeFace F ↔
      F.Nonempty ∧ F ⊆ {x : X | 0 ≤ x} ∧
        (∀ x ∈ F, ∀ y ∈ F, x + y ∈ F) ∧
        (∀ c : ℝ, 0 ≤ c → ∀ x ∈ F, c • x ∈ F) ∧
        (∀ x y : X, 0 ≤ x → 0 ≤ y → x + y ∈ F → x ∈ F) :=
  ⟨fun hF ↦ ⟨hF.nonempty, hF.subset_nonneg, fun _ hx _ hy ↦ hF.add_mem hx hy,
      hF.2.2.2.1, hF.2.2.2.2⟩,
    fun ⟨hne, hsub, hadd, hsmul, hface⟩ ↦
      ⟨hne, hsub, fun _ hx _ hy a b ha hb _ ↦ hadd _ (hsmul a ha _ hx) _ (hsmul b hb _ hy),
        hsmul, hface⟩⟩

variable [IsOrderedAddMonoid X]

theorem IsConeFace.mem_of_nonneg_of_le {F : Set X} (hF : IsConeFace F) {x y : X}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ∈ F) : x ∈ F :=
  hF.mem_left_of_add_mem hx (sub_nonneg.mpr hxy) (by rwa [add_sub_cancel])

/-- Equivalent order-interval characterization of a face of the positive cone. -/
theorem isConeFace_iff_orderInterval (F : Set X) :
    IsConeFace F ↔
      F.Nonempty ∧ F ⊆ {x : X | 0 ≤ x} ∧
        (∀ x ∈ F, ∀ y ∈ F, x + y ∈ F) ∧
        (∀ c : ℝ, 0 ≤ c → ∀ x ∈ F, c • x ∈ F) ∧
        (∀ x y : X, 0 ≤ x → x ≤ y → y ∈ F → x ∈ F) := by
  rw [isConeFace_iff_add]
  exact ⟨fun ⟨hne, hsub, hadd, hsmul, hface⟩ ↦
      ⟨hne, hsub, hadd, hsmul, fun x y hx hxy hy ↦
        hface x (y - x) hx (sub_nonneg.mpr hxy) (by rwa [add_sub_cancel])⟩,
    fun ⟨hne, hsub, hadd, hsmul, hord⟩ ↦
      ⟨hne, hsub, hadd, hsmul, fun x y hx hy hxy ↦
        hord x (x + y) hx (le_add_of_nonneg_right hy) hxy⟩⟩

/-- The full positive cone `{x : X | 0 ≤ x}` is a face of itself. -/
theorem isConeFace_nonneg [PosSMulMono ℝ X] : IsConeFace {x : X | 0 ≤ x} :=
  (isConeFace_iff_orderInterval _).mpr
    ⟨⟨0, le_rfl⟩, Subset.rfl, fun _ hx _ hy ↦ add_nonneg hx hy,
      fun _ hc _ hx ↦ smul_nonneg hc hx, fun _ _ hx _ _ ↦ hx⟩

/-- The trivial cone `{0}` is a face of `{x : X | 0 ≤ x}` when the order is antisymmetric. -/
theorem isConeFace_singleton_zero {Y : Type*} [AddCommGroup Y] [PartialOrder Y]
    [IsOrderedAddMonoid Y] [Module ℝ Y] : IsConeFace ({0} : Set Y) :=
  (isConeFace_iff_orderInterval _).mpr
    ⟨⟨0, rfl⟩, fun _ hx ↦ (mem_singleton_iff.mp hx) ▸ le_rfl,
      fun _ hx _ hy ↦ by simp [mem_singleton_iff.mp hx, mem_singleton_iff.mp hy],
      fun _ _ _ hx ↦ by simp [mem_singleton_iff.mp hx],
      fun _ _ hx hxy hy ↦ by
        rw [mem_singleton_iff] at hy ⊢
        exact le_antisymm (hy ▸ hxy) hx⟩

end ConeFaceAPI

/-- The nonnegative diagonal ray `{f : Fin 2 → ℝ | 0 ≤ f 0 ∧ f 0 = f 1}` is a nonempty convex
subcone of `(Fin 2 → ℝ)_+` that is not a cone face. -/
theorem not_isConeFace_diag_nonneg_pi_fin_two :
    ¬ IsConeFace {f : Fin 2 → ℝ | 0 ≤ f 0 ∧ f 0 = f 1} := by
  intro hF
  have h11 : (![1, 1] : Fin 2 → ℝ) ∈ {f : Fin 2 → ℝ | 0 ≤ f 0 ∧ f 0 = f 1} := ⟨zero_le_one, rfl⟩
  have h10 : (![1, 0] : Fin 2 → ℝ) ∈ {f : Fin 2 → ℝ | 0 ≤ f 0 ∧ f 0 = f 1} :=
    hF.mem_of_nonneg_of_le (x := ![1, 0]) (y := ![1, 1])
      (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num) h11
  exact one_ne_zero h10.2

/-- A map `T : F` (such as a `LinearMap` or `ContinuousLinearMap`) is *positive* if it maps
nonnegative elements to nonnegative elements. -/
def IsPositiveLinearMap {F X Y : Type*} [FunLike F X Y] [Zero X] [Preorder X]
    [Zero Y] [Preorder Y] (T : F) : Prop :=
  ∀ ⦃x : X⦄, 0 ≤ x → 0 ≤ T x

theorem isPositiveLinearMap_def {F X Y : Type*} [FunLike F X Y] [Zero X] [Preorder X]
    [Zero Y] [Preorder Y] (T : F) :
    IsPositiveLinearMap T = ∀ ⦃x : X⦄, 0 ≤ x → 0 ≤ T x := rfl

@[simp, grind =]
theorem isPositiveLinearMap_iff {F X Y : Type*} [FunLike F X Y] [Zero X] [Preorder X]
    [Zero Y] [Preorder Y] (T : F) :
    IsPositiveLinearMap T ↔ ∀ ⦃x : X⦄, 0 ≤ x → 0 ≤ T x := Iff.rfl

/-- Every positive additive group homomorphism between ordered additive groups is monotone. -/
theorem IsPositiveLinearMap.monotone {F X Y : Type*} [FunLike F X Y] [AddCommGroup X]
    [Preorder X] [IsOrderedAddMonoid X] [AddCommGroup Y] [Preorder Y] [IsOrderedAddMonoid Y]
    [AddMonoidHomClass F X Y] {T : F} (hT : IsPositiveLinearMap T) : Monotone T := fun a b hab ↦ by
  rw [← sub_nonneg] at hab ⊢
  simpa only [map_sub] using hT hab

/-- Composition of positive maps is positive. -/
theorem IsPositiveLinearMap.comp {F₁ F₂ F₃ X Y Z : Type*} [FunLike F₁ X Y] [FunLike F₂ Y Z]
    [FunLike F₃ X Z] [Zero X] [Preorder X] [Zero Y] [Preorder Y] [Zero Z] [Preorder Z]
    {S : F₂} {T : F₁} {U : F₃} (hcomp : ∀ x, U x = S (T x))
    (hS : IsPositiveLinearMap S) (hT : IsPositiveLinearMap T) :
    IsPositiveLinearMap U :=
  fun x hx ↦ hcomp x ▸ hS (hT hx)

/-- The identity linear map is positive. -/
theorem isPositiveLinearMap_id {X : Type*} [AddCommGroup X] [Preorder X] [Module ℝ X] :
    IsPositiveLinearMap (LinearMap.id (R := ℝ) (M := X)) := fun _ hx ↦ hx

/-- Negation on `ℝ` is not a positive linear map. -/
theorem not_isPositiveLinearMap_neg_id_real :
    ¬ IsPositiveLinearMap (-LinearMap.id (R := ℝ) (M := ℝ)) := by
  intro h
  have h1 := h (x := (1 : ℝ)) zero_le_one
  simp at h1
  linarith

/-- A map `T : F` (such as a `LinearMap` or `ContinuousLinearMap`) is *bipositive* if
`0 ≤ T x ↔ 0 ≤ x` for every `x`. -/
def IsBipositiveLinearMap {F X Y : Type*} [FunLike F X Y] [Zero X] [Preorder X]
    [Zero Y] [Preorder Y] (T : F) : Prop :=
  ∀ x : X, 0 ≤ T x ↔ 0 ≤ x

theorem isBipositiveLinearMap_def {F X Y : Type*} [FunLike F X Y] [Zero X] [Preorder X]
    [Zero Y] [Preorder Y] (T : F) :
    IsBipositiveLinearMap T = ∀ x : X, 0 ≤ T x ↔ 0 ≤ x := rfl

@[simp, grind =]
theorem isBipositiveLinearMap_iff {F X Y : Type*} [FunLike F X Y] [Zero X] [Preorder X]
    [Zero Y] [Preorder Y] (T : F) :
    IsBipositiveLinearMap T ↔ ∀ x : X, 0 ≤ T x ↔ 0 ≤ x := Iff.rfl

theorem IsBipositiveLinearMap.isPositiveLinearMap {F X Y : Type*} [FunLike F X Y]
    [Zero X] [Preorder X] [Zero Y] [Preorder Y] {T : F} (hT : IsBipositiveLinearMap T) :
    IsPositiveLinearMap T :=
  fun x hx ↦ (hT x).mpr hx

/-- A bipositive additive group homomorphism reflects and preserves the order: `T x ≤ T y ↔ x ≤ y`.
-/
theorem IsBipositiveLinearMap.le_iff {F X Y : Type*} [FunLike F X Y] [AddCommGroup X]
    [Preorder X] [IsOrderedAddMonoid X] [AddCommGroup Y] [Preorder Y] [IsOrderedAddMonoid Y]
    [AddMonoidHomClass F X Y] {T : F} (hT : IsBipositiveLinearMap T) (x y : X) :
    T x ≤ T y ↔ x ≤ y := by
  rw [← sub_nonneg, ← map_sub, hT (y - x), sub_nonneg]

/-- Every bipositive additive group homomorphism out of a partially ordered group is injective. -/
theorem IsBipositiveLinearMap.injective {F X Y : Type*} [FunLike F X Y] [AddCommGroup X]
    [PartialOrder X] [IsOrderedAddMonoid X] [AddCommGroup Y] [Preorder Y] [IsOrderedAddMonoid Y]
    [AddMonoidHomClass F X Y] {T : F} (hT : IsBipositiveLinearMap T) : Function.Injective T := by
  intro x y hxy
  exact le_antisymm ((hT.le_iff x y).mp hxy.le) ((hT.le_iff y x).mp hxy.ge)

/-- Composition of bipositive maps is bipositive. -/
theorem IsBipositiveLinearMap.comp {F₁ F₂ F₃ X Y Z : Type*} [FunLike F₁ X Y] [FunLike F₂ Y Z]
    [FunLike F₃ X Z] [Zero X] [Preorder X] [Zero Y] [Preorder Y] [Zero Z] [Preorder Z]
    {S : F₂} {T : F₁} {U : F₃} (hcomp : ∀ x, U x = S (T x))
    (hS : IsBipositiveLinearMap S) (hT : IsBipositiveLinearMap T) :
    IsBipositiveLinearMap U :=
  fun x ↦ by rw [hcomp, hS, hT]

/-- The identity linear map is bipositive. -/
theorem isBipositiveLinearMap_id {X : Type*} [AddCommGroup X] [Preorder X] [Module ℝ X] :
    IsBipositiveLinearMap (LinearMap.id (R := ℝ) (M := X)) := fun _ ↦ Iff.rfl

/-- The zero linear map on `ℝ` is positive but not bipositive. -/
theorem not_isBipositiveLinearMap_zero_real :
    ¬ IsBipositiveLinearMap (0 : ℝ →ₗ[ℝ] ℝ) := by
  intro h
  have h1 := (h (-1)).mp le_rfl
  linarith

/-- A `Submodule ℝ X` of a real vector lattice `X` is a *lattice ideal* if its underlying set is
solid (`LatticeOrderedAddCommGroup.IsSolid`): whenever `y ∈ I` and `|x| ≤ |y|`, one has `x ∈ I`. -/
def IsLatticeIdeal {X : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]
    (I : Submodule ℝ X) : Prop :=
  LatticeOrderedAddCommGroup.IsSolid (I : Set X)

theorem isLatticeIdeal_def {X : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]
    (I : Submodule ℝ X) :
    IsLatticeIdeal I = LatticeOrderedAddCommGroup.IsSolid (I : Set X) := rfl

@[simp, grind =]
theorem isLatticeIdeal_iff {X : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]
    (I : Submodule ℝ X) :
    IsLatticeIdeal I ↔ ∀ ⦃x y : X⦄, y ∈ I → |x| ≤ |y| → x ∈ I :=
  ⟨fun h _ _ hy hxy ↦ h hy hxy, fun h _ hy _ hxy ↦ h hy hxy⟩

theorem isLatticeIdeal_iff_isSolid {X : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]
    (I : Submodule ℝ X) :
    IsLatticeIdeal I ↔ LatticeOrderedAddCommGroup.IsSolid (I : Set X) := Iff.rfl

theorem isLatticeIdeal_top {X : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X] :
    IsLatticeIdeal (⊤ : Submodule ℝ X) :=
  (isLatticeIdeal_iff ⊤).mpr fun _ _ _ _ ↦ trivial

section LatticeIdealAPI

variable {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X]

private lemma two_smul_sup_eq {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] (x y : E) : (2 : ℝ) • (x ⊔ y) = (x + y) + |x - y| := by
  have h := two_nsmul_sup_eq_add_add_abs_sub x y
  rwa [two_nsmul, ← two_smul ℝ, abs_sub_comm] at h

theorem IsLatticeIdeal.abs_mem {I : Submodule ℝ X} (hI : IsLatticeIdeal I) {x : X} (hx : x ∈ I) :
    |x| ∈ I :=
  (isLatticeIdeal_iff I).mp hI hx (by rw [abs_abs])

theorem IsLatticeIdeal.sup_mem {I : Submodule ℝ X} (hI : IsLatticeIdeal I) {x y : X}
    (hx : x ∈ I) (hy : y ∈ I) : x ⊔ y ∈ I := by
  have hsup : x ⊔ y = (2⁻¹ : ℝ) • ((x + y) + |x - y|) := by
    rw [← two_smul_sup_eq, inv_smul_smul₀ (by norm_num)]
  rw [hsup]
  exact I.smul_mem _ (I.add_mem (I.add_mem hx hy) (hI.abs_mem (I.sub_mem hx hy)))

theorem IsLatticeIdeal.inf_mem {I : Submodule ℝ X} (hI : IsLatticeIdeal I) {x y : X}
    (hx : x ∈ I) (hy : y ∈ I) : x ⊓ y ∈ I := by
  have hinf : x ⊓ y = -((-x) ⊔ (-y)) := by rw [← neg_inf, neg_neg]
  rw [hinf]
  exact I.neg_mem (hI.sup_mem (I.neg_mem hx) (I.neg_mem hy))

/-- The nonnegative part `{x : X | 0 ≤ x ∧ x ∈ I}` of a lattice ideal `I` is a cone face. -/
theorem IsLatticeIdeal.isConeFace_nonneg [PosSMulMono ℝ X] {I : Submodule ℝ X}
    (hI : IsLatticeIdeal I) : IsConeFace {x : X | 0 ≤ x ∧ x ∈ I} :=
  (isConeFace_iff_orderInterval _).mpr
    ⟨⟨0, le_rfl, I.zero_mem⟩, fun _ hx ↦ hx.1,
      fun _ hx _ hy ↦ ⟨add_nonneg hx.1 hy.1, I.add_mem hx.2 hy.2⟩,
      fun _ hc _ hx ↦ ⟨smul_nonneg hc hx.1, I.smul_mem _ hx.2⟩,
      fun _ _ hx hxy hy ↦ ⟨hx, (isLatticeIdeal_iff I).mp hI hy.2 (abs_le_abs_of_nonneg hx hxy)⟩⟩

/-- A submodule `I` of a real vector lattice is a lattice ideal if and only if it is closed under
`|·|` and order-interval downward closed on the positive cone. -/
theorem isLatticeIdeal_iff_abs_mem_and_orderInterval (I : Submodule ℝ X) :
    IsLatticeIdeal I ↔
      (∀ x ∈ I, |x| ∈ I) ∧ (∀ x y : X, 0 ≤ x → x ≤ y → y ∈ I → x ∈ I) := by
  refine ⟨fun hI ↦ ⟨fun _ hx ↦ hI.abs_mem hx, fun _ _ hx hxy hy ↦
      (isLatticeIdeal_iff I).mp hI hy (abs_le_abs_of_nonneg hx hxy)⟩,
    fun ⟨habs, hord⟩ ↦ (isLatticeIdeal_iff I).mpr fun x y hy hxy ↦ ?_⟩
  have hpy : |y| ∈ I := habs y hy
  have hxpos : x⁺ ∈ I :=
    hord x⁺ |y| (posPart_nonneg x) ((sup_le (le_abs_self x) (abs_nonneg x)).trans hxy) hpy
  have hxneg : x⁻ ∈ I :=
    hord x⁻ |y| (negPart_nonneg x) ((sup_le (neg_le_abs x) (abs_nonneg x)).trans hxy) hpy
  rw [← posPart_sub_negPart x]
  exact I.sub_mem hxpos hxneg

theorem isLatticeIdeal_bot : IsLatticeIdeal (⊥ : Submodule ℝ X) :=
  (isLatticeIdeal_iff ⊥).mpr fun x y hy hxy ↦ by
    rw [Submodule.mem_bot] at hy ⊢
    rw [hy, abs_zero] at hxy
    have h0 : |x| = 0 := le_antisymm hxy (abs_nonneg x)
    exact le_antisymm ((le_abs_self x).trans_eq h0)
      (by simpa [h0] using neg_le_abs x)

end LatticeIdealAPI

/-- The diagonal line `{f : Fin 2 → ℝ | f 0 = f 1}` is a submodule of `Fin 2 → ℝ` that is not a
lattice ideal. -/
theorem not_isLatticeIdeal_diag_pi_fin_two :
    ¬ IsLatticeIdeal (Submodule.span ℝ {((![1, 1]) : Fin 2 → ℝ)}) := by
  intro hI
  have h11 : (![1, 1] : Fin 2 → ℝ) ∈ Submodule.span ℝ {((![1, 1]) : Fin 2 → ℝ)} :=
    Submodule.subset_span rfl
  have hle : |(![1, 0] : Fin 2 → ℝ)| ≤ |(![1, 1] : Fin 2 → ℝ)| := fun i ↦ by
    fin_cases i <;> norm_num
  have h10 : (![1, 0] : Fin 2 → ℝ) ∈ Submodule.span ℝ {((![1, 1]) : Fin 2 → ℝ)} :=
    (isLatticeIdeal_iff _).mp hI h11 hle
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp h10
  have h0 : r = 1 := by simpa using congrFun hr 0
  have h1 : r = 0 := by simpa using congrFun hr 1
  exact one_ne_zero (h0.symm.trans h1)

/-- A bipositive linear map between real vector lattices whose image of the positive cone is a
cone face preserves lattice moduli. -/
theorem IsBipositiveLinearMap.map_abs_of_isConeFace {X Z : Type*}
    [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X]
    [AddCommGroup Z] [Lattice Z] [IsOrderedAddMonoid Z] [Module ℝ Z]
    {J : X →ₗ[ℝ] Z} (hJ : IsBipositiveLinearMap J)
    (hface : IsConeFace (J '' {x : X | 0 ≤ x})) (x : X) :
    J |x| = |J x| := by
  have hmono : Monotone J := hJ.isPositiveLinearMap.monotone
  have habs_le : |J x| ≤ J |x| :=
    sup_le (hmono (le_abs_self x)) (map_neg J x ▸ hmono (neg_le_abs x))
  have hmem : |J x| ∈ J '' {u : X | 0 ≤ u} :=
    hface.mem_of_nonneg_of_le (abs_nonneg (J x)) habs_le ⟨|x|, abs_nonneg x, rfl⟩
  obtain ⟨y, _, hy⟩ := hmem
  have hxy : x ≤ y := (hJ.le_iff x y).mp (hy.symm ▸ le_abs_self (J x))
  have hnxy : -x ≤ y := (hJ.le_iff (-x) y).mp (by rw [map_neg, hy]; exact neg_le_abs (J x))
  have hy_le : y ≤ |x| := (hJ.le_iff y |x|).mp (hy.symm ▸ habs_le)
  rw [← le_antisymm hy_le (sup_le hxy hnxy), hy]

/-- A bipositive linear map between real vector lattices whose image of the positive cone is a
cone face preserves binary suprema. -/
theorem IsBipositiveLinearMap.map_sup_of_isConeFace {X Z : Type*}
    [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X]
    [AddCommGroup Z] [Lattice Z] [IsOrderedAddMonoid Z] [Module ℝ Z]
    {J : X →ₗ[ℝ] Z} (hJ : IsBipositiveLinearMap J)
    (hface : IsConeFace (J '' {x : X | 0 ≤ x})) (x y : X) :
    J (x ⊔ y) = J x ⊔ J y := by
  have hstep : (2 : ℝ) • J (x ⊔ y) = (2 : ℝ) • (J x ⊔ J y) := by
    rw [← map_smul, two_smul_sup_eq, map_add, map_add, hJ.map_abs_of_isConeFace hface, map_sub,
      ← two_smul_sup_eq]
  exact smul_right_injective Z (by norm_num : (2 : ℝ) ≠ 0) hstep

/-- A bipositive linear map between real vector lattices whose image of the positive cone is a
cone face preserves binary infima. -/
theorem IsBipositiveLinearMap.map_inf_of_isConeFace {X Z : Type*}
    [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X]
    [AddCommGroup Z] [Lattice Z] [IsOrderedAddMonoid Z] [Module ℝ Z]
    {J : X →ₗ[ℝ] Z} (hJ : IsBipositiveLinearMap J)
    (hface : IsConeFace (J '' {x : X | 0 ≤ x})) (x y : X) :
    J (x ⊓ y) = J x ⊓ J y := by
  have h := hJ.map_sup_of_isConeFace hface (-x) (-y)
  rw [map_neg, map_neg, ← neg_inf, ← neg_inf, map_neg] at h
  exact neg_inj.mp h

/-- The range of a bipositive linear map between real vector lattices whose image of the positive
cone is a cone face is a lattice ideal. -/
theorem IsBipositiveLinearMap.isLatticeIdeal_range_of_isConeFace {X Z : Type*}
    [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X]
    [AddCommGroup Z] [Lattice Z] [IsOrderedAddMonoid Z] [Module ℝ Z]
    {J : X →ₗ[ℝ] Z} (hJ : IsBipositiveLinearMap J)
    (hface : IsConeFace (J '' {x : X | 0 ≤ x})) :
    IsLatticeIdeal (LinearMap.range J) := by
  refine (isLatticeIdeal_iff_abs_mem_and_orderInterval _).mpr ⟨?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨|x|, hJ.map_abs_of_isConeFace hface x⟩
  · rintro z _ hz0 hzy ⟨x, rfl⟩
    have hx0 : 0 ≤ x := (hJ x).mp (hz0.trans hzy)
    obtain ⟨u, _, rfl⟩ := hface.mem_of_nonneg_of_le hz0 hzy ⟨x, hx0, rfl⟩
    exact ⟨u, rfl⟩

end FacesAndIdeals

/-! ### Andô–Krein–Šmulian Bounded Decomposition and Automatic Continuity -/

section AndoKreinSmulian

private lemma exists_approx_decomp_of_isGeneratingCone {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Preorder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    (hgen : IsGeneratingCone X) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : X, ∃ y z : X,
      0 ≤ y ∧ 0 ≤ z ∧ ‖y‖ ≤ M * ‖x‖ ∧ ‖z‖ ≤ M * ‖x‖ ∧ ‖x - (y - z)‖ ≤ (1 / 2) * ‖x‖ := by
  let D : Set X := {x : X | ∃ y z : X, 0 ≤ y ∧ 0 ≤ z ∧ ‖y‖ ≤ 1 ∧ ‖z‖ ≤ 1 ∧ x = y - z}
  have hD_symm : ∀ x ∈ D, -x ∈ D := by
    rintro x ⟨y, z, hy0, hz0, hy1, hz1, rfl⟩
    exact ⟨z, y, hz0, hy0, hz1, hy1, neg_sub y z⟩
  have hD_conv : Convex ℝ D := by
    rintro x₁ ⟨y₁, z₁, hy₁0, hz₁0, hy₁1, hz₁1, rfl⟩ x₂ ⟨y₂, z₂, hy₂0, hz₂0, hy₂1, hz₂1, rfl⟩
      a b ha hb hab
    have hcomb : ∀ u₁ u₂ : X, ‖u₁‖ ≤ 1 → ‖u₂‖ ≤ 1 → ‖a • u₁ + b • u₂‖ ≤ 1 := fun u₁ u₂ h1 h2 ↦
      calc ‖a • u₁ + b • u₂‖ ≤ ‖a • u₁‖ + ‖b • u₂‖ := norm_add_le _ _
        _ = a * ‖u₁‖ + b * ‖u₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left h1 ha)
          (mul_le_mul_of_nonneg_left h2 hb)
        _ = 1 := by linarith
    refine ⟨a • y₁ + b • y₂, a • z₁ + b • z₂,
      add_nonneg (smul_nonneg ha hy₁0) (smul_nonneg hb hy₂0),
      add_nonneg (smul_nonneg ha hz₁0) (smul_nonneg hb hz₂0),
      hcomb y₁ y₂ hy₁1 hy₂1, hcomb z₁ z₂ hz₁1 hz₂1, ?_⟩
    rw [smul_sub, smul_sub]
    abel
  have hcover : (⋃ n : ℕ, closure (((n : ℝ) + 1) • D)) = univ := by
    refine eq_univ_of_forall fun x ↦ mem_iUnion.mpr ?_
    obtain ⟨y, z, hy0, hz0, rfl⟩ := hgen x
    obtain ⟨n, hn⟩ := exists_nat_gt (max ‖y‖ ‖z‖)
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine ⟨n, subset_closure ⟨((n : ℝ) + 1)⁻¹ • y - ((n : ℝ) + 1)⁻¹ • z, ?_, ?_⟩⟩
    · refine ⟨((n : ℝ) + 1)⁻¹ • y, ((n : ℝ) + 1)⁻¹ • z,
        smul_nonneg (inv_nonneg.mpr hn1.le) hy0, smul_nonneg (inv_nonneg.mpr hn1.le) hz0, ?_, ?_,
        rfl⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn1), inv_mul_le_iff₀ hn1, mul_one]
        exact (le_max_left _ _).trans (hn.le.trans (by linarith))
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn1), inv_mul_le_iff₀ hn1, mul_one]
        exact (le_max_right _ _).trans (hn.le.trans (by linarith))
    · dsimp only
      rw [smul_sub, smul_inv_smul₀ hn1.ne', smul_inv_smul₀ hn1.ne']
  obtain ⟨n, hne⟩ := nonempty_interior_of_iUnion_of_closed (fun _ ↦ isClosed_closure) hcover
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have hball_cl : ball x₀ r ⊆ closure (((n : ℝ) + 1) • D) := hball.trans interior_subset
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let x₁ : X := ((n : ℝ) + 1)⁻¹ • x₀
  let δ : ℝ := ((n : ℝ) + 1)⁻¹ * r
  have hδ : 0 < δ := mul_pos (inv_pos.mpr hn1) hr
  have hball_D : ball x₁ δ ⊆ closure D := by
    intro w hw
    have hw' : ((n : ℝ) + 1) • w ∈ ball x₀ r := by
      rw [mem_ball, dist_eq_norm] at hw ⊢
      have hsub : ((n : ℝ) + 1) • w - x₀ = ((n : ℝ) + 1) • (w - x₁) := by
        rw [smul_sub, smul_inv_smul₀ hn1.ne']
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hn1]
      exact (lt_inv_mul_iff₀ hn1).mp hw
    have hcl := hball_cl hw'
    have hsmul_eq : (fun u : X ↦ ((n : ℝ) + 1)⁻¹ • u) '' (((n : ℝ) + 1) • D) = D := by
      ext u
      simp only [mem_image, mem_smul_set]
      refine ⟨fun ⟨_, ⟨v, hv, rfl⟩, hvu⟩ ↦ ?_,
        fun hu ↦ ⟨((n : ℝ) + 1) • u, ⟨u, hu, rfl⟩, inv_smul_smul₀ hn1.ne' u⟩⟩
      rw [inv_smul_smul₀ hn1.ne'] at hvu
      exact hvu ▸ hv
    have hcont : Continuous (fun u : X ↦ ((n : ℝ) + 1)⁻¹ • u) :=
      continuous_const.smul continuous_id
    have hmem := image_closure_subset_closure_image hcont ⟨_, hcl, rfl⟩
    dsimp only at hmem
    rwa [hsmul_eq, inv_smul_smul₀ hn1.ne'] at hmem
  have hball0 : ball (0 : X) δ ⊆ closure D := by
    intro w hw
    have hw1 : x₁ + w ∈ closure D := hball_D <| by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      rwa [mem_ball, dist_zero_right] at hw
    have hw2 : -x₁ + w ∈ closure D := by
      have hneg : x₁ - w ∈ closure D := hball_D <| by
        rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
        rwa [mem_ball, dist_zero_right] at hw
      have hsub : Neg.neg '' D ⊆ D := by rintro _ ⟨v, hv, rfl⟩; exact hD_symm v hv
      have hcl_neg := (closure_mono hsub)
        (image_closure_subset_closure_image continuous_neg ⟨x₁ - w, hneg, rfl⟩)
      simpa [sub_eq_add_neg, add_comm] using hcl_neg
    have hmid := hD_conv.closure hw1 hw2 (a := (2⁻¹ : ℝ)) (b := (2⁻¹ : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    have hEq : (2⁻¹ : ℝ) • (x₁ + w) + (2⁻¹ : ℝ) • (-x₁ + w) = w := by
      rw [smul_add, smul_add, smul_neg]
      have h1 : (2⁻¹ : ℝ) • w + (2⁻¹ : ℝ) • w = w := by rw [← add_smul]; norm_num
      calc (2⁻¹ : ℝ) • x₁ + (2⁻¹ : ℝ) • w + (-((2⁻¹ : ℝ) • x₁) + (2⁻¹ : ℝ) • w)
          = ((2⁻¹ : ℝ) • x₁ + -((2⁻¹ : ℝ) • x₁)) + ((2⁻¹ : ℝ) • w + (2⁻¹ : ℝ) • w) := by abel
        _ = w := by rw [add_neg_cancel, zero_add, h1]
    rwa [hEq] at hmid
  refine ⟨2 / δ, by positivity, fun x ↦ ?_⟩
  by_cases hx : ‖x‖ = 0
  · refine ⟨0, 0, le_rfl, le_rfl, by simp [hx], by simp [hx], by simp [hx]⟩
  · have hxpos : 0 < ‖x‖ := (norm_nonneg x).lt_of_ne' hx
    let t : ℝ := (δ / 2) / ‖x‖
    have htpos : 0 < t := by positivity
    have htinv : t⁻¹ = (2 / δ) * ‖x‖ := by dsimp only [t]; field_simp
    have htx_mem : t • x ∈ closure D := hball0 <| by
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
      dsimp only [t]
      rw [div_mul_cancel₀ _ hx]
      linarith
    obtain ⟨w, ⟨y₀, z₀, hy₀, hz₀, hy₀1, hz₀1, rfl⟩, hdist⟩ :=
      Metric.mem_closure_iff.mp htx_mem (δ / 4) (by positivity)
    refine ⟨t⁻¹ • y₀, t⁻¹ • z₀, smul_nonneg (inv_nonneg.mpr htpos.le) hy₀,
      smul_nonneg (inv_nonneg.mpr htpos.le) hz₀, ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr htpos), htinv]
      exact mul_le_of_le_one_right (by positivity) hy₀1
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr htpos), htinv]
      exact mul_le_of_le_one_right (by positivity) hz₀1
    · have hsub : x - (t⁻¹ • y₀ - t⁻¹ • z₀) = t⁻¹ • (t • x - (y₀ - z₀)) := by
        rw [smul_sub, inv_smul_smul₀ htpos.ne', smul_sub]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr htpos)]
      rw [dist_eq_norm] at hdist
      calc t⁻¹ * ‖t • x - (y₀ - z₀)‖ ≤ t⁻¹ * (δ / 4) :=
            mul_le_mul_of_nonneg_left hdist.le (inv_nonneg.mpr htpos.le)
        _ = (1 / 2) * ‖x‖ := by rw [htinv]; field_simp; norm_num

/-- **Andô–Krein–Šmulian bounded positive decomposition**: in a real Banach space `X` with a
closed generating positive cone, there exists `c > 0` such that every `x : X` admits a
decomposition `x = y - z` with `0 ≤ y`, `0 ≤ z`, and `‖y‖ + ‖z‖ ≤ c * ‖x‖`. -/
theorem exists_decomp_norm_le_of_isGeneratingCone {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Preorder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : X, ∃ y z : X,
      0 ≤ y ∧ 0 ≤ z ∧ x = y - z ∧ ‖y‖ + ‖z‖ ≤ c * ‖x‖ := by
  obtain ⟨M, hM, happrox⟩ := exists_approx_decomp_of_isGeneratingCone hgen
  choose fy fz hfy0 hfz0 hfynorm hfznorm hferr using happrox
  refine ⟨4 * M, by positivity, fun x ↦ ?_⟩
  let seq : ℕ → X := Nat.rec x (fun _ r ↦ r - (fy r - fz r))
  have hseq_norm : ∀ n : ℕ, ‖seq n‖ ≤ (1 / 2 : ℝ) ^ n * ‖x‖ := fun n ↦ by
    induction n with
    | zero => simp [seq]
    | succ k ih =>
      calc ‖seq (k + 1)‖ = ‖seq k - (fy (seq k) - fz (seq k))‖ := rfl
        _ ≤ (1 / 2) * ‖seq k‖ := hferr (seq k)
        _ ≤ (1 / 2) * ((1 / 2 : ℝ) ^ k * ‖x‖) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (k + 1) * ‖x‖ := by ring
  let yseq : ℕ → X := fun n ↦ fy (seq n)
  let zseq : ℕ → X := fun n ↦ fz (seq n)
  have hy_norm : ∀ n : ℕ, ‖yseq n‖ ≤ (M * ‖x‖) * (1 / 2 : ℝ) ^ n := fun n ↦ by
    calc ‖yseq n‖ ≤ M * ‖seq n‖ := hfynorm (seq n)
      _ ≤ M * ((1 / 2 : ℝ) ^ n * ‖x‖) := mul_le_mul_of_nonneg_left (hseq_norm n) hM.le
      _ = (M * ‖x‖) * (1 / 2 : ℝ) ^ n := by ring
  have hz_norm : ∀ n : ℕ, ‖zseq n‖ ≤ (M * ‖x‖) * (1 / 2 : ℝ) ^ n := fun n ↦ by
    calc ‖zseq n‖ ≤ M * ‖seq n‖ := hfznorm (seq n)
      _ ≤ M * ((1 / 2 : ℝ) ^ n * ‖x‖) := mul_le_mul_of_nonneg_left (hseq_norm n) hM.le
      _ = (M * ‖x‖) * (1 / 2 : ℝ) ^ n := by ring
  have hgeom : Summable (fun n : ℕ ↦ (M * ‖x‖) * (1 / 2 : ℝ) ^ n) :=
    summable_geometric_two.mul_left (M * ‖x‖)
  have hysum : Summable yseq := Summable.of_norm_bounded hgeom hy_norm
  have hzsum : Summable zseq := Summable.of_norm_bounded hgeom hz_norm
  have hy0 : 0 ≤ ∑' n, yseq n :=
    hclosed.mem_of_tendsto hysum.hasSum.tendsto_sum_nat
      (Eventually.of_forall fun N ↦ Finset.sum_nonneg fun k _ ↦ hfy0 (seq k))
  have hz0 : 0 ≤ ∑' n, zseq n :=
    hclosed.mem_of_tendsto hzsum.hasSum.tendsto_sum_nat
      (Eventually.of_forall fun N ↦ Finset.sum_nonneg fun k _ ↦ hfz0 (seq k))
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, (yseq k - zseq k) = x - seq N := fun N ↦ by
    induction N with
    | zero => simp [seq]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      change x - seq k + (fy (seq k) - fz (seq k)) = x - (seq k - (fy (seq k) - fz (seq k)))
      abel
  have hseq_tendsto : Tendsto seq atTop (𝓝 0) :=
    squeeze_zero_norm hseq_norm <| by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const ‖x‖
  have hlim1 : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (yseq k - zseq k)) atTop
      (𝓝 ((∑' n, yseq n) - (∑' n, zseq n))) := by
    have h := (hysum.hasSum.sub hzsum.hasSum).tendsto_sum_nat
    exact h
  have hlim2 : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (yseq k - zseq k)) atTop (𝓝 x) := by
    have h := tendsto_const_nhds (x := x) |>.sub hseq_tendsto
    rw [sub_zero] at h
    exact h.congr fun N ↦ (hpart N).symm
  have hxeq : x = (∑' n, yseq n) - (∑' n, zseq n) := tendsto_nhds_unique hlim2 hlim1
  have htsum_geom : (∑' n : ℕ, (M * ‖x‖) * (1 / 2 : ℝ) ^ n) = 2 * M * ‖x‖ := by
    rw [tsum_mul_left, tsum_geometric_two]; ring
  have hynorm_sum : Summable (fun n ↦ ‖yseq n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hy_norm hgeom
  have hznorm_sum : Summable (fun n ↦ ‖zseq n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hz_norm hgeom
  have hyn : ‖∑' n, yseq n‖ ≤ 2 * M * ‖x‖ :=
    (norm_tsum_le_tsum_norm hynorm_sum).trans
      ((hynorm_sum.tsum_le_tsum hy_norm hgeom).trans_eq htsum_geom)
  have hzn : ‖∑' n, zseq n‖ ≤ 2 * M * ‖x‖ :=
    (norm_tsum_le_tsum_norm hznorm_sum).trans
      ((hznorm_sum.tsum_le_tsum hz_norm hgeom).trans_eq htsum_geom)
  exact ⟨∑' n, yseq n, ∑' n, zseq n, hy0, hz0, hxeq, by linarith⟩

/-- **Automatic boundedness of positive linear maps**: every positive `ℝ`-linear map from a real
Banach space with a closed generating cone into an ordered seminormed space with a normal cone is
bounded. -/
theorem LinearMap.exists_norm_apply_le_of_isPositiveLinearMap {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Preorder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Preorder Y] [IsOrderedAddMonoid Y]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X) (hnorm : IsNormalCone Y)
    (T : X →ₗ[ℝ] Y) (hT : IsPositiveLinearMap T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, ‖T x‖ ≤ C * ‖x‖ := by
  obtain ⟨M, _, hYnorm⟩ := hnorm
  obtain ⟨c, hc, hdecomp⟩ := exists_decomp_norm_le_of_isGeneratingCone hclosed hgen
  have hball : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : X, 0 ≤ x → ‖x‖ ≤ 1 → ‖T x‖ ≤ K := by
    by_contra! h_unb
    choose x hx0 hxnorm hxT using fun n : ℕ ↦
      h_unb (((n : ℝ) + 1) * (2 : ℝ) ^ n) (by positivity)
    let term : ℕ → X := fun n ↦ ((1 / 2 : ℝ) ^ n) • x n
    have hinv_nonneg : ∀ n : ℕ, 0 ≤ (1 / 2 : ℝ) ^ n := fun n ↦ pow_nonneg (by norm_num) n
    have hterm_nonneg : ∀ n : ℕ, 0 ≤ term n := fun n ↦ smul_nonneg (hinv_nonneg n) (hx0 n)
    have hsummable : Summable term := by
      refine Summable.of_norm_bounded summable_geometric_two fun n ↦ ?_
      dsimp only [term]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hinv_nonneg n)]
      exact mul_le_of_le_one_right (hinv_nonneg n) (hxnorm n)
    let s : X := ∑' n, term n
    have hle_s : ∀ n : ℕ, term n ≤ s := fun n ↦ by
      have hlim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + n + 1), term k - term n)
          atTop (𝓝 (s - term n)) :=
        (hsummable.hasSum.tendsto_sum_nat.comp
          (tendsto_add_atTop_nat (n + 1))).sub tendsto_const_nhds
      have hmem : ∀ N : ℕ,
          ∑ k ∈ Finset.range (N + n + 1), term k - term n ∈ {z : X | 0 ≤ z} := fun N ↦ by
        change 0 ≤ _
        have hmem_n : n ∈ Finset.range (N + n + 1) := Finset.mem_range.mpr (by omega)
        rw [← Finset.add_sum_erase _ _ hmem_n, add_sub_cancel_left]
        exact Finset.sum_nonneg fun k _ ↦ hterm_nonneg k
      exact sub_nonneg.mp (hclosed.mem_of_tendsto hlim (Eventually.of_forall hmem))
    obtain ⟨N, hN⟩ := exists_nat_gt (M * ‖T s‖)
    have hle_Ts : ‖T (term N)‖ ≤ M * ‖T s‖ :=
      hYnorm (T (term N)) (T s) (hT (hterm_nonneg N)) (hT.monotone (hle_s N))
    have hgt : (N : ℝ) + 1 < ‖T (term N)‖ := by
      dsimp only [term]
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hinv_nonneg N), one_div, inv_pow]
      exact (lt_inv_mul_iff₀' (by positivity)).mpr (hxT N)
    linarith
  obtain ⟨K, hK0, hK⟩ := hball
  have hnonneg : ∀ u : X, 0 ≤ u → ‖T u‖ ≤ K * ‖u‖ := fun u hu ↦ by
    by_cases h0 : ‖u‖ = 0
    · rw [h0, mul_zero, norm_eq_zero.mp h0, map_zero, norm_zero]
    · have hupos : 0 < ‖u‖ := (norm_nonneg u).lt_of_ne' h0
      have hun1 : ‖‖u‖⁻¹ • u‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hupos), inv_mul_cancel₀ h0]
      have hbound := hK (‖u‖⁻¹ • u) (smul_nonneg (inv_nonneg.mpr hupos.le) hu) hun1
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hupos),
        inv_mul_le_iff₀ hupos, mul_comm] at hbound
      exact hbound
  refine ⟨K * c, mul_nonneg hK0 hc.le, fun x ↦ ?_⟩
  obtain ⟨y, z, hy0, hz0, rfl, hyz⟩ := hdecomp x
  calc ‖T (y - z)‖ = ‖T y - T z‖ := by rw [map_sub]
    _ ≤ ‖T y‖ + ‖T z‖ := norm_sub_le _ _
    _ ≤ K * ‖y‖ + K * ‖z‖ := add_le_add (hnonneg y hy0) (hnonneg z hz0)
    _ = K * (‖y‖ + ‖z‖) := (mul_add K ‖y‖ ‖z‖).symm
    _ ≤ K * (c * ‖y - z‖) := mul_le_mul_of_nonneg_left hyz hK0
    _ = (K * c) * ‖y - z‖ := (mul_assoc K c _).symm

/-- **Automatic continuity of positive linear maps**: every positive `ℝ`-linear map from a real
Banach space with a closed generating cone into an ordered seminormed space with a normal cone is
continuous. -/
theorem LinearMap.continuous_of_isPositiveLinearMap {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Preorder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Preorder Y] [IsOrderedAddMonoid Y]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X) (hnorm : IsNormalCone Y)
    (T : X →ₗ[ℝ] Y) (hT : IsPositiveLinearMap T) : Continuous T := by
  obtain ⟨C, _, hC⟩ := T.exists_norm_apply_le_of_isPositiveLinearMap hclosed hgen hnorm hT
  exact (T.mkContinuous C hC).continuous

/-- Promote a positive `ℝ`-linear map from a Banach space with a closed generating cone into an
ordered seminormed space with a normal cone to a `ContinuousLinearMap`. -/
noncomputable def LinearMap.toContinuousLinearMapOfIsPositive {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Preorder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Preorder Y] [IsOrderedAddMonoid Y]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X) (hnorm : IsNormalCone Y)
    (T : X →ₗ[ℝ] Y) (hT : IsPositiveLinearMap T) : X →L[ℝ] Y :=
  { T with cont := T.continuous_of_isPositiveLinearMap hclosed hgen hnorm hT }

theorem LinearMap.toContinuousLinearMapOfIsPositive_def {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Preorder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Preorder Y] [IsOrderedAddMonoid Y]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X) (hnorm : IsNormalCone Y)
    (T : X →ₗ[ℝ] Y) (hT : IsPositiveLinearMap T) :
    T.toContinuousLinearMapOfIsPositive hclosed hgen hnorm hT =
      { T with cont := T.continuous_of_isPositiveLinearMap hclosed hgen hnorm hT } := rfl

@[simp, grind =]
theorem LinearMap.toContinuousLinearMapOfIsPositive_apply {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Preorder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Preorder Y] [IsOrderedAddMonoid Y]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X) (hnorm : IsNormalCone Y)
    (T : X →ₗ[ℝ] Y) (hT : IsPositiveLinearMap T) (x : X) :
    T.toContinuousLinearMapOfIsPositive hclosed hgen hnorm hT x = T x := rfl

end AndoKreinSmulian

end
