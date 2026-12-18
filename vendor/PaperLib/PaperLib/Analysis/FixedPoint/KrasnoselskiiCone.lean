module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Geometry.Convex.Cone.Pointed
public import TauCeti.Analysis.Normed.Module.Ball.Retraction

import PaperLib.Analysis.FixedPoint.SchaeferRetraction
import TauCeti.Analysis.Convex.SchauderFixedPoint
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Krasnosel'skii Cone Compression and Expansion Fixed-Point Theorems

This module develops proper closed convex cones, truncated cone balls, annular cone shells, and
concave functional slices in real normed and seminormed vector spaces, together with
Krasnosel'skii's cone compression and expansion fixed-point theorems in one dimension, along
invariant unit rays, and for compact operators on truncated cone balls and functional cone slices
via `TauCeti.schauderFixedPoint_closedConvex_continuousOn`.

## Main declarations

- `IsProperConvexCone`, `coneTruncatedBall`, `coneAnnulus`, `coneFunctionalSlice`,
  `radialRetraction_mem_coneTruncatedBall`: proper closed convex cones, truncated cone balls,
  annular cone shells, functional cone slices, and cone-truncated radial retraction invariance via
  `TauCeti.radialRetraction`.
- `IsConeCompressionOn`, `IsConeExpansionOn`,
  `exists_fixedPoint_coneAnnulus_Ici_of_isConeCompressionOn`,
  `exists_fixedPoint_coneAnnulus_Ici_of_isConeExpansionOn`,
  `exists_fixedPoint_coneAnnulus_of_ray_isConeCompressionOn`,
  `exists_fixedPoint_coneAnnulus_of_ray_isConeExpansionOn`,
  `exists_fixedPoint_coneAnnulus_of_norm_ge_on_coneTruncatedBall`,
  `exists_fixedPoint_coneAnnulus_of_coneFunctionalSlice`: Krasnosel'skii cone compression and
  expansion fixed-point theorems.
-/

@[expose] public section
open scoped Pointwise

section ProperConesAndAnnularShells

open Metric Set

/-- A subset $K \subseteq E$ of a real normed space $E$ is a *proper closed convex cone* if $K$ is
closed, convex, contains $0$, is invariant under nonnegative scalar multiplication, and is pointed
($x \in K$ and $-x \in K$ imply $x = 0$). -/
def IsProperConvexCone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Set E) : Prop :=
  IsClosed K ∧ Convex ℝ K ∧ (0 : E) ∈ K ∧ (∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K) ∧
    (∀ x ∈ K, -x ∈ K → x = 0)

/-- Definitional equality expanding `IsProperConvexCone K` in a real normed space. -/
lemma isProperConvexCone_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Set E) :
    IsProperConvexCone K =
      (IsClosed K ∧ Convex ℝ K ∧ (0 : E) ∈ K ∧ (∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K) ∧
        (∀ x ∈ K, -x ∈ K → x = 0)) := rfl

/-- Equivalence characterizing `IsProperConvexCone K` in a real normed space. -/
@[simp, grind =]
lemma isProperConvexCone_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} :
    IsProperConvexCone K ↔
      IsClosed K ∧ Convex ℝ K ∧ (0 : E) ∈ K ∧ (∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K) ∧
        (∀ x ∈ K, -x ∈ K → x = 0) := Iff.rfl

namespace IsProperConvexCone

/-- Every proper closed convex cone in a real normed space is closed. -/
lemma isClosed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK : IsProperConvexCone K) : IsClosed K := hK.1

/-- Every proper closed convex cone in a real normed space is convex over $\mathbb{R}$. -/
lemma convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK : IsProperConvexCone K) : Convex ℝ K := hK.2.1

/-- Every proper closed convex cone in a real normed space contains the origin. -/
lemma zero_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK : IsProperConvexCone K) : (0 : E) ∈ K := hK.2.2.1

/-- Nonnegative scalar multiplication preserves a proper closed convex cone. -/
lemma smul_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK : IsProperConvexCone K) {c : ℝ} (hc : 0 ≤ c) {x : E} (hx : x ∈ K) :
    c • x ∈ K := hK.2.2.2.1 c hc x hx

/-- Pointedness of a proper closed convex cone: $x \in K$ and $-x \in K$ imply $x = 0$. -/
lemma eq_zero_of_neg_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK : IsProperConvexCone K) {x : E} (hx : x ∈ K) (hnx : -x ∈ K) : x = 0 := hK.2.2.2.2 x hx hnx

/-- Every proper closed convex cone in a real normed space is closed under vector addition. -/
lemma add_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK : IsProperConvexCone K) {x y : E} (hx : x ∈ K) (hy : y ∈ K) : x + y ∈ K := by
  have hmid : (2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • y ∈ K :=
    hK.convex hx hy (by positivity) (by positivity) (by ring)
  have hscale := hK.smul_mem (by norm_num : (0 : ℝ) ≤ 2) hmid
  rwa [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, one_smul] at hscale

/-- Pointedness identity $K \cap (-K) = \{0\}$ for a proper closed convex cone. -/
lemma inter_neg_eq_singleton_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsProperConvexCone K) : K ∩ -K = {(0 : E)} := by
  ext x; simp only [mem_inter_iff, Set.mem_neg, mem_singleton_iff]
  exact ⟨fun ⟨hx, hnx⟩ ↦ hK.eq_zero_of_neg_mem hx hnx,
    by rintro rfl; exact ⟨hK.zero_mem, by rw [neg_zero]; exact hK.zero_mem⟩⟩

/-- Canonical bundled `PointedCone ℝ E` associated to `IsProperConvexCone`. -/
def toPointedCone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK : IsProperConvexCone K) : PointedCone ℝ E where
  carrier := K
  add_mem' hx hy := hK.add_mem hx hy
  zero_mem' := hK.zero_mem
  smul_mem' c _ hx := hK.smul_mem c.2 hx

/-- Definitional equality for the bundled `PointedCone ℝ E` of a proper closed convex cone. -/
lemma toPointedCone_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK : IsProperConvexCone K) :
    hK.toPointedCone =
      { carrier := K, add_mem' := fun hx hy ↦ hK.add_mem hx hy,
        zero_mem' := hK.zero_mem, smul_mem' := fun c _ hx ↦ hK.smul_mem c.2 hx } := rfl

/-- The underlying set of `hK.toPointedCone` equals $K$. -/
@[simp, grind =]
lemma coe_toPointedCone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK : IsProperConvexCone K) : (hK.toPointedCone : Set E) = K := rfl

/-- Membership in `hK.toPointedCone` is equivalent to membership in $K$. -/
@[simp, grind =]
lemma mem_toPointedCone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK : IsProperConvexCone K) {x : E} : x ∈ hK.toPointedCone ↔ x ∈ K := Iff.rfl

/-- The Cartesian product $K_1 \times K_2$ of two proper closed convex cones is a proper closed
convex cone. -/
lemma prod {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K₁ : Set E} {K₂ : Set F}
    (hK₁ : IsProperConvexCone K₁) (hK₂ : IsProperConvexCone K₂) : IsProperConvexCone (K₁ ×ˢ K₂) :=
  ⟨hK₁.isClosed.prod hK₂.isClosed, hK₁.convex.prod hK₂.convex, ⟨hK₁.zero_mem, hK₂.zero_mem⟩,
    fun _ hc _ hx ↦ ⟨hK₁.smul_mem hc hx.1, hK₂.smul_mem hc hx.2⟩,
    fun _ hx hnx ↦ Prod.ext (hK₁.eq_zero_of_neg_mem hx.1 hnx.1)
      (hK₂.eq_zero_of_neg_mem hx.2 hnx.2)⟩

end IsProperConvexCone

/-- Non-vacuity witness: $[0, \infty) \subseteq \mathbb{R}$ is a proper closed convex cone. -/
lemma isProperConvexCone_Ici : IsProperConvexCone (Set.Ici (0 : ℝ)) :=
  ⟨isClosed_Ici, convex_Ici 0, le_rfl, fun _ hc _ hx ↦ mul_nonneg hc hx,
    fun _ hx hnx ↦ le_antisymm (neg_nonneg.mp hnx) hx⟩

/-- Non-vacuity witness: $[0, \infty) \times [0, \infty) \subseteq \mathbb{R}^2$ is a proper closed
convex cone. -/
lemma isProperConvexCone_prod_Ici : IsProperConvexCone (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) :=
  isProperConvexCone_Ici.prod isProperConvexCone_Ici

/-- Non-tautology witness: $\mathbb{R}$ is not a proper closed convex cone. -/
lemma not_isProperConvexCone_univ : ¬ IsProperConvexCone (Set.univ : Set ℝ) := by
  intro h; exact one_ne_zero (h.eq_zero_of_neg_mem (mem_univ (1 : ℝ)) (mem_univ (-1)))

/-- Truncated cone ball $K_R = \{x \in K \mid \|x\| \le R\}$ in a seminormed additive commutative
group $E$. -/
def coneTruncatedBall {E : Type*} [SeminormedAddCommGroup E] (K : Set E) (R : ℝ) : Set E :=
  {x : E | x ∈ K ∧ ‖x‖ ≤ R}

/-- Definitional equality expanding `coneTruncatedBall K R` as $\{x \in K \mid \|x\| \le R\}$. -/
lemma coneTruncatedBall_def {E : Type*} [SeminormedAddCommGroup E] (K : Set E) (R : ℝ) :
    coneTruncatedBall K R = {x : E | x ∈ K ∧ ‖x‖ ≤ R} := rfl

/-- Membership characterization for the truncated cone ball `coneTruncatedBall K R`. -/
@[simp, grind =]
lemma mem_coneTruncatedBall_iff {E : Type*} [SeminormedAddCommGroup E] {K : Set E} {R : ℝ}
    {x : E} : x ∈ coneTruncatedBall K R ↔ x ∈ K ∧ ‖x‖ ≤ R := Iff.rfl

/-- In a seminormed additive commutative group $E$, `coneTruncatedBall K R` equals
$K \cap \overline{B}_R(0)$. -/
lemma coneTruncatedBall_eq_inter_closedBall {E : Type*} [SeminormedAddCommGroup E]
    (K : Set E) (R : ℝ) : coneTruncatedBall K R = K ∩ closedBall (0 : E) R := by
  ext x; simp only [coneTruncatedBall, mem_ofPred_eq, mem_inter_iff, mem_closedBall_zero_iff]

/-- For a proper closed convex cone $K$ in a real normed space and $R \ge 0$, $0 \in K_R$. -/
lemma zero_mem_coneTruncatedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsProperConvexCone K) {R : ℝ} (hR : 0 ≤ R) :
    (0 : E) ∈ coneTruncatedBall K R := ⟨hK.zero_mem, by rw [norm_zero]; exact hR⟩

/-- `coneTruncatedBall K R` is closed when $K$ is a proper closed convex cone. -/
lemma isClosed_coneTruncatedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsProperConvexCone K) (R : ℝ) : IsClosed (coneTruncatedBall K R) :=
  hK.isClosed.inter (isClosed_le continuous_norm continuous_const)

/-- `coneTruncatedBall K R` is convex over $\mathbb{R}$ when $K$ is a proper closed convex cone. -/
lemma convex_coneTruncatedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsProperConvexCone K) (R : ℝ) : Convex ℝ (coneTruncatedBall K R) := by
  rw [coneTruncatedBall_eq_inter_closedBall]; exact hK.convex.inter (convex_closedBall 0 R)

/-- For a proper closed convex cone $K$ in a real normed space $E$ and $R \ge 0$,
`TauCeti.radialRetraction R` preserves $K$ and maps $K$ into `coneTruncatedBall K R`. -/
theorem radialRetraction_mem_coneTruncatedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : IsProperConvexCone K) {R : ℝ} (hR : 0 ≤ R) {w : E}
    (hw : w ∈ K) : TauCeti.radialRetraction R w ∈ coneTruncatedBall K R := by
  refine ⟨?_, (TauCeti.norm_radialRetraction hR w).trans_le (min_le_right ‖w‖ R)⟩
  rw [radialRetraction_eq_radialRetractScale_smul]
  exact hK.smul_mem (radialRetractScale_mem_Icc hR w).1 hw

/-- Truncated annular cone shell $K_{r, R} = \{x \in K \mid r \le \|x\| \le R\}$ in a seminormed
additive commutative group $E$. -/
def coneAnnulus {E : Type*} [SeminormedAddCommGroup E] (K : Set E) (r R : ℝ) : Set E :=
  {x : E | x ∈ K ∧ r ≤ ‖x‖ ∧ ‖x‖ ≤ R}

/-- Definitional equality expanding `coneAnnulus K r R` as $\{x \in K \mid r \le \|x\| \le R\}$. -/
lemma coneAnnulus_def {E : Type*} [SeminormedAddCommGroup E] (K : Set E) (r R : ℝ) :
    coneAnnulus K r R = {x : E | x ∈ K ∧ r ≤ ‖x‖ ∧ ‖x‖ ≤ R} := rfl

/-- Membership characterization for the annular cone shell `coneAnnulus K r R`. -/
@[simp, grind =]
lemma mem_coneAnnulus_iff {E : Type*} [SeminormedAddCommGroup E] {K : Set E} {r R : ℝ} {x : E} :
    x ∈ coneAnnulus K r R ↔ x ∈ K ∧ r ≤ ‖x‖ ∧ ‖x‖ ≤ R := Iff.rfl

/-- Inclusion of `coneAnnulus K r R` into $K$ in a seminormed additive commutative group. -/
lemma coneAnnulus_subset_cone {E : Type*} [SeminormedAddCommGroup E] (K : Set E) (r R : ℝ) :
    coneAnnulus K r R ⊆ K := fun _ hx ↦ hx.1

/-- Inclusion of `coneAnnulus K r R` into `coneTruncatedBall K R` in a seminormed additive
commutative group. -/
lemma coneAnnulus_subset_coneTruncatedBall {E : Type*} [SeminormedAddCommGroup E] (K : Set E)
    (r R : ℝ) : coneAnnulus K r R ⊆ coneTruncatedBall K R := fun _ hx ↦ ⟨hx.1, hx.2.2⟩

/-- `coneAnnulus K r R` is closed when $K$ is a proper closed convex cone. -/
lemma isClosed_coneAnnulus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsProperConvexCone K) (r R : ℝ) : IsClosed (coneAnnulus K r R) :=
  hK.isClosed.inter ((isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const))

/-- Every element of `coneAnnulus K r R` in a seminormed additive commutative group with $r > 0$ is
nonzero. -/
lemma ne_zero_of_mem_coneAnnulus {E : Type*} [SeminormedAddCommGroup E] {K : Set E} {r R : ℝ}
    (hr : 0 < r) {x : E} (hx : x ∈ coneAnnulus K r R) : x ≠ 0 := by
  intro h0; have hle := hx.2.1; rw [h0, norm_zero] at hle; linarith

/-- On $[0, \infty) \subseteq \mathbb{R}$ with $0 \le r$, `coneAnnulus (Set.Ici 0) r R` equals
$[r, R]$. -/
lemma coneAnnulus_Ici_eq_Icc {r R : ℝ} (hr : 0 ≤ r) :
    coneAnnulus (Set.Ici (0 : ℝ)) r R = Set.Icc r R := by
  ext x; simp only [mem_coneAnnulus_iff, mem_Ici, Real.norm_eq_abs, mem_Icc]
  exact ⟨fun ⟨hx, hr', hR'⟩ ↦ ⟨by rwa [abs_of_nonneg hx] at hr', by rwa [abs_of_nonneg hx] at hR'⟩,
    fun ⟨hr', hR'⟩ ↦ ⟨le_trans hr hr', by rwa [abs_of_nonneg (le_trans hr hr')],
      by rwa [abs_of_nonneg (le_trans hr hr')]⟩⟩

/-- Functional cone slice $K_{\varphi, r, R} = \{x \in K \mid r \le \varphi(x) \text{ and }
\|x\| \le R\}$ in a seminormed additive commutative group $E$. -/
def coneFunctionalSlice {E : Type*} [SeminormedAddCommGroup E] (K : Set E) (φ : E → ℝ)
    (r R : ℝ) : Set E := {x : E | x ∈ K ∧ r ≤ φ x ∧ ‖x‖ ≤ R}

/-- Definitional equality expanding `coneFunctionalSlice K φ r R`. -/
lemma coneFunctionalSlice_def {E : Type*} [SeminormedAddCommGroup E] (K : Set E) (φ : E → ℝ)
    (r R : ℝ) : coneFunctionalSlice K φ r R = {x : E | x ∈ K ∧ r ≤ φ x ∧ ‖x‖ ≤ R} := rfl

/-- Membership characterization for the functional cone slice `coneFunctionalSlice K φ r R`. -/
@[simp, grind =]
lemma mem_coneFunctionalSlice_iff {E : Type*} [SeminormedAddCommGroup E] {K : Set E} {φ : E → ℝ}
    {r R : ℝ} {x : E} : x ∈ coneFunctionalSlice K φ r R ↔ x ∈ K ∧ r ≤ φ x ∧ ‖x‖ ≤ R := Iff.rfl

/-- `coneFunctionalSlice K φ r R` is closed when $K$ is a proper closed convex cone and $\varphi$
is continuous. -/
lemma isClosed_coneFunctionalSlice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsProperConvexCone K) {φ : E → ℝ} (hφ : Continuous φ) (r R : ℝ) :
    IsClosed (coneFunctionalSlice K φ r R) :=
  hK.isClosed.inter ((isClosed_le continuous_const hφ).inter
    (isClosed_le continuous_norm continuous_const))

/-- `coneFunctionalSlice K φ r R` is convex over $\mathbb{R}$ when $K$ is a proper closed convex
cone and $\varphi$ is concave on $K$. -/
lemma convex_coneFunctionalSlice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsProperConvexCone K) {φ : E → ℝ} (hφ : ConcaveOn ℝ K φ) (r R : ℝ) :
    Convex ℝ (coneFunctionalSlice K φ r R) := by
  intro x hx y hy a b ha hb hab
  have hcomb : a • x + b • y ∈ K ∧ ‖a • x + b • y‖ ≤ R :=
    convex_coneTruncatedBall hK R ⟨hx.1, hx.2.2⟩ ⟨hy.1, hy.2.2⟩ ha hb hab
  refine ⟨hcomb.1, ?_, hcomb.2⟩
  calc r = a * r + b * r := by linear_combination -r * hab
    _ ≤ a * φ x + b * φ y := add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha)
        (mul_le_mul_of_nonneg_left hy.2.1 hb)
    _ ≤ φ (a • x + b • y) := hφ.2 hx.1 hy.1 ha hb hab

/-- In a seminormed additive commutative group, if $\varphi(x) \le \|x\|$ on $K$, then
`coneFunctionalSlice K φ r R` is contained in `coneAnnulus K r R`. -/
lemma coneFunctionalSlice_subset_coneAnnulus {E : Type*} [SeminormedAddCommGroup E]
    {K : Set E} {φ : E → ℝ} {r R : ℝ} (hφ : ∀ x ∈ K, φ x ≤ ‖x‖) :
    coneFunctionalSlice K φ r R ⊆ coneAnnulus K r R :=
  fun x ⟨hxK, hrx, hxR⟩ ↦ ⟨hxK, le_trans hrx (hφ x hxK), hxR⟩

end ProperConesAndAnnularShells

section KrasnoselskiiConeFixedPoint

open Set

/-- Krasnosel'skii cone compression condition on $K \subseteq E$ in a seminormed additive
commutative group $E$ with radii $(r, R)$: $A(K) \subseteq K$, $\|A x\| \ge r$ for $x \in K$ with
$\|x\| = r$, and $\|A x\| \le R$ for $x \in K$ with $\|x\| = R$. -/
def IsConeCompressionOn {E : Type*} [SeminormedAddCommGroup E]
    (A : E → E) (K : Set E) (r R : ℝ) : Prop :=
  (∀ x ∈ K, A x ∈ K) ∧ (∀ x ∈ K, ‖x‖ = r → r ≤ ‖A x‖) ∧ (∀ x ∈ K, ‖x‖ = R → ‖A x‖ ≤ R)

/-- Definitional equality expanding `IsConeCompressionOn A K r R`. -/
lemma isConeCompressionOn_def {E : Type*} [SeminormedAddCommGroup E]
    (A : E → E) (K : Set E) (r R : ℝ) :
    IsConeCompressionOn A K r R =
      ((∀ x ∈ K, A x ∈ K) ∧ (∀ x ∈ K, ‖x‖ = r → r ≤ ‖A x‖) ∧ (∀ x ∈ K, ‖x‖ = R → ‖A x‖ ≤ R)) :=
  rfl

/-- Equivalence characterizing `IsConeCompressionOn A K r R`. -/
@[simp, grind =]
lemma isConeCompressionOn_iff {E : Type*} [SeminormedAddCommGroup E]
    {A : E → E} {K : Set E} {r R : ℝ} : IsConeCompressionOn A K r R ↔
      (∀ x ∈ K, A x ∈ K) ∧ (∀ x ∈ K, ‖x‖ = r → r ≤ ‖A x‖) ∧ (∀ x ∈ K, ‖x‖ = R → ‖A x‖ ≤ R) :=
  Iff.rfl

/-- Equivalence of `IsConeCompressionOn` with sphere comparisons $\|A x\| \ge \|x\|$ on
$\|x\| = r$ and $\|A x\| \le \|x\|$ on $\|x\| = R$. -/
theorem isConeCompressionOn_iff_norm_le {E : Type*} [SeminormedAddCommGroup E]
    {A : E → E} {K : Set E} {r R : ℝ} : IsConeCompressionOn A K r R ↔
      (∀ x ∈ K, A x ∈ K) ∧ (∀ x ∈ K, ‖x‖ = r → ‖x‖ ≤ ‖A x‖) ∧
        (∀ x ∈ K, ‖x‖ = R → ‖A x‖ ≤ ‖x‖) := by
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · exact forall₂_congr fun x _ ↦ ⟨fun h hxr ↦ hxr.symm ▸ h hxr, fun h hxr ↦ hxr ▸ h hxr⟩
  · exact forall₂_congr fun x _ ↦ ⟨fun h hxR ↦ hxR ▸ h hxR, fun h hxR ↦ hxR.symm ▸ h hxR⟩

/-- Non-vacuity witness: $x \mapsto 2$ satisfies `IsConeCompressionOn` on $[0, \infty) \subseteq
\mathbb{R}$ with radii $r = 1$ and $R = 3$. -/
lemma isConeCompressionOn_const_Ici :
    IsConeCompressionOn (fun _ : ℝ ↦ (2 : ℝ)) (Set.Ici (0 : ℝ)) 1 3 :=
  ⟨fun _ _ ↦ by norm_num, fun _ _ _ ↦ by norm_num, fun _ _ _ ↦ by norm_num⟩

/-- Non-tautology witness: $x \mapsto 4$ fails `IsConeCompressionOn` on $[0, \infty) \subseteq
\mathbb{R}$ with radii $r = 1$ and $R = 3$. -/
lemma not_isConeCompressionOn_const_Ici :
    ¬ IsConeCompressionOn (fun _ : ℝ ↦ (4 : ℝ)) (Set.Ici (0 : ℝ)) 1 3 := by
  intro h; have h3 := h.2.2 3 (by norm_num) (by norm_num); norm_num at h3

/-- Krasnosel'skii cone expansion condition on $K \subseteq E$ in a seminormed additive commutative
group $E$ with radii $(r, R)$: $A(K) \subseteq K$, $\|A x\| \le r$ for $x \in K$ with $\|x\| = r$,
and $\|A x\| \ge R$ for $x \in K$ with $\|x\| = R$. -/
def IsConeExpansionOn {E : Type*} [SeminormedAddCommGroup E]
    (A : E → E) (K : Set E) (r R : ℝ) : Prop :=
  (∀ x ∈ K, A x ∈ K) ∧ (∀ x ∈ K, ‖x‖ = r → ‖A x‖ ≤ r) ∧ (∀ x ∈ K, ‖x‖ = R → R ≤ ‖A x‖)

/-- Definitional equality expanding `IsConeExpansionOn A K r R`. -/
lemma isConeExpansionOn_def {E : Type*} [SeminormedAddCommGroup E]
    (A : E → E) (K : Set E) (r R : ℝ) :
    IsConeExpansionOn A K r R =
      ((∀ x ∈ K, A x ∈ K) ∧ (∀ x ∈ K, ‖x‖ = r → ‖A x‖ ≤ r) ∧ (∀ x ∈ K, ‖x‖ = R → R ≤ ‖A x‖)) :=
  rfl

/-- Equivalence characterizing `IsConeExpansionOn A K r R`. -/
@[simp, grind =]
lemma isConeExpansionOn_iff {E : Type*} [SeminormedAddCommGroup E]
    {A : E → E} {K : Set E} {r R : ℝ} : IsConeExpansionOn A K r R ↔
      (∀ x ∈ K, A x ∈ K) ∧ (∀ x ∈ K, ‖x‖ = r → ‖A x‖ ≤ r) ∧ (∀ x ∈ K, ‖x‖ = R → R ≤ ‖A x‖) :=
  Iff.rfl

/-- Equivalence of `IsConeExpansionOn` with sphere comparisons $\|A x\| \le \|x\|$ on $\|x\| = r$
and $\|A x\| \ge \|x\|$ on $\|x\| = R$. -/
theorem isConeExpansionOn_iff_norm_le {E : Type*} [SeminormedAddCommGroup E]
    {A : E → E} {K : Set E} {r R : ℝ} : IsConeExpansionOn A K r R ↔
      (∀ x ∈ K, A x ∈ K) ∧ (∀ x ∈ K, ‖x‖ = r → ‖A x‖ ≤ ‖x‖) ∧
        (∀ x ∈ K, ‖x‖ = R → ‖x‖ ≤ ‖A x‖) := by
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · exact forall₂_congr fun x _ ↦ ⟨fun h hxr ↦ hxr ▸ h hxr, fun h hxr ↦ hxr.symm ▸ h hxr⟩
  · exact forall₂_congr fun x _ ↦ ⟨fun h hxR ↦ hxR.symm ▸ h hxR, fun h hxR ↦ hxR ▸ h hxR⟩

/-- Non-vacuity witness: $x \mapsto x^2 / 2$ satisfies `IsConeExpansionOn` on
$[0, \infty) \subseteq \mathbb{R}$ with radii $r = 1$ and $R = 4$. -/
lemma isConeExpansionOn_sq_div_Ici :
    IsConeExpansionOn (fun x : ℝ ↦ x ^ 2 / 2) (Set.Ici (0 : ℝ)) 1 4 := by
  refine ⟨fun x _ ↦ Set.mem_Ici.mpr (by positivity), fun x hx hxr ↦ ?_, fun x hx hxR ↦ ?_⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg hx] at hxr; rw [hxr]; norm_num
  · rw [Real.norm_eq_abs, abs_of_nonneg hx] at hxR; rw [hxR]; norm_num

/-- Non-tautology witness: $x \mapsto 0$ fails `IsConeExpansionOn` on $[0, \infty) \subseteq
\mathbb{R}$ with radii $r = 1$ and $R = 4$. -/
lemma not_isConeExpansionOn_const_zero_Ici :
    ¬ IsConeExpansionOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ici (0 : ℝ)) 1 4 := by
  intro h; have h4 := h.2.2 4 (by norm_num) (by norm_num); norm_num at h4

private lemma exists_fixedPoint_coneAnnulus_Ici_of_endpoints {A : ℝ → ℝ} {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hcont : ContinuousOn A (Set.Icc r R))
    (h0 : (0 : ℝ) ∈ Set.Icc (A R - R) (A r - r) ∨ (0 : ℝ) ∈ Set.Icc (A r - r) (A R - R)) :
    ∃ x ∈ coneAnnulus (Set.Ici (0 : ℝ)) r R, A x = x ∧ x ≠ 0 := by
  have hg_cont : ContinuousOn (fun x ↦ A x - x) (Set.Icc r R) := hcont.sub continuousOn_id
  obtain ⟨x, hx_mem, hx_eq⟩ := h0.elim
    (fun h ↦ intermediate_value_Icc' hrR hg_cont h) (fun h ↦ intermediate_value_Icc hrR hg_cont h)
  have hx_ann : x ∈ coneAnnulus (Set.Ici (0 : ℝ)) r R := by rwa [coneAnnulus_Ici_eq_Icc hr.le]
  exact ⟨x, hx_ann, sub_eq_zero.mp hx_eq, ne_zero_of_mem_coneAnnulus hr hx_ann⟩

/-- One-dimensional Krasnosel'skii cone compression fixed-point theorem on $[0, \infty)$. -/
theorem exists_fixedPoint_coneAnnulus_Ici_of_isConeCompressionOn {A : ℝ → ℝ} {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hcont : ContinuousOn A (Set.Icc r R))
    (hcomp : IsConeCompressionOn A (Set.Ici (0 : ℝ)) r R) :
    ∃ x ∈ coneAnnulus (Set.Ici (0 : ℝ)) r R, A x = x ∧ x ≠ 0 := by
  have hR0 : 0 ≤ R := hr.le.trans hrR
  have hAr : r ≤ A r :=
    Real.norm_of_nonneg (hcomp.1 r hr.le) ▸ hcomp.2.1 r hr.le (Real.norm_of_nonneg hr.le)
  have hAR : A R ≤ R :=
    Real.norm_of_nonneg (hcomp.1 R hR0) ▸ hcomp.2.2 R hR0 (Real.norm_of_nonneg hR0)
  exact exists_fixedPoint_coneAnnulus_Ici_of_endpoints hr hrR hcont
    (Or.inl ⟨sub_nonpos.mpr hAR, sub_nonneg.mpr hAr⟩)

/-- One-dimensional Krasnosel'skii cone expansion fixed-point theorem on $[0, \infty)$. -/
theorem exists_fixedPoint_coneAnnulus_Ici_of_isConeExpansionOn {A : ℝ → ℝ} {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hcont : ContinuousOn A (Set.Icc r R))
    (hexp : IsConeExpansionOn A (Set.Ici (0 : ℝ)) r R) :
    ∃ x ∈ coneAnnulus (Set.Ici (0 : ℝ)) r R, A x = x ∧ x ≠ 0 := by
  have hR0 : 0 ≤ R := hr.le.trans hrR
  have hAr : A r ≤ r :=
    Real.norm_of_nonneg (hexp.1 r hr.le) ▸ hexp.2.1 r hr.le (Real.norm_of_nonneg hr.le)
  have hAR : R ≤ A R :=
    Real.norm_of_nonneg (hexp.1 R hR0) ▸ hexp.2.2 R hR0 (Real.norm_of_nonneg hR0)
  exact exists_fixedPoint_coneAnnulus_Ici_of_endpoints hr hrR hcont
    (Or.inr ⟨sub_nonpos.mpr hAr, sub_nonneg.mpr hAR⟩)

private lemma isCompact_closure_image_of_mapsTo_compact {E : Type*} [TopologicalSpace E] [T2Space E]
    {C K₀ : Set E} {A : E → E} (hK₀ : IsCompact K₀) (hAK₀ : ∀ x ∈ C, A x ∈ K₀) :
    IsCompact (closure (A '' C)) :=
  hK₀.of_isClosed_subset isClosed_closure
    (closure_minimal (Set.image_subset_iff.mpr hAK₀) hK₀.isClosed)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

private lemma ray_norm_smul {e₀ : E} (hnorm : ‖e₀‖ = 1) {t : ℝ} (ht : 0 ≤ t) : ‖t • e₀‖ = t := by
  rw [norm_smul, Real.norm_of_nonneg ht, hnorm, mul_one]

private lemma ray_sphere_cond {P : ℝ → Prop} (hK : IsProperConvexCone K) {A : E → E} {e₀ : E}
    (he₀ : e₀ ∈ K) (hnorm : ‖e₀‖ = 1) {α : ℝ → ℝ} (hray : ∀ t ≥ 0, A (t • e₀) = α t • e₀)
    {c : ℝ} (hc : ∀ x ∈ K, ‖x‖ = c → P ‖A x‖) : ∀ t ∈ Set.Ici (0 : ℝ), ‖t‖ = c → P ‖α t‖ := by
  intro t ht htc
  have h1 := hc (t • e₀) (hK.smul_mem ht he₀)
    (by rw [ray_norm_smul hnorm ht, ← Real.norm_of_nonneg ht, htc])
  rwa [hray t ht, norm_smul, hnorm, mul_one] at h1

private lemma lift_ray_fixedPoint (hK : IsProperConvexCone K) {A : E → E} {e₀ : E} (he₀ : e₀ ∈ K)
    (hnorm : ‖e₀‖ = 1) {r R : ℝ} {α : ℝ → ℝ} (hray : ∀ t ≥ 0, A (t • e₀) = α t • e₀) (hr : 0 < r)
    {t : ℝ} (ht_ann : t ∈ coneAnnulus (Set.Ici (0 : ℝ)) r R) (ht_fp : α t = t) :
    ∃ x ∈ coneAnnulus K r R, A x = x ∧ x ≠ 0 := by
  rw [coneAnnulus_Ici_eq_Icc hr.le] at ht_ann
  have ht0 : 0 ≤ t := hr.le.trans ht_ann.1
  have hx_ann : t • e₀ ∈ coneAnnulus K r R :=
    ⟨hK.smul_mem ht0 he₀, (ray_norm_smul hnorm ht0).symm ▸ ht_ann.1,
      (ray_norm_smul hnorm ht0).symm ▸ ht_ann.2⟩
  exact ⟨t • e₀, hx_ann, by rw [hray t ht0, ht_fp], ne_zero_of_mem_coneAnnulus hr hx_ann⟩

/-- Krasnosel'skii cone compression fixed-point theorem along an $A$-invariant unit ray
$A(t e_0) = \alpha(t) e_0$ ($t \ge 0$) in a proper closed convex cone $K$ of a real normed space
$E$. -/
theorem exists_fixedPoint_coneAnnulus_of_ray_isConeCompressionOn
    (hK : IsProperConvexCone K) {A : E → E} {e₀ : E} (he₀ : e₀ ∈ K) (hnorm : ‖e₀‖ = 1)
    {r R : ℝ} {α : ℝ → ℝ} (hα_nonneg : ∀ t ≥ 0, 0 ≤ α t) (hα_cont : ContinuousOn α (Set.Icc r R))
    (hray : ∀ t ≥ 0, A (t • e₀) = α t • e₀) (hr : 0 < r) (hrR : r ≤ R)
    (hcomp : IsConeCompressionOn A K r R) : ∃ x ∈ coneAnnulus K r R, A x = x ∧ x ≠ 0 := by
  obtain ⟨t, ht_ann, ht_fp, -⟩ := exists_fixedPoint_coneAnnulus_Ici_of_isConeCompressionOn hr hrR
    hα_cont ⟨fun t ht ↦ hα_nonneg t ht,
      ray_sphere_cond (P := (r ≤ ·)) hK he₀ hnorm hray hcomp.2.1,
      ray_sphere_cond (P := (· ≤ R)) hK he₀ hnorm hray hcomp.2.2⟩
  exact lift_ray_fixedPoint hK he₀ hnorm hray hr ht_ann ht_fp

/-- Krasnosel'skii cone expansion fixed-point theorem along an $A$-invariant unit ray
$A(t e_0) = \alpha(t) e_0$ ($t \ge 0$) in a proper closed convex cone $K$ of a real normed space
$E$. -/
theorem exists_fixedPoint_coneAnnulus_of_ray_isConeExpansionOn
    (hK : IsProperConvexCone K) {A : E → E} {e₀ : E} (he₀ : e₀ ∈ K) (hnorm : ‖e₀‖ = 1)
    {r R : ℝ} {α : ℝ → ℝ} (hα_nonneg : ∀ t ≥ 0, 0 ≤ α t) (hα_cont : ContinuousOn α (Set.Icc r R))
    (hray : ∀ t ≥ 0, A (t • e₀) = α t • e₀) (hr : 0 < r) (hrR : r ≤ R)
    (hexp : IsConeExpansionOn A K r R) : ∃ x ∈ coneAnnulus K r R, A x = x ∧ x ≠ 0 := by
  obtain ⟨t, ht_ann, ht_fp, -⟩ := exists_fixedPoint_coneAnnulus_Ici_of_isConeExpansionOn hr hrR
    hα_cont ⟨fun t ht ↦ hα_nonneg t ht,
      ray_sphere_cond (P := (· ≤ r)) hK he₀ hnorm hray hexp.2.1,
      ray_sphere_cond (P := (R ≤ ·)) hK he₀ hnorm hray hexp.2.2⟩
  exact lift_ray_fixedPoint hK he₀ hnorm hray hr ht_ann ht_fp

/-- Normed-space Krasnosel'skii--Schauder fixed-point theorem on `coneAnnulus K r R` for operators
mapping `coneTruncatedBall K R` continuously into both `coneTruncatedBall K R` and a compact set
$K_0 \subseteq E$ with $\|A x\| \ge r > 0$ on `coneTruncatedBall K R`. -/
theorem exists_fixedPoint_coneAnnulus_of_norm_ge_on_coneTruncatedBall
    (hK : IsProperConvexCone K) {A : E → E} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hcont : ContinuousOn A (coneTruncatedBall K R))
    (hmaps : ∀ x ∈ coneTruncatedBall K R, A x ∈ coneTruncatedBall K R)
    (hlower : ∀ x ∈ coneTruncatedBall K R, r ≤ ‖A x‖)
    {K₀ : Set E} (hK₀ : IsCompact K₀) (hAK₀ : ∀ x ∈ coneTruncatedBall K R, A x ∈ K₀) :
    ∃ x ∈ coneAnnulus K r R, A x = x ∧ x ≠ 0 := by
  obtain ⟨x, hxC, hfp⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn
    (isClosed_coneTruncatedBall hK R) (convex_coneTruncatedBall hK R)
    ⟨0, zero_mem_coneTruncatedBall hK (hr.le.trans hrR)⟩ hcont (fun x hx ↦ hmaps x hx)
    (isCompact_closure_image_of_mapsTo_compact hK₀ hAK₀)
  have hx_ann : x ∈ coneAnnulus K r R := ⟨hxC.1, hfp.eq ▸ hlower x hxC, hxC.2⟩
  exact ⟨x, hx_ann, hfp.eq, ne_zero_of_mem_coneAnnulus hr hx_ann⟩

/-- Normed-space Krasnosel'skii--Schauder fixed-point theorem on `coneAnnulus K r R` via a
nonempty convex functional cone slice `coneFunctionalSlice K φ r R` mapped continuously into both
itself and a compact set $K_0 \subseteq E$. -/
theorem exists_fixedPoint_coneAnnulus_of_coneFunctionalSlice
    (hK : IsProperConvexCone K) {φ : E → ℝ} (hφ_cont : Continuous φ) (hφ_conc : ConcaveOn ℝ K φ)
    (hφ_le : ∀ x ∈ K, φ x ≤ ‖x‖) {r R : ℝ} (hr : 0 < r)
    (hne : (coneFunctionalSlice K φ r R).Nonempty) {A : E → E}
    (hcont : ContinuousOn A (coneFunctionalSlice K φ r R))
    (hmaps : ∀ x ∈ coneFunctionalSlice K φ r R, A x ∈ coneFunctionalSlice K φ r R)
    {K₀ : Set E} (hK₀ : IsCompact K₀) (hAK₀ : ∀ x ∈ coneFunctionalSlice K φ r R, A x ∈ K₀) :
    ∃ x ∈ coneAnnulus K r R, A x = x ∧ x ≠ 0 := by
  obtain ⟨x, hxC, hfp⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn
    (isClosed_coneFunctionalSlice hK hφ_cont r R) (convex_coneFunctionalSlice hK hφ_conc r R)
    hne hcont (fun x hx ↦ hmaps x hx) (isCompact_closure_image_of_mapsTo_compact hK₀ hAK₀)
  have hx_ann : x ∈ coneAnnulus K r R := coneFunctionalSlice_subset_coneAnnulus hφ_le hxC
  exact ⟨x, hx_ann, hfp.eq, ne_zero_of_mem_coneAnnulus hr hx_ann⟩

end KrasnoselskiiConeFixedPoint
