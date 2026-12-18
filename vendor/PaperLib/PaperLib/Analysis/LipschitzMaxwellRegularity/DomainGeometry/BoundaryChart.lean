module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Coordinate Splitting, Boundary Graph Charts, Lipschitz/$C^{k,\gamma}$ Boundaries, and Measures

This module introduces orthogonal tangential/vertical coordinate splitting on $\mathbb{R}^n$,
the open upper half-space $\mathbb{R}^n_+$, local boundary graph cylinders and rigid graph charts,
uniform Lipschitz and $C^{k,\gamma}$ boundary predicates, explicit witnesses on half-spaces and
open Euclidean balls $B(x_0, R) \subset \mathbb{R}^3$, and $(n - 1)$-dimensional Hausdorff frontier
surface measures together with finiteness, positivity, and $\sigma$-finiteness estimates in
$\mathbb{R}^3$.

## Main declarations

* `MeasureTheory.tangentialCoord`, `MeasureTheory.verticalCoord`,
  `MeasureTheory.euclideanSplitJoin`, `MeasureTheory.norm_sq_euclideanSplitJoin`,
  `MeasureTheory.isometry_euclideanSplitJoin_zero`: orthogonal coordinate splitting and
  recombination on $\mathbb{R}^n$.
* `MeasureTheory.euclideanUpperHalfSpace`, `MeasureTheory.frontier_euclideanUpperHalfSpace`,
  `MeasureTheory.not_isBounded_euclideanUpperHalfSpace`: open upper half-space $\mathbb{R}^n_+$.
* `MeasureTheory.boundaryCylinder`, `MeasureTheory.BoundaryGraphChart`,
  `MeasureTheory.BoundaryGraphChart.MatchesCylinder`: local boundary graph cylinders and charts.
* `MeasureTheory.HasLipschitzBoundary`, `MeasureTheory.IsBoundedLipschitzDomain`,
  `MeasureTheory.HasCkHolderBoundary`, `MeasureTheory.HasCkHolderBoundary.hasLipschitzBoundary`:
  uniform Lipschitz and $C^{k,\gamma}$ boundary regularity predicates.
* `MeasureTheory.hasCkHolderBoundary_euclideanUpperHalfSpace`,
  `MeasureTheory.not_isBoundedLipschitzDomain_euclideanUpperHalfSpace`,
  `MeasureTheory.exists_hasCkHolderBoundary_ball3`,
  `MeasureTheory.isBoundedLipschitzDomain_ball3`: half-space and three-dimensional ball witnesses.
* `MeasureTheory.frontierSurfaceMeasure`, `MeasureTheory.frontierSurfaceMeasure_univ`,
  `MeasureTheory.hausdorffMeasure_frontier_lt_top_of_isBoundedLipschitzDomain`,
  `MeasureTheory.pos_hausdorffMeasure_frontier_of_hasLipschitzBoundary`,
  `MeasureTheory.sigmaFinite_frontierSurfaceMeasure_of_hasLipschitzBoundary`: frontier Hausdorff
  surface measure and finiteness/positivity/$\sigma$-finiteness estimates.
-/

public section

noncomputable section

open Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal

namespace MeasureTheory

section CoordinateSplit

variable {n : ℕ}

/-- Orthogonal projection onto the first $n - 1$ tangential coordinates of $x \in \mathbb{R}^n$. -/
def tangentialCoord (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n - 1)) :=
  WithLp.toLp 2 fun i : Fin (n - 1) ↦ x ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩
/-- Unfolding of `tangentialCoord`. -/
theorem tangentialCoord_def (x : EuclideanSpace ℝ (Fin n)) :
    tangentialCoord x =
      WithLp.toLp 2 fun i : Fin (n - 1) ↦ x ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ := by
  rfl
/-- Coordinate evaluation of `tangentialCoord`. -/
@[simp, grind =] theorem tangentialCoord_apply (x : EuclideanSpace ℝ (Fin n)) (i : Fin (n - 1)) :
    tangentialCoord x i = x ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ := by rfl
/-- Additivity of `tangentialCoord`. -/
@[simp, grind =] theorem tangentialCoord_add (x y : EuclideanSpace ℝ (Fin n)) :
    tangentialCoord (x + y) = tangentialCoord x + tangentialCoord y := by ext i; simp

/-- Last (vertical) coordinate $x_{n-1} \in \mathbb{R}$ of $x \in \mathbb{R}^n$ when $n > 0$
(and $0$ when $n = 0$). -/
def verticalCoord (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : 0 < n then x ⟨n - 1, Nat.sub_lt h zero_lt_one⟩ else 0
/-- Unfolding of `verticalCoord`. -/
theorem verticalCoord_def (x : EuclideanSpace ℝ (Fin n)) :
    verticalCoord x = if h : 0 < n then x ⟨n - 1, Nat.sub_lt h zero_lt_one⟩ else 0 := by rfl
/-- Evaluation of `verticalCoord` when $n > 0$. -/
@[simp, grind =] theorem verticalCoord_apply_of_pos (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    verticalCoord x = x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by simp [verticalCoord_def, hn]
/-- Additivity of `verticalCoord`. -/
@[simp, grind =] theorem verticalCoord_add (x y : EuclideanSpace ℝ (Fin n)) :
    verticalCoord (x + y) = verticalCoord x + verticalCoord y := by
  by_cases hn : 0 < n <;> simp [verticalCoord_def, hn]

/-- Continuity of `verticalCoord` on $\mathbb{R}^n$. -/
theorem continuous_verticalCoord (n : ℕ) : Continuous (@verticalCoord n) := by
  by_cases hn : 0 < n
  · have hfn : (@verticalCoord n) = fun x ↦ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ :=
      funext (verticalCoord_apply_of_pos hn)
    rw [hfn]
    exact (EuclideanSpace.proj ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ :
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous
  · have hfn : (@verticalCoord n) = fun _ ↦ 0 := funext fun x ↦ by simp [verticalCoord_def, hn]
    rw [hfn]; exact continuous_const

/-- Orthogonal recombination $(y', y_n) \mapsto (y'_0, \dots, y'_{n-2}, y_n) \in \mathbb{R}^n$. -/
def euclideanSplitJoin (y' : EuclideanSpace ℝ (Fin (n - 1))) (y_n : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ if hi : i.1 < n - 1 then y' ⟨i.1, hi⟩ else y_n
/-- Unfolding of `euclideanSplitJoin`. -/
theorem euclideanSplitJoin_def (y' : EuclideanSpace ℝ (Fin (n - 1))) (y_n : ℝ) :
    @euclideanSplitJoin n y' y_n =
      WithLp.toLp 2 fun i : Fin n ↦ if hi : i.1 < n - 1 then y' ⟨i.1, hi⟩ else y_n := by rfl
/-- Coordinate evaluation of `euclideanSplitJoin`. -/
@[simp, grind =] theorem euclideanSplitJoin_apply (y' : EuclideanSpace ℝ (Fin (n - 1))) (y_n : ℝ)
    (i : Fin n) :
    @euclideanSplitJoin n y' y_n i = if hi : i.1 < n - 1 then y' ⟨i.1, hi⟩ else y_n := by rfl
/-- Recombining `tangentialCoord x` and `verticalCoord x` recovers $x \in \mathbb{R}^n$. -/
@[simp, grind =] theorem euclideanSplitJoin_tangentialCoord_verticalCoord
    (x : EuclideanSpace ℝ (Fin n)) :
    euclideanSplitJoin (tangentialCoord x) (verticalCoord x) = x := by
  ext i
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0 i
  · simp only [euclideanSplitJoin_apply, tangentialCoord_apply, verticalCoord_apply_of_pos hn]
    split_ifs with hi
    · rfl
    · have hik : i = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by ext; simp; have := i.isLt; omega
      rw [hik]
/-- Tangential projection of `euclideanSplitJoin y' y_n`. -/
@[simp, grind =] theorem tangentialCoord_euclideanSplitJoin
    (y' : EuclideanSpace ℝ (Fin (n - 1))) (y_n : ℝ) :
    tangentialCoord (@euclideanSplitJoin n y' y_n) = y' := by ext i; simp [i.isLt]
/-- Vertical projection of `euclideanSplitJoin y' y_n` when $n > 0$. -/
@[simp high, grind =] theorem verticalCoord_euclideanSplitJoin (hn : 0 < n)
    (y' : EuclideanSpace ℝ (Fin (n - 1))) (y_n : ℝ) :
    verticalCoord (@euclideanSplitJoin n y' y_n) = y_n := by simp [hn]

/-- Pythagorean norm-square identity $\|(y', y_n)\|^2 = \|y'\|^2 + y_n^2$ for $n > 0$. -/
theorem norm_sq_euclideanSplitJoin (hn : 0 < n)
    (y' : EuclideanSpace ℝ (Fin (n - 1))) (y_n : ℝ) :
    ‖@euclideanSplitJoin n y' y_n‖ ^ 2 = ‖y'‖ ^ 2 + y_n ^ 2 := by
  cases n with
  | zero => omega
  | succ m =>
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [Nat.add_sub_cancel, Real.norm_eq_abs, sq_abs, euclideanSplitJoin_apply,
      Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, Fin.val_last, lt_self_iff_false]
    rfl

/-- Contraction bound $\|x'\| \le \|x\|$ for `tangentialCoord`. -/
theorem norm_tangentialCoord_le (x : EuclideanSpace ℝ (Fin n)) : ‖tangentialCoord x‖ ≤ ‖x‖ := by
  cases n with
  | zero => simp [Subsingleton.eq_zero (α := EuclideanSpace ℝ (Fin 0)) (tangentialCoord x)]
  | succ m =>
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have hsq := norm_sq_euclideanSplitJoin (Nat.succ_pos m) (tangentialCoord x) (verticalCoord x)
    rw [euclideanSplitJoin_tangentialCoord_verticalCoord] at hsq
    linarith [sq_nonneg (verticalCoord x)]

/-- Embedding $y' \mapsto (y', 0)$ of $\mathbb{R}^{n-1}$ into $\mathbb{R}^n$ is an isometry. -/
theorem isometry_euclideanSplitJoin_zero :
    Isometry (fun y' : EuclideanSpace ℝ (Fin (n - 1)) ↦ @euclideanSplitJoin n y' 0) := by
  refine Isometry.of_dist_eq fun a b ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  cases n with
  | zero =>
    rw [Subsingleton.eq_zero (_ - _), Subsingleton.eq_zero (α := EuclideanSpace ℝ (Fin 0)) (a - b)]
  | succ m =>
    have hsub : @euclideanSplitJoin (m + 1) a 0 - @euclideanSplitJoin (m + 1) b 0 =
        @euclideanSplitJoin (m + 1) (a - b) 0 := by
      ext i; simp only [PiLp.sub_apply, euclideanSplitJoin_apply]; split_ifs <;> simp
    rw [hsub, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_sq_euclideanSplitJoin (Nat.succ_pos m)]
    ring

end CoordinateSplit

/-- The open Euclidean upper half-space $\mathbb{R}^n_+ = \{x \in \mathbb{R}^n : x_n > 0\}$. -/
def euclideanUpperHalfSpace (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | 0 < verticalCoord x}
/-- Set-level unfolding of `euclideanUpperHalfSpace`. -/
theorem euclideanUpperHalfSpace_def (n : ℕ) :
    euclideanUpperHalfSpace n = {x | 0 < verticalCoord x} := by rfl
/-- Membership characterization for `euclideanUpperHalfSpace`. -/
@[simp, grind =] theorem mem_euclideanUpperHalfSpace {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ euclideanUpperHalfSpace n ↔ 0 < verticalCoord x := by rfl
/-- The open upper half-space $\mathbb{R}^n_+$ is open in $\mathbb{R}^n$. -/
theorem isOpen_euclideanUpperHalfSpace (n : ℕ) : IsOpen (euclideanUpperHalfSpace n) :=
  isOpen_lt continuous_const (continuous_verticalCoord n)

/-- For $n > 0$, the topological frontier of $\mathbb{R}^n_+$ is $\{x : x_n = 0\}$. -/
theorem frontier_euclideanUpperHalfSpace {n : ℕ} (hn : 0 < n) :
    frontier (euclideanUpperHalfSpace n) = {x | verticalCoord x = 0} := by
  ext x
  change x ∈ closure (euclideanUpperHalfSpace n) ∧ x ∉ interior (euclideanUpperHalfSpace n) ↔
    verticalCoord x = 0
  rw [(isOpen_euclideanUpperHalfSpace n).interior_eq, mem_euclideanUpperHalfSpace]
  refine ⟨fun ⟨hcl, hnlt⟩ ↦ ?_, fun hx0 ↦ ⟨?_, by linarith⟩⟩
  · by_contra hne
    have hneg : verticalCoord x < 0 := lt_of_le_of_ne (not_lt.mp hnlt) hne
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.mp hcl {z | verticalCoord z < 0}
      (isOpen_lt (continuous_verticalCoord n) continuous_const) hneg
    exact lt_asymm hy1 (mem_euclideanUpperHalfSpace.mp hy2)
  · rw [Metric.mem_closure_iff]; intro ε hε
    let e_n : EuclideanSpace ℝ (Fin n) := @euclideanSplitJoin n 0 (ε / 2)
    refine ⟨x + e_n, ?_, ?_⟩
    · rw [mem_euclideanUpperHalfSpace, verticalCoord_add, hx0, zero_add,
        verticalCoord_euclideanSplitJoin hn]; linarith
    · rw [dist_eq_norm, show x - (x + e_n) = -e_n by abel, norm_neg]
      have hsq : ‖e_n‖ ^ 2 = (ε / 2) ^ 2 := by rw [norm_sq_euclideanSplitJoin hn]; simp
      nlinarith [norm_nonneg e_n]

/-- For $n > 0$, the open upper half-space $\mathbb{R}^n_+$ is unbounded. -/
theorem not_isBounded_euclideanUpperHalfSpace {n : ℕ} (hn : 0 < n) :
    ¬ Bornology.IsBounded (euclideanUpperHalfSpace n) := by
  intro hbdd
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  let p : EuclideanSpace ℝ (Fin n) := @euclideanSplitJoin n 0 (max R 0 + 1)
  have hp_ball := hR (by rw [mem_euclideanUpperHalfSpace, verticalCoord_euclideanSplitJoin hn]
                         positivity : p ∈ euclideanUpperHalfSpace n)
  rw [mem_closedBall_zero_iff] at hp_ball
  have hsq : ‖p‖ ^ 2 = (max R 0 + 1) ^ 2 := by rw [norm_sq_euclideanSplitJoin hn]; simp
  have hnorm : ‖p‖ = max R 0 + 1 := by nlinarith [norm_nonneg p, le_max_right R 0]
  linarith [le_max_left R 0]

/-- Local boundary graph cylinder
$\mathcal{C}_n(r_0, M) = \{y \in \mathbb{R}^n : \|y'\| < r_0,\; |y_n| < (2M + 2) r_0\}$. -/
def boundaryCylinder (n : ℕ) (r₀ M : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ‖tangentialCoord y‖ < r₀ ∧ |verticalCoord y| < (2 * M + 2) * r₀}
/-- Unfolding of `boundaryCylinder`. -/
theorem boundaryCylinder_def (n : ℕ) (r₀ M : ℝ) :
    boundaryCylinder n r₀ M =
      {y | ‖tangentialCoord y‖ < r₀ ∧ |verticalCoord y| < (2 * M + 2) * r₀} := by rfl
/-- Membership characterization for `boundaryCylinder`. -/
@[simp, grind =] theorem mem_boundaryCylinder {n : ℕ} {r₀ M : ℝ} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ boundaryCylinder n r₀ M ↔
      ‖tangentialCoord y‖ < r₀ ∧ |verticalCoord y| < (2 * M + 2) * r₀ := by rfl

/-- A local boundary graph chart $C = (z, Q, \psi)$ in $\mathbb{R}^n$ consists of a boundary center
$z \in \mathbb{R}^n$, an orthogonal linear isometry $Q \in \mathrm{O}(n)$, and a graph profile
$\psi : \mathbb{R}^{n-1} \to \mathbb{R}$. -/
@[ext]
structure BoundaryGraphChart (n : ℕ) where
  /-- Base point $z \in \mathbb{R}^n$ of the chart. -/
  center : EuclideanSpace ℝ (Fin n)
  /-- Orthogonal linear isometry $Q \in \mathrm{O}(n)$ orienting the local normal direction. -/
  rotation : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)
  /-- Local height profile $\psi : \mathbb{R}^{n-1} \to \mathbb{R}$. -/
  profile : EuclideanSpace ℝ (Fin (n - 1)) → ℝ

/-- Every dimension $n$ admits distinct local boundary graph charts. -/
instance instNontrivialBoundaryGraphChart (n : ℕ) : Nontrivial (BoundaryGraphChart n) :=
  ⟨⟨0, LinearIsometryEquiv.refl ℝ _, fun _ ↦ 0⟩, ⟨0, LinearIsometryEquiv.refl ℝ _, fun _ ↦ 1⟩,
    fun h ↦ zero_ne_one <| congrFun (congrArg BoundaryGraphChart.profile h) 0⟩

section BoundaryChartAPI

variable {n : ℕ}

/-- Forward rigid chart coordinates $y = Q(x - z)$. -/
def BoundaryGraphChart.toCoord (C : BoundaryGraphChart n) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := C.rotation (x - C.center)
/-- Unfolding of `BoundaryGraphChart.toCoord`. -/
theorem BoundaryGraphChart.toCoord_def (C : BoundaryGraphChart n) :
    C.toCoord = fun x ↦ C.rotation (x - C.center) := by rfl
/-- Pointwise evaluation of `BoundaryGraphChart.toCoord`. -/
@[grind =] theorem BoundaryGraphChart.toCoord_apply (C : BoundaryGraphChart n)
    (x : EuclideanSpace ℝ (Fin n)) : C.toCoord x = C.rotation (x - C.center) := by rfl

/-- Inverse rigid chart coordinates $x = z + Q^{-1} y$. -/
def BoundaryGraphChart.fromCoord (C : BoundaryGraphChart n) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := C.center + C.rotation.symm y
/-- Unfolding of `BoundaryGraphChart.fromCoord`. -/
theorem BoundaryGraphChart.fromCoord_def (C : BoundaryGraphChart n) :
    C.fromCoord = fun y ↦ C.center + C.rotation.symm y := by rfl
/-- Pointwise evaluation of `BoundaryGraphChart.fromCoord`. -/
@[grind =] theorem BoundaryGraphChart.fromCoord_apply (C : BoundaryGraphChart n)
    (y : EuclideanSpace ℝ (Fin n)) : C.fromCoord y = C.center + C.rotation.symm y := by rfl
/-- Right-inverse identity `C.toCoord (C.fromCoord y) = y`. -/
@[simp, grind =] theorem BoundaryGraphChart.toCoord_fromCoord (C : BoundaryGraphChart n)
    (y : EuclideanSpace ℝ (Fin n)) : C.toCoord (C.fromCoord y) = y := by
  simp [BoundaryGraphChart.toCoord_apply, BoundaryGraphChart.fromCoord_apply]
/-- Left-inverse identity `C.fromCoord (C.toCoord x) = x`. -/
@[simp, grind =] theorem BoundaryGraphChart.fromCoord_toCoord (C : BoundaryGraphChart n)
    (x : EuclideanSpace ℝ (Fin n)) : C.fromCoord (C.toCoord x) = x := by
  simp [BoundaryGraphChart.toCoord_apply, BoundaryGraphChart.fromCoord_apply]
/-- Image membership characterization for `BoundaryGraphChart.toCoord`. -/
@[grind =] theorem BoundaryGraphChart.mem_image_toCoord (C : BoundaryGraphChart n)
    {S : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ C.toCoord '' S ↔ C.fromCoord y ∈ S :=
  ⟨fun ⟨_, hx, h⟩ ↦ h ▸ C.fromCoord_toCoord _ ▸ hx,
    fun hy ↦ ⟨C.fromCoord y, hy, C.toCoord_fromCoord y⟩⟩

/-- Predicate asserting that $C$ represents $\Omega$ as $\{\psi(y') < y_n\}$ and $\partial\Omega$
as $\{y_n = \psi(y')\}$ inside `boundaryCylinder n r₀ M`. -/
def BoundaryGraphChart.MatchesCylinder (C : BoundaryGraphChart n) (r₀ M : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  C.toCoord '' Ω ∩ boundaryCylinder n r₀ M =
    {y | y ∈ boundaryCylinder n r₀ M ∧ C.profile (tangentialCoord y) < verticalCoord y} ∧
  C.toCoord '' frontier Ω ∩ boundaryCylinder n r₀ M =
    {y | y ∈ boundaryCylinder n r₀ M ∧ verticalCoord y = C.profile (tangentialCoord y)}
/-- Characterization of `BoundaryGraphChart.MatchesCylinder`. -/
@[simp, grind =] theorem BoundaryGraphChart.matchesCylinder_iff {C : BoundaryGraphChart n}
    {r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))} :
    C.MatchesCylinder r₀ M Ω ↔
      C.toCoord '' Ω ∩ boundaryCylinder n r₀ M =
        {y | y ∈ boundaryCylinder n r₀ M ∧ C.profile (tangentialCoord y) < verticalCoord y} ∧
      C.toCoord '' frontier Ω ∩ boundaryCylinder n r₀ M =
        {y | y ∈ boundaryCylinder n r₀ M ∧ verticalCoord y = C.profile (tangentialCoord y)} := by
  rfl

/-- Points in $B(z, r_0)$ around the chart center map into `boundaryCylinder n r₀ M`. -/
theorem BoundaryGraphChart.toCoord_mem_boundaryCylinder_of_mem_ball (C : BoundaryGraphChart n)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 ≤ M) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ ball C.center r₀) : C.toCoord x ∈ boundaryCylinder n r₀ M := by
  rw [mem_ball, dist_eq_norm] at hx
  have hnorm : ‖C.toCoord x‖ < r₀ := by rwa [BoundaryGraphChart.toCoord_apply, C.rotation.norm_map]
  have hv : |verticalCoord (C.toCoord x)| ≤ ‖C.toCoord x‖ := by
    by_cases hn : 0 < n
    · simpa [verticalCoord_apply_of_pos hn] using
        PiLp.norm_apply_le (C.toCoord x) ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    · simp [verticalCoord_def, hn]
  exact ⟨(norm_tangentialCoord_le _).trans_lt hnorm, hv.trans_lt (hnorm.trans_le (by nlinarith))⟩

/-- Inside $B(z, r_0)$, frontier points of $\Omega$ satisfy $y_n = \psi(y')$ locally. -/
theorem BoundaryGraphChart.inter_ball_frontier_eq (C : BoundaryGraphChart n)
    {r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hC : C.MatchesCylinder r₀ M Ω) (hr₀ : 0 < r₀) (hM : 0 ≤ M) :
    ball C.center r₀ ∩ frontier Ω =
      {z | z ∈ ball C.center r₀ ∧
        verticalCoord (C.toCoord z) = C.profile (tangentialCoord (C.toCoord z))} := by
  ext z; simp only [mem_inter_iff, mem_ofPred_eq]
  refine ⟨fun ⟨hzb, hzf⟩ ↦ ⟨hzb, ?_⟩, fun ⟨hzb, hzg⟩ ↦ ⟨hzb, ?_⟩⟩
  · have hm : C.toCoord z ∈ C.toCoord '' frontier Ω ∩ boundaryCylinder n r₀ M :=
      ⟨⟨z, hzf, rfl⟩, C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM hzb⟩
    rw [hC.2, mem_ofPred_eq] at hm; exact hm.2
  · have hm : C.toCoord z ∈
        {y | y ∈ boundaryCylinder n r₀ M ∧ verticalCoord y = C.profile (tangentialCoord y)} :=
      ⟨C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM hzb, hzg⟩
    rw [← hC.2, mem_inter_iff, C.mem_image_toCoord, C.fromCoord_toCoord] at hm; exact hm.1

/-- For an $M$-Lipschitz profile vanishing at $0$, every graph point $(y', \psi(y'))$ with
$\|y'\| < r_0$ maps into $\partial\Omega$. -/
theorem BoundaryGraphChart.graphPoint_mem_frontier (C : BoundaryGraphChart n)
    {r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 0 < n) (hr₀ : 0 < r₀) (hM : 0 ≤ M)
    (h0 : C.profile 0 = 0)
    (hlip : ∀ a b : EuclideanSpace ℝ (Fin (n - 1)), |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hC : C.MatchesCylinder r₀ M Ω) {y' : EuclideanSpace ℝ (Fin (n - 1))} (hy' : ‖y'‖ < r₀) :
    C.fromCoord (@euclideanSplitJoin n y' (C.profile y')) ∈ frontier Ω := by
  let y : EuclideanSpace ℝ (Fin n) := @euclideanSplitJoin n y' (C.profile y')
  have hcyl : y ∈ boundaryCylinder n r₀ M := by
    rw [mem_boundaryCylinder, tangentialCoord_euclideanSplitJoin,
      verticalCoord_euclideanSplitJoin hn]
    have hp_le : |C.profile y'| ≤ M * ‖y'‖ := by simpa [h0] using hlip y' 0
    have hMr : M * ‖y'‖ ≤ M * r₀ := mul_le_mul_of_nonneg_left hy'.le hM
    exact ⟨hy', hp_le.trans_lt (by nlinarith)⟩
  have hm : y ∈
      {w | w ∈ boundaryCylinder n r₀ M ∧ verticalCoord w = C.profile (tangentialCoord w)} :=
    ⟨hcyl, by simp [y, hn]⟩
  rw [← hC.2, mem_inter_iff, C.mem_image_toCoord] at hm; exact hm.1

/-- Uniform Lipschitz boundary predicate for an open set $\Omega \subseteq \mathbb{R}^n$ ($n > 0$)
with cylinder radius $r_0 > 0$ and Lipschitz constant $M > 0$. -/
def HasLipschitzBoundary (r₀ M : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  0 < n ∧ 0 < r₀ ∧ 0 < M ∧ IsOpen Ω ∧
  ∀ z ∈ frontier Ω, ∃ C : BoundaryGraphChart n,
    C.center = z ∧ C.profile 0 = 0 ∧
    (∀ a b : EuclideanSpace ℝ (Fin (n - 1)), |C.profile a - C.profile b| ≤ M * ‖a - b‖) ∧
    C.MatchesCylinder r₀ M Ω
/-- Characterization of `HasLipschitzBoundary`. -/
@[simp, grind =] theorem hasLipschitzBoundary_iff {r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} :
    HasLipschitzBoundary r₀ M Ω ↔
      0 < n ∧ 0 < r₀ ∧ 0 < M ∧ IsOpen Ω ∧
      ∀ z ∈ frontier Ω, ∃ C : BoundaryGraphChart n,
        C.center = z ∧ C.profile 0 = 0 ∧
        (∀ a b : EuclideanSpace ℝ (Fin (n - 1)), |C.profile a - C.profile b| ≤ M * ‖a - b‖) ∧
        C.MatchesCylinder r₀ M Ω := by rfl
/-- Every domain satisfying `HasLipschitzBoundary` is open. -/
theorem HasLipschitzBoundary.isOpen {r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (h : HasLipschitzBoundary r₀ M Ω) : IsOpen Ω := h.2.2.2.1

/-- Bounded Lipschitz domain predicate in $\mathbb{R}^n$. -/
def IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  Bornology.IsBounded Ω ∧ ∃ r₀ M : ℝ, HasLipschitzBoundary r₀ M Ω
/-- Characterization of `IsBoundedLipschitzDomain`. -/
@[simp, grind =] theorem isBoundedLipschitzDomain_iff {Ω : Set (EuclideanSpace ℝ (Fin n))} :
    IsBoundedLipschitzDomain Ω ↔
      Bornology.IsBounded Ω ∧ ∃ r₀ M : ℝ, HasLipschitzBoundary r₀ M Ω := by rfl
/-- Every `IsBoundedLipschitzDomain` is open. -/
theorem IsBoundedLipschitzDomain.isOpen {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (h : IsBoundedLipschitzDomain Ω) : IsOpen Ω := by rcases h with ⟨_, _, _, hL⟩; exact hL.isOpen

/-- Uniform $C^{k,\gamma}$ boundary predicate ($k \ge 1$, $\gamma \in [0, 1]$) with parameters
$r_0 > 0$ and $M > 0$ for an open domain $\Omega \subseteq \mathbb{R}^n$ ($n > 0$). -/
def HasCkHolderBoundary (k : ℕ) (γ r₀ M : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  0 < n ∧ 1 ≤ k ∧ 0 ≤ γ ∧ γ ≤ 1 ∧ 0 < r₀ ∧ 0 < M ∧ IsOpen Ω ∧
  ∀ z ∈ frontier Ω, ∃ C : BoundaryGraphChart n,
    C.center = z ∧ C.profile 0 = 0 ∧ ContDiff ℝ k C.profile ∧
    (∀ m ≤ k, ∀ x : EuclideanSpace ℝ (Fin (n - 1)), ‖iteratedFDeriv ℝ m C.profile x‖ ≤ M) ∧
    (0 < γ → ∀ a b : EuclideanSpace ℝ (Fin (n - 1)),
      ‖iteratedFDeriv ℝ k C.profile a - iteratedFDeriv ℝ k C.profile b‖ ≤ M * ‖a - b‖ ^ γ) ∧
    C.MatchesCylinder r₀ M Ω
/-- Characterization of `HasCkHolderBoundary`. -/
@[simp, grind =] theorem hasCkHolderBoundary_iff {k : ℕ} {γ r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} :
    HasCkHolderBoundary k γ r₀ M Ω ↔
      0 < n ∧ 1 ≤ k ∧ 0 ≤ γ ∧ γ ≤ 1 ∧ 0 < r₀ ∧ 0 < M ∧ IsOpen Ω ∧
      ∀ z ∈ frontier Ω, ∃ C : BoundaryGraphChart n,
        C.center = z ∧ C.profile 0 = 0 ∧ ContDiff ℝ k C.profile ∧
        (∀ m ≤ k, ∀ x : EuclideanSpace ℝ (Fin (n - 1)), ‖iteratedFDeriv ℝ m C.profile x‖ ≤ M) ∧
        (0 < γ → ∀ a b : EuclideanSpace ℝ (Fin (n - 1)),
          ‖iteratedFDeriv ℝ k C.profile a - iteratedFDeriv ℝ k C.profile b‖ ≤ M * ‖a - b‖ ^ γ) ∧
        C.MatchesCylinder r₀ M Ω := by rfl
/-- Every domain satisfying `HasCkHolderBoundary` is open. -/
theorem HasCkHolderBoundary.isOpen {k : ℕ} {γ r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (h : HasCkHolderBoundary k γ r₀ M Ω) : IsOpen Ω := h.2.2.2.2.2.2.1

/-- Every domain with a uniformly $C^{k,\gamma}$ boundary ($k \ge 1$) has a uniformly Lipschitz
boundary with the same parameters $r_0$ and $M$. -/
theorem HasCkHolderBoundary.hasLipschitzBoundary {k : ℕ} {γ r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (h : HasCkHolderBoundary k γ r₀ M Ω) :
    HasLipschitzBoundary r₀ M Ω := by
  rcases h with ⟨hn, hk, _, _, hr₀, hM, hopen, hcharts⟩
  refine ⟨hn, hr₀, hM, hopen, fun z hz ↦ ?_⟩
  obtain ⟨C, hcent, h0, hcd, hbd, _, hmatch⟩ := hcharts z hz
  have hd : ∀ x, DifferentiableAt ℝ C.profile x :=
    (hcd.of_le (by exact_mod_cast hk)).differentiable one_ne_zero
  have hfd_le : ∀ x, ‖fderiv ℝ C.profile x‖ ≤ M := fun x ↦ by
    rw [← norm_iteratedFDeriv_one]; exact hbd 1 hk x
  refine ⟨C, hcent, h0, fun a b ↦ ?_, hmatch⟩
  simpa only [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ ↦ hd x) (fun x _ ↦ hfd_le x)
      (mem_univ b) (mem_univ a)

end BoundaryChartAPI

/-- Negative witness: $\mathbb{R}^n_+$ is not a bounded Lipschitz domain. -/
theorem not_isBoundedLipschitzDomain_euclideanUpperHalfSpace (n : ℕ) :
    ¬ IsBoundedLipschitzDomain (euclideanUpperHalfSpace n) := by
  rintro ⟨hbdd, _, _, hn, _⟩; exact not_isBounded_euclideanUpperHalfSpace hn hbdd

/-- For $n > 0$, $k \ge 1$, $\gamma \in [0, 1]$, and $r_0, M > 0$, $\mathbb{R}^n_+$ has a
uniformly $C^{k,\gamma}$ boundary via flat zero-profile charts. -/
theorem hasCkHolderBoundary_euclideanUpperHalfSpace {n k : ℕ} {γ r₀ M : ℝ}
    (hn : 0 < n) (hk : 1 ≤ k) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hr₀ : 0 < r₀) (hM : 0 < M) :
    HasCkHolderBoundary k γ r₀ M (euclideanUpperHalfSpace n) := by
  refine ⟨hn, hk, hγ₀, hγ₁, hr₀, hM, isOpen_euclideanUpperHalfSpace n, fun z hz ↦ ?_⟩
  have hz0 : verticalCoord z = 0 := by
    rwa [frontier_euclideanUpperHalfSpace hn, mem_ofPred_eq] at hz
  let C : BoundaryGraphChart n :=
    { center := z, rotation := LinearIsometryEquiv.refl ℝ _, profile := 0 }
  have h0_k : ∀ x, iteratedFDeriv ℝ k C.profile x = 0 := fun _ ↦ by simp [C]
  refine ⟨C, rfl, rfl, contDiff_const, fun m _ x ↦ by simp [C, hM.le], fun _ a b ↦ ?_, ?_⟩
  · rw [h0_k, h0_k, sub_self, norm_zero]
    exact mul_nonneg hM.le (Real.rpow_nonneg (norm_nonneg _) _)
  · rw [BoundaryGraphChart.matchesCylinder_iff, frontier_euclideanUpperHalfSpace hn]
    have hv : ∀ y, verticalCoord (C.fromCoord y) = verticalCoord y := fun y ↦ by
      change verticalCoord (z + y) = verticalCoord y
      rw [verticalCoord_add, hz0, zero_add]
    have hp : ∀ y, C.profile (tangentialCoord y) = 0 := fun _ ↦ rfl
    constructor
    · ext y
      simp only [mem_inter_iff, C.mem_image_toCoord, mem_euclideanUpperHalfSpace, hv, hp,
        mem_ofPred_eq, and_comm]
    · ext y
      simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq, hv, hp, and_comm]

private lemma exists_ckHolder_bound_of_eq_zero_outside_ball {k : ℕ} {γ R : ℝ}
    (hγ₁ : γ ≤ 1) {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hzero : ∀ x : EuclideanSpace ℝ (Fin 2), R ≤ ‖x‖ → ψ x = 0) :
    ∃ M : ℝ, 0 < M ∧
      (∀ m ≤ k, ∀ x : EuclideanSpace ℝ (Fin 2), ‖iteratedFDeriv ℝ m ψ x‖ ≤ M) ∧
      (0 < γ → ∀ a b : EuclideanSpace ℝ (Fin 2),
        ‖iteratedFDeriv ℝ k ψ a - iteratedFDeriv ℝ k ψ b‖ ≤ M * ‖a - b‖ ^ γ) := by
  have hcs : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) fun x hx ↦ by
      rw [mem_closedBall_zero_iff]; by_contra! hgt; exact hx (hzero x hgt.le)
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := hcs.exists_bound_iteratedFDeriv hψ k
  have hψ_k : ContDiff ℝ 1 (iteratedFDeriv ℝ k ψ) := hψ.iteratedFDeriv_right (by simp)
  obtain ⟨C₂, hH, _⟩ := hψ_k.exists_holderWith_and_norm_le_of_hasCompactSupport
    (hcs.iteratedFDeriv k) (Real.toNNReal_le_iff_le_coe.mpr hγ₁)
  refine ⟨max C₁ C₂ + 1, by positivity, fun m hm x ↦
    (hC₁ m hm x).trans ((le_max_left _ _).trans (by linarith)), fun hγ₀ a b ↦ ?_⟩
  have hdist := hH.dist_le a b
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal γ hγ₀.le] at hdist
  exact hdist.trans (mul_le_mul_of_nonneg_right
    ((le_max_right C₁ C₂).trans (by linarith)) (Real.rpow_nonneg (norm_nonneg _) _))

private lemma exists_ball_hemisphere_profile {R : ℝ} (hR : 0 < R) :
    ∃ ψ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ ∞ ψ ∧ ψ 0 = 0 ∧ (∀ y', R ≤ ‖y'‖ → ψ y' = 0) ∧
      ∀ y', ‖y'‖ < R / 2 → ψ y' = R - Real.sqrt (R ^ 2 - ‖y'‖ ^ 2) := by
  let β : ContDiffBump (0 : ℝ) := ⟨1 / 4, 9 / 16, by norm_num, by norm_num⟩
  let τ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y' ↦ R⁻¹ ^ 2 * ‖y'‖ ^ 2
  have hτ : ContDiff ℝ ∞ τ := contDiff_const.mul (contDiff_norm_sq ℝ)
  let rad : EuclideanSpace ℝ (Fin 2) → ℝ := fun y' ↦ R ^ 2 - β (τ y') * ‖y'‖ ^ 2
  have hrad_diff : ContDiff ℝ ∞ rad :=
    contDiff_const.sub ((β.contDiff.comp hτ).mul (contDiff_norm_sq ℝ))
  have hrad_pos : ∀ y', 0 < rad y' := fun y' ↦ by
    dsimp only [rad]
    by_cases hlt : τ y' < 9 / 16
    · have hy' : ‖y'‖ ^ 2 < 9 / 16 * R ^ 2 := by
        dsimp only [τ] at hlt
        have hm := mul_lt_mul_of_pos_right hlt (sq_pos_of_pos hR)
        have hc : R⁻¹ ^ 2 * ‖y'‖ ^ 2 * R ^ 2 = ‖y'‖ ^ 2 := by field_simp
        linarith
      have hmul : β (τ y') * ‖y'‖ ^ 2 ≤ 1 * (9 / 16 * R ^ 2) :=
        mul_le_mul β.le_one hy'.le (sq_nonneg _) zero_le_one
      have hR2 : (9 / 16 : ℝ) * R ^ 2 < R ^ 2 := by
        simpa using mul_lt_mul_of_pos_right (by norm_num : (9 / 16 : ℝ) < 1) (sq_pos_of_pos hR)
      linarith
    · have h0 : β (τ y') = 0 := β.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero]
        have hnn : 0 ≤ τ y' := by dsimp [τ]; positivity
        rw [abs_of_nonneg hnn]; exact not_lt.mp hlt)
      rw [h0, zero_mul, sub_zero]; exact sq_pos_of_pos hR
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y' ↦ R - Real.sqrt (rad y')
  refine ⟨ψ, contDiff_const.sub (contDiff_iff_contDiffAt.mpr fun y' ↦
    hrad_diff.contDiffAt.sqrt (hrad_pos y').ne'), ?_, ?_, ?_⟩
  · have hb0 : β 0 = 1 := β.one_of_mem_closedBall (mem_closedBall_self β.rIn_pos.le)
    simp [ψ, rad, τ, hb0, Real.sqrt_sq hR.le]
  · intro y' hy'
    have hge : β.rOut ≤ dist (τ y') 0 := by
      rw [Real.dist_eq, sub_zero]
      have h1 : 1 ≤ τ y' := by
        dsimp only [τ]
        have hsq : R ^ 2 ≤ ‖y'‖ ^ 2 := (sq_le_sq₀ hR.le (norm_nonneg _)).mpr hy'
        have hm := mul_le_mul_of_nonneg_left hsq (sq_nonneg R⁻¹)
        have hc : R⁻¹ ^ 2 * R ^ 2 = 1 := by field_simp
        linarith
      rw [abs_of_nonneg (by linarith)]; change (9 / 16 : ℝ) ≤ _; linarith
    simp [ψ, rad, β.zero_of_le_dist hge, Real.sqrt_sq hR.le]
  · intro y' hy'
    have hmem : τ y' ∈ closedBall 0 β.rIn := by
      rw [mem_closedBall, Real.dist_eq, sub_zero]
      have hnn : 0 ≤ τ y' := by dsimp [τ]; positivity
      rw [abs_of_nonneg hnn]
      have hsq : ‖y'‖ ^ 2 < (R / 2) ^ 2 := (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mpr hy'
      have hm := mul_lt_mul_of_pos_left hsq (sq_pos_of_pos (inv_pos.mpr hR))
      have hc : R⁻¹ ^ 2 * (R / 2) ^ 2 = 1 / 4 := by field_simp; ring
      change τ y' ≤ 1 / 4; dsimp only [τ]; linarith
    simp [ψ, rad, β.one_of_mem_closedBall hmem]

/-- Every open Euclidean ball $B(x_0, R) \subset \mathbb{R}^3$ ($R > 0$) has a uniformly
$C^{k,\gamma}$ boundary for all $k \ge 1$ and $\gamma \in [0, 1]$. -/
theorem exists_hasCkHolderBoundary_ball3 {k : ℕ} {γ R : ℝ}
    (hk : 1 ≤ k) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hR : 0 < R) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ r₀ M : ℝ, HasCkHolderBoundary k γ r₀ M (ball x₀ R) := by
  obtain ⟨ψ, hψ_smooth, hψ0, hψ_zero, hψ_cap⟩ := exists_ball_hemisphere_profile hR
  obtain ⟨M, hM_pos, hbd_M, hhold_M⟩ :=
    exists_ckHolder_bound_of_eq_zero_outside_ball (k := k) (γ := γ) hγ₁ hψ_smooth hψ_zero
  let r₀ : ℝ := R / (4 * (2 * M + 2))
  have hr₀_pos : 0 < r₀ := div_pos hR (by positivity)
  have hr₀_half : r₀ ≤ R / 2 := div_le_div_of_nonneg_left hR.le zero_lt_two (by linarith)
  have hcyl_vert : (2 * M + 2) * r₀ = R / 4 := by
    have hne : (2 * M + 2 : ℝ) ≠ 0 := by positivity
    dsimp [r₀]; field_simp
  let e : EuclideanSpace ℝ (Fin 3) := @euclideanSplitJoin 3 0 (-1)
  have he_norm : ‖e‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg e) zero_le_one, norm_sq_euclideanSplitJoin (by omega : 0 < 3)]
    simp
  refine ⟨r₀, M, by omega, hk, hγ₀, hγ₁, hr₀_pos, hM_pos, isOpen_ball, fun z hz ↦ ?_⟩
  rw [frontier_ball x₀ hR.ne', mem_sphere, dist_eq_norm] at hz
  let u : EuclideanSpace ℝ (Fin 3) := R⁻¹ • (z - x₀)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hz, inv_mul_cancel₀ hR.ne']
  let Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := (ℝ ∙ (u - e))ᗮ.reflection
  have hQz : Q (z - x₀) = R • e := by
    have hzu : z - x₀ = R • u := by simp [u, smul_smul, mul_inv_cancel₀ hR.ne']
    rw [hzu, map_smul, Submodule.reflection_sub (hu_norm.trans he_norm.symm)]
  let C : BoundaryGraphChart 3 := { center := z, rotation := Q, profile := ψ }
  refine ⟨C, rfl, hψ0, hψ_smooth.of_le (WithTop.coe_le_coe.mpr le_top), hbd_M, hhold_M, ?_⟩
  have hfrom_sq : ∀ y : EuclideanSpace ℝ (Fin 3),
      dist (C.fromCoord y) x₀ ^ 2 = ‖tangentialCoord y‖ ^ 2 + (R - verticalCoord y) ^ 2 := by
    intro y
    have hsub : C.fromCoord y - x₀ = Q.symm (y + R • e) := by
      simp only [BoundaryGraphChart.fromCoord_apply, C, map_add, Q.symm_apply_eq.mpr hQz.symm]; abel
    have hsplit : y + R • e = @euclideanSplitJoin 3 (tangentialCoord y) (verticalCoord y - R) := by
      have hRe_t : tangentialCoord (R • e) = 0 := by ext i; simp [e, i.isLt]
      have hRe_v : verticalCoord (R • e) = -R := by simp [e]
      rw [← euclideanSplitJoin_tangentialCoord_verticalCoord (y + R • e), tangentialCoord_add,
        verticalCoord_add, hRe_t, hRe_v, add_zero, sub_eq_add_neg]
    rw [dist_eq_norm, hsub, Q.symm.norm_map, hsplit, norm_sq_euclideanSplitJoin (by omega : 0 < 3)]
    ring
  have hcyl_iff : ∀ y ∈ boundaryCylinder 3 r₀ M,
      (dist (C.fromCoord y) x₀ < R ↔ ψ (tangentialCoord y) < verticalCoord y) ∧
      (dist (C.fromCoord y) x₀ = R ↔ verticalCoord y = ψ (tangentialCoord y)) := by
    intro y hy
    rcases mem_boundaryCylinder.mp hy with ⟨hty, hvy⟩
    have hty_half : ‖tangentialCoord y‖ < R / 2 := hty.trans_le hr₀_half
    have hvy_qtr : |verticalCoord y| < R / 4 := by rwa [hcyl_vert] at hvy
    have hvR_pos : 0 < R - verticalCoord y := by rw [abs_lt] at hvy_qtr; linarith
    have hrad_y : 0 < R ^ 2 - ‖tangentialCoord y‖ ^ 2 := by
      have hlt_sq : ‖tangentialCoord y‖ ^ 2 < (R / 2) ^ 2 :=
        (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mpr hty_half
      have hqtr : (R / 2) ^ 2 < R ^ 2 := by
        have : (1 / 4 : ℝ) * R ^ 2 < 1 * R ^ 2 :=
          mul_lt_mul_of_pos_right (by norm_num) (sq_pos_of_pos hR)
        linarith
      linarith
    set S : ℝ := Real.sqrt (R ^ 2 - ‖tangentialCoord y‖ ^ 2)
    have hS_pos : 0 < S := Real.sqrt_pos.mpr hrad_y
    have hS_sq : S ^ 2 = R ^ 2 - ‖tangentialCoord y‖ ^ 2 := Real.sq_sqrt hrad_y.le
    have hψ_eq : ψ (tangentialCoord y) = R - S := hψ_cap _ hty_half
    have hd_sq := hfrom_sq y
    refine ⟨?_, ?_⟩
    · rw [← sq_lt_sq₀ dist_nonneg hR.le, hd_sq, hψ_eq]
      refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
      · have hAS : (R - verticalCoord y) ^ 2 < S ^ 2 := by linarith
        have := (sq_lt_sq₀ hvR_pos.le hS_pos.le).mp hAS; linarith
      · have hAS : (R - verticalCoord y) ^ 2 < S ^ 2 :=
          (sq_lt_sq₀ hvR_pos.le hS_pos.le).mpr (by linarith)
        linarith
    · rw [← sq_eq_sq₀ dist_nonneg hR.le, hd_sq, hψ_eq]
      refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
      · have hAS : (R - verticalCoord y) ^ 2 = S ^ 2 := by linarith
        have := (sq_eq_sq₀ hvR_pos.le hS_pos.le).mp hAS; linarith
      · have hAS : (R - verticalCoord y) ^ 2 = S ^ 2 :=
          (sq_eq_sq₀ hvR_pos.le hS_pos.le).mpr (by linarith)
        linarith
  rw [BoundaryGraphChart.matchesCylinder_iff, frontier_ball x₀ hR.ne']
  exact ⟨Set.ext fun y ↦ ⟨fun ⟨hm, hy⟩ ↦ ⟨hy, (hcyl_iff y hy).1.mp (C.mem_image_toCoord.mp hm)⟩,
      fun ⟨hy, hp⟩ ↦ ⟨C.mem_image_toCoord.mpr ((hcyl_iff y hy).1.mpr hp), hy⟩⟩,
    Set.ext fun y ↦ ⟨fun ⟨hm, hy⟩ ↦ ⟨hy, (hcyl_iff y hy).2.mp (C.mem_image_toCoord.mp hm)⟩,
      fun ⟨hy, hp⟩ ↦ ⟨C.mem_image_toCoord.mpr ((hcyl_iff y hy).2.mpr hp), hy⟩⟩⟩

/-- Positive witness: every open Euclidean ball $B(x_0, R) \subset \mathbb{R}^3$ ($R > 0$) is a
bounded Lipschitz domain. -/
theorem isBoundedLipschitzDomain_ball3 (x₀ : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 < R) :
    IsBoundedLipschitzDomain (ball x₀ R) := by
  obtain ⟨r₀, M, hck⟩ :=
    exists_hasCkHolderBoundary_ball3 (k := 1) (γ := 0) le_rfl le_rfl zero_le_one hR x₀
  exact ⟨isBounded_ball, r₀, M, hck.hasLipschitzBoundary⟩

/-- Raw $(n - 1)$-dimensional Hausdorff surface measure restricted to $\partial\Omega \subseteq
\mathbb{R}^n$. -/
def frontierSurfaceMeasure {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  (μH[(n - 1 : ℕ)] : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier Ω)

/-- Unfolding of `frontierSurfaceMeasure`. -/
theorem frontierSurfaceMeasure_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    frontierSurfaceMeasure Ω =
      (μH[(n - 1 : ℕ)] : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier Ω) := by rfl

/-- Evaluation of `frontierSurfaceMeasure` on a measurable set. -/
@[simp, grind =] theorem frontierSurfaceMeasure_apply {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s) :
    frontierSurfaceMeasure Ω s = μH[(n - 1 : ℕ)] (s ∩ frontier Ω) := Measure.restrict_apply hs

/-- Total mass of `frontierSurfaceMeasure` equals the $(n - 1)$-dimensional Hausdorff measure of
$\partial\Omega$. -/
theorem frontierSurfaceMeasure_univ {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    frontierSurfaceMeasure Ω univ = μH[(n - 1 : ℕ)] (frontier Ω) := by
  rw [frontierSurfaceMeasure_def, Measure.restrict_apply_univ]

private lemma hausdorffMeasure_ball_frontier_patch_lt_top
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)
    (C : BoundaryGraphChart 3)
    (hlip : ∀ a b : EuclideanSpace ℝ (Fin 2), |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hmatch : C.MatchesCylinder r₀ M Ω) :
    μH[(2 : ℕ)] (ball C.center r₀ ∩ frontier Ω) < ⊤ := by
  have hball_lt : μH[(2 : ℕ)] (closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₀) < ⊤ := by
    rw [← Measure.euclideanHausdorffMeasure_lt_top_iff,
      EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2]
    exact measure_closedBall_lt_top
  let Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    fun y' ↦ C.fromCoord (@euclideanSplitJoin 3 y' (C.profile y'))
  have hΦ_lip : LipschitzWith (1 + M.toNNReal) Φ := LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [dist_eq_norm, dist_eq_norm]; dsimp only [Φ]
    rw [BoundaryGraphChart.fromCoord_apply, BoundaryGraphChart.fromCoord_apply,
      add_sub_add_left_eq_sub, ← map_sub, C.rotation.symm.norm_map]
    have hsplit : @euclideanSplitJoin 3 a (C.profile a) - @euclideanSplitJoin 3 b (C.profile b) =
        @euclideanSplitJoin 3 (a - b) (C.profile a - C.profile b) := by ext i; fin_cases i <;> simp
    rw [hsplit]
    have hsq := norm_sq_euclideanSplitJoin (by omega : 0 < 3) (a - b) (C.profile a - C.profile b)
    have hp_sq : (C.profile a - C.profile b) ^ 2 ≤ (M * ‖a - b‖) ^ 2 := by
      rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hlip a b)
    have hle : ‖@euclideanSplitJoin 3 (a - b) (C.profile a - C.profile b)‖ ≤ (1 + M) * ‖a - b‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]; nlinarith [norm_nonneg (a - b)]
    simpa [NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal M hM.le] using hle
  have hsub : ball C.center r₀ ∩ frontier Ω ⊆ Φ '' closedBall 0 r₀ := by
    intro z hz; rw [C.inter_ball_frontier_eq hmatch hr₀ hM.le, mem_ofPred_eq] at hz
    refine ⟨tangentialCoord (C.toCoord z), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      exact (mem_boundaryCylinder.mp
        (C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM.le hz.1)).1.le
    · dsimp only [Φ]
      rw [← hz.2, euclideanSplitJoin_tangentialCoord_verticalCoord (C.toCoord z),
        C.fromCoord_toCoord]
  refine (measure_mono hsub).trans_lt
    ((hΦ_lip.hausdorffMeasure_image_le (Nat.cast_nonneg 2) _).trans_lt ?_)
  rw [ENNReal.rpow_natCast]
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hball_lt

/-- Every bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^3$ has finite two-dimensional
Hausdorff frontier measure $\mathcal{H}^2(\partial\Omega) < \infty$. -/
theorem hausdorffMeasure_frontier_lt_top_of_isBoundedLipschitzDomain
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedLipschitzDomain Ω) :
    μH[(2 : ℕ)] (frontier Ω) < ⊤ := by
  rcases hΩ with ⟨hbdd, r₀, M, _, hr₀, hM, _, hcharts⟩
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  have hK : IsCompact (frontier Ω) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R).of_isClosed_subset isClosed_frontier
      (frontier_subset_closure.trans (closure_minimal hR isClosed_closedBall))
  choose C hC_cent _ hC_lip hC_match using fun x : frontier Ω ↦ hcharts x.1 x.2
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : frontier Ω ↦ ball x.1 r₀)
    (fun _ ↦ isOpen_ball) (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self hr₀⟩)
  have hcov : frontier Ω ⊆ ⋃ x ∈ t, ball (C x).center r₀ ∩ frontier Ω := fun z hz ↦ by
    rcases mem_iUnion₂.mp (ht hz) with ⟨x, hxt, hzb⟩
    rw [← hC_cent x] at hzb; exact mem_iUnion₂.mpr ⟨x, hxt, hzb, hz⟩
  exact (measure_mono hcov).trans_lt ((measure_biUnion_finset_le t _).trans_lt
    (ENNReal.sum_lt_top.mpr fun x _ ↦
      hausdorffMeasure_ball_frontier_patch_lt_top hr₀ hM (C x) (hC_lip x) (hC_match x)))

/-- Any domain $\Omega \subseteq \mathbb{R}^3$ with uniformly Lipschitz boundary and nonempty
frontier satisfies $\mathcal{H}^2(\partial\Omega) > 0$. -/
theorem pos_hausdorffMeasure_frontier_of_hasLipschitzBoundary
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {r₀ M : ℝ} (hL : HasLipschitzBoundary r₀ M Ω)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ frontier Ω) :
    0 < μH[(2 : ℕ)] (frontier Ω) := by
  rcases hL with ⟨_, hr₀, hM, _, hcharts⟩
  obtain ⟨C, _, hC0, hClip, hCmatch⟩ := hcharts x₀ hx₀
  have hpos_b : 0 < μH[(2 : ℕ)] (ball (0 : EuclideanSpace ℝ (Fin 2)) (r₀ / 2)) := by
    rw [pos_iff_ne_zero]; intro h0
    rw [← Measure.euclideanHausdorffMeasure_eq_zero_iff,
      EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2] at h0
    exact (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) (half_pos hr₀)).ne' h0
  let proj : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ tangentialCoord (C.toCoord z)
  have hproj_lip : LipschitzWith 1 proj := LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hrot : C.toCoord a - C.toCoord b = C.rotation (a - b) := by
      rw [BoundaryGraphChart.toCoord_apply, BoundaryGraphChart.toCoord_apply, ← map_sub,
        sub_sub_sub_cancel_right]
    have hsub : proj a - proj b = tangentialCoord (C.rotation (a - b)) := by
      rw [← hrot]; ext i; simp [proj]
    rw [hsub]; exact (norm_tangentialCoord_le _).trans_eq (C.rotation.norm_map _)
  have hball_sub : ball (0 : EuclideanSpace ℝ (Fin 2)) (r₀ / 2) ⊆ proj '' frontier Ω := by
    intro y' hy'; rw [mem_ball_zero_iff] at hy'
    exact ⟨C.fromCoord (@euclideanSplitJoin 3 y' (C.profile y')),
      C.graphPoint_mem_frontier (by omega) hr₀ hM.le hC0 hClip hCmatch
        (hy'.trans (half_lt_self hr₀)), by simp [proj]⟩
  have hle := (measure_mono (μ := μH[(2 : ℕ)]) hball_sub).trans
    (hproj_lip.hausdorffMeasure_image_le (Nat.cast_nonneg 2) (frontier Ω))
  simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at hle
  exact hpos_b.trans_le hle

/-- Every domain $\Omega \subseteq \mathbb{R}^3$ with uniformly Lipschitz boundary has a
$\sigma$-finite frontier surface measure $\sigma_{\partial\Omega}$. -/
theorem sigmaFinite_frontierSurfaceMeasure_of_hasLipschitzBoundary
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {r₀ M : ℝ} (hL : HasLipschitzBoundary r₀ M Ω) :
    SigmaFinite (frontierSurfaceMeasure Ω) := by
  rcases hL with ⟨_, hr₀, hM, _, hcharts⟩
  refine ⟨⟨{
    set := fun N : ℕ ↦ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (N + 1 : ℝ)
    set_mem := fun _ ↦ trivial
    finite := fun N ↦ ?_
    spanning := iUnion_eq_univ_iff.mpr fun x ↦ ⟨⌈‖x‖⌉₊, by
      rw [mem_closedBall_zero_iff]; linarith [Nat.le_ceil ‖x‖]⟩ }⟩⟩
  let K_N : Set (EuclideanSpace ℝ (Fin 3)) :=
    frontier Ω ∩ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (N + 1 : ℝ)
  have hK_cpt : IsCompact K_N :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (N + 1 : ℝ)).of_isClosed_subset
      (isClosed_frontier.inter isClosed_closedBall) inter_subset_right
  choose C hC_cent _ hC_lip hC_match using fun x : K_N ↦ hcharts x.1 x.2.1
  obtain ⟨t, ht⟩ := hK_cpt.elim_finite_subcover (fun x : K_N ↦ ball x.1 r₀)
    (fun _ ↦ isOpen_ball) (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self hr₀⟩)
  have hcov : K_N ⊆ ⋃ x ∈ t, ball (C x).center r₀ ∩ frontier Ω := fun z hz ↦ by
    rcases mem_iUnion₂.mp (ht hz) with ⟨x, hxt, hzb⟩
    rw [← hC_cent x] at hzb; exact mem_iUnion₂.mpr ⟨x, hxt, hzb, hz.1⟩
  rw [frontierSurfaceMeasure_apply Ω isClosed_closedBall.measurableSet, inter_comm]
  exact (measure_mono hcov).trans_lt ((measure_biUnion_finset_le t _).trans_lt
    (ENNReal.sum_lt_top.mpr fun x _ ↦
      hausdorffMeasure_ball_frontier_patch_lt_top hr₀ hM (C x) (hC_lip x) (hC_match x)))

end MeasureTheory

end
