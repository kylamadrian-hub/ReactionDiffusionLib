module

public import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannPartition
public import PaperLib.Analysis.ParabolicEllipticSchauder.ParabolicPullback

/-!
# Spatial $C^{2,\alpha}$ Cutoff Lifting, Cylinder Extensions, and Finite-Overlap Sums

Provides the localized function-space building blocks for the parabolic Neumann right regularizer:
1. `liftSpatialC2` and `mulC2`: lifting time-independent $C^{2,\alpha}$ spatial cutoffs into
   `ParabolicC2HolderSpace` with $\tau$-independent Hölder norm bounds on values, gradients, and
   Hessians.
2. `extendCylByCutoff`, `extInterior0`, and `extBoundaryEven`: extending cylinder Hölder forcing
   functions from $\overline{Q_\tau}$ to global slabs $\mathbb{R}^n \times [0, \tau]$ with even
   reflection in straightened boundary coordinates and an exact partition-of-unity reconstruction
   identity (`partition_ext_sum_eq`).
3. `norm_sum_supported_le`: finite-overlap Hölder norm estimate for sums of boundary-localized
   slab functions whose leading constant `P.overlapPair` is independent of the chart radius $r$.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology Finset TauCeti ParabolicSpaceTime
  ParabolicC2HolderSpace
open scoped ContDiff ENNReal NNReal Gradient InnerProductSpace Laplacian
  BoundedContinuousFunction

namespace TauCeti.PDE

/-! ### Section 1: Spatial $C^{2,\alpha}$ Lifting and Multiplication -/

section SpatialC2Lift

variable {n : ℕ}

private local instance instNormedGrad (n : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := inferInstance
private local instance instNormedSpaceGrad (n : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := inferInstance
private local instance instNormedHess (n : ℕ) :
    NormedAddCommGroup
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  inferInstance
private local instance instNormedSpaceHess (n : ℕ) :
    NormedSpace ℝ
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  inferInstance

theorem norm_traceL_le (n : ℕ) :
    ‖traceL (E := EuclideanSpace ℝ (Fin n)) (F := ℝ)‖ ≤ n := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg n) fun H ↦ ?_
  rw [traceL_apply]
  have hcard :
      (Finset.univ : Finset (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))))).card = n := by
    simp
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖H (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i)
        (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i)‖
      ≤ ∑ _i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))), ‖H‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have he := (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))).norm_eq_one i
        exact (H.le_opNorm₂ _ _).trans_eq (by rw [he]; ring)
    _ = (n : ℝ) * ‖H‖ := by rw [Finset.sum_const, hcard, nsmul_eq_mul]

/-- Lift a bounded spatial $C^{2,\alpha}$ cutoff $\zeta : \mathbb{R}^n \to \mathbb{R}$ with
$|\zeta| \le 1$ to a time-independent element of `ParabolicC2HolderSpace`. -/
def liftSpatialC2 {α : ℝ≥0} {τ : ℝ} (hτ : 0 < τ)
    (ζ : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hcd : ContDiff ℝ 2 ζ) (hζ : ∀ x, |ζ x| ≤ 1)
    (hD1 : ∀ x, ‖fderiv ℝ ζ x‖ ≤ M)
    (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ ζ) x‖ ≤ M)
    (hH2 : ∀ a b,
      ‖fderiv ℝ (fderiv ℝ ζ) a - fderiv ℝ (fderiv ℝ ζ) b‖ ≤ M * ‖a - b‖ ^ (α : ℝ)) :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ :=
  ParabolicC2HolderSpace.mk
    (BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ ↦ ζ p.1.space)
      (hcd.continuous.comp ((continuous_space (E := EuclideanSpace ℝ (Fin n))).comp
        continuous_subtype_val))
      1 fun p ↦ by simpa [Real.norm_eq_abs] using hζ p.1.space)
    (BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ ↦ fderiv ℝ ζ p.1.space)
      ((hcd.continuous_fderiv (by norm_num)).comp
        ((continuous_space (E := EuclideanSpace ℝ (Fin n))).comp continuous_subtype_val))
      M fun p ↦ hD1 p.1.space)
    (liftSpatialHolder (fderiv ℝ (fderiv ℝ ζ)) M ⟨M, hM⟩
      ((hcd.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero)
      hD2
      (holderWith_of_norm_sub_le_rpow fun a b ↦ by rw [dist_eq_norm]; exact hH2 a b))
    0
    (fun t x ↦ by
      have hfun :
          (fun y ↦ BoundedContinuousFunction.ofNormedAddCommGroup
            (fun p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ ↦ ζ p.1.space)
            (hcd.continuous.comp ((continuous_space (E := EuclideanSpace ℝ (Fin n))).comp
              continuous_subtype_val))
            1 (fun p ↦ by simpa [Real.norm_eq_abs] using hζ p.1.space) (slabMk y t)) = ζ := by
        funext y; simp [space_slabMk]
      rw [hfun]
      simpa [space_slabMk] using (hcd.differentiable (by norm_num) x).hasFDerivAt)
    (fun t x ↦ by
      have hfun :
          (fun y ↦ BoundedContinuousFunction.ofNormedAddCommGroup
            (fun p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ ↦ fderiv ℝ ζ p.1.space)
            ((hcd.continuous_fderiv (by norm_num)).comp
              ((continuous_space (E := EuclideanSpace ℝ (Fin n))).comp continuous_subtype_val))
            M (fun p ↦ hD1 p.1.space) (slabMk y t)) = fderiv ℝ ζ := by
        funext y; simp [space_slabMk]
      rw [hfun]
      convert ((hcd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
        using 1
      exact (liftSpatialHolder_apply (α := α) (τ := τ) (fderiv ℝ (fderiv ℝ ζ)) M ⟨M, hM⟩
        ((hcd.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero)
        hD2 (holderWith_of_norm_sub_le_rpow fun a b ↦ by rw [dist_eq_norm]; exact hH2 a b)
        (slabMk x t)).trans (by rw [space_slabMk]))
    (fun x t ↦ by
      have hfun :
          timeExtension hτ.le
            (BoundedContinuousFunction.ofNormedAddCommGroup
              (fun p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ ↦ ζ p.1.space)
              (hcd.continuous.comp ((continuous_space (E := EuclideanSpace ℝ (Fin n))).comp
                continuous_subtype_val))
              1 (fun p ↦ by simpa [Real.norm_eq_abs] using hζ p.1.space)) x =
            fun _ ↦ ζ x := by
        funext s; simp [timeExtension_def, space_slabMk]
      rw [hfun]
      simpa using hasDerivWithinAt_const (t : ℝ) (Icc (0 : ℝ) τ) (ζ x))

@[simp]
theorem liftSpatialC2_apply {α : ℝ≥0} {τ : ℝ} (hτ : 0 < τ)
    (ζ : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hcd : ContDiff ℝ 2 ζ) (hζ : ∀ x, |ζ x| ≤ 1)
    (hD1 : ∀ x, ‖fderiv ℝ ζ x‖ ≤ M) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ ζ) x‖ ≤ M)
    (hH2 : ∀ a b,
      ‖fderiv ℝ (fderiv ℝ ζ) a - fderiv ℝ (fderiv ℝ ζ) b‖ ≤ M * ‖a - b‖ ^ (α : ℝ))
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    liftSpatialC2 hτ ζ M hM hcd hζ hD1 hD2 hH2 p = ζ p.1.space := by
  simp [liftSpatialC2]

@[simp]
theorem spatialFDerivL_liftSpatialC2 {α : ℝ≥0} {τ : ℝ} (hτ : 0 < τ)
    (ζ : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hcd : ContDiff ℝ 2 ζ) (hζ : ∀ x, |ζ x| ≤ 1)
    (hD1 : ∀ x, ‖fderiv ℝ ζ x‖ ≤ M) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ ζ) x‖ ≤ M)
    (hH2 : ∀ a b,
      ‖fderiv ℝ (fderiv ℝ ζ) a - fderiv ℝ (fderiv ℝ ζ) b‖ ≤ M * ‖a - b‖ ^ (α : ℝ))
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    spatialFDerivL (liftSpatialC2 hτ ζ M hM hcd hζ hD1 hD2 hH2) p = fderiv ℝ ζ p.1.space := by
  simp [liftSpatialC2]

@[simp]
theorem timeDerivL_liftSpatialC2 {α : ℝ≥0} {τ : ℝ} (hτ : 0 < τ)
    (ζ : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hcd : ContDiff ℝ 2 ζ) (hζ : ∀ x, |ζ x| ≤ 1)
    (hD1 : ∀ x, ‖fderiv ℝ ζ x‖ ≤ M) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ ζ) x‖ ≤ M)
    (hH2 : ∀ a b,
      ‖fderiv ℝ (fderiv ℝ ζ) a - fderiv ℝ (fderiv ℝ ζ) b‖ ≤ M * ‖a - b‖ ^ (α : ℝ)) :
    timeDerivL (liftSpatialC2 hτ ζ M hM hcd hζ hD1 hD2 hH2) = 0 := by
  simp [liftSpatialC2]

theorem norm_spatialSecondFDerivL_liftSpatialC2_le {α : ℝ≥0} {τ : ℝ} (hτ : 0 < τ)
    (ζ : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hcd : ContDiff ℝ 2 ζ) (hζ : ∀ x, |ζ x| ≤ 1)
    (hD1 : ∀ x, ‖fderiv ℝ ζ x‖ ≤ M) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ ζ) x‖ ≤ M)
    (hH2 : ∀ a b,
      ‖fderiv ℝ (fderiv ℝ ζ) a - fderiv ℝ (fderiv ℝ ζ) b‖ ≤ M * ‖a - b‖ ^ (α : ℝ)) :
    ‖spatialSecondFDerivL (liftSpatialC2 hτ ζ M hM hcd hζ hD1 hD2 hH2)‖ ≤ 2 * M := by
  rw [liftSpatialC2, spatialSecondFDerivL_mk]
  exact (norm_liftSpatialHolder_le _ _ _ hM _ _ _).trans (by
    change M + M ≤ 2 * M; linarith)

theorem norm_liftSpatialC2_le {α : ℝ≥0} {τ : ℝ} (hτ : 0 < τ)
    (ζ : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hcd : ContDiff ℝ 2 ζ) (hζ : ∀ x, |ζ x| ≤ 1)
    (hD1 : ∀ x, ‖fderiv ℝ ζ x‖ ≤ M) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ ζ) x‖ ≤ M)
    (hH2 : ∀ a b,
      ‖fderiv ℝ (fderiv ℝ ζ) a - fderiv ℝ (fderiv ℝ ζ) b‖ ≤ M * ‖a - b‖ ^ (α : ℝ)) :
    ‖liftSpatialC2 hτ ζ M hM hcd hζ hD1 hD2 hH2‖ ≤ 1 + 3 * M := by
  have hval : ‖valueL (liftSpatialC2 hτ ζ M hM hcd hζ hD1 hD2 hH2)‖ ≤ 1 := by
    rw [liftSpatialC2, valueL_mk]
    exact (BoundedContinuousFunction.norm_le zero_le_one).mpr fun p ↦ by
      simpa [Real.norm_eq_abs] using hζ p.1.space
  have hgrad : ‖spatialFDerivL (liftSpatialC2 hτ ζ M hM hcd hζ hD1 hD2 hH2)‖ ≤ M := by
    rw [liftSpatialC2, spatialFDerivL_mk]
    exact (BoundedContinuousFunction.norm_le hM).mpr fun p ↦ by simpa using hD1 p.1.space
  have hhess := norm_spatialSecondFDerivL_liftSpatialC2_le hτ ζ M hM hcd hζ hD1 hD2 hH2
  have htd : ‖timeDerivL (liftSpatialC2 hτ ζ M hM hcd hζ hD1 hD2 hH2)‖ = 0 := by
    rw [timeDerivL_liftSpatialC2, norm_zero]
  rw [ParabolicC2HolderSpace.norm_eq]
  linarith

theorem norm_valueHolderL_liftSpatialC2_le {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {τ : ℝ} (hτ : 0 < τ)
    (ζ : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hcd : ContDiff ℝ 2 ζ) (hζ : ∀ x, |ζ x| ≤ 1)
    (hD1 : ∀ x, ‖fderiv ℝ ζ x‖ ≤ M) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ ζ) x‖ ≤ M)
    (hH2 : ∀ a b,
      ‖fderiv ℝ (fderiv ℝ ζ) a - fderiv ℝ (fderiv ℝ ζ) b‖ ≤ M * ‖a - b‖ ^ (α : ℝ)) :
    ‖valueHolderL hα₁.le (liftSpatialC2 hτ ζ M hM hcd hζ hD1 hD2 hH2)‖ ≤
      1 + 2 * max 1 M := by
  refine (HolderSpace.norm_le_of_norm_le_of_holderWith (M := 1)
    (K := ⟨2 * max 1 M, by positivity⟩) zero_le_one ?_ ?_).trans_eq (by rfl)
  · intro p
    simpa [valueHolderL_apply, liftSpatialC2_apply, Real.norm_eq_abs] using hζ p.1.space
  · refine holderWith_of_norm_sub_le_rpow fun p q ↦ ?_
    simp only [valueHolderL_apply, liftSpatialC2_apply]
    have hsp : ‖p.1.space - q.1.space‖ ≤ dist p q := by
      simpa [Subtype.dist_eq, dist_eq_norm] using dist_space_le p.1 q.1
    have hsp_pow : ‖p.1.space - q.1.space‖ ^ (α : ℝ) ≤ dist p q ^ (α : ℝ) :=
      Real.rpow_le_rpow (norm_nonneg _) hsp α.coe_nonneg
    have hmv : ‖ζ p.1.space - ζ q.1.space‖ ≤ M * ‖p.1.space - q.1.space‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun x _ ↦ hcd.differentiable (by norm_num) x) (fun x _ ↦ hD1 x)
        (mem_univ q.1.space) (mem_univ p.1.space)
    have hlip : ‖ζ p.1.space - ζ q.1.space‖ ≤
        max 1 M * (1 : ℝ)⁻¹ * ‖p.1.space - q.1.space‖ := by
      rw [inv_one, mul_one]
      exact hmv.trans (mul_le_mul_of_nonneg_right (le_max_right 1 M) (norm_nonneg _))
    have hsup : ‖ζ p.1.space - ζ q.1.space‖ ≤ 2 * max 1 M := by
      rw [Real.norm_eq_abs]
      have h1 : |ζ p.1.space - ζ q.1.space| ≤ |ζ p.1.space| + |ζ q.1.space| := abs_sub _ _
      linarith [hζ p.1.space, hζ q.1.space, le_max_left 1 M]
    have hi := rpow_interp_bound (show (0 : ℝ) < (α : ℝ) from hα₀)
      (show (α : ℝ) ≤ 1 from hα₁.le) one_pos (by positivity) (norm_nonneg _) hlip hsup
    rw [inv_one, Real.one_rpow, mul_one] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left hsp_pow (by positivity))

theorem norm_spatialFDerivHolderL_liftSpatialC2_le {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {τ : ℝ} (hτ : 0 < τ)
    (ζ : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hcd : ContDiff ℝ 2 ζ) (hζ : ∀ x, |ζ x| ≤ 1)
    (hD1 : ∀ x, ‖fderiv ℝ ζ x‖ ≤ M) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ ζ) x‖ ≤ M)
    (hH2 : ∀ a b,
      ‖fderiv ℝ (fderiv ℝ ζ) a - fderiv ℝ (fderiv ℝ ζ) b‖ ≤ M * ‖a - b‖ ^ (α : ℝ)) :
    ‖spatialFDerivHolderL hα₁.le (liftSpatialC2 hτ ζ M hM hcd hζ hD1 hD2 hH2)‖ ≤ 3 * M := by
  refine (HolderSpace.norm_le_of_norm_le_of_holderWith (M := M)
    (K := ⟨2 * M, by positivity⟩) hM ?_ ?_).trans_eq (by change M + 2 * M = 3 * M; ring)
  · intro p
    simpa [spatialFDerivHolderL_apply, spatialFDerivL_liftSpatialC2] using hD1 p.1.space
  · refine holderWith_of_norm_sub_le_rpow fun p q ↦ ?_
    simp only [spatialFDerivHolderL_apply, spatialFDerivL_liftSpatialC2]
    have hsp : ‖p.1.space - q.1.space‖ ≤ dist p q := by
      simpa [Subtype.dist_eq, dist_eq_norm] using dist_space_le p.1 q.1
    have hsp_pow : ‖p.1.space - q.1.space‖ ^ (α : ℝ) ≤ dist p q ^ (α : ℝ) :=
      Real.rpow_le_rpow (norm_nonneg _) hsp α.coe_nonneg
    have hmv : ‖fderiv ℝ ζ p.1.space - fderiv ℝ ζ q.1.space‖ ≤ M * ‖p.1.space - q.1.space‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun x _ ↦ (hcd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
        (fun x _ ↦ hD2 x) (mem_univ q.1.space) (mem_univ p.1.space)
    have hlip : ‖fderiv ℝ ζ p.1.space - fderiv ℝ ζ q.1.space‖ ≤
        M * (1 : ℝ)⁻¹ * ‖p.1.space - q.1.space‖ := by
      simpa using hmv
    have hsup : ‖fderiv ℝ ζ p.1.space - fderiv ℝ ζ q.1.space‖ ≤ 2 * M :=
      (norm_sub_le _ _).trans (by linarith [hD1 p.1.space, hD1 q.1.space])
    have hi := rpow_interp_bound (show (0 : ℝ) < (α : ℝ) from hα₀)
      (show (α : ℝ) ≤ 1 from hα₁.le) one_pos hM (norm_nonneg _) hlip hsup
    rw [inv_one, Real.one_rpow, mul_one] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left hsp_pow (by positivity))

/-- Pointwise scalar product in `ParabolicC2HolderSpace`. -/
def mulC2 {α : ℝ≥0} (hα : α ≤ 1) {τ : ℝ} (hτ : 0 < τ)
    (χ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ) :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ :=
  (ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ hα χ u

@[simp]
theorem mulC2_apply {α : ℝ≥0} (hα : α ≤ 1) {τ : ℝ} (hτ : 0 < τ)
    (χ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    mulC2 hα hτ χ u p = χ p * u p := by
  simp [mulC2]

theorem mulC2_sub {α : ℝ≥0} (hα : α ≤ 1) {τ : ℝ} (hτ : 0 < τ)
    (χ u₁ u₂ : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ) :
    mulC2 hα hτ χ (u₁ - u₂) = mulC2 hα hτ χ u₁ - mulC2 hα hτ χ u₂ := by
  ext p
  simp [mulC2]

theorem norm_mulC2_le {α : ℝ≥0} (hα : α ≤ 1) {τ : ℝ} (hτ : 0 < τ)
    (χ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ) :
    ‖mulC2 hα hτ χ u‖ ≤ 1200 * ‖χ‖ * ‖u‖ := by
  have h1 := (ContinuousLinearMap.mul ℝ ℝ).norm_compParabolicC2Holder₂_apply_le hα χ u
  have hmul : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
  have h2 : 1200 * ‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖χ‖ * ‖u‖ ≤ 1200 * 1 * ‖χ‖ * ‖u‖ := by
    gcongr
  have heq : ‖mulC2 hα hτ χ u‖ =
      ‖(ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ hα χ u‖ := by
    rw [ParabolicC2HolderSpace.norm_eq, ParabolicC2HolderSpace.norm_eq]
    rfl
  linarith

theorem norm_mulC2_lower_le {α : ℝ≥0} (hα : α ≤ 1) {τ : ℝ} (hτ : 0 < τ)
    (χ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ) :
    ‖valueHolderL hα (mulC2 hα hτ χ u)‖ + ‖spatialFDerivHolderL hα (mulC2 hα hτ χ u)‖ ≤
      (‖valueHolderL hα χ‖ + ‖spatialFDerivHolderL hα χ‖) *
        (‖valueHolderL hα u‖ + ‖spatialFDerivHolderL hα u‖) := by
  have hval_eq : valueHolderL hα (mulC2 hα hτ χ u) =
      (ContinuousLinearMap.mul ℝ ℝ).compHolder₂ (valueHolderL hα χ) (valueHolderL hα u) := by
    ext p; simp [mulC2]
  have hgrad_eq : spatialFDerivHolderL hα (mulC2 hα hτ χ u) =
      (ContinuousLinearMap.lsmul ℝ ℝ).compHolder₂ (valueHolderL hα χ)
        (spatialFDerivHolderL hα u) +
      (ContinuousLinearMap.lsmul ℝ ℝ).compHolder₂ (valueHolderL hα u)
        (spatialFDerivHolderL hα χ) := by
    ext p w
    simp [mulC2, HolderSpace.add_apply, ContinuousLinearMap.compHolder₂_apply,
      ContinuousLinearMap.lsmul_apply, ContinuousLinearMap.spatialFDerivL_compParabolicC2Holder₂]
    ring
  have hval : ‖valueHolderL hα (mulC2 hα hτ χ u)‖ ≤
      ‖valueHolderL hα χ‖ * ‖valueHolderL hα u‖ := by
    rw [hval_eq]
    have h1 := (ContinuousLinearMap.mul ℝ ℝ).norm_compHolder₂_apply_le
      (valueHolderL hα χ) (valueHolderL hα u)
    have hm := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (norm_nonneg _) hm) (norm_nonneg _))
  have hgrad : ‖spatialFDerivHolderL hα (mulC2 hα hτ χ u)‖ ≤
      ‖valueHolderL hα χ‖ * ‖spatialFDerivHolderL hα u‖ +
        ‖valueHolderL hα u‖ * ‖spatialFDerivHolderL hα χ‖ := by
    rw [hgrad_eq]
    have hl : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_lsmul_le
    have h1 := (ContinuousLinearMap.lsmul ℝ ℝ).norm_compHolder₂_apply_le
      (valueHolderL hα χ) (spatialFDerivHolderL hα u)
    have h2 := (ContinuousLinearMap.lsmul ℝ ℝ).norm_compHolder₂_apply_le
      (valueHolderL hα u) (spatialFDerivHolderL hα χ)
    have h1' : ‖(ContinuousLinearMap.lsmul ℝ ℝ).compHolder₂ (valueHolderL hα χ)
        (spatialFDerivHolderL hα u)‖ ≤ ‖valueHolderL hα χ‖ * ‖spatialFDerivHolderL hα u‖ :=
      h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (norm_nonneg _) hl) (norm_nonneg _))
    have h2' : ‖(ContinuousLinearMap.lsmul ℝ ℝ).compHolder₂ (valueHolderL hα u)
        (spatialFDerivHolderL hα χ)‖ ≤ ‖valueHolderL hα u‖ * ‖spatialFDerivHolderL hα χ‖ :=
      h2.trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (norm_nonneg _) hl) (norm_nonneg _))
    exact (norm_add_le _ _).trans (add_le_add h1' h2')
  have hnn : 0 ≤ ‖spatialFDerivHolderL hα χ‖ * ‖spatialFDerivHolderL hα u‖ := by positivity
  linarith

end SpatialC2Lift

/-! ### Section 2: Cutoff Extension from Cylinder to Slab -/

section CutoffExtension

variable {n : ℕ}

private def extendCylFun {Ω : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ} (hτ : 0 < τ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (η : EuclideanSpace ℝ (Fin n) → ℝ)
    (hsupp : ∀ w, η w ≠ 0 → ψ w ∈ closure Ω)
    (f : closure (parabolicCylinder Ω τ) → ℝ)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) : ℝ :=
  @dite _ (η p.1.space ≠ 0) (Classical.dec _)
    (fun hne ↦ η p.1.space *
      f ⟨ofCoords (ψ p.1.space) p.1.time,
        (mem_closure_parabolicCylinder_iff hτ).mpr
          ⟨by simpa using hsupp _ hne, by simpa using mem_slab.mp p.2⟩⟩)
    (fun _ ↦ 0)

private lemma extendCylFun_eq_of_ne_zero {Ω : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ}
    (hτ : 0 < τ) (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (η : EuclideanSpace ℝ (Fin n) → ℝ) (hsupp : ∀ w, η w ≠ 0 → ψ w ∈ closure Ω)
    (f : closure (parabolicCylinder Ω τ) → ℝ)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) (hne : η p.1.space ≠ 0) :
    extendCylFun hτ ψ η hsupp f p =
      η p.1.space *
        f ⟨ofCoords (ψ p.1.space) p.1.time,
          (mem_closure_parabolicCylinder_iff hτ).mpr
            ⟨by simpa using hsupp _ hne, by simpa using mem_slab.mp p.2⟩⟩ := by
  simp [extendCylFun, hne]

private lemma extendCylFun_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ}
    (hτ : 0 < τ) (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (η : EuclideanSpace ℝ (Fin n) → ℝ) (hsupp : ∀ w, η w ≠ 0 → ψ w ∈ closure Ω)
    (f : closure (parabolicCylinder Ω τ) → ℝ)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) (h0 : η p.1.space = 0) :
    extendCylFun hτ ψ η hsupp f p = 0 := by
  simp [extendCylFun, h0]

private lemma norm_extendCylFun_le {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {τ : ℝ} (hτ : 0 < τ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (η : EuclideanSpace ℝ (Fin n) → ℝ) (hη_abs : ∀ w, |η w| ≤ 1)
    (hsupp : ∀ w, η w ≠ 0 → ψ w ∈ closure Ω) (f : CylHolder α Ω τ)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    ‖extendCylFun hτ ψ η hsupp f p‖ ≤ ‖f‖ := by
  by_cases hne : η p.1.space ≠ 0
  · rw [extendCylFun_eq_of_ne_zero hτ ψ η hsupp f p hne, norm_mul, Real.norm_eq_abs]
    exact (mul_le_mul (hη_abs _) (f.norm_apply_le _) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  · rw [not_not] at hne
    rw [extendCylFun_eq_zero hτ ψ η hsupp f p hne, norm_zero]
    exact norm_nonneg f

private lemma holderWith_extendCylFun {α : ℝ≥0} (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ} (hτ : 0 < τ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {K_ψ : ℝ≥0}
    (hKψ1 : 1 ≤ K_ψ) (hψ_lip : LipschitzWith K_ψ ψ)
    (η : EuclideanSpace ℝ (Fin n) → ℝ) (L_η : ℝ) (hLη : 0 ≤ L_η)
    (hη_abs : ∀ w, |η w| ≤ 1)
    (hη_hold : ∀ w₁ w₂, |η w₁ - η w₂| ≤ L_η * ‖w₁ - w₂‖ ^ (α : ℝ))
    (hsupp : ∀ w, η w ≠ 0 → ψ w ∈ closure Ω) (f : CylHolder α Ω τ) :
    HolderWith ⟨((K_ψ : ℝ) + L_η) * ‖f‖, by positivity⟩ α (extendCylFun hτ ψ η hsupp f) := by
  refine holderWith_of_norm_sub_le_rpow fun p q ↦ ?_
  have hsp : ‖p.1.space - q.1.space‖ ≤ dist p q := by
    simpa [Subtype.dist_eq, dist_eq_norm] using dist_space_le p.1 q.1
  have hsp_pow : ‖p.1.space - q.1.space‖ ^ (α : ℝ) ≤ dist p q ^ (α : ℝ) :=
    Real.rpow_le_rpow (norm_nonneg _) hsp α.coe_nonneg
  have hKψ_pow : (K_ψ : ℝ) ^ (α : ℝ) ≤ (K_ψ : ℝ) := by
    have h1 : (1 : ℝ) ≤ (K_ψ : ℝ) := by exact_mod_cast hKψ1
    have hα1 : (α : ℝ) ≤ 1 := by exact_mod_cast hα₁.le
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1 hα1
  have hη_pq : |η p.1.space - η q.1.space| ≤ L_η * dist p q ^ (α : ℝ) :=
    (hη_hold _ _).trans (mul_le_mul_of_nonneg_left hsp_pow hLη)
  have hα_nn : (0 : ℝ) ≤ (α : ℝ) := α.coe_nonneg
  by_cases hp : η p.1.space ≠ 0 <;> by_cases hq : η q.1.space ≠ 0
  · set p' : closure (parabolicCylinder Ω τ) :=
      ⟨ofCoords (ψ p.1.space) p.1.time,
        (mem_closure_parabolicCylinder_iff hτ).mpr
          ⟨by simpa using hsupp _ hp, by simpa using mem_slab.mp p.2⟩⟩
    set q' : closure (parabolicCylinder Ω τ) :=
      ⟨ofCoords (ψ q.1.space) q.1.time,
        (mem_closure_parabolicCylinder_iff hτ).mpr
          ⟨by simpa using hsupp _ hq, by simpa using mem_slab.mp q.2⟩⟩
    have hdist : dist p' q' ≤ (K_ψ : ℝ) * dist p q := by
      have hlip := lipschitzWith_slabSpaceMap (a := 0) (b := τ) hψ_lip
      have hmax : max K_ψ (1 : ℝ≥0) = K_ψ := max_eq_left hKψ1
      rw [hmax] at hlip
      have hd := hlip.dist_le_mul p q
      obtain ⟨xp, tp, hpeq⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
      obtain ⟨xq, tq, hqeq⟩ : ∃ x t, slabMk x t = q := ⟨_, _, slabMk_space_slabTime q⟩
      subst hpeq hqeq
      rw [slabSpaceMap_slabMk, slabSpaceMap_slabMk] at hd
      have hp' : (p' : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))) =
          (slabMk (ψ xp) tp : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))) :=
        ParabolicSpaceTime.ext (by simp [p', space_slabMk]) (by simp [p', time_slabMk])
      have hq' : (q' : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))) =
          (slabMk (ψ xq) tq : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))) :=
        ParabolicSpaceTime.ext (by simp [q', space_slabMk]) (by simp [q', time_slabMk])
      rw [Subtype.dist_eq, hp', hq']
      exact hd
    have hf_diff : |f p' - f q'| ≤ ‖f‖ * ((K_ψ : ℝ) * dist p q ^ (α : ℝ)) := by
      have hh := f.holderWith p' q'
      rw [edist_dist, edist_dist, Real.dist_eq,
        ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα_nn,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] at hh
      have hreal : |f p' - f q'| ≤ (nnHolderNorm α (f : _ → _) : ℝ) * dist p' q' ^ (α : ℝ) :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
      have hnn_f : (nnHolderNorm α (f : _ → _) : ℝ) ≤ ‖f‖ := by
        simpa only [HolderSpace.coe_toBoundedContinuousFunction] using f.nnHolderNorm_le
      have hdpow : dist p' q' ^ (α : ℝ) ≤ (K_ψ : ℝ) * dist p q ^ (α : ℝ) := by
        calc dist p' q' ^ (α : ℝ)
            ≤ ((K_ψ : ℝ) * dist p q) ^ (α : ℝ) :=
              Real.rpow_le_rpow dist_nonneg hdist hα_nn
          _ = (K_ψ : ℝ) ^ (α : ℝ) * dist p q ^ (α : ℝ) :=
              Real.mul_rpow K_ψ.coe_nonneg dist_nonneg
          _ ≤ (K_ψ : ℝ) * dist p q ^ (α : ℝ) :=
              mul_le_mul_of_nonneg_right hKψ_pow (Real.rpow_nonneg dist_nonneg _)
      exact hreal.trans (mul_le_mul hnn_f hdpow (Real.rpow_nonneg dist_nonneg _) (norm_nonneg f))
    rw [extendCylFun_eq_of_ne_zero hτ ψ η hsupp f p hp,
      extendCylFun_eq_of_ne_zero hτ ψ η hsupp f q hq, Real.norm_eq_abs]
    have hsplit : η p.1.space * f p' - η q.1.space * f q' =
        η p.1.space * (f p' - f q') + (η p.1.space - η q.1.space) * f q' := by ring
    rw [hsplit]
    have hfq : |f q'| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_apply_le q'
    calc |η p.1.space * (f p' - f q') + (η p.1.space - η q.1.space) * f q'|
        ≤ |η p.1.space| * |f p' - f q'| + |η p.1.space - η q.1.space| * |f q'| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ 1 * (‖f‖ * ((K_ψ : ℝ) * dist p q ^ (α : ℝ))) +
          (L_η * dist p q ^ (α : ℝ)) * ‖f‖ :=
          add_le_add
            (mul_le_mul (hη_abs _) hf_diff (abs_nonneg _) zero_le_one)
            (mul_le_mul hη_pq hfq (abs_nonneg _) (by positivity))
      _ = ((K_ψ : ℝ) + L_η) * ‖f‖ * dist p q ^ (α : ℝ) := by ring
  · rw [not_not] at hq
    set p' : closure (parabolicCylinder Ω τ) :=
      ⟨ofCoords (ψ p.1.space) p.1.time,
        (mem_closure_parabolicCylinder_iff hτ).mpr
          ⟨by simpa using hsupp _ hp, by simpa using mem_slab.mp p.2⟩⟩
    rw [extendCylFun_eq_of_ne_zero hτ ψ η hsupp f p hp,
      extendCylFun_eq_zero hτ ψ η hsupp f q hq, sub_zero, Real.norm_eq_abs, abs_mul]
    have hfp : |f p'| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_apply_le p'
    have hηp : |η p.1.space| ≤ L_η * dist p q ^ (α : ℝ) := by simpa [hq] using hη_pq
    calc |η p.1.space| * |f p'|
        ≤ (L_η * dist p q ^ (α : ℝ)) * ‖f‖ :=
          mul_le_mul hηp hfp (abs_nonneg _) (by positivity)
      _ ≤ ((K_ψ : ℝ) + L_η) * ‖f‖ * dist p q ^ (α : ℝ) := by
          have : 0 ≤ (K_ψ : ℝ) * ‖f‖ * dist p q ^ (α : ℝ) := by positivity
          linarith
  · rw [not_not] at hp
    set q' : closure (parabolicCylinder Ω τ) :=
      ⟨ofCoords (ψ q.1.space) q.1.time,
        (mem_closure_parabolicCylinder_iff hτ).mpr
          ⟨by simpa using hsupp _ hq, by simpa using mem_slab.mp q.2⟩⟩
    rw [extendCylFun_eq_zero hτ ψ η hsupp f p hp,
      extendCylFun_eq_of_ne_zero hτ ψ η hsupp f q hq, zero_sub, norm_neg, Real.norm_eq_abs,
      abs_mul]
    have hfq : |f q'| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_apply_le q'
    have hηq : |η q.1.space| ≤ L_η * dist p q ^ (α : ℝ) := by simpa [hp, abs_neg] using hη_pq
    calc |η q.1.space| * |f q'|
        ≤ (L_η * dist p q ^ (α : ℝ)) * ‖f‖ :=
          mul_le_mul hηq hfq (abs_nonneg _) (by positivity)
      _ ≤ ((K_ψ : ℝ) + L_η) * ‖f‖ * dist p q ^ (α : ℝ) := by
          have : 0 ≤ (K_ψ : ℝ) * ‖f‖ * dist p q ^ (α : ℝ) := by positivity
          linarith
  · rw [not_not] at hp hq
    rw [extendCylFun_eq_zero hτ ψ η hsupp f p hp,
      extendCylFun_eq_zero hτ ψ η hsupp f q hq, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (add_nonneg K_ψ.coe_nonneg hLη) (norm_nonneg f))
      (Real.rpow_nonneg dist_nonneg _)

/-- Extend a cylinder Hölder function `f` to the global slab `slab 0 τ` by pulling back along
a Lipschitz map `ψ` and multiplying by a Hölder cutoff `η` supported in `ψ⁻¹(closure Ω)`. -/
def extendCylByCutoff {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ} (hτ : 0 < τ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {K_ψ : ℝ≥0}
    (hKψ1 : 1 ≤ K_ψ) (hψ_lip : LipschitzWith K_ψ ψ)
    (η : EuclideanSpace ℝ (Fin n) → ℝ) (L_η : ℝ) (hLη : 0 ≤ L_η)
    (hη_abs : ∀ w, |η w| ≤ 1)
    (hη_hold : ∀ w₁ w₂, |η w₁ - η w₂| ≤ L_η * ‖w₁ - w₂‖ ^ (α : ℝ))
    (hsupp : ∀ w, η w ≠ 0 → ψ w ∈ closure Ω) (f : CylHolder α Ω τ) :
    HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
  let hK := holderWith_extendCylFun hα₁ hτ ψ hKψ1 hψ_lip η L_η hLη hη_abs hη_hold hsupp f
  HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup (extendCylFun hτ ψ η hsupp f)
      (hK.continuous hα₀) ‖f‖ (norm_extendCylFun_le hτ ψ η hη_abs hsupp f))
    hK.memHolder

private lemma extendCylByCutoff_apply_eq {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ} (hτ : 0 < τ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {K_ψ : ℝ≥0}
    (hKψ1 : 1 ≤ K_ψ) (hψ_lip : LipschitzWith K_ψ ψ)
    (η : EuclideanSpace ℝ (Fin n) → ℝ) (L_η : ℝ) (hLη : 0 ≤ L_η)
    (hη_abs : ∀ w, |η w| ≤ 1)
    (hη_hold : ∀ w₁ w₂, |η w₁ - η w₂| ≤ L_η * ‖w₁ - w₂‖ ^ (α : ℝ))
    (hsupp : ∀ w, η w ≠ 0 → ψ w ∈ closure Ω) (f : CylHolder α Ω τ)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    extendCylByCutoff hα₀ hα₁ hτ ψ hKψ1 hψ_lip η L_η hLη hη_abs hη_hold hsupp f p =
      extendCylFun hτ ψ η hsupp f p := by
  rw [extendCylByCutoff]
  exact (HolderSpace.ofBoundedContinuousFunction_apply _ _ p).trans rfl

theorem extendCylByCutoff_apply_of_ne_zero {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ} (hτ : 0 < τ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {K_ψ : ℝ≥0}
    (hKψ1 : 1 ≤ K_ψ) (hψ_lip : LipschitzWith K_ψ ψ)
    (η : EuclideanSpace ℝ (Fin n) → ℝ) (L_η : ℝ) (hLη : 0 ≤ L_η)
    (hη_abs : ∀ w, |η w| ≤ 1)
    (hη_hold : ∀ w₁ w₂, |η w₁ - η w₂| ≤ L_η * ‖w₁ - w₂‖ ^ (α : ℝ))
    (hsupp : ∀ w, η w ≠ 0 → ψ w ∈ closure Ω) (f : CylHolder α Ω τ)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) (hne : η p.1.space ≠ 0) :
    extendCylByCutoff hα₀ hα₁ hτ ψ hKψ1 hψ_lip η L_η hLη hη_abs hη_hold hsupp f p =
      η p.1.space *
        f ⟨ofCoords (ψ p.1.space) p.1.time,
          (mem_closure_parabolicCylinder_iff hτ).mpr
            ⟨by simpa using hsupp _ hne, by simpa using mem_slab.mp p.2⟩⟩ := by
  rw [extendCylByCutoff_apply_eq]
  exact extendCylFun_eq_of_ne_zero hτ ψ η hsupp f p hne

theorem extendCylByCutoff_apply_of_eq_zero {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ} (hτ : 0 < τ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {K_ψ : ℝ≥0}
    (hKψ1 : 1 ≤ K_ψ) (hψ_lip : LipschitzWith K_ψ ψ)
    (η : EuclideanSpace ℝ (Fin n) → ℝ) (L_η : ℝ) (hLη : 0 ≤ L_η)
    (hη_abs : ∀ w, |η w| ≤ 1)
    (hη_hold : ∀ w₁ w₂, |η w₁ - η w₂| ≤ L_η * ‖w₁ - w₂‖ ^ (α : ℝ))
    (hsupp : ∀ w, η w ≠ 0 → ψ w ∈ closure Ω) (f : CylHolder α Ω τ)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) (h0 : η p.1.space = 0) :
    extendCylByCutoff hα₀ hα₁ hτ ψ hKψ1 hψ_lip η L_η hLη hη_abs hη_hold hsupp f p = 0 := by
  rw [extendCylByCutoff_apply_eq]
  exact extendCylFun_eq_zero hτ ψ η hsupp f p h0

theorem extendCylByCutoff_sub {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ} (hτ : 0 < τ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {K_ψ : ℝ≥0}
    (hKψ1 : 1 ≤ K_ψ) (hψ_lip : LipschitzWith K_ψ ψ)
    (η : EuclideanSpace ℝ (Fin n) → ℝ) (L_η : ℝ) (hLη : 0 ≤ L_η)
    (hη_abs : ∀ w, |η w| ≤ 1)
    (hη_hold : ∀ w₁ w₂, |η w₁ - η w₂| ≤ L_η * ‖w₁ - w₂‖ ^ (α : ℝ))
    (hsupp : ∀ w, η w ≠ 0 → ψ w ∈ closure Ω) (f₁ f₂ : CylHolder α Ω τ) :
    extendCylByCutoff hα₀ hα₁ hτ ψ hKψ1 hψ_lip η L_η hLη hη_abs hη_hold hsupp (f₁ - f₂) =
      extendCylByCutoff hα₀ hα₁ hτ ψ hKψ1 hψ_lip η L_η hLη hη_abs hη_hold hsupp f₁ -
      extendCylByCutoff hα₀ hα₁ hτ ψ hKψ1 hψ_lip η L_η hLη hη_abs hη_hold hsupp f₂ := by
  ext p
  rw [HolderSpace.sub_apply]
  by_cases hne : η p.1.space ≠ 0
  · simp only [extendCylByCutoff_apply_of_ne_zero hα₀ hα₁ hτ ψ hKψ1 hψ_lip η L_η hLη hη_abs
      hη_hold hsupp _ p hne, HolderSpace.sub_apply]
    ring
  · rw [not_not] at hne
    simp only [extendCylByCutoff_apply_of_eq_zero hα₀ hα₁ hτ ψ hKψ1 hψ_lip η L_η hLη hη_abs
      hη_hold hsupp _ p hne, sub_self]

theorem norm_extendCylByCutoff_le {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ} (hτ : 0 < τ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {K_ψ : ℝ≥0}
    (hKψ1 : 1 ≤ K_ψ) (hψ_lip : LipschitzWith K_ψ ψ)
    (η : EuclideanSpace ℝ (Fin n) → ℝ) (L_η : ℝ) (hLη : 0 ≤ L_η)
    (hη_abs : ∀ w, |η w| ≤ 1)
    (hη_hold : ∀ w₁ w₂, |η w₁ - η w₂| ≤ L_η * ‖w₁ - w₂‖ ^ (α : ℝ))
    (hsupp : ∀ w, η w ≠ 0 → ψ w ∈ closure Ω) (f : CylHolder α Ω τ) :
    ‖extendCylByCutoff hα₀ hα₁ hτ ψ hKψ1 hψ_lip η L_η hLη hη_abs hη_hold hsupp f‖ ≤
      (1 + (K_ψ : ℝ) + L_η) * ‖f‖ := by
  have hcoe :
      (extendCylByCutoff hα₀ hα₁ hτ ψ hKψ1 hψ_lip η L_η hLη hη_abs hη_hold hsupp f : _ → _) =
        extendCylFun hτ ψ η hsupp f :=
    funext fun p ↦ extendCylByCutoff_apply_eq ..
  refine (HolderSpace.norm_le_of_norm_le_of_holderWith (M := ‖f‖)
    (K := ⟨((K_ψ : ℝ) + L_η) * ‖f‖, by positivity⟩) (norm_nonneg f) ?_ ?_).trans_eq
    (by change ‖f‖ + ((K_ψ : ℝ) + L_η) * ‖f‖ = _; ring)
  · intro p
    rw [extendCylByCutoff_apply_eq]
    exact norm_extendCylFun_le hτ ψ η hη_abs hsupp f p
  · rw [hcoe]
    exact holderWith_extendCylFun hα₁ hτ ψ hKψ1 hψ_lip η L_η hLη hη_abs hη_hold hsupp f

/-- Interior partition extension `η₀ · f` to the full slab. -/
def extInterior0 {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (P : NeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    {τ : ℝ} (hτ : 0 < τ) (f : CylHolder α D.interiorSet τ) :
    HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
  extendCylByCutoff hα₀ hα₁ hτ id le_rfl LipschitzWith.id P.eta0 P.eta0HolderConst
    P.eta0HolderConst_nonneg
    (fun w ↦ abs_le.mpr ⟨by linarith [P.eta0_nonneg w], P.eta0_le_one w⟩)
    P.hold_eta0
    (fun w hne ↦ subset_closure (P.tsupport_eta0_subset (subset_tsupport _ hne)))
    f

theorem extInterior0_apply_cyl {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (P : NeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    {τ : ℝ} (hτ : 0 < τ) (f : CylHolder α D.interiorSet τ)
    (p : closure (parabolicCylinder D.interiorSet τ)) :
    extInterior0 hα₀ hα₁ P hτ f (cylToSlab hτ p) = P.eta0 p.1.space * f p := by
  by_cases hne : P.eta0 p.1.space ≠ 0
  · have hne' : P.eta0 (cylToSlab hτ p).1.space ≠ 0 := by simpa [coe_cylToSlab] using hne
    rw [extInterior0, extendCylByCutoff_apply_of_ne_zero (hne := hne')]
    simp only [coe_cylToSlab, id_eq]
    congr 2
    ext <;> simp
  · rw [not_not] at hne
    have h0' : P.eta0 (cylToSlab hτ p).1.space = 0 := by simpa [coe_cylToSlab] using hne
    rw [extInterior0, extendCylByCutoff_apply_of_eq_zero (h0 := h0'), hne, zero_mul]

theorem extInterior0_sub {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (P : NeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    {τ : ℝ} (hτ : 0 < τ) (f₁ f₂ : CylHolder α D.interiorSet τ) :
    extInterior0 hα₀ hα₁ P hτ (f₁ - f₂) =
      extInterior0 hα₀ hα₁ P hτ f₁ - extInterior0 hα₀ hα₁ P hτ f₂ :=
  extendCylByCutoff_sub ..

theorem norm_extInterior0_le {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (P : NeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    {τ : ℝ} (hτ : 0 < τ) (f : CylHolder α D.interiorSet τ) :
    ‖extInterior0 hα₀ hα₁ P hτ f‖ ≤ (2 + P.eta0HolderConst) * ‖f‖ :=
  (norm_extendCylByCutoff_le ..).trans_eq (by norm_num)

private lemma lipschitzWith_chart_comp_evenReflect (hn : 0 < n)
    {δ : ℝ} {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv : ℝ}
    {z₀ : EuclideanSpace ℝ (Fin n)}
    (Φ : StraightenedBoundaryChart δ D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀) :
    LipschitzWith 2 (fun w ↦ Φ.toFun (pnsEvenRefl hn w)) := by
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have h1 := Φ.lip_toFun (pnsEvenRefl hn w₁) (pnsEvenRefl hn w₂)
  have h2 : ‖pnsEvenRefl hn w₁ - pnsEvenRefl hn w₂‖ ≤ ‖w₁ - w₂‖ := by
    simpa [dist_eq_norm] using (lipschitzWith_evenReflect hn).dist_le_mul w₁ w₂
  change ‖Φ.toFun (pnsEvenRefl hn w₁) - Φ.toFun (pnsEvenRefl hn w₂)‖ ≤ (2 : ℝ) * ‖w₁ - w₂‖
  linarith [norm_nonneg (pnsEvenRefl hn w₁ - pnsEvenRefl hn w₂)]

private lemma hold_eta_comp_chart_evenReflect (hn : 0 < n) {α : ℝ≥0} (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ} (hr : 0 < r)
    (P : NeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r) (j : Fin n → ℤ)
    (w₁ w₂ : EuclideanSpace ℝ (Fin n)) :
    |P.eta j ((P.chart j).toFun (pnsEvenRefl hn w₁)) -
      P.eta j ((P.chart j).toFun (pnsEvenRefl hn w₂))| ≤
      (2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ)) * ‖w₁ - w₂‖ ^ (α : ℝ) := by
  have h1 := P.hold_eta j ((P.chart j).toFun (pnsEvenRefl hn w₁))
    ((P.chart j).toFun (pnsEvenRefl hn w₂))
  have hlip : ‖(P.chart j).toFun (pnsEvenRefl hn w₁) -
      (P.chart j).toFun (pnsEvenRefl hn w₂)‖ ≤ 2 * ‖w₁ - w₂‖ := by
    simpa [dist_eq_norm] using
      (lipschitzWith_chart_comp_evenReflect hn (P.chart j)).dist_le_mul w₁ w₂
  have h2pow : (2 : ℝ) ^ (α : ℝ) ≤ 2 := by
    simpa [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (show (α : ℝ) ≤ 1 from hα₁.le)
  have hrpow : ‖(P.chart j).toFun (pnsEvenRefl hn w₁) -
      (P.chart j).toFun (pnsEvenRefl hn w₂)‖ ^ (α : ℝ) ≤ 2 * ‖w₁ - w₂‖ ^ (α : ℝ) := by
    calc _ ≤ (2 * ‖w₁ - w₂‖) ^ (α : ℝ) := Real.rpow_le_rpow (norm_nonneg _) hlip α.coe_nonneg
      _ = (2 : ℝ) ^ (α : ℝ) * ‖w₁ - w₂‖ ^ (α : ℝ) :=
          Real.mul_rpow (by norm_num) (norm_nonneg _)
      _ ≤ 2 * ‖w₁ - w₂‖ ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg (norm_nonneg _) _)
  have hnn : 0 ≤ P.etaHolderConst * r⁻¹ ^ (α : ℝ) :=
    mul_nonneg P.etaHolderConst_nonneg (Real.rpow_nonneg (inv_nonneg.mpr hr.le) _)
  exact h1.trans ((mul_le_mul_of_nonneg_left hrpow hnn).trans_eq (by ring))

private lemma chart_evenReflect_mem_closure (hn : 0 < n) {α : ℝ≥0}
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ} (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : NeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r) {j : Fin n → ℤ}
    (hj : j ∈ P.bdryIdx) (w : EuclideanSpace ℝ (Fin n))
    (hne : P.eta j ((P.chart j).toFun (pnsEvenRefl hn w)) ≠ 0) :
    (P.chart j).toFun (pnsEvenRefl hn w) ∈ closure D.interiorSet := by
  have hts : (P.chart j).toFun (pnsEvenRefl hn w) ∈ tsupport (P.eta j) :=
    subset_tsupport _ hne
  have hnorm : ‖pnsEvenRefl hn w‖ ≤ r / 2 := by
    simpa only [(P.chart j).left_inv] using P.tsupport_eta_inv_subset j hj _ hts
  exact ((P.chart j).mem_closure_iff (pnsEvenRefl hn w) (by linarith)).mpr
    (verticalCoord_evenReflect_nonneg hn w)

/-- Even-reflected boundary partition extension in the straightened coordinates of chart `j`. -/
def extBoundaryEven (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ} (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : NeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r) {j : Fin n → ℤ}
    (hj : j ∈ P.bdryIdx) {τ : ℝ} (hτ : 0 < τ) (f : CylHolder α D.interiorSet τ) :
    HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
  extendCylByCutoff hα₀ hα₁ hτ
    (fun w ↦ (P.chart j).toFun (pnsEvenRefl hn w)) (K_ψ := 2) (by norm_num)
    (lipschitzWith_chart_comp_evenReflect hn (P.chart j))
    (fun w ↦ P.eta j ((P.chart j).toFun (pnsEvenRefl hn w)))
    (2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ))
    (mul_nonneg (mul_nonneg (by norm_num) P.etaHolderConst_nonneg)
      (Real.rpow_nonneg (inv_nonneg.mpr hr.le) _))
    (fun w ↦ abs_le.mpr ⟨by linarith [P.eta_nonneg j ((P.chart j).toFun (pnsEvenRefl hn w))],
      P.eta_le_one j _⟩)
    (hold_eta_comp_chart_evenReflect hn hα₁ hr P j)
    (chart_evenReflect_mem_closure hn hr h4r P hj)
    f

theorem extBoundaryEven_verticalReflect (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ} (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : NeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r) {j : Fin n → ℤ}
    (hj : j ∈ P.bdryIdx) {τ : ℝ} (hτ : 0 < τ) (f : CylHolder α D.interiorSet τ)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    extBoundaryEven hn hα₀ hα₁ hr h4r P hj hτ f (slabSpaceMap (verticalReflect hn) p) =
      extBoundaryEven hn hα₀ hα₁ hr h4r P hj hτ f p := by
  obtain ⟨w, t, rfl⟩ : ∃ w t, slabMk w t = p := ⟨_, _, slabMk_space_slabTime p⟩
  rw [slabSpaceMap_slabMk]
  by_cases hne : P.eta j ((P.chart j).toFun (pnsEvenRefl hn w)) ≠ 0
  · have hne1 : P.eta j ((P.chart j).toFun (pnsEvenRefl hn
        (slabMk (verticalReflect hn w) t).1.space)) ≠ 0 := by
      simpa [space_slabMk, evenReflect_verticalReflect] using hne
    have hne2 : P.eta j ((P.chart j).toFun (pnsEvenRefl hn (slabMk w t).1.space)) ≠ 0 := by
      simpa [space_slabMk] using hne
    rw [extBoundaryEven, extendCylByCutoff_apply_of_ne_zero (hne := hne1),
      extendCylByCutoff_apply_of_ne_zero (hne := hne2)]
    simp only [space_slabMk, time_slabMk, evenReflect_verticalReflect]
  · rw [not_not] at hne
    have h01 : P.eta j ((P.chart j).toFun (pnsEvenRefl hn
        (slabMk (verticalReflect hn w) t).1.space)) = 0 := by
      simpa [space_slabMk, evenReflect_verticalReflect] using hne
    have h02 : P.eta j ((P.chart j).toFun (pnsEvenRefl hn (slabMk w t).1.space)) = 0 := by
      simpa [space_slabMk] using hne
    rw [extBoundaryEven, extendCylByCutoff_apply_of_eq_zero (h0 := h01),
      extendCylByCutoff_apply_of_eq_zero (h0 := h02)]

theorem extBoundaryEven_pullback_apply (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ} (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : NeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r) {j : Fin n → ℤ}
    (hj : j ∈ P.bdryIdx) {τ : ℝ} (hτ : 0 < τ) (f : CylHolder α D.interiorSet τ)
    (p : closure (parabolicCylinder D.interiorSet τ)) :
    extBoundaryEven hn hα₀ hα₁ hr h4r P hj hτ f
        (slabSpaceMap (P.chart j).invFun (cylToSlab hτ p)) =
      P.eta j p.1.space * f p := by
  set x := p.1.space
  set w := (P.chart j).invFun x
  set t := slabTime (cylToSlab hτ p)
  have hmk : cylToSlab hτ p = slabMk x t := by
    simpa only [coe_cylToSlab, x, t] using (slabMk_space_slabTime (cylToSlab hτ p)).symm
  rw [hmk, slabSpaceMap_slabMk]
  have hx_cl : x ∈ closure D.interiorSet := ((mem_closure_parabolicCylinder_iff hτ).mp p.2).1
  by_cases hne : P.eta j ((P.chart j).toFun (pnsEvenRefl hn w)) ≠ 0
  · have hts : (P.chart j).toFun (pnsEvenRefl hn w) ∈ tsupport (P.eta j) :=
      subset_tsupport _ hne
    have hnorm_ev : ‖pnsEvenRefl hn w‖ ≤ r / 2 := by
      simpa only [(P.chart j).left_inv] using P.tsupport_eta_inv_subset j hj _ hts
    have hnorm_w : ‖w‖ < ρ₁ := by
      rw [← norm_evenReflect hn w]; linarith
    have hvw : 0 ≤ verticalCoord w :=
      ((P.chart j).mem_closure_iff w hnorm_w).mp (by rwa [(P.chart j).right_inv])
    have hev : pnsEvenRefl hn w = w := evenReflect_of_verticalCoord_nonneg hn hvw
    have hne' : P.eta j ((P.chart j).toFun (pnsEvenRefl hn (slabMk w t).1.space)) ≠ 0 := by
      simpa [space_slabMk] using hne
    rw [extBoundaryEven, extendCylByCutoff_apply_of_ne_zero (hne := hne')]
    have hfx : (P.chart j).toFun (pnsEvenRefl hn (slabMk w t).1.space) = p.1.space := by
      rw [space_slabMk, hev, (P.chart j).right_inv]
    refine congrArg₂ (· * ·) (congrArg (P.eta j) hfx)
      (congrArg f (Subtype.ext (ParabolicSpaceTime.ext ?_ ?_)))
    · rw [space_ofCoords, hfx]
    · rw [time_ofCoords, time_slabMk, ← time_slabMk x t, ← hmk, coe_cylToSlab]
  · rw [not_not] at hne
    have h0' : P.eta j ((P.chart j).toFun (pnsEvenRefl hn (slabMk w t).1.space)) = 0 := by
      simpa [space_slabMk] using hne
    have hηx : P.eta j x = 0 := by
      by_contra hx_ne
      have hts : x ∈ tsupport (P.eta j) := subset_tsupport _ hx_ne
      have hnorm_w : ‖w‖ ≤ r / 2 := P.tsupport_eta_inv_subset j hj x hts
      have hvw : 0 ≤ verticalCoord w :=
        ((P.chart j).mem_closure_iff w (by linarith)).mp (by rwa [(P.chart j).right_inv])
      have hev : pnsEvenRefl hn w = w := evenReflect_of_verticalCoord_nonneg hn hvw
      rw [hev, (P.chart j).right_inv] at hne
      exact hx_ne hne
    rw [extBoundaryEven, extendCylByCutoff_apply_of_eq_zero (h0 := h0'), hηx, zero_mul]

theorem extBoundaryEven_sub (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ} (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : NeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r) {j : Fin n → ℤ}
    (hj : j ∈ P.bdryIdx) {τ : ℝ} (hτ : 0 < τ) (f₁ f₂ : CylHolder α D.interiorSet τ) :
    extBoundaryEven hn hα₀ hα₁ hr h4r P hj hτ (f₁ - f₂) =
      extBoundaryEven hn hα₀ hα₁ hr h4r P hj hτ f₁ -
      extBoundaryEven hn hα₀ hα₁ hr h4r P hj hτ f₂ :=
  extendCylByCutoff_sub ..

theorem norm_extBoundaryEven_le (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ} (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : NeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r) {j : Fin n → ℤ}
    (hj : j ∈ P.bdryIdx) {τ : ℝ} (hτ : 0 < τ) (f : CylHolder α D.interiorSet τ) :
    ‖extBoundaryEven hn hα₀ hα₁ hr h4r P hj hτ f‖ ≤
      (3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ)) * ‖f‖ :=
  (norm_extendCylByCutoff_le ..).trans_eq (by norm_num)

theorem partition_ext_sum_eq (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ} (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : NeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    {τ : ℝ} (hτ : 0 < τ) (f : CylHolder α D.interiorSet τ)
    (p : closure (parabolicCylinder D.interiorSet τ)) :
    P.zeta0 p.1.space * extInterior0 hα₀ hα₁ P hτ f (cylToSlab hτ p) +
      ∑ j ∈ P.bdryIdx,
        P.zeta j p.1.space *
          (if hj : j ∈ P.bdryIdx then
            extBoundaryEven hn hα₀ hα₁ hr h4r P hj hτ f
              (slabSpaceMap (P.chart j).invFun (cylToSlab hτ p))
          else 0) = f p := by
  have h0 : P.zeta0 p.1.space * extInterior0 hα₀ hα₁ P hτ f (cylToSlab hτ p) =
      P.eta0 p.1.space * f p := by
    rw [extInterior0_apply_cyl]
    by_cases hne : P.eta0 p.1.space ≠ 0
    · rw [P.zeta0_eq_one_on_tsupport _ (subset_tsupport _ hne), one_mul]
    · rw [not_not] at hne; rw [hne, zero_mul, mul_zero]
  have hsum : ∑ j ∈ P.bdryIdx,
      P.zeta j p.1.space *
        (if hj : j ∈ P.bdryIdx then
          extBoundaryEven hn hα₀ hα₁ hr h4r P hj hτ f
            (slabSpaceMap (P.chart j).invFun (cylToSlab hτ p))
        else 0) = ∑ j ∈ P.bdryIdx, P.eta j p.1.space * f p := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [hj, ↓reduceDIte]
    rw [extBoundaryEven_pullback_apply]
    by_cases hne : P.eta j p.1.space ≠ 0
    · rw [P.zeta_eq_one_on_tsupport j hj _ (subset_tsupport _ hne), one_mul]
    · rw [not_not] at hne; rw [hne, zero_mul, mul_zero]
  rw [h0, hsum, ← Finset.sum_mul, ← add_mul,
    P.sum_eta_eq_one p.1.space ((mem_closure_parabolicCylinder_iff hτ).mp p.2).1, one_mul]

end CutoffExtension

/-! ### Section 3: Finite-Overlap Hölder Sum Bound -/

section FiniteOverlapSum

variable {n : ℕ}

/-- Finite-overlap Hölder norm estimate for a sum of boundary terms supported in
`tsupport (P.zeta j)`. The leading Hölder factor `P.overlapPair` is independent of `r`. -/
theorem norm_sum_supported_le {α : ℝ≥0}
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ} (hr : 0 < r)
    (P : NeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    {τ : ℝ}
    (g : (Fin n → ℤ) → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hsupp : ∀ j ∈ P.bdryIdx, ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ,
      p.1.space ∉ tsupport (P.zeta j) → g j p = 0)
    {M_H M_sup : ℝ} (hMH : 0 ≤ M_H) (hMsup : 0 ≤ M_sup)
    (hnorm : ∀ j ∈ P.bdryIdx, ‖g j‖ ≤ M_H)
    (hbcf : ∀ j ∈ P.bdryIdx, ‖(g j).toBoundedContinuousFunction‖ ≤ M_sup) :
    ‖∑ j ∈ P.bdryIdx, g j‖ ≤
      (P.overlapPair : ℝ) * M_H +
        (P.overlapPair : ℝ) * (1 + 2 * r⁻¹ ^ (α : ℝ)) * M_sup := by
  set Ssum : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
    ∑ j ∈ P.bdryIdx, g j
  have hpt : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ,
      ‖Ssum p‖ ≤ (P.overlapPair : ℝ) * M_sup := by
    intro p
    obtain ⟨S, hSsub, hScard, hScov⟩ := P.overlap_pair p.1.space p.1.space (by simp [hr.le])
    rw [show Ssum p = ∑ j ∈ P.bdryIdx, g j p from HolderSpace.sum_apply P.bdryIdx g p]
    have hred : ∑ j ∈ P.bdryIdx, g j p = ∑ j ∈ S, g j p := by
      refine (Finset.sum_subset hSsub fun j hj hjS ↦ ?_).symm
      exact hsupp j hj p fun hts ↦ hjS (hScov j hj (Or.inl hts))
    rw [hred]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ S, ‖g j p‖
        ≤ ∑ _j ∈ S, M_sup := Finset.sum_le_sum fun j hj ↦ by
          have hle := (g j).toBoundedContinuousFunction.norm_coe_le_norm p
          rw [HolderSpace.coe_toBoundedContinuousFunction] at hle
          exact hle.trans (hbcf j (hSsub hj))
      _ = (S.card : ℝ) * M_sup := by simp
      _ ≤ (P.overlapPair : ℝ) * M_sup :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hScard) hMsup
  have hhold : HolderWith
      ⟨(P.overlapPair : ℝ) * M_H +
        2 * (P.overlapPair : ℝ) * r⁻¹ ^ (α : ℝ) * M_sup, by positivity⟩ α (Ssum : _ → _) := by
    refine holderWith_of_norm_sub_le_rpow fun p q ↦ ?_
    rcases le_or_gt (dist p q) r with hle | hgt
    · have hsp0 : ‖p.1.space - q.1.space‖ ≤ dist p q := by
        simpa [Subtype.dist_eq, dist_eq_norm] using dist_space_le p.1 q.1
      have hsp : ‖p.1.space - q.1.space‖ ≤ r := hsp0.trans hle
      obtain ⟨S, hSsub, hScard, hScov⟩ := P.overlap_pair p.1.space q.1.space hsp
      rw [show Ssum p = ∑ j ∈ P.bdryIdx, g j p from HolderSpace.sum_apply P.bdryIdx g p,
        show Ssum q = ∑ j ∈ P.bdryIdx, g j q from HolderSpace.sum_apply P.bdryIdx g q,
        ← Finset.sum_sub_distrib]
      have hred : ∑ j ∈ P.bdryIdx, (g j p - g j q) = ∑ j ∈ S, (g j p - g j q) := by
        refine (Finset.sum_subset hSsub fun j hj hjS ↦ ?_).symm
        rw [hsupp j hj p fun hts ↦ hjS (hScov j hj (Or.inl hts)),
          hsupp j hj q fun hts ↦ hjS (hScov j hj (Or.inr hts)), sub_self]
      rw [hred]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ j ∈ S, ‖g j p - g j q‖ ≤ M_H * dist p q ^ (α : ℝ) := fun j hj ↦ by
        have hh := (g j).holderWith p q
        rw [edist_dist, edist_dist, dist_eq_norm,
          ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
          ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] at hh
        have hreal : ‖g j p - g j q‖ ≤
            (nnHolderNorm α (g j : _ → _) : ℝ) * dist p q ^ (α : ℝ) :=
          (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
        have hnn1 : (nnHolderNorm α (g j : _ → _) : ℝ) ≤ ‖g j‖ := by
          simpa only [HolderSpace.coe_toBoundedContinuousFunction] using (g j).nnHolderNorm_le
        have hnn : (nnHolderNorm α (g j : _ → _) : ℝ) ≤ M_H := hnn1.trans (hnorm j (hSsub hj))
        exact hreal.trans (mul_le_mul_of_nonneg_right hnn (Real.rpow_nonneg dist_nonneg _))
      calc ∑ j ∈ S, ‖g j p - g j q‖
          ≤ ∑ _j ∈ S, (M_H * dist p q ^ (α : ℝ)) := Finset.sum_le_sum hterm
        _ = (S.card : ℝ) * (M_H * dist p q ^ (α : ℝ)) := by simp
        _ ≤ (P.overlapPair : ℝ) * M_H * dist p q ^ (α : ℝ) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hScard) (by positivity)
        _ ≤ ((P.overlapPair : ℝ) * M_H +
            2 * (P.overlapPair : ℝ) * r⁻¹ ^ (α : ℝ) * M_sup) * dist p q ^ (α : ℝ) := by
            have hnn : 0 ≤ 2 * (P.overlapPair : ℝ) * r⁻¹ ^ (α : ℝ) * M_sup *
                dist p q ^ (α : ℝ) := by positivity
            linarith
    · have hge : 1 ≤ dist p q / r := (one_le_div hr).mpr hgt.le
      have hpow : 1 ≤ r⁻¹ ^ (α : ℝ) * dist p q ^ (α : ℝ) := by
        have h1 : 1 ≤ (dist p q / r) ^ (α : ℝ) := Real.one_le_rpow hge α.coe_nonneg
        rw [div_eq_mul_inv, Real.mul_rpow dist_nonneg (inv_nonneg.mpr hr.le), mul_comm] at h1
        exact h1
      have htri : ‖Ssum p - Ssum q‖ ≤ 2 * (P.overlapPair : ℝ) * M_sup := by
        calc ‖Ssum p - Ssum q‖ ≤ ‖Ssum p‖ + ‖Ssum q‖ := norm_sub_le _ _
          _ ≤ (P.overlapPair : ℝ) * M_sup + (P.overlapPair : ℝ) * M_sup :=
              add_le_add (hpt p) (hpt q)
          _ = 2 * (P.overlapPair : ℝ) * M_sup := by ring
      calc ‖Ssum p - Ssum q‖
          ≤ (2 * (P.overlapPair : ℝ) * M_sup) * 1 := by linarith
        _ ≤ (2 * (P.overlapPair : ℝ) * M_sup) * (r⁻¹ ^ (α : ℝ) * dist p q ^ (α : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (2 * (P.overlapPair : ℝ) * r⁻¹ ^ (α : ℝ) * M_sup) * dist p q ^ (α : ℝ) := by ring
        _ ≤ ((P.overlapPair : ℝ) * M_H +
            2 * (P.overlapPair : ℝ) * r⁻¹ ^ (α : ℝ) * M_sup) * dist p q ^ (α : ℝ) := by
            have hnn : 0 ≤ (P.overlapPair : ℝ) * M_H * dist p q ^ (α : ℝ) := by positivity
            linarith
  exact (HolderSpace.norm_le_of_norm_le_of_holderWith
    (M := (P.overlapPair : ℝ) * M_sup)
    (K := ⟨(P.overlapPair : ℝ) * M_H +
      2 * (P.overlapPair : ℝ) * r⁻¹ ^ (α : ℝ) * M_sup, by positivity⟩)
    (by positivity) hpt hhold).trans_eq (by
      change (P.overlapPair : ℝ) * M_sup + ((P.overlapPair : ℝ) * M_H +
        2 * (P.overlapPair : ℝ) * r⁻¹ ^ (α : ℝ) * M_sup) = _
      ring)

end FiniteOverlapSum

end TauCeti.PDE
