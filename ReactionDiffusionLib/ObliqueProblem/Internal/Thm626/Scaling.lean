/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv

/-!
# Scaling and translation for the flat oblique problem

Let `n = m + 1` and write `xₙ = x (Fin.last m)`. This file collects the elementary facts used to
transport estimates from the unit half-ball `B₁(0) ∩ {xₙ > 0}` to the half-ball
`B_r(p) ∩ {xₙ > pₙ}` by the affine map `x ↦ p + r x`:

* derivatives of `y ↦ u (p + r y)`: `D^k (u (p + r ·))(x) = r^k D^k u (p + r x)`
  (`iteratedFDeriv_comp_affine`, `fderiv_comp_affine`);
* the embedding `ι x' = (x', 0)` of `ℝ^m` into `ℝ^{m+1}` (`flatEmb`): it is linear and
  isometric, and `ι (p' + r x') = p + r ι x'` when `pₙ = 0` and `p' = (p₁, …, p_{m})`;
* the components bound an operator: `‖L‖ ≤ Σⱼ |L eⱼ|` (`norm_le_sum_abs_apply_single`).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem.Thm626

open Set Metric

section Affine

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The dilation `y ↦ r y` as a continuous linear equivalence (`r ≠ 0`). -/
@[expose] def dilation (r : ℝ) (hr : r ≠ 0) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 r hr)

@[simp] theorem dilation_apply (r : ℝ) (hr : r ≠ 0) (x : E) : dilation r hr x = r • x := rfl

/-- **Iterated derivatives under `y ↦ p + r y`.** -/
theorem iteratedFDeriv_comp_affine (u : E → F) (p : E) {r : ℝ} (hr : r ≠ 0) (k : ℕ) (x : E) :
    iteratedFDeriv ℝ k (fun y ↦ u (p + r • y)) x = r ^ k • iteratedFDeriv ℝ k u (p + r • x) := by
  have h : (fun y ↦ u (p + r • y)) = (fun z ↦ u (p + z)) ∘ (dilation r hr : E ≃L[ℝ] E) := by
    funext y; simp
  rw [h, ContinuousLinearEquiv.iteratedFDeriv_comp_right, iteratedFDeriv_comp_add_left]
  ext v
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearEquiv.coe_coe, dilation_apply, smul_apply]
  rw [ContinuousMultilinearMap.map_smul_univ]
  simp

/-- **First derivatives under `y ↦ p + r y`.** -/
theorem fderiv_comp_affine (u : E → F) (p : E) {r : ℝ} (hr : r ≠ 0) (x : E) :
    fderiv ℝ (fun y ↦ u (p + r • y)) x = r • fderiv ℝ u (p + r • x) := by
  have h := iteratedFDeriv_comp_affine u p hr 1 x
  ext v
  have h1 := congrArg (fun L ↦ L (fun _ ↦ v)) h
  simpa [iteratedFDeriv_one_apply] using h1

theorem contDiffOn_comp_affine {n : WithTop ℕ∞} {u : E → F} {S : Set E} (hu : ContDiffOn ℝ n u S)
    (p : E) (r : ℝ) : ContDiffOn ℝ n (fun y ↦ u (p + r • y)) ((fun y ↦ p + r • y) ⁻¹' S) :=
  hu.comp (ContDiff.add (contDiff_const (c := p)) (contDiff_id.const_smul r)).contDiffOn
    fun _ hy ↦ hy

theorem continuousOn_comp_affine {X : Type*} [TopologicalSpace X] {u : E → X} {S : Set E}
    (hu : ContinuousOn u S) (p : E) (r : ℝ) :
    ContinuousOn (fun y ↦ u (p + r • y)) ((fun y ↦ p + r • y) ⁻¹' S) :=
  hu.comp (by fun_prop : Continuous fun y : E ↦ p + r • y).continuousOn fun _ hy ↦ hy

theorem dist_affine (p : E) {r : ℝ} (hr : 0 ≤ r) (x y : E) :
    dist (p + r • x) (p + r • y) = r * dist x y := by
  rw [dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_of_nonneg hr]

theorem mem_ball_affine_iff (p : E) {r : ℝ} (hr : 0 < r) (x : E) :
    p + r • x ∈ ball p r ↔ x ∈ ball (0 : E) 1 := by
  rw [mem_ball, mem_ball_zero_iff, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_pos hr]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

theorem mem_ball_affine_iff' (p c : E) {r ρ : ℝ} (hr : 0 < r) (x : E) :
    p + r • x ∈ ball (p + r • c) (r * ρ) ↔ x ∈ ball c ρ := by
  rw [mem_ball, mem_ball, dist_affine p hr.le]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- Every point is the image of its preimage under `y ↦ p + r y`. -/
theorem affine_inv (p : E) {r : ℝ} (hr : r ≠ 0) (X : E) : p + r • (r⁻¹ • (X - p)) = X := by
  rw [smul_smul, mul_inv_cancel₀ hr, one_smul, add_sub_cancel]

end Affine

section Flat

variable {m : ℕ}

/-- The embedding `ι x' = (x', 0)` of `ℝ^m` into `ℝ^{m+1}`. -/
@[expose] def flatEmb (m : ℕ) : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x' ↦ WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x'.ofLp 0)
      map_add' := fun x y ↦ by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      map_smul' := fun c x ↦ by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp }

theorem flatEmb_apply (x' : EuclideanSpace ℝ (Fin m)) :
    flatEmb m x' = WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x'.ofLp 0) := rfl

@[simp] theorem flatEmb_last (x' : EuclideanSpace ℝ (Fin m)) : flatEmb m x' (Fin.last m) = 0 := by
  simp [flatEmb_apply]

@[simp] theorem flatEmb_castSucc (x' : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    flatEmb m x' (Fin.castSucc i) = x' i := by
  simp [flatEmb_apply]

theorem norm_flatEmb (x' : EuclideanSpace ℝ (Fin m)) : ‖flatEmb m x'‖ = ‖x'‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
  simp

theorem dist_flatEmb (x' y' : EuclideanSpace ℝ (Fin m)) :
    dist (flatEmb m x') (flatEmb m y') = dist x' y' := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_flatEmb]

/-- The projection `x ↦ x' = (x₁, …, x_m)`. -/
@[expose] def flatProj (m : ℕ) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ x (Fin.castSucc i)
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp }

@[simp] theorem flatProj_apply (x : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin m) :
    flatProj m x i = x (Fin.castSucc i) := rfl

/-- A point with `xₙ = 0` is `ι x'`. -/
theorem flatEmb_flatProj {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x (Fin.last m) = 0) :
    flatEmb m (flatProj m x) = x := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [hx]
  · simp

@[simp] theorem flatProj_flatEmb (x' : EuclideanSpace ℝ (Fin m)) :
    flatProj m (flatEmb m x') = x' := by
  ext i; simp

theorem abs_last_le_dist (x y : EuclideanSpace ℝ (Fin (m + 1))) :
    |x (Fin.last m) - y (Fin.last m)| ≤ dist x y := by
  rw [dist_eq_norm]
  simpa using PiLp.norm_apply_le (x - y) (Fin.last m)

/-- `‖x - ι x'‖ = |xₙ|` for `x' = (x₁, …, x_m)`. -/
theorem dist_flatEmb_flatProj (x : EuclideanSpace ℝ (Fin (m + 1))) :
    dist x (flatEmb m (flatProj m x)) = |x (Fin.last m)| := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
  simp [Real.sqrt_sq_eq_abs]

/-- `ι (p' + r x') = ι p' + r ι x'`. -/
theorem flatEmb_add_smul (p' x' : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    flatEmb m (p' + r • x') = flatEmb m p' + r • flatEmb m x' := by
  simp

/-- **Components bound an operator.** `‖L‖ ≤ Σⱼ |L eⱼ|` for `L : ℝ^k → ℝ`. -/
theorem norm_le_sum_abs_apply_single {k : ℕ} (L : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) :
    ‖L‖ ≤ ∑ j, |L (EuclideanSpace.single j 1)| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    fun v ↦ ?_
  have hv : v = ∑ j, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext i; simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [map_smul, smul_eq_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  simpa using PiLp.norm_apply_le v j

end Flat

end ReactionDiffusionLib.ObliqueProblem.Thm626
