/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Operator norms bounded by coordinate entries

On `ℝⁿ = EuclideanSpace ℝ (Fin n)`, the operator norm of a linear map is at most the sum of the
norms of its values on the coordinate vectors, and the norm of a bilinear (or `Fin 2`-multilinear)
map is at most the sum of the absolute values of its entries `A(eᵢ, eⱼ)`. These convert the
coordinate bounds of Gilbarg–Trudinger's Hölder norms (4.5)–(4.6) into operator-norm bounds.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem.Thm630

open scoped NNReal

variable {n : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

local notation "Eₙ" => EuclideanSpace ℝ (Fin n)

/-- A vector of `ℝⁿ` is the sum of its coordinates times the coordinate vectors. -/
theorem eq_sum_single (w : Eₙ) : w = ∑ k, w k • EuclideanSpace.single k (1 : ℝ) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w]
  simp

/-- `‖L‖ ≤ Σₖ ‖L eₖ‖` for a linear map on `ℝⁿ`. -/
theorem norm_le_sum_norm_apply_single (L : Eₙ →L[ℝ] G) :
    ‖L‖ ≤ ∑ k, ‖L (EuclideanSpace.single k 1)‖ := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun w ↦ ?_
  have hLw : L w = ∑ k, w k • L (EuclideanSpace.single k 1) := by
    conv_lhs => rw [eq_sum_single w]
    simp [map_sum]
  rw [hLw, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le w k) (norm_nonneg _)

/-- `‖v‖ ≤ Σₖ |vₖ|` in `ℝⁿ`. -/
theorem norm_le_sum_abs_apply (w : Eₙ) : ‖w‖ ≤ ∑ k, |w k| := by
  conv_lhs => rw [eq_sum_single w]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_))
  simp [norm_smul]

/-- `‖B‖ ≤ Σₖ Σₗ |B eₖ eₗ|` for a bilinear form on `ℝⁿ`. -/
theorem norm_le_sum_abs_apply_single_single (B : Eₙ →L[ℝ] Eₙ →L[ℝ] ℝ) :
    ‖B‖ ≤ ∑ k, ∑ l, |B (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)| :=
  (norm_le_sum_norm_apply_single B).trans (Finset.sum_le_sum fun k _ ↦
    (norm_le_sum_norm_apply_single _).trans (le_of_eq (by simp [Real.norm_eq_abs])))

/-- `‖A‖ ≤ Σₖ Σₗ |A ![eₖ, eₗ]|` for a continuous `Fin 2`-multilinear form on `ℝⁿ`. -/
theorem norm_le_sum_abs_apply_vec (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Eₙ) ℝ) :
    ‖A‖ ≤ ∑ k, ∑ l, |A ![EuclideanSpace.single k 1, EuclideanSpace.single l 1]| := by
  rw [← LinearIsometryEquiv.norm_map (TauCeti.continuousMultilinearCurryFin2 ℝ Eₙ ℝ) A]
  refine (norm_le_sum_abs_apply_single_single _).trans (le_of_eq ?_)
  simp

/-- The entries of a `Fin 2`-multilinear form are bounded by its norm. -/
theorem abs_apply_vec_le_norm (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Eₙ) ℝ)
    (i j : Fin n) : |A ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤ ‖A‖ := by
  have h := A.le_opNorm ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
  rw [Real.norm_eq_abs] at h
  refine h.trans (le_of_eq ?_)
  simp [Fin.prod_univ_two]

/-- The values of a linear form on the coordinate vectors are bounded by its norm. -/
theorem abs_apply_single_le_norm (L : Eₙ →L[ℝ] ℝ) (i : Fin n) :
    |L (EuclideanSpace.single i 1)| ≤ ‖L‖ := by
  have h := L.le_opNorm (EuclideanSpace.single i 1)
  rw [Real.norm_eq_abs] at h
  simpa using h

end ReactionDiffusionLib.ObliqueProblem.Thm630
