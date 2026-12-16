/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.ObliqueReflection
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The shear turning a constant oblique direction into the normal one

For `k : Fin d` and `ℓ ∈ ℝ^d` with `ℓ^k ≠ 0` let `c = (ℓ − ℓ^k e_k)/ℓ^k` (`shearVec k ℓ`, so
`c^k = 0`) and `S_s = I + s c e_kᵀ` (`shearMat k ℓ s`), i.e. `S_s x = x + s x^k c`. Then
`S_s S_r = S_{s+r}`, `det S_s = 1`, `(S_s x)^k = x^k`, and the shear `S = S_{−1}`
(`y^j = x^j − (ℓ^j/ℓ^k) x^k`, `y^k = x^k`) satisfies `S ℓ = ℓ^k e_k` and conjugates the oblique
reflection to the reflection of `x^k`: `S R_ℓ = D_k S`, `R_ℓ S⁻¹ = S⁻¹ D_k`
(`D_k = diag(1, …, −1, …, 1)`, `reflMat k`). With `u(x) = w(S x)` one has
`D_ℓ u = ℓ^k (D_k w) ∘ S`, so the shear turns a constant oblique direction into the normal one
and the coefficients into `S a Sᵀ` (`shearCoeff`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ}

/-- `c = (ℓ − ℓ^k e_k)/ℓ^k`. -/
noncomputable def shearVec (k : Fin d) (ℓ : Fin d → ℝ) : Fin d → ℝ :=
  fun i => if i = k then 0 else ℓ i / ℓ k

/-- `S_s = I + s c e_kᵀ`. -/
noncomputable def shearMat (k : Fin d) (ℓ : Fin d → ℝ) (s : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  1 + Matrix.replicateCol Unit (s • shearVec k ℓ) * Matrix.replicateRow Unit (Pi.single k (1 : ℝ))

/-- The reflection `D_k = diag(1, …, −1, …, 1)` of `x^k` as a matrix. -/
noncomputable def reflMat (k : Fin d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i => if i = k then -1 else 1

theorem shearMat_apply (k : Fin d) (ℓ : Fin d → ℝ) (s : ℝ) (i j : Fin d) :
    shearMat k ℓ s i j = (if i = j then 1 else 0) + if j = k then s * shearVec k ℓ i else 0 := by
  by_cases hj : j = k
  · subst hj; simp [shearMat, Matrix.one_apply, Matrix.mul_apply]
  · simp [shearMat, Matrix.one_apply, Matrix.mul_apply, hj]

theorem shearMat_mulVec (k : Fin d) (ℓ : Fin d → ℝ) (s : ℝ) (x : Fin d → ℝ) :
    (shearMat k ℓ s).mulVec x = fun i => x i + s * shearVec k ℓ i * x k := by
  ext i
  simp only [Matrix.mulVec, dotProduct, shearMat_apply, add_mul, Finset.sum_add_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

theorem reflMat_mulVec (k : Fin d) (x : Fin d → ℝ) : (reflMat k).mulVec x = reflK k x := by
  ext i
  by_cases hi : i = k
  · subst hi; simp [reflMat, Matrix.mulVec_diagonal]
  · simp [reflMat, Matrix.mulVec_diagonal, hi, reflK_apply_of_ne hi]

theorem linX_reflMat (k : Fin d) (z : ℝ × (Fin d → ℝ)) : linX (reflMat k) z = reflZ k z := by
  simp [linX, reflZ, reflMat_mulVec]

theorem obliqueRefl_mulVec_apply {k : Fin d} {ℓ : Fin d → ℝ} (x : Fin d → ℝ) (i : Fin d) :
    (obliqueRefl k ℓ).mulVec x i = x i - 2 * ℓ i / ℓ k * x k := by
  simp only [Matrix.mulVec, dotProduct, obliqueRefl_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

theorem shearVec_self (k : Fin d) (ℓ : Fin d → ℝ) : shearVec k ℓ k = 0 := by
  simp [shearVec]

theorem shearMat_mulVec_self (k : Fin d) (ℓ : Fin d → ℝ) (s : ℝ) (x : Fin d → ℝ) :
    (shearMat k ℓ s).mulVec x k = x k := by
  simp [shearMat_mulVec, shearVec_self]

theorem shearMat_mul (k : Fin d) (ℓ : Fin d → ℝ) (s r : ℝ) :
    shearMat k ℓ s * shearMat k ℓ r = shearMat k ℓ (s + r) := by
  rw [Matrix.ext_iff_mulVec]
  intro x
  rw [← Matrix.mulVec_mulVec]
  ext i
  simp only [shearMat_mulVec, shearVec_self]
  ring

theorem shearMat_zero (k : Fin d) (ℓ : Fin d → ℝ) : shearMat k ℓ 0 = 1 := by
  simp [shearMat]

theorem shearMat_mul_neg (k : Fin d) (ℓ : Fin d → ℝ) (s : ℝ) :
    shearMat k ℓ s * shearMat k ℓ (-s) = 1 := by
  rw [shearMat_mul, add_neg_cancel, shearMat_zero]

theorem shearMat_neg_mul (k : Fin d) (ℓ : Fin d → ℝ) (s : ℝ) :
    shearMat k ℓ (-s) * shearMat k ℓ s = 1 := by
  rw [shearMat_mul, neg_add_cancel, shearMat_zero]

theorem det_shearMat (k : Fin d) (ℓ : Fin d → ℝ) (s : ℝ) : (shearMat k ℓ s).det = 1 := by
  rw [shearMat, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [shearVec_self]

theorem abs_det_shearMat (k : Fin d) (ℓ : Fin d → ℝ) (s : ℝ) : |(shearMat k ℓ s).det| = 1 := by
  rw [det_shearMat, abs_one]

/-- `S ℓ = ℓ^k e_k` for the shear `S = S_{−1}`. -/
theorem shearMat_neg_one_mulVec_dir {k : Fin d} {ℓ : Fin d → ℝ} (hℓ : ℓ k ≠ 0) :
    (shearMat k ℓ (-1)).mulVec ℓ = Pi.single k (ℓ k) := by
  ext i
  rw [shearMat_mulVec]
  by_cases hi : i = k
  · subst hi; simp [shearVec_self]
  · simp [shearVec, hi]
    field_simp
    ring

/-- `S R_ℓ = D_k S` (on vectors). -/
theorem shear_obliqueRefl {k : Fin d} {ℓ : Fin d → ℝ} (hℓ : ℓ k ≠ 0) (x : Fin d → ℝ) :
    (shearMat k ℓ (-1)).mulVec ((obliqueRefl k ℓ).mulVec x) =
      (reflMat k).mulVec ((shearMat k ℓ (-1)).mulVec x) := by
  ext i
  simp only [reflMat_mulVec, shearMat_mulVec, obliqueRefl_mulVec_apply]
  by_cases hi : i = k
  · subst hi
    simp only [shearVec_self, reflK_apply_self]
    field_simp
    ring
  · simp only [shearVec, hi, ite_false, reflK_apply_of_ne hi]
    field_simp
    ring

/-- `R_ℓ S⁻¹ = S⁻¹ D_k` (on vectors), `S⁻¹ = S_1`. -/
theorem obliqueRefl_shearInv {k : Fin d} {ℓ : Fin d → ℝ} (hℓ : ℓ k ≠ 0) (y : Fin d → ℝ) :
    (obliqueRefl k ℓ).mulVec ((shearMat k ℓ 1).mulVec y) =
      (shearMat k ℓ 1).mulVec ((reflMat k).mulVec y) := by
  ext i
  simp only [reflMat_mulVec, shearMat_mulVec, obliqueRefl_mulVec_apply, reflK_apply_self,
    shearVec_self]
  by_cases hi : i = k
  · subst hi
    simp only [reflK_apply_self, shearVec_self]
    field_simp
    ring
  · simp only [shearVec, hi, ite_false, reflK_apply_of_ne hi]
    field_simp
    ring

theorem preimage_shear_halfSpace (k : Fin d) (ℓ : Fin d → ℝ) (s : ℝ) (T : WithBot ℝ) :
    linX (shearMat k ℓ s) ⁻¹' halfSpace d T = halfSpace d T := by
  ext z; rfl

theorem preimage_shear_neumannCyl (k : Fin d) (ℓ : Fin d → ℝ) (s : ℝ) (T : WithBot ℝ) :
    linX (shearMat k ℓ s) ⁻¹' neumannCyl k T = neumannCyl k T := by
  ext z
  simp [neumannCyl, linX, halfSpace, shearMat_mulVec_self]

/-- The coefficients after the shear: `ã(t) = S a(t) Sᵀ`, `S = S_{−1}`. -/
noncomputable def shearCoeff (k : Fin d) (ℓ : Fin d → ℝ) (a : ℝ → Matrix (Fin d) (Fin d) ℝ) :
    ℝ → Matrix (Fin d) (Fin d) ℝ :=
  fun t => Matrix.of fun i n =>
    ∑ j, ∑ m, shearMat k ℓ (-1) i j * a t j m * shearMat k ℓ (-1) n m

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
