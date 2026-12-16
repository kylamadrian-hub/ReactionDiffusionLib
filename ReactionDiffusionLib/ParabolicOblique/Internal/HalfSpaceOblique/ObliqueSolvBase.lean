/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.ShearCoeff
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.Conormal

/-!
# A conormal coefficient for a given direction; convex combinations of coefficients

Our own lemmas (for the method of continuity in the oblique model).
* `conormalBase k ℓ = S Sᵀ` with `S = I + c e_kᵀ`, `c = (ℓ − ℓ^k e_k)/ℓ^k`, is a constant Chapter 4
  coefficient (`isCh4Coeff_conormalBase`) whose conormal `conormalBase k ℓ e_k = ℓ/ℓ^k` is parallel
  to `ℓ` (`isConormalDir_conormalBase`), so the conormal model (`halfSpaceConormal_W12p`) solves
  the oblique problem for it.
* `isCh4Coeff_combo`: `(1 − τ) A₀ + τ A` is a Chapter 4 coefficient with constant `min κ₀ κ` for
  `τ ∈ [0, 1]`.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The direction `ℓ` with its tangential components reversed. -/
def flipTan (k : Fin d) (ℓ : Fin d → ℝ) : Fin d → ℝ := fun j => if j = k then ℓ k else -ℓ j

/-- `S Sᵀ` with `S = I + c e_kᵀ`, `c = (ℓ − ℓ^k e_k)/ℓ^k`. -/
noncomputable def conormalBase (k : Fin d) (ℓ : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  shearCoeff k (flipTan k ℓ) (fun _ => 1) 0

theorem conormalBase_col {k : Fin d} {ℓ : Fin d → ℝ} (hℓ : ℓ k ≠ 0) (j : Fin d) :
    conormalBase k ℓ j k = ℓ j / ℓ k := by
  simp only [conormalBase, shearCoeff, Matrix.of_apply, Matrix.one_apply, shearMat_apply,
    shearVec, flipTan]
  by_cases hj : j = k
  · subst hj
    simp [div_self hℓ]
  · simp [hj]
    field_simp

theorem isConormalDir_conormalBase {k : Fin d} {ℓ : Fin d → ℝ} (hℓ : ℓ k ≠ 0) :
    IsConormalDir (conormalBase k ℓ) k ℓ := fun j => by
  rw [conormalBase_col hℓ, conormalBase_col hℓ, div_self hℓ]
  field_simp

theorem isCh4Coeff_conormalBase (k : Fin d) (ℓ : Fin d → ℝ) :
    IsCh4Coeff ((1 / 2) / shearEllK k (flipTan k ℓ)) (fun _ => conormalBase k ℓ) := by
  have h1 : IsCh4Coeff (1 / 2 : ℝ) (fun _ : ℝ => (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    refine ⟨fun i j => aemeasurable_const, fun t i j => ?_, fun t ξ => ?_⟩
    · simp [Matrix.one_apply, eq_comm]
    · have h : ∑ i, ∑ j, (1 : Matrix (Fin d) (Fin d) ℝ) i j * ξ i * ξ j = ∑ i, ξ i ^ 2 := by
        simp [Matrix.one_apply, sq]
      have h0 : 0 ≤ ∑ i, ξ i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [h]
      constructor <;> norm_num <;> nlinarith
  exact isCh4Coeff_shearCoeff (by norm_num) h1 k (flipTan k ℓ)

theorem conormalBase_kappa (k : Fin d) (ℓ : Fin d → ℝ) :
    0 < (1 / 2) / shearEllK k (flipTan k ℓ) ∧ (1 / 2) / shearEllK k (flipTan k ℓ) < 1 :=
  shearCoeff_kappa_lt_one (by norm_num) k (flipTan k ℓ)

/-- **Convex combinations of constant Chapter 4 coefficients.** -/
theorem isCh4Coeff_combo {κ₀ κ : ℝ} (hκ₀ : 0 < κ₀) (hκ : 0 < κ)
    {A₀ A : Matrix (Fin d) (Fin d) ℝ} (h₀ : IsCh4Coeff κ₀ (fun _ => A₀))
    (h₁ : IsCh4Coeff κ (fun _ => A)) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    IsCh4Coeff (min κ₀ κ) (fun _ => (1 - τ) • A₀ + τ • A) := by
  obtain ⟨-, s₀, e₀⟩ := h₀
  obtain ⟨-, s₁, e₁⟩ := h₁
  have hm : 0 < min κ₀ κ := lt_min hκ₀ hκ
  refine ⟨fun i j => aemeasurable_const, fun t i j => ?_, fun t ξ => ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, s₀ 0 i j, s₁ 0 i j]
  · have hq : ∑ i, ∑ j, ((1 - τ) • A₀ + τ • A) i j * ξ i * ξ j =
        (1 - τ) * ∑ i, ∑ j, A₀ i j * ξ i * ξ j + τ * ∑ i, ∑ j, A i j * ξ i * ξ j := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, add_mul,
        Finset.sum_add_distrib, mul_assoc]
    rw [hq]
    obtain ⟨l₀, r₀⟩ := e₀ 0 ξ
    obtain ⟨l₁, r₁⟩ := e₁ 0 ξ
    have hs : 0 ≤ ∑ i, ξ i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hτ0 : 0 ≤ τ := hτ.1
    have hτ1 : 0 ≤ 1 - τ := by linarith [hτ.2]
    have m1 : min κ₀ κ ≤ κ₀ := min_le_left _ _
    have m2 : min κ₀ κ ≤ κ := min_le_right _ _
    have i1 : κ₀⁻¹ ≤ (min κ₀ κ)⁻¹ := inv_anti₀ hm m1
    have i2 : κ⁻¹ ≤ (min κ₀ κ)⁻¹ := inv_anti₀ hm m2
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right m1 hs, mul_le_mul_of_nonneg_right m2 hs,
        mul_nonneg hτ0 hs, mul_nonneg hτ1 hs]
    · nlinarith [mul_le_mul_of_nonneg_right i1 hs, mul_le_mul_of_nonneg_right i2 hs,
        mul_nonneg hτ0 hs, mul_nonneg hτ1 hs]

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
