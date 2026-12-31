/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Chebyshev

/-!
# The heat operator in curvilinear coordinates: the algebra (internal)

Let `v = u ∘ F` with Jacobian entries `M k i = ∂_k F_i` and second derivatives
`H k l i = ∂_l ∂_k F_i`, so that by the chain rule
`D_k v = ∑ᵢ M k i D_i u` and `D_l D_k v = ∑ᵢ (M k i ∑ⱼ M l j D_j D_i u + H k l i D_i u)`.
With `P = M⁻¹`, `A = Pᵀ P` (`coefA`), `h_i = ∑ₖₗ A k l H k l i`, the Laplacian is
`Δu = ∑ₖₗ A k l D_l D_k v − ∑ᵢ h_i D_i u`, and `D_i u = ∑ₘ P i m D_m v`. Hence
`u_t − Δu + bⁱ D_i u + c u ≤ f` becomes
`v_t − A^{kl} D_{kl} v − B^m D_m v + c v ≤ f` with `B^m = −∑ᵢ (h_i + b_i) P i m` (`coefB`,
`transform_ineq`). `A` is uniformly elliptic with constant `1/(n² K² + 1)` when `|M k i| ≤ K`
(`coefA_elliptic`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Refl.transform_ineq`
* `ReactionDiffusionLib.LamLou.Internal.Ch01Refl.coefA_elliptic`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Refl

open Matrix Finset

variable {n : ℕ}

/-- `A = (M⁻¹)ᵀ M⁻¹`. -/
def coefA (M : Matrix (Fin n) (Fin n) ℝ) (k l : Fin n) : ℝ := ∑ i, M⁻¹ i k * M⁻¹ i l

/-- `h_i = ∑ₖₗ A k l H k l i`. -/
def coefH (M : Matrix (Fin n) (Fin n) ℝ) (H : Fin n → Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ k, ∑ l, coefA M k l * H k l i

/-- `B^m = −∑ᵢ (h_i + b_i) (M⁻¹) i m`. -/
def coefB (M : Matrix (Fin n) (Fin n) ℝ) (H : Fin n → Fin n → Fin n → ℝ) (b : Fin n → ℝ)
    (m : Fin n) : ℝ :=
  -∑ i, (coefH M H i + b i) * M⁻¹ i m

theorem sum_sum_coefA_mul (M X : Matrix (Fin n) (Fin n) ℝ) :
    ∑ k, ∑ l, coefA M k l * X k l = trace ((M⁻¹)ᵀ * M⁻¹ * Xᵀ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, coefA]

/-- `∑ᵢ D_ii u = ∑ₖₗ A k l D_l D_k v − ∑ᵢ h_i D_i u`. -/
theorem trace_eq_transform (M : Matrix (Fin n) (Fin n) ℝ) (hM : IsUnit M.det) (ux : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (H : Fin n → Fin n → Fin n → ℝ) :
    ∑ i, U i i = ∑ k, ∑ l, coefA M k l *
        (∑ i, (M k i * ∑ j, M l j * U i j + H k l i * ux i)) - ∑ i, coefH M H i * ux i := by
  have hPM : M⁻¹ * M = 1 := nonsing_inv_mul M hM
  set S : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k l => ∑ i, H k l i * ux i
  have hMUM : ∀ k l, (M * U * Mᵀ) k l = ∑ i, ∑ j, M k i * U i j * M l j := by
    intro k l
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_comm
  have hsplit : ∀ k l, (∑ i, (M k i * ∑ j, M l j * U i j + H k l i * ux i)) =
      (M * U * Mᵀ) k l + S k l := by
    intro k l
    rw [hMUM]
    simp only [S, of_apply, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
  have h1 : ∑ k, ∑ l, coefA M k l * (M * U * Mᵀ) k l = ∑ i, U i i := by
    rw [sum_sum_coefA_mul]
    have : (M⁻¹)ᵀ * M⁻¹ * (M * U * Mᵀ)ᵀ = (M⁻¹)ᵀ * (M⁻¹ * M) * Uᵀ * Mᵀ := by
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [this, hPM, Matrix.mul_one, trace_mul_comm, ← Matrix.mul_assoc, ← transpose_mul, hPM,
      transpose_one, Matrix.one_mul, trace_transpose]
    rfl
  have h2 : ∑ k, ∑ l, coefA M k l * S k l = ∑ i, coefH M H i * ux i := by
    calc ∑ k, ∑ l, coefA M k l * S k l = ∑ k, ∑ l, ∑ i, coefA M k l * H k l i * ux i := by
          simp [S, Finset.mul_sum, mul_assoc]
      _ = ∑ k, ∑ i, ∑ l, coefA M k l * H k l i * ux i :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ i, ∑ k, ∑ l, coefA M k l * H k l i * ux i := Finset.sum_comm
      _ = ∑ i, coefH M H i * ux i := by simp [coefH, Finset.sum_mul]
  rw [h1, h2]; ring

/-- `D_i u = ∑ₘ (M⁻¹) i m D_m v`. -/
theorem ux_eq_transform (M : Matrix (Fin n) (Fin n) ℝ) (hM : IsUnit M.det) (ux : Fin n → ℝ)
    (i : Fin n) : ux i = ∑ m, M⁻¹ i m * ∑ j, M m j * ux j := by
  have h := congrFun (congrArg (fun A => A.mulVec ux) (nonsing_inv_mul M hM)) i
  simp only [one_mulVec, ← mulVec_mulVec] at h
  rw [← h]
  simp [mulVec, dotProduct]

/-- **The transformed inequality.** -/
theorem transform_ineq (M : Matrix (Fin n) (Fin n) ℝ) (hM : IsUnit M.det) (ux : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (H : Fin n → Fin n → Fin n → ℝ) (b : Fin n → ℝ)
    (ut uu c f : ℝ)
    (h : ut - ∑ i, ∑ j, (1 : Matrix (Fin n) (Fin n) ℝ) i j * U i j - ∑ i, -b i * ux i -
      -c * uu ≤ f) :
    ut - ∑ k, ∑ l, coefA M k l * (∑ i, (M k i * ∑ j, M l j * U i j + H k l i * ux i)) -
      ∑ m, coefB M H b m * (∑ i, M m i * ux i) - -c * uu ≤ f := by
  have htr : ∑ i, ∑ j, (1 : Matrix (Fin n) (Fin n) ℝ) i j * U i j = ∑ i, U i i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj])
      (by simp)]
    simp
  rw [htr, trace_eq_transform M hM ux U H] at h
  have hB : ∑ m, coefB M H b m * (∑ i, M m i * ux i) =
      -∑ i, (coefH M H i + b i) * ux i := by
    simp only [coefB, neg_mul, Finset.sum_neg_distrib, neg_inj]
    conv_rhs => arg 2; ext i; rw [ux_eq_transform M hM ux i, Finset.mul_sum]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => by ring
  rw [hB]
  have : ∑ i, -b i * ux i = -∑ i, b i * ux i := by simp [Finset.sum_neg_distrib]
  rw [this] at h
  simp only [add_mul, Finset.sum_add_distrib] at *
  linarith

/-- `∑ₖₗ A k l ξ_k ξ_l = ∑ᵢ (∑ₖ (M⁻¹) i k ξ_k)²`. -/
theorem sum_coefA_eq (M : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) :
    ∑ k, ∑ l, coefA M k l * ξ k * ξ l = ∑ i, (∑ k, M⁻¹ i k * ξ k) ^ 2 := by
  calc ∑ k, ∑ l, coefA M k l * ξ k * ξ l = ∑ k, ∑ l, ∑ i, M⁻¹ i k * ξ k * (M⁻¹ i l * ξ l) := by
        simp only [coefA, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
          Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ k, ∑ i, ∑ l, M⁻¹ i k * ξ k * (M⁻¹ i l * ξ l) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ l, M⁻¹ i k * ξ k * (M⁻¹ i l * ξ l) := Finset.sum_comm
    _ = ∑ i, (∑ k, M⁻¹ i k * ξ k) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sq, Finset.sum_mul_sum]

/-- **Ellipticity of `A`.** -/
theorem coefA_elliptic (M : Matrix (Fin n) (Fin n) ℝ) (hM : IsUnit M.det) {K : ℝ}
    (hK : ∀ k i, |M k i| ≤ K) (ξ : EuclideanSpace ℝ (Fin n)) :
    1 / ((n : ℝ) ^ 2 * K ^ 2 + 1) * ‖ξ‖ ^ 2 ≤ ∑ k, ∑ l, coefA M k l * ξ k * ξ l := by
  have hMP : M * M⁻¹ = 1 := mul_nonsing_inv M hM
  set η : Fin n → ℝ := fun i => ∑ k, M⁻¹ i k * ξ k with hη
  have hξ : ∀ k, ξ k = ∑ i, M k i * η i := by
    intro k
    have h := congrFun (congrArg (fun A => A.mulVec (fun j => ξ j)) hMP) k
    simp only [one_mulVec, ← mulVec_mulVec] at h
    rw [← h]
    simp [mulVec, dotProduct, hη]
  rw [sum_coefA_eq]
  have hrow : ∀ k, ξ k ^ 2 ≤ ((n : ℝ) * K ^ 2) * ∑ i, η i ^ 2 := by
    intro k
    rw [hξ k]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    gcongr
    calc ∑ i, M k i ^ 2 ≤ ∑ _i : Fin n, K ^ 2 := Finset.sum_le_sum fun i _ => by
          have := hK k i
          rw [← sq_abs (M k i)]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = (n : ℝ) * K ^ 2 := by simp
  have hnorm : ‖ξ‖ ^ 2 = ∑ k, ξ k ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hsum : ‖ξ‖ ^ 2 ≤ ((n : ℝ) ^ 2 * K ^ 2) * ∑ i, η i ^ 2 := by
    rw [hnorm]
    calc ∑ k, ξ k ^ 2 ≤ ∑ _k : Fin n, ((n : ℝ) * K ^ 2) * ∑ i, η i ^ 2 :=
          Finset.sum_le_sum fun k _ => hrow k
      _ = ((n : ℝ) ^ 2 * K ^ 2) * ∑ i, η i ^ 2 := by simp; ring
  have hD : 0 < (n : ℝ) ^ 2 * K ^ 2 + 1 := by positivity
  have hS : 0 ≤ ∑ i, η i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hD]
  nlinarith

end ReactionDiffusionLib.LamLou.Internal.Ch01Refl

end
