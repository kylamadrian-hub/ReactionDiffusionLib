/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.Shear
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.IsCh4Coeff

/-!
# The sheared coefficients are again Chapter 4 coefficients

Let `a = a(t)` be a Chapter 4 coefficient of Krylov (GSM 96, p. 93, `IsCh4Coeff κ a`), `ℓ^k ≠ 0`,
and `ã = S a Sᵀ` (`shearCoeff k ℓ a`) with the shear `S` of `Shear`. Then `ã` is measurable,
symmetric and `κ′`-elliptic with `κ′ = κ / (2(1 + |c|²))`, `c = (ℓ − ℓ^k e_k)/ℓ^k`
(`isCh4Coeff_shearCoeff`).

Proof: `ξᵀ ã ξ = ηᵀ a η` with `η = Sᵀ ξ = ξ − (c·ξ) e_k`; since `c^k = 0` also `ξ = η + (c·η) e_k`,
and by Cauchy–Schwarz `|η|² ≤ 2(1 + |c|²)|ξ|²` and `|ξ|² ≤ 2(1 + |c|²)|η|²`.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory ReactionDiffusionLib.Krylov

variable {d : ℕ}

/-- `|c|² = ∑_i (c^i)²` for `c = shearVec k ℓ`. -/
noncomputable def shearNormSq (k : Fin d) (ℓ : Fin d → ℝ) : ℝ := ∑ i, shearVec k ℓ i ^ 2

theorem shearNormSq_nonneg (k : Fin d) (ℓ : Fin d → ℝ) : 0 ≤ shearNormSq k ℓ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The ellipticity factor `K = 2(1 + |c|²) ≥ 1`. -/
noncomputable def shearEllK (k : Fin d) (ℓ : Fin d → ℝ) : ℝ := 2 * (1 + shearNormSq k ℓ)

theorem one_le_shearEllK (k : Fin d) (ℓ : Fin d → ℝ) : 1 ≤ shearEllK k ℓ := by
  unfold shearEllK; linarith [shearNormSq_nonneg k ℓ]

/-- `(x + r e_k)` has `|x + r e_k|² ≤ 2(1 + C)|x|²` when `r² ≤ C |x|²`. -/
theorem sumSq_add_single_le (k : Fin d) (x : Fin d → ℝ) {r C : ℝ} (_hC : 0 ≤ C)
    (hr : r ^ 2 ≤ C * ∑ j, x j ^ 2) :
    ∑ j, (x j + if j = k then r else 0) ^ 2 ≤ 2 * (1 + C) * ∑ j, x j ^ 2 := by
  have h1 : ∀ j, (x j + if j = k then r else 0) ^ 2 ≤
      2 * x j ^ 2 + 2 * (if j = k then r ^ 2 else 0) := fun j => by
    split_ifs
    · nlinarith [sq_nonneg (x j - r)]
    · nlinarith [sq_nonneg (x j)]
  calc ∑ j, (x j + if j = k then r else 0) ^ 2
      ≤ ∑ j, (2 * x j ^ 2 + 2 * (if j = k then r ^ 2 else 0)) := Finset.sum_le_sum fun j _ => h1 j
    _ = 2 * ∑ j, x j ^ 2 + 2 * r ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq']
        simp
    _ ≤ 2 * ∑ j, x j ^ 2 + 2 * (C * ∑ j, x j ^ 2) := by gcongr
    _ = 2 * (1 + C) * ∑ j, x j ^ 2 := by ring

/-- `η = Sᵀ ξ`, `η^j = ∑_i S^{ij} ξ^i`. -/
noncomputable def shearT (k : Fin d) (ℓ : Fin d → ℝ) (ξ : Fin d → ℝ) : Fin d → ℝ :=
  fun j => ∑ i, shearMat k ℓ (-1) i j * ξ i

theorem shearT_apply (k : Fin d) (ℓ : Fin d → ℝ) (ξ : Fin d → ℝ) (j : Fin d) :
    shearT k ℓ ξ j = ξ j + if j = k then -∑ i, shearVec k ℓ i * ξ i else 0 := by
  unfold shearT
  simp only [shearMat_apply]
  by_cases hj : j = k
  · subst hj
    simp [add_mul, Finset.sum_add_distrib, ite_mul, Finset.sum_neg_distrib]
  · simp [hj]

theorem dot_shearT (k : Fin d) (ℓ : Fin d → ℝ) (ξ : Fin d → ℝ) :
    ∑ i, shearVec k ℓ i * shearT k ℓ ξ i = ∑ i, shearVec k ℓ i * ξ i := by
  simp only [shearT_apply, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, shearVec_self, zero_mul, add_zero]

theorem shearT_sumSq_le (k : Fin d) (ℓ : Fin d → ℝ) (ξ : Fin d → ℝ) :
    ∑ j, shearT k ℓ ξ j ^ 2 ≤ shearEllK k ℓ * ∑ j, ξ j ^ 2 := by
  simp only [shearT_apply]
  refine sumSq_add_single_le k ξ (shearNormSq_nonneg k ℓ) ?_
  rw [neg_sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem sumSq_le_shearT (k : Fin d) (ℓ : Fin d → ℝ) (ξ : Fin d → ℝ) :
    ∑ j, ξ j ^ 2 ≤ shearEllK k ℓ * ∑ j, shearT k ℓ ξ j ^ 2 := by
  have hξ : ∀ j, ξ j = shearT k ℓ ξ j +
      if j = k then ∑ i, shearVec k ℓ i * shearT k ℓ ξ i else 0 := fun j => by
    rw [dot_shearT, shearT_apply]
    split_ifs <;> ring
  calc ∑ j, ξ j ^ 2 = ∑ j, (shearT k ℓ ξ j +
        if j = k then ∑ i, shearVec k ℓ i * shearT k ℓ ξ i else 0) ^ 2 :=
        Finset.sum_congr rfl fun j _ => by rw [← hξ j]
    _ ≤ _ := sumSq_add_single_le k _ (shearNormSq_nonneg k ℓ)
        (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- `ξᵀ ã ξ = (Sᵀξ)ᵀ a (Sᵀξ)`. -/
theorem shearCoeff_quad (k : Fin d) (ℓ : Fin d → ℝ) (a : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (ξ : Fin d → ℝ) :
    ∑ i, ∑ n, shearCoeff k ℓ a t i n * ξ i * ξ n =
      ∑ j, ∑ m, a t j m * shearT k ℓ ξ j * shearT k ℓ ξ m := by
  set G : Fin d → Fin d → Fin d → Fin d → ℝ := fun i n j m =>
    shearMat k ℓ (-1) i j * a t j m * shearMat k ℓ (-1) n m * ξ i * ξ n with hG
  calc ∑ i, ∑ n, shearCoeff k ℓ a t i n * ξ i * ξ n = ∑ i, ∑ n, ∑ j, ∑ m, G i n j m := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun n _ => ?_
        simp only [shearCoeff, Matrix.of_apply, Finset.sum_mul, hG]
    _ = ∑ i, ∑ j, ∑ n, ∑ m, G i n j m :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ n, ∑ m, G i n j m := Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ m, ∑ n, G i n j m :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ j, ∑ m, ∑ i, ∑ n, G i n j m := Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ j, ∑ m, a t j m * shearT k ℓ ξ j * shearT k ℓ ξ m := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
        simp only [shearT, Finset.mul_sum, Finset.sum_mul, hG]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun i _ => ?_
        ring

/-- **The sheared coefficients are Chapter 4 coefficients** with
`κ′ = κ / (2(1 + |c|²))`. -/
theorem isCh4Coeff_shearCoeff {κ : ℝ} (hκ : 0 < κ) {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) (k : Fin d) (ℓ : Fin d → ℝ) :
    IsCh4Coeff (κ / shearEllK k ℓ) (shearCoeff k ℓ a) := by
  obtain ⟨hm, hs, he⟩ := ha
  have hK := one_le_shearEllK k ℓ
  have hK0 : 0 < shearEllK k ℓ := by linarith
  refine ⟨fun i n => ?_, fun t i n => ?_, fun t ξ => ?_⟩
  · simp only [shearCoeff, Matrix.of_apply]
    exact Finset.aemeasurable_fun_sum _ fun j _ => Finset.aemeasurable_fun_sum _ fun m _ =>
      ((hm j m).const_mul _).mul_const _
  · simp only [shearCoeff, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs t j m]
    ring
  · rw [shearCoeff_quad]
    obtain ⟨h1, h2⟩ := he t (shearT k ℓ ξ)
    have hη := shearT_sumSq_le k ℓ ξ
    have hξ := sumSq_le_shearT k ℓ ξ
    have hξ0 : 0 ≤ ∑ j, ξ j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hη0 : 0 ≤ ∑ j, shearT k ℓ ξ j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    constructor
    · calc κ / shearEllK k ℓ * ∑ i, ξ i ^ 2
          ≤ κ / shearEllK k ℓ * (shearEllK k ℓ * ∑ j, shearT k ℓ ξ j ^ 2) := by gcongr
        _ = κ * ∑ j, shearT k ℓ ξ j ^ 2 := by field_simp
        _ ≤ _ := h1
    · calc _ ≤ κ⁻¹ * ∑ j, shearT k ℓ ξ j ^ 2 := h2
        _ ≤ κ⁻¹ * (shearEllK k ℓ * ∑ j, ξ j ^ 2) := by gcongr
        _ = (κ / shearEllK k ℓ)⁻¹ * ∑ i, ξ i ^ 2 := by field_simp

theorem shearCoeff_kappa_lt_one {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) (k : Fin d) (ℓ : Fin d → ℝ) :
    0 < κ / shearEllK k ℓ ∧ κ / shearEllK k ℓ < 1 := by
  have hK := one_le_shearEllK k ℓ
  refine ⟨div_pos hκ.1 (by linarith), (div_le_self hκ.1.le hK).trans_lt hκ.2⟩

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
