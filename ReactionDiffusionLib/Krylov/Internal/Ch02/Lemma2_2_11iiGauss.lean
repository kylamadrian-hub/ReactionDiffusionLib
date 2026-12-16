/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.FourierX
public import ReactionDiffusionLib.Krylov.Internal.Ch02.Lemma2_2_11Kernel
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# The Fourier transform of the kernel `p(t, s, ·)` (Krylov, Remark 2.1.3, p. 48)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 2, §1, Remark 2.1.3, p. 48: "which allows one to use the change of variables
`x → σ_{ts} x`, and find that for `s > t`, `∫_{ℝ^d} p(t, s, x) dx = 1`,
`F(p(t, s, ·)) = c_d e^{−(A_{ts} ξ, ξ)}`."

With the Fourier transform `fourierX g ξ = ∫ g(x) e^{−2πi x·ξ} dx` the constant is `1` and the
exponent is `−4π² (A_{ts} ξ, ξ)` (`fourierX_heatKernelP`). The change of variables is
`x = C^{−1} w` with `B = CᵀC`, followed by Mathlib's Gaussian integral on `ℝ^d`.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008, Chapter 2, §1, Remark 2.1.3.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.Lemma2211

open MeasureTheory Matrix Set Complex
open scoped Real

variable {d : ℕ}

/-- **Fourier transform of a Gaussian.** For a positive definite `B`,
`∫ (4π)^{−d/2} (det B)^{1/2} e^{−(Bx,x)/4} e^{−2πi x·ξ} dx = e^{−4π² (B^{−1}ξ, ξ)}`. -/
theorem fourierX_gaussian_posDef {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    (ξ : Fin d → ℝ) :
    fourierX (fun x => (((4 * π) ^ (-(d : ℝ) / 2) * Real.sqrt B.det *
      Real.exp (-(x ⬝ᵥ (B *ᵥ x)) / 4) : ℝ) : ℂ)) ξ =
      ((Real.exp (-(4 * π ^ 2) * (ξ ⬝ᵥ (B⁻¹ *ᵥ ξ))) : ℝ) : ℂ) := by
  obtain ⟨C, rfl⟩ := exists_eq_transpose_mul_self hB.posSemidef
  have hdetB : (Cᵀ * C).det = C.det ^ 2 := by rw [det_mul, det_transpose, sq]
  have hC : C.det ≠ 0 := by
    intro h
    have := hB.det_pos
    rw [hdetB, h] at this
    simp at this
  have hCu : IsUnit C.det := isUnit_iff_ne_zero.mpr hC
  set η : Fin d → ℝ := C⁻¹ᵀ *ᵥ ξ with hη
  set c : ℝ := (4 * π) ^ (-(d : ℝ) / 2) * Real.sqrt (Cᵀ * C).det with hc
  set F : (Fin d → ℝ) → ℂ := fun x => (((4 * π) ^ (-(d : ℝ) / 2) *
      Real.sqrt (Cᵀ * C).det * Real.exp (-(x ⬝ᵥ ((Cᵀ * C) *ᵥ x)) / 4) : ℝ) : ℂ) *
      fourierPhase ξ x with hF
  have hsub := integral_comp_mulVec hC (fun y => F (C⁻¹ *ᵥ y))
  rw [Complex.real_smul] at hsub
  have hinv : ∀ x : Fin d → ℝ, C⁻¹ *ᵥ (C *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, nonsing_inv_mul C hCu, one_mulVec]
  simp only [hinv] at hsub
  have hpt : ∀ y : Fin d → ℝ, F (C⁻¹ *ᵥ y) = (c : ℂ) *
      cexp (-(1 / 4 : ℂ) * ∑ i, (y i : ℂ) ^ 2 + ∑ i, (-(2 * π * I) * η i) * y i) := by
    intro y
    have hq : (C⁻¹ *ᵥ y) ⬝ᵥ ((Cᵀ * C) *ᵥ (C⁻¹ *ᵥ y)) = ∑ i, y i ^ 2 := by
      have hCC : C *ᵥ (C⁻¹ *ᵥ y) = y := by
        rw [mulVec_mulVec, mul_nonsing_inv C hCu, one_mulVec]
      rw [← mulVec_mulVec, hCC, dotProduct_mulVec, vecMul_transpose, hCC]
      simp [dotProduct, sq]
    have hl : ∑ j, (C⁻¹ *ᵥ y) j * ξ j = ∑ i, y i * η i := by
      have h1 : ∑ j, (C⁻¹ *ᵥ y) j * ξ j = ξ ⬝ᵥ (C⁻¹ *ᵥ y) := by
        simp [dotProduct, mul_comm]
      have h2 : ∑ i, y i * η i = η ⬝ᵥ y := by simp [dotProduct, mul_comm]
      rw [h1, h2, dotProduct_mulVec, hη, mulVec_transpose]
    simp only [hF, fourierPhase, hq, hl, hc]
    rw [Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    congr 1 <;> rw [Finset.mul_sum] <;> exact Finset.sum_congr rfl fun i _ => by ring
  unfold fourierX
  change ∫ x, F x = _
  rw [hsub]
  simp only [hpt]
  rw [integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sum_add (by norm_num) _]
  -- the constants
  have hsq : Real.sqrt (Cᵀ * C).det = |C.det| := by rw [hdetB, Real.sqrt_sq_eq_abs]
  have hpi : (0 : ℝ) < 4 * π := by positivity
  have hpow : ((((4 * π) ^ (-(d : ℝ) / 2) : ℝ) : ℂ)) * (π / (1 / 4 : ℂ)) ^
      ((Fintype.card (Fin d) : ℂ) / 2) = 1 := by
    have h4 : (π / (1 / 4 : ℂ)) = ((4 * π : ℝ) : ℂ) := by push_cast; ring
    rw [h4, Complex.ofReal_cpow hpi.le, Fintype.card_fin, ← Complex.cpow_add _ _
      (by exact_mod_cast hpi.ne')]
    push_cast
    rw [show -(d : ℂ) / 2 + d / 2 = 0 by ring, Complex.cpow_zero]
  have hexp : (∑ i, (-(2 * π * I) * (η i : ℂ)) ^ 2) / (4 * (1 / 4)) =
      ((-(4 * π ^ 2) * (ξ ⬝ᵥ ((Cᵀ * C)⁻¹ *ᵥ ξ)) : ℝ) : ℂ) := by
    have hB' : ξ ⬝ᵥ ((Cᵀ * C)⁻¹ *ᵥ ξ) = ∑ i, η i ^ 2 := by
      rw [Matrix.mul_inv_rev, ← mulVec_mulVec, dotProduct_mulVec, ← transpose_nonsing_inv,
        ← mulVec_transpose, ← hη]
      simp [dotProduct, sq]
    rw [hB']
    push_cast
    rw [show (4 : ℂ) * (1 / 4) = 1 by norm_num, div_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination (4 * (π : ℂ) ^ 2 * (η i : ℂ) ^ 2) * I_sq
  rw [hexp, ← Complex.ofReal_exp]
  simp only [hc, hsq, Complex.ofReal_mul]
  calc ((|C.det|⁻¹ : ℝ) : ℂ) * ((((4 * π) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * ((|C.det| : ℝ) : ℂ) *
        ((π / (1 / 4 : ℂ)) ^ ((Fintype.card (Fin d) : ℂ) / 2) *
          ((Real.exp (-(4 * π ^ 2) * (ξ ⬝ᵥ ((Cᵀ * C)⁻¹ *ᵥ ξ))) : ℝ) : ℂ)))
      = ((((4 * π) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * (π / (1 / 4 : ℂ)) ^
          ((Fintype.card (Fin d) : ℂ) / 2)) * (((|C.det|⁻¹ : ℝ) : ℂ) * ((|C.det| : ℝ) : ℂ)) *
          ((Real.exp (-(4 * π ^ 2) * (ξ ⬝ᵥ ((Cᵀ * C)⁻¹ *ᵥ ξ))) : ℝ) : ℂ) := by ring
    _ = _ := by
      rw [hpow, ← Complex.ofReal_mul, inv_mul_cancel₀ (abs_ne_zero.mpr hC)]
      simp

/-- **Krylov, Remark 2.1.3 (p. 48): `F(p(t, s, ·))(ξ) = e^{−4π² (A_{ts} ξ, ξ)}`** for `t < s`. -/
theorem fourierX_heatKernelP {κ : ℝ} {a : ℝ → Matrix (Fin d) (Fin d) ℝ} (ha : IsCh4Coeff κ a)
    (hκ : 0 < κ) {t s : ℝ} (hts : t < s) (ξ : Fin d → ℝ) :
    fourierX (fun y => (heatKernelP a t s y : ℂ)) ξ =
      ((Real.exp (-(4 * π ^ 2) * (ξ ⬝ᵥ (covMat a t s *ᵥ ξ))) : ℝ) : ℂ) := by
  have hA := posDef_covMat ha hκ hts
  have h := fourierX_gaussian_posDef hA.inv ξ
  rw [nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne')] at h
  rw [← h]
  congr 1
  funext y
  rw [heatKernelP_eq]
  simp [hts]

end ReactionDiffusionLib.Krylov.Lemma2211

end
