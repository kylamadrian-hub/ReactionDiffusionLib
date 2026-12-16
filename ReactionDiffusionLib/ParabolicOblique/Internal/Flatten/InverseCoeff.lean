/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.EquationFlat

/-!
# The inverse coefficient matrix `R(y) = DΨ(y)⁻¹`

Flattening layer of the bounded-domain assembly. For a chart `Ψ` with derivative `DΨ`, let
`P(y) i l = D_iΨ^l(y)` (`flatP`, the transpose of the matrix of `DΨ(y)`) and
`R(y) = P(y)⁻¹` (`invCoeff`); so `R(y) m i = (DΨ(y)⁻¹ e_m)_i`. If `Ψ` is `L`-antilipschitz,
then `P(y)` is invertible for every `y` (`det_flatP_ne_zero`), `R(y) P(y) = I`
(`invCoeff_mul_flatP`), `|R(y) m i| ≤ L` (`abs_invCoeff_le`), and `y ↦ R(y)` is continuous when
`DΨ` is (`continuous_invCoeff`). These are the regularity facts making the flattened
coefficients `ã = Rᵀ a R`, `b̃`, `β̃ = β R` of `ae_flat_equation` and `flat_first_order_eq`
admissible. The flattened equation with this `R` is `ae_flat_equation_invCoeff`.

## References

- D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Section 6.2 (transformation of the operator under a change of variables).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Flatten

open MeasureTheory Filter Topology Set Function Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
open scoped ENNReal NNReal

variable {d : ℕ}

/-- `P(y) i l = D_iΨ^l(y) = (DΨ(y) e_i)_l`. -/
noncomputable def flatP (DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (y : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i l => dPhi DΨ i l y

/-- `R(y) = P(y)⁻¹`, i.e. `R(y) m i = (DΨ(y)⁻¹ e_m)_i`. -/
noncomputable def invCoeff (DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (y : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (flatP DΨ y)⁻¹

variable {DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}

theorem clm_apply_eq_sum (A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (v : Fin d → ℝ) (l : Fin d) :
    A v l = ∑ i, v i * A (Pi.single i 1) l := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (Pi.single i (v i) : Fin d → ℝ) = v i • (Pi.single i 1 : Fin d → ℝ) := by
    ext j; by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [e, map_smul, Pi.smul_apply, smul_eq_mul]

/-- `v P(y) = DΨ(y) v` (row vector times matrix). -/
theorem vecMul_flatP (y v : Fin d → ℝ) : Matrix.vecMul v (flatP DΨ y) = DΨ y v := by
  ext l
  rw [clm_apply_eq_sum]
  simp [Matrix.vecMul, dotProduct, flatP, dPhi]

theorem det_flatP_ne_zero {L : ℝ} {y : Fin d → ℝ} (hA : ∀ v, ‖v‖ ≤ L * ‖DΨ y v‖) :
    (flatP DΨ y).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  rw [vecMul_flatP] at hv0
  have h := hA v
  rw [hv0, norm_zero, mul_zero] at h
  exact hv (norm_le_zero_iff.1 h)

/-- `R(y) P(y) = I`, entrywise. -/
theorem invCoeff_mul_flatP {L : ℝ} {y : Fin d → ℝ} (hA : ∀ v, ‖v‖ ≤ L * ‖DΨ y v‖)
    (m l : Fin d) : ∑ i, invCoeff DΨ y m i * dPhi DΨ i l y = if m = l then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul (flatP DΨ y)
    (isUnit_iff_ne_zero.2 (det_flatP_ne_zero hA))) m) l
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simpa [invCoeff, flatP] using h

/-- `|R(y) m i| ≤ L`. -/
theorem abs_invCoeff_le {L : ℝ} {y : Fin d → ℝ} (hA : ∀ v, ‖v‖ ≤ L * ‖DΨ y v‖) (m i : Fin d) :
    |invCoeff DΨ y m i| ≤ L := by
  set x : Fin d → ℝ := fun j => invCoeff DΨ y m j
  have hx : DΨ y x = Pi.single m 1 := by
    ext l
    rw [clm_apply_eq_sum]
    have := invCoeff_mul_flatP hA m l
    simp only [dPhi] at this
    rw [this, Pi.single_apply]
    by_cases h : l = m
    · subst h; simp
    · simp [h, Ne.symm h]
  have h1 := hA x
  rw [hx] at h1
  have h2 : ‖x‖ ≤ L := h1.trans (by
    have hL : 0 ≤ L := by
      have := hA (Pi.single m 1)
      by_contra hneg
      have hn : L * ‖DΨ y (Pi.single m 1)‖ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.1 hneg)) (norm_nonneg _)
      have h0 := norm_le_zero_iff.1 (this.trans hn)
      have := congrFun h0 m
      simp at this
    exact (mul_le_of_le_one_right hL (norm_single_le m)))
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm x i).trans h2

theorem continuous_flatP (hDΨ : Continuous DΨ) : Continuous (flatP DΨ) :=
  continuous_matrix fun _i l => (continuous_apply l).comp (hDΨ.clm_apply continuous_const)

/-- `y ↦ R(y)` is continuous. -/
theorem continuous_invCoeff (hDΨ : Continuous DΨ) (hdet : ∀ y, (flatP DΨ y).det ≠ 0) :
    Continuous (invCoeff DΨ) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  have h : ContinuousAt Ring.inverse (flatP DΨ y).det := by
    exact NormedRing.inverse_continuousAt (Units.mk0 _ (hdet y))
  exact (continuousAt_matrix_inv _ h).comp (continuous_flatP hDΨ).continuousAt

theorem continuous_invCoeff_apply (hDΨ : Continuous DΨ) (hdet : ∀ y, (flatP DΨ y).det ≠ 0)
    (m i : Fin d) : Continuous fun y => invCoeff DΨ y m i :=
  (continuous_apply i).comp ((continuous_apply m).comp (continuous_invCoeff hDΨ hdet))

/-- **Regularity of `R(y) = DΨ(y)⁻¹`** for a global antilipschitz chart with continuous
derivative: `R(y) P(y) = I` for every `y`, `|R(y) m i| ≤ L`, and `y ↦ R(y) m i` is
continuous. -/
theorem invCoeff_props {Ψ : (Fin d → ℝ) → Fin d → ℝ} {L : ℝ≥0}
    (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hDΨ : Continuous DΨ) (hanti : AntilipschitzWith L Ψ) :
    (∀ y m l, ∑ i, invCoeff DΨ y m i * dPhi DΨ i l y = if m = l then 1 else 0) ∧
      (∀ y m i, |invCoeff DΨ y m i| ≤ L) ∧ ∀ m i, Continuous fun y => invCoeff DΨ y m i := by
  have hA : ∀ y v, ‖v‖ ≤ L * ‖DΨ y v‖ := fun y v =>
    norm_le_mul_norm_fderiv_of_antilipschitz (hΨ y) hanti v
  exact ⟨fun y => invCoeff_mul_flatP (hA y), fun y => abs_invCoeff_le (hA y),
    continuous_invCoeff_apply hDΨ fun y => det_flatP_ne_zero (hA y)⟩

/-- **The flattened equation with `R(y) = DΨ(y)⁻¹`.** -/
theorem ae_flat_equation_invCoeff {k : Fin d} {Q : Set (ℝ × (Fin d → ℝ))}
    (hQm : MeasurableSet Q) {Ψ : (Fin d → ℝ) → Fin d → ℝ} {L : ℝ≥0}
    (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hanti : AntilipschitzWith L Ψ) {y₀ : Fin d → ℝ}
    {r : ℝ} (hflat : ∀ t, ∀ y ∈ ball y₀ r, (t, Ψ y) ∈ Q ↔ 0 < y k)
    {a : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} {b : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {c f u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (heq : ∀ᵐ x ∂(volume.restrict Q), ut x + ∑ m, ∑ l, a m l x * uxx m l x +
      ∑ m, b m x * ux m x + c x * u x = f x) :
    ∀ᵐ z ∂(volume.restrict (halfCyl k)), z.2 ∈ ball y₀ r →
      chainDT ut Ψ z + ∑ i, ∑ j, invA (fun m l => a m l (spaceMap Ψ z)) (invCoeff DΨ z.2) i j *
          chainDXX ux uxx Ψ DΨ i j z +
        ∑ i, invB (fun m l => a m l (spaceMap Ψ z)) (fun m => b m (spaceMap Ψ z))
          (invCoeff DΨ z.2) (fun p q m => d2Phi DΨ p q m z.2) i * chainDX ux Ψ DΨ i z +
        c (spaceMap Ψ z) * u (spaceMap Ψ z) = f (spaceMap Ψ z) :=
  ae_flat_equation hQm (continuous_iff_continuousAt.2 fun y => (hΨ y).continuousAt).measurable
    hanti hflat (fun y => invCoeff DΨ y) (fun y _ => invCoeff_mul_flatP
      (fun v => norm_le_mul_norm_fderiv_of_antilipschitz (hΨ y) hanti v)) heq

end ReactionDiffusionLib.ParabolicOblique.Flatten

end
