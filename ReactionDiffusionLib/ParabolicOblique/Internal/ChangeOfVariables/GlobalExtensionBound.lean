/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.GlobalExtensionFamily
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-!
# The global modification is a homeomorphism of `ℝ^d` for each time

Complement to `isC11Family_globalExt`. Under the same local hypotheses,
* `norm_globalExtD_sub_le`: `‖D_xΦ̃(t, x) − A‖ ≤ (1 + 3C) ε` at **every** `x` (the bound used
  inside the proof of `isC11Family_globalExt`, exported);
* `exists_homeomorph_of_norm_deriv_sub_le`: a map `f` of `ℝ^d` with derivative everywhere within
  `δ` of an operator `A` with `‖v‖ ≤ a ‖A v‖` and `a δ < 1` is a homeomorphism of `ℝ^d` onto itself
  (Lipschitz inverse function theorem, `ApproximatesLinearOn.toHomeomorph`);
* `exists_homeomorph_globalExt`: hence each `Φ̃(t, ·)` is a homeomorphism of `ℝ^d`.

## References

* See also L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*,
  revised ed., CRC Press, 2015.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **The everywhere bound `‖D_xΦ̃ − A‖ ≤ (1 + 3C) ε`.** -/
theorem norm_globalExtD_sub_le {C : ℝ} (hC0 : 0 ≤ C)
    (hC1 : ∀ y, ‖fderiv ℝ (unitBump (d := d)) y‖ ≤ C)
    {x₀ : Fin d → ℝ} {r : ℝ} (hr : 0 < r) {Φ : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {ε : ℝ} (hε : 0 ≤ ε)
    (h1 : ∀ t, ∀ x ∈ ball x₀ (3 * r), HasFDerivAt (Φ t) (DΦ t x) x)
    (h2 : ∀ t, ∀ x ∈ ball x₀ (3 * r), ‖DΦ t x - A‖ ≤ ε)
    (h5 : ∀ t, Φ t x₀ = x₀) (t : ℝ) (x : Fin d → ℝ) :
    ‖globalExtD Φ DΦ A x₀ r t x - A‖ ≤ (1 + 3 * C) * ε := by
  set B := ball x₀ (3 * r) with hB_def
  set χ := cutoffAt x₀ r
  have hri : 0 < r⁻¹ := inv_pos.2 hr
  have hχ01 : 0 ≤ χ x ∧ χ x ≤ 1 := ⟨cutoffAt_nonneg _ _ _, cutoffAt_le_one _ _ _⟩
  have hDχ : ‖fderiv ℝ χ x‖ ≤ C * r⁻¹ := norm_fderiv_cutoffAt_le hC0 hC1 hr x
  set R : (Fin d → ℝ) → Fin d → ℝ := fun x => Φ t x - x₀ - A (x - x₀) with hR_def
  have hEeq : globalExtD Φ DΦ A x₀ r t x - A =
      χ x • (DΦ t x - A) + (fderiv ℝ χ x).smulRight (R x) := by
    simp only [globalExtD, hR_def, χ]; abel
  by_cases hx : x ∈ B
  · have hRd : ∀ z ∈ B, HasFDerivAt R (DΦ t z - A) z := fun z hz => by
      have hAx : HasFDerivAt (fun y => A (y - x₀)) A z := by
        simpa using (A.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x₀))
      exact ((h1 t z hz).sub_const x₀).sub hAx
    have hx₀B : x₀ ∈ B := mem_ball_self (by linarith)
    have hRlip : ‖R x - R x₀‖ ≤ ε * ‖x - x₀‖ :=
      (convex_ball x₀ (3 * r)).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z hz => (hRd z hz).hasFDerivWithinAt) (fun z hz => h2 t z hz) hx₀B hx
    have hR0 : R x₀ = 0 := by simp [hR_def, h5]
    have hRb : ‖R x‖ ≤ 3 * r * ε := by
      rw [hR0, sub_zero] at hRlip
      refine hRlip.trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by rw [← dist_eq_norm]; exact (mem_ball.1 hx).le) hε
    rw [hEeq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, Real.norm_of_nonneg hχ01.1]
    have e1 : χ x * ‖DΦ t x - A‖ ≤ ε :=
      (mul_le_of_le_one_left (norm_nonneg _) hχ01.2).trans (h2 t x hx)
    have e2 : ‖fderiv ℝ χ x‖ * ‖R x‖ ≤ C * r⁻¹ * (3 * r * ε) :=
      mul_le_mul hDχ hRb (norm_nonneg _) (mul_nonneg hC0 hri.le)
    have e3 : C * r⁻¹ * (3 * r * ε) = 3 * C * ε := by field_simp
    nlinarith
  · have hfar : 2 * r < dist x x₀ := by
      rw [hB_def, mem_ball, not_lt] at hx; linarith
    rw [hEeq, show χ x = 0 from cutoffAt_eq_zero hr hfar.le,
      show fderiv ℝ χ x = 0 from fderiv_cutoffAt_eq_zero hr hfar, zero_smul,
      ContinuousLinearMap.zero_smulRight, add_zero, norm_zero]
    exact mul_nonneg (by linarith) hε

/-- **Global inverse.** A map of `ℝ^d` whose derivative is everywhere within `δ` of `A`, with
`‖v‖ ≤ a ‖A v‖` and `a δ < 1`, is a homeomorphism of `ℝ^d` onto itself. -/
theorem exists_homeomorph_of_norm_deriv_sub_le {f : (Fin d → ℝ) → Fin d → ℝ}
    {Df : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hf : ∀ x, HasFDerivAt f (Df x) x)
    (hD : ∀ x, ‖Df x - A‖ ≤ δ) (hA : ∀ v, ‖v‖ ≤ a * ‖A v‖) (hsmall : a * δ < 1) :
    ∃ e : (Fin d → ℝ) ≃ₜ (Fin d → ℝ), ∀ x, e x = f x := by
  have hinj : Injective A := fun v w hvw => by
    have := hA (v - w)
    rw [map_sub, hvw, sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have hsurj : Surjective A := LinearMap.injective_iff_surjective.1 hinj
  let Ae : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ) :=
    (LinearEquiv.ofBijective (A : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
      ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  have hAe : ((Ae : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))) = A := by ext1 v; rfl
  have happ : ApproximatesLinearOn f ((Ae : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))) univ
      (Real.toNNReal δ) := by
    rw [hAe]
    intro x _ y _
    have h := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun z => f z - A z) (fun z _ => ((hf z).sub A.hasFDerivAt).hasFDerivWithinAt)
      (fun z _ => hD z) (mem_univ y) (mem_univ x)
    calc ‖f x - f y - A (x - y)‖ = ‖(f x - A x) - (f y - A y)‖ := by
          rw [map_sub]; abel_nf
      _ ≤ δ * ‖x - y‖ := h
      _ = (Real.toNNReal δ : ℝ) * ‖x - y‖ := by rw [Real.coe_toNNReal _ hδ]
  have hsymm : ‖(Ae.symm : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))‖ ≤ a := by
    refine ContinuousLinearMap.opNorm_le_bound _ ha fun w => ?_
    have h := hA (Ae.symm w)
    have hw : A (Ae.symm w) = w := by
      rw [← hAe]; exact Ae.apply_symm_apply w
    rwa [hw] at h
  have hc : Subsingleton (Fin d → ℝ) ∨
      Real.toNNReal δ < ‖(Ae.symm : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))‖₊⁻¹ := by
    by_cases hs : Subsingleton (Fin d → ℝ)
    · exact Or.inl hs
    · right
      have hne : (Ae.symm : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) ≠ 0 := by
        intro h0
        obtain ⟨v, w, hvw⟩ := not_subsingleton_iff_nontrivial.1 hs |>.exists_pair_ne
        apply hvw
        have hv : Ae.symm (Ae v) = Ae.symm (Ae w) := by
          rw [show Ae.symm (Ae v) = (Ae.symm : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (Ae v) from rfl,
            show Ae.symm (Ae w) = (Ae.symm : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (Ae w) from rfl,
            h0]
          rfl
        simpa using hv
      have hpos : 0 < ‖(Ae.symm : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))‖ := norm_pos_iff.2 hne
      set s := ‖(Ae.symm : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))‖ with hs_def
      rw [← NNReal.coe_lt_coe, NNReal.coe_inv, coe_nnNorm, Real.coe_toNNReal _ hδ]
      have hlt : δ * s < 1 :=
        (mul_le_mul_of_nonneg_left hsymm hδ).trans_lt (by linarith [mul_comm a δ])
      calc δ = (δ * s) * s⁻¹ := by field_simp
        _ < 1 * s⁻¹ := mul_lt_mul_of_pos_right hlt (inv_pos.2 hpos)
        _ = s⁻¹ := one_mul _
  exact ⟨happ.toHomeomorph f hc, fun x => rfl⟩

/-- **Each `Φ̃(t, ·)` is a homeomorphism of `ℝ^d`** (under the hypotheses of
`isC11Family_globalExt`, whose conclusion is passed as `hfam`). -/
theorem exists_homeomorph_globalExt {C : ℝ} (hC0 : 0 ≤ C)
    (hC1 : ∀ y, ‖fderiv ℝ (unitBump (d := d)) y‖ ≤ C)
    {x₀ : Fin d → ℝ} {r : ℝ} (hr : 0 < r) {Φ Φt' : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (hA : ∀ v, ‖v‖ ≤ a * ‖A v‖)
    (h1 : ∀ t, ∀ x ∈ ball x₀ (3 * r), HasFDerivAt (Φ t) (DΦ t x) x)
    (h2 : ∀ t, ∀ x ∈ ball x₀ (3 * r), ‖DΦ t x - A‖ ≤ ε)
    (h5 : ∀ t, Φ t x₀ = x₀) (hsmall : a * ((1 + 3 * C) * ε) < 1) {K' L' : ℝ≥0} {M' H' : ℝ}
    (hfam : IsC11Family (globalExt Φ A x₀ r) (globalExtD Φ DΦ A x₀ r) Φt' K' L' M' H')
    (t : ℝ) : ∃ e : (Fin d → ℝ) ≃ₜ (Fin d → ℝ), ∀ x, e x = globalExt Φ A x₀ r t x :=
  exists_homeomorph_of_norm_deriv_sub_le ha (mul_nonneg (by linarith) hε) (hfam.hasFDerivAt t)
    (norm_globalExtD_sub_le hC0 hC1 hr hε h1 h2 h5 t) hA hsmall

end ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
