/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.InverseOperator
public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.TransportAux
public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.LpComp

/-!
# The flattened equation

Flattening layer of the bounded-domain assembly. If
`u_t + Σ a^{kl} D_lD_k u + Σ b^k D_k u + c u = f` holds a.e. in `Q`, and the chart `Ψ`
(antilipschitz, flattening `Q` on `ℝ × B_r(y₀)`) has at `y` a left inverse `R(y)` of
`P(y) = (D_iΨ^k(y))`, then the chain-rule derivatives of `w = u ∘ Ψ` satisfy a.e. in
`{y_k > 0} ∩ (ℝ × B_r(y₀))`
`w_t + Σ ã^{ij} D_jD_i w + Σ b̃^i D_i w + (c ∘ Ψ) w = f ∘ Ψ`, with `ã = invA (a ∘ Ψ) R`,
`b̃ = invB (a ∘ Ψ) (b ∘ Ψ) R (D²Ψ)` (`ae_flat_equation`).

The a.e. statement is pulled back by `ae_comp_spaceMap` (an antilipschitz map does not
increase Lebesgue measure by more than a constant factor, `ChangeOfVariables.map_spaceMap_le`).

## References

- D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Section 6.2.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Flatten

open MeasureTheory Filter Topology Set Function Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
open scoped ENNReal NNReal

variable {d : ℕ}

/-- A.e. statements pull back along `(t, x) ↦ (t, Ψ x)` for antilipschitz measurable `Ψ`. -/
theorem ae_comp_spaceMap {Ψ : (Fin d → ℝ) → Fin d → ℝ} {L : ℝ≥0} (hΨm : Measurable Ψ)
    (hanti : AntilipschitzWith L Ψ) {Q : Set (ℝ × (Fin d → ℝ))} (hQm : MeasurableSet Q)
    {P : ℝ × (Fin d → ℝ) → Prop} (h : ∀ᵐ x ∂(volume.restrict Q), P x) :
    ∀ᵐ z ∂(volume.restrict (spaceMap Ψ ⁻¹' Q)), P (spaceMap Ψ z) := by
  have hm := measurable_spaceMap hΨm
  have hle : (volume.restrict (spaceMap Ψ ⁻¹' Q)).map (spaceMap Ψ) ≤
      ((L : ℝ≥0∞) ^ (d : ℝ)) • volume.restrict Q := by
    rw [← Measure.restrict_map hm hQm]
    exact (Measure.restrict_mono le_rfl (map_spaceMap_le hΨm hanti)).trans
      (le_of_eq (Measure.restrict_smul _ _ _))
  have hac := Measure.absolutelyContinuous_of_le_smul hle
  exact ae_of_ae_map hm.aemeasurable (hac.ae_le h)

/-- The derivative of an `L`-antilipschitz map is bounded below: `‖v‖ ≤ L ‖DΨ(y) v‖`. -/
theorem norm_le_mul_norm_fderiv_of_antilipschitz {Ψ : (Fin d → ℝ) → Fin d → ℝ}
    {A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {L : ℝ≥0} {y : Fin d → ℝ} (hΨ : HasFDerivAt Ψ A y)
    (hanti : AntilipschitzWith L Ψ) (v : Fin d → ℝ) : ‖v‖ ≤ L * ‖A v‖ := by
  have hline : HasDerivAt (fun s : ℝ => Ψ (y + s • v)) (A v) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => y + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
    have h2 : HasFDerivAt Ψ A (y + (0 : ℝ) • v) := by simpa using hΨ
    exact h2.comp_hasDerivAt (0 : ℝ) h1
  have hslope := hline.tendsto_slope_zero_right
  have hle : ∀ s : ℝ, 0 < s → ‖v‖ ≤ L * ‖s⁻¹ • (Ψ (y + s • v) - Ψ y)‖ := fun s hs => by
    have h := hanti.le_mul_dist (y + s • v) y
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
      at h
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le)]
    have hs' : 0 < s⁻¹ := inv_pos.2 hs
    calc ‖v‖ = s⁻¹ * (s * ‖v‖) := by field_simp
      _ ≤ s⁻¹ * (L * ‖Ψ (y + s • v) - Ψ y‖) := mul_le_mul_of_nonneg_left h hs'.le
      _ = L * (s⁻¹ * ‖Ψ (y + s • v) - Ψ y‖) := by ring
  have ht : Tendsto (fun s : ℝ => (L : ℝ) * ‖s⁻¹ • (Ψ (y + s • v) - Ψ y)‖) (𝓝[>] 0)
      (𝓝 (L * ‖A v‖)) := by
    refine (hslope.norm.const_mul _).congr' ?_
    filter_upwards with s
    simp
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun s hs => hle s hs)

/-- A left inverse of the coefficient matrix `P i k = (A e_i)_k` of an injective linear map. -/
theorem exists_leftInverse_coeff {A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {L : ℝ}
    (hA : ∀ v, ‖v‖ ≤ L * ‖A v‖) :
    ∃ R : Fin d → Fin d → ℝ, ∀ m k, ∑ i, R m i * A (Pi.single i 1) k =
      if m = k then 1 else 0 := by
  have hinj : Function.Injective (A : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) := by
    intro v w hvw
    have h := hA (v - w)
    simp only [ContinuousLinearMap.coe_coe] at hvw
    rw [map_sub, hvw, sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h)
  set E := LinearEquiv.ofInjectiveEndo (A : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) hinj
  refine ⟨fun m i => E.symm (Pi.single m 1) i, fun m k => ?_⟩
  have hsum : ∀ x : Fin d → ℝ, A x = ∑ i, x i • A (Pi.single i 1) := fun x => by
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_smul]
    congr 1
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have h1 : A (E.symm (Pi.single m 1)) = Pi.single m 1 := E.apply_symm_apply (Pi.single m 1)
  have h2 := congrArg (fun x => x k) ((hsum _).symm.trans h1)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
  rw [h2, Pi.single_apply]
  by_cases hmk : m = k
  · subst hmk; simp
  · simp [hmk, Ne.symm hmk]

/-- **First-order operators in flattened coordinates** (the boundary operator `β · D u`):
if `R(y) P(y) = I`, then `Σ_k β^k (D_k u)(Ψ y) = Σ_i β̃^i D_i(u ∘ Ψ)(y)` with
`β̃^i = Σ_k β^k R k i`. -/
theorem flat_first_order_eq {Ψ : (Fin d → ℝ) → Fin d → ℝ}
    {DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} (z : ℝ × (Fin d → ℝ))
    (R : Fin d → Fin d → ℝ)
    (hR : ∀ m l, ∑ i, R m i * dPhi DΨ i l z.2 = if m = l then 1 else 0)
    (β : Fin d → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) :
    ∑ m, β m * ux m (spaceMap Ψ z) =
      ∑ i, (∑ m, β m * (R m i : ℂ)) * chainDX ux Ψ DΨ i z := by
  have h := inv_operator_eq 0 β (fun i m => dPhi DΨ i m z.2) R (fun _ _ _ => 0) hR
    (fun m => ux m (spaceMap Ψ z)) 0
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, invB, invA,
    Complex.ofReal_zero, mul_zero, sub_zero] at h
  rw [h]
  rfl

/-- **The flattened equation.** -/
theorem ae_flat_equation {k : Fin d} {Q : Set (ℝ × (Fin d → ℝ))} (hQm : MeasurableSet Q)
    {Ψ : (Fin d → ℝ) → Fin d → ℝ} {DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {L : ℝ≥0} (hΨm : Measurable Ψ) (hanti : AntilipschitzWith L Ψ) {y₀ : Fin d → ℝ} {r : ℝ}
    (hflat : ∀ t, ∀ y ∈ ball y₀ r, (t, Ψ y) ∈ Q ↔ 0 < y k)
    (R : (Fin d → ℝ) → Fin d → Fin d → ℝ)
    (hR : ∀ y ∈ ball y₀ r, ∀ m l, ∑ i, R y m i * dPhi DΨ i l y = if m = l then 1 else 0)
    {a : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} {b : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {c f u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (heq : ∀ᵐ x ∂(volume.restrict Q), ut x + ∑ m, ∑ l, a m l x * uxx m l x +
      ∑ m, b m x * ux m x + c x * u x = f x) :
    ∀ᵐ z ∂(volume.restrict (halfCyl k)), z.2 ∈ ball y₀ r →
      chainDT ut Ψ z + ∑ i, ∑ j, invA (fun m l => a m l (spaceMap Ψ z)) (R z.2) i j *
          chainDXX ux uxx Ψ DΨ i j z +
        ∑ i, invB (fun m l => a m l (spaceMap Ψ z)) (fun m => b m (spaceMap Ψ z)) (R z.2)
          (fun p q m => d2Phi DΨ p q m z.2) i * chainDX ux Ψ DΨ i z +
        c (spaceMap Ψ z) * u (spaceMap Ψ z) = f (spaceMap Ψ z) := by
  have h1 := ae_comp_spaceMap hΨm hanti hQm heq
  have hsub : halfCyl k ∩ {z : ℝ × (Fin d → ℝ) | z.2 ∈ ball y₀ r} ⊆ spaceMap Ψ ⁻¹' Q :=
    fun z hz => (hflat z.1 z.2 hz.2).2 hz.1
  have h2 : ∀ᵐ z ∂(volume.restrict (halfCyl k ∩ {z : ℝ × (Fin d → ℝ) | z.2 ∈ ball y₀ r})),
      ut (spaceMap Ψ z) + ∑ m, ∑ l, a m l (spaceMap Ψ z) * uxx m l (spaceMap Ψ z) +
        ∑ m, b m (spaceMap Ψ z) * ux m (spaceMap Ψ z) + c (spaceMap Ψ z) * u (spaceMap Ψ z) =
        f (spaceMap Ψ z) :=
    ae_restrict_of_ae_restrict_of_subset hsub h1
  have hS : MeasurableSet {z : ℝ × (Fin d → ℝ) | z.2 ∈ ball y₀ r} :=
    isOpen_ball.measurableSet.preimage measurable_snd
  rw [inter_comm, ← Measure.restrict_restrict hS, ae_restrict_iff' hS] at h2
  filter_upwards [h2] with z hz hzB
  have hP := hz hzB
  have key := inv_operator_eq (fun m l => a m l (spaceMap Ψ z)) (fun m => b m (spaceMap Ψ z))
    (fun i m => dPhi DΨ i m z.2) (R z.2) (fun p q m => d2Phi DΨ p q m z.2) (hR z.2 hzB)
    (fun m => ux m (spaceMap Ψ z)) (fun m l => uxx m l (spaceMap Ψ z))
  have e : chainDT ut Ψ z + ∑ i, ∑ j, invA (fun m l => a m l (spaceMap Ψ z)) (R z.2) i j *
          chainDXX ux uxx Ψ DΨ i j z +
        ∑ i, invB (fun m l => a m l (spaceMap Ψ z)) (fun m => b m (spaceMap Ψ z)) (R z.2)
          (fun p q m => d2Phi DΨ p q m z.2) i * chainDX ux Ψ DΨ i z +
        c (spaceMap Ψ z) * u (spaceMap Ψ z) =
      ut (spaceMap Ψ z) + (∑ m, ∑ l, a m l (spaceMap Ψ z) * uxx m l (spaceMap Ψ z) +
        ∑ m, b m (spaceMap Ψ z) * ux m (spaceMap Ψ z)) + c (spaceMap Ψ z) * u (spaceMap Ψ z) := by
    rw [key]
    simp only [chainDT, chainDX, chainDXX]
    ring
  rw [e, ← hP]
  ring

end ReactionDiffusionLib.ParabolicOblique.Flatten

end
