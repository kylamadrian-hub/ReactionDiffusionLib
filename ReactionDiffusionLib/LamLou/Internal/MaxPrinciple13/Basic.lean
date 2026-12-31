/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenStrictSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSupersolution
import ReactionDiffusionLib.LamLou.Internal.GenMaxPrinciple.Dichotomy
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic

/-!
# Helper lemmas for Lam–Lou, Remarks 1.3.8 and 1.3.11

* `genSupersolution_of_genStrictSupersolution`: a strict generalized supersolution is a
  generalized supersolution (Remark 1.1.2(1), Definition 1.2.2).
* `not_genSubsolution_of_genStrictSupersolution`: at an interior point a function cannot be both
  a generalized subsolution (`L w ≤ μ w`) and a strict generalized supersolution (`L w > μ w`):
  the two touching functions `θ ≤ w ≤ θ'` give a local maximum of `θ - θ'` at which
  `aⁱʲDᵢⱼ(θ - θ') + bⁱDᵢ(θ - θ') > 0`.
* `setting_inv_smul`: the standing setting of Chapter 1 is preserved when the coefficients
  `a, b, c` are divided by a continuous function `β > 0` on `Ω̄` (Remark 1.3.8).

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Definition 1.2.2, p. 10; Remark 1.3.8, p. 16; Remark 1.3.11, p. 19.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.MaxPrinciple13

open Filter Set Topology TauCeti.PDE

variable {N : ℕ} {Ω D : Set (EuclideanSpace ℝ (Fin N))}
  {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) → ℝ}

/-- A strict generalized supersolution is a generalized supersolution. -/
theorem genSupersolution_of_genStrictSupersolution {μ : ℝ} {w : EuclideanSpace ℝ (Fin N) → ℝ}
    (hw : IsObliqueGenStrictSupersolution Ω D a b c p p0 μ w) :
    IsObliqueGenSupersolution Ω D a b c p p0 μ w := by
  intro x₀ hx₀
  obtain ⟨V, hV, hx₀V, θ, hθ, hle, heq, hL, hB⟩ := hw x₀ hx₀
  exact ⟨V, hV, hx₀V, θ, hθ, hle, heq, fun h ↦ (hL h).le, hB⟩

/-- At an interior point `x₀` of an open set `D` on which `a` is positive semidefinite, `w`
cannot be both a generalized subsolution and a strict generalized supersolution of
`L w = μ w`. -/
theorem not_genSubsolution_of_genStrictSupersolution (hD : IsOpen D)
    (hell : ∀ x ∈ D, ∀ ξ : EuclideanSpace ℝ (Fin N), 0 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    {μ : ℝ} {w : EuclideanSpace ℝ (Fin N) → ℝ} {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ D)
    (hsub : IsObliqueGenSubsolution Ω D a b c p p0 μ w)
    (hsup : IsObliqueGenStrictSupersolution Ω D a b c p p0 μ w) : False := by
  obtain ⟨V₁, hV₁, hx₁, θ₁, hθ₁, hle₁, heq₁, hL₁, -⟩ := hsub x₀ (Or.inl hx₀)
  obtain ⟨V₂, hV₂, hx₂, θ₂, hθ₂, hle₂, heq₂, hL₂, -⟩ := hsup x₀ (Or.inl hx₀)
  have h₁ : ContDiffAt ℝ 2 θ₁ x₀ := hθ₁.contDiffAt (hV₁.mem_nhds hx₁)
  have h₂ : ContDiffAt ℝ 2 θ₂ x₀ := hθ₂.contDiffAt (hV₂.mem_nhds hx₂)
  have hmax : IsLocalMax (θ₁ - θ₂) x₀ := by
    filter_upwards [hV₁.mem_nhds hx₁, hV₂.mem_nhds hx₂, hD.mem_nhds hx₀] with x hxV₁ hxV₂ hxD
    have := hle₁ x ⟨hxV₁, subset_closure hxD⟩
    have := hle₂ x ⟨hxV₂, subset_closure hxD⟩
    simp only [Pi.sub_apply]
    linarith
  have hA : ∀ ξ : EuclideanSpace ℝ (Fin N), 0 ≤ (a x₀).toQuadraticForm' ξ := fun ξ ↦ by
    rw [Internal.toQuadraticForm'_eq_sum']
    exact hell x₀ hx₀ ξ
  refine not_isLocalMax_of_sum_mul_fderiv_fderiv_add_fderiv_pos (v := b x₀) hA (h₁.sub h₂) ?_ hmax
  have hop := nonDivergenceOp_sub a b c h₁ h₂
  rw [nonDivergenceOp_apply] at hop
  have h0 : (θ₁ - θ₂) x₀ = 0 := by simp [heq₁, heq₂]
  rw [h0, mul_zero, add_zero] at hop
  have h₃ := hL₁ hx₀
  have h₄ := hL₂ hx₀
  rw [heq₁] at h₃
  rw [heq₂] at h₄
  change 0 < ∑ i, ∑ j, a x₀ i j * fderiv ℝ (fderiv ℝ (θ₁ - θ₂)) x₀ (EuclideanSpace.single i 1)
    (EuclideanSpace.single j 1) + fderiv ℝ (θ₁ - θ₂) x₀ (b x₀)
  linarith

/-- **Remark 1.3.8, transfer of the setting.** If `β ∈ C(Ω̄)` is positive on `Ω̄`, the
coefficients `(β⁻¹ a, β⁻¹ b, β⁻¹ c)` satisfy the standing setting of Chapter 1 whenever
`(a, b, c)` do (with the same `p`, `p_0`). -/
theorem setting_inv_smul (hset : IsObliqueEllipticSetting Ω a b c p p0)
    {β : EuclideanSpace ℝ (Fin N) → ℝ} (hβ_cont : ContinuousOn β (closure Ω))
    (hβ_pos : ∀ x ∈ closure Ω, 0 < β x) :
    IsObliqueEllipticSetting Ω (fun x ↦ (β x)⁻¹ • a x) (fun x ↦ (β x)⁻¹ • b x)
      (fun x ↦ (β x)⁻¹ * c x) p p0 := by
  obtain ⟨hΩ, ha, hb, hc, ⟨lam0, hlam0, hell⟩, hp, hp0⟩ := hset
  have hinv : ContinuousOn (fun x ↦ (β x)⁻¹) (closure Ω) :=
    hβ_cont.inv₀ fun x hx ↦ (hβ_pos x hx).ne'
  have hcpt : IsCompact (closure Ω) :=
    (isSmoothConnectedDomain_iff.mp hΩ).1.isBounded.isCompact_closure
  obtain ⟨M, hM⟩ := hcpt.bddAbove_image hβ_cont
  refine ⟨hΩ, hinv.smul ha, hinv.smul hb, hinv.mul hc, ⟨lam0 / max M 1, by positivity, ?_⟩,
    hp, hp0⟩
  intro x hx ξ
  have hβx := hβ_pos x (subset_closure hx)
  have hβM : β x ≤ max M 1 := (hM ⟨x, subset_closure hx, rfl⟩).trans (le_max_left _ _)
  have hsum : ∑ i, ∑ j, ((β x)⁻¹ • a x) i j * ξ i * ξ j =
      (β x)⁻¹ * ∑ i, ∑ j, a x i j * ξ i * ξ j := by
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]
  have h1 := hell x hx ξ
  have hξ : 0 ≤ lam0 * ‖ξ‖ ^ 2 := by positivity
  calc lam0 / max M 1 * ‖ξ‖ ^ 2 = (max M 1)⁻¹ * (lam0 * ‖ξ‖ ^ 2) := by ring
    _ ≤ (β x)⁻¹ * (lam0 * ‖ξ‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (inv_anti₀ hβx hβM) hξ
    _ ≤ (β x)⁻¹ * ∑ i, ∑ j, a x i j * ξ i * ξ j :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hβx.le)

end ReactionDiffusionLib.LamLou.Internal.MaxPrinciple13

end
