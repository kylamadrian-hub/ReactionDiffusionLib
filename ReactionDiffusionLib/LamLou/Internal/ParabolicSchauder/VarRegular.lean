/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder.VarInterior
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Hölder continuity of `D²u` and `u_t` with variable coefficients (internal)

Under the hypotheses of `exists_parabolicC2Holder_local`, the spatial Hessian (componentwise)
and the time derivative of `u` are parabolically `α`-Hölder (Chen's parabolic distance) on the
cylinder `B(x₀, r) × (t₀ − h, t₀ + h)`: the interior parabolic Schauder regularity
`u ∈ C^{2+α,1+α/2}_{loc}` for classical solutions of `u_t = aⁱʲ ∂ᵢ∂ⱼu + bⁱ ∂ᵢu + c u + f` with
locally Hölder coefficients and source (Ladyzhenskaya–Solonnikov–Ural'ceva, Ch. IV §10).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder.parHolderOn_hessian_time_local`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder

open Set Metric Filter Topology TauCeti TauCeti.ParabolicSpaceTime TauCeti.ParabolicC2HolderSpace
  ReactionDiffusionLib.ParabolicEmbedding
open scoped NNReal

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

local notation "𝐞" i => EuclideanSpace.single i (1 : ℝ)

/-- The slab distance is at most twice Chen's parabolic distance. -/
theorem dist_slabMk_le {T : ℝ} (t₁ : ℝ) (x y : E) (τ σ : Icc (0 : ℝ) T) :
    dist (slabMk x τ) (slabMk y σ) ≤
      2 * parabolicDist (x, (τ : ℝ) + t₁) (y, (σ : ℝ) + t₁) := by
  rw [Subtype.dist_eq, dist_eq, space_slabMk, space_slabMk, time_slabMk, time_slabMk,
    dist_eq_norm]
  have h1 : ‖x - y‖ ≤ parabolicDist (x, (τ : ℝ) + t₁) (y, (σ : ℝ) + t₁) := le_max_left _ _
  have h2 : Real.sqrt |(τ : ℝ) - σ| ≤ parabolicDist (x, (τ : ℝ) + t₁) (y, (σ : ℝ) + t₁) := by
    have : Real.sqrt |((τ : ℝ) + t₁) - ((σ : ℝ) + t₁)| ≤
        parabolicDist (x, (τ : ℝ) + t₁) (y, (σ : ℝ) + t₁) := le_max_right _ _
    simpa using this
  linarith

/-- A Tau Ceti Hölder function on the slab, read along `(x, t) ↦ (x, t − t₁)`, is parabolically
Hölder for Chen's distance. -/
theorem parHolderOn_of_holderSpace {T : ℝ} {α : ℝ≥0} (t₁ : ℝ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (H : HolderSpace α (@slab E 0 T) F) (ℓ : F →L[ℝ] ℝ)
    {S : Set (E × ℝ)} (τ : E × ℝ → Icc (0 : ℝ) T) (hτ : ∀ X ∈ S, (τ X : ℝ) = X.2 - t₁)
    {φ : E × ℝ → ℝ} (hφ : ∀ X ∈ S, φ X = ℓ (H (slabMk X.1 (τ X)))) :
    ParHolderOn α S φ := by
  obtain ⟨C, hC⟩ := H.memHolder
  refine ⟨‖ℓ‖ * C * 2 ^ (α : ℝ), fun X hX Y hY ↦ ?_⟩
  rw [hφ X hX, hφ Y hY, ← map_sub, ← Real.norm_eq_abs]
  have hd := hC.dist_le (slabMk X.1 (τ X)) (slabMk Y.1 (τ Y))
  rw [dist_eq_norm] at hd
  have hle := dist_slabMk_le t₁ X.1 Y.1 (τ X) (τ Y)
  rw [hτ X hX, hτ Y hY, sub_add_cancel, sub_add_cancel] at hle
  have hp0 := parabolicDist_nonneg X Y
  have hpα : (dist (slabMk X.1 (τ X)) (slabMk Y.1 (τ Y))) ^ (α : ℝ) ≤
      2 ^ (α : ℝ) * parabolicDist X Y ^ (α : ℝ) := by
    rw [← Real.mul_rpow (by norm_num) hp0]
    exact Real.rpow_le_rpow dist_nonneg hle α.2
  calc ‖ℓ (H (slabMk X.1 (τ X)) - H (slabMk Y.1 (τ Y)))‖
      ≤ ‖ℓ‖ * ‖H (slabMk X.1 (τ X)) - H (slabMk Y.1 (τ Y))‖ := ℓ.le_opNorm _
    _ ≤ ‖ℓ‖ * (C * dist (slabMk X.1 (τ X)) (slabMk Y.1 (τ Y)) ^ (α : ℝ)) :=
        mul_le_mul_of_nonneg_left (by simpa using hd) (norm_nonneg _)
    _ ≤ ‖ℓ‖ * (C * (2 ^ (α : ℝ) * parabolicDist X Y ^ (α : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpα C.2) (norm_nonneg _)
    _ = ‖ℓ‖ * C * 2 ^ (α : ℝ) * parabolicDist X Y ^ (α : ℝ) := by ring

/-- **Interior Schauder regularity with variable coefficients.** Under the hypotheses of
`exists_parabolicC2Holder_local`, every component `∂ᵢ∂ⱼu` of the spatial Hessian and the time
derivative `u_t` are parabolically `α`-Hölder on `B(x₀, r) × (t₀ − h, t₀ + h)`. -/
theorem parHolderOn_hessian_time_local {U : Set (E × ℝ)} {u c f : E × ℝ → ℝ}
    {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E} (hu : IsC21On U u)
    {x₀ : E} {t₀ r h : ℝ} (hr : 0 < r) (hh : 0 < h)
    (hK : closedBall x₀ (3 * r) ×ˢ Icc (t₀ - 3 * h) (t₀ + h) ⊆ U)
    {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    (ha : ∀ i j, ParHolderOn α (closedBall x₀ (3 * r) ×ˢ Icc (t₀ - 3 * h) (t₀ + h))
      fun X ↦ a X i j)
    (hb : ∀ i, ParHolderOn α (closedBall x₀ (3 * r) ×ˢ Icc (t₀ - 3 * h) (t₀ + h))
      fun X ↦ b X i)
    (hc : ParHolderOn α (closedBall x₀ (3 * r) ×ˢ Icc (t₀ - 3 * h) (t₀ + h)) c)
    (hf : ParHolderOn α (closedBall x₀ (3 * r) ×ˢ Icc (t₀ - 3 * h) (t₀ + h)) f)
    (hell : ∃ lam : ℝ, 0 < lam ∧ ∀ X ∈ closedBall x₀ (3 * r) ×ˢ Icc (t₀ - 3 * h) (t₀ + h),
      ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j)
    (heq : ∀ X ∈ U, deriv (fun s ↦ u (X.1, s)) X.2 =
      ∑ i, ∑ j, a X i j * fderiv ℝ (fderiv ℝ fun y ↦ u (y, X.2)) X.1 (𝐞 i) (𝐞 j) +
        ∑ i, b X i * fderiv ℝ (fun y ↦ u (y, X.2)) X.1 (𝐞 i) + c X * u X + f X) :
    (∀ i j, ParHolderOn α (ball x₀ r ×ˢ Ioo (t₀ - h) (t₀ + h))
      fun X ↦ fderiv ℝ (fderiv ℝ fun y ↦ u (y, X.2)) X.1 (𝐞 i) (𝐞 j)) ∧
    ParHolderOn α (ball x₀ r ×ˢ Ioo (t₀ - h) (t₀ + h)) fun X ↦ deriv (fun s ↦ u (X.1, s)) X.2 := by
  obtain ⟨T, hT, hTr, v, hv⟩ :=
    exists_parabolicC2Holder_local hu hr hh hK hα₀ hα₁ ha hb hc hf hell heq
  set t₁ := t₀ - 2 * h with ht₁
  set Q := ball x₀ r ×ˢ Ioo (t₀ - h) (t₀ + h) with hQ
  have hmemI : ∀ t ∈ Ioo (t₀ - h) (t₀ + h), t - t₁ ∈ Icc (0 : ℝ) T := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmemO : ∀ t ∈ Ioo (t₀ - h) (t₀ + h), t - t₁ ∈ Ioo (0 : ℝ) T := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  classical
  let τ : E × ℝ → Icc (0 : ℝ) T := fun X ↦
    if hX : X.2 ∈ Ioo (t₀ - h) (t₀ + h) then ⟨X.2 - t₁, hmemI _ hX⟩ else ⟨0, le_rfl, hT.le⟩
  have hτ' : ∀ X (hX : X ∈ Q), τ X = ⟨X.2 - t₁, hmemI _ hX.2⟩ := fun X hX ↦ by
    simp only [τ, hX.2, ↓reduceDIte]
  have hτ : ∀ X ∈ Q, (τ X : ℝ) = X.2 - t₁ := fun X hX ↦ by rw [hτ' X hX]
  -- the Hessian
  have hhess : ∀ X ∈ Q, fderiv ℝ (fderiv ℝ fun y ↦ u (y, X.2)) X.1 =
      spatialSecondFDerivL v (slabMk X.1 (τ X)) := by
    intro X hX
    have hev : (fun y ↦ v (slabMk y (τ X))) =ᶠ[𝓝 X.1] fun y ↦ u (y, X.2) := by
      filter_upwards [isOpen_ball.mem_nhds hX.1] with y hy
      exact hv y hy X.2 hX.2 (τ X) (hτ X hX)
    rw [← hev.fderiv.fderiv_eq, v.fderiv_fderiv_eq]
  -- the time derivative
  have htime : ∀ X ∈ Q, deriv (fun s ↦ u (X.1, s)) X.2 = timeDerivL v (slabMk X.1 (τ X)) := by
    intro X hX
    have hev : (fun s ↦ timeExtension hT.le v X.1 (s - t₁)) =ᶠ[𝓝 X.2] fun s ↦ u (X.1, s) := by
      filter_upwards [isOpen_Ioo.mem_nhds hX.2] with s hs
      rw [show s - t₁ = ((⟨s - t₁, hmemI s hs⟩ : Icc (0 : ℝ) T) : ℝ) from rfl,
        timeExtension_of_mem]
      exact hv X.1 hX.1 s hs _ rfl
    rw [← hev.deriv_eq, deriv_comp_sub_const, hτ' X hX]
    exact v.deriv_eq X.1 ⟨X.2 - t₁, hmemI _ hX.2⟩ (hmemO _ hX.2)
  refine ⟨fun i j ↦ ?_, ?_⟩
  · exact parHolderOn_of_holderSpace t₁ (spatialSecondFDerivL v)
      ((ContinuousLinearMap.apply ℝ ℝ (𝐞 j)).comp (ContinuousLinearMap.apply ℝ _ (𝐞 i)))
      τ hτ (fun X hX ↦ by rw [hhess X hX]; rfl)
  · exact parHolderOn_of_holderSpace t₁ (timeDerivL v) (ContinuousLinearMap.id ℝ ℝ) τ hτ
      (fun X hX ↦ by rw [htime X hX]; rfl)

end ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder

end
