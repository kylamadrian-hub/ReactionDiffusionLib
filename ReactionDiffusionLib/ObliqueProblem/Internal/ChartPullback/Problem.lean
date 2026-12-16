/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.ChartPullback.Coefficients

/-!
# The oblique problem in a boundary-flattening chart

Let `ch : C2AlphaChart (Nat.succ_pos m) Ω α` be a standardized `C^{2,α}` boundary chart (so `∂Ω`
is flattened to `{y₀ = 0}` and `Ω` to `{y₀ > 0}`). Let `u` be `C²` in `Ω` and let
`Du* : ℝⁿ → (ℝⁿ →L ℝ)` be a continuous extension of `Du` to `closure Ω`, with which the oblique
condition `Du*(x) β(x) + γ(x) u(x) = ψ(x)` is imposed on `∂Ω`.

With `v = u ∘ Ψ`, the transformed derivative extension is `Dv*(y) = Du*(Ψ y) ∘ DΨ(y)`
(`pullbackDu`). We show that `(v, Dv*)` solves the transformed problem:

* `pullbackDu_apply_pullbackBeta`: `Dv*(y) β̃(y) = Du*(Ψ y) β(Ψ y)` on `ball 0 (2ρ)`, so the
  oblique condition becomes `Dv* β̃ + γ̃ v = ψ̃` on the flattened boundary
  (`pullback_oblique_boundary_eq`);
* `pullbackDu_eqOn_fderiv`, `continuousOn_pullbackDu`: `Dv*` agrees with `Dv` in the half ball
  and is continuous up to the flat boundary;
* `pullback_obliqueProblem`: the operator part transforms through PaperLib's
  `pullbackA`, `pullbackB`, `pullbackC` (`TauCeti.PDE.pullback_nonDivergenceOp_eq`).

Ellipticity and `C^{0,α}` bounds of the transformed operator coefficients are PaperLib's
`TauCeti.PDE.pullbackA_uniformlyElliptic` and `TauCeti.PDE.exists_pullback_coeff_bounds`; the
transformed boundary coefficients are treated in
`ReactionDiffusionLib.ObliqueProblem.Internal.ChartPullback.Coefficients`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem

open Set Metric Filter Topology TauCeti.PDE
open scoped NNReal

variable {m : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}

/-- The derivative extension pulled back along a boundary chart:
`Dv*(y) = Du*(Ψ y) ∘ DΨ(y)`. -/
@[expose] def pullbackDu (ch : C2AlphaChart (Nat.succ_pos m) Ω α)
    (Du : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
    (y : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
  (Du (ch.Ψ y)).comp (fderiv ℝ ch.Ψ y)

/-- The transformed oblique derivative: `Dv*(y) β̃(y) = Du*(Ψ y) β(Ψ y)`. -/
theorem pullbackDu_apply_pullbackBeta (ch : C2AlphaChart (Nat.succ_pos m) Ω α)
    (Du : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
    (β : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ ball 0 (2 * ch.ρ)) :
    pullbackDu ch Du y (pullbackBeta ch β y) = Du (ch.Ψ y) (β (ch.Ψ y)) := by
  have h := congrArg (fun T ↦ T (β (ch.Ψ y))) (chart_fderiv_Ψ_comp_fderiv_Φ ch hy)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
  simp only [pullbackDu, pullbackBeta, ContinuousLinearMap.comp_apply, h]

/-- In the half ball, `Dv*` is the derivative of `v = u ∘ Ψ`. -/
theorem pullbackDu_eqOn_fderiv (hΩ : IsOpen Ω) (ch : C2AlphaChart (Nat.succ_pos m) Ω α)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {Du : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
    (hu : DifferentiableOn ℝ u Ω) (hDu : EqOn Du (fderiv ℝ u) Ω) :
    EqOn (pullbackDu ch Du) (fderiv ℝ (u ∘ ch.Ψ)) (ball 0 (2 * ch.ρ) ∩ HalfSpace m) := by
  intro y hy
  have hxΩ : ch.Ψ y ∈ Ω := (ch.mem_Ω_iff_pos hy.1).mpr (by simpa [mem_sdHalf] using hy.2)
  have huΨ : DifferentiableAt ℝ u (ch.Ψ y) := hu.differentiableAt (hΩ.mem_nhds hxΩ)
  have hΨ : DifferentiableAt ℝ ch.Ψ y :=
    (ch.hΨ_cd.contDiffAt (isOpen_ball.mem_nhds hy.1)).differentiableAt two_ne_zero
  rw [fderiv_comp y huΨ hΨ, pullbackDu, hDu hxΩ]

/-- If `Du*` is continuous on `closure Ω`, then `Dv*` is continuous on
`ball 0 (2ρ) ∩ {y₀ ≥ 0}`. -/
theorem continuousOn_pullbackDu (ch : C2AlphaChart (Nat.succ_pos m) Ω α)
    {Du : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
    (hDu : ContinuousOn Du (closure Ω)) :
    ContinuousOn (pullbackDu ch Du) (ball 0 (2 * ch.ρ) ∩ {y | 0 ≤ y 0}) := by
  have hmaps : MapsTo ch.Ψ (ball 0 (2 * ch.ρ) ∩ {y | 0 ≤ y 0}) (closure Ω) := fun y hy ↦
    (ch.mem_closure_iff_nonneg hy.1).2 hy.2
  have h1 : ContinuousOn (fun y ↦ Du (ch.Ψ y)) (ball 0 (2 * ch.ρ) ∩ {y | 0 ≤ y 0}) :=
    hDu.comp (ch.hΨ_cd.continuousOn.mono inter_subset_left) hmaps
  have h2 : ContinuousOn (fderiv ℝ ch.Ψ) (ball 0 (2 * ch.ρ) ∩ {y | 0 ≤ y 0}) :=
    (ch.hΨ_cd.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).mono inter_subset_left
  exact h1.clm_comp h2

/-- If `u` is continuous on `closure Ω`, then `v = u ∘ Ψ` is continuous on
`ball 0 (2ρ) ∩ {y₀ ≥ 0}`. -/
theorem continuousOn_comp_chart (ch : C2AlphaChart (Nat.succ_pos m) Ω α)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hu : ContinuousOn u (closure Ω)) :
    ContinuousOn (u ∘ ch.Ψ) (ball 0 (2 * ch.ρ) ∩ {y | 0 ≤ y 0}) :=
  hu.comp (ch.hΨ_cd.continuousOn.mono inter_subset_left) fun _ hy ↦
    (ch.mem_closure_iff_nonneg hy.1).2 hy.2

/-- **The oblique condition in the chart.** If `Du*(x) β(x) + γ(x) u(x) = ψ(x)` on
`∂Ω ∩ U`, then `Dv*(y) β̃(y) + γ̃(y) v(y) = ψ̃(y)` on the flattened boundary
`ball 0 (2ρ) ∩ {y₀ = 0}`, where `v = u ∘ Ψ`. -/
theorem pullback_oblique_boundary_eq (hΩ : IsOpen Ω) (ch : C2AlphaChart (Nat.succ_pos m) Ω α)
    {u γ ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {Du : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
    {β : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hbc : ∀ x ∈ frontier Ω ∩ ch.U, Du x (β x) + γ x * u x = ψ x)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ ball 0 (2 * ch.ρ)) (hy0 : y 0 = 0) :
    pullbackDu ch Du y (pullbackBeta ch β y) + pullbackC ch γ y * (u ∘ ch.Ψ) y =
      pullbackC ch ψ y := by
  rw [pullbackDu_apply_pullbackBeta ch Du β hy, pullbackC_apply, pullbackC_apply,
    Function.comp_apply]
  exact hbc _ ⟨(chart_Ψ_mem_frontier_iff hΩ ch hy).2 hy0, ch.hΨ_maps hy⟩

/-- **The oblique problem in a boundary chart.** Let `u ∈ C²(Ω)` solve
`Σ aᵢⱼ Dᵢⱼu + b · Du + c u = f` in `Ω`, with a derivative extension `Du*` continuous on
`closure Ω` and equal to `Du` in `Ω`, and the oblique condition `Du* β + γ u = ψ` on
`∂Ω ∩ U`. Then `v = u ∘ Ψ` and `Dv* = pullbackDu ch Du*` satisfy, on the half ball
`S = ball 0 (2ρ) ∩ {y₀ > 0}` and its flat boundary `T = ball 0 (2ρ) ∩ {y₀ = 0}`:
`v ∈ C²(S)`, the transformed equation with coefficients `pullbackA`, `pullbackB`, `pullbackC`
and right-hand side `f ∘ Ψ` in `S`, `Dv* = Dv` in `S`, `Dv*` continuous on `S ∪ T`, and the
transformed oblique condition `Dv* β̃ + γ̃ v = ψ̃` on `T`. -/
theorem pullback_obliqueProblem (hΩ : IsOpen Ω) (ch : C2AlphaChart (Nat.succ_pos m) Ω α)
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {b β : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {c f u γ ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {Du : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (hLu : ∀ x ∈ Ω, nonDivergenceOp a b c u x = f x)
    (hDu : EqOn Du (fderiv ℝ u) Ω) (hDuc : ContinuousOn Du (closure Ω))
    (hbc : ∀ x ∈ frontier Ω ∩ ch.U, Du x (β x) + γ x * u x = ψ x) :
    ContDiffOn ℝ 2 (u ∘ ch.Ψ) (ball 0 (2 * ch.ρ) ∩ HalfSpace m) ∧
    (∀ y ∈ ball 0 (2 * ch.ρ) ∩ HalfSpace m,
      nonDivergenceOp (pullbackA ch a) (pullbackB ch a b) (pullbackC ch c) (u ∘ ch.Ψ) y =
        pullbackC ch f y) ∧
    EqOn (pullbackDu ch Du) (fderiv ℝ (u ∘ ch.Ψ)) (ball 0 (2 * ch.ρ) ∩ HalfSpace m) ∧
    ContinuousOn (pullbackDu ch Du) (ball 0 (2 * ch.ρ) ∩ {y | 0 ≤ y 0}) ∧
    (∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (2 * ch.ρ), y 0 = 0 →
      pullbackDu ch Du y (pullbackBeta ch β y) + pullbackC ch γ y * (u ∘ ch.Ψ) y =
        pullbackC ch ψ y) := by
  have hmaps : MapsTo ch.Ψ (ball 0 (2 * ch.ρ) ∩ HalfSpace m) Ω := fun y hy ↦
    (ch.mem_Ω_iff_pos hy.1).mpr (by simpa [mem_sdHalf] using hy.2)
  refine ⟨hu.comp (ch.hΨ_cd.mono inter_subset_left) hmaps, fun y hy ↦ ?_,
    pullbackDu_eqOn_fderiv hΩ ch (hu.differentiableOn two_ne_zero) hDu,
    continuousOn_pullbackDu ch hDuc, fun y hy hy0 ↦ pullback_oblique_boundary_eq hΩ ch hbc hy hy0⟩
  rw [pullback_nonDivergenceOp_eq ch hΩ hu hy, pullbackC_apply]
  exact hLu _ (hmaps hy)

/-! ### Bridge to the last-coordinate convention -/

/-- The coordinate swap exchanging `y₀` and `y_m` in `ℝ^{m+1}`. Composing a chart with it
converts PaperLib's convention (boundary `{y₀ = 0}`) to the convention in which the boundary is
`{y (Fin.last m) = 0}`. -/
@[expose] def swapZeroLast (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 (Fin.last m))

/-- The last coordinate after the swap is the zeroth coordinate before it. -/
theorem swapZeroLast_apply_last (v : EuclideanSpace ℝ (Fin (m + 1))) :
    swapZeroLast m v (Fin.last m) = v 0 := by
  simp [swapZeroLast, LinearIsometryEquiv.piLpCongrLeft_apply]

/-- The zeroth coordinate after the swap is the last coordinate before it. -/
theorem swapZeroLast_apply_zero (v : EuclideanSpace ℝ (Fin (m + 1))) :
    swapZeroLast m v 0 = v (Fin.last m) := by
  simp [swapZeroLast, LinearIsometryEquiv.piLpCongrLeft_apply]

end ReactionDiffusionLib.ObliqueProblem
