/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalSupersolution
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import ReactionDiffusionLib.LamLou.Internal.Ch01Gen.Operator

/-!
# Calculus for time averages of classical solutions

Tools for the time averages `w_t(x) = ∫_t^{t+1} u(x, s) ds` in the proof of Lam–Lou,
Corollary 1.2.4 (second part):

* continuity and differentiation of parametric interval integrals
  (`continuousOn_intervalIntegral_of_continuousOn`,
  `hasFDerivAt_intervalIntegral_of_continuousOn`);
* a classical solution on `Ω_T` for every `T > 0` is `C^{2,1}` on the open set `Ω × (0, ∞)`
  (`isC21On_of_classical`) and satisfies `u_t + L u = f(x, t, u, Du)` at every point of it
  (`parabolicOp_eq_of_classical`).

## Main statements

* `continuousOn_intervalIntegral_of_continuousOn`
* `hasFDerivAt_intervalIntegral_of_continuousOn`
* `isC21On_of_classical`
* `parabolicOp_eq_of_classical`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Lim

open Filter Set Topology Metric MeasureTheory
open scoped Interval

/-! ### Parametric interval integrals -/

/-- A parametric interval integral of a function continuous on `K × [t₁, t₂]` is continuous
on `K`. -/
theorem continuousOn_intervalIntegral_of_continuousOn {X G : Type*} [TopologicalSpace X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {K : Set X} {F : X → ℝ → G} {t₁ t₂ : ℝ}
    (h12 : t₁ ≤ t₂) (hF : ContinuousOn (fun z : X × ℝ => F z.1 z.2) (K ×ˢ Icc t₁ t₂)) :
    ContinuousOn (fun x => ∫ s in t₁..t₂, F x s) K := by
  rw [continuousOn_iff_continuous_domRestrict]
  set G' : K → ℝ → G := fun x s => F x (projIcc t₁ t₂ h12 s) with hG'
  have hmap : Continuous fun z : K × ℝ => ((z.1 : X), (projIcc t₁ t₂ h12 z.2 : ℝ)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
  have hG : Continuous (Function.uncurry G') :=
    hF.comp_continuous hmap fun z => ⟨z.1.2, (projIcc t₁ t₂ h12 z.2).2⟩
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hG t₁ t₂).congr fun x => ?_
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le h12] at hs
  simp only [hG', projIcc_of_mem h12 hs]

/-- **Differentiation under the integral sign** on an open set `U`, for a derivative continuous
on `U × [t₁, t₂]`. -/
theorem hasFDerivAt_intervalIntegral_of_continuousOn {H G : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [ProperSpace H] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {U : Set H} (hU : IsOpen U) {F : H → ℝ → G} {F' : H → ℝ → H →L[ℝ] G} {t₁ t₂ : ℝ}
    (h12 : t₁ ≤ t₂) (hF : ContinuousOn (fun z : H × ℝ => F z.1 z.2) (U ×ˢ Icc t₁ t₂))
    (hF' : ContinuousOn (fun z : H × ℝ => F' z.1 z.2) (U ×ˢ Icc t₁ t₂))
    (hd : ∀ x ∈ U, ∀ s ∈ Icc t₁ t₂, HasFDerivAt (fun y => F y s) (F' x s) x)
    {x₀ : H} (hx₀ : x₀ ∈ U) :
    HasFDerivAt (fun x => ∫ s in t₁..t₂, F x s) (∫ s in t₁..t₂, F' x₀ s) x₀ := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  have hr2 : 0 < r / 2 := half_pos hr
  have hKU : closedBall x₀ (r / 2) ×ˢ Icc t₁ t₂ ⊆ U ×ˢ Icc t₁ t₂ :=
    prod_mono ((closedBall_subset_ball (by linarith)).trans hrU) le_rfl
  obtain ⟨C, hC⟩ :=
    ((isCompact_closedBall x₀ (r / 2)).prod isCompact_Icc).exists_bound_of_continuousOn
      (hF'.mono hKU)
  have hmem : ∀ x ∈ ball x₀ (r / 2), x ∈ U := fun x hx =>
    hrU (ball_subset_ball (by linarith) hx)
  have hIoc : Ι t₁ t₂ ⊆ Icc t₁ t₂ := by
    rw [uIoc_of_le h12]
    exact Ioc_subset_Icc_self
  have hcont : ∀ x ∈ U, ContinuousOn (F x) (Icc t₁ t₂) := fun x hx =>
    hF.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs => ⟨hx, hs⟩
  have hcont' : ∀ x ∈ U, ContinuousOn (F' x) (Icc t₁ t₂) := fun x hx =>
    hF'.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs => ⟨hx, hs⟩
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => C)
    (ball_mem_nhds x₀ hr2) ?_ ((hcont x₀ hx₀).intervalIntegrable_of_Icc h12)
    (((hcont' x₀ hx₀).mono hIoc).aestronglyMeasurable measurableSet_uIoc) ?_
    intervalIntegrable_const ?_
  · filter_upwards [ball_mem_nhds x₀ hr2] with x hx
    exact ((hcont x (hmem x hx)).mono hIoc).aestronglyMeasurable measurableSet_uIoc
  · exact Eventually.of_forall fun s hs x hx =>
      hC (x, s) ⟨ball_subset_closedBall hx, hIoc hs⟩
  · exact Eventually.of_forall fun s hs x hx => hd x (hmem x hx) s (hIoc hs)

/-! ### Classical solutions on `Ω × (0, ∞)` -/

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- Space slices of functions with the same germ at `Y` have the same germ at `Y.1`. -/
theorem slice_eventuallyEq {θ u : E × ℝ → ℝ} {Y : E × ℝ} (h : θ =ᶠ[𝓝 Y] u) :
    (fun y => θ (y, Y.2)) =ᶠ[𝓝 Y.1] fun y => u (y, Y.2) :=
  ((continuous_id.prodMk continuous_const).tendsto' Y.1 Y rfl).eventually h

variable {Ω : Set E} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E} {c : E × ℝ → ℝ}
  {f : E × ℝ → ℝ → E → ℝ} {u : E × ℝ → ℝ}

/-- A local representative of a classical subsolution agrees with `u` near interior points of
`Ω × (0, T)`. -/
theorem eventuallyEq_of_eqOn (hΩ : IsOpen Ω) {T : ℝ} {X : E × ℝ} (hX : X ∈ Ω ×ˢ Ioo 0 T)
    {V : Set (E × ℝ)} {θ : E × ℝ → ℝ} (hθ : IsC21On V θ) (hXV : X ∈ V)
    (heq : EqOn θ u (V ∩ (Ω ×ˢ Ioc 0 T))) : θ =ᶠ[𝓝 X] u := by
  filter_upwards [hθ.1.mem_nhds hXV, (hΩ.prod isOpen_Ioo).mem_nhds hX] with Y hY hY'
  exact heq ⟨hY, hY'.1, hY'.2.1, hY'.2.2.le⟩

/-- A local representative at every point of `Ω × (0, ∞)` of a classical subsolution on
`Ω_T` for every `T > 0`. -/
theorem exists_eventuallyEq_of_classical (hΩ : IsOpen Ω)
    (hsub : ∀ T : ℝ, 0 < T → IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) a b c f u)
    {X : E × ℝ} (hX : X ∈ Ω ×ˢ Ioi 0) :
    ∃ V : Set (E × ℝ), X ∈ V ∧ ∃ θ : E × ℝ → ℝ, IsC21On V θ ∧ θ =ᶠ[𝓝 X] u ∧
      parabolicOp a b c θ X ≤ f X (θ X) (gradient (fun y => θ (y, X.2)) X.1) := by
  have hX2 : (0 : ℝ) < X.2 := hX.2
  obtain ⟨V, hXV, θ, hθ, heq, hineq⟩ := hsub (X.2 + 1) (by linarith) X
    ⟨hX.1, hX2, by linarith⟩
  exact ⟨V, hXV, θ, hθ, eventuallyEq_of_eqOn hΩ ⟨hX.1, hX2, by linarith⟩ hθ hXV heq, hineq⟩

/-- A classical subsolution on `Ω_T` for every `T > 0` is `C^{2,1}` on `Ω × (0, ∞)`. -/
theorem isC21On_of_classical (hΩ : IsOpen Ω)
    (hsub : ∀ T : ℝ, 0 < T → IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) a b c f u) :
    IsC21On (Ω ×ˢ Ioi 0) u := by
  refine ⟨hΩ.prod isOpen_Ioi, fun X hX => ?_, fun X hX => ?_, fun X hX => ?_⟩
  · obtain ⟨V, hXV, θ, hθ, hev, -⟩ := exists_eventuallyEq_of_classical hΩ hsub hX
    exact ((hθ.2.1.contDiffAt (hθ.1.mem_nhds hXV)).congr_of_eventuallyEq
      hev.symm).contDiffWithinAt
  · obtain ⟨V, hXV, θ, hθ, hev, -⟩ := exists_eventuallyEq_of_classical hΩ hsub hX
    exact (hθ.2.2.1 X hXV).congr_of_eventuallyEq (slice_eventuallyEq hev).fderiv.symm
  · obtain ⟨V, hXV, θ, hθ, hev, -⟩ := exists_eventuallyEq_of_classical hΩ hsub hX
    refine ContinuousAt.continuousWithinAt ?_
    refine (hθ.2.2.2.continuousAt (hθ.1.mem_nhds hXV)).congr ?_
    filter_upwards [hev.eventually_nhds] with Y hY
    exact (slice_eventuallyEq hY).fderiv.fderiv_eq

/-- A classical solution on `Ω_T` for every `T > 0` satisfies `u_t + L u = f(X, u, Du)` at
every point of `Ω × (0, ∞)`. -/
theorem parabolicOp_eq_of_classical (hΩ : IsOpen Ω)
    (hsub : ∀ T : ℝ, 0 < T → IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) a b c f u)
    (hsup : ∀ T : ℝ, 0 < T → IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) a b c f u)
    {X : E × ℝ} (hX : X ∈ Ω ×ˢ Ioi 0) :
    parabolicOp a b c u X = f X (u X) (gradient (fun y => u (y, X.2)) X.1) := by
  have hX2 : (0 : ℝ) < X.2 := hX.2
  obtain ⟨-, -, θ, -, hev, hle⟩ := exists_eventuallyEq_of_classical hΩ hsub hX
  obtain ⟨V', hXV', θ', hθ', heq', hge⟩ := hsup (X.2 + 1) (by linarith) X
    ⟨hX.1, hX2, by linarith⟩
  have hev' := eventuallyEq_of_eqOn hΩ ⟨hX.1, hX2, by linarith⟩ hθ' hXV' heq'
  rw [Ch01Gen.parabolicOp_congr hev, hev.eq_of_nhds, gradient,
    (slice_eventuallyEq hev).fderiv_eq] at hle
  rw [Ch01Gen.parabolicOp_congr hev', hev'.eq_of_nhds, gradient,
    (slice_eventuallyEq hev').fderiv_eq] at hge
  rw [gradient]
  exact le_antisymm hle hge

end ReactionDiffusionLib.LamLou.Internal.Ch01Lim

end
