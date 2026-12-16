/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Portions copyright (c) 2026 The PaperLib contributors: `chart_coord_zero_at_frontier` and the
construction in `exists_c2AlphaChart_of_portion` are adapted from PaperLib
(PaperLib/Analysis/EllipticPDE/DomainGeometry.lean, `exists_c2AlphaChart`).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.DomainGeometry
public import ReactionDiffusionLib.GilbargTrudinger.Ch06_Schauder.IsC2AlphaBoundaryPortion

/-!
# Standardized charts at the points of a `C^{2,α}` boundary portion

Let `T` be a `C^{2,α}` boundary portion of the open set `Ω` (`IsC2AlphaBoundaryPortion`). Every
point `x₀ ∈ T` is the centre of a standardized chart `C2AlphaChart hn Ω α` (PaperLib's
`TauCeti.PDE.C2AlphaChart`) whose domain `U` meets `∂Ω` only in `T`
(`exists_c2AlphaChart_of_portion`). The construction is that of PaperLib's
`TauCeti.PDE.exists_c2AlphaChart` (which is stated for bounded `C^{2,α}` domains): translate the
given chart so that `x₀ ↦ 0`, shrink its domain to a ball, and bound its derivatives on compact
closed balls. As a consequence, `U ∩ Ω̄ ⊆ Ω ∪ T` (`chart_inter_closure_subset`).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem.NearBoundary

open Set Metric Filter Topology TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
open scoped NNReal

variable {n : ℕ} {hn : 0 < n} {α : ℝ≥0} {Ω T : Set (EuclideanSpace ℝ (Fin n))}

/-- At a boundary point `x₀ ∈ U`, the normal coordinate of a flattening map vanishes. -/
theorem chart_coord_zero_at_frontier {U : Set (EuclideanSpace ℝ (Fin n))}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hΩ : IsOpen Ω) (hU : IsOpen U) (hx₀U : x₀ ∈ U) (hx₀ : x₀ ∈ frontier Ω)
    (hΦc : ContinuousOn Φ U) (hmem : ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, hn⟩) :
    Φ x₀ ⟨0, hn⟩ = 0 := by
  have hnotΩ : x₀ ∉ Ω := by
    have := hx₀.2
    rwa [hΩ.interior_eq] at this
  have hle : Φ x₀ ⟨0, hn⟩ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    exact hnotΩ ((hmem x₀ hx₀U).mpr hpos)
  have hge : 0 ≤ Φ x₀ ⟨0, hn⟩ := by
    by_contra hlt
    push Not at hlt
    have hcont0 : ContinuousOn (fun x ↦ Φ x ⟨0, hn⟩) U :=
      (EuclideanSpace.proj (⟨0, hn⟩ : Fin n) :
        EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp_continuousOn hΦc
    have hopen : IsOpen (U ∩ {x | Φ x ⟨0, hn⟩ < 0}) :=
      hcont0.isOpen_inter_preimage hU isOpen_Iio
    obtain ⟨z, hzU, hzΩ⟩ := mem_closure_iff.mp hx₀.1 _ hopen ⟨hx₀U, hlt⟩
    have hpos : 0 < Φ z ⟨0, hn⟩ := (hmem z hzU.1).mp hzΩ
    have hneg : Φ z ⟨0, hn⟩ < 0 := hzU.2
    linarith
  linarith

/-- **Standardized chart at a point of a boundary portion.** Every `x₀ ∈ T` is the centre of a
standardized `C^{2,α}` chart of `Ω` whose domain meets `∂Ω` only in `T`. -/
theorem exists_c2AlphaChart_of_portion (hT : IsC2AlphaBoundaryPortion hn Ω T α)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀T : x₀ ∈ T) :
    ∃ c : C2AlphaChart hn Ω α, c.x₀ = x₀ ∧ c.U ∩ frontier Ω ⊆ T := by
  obtain ⟨hΩo, hTfr, hcharts⟩ := hT
  have hx₀ : x₀ ∈ frontier Ω := hTfr hx₀T
  obtain ⟨U₀, V₀, Φ₀, Ψ₀, K, hU₀, hV₀, hx₀U₀, hU₀T, hΦ₀m, hΨ₀m, hL₀, hR₀, hΦ₀cd, hΨ₀cd,
    hΦ₀hol, hΨ₀hol, hmem₀⟩ := hcharts x₀ hx₀T
  have h0coord : Φ₀ x₀ ⟨0, hn⟩ = 0 :=
    chart_coord_zero_at_frontier hΩo hU₀ hx₀U₀ hx₀ hΦ₀cd.continuousOn hmem₀
  set y₀ : EuclideanSpace ℝ (Fin n) := Φ₀ x₀
  let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ Φ₀ x - y₀
  let Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ Ψ₀ (y + y₀)
  let V₁ : Set (EuclideanSpace ℝ (Fin n)) := (fun y ↦ y + y₀) ⁻¹' V₀
  have hV₁ : IsOpen V₁ := hV₀.preimage (continuous_id.add continuous_const)
  have h0V₁ : (0 : EuclideanSpace ℝ (Fin n)) ∈ V₁ := by
    simp only [V₁, mem_preimage, zero_add, y₀]
    exact hΦ₀m hx₀U₀
  obtain ⟨r₁, hr₁, hr₁U₀⟩ := Metric.isOpen_iff.mp hU₀ x₀ hx₀U₀
  set r₂ : ℝ := r₁ / 2
  have hr₂ : 0 < r₂ := half_pos hr₁
  have hcb_U₀ : closedBall x₀ r₂ ⊆ U₀ :=
    (closedBall_subset_ball (half_lt_self hr₁)).trans hr₁U₀
  have hΨ_cont_V₁ : ContinuousOn Ψ V₁ :=
    hΨ₀cd.continuousOn.comp (continuous_id.add continuous_const).continuousOn (fun _ hy ↦ hy)
  have hΨ0 : Ψ 0 = x₀ := by simp only [Ψ, zero_add, y₀]; exact hL₀ hx₀U₀
  have hΨ_cont0 : ContinuousAt Ψ 0 := hΨ_cont_V₁.continuousAt (hV₁.mem_nhds h0V₁)
  have hnhds : V₁ ∩ Ψ ⁻¹' ball x₀ r₂ ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n)) :=
    Filter.inter_mem (hV₁.mem_nhds h0V₁)
      (hΨ_cont0.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [hΨ0]; exact mem_ball_self hr₂)))
  obtain ⟨R, hR, hRsub⟩ := Metric.mem_nhds_iff.mp hnhds
  set ρ : ℝ := R / 4
  have hρ : 0 < ρ := by positivity
  have h2ρ_lt_R : 2 * ρ < R := by dsimp only [ρ]; linarith
  have hcb_V₁ : closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ) ⊆ V₁ :=
    ((closedBall_subset_ball h2ρ_lt_R).trans hRsub).trans inter_subset_left
  have hcb_Ψ : MapsTo Ψ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ)) (ball x₀ r₂) :=
    ((closedBall_subset_ball h2ρ_lt_R).trans hRsub).trans inter_subset_right
  set U : Set (EuclideanSpace ℝ (Fin n)) := ball x₀ r₂ ∩ Φ ⁻¹' ball 0 (2 * ρ)
  have hU_sub_b : U ⊆ ball x₀ r₂ := inter_subset_left
  have hU_sub_U₀ : U ⊆ U₀ := hU_sub_b.trans (ball_subset_closedBall.trans hcb_U₀)
  have hΦ_cd_U₀ : ContDiffOn ℝ 2 Φ U₀ := hΦ₀cd.sub contDiffOn_const
  have hΨ_cd_V₁ : ContDiffOn ℝ 2 Ψ V₁ :=
    hΨ₀cd.comp (contDiffOn_id.add contDiffOn_const) (fun _ hy ↦ hy)
  have hU_open : IsOpen U := by
    have heq : U = ball x₀ r₂ ∩ (U₀ ∩ Φ ⁻¹' ball 0 (2 * ρ)) :=
      Subset.antisymm (fun _ hx ↦ ⟨hx.1, hcb_U₀ (ball_subset_closedBall hx.1), hx.2⟩)
        (fun _ hx ↦ ⟨hx.1, hx.2.2⟩)
    rw [heq]
    exact isOpen_ball.inter (hΦ_cd_U₀.continuousOn.isOpen_inter_preimage hU₀ isOpen_ball)
  have hΦx₀ : Φ x₀ = 0 := sub_self y₀
  have hx₀U : x₀ ∈ U :=
    ⟨mem_ball_self hr₂, by rw [mem_preimage, hΦx₀]; exact mem_ball_self (mul_pos two_pos hρ)⟩
  have hLeft_U₀ : LeftInvOn Ψ Φ U₀ := fun x hx ↦ by
    simp only [Ψ, Φ, sub_add_cancel]
    exact hL₀ hx
  have hRight_V₁ : RightInvOn Ψ Φ V₁ := fun y hy ↦ by
    simp only [Φ, Ψ]
    rw [hR₀ hy, add_sub_cancel_right]
  have hΨ_maps : MapsTo Ψ (ball 0 (2 * ρ)) U := fun y hy ↦ by
    have hycb : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ) := ball_subset_closedBall hy
    refine ⟨hcb_Ψ hycb, ?_⟩
    rw [mem_preimage, hRight_V₁ (hcb_V₁ hycb)]
    exact hy
  have hΦ1_cont : ContinuousOn (fun x ↦ ‖fderiv ℝ Φ x‖) (closedBall x₀ r₂) :=
    ((hΦ_cd_U₀.fderiv_of_isOpen hU₀ (m := 1) le_rfl).continuousOn.mono hcb_U₀).norm
  have hΦ2_cont : ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ 2 Φ x‖) (closedBall x₀ r₂) :=
    ((hΦ_cd_U₀.continuousOn_iteratedFDerivWithin le_rfl hU₀.uniqueDiffOn).congr fun x hx ↦
      (iteratedFDerivWithin_of_isOpen 2 hU₀ hx).symm).mono hcb_U₀ |>.norm
  have hΨ1_cont : ContinuousOn (fun y ↦ ‖fderiv ℝ Ψ y‖) (closedBall 0 (2 * ρ)) :=
    ((hΨ_cd_V₁.fderiv_of_isOpen hV₁ (m := 1) le_rfl).continuousOn.mono hcb_V₁).norm
  have hΨ2_cont : ContinuousOn (fun y ↦ ‖iteratedFDeriv ℝ 2 Ψ y‖) (closedBall 0 (2 * ρ)) :=
    ((hΨ_cd_V₁.continuousOn_iteratedFDerivWithin le_rfl hV₁.uniqueDiffOn).congr fun y hy ↦
      (iteratedFDerivWithin_of_isOpen 2 hV₁ hy).symm).mono hcb_V₁ |>.norm
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall x₀ r₂).exists_bound_of_continuousOn hΦ1_cont
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall x₀ r₂).exists_bound_of_continuousOn hΦ2_cont
  obtain ⟨M₃, hM₃⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ)).exists_bound_of_continuousOn
      hΨ1_cont
  obtain ⟨M₄, hM₄⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ)).exists_bound_of_continuousOn
      hΨ2_cont
  set M : ℝ := max 1 (max (max M₁ M₂) (max M₃ M₄))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_nn : 0 ≤ M := by linarith
  have hΦ_d1_ball : ∀ x ∈ ball x₀ r₂, ‖fderiv ℝ Φ x‖ ≤ M := fun x hx ↦ by
    have h := hM₁ x (ball_subset_closedBall hx)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
    exact h.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hΦ_d2_ball : ∀ x ∈ ball x₀ r₂, ‖iteratedFDeriv ℝ 2 Φ x‖ ≤ M := fun x hx ↦ by
    have h := hM₂ x (ball_subset_closedBall hx)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
    exact h.trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hΨ_d1_ball : ∀ y ∈ ball 0 (2 * ρ), ‖fderiv ℝ Ψ y‖ ≤ M := fun y hy ↦ by
    have h := hM₃ y (ball_subset_closedBall hy)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
    exact h.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hΨ_d2_ball : ∀ y ∈ ball 0 (2 * ρ), ‖iteratedFDeriv ℝ 2 Ψ y‖ ≤ M := fun y hy ↦ by
    have h := hM₄ y (ball_subset_closedBall hy)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
    exact h.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hΦ_lip : LipschitzOnWith M.toNNReal Φ U :=
    (Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx ↦
        (hΦ_cd_U₀.contDiffAt (hU₀.mem_nhds (hcb_U₀ (ball_subset_closedBall hx)))).differentiableAt
          two_ne_zero)
      (fun x hx ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal M hM_nn]
        exact hΦ_d1_ball x hx)
      (convex_ball x₀ r₂)).mono hU_sub_b
  have hΨ_lip : LipschitzOnWith M.toNNReal Ψ (ball 0 (2 * ρ)) :=
    Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun y hy ↦
        (hΨ_cd_V₁.contDiffAt (hV₁.mem_nhds (hcb_V₁ (ball_subset_closedBall hy)))).differentiableAt
          two_ne_zero)
      (fun y hy ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal M hM_nn]
        exact hΨ_d1_ball y hy)
      (convex_ball 0 (2 * ρ))
  have hΦ_d2_eq : ∀ x ∈ U, iteratedFDeriv ℝ 2 Φ x = iteratedFDeriv ℝ 2 Φ₀ x := fun x hx ↦ by
    have hcd : ContDiffAt ℝ 2 Φ₀ x := hΦ₀cd.contDiffAt (hU₀.mem_nhds (hU_sub_U₀ hx))
    rw [show Φ = Φ₀ - fun _ ↦ y₀ from rfl,
      iteratedFDeriv_sub_apply hcd contDiffAt_const,
      iteratedFDeriv_const_of_ne two_ne_zero, Pi.zero_apply, sub_zero]
  have hΨ_d2_eq : ∀ y ∈ ball 0 (2 * ρ), iteratedFDeriv ℝ 2 Ψ y = iteratedFDeriv ℝ 2 Ψ₀ (y + y₀) :=
    fun y _ ↦ iteratedFDeriv_comp_add_right 2 y₀ y
  have hΦ_hol : HolderOnWith K α (iteratedFDeriv ℝ 2 Φ) U := fun x hx z hz ↦ by
    rw [hΦ_d2_eq x hx, hΦ_d2_eq z hz]
    exact hΦ₀hol x (hU_sub_U₀ hx) z (hU_sub_U₀ hz)
  have hΨ_hol : HolderOnWith K α (iteratedFDeriv ℝ 2 Ψ) (ball 0 (2 * ρ)) := fun y hy z hz ↦ by
    rw [hΨ_d2_eq y hy, hΨ_d2_eq z hz]
    have h1 := hΨ₀hol (y + y₀) (hcb_V₁ (ball_subset_closedBall hy)) (z + y₀)
      (hcb_V₁ (ball_subset_closedBall hz))
    simpa only [edist_add_right] using h1
  refine ⟨⟨x₀, hx₀, U, Φ, Ψ, ρ, M, K, hρ, hM1, hU_open, hx₀U, hΦx₀, hΨ0,
    fun _ hx ↦ hx.2, hΨ_maps, hLeft_U₀.mono hU_sub_U₀,
    hRight_V₁.mono (ball_subset_closedBall.trans hcb_V₁),
    hΦ_cd_U₀.mono hU_sub_U₀, hΨ_cd_V₁.mono (ball_subset_closedBall.trans hcb_V₁),
    fun x hx ↦ hΦ_d1_ball x (hU_sub_b hx), fun x hx ↦ hΦ_d2_ball x (hU_sub_b hx),
    hΨ_d1_ball, hΨ_d2_ball, hΦ_lip, hΨ_lip, hΦ_hol, hΨ_hol, fun x hx ↦ ?_⟩, rfl,
    fun x hx ↦ hU₀T ⟨hU_sub_U₀ hx.1, hx.2⟩⟩
  rw [hmem₀ x (hU_sub_U₀ hx)]
  simp only [Φ, PiLp.sub_apply, y₀, h0coord, sub_zero]

/-- If the chart domain meets `∂Ω` only in `T`, then `U ∩ Ω̄ ⊆ Ω ∪ T`. -/
theorem chart_inter_closure_subset (hΩ : IsOpen Ω) (c : C2AlphaChart hn Ω α)
    (hUT : c.U ∩ frontier Ω ⊆ T) : c.U ∩ closure Ω ⊆ Ω ∪ T := by
  rintro x ⟨hxU, hxc⟩
  by_cases hxΩ : x ∈ Ω
  · exact Or.inl hxΩ
  · exact Or.inr (hUT ⟨hxU, ⟨hxc, by rwa [hΩ.interior_eq]⟩⟩)

end ReactionDiffusionLib.ObliqueProblem.NearBoundary
