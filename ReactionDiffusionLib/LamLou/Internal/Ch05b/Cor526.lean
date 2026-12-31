/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch05b.SmallDiff
public import ReactionDiffusionLib.LamLou.Internal.Ch05b.Thm525
import ReactionDiffusionLib.LamLou.Internal.Ch05.Bridge
import ReactionDiffusionLib.LamLou.Internal.Ch05.Neumann
import ReactionDiffusionLib.LamLou.Internal.Ch05.Uniqueness
import ReactionDiffusionLib.LamLou.Internal.ParamDependence.ZeroFlux

/-!
# Towards Lam–Lou, Corollary 5.2.6: the two limits of `∫_Ω θ_d`

Under the hypotheses of the statement `lamlou_cor_5_2_6` (`m ≥ 0`, `m ≢ 0`, a family
`d ↦ θ_d` of positive equilibria): `∫_Ω θ_d → ∫_Ω m` as `d → 0+` (pointwise limit
`θ_d → m⁺ = m` in `Ω`, `Ch05b.tendsto_equilibrium_small_diffusion`, and dominated convergence
with the bound `θ_d ≤ max(sup m, 1)`), and as `d → ∞` (`θ_d → ⨍ m` uniformly,
`Ch05b.lamlou_thm_5_2_5_part2_internal`). The strict inequality `∫ θ_d > ∫ m` is not proved here.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch05b.tendsto_integral_equilibrium_zero`
* `ReactionDiffusionLib.LamLou.Internal.Ch05b.tendsto_integral_equilibrium_atTop`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch05b

open Set Filter Topology Metric MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

variable {Ω : Set E} {m : E → ℝ}

/-- `∫_Ω m > 0` for `m ≥ 0` continuous on `Ω` with `m ≢ 0`. -/
theorem integral_pos_of_nonneg_of_ne (hΩ : IsSmoothConnectedDomain Ω) {α : ℝ≥0} (hα : 0 < α)
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m Ω) (hm_nonneg : ∀ x ∈ Ω, 0 ≤ m x)
    (hm_ne : ∃ x ∈ Ω, m x ≠ 0) : 0 < ∫ x in Ω, m x := by
  have hΩb := (isSmoothConnectedDomain_iff.mp hΩ).1
  have hΩo : IsOpen Ω := hΩb.isOpen
  obtain ⟨m', hm'c, hm'm⟩ := Ch05.exists_continuousOn_closure_eqOn_of_holderOnWith hα hm
  have hint : IntegrableOn m Ω :=
    (ParamDependence.integrableOn_of_continuousOn_closure hΩb.isBounded hm'c).congr_fun hm'm
      hΩo.measurableSet
  obtain ⟨x₁, hx₁, hne⟩ := hm_ne
  have hpos : 0 < m x₁ := lt_of_le_of_ne (hm_nonneg x₁ hx₁) (Ne.symm hne)
  obtain ⟨Km, hKm⟩ := hm
  have hmc : ContinuousAt m x₁ := (hKm.continuousOn hα).continuousAt (hΩo.mem_nhds hx₁)
  obtain ⟨ρ₀, hρ₀, hρ₀m⟩ := Metric.continuousAt_iff.1 hmc (m x₁ / 2) (by positivity)
  obtain ⟨ρ₁, hρ₁, hρ₁Ω⟩ := Metric.isOpen_iff.1 hΩo x₁ hx₁
  set ρ := min ρ₀ ρ₁ with hρdef
  have hρ : 0 < ρ := lt_min hρ₀ hρ₁
  have hbΩ : ball x₁ ρ ⊆ Ω := (ball_subset_ball (min_le_right _ _)).trans hρ₁Ω
  have hge : ∀ x ∈ ball x₁ ρ, m x₁ / 2 ≤ m x := fun x hx => by
    have := hρ₀m (lt_of_lt_of_le (mem_ball.1 hx) (min_le_left _ _))
    rw [Real.dist_eq] at this
    linarith [(abs_lt.1 this).1]
  have h1 : volume.real (ball x₁ ρ) • (m x₁ / 2) ≤ ∫ x in ball x₁ ρ, m x :=
    setIntegral_ge_of_const_le measurableSet_ball measure_ball_lt_top.ne hge (hint.mono_set hbΩ)
  have h2 : ∫ x in ball x₁ ρ, m x ≤ ∫ x in Ω, m x :=
    setIntegral_mono_set hint ((ae_restrict_iff' hΩo.measurableSet).2
      (Eventually.of_forall hm_nonneg)) (Eventually.of_forall hbΩ)
  have h3 : 0 < volume.real (ball x₁ ρ) :=
    ENNReal.toReal_pos (measure_ball_pos volume x₁ hρ).ne' measure_ball_lt_top.ne
  have : 0 < volume.real (ball x₁ ρ) • (m x₁ / 2) := by rw [smul_eq_mul]; positivity
  linarith

variable {θ : ℝ → E → ℝ}

/-- A uniform bound `θ_d ≤ M` in `Ω` for a family of positive equilibria. -/
theorem exists_bound_equilibrium (hΩ : IsSmoothConnectedDomain Ω) {α : ℝ≥0} (hα : 0 < α)
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m Ω)
    (hθ : ∀ d : ℝ, 0 < d →
      (IsObliqueClassicalSubequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0
          (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) (θ d) ∧
        IsObliqueClassicalSuperequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0
          (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) (θ d)) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Ω, δ ≤ θ d x)) :
    ∃ M : ℝ, 0 < M ∧ ∀ d : ℝ, 0 < d → ∀ x ∈ Ω, θ d x ≤ M := by
  obtain ⟨m', hm'c, hm'm⟩ := Ch05.exists_continuousOn_closure_eqOn_of_holderOnWith hα hm
  obtain ⟨B, hB⟩ := bddAbove_image_of_holderOnWith hΩ hα hm
  refine ⟨max B 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun d hd x hx => ?_⟩
  obtain ⟨hθcl, -⟩ := equilibrium_classical hm'm (hθ d hd).1 (hθ d hd).2
  exact Ch05.le_const_of_isClassicalSub (Ch05.isObliqueEllipticSetting_neumann hΩ hd hm'c)
    (g := fun _ => 1) continuousOn_const (fun _ _ => one_pos)
    (Ch05.isClassicalSub_of_classical hθcl) (lt_of_lt_of_le one_pos (le_max_right _ _))
    (fun y hy => by
      rw [hm'm hy, one_mul]
      exact (hB ⟨y, hy, rfl⟩).trans (le_max_left _ _)) x (subset_closure hx)

/-- `∫_Ω θ_d → ∫_Ω m` as `d → 0+` (for `m ≥ 0`). -/
theorem tendsto_integral_equilibrium_zero (hΩ : IsSmoothConnectedDomain Ω) {α : ℝ≥0}
    (hα : 0 < α) (hm : ∃ K : ℝ≥0, HolderOnWith K α m Ω) (hm_nonneg : ∀ x ∈ Ω, 0 ≤ m x)
    (hθ : ∀ d : ℝ, 0 < d →
      (IsObliqueClassicalSubequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0
          (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) (θ d) ∧
        IsObliqueClassicalSuperequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0
          (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) (θ d)) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Ω, δ ≤ θ d x)) :
    Tendsto (fun d => ∫ x in Ω, θ d x) (𝓝[>] 0) (𝓝 (∫ x in Ω, m x)) := by
  have hΩb := (isSmoothConnectedDomain_iff.mp hΩ).1
  have hΩo : IsOpen Ω := hΩb.isOpen
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩb.isBounded.measure_lt_top.ne
  obtain ⟨M, -, hM⟩ := exists_bound_equilibrium hΩ hα hm hθ
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_
    (integrable_const M) ?_
  · filter_upwards [self_mem_nhdsWithin] with d hd
    exact ((hθ d hd).1.1.2.1.mono subset_closure).aestronglyMeasurable hΩo.measurableSet
  · filter_upwards [self_mem_nhdsWithin] with d hd
    refine (ae_restrict_iff' hΩo.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
    obtain ⟨δ, hδ, hδθ⟩ := (hθ d hd).2
    rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hδ (hδθ x hx))]
    exact hM d hd x hx
  · refine (ae_restrict_iff' hΩo.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
    have := tendsto_equilibrium_small_diffusion hΩ hα hm one_pos (fun d hd _ => hθ d hd) hx
    rwa [max_eq_left (hm_nonneg x hx)] at this

/-- `∫_Ω θ_d → ∫_Ω m` as `d → ∞` (for `m ≥ 0`, `m ≢ 0`). -/
theorem tendsto_integral_equilibrium_atTop (hΩ : IsSmoothConnectedDomain Ω) {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) (hm : ∃ K : ℝ≥0, HolderOnWith K α m Ω)
    (hm_nonneg : ∀ x ∈ Ω, 0 ≤ m x) (hm_ne : ∃ x ∈ Ω, m x ≠ 0)
    (hθ : ∀ d : ℝ, 0 < d →
      (IsObliqueClassicalSubequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0
          (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) (θ d) ∧
        IsObliqueClassicalSuperequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0
          (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) (θ d)) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Ω, δ ≤ θ d x)) :
    Tendsto (fun d => ∫ x in Ω, θ d x) atTop (𝓝 (∫ x in Ω, m x)) := by
  have hΩb := (isSmoothConnectedDomain_iff.mp hΩ).1
  have hΩo : IsOpen Ω := hΩb.isOpen
  have hne : Ω.Nonempty := (isSmoothConnectedDomain_iff.mp hΩ).2.nonempty
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩb.isBounded.measure_lt_top.ne
  have hint := integral_pos_of_nonneg_of_ne hΩ hα hm hm_nonneg hm_ne
  have hunif := (lamlou_thm_5_2_5_part2_internal hΩ hα hα1 hm hint).2 θ hθ
  obtain ⟨M, -, hM⟩ := exists_bound_equilibrium hΩ hα hm hθ
  have hvol : 0 < volume.real Ω :=
    ENNReal.toReal_pos (hΩo.measure_pos volume hne).ne' hΩb.isBounded.measure_lt_top.ne
  have e : ∫ _ in Ω, (⨍ y in Ω, m y) = ∫ x in Ω, m x := by
    rw [setIntegral_const, setAverage_eq, smul_inv_smul₀ hvol.ne']
  rw [← e]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_
    (integrable_const M) ?_
  · filter_upwards [eventually_gt_atTop 0] with d hd
    exact ((hθ d hd).1.1.2.1.mono subset_closure).aestronglyMeasurable hΩo.measurableSet
  · filter_upwards [eventually_gt_atTop 0] with d hd
    refine (ae_restrict_iff' hΩo.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
    obtain ⟨δ, hδ, hδθ⟩ := (hθ d hd).2
    rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hδ (hδθ x hx))]
    exact hM d hd x hx
  · exact (ae_restrict_iff' hΩo.measurableSet).2
      (Eventually.of_forall fun x hx => hunif.tendsto_at hx)

end ReactionDiffusionLib.LamLou.Internal.Ch05b

end
