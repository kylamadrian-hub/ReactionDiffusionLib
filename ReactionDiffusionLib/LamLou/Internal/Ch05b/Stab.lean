/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueClassicalSolution
public import Mathlib.Topology.MetricSpace.Holder
import ReactionDiffusionLib.LamLou.Ch01.Thm1_3_6
import ReactionDiffusionLib.LamLou.Internal.Ch02Lim.Approx
import ReactionDiffusionLib.LamLou.Internal.Ch05.Necessity
import ReactionDiffusionLib.LamLou.Internal.Ch05Par.Rem523b
import ReactionDiffusionLib.LamLou.Internal.Comparison.Core
import ReactionDiffusionLib.LamLou.Internal.Comparison.Data
import ReactionDiffusionLib.LamLou.Internal.Comparison.Eigenvalue
import ReactionDiffusionLib.LamLou.Internal.Comparison.Equality
import ReactionDiffusionLib.LamLou.Internal.DiffusionDependence.BoundaryLipschitz
import ReactionDiffusionLib.LamLou.Internal.InteriorRegularity.Regularity
import ReactionDiffusionLib.ObliqueProblem.Internal.Thm630.ChartLocal
import TauCeti.Topology.MetricSpace.Holder

/-!
# Tools for linearized stability (Lam–Lou, Proposition 5.1.12)

* `exists_holder_approx_below`: a function continuous on `Ω̄` is approximated from below,
  uniformly within `η`, by a smooth (hence `α`-Hölder) function.
* `exists_classical_super`: if `μ_1` is the principal eigenvalue of `ℒ − q` (`q` only
  continuous), there are a Hölder `q̃` with `q − η ≤ q̃ ≤ q` and a positive classical
  eigenfunction `ψ` of `ℒ − q̃` whose principal eigenvalue `μ̃` satisfies `μ_1 ≤ μ̃`
  (comparison of the strong eigenfunction of `ℒ − q` with that of `ℒ − q̃`,
  `Comparison.le_of_isSuperDatumAt`).
* `exists_onesided_lip`, `exists_mvt_modulus`: bounds for `F` with `F_u` continuous.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch05b

open Set Filter Topology Metric TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- Smooth approximation from below, uniformly within `η` on `Ω̄`, by an `α`-Hölder function. -/
theorem exists_holder_approx_below {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {α : ℝ≥0}
    (hα1 : α ≤ 1) {q : E → ℝ} (hq : ContinuousOn q (closure Ω)) {η : ℝ} (hη : 0 < η) :
    ∃ q' : E → ℝ, ContinuousOn q' (closure Ω) ∧ (∃ K : ℝ≥0, HolderOnWith K α q' Ω) ∧
      ∀ x ∈ closure Ω, q x - η ≤ q' x ∧ q' x ≤ q x := by
  have hΩb : Bornology.IsBounded Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isBounded
  have hcpt : IsCompact (closure Ω) := hΩb.isCompact_closure
  have hK : IsCompact (closure Ω ×ˢ ({0} : Set ℝ)) := hcpt.prod isCompact_singleton
  obtain ⟨g, hg, hgq⟩ := Ch02Lim.exists_contDiff_near hK (f := fun X => q X.1)
    (hq.comp continuousOn_fst fun X hX => hX.1) (half_pos hη)
  set g₀ : E → ℝ := fun x => g (x, 0) - η / 2 with hg₀def
  have hg₀ : ContDiff ℝ 1 g₀ :=
    ((hg.comp (contDiff_id.prodMk contDiff_const)).sub contDiff_const).of_le (by simp)
  refine ⟨g₀, hg₀.continuous.continuousOn, ?_, fun x hx => ?_⟩
  · obtain ⟨R, hR⟩ := hΩb.subset_closedBall 0
    have hB : IsCompact (closedBall (0 : E) R) := isCompact_closedBall 0 R
    obtain ⟨L, hL⟩ := hB.exists_bound_of_continuousOn
      (hg₀.continuous_fderiv one_ne_zero).continuousOn
    have hlip : LipschitzOnWith L.toNNReal g₀ (closedBall 0 R) :=
      (convex_closedBall (0 : E) R).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
        (fun x _ => hg₀.differentiable one_ne_zero x) (fun x hx => by
          rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
          exact (hL x hx).trans (le_max_left _ _))
    obtain ⟨B, hBd⟩ := hB.exists_bound_of_continuousOn hg₀.continuous.continuousOn
    exact ⟨_, ObliqueProblem.Thm630.holderOnWith_of_lipschitz_bound (α := α)
      (L := (L.toNNReal : ℝ)) (B := max B 0) (by positivity) (le_max_right _ _) hα1
      (fun x hx y hy => hlip.dist_le_mul x (hR hx) y
        (hR hy))
      (fun x hx => (hBd x (hR hx)).trans (le_max_left _ _))⟩
  · have h := hgq (x, 0) ⟨hx, rfl⟩
    rw [abs_lt] at h
    simp only [hg₀def]
    constructor <;> linarith [h.1, h.2]

/-- A positive classical eigenfunction of a Hölder approximation `ℒ − q̃` of `ℒ − q`, with
principal eigenvalue at least `μ_1(ℒ − q)`. -/
theorem exists_classical_super {Ω : Set E} {a : E → Matrix (Fin N) (Fin N) ℝ} {b p : E → E}
    {c p0 : E → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0) {α : ℝ≥0} (hα : 0 < α)
    (hα1 : α < 1) (ha : ∀ i j, ∃ K : ℝ≥0, HolderOnWith K α (fun x => a x i j) Ω)
    (hb : ∃ K : ℝ≥0, HolderOnWith K α b Ω) (hc : ∃ K : ℝ≥0, HolderOnWith K α c Ω)
    (hp : ContinuousOn p (closure Ω) ∧ ContDiffOn ℝ 1 p Ω ∧
      ∃ K : ℝ≥0, (∀ x ∈ Ω, ‖fderiv ℝ p x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ p) Ω)
    (hp0 : ContinuousOn p0 (closure Ω) ∧ ContDiffOn ℝ 1 p0 Ω ∧
      ∃ K : ℝ≥0, (∀ x ∈ Ω, ‖fderiv ℝ p0 x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ p0) Ω)
    {q : E → ℝ} (hq : ContinuousOn q (closure Ω)) {μ1 : ℝ}
    (hμ1 : IsObliquePrincipalEigenvalue Ω a b (fun x => c x + q x) p p0 μ1) {η : ℝ}
    (hη : 0 < η) :
    ∃ (ψ q' : E → ℝ) (μ : ℝ), IsObliqueClassicalSolution Ω a b (fun x => c x + q' x) p p0 μ ψ ∧
      (∀ x ∈ closure Ω, 0 < ψ x) ∧ μ1 ≤ μ ∧ ∀ x ∈ closure Ω, q x - η ≤ q' x ∧ q' x ≤ q x := by
  have hΩ := hset.1
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  obtain ⟨q', hq'c, hq'H, hq'q⟩ := exists_holder_approx_below hΩ hα1.le hq hη
  have hcc : ContinuousOn c (closure Ω) := hset.2.2.2.1
  have hset' := Ch05.isObliqueEllipticSetting_change_c (c' := fun x => c x + q' x) hset
    (hcc.add hq'c)
  obtain ⟨Kc, hKc⟩ := hc
  obtain ⟨Kq, hKq⟩ := hq'H
  have hH : ∃ K : ℝ≥0, HolderOnWith K α (fun x => c x + q' x) Ω := ⟨Kc + Kq, hKc.add hKq⟩
  obtain ⟨hpc, hpd, Kp, hpK, -⟩ := hp
  obtain ⟨hp0c, hp0d, Kp0, hp0K, -⟩ := hp0
  have hpL := Ch05Par.exists_lipschitzOnWith_frontier_vec hΩ hpc
    (fun x hx => (hpd.differentiableOn one_ne_zero x hx).differentiableAt (hΩo.mem_nhds hx)) hpK
  have hp0L := DiffusionDependence.exists_lipschitzOnWith_frontier hΩ hp0c
    (fun x hx => (hp0d.differentiableOn one_ne_zero x hx).differentiableAt (hΩo.mem_nhds hx)) hp0K
  obtain ⟨μ, hμ⟩ := lamlou_thm_1_3_6 hset' hpL hp0L
  obtain ⟨ψ, hψ, hψpos, -⟩ := id hμ
  have hψ2 := InteriorRegularity.contDiffOn_of_isObliqueStrongSolution hset' hα hα1 ha hb hH μ
    ψ hψ
  have hcl := Comparison.classical_of_eq_mul hset' hψ hψ2 hψ.1 (s := 1)
    fun x _ => (one_mul _).symm
  obtain ⟨φ, hφ, hφpos, -⟩ := hμ1
  obtain ⟨lam, K, hlam, hell, hK⟩ := Comparison.setting_data hset'
  have hle := Comparison.le_of_isSuperDatumAt hΩ hlam hell hK hset'.2.2.2.2.2.1
    hset'.2.2.2.2.2.2 hψ hψpos hφ.1 hφpos fun x₀ _ =>
      Comparison.isSuperDatumAt_of_strong hΩo (c := fun x => c x + q' x)
        (c' := fun x => c x + q x)
        (fun x hx => by linarith [(hq'q x (subset_closure hx)).2]) hφ hφpos x₀
  exact ⟨ψ, q', μ, hcl, hψpos, hle, hq'q⟩

variable {Ω : Set E} {F : E → ℝ → ℝ}

/-- One-sided Lipschitz bound for `F` with `F_u` continuous on `Ω̄ × ℝ`. -/
theorem exists_onesided_lip (hcpt : IsCompact (closure Ω))
    (hF_diff : ∀ x ∈ closure Ω, Differentiable ℝ (F x))
    (hF_C1 : ContinuousOn (fun z : E × ℝ => deriv (F z.1) z.2) (closure Ω ×ˢ univ)) (M : ℝ) :
    ∃ K : ℝ, ∀ x ∈ closure Ω, ∀ q : E, ∀ s₁ ∈ Icc (-M) M, ∀ s₂ ∈ Icc (-M) M, s₂ ≤ s₁ →
      (fun x s (_ : E) => F x s) x s₁ q - (fun x s (_ : E) => F x s) x s₂ q ≤ K * (s₁ - s₂) := by
  obtain ⟨K, hK⟩ := (hcpt.prod isCompact_Icc).exists_bound_of_continuousOn
    (hF_C1.mono (prod_mono subset_rfl (subset_univ (Icc (-M) M))))
  refine ⟨K, fun x hx q s₁ hs₁ s₂ hs₂ hle => ?_⟩
  have hd := hF_diff x hx
  exact (convex_Icc (-M) M).image_sub_le_mul_sub_of_deriv_le hd.continuous.continuousOn
    hd.differentiableOn (fun s hs => (le_abs_self _).trans (by
      simpa [Real.norm_eq_abs] using hK (x, s) ⟨hx, interior_subset hs⟩)) s₂ hs₂ s₁ hs₁ hle

/-- Uniform first-order expansion of `F` from above and below. -/
theorem exists_mvt_modulus (hcpt : IsCompact (closure Ω))
    (hF_diff : ∀ x ∈ closure Ω, Differentiable ℝ (F x))
    (hF_C1 : ContinuousOn (fun z : E × ℝ => deriv (F z.1) z.2) (closure Ω ×ˢ univ)) (R : ℝ)
    {ω : ℝ} (hω : 0 < ω) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ x ∈ closure Ω, ∀ s ∈ Icc (-R) R, ∀ h ∈ Icc 0 ρ,
      F x (s + h) - F x s ≤ (deriv (F x) s + ω) * h ∧
        -((deriv (F x) s + ω) * h) ≤ F x (s - h) - F x s := by
  have hS : IsCompact (closure Ω ×ˢ Icc (-R - 1) (R + 1)) := hcpt.prod isCompact_Icc
  have huc := hS.uniformContinuousOn_of_continuous
    (hF_C1.mono (prod_mono subset_rfl (subset_univ _)))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 huc ω hω
  refine ⟨min (δ / 2) 1, by positivity, min_le_right _ _, fun x hx s hs h hh => ?_⟩
  set ρ := min (δ / 2) 1 with hρ
  have hρδ : ρ < δ := (min_le_left _ _).trans_lt (by linarith)
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  have hρ0 : 0 ≤ ρ := by positivity
  have hd := hF_diff x hx
  have hbound : ∀ σ ∈ interior (Icc (s - ρ) (s + ρ)), deriv (F x) σ ≤ deriv (F x) s + ω := by
    intro σ hσ
    have hσ' := interior_subset hσ
    have h1 : (x, σ) ∈ closure Ω ×ˢ Icc (-R - 1) (R + 1) :=
      ⟨hx, by linarith [hσ'.1, hs.1], by linarith [hσ'.2, hs.2]⟩
    have h2 : (x, s) ∈ closure Ω ×ˢ Icc (-R - 1) (R + 1) :=
      ⟨hx, by linarith [hs.1], by linarith [hs.2]⟩
    have h3 : dist (x, σ) (x, s) < δ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
      exact (abs_le.2 ⟨by linarith [hσ'.1], by linarith [hσ'.2]⟩).trans_lt hρδ
    have h4 := hδ' (x, σ) h1 (x, s) h2 h3
    rw [Real.dist_eq] at h4
    linarith [(abs_lt.1 h4).2]
  have key := (convex_Icc (s - ρ) (s + ρ)).image_sub_le_mul_sub_of_deriv_le
    hd.continuous.continuousOn hd.differentiableOn hbound
  constructor
  · have := key s ⟨by linarith [hh.1], by linarith [hh.1]⟩ (s + h)
      ⟨by linarith [hh.1], by linarith [hh.2]⟩ (by linarith [hh.1])
    simpa using this
  · have := key (s - h) ⟨by linarith [hh.2], by linarith [hh.1]⟩ s
      ⟨by linarith [hh.1], by linarith [hh.1]⟩ (by linarith [hh.1])
    have e : s - (s - h) = h := by ring
    rw [e] at this
    linarith

end ReactionDiffusionLib.LamLou.Internal.Ch05b

end
