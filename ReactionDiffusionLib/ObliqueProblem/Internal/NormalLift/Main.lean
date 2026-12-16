/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.BaseProblem.Bridge
public import ReactionDiffusionLib.ObliqueProblem.Internal.BaseProblem.Statement
import ReactionDiffusionLib.ObliqueProblem.Internal.NormalLift.Data
import ReactionDiffusionLib.ObliqueProblem.Internal.NormalLift.Lift
import PaperLib.Analysis.PDE.SchauderLayerFoundation.ParabolicDomainBridge

/-!
# The normal lift on a `C^{2,α}` domain

`normalLiftStatement_of_domainBridge`: the domain bridge (`DomainBridgeStatement`) implies the
normal lift (`NormalLiftStatement`). By the bridge, `Ω` has uniform `C^{2,α}` graph charts and its
outward normal `-inwardUnitNormal Ω` is PaperLib's `c1OutwardNormal`, which agrees with the unit
normal of every chart. With a partition of unity `∑ χᵢ = 1` on `∂Ω` subordinate to finitely many
charts (`exists_boundary_partition`), the lift is `w = ∑ᵢ χᵢ Φ(gᵢ) ∘ Ψᵢ`, where `Ψᵢ` are the chart
coordinates, `Φ` is the normal lift operator `normalLiftE` and
`gᵢ = -θᵢ ‖N_{Cᵢ}‖⁻¹ φ ∘ Cᵢ.graphPoint` (`exists_chart_datum`, `exists_chart_lift`). At
`z ∈ ∂Ω` each term contributes `χᵢ(z) φ(z)` to the normal derivative.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology TauCeti.PDE
open scoped NNReal

namespace ReactionDiffusionLib.ObliqueProblem.BaseProblem

open ReactionDiffusionLib.ObliqueProblem.NormalLift
open PaperLib.Analysis.PDE.SchauderLayerFoundation

/-- **Normal lift from the domain bridge.** -/
theorem normalLiftStatement_of_domainBridge (hB : DomainBridgeStatement) :
    NormalLiftStatement := by
  intro n hn α h2 hα0 hα1 Ω hΩ
  obtain ⟨hCk, hnorm⟩ := hB hn h2 hα0 hα1 hΩ
  have hα0' : (0 : ℝ) < α := hα0
  have hα1' : (α : ℝ) < 1 := by exact_mod_cast hα1
  have hD := isSmoothNeumannDomain_ckHolderGaussGreenBundle hα0' hα1' hCk
  obtain ⟨-, hbdd, -, r₀, M, hck⟩ := isBoundedCkHolderDomain_iff.mp hCk
  have hΩo : IsOpen Ω := hck.isOpen
  obtain ⟨hr₀, hM, k, C, χ, -, -, h0s, hC2, hCbd, hChold, hCmatch, hχcd, hχs, -, hχsum⟩ :=
    exists_boundary_partition hbdd hα0' hck
  set ν := c1OutwardNormal hn Ω
  have hν : ∀ i, ∀ z ∈ ball (C i).center r₀ ∩ frontier Ω,
      ν z = (C i).unitOutwardNormal (tangentialCoord ((C i).toCoord z)) := fun i z hz ↦ by
    have h := hD.outwardNormal_eq_unitOutwardNormal hr₀ hM (C i) (hC2 i)
      (by rw [ckHolderGaussGreenBundle_interiorSet]; exact hCmatch i)
      (by rw [ckHolderGaussGreenBundle_boundarySet]; exact hz)
    rwa [ckHolderGaussGreenBundle_outwardNormal] at h
  have hdat := fun i ↦ exists_chart_datum hn hα0 hα1 hr₀ hM hΩo (C i) (h0s i) (hC2 i)
    (hCbd i) (hChold i) (hCmatch i)
  have hlift := fun i ↦ exists_chart_lift hn hα0 hα1 hr₀ hM (C i) (hC2 i) (hCbd i)
    (hChold i) (hCmatch i) (hχcd i) (hχs i) (hν i)
  choose c hc hdat using hdat
  choose K hK hlift using hlift
  set Cst : ℝ := 1 + ∑ i, K i * c i
  have hS : 0 ≤ ∑ i, K i * c i := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hK i) (hc i)
  refine ⟨Cst, by positivity, ?_⟩
  intro φ Mφ hMφ hφc hφd hφb hφh
  have hw : ∀ i, ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 2 w ∧
      (∀ j ≤ 2, ∀ x, ‖iteratedFDeriv ℝ j w x‖ ≤ K i * (c i * Mφ)) ∧
      (∀ x y, ‖iteratedFDeriv ℝ 2 w x - iteratedFDeriv ℝ 2 w y‖ ≤
        K i * (c i * Mφ) * ‖x - y‖ ^ (α : ℝ)) ∧
      ∀ z ∈ frontier Ω, fderiv ℝ w z (ν z) = χ i z * φ z := by
    intro i
    obtain ⟨g, hg, hg0, hg1, hg2, hgv⟩ := hdat i hMφ hφc hφd hφb hφh
    obtain ⟨w, hwc, hwj, hwh, hwn⟩ := hlift i (B := c i * Mφ) (by positivity [hc i]) hg hg0
      hg1 hg2
    refine ⟨w, hwc, hwj, hwh, fun z hz ↦ ?_⟩
    rw [hwn z hz]
    by_cases hzb : z ∈ ball (C i).center (r₀ / 2)
    · have hzr : z ∈ ball (C i).center r₀ := ball_subset_ball (by linarith) hzb
      set y' := tangentialCoord ((C i).toCoord z)
      have hy' : ‖y'‖ < r₀ / 2 := by
        refine (norm_tangentialCoord_le _).trans_lt ?_
        rw [BoundaryGraphChart.toCoord_apply, LinearIsometryEquiv.norm_map, ← dist_eq_norm]
        exact mem_ball.1 hzb
      have hfr : z ∈ ball (C i).center r₀ ∩ frontier Ω := ⟨hzr, hz⟩
      have hprof_eq : verticalCoord ((C i).toCoord z) = (C i).profile y' := by
        rw [(C i).inter_ball_frontier_eq (hCmatch i) hr₀ hM, mem_ofPred_eq] at hfr
        exact hfr.2
      have hG : (C i).graphPoint y' = z := by
        rw [BoundaryGraphChart.graphPoint_apply, ← hprof_eq,
          euclideanSplitJoin_tangentialCoord_verticalCoord, (C i).fromCoord_toCoord]
      have hN := ((C i).norm_inwardNormal_pos hn y').ne'
      rw [hgv y' hy', hG]
      field_simp
    · have hzt : z ∉ tsupport (χ i) := fun h ↦ hzb (hχs i h)
      rw [image_eq_zero_of_notMem_tsupport hzt]
      simp
  choose w hwc hwj hwh hwn using hw
  have hle : ∀ i, K i * (c i * Mφ) ≤ K i * c i * Mφ := fun i ↦ by rw [mul_assoc]
  have hsum : ∑ i, K i * (c i * Mφ) ≤ Cst * Mφ := by
    simp only [← mul_assoc, ← Finset.sum_mul]
    nlinarith
  have hcd : ∀ i ∈ (Finset.univ : Finset (Fin k)), ContDiff ℝ 2 (w i) := fun i _ ↦ hwc i
  have hdiff : ∀ x, ∀ i ∈ (Finset.univ : Finset (Fin k)), DifferentiableAt ℝ (w i) x :=
    fun x i _ ↦ (hwc i).differentiable (by norm_num) x
  have hD2 : iteratedFDeriv ℝ 2 (fun x ↦ ∑ i, w i x) = ∑ i, iteratedFDeriv ℝ 2 (w i) :=
    iteratedFDeriv_sum hcd
  refine ⟨fun x ↦ ∑ i, w i x, ContDiff.sum fun i _ ↦ hwc i, fun x ↦ ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun i _ ↦ ?_) hsum)
    simpa [norm_iteratedFDeriv_zero] using hwj i 0 (by norm_num) x
  · rw [fderiv_fun_sum (hdiff x)]
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun i _ ↦ ?_) hsum)
    simpa [norm_iteratedFDeriv_one] using hwj i 1 (by norm_num) x
  · rw [hD2, Finset.sum_apply]
    exact (norm_sum_le _ _).trans
      (le_trans (Finset.sum_le_sum fun i _ ↦ hwj i 2 le_rfl x) hsum)
  · refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
    rw [hD2, dist_eq_norm, dist_eq_norm, Finset.sum_apply, Finset.sum_apply,
      ← Finset.sum_sub_distrib, Real.coe_toNNReal _ (by positivity)]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hwh i x y).trans ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg (norm_nonneg _) _)
  · intro z hz
    rw [← hnorm z hz, fderiv_fun_sum (hdiff z), FunLike.coe_sum, Finset.sum_apply]
    simp only [hwn _ z hz, ← Finset.sum_mul, hχsum z hz, one_mul]

end ReactionDiffusionLib.ObliqueProblem.BaseProblem

end
