/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import ReactionDiffusionLib.LamLou.Internal.Comparison.Weight
import ReactionDiffusionLib.LamLou.Internal.GenMaxPrinciple.SmoothBall
import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.BoundaryDerivative
import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.ObliqueWeight

/-!
# Boundary tools for the parabolic comparison principle

* `exists_uniform_boundary_weight`: on a smooth bounded connected domain there is `h ∈ C²(ℝ^N)`
  with `h ≤ 0` on `Ω̄` and `Dh(z) v + r h(z) < 0` for every `z ∈ ∂Ω`, every outward `v`
  (`⟪v, n(z)⟫ > 0`) and every `r ≥ 0`. The weight does not depend on `v` or `r`, so it serves
  boundary operators `B = p^i D_i + p^0` with `p`, `p^0` depending on time, with no regularity.
* `eventually_add_smul_neg_mem`: from `z ∈ ∂Ω`, the inward segment `z − t v` (`v` outward) lies
  in `Ω` for small `t > 0`.
* `apply_le_of_isMaxOn_sub`: if `A − F` has a maximum over `Ω̄` near `z ∈ ∂Ω`, where `A` is
  differentiable at `z` and `F` is `C¹` in `Ω` with derivative `DF` continuous up to `∂Ω` (the
  class `C^{1,0}` of Lam–Lou, Definition 1.1.1(2)), then `DF(z) v ≤ DA(z) v` for outward `v`.
  No Hopf lemma is involved.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Cmp

open Filter Set Topology Metric TauCeti.PDE
open scoped RealInnerProductSpace

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- **Uniform boundary weight.** On a smooth bounded connected domain, some `h ∈ C²(ℝ^N)`
satisfies `h ≤ 0` on `Ω̄` and `Dh(z) v + r h(z) < 0` for all `z ∈ ∂Ω`, all `v` with
`⟪v, n(z)⟫ > 0` (`n = −inwardUnitNormal Ω`) and all `r ≥ 0`. -/
theorem exists_uniform_boundary_weight {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) :
    ∃ h : E → ℝ, ContDiff ℝ 2 h ∧ (∀ x ∈ closure Ω, h x ≤ 0) ∧
      ∀ z ∈ frontier Ω, ∀ v : E, 0 < ⟪v, -inwardUnitNormal Ω z⟫ → ∀ r : ℝ, 0 ≤ r →
        fderiv ℝ h z v + r * h z < 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hn
  · refine ⟨fun _ => 0, contDiff_const, fun _ _ => le_rfl, fun z hz => ?_⟩
    exfalso
    have hsing : ∀ x z : EuclideanSpace ℝ (Fin 0), x = z := fun x z ↦
      PiLp.ext fun i ↦ i.elim0
    obtain ⟨x₁, hx₁⟩ := (isSmoothConnectedDomain_iff.mp hΩ).2.nonempty
    have hU : Ω = univ := eq_univ_of_forall fun x => hsing x₁ x ▸ hx₁
    rw [hU, frontier_univ] at hz
    exact hz
  obtain ⟨ρ, hρ, c0, hc0, hρz⟩ := ObliqueProblem.exists_contDiff_fderiv_eq_mul_inner
    (Comparison.isC2AlphaDomain_of_smooth hΩ hn)
  have hK := (isSmoothConnectedDomain_iff.mp hΩ).1.isBounded.isCompact_closure
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hρ.continuous.continuousOn
  refine ⟨fun x => -C - ρ x, contDiff_const.sub hρ, fun x hx => ?_, fun z hz v hv r hr => ?_⟩
  · have := hC x hx
    rw [Real.norm_eq_abs] at this
    linarith [neg_abs_le (ρ x)]
  · obtain ⟨s, hs, hsv⟩ := hρz z hz
    have hzc : z ∈ closure Ω := frontier_subset_closure hz
    have h1 : -C - ρ z ≤ 0 := by
      have := hC z hzc
      rw [Real.norm_eq_abs] at this
      linarith [neg_abs_le (ρ z)]
    have h2 : r * (-C - ρ z) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr h1
    have h3 : 0 < s * ⟪v, -inwardUnitNormal Ω z⟫ := mul_pos (hc0.trans_le hs) hv
    have hfd : fderiv ℝ (fun x => -C - ρ x) z v = -(s * ⟪v, -inwardUnitNormal Ω z⟫) := by
      rw [fderiv_const_sub, neg_apply, hsv]
    rw [hfd]
    linarith

/-- From `z ∈ ∂Ω` of a smooth bounded domain, the segment `z + t (−v)` enters `Ω` for every
outward `v`. -/
theorem exists_add_smul_neg_mem {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {z v : E}
    (hz : z ∈ frontier Ω) (hv : 0 < ⟪v, -inwardUnitNormal Ω z⟫) :
    ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε, z + t • (-v) ∈ Ω := by
  obtain ⟨hν1, R, hR, hball⟩ := Internal.exists_ball_subset_of_isSmoothBoundedDomain hΩ hz
  have hdist : ‖z - (z + R • inwardUnitNormal Ω z)‖ = R := by
    rw [sub_add_cancel_left, norm_neg, norm_smul, hν1, mul_one, Real.norm_of_nonneg hR.le]
  have hin : 0 < ⟪-v, (z + R • inwardUnitNormal Ω z) - z⟫ := by
    rw [add_sub_cancel_left, real_inner_smul_right, inner_neg_left, ← inner_neg_right]
    exact mul_pos hR hv
  obtain ⟨ε, hε, hseg⟩ := ObliqueProblem.exists_add_smul_mem_ball hdist hin
  exact ⟨ε, hε, fun t ht => hball (hseg t ht)⟩

/-- **Boundary maximum, `C^{1,0}` version.** Let `Ω` be a smooth bounded domain, `z ∈ ∂Ω`, `v`
outward. Let `A` have derivative `A'` at `z`, and let `F` be continuous on `Ω̄`, differentiable
in `Ω` with derivative `DF` continuous on `Ω̄`. If `A − F ≤ A(z) − F(z)` on `Ω̄` near `z`, then
`DF(z) v ≤ A' v`. -/
theorem apply_le_of_isMaxOn_sub {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {z v : E}
    (hz : z ∈ frontier Ω) (hv : 0 < ⟪v, -inwardUnitNormal Ω z⟫) {A F : E → ℝ}
    {A' : E →L[ℝ] ℝ} {DF : E → E →L[ℝ] ℝ} (hA : HasFDerivAt A A' z)
    (hF : ContinuousOn F (closure Ω)) (hDF : ContinuousOn DF (closure Ω))
    (hFd : ∀ x ∈ Ω, HasFDerivAt F (DF x) x)
    (hle : ∀ᶠ x in 𝓝[closure Ω] z, A x - F x ≤ A z - F z) : DF z v ≤ A' v := by
  by_contra hlt
  push Not at hlt
  set w : E := -v with hw
  have hlt' : DF z w < A' w := by
    rw [hw, map_neg, map_neg]
    linarith
  set η : ℝ := (A' w - DF z w) / 2 with hη
  have hηpos : 0 < η := by rw [hη]; linarith
  obtain ⟨ε₁, hε₁, hseg⟩ := exists_add_smul_neg_mem hΩ hz hv
  have hzc : z ∈ closure Ω := frontier_subset_closure hz
  have hline : Continuous fun t : ℝ ↦ z + t • w :=
    continuous_const.add (continuous_id.smul continuous_const)
  have htend : Tendsto (fun t : ℝ ↦ z + t • w) (𝓝[>] 0) (𝓝[closure Ω] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := hline.tendsto 0
      simp only [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hε₁] with t ht
      exact subset_closure (hseg t ht)
  -- the slope of `A` along the segment
  have hAline : HasDerivAt (fun t : ℝ ↦ A (z + t • w)) (A' w) 0 := by
    have hl : HasDerivAt (fun t : ℝ ↦ z + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
    have hA0 : HasFDerivAt A A' (z + (0 : ℝ) • w) := by simpa using hA
    exact hA0.comp_hasDerivAt 0 hl
  have hslope := hAline.tendsto_slope_zero_right
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      A' w - η < t⁻¹ • (A (z + (0 + t) • w) - A (z + (0 : ℝ) • w)) :=
    hslope.eventually (lt_mem_nhds (a := A' w - η) (by linarith))
  have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (A' w - η < t⁻¹ • (A (z + (0 + t) • w) - A (z + (0 : ℝ) • w)) ∧
        A (z + t • w) - F (z + t • w) ≤ A z - F z) ∧ t ∈ Ioo 0 ε₁ :=
    (hev.and (htend.eventually hle)).and (Ioo_mem_nhdsGT hε₁)
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hall
  have hδpos : (0 : ℝ) < δ := hδ
  have key := ObliqueProblem.apply_le_of_sub_le_mul (u := fun x => -F x)
    (Du := fun x => -DF x) (k := -(A' w - η)) (w := w) (ε := δ) hΩ.isOpen hF.neg
    (fun x hx => (hFd x hx).differentiableAt.neg.differentiableWithinAt) hDF.neg
    (fun x hx => ((hFd x hx).neg.fderiv).symm) hzc hδpos
    (fun t ht => hseg t (hsub ht).2)
    (fun t ht => by
      obtain ⟨⟨h1, h2⟩, h3⟩ := hsub ht
      simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at h1
      have ht0 : 0 < t := h3.1
      have h1' : (A' w - η) * t < A (z + t • w) - A z := by
        rw [inv_mul_eq_div, lt_div_iff₀ ht0] at h1
        exact h1
      nlinarith)
  simp only [neg_apply] at key
  linarith

end ReactionDiffusionLib.LamLou.Internal.Ch01Cmp

end
