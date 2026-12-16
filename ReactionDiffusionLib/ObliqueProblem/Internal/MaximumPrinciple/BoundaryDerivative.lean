/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Directional derivatives at boundary points along inward segments

Let `Ω` be open, `u` continuous on `Ω̄` and differentiable in `Ω`, and let `Du` be a continuous
extension of `Du = fderiv u` from `Ω` to `Ω̄`. If the segment `z + t w`, `0 < t < ε`, lies in `Ω`
and `u (z + t w) - u z ≤ k t` there, then `Du z w ≤ k`. In particular, at a maximum point
`z ∈ Ω̄` of `u` on `Ω̄` the derivative of `u` along every inward direction is nonpositive. No
Hopf lemma is involved.

We also record the elementary geometric fact that from a point of the sphere `‖z - y‖ = R` every
direction `w` with `⟪w, y - z⟫ > 0` enters the ball `B_R(y)`.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.apply_le_of_sub_le_mul`: the one-sided bound.
* `ReactionDiffusionLib.ObliqueProblem.apply_nonpos_of_isMaxOn`: the boundary maximum case.
* `ReactionDiffusionLib.ObliqueProblem.exists_add_smul_mem_ball`: entering a ball.
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem

open Set Filter Topology Metric
open scoped InnerProductSpace

section Segment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Let `Ω` be open, `u ∈ C(Ω̄)` differentiable in `Ω`, and `Du` continuous on `Ω̄` with
`Du = fderiv u` in `Ω`. If `z ∈ Ω̄`, the segment `z + t w` (`0 < t < ε`) lies in `Ω`, and
`u (z + t w) - u z ≤ k t` there, then `Du z w ≤ k`. -/
theorem apply_le_of_sub_le_mul {Ω : Set E} {u : E → ℝ} {Du : E → E →L[ℝ] ℝ} {z w : E}
    {ε k : ℝ} (hΩ : IsOpen Ω) (hu : ContinuousOn u (closure Ω)) (hud : DifferentiableOn ℝ u Ω)
    (hDu : ContinuousOn Du (closure Ω)) (hDuEq : EqOn Du (fderiv ℝ u) Ω)
    (hz : z ∈ closure Ω) (hε : 0 < ε) (hseg : ∀ t ∈ Ioo 0 ε, z + t • w ∈ Ω)
    (hk : ∀ t ∈ Ioo 0 ε, u (z + t • w) - u z ≤ k * t) : Du z w ≤ k := by
  by_contra hlt
  rw [not_le] at hlt
  set k' : ℝ := (Du z w + k) / 2 with hk'
  have hline : Continuous fun t : ℝ ↦ z + t • w := continuous_const.add (continuous_id.smul
    continuous_const)
  have htend : Tendsto (fun t : ℝ ↦ z + t • w) (𝓝[>] 0) (𝓝[closure Ω] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := hline.tendsto 0
      simp only [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hε] with t ht
      exact subset_closure (hseg t ht)
  have hDtend : Tendsto (fun t : ℝ ↦ Du (z + t • w) w) (𝓝[>] 0) (𝓝 (Du z w)) :=
    ((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto _).comp ((hDu z hz).tendsto.comp htend)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), k' < Du (z + t • w) w ∧ t ∈ Ioo 0 ε :=
    (hDtend.eventually (lt_mem_nhds (by rw [hk']; linarith))).and (Ioo_mem_nhdsGT hε)
  obtain ⟨δ', hδ', hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hδ'pos : (0 : ℝ) < δ' := hδ'
  set δ : ℝ := δ' / 2 with hδ
  have hδpos : 0 < δ := by positivity
  have hδmem : δ ∈ Ioo 0 δ' := ⟨hδpos, by rw [hδ]; linarith⟩
  have hδε : δ ∈ Ioo 0 ε := (hsub hδmem).2
  have hcont : ContinuousOn (fun t : ℝ ↦ u (z + t • w)) (Icc 0 δ) := by
    refine hu.comp hline.continuousOn fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht.1 with h0 | hpos
    · simpa [← h0] using hz
    · exact subset_closure (hseg t ⟨hpos, ht.2.trans_lt hδε.2⟩)
  have hderiv : ∀ t ∈ Ioo 0 δ,
      HasDerivAt (fun t : ℝ ↦ u (z + t • w)) (fderiv ℝ u (z + t • w) w) t := by
    intro t ht
    have hmem : z + t • w ∈ Ω := hseg t ⟨ht.1, ht.2.trans hδε.2⟩
    have hdu : HasFDerivAt u (fderiv ℝ u (z + t • w)) (z + t • w) :=
      ((hud _ hmem).differentiableAt (hΩ.mem_nhds hmem)).hasFDerivAt
    have hl : HasDerivAt (fun t : ℝ ↦ z + t • w) w t := by
      simpa using ((hasDerivAt_id t).smul_const w).const_add z
    exact hdu.comp_hasDerivAt t hl
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ u (z + t • w))
    (fun t ↦ fderiv ℝ u (z + t • w) w) hδpos hcont hderiv
  have hcmem : z + c • w ∈ Ω := hseg c ⟨hc.1, hc.2.trans hδε.2⟩
  have hck : k' < Du (z + c • w) w :=
    (hsub ⟨hc.1, hc.2.trans hδmem.2⟩).1
  rw [hDuEq hcmem] at hck
  have hslope : (u (z + δ • w) - u (z + (0 : ℝ) • w)) / (δ - 0) ≤ k := by
    rw [zero_smul, add_zero, sub_zero, div_le_iff₀ hδpos]
    exact hk δ hδε
  rw [← hceq] at hslope
  linarith

/-- At a maximum point `z ∈ Ω̄` of `u` on `Ω̄`, the derivative `Du z w` along every direction `w`
whose segment `z + t w` (`0 < t < ε`) lies in `Ω` is nonpositive. -/
theorem apply_nonpos_of_isMaxOn {Ω : Set E} {u : E → ℝ} {Du : E → E →L[ℝ] ℝ} {z w : E}
    {ε : ℝ} (hΩ : IsOpen Ω) (hu : ContinuousOn u (closure Ω)) (hud : DifferentiableOn ℝ u Ω)
    (hDu : ContinuousOn Du (closure Ω)) (hDuEq : EqOn Du (fderiv ℝ u) Ω)
    (hz : z ∈ closure Ω) (hmax : IsMaxOn u (closure Ω) z) (hε : 0 < ε)
    (hseg : ∀ t ∈ Ioo 0 ε, z + t • w ∈ Ω) : Du z w ≤ 0 :=
  apply_le_of_sub_le_mul hΩ hu hud hDu hDuEq hz hε hseg fun t ht ↦ by
    have := hmax (subset_closure (hseg t ht))
    simp only [mem_ofPred_eq] at this
    linarith

end Segment

section Ball

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- From a point `z` of the sphere `‖z - y‖ = R`, every direction `w` with `⟪w, y - z⟫ > 0`
enters the open ball `B_R(y)`: `z + t w ∈ B_R(y)` for all small `t > 0`. -/
theorem exists_add_smul_mem_ball {y z w : E} {R : ℝ} (hzR : ‖z - y‖ = R)
    (hw : 0 < ⟪w, y - z⟫_ℝ) : ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε, z + t • w ∈ ball y R := by
  have hR : 0 ≤ R := hzR ▸ norm_nonneg _
  refine ⟨2 * ⟪w, y - z⟫_ℝ / (‖w‖ ^ 2 + 1), by positivity, fun t ht ↦ ?_⟩
  have ht' : t * (‖w‖ ^ 2 + 1) < 2 * ⟪w, y - z⟫_ℝ := (lt_div_iff₀ (by positivity)).1 ht.2
  rw [mem_ball, dist_eq_norm]
  have hsq : ‖z + t • w - y‖ ^ 2 = R ^ 2 - 2 * t * ⟪w, y - z⟫_ℝ + t ^ 2 * ‖w‖ ^ 2 := by
    have : z + t • w - y = (z - y) + t • w := by abel
    rw [this, norm_add_sq_real, hzR, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht.1, mul_pow]
    have : ⟪z - y, w⟫_ℝ = -⟪w, y - z⟫_ℝ := by
      rw [real_inner_comm, ← inner_neg_right, neg_sub]
    rw [this]
    ring
  have hlt : ‖z + t • w - y‖ ^ 2 < R ^ 2 := by
    rw [hsq]
    nlinarith [ht.1, sq_nonneg ‖w‖]
  exact lt_of_pow_lt_pow_left₀ 2 hR hlt

end Ball

end ReactionDiffusionLib.ObliqueProblem
