/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.ParamDependence.RobinGreen
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import ReactionDiffusionLib.LamLou.Internal.GenMaxPrinciple.SmoothBall

/-!
# Lipschitz bounds on the boundary of a smooth bounded domain

Lam–Lou, (1.37) (p. 20): "`n · ∇φ + p^0 φ = 0` on `∂Ω`, where … `0 ≤ p^0 ∈ C^{1+α}(Ω̄)`". The
resolvent of Theorem 1.3.6 is available for boundary coefficients Lipschitz on `∂Ω`. This file
proves, on a bounded domain with a `C²` defining function `ρ` (`ρ > 0` in `Ω`, `ρ ≤ 0` outside,
`Dρ ≠ 0` on `∂Ω`):
* a function continuous on `Ω̄`, differentiable in `Ω` with bounded derivative, is Lipschitz on
  `∂Ω` (two boundary points are joined inside `Ω` by three segments of total length
  `≤ C |x − y|`, shifted along `∇ρ`);
* the outward unit normal `n = −inwardUnitNormal Ω` is Lipschitz on `∂Ω` (`n = −∇ρ/|∇ρ|`).

## Main statements

* `exists_lipschitzOnWith_frontier_of_definingFunction`
* `exists_lipschitzOnWith_frontier`
* `exists_lipschitzOnWith_neg_inwardUnitNormal`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.DiffusionDependence

open Set Metric TauCeti.PDE
open scoped NNReal RealInnerProductSpace

variable {N : ℕ}

/-- **Second-order Taylor bound** from a Lipschitz derivative on a convex set:
`|ρ(z + w) − ρ(z) − Dρ(z) w| ≤ L |w|²`. -/
theorem abs_sub_sub_fderiv_le {ρ : EuclideanSpace ℝ (Fin N) → ℝ} (hρ : Differentiable ℝ ρ)
    {B : Set (EuclideanSpace ℝ (Fin N))} (hB : Convex ℝ B) {L : ℝ≥0}
    (hL : LipschitzOnWith L (fderiv ℝ ρ) B) {z w : EuclideanSpace ℝ (Fin N)} (hz : z ∈ B)
    (hzw : z + w ∈ B) : |ρ (z + w) - ρ z - fderiv ℝ ρ z w| ≤ L * ‖w‖ ^ 2 := by
  have hs : segment ℝ z (z + w) ⊆ B := hB.segment_subset hz hzw
  have key := (convex_segment z (z + w)).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
    (f := ρ) (φ := fderiv ℝ ρ z) (C := L * ‖w‖) (fun y _ => hρ y) (fun y hy => by
      rw [← dist_eq_norm]
      refine (hL.dist_le_mul y (hs hy) z hz).trans ?_
      gcongr
      rw [segment_eq_image'] at hy
      obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := hy
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h0,
        add_sub_cancel_left]
      exact mul_le_of_le_one_left (norm_nonneg w) h1)
    (left_mem_segment ℝ z (z + w)) (right_mem_segment ℝ z (z + w))
  rw [add_sub_cancel_left, Real.norm_eq_abs] at key
  calc _ ≤ L * ‖w‖ * ‖w‖ := key
    _ = L * ‖w‖ ^ 2 := by ring

/-- **Mean value bound up to the boundary**: if `x ∈ Ω̄` and `x + τ v ∈ Ω` for `0 < τ ≤ t`,
then `|f(x + t v) − f(x)| ≤ K |v| t`, for `f` continuous on `Ω̄` with `|Df| ≤ K` in `Ω`. -/
theorem abs_sub_le_of_mem_closure {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {K : ℝ} (hf : ContinuousOn f (closure Ω))
    (hfd : ∀ x ∈ Ω, DifferentiableAt ℝ f x) (hK : ∀ x ∈ Ω, ‖fderiv ℝ f x‖ ≤ K)
    {x v : EuclideanSpace ℝ (Fin N)} {t : ℝ} (ht : 0 ≤ t) (hx : x ∈ closure Ω)
    (hseg : ∀ τ ∈ Ioc 0 t, x + τ • v ∈ Ω) :
    |f (x + t • v) - f x| ≤ K * ‖v‖ * t := by
  set g : ℝ → ℝ := fun τ => f (x + (t - τ) • v) with hg
  have hin : ∀ τ ∈ Ico 0 t, x + (t - τ) • v ∈ Ω := fun τ hτ =>
    hseg _ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hmem : ∀ τ ∈ Icc 0 t, x + (t - τ) • v ∈ closure Ω := by
    intro τ hτ
    rcases eq_or_lt_of_le hτ.2 with h | h
    · rw [h, sub_self, zero_smul, add_zero]; exact hx
    · exact subset_closure (hin τ ⟨hτ.1, h⟩)
  have hgc : ContinuousOn g (Icc 0 t) := hf.comp (by fun_prop) hmem
  have hg' : ∀ τ ∈ Ico 0 t,
      HasDerivWithinAt g (-(fderiv ℝ f (x + (t - τ) • v) v)) (Ici τ) τ := by
    intro τ hτ
    have h1 : HasDerivAt (fun τ : ℝ => x + (t - τ) • v) (-v) τ := by
      have := (((hasDerivAt_id τ).const_sub t).smul_const v).const_add x
      simpa using this
    have := (hfd _ (hin τ hτ)).hasFDerivAt.comp_hasDerivAt τ h1
    rw [map_neg] at this
    exact this.hasDerivWithinAt
  have hb : ∀ τ ∈ Ico 0 t, ‖-(fderiv ℝ f (x + (t - τ) • v) v)‖ ≤ K * ‖v‖ := by
    intro τ hτ
    rw [norm_neg]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hK _ (hin τ hτ)) (norm_nonneg _))
  have := norm_image_sub_le_of_norm_deriv_right_le_segment hgc hg' hb t ⟨ht, le_rfl⟩
  simp only [hg, sub_self, zero_smul, add_zero, sub_zero, Real.norm_eq_abs] at this
  rw [abs_sub_comm]
  linarith

/-- `‖ u/|u| − w/|w| ‖ ≤ 2 |u − w| / |u|` for `u ≠ 0`. -/
theorem norm_normalize_sub_le {u w : EuclideanSpace ℝ (Fin N)} (hu : u ≠ 0) :
    ‖‖u‖⁻¹ • u - ‖w‖⁻¹ • w‖ ≤ 2 * ‖u - w‖ / ‖u‖ := by
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
  by_cases hw : w = 0
  · subst hw
    rw [norm_zero, inv_zero, zero_smul, sub_zero, sub_zero, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hu', inv_mul_cancel₀ hu'.ne', le_div_iff₀ hu']
    linarith
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hc : ‖u‖⁻¹ - ‖w‖⁻¹ = (‖w‖ - ‖u‖) / (‖u‖ * ‖w‖) := by field_simp
  have e : ‖u‖⁻¹ • u - ‖w‖⁻¹ • w = ‖u‖⁻¹ • (u - w) + (‖u‖⁻¹ - ‖w‖⁻¹) • w := by module
  rw [e, hc]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hu',
    abs_div, abs_of_pos (mul_pos hu' hw')]
  have h1 : |‖w‖ - ‖u‖| ≤ ‖u - w‖ := by
    rw [norm_sub_rev]; exact abs_norm_sub_norm_le w u
  have h2 : |‖w‖ - ‖u‖| / (‖u‖ * ‖w‖) * ‖w‖ = |‖w‖ - ‖u‖| / ‖u‖ := by field_simp
  rw [h2, inv_mul_eq_div]
  have h3 : |‖w‖ - ‖u‖| / ‖u‖ ≤ ‖u - w‖ / ‖u‖ := div_le_div_of_nonneg_right h1 hu'.le
  calc ‖u - w‖ / ‖u‖ + |‖w‖ - ‖u‖| / ‖u‖ ≤ ‖u - w‖ / ‖u‖ + ‖u - w‖ / ‖u‖ := by linarith
    _ = 2 * ‖u - w‖ / ‖u‖ := by ring

/-- Bounds attached to a `C²` defining function on a ball `B̄_{R+1}(0) ⊇ Ω̄`: `Dρ` is Lipschitz and
bounded there, and `|Dρ| ≥ m > 0` on `∂Ω`. -/
theorem exists_definingFunction_bounds {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩb : Bornology.IsBounded Ω) {ρ : EuclideanSpace ℝ (Fin N) → ℝ} (hρ : ContDiff ℝ 2 ρ)
    (hgrad : ∀ x ∈ frontier Ω, fderiv ℝ ρ x ≠ 0) (hne : (frontier Ω).Nonempty) :
    ∃ (R : ℝ) (L1 : ℝ≥0) (G0 m : ℝ), closure Ω ⊆ closedBall 0 R ∧
      LipschitzOnWith L1 (fderiv ℝ ρ) (closedBall 0 (R + 1)) ∧
      (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) (R + 1), ‖fderiv ℝ ρ y‖ ≤ G0) ∧
      0 < m ∧ ∀ x ∈ frontier Ω, m ≤ ‖fderiv ℝ ρ x‖ := by
  have hρ1 : ContDiff ℝ 1 (fderiv ℝ ρ) := hρ.fderiv_right (by norm_num)
  obtain ⟨R, hR⟩ := hΩb.closure.subset_closedBall (0 : EuclideanSpace ℝ (Fin N))
  have hBc : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin N)) (R + 1)) :=
    isCompact_closedBall _ _
  obtain ⟨L1, hL1⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hBc
    (hρ1.locallyLipschitz.locallyLipschitzOn (s := closedBall 0 (R + 1)))
  obtain ⟨G0, hG0⟩ := hBc.exists_bound_of_continuousOn hρ1.continuous.continuousOn
  have hfrc : IsCompact (frontier Ω) :=
    hΩb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨x₀, hx₀, hmin⟩ :=
    hfrc.exists_isMinOn hne (continuous_norm.comp hρ1.continuous).continuousOn
  exact ⟨R, L1, G0, ‖fderiv ℝ ρ x₀‖, hR, hL1, hG0, norm_pos_iff.2 (hgrad x₀ hx₀),
    fun x hx => hmin hx⟩

/-- A defining function vanishes on `∂Ω`. -/
theorem eq_zero_of_mem_frontier {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩo : IsOpen Ω)
    {ρ : EuclideanSpace ℝ (Fin N) → ℝ} (hρc : Continuous ρ) (hpos : ∀ x ∈ Ω, 0 < ρ x)
    (hneg : ∀ x ∉ Ω, ρ x ≤ 0) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ frontier Ω) :
    ρ x = 0 := by
  refine le_antisymm (hneg x fun h => ?_) ?_
  · rw [hΩo.frontier_eq] at hx
    exact hx.2 h
  · have hcl : closure Ω ⊆ {y | 0 ≤ ρ y} :=
      (isClosed_le continuous_const hρc).closure_subset_iff.2 fun y hy => (hpos y hy).le
    exact hcl (frontier_subset_closure hx)

/-- **Lipschitz bound on `∂Ω`** from a bounded derivative in `Ω`, on a bounded domain with a
`C²` defining function. -/
theorem exists_lipschitzOnWith_frontier_of_definingFunction
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {ρ : EuclideanSpace ℝ (Fin N) → ℝ} (hρ : ContDiff ℝ 2 ρ) (hpos : ∀ x ∈ Ω, 0 < ρ x)
    (hneg : ∀ x ∉ Ω, ρ x ≤ 0) (hgrad : ∀ x ∈ frontier Ω, fderiv ℝ ρ x ≠ 0)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : ContinuousOn f (closure Ω))
    (hfd : ∀ x ∈ Ω, DifferentiableAt ℝ f x) {K : ℝ} (hK : ∀ x ∈ Ω, ‖fderiv ℝ f x‖ ≤ K) :
    ∃ L : ℝ≥0, LipschitzOnWith L f (frontier Ω) := by
  rcases (frontier Ω).eq_empty_or_nonempty with he | hne
  · exact ⟨0, by rw [he]; exact lipschitzOnWith_empty _ _⟩
  obtain ⟨R, L1, G0, m, hR, hL1, hG0, hm, hmx⟩ :=
    exists_definingFunction_bounds hΩb hρ hgrad hne
  have hρd : Differentiable ℝ ρ := hρ.differentiable (by norm_num)
  have hρ0 : ∀ x ∈ frontier Ω, ρ x = 0 := fun x hx =>
    eq_zero_of_mem_frontier hΩo hρd.continuous hpos hneg hx
  obtain ⟨P, hP⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hf
  have hnearB : ∀ x ∈ frontier Ω, ∀ w : EuclideanSpace ℝ (Fin N), ‖w‖ ≤ 1 →
      x + w ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) (R + 1) := by
    intro x hx w hw
    have := hR (frontier_subset_closure hx)
    rw [mem_closedBall, dist_zero_right] at this ⊢
    linarith [norm_add_le x w]
  have taylor : ∀ x ∈ frontier Ω, ∀ w : EuclideanSpace ℝ (Fin N), ‖w‖ ≤ 1 →
      fderiv ℝ ρ x w - L1 * ‖w‖ ^ 2 ≤ ρ (x + w) := by
    intro x hx w hw
    have h := abs_sub_sub_fderiv_le hρd (convex_closedBall _ _) hL1
      (by simpa using hnearB x hx 0 (by simp)) (hnearB x hx w hw)
    rw [hρ0 x hx, sub_zero] at h
    linarith [neg_abs_le (ρ (x + w) - fderiv ℝ ρ x w)]
  obtain ⟨x₀, hx₀⟩ := hne
  have hG0' : 0 ≤ G0 := (norm_nonneg _).trans (hG0 x₀ (by simpa using hnearB x₀ hx₀ 0 (by simp)))
  have hP0 : 0 ≤ P := (norm_nonneg _).trans (hP x₀ (frontier_subset_closure hx₀))
  set A := (G0 + 1) / m with hA
  have hA0 : 0 < A := by positivity
  set c1 : ℝ := (L1 : ℝ) + 1 with hc1
  have hc10 : 0 < c1 := by positivity
  have hL1c : (L1 : ℝ) ≤ c1 := by linarith
  set δ0 := min (1 / (A + 1)) (min (m / (2 * c1 * (A + 1))) (1 / (2 * c1 * (A + 1) ^ 2)))
    with hδ0
  have hδ00 : 0 < δ0 := by positivity
  set Lc := max (K * (2 * A + 1)) (2 * P / δ0) with hLc
  refine ⟨Real.toNNReal Lc, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  rw [Real.coe_toNNReal _ (le_max_of_le_right (by positivity)), Real.dist_eq]
  set δ := dist x y with hδ
  rcases lt_or_ge δ δ0 with hδs | hδl
  swap
  · have hx' := hP x (frontier_subset_closure hx)
    have hy' := hP y (frontier_subset_closure hy)
    rw [Real.norm_eq_abs] at hx' hy'
    calc |f x - f y| ≤ |f x| + |f y| := abs_sub _ _
      _ ≤ 2 * P / δ0 * δ0 := by
        rw [div_mul_cancel₀ _ hδ00.ne']; linarith
      _ ≤ 2 * P / δ0 * δ := by gcongr
      _ ≤ Lc * δ := by gcongr; exact le_max_right _ _
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ δ) with h0 | hδp
  · have : x = y := dist_eq_zero.1 h0.symm
    subst this
    simp [hδ]
  -- the shift direction `v = ∇ρ(x)/|∇ρ(x)|`
  set Gx := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm (fderiv ℝ ρ x)
    with hGx
  set a := ‖fderiv ℝ ρ x‖ with ha
  have hGn : ‖Gx‖ = a := LinearIsometryEquiv.norm_map _ _
  have hma : m ≤ a := hmx x hx
  have ha0 : 0 < a := hm.trans_le hma
  set v := a⁻¹ • Gx with hv
  have hv1 : ‖v‖ = 1 := by
    rw [hv, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ha0, hGn, inv_mul_cancel₀ ha0.ne']
  have hav : fderiv ℝ ρ x v = a := by
    rw [← InnerProductSpace.toDual_symm_apply, ← hGx, hv, inner_smul_right,
      real_inner_self_eq_norm_sq, hGn]
    field_simp
  set t := A * δ with ht
  have ht0 : 0 < t := by positivity
  have hA1δ : (A + 1) * δ < 1 := by
    have := (lt_of_lt_of_le hδs (min_le_left _ _))
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  have hsm1 : c1 * ((A + 1) * δ) < m / 2 := by
    have := (lt_of_lt_of_le hδs ((min_le_right _ _).trans (min_le_left _ _)))
    rw [lt_div_iff₀ (by positivity)] at this
    nlinarith
  have hsm2 : c1 * (A + 1) ^ 2 * δ < 1 / 2 := by
    have := (lt_of_lt_of_le hδs ((min_le_right _ _).trans (min_le_right _ _)))
    rw [lt_div_iff₀ (by positivity)] at this
    nlinarith
  have htδ : t + δ = (A + 1) * δ := by rw [ht]; ring
  have htm : t * m = (G0 + 1) * δ := by
    rw [ht, hA]; field_simp
  have hL1t : (L1 : ℝ) * (t + δ) < m / 2 := by
    rw [htδ]
    calc (L1 : ℝ) * ((A + 1) * δ) ≤ c1 * ((A + 1) * δ) := by gcongr
      _ < m / 2 := hsm1
  have hτv : ∀ τ : ℝ, 0 < τ → τ ≤ t → ‖τ • v‖ = τ ∧ ‖τ • v‖ ≤ 1 := fun τ hτ hτt => by
    rw [norm_smul, hv1, mul_one, Real.norm_of_nonneg hτ.le]
    exact ⟨rfl, by linarith⟩
  have hxs : ∀ τ ∈ Ioc 0 t, x + τ • v ∈ Ω := by
    intro τ ⟨hτ, hτt⟩
    by_contra hc
    obtain ⟨hn, hn1⟩ := hτv τ hτ hτt
    have h1 := taylor x hx (τ • v) hn1
    rw [map_smul, hav, hn, smul_eq_mul] at h1
    have h2 := hneg _ hc
    have h3 : (L1 : ℝ) * τ < a := by
      have : (L1 : ℝ) * τ ≤ L1 * (t + δ) := by gcongr; linarith
      linarith
    have h4 : 0 < τ * (a - L1 * τ) := mul_pos hτ (by linarith)
    nlinarith
  have hys : ∀ τ ∈ Ioc 0 t, y + τ • v ∈ Ω := by
    intro τ ⟨hτ, hτt⟩
    by_contra hc
    obtain ⟨hn, hn1⟩ := hτv τ hτ hτt
    have h1 := taylor y hy (τ • v) hn1
    rw [map_smul, hn, smul_eq_mul] at h1
    have h2 := hneg _ hc
    have hdiff : |fderiv ℝ ρ y v - fderiv ℝ ρ x v| ≤ L1 * δ := by
      have e : fderiv ℝ ρ y v - fderiv ℝ ρ x v = (fderiv ℝ ρ y - fderiv ℝ ρ x) v := rfl
      rw [e, ← Real.norm_eq_abs]
      refine ((fderiv ℝ ρ y - fderiv ℝ ρ x).le_opNorm v).trans ?_
      rw [hv1, mul_one, ← dist_eq_norm, hδ, dist_comm x y]
      exact hL1.dist_le_mul y (by simpa using hnearB y hy 0 (by simp)) x
        (by simpa using hnearB x hx 0 (by simp))
    have h3 : a - L1 * δ ≤ fderiv ℝ ρ y v := by
      rw [← hav]; linarith [neg_abs_le (fderiv ℝ ρ y v - fderiv ℝ ρ x v)]
    have h4 : (L1 : ℝ) * δ + L1 * τ < a := by
      have : (L1 : ℝ) * δ + L1 * τ ≤ L1 * (t + δ) := by
        have := mul_le_mul_of_nonneg_left hτt (NNReal.coe_nonneg L1); linarith
      linarith
    have h5 : 0 < τ * (a - L1 * δ - L1 * τ) := mul_pos hτ (by linarith)
    nlinarith
  have hmid : ∀ σ ∈ Icc (0 : ℝ) 1, x + t • v + σ • (y - x) ∈ Ω := by
    intro σ ⟨hσ0, hσ1⟩
    by_contra hc
    set w := t • v + σ • (y - x) with hw
    have hyx : ‖y - x‖ = δ := by rw [← dist_eq_norm, dist_comm]
    have hwn : ‖w‖ ≤ t + δ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul t v, norm_smul σ (y - x), hv1, hyx, Real.norm_of_nonneg ht0.le,
        Real.norm_of_nonneg hσ0]
      nlinarith
    have hw1 : ‖w‖ ≤ 1 := by linarith
    have h1 := taylor x hx w hw1
    have h2 := hneg (x + w) (by rw [hw, ← add_assoc]; exact hc)
    have hDw : fderiv ℝ ρ x w = t * a + σ * fderiv ℝ ρ x (y - x) := by
      rw [hw, map_add, map_smul (fderiv ℝ ρ x) t v, map_smul (fderiv ℝ ρ x) σ (y - x), hav,
        smul_eq_mul, smul_eq_mul]
    have hDyx : |fderiv ℝ ρ x (y - x)| ≤ G0 * δ := by
      rw [← Real.norm_eq_abs, ← hyx]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        (hG0 x (by simpa using hnearB x hx 0 (by simp))) (norm_nonneg _))
    have h3 : σ * fderiv ℝ ρ x (y - x) ≥ -(G0 * δ) := by
      have := neg_abs_le (fderiv ℝ ρ x (y - x))
      have h' : σ * |fderiv ℝ ρ x (y - x)| ≤ G0 * δ := by
        calc σ * |fderiv ℝ ρ x (y - x)| ≤ 1 * (G0 * δ) := by gcongr
          _ = G0 * δ := one_mul _
      have : σ * fderiv ℝ ρ x (y - x) ≥ σ * (-|fderiv ℝ ρ x (y - x)|) :=
        mul_le_mul_of_nonneg_left this hσ0
      linarith
    have h4 : (L1 : ℝ) * ‖w‖ ^ 2 ≤ c1 * (t + δ) ^ 2 := by
      have : ‖w‖ ^ 2 ≤ (t + δ) ^ 2 := by gcongr
      calc (L1 : ℝ) * ‖w‖ ^ 2 ≤ c1 * ‖w‖ ^ 2 := by gcongr
        _ ≤ c1 * (t + δ) ^ 2 := by gcongr
    have h5 : c1 * (t + δ) ^ 2 < δ / 2 := by
      rw [htδ]
      have := mul_lt_mul_of_pos_right hsm2 hδp
      have e : c1 * ((A + 1) * δ) ^ 2 = c1 * (A + 1) ^ 2 * δ * δ := by ring
      rw [e]
      linarith
    have h6 : t * m ≤ t * a := mul_le_mul_of_nonneg_left hma ht0.le
    linarith
  -- the three estimates
  have e1 := abs_sub_le_of_mem_closure hf hfd hK ht0.le (frontier_subset_closure hx) hxs
  have e2 := abs_sub_le_of_mem_closure hf hfd hK ht0.le (frontier_subset_closure hy) hys
  rw [hv1, mul_one] at e1 e2
  have hseg : segment ℝ (x + t • v) (y + t • v) ⊆ Ω := by
    rw [segment_eq_image']
    rintro _ ⟨σ, hσ, rfl⟩
    have := hmid σ hσ
    convert this using 1
    module
  have e3 := (convex_segment (x + t • v) (y + t • v)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => hfd z (hseg hz)) (fun z hz => hK z (hseg hz)) (left_mem_segment ℝ _ _)
    (right_mem_segment ℝ _ _)
  have hyx : ‖y + t • v - (x + t • v)‖ = δ := by
    rw [add_sub_add_right_eq_sub, ← dist_eq_norm, dist_comm]
  rw [hyx, Real.norm_eq_abs] at e3
  have hK2 : K * (2 * A + 1) * δ ≤ Lc * δ := by gcongr; exact le_max_left _ _
  have hKt : K * t = K * A * δ := by rw [ht]; ring
  rw [abs_le] at e1 e2 e3 ⊢
  constructor
  · linarith [e1.1, e2.2, e3.1]
  · linarith [e1.2, e2.1, e3.2]

/-- **Lipschitz bound on `∂Ω`** for a function continuous on `Ω̄`, differentiable in `Ω` with
bounded derivative, on a bounded smooth connected domain. -/
theorem exists_lipschitzOnWith_frontier {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure Ω)) (hfd : ∀ x ∈ Ω, DifferentiableAt ℝ f x) {K : ℝ}
    (hK : ∀ x ∈ Ω, ‖fderiv ℝ f x‖ ≤ K) : ∃ L : ℝ≥0, LipschitzOnWith L f (frontier Ω) := by
  obtain ⟨ρ, hρ, hpos, hneg, hgr, -⟩ :=
    ParamDependence.hasDefiningFunction_of_isSmoothConnectedDomain hΩ
  have hΩs := (isSmoothConnectedDomain_iff.1 hΩ).1
  refine exists_lipschitzOnWith_frontier_of_definingFunction hΩs.isOpen hΩs.isBounded hρ hpos
    hneg (fun x hx h0 => ?_) hf hfd hK
  have := hgr x hx
  simp [h0] at this

/-- **The outward unit normal is Lipschitz on `∂Ω`** (bounded smooth connected domain). -/
theorem exists_lipschitzOnWith_neg_inwardUnitNormal {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun x => -inwardUnitNormal Ω x) (frontier Ω) := by
  obtain ⟨ρ, hρ, -, -, hgr, hk⟩ :=
    ParamDependence.hasDefiningFunction_of_isSmoothConnectedDomain hΩ
  have hΩs := (isSmoothConnectedDomain_iff.1 hΩ).1
  rcases (frontier Ω).eq_empty_or_nonempty with he | hne
  · exact ⟨0, by rw [he]; exact lipschitzOnWith_empty _ _⟩
  have hgrad : ∀ x ∈ frontier Ω, fderiv ℝ ρ x ≠ 0 := fun x hx h0 => by
    have := hgr x hx
    simp [h0] at this
  obtain ⟨R, L1, G0, m, hR, hL1, -, hm, hmx⟩ :=
    exists_definingFunction_bounds hΩs.isBounded hρ hgrad hne
  set G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun x =>
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm (fderiv ℝ ρ x) with hG
  have hGn : ∀ x, ‖G x‖ = ‖fderiv ℝ ρ x‖ := fun x => LinearIsometryEquiv.norm_map _ _
  have hGeq : ∀ x ∈ frontier Ω, inwardUnitNormal Ω x = ‖G x‖⁻¹ • G x := by
    intro x hx
    obtain ⟨k, hk0, hki⟩ := hk x hx
    have hGk : G x = k • inwardUnitNormal Ω x := by
      ext i
      have : G x i = fderiv ℝ ρ x (EuclideanSpace.single i 1) := by
        rw [← InnerProductSpace.toDual_symm_apply, EuclideanSpace.inner_single_right]
        simp [hG]
      rw [this, hki i]
      simp
    have hn1 := (Internal.exists_ball_subset_of_isSmoothBoundedDomain hΩs hx).1
    rw [hGk, norm_smul, hn1, Real.norm_of_nonneg hk0.le, mul_one, smul_smul,
      inv_mul_cancel₀ hk0.ne', one_smul]
  have hB : ∀ x ∈ frontier Ω, x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) (R + 1) := by
    intro x hx
    have := hR (frontier_subset_closure hx)
    rw [mem_closedBall] at this ⊢
    linarith
  refine ⟨Real.toNNReal (2 * L1 / m), LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  rw [Real.coe_toNNReal _ (by positivity), dist_neg_neg, dist_eq_norm, hGeq x hx, hGeq y hy]
  have hGx0 : G x ≠ 0 := by
    rw [← norm_pos_iff, hGn]; exact hm.trans_le (hmx x hx)
  refine (norm_normalize_sub_le hGx0).trans ?_
  have hGxy : ‖G x - G y‖ ≤ L1 * dist x y := by
    rw [hG, ← map_sub, LinearIsometryEquiv.norm_map, ← dist_eq_norm]
    exact hL1.dist_le_mul x (hB x hx) y (hB y hy)
  rw [hGn]
  have hmx' := hmx x hx
  rw [div_le_iff₀ (hm.trans_le hmx')]
  calc 2 * ‖G x - G y‖ ≤ 2 * (L1 * dist x y) := by gcongr
    _ = 2 * L1 / m * dist x y * m := by field_simp
    _ ≤ 2 * L1 / m * dist x y * ‖fderiv ℝ ρ x‖ := by gcongr

end ReactionDiffusionLib.LamLou.Internal.DiffusionDependence

end
