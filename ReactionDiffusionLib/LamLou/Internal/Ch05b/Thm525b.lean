/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch05b.Thm525a
import ReactionDiffusionLib.LamLou.Internal.ParamDependence.RobinGreen
import ReactionDiffusionLib.LamLou.Internal.DiffusionDependence.BoundaryLipschitz
import ReactionDiffusionLib.LamLou.Internal.GenMaxPrinciple.SmoothBall
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Bumps bent by a defining function (towards Lam–Lou, Thm 5.2.5(1))

Let `ρ` be a `C²` defining function of `Ω` (`ρ > 0` in `Ω`, `ρ = 0` on `∂Ω`, `∇ρ = |∇ρ| ν` on
`∂Ω`). For `y ∈ Ω̄`, `r > 0` and `μ ≥ 0` put

  `q(x) = r² − |x − y|² + μ (ρ(x) − ρ(y))`.

By the second-order Taylor bound `ρ(y) ≥ ρ(z) + ∇ρ(z) · (y − z) − L |y − z|²` at `z ∈ ∂Ω`,
`∇q(z) · ν(z) ≥ 0` at boundary points with `q(z) > 0` as soon as `μ m₀² ≥ 2 L r²`
(`m₀ = min_{∂Ω} |∇ρ|`). With `μ = 2 L r²/m₀²` and `r` small, `{q > 0} ∩ Ω̄` lies in `B_{2r}(y)`,
`q ≤ r² + 2μ G r` there, and `Δ(q⁺)³ ≥ −(12 (2N + 1)²/r²) (q⁺)³`. These bounds do not depend
on `y`, which gives barriers near `∂Ω` that are uniform in the base point.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch05b.exists_defining_bounds`
* `ReactionDiffusionLib.LamLou.Internal.Ch05b.bArg_boundary`
* `ReactionDiffusionLib.LamLou.Internal.Ch05b.lapCubePos_bArg_ge`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch05b

open Set Filter Topology Metric TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal RealInnerProductSpace

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- `∑ᵢ (L eᵢ)² = ‖L‖²` for a linear functional on `ℝᴺ`. -/
theorem sum_sq_apply_single (L : E →L[ℝ] ℝ) :
    ∑ i, (L (EuclideanSpace.single i 1)) ^ 2 = ‖L‖ ^ 2 := by
  set G : E := (InnerProductSpace.toDual ℝ E).symm L with hG
  have hGi : ∀ i, L (EuclideanSpace.single i 1) = G i := fun i => by
    rw [← InnerProductSpace.toDual_symm_apply, EuclideanSpace.inner_single_right]
    simp [hG]
  have hn : ‖G‖ = ‖L‖ := LinearIsometryEquiv.norm_map _ _
  rw [← hn, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => by rw [hGi, Real.norm_eq_abs, sq_abs]

/-- The bent bump argument `q(x) = r² − |x − y|² + μ (ρ(x) − ρ(y))`. -/
@[expose] noncomputable def bArg (ρ : EuclideanSpace ℝ (Fin N) → ℝ) (μ r : ℝ)
    (y x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  r ^ 2 - ‖x - y‖ ^ 2 + μ * (ρ x - ρ y)

theorem bArg_self (ρ : E → ℝ) (μ r : ℝ) (y : E) : bArg ρ μ r y y = r ^ 2 := by
  simp [bArg]

theorem hasFDerivAt_bArg {ρ : E → ℝ} (hρ : Differentiable ℝ ρ) (μ r : ℝ) (y x : E) :
    HasFDerivAt (bArg ρ μ r y) (μ • fderiv ℝ ρ x - (2 : ℝ) • innerSL ℝ (x - y)) x := by
  have h1 : HasFDerivAt (fun x : E => ‖x - y‖ ^ 2)
      (2 • (innerSL ℝ (x - y)).comp (ContinuousLinearMap.id ℝ E)) x :=
    ((hasFDerivAt_id x).sub_const y).norm_sq
  have h2 := ((hasFDerivAt_const (r ^ 2) x).sub h1).add
    (((hρ x).hasFDerivAt.sub_const (ρ y)).const_mul μ)
  change HasFDerivAt (fun x => r ^ 2 - ‖x - y‖ ^ 2 + μ * (ρ x - ρ y)) _ x
  refine h2.congr_fderiv ?_
  ext v
  simp only [zero_sub, add_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, sub_apply, nsmul_eq_mul]
  push_cast
  ring

theorem fderiv_bArg {ρ : E → ℝ} (hρ : Differentiable ℝ ρ) (μ r : ℝ) (y : E) :
    fderiv ℝ (bArg ρ μ r y) = fun x => μ • fderiv ℝ ρ x - (2 : ℝ) • innerSL ℝ (x - y) :=
  funext fun x => (hasFDerivAt_bArg hρ μ r y x).fderiv

theorem contDiff_bArg {ρ : E → ℝ} (hρ : ContDiff ℝ 2 ρ) (μ r : ℝ) (y : E) :
    ContDiff ℝ 2 (bArg ρ μ r y) := by
  unfold bArg
  exact (contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)).add
    (contDiff_const.mul (hρ.sub contDiff_const))

theorem fderiv_bArg_apply {ρ : E → ℝ} (hρ : Differentiable ℝ ρ) (μ r : ℝ) (y x v : E) :
    fderiv ℝ (bArg ρ μ r y) x v = μ * fderiv ℝ ρ x v - 2 * ⟪x - y, v⟫ := by
  rw [fderiv_bArg hρ]
  simp [inner_sub_left]

/-- Second derivatives from the derivative of a directional derivative. -/
theorem fderiv_fderiv_apply_of_hasFDerivAt {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (u v : E) {D : E →L[ℝ] ℝ}
    (hD : HasFDerivAt (fun z => fderiv ℝ f z v) D x) :
    fderiv ℝ (fderiv ℝ f) x u v = D u := by
  have h := hf.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  rw [hD.unique h]
  simp

theorem fderiv_fderiv_bArg_apply {ρ : E → ℝ} (hρ : ContDiff ℝ 2 ρ) (μ r : ℝ) (y x u v : E) :
    fderiv ℝ (fderiv ℝ (bArg ρ μ r y)) x u v =
      μ * fderiv ℝ (fderiv ℝ ρ) x u v - 2 * ⟪v, u⟫ := by
  have hρ1 : Differentiable ℝ ρ := hρ.differentiable two_ne_zero
  have hd : Differentiable ℝ (fderiv ℝ ρ) :=
    (hρ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hq2 : Differentiable ℝ (fderiv ℝ (bArg ρ μ r y)) :=
    ((contDiff_bArg hρ μ r y).fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hA := (hd x).hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have hB : HasFDerivAt (fun z => innerSL ℝ v (z - y))
      ((innerSL ℝ v).comp (ContinuousLinearMap.id ℝ E)) x :=
    (innerSL ℝ v).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)
  have hC := (hA.const_mul μ).sub (hB.const_mul 2)
  have heq : (fun z => fderiv ℝ (bArg ρ μ r y) z v) =
      fun z => μ * fderiv ℝ ρ z v - 2 * innerSL ℝ v (z - y) := funext fun z => by
    rw [fderiv_bArg_apply hρ1, innerSL_apply_apply, real_inner_comm]
  have hC' : HasFDerivAt (fun z => fderiv ℝ (bArg ρ μ r y) z v)
      (μ • ((fderiv ℝ ρ x).comp (0 : E →L[ℝ] E) + (fderiv ℝ (fderiv ℝ ρ) x).flip v) -
        (2 : ℝ) • (innerSL ℝ v).comp (ContinuousLinearMap.id ℝ E)) x := by
    rw [heq]; exact hC
  rw [fderiv_fderiv_apply_of_hasFDerivAt (hq2 x) u v hC']
  simp

theorem sum_fderiv_fderiv_bArg {ρ : E → ℝ} (hρ : ContDiff ℝ 2 ρ) (μ r : ℝ) (y x : E) :
    ∑ i, fderiv ℝ (fderiv ℝ (bArg ρ μ r y)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) =
      μ * ∑ i, fderiv ℝ (fderiv ℝ ρ) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) - 2 * N := by
  rw [show (2 : ℝ) * N = ∑ _i : Fin N, (2 : ℝ) by simp [mul_comm], Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [fderiv_fderiv_bArg_apply hρ]
    simp

/-- Lower bound for `|∇q|`: `|∇q(x)| |x − y| ≥ 2 |x − y|² − μ G |x − y|`. -/
theorem norm_fderiv_bArg_mul_ge {ρ : E → ℝ} (hρ : Differentiable ℝ ρ) {μ G : ℝ} (hμ : 0 ≤ μ)
    (r : ℝ) (y x : E) (hG : ‖fderiv ℝ ρ x‖ ≤ G) :
    2 * ‖x - y‖ ^ 2 - μ * G * ‖x - y‖ ≤ ‖fderiv ℝ (bArg ρ μ r y) x‖ * ‖x - y‖ := by
  have h1 := fderiv_bArg_apply hρ μ r y x (x - y)
  rw [real_inner_self_eq_norm_sq] at h1
  have h2 : |fderiv ℝ (bArg ρ μ r y) x (x - y)| ≤ ‖fderiv ℝ (bArg ρ μ r y) x‖ * ‖x - y‖ := by
    rw [← Real.norm_eq_abs]
    exact ContinuousLinearMap.le_opNorm _ _
  have h3 : |fderiv ℝ ρ x (x - y)| ≤ ‖fderiv ℝ ρ x‖ * ‖x - y‖ := by
    rw [← Real.norm_eq_abs]
    exact ContinuousLinearMap.le_opNorm _ _
  have h4 : ‖fderiv ℝ ρ x‖ * ‖x - y‖ ≤ G * ‖x - y‖ :=
    mul_le_mul_of_nonneg_right hG (norm_nonneg _)
  have h5 := (abs_le.1 h3).2
  have h6 := (abs_le.1 h2).1
  nlinarith [mul_le_mul_of_nonneg_left (h5.trans h4) hμ]

/-- **Bounds attached to a defining function** of a bounded smooth connected domain. -/
theorem exists_defining_bounds {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) :
    ∃ ρ : E → ℝ, ContDiff ℝ 2 ρ ∧ (∀ x ∈ closure Ω, 0 ≤ ρ x) ∧ (∀ z ∈ frontier Ω, ρ z = 0) ∧
    ∃ G L H m₀ : ℝ, 0 ≤ G ∧ 0 ≤ L ∧ 0 ≤ H ∧ 0 < m₀ ∧
      (∀ x ∈ closure Ω, ‖fderiv ℝ ρ x‖ ≤ G) ∧
      (∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |ρ x - ρ y| ≤ G * ‖x - y‖) ∧
      (∀ x ∈ closure Ω, |∑ i, fderiv ℝ (fderiv ℝ ρ) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1)| ≤ H) ∧
      (∀ z ∈ closure Ω, ∀ y ∈ closure Ω, ρ y - ρ z - fderiv ℝ ρ z (y - z) ≤ L * ‖y - z‖ ^ 2) ∧
      (∀ z ∈ frontier Ω, m₀ ≤ ‖fderiv ℝ ρ z‖ ∧
        ∀ v, fderiv ℝ ρ z v = ‖fderiv ℝ ρ z‖ * ⟪inwardUnitNormal Ω z, v⟫) := by
  obtain ⟨ρ, hρ, hin, hout, hgr, hk⟩ :=
    ParamDependence.hasDefiningFunction_of_isSmoothConnectedDomain hΩ
  have hΩs := (isSmoothConnectedDomain_iff.1 hΩ).1
  have hΩo := hΩs.isOpen
  have hΩb := hΩs.isBounded
  have hρd : Differentiable ℝ ρ := hρ.differentiable two_ne_zero
  have hρ1 : ContDiff ℝ 1 (fderiv ℝ ρ) := hρ.fderiv_right (by norm_num)
  have hρ2c : Continuous (fderiv ℝ (fderiv ℝ ρ)) :=
    (hρ.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
  have hcl : closure Ω ⊆ {y | 0 ≤ ρ y} :=
    (isClosed_le continuous_const hρd.continuous).closure_subset_iff.2 fun y hy => (hin y hy).le
  obtain ⟨R, hR⟩ := hΩb.closure.subset_closedBall (0 : E)
  have hBc : IsCompact (closedBall (0 : E) R) := isCompact_closedBall _ _
  obtain ⟨L1, hL1⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hBc
    (hρ1.locallyLipschitz.locallyLipschitzOn (s := closedBall 0 R))
  obtain ⟨G0, hG0⟩ := hBc.exists_bound_of_continuousOn hρ1.continuous.continuousOn
  obtain ⟨H0, hH0⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn
    (f := fun x => ∑ i, fderiv ℝ (fderiv ℝ ρ) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1))
    (continuous_finsetSum _ fun i _ =>
      ((hρ2c.clm_apply continuous_const).clm_apply continuous_const)).continuousOn
  -- the normal formula
  have hnorm : ∀ z ∈ frontier Ω, 0 < ‖fderiv ℝ ρ z‖ ∧
      ∀ v, fderiv ℝ ρ z v = ‖fderiv ℝ ρ z‖ * ⟪inwardUnitNormal Ω z, v⟫ := by
    intro z hz
    obtain ⟨k, hk0, hki⟩ := hk z hz
    set G : E := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ ρ z) with hG
    have hGk : G = k • inwardUnitNormal Ω z := by
      ext i
      have : G i = fderiv ℝ ρ z (EuclideanSpace.single i 1) := by
        rw [← InnerProductSpace.toDual_symm_apply, EuclideanSpace.inner_single_right]
        simp [hG]
      rw [this, hki i]
      simp
    have hn1 := (Internal.exists_ball_subset_of_isSmoothBoundedDomain hΩs hz).1
    have hGn : ‖G‖ = ‖fderiv ℝ ρ z‖ := LinearIsometryEquiv.norm_map _ _
    have hkn : ‖fderiv ℝ ρ z‖ = k := by
      rw [← hGn, hGk, norm_smul, hn1, Real.norm_of_nonneg hk0.le, mul_one]
    refine ⟨hkn ▸ hk0, fun v => ?_⟩
    rw [hkn, ← InnerProductSpace.toDual_symm_apply, ← hG, hGk, real_inner_smul_left]
  -- the lower bound `m₀`
  obtain ⟨m₀, hm₀, hm₀le⟩ : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ z ∈ frontier Ω, m₀ ≤ ‖fderiv ℝ ρ z‖ := by
    rcases (frontier Ω).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun z hz => by rw [he] at hz; exact absurd hz (notMem_empty z)⟩
    · have hfrc : IsCompact (frontier Ω) :=
        hΩb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
      obtain ⟨x₀, hx₀, hmin⟩ :=
        hfrc.exists_isMinOn hne (continuous_norm.comp hρ1.continuous).continuousOn
      exact ⟨‖fderiv ℝ ρ x₀‖, (hnorm x₀ hx₀).1, fun z hz => hmin hz⟩
  refine ⟨ρ, hρ, fun x hx => hcl hx, fun z hz =>
    DiffusionDependence.eq_zero_of_mem_frontier hΩo hρd.continuous hin hout hz,
    max G0 0, (L1 : ℝ), max H0 0, m₀, le_max_right _ _, L1.2, le_max_right _ _, hm₀,
    fun x hx => (hG0 x (hR hx)).trans (le_max_left _ _), fun x hx y hy => ?_,
    fun x hx => (hH0 x hx).trans (le_max_left _ _), fun z hz y hy => ?_,
    fun z hz => ⟨hm₀le z hz, (hnorm z hz).2⟩⟩
  · have h := Convex.norm_image_sub_le_of_norm_fderiv_le (f := ρ) (𝕜 := ℝ)
      (fun w _ => hρd w) (fun w hw => (hG0 w hw).trans (le_max_left G0 0))
      (convex_closedBall (0 : E) R) (hR hy) (hR hx)
    rwa [Real.norm_eq_abs] at h
  · have h := DiffusionDependence.abs_sub_sub_fderiv_le hρd (convex_closedBall (0 : E) R) hL1
      (hR hz) (by rw [add_sub_cancel]; exact hR hy)
    rw [add_sub_cancel] at h
    exact (abs_le.1 h).2

variable {Ω : Set (EuclideanSpace ℝ (Fin N))} {ρ : EuclideanSpace ℝ (Fin N) → ℝ}

/-- `{q > 0} ∩ Ω̄ ⊆ B_{2r}(y)`. -/
theorem norm_sub_lt_of_bArg_pos {G μ r : ℝ} (hr : 0 < r) (hμ : 0 ≤ μ) (hμG : μ * G ≤ r / 4)
    (hlip : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |ρ x - ρ y| ≤ G * ‖x - y‖) {x y : E}
    (hx : x ∈ closure Ω) (hy : y ∈ closure Ω) (hq : 0 < bArg ρ μ r y x) : ‖x - y‖ < 2 * r := by
  unfold bArg at hq
  have h1 := (abs_le.1 (hlip x hx y hy)).2
  have h2 : μ * (ρ x - ρ y) ≤ μ * G * ‖x - y‖ := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hμ
  have ht := norm_nonneg (x - y)
  by_contra hc
  push Not at hc
  nlinarith [mul_le_mul_of_nonneg_right hμG ht]

/-- `q ≤ r² + 2 μ G r` on `{q > 0} ∩ Ω̄`. -/
theorem bArg_le {G μ r : ℝ} (hr : 0 < r) (hμ : 0 ≤ μ) (hμG : μ * G ≤ r / 4) (hG : 0 ≤ G)
    (hlip : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |ρ x - ρ y| ≤ G * ‖x - y‖) {x y : E}
    (hx : x ∈ closure Ω) (hy : y ∈ closure Ω) (hq : 0 < bArg ρ μ r y x) :
    bArg ρ μ r y x ≤ r ^ 2 + 2 * μ * G * r := by
  have hlt := norm_sub_lt_of_bArg_pos hr hμ hμG hlip hx hy hq
  unfold bArg
  have h1 := (abs_le.1 (hlip x hx y hy)).2
  have h2 : μ * (ρ x - ρ y) ≤ μ * G * ‖x - y‖ := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hμ
  have h3 : μ * G * ‖x - y‖ ≤ μ * G * (2 * r) :=
    mul_le_mul_of_nonneg_left hlt.le (mul_nonneg hμ hG)
  nlinarith [sq_nonneg ‖x - y‖]

/-- **The boundary sign**: `∇q(z) · ν(z) ≥ 0` at `z ∈ ∂Ω` with `q(z) > 0`, if `μ m₀² ≥ 2 L r²`. -/
theorem bArg_boundary (hρ : Differentiable ℝ ρ) {L m₀ μ r : ℝ} (hL : 0 ≤ L) (hm₀ : 0 < m₀)
    (hμ : 0 ≤ μ) (hμr : 2 * L * r ^ 2 ≤ μ * m₀ ^ 2)
    (hρ0 : ∀ x ∈ closure Ω, 0 ≤ ρ x) (hfr : ∀ z ∈ frontier Ω, ρ z = 0)
    (hT : ∀ z ∈ closure Ω, ∀ y ∈ closure Ω, ρ y - ρ z - fderiv ℝ ρ z (y - z) ≤ L * ‖y - z‖ ^ 2)
    (hn : ∀ z ∈ frontier Ω, m₀ ≤ ‖fderiv ℝ ρ z‖ ∧
        ∀ v, fderiv ℝ ρ z v = ‖fderiv ℝ ρ z‖ * ⟪inwardUnitNormal Ω z, v⟫)
    (hν : ∀ z ∈ frontier Ω, ‖inwardUnitNormal Ω z‖ = 1)
    {y : E} (hy : y ∈ closure Ω) :
    ∀ z ∈ frontier Ω, 0 < bArg ρ μ r y z →
      0 ≤ fderiv ℝ (bArg ρ μ r y) z (inwardUnitNormal Ω z) := by
  intro z hz hq
  have hzc : z ∈ closure Ω := frontier_subset_closure hz
  obtain ⟨hkm, hv⟩ := hn z hz
  have hk0 : 0 < ‖fderiv ℝ ρ z‖ := lt_of_lt_of_le hm₀ hkm
  have hν1 : ⟪inwardUnitNormal Ω z, inwardUnitNormal Ω z⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hν z hz]
    norm_num
  have e1 := fderiv_bArg_apply hρ μ r y z (inwardUnitNormal Ω z)
  rw [hv, hν1, mul_one] at e1
  have e2 : ⟪z - y, inwardUnitNormal Ω z⟫ = -⟪inwardUnitNormal Ω z, y - z⟫ := by
    rw [real_inner_comm, ← inner_neg_right, neg_sub]
  have hTz := hT z hzc y hy
  rw [hv, hfr z hz] at hTz
  have hρy := hρ0 y hy
  have hq' : ‖z - y‖ ^ 2 < r ^ 2 := by
    unfold bArg at hq
    rw [hfr z hz] at hq
    nlinarith [mul_nonneg hμ hρy]
  rw [norm_sub_rev] at hTz
  rw [e1, e2]
  set k := ‖fderiv ℝ ρ z‖
  set a := ⟪inwardUnitNormal Ω z, y - z⟫
  have hka : -(L * ‖z - y‖ ^ 2) ≤ k * a := by linarith
  have hk2 : m₀ ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ hm₀.le hkm 2
  have h3 : 0 ≤ k * (μ * k - 2 * -a) := by
    nlinarith [mul_le_mul_of_nonneg_left hk2 hμ, mul_le_mul_of_nonneg_left hq'.le hL]
  exact (mul_nonneg_iff_of_pos_left hk0).1 h3

/-- **Lower bound for the Laplacian**: `Δ(q⁺)³ ≥ −(12 (2N + 1)²/r²) (q⁺)³` on `Ω̄`. -/
theorem lapCubePos_bArg_ge (hρ : ContDiff ℝ 2 ρ) {G H μ r : ℝ} (hr : 0 < r) (hG : 0 ≤ G)
    (hμ : 0 ≤ μ) (hμG : μ * G ≤ r / 4) (hμH : μ * H ≤ 1)
    (hlip : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |ρ x - ρ y| ≤ G * ‖x - y‖)
    (hGb : ∀ x ∈ closure Ω, ‖fderiv ℝ ρ x‖ ≤ G)
    (hH : ∀ x ∈ closure Ω, |∑ i, fderiv ℝ (fderiv ℝ ρ) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1)| ≤ H)
    {x y : E} (hx : x ∈ closure Ω) (hy : y ∈ closure Ω) :
    -(12 * (2 * (N : ℝ) + 1) ^ 2 / r ^ 2) * cubePos (bArg ρ μ r y) x ≤
      lapCubePos (bArg ρ μ r y) x := by
  by_cases hq : 0 < bArg ρ μ r y x
  swap
  · rw [lapCubePos_of_nonpos (not_lt.1 hq), cubePos_of_nonpos (not_lt.1 hq)]
    simp
  have hρd : Differentiable ℝ ρ := hρ.differentiable two_ne_zero
  have hg := norm_fderiv_bArg_mul_ge hρd hμ r y x (hGb x hx)
  have hl := (abs_le.1 (hlip x hx y hy)).1
  have hS := (abs_le.1 (hH x hx)).1
  have hQdef : bArg ρ μ r y x = r ^ 2 - ‖x - y‖ ^ 2 + μ * (ρ x - ρ y) := rfl
  rw [lapCubePos, cubePos, max_eq_left hq.le, sum_fderiv_fderiv_bArg hρ, sum_sq_apply_single]
  set Q := bArg ρ μ r y x with hQ
  set g := ‖fderiv ℝ (bArg ρ μ r y) x‖ with hgdef
  set t := ‖x - y‖ with htdef
  set S := ∑ i, fderiv ℝ (fderiv ℝ ρ) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)
  set P0 : ℝ := 2 * (N : ℝ) + 1 with hP0def
  have hP01 : 1 ≤ P0 := by rw [hP0def]; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hP : -P0 ≤ μ * S - 2 * N := by
    have : μ * (-H) ≤ μ * S := mul_le_mul_of_nonneg_left hS hμ
    rw [hP0def]; nlinarith
  have hg0 : 0 ≤ g := norm_nonneg _
  have ht0 : 0 ≤ t := norm_nonneg _
  have hμρ : -(μ * G * t) ≤ μ * (ρ x - ρ y) := by
    have := mul_le_mul_of_nonneg_left hl hμ
    linarith
  rw [neg_mul, div_mul_eq_mul_div, neg_le, le_div_iff₀ (by positivity)]
  have h5 : -(3 * Q ^ 2 * (μ * S - 2 * N)) ≤ 3 * Q ^ 2 * P0 := by
    have := mul_le_mul_of_nonneg_left (neg_le.1 hP) (by positivity : (0 : ℝ) ≤ 3 * Q ^ 2)
    linarith
  by_cases hc : r ^ 2 ≤ 4 * P0 * Q
  · have h1 : 0 ≤ 6 * Q * g ^ 2 * r ^ 2 := by positivity
    have h2 : -(3 * Q ^ 2 * (μ * S - 2 * N)) * r ^ 2 ≤ 3 * Q ^ 2 * P0 * r ^ 2 :=
      mul_le_mul_of_nonneg_right h5 (by positivity)
    have h3 : 3 * Q ^ 2 * P0 * r ^ 2 ≤ 3 * Q ^ 2 * P0 * (4 * P0 * Q) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    nlinarith
  · push Not at hc
    have hgr : r / 2 ≤ g := by
      by_contra hlt
      push Not at hlt
      have ht : 2 * t - μ * G < r / 2 := by
        by_contra h'
        push Not at h'
        have tpos : 0 < t := by nlinarith [mul_nonneg hμ hG]
        have h7 : t * (r / 2) ≤ t * g := by nlinarith
        have := le_of_mul_le_mul_left h7 tpos
        linarith
      have ht' : t < 3 * r / 8 := by linarith
      have h8 : μ * G * t ≤ r / 4 * t := mul_le_mul_of_nonneg_right hμG ht0
      have h9 : t ^ 2 ≤ (3 * r / 8) ^ 2 := pow_le_pow_left₀ ht0 ht'.le 2
      have h10 : r / 4 * t ≤ r / 4 * (3 * r / 8) := mul_le_mul_of_nonneg_left ht'.le (by positivity)
      have h11 : 4 * Q ≤ 4 * P0 * Q := by nlinarith
      nlinarith
    have hg2 : r ^ 2 / 4 ≤ g ^ 2 := by nlinarith
    have h4 : 6 * Q * (r ^ 2 / 4) ≤ 6 * Q * g ^ 2 := mul_le_mul_of_nonneg_left hg2 (by positivity)
    have h6 : Q * (4 * P0 * Q) ≤ Q * r ^ 2 := mul_le_mul_of_nonneg_left hc.le hq.le
    have hlap : 0 ≤ 3 * Q ^ 2 * (μ * S - 2 * N) + 6 * Q * g ^ 2 := by nlinarith
    have : 0 ≤ (3 * Q ^ 2 * (μ * S - 2 * N) + 6 * Q * g ^ 2) * r ^ 2 := by positivity
    nlinarith [pow_pos hq 3]

end ReactionDiffusionLib.LamLou.Internal.Ch05b

end
