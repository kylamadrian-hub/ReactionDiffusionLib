/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Topology.MetricSpace.Holder
import PaperLib.Analysis.EllipticPDE.SchauderBoundaryEstimate
import PaperLib.Analysis.EllipticPDE.DomainGeometry
import PaperLib.Analysis.EllipticPDE.HalfBallTaylor
import PaperLib.Analysis.EllipticPDE.HalfSpaceGeometry
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Holder.Interpolation
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison
import TauCeti.Analysis.PDE.Perron.Barrier
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Scaled

/-!
# Boundary `C^{1,α}` regularity for the Dirichlet Poisson problem

Proves global `C^{1,α}(Ω)` a priori regularity (`‖u‖_∞`, `‖Du‖_∞`, and `[Du]_α`) for any
classical solution `u ∈ C⁰(closure Ω) ∩ C²(Ω)` of `Δ u = f` in a bounded `C^{2,α}` domain
`Ω ⊆ ℝ^{m+1}` with `u = 0` on `frontier Ω`, `f ∈ C^{0,α}(Ω)`, and locally `α`-Hölder Hessian.

## Main declarations

* `TauCeti.PDE.exists_c1alpha_of_laplacian_eq_zero_frontier`: global `C^{1,α}(Ω)` bounds on `u`
  and `fderiv ℝ u` for classical solutions of `Δ u = f` vanishing on `frontier Ω`.
-/

public section
noncomputable section

namespace TauCeti.PDE

open Metric Set Filter Topology Real RealInnerProductSpace InnerProductSpace Laplacian
open scoped NNReal

/-! ### Step 4b: Dyadic boundary `C^{1,α}` Taylor expansion -/

/-- Comparison on a half-ball `D₀ = ball 0 R ∩ HalfSpace m` between a `C²` function `w` with
`|Δ w| ≤ Mf` and the harmonic function `h` matching `clampZero E_k ∘ w` on `frontier D₀`. -/
private lemma halfBall_harmonic_comparison {m : ℕ} {R E_k Mf : ℝ}
    (hR : 0 < R) (hE_k : 0 ≤ E_k) (hMf : 0 ≤ Mf)
    {w h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hw_cont : ContinuousOn w (closure (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R ∩ HalfSpace m)))
    (hw_cd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R ∩ HalfSpace m, ContDiffAt ℝ 2 w y)
    (hw_lap : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R ∩ HalfSpace m, |Δ w y| ≤ Mf)
    (hh_harm : HarmonicOnNhd h (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R ∩ HalfSpace m))
    (hh_cont : ContinuousOn h (closure (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R ∩ HalfSpace m)))
    (hh_fr : EqOn h (clampZero E_k ∘ w)
      (frontier (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R ∩ HalfSpace m))) :
    ∀ y ∈ closure (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R ∩ HalfSpace m),
      |w y - h y| ≤ E_k + Mf * R ^ 2 := by
  let D₀ : Set (EuclideanSpace ℝ (Fin (m + 1))) := ball 0 R ∩ HalfSpace m
  have hD₀_open : IsOpen D₀ := isOpen_ball.inter (isOpen_sdHalf m)
  obtain ⟨hD₀_cl, hD₀_int, -⟩ := halfBall_geometry (m := m) hR
  let q : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun y ↦ E_k + Mf / (2 * (m + 1 : ℝ)) * (R ^ 2 - ‖y‖ ^ 2)
  have hq_cd : ContDiff ℝ 2 q :=
    contDiff_const.add (contDiff_const.mul (contDiff_const.sub (contDiff_id.norm_sq ℝ)))
  have hΔq : ∀ y, Δ q y = -Mf := fun y ↦ by
    have hq_eq : q =
        (fun _ : EuclideanSpace ℝ (Fin (m + 1)) ↦ E_k + Mf / (2 * (m + 1 : ℝ)) * R ^ 2) +
        (-(Mf / (2 * (m + 1 : ℝ)))) • (fun w : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖w‖ ^ 2) := by
      ext z; simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hq_eq]
    have hconst : ContDiffAt ℝ 2
        (fun _ : EuclideanSpace ℝ (Fin (m + 1)) ↦ E_k + Mf / (2 * (m + 1 : ℝ)) * R ^ 2) y :=
      contDiffAt_const
    have hns : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖w‖ ^ 2) y :=
      (contDiff_id.norm_sq ℝ).contDiffAt
    have hsq : ContDiffAt ℝ 2
        ((-(Mf / (2 * (m + 1 : ℝ)))) • (fun w : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖w‖ ^ 2)) y :=
      hns.const_smul (-(Mf / (2 * (m + 1 : ℝ))))
    rw [hconst.laplacian_add hsq, congrFun laplacian_const y, Pi.zero_apply, zero_add,
      laplacian_smul _ hns, laplacian_norm_sq, finrank_euclideanSpace_fin, smul_eq_mul]
    push_cast
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm1]
  have hcomp_D₀ : IsCompact (closure D₀) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R).of_isClosed_subset
      isClosed_closure (hD₀_cl ▸ inter_subset_left)
  have hyD : ∀ {y}, y ∈ interior (closure D₀) → y ∈ D₀ := fun {y} hy ↦ by rwa [hD₀_int] at hy
  have hq_fr : ∀ y ∈ frontier (closure D₀), |w y - h y| ≤ q y := fun y hy ↦ by
    have hy_frD : y ∈ frontier D₀ :=
      ⟨by have h1 := hy.1; rwa [closure_closure] at h1,
       by have h2 := hy.2; rw [hD₀_int] at h2; rwa [hD₀_open.interior_eq]⟩
    have hyn : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp (hD₀_cl ▸ frontier_subset_closure hy_frD).1
    rw [hh_fr hy_frD, Function.comp_apply, abs_sub_comm]
    have h1 : |clampZero E_k (w y) - w y| ≤ E_k := abs_clampZero_sub_le hE_k _
    have h2 : 0 ≤ Mf / (2 * (m + 1 : ℝ)) * (R ^ 2 - ‖y‖ ^ 2) :=
      mul_nonneg (by positivity) (by nlinarith [norm_nonneg y])
    simp only [q]; linarith
  have h1 : ∀ ⦃y⦄, y ∈ closure D₀ → (w - h) y ≤ q y :=
    le_of_laplacian_le_of_le_frontier hcomp_D₀ (hw_cont.sub hh_cont) hq_cd.continuous.continuousOn
      (fun y hy ↦ (hw_cd y (hyD hy)).sub (hh_harm y (hyD hy)).1)
      (fun y _ ↦ hq_cd.contDiffAt)
      (fun y hy ↦ by
        rw [(hw_cd y (hyD hy)).laplacian_sub (hh_harm y (hyD hy)).1,
          (hh_harm y (hyD hy)).2.self_of_nhds, Pi.zero_apply, sub_zero, hΔq y]
        exact (abs_le.mp (hw_lap y (hyD hy))).1)
      (fun y hy ↦ (le_abs_self _).trans (hq_fr y hy))
  have h2 : ∀ ⦃y⦄, y ∈ closure D₀ → (h - w) y ≤ q y :=
    le_of_laplacian_le_of_le_frontier hcomp_D₀ (hh_cont.sub hw_cont) hq_cd.continuous.continuousOn
      (fun y hy ↦ (hh_harm y (hyD hy)).1.sub (hw_cd y (hyD hy)))
      (fun y _ ↦ hq_cd.contDiffAt)
      (fun y hy ↦ by
        rw [(hh_harm y (hyD hy)).1.laplacian_sub (hw_cd y (hyD hy)),
          (hh_harm y (hyD hy)).2.self_of_nhds, Pi.zero_apply, zero_sub, hΔq y]
        linarith [(abs_le.mp (hw_lap y (hyD hy))).2])
      (fun y hy ↦ by
        rw [Pi.sub_apply]
        exact (le_abs_self _).trans (by rw [abs_sub_comm]; exact hq_fr y hy))
  intro y hy
  have h1y : w y - h y ≤ q y := h1 hy
  have h2y : h y - w y ≤ q y := h2 hy
  have habs : |w y - h y| ≤ q y := abs_le.mpr ⟨by linarith, h1y⟩
  refine habs.trans ?_
  have hq_le : Mf / (2 * (m + 1 : ℝ)) * (R ^ 2 - ‖y‖ ^ 2) ≤ Mf * R ^ 2 := by
    have hsub : R ^ 2 - ‖y‖ ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg ‖y‖]
    have hdiv : Mf / (2 * (m + 1 : ℝ)) ≤ Mf :=
      div_le_self hMf (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)
    calc Mf / (2 * (m + 1 : ℝ)) * (R ^ 2 - ‖y‖ ^ 2)
        ≤ Mf / (2 * (m + 1 : ℝ)) * R ^ 2 := mul_le_mul_of_nonneg_left hsub (by positivity)
      _ ≤ Mf * R ^ 2 := mul_le_mul_of_nonneg_right hdiv (sq_nonneg R)
  simp only [q]; linarith

/-- Downward frontier-hit bound in rotated coordinates: near the flat base `w 0 ≤ 2 K r_k²`,
the vertical ray hits `frontier U` within distance `3 K r_k²`, yielding `|v w| ≤ 3 L₀ K r_k²`. -/
private lemma dyadic_downward_bound {m : ℕ} {r₀ K L₀ r_k : ℝ}
    (hK : 1 ≤ K) (hL₀ : 0 ≤ L₀) (hrk_pos : 0 < r_k) (hrk_lt_r0 : r_k < r₀)
    (hsk_le_qtr : 2 * K * r_k ^ 2 ≤ r_k / 64)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU_open : IsOpen U)
    {v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hv_lip : ∀ z' ∈ frontier U, ∀ y ∈ closure U, |v y| ≤ L₀ * ‖y - z'‖)
    (htrap_out : ∀ y ∈ ball 0 r₀, y 0 < -(K * ‖y‖ ^ 2) → y ∉ closure U)
    {w : EuclideanSpace ℝ (Fin (m + 1))} (hw : w ∈ closure U)
    (hwn : ‖w‖ ≤ 3 / 4 * r_k) (hw0 : w 0 ≤ 2 * K * r_k ^ 2) :
    |v w| ≤ 3 * L₀ * K * r_k ^ 2 := by
  let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_zero : e₀ 0 = 1 := by simp [e₀]
  set T : ℝ := 3 * K * r_k ^ 2
  have hT_nonneg : 0 ≤ T := by positivity
  have hT_le : T ≤ 3 / 128 * r_k := by simp only [T]; nlinarith
  have hout : w + T • (-e₀) ∉ U := by
    intro hmem
    have hnorm : ‖w + T • (-e₀)‖ < r_k := by
      calc ‖w + T • (-e₀)‖ ≤ ‖w‖ + ‖T • (-e₀)‖ := norm_add_le _ _
        _ = ‖w‖ + T := by
            rw [norm_smul, norm_neg, Real.norm_of_nonneg hT_nonneg, he₀_norm, mul_one]
        _ ≤ 3 / 4 * r_k + 3 / 128 * r_k := by linarith
        _ < r_k := by linarith
    have hcoord : (w + T • (-e₀)) 0 < -(K * ‖w + T • (-e₀)‖ ^ 2) := by
      have hc : (w + T • (-e₀)) 0 = w 0 - T := by
        simp [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, he₀_zero, sub_eq_add_neg]
      rw [hc]
      have hsq : ‖w + T • (-e₀)‖ ^ 2 < r_k ^ 2 := by nlinarith [norm_nonneg (w + T • (-e₀))]
      simp only [T]
      nlinarith
    exact htrap_out _ (mem_ball_zero_iff.mpr (hnorm.trans hrk_lt_r0)) hcoord (subset_closure hmem)
  obtain ⟨t, ht, hfr⟩ := exists_ray_frontier_hit hU_open hT_nonneg hw hout
  have hlip := hv_lip (w + t • (-e₀)) hfr w hw
  have hdist : ‖w - (w + t • (-e₀))‖ = t := by
    rw [show w - (w + t • (-e₀)) = t • e₀ by rw [smul_neg]; abel,
      norm_smul, Real.norm_of_nonneg ht.1, he₀_norm, mul_one]
  rw [hdist] at hlip
  exact hlip.trans (by
    calc L₀ * t ≤ L₀ * T := mul_le_mul_of_nonneg_left ht.2 hL₀
      _ = 3 * L₀ * K * r_k ^ 2 := by simp only [T]; ring)

/-- Harmonic approximation on the shifted half-ball `D₀ = ball 0 (r_k / 2) ∩ HalfSpace m` with
comparison bound and Schwarz-reflection quadratic Taylor expansion. -/
private lemma dyadic_harmonic_approx {m : ℕ} {α : ℝ≥0}
    {r₀ K L₀ Mf A r_k β_k : ℝ}
    (hK : 1 ≤ K) (hL₀ : 0 ≤ L₀) (hMf : 0 ≤ Mf)
    (hrk_pos : 0 < r_k) (hrk_lt_r0 : r_k < r₀)
    (hsk_le_qtr : 2 * K * r_k ^ 2 ≤ r_k / 64)
    (hA_nonneg : 0 ≤ A) (hβk_abs : |β_k| ≤ A)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU_open : IsOpen U)
    {v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hv_cont : ContinuousOn v (closure U)) (hv_cd : ContDiffOn ℝ 2 v U)
    (hv_lip : ∀ z' ∈ frontier U, ∀ y ∈ closure U, |v y| ≤ L₀ * ‖y - z'‖)
    (hv_lap : ∀ y ∈ U, |Δ v y| ≤ Mf)
    (htrap_in : ∀ y ∈ ball 0 r₀, K * ‖y‖ ^ 2 < y 0 → y ∈ U)
    (htrap_out : ∀ y ∈ ball 0 r₀, y 0 < -(K * ‖y‖ ^ 2) → y ∉ closure U)
    (hIH : ∀ y ∈ closure U ∩ ball 0 r_k, |v y - β_k * y 0| ≤ A * r_k ^ (1 + (α : ℝ))) :
    let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
    let s_k : ℝ := 2 * K * r_k ^ 2
    ∃ h_k : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
      (∀ y ∈ closure (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r_k / 2) ∩ HalfSpace m),
        |(v (y + s_k • e₀) - β_k * (y + s_k • e₀) 0) - h_k y| ≤
          (3 * L₀ + 2 * A) * K * r_k ^ 2 + Mf * r_k ^ 2) ∧
      ∃ δβ : ℝ,
        |δβ| ≤ 2 * (2 * (2 ^ (m + 1) * (m + 1 : ℝ))) * A * r_k ^ (α : ℝ) ∧
        ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) ((r_k / 2) / 4) ∩ {z | 0 ≤ z 0},
          |h_k y - δβ * y 0| ≤
            (32 * (m + 1 : ℝ) * (2 ^ (m + 1) * (m + 1 : ℝ)) ^ 2) *
              (A * r_k ^ (1 + (α : ℝ))) / (r_k / 2) ^ 2 * ‖y‖ ^ 2 := by
  intro e₀ s_k
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_zero : e₀ 0 = 1 := by simp [e₀]
  have hs_k_nonneg : 0 ≤ s_k := by positivity
  have hR_k_pos : 0 < r_k / 2 := half_pos hrk_pos
  obtain ⟨hD₀_cl, hD₀_int, hD₀_ext⟩ := halfBall_geometry (m := m) hR_k_pos
  have hD₀_open : IsOpen (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r_k / 2) ∩ HalfSpace m) :=
    isOpen_ball.inter (isOpen_sdHalf m)
  have hcoord_eq : (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ z 0) = coordZeroL m :=
    funext fun z ↦ (coordZeroL_apply m z).symm
  have hcoord_cd : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ z 0) :=
    hcoord_eq ▸ (coordZeroL m).contDiff
  have hshift_sub :
      ∀ y ∈ closure (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r_k / 2) ∩ HalfSpace m),
        y + s_k • e₀ ∈ U ∧ y + s_k • e₀ ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_k := by
    intro y hy
    rw [hD₀_cl] at hy
    have hyn : ‖y‖ ≤ r_k / 2 := mem_closedBall_zero_iff.mp hy.1
    have hnorm : ‖y + s_k • e₀‖ ≤ 3 / 4 * r_k := by
      calc ‖y + s_k • e₀‖ ≤ ‖y‖ + ‖s_k • e₀‖ := norm_add_le _ _
        _ = ‖y‖ + s_k := by rw [norm_smul, Real.norm_of_nonneg hs_k_nonneg, he₀_norm, mul_one]
        _ ≤ r_k / 2 + r_k / 64 := by linarith
        _ ≤ 3 / 4 * r_k := by linarith
    have hball : y + s_k • e₀ ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_k :=
      mem_ball_zero_iff.mpr (hnorm.trans_lt (by linarith))
    have hin : y + s_k • e₀ ∈ U := by
      refine htrap_in _ (ball_subset_ball hrk_lt_r0.le hball) ?_
      have hcoord : (y + s_k • e₀) 0 = y 0 + s_k := by
        simp [PiLp.add_apply, PiLp.smul_apply, he₀_zero]
      rw [hcoord]
      have hsq : ‖y + s_k • e₀‖ ^ 2 ≤ (3 / 4 * r_k) ^ 2 := by nlinarith [norm_nonneg (y + s_k • e₀)]
      have h1 : K * ‖y + s_k • e₀‖ ^ 2 ≤ 9 / 16 * K * r_k ^ 2 := by nlinarith
      have hy0 : 0 ≤ y 0 := hy.2
      have hKrk2 : 0 < K * r_k ^ 2 := by positivity
      simp only [s_k]; linarith
    exact ⟨hin, hball⟩
  let w_k : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun y ↦ v (y + s_k • e₀) - β_k * (y + s_k • e₀) 0
  set E_k : ℝ := (3 * L₀ + 2 * A) * K * r_k ^ 2
  have hE_k : 0 ≤ E_k := by positivity
  have hw_cont : ContinuousOn w_k
      (closure (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r_k / 2) ∩ HalfSpace m)) := by
    have hshift : Continuous fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ y + s_k • e₀ :=
      continuous_id.add continuous_const
    exact (hv_cont.comp hshift.continuousOn fun y hy ↦ subset_closure (hshift_sub y hy).1).sub
      (continuous_const.mul ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp hshift)).continuousOn
  have hw_cd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r_k / 2) ∩ HalfSpace m,
      ContDiffAt ℝ 2 w_k y := fun y hy ↦ by
    have hshift_at : ContDiffAt ℝ 2
        (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ z + s_k • e₀) y :=
      contDiffAt_id.add contDiffAt_const
    have h1 : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ v (z + s_k • e₀)) y :=
      (hv_cd.contDiffAt (hU_open.mem_nhds (hshift_sub y (subset_closure hy)).1)).comp y hshift_at
    have h2 : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ β_k * (z + s_k • e₀) 0) y :=
      contDiffAt_const.mul (hcoord_cd.contDiffAt.comp y hshift_at)
    exact h1.sub h2
  have hw_lap : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r_k / 2) ∩ HalfSpace m,
      |Δ w_k y| ≤ Mf := fun y hy ↦ by
    have hshift_at : ContDiffAt ℝ 2
        (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ z + s_k • e₀) y :=
      contDiffAt_id.add contDiffAt_const
    have h1 : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ v (z + s_k • e₀)) y :=
      (hv_cd.contDiffAt (hU_open.mem_nhds (hshift_sub y (subset_closure hy)).1)).comp y hshift_at
    have h2 : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ β_k * (z + s_k • e₀) 0) y :=
      contDiffAt_const.mul (hcoord_cd.contDiffAt.comp y hshift_at)
    have hΔlin : Δ (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ β_k * (z + s_k • e₀) 0) y = 0 := by
      have heq : (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ β_k * (z + s_k • e₀) 0) =
          fun z ↦ (β_k • coordZeroL m) z + β_k * s_k := by
        ext z
        simp [PiLp.add_apply, PiLp.smul_apply, he₀_zero, coordZeroL_apply, mul_add]
      rw [heq]
      have hd1 : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
          (β_k • coordZeroL m) z + β_k * s_k) = fun _ ↦ β_k • coordZeroL m := by
        ext z u
        exact congrArg (fun L : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ ↦ L u)
          (((β_k • coordZeroL m).hasFDerivAt.add_const (β_k * s_k)).fderiv)
      rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _
        (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin (m + 1))))]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [iteratedFDeriv_two_apply, hd1, fderiv_const_apply]
      simp
    have hw_sub : w_k = (fun z ↦ v (z + s_k • e₀)) - (fun z ↦ β_k * (z + s_k • e₀) 0) := rfl
    rw [hw_sub, h1.laplacian_sub h2, hΔlin, sub_zero,
      congrFun (laplacian_comp_add_right v (s_k • e₀)) y]
    exact hv_lap _ (hshift_sub y (subset_closure hy)).1
  have hw_bdd : ∀ y ∈ closure (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r_k / 2) ∩ HalfSpace m),
      |w_k y| ≤ A * r_k ^ (1 + (α : ℝ)) := fun y hy ↦
    hIH _ ⟨subset_closure (hshift_sub y hy).1, (hshift_sub y hy).2⟩
  have hw_flat : ∀ y ∈ closure (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r_k / 2) ∩ HalfSpace m),
      y 0 = 0 → |w_k y| ≤ E_k := fun y hy hy0 ↦ by
    have hcl : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (r_k / 2) ∩ {z | 0 ≤ z 0} := by
      rwa [hD₀_cl] at hy
    have hyn : ‖y‖ ≤ r_k / 2 := mem_closedBall_zero_iff.mp hcl.1
    have hnorm : ‖y + s_k • e₀‖ ≤ 3 / 4 * r_k := by
      calc ‖y + s_k • e₀‖ ≤ ‖y‖ + ‖s_k • e₀‖ := norm_add_le _ _
        _ = ‖y‖ + s_k := by rw [norm_smul, Real.norm_of_nonneg hs_k_nonneg, he₀_norm, mul_one]
        _ ≤ r_k / 2 + r_k / 64 := by linarith
        _ ≤ 3 / 4 * r_k := by linarith
    have hcoord : (y + s_k • e₀) 0 = s_k := by
      simp [PiLp.add_apply, PiLp.smul_apply, hy0, he₀_zero]
    have hv_le := dyadic_downward_bound hK hL₀ hrk_pos hrk_lt_r0 hsk_le_qtr hU_open hv_lip htrap_out
      (subset_closure (hshift_sub y hy).1) hnorm hcoord.le
    calc |w_k y| = |v (y + s_k • e₀) - β_k * s_k| := by simp only [w_k, hcoord]
      _ ≤ |v (y + s_k • e₀)| + |β_k * s_k| := abs_sub _ _
      _ = |v (y + s_k • e₀)| + |β_k| * s_k := by rw [abs_mul, abs_of_nonneg hs_k_nonneg]
      _ ≤ 3 * L₀ * K * r_k ^ 2 + A * (2 * K * r_k ^ 2) := by gcongr
      _ = E_k := by simp only [E_k]; ring
  have hD₀_bdd : Bornology.IsBounded
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r_k / 2) ∩ HalfSpace m) :=
    isBounded_ball.subset inter_subset_left
  obtain ⟨h_k, hh_harm, hh_cont, hh_fr⟩ :=
    exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier_of_exterior_sphere hD₀_open hD₀_bdd
      hD₀_ext ((continuous_clampZero E_k).comp_continuousOn
        (hw_cont.mono frontier_subset_closure))
  have hh_bdd : ∀ y ∈ closure (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r_k / 2) ∩ HalfSpace m),
      |h_k y| ≤ A * r_k ^ (1 + (α : ℝ)) :=
    abs_le_of_harmonicOnNhd_of_abs_le_frontier
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (r_k / 2)).of_isClosed_subset
        isClosed_closure (by rw [hD₀_cl]; exact inter_subset_left))
      hh_cont (by rwa [hD₀_int]) fun y hy ↦ by
        have hy_frD : y ∈ frontier (ball 0 (r_k / 2) ∩ HalfSpace m) :=
          ⟨by have h1 := hy.1; rwa [closure_closure] at h1,
           by have h2 := hy.2; rw [hD₀_int] at h2; rwa [hD₀_open.interior_eq]⟩
        rw [hh_fr hy_frD]
        exact (abs_clampZero_le hE_k _).trans (hw_bdd y (frontier_subset_closure hy_frD))
  have hwh_diff : ∀ y ∈ closure (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r_k / 2) ∩ HalfSpace m),
      |w_k y - h_k y| ≤ E_k + Mf * r_k ^ 2 := fun y hy ↦
    (halfBall_harmonic_comparison hR_k_pos hE_k hMf hw_cont hw_cd hw_lap hh_harm hh_cont
      hh_fr y hy).trans (by
      have hsq : (r_k / 2) ^ 2 ≤ r_k ^ 2 := by nlinarith
      gcongr)
  have hh_zero : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (r_k / 2),
      y 0 = 0 → h_k y = 0 := fun y hy hy0 ↦ by
    have hy_cl :
        y ∈ closure (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r_k / 2) ∩ HalfSpace m) := by
      rw [hD₀_cl]; exact ⟨hy, hy0.ge⟩
    have hy_fr :
        y ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r_k / 2) ∩ HalfSpace m) := by
      refine ⟨hy_cl, ?_⟩
      rw [hD₀_open.interior_eq]
      exact fun hmem ↦ (mem_sdHalf.mp hmem.2).ne' hy0
    rw [hh_fr hy_fr]
    exact clampZero_eq_zero_of_abs_le (hw_flat y hy_cl hy0)
  have hh_cont' : ContinuousOn h_k
      (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (r_k / 2) ∩ {y | 0 ≤ y 0}) := by
    rwa [← hD₀_cl]
  have hh_bdd' : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (r_k / 2) ∩ {y | 0 ≤ y 0},
      |h_k y| ≤ A * r_k ^ (1 + (α : ℝ)) := fun y hy ↦ hh_bdd y (by rwa [hD₀_cl])
  obtain ⟨δβ, hδβ_abs, hδβ_tay⟩ := halfBall_harmonic_quadratic_taylor hR_k_pos
    (mul_nonneg hA_nonneg (Real.rpow_nonneg hrk_pos.le _)) hh_harm hh_cont' hh_zero hh_bdd'
  have hδβ_le : |δβ| ≤ 2 * (2 * (2 ^ (m + 1) * (m + 1 : ℝ))) * A * r_k ^ (α : ℝ) := by
    refine hδβ_abs.trans_eq ?_
    have hrpow : r_k ^ (1 + (α : ℝ)) / r_k = r_k ^ (α : ℝ) := by
      rw [Real.rpow_add hrk_pos, Real.rpow_one, mul_div_cancel_left₀ _ hrk_pos.ne']
    calc 2 * (2 ^ (m + 1) * (m + 1 : ℝ)) * (A * r_k ^ (1 + (α : ℝ))) / (r_k / 2)
        = 2 * (2 * (2 ^ (m + 1) * (m + 1 : ℝ))) * A * (r_k ^ (1 + (α : ℝ)) / r_k) := by ring
      _ = 2 * (2 * (2 ^ (m + 1) * (m + 1 : ℝ))) * A * r_k ^ (α : ℝ) := by rw [hrpow]
  exact ⟨h_k, hwh_diff, δβ, hδβ_le, hδβ_tay⟩

/-- One dyadic induction step for the boundary `C^{1,α}` Taylor approximation in rotated
coordinates centered at a boundary point. -/
private lemma dyadic_boundary_step {m : ℕ} {α : ℝ≥0} (hα1 : α < 1)
    {r₀ K L₀ Mf θ rStar A r_k β_k : ℝ}
    (hK : 1 ≤ K) (hL₀ : 0 ≤ L₀) (hMf : 0 ≤ Mf)
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 32)
    (hrk_pos : 0 < r_k) (hrk_le_rstar : r_k ≤ rStar) (hrstar_le_r0 : rStar ≤ r₀ / 2)
    (hrstar_le1 : rStar ≤ 1) (hKrstar : 4 * K * rStar ≤ θ)
    (hA_nonneg : 0 ≤ A) (hβk_abs : |β_k| ≤ A)
    (hθ_quad : 16 * (32 * (m + 1 : ℝ) * (2 ^ (m + 1) * (m + 1 : ℝ)) ^ 2) *
      θ ^ (1 - (α : ℝ)) ≤ 1 / 4)
    (hA_step : (2 + 4 * (2 * (2 ^ (m + 1) * (m + 1 : ℝ)))) * K * rStar ^ (1 - (α : ℝ)) /
      θ ^ (1 + (α : ℝ)) ≤ 1 / 4)
    (hLM_step : (3 * L₀ * K + Mf) * rStar ^ (1 - (α : ℝ)) / θ ^ (1 + (α : ℝ)) ≤ (1 / 4) * A)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU_open : IsOpen U)
    {v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hv_cont : ContinuousOn v (closure U)) (hv_cd : ContDiffOn ℝ 2 v U)
    (hv_lip : ∀ z' ∈ frontier U, ∀ y ∈ closure U, |v y| ≤ L₀ * ‖y - z'‖)
    (hv_lap : ∀ y ∈ U, |Δ v y| ≤ Mf)
    (htrap_cl : ∀ y ∈ ball 0 r₀, y ∈ closure U → -(K * ‖y‖ ^ 2) ≤ y 0)
    (htrap_in : ∀ y ∈ ball 0 r₀, K * ‖y‖ ^ 2 < y 0 → y ∈ U)
    (htrap_out : ∀ y ∈ ball 0 r₀, y 0 < -(K * ‖y‖ ^ 2) → y ∉ closure U)
    (hIH : ∀ y ∈ closure U ∩ ball 0 r_k, |v y - β_k * y 0| ≤ A * r_k ^ (1 + (α : ℝ))) :
    ∃ δβ : ℝ,
      |δβ| ≤ 2 * (2 * (2 ^ (m + 1) * (m + 1 : ℝ))) * A * r_k ^ (α : ℝ) ∧
      ∀ y ∈ closure U ∩ ball 0 (θ * r_k),
        |v y - (β_k + δβ) * y 0| ≤ A * (θ * r_k) ^ (1 + (α : ℝ)) := by
  let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_zero : e₀ 0 = 1 := by simp [e₀]
  set C_grad : ℝ := 2 * (2 ^ (m + 1) * (m + 1 : ℝ))
  set C_quad : ℝ := 32 * (m + 1 : ℝ) * (2 ^ (m + 1) * (m + 1 : ℝ)) ^ 2
  set s_k : ℝ := 2 * K * r_k ^ 2
  set R_k : ℝ := r_k / 2
  set E_k : ℝ := (3 * L₀ + 2 * A) * K * r_k ^ 2
  have hs_k_nonneg : 0 ≤ s_k := by positivity
  have hR_k_pos : 0 < R_k := half_pos hrk_pos
  have hrk_lt_r0 : r_k < r₀ := by linarith
  have h2Krk : 2 * K * r_k ≤ θ / 2 := by nlinarith
  have hsk_le : s_k ≤ (θ / 2) * r_k := by simp only [s_k]; nlinarith
  have hsk_le_qtr : 2 * K * r_k ^ 2 ≤ r_k / 64 := by nlinarith
  obtain ⟨hD₀_cl, -, -⟩ := halfBall_geometry (m := m) hR_k_pos
  obtain ⟨h_k, hwh_diff, δβ, hδβ_le, hδβ_tay⟩ := dyadic_harmonic_approx (α := α) hK hL₀ hMf hrk_pos
    hrk_lt_r0 hsk_le_qtr hA_nonneg hβk_abs hU_open hv_cont hv_cd hv_lip hv_lap htrap_in htrap_out
    hIH
  -- Useful power identity for `r_k ^ 2` in terms of `(θ * r_k) ^ (1 + α)`.
  have hrk2_eq : r_k ^ 2 = (r_k ^ (1 - (α : ℝ)) / θ ^ (1 + (α : ℝ))) *
      (θ * r_k) ^ (1 + (α : ℝ)) := by
    rw [Real.mul_rpow hθ_pos.le hrk_pos.le]
    have hθ_ne : θ ^ (1 + (α : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hθ_pos _).ne'
    have h1 : r_k ^ (1 - (α : ℝ)) / θ ^ (1 + (α : ℝ)) *
        (θ ^ (1 + (α : ℝ)) * r_k ^ (1 + (α : ℝ))) =
        r_k ^ (1 - (α : ℝ)) * r_k ^ (1 + (α : ℝ)) := by field_simp [hθ_ne]
    rw [h1, ← Real.rpow_add hrk_pos, show (1 - (α : ℝ)) + (1 + (α : ℝ)) = 2 by ring, Real.rpow_two]
  have hrk_pow_mono : r_k ^ (1 - (α : ℝ)) ≤ rStar ^ (1 - (α : ℝ)) :=
    Real.rpow_le_rpow hrk_pos.le hrk_le_rstar (by linarith only [show (α : ℝ) < 1 from hα1])
  have hrem_bound : ((3 * L₀ * K + Mf) + (2 + 4 * C_grad) * K * A) * r_k ^ 2 ≤
      (1 / 2) * A * (θ * r_k) ^ (1 + (α : ℝ)) := by
    rw [hrk2_eq]
    have h1 : (3 * L₀ * K + Mf) * (r_k ^ (1 - (α : ℝ)) / θ ^ (1 + (α : ℝ))) ≤ (1 / 4) * A := by
      calc (3 * L₀ * K + Mf) * (r_k ^ (1 - (α : ℝ)) / θ ^ (1 + (α : ℝ)))
          ≤ (3 * L₀ * K + Mf) * (rStar ^ (1 - (α : ℝ)) / θ ^ (1 + (α : ℝ))) := by gcongr
        _ = (3 * L₀ * K + Mf) * rStar ^ (1 - (α : ℝ)) / θ ^ (1 + (α : ℝ)) := by ring
        _ ≤ (1 / 4) * A := hLM_step
    have h2 : (2 + 4 * C_grad) * K * A * (r_k ^ (1 - (α : ℝ)) / θ ^ (1 + (α : ℝ))) ≤
        (1 / 4) * A := by
      calc (2 + 4 * C_grad) * K * A * (r_k ^ (1 - (α : ℝ)) / θ ^ (1 + (α : ℝ)))
          = ((2 + 4 * C_grad) * K * r_k ^ (1 - (α : ℝ)) / θ ^ (1 + (α : ℝ))) * A := by ring
        _ ≤ ((2 + 4 * C_grad) * K * rStar ^ (1 - (α : ℝ)) / θ ^ (1 + (α : ℝ))) * A := by gcongr
        _ ≤ (1 / 4) * A := mul_le_mul_of_nonneg_right hA_step hA_nonneg
    have h3 : ((3 * L₀ * K + Mf) + (2 + 4 * C_grad) * K * A) *
        (r_k ^ (1 - (α : ℝ)) / θ ^ (1 + (α : ℝ))) ≤ (1 / 2) * A := by linarith only [h1, h2]
    calc ((3 * L₀ * K + Mf) + (2 + 4 * C_grad) * K * A) *
          (r_k ^ (1 - (α : ℝ)) / θ ^ (1 + (α : ℝ)) * (θ * r_k) ^ (1 + (α : ℝ)))
        = (((3 * L₀ * K + Mf) + (2 + 4 * C_grad) * K * A) *
            (r_k ^ (1 - (α : ℝ)) / θ ^ (1 + (α : ℝ)))) * (θ * r_k) ^ (1 + (α : ℝ)) := by ring
      _ ≤ (1 / 2) * A * (θ * r_k) ^ (1 + (α : ℝ)) :=
          mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (mul_nonneg hθ_pos.le hrk_pos.le) _)
  -- Verify the decay bound on `closure U ∩ ball 0 (θ * r_k)` in Cases A (`y 0 ≥ s_k`) and B.
  refine ⟨δβ, hδβ_le, fun y ⟨hy_cl, hy_ball⟩ ↦ ?_⟩
  have hyn : ‖y‖ < θ * r_k := mem_ball_zero_iff.mp hy_ball
  by_cases hy_ge : s_k ≤ y 0
  · -- Case A: `y' = y - s_k • e₀` lies inside the shifted half-ball `ball 0 (R_k / 4) ∩ {w 0 ≥ 0}`.
    let y' : EuclideanSpace ℝ (Fin (m + 1)) := y - s_k • e₀
    have hy'0 : 0 ≤ y' 0 := by
      simp only [y', PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, he₀_zero, mul_one]
      linarith only [hy_ge]
    have hy'n : ‖y'‖ ≤ 2 * θ * r_k := by
      calc ‖y'‖ ≤ ‖y‖ + ‖s_k • e₀‖ := norm_sub_le _ _
        _ = ‖y‖ + s_k := by rw [norm_smul, Real.norm_of_nonneg hs_k_nonneg, he₀_norm, mul_one]
        _ ≤ θ * r_k + (θ / 2) * r_k := add_le_add hyn.le hsk_le
        _ ≤ 2 * θ * r_k := by nlinarith only [hθ_pos, hrk_pos]
    have hy'_ball : y' ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (R_k / 4) := by
      rw [mem_ball_zero_iff]
      simp only [R_k]
      nlinarith only [hy'n, hθ_le, hrk_pos]
    have hy'_clD : y' ∈ closure (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R_k ∩ HalfSpace m) := by
      rw [hD₀_cl]
      exact ⟨ball_subset_closedBall (ball_subset_ball (by linarith only [hR_k_pos]) hy'_ball), hy'0⟩
    let w_y' : ℝ := v (y' + s_k • e₀) - β_k * (y' + s_k • e₀) 0
    have hsplit : v y - (β_k + δβ) * y 0 =
        (w_y' - h_k y') + (h_k y' - δβ * y' 0) - δβ * s_k := by
      have hy_eq : y' + s_k • e₀ = y := sub_add_cancel y (s_k • e₀)
      have hy'0_eq : y' 0 = y 0 - s_k := by
        simp [y', PiLp.sub_apply, PiLp.smul_apply, he₀_zero]
      simp only [w_y', hy_eq, hy'0_eq]
      ring
    have ht1 : |w_y' - h_k y'| ≤ E_k + Mf * r_k ^ 2 := hwh_diff y' hy'_clD
    have ht2 : |h_k y' - δβ * y' 0| ≤ (1 / 4) * A * (θ * r_k) ^ (1 + (α : ℝ)) := by
      have hraw := hδβ_tay y' ⟨hy'_ball, hy'0⟩
      have hsq : ‖y'‖ ^ 2 ≤ (2 * θ * r_k) ^ 2 := by gcongr
      have hcalc : C_quad * (A * r_k ^ (1 + (α : ℝ))) / R_k ^ 2 * ‖y'‖ ^ 2 ≤
          (16 * C_quad * θ ^ (1 - (α : ℝ))) * A * (θ * r_k) ^ (1 + (α : ℝ)) := by
        have h1 : C_quad * (A * r_k ^ (1 + (α : ℝ))) / R_k ^ 2 * ‖y'‖ ^ 2 ≤
            C_quad * (A * r_k ^ (1 + (α : ℝ))) / R_k ^ 2 * (2 * θ * r_k) ^ 2 := by gcongr
        refine h1.trans_eq ?_
        rw [Real.mul_rpow hθ_pos.le hrk_pos.le]
        have hθ2 : θ ^ (2 : ℝ) = θ ^ (1 - (α : ℝ)) * θ ^ (1 + (α : ℝ)) := by
          rw [← Real.rpow_add hθ_pos]; norm_num
        rw [show (2 * θ * r_k) ^ 2 = 4 * θ ^ (2 : ℝ) * r_k ^ 2 by
            rw [Real.rpow_two]; ring, hθ2]
        simp only [R_k]
        field_simp [hrk_pos.ne']
        ring
      exact hraw.trans (hcalc.trans (by
        have hA_rpow : 0 ≤ A * (θ * r_k) ^ (1 + (α : ℝ)) :=
          mul_nonneg hA_nonneg (Real.rpow_nonneg (mul_nonneg hθ_pos.le hrk_pos.le) _)
        calc (16 * C_quad * θ ^ (1 - (α : ℝ))) * A * (θ * r_k) ^ (1 + (α : ℝ))
            = (16 * C_quad * θ ^ (1 - (α : ℝ))) * (A * (θ * r_k) ^ (1 + (α : ℝ))) := by ring
          _ ≤ (1 / 4) * (A * (θ * r_k) ^ (1 + (α : ℝ))) :=
              mul_le_mul_of_nonneg_right hθ_quad hA_rpow
          _ = (1 / 4) * A * (θ * r_k) ^ (1 + (α : ℝ)) := by ring))
    have ht3 : |δβ * s_k| ≤ 4 * C_grad * K * A * r_k ^ 2 := by
      rw [abs_mul, abs_of_nonneg hs_k_nonneg]
      have hrk_α : r_k ^ (α : ℝ) ≤ 1 :=
        Real.rpow_le_one hrk_pos.le (hrk_le_rstar.trans hrstar_le1) α.coe_nonneg
      calc |δβ| * s_k ≤ (2 * C_grad * A * r_k ^ (α : ℝ)) * (2 * K * r_k ^ 2) :=
            mul_le_mul_of_nonneg_right hδβ_le hs_k_nonneg
        _ ≤ (2 * C_grad * A * 1) * (2 * K * r_k ^ 2) := by gcongr
        _ = 4 * C_grad * K * A * r_k ^ 2 := by ring
    have htri : |v y - (β_k + δβ) * y 0| ≤
        |w_y' - h_k y'| + |h_k y' - δβ * y' 0| + |δβ * s_k| := by
      rw [hsplit]
      linarith only [abs_sub ((w_y' - h_k y') + (h_k y' - δβ * y' 0)) (δβ * s_k),
        abs_add_le (w_y' - h_k y') (h_k y' - δβ * y' 0)]
    have h13 : (E_k + Mf * r_k ^ 2) + 4 * C_grad * K * A * r_k ^ 2 =
        ((3 * L₀ * K + Mf) + (2 + 4 * C_grad) * K * A) * r_k ^ 2 := by
      simp only [E_k]; ring
    have hA_rpow : 0 ≤ A * (θ * r_k) ^ (1 + (α : ℝ)) :=
      mul_nonneg hA_nonneg (Real.rpow_nonneg (mul_nonneg hθ_pos.le hrk_pos.le) _)
    linarith only [htri, ht1, ht2, ht3, h13, hrem_bound, hA_rpow]
  · -- Case B: `y 0 < s_k`, bounded directly by downward frontier hit and quadratic trap.
    push Not at hy_ge
    have hyn_small : ‖y‖ ≤ 3 / 4 * r_k := by nlinarith only [hyn, hθ_le, hrk_pos]
    have hv_le : |v y| ≤ 3 * L₀ * K * r_k ^ 2 :=
      dyadic_downward_bound hK hL₀ hrk_pos hrk_lt_r0 hsk_le_qtr hU_open hv_lip htrap_out
        hy_cl hyn_small hy_ge.le
    have hy0_abs : |y 0| ≤ 2 * K * r_k ^ 2 := by
      have hy_r0 : ‖y‖ < r₀ := by linarith only [hyn_small, hrk_pos, hrk_lt_r0]
      have hlo : -(K * ‖y‖ ^ 2) ≤ y 0 := htrap_cl y (mem_ball_zero_iff.mpr hy_r0) hy_cl
      have hyn_rk : ‖y‖ ≤ r_k := by linarith only [hyn_small, hrk_pos]
      have hsq : ‖y‖ ^ 2 ≤ r_k ^ 2 := by gcongr
      have hKsq : K * ‖y‖ ^ 2 ≤ K * r_k ^ 2 := mul_le_mul_of_nonneg_left hsq (by linarith only [hK])
      have hKrk2 : 0 ≤ K * r_k ^ 2 := mul_nonneg (by linarith only [hK]) (sq_nonneg r_k)
      rw [abs_le]
      simp only [s_k] at hy_ge
      constructor <;> linarith only [hlo, hy_ge, hKsq, hKrk2]
    have hrk_α : r_k ^ (α : ℝ) ≤ 1 :=
      Real.rpow_le_one hrk_pos.le (hrk_le_rstar.trans hrstar_le1) α.coe_nonneg
    have hβ_next : |β_k + δβ| ≤ (1 + 2 * C_grad) * A := by
      calc |β_k + δβ| ≤ |β_k| + |δβ| := abs_add_le _ _
        _ ≤ A + 2 * C_grad * A * r_k ^ (α : ℝ) := add_le_add hβk_abs hδβ_le
        _ ≤ A + 2 * C_grad * A * 1 := by gcongr
        _ = (1 + 2 * C_grad) * A := by ring
    calc |v y - (β_k + δβ) * y 0|
        ≤ |v y| + |β_k + δβ| * |y 0| := by rw [← abs_mul]; exact abs_sub _ _
      _ ≤ 3 * L₀ * K * r_k ^ 2 + ((1 + 2 * C_grad) * A) * (2 * K * r_k ^ 2) :=
          add_le_add hv_le (mul_le_mul hβ_next hy0_abs (abs_nonneg _) (by positivity))
      _ ≤ ((3 * L₀ * K + Mf) + (2 + 4 * C_grad) * K * A) * r_k ^ 2 := by
          have : 0 ≤ Mf * r_k ^ 2 := by positivity
          linarith
      _ ≤ (1 / 2) * A * (θ * r_k) ^ (1 + (α : ℝ)) := hrem_bound
      _ ≤ A * (θ * r_k) ^ (1 + (α : ℝ)) := by
          nlinarith [show (0 : ℝ) ≤ A * (θ * r_k) ^ (1 + (α : ℝ)) by positivity]

/-- **Uniform boundary `C^{1,α}` Taylor decay** at every boundary point `z ∈ frontier Ω`. -/
private lemma laplacian_boundary_c1alpha_decay {m : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsC2AlphaDomain (Nat.succ_pos m) Ω α)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {Mf : ℝ} (hMf : 0 ≤ Mf)
    (hu_cont : ContinuousOn u (closure Ω)) (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hu_bdry : ∀ z ∈ frontier Ω, u z = 0)
    (hΔu : ∀ x ∈ Ω, |Δ u x| ≤ Mf) :
    ∃ (r₀ K L₀ A C_dec : ℝ),
      0 < r₀ ∧ 1 ≤ K ∧ 0 ≤ L₀ ∧ 0 ≤ A ∧ 0 ≤ C_dec ∧
      (∀ x ∈ closure Ω, |u x| ≤ L₀) ∧
      ∀ z ∈ frontier Ω, ∃ (ν : EuclideanSpace ℝ (Fin (m + 1))) (β : ℝ),
        ‖ν‖ = 1 ∧ |β| ≤ A ∧
        (∀ x ∈ ball z r₀, x ∈ closure Ω → -(K * ‖x - z‖ ^ 2) ≤ ⟪x - z, ν⟫) ∧
        (∀ x ∈ ball z r₀, K * ‖x - z‖ ^ 2 < ⟪x - z, ν⟫ → x ∈ Ω) ∧
        ∀ x ∈ closure Ω, |u x - β * ⟪x - z, ν⟫| ≤ C_dec * ‖x - z‖ ^ (1 + (α : ℝ)) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  obtain ⟨r₀, K, hr₀, hK, hext⟩ := exists_uniform_exterior_sphere_and_quadratic_trap hΩ
  obtain ⟨L₀, hL₀, hu_sup, hu_lip⟩ :=
    laplacian_zero_frontier_boundary_lipschitz hΩ hMf hu_cont hu_cd hu_bdry hΔu
  set C_grad : ℝ := 2 * (2 ^ (m + 1) * (m + 1 : ℝ))
  set C_quad : ℝ := 32 * (m + 1 : ℝ) * (2 ^ (m + 1) * (m + 1 : ℝ)) ^ 2
  have hC_grad : 1 ≤ C_grad := by
    have h1 : (1 : ℝ) ≤ 2 ^ (m + 1) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (m + 1 : ℝ) := by norm_cast; omega
    simp only [C_grad]; nlinarith
  have hC_quad : 1 ≤ C_quad := by
    have h1 : (1 : ℝ) ≤ (2 ^ (m + 1) * (m + 1 : ℝ)) ^ 2 := by
      have : (1 : ℝ) ≤ 2 ^ (m + 1) * (m + 1 : ℝ) := by
        have : (1 : ℝ) ≤ 2 ^ (m + 1) := one_le_pow₀ (by norm_num)
        have : (1 : ℝ) ≤ (m + 1 : ℝ) := by norm_cast; omega
        nlinarith
      nlinarith
    have h2 : (1 : ℝ) ≤ (m + 1 : ℝ) := by norm_cast; omega
    simp only [C_quad]; nlinarith
  have hα_pos : (0 : ℝ) < (α : ℝ) := hα
  have h1α_pos : (0 : ℝ) < 1 - (α : ℝ) := by linarith [show (α : ℝ) < 1 from hα1]
  -- Explicit closed-form contraction factor `θ ∈ (0, 1/32]` and base radius `rStar > 0`.
  set θ : ℝ := min (1 / 32) ((1 / (64 * C_quad)) ^ ((1 - (α : ℝ))⁻¹))
  have hθ_pos : 0 < θ := lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
  have hθ_le : θ ≤ 1 / 32 := min_le_left _ _
  have hθ_lt1 : θ < 1 := hθ_le.trans_lt (by norm_num)
  have hθ_quad : 16 * C_quad * θ ^ (1 - (α : ℝ)) ≤ 1 / 4 := by
    have h1 : θ ^ (1 - (α : ℝ)) ≤
        ((1 / (64 * C_quad)) ^ ((1 - (α : ℝ))⁻¹)) ^ (1 - (α : ℝ)) :=
      Real.rpow_le_rpow hθ_pos.le (min_le_right _ _) h1α_pos.le
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ h1α_pos.ne', Real.rpow_one] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 16 * C_quad)
    refine h2.trans_eq ?_
    field_simp [(by linarith : C_quad ≠ 0)]
    ring
  have hθα_lt1 : θ ^ (α : ℝ) < 1 := Real.rpow_lt_one hθ_pos.le hθ_lt1 hα_pos
  have h1mθα : 0 < 1 - θ ^ (α : ℝ) := sub_pos.mpr hθα_lt1
  set r₁ : ℝ := min (min (r₀ / 2) 1) (θ / (4 * K))
  set r₂ : ℝ := ((1 - θ ^ (α : ℝ)) / (2 * C_grad)) ^ ((α : ℝ)⁻¹)
  set r₃ : ℝ := (θ ^ (1 + (α : ℝ)) / (4 * (2 + 4 * C_grad) * K)) ^ ((1 - (α : ℝ))⁻¹)
  set rStar : ℝ := min r₁ (min r₂ r₃)
  have hrstar_pos : 0 < rStar :=
    lt_min (lt_min (lt_min (half_pos hr₀) zero_lt_one) (by positivity))
      (lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _))
  have hrstar_le_r0 : rStar ≤ r₀ / 2 :=
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrstar_le1 : rStar ≤ 1 :=
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hKrstar : 4 * K * rStar ≤ θ := by
    have hle : rStar ≤ θ / (4 * K) := (min_le_left _ _).trans (min_le_right _ _)
    have h1 := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 4 * K)
    rwa [mul_div_cancel₀ _ (by positivity)] at h1
  have hrstar_geom : 2 * C_grad * rStar ^ (α : ℝ) / (1 - θ ^ (α : ℝ)) ≤ 1 := by
    have hle : rStar ≤ r₂ := (min_le_right _ _).trans (min_le_left _ _)
    have h1 : rStar ^ (α : ℝ) ≤ r₂ ^ (α : ℝ) := Real.rpow_le_rpow hrstar_pos.le hle hα_pos.le
    rw [show r₂ ^ (α : ℝ) = (1 - θ ^ (α : ℝ)) / (2 * C_grad) by
      simp only [r₂]; rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα_pos.ne',
        Real.rpow_one]] at h1
    rw [div_le_one h1mθα]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * C_grad)
    rwa [mul_div_cancel₀ _ (by positivity)] at h2
  have hA_step : (2 + 4 * C_grad) * K * rStar ^ (1 - (α : ℝ)) / θ ^ (1 + (α : ℝ)) ≤ 1 / 4 := by
    have hle : rStar ≤ r₃ := (min_le_right _ _).trans (min_le_right _ _)
    have h1 : rStar ^ (1 - (α : ℝ)) ≤ r₃ ^ (1 - (α : ℝ)) :=
      Real.rpow_le_rpow hrstar_pos.le hle h1α_pos.le
    rw [show r₃ ^ (1 - (α : ℝ)) = θ ^ (1 + (α : ℝ)) / (4 * (2 + 4 * C_grad) * K) by
      simp only [r₃]; rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ h1α_pos.ne',
        Real.rpow_one]] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2 + 4 * C_grad) * K)
    have h3 : (2 + 4 * C_grad) * K * (θ ^ (1 + (α : ℝ)) / (4 * (2 + 4 * C_grad) * K)) =
        (1 / 4) * θ ^ (1 + (α : ℝ)) := by
      have hne : (2 + 4 * C_grad) * K ≠ 0 := by positivity
      field_simp [hne]
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hθ_pos _)]
    linarith
  set A : ℝ := max (L₀ / rStar ^ (α : ℝ))
    (4 * (3 * L₀ * K + Mf) * rStar ^ (1 - (α : ℝ)) / θ ^ (1 + (α : ℝ)))
  have hA_nonneg : 0 ≤ A := le_trans (by positivity) (le_max_left _ _)
  have hLM_step : (3 * L₀ * K + Mf) * rStar ^ (1 - (α : ℝ)) / θ ^ (1 + (α : ℝ)) ≤ (1 / 4) * A := by
    have hle : 4 * (3 * L₀ * K + Mf) * rStar ^ (1 - (α : ℝ)) / θ ^ (1 + (α : ℝ)) ≤ A :=
      le_max_right _ _
    have heq : 4 * ((3 * L₀ * K + Mf) * rStar ^ (1 - (α : ℝ)) / θ ^ (1 + (α : ℝ))) =
        4 * (3 * L₀ * K + Mf) * rStar ^ (1 - (α : ℝ)) / θ ^ (1 + (α : ℝ)) := by ring
    linarith
  set C_dec : ℝ := max (A / θ ^ (1 + (α : ℝ)) +
    (2 * C_grad / (1 - θ ^ (α : ℝ))) * A / θ ^ (α : ℝ)) ((L₀ + A) / rStar ^ (α : ℝ))
  have hC_dec : 0 ≤ C_dec := le_trans (by positivity) (le_max_left _ _)
  refine ⟨r₀, K, L₀, A, C_dec, hr₀, hK, hL₀, hA_nonneg, hC_dec, hu_sup, fun z hz ↦ ?_⟩
  obtain ⟨ν, hν, -, htrap_cl0, htrap_in0, htrap_out0⟩ := hext z hz
  -- Rotate and translate so `z` maps to `0` and `ν` maps to `e₀`.
  let Q : E ≃ₗᵢ[ℝ] E := householderFrame ν hν
  have hQ0 : ∀ y : E, ⟪Q y, ν⟫ = y 0 := inner_householderFrame_single_zero ν hν
  let T : E → E := fun y ↦ z + Q y
  have hT_cont : Continuous T := continuous_const.add Q.continuous
  let Tinv : E → E := fun x ↦ Q.symm (x - z)
  have hT_left : Function.LeftInverse Tinv T := fun y ↦ by simp [T, Tinv]
  have hT_right : Function.RightInverse Tinv T := fun x ↦ by simp [T, Tinv]
  let hHomeo : E ≃ₜ E :=
    { toFun := T, invFun := Tinv, left_inv := hT_left, right_inv := hT_right,
      continuous_toFun := hT_cont,
      continuous_invFun := Q.symm.continuous.comp (continuous_id.sub continuous_const) }
  let U : Set E := T ⁻¹' Ω
  have hU_open : IsOpen U := hΩ.isOpen.preimage hT_cont
  have hU_cl : closure U = T ⁻¹' closure Ω := (hHomeo.preimage_closure Ω).symm
  have hU_fr : frontier U = T ⁻¹' frontier Ω := (hHomeo.preimage_frontier Ω).symm
  let v : E → ℝ := fun y ↦ u (T y)
  have hv_cont : ContinuousOn v (closure U) :=
    hu_cont.comp hT_cont.continuousOn (fun y hy ↦ by rw [hU_cl] at hy; exact hy)
  have hv_cd : ContDiffOn ℝ 2 v U :=
    hu_cd.comp (contDiff_const.add Q.toContinuousLinearEquiv.contDiff).contDiffOn
      (fun _ hy ↦ hy)
  have hv_lip : ∀ z' ∈ frontier U, ∀ y ∈ closure U, |v y| ≤ L₀ * ‖y - z'‖ := fun z' hz' y hy ↦ by
    have h1 := hu_lip (T z') (by rw [hU_fr] at hz'; exact hz') (T y) (by rw [hU_cl] at hy; exact hy)
    have hdist : ‖T y - T z'‖ = ‖y - z'‖ := by
      simp only [T, add_sub_add_left_eq_sub, ← map_sub, LinearIsometryEquiv.norm_map]
    rwa [hdist] at h1
  have hv_lap : ∀ y ∈ U, |Δ v y| ≤ Mf := fun y hy ↦ by
    have hv_eq : v = (fun x ↦ u (x + z)) ∘ Q := by
      ext w; simp only [v, T, Function.comp_apply, add_comm]
    rw [hv_eq, congrFun (laplacian_comp_linearIsometryEquiv_right Q _) y, Function.comp_apply,
      congrFun (laplacian_comp_add_right u z) (Q y),
      show Q y + z = T y by simp only [T]; abel]
    exact hΔu (T y) hy
  have htrap_cl : ∀ y ∈ ball (0 : E) r₀, y ∈ closure U → -(K * ‖y‖ ^ 2) ≤ y 0 := fun y hy hycl ↦ by
    have h1 := htrap_cl0 (T y) (by
      rw [mem_ball, dist_eq_norm, show T y - z = Q y by simp [T], LinearIsometryEquiv.norm_map]
      exact mem_ball_zero_iff.mp hy) (by rw [hU_cl] at hycl; exact hycl)
    simpa only [T, add_sub_cancel_left, LinearIsometryEquiv.norm_map, hQ0 y] using h1
  have htrap_in : ∀ y ∈ ball (0 : E) r₀, K * ‖y‖ ^ 2 < y 0 → y ∈ U := fun y hy hlt ↦ by
    refine htrap_in0 (T y) (by
      rw [mem_ball, dist_eq_norm, show T y - z = Q y by simp [T], LinearIsometryEquiv.norm_map]
      exact mem_ball_zero_iff.mp hy) ?_
    simpa only [T, add_sub_cancel_left, LinearIsometryEquiv.norm_map, hQ0 y] using hlt
  have htrap_out : ∀ y ∈ ball (0 : E) r₀, y 0 < -(K * ‖y‖ ^ 2) → y ∉ closure U := fun y hy hlt ↦ by
    rw [hU_cl]
    refine htrap_out0 (T y) (by
      rw [mem_ball, dist_eq_norm, show T y - z = Q y by simp [T], LinearIsometryEquiv.norm_map]
      exact mem_ball_zero_iff.mp hy) ?_
    simpa only [T, add_sub_cancel_left, LinearIsometryEquiv.norm_map, hQ0 y] using hlt
  -- Recursive construction of the dyadic slope sequence `β : ℕ → ℝ`.
  let rseq : ℕ → ℝ := fun k ↦ rStar * θ ^ k
  have hrseq_pos : ∀ k, 0 < rseq k := fun k ↦ mul_pos hrstar_pos (pow_pos hθ_pos k)
  have hrseq_le : ∀ k, rseq k ≤ rStar := fun k ↦
    mul_le_of_le_one_right hrstar_pos.le (pow_le_one₀ hθ_pos.le hθ_lt1.le)
  have hrseq_succ : ∀ k, rseq (k + 1) = θ * rseq k := fun k ↦ by
    simp only [rseq, pow_succ]; ring
  let Inv : ℕ → ℝ → Prop := fun k b ↦
    |b| ≤ 2 * C_grad * A * rStar ^ (α : ℝ) * ∑ j ∈ Finset.range k, (θ ^ (α : ℝ)) ^ j ∧
    ∀ y ∈ closure U ∩ ball 0 (rseq k), |v y - b * y 0| ≤ A * (rseq k) ^ (1 + (α : ℝ))
  have hgeom_sum_le : ∀ k : ℕ,
      ∑ j ∈ Finset.range k, (θ ^ (α : ℝ)) ^ j ≤ 1 / (1 - θ ^ (α : ℝ)) := fun k ↦ by
    rw [geom_sum_eq hθα_lt1.ne]
    have h1 : 0 ≤ (θ ^ (α : ℝ)) ^ k := pow_nonneg (Real.rpow_nonneg hθ_pos.le _) k
    rw [show ((θ ^ (α : ℝ)) ^ k - 1) / (θ ^ (α : ℝ) - 1) =
        (1 - (θ ^ (α : ℝ)) ^ k) / (1 - θ ^ (α : ℝ)) by
          field_simp [h1mθα.ne', sub_ne_zero.mpr hθα_lt1.ne]; ring]
    exact div_le_div_of_nonneg_right (by linarith) h1mθα.le
  have hInv_abs_A : ∀ {k b}, Inv k b → |b| ≤ A := fun {k b} hb ↦ by
    calc |b| ≤ 2 * C_grad * A * rStar ^ (α : ℝ) * (1 / (1 - θ ^ (α : ℝ))) :=
          hb.1.trans (mul_le_mul_of_nonneg_left (hgeom_sum_le k) (by positivity))
      _ = (2 * C_grad * rStar ^ (α : ℝ) / (1 - θ ^ (α : ℝ))) * A := by ring
      _ ≤ 1 * A := mul_le_mul_of_nonneg_right hrstar_geom hA_nonneg
      _ = A := one_mul A
  have hInv0 : Inv 0 0 := by
    refine ⟨by simp, fun y ⟨hy_cl, hy_ball⟩ ↦ ?_⟩
    rw [zero_mul, sub_zero]
    have h0_fr : (0 : E) ∈ frontier U := by
      rw [hU_fr]; simpa only [mem_preimage, T, map_zero, add_zero] using hz
    have hlip := hv_lip 0 h0_fr y hy_cl
    rw [sub_zero] at hlip
    have hyn : ‖y‖ ≤ rStar := by
      have := mem_ball_zero_iff.mp hy_ball
      simpa only [rseq, pow_zero, mul_one] using this.le
    have hL₀A : L₀ / rStar ^ (α : ℝ) ≤ A := le_max_left _ _
    calc |v y| ≤ L₀ * ‖y‖ := hlip
      _ ≤ L₀ * rStar := mul_le_mul_of_nonneg_left hyn hL₀
      _ = (L₀ / rStar ^ (α : ℝ)) * rStar ^ (1 + (α : ℝ)) := by
          rw [Real.rpow_add hrstar_pos, Real.rpow_one]
          field_simp [(Real.rpow_pos_of_pos hrstar_pos _).ne']
      _ ≤ A * (rseq 0) ^ (1 + (α : ℝ)) := by
          simp only [rseq, pow_zero, mul_one]
          exact mul_le_mul_of_nonneg_right hL₀A (Real.rpow_nonneg hrstar_pos.le _)
  have hstep : ∀ k (p : {b : ℝ // Inv k b}),
      ∃ b' : {b : ℝ // Inv (k + 1) b},
        dist p.1 b'.1 ≤ 2 * C_grad * A * rStar ^ (α : ℝ) * (θ ^ (α : ℝ)) ^ k := fun k ⟨b, hb⟩ ↦ by
    obtain ⟨δβ, hδβ_le, hdecay⟩ := dyadic_boundary_step hα1 hK hL₀ hMf hθ_pos hθ_le
      (hrseq_pos k) (hrseq_le k) hrstar_le_r0 hrstar_le1 hKrstar hA_nonneg (hInv_abs_A hb)
      hθ_quad hA_step hLM_step hU_open hv_cont hv_cd hv_lip hv_lap htrap_cl htrap_in htrap_out
      hb.2
    have hrk_pow : (rseq k) ^ (α : ℝ) = rStar ^ (α : ℝ) * (θ ^ (α : ℝ)) ^ k := by
      simp only [rseq]
      rw [Real.mul_rpow hrstar_pos.le (pow_nonneg hθ_pos.le k),
        ← Real.rpow_natCast θ k, ← Real.rpow_mul hθ_pos.le, mul_comm (k : ℝ) (α : ℝ),
        Real.rpow_mul hθ_pos.le, Real.rpow_natCast]
    have hδβ_geom : |δβ| ≤ 2 * C_grad * A * rStar ^ (α : ℝ) * (θ ^ (α : ℝ)) ^ k := by
      rw [hrk_pow] at hδβ_le
      exact hδβ_le.trans_eq (by ring)
    have hb'_inv : Inv (k + 1) (b + δβ) := by
      refine ⟨?_, by rwa [hrseq_succ k]⟩
      rw [Finset.sum_range_succ, mul_add]
      exact (abs_add_le b δβ).trans (add_le_add hb.1 hδβ_geom)
    refine ⟨⟨b + δβ, hb'_inv⟩, ?_⟩
    rw [Real.dist_eq, show b - (b + δβ) = -δβ by ring, abs_neg]
    exact hδβ_geom
  let seq : (k : ℕ) → {b : ℝ // Inv k b} := fun k ↦
    Nat.rec ⟨0, hInv0⟩ (fun j prev ↦ Classical.choose (hstep j prev)) k
  let βseq : ℕ → ℝ := fun k ↦ (seq k).1
  have hβ_diff : ∀ k, dist (βseq k) (βseq (k + 1)) ≤
      (2 * C_grad * A * rStar ^ (α : ℝ)) * (θ ^ (α : ℝ)) ^ k := fun k ↦
    Classical.choose_spec (hstep k (seq k))
  have hcauchy : CauchySeq βseq :=
    cauchySeq_of_le_geometric (θ ^ (α : ℝ)) (2 * C_grad * A * rStar ^ (α : ℝ)) hθα_lt1 hβ_diff
  obtain ⟨β, hβ_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hβ_abs : |β| ≤ A :=
    le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hβ_lim)
      (Eventually.of_forall fun k ↦ hInv_abs_A (seq k).2)
  refine ⟨ν, β, hν, hβ_abs, htrap_cl0, htrap_in0, fun x hx ↦ ?_⟩
  let y : E := Tinv x
  have hy_cl : y ∈ closure U := by rw [hU_cl]; simpa only [mem_preimage, y, hT_right x] using hx
  have hTy : T y = x := hT_right x
  have hnorm_y : ‖y‖ = ‖x - z‖ := by
    simp only [y, Tinv, LinearIsometryEquiv.norm_map]
  have hy0 : y 0 = ⟪x - z, ν⟫ := by
    rw [← hQ0 y]
    simp only [Q, y, Tinv, LinearIsometryEquiv.apply_symm_apply]
  have hv_eq : u x - β * ⟪x - z, ν⟫ = v y - β * y 0 := by simp only [v, hTy, hy0]
  rw [hv_eq, ← hnorm_y]
  rcases eq_or_lt_of_le (norm_nonneg y) with h0 | hy_pos
  · have hyz : y = 0 := norm_eq_zero.mp h0.symm
    simp only [hyz, PiLp.zero_apply, mul_zero, sub_zero, norm_zero,
      Real.zero_rpow (by positivity : (1 : ℝ) + (α : ℝ) ≠ 0), mul_zero,
      show v 0 = 0 by simp [v, T, hu_bdry z hz], abs_zero, le_rfl]
  · by_cases hlt : ‖y‖ < rStar
    · -- Pick `k` with `rseq (k + 1) ≤ ‖y‖ < rseq k` by elementary induction.
      have hscale : ∀ n : ℕ, rseq n ≤ ‖y‖ → ∃ k : ℕ, rseq (k + 1) ≤ ‖y‖ ∧ ‖y‖ < rseq k := by
        intro n
        induction n with
        | zero =>
            intro h0
            exfalso
            simp only [rseq, pow_zero, mul_one] at h0
            linarith
        | succ j ih =>
            intro hj1
            by_cases hj : rseq j ≤ ‖y‖
            · exact ih hj
            · exact ⟨j, hj1, lt_of_not_ge hj⟩
      have hex : ∃ n : ℕ, rseq n ≤ ‖y‖ := by
        have htend : Tendsto (fun k : ℕ ↦ rStar * θ ^ k) atTop (𝓝 (rStar * 0)) :=
          tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_pos.le hθ_lt1)
        rw [mul_zero] at htend
        obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hy_pos)).exists
        exact ⟨n, hn.le⟩
      obtain ⟨n, hn⟩ := hex
      obtain ⟨k, hk_lo, hk_hi⟩ := hscale n hn
      have hrk_le_div : rseq k ≤ ‖y‖ / θ := by
        rw [le_div_iff₀ hθ_pos, mul_comm, ← hrseq_succ k]; exact hk_lo
      have hdecay_k := (seq k).2.2 y ⟨hy_cl, mem_ball_zero_iff.mpr hk_hi⟩
      have htail_k : |β - βseq k| ≤ (2 * C_grad / (1 - θ ^ (α : ℝ))) * A * (rseq k) ^ (α : ℝ) := by
        have hd := dist_le_of_le_geometric_of_tendsto (θ ^ (α : ℝ))
          (2 * C_grad * A * rStar ^ (α : ℝ)) hθα_lt1 hβ_diff hβ_lim k
        rw [Real.dist_eq, abs_sub_comm] at hd
        have hrk_pow : (rseq k) ^ (α : ℝ) = rStar ^ (α : ℝ) * (θ ^ (α : ℝ)) ^ k := by
          simp only [rseq]
          rw [Real.mul_rpow hrstar_pos.le (pow_nonneg hθ_pos.le k),
            ← Real.rpow_natCast θ k, ← Real.rpow_mul hθ_pos.le, mul_comm (k : ℝ) (α : ℝ),
            Real.rpow_mul hθ_pos.le, Real.rpow_natCast]
        exact hd.trans_eq (by rw [hrk_pow]; ring)
      have hy0_le : |y 0| ≤ ‖y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 0
      calc |v y - β * y 0| = |(v y - βseq k * y 0) - (β - βseq k) * y 0| := by congr 1; ring
        _ ≤ |v y - βseq k * y 0| + |β - βseq k| * |y 0| := by
            rw [← abs_mul]; exact abs_sub _ _
        _ ≤ A * (rseq k) ^ (1 + (α : ℝ)) +
            ((2 * C_grad / (1 - θ ^ (α : ℝ))) * A * (rseq k) ^ (α : ℝ)) * ‖y‖ :=
            add_le_add hdecay_k (mul_le_mul htail_k hy0_le (abs_nonneg _) (by positivity))
        _ ≤ A * (‖y‖ / θ) ^ (1 + (α : ℝ)) +
            (2 * C_grad / (1 - θ ^ (α : ℝ))) * A * (‖y‖ / θ) ^ (α : ℝ) * ‖y‖ := by gcongr
        _ = (A / θ ^ (1 + (α : ℝ)) +
              (2 * C_grad / (1 - θ ^ (α : ℝ))) * A / θ ^ (α : ℝ)) * ‖y‖ ^ (1 + (α : ℝ)) := by
            rw [Real.div_rpow hy_pos.le hθ_pos.le, Real.div_rpow hy_pos.le hθ_pos.le,
              Real.rpow_add hy_pos, Real.rpow_one]
            ring
        _ ≤ C_dec * ‖y‖ ^ (1 + (α : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hy_pos.le _)
    · push Not at hlt
      have h0_fr : (0 : E) ∈ frontier U := by
        rw [hU_fr]; simpa only [mem_preimage, T, map_zero, add_zero] using hz
      have hlip := hv_lip 0 h0_fr y hy_cl
      rw [sub_zero] at hlip
      have hy0_le : |y 0| ≤ ‖y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 0
      have hrpow_le : rStar ^ (α : ℝ) ≤ ‖y‖ ^ (α : ℝ) :=
        Real.rpow_le_rpow hrstar_pos.le hlt α.coe_nonneg
      calc |v y - β * y 0| ≤ |v y| + |β| * |y 0| := by rw [← abs_mul]; exact abs_sub _ _
        _ ≤ L₀ * ‖y‖ + A * ‖y‖ :=
            add_le_add hlip (mul_le_mul hβ_abs hy0_le (abs_nonneg _) hA_nonneg)
        _ = ((L₀ + A) / rStar ^ (α : ℝ)) * (rStar ^ (α : ℝ) * ‖y‖) := by
            field_simp [(Real.rpow_pos_of_pos hrstar_pos _).ne']
        _ ≤ ((L₀ + A) / rStar ^ (α : ℝ)) * (‖y‖ ^ (α : ℝ) * ‖y‖) := by gcongr
        _ = ((L₀ + A) / rStar ^ (α : ℝ)) * ‖y‖ ^ (1 + (α : ℝ)) := by
            rw [Real.rpow_add hy_pos, Real.rpow_one]; ring
        _ ≤ C_dec * ‖y‖ ^ (1 + (α : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hy_pos.le _)

/-! ### Boundary slope Hölder continuity and global interior `C^{1,α}` upgrade -/

/-- Direct two-point geometric proof that the boundary normal-slope vector `z ↦ β_z • ν_z`
is `α`-Hölder on `frontier Ω` (requiring zero regularity of the unit normal `ν_z`). -/
private lemma boundary_slope_holder_of_c1alpha_decay {m : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {r₀ K A C_dec : ℝ} (hr₀ : 0 < r₀) (hK : 1 ≤ K) (hC_dec : 0 ≤ C_dec)
    {ν_fn : frontier Ω → EuclideanSpace ℝ (Fin (m + 1))} {β_fn : frontier Ω → ℝ}
    (hν : ∀ z : frontier Ω, ‖ν_fn z‖ = 1) (hβ : ∀ z : frontier Ω, |β_fn z| ≤ A)
    (htrap_in : ∀ z : frontier Ω, ∀ x ∈ ball z.1 r₀, K * ‖x - z.1‖ ^ 2 < ⟪x - z.1, ν_fn z⟫ → x ∈ Ω)
    (hdec : ∀ z : frontier Ω, ∀ x ∈ closure Ω,
      |u x - β_fn z * ⟪x - z.1, ν_fn z⟫| ≤ C_dec * ‖x - z.1‖ ^ (1 + (α : ℝ))) :
    ∃ C_slope : ℝ, 0 ≤ C_slope ∧ ∀ z₁ z₂ : frontier Ω,
      ‖β_fn z₁ • ν_fn z₁ - β_fn z₂ • ν_fn z₂‖ ≤ C_slope * dist z₁.1 z₂.1 ^ (α : ℝ) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  set δ₀ : ℝ := min (r₀ / 2) (1 / (16 * K))
  have hδ₀ : 0 < δ₀ := lt_min (half_pos hr₀) (by positivity)
  set C_slope : ℝ := max (32 * C_dec * (2 : ℝ) ^ (1 + (α : ℝ))) (2 * A / δ₀ ^ (α : ℝ))
  have hC_slope_nn : 0 ≤ C_slope := le_trans (by positivity) (le_max_left _ _)
  refine ⟨C_slope, hC_slope_nn, fun z₁ z₂ ↦ ?_⟩
  let v₁ : E := β_fn z₁ • ν_fn z₁
  let v₂ : E := β_fn z₂ • ν_fn z₂
  have hv_norm : ∀ z : frontier Ω, ‖β_fn z • ν_fn z‖ ≤ A := fun z ↦ by
    rw [norm_smul, Real.norm_eq_abs, hν z, mul_one]; exact hβ z
  set δ : ℝ := dist z₁.1 z₂.1
  rcases eq_or_lt_of_le (dist_nonneg (x := z₁.1) (y := z₂.1)) with hδ0 | hδ_pos
  · have hEq : z₁ = z₂ := Subtype.ext (dist_eq_zero.mp hδ0.symm)
    subst hEq
    rw [sub_self, norm_zero]
    exact mul_nonneg hC_slope_nn (Real.rpow_nonneg dist_nonneg _)
  · by_cases hsmall : δ < δ₀
    · let w : E := v₁ - v₂
      rcases eq_or_ne w 0 with hw0 | hw_ne
      · change ‖w‖ ≤ C_slope * δ ^ (α : ℝ)
        rw [hw0, norm_zero]
        exact mul_nonneg hC_slope_nn (Real.rpow_nonneg dist_nonneg _)
      · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
        let e : E := ‖w‖⁻¹ • w
        have he_norm : ‖e‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
            inv_mul_cancel₀ hw_pos.ne']
        let p₁ : E := z₁.1 + (δ / 2) • ν_fn z₁
        let p₂ : E := p₁ + (δ / 8) • e
        have hδK : K * δ ≤ 1 / 16 := by
          have h1 : δ ≤ 1 / (16 * K) := hsmall.le.trans (min_le_right _ _)
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ K)
          rwa [show K * (1 / (16 * K)) = 1 / 16 by field_simp [(by linarith : K ≠ 0)]] at h2
        have hp₁_n : ‖p₁ - z₁.1‖ = δ / 2 := by
          rw [show p₁ - z₁.1 = (δ / 2) • ν_fn z₁ by simp [p₁], norm_smul,
            Real.norm_of_nonneg (by positivity), hν z₁, mul_one]
        have hp₁_Ω : p₁ ∈ Ω := by
          refine htrap_in z₁ p₁ (by
            rw [mem_ball, dist_eq_norm, hp₁_n]
            linarith [min_le_left (r₀ / 2) (1 / (16 * K))]) ?_
          rw [hp₁_n, show p₁ - z₁.1 = (δ / 2) • ν_fn z₁ by simp [p₁],
            inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hν z₁,
            one_pow, mul_one]
          nlinarith
        have hp₂_n : ‖p₂ - z₁.1‖ ≤ 5 / 8 * δ := by
          calc ‖p₂ - z₁.1‖ = ‖(p₁ - z₁.1) + (δ / 8) • e‖ := by congr 1; simp only [p₂]; abel
            _ ≤ ‖p₁ - z₁.1‖ + ‖(δ / 8) • e‖ := norm_add_le _ _
            _ = δ / 2 + δ / 8 := by
                rw [hp₁_n, norm_smul, Real.norm_of_nonneg (by positivity), he_norm, mul_one]
            _ = 5 / 8 * δ := by ring
        have hp₂_Ω : p₂ ∈ Ω := by
          refine htrap_in z₁ p₂ (by
            rw [mem_ball, dist_eq_norm]
            linarith [min_le_left (r₀ / 2) (1 / (16 * K))]) ?_
          have hin : 3 / 8 * δ ≤ ⟪p₂ - z₁.1, ν_fn z₁⟫ := by
            rw [show p₂ - z₁.1 = (δ / 2) • ν_fn z₁ + (δ / 8) • e by simp only [p₂, p₁]; abel,
              inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
              RCLike.conj_to_real, real_inner_self_eq_norm_sq, hν z₁, one_pow, mul_one]
            have hcs : |⟪e, ν_fn z₁⟫| ≤ 1 := by
              simpa [he_norm, hν z₁] using abs_real_inner_le_norm e (ν_fn z₁)
            have hneg : -1 ≤ ⟪e, ν_fn z₁⟫ := (abs_le.mp hcs).1
            nlinarith
          have hsq : K * ‖p₂ - z₁.1‖ ^ 2 ≤ K * (5 / 8 * δ) ^ 2 := by
            have hsq0 : ‖p₂ - z₁.1‖ ^ 2 ≤ (5 / 8 * δ) ^ 2 := by nlinarith [norm_nonneg (p₂ - z₁.1)]
            exact mul_le_mul_of_nonneg_left hsq0 (by positivity)
          nlinarith
        -- Distances of `p₁, p₂` to `z₁, z₂` are all `≤ 2 * δ`.
        have hd11 : ‖p₁ - z₁.1‖ ≤ 2 * δ := by linarith
        have hd21 : ‖p₂ - z₁.1‖ ≤ 2 * δ := by linarith
        have hd12 : ‖p₁ - z₂.1‖ ≤ 2 * δ := by
          calc ‖p₁ - z₂.1‖ = ‖(p₁ - z₁.1) + (z₁.1 - z₂.1)‖ := by congr 1; abel
            _ ≤ ‖p₁ - z₁.1‖ + ‖z₁.1 - z₂.1‖ := norm_add_le _ _
            _ = δ / 2 + δ := by rw [hp₁_n, ← dist_eq_norm]
            _ ≤ 2 * δ := by linarith
        have hd22 : ‖p₂ - z₂.1‖ ≤ 2 * δ := by
          calc ‖p₂ - z₂.1‖ = ‖(p₂ - z₁.1) + (z₁.1 - z₂.1)‖ := by congr 1; abel
            _ ≤ ‖p₂ - z₁.1‖ + ‖z₁.1 - z₂.1‖ := norm_add_le _ _
            _ = ‖p₂ - z₁.1‖ + δ := by rw [← dist_eq_norm z₁.1 z₂.1]
            _ ≤ 5 / 8 * δ + δ := by linarith
            _ ≤ 2 * δ := by linarith
        -- Key identity: `(δ / 8) * ‖w‖ = ⟪w, p₂ - p₁⟫` equals alternating sum of 4 remainders.
        have hlin : ∀ (z : frontier Ω) (x : E),
            β_fn z * ⟪x - z.1, ν_fn z⟫ = ⟪β_fn z • ν_fn z, x - z.1⟫ :=
          fun z x ↦ by rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm]
        have hid : (δ / 8) * ‖w‖ =
            (u p₁ - β_fn z₁ * ⟪p₁ - z₁.1, ν_fn z₁⟫) - (u p₂ - β_fn z₁ * ⟪p₂ - z₁.1, ν_fn z₁⟫) +
            (u p₂ - β_fn z₂ * ⟪p₂ - z₂.1, ν_fn z₂⟫) - (u p₁ - β_fn z₂ * ⟪p₁ - z₂.1, ν_fn z₂⟫) := by
          rw [hlin z₁ p₁, hlin z₁ p₂, hlin z₂ p₂, hlin z₂ p₁]
          have h1 : ⟪v₁, p₂ - z₁.1⟫ - ⟪v₁, p₁ - z₁.1⟫ = ⟪v₁, p₂ - p₁⟫ := by
            rw [← inner_sub_right]; congr 1; abel
          have h2 : ⟪v₂, p₂ - z₂.1⟫ - ⟪v₂, p₁ - z₂.1⟫ = ⟪v₂, p₂ - p₁⟫ := by
            rw [← inner_sub_right]; congr 1; abel
          have h3 : ⟪w, p₂ - p₁⟫ = (δ / 8) * ‖w‖ := by
            rw [show p₂ - p₁ = (δ / 8) • e by simp [p₂], inner_smul_right,
              show ⟪w, e⟫ = ‖w‖ by
                simp only [e, inner_smul_right, real_inner_self_eq_norm_sq, sq]
                field_simp [hw_pos.ne']]
          rw [← h3, show ⟪w, p₂ - p₁⟫ = ⟪v₁, p₂ - p₁⟫ - ⟪v₂, p₂ - p₁⟫ by
            simp only [w, inner_sub_left], ← h1, ← h2]
          ring
        have hsum_le : (δ / 8) * ‖w‖ ≤ 4 * C_dec * (2 * δ) ^ (1 + (α : ℝ)) := by
          have hr11 := (hdec z₁ p₁ (subset_closure hp₁_Ω)).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg _) hd11 (by positivity)) hC_dec)
          have hr21 := (hdec z₁ p₂ (subset_closure hp₂_Ω)).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg _) hd21 (by positivity)) hC_dec)
          have hr22 := (hdec z₂ p₂ (subset_closure hp₂_Ω)).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg _) hd22 (by positivity)) hC_dec)
          have hr12 := (hdec z₂ p₁ (subset_closure hp₁_Ω)).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg _) hd12 (by positivity)) hC_dec)
          have htri : (δ / 8) * ‖w‖ ≤
              |u p₁ - β_fn z₁ * ⟪p₁ - z₁.1, ν_fn z₁⟫| + |u p₂ - β_fn z₁ * ⟪p₂ - z₁.1, ν_fn z₁⟫| +
              |u p₂ - β_fn z₂ * ⟪p₂ - z₂.1, ν_fn z₂⟫| +
              |u p₁ - β_fn z₂ * ⟪p₁ - z₂.1, ν_fn z₂⟫| := by
            rw [hid]
            linarith [le_abs_self (u p₁ - β_fn z₁ * ⟪p₁ - z₁.1, ν_fn z₁⟫),
              neg_le_abs (u p₂ - β_fn z₁ * ⟪p₂ - z₁.1, ν_fn z₁⟫),
              le_abs_self (u p₂ - β_fn z₂ * ⟪p₂ - z₂.1, ν_fn z₂⟫),
              neg_le_abs (u p₁ - β_fn z₂ * ⟪p₁ - z₂.1, ν_fn z₂⟫)]
          linarith
        rw [Real.mul_rpow (by norm_num) hδ_pos.le, Real.rpow_add hδ_pos, Real.rpow_one] at hsum_le
        have hw_le : ‖w‖ ≤ 32 * C_dec * (2 : ℝ) ^ (1 + (α : ℝ)) * δ ^ (α : ℝ) :=
          le_of_mul_le_mul_left (hsum_le.trans_eq (by ring)) (by positivity : 0 < δ / 8)
        exact hw_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg hδ_pos.le _))
    · push Not at hsmall
      have hδ₀α : 0 < δ₀ ^ (α : ℝ) := Real.rpow_pos_of_pos hδ₀ _
      have hpow : δ₀ ^ (α : ℝ) ≤ δ ^ (α : ℝ) := Real.rpow_le_rpow hδ₀.le hsmall α.coe_nonneg
      calc ‖v₁ - v₂‖ ≤ ‖v₁‖ + ‖v₂‖ := norm_sub_le _ _
        _ ≤ A + A := add_le_add (hv_norm z₁) (hv_norm z₂)
        _ = (2 * A / δ₀ ^ (α : ℝ)) * δ₀ ^ (α : ℝ) := by field_simp [hδ₀α.ne']; ring
        _ ≤ C_slope * δ ^ (α : ℝ) :=
            mul_le_mul (le_max_right _ _) hpow hδ₀α.le
              (le_trans (by positivity) (le_max_left _ _))

/-- Every interior point `x ∈ Ω` admits a nearest boundary point `z ∈ frontier Ω` with
`0 < dist x z` and `ball x (dist x z) ⊆ Ω`. -/
private lemma exists_nearest_frontier_point {m : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsC2AlphaDomain (Nat.succ_pos m) Ω α)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ Ω) :
    ∃ z ∈ frontier Ω, 0 < dist x z ∧ ball x (dist x z) ⊆ Ω := by
  let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
  obtain ⟨R, hR_sub⟩ := hΩ.isBounded.subset_ball x
  set R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hout : x + R' • e₀ ∉ Ω := fun hmem ↦ by
    have hlt : dist (x + R' • e₀) x < R := mem_ball.mp (hR_sub hmem)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR'_pos.le,
      show ‖e₀‖ = 1 by simp [e₀], mul_one] at hlt
    linarith [le_max_left R 1]
  obtain ⟨t₀, -, hfr₀⟩ := exists_ray_frontier_hit hΩ.isOpen hR'_pos.le (subset_closure hx) hout
  have hfr_compact : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨z, hz, hmin⟩ := hfr_compact.exists_isMinOn ⟨_, hfr₀⟩
    (continuous_const.dist continuous_id).continuousOn
  have hpos : 0 < dist x z := by
    refine dist_pos.mpr fun hEq ↦ ?_
    subst hEq
    exact hz.2 (by rwa [hΩ.isOpen.interior_eq])
  refine ⟨z, hz, hpos, fun y hy ↦ ?_⟩
  by_contra hy_notΩ
  obtain ⟨t, ht, hfr_t⟩ := exists_ray_frontier_hit hΩ.isOpen zero_le_one (subset_closure hx)
    (by simpa only [one_smul, add_sub_cancel] using hy_notΩ : x + (1 : ℝ) • (y - x) ∉ Ω)
  have hdist_le : dist x (x + t • (y - x)) ≤ dist x y := by
    rw [dist_eq_norm, dist_eq_norm, show x - (x + t • (y - x)) = -(t • (y - x)) by abel,
      norm_neg, norm_smul, Real.norm_of_nonneg ht.1, norm_sub_rev]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hle : dist x z ≤ dist x (x + t • (y - x)) := hmin hfr_t
  rw [mem_ball, dist_comm] at hy
  linarith

/-- **Global `C^{1,α}` a priori regularity for the Dirichlet Poisson problem.**
Every classical solution `u ∈ C⁰(closure Ω) ∩ C²(Ω)` of `Δ u = f` vanishing on `frontier Ω` of a
bounded `C^{2,α}` domain `Ω ⊆ ℝ^{m+1}`, with `f ∈ C^{0,α}(Ω)` and locally `α`-Hölder Hessian,
is bounded with `fderiv ℝ u` globally bounded and `α`-Hölder on `Ω`. -/
theorem exists_c1alpha_of_laplacian_eq_zero_frontier {m : ℕ} {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsC2AlphaDomain (Nat.succ_pos m) Ω α)
    {u f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {Mf : ℝ} (hMf : 0 ≤ Mf)
    (hu_cont : ContinuousOn u (closure Ω)) (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hu_bdry : ∀ z ∈ frontier Ω, u z = 0)
    (hΔu : ∀ x ∈ Ω, Δ u x = f x)
    (hf_bdd : ∀ x ∈ Ω, |f x| ≤ Mf)
    (hf_hol : HolderOnWith Mf.toNNReal α f Ω)
    (hu_loc : ∀ x ∈ Ω, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ 2 u) T) :
    (∃ M₁ : ℝ, 0 ≤ M₁ ∧ (∀ x ∈ Ω, |u x| ≤ M₁) ∧ (∀ x ∈ Ω, ‖fderiv ℝ u x‖ ≤ M₁)) ∧
      (∃ K₁ : ℝ≥0, HolderOnWith K₁ α (fderiv ℝ u) Ω) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  obtain ⟨r₀, K, L₀, A, C_dec, hr₀, hK, hL₀, -, hC_dec, hu_sup, hdec_raw⟩ :=
    laplacian_boundary_c1alpha_decay hα hα1 hΩ hMf hu_cont hu_cd hu_bdry
      (fun x hx ↦ by rw [hΔu x hx]; exact hf_bdd x hx)
  choose ν_fn β_fn hν hβ htrap_cl htrap_in hdec using fun z : frontier Ω ↦ hdec_raw z.1 z.2
  obtain ⟨C_slope, hC_slope, hslope_hol⟩ := boundary_slope_holder_of_c1alpha_decay
    hr₀ hK hC_dec hν hβ htrap_in hdec
  -- Choose nearest boundary point `z_x` for each `x ∈ Ω`.
  choose z_fn hz_fr hd_pos hball_Ω using fun x : Ω ↦ exists_nearest_frontier_point hΩ x.2
  -- Interior scaled Schauder estimate for the Laplacian (`a = 1`, `lam = Lam = 1`, `M = 0`).
  obtain ⟨C_sc, hC_sc, hscaled⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_of_mul_rpow_le
      (n := m) hα hα1 1 1 0
  set D : ℝ := Metric.diam (closure Ω) + 1
  have hD : 0 < D := by positivity [Metric.diam_nonneg (s := closure Ω)]
  set C_H : ℝ := C_sc * (C_dec * (4 : ℝ) ^ (1 + (α : ℝ)) + Mf * D)
  have hC_H : 0 ≤ C_H := by positivity
  set C_g1 : ℝ := 2 * C_dec * (4 : ℝ) ^ (1 + (α : ℝ)) + C_H
  have hC_g1 : 0 ≤ C_g1 := by positivity
  set C_g2 : ℝ := 32 * C_dec * (4 : ℝ) ^ (1 + (α : ℝ)) + 3 * C_H
  have hC_g2 : 0 ≤ C_g2 := by positivity
  have hinnerSL_norm : ∀ v : E, ‖innerSL ℝ v‖ ≤ ‖v‖ := fun v ↦
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun w ↦ by
      rw [innerSL_apply_apply]
      exact abs_real_inner_le_norm v w
  have hu_fderiv_diff : ∀ w ∈ Ω, DifferentiableAt ℝ (fderiv ℝ u) w := fun w hw ↦
    ((hu_cd.fderiv_of_isOpen hΩ.isOpen (m := 1) le_rfl).contDiffAt
      (hΩ.isOpen.mem_nhds hw)).differentiableAt one_ne_zero
  -- Key per-point interior estimate at every `x ∈ Ω` with `d_x = dist x (z_fn x)`, `r_x = d_x / 2`.
  have hint_pt : ∀ x : Ω,
      let z : frontier Ω := ⟨z_fn x, hz_fr x⟩
      let d_x : ℝ := dist x.1 z.1
      let r_x : ℝ := d_x / 2
      ‖fderiv ℝ u x.1 - innerSL ℝ (β_fn z • ν_fn z)‖ ≤ C_g1 * r_x ^ (α : ℝ) ∧
      ∀ y ∈ closedBall x.1 (r_x / 2),
        ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ C_g2 * r_x ^ ((α : ℝ) - 1) := fun x ↦ by
    intro z d_x r_x
    have hd_x : 0 < d_x := hd_pos x
    have hr_x : 0 < r_x := half_pos hd_x
    have hr_le_D : r_x ≤ D := by
      have h1 : d_x ≤ Metric.diam (closure Ω) :=
        Metric.dist_le_diam_of_mem hΩ.isCompact_closure.isBounded
          (subset_closure x.2) (frontier_subset_closure z.2)
      simp only [r_x, D]; linarith
    have hball2 : ball x.1 (2 * r_x) ⊆ Ω := by
      rw [show 2 * r_x = d_x by simp only [r_x]; ring]
      exact hball_Ω x
    let v_z : E := β_fn z • ν_fn z
    let g : E → ℝ := fun y ↦ u y - ⟪v_z, y - z.1⟫
    have hg_cd : ContDiffOn ℝ 2 g (ball x.1 (2 * r_x)) :=
      (hu_cd.mono hball2).sub
        ((innerSL ℝ v_z).contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
    have hg_fderiv : ∀ y ∈ ball x.1 (2 * r_x),
        fderiv ℝ g y = fderiv ℝ u y - innerSL ℝ v_z := fun y hy ↦ by
      have hu_d := ((hu_cd.contDiffAt (hΩ.isOpen.mem_nhds (hball2 hy))).differentiableAt
        two_ne_zero).hasFDerivAt
      have hlin_d : HasFDerivAt (fun w : E ↦ ⟪v_z, w - z.1⟫) (innerSL ℝ v_z) y := by
        have h := ((innerSL ℝ v_z).hasFDerivAt (x := y - z.1)).comp y
          ((hasFDerivAt_id y).sub_const z.1)
        rwa [ContinuousLinearMap.comp_id] at h
      exact (hu_d.sub hlin_d).fderiv
    have hg_d2 : ∀ y ∈ ball x.1 (2 * r_x),
        fderiv ℝ (fderiv ℝ g) y = fderiv ℝ (fderiv ℝ u) y := fun y hy ↦ by
      have hev : fderiv ℝ g =ᶠ[𝓝 y] fun w ↦ fderiv ℝ u w - innerSL ℝ v_z :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) hg_fderiv
      have hd : HasFDerivAt (fun w ↦ fderiv ℝ u w - innerSL ℝ v_z)
          (fderiv ℝ (fderiv ℝ u) y) y :=
        (hu_fderiv_diff y (hball2 hy)).hasFDerivAt.sub_const (innerSL ℝ v_z)
      exact (hd.congr_of_eventuallyEq hev).fderiv
    have hg_iter2 : ∀ y ∈ ball x.1 (2 * r_x),
        iteratedFDeriv ℝ 2 g y = iteratedFDeriv ℝ 2 u y := fun y hy ↦ by
      ext m_vec
      rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, hg_d2 y hy]
    have hg_sup : ∀ y ∈ ball x.1 (2 * r_x),
        |g y| ≤ C_dec * (4 * r_x) ^ (1 + (α : ℝ)) := fun y hy ↦ by
      have hyz : ‖y - z.1‖ ≤ 4 * r_x := by
        have h1 : ‖y - x.1‖ < 2 * r_x := by rwa [← dist_eq_norm, ← mem_ball]
        calc ‖y - z.1‖ = ‖(y - x.1) + (x.1 - z.1)‖ := by congr 1; abel
          _ ≤ ‖y - x.1‖ + ‖x.1 - z.1‖ := norm_add_le _ _
          _ = ‖y - x.1‖ + d_x := by rw [← dist_eq_norm x.1 z.1]
          _ ≤ 2 * r_x + d_x := by linarith
          _ = 4 * r_x := by simp only [r_x]; ring
      have hdec_y := hdec z y (subset_closure (hball2 hy))
      have hlin_eq : ⟪v_z, y - z.1⟫ = β_fn z * ⟪y - z.1, ν_fn z⟫ := by
        simp only [v_z, inner_smul_left, RCLike.conj_to_real, real_inner_comm]
      rw [show g y = u y - β_fn z * ⟪y - z.1, ν_fn z⟫ by simp only [g, hlin_eq]]
      exact hdec_y.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hyz (by positivity)) hC_dec)
    have hg_lap_eq : EqOn (fun y ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j •
          fderiv ℝ (fderiv ℝ g) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
        f (ball x.1 (2 * r_x)) := fun y hy ↦ by
      have hsum : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j •
            fderiv ℝ (fderiv ℝ g) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          Δ u y := by
        rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u
          (EuclideanSpace.basisFun (Fin (m + 1)) ℝ)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · simp [hg_d2 y hy, iteratedFDeriv_two_apply]
        · intro j _ hji; simp [Ne.symm hji]
        · intro h; exact absurd (Finset.mem_univ i) h
      exact hsum.trans (hΔu y (hball2 hy))
    have hsc := hscaled (a := fun _ ↦ 1) (x₀ := x.1) (r := r_x) (Ka := 0)
      (Mu := (C_dec * (4 * r_x) ^ (1 + (α : ℝ))).toNNReal) (K := Mf.toNNReal) (u := g)
      hr_x (uniformlyEllipticOn_const_one_one _)
      (fun i j _ _ _ _ ↦ by simp)
      (by simp) hg_cd
      (fun y hy ↦ by rw [Real.coe_toNNReal _ (by positivity)]; exact hg_sup y hy)
      (fun ρ hρ ↦ by
        obtain ⟨V, hV⟩ := holderOnWith_of_local_compact hα (isCompact_closedBall x.1 ρ)
          fun y hy ↦ hu_loc y (hball2 (closedBall_subset_ball hρ hy))
        refine ⟨V, fun a ha b hb ↦ ?_⟩
        rw [hg_iter2 a (closedBall_subset_ball hρ ha), hg_iter2 b (closedBall_subset_ball hρ hb)]
        exact hV a ha b hb)
      (fun a ha b hb ↦ by
        rw [hg_lap_eq ha, hg_lap_eq hb]
        exact hf_hol a (hball2 ha) b (hball2 hb))
    have hH_hol : HolderOnWith (C_H * r_x ^ (-1 : ℝ)).toNNReal α (iteratedFDeriv ℝ 2 g)
        (closedBall x.1 r_x) := by
      refine hsc.mono_const (Real.toNNReal_mono ?_)
      rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ hMf]
      have hpow1 : r_x ^ (-(2 + (α : ℝ))) * (4 * r_x) ^ (1 + (α : ℝ)) =
          (4 : ℝ) ^ (1 + (α : ℝ)) * r_x ^ (-1 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hr_x.le, ← mul_assoc,
          mul_comm (r_x ^ (-(2 + (α : ℝ)))), mul_assoc, ← Real.rpow_add hr_x]
        congr 2; ring
      have hMf_le : Mf ≤ Mf * D * r_x ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ hr_x]
        exact mul_le_mul_of_nonneg_left hr_le_D hMf
      calc C_sc * (r_x ^ (-(2 + (α : ℝ))) * (C_dec * (4 * r_x) ^ (1 + (α : ℝ))) + Mf)
          = C_sc * (C_dec * (4 : ℝ) ^ (1 + (α : ℝ)) * r_x ^ (-1 : ℝ) + Mf) := by
              rw [← mul_assoc, mul_comm (r_x ^ (-(2 + (α : ℝ)))), mul_assoc, hpow1]; ring
        _ ≤ C_sc * (C_dec * (4 : ℝ) ^ (1 + (α : ℝ)) * r_x ^ (-1 : ℝ) +
              Mf * D * r_x ^ (-1 : ℝ)) := by gcongr
        _ = C_H * r_x ^ (-1 : ℝ) := by simp only [C_H]; ring
    have hcb_sub : closedBall x.1 r_x ⊆ ball x.1 (2 * r_x) :=
      closedBall_subset_ball (by linarith)
    constructor
    · -- Gradient interpolation at `x.1` with `ε = r_x / 2`.
      have hg1 := hH_hol.norm_fderiv_le_of_contDiffOn isOpen_ball hg_cd hcb_sub
        (fun y hy ↦ by rw [Real.norm_eq_abs]; exact hg_sup y (hcb_sub hy))
        (half_pos hr_x) (closedBall_subset_closedBall (by linarith))
      rw [hg_fderiv x.1 (mem_ball_self (by positivity)), Real.coe_toNNReal _ (by positivity)] at hg1
      have hterm1 : C_dec * (4 * r_x) ^ (1 + (α : ℝ)) / (r_x / 2) =
          2 * C_dec * (4 : ℝ) ^ (1 + (α : ℝ)) * r_x ^ (α : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hr_x.le, Real.rpow_add hr_x, Real.rpow_one]
        field_simp [hr_x.ne']
      have hterm2 : C_H * r_x ^ (-1 : ℝ) * (r_x / 2) ^ (1 + (α : ℝ)) ≤ C_H * r_x ^ (α : ℝ) := by
        have hle : (r_x / 2) ^ (1 + (α : ℝ)) ≤ r_x ^ (1 + (α : ℝ)) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
        calc C_H * r_x ^ (-1 : ℝ) * (r_x / 2) ^ (1 + (α : ℝ))
            ≤ C_H * r_x ^ (-1 : ℝ) * r_x ^ (1 + (α : ℝ)) := by gcongr
          _ = C_H * r_x ^ (α : ℝ) := by
              rw [mul_assoc, ← Real.rpow_add hr_x]; congr 2; ring
      exact hg1.trans (by simp only [C_g1]; linarith)
    · -- Hessian interpolation at every `y ∈ closedBall x.1 (r_x / 2)` with `ε = r_x / 4`.
      intro y hy
      have hy_ball2 : y ∈ ball x.1 (2 * r_x) :=
        hcb_sub (closedBall_subset_closedBall (by linarith) hy)
      have hcb_y : closedBall y (2 * (r_x / 4)) ⊆ closedBall x.1 r_x := fun w hw ↦ by
        rw [mem_closedBall] at hy hw ⊢
        linarith [dist_triangle w y x.1]
      have hg2 := hH_hol.norm_iteratedFDeriv_two_le_of_contDiffOn isOpen_ball hg_cd hcb_sub
        (fun w hw ↦ by rw [Real.norm_eq_abs]; exact hg_sup w (hcb_sub hw))
        (by positivity : 0 < r_x / 4) hcb_y
      rw [Real.coe_toNNReal _ (by positivity)] at hg2
      have hnorm_eq : ‖fderiv ℝ (fderiv ℝ u) y‖ = ‖iteratedFDeriv ℝ 2 g y‖ := by
        rw [← hg_d2 y hy_ball2, ← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two g y,
          LinearIsometryEquiv.norm_map]
      rw [hnorm_eq]
      have hterm1 : 2 * (C_dec * (4 * r_x) ^ (1 + (α : ℝ))) / (r_x / 4) ^ 2 =
          32 * C_dec * (4 : ℝ) ^ (1 + (α : ℝ)) * r_x ^ ((α : ℝ) - 1) := by
        rw [Real.mul_rpow (by norm_num) hr_x.le, Real.rpow_sub hr_x, Real.rpow_add hr_x,
          Real.rpow_one]
        field_simp [hr_x.ne']; ring
      have hterm2 : 3 * (C_H * r_x ^ (-1 : ℝ)) * (r_x / 4) ^ (α : ℝ) ≤
          3 * C_H * r_x ^ ((α : ℝ) - 1) := by
        have hle : (r_x / 4) ^ (α : ℝ) ≤ r_x ^ (α : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by linarith) α.coe_nonneg
        calc 3 * (C_H * r_x ^ (-1 : ℝ)) * (r_x / 4) ^ (α : ℝ)
            ≤ 3 * (C_H * r_x ^ (-1 : ℝ)) * r_x ^ (α : ℝ) := by gcongr
          _ = 3 * C_H * r_x ^ ((α : ℝ) - 1) := by
              rw [show 3 * (C_H * r_x ^ (-1 : ℝ)) * r_x ^ (α : ℝ) =
                3 * C_H * (r_x ^ (-1 : ℝ) * r_x ^ (α : ℝ)) by ring, ← Real.rpow_add hr_x]
              congr 2; ring
      exact hg2.trans (by simp only [C_g2]; linarith)
  -- Global sup bound `M₁` on `u` and `fderiv ℝ u`, and global `α`-Hölder constant `K₁`.
  set M₁ : ℝ := max L₀ (A + C_g1 * D ^ (α : ℝ))
  have hM₁ : 0 ≤ M₁ := le_trans hL₀ (le_max_left _ _)
  set K_real : ℝ := max C_g2 (2 * C_g1 * (2 : ℝ) ^ (α : ℝ) + C_slope * (9 : ℝ) ^ (α : ℝ))
  have hK_real : 0 ≤ K_real := le_trans hC_g2 (le_max_left _ _)
  refine ⟨⟨M₁, hM₁, fun x hx ↦ (hu_sup x (subset_closure hx)).trans (le_max_left _ _),
    fun x hx ↦ ?_⟩, ⟨K_real.toNNReal, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩⟩
  · have hpt := (hint_pt ⟨x, hx⟩).1
    let z : frontier Ω := ⟨z_fn ⟨x, hx⟩, hz_fr ⟨x, hx⟩⟩
    have hr_le : dist x z.1 / 2 ≤ D := by
      have := Metric.dist_le_diam_of_mem hΩ.isCompact_closure.isBounded
        (subset_closure hx) (frontier_subset_closure z.2)
      simp only [D]; linarith
    have hinner_norm : ‖innerSL ℝ (β_fn z • ν_fn z)‖ ≤ A :=
      (hinnerSL_norm _).trans (by
        rw [norm_smul, Real.norm_eq_abs, hν z, mul_one]
        exact hβ z)
    calc ‖fderiv ℝ u x‖
        = ‖(fderiv ℝ u x - innerSL ℝ (β_fn z • ν_fn z)) + innerSL ℝ (β_fn z • ν_fn z)‖ := by
            congr 1; abel
      _ ≤ ‖fderiv ℝ u x - innerSL ℝ (β_fn z • ν_fn z)‖ + ‖innerSL ℝ (β_fn z • ν_fn z)‖ :=
            norm_add_le _ _
      _ ≤ C_g1 * (dist x z.1 / 2) ^ (α : ℝ) + A := add_le_add hpt hinner_norm
      _ ≤ C_g1 * D ^ (α : ℝ) + A := by gcongr
      _ ≤ M₁ := by
            have := le_max_right L₀ (A + C_g1 * D ^ (α : ℝ))
            linarith
  · -- Prove `dist (fderiv ℝ u x) (fderiv ℝ u y) ≤ K_real * dist x y ^ α` by WLOG `d_y ≤ d_x`.
    rw [Real.coe_toNNReal _ hK_real]
    have hsym : ∀ (p q : Ω), dist q.1 (z_fn q) ≤ dist p.1 (z_fn p) →
        dist (fderiv ℝ u p.1) (fderiv ℝ u q.1) ≤ K_real * dist p.1 q.1 ^ (α : ℝ) := by
      intro p q hle_d
      set d_p : ℝ := dist p.1 (z_fn p)
      set d_q : ℝ := dist q.1 (z_fn q)
      set r_p : ℝ := d_p / 2
      have hd_p : 0 < d_p := hd_pos p
      have hr_p : 0 < r_p := half_pos hd_p
      by_cases hclose : dist p.1 q.1 ≤ r_p / 2
      · -- Subcase 1: `q` lies in `closedBall p (r_p / 2)`; apply MVT to `fderiv ℝ u`.
        have hcb_sub : closedBall p.1 (r_p / 2) ⊆ Ω :=
          (closedBall_subset_ball (by simp only [r_p]; linarith)).trans (hball_Ω p)
        have hq_cb : q.1 ∈ closedBall p.1 (r_p / 2) := by rwa [mem_closedBall, dist_comm]
        have hmvt := (convex_closedBall p.1 (r_p / 2)).norm_image_sub_le_of_norm_fderiv_le
          (fun w hw ↦ hu_fderiv_diff w (hcb_sub hw))
          (hint_pt p).2 (mem_closedBall_self (by positivity)) hq_cb
        rw [dist_eq_norm, norm_sub_rev]
        rcases eq_or_lt_of_le (dist_nonneg (x := p.1) (y := q.1)) with h0 | hpos
        · have heq : p.1 = q.1 := dist_eq_zero.mp h0.symm
          rw [heq, sub_self, norm_zero]
          exact mul_nonneg hK_real (Real.rpow_nonneg dist_nonneg _)
        · have hrpow_le : r_p ^ ((α : ℝ) - 1) ≤ dist p.1 q.1 ^ ((α : ℝ) - 1) :=
            Real.rpow_le_rpow_of_nonpos hpos (by linarith) (by linarith [show (α : ℝ) < 1 from hα1])
          calc ‖fderiv ℝ u q.1 - fderiv ℝ u p.1‖
              ≤ C_g2 * r_p ^ ((α : ℝ) - 1) * ‖q.1 - p.1‖ := hmvt
            _ = C_g2 * r_p ^ ((α : ℝ) - 1) * dist p.1 q.1 := by rw [dist_eq_norm, norm_sub_rev]
            _ ≤ C_g2 * dist p.1 q.1 ^ ((α : ℝ) - 1) * dist p.1 q.1 := by gcongr
            _ = C_g2 * dist p.1 q.1 ^ (α : ℝ) := by
                rw [mul_assoc, ← Real.rpow_add_one hpos.ne']; congr 2; ring
            _ ≤ K_real * dist p.1 q.1 ^ (α : ℝ) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _)
      · -- Subcase 2: `r_p / 2 < dist p q`; bridge through boundary slopes at `z_p` and `z_q`.
        push Not at hclose
        let zp : frontier Ω := ⟨z_fn p, hz_fr p⟩
        let zq : frontier Ω := ⟨z_fn q, hz_fr q⟩
        have hrp_le : r_p ≤ 2 * dist p.1 q.1 := by linarith
        have hrq_le : d_q / 2 ≤ 2 * dist p.1 q.1 := by simp only [r_p] at hrp_le; linarith
        have hdz_le : dist zp.1 zq.1 ≤ 9 * dist p.1 q.1 := by
          calc dist zp.1 zq.1 ≤ dist zp.1 p.1 + dist p.1 zq.1 := dist_triangle _ _ _
            _ ≤ dist zp.1 p.1 + (dist p.1 q.1 + dist q.1 zq.1) := by
                gcongr; exact dist_triangle _ _ _
            _ = d_p + dist p.1 q.1 + d_q := by rw [dist_comm zp.1 p.1]; ring
            _ ≤ 9 * dist p.1 q.1 := by simp only [r_p] at hclose; linarith
        have h1 := (hint_pt p).1
        have h2 := (hint_pt q).1
        have h3 : ‖innerSL ℝ (β_fn zp • ν_fn zp) - innerSL ℝ (β_fn zq • ν_fn zq)‖ ≤
            C_slope * dist zp.1 zq.1 ^ (α : ℝ) := by
          rw [← map_sub]
          exact (hinnerSL_norm _).trans (hslope_hol zp zq)
        have htri : dist (fderiv ℝ u p.1) (fderiv ℝ u q.1) ≤
            ‖fderiv ℝ u p.1 - innerSL ℝ (β_fn zp • ν_fn zp)‖ +
            ‖innerSL ℝ (β_fn zp • ν_fn zp) - innerSL ℝ (β_fn zq • ν_fn zq)‖ +
            ‖fderiv ℝ u q.1 - innerSL ℝ (β_fn zq • ν_fn zq)‖ := by
          rw [dist_eq_norm, show fderiv ℝ u p.1 - fderiv ℝ u q.1 =
            (fderiv ℝ u p.1 - innerSL ℝ (β_fn zp • ν_fn zp)) +
            (innerSL ℝ (β_fn zp • ν_fn zp) - innerSL ℝ (β_fn zq • ν_fn zq)) -
            (fderiv ℝ u q.1 - innerSL ℝ (β_fn zq • ν_fn zq)) by abel]
          have hsub := norm_sub_le
            ((fderiv ℝ u p.1 - innerSL ℝ (β_fn zp • ν_fn zp)) +
              (innerSL ℝ (β_fn zp • ν_fn zp) - innerSL ℝ (β_fn zq • ν_fn zq)))
            (fderiv ℝ u q.1 - innerSL ℝ (β_fn zq • ν_fn zq))
          have hadd := norm_add_le
            (fderiv ℝ u p.1 - innerSL ℝ (β_fn zp • ν_fn zp))
            (innerSL ℝ (β_fn zp • ν_fn zp) - innerSL ℝ (β_fn zq • ν_fn zq))
          linarith
        calc dist (fderiv ℝ u p.1) (fderiv ℝ u q.1)
            ≤ C_g1 * r_p ^ (α : ℝ) + C_slope * dist zp.1 zq.1 ^ (α : ℝ) +
                C_g1 * (d_q / 2) ^ (α : ℝ) := by linarith
          _ ≤ C_g1 * (2 * dist p.1 q.1) ^ (α : ℝ) + C_slope * (9 * dist p.1 q.1) ^ (α : ℝ) +
                C_g1 * (2 * dist p.1 q.1) ^ (α : ℝ) := by gcongr
          _ = (2 * C_g1 * (2 : ℝ) ^ (α : ℝ) + C_slope * (9 : ℝ) ^ (α : ℝ)) *
                dist p.1 q.1 ^ (α : ℝ) := by
              rw [Real.mul_rpow (by norm_num) dist_nonneg,
                Real.mul_rpow (by norm_num) dist_nonneg]
              ring
          _ ≤ K_real * dist p.1 q.1 ^ (α : ℝ) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)
    rcases le_total (dist y (z_fn ⟨y, hy⟩)) (dist x (z_fn ⟨x, hx⟩)) with hle | hle
    · exact hsym ⟨x, hx⟩ ⟨y, hy⟩ hle
    · rw [dist_comm, dist_comm x y]
      exact hsym ⟨y, hy⟩ ⟨x, hx⟩ hle

end TauCeti.PDE

end
end
