/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import PaperLib.Analysis.PDE.HarmonicLayerPotential.Defs

import Mathlib.Analysis.Calculus.MeanValue
import PaperLib.Analysis.Calculus.FullSpaceDivergence
import PaperLib.Analysis.PDE.SchauderLayerFoundation.ChartGeometry
import PaperLib.Analysis.PDE.SchauderLayerFoundation.ChartSurfaceIntegration
import PaperLib.Analysis.PDE.SchauderLayerFoundation.EpigraphDivergence
import TauCeti.MeasureTheory.Function.AreaFormula.Graph
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Gauss–Green Divergence and Polarized Green's First Identity on `C^{1,α}` Domains

This module proves the Gauss–Green divergence theorem and the polarized interior Green's first
identity on bounded `C^{1,α}` Euclidean domains `Ω ⊆ ℝⁿ` (`n ≥ 2`, `0 ≤ α ≤ 1`) under standard
Lean axioms.

## Main results

* `PaperLib.Analysis.PDE.SchauderLayerFoundation.gaussGreen_ckHolder`:
  Gauss–Green divergence theorem
  `∫ x in Ω, MeasureTheory.fderivDivergence F x = ∫ x, ⟪F x, ν_Ω(x)⟫ ∂σ` for vector fields `F`
  continuous on `closure Ω`
  and `C¹` on `Ω` with bounded divergence (without requiring bounded `‖DF‖` up to `∂Ω`).
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.greenFirstIdentity_interior`:
  polarized interior Green's first
  identity on `HarmonicClosureC1Holder α Ω`, matching `HolderPotential.greenFirstIdentity_interior`.

## References

* G. B. Folland, *Introduction to Partial Differential Equations*, 2nd ed., Princeton Univ. Press,
  1995, Chapters 2–3.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer-Verlag, Berlin, 1983, Chapters 2 and 4.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.SchauderLayerFoundation

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff ENNReal NNReal RealInnerProductSpace

private lemma fderivDivergence_congr_eventuallyEq {n : ℕ}
    {F G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (h : F =ᶠ[𝓝 x] G) :
    MeasureTheory.fderivDivergence F x = MeasureTheory.fderivDivergence G x := by
  simp only [MeasureTheory.fderivDivergence_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hev : (fun y ↦ (F y).ofLp j) =ᶠ[𝓝 x] (fun y ↦ (G y).ofLp j) :=
    h.mono fun y hy ↦ congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp j) hy
  rw [hev.fderiv_eq]

section CkHolderGaussGreen

private theorem affineIsometryEquiv_eq_add {P Q : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (e : P ≃ᵃⁱ[ℝ] Q) (x : P) : e x = e.linearIsometryEquiv x + e 0 := by
  have h := e.toAffineEquiv.toAffineMap.map_vadd (0 : P) x
  simp only [vadd_eq_add, add_zero] at h
  exact h

private theorem affineIsometryEquiv_contDiff {P Q : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (e : P ≃ᵃⁱ[ℝ] Q) : ContDiff ℝ ∞ e := by
  have heq : (e : P → Q) = fun y ↦
      e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap y + e 0 :=
    funext fun y ↦ affineIsometryEquiv_eq_add e y
  rw [heq]
  exact e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.add
    contDiff_const

private lemma exists_chart_cover_and_partition {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    ∃ (m : ℕ) (C : Fin m → BoundaryGraphChart n) (r₀ M r₁ : Fin m → ℝ)
      (ψ₀ : EuclideanSpace ℝ (Fin n) → ℝ) (ψ : Fin m → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ i, 0 < r₀ i ∧ 0 ≤ M i ∧ 0 < r₁ i ∧ r₁ i ≤ r₀ i ∧
        (∀ y' : EuclideanSpace ℝ (Fin (n - 1)), ‖y'‖ < r₁ i →
          (C i).graphPoint y' ∈ ball (C i).center (r₀ i)) ∧
        (C i).profile 0 = 0 ∧ ContDiff ℝ 1 (C i).profile ∧
        (∀ y', ‖gradient (C i).profile y'‖ ≤ M i) ∧
        (∀ a b, |(C i).profile a - (C i).profile b| ≤ M i * ‖a - b‖) ∧
        (C i).MatchesCylinder (r₀ i) (M i) Ω) ∧
      ContDiff ℝ ∞ ψ₀ ∧ HasCompactSupport ψ₀ ∧ tsupport ψ₀ ⊆ Ω ∧
      (∀ i, ContDiff ℝ ∞ (ψ i) ∧ HasCompactSupport (ψ i) ∧
        tsupport (ψ i) ⊆ ball (C i).center (r₁ i)) ∧
      ∀ x ∈ closure Ω, ψ₀ x + ∑ i : Fin m, ψ i x = 1 := by
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim
  obtain ⟨_, _, _, r₀, M, hck⟩ :=
    TauCeti.PDE.isBoundedCkHolderDomain_iff.mp hΩ.isBoundedCkHolderDomain_one_zero
  rcases MeasureTheory.hasCkHolderBoundary_iff.mp hck with
    ⟨_, _, _, _, hr₀, hM, hopen, hcharts⟩
  let r₁ : ℝ := r₀ / (2 * (M + 1))
  have hr₁ : 0 < r₁ := div_pos hr₀ (by positivity)
  have hsqrt_le : Real.sqrt (1 + M ^ 2) < 2 * (M + 1) := by
    have hsq : 1 + M ^ 2 < (2 * (M + 1)) ^ 2 := by nlinarith [hM.le]
    exact (Real.sqrt_lt' (by positivity)).mpr hsq
  have hr₁_le : r₁ ≤ r₀ := div_le_self hr₀.le (by linarith [hM.le])
  have hr₁_sqrt : r₁ ≤ r₀ / Real.sqrt (1 + M ^ 2) :=
    div_le_div_of_nonneg_left hr₀.le (Real.sqrt_pos.mpr (by positivity)) hsqrt_le.le
  have hfr_cpt : IsCompact (frontier Ω) :=
    hΩ.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  choose C_at hcent h0 hcd hbd _ hmatch using fun x : frontier Ω ↦ hcharts x.1 x.2
  obtain ⟨t, ht⟩ := hfr_cpt.elim_finite_subcover (fun x : frontier Ω ↦ ball x.1 r₁)
    (fun _ ↦ isOpen_ball) (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self hr₁⟩)
  let m : ℕ := t.card
  let eFin : Fin m ≃ t := t.equivFin.symm
  let C : Fin m → BoundaryGraphChart n := fun i ↦ C_at (eFin i).1
  let U : Fin (m + 1) → Set (EuclideanSpace ℝ (Fin n)) :=
    Fin.cases Ω (fun i ↦ ball (C i).center r₁)
  have hU_open : ∀ k : Fin (m + 1), IsOpen (U k) :=
    Fin.cases hopen (fun _ ↦ isOpen_ball)
  have hU_cov : closure Ω ⊆ ⋃ k : Fin (m + 1), U k := fun x hx ↦ by
    by_cases hxΩ : x ∈ Ω
    · exact mem_iUnion.mpr ⟨0, hxΩ⟩
    · have hxfr : x ∈ frontier Ω := ⟨hx, by rwa [hopen.interior_eq]⟩
      obtain ⟨y, hyt, hyb⟩ := mem_iUnion₂.mp (ht hxfr)
      let i : Fin m := eFin.symm ⟨y, hyt⟩
      have hxi : x ∈ ball (C i).center r₁ := by
        dsimp only [C]; rw [hcent]
        simpa [i, eFin] using hyb
      exact mem_iUnion.mpr ⟨i.succ, hxi⟩
  obtain ⟨φ, hφ_cd, hφ_cs, hφ_supp, _, hφ_sum⟩ :=
    exists_contDiff_partitionOfUnity_of_isCompact hΩ.isBounded.isCompact_closure hU_open hU_cov
  refine ⟨m, C, fun _ ↦ r₀, fun _ ↦ M, fun _ ↦ r₁, φ 0, fun i ↦ φ i.succ,
    fun i ↦ ?_, hφ_cd 0, hφ_cs 0, hφ_supp 0, fun i ↦ ⟨hφ_cd i.succ, hφ_cs i.succ, hφ_supp i.succ⟩,
    fun x hx ↦ ?_⟩
  · have hlip : ∀ a b, |(C i).profile a - (C i).profile b| ≤ M * ‖a - b‖ := fun a b ↦ by
      have hfd : ∀ z, ‖fderiv ℝ (C i).profile z‖ ≤ M := fun z ↦ by
        rw [← norm_iteratedFDeriv_one]; exact hbd _ 1 le_rfl z
      simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ ((hcd _).differentiable one_ne_zero) z)
        (fun z _ ↦ hfd z) (mem_univ b) (mem_univ a)
    refine ⟨hr₀, hM.le, hr₁, hr₁_le, fun y' hy' ↦ ?_, h0 _, hcd _, fun y' ↦ ?_, hlip, hmatch _⟩
    · refine graphPoint_mem_ball_of_norm_lt hn (C i) hr₀ hM.le (h0 _) hlip ?_
      exact lt_of_lt_of_le hy' hr₁_sqrt
    · rw [gradient, (InnerProductSpace.toDual ℝ _).symm.norm_map, ← norm_iteratedFDeriv_one]
      exact hbd _ 1 le_rfl y'
  · have hs := hφ_sum x hx
    rwa [Fin.sum_univ_succ] at hs

private theorem gaussGreen_local_chart_ckHolder {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {C : BoundaryGraphChart n} {r₀ M r₁ : ℝ} (hr₀ : 0 < r₀) (hM : 0 ≤ M)
    (hr₁_le : r₁ ≤ r₀)
    (hy'_ball : ∀ y' : EuclideanSpace ℝ (Fin (n - 1)), ‖y'‖ < r₁ →
      C.graphPoint y' ∈ ball C.center r₀)
    (_h0 : C.profile 0 = 0) (hcd : ContDiff ℝ 1 C.profile)
    (hgrad_bd : ∀ y', ‖gradient C.profile y'‖ ≤ M)
    (_hlip : ∀ a b : EuclideanSpace ℝ (Fin (n - 1)), |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hmatch : C.MatchesCylinder r₀ M Ω)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF_cont : ContinuousOn F (closure Ω)) (hF_cd : ContDiffOn ℝ 1 F Ω)
    {B : ℝ} (hdiv_bd : ∀ x ∈ Ω, |MeasureTheory.fderivDivergence F x| ≤ B)
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_cs : HasCompactSupport χ) (hχ_supp : tsupport χ ⊆ ball C.center r₁) :
    ∫ x in Ω, MeasureTheory.fderivDivergence (fun y ↦ χ y • F y) x =
      ∫ x, ⟪χ x • F x, TauCeti.PDE.c1OutwardNormal
        (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω x⟫_ℝ
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim
  have hmatch_eq := C.matchesCylinder_iff.mp hmatch
  let E := EuclideanSpace ℝ (Fin (n - 1))
  let e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E) := chartRigidEquiv hn C
  let F₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ by classical exact if x ∈ closure Ω then χ x • F x else 0
  have hF₀_eq : ∀ x ∈ closure Ω, F₀ x = χ x • F x := fun x hx ↦ by
    dsimp only [F₀]; classical exact ite_eq_left_iff.mpr fun h ↦ absurd hx h
  have hF₀_cont : ContinuousOn F₀ (closure Ω) :=
    ((hχ_cd.continuous.continuousOn.smul hF_cont)).congr fun x hx ↦ hF₀_eq x hx
  have hF₀_cd : ContDiffOn ℝ 1 F₀ Ω := by
    have heq : EqOn F₀ (fun y ↦ χ y • F y) Ω := fun y hy ↦ hF₀_eq y (subset_closure hy)
    exact ((hχ_cd.of_le (by simp)).contDiffOn.smul hF_cd).congr heq
  have he_center : e C.center = 0 := by
    dsimp only [e]
    rw [chartRigidEquiv_apply, BoundaryGraphChart.toCoord_apply]
    simp [map_zero]
  have he_ball_r₁ : e '' ball C.center r₁ = ball (0 : WithLp 2 (ℝ × E)) r₁ := by
    ext w; rw [mem_image]; constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_ball, ← he_center, e.isometry.dist_eq]
      exact mem_ball.mp hx
    · intro hw
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      rw [mem_ball, ← e.isometry.dist_eq, e.apply_symm_apply, he_center]
      exact mem_ball.mp hw
  let G : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) := fun w ↦ e.linear (F₀ (e.symm w))
  let G_bdry : E → WithLp 2 (ℝ × E) := fun y' ↦
    e.linear (F₀ (C.graphPoint y'))
  let K : Set (WithLp 2 (ℝ × E)) := e '' tsupport χ
  have hK : IsCompact K := hχ_cs.image e.continuous
  have hK_sub : K ⊆ ball (0 : WithLp 2 (ℝ × E)) r₁ := by
    rw [← he_ball_r₁]; exact image_mono hχ_supp
  have hG_zero : ∀ w, w ∉ K → G w = 0 := fun w hw ↦ by
    have hnot : e.symm w ∉ tsupport χ := fun hm ↦ hw ⟨e.symm w, hm, e.apply_symm_apply w⟩
    have hχ0 : χ (e.symm w) = 0 := image_eq_zero_of_notMem_tsupport hnot
    by_cases hcl : e.symm w ∈ closure Ω
    · simp [G, hF₀_eq _ hcl, hχ0]
    · simp [G, F₀, hcl]
  let S : Set (WithLp 2 (ℝ × E)) := {z | C.profile z.snd < z.fst}
  have hS_open : IsOpen S :=
    isOpen_lt (hcd.continuous.comp (WithLp.continuous_snd 2 ℝ E)) (WithLp.continuous_fst 2 ℝ E)
  have hS_sub : S ∩ ball (0 : WithLp 2 (ℝ × E)) r₀ ⊆ e '' Ω := by
    rintro w ⟨hwS, hw_ball⟩
    have hx_ball : e.symm w ∈ ball C.center r₀ := by
      rw [mem_ball, ← e.isometry.dist_eq, e.apply_symm_apply, he_center]
      exact mem_ball.mp hw_ball
    have hcyl := C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM hx_ball
    have hw_eq : TauCeti.PDE.euclideanSplitEquiv hn (C.toCoord (e.symm w)) = w := by
      dsimp only [e]
      rw [← chartRigidEquiv_apply hn C, (chartRigidEquiv hn C).apply_symm_apply]
    have hprof : C.profile (tangentialCoord (C.toCoord (e.symm w))) <
        verticalCoord (C.toCoord (e.symm w)) := by
      rwa [← TauCeti.PDE.fst_euclideanSplitEquiv hn, ← TauCeti.PDE.snd_euclideanSplitEquiv hn,
        hw_eq]
    have hm : C.toCoord (e.symm w) ∈ C.toCoord '' Ω ∩ boundaryCylinder n r₀ M := by
      rw [hmatch_eq.1]; exact ⟨hcyl, hprof⟩
    rw [mem_inter_iff, C.mem_image_toCoord, C.fromCoord_toCoord] at hm
    exact ⟨e.symm w, hm.1, e.apply_symm_apply w⟩
  have hS_eΩ : S ∩ K ⊆ e '' Ω := fun w ⟨hwS, hwK⟩ ↦
    hS_sub ⟨hwS, ball_subset_ball hr₁_le (hK_sub hwK)⟩
  have heΩ_open : IsOpen (e '' Ω) := e.toHomeomorph.isOpenMap _ hΩ.isOpen
  have hG_cd_eΩ : ContDiffOn ℝ 1 G (e '' Ω) := by
    have h1 : ContDiffOn ℝ 1 (fun w ↦ F₀ (e.symm w)) (e '' Ω) :=
      hF₀_cd.comp ((affineIsometryEquiv_contDiff e.symm).of_le (by simp)).contDiffOn
        fun w ⟨x, hx, hw⟩ ↦ by rwa [← hw, e.symm_apply_apply]
    exact
      e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn
        h1
  have hG_cd : ContDiffOn ℝ 1 G S := fun w hw ↦ by
    by_cases hwK : w ∈ K
    · have heΩ : w ∈ e '' Ω := hS_eΩ ⟨hw, hwK⟩
      exact (hG_cd_eΩ.contDiffWithinAt heΩ).mono_of_mem_nhdsWithin
        (nhdsWithin_le_nhds (heΩ_open.mem_nhds heΩ))
    · have hev : G =ᶠ[𝓝 w] 0 := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hwK] with z hz
        exact hG_zero z hz
      exact (contDiffAt_const (c := (0 : WithLp 2 (ℝ × E)))).congr_of_eventuallyEq hev
        |>.contDiffWithinAt
  obtain ⟨C_F, hCF⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn hF_cont
  obtain ⟨C_χ, hCχ⟩ := hχ_cs.exists_bound_of_continuous hχ_cd.continuous
  obtain ⟨C_dχ, hCdχ⟩ := (hχ_cs.fderiv ℝ).exists_bound_of_continuous
    (hχ_cd.continuous_fderiv (by simp))
  let B_tr : ℝ := max C_dχ 0 * max C_F 0 + max C_χ 0 * max B 0
  have hTr_bd : ∀ w ∈ S,
      |LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (fderiv ℝ G w).toLinearMap| ≤ B_tr := by
    intro w hw
    by_cases hwK : w ∈ K
    · have heΩ : w ∈ e '' Ω := hS_eΩ ⟨hw, hwK⟩
      obtain ⟨x, hxΩ, rfl⟩ := heΩ
      have hF_diff : DifferentiableAt ℝ F x :=
        (hF_cd.differentiableOn one_ne_zero).differentiableAt (hΩ.isOpen.mem_nhds hxΩ)
      have hχ_diff : DifferentiableAt ℝ χ x := (hχ_cd.differentiable (by simp)) x
      have hevF : F₀ =ᶠ[𝓝 x] fun y ↦ χ y • F y := by
        filter_upwards [hΩ.isOpen.mem_nhds hxΩ] with y hy
        exact hF₀_eq y (subset_closure hy)
      have hF₀_diff : DifferentiableAt ℝ F₀ x :=
        (hevF.differentiableAt_iff.mpr (hχ_diff.smul hF_diff))
      rw [← fderivDivergence_eq_trace_comp_affineIsometryEquiv e hF₀_diff,
        fderivDivergence_congr_eventuallyEq hevF,
          MeasureTheory.fderivDivergence_smul hχ_diff hF_diff]
      have hgrad_bd : ‖gradient χ x‖ ≤ max C_dχ 0 := by
        rw [gradient, (InnerProductSpace.toDual ℝ _).symm.norm_map]
        exact (hCdχ x).trans (le_max_left _ _)
      have hFx_bd : ‖F x‖ ≤ max C_F 0 := (hCF x (subset_closure hxΩ)).trans (le_max_left _ _)
      have hχx_bd : |χ x| ≤ max C_χ 0 := (hCχ x).trans (le_max_left _ _)
      have hdivx_bd : |MeasureTheory.fderivDivergence F x| ≤ max B 0 :=
        (hdiv_bd x hxΩ).trans (le_max_left _ _)
      exact (abs_add_le _ _).trans (add_le_add
        ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul hgrad_bd hFx_bd (norm_nonneg _) (le_max_right _ _)))
        (by rw [abs_mul]; exact mul_le_mul hχx_bd hdivx_bd (abs_nonneg _) (le_max_right _ _)))
    · have hev : G =ᶠ[𝓝 w] 0 := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hwK] with z hz; exact hG_zero z hz
      rw [hev.fderiv_eq]
      simp only [fderiv_zero, Pi.zero_apply, ContinuousLinearMap.toLinearMap_zero, map_zero,
        abs_zero]
      dsimp only [B_tr]
      positivity
  have hG0_bd : ∃ B₀ : ℝ, ∀ w, ‖G w‖ ≤ B₀ := by
    refine ⟨max C_χ 0 * max C_F 0, fun w ↦ ?_⟩
    change ‖e.linearIsometryEquiv (F₀ (e.symm w))‖ ≤ _
    rw [e.linearIsometryEquiv.norm_map]
    by_cases hcl : e.symm w ∈ closure Ω
    · rw [hF₀_eq _ hcl, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul ((hCχ _).trans (le_max_left _ _))
        ((hCF _ hcl).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
    · have h0 : F₀ (e.symm w) = 0 := by
        dsimp only [F₀]
        classical exact ite_eq_right_iff.mpr fun h ↦ absurd h hcl
      rw [h0, norm_zero]
      positivity
  have hG_bdry_zero : ∀ y' : E, r₁ ≤ ‖y'‖ → G_bdry y' = 0 := fun y' hy' ↦ by
    have hnot_ball : C.graphPoint y' ∉ ball C.center r₁ := by
      rw [mem_ball, dist_eq_norm, BoundaryGraphChart.graphPoint_apply,
        BoundaryGraphChart.fromCoord_apply,
        add_sub_cancel_left, C.rotation.symm.norm_map, not_lt]
      have hn_le : ‖y'‖ ≤ ‖@euclideanSplitJoin n y' (C.profile y')‖ := by
        have := norm_tangentialCoord_le (@euclideanSplitJoin n y' (C.profile y'))
        rwa [tangentialCoord_euclideanSplitJoin] at this
      exact hy'.trans hn_le
    have hnot_supp : C.graphPoint y' ∉ tsupport χ := fun hm ↦ hnot_ball (hχ_supp hm)
    by_cases hcl : C.graphPoint y' ∈ closure Ω
    · dsimp only [G_bdry]
      rw [hF₀_eq _ hcl, image_eq_zero_of_notMem_tsupport hnot_supp, zero_smul, map_zero]
    · dsimp only [G_bdry, F₀]
      classical rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcl, map_zero]
  have he_graph : ∀ y' : E, e (C.graphPoint y') = WithLp.toLp 2 (C.profile y', y') := by
    intro y'
    dsimp only [e]
    rw [chartRigidEquiv_apply, BoundaryGraphChart.graphPoint_apply,
      BoundaryGraphChart.toCoord_fromCoord]
    exact WithLp.ofLp_injective 2 (Prod.ext
      (by simp [TauCeti.PDE.fst_euclideanSplitEquiv, verticalCoord_euclideanSplitJoin hn])
      (by simp [TauCeti.PDE.snd_euclideanSplitEquiv, tangentialCoord_euclideanSplitJoin]))
  have hG_lim : ∀ y' : E, ‖y'‖ < r₁ →
      Tendsto (fun ε : ℝ ↦ G (WithLp.toLp 2 (ε + C.profile y', y')))
        (𝓝[>] 0) (𝓝 (G_bdry y')) := by
    intro y' hy'
    have hball_pt : C.graphPoint y' ∈ ball C.center r₀ := hy'_ball y' hy'
    have hfr_pt : C.graphPoint y' ∈ frontier Ω := by
      have hmem : C.graphPoint y' ∈ ball C.center r₀ ∩ frontier Ω := by
        rw [C.inter_ball_frontier_eq hmatch hr₀ hM, mem_ofPred_eq]
        exact ⟨hball_pt, by
          rw [BoundaryGraphChart.graphPoint_apply, BoundaryGraphChart.toCoord_fromCoord,
            verticalCoord_euclideanSplitJoin hn, tangentialCoord_euclideanSplitJoin]⟩
      exact hmem.2
    have hcl_pt : C.graphPoint y' ∈ closure Ω := frontier_subset_closure hfr_pt
    have hcurve_lim : Tendsto (fun ε : ℝ ↦ e.symm (WithLp.toLp 2 (ε + C.profile y', y')))
        (𝓝[>] 0) (𝓝[closure Ω] C.graphPoint y') := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont : Continuous (fun ε : ℝ ↦ e.symm (WithLp.toLp 2 (ε + C.profile y', y'))) :=
          e.symm.continuous.comp ((WithLp.homeomorphProd 2 ℝ E).symm.continuous.comp
            ((continuous_id.add continuous_const).prodMk continuous_const))
        have heq0 : e.symm (WithLp.toLp 2 ((0 : ℝ) + C.profile y', y')) =
            C.graphPoint y' := by
          rw [zero_add, e.symm_apply_eq, he_graph y']
        rw [← heq0]
        exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · have h_small : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ ε ∈ Ioo 0 δ₀,
            e.symm (WithLp.toLp 2 (ε + C.profile y', y')) ∈ Ω := by
          have hw0_in : WithLp.toLp 2 (C.profile y', y') ∈ ball (0 : WithLp 2 (ℝ × E)) r₀ := by
            rw [mem_ball, ← he_center, ← he_graph y', e.isometry.dist_eq]
            exact mem_ball.mp hball_pt
          have hopen_pre : IsOpen
              {ε : ℝ | WithLp.toLp 2 (ε + C.profile y', y') ∈ ball (0 : WithLp 2 (ℝ × E)) r₀} :=
            isOpen_ball.preimage ((WithLp.homeomorphProd 2 ℝ E).symm.continuous.comp
              ((continuous_id.add continuous_const).prodMk continuous_const))
          obtain ⟨δ₀, hδ₀, hδ₀_sub⟩ := Metric.isOpen_iff.mp hopen_pre 0 (by simpa using hw0_in)
          refine ⟨δ₀, hδ₀, fun ε ⟨hε0, hεδ⟩ ↦ ?_⟩
          have hw_ball : WithLp.toLp 2 (ε + C.profile y', y') ∈
              ball (0 : WithLp 2 (ℝ × E)) r₀ :=
            hδ₀_sub (by simpa [Real.dist_eq, abs_of_pos hε0] using hεδ)
          have hw_S : WithLp.toLp 2 (ε + C.profile y', y') ∈ S := by
            change C.profile y' < ε + C.profile y'; linarith
          obtain ⟨x, hxΩ, hx_eq⟩ := hS_sub ⟨hw_S, hw_ball⟩
          rwa [← hx_eq, e.symm_apply_apply]
        obtain ⟨δ₀, hδ₀, hsub⟩ := h_small
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hδ₀), self_mem_nhdsWithin]
          with ε hεδ hε0
        exact subset_closure (hsub ε ⟨hε0, hεδ⟩)
    exact (e.linearIsometryEquiv.continuous.tendsto _).comp
      ((hF₀_cont.continuousWithinAt hcl_pt).tendsto.comp hcurve_lim)
  obtain ⟨_, _, hepi⟩ := integral_epigraph_trace_fderiv_of_contDiffOn hcd hM hgrad_bd
    hG_cd hK hG_zero ⟨B_tr, hTr_bd⟩ hK_sub hG0_bd hG_bdry_zero hG_lim
  have hvol : ∫ x in Ω, MeasureTheory.fderivDivergence (fun y ↦ χ y • F y) x =
      ∫ w in S, LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (fderiv ℝ G w).toLinearMap := by
    have hpre : ∫ x in Ω, MeasureTheory.fderivDivergence (fun y ↦ χ y • F y) x =
        ∫ w in e '' Ω, LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (fderiv ℝ G w).toLinearMap := by
      have heq_eΩ : ∫ x in Ω, MeasureTheory.fderivDivergence (fun y ↦ χ y • F y) x =
          ∫ w in e.symm ⁻¹' Ω,
            LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (fderiv ℝ G w).toLinearMap := by
        symm
        have hrew_int :
            ∫ w in e.symm ⁻¹' Ω,
              LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (fderiv ℝ G w).toLinearMap =
            ∫ w in e.symm ⁻¹' Ω,
              LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (fderiv ℝ G (e (e.symm w))).toLinearMap :=
          setIntegral_congr_fun (hΩ.isOpen.measurableSet.preimage e.symm.continuous.measurable)
            fun w _ ↦ by rw [e.apply_symm_apply]
        rw [hrew_int, e.symm.measurePreserving.setIntegral_preimage_emb
          e.symm.toHomeomorph.measurableEmbedding
          (fun x ↦ LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (fderiv ℝ G (e x)).toLinearMap) Ω]
        refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ ?_
        have hF_diff : DifferentiableAt ℝ F x :=
          (hF_cd.differentiableOn one_ne_zero).differentiableAt (hΩ.isOpen.mem_nhds hx)
        have hχ_diff : DifferentiableAt ℝ χ x := (hχ_cd.differentiable (by simp)) x
        have hevF : F₀ =ᶠ[𝓝 x] fun y ↦ χ y • F y := by
          filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy; exact hF₀_eq y (subset_closure hy)
        have hF₀_diff : DifferentiableAt ℝ F₀ x :=
          hevF.differentiableAt_iff.mpr (hχ_diff.smul hF_diff)
        rw [← fderivDivergence_eq_trace_comp_affineIsometryEquiv e hF₀_diff,
          show MeasureTheory.fderivDivergence (fun y ↦ χ y • F y) x =
            MeasureTheory.fderivDivergence F₀ x by
            rw [fderivDivergence_congr_eventuallyEq hevF.symm]]
      rw [heq_eΩ]
      have h_img_eq : e.symm ⁻¹' Ω = e '' Ω := by
        ext w; constructor
        · intro hw; exact ⟨e.symm w, hw, e.apply_symm_apply w⟩
        · rintro ⟨x, hx, rfl⟩; simpa [e.symm_apply_apply] using hx
      rw [h_img_eq]
    rw [hpre, ← integral_indicator heΩ_open.measurableSet,
      ← integral_indicator hS_open.measurableSet]
    congr 1
    funext w
    by_cases hwK : w ∈ K
    · have hiff : w ∈ e '' Ω ↔ w ∈ S := by
        constructor
        · rintro ⟨x, hxΩ, rfl⟩
          have hx_ball : x ∈ ball C.center r₀ :=
            ball_subset_ball hr₁_le (hχ_supp (by
              obtain ⟨z, hz, hzw⟩ := hwK
              rwa [e.injective hzw] at hz))
          have hcyl := C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM hx_ball
          have hm : C.toCoord x ∈ C.toCoord '' Ω ∩ boundaryCylinder n r₀ M :=
            ⟨⟨x, hxΩ, rfl⟩, hcyl⟩
          rw [hmatch_eq.1, mem_ofPred_eq] at hm
          change C.profile (e x).snd < (e x).fst
          have hex : e x = TauCeti.PDE.euclideanSplitEquiv hn (C.toCoord x) := by
            dsimp only [e]; rw [chartRigidEquiv_apply]
          rw [hex, TauCeti.PDE.fst_euclideanSplitEquiv, TauCeti.PDE.snd_euclideanSplitEquiv]
          exact hm.2
        · intro hwS; exact hS_eΩ ⟨hwS, hwK⟩
      by_cases hwe : w ∈ e '' Ω
      · rw [indicator_of_mem hwe, indicator_of_mem (hiff.mp hwe)]
      · rw [indicator_of_notMem hwe, indicator_of_notMem (mt hiff.mpr hwe)]
    · have hev : G =ᶠ[𝓝 w] 0 := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hwK] with z hz; exact hG_zero z hz
      have hfd0 : fderiv ℝ G w = 0 := by simp [hev.fderiv_eq]
      simp [indicator_apply, hfd0]
  rw [hvol, hepi]
  have hsurf : -(∫ y' : E, ⟪G_bdry y', WithLp.toLp 2 ((1 : ℝ), -gradient C.profile y')⟫_ℝ) =
      ∫ x, ⟪χ x • F x, TauCeti.PDE.c1OutwardNormal hn Ω x⟫_ℝ
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
    have hinw_eq : ∀ y' : E, e.linear (C.inwardNormal y') =
        WithLp.toLp 2 ((1 : ℝ), -gradient C.profile y') := fun y' ↦ by
      have hlin : e.linear (C.inwardNormal y') = e (C.center + C.inwardNormal y') := by
        have ha := affineIsometryEquiv_eq_add e (C.center + C.inwardNormal y')
        have hlin2 : e.linearIsometryEquiv (C.center + C.inwardNormal y') + e 0 =
            e C.center + e.linear (C.inwardNormal y') := by
          rw [map_add, affineIsometryEquiv_eq_add e C.center]
          change e.linear C.center + e.linear (C.inwardNormal y') + e 0 =
            e.linear C.center + e 0 + e.linear (C.inwardNormal y')
          abel
        have hlin3 : e (C.center + C.inwardNormal y') =
            e C.center + e.linear (C.inwardNormal y') := ha.trans hlin2
        rw [hlin3, he_center, zero_add]
      rw [hlin]
      dsimp only [e]
      rw [chartRigidEquiv_apply, BoundaryGraphChart.toCoord_apply, add_sub_cancel_left,
        BoundaryGraphChart.inwardNormal_apply, C.rotation.apply_symm_apply]
      exact WithLp.ofLp_injective 2 (Prod.ext
        (by simp [TauCeti.PDE.fst_euclideanSplitEquiv, verticalCoord_euclideanSplitJoin hn])
        (by simp [TauCeti.PDE.snd_euclideanSplitEquiv, tangentialCoord_euclideanSplitJoin]))
    have hrew : ∀ y' : E,
        -⟪G_bdry y', WithLp.toLp 2 ((1 : ℝ), -gradient C.profile y')⟫_ℝ =
          ⟪F₀ (C.graphPoint y'), -C.inwardNormal y'⟫_ℝ := fun y' ↦ by
      rw [← hinw_eq y', inner_neg_right (F₀ (C.graphPoint y'))]
      congr 1
      change ⟪e.linearIsometryEquiv (F₀ (C.graphPoint y')),
        e.linearIsometryEquiv (C.inwardNormal y')⟫_ℝ = _
      exact e.linearIsometryEquiv.inner_map_map _ _
    rw [← integral_neg]
    simp_rw [hrew]
    have hnot_ball : ∀ y' : E, C.graphPoint y' ∉ ball C.center r₁ →
        ⟪F₀ (C.graphPoint y'), -C.inwardNormal y'⟫_ℝ = 0 := fun y' hy' ↦ by
      have hnot_supp : C.graphPoint y' ∉ tsupport χ := fun hm ↦ hy' (hχ_supp hm)
      have hF0 : F₀ (C.graphPoint y') = 0 := by
        by_cases hcl : C.graphPoint y' ∈ closure Ω
        · rw [hF₀_eq _ hcl, image_eq_zero_of_notMem_tsupport hnot_supp, zero_smul]
        · dsimp only [F₀]; classical rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcl]
      rw [hF0, inner_zero_left]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s :=
      C.graphPoint ⁻¹' ball C.center r₁)
      fun y' hy' ↦ hnot_ball y' hy']
    have hF₀_chart_eq : ∀ y' ∈ C.graphPoint ⁻¹' ball C.center r₁,
        ⟪F₀ (C.graphPoint y'), -C.inwardNormal y'⟫_ℝ =
          ⟪χ (C.graphPoint y') • F (C.graphPoint y'), -C.inwardNormal y'⟫_ℝ := by
      intro y' hy'
      have hy'_norm : ‖y'‖ < r₁ := by
        have hlt := mem_ball.mp hy'
        rw [dist_eq_norm, BoundaryGraphChart.graphPoint_apply, BoundaryGraphChart.fromCoord_apply,
          add_sub_cancel_left, C.rotation.symm.norm_map] at hlt
        exact lt_of_le_of_lt (by
          have := norm_tangentialCoord_le (@euclideanSplitJoin n y' (C.profile y'))
          rwa [tangentialCoord_euclideanSplitJoin] at this) hlt
      have hball0 : C.graphPoint y' ∈ ball C.center r₀ := hy'_ball y' hy'_norm
      have hfr : C.graphPoint y' ∈ frontier Ω := by
        have hmem : C.graphPoint y' ∈ ball C.center r₀ ∩ frontier Ω := by
          rw [C.inter_ball_frontier_eq hmatch hr₀ hM, mem_ofPred_eq]
          exact ⟨hball0, by
            rw [BoundaryGraphChart.graphPoint_apply, BoundaryGraphChart.toCoord_fromCoord,
              verticalCoord_euclideanSplitJoin hn, tangentialCoord_euclideanSplitJoin]⟩
        exact hmem.2
      rw [hF₀_eq _ (frontier_subset_closure hfr)]
    have hcont_cgp : Continuous C.graphPoint := by
      have heq : C.graphPoint = fun y' ↦ C.center + C.rotation.symm
          ((TauCeti.PDE.euclideanSplitEquiv hn).symm (WithLp.toLp 2 (C.profile y', y'))) := by
        funext y'
        rw [BoundaryGraphChart.graphPoint_apply, BoundaryGraphChart.fromCoord_apply]
        congr 2
        symm
        rw [(TauCeti.PDE.euclideanSplitEquiv hn).symm_apply_eq]
        exact WithLp.ofLp_injective 2 (Prod.ext
          (by simp [TauCeti.PDE.fst_euclideanSplitEquiv, verticalCoord_euclideanSplitJoin hn])
          (by simp [TauCeti.PDE.snd_euclideanSplitEquiv, tangentialCoord_euclideanSplitJoin]))
      rw [heq]
      exact continuous_const.add (C.rotation.symm.continuous.comp
        ((TauCeti.PDE.euclideanSplitEquiv hn).symm.continuous.comp
          ((WithLp.homeomorphProd 2 ℝ E).symm.continuous.comp
            (hcd.continuous.prodMk continuous_id))))
    rw [setIntegral_congr_fun (isOpen_ball.preimage hcont_cgp).measurableSet hF₀_chart_eq]
    rw [integral_inwardNormal_eq_euclideanSurfaceMeasure hΩ hr₀ hM hcd hmatch
      isOpen_ball.measurableSet (ball_subset_ball hr₁_le) (fun x ↦ χ x • F x)]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hnot_supp : x ∉ tsupport χ := fun hm ↦ hx (hχ_supp hm)
    simp [image_eq_zero_of_notMem_tsupport hnot_supp]
  exact hsurf

/-- **Gauss–Green Divergence Theorem on Bounded `C^{1,α}` Domains**: for any bounded `C^{1,α}`
domain `Ω ⊆ ℝⁿ` (`n ≥ 2`, `0 ≤ α ≤ 1`) and any vector field `F : ℝⁿ → ℝⁿ` continuous on
`closure Ω`, `C¹` on `Ω`, and having bounded divergence `MeasureTheory.fderivDivergence F` on `Ω`,
`∫ x in Ω, MeasureTheory.fderivDivergence F x =
  ∫ x, ⟪F x, c1OutwardNormal hn Ω x⟫ ∂(euclideanSurfaceMeasure Ω)`. -/
theorem gaussGreen_ckHolder {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF_cont : ContinuousOn F (closure Ω)) (hF_cd : ContDiffOn ℝ 1 F Ω)
    {B : ℝ} (hdiv_bd : ∀ x ∈ Ω, |MeasureTheory.fderivDivergence F x| ≤ B) :
    IntegrableOn (MeasureTheory.fderivDivergence F) Ω volume ∧
      Integrable (fun x ↦ ⟪F x, TauCeti.PDE.c1OutwardNormal
          (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω x⟫_ℝ)
        (TauCeti.PDE.euclideanSurfaceMeasure Ω) ∧
      (∫ x in Ω, MeasureTheory.fderivDivergence F x) =
        ∫ x, ⟪F x, TauCeti.PDE.c1OutwardNormal
            (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω x⟫_ℝ
          ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim
  have hC1 := HolderPotential.isC1Domain_of_isBoundedCkHolderDomain hΩ
  have hfin_surf : IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure Ω) :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedCkHolderDomain hΩ
  have hInt_vol : IntegrableOn (MeasureTheory.fderivDivergence F) Ω volume := by
    refine IntegrableOn.of_bound hΩ.volume_lt_top
      ((hF_cd.continuousOn_fderivDivergence hΩ.isOpen).aestronglyMeasurable
        hΩ.isOpen.measurableSet) B ?_
    rw [ae_restrict_iff' hΩ.isOpen.measurableSet]
    exact Eventually.of_forall fun x hx ↦ by rw [Real.norm_eq_abs]; exact hdiv_bd x hx
  have hInt_surf : Integrable (fun x ↦ ⟪F x, TauCeti.PDE.c1OutwardNormal hn Ω x⟫_ℝ)
      (TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
    have hcont : ContinuousOn (fun x ↦ ⟪F x, TauCeti.PDE.c1OutwardNormal hn Ω x⟫_ℝ)
        (frontier Ω) :=
      (hF_cont.mono frontier_subset_closure).inner (TauCeti.PDE.continuousOn_c1OutwardNormal hC1)
    have hfr_cpt : IsCompact (frontier Ω) :=
      hΩ.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
    obtain ⟨M_s, hMs⟩ := hfr_cpt.exists_bound_of_continuousOn hcont
    refine Integrable.of_bound ?_ M_s ?_
    · rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
      exact hcont.aestronglyMeasurable isClosed_frontier.measurableSet
    · rw [TauCeti.PDE.euclideanSurfaceMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
      exact Eventually.of_forall fun x hx ↦ hMs x hx
  obtain ⟨m, C, r₀, M, r₁, ψ₀, ψ, hcharts, hψ₀_cd, hψ₀_cs, hψ₀_supp, hψ_spec, hsum⟩ :=
    exists_chart_cover_and_partition hΩ
  let F_int : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ by classical exact if x ∈ Ω then ψ₀ x • F x else 0
  have hF_int_eq : ∀ x ∈ Ω, F_int x = ψ₀ x • F x := fun x hx ↦ by
    dsimp only [F_int]; classical exact ite_eq_left_iff.mpr fun h ↦ absurd hx h
  have hF_int_cd : ContDiff ℝ 1 F_int := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxΩ : x ∈ Ω
    · have hev : F_int =ᶠ[𝓝 x] fun y ↦ ψ₀ y • F y := by
        filter_upwards [hΩ.isOpen.mem_nhds hxΩ] with y hy; exact hF_int_eq y hy
      exact ((((hψ₀_cd.of_le (by simp)).contDiffAt).smul
        (hF_cd.contDiffAt (hΩ.isOpen.mem_nhds hxΩ))).congr_of_eventuallyEq hev)
    · have hx_not : x ∉ tsupport ψ₀ := fun hm ↦ hxΩ (hψ₀_supp hm)
      have hev : F_int =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport ψ₀).isOpen_compl.mem_nhds hx_not] with y hy
        have hψ0 : ψ₀ y = 0 := image_eq_zero_of_notMem_tsupport hy
        by_cases hyΩ : y ∈ Ω
        · simp [hF_int_eq y hyΩ, hψ0]
        · simp [F_int, hyΩ]
      exact (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin n)))).congr_of_eventuallyEq hev
  have hF_int_cs : HasCompactSupport F_int := by
    refine HasCompactSupport.of_support_subset_isCompact hψ₀_cs ?_
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · by_contra hnot
      exact hx (by simp [hF_int_eq x hxΩ, image_eq_zero_of_notMem_tsupport hnot])
    · exact (hx (by simp [F_int, hxΩ])).elim
  have h0_vol : ∫ x in Ω, MeasureTheory.fderivDivergence (fun y ↦ ψ₀ y • F y) x = 0 := by
    have heq_on : EqOn (MeasureTheory.fderivDivergence (fun y ↦ ψ₀ y • F y))
      (MeasureTheory.fderivDivergence F_int) Ω := fun x hx ↦ by
      have hev : (fun y ↦ ψ₀ y • F y) =ᶠ[𝓝 x] F_int := by
        filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy; exact (hF_int_eq y hy).symm
      rw [fderivDivergence_congr_eventuallyEq hev]
    rw [setIntegral_congr_fun hΩ.isOpen.measurableSet heq_on]
    have hzero_out : ∀ x ∉ Ω, MeasureTheory.fderivDivergence F_int x = 0 := fun x hx ↦ by
      have hnot : x ∉ tsupport ψ₀ := fun hm ↦ hx (hψ₀_supp hm)
      have hev : F_int =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport ψ₀).isOpen_compl.mem_nhds hnot] with y hy
        have hψ0 : ψ₀ y = 0 := image_eq_zero_of_notMem_tsupport hy
        by_cases hyΩ : y ∈ Ω
        · simp [hF_int_eq y hyΩ, hψ0]
        · simp [F_int, hyΩ]
      rw [fderivDivergence_congr_eventuallyEq hev,
        show (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = fun _ ↦ 0 from rfl,
        MeasureTheory.fderivDivergence_const]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
    exact (ContDiff.integral_fderivDivergence_eq_zero_of_hasCompactSupport hF_int_cd hF_int_cs).2
  have h0_surf : ∫ x, ⟪ψ₀ x • F x, TauCeti.PDE.c1OutwardNormal hn Ω x⟫_ℝ
      ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) = 0 := by
    refine integral_eq_zero_of_ae ?_
    rw [Filter.EventuallyEq, TauCeti.PDE.euclideanSurfaceMeasure_def,
      ae_restrict_iff' isClosed_frontier.measurableSet]
    exact Eventually.of_forall fun x hxfr ↦ by
      have hxnot : x ∉ tsupport ψ₀ := fun hm ↦ hxfr.2 (hΩ.isOpen.interior_eq.symm ▸ hψ₀_supp hm)
      simp [image_eq_zero_of_notMem_tsupport hxnot]
  have hi_gg : ∀ i : Fin m,
      ∫ x in Ω, MeasureTheory.fderivDivergence (fun y ↦ ψ i y • F y) x =
        ∫ x, ⟪ψ i x • F x, TauCeti.PDE.c1OutwardNormal hn Ω x⟫_ℝ
          ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) := fun i ↦ by
    obtain ⟨hr₀, hM, _hr₁, hr₁_le, hy'_ball, h0, hcd, hgrad_bd, hlip, hmatch⟩ := hcharts i
    obtain ⟨hψ_cd, hψ_cs, hψ_supp⟩ := hψ_spec i
    exact gaussGreen_local_chart_ckHolder hΩ hr₀ hM hr₁_le hy'_ball h0 hcd hgrad_bd hlip
      hmatch hF_cont hF_cd hdiv_bd hψ_cd hψ_cs hψ_supp
  have hvol_int : ∀ χ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      IntegrableOn (MeasureTheory.fderivDivergence (fun y ↦ χ y • F y)) Ω volume :=
        fun χ hχ_cd hχ_cs ↦ by
    obtain ⟨C_F, hCF⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn hF_cont
    obtain ⟨C_χ, hCχ⟩ := hχ_cs.exists_bound_of_continuous hχ_cd.continuous
    obtain ⟨C_dχ, hCdχ⟩ := (hχ_cs.fderiv ℝ).exists_bound_of_continuous
      (hχ_cd.continuous_fderiv (by simp))
    refine IntegrableOn.of_bound hΩ.volume_lt_top
      ((((hχ_cd.of_le (by simp)).contDiffOn.smul hF_cd).continuousOn_fderivDivergence
        hΩ.isOpen).aestronglyMeasurable
        hΩ.isOpen.measurableSet)
      (max C_dχ 0 * max C_F 0 + max C_χ 0 * max B 0) ?_
    rw [ae_restrict_iff' hΩ.isOpen.measurableSet]
    exact Eventually.of_forall fun x hx ↦ by
      have hF_diff : DifferentiableAt ℝ F x :=
        (hF_cd.differentiableOn one_ne_zero).differentiableAt (hΩ.isOpen.mem_nhds hx)
      have hχ_diff : DifferentiableAt ℝ χ x := (hχ_cd.differentiable (by simp)) x
      rw [MeasureTheory.fderivDivergence_smul hχ_diff hF_diff, Real.norm_eq_abs]
      have hgrad_bd : ‖gradient χ x‖ ≤ max C_dχ 0 := by
        rw [gradient, (InnerProductSpace.toDual ℝ _).symm.norm_map]
        exact (hCdχ x).trans (le_max_left _ _)
      have hχx_bd : |χ x| ≤ max C_χ 0 :=
        (Real.norm_eq_abs _ ▸ hCχ x).trans (le_max_left _ _)
      exact (abs_add_le _ _).trans (add_le_add
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul hgrad_bd
          ((hCF x (subset_closure hx)).trans (le_max_left _ _)) (norm_nonneg _)
          (le_max_right _ _)))
        (by
          rw [abs_mul]
          exact mul_le_mul hχx_bd ((hdiv_bd x hx).trans (le_max_left _ _)) (abs_nonneg _)
            (le_max_right _ _)))
  have hsurf_int : ∀ χ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ χ →
      Integrable (fun x ↦ ⟪χ x • F x, TauCeti.PDE.c1OutwardNormal hn Ω x⟫_ℝ)
        (TauCeti.PDE.euclideanSurfaceMeasure Ω) := fun χ hχ_cd ↦ by
    have hcont : ContinuousOn (fun x ↦ ⟪χ x • F x, TauCeti.PDE.c1OutwardNormal hn Ω x⟫_ℝ)
        (frontier Ω) :=
      ((hχ_cd.continuous.continuousOn.smul (hF_cont.mono frontier_subset_closure)).inner
        (TauCeti.PDE.continuousOn_c1OutwardNormal hC1))
    have hfr_cpt : IsCompact (frontier Ω) :=
      hΩ.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
    obtain ⟨M_s, hMs⟩ := hfr_cpt.exists_bound_of_continuousOn hcont
    refine Integrable.of_bound ?_ M_s ?_
    · rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
      exact hcont.aestronglyMeasurable isClosed_frontier.measurableSet
    · rw [TauCeti.PDE.euclideanSurfaceMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
      exact Eventually.of_forall fun x hx ↦ hMs x hx
  have hvol_sum : ∫ x in Ω, MeasureTheory.fderivDivergence F x =
      (∫ x in Ω, MeasureTheory.fderivDivergence (fun y ↦ ψ₀ y • F y) x) +
        ∑ i : Fin m, ∫ x in Ω, MeasureTheory.fderivDivergence (fun y ↦ ψ i y • F y) x := by
    have hpt : EqOn (MeasureTheory.fderivDivergence F)
      (fun x ↦ MeasureTheory.fderivDivergence (fun y ↦ ψ₀ y • F y) x +
        ∑ i : Fin m, MeasureTheory.fderivDivergence (fun y ↦ ψ i y • F y) x) Ω := by
      intro x hx
      have hev : F =ᶠ[𝓝 x] fun y ↦ ψ₀ y • F y + ∑ i : Fin m, ψ i y • F y := by
        filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
        simp only [← Finset.sum_smul, ← add_smul, hsum y (subset_closure hy), one_smul]
      have hF_diff : DifferentiableAt ℝ F x :=
        (hF_cd.differentiableOn one_ne_zero).differentiableAt (hΩ.isOpen.mem_nhds hx)
      have hψ₀_diff : DifferentiableAt ℝ (fun y ↦ ψ₀ y • F y) x :=
        ((hψ₀_cd.differentiable (by simp)) x).smul hF_diff
      have hψi_diff : ∀ i ∈ Finset.univ, DifferentiableAt ℝ (fun y ↦ ψ i y • F y) x :=
        fun i _ ↦ (((hψ_spec i).1.differentiable (by simp)) x).smul hF_diff
      rw [fderivDivergence_congr_eventuallyEq hev,
        MeasureTheory.fderivDivergence_add hψ₀_diff (DifferentiableAt.fun_sum hψi_diff),
          fderivDivergence_sum _ hψi_diff]
    rw [setIntegral_congr_fun hΩ.isOpen.measurableSet hpt,
      integral_add (hvol_int ψ₀ hψ₀_cd hψ₀_cs)
        (integrable_finsetSum _ fun i _ ↦ hvol_int (ψ i) (hψ_spec i).1 (hψ_spec i).2.1),
      integral_finsetSum _ fun i _ ↦ hvol_int (ψ i) (hψ_spec i).1 (hψ_spec i).2.1]
  have hsurf_sum : (∫ x, ⟪F x, TauCeti.PDE.c1OutwardNormal hn Ω x⟫_ℝ
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)) =
      (∫ x, ⟪ψ₀ x • F x, TauCeti.PDE.c1OutwardNormal hn Ω x⟫_ℝ
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)) +
      ∑ i : Fin m, ∫ x, ⟪ψ i x • F x, TauCeti.PDE.c1OutwardNormal hn Ω x⟫_ℝ
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
    rw [← integral_finsetSum _ fun i _ ↦ hsurf_int (ψ i) (hψ_spec i).1,
      ← integral_add (hsurf_int ψ₀ hψ₀_cd)
        (integrable_finsetSum _ fun i _ ↦ hsurf_int (ψ i) (hψ_spec i).1)]
    refine integral_congr_ae ?_
    rw [Filter.EventuallyEq, TauCeti.PDE.euclideanSurfaceMeasure_def,
      ae_restrict_iff' isClosed_frontier.measurableSet]
    exact Eventually.of_forall fun x hxfr ↦ by
      simp only [← sum_inner, ← inner_add_left, ← Finset.sum_smul, ← add_smul,
        hsum x (frontier_subset_closure hxfr), one_smul]
  refine ⟨hInt_vol, hInt_surf, ?_⟩
  rw [hvol_sum, hsurf_sum, h0_vol, h0_surf, zero_add, zero_add]
  exact Finset.sum_congr rfl fun i _ ↦ hi_gg i

end CkHolderGaussGreen

section GreenFirstIdentityAndWitness

/-- **Polarized Interior Green's First Identity on `C^{1,α}` Domains** (Folland, *Introduction to
Partial Differential Equations*, 2nd ed., Princeton Univ. Press, 1995, Ch. 2; Gilbarg and
Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer, 1983, Ch. 2):
`∫_Ω ⟪∇u, ∇v⟫ = ∫_{∂Ω} v (ν_Ω · ∇u) dσ` for `u, v ∈ C^{1,α}_{harm}(\overline{Ω})` (`n ≥ 2`). -/
theorem greenFirstIdentity_interior {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (u v : HolderPotential.HarmonicClosureC1Holder α Ω) :
    (∫ x in Ω, @dite ℝ (x ∈ Ω) (Classical.propDecidable (x ∈ Ω))
      (fun hx ↦ ⟪InnerProductSpace.toDualSymmL (u.gradHolder ⟨x, subset_closure hx⟩),
         InnerProductSpace.toDualSymmL (v.gradHolder ⟨x, subset_closure hx⟩)⟫_ℝ)
      (fun _ ↦ 0)) =
      ∫ x, HolderPotential.extFrontierFun Ω (fun w ↦ v ⟨w.1, frontier_subset_closure w.2⟩) x *
        HolderPotential.extFrontierFun Ω
          (fun w ↦ HolderPotential.HarmonicClosureC1Holder.normalDerivCLM hΩ u w) x
      ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim
  let gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦
    by classical exact if hx : x ∈ closure Ω then
      InnerProductSpace.toDualSymmL (u.gradHolder ⟨x, hx⟩) else 0
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦
    v.toClosureC1Holder.extZero x • gradU x
  have hgradU_eq : ∀ x (hx : x ∈ closure Ω),
      gradU x = InnerProductSpace.toDualSymmL (u.gradHolder ⟨x, hx⟩) := fun x hx ↦ by
    dsimp only [gradU]; classical exact dite_eq_left hx
  have hF_eq_cl : ∀ x (hx : x ∈ closure Ω),
      F x = v ⟨x, hx⟩ • InnerProductSpace.toDualSymmL (u.gradHolder ⟨x, hx⟩) := fun x hx ↦ by
    dsimp only [F]
    rw [v.toClosureC1Holder.extZero_of_mem hx,
      HolderPotential.HarmonicClosureC1Holder.toClosureC1Holder_apply, hgradU_eq x hx]
  have hF_cont : ContinuousOn F (closure Ω) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hrestrict : (closure Ω).domRestrict F =
        fun z : closure Ω ↦ v z • InnerProductSpace.toDualSymmL (u.gradHolder z) := by
      funext z
      exact hF_eq_cl z.1 z.2
    rw [hrestrict]
    refine Continuous.smul (M := ℝ) ?_
      (InnerProductSpace.toDualSymmL.continuous.comp u.gradHolder.continuous)
    exact v.toClosureC1Holder.valHolder.continuous.congr fun z ↦ by
      rw [v.toClosureC1Holder.valHolder_apply,
        HolderPotential.HarmonicClosureC1Holder.toClosureC1Holder_apply]
  have hu_har : HarmonicOnNhd u.toClosureC1Holder.extZero Ω := by
    have h := u.harmonicOnNhd_extZero
    rwa [hΩ.isOpen.interior_eq] at h
  have hv_har : HarmonicOnNhd v.toClosureC1Holder.extZero Ω := by
    have h := v.harmonicOnNhd_extZero
    rwa [hΩ.isOpen.interior_eq] at h
  have hu_cd2 : ContDiffOn ℝ 2 u.toClosureC1Holder.extZero Ω := hu_har.contDiffOn
  have hv_cd2 : ContDiffOn ℝ 2 v.toClosureC1Holder.extZero Ω := hv_har.contDiffOn
  have hgradU_ev : ∀ x ∈ Ω, gradU =ᶠ[𝓝 x] gradient u.toClosureC1Holder.extZero := fun x hx ↦ by
    filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
    have hfd : HasFDerivAt u.toClosureC1Holder.extZero
        (u.gradHolder ⟨y, subset_closure hy⟩) y := by
      rw [u.gradHolder_eq]
      exact u.toClosureC1Holder.hasFDerivAt_extZero (hΩ.isOpen.interior_eq.symm ▸ hy)
    rw [hgradU_eq y (subset_closure hy), gradient, hfd.fderiv, InnerProductSpace.toDualSymmL_apply]
  have hgradU_cd : ContDiffOn ℝ 1 gradU Ω := fun x hx ↦ by
    have hu_at : ContDiffAt ℝ 2 u.toClosureC1Holder.extZero x :=
      hu_cd2.contDiffAt (hΩ.isOpen.mem_nhds hx)
    have hfd_at : ContDiffAt ℝ 1 (fderiv ℝ u.toClosureC1Holder.extZero) x :=
      hu_at.fderiv_right (m := 1) (by norm_num)
    have hgrad_at : ContDiffAt ℝ 1 (gradient u.toClosureC1Holder.extZero) x := by
      have hcomp := InnerProductSpace.toDualSymmL.contDiff.contDiffAt.comp x hfd_at
      refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
      simp [gradient, InnerProductSpace.toDualSymmL_apply]
    exact (hgrad_at.congr_of_eventuallyEq (hgradU_ev x hx)).contDiffWithinAt
  have hF_cd : ContDiffOn ℝ 1 F Ω := (hv_cd2.of_le (by norm_num)).smul hgradU_cd
  have hdiv_eq : ∀ x (hx : x ∈ Ω), MeasureTheory.fderivDivergence F x =
      ⟪InnerProductSpace.toDualSymmL (u.gradHolder ⟨x, subset_closure hx⟩),
        InnerProductSpace.toDualSymmL (v.gradHolder ⟨x, subset_closure hx⟩)⟫_ℝ := fun x hx ↦ by
    have hv_diff : DifferentiableAt ℝ v.toClosureC1Holder.extZero x :=
      ((hv_cd2.of_le (by norm_num)).differentiableOn one_ne_zero).differentiableAt
        (hΩ.isOpen.mem_nhds hx)
    have hgradU_diff : DifferentiableAt ℝ gradU x :=
      (hgradU_cd.differentiableOn one_ne_zero).differentiableAt (hΩ.isOpen.mem_nhds hx)
    have hdiv0 : MeasureTheory.fderivDivergence gradU x = 0 := by
      have h1 : MeasureTheory.fderivDivergence gradU x =
        MeasureTheory.fderivDivergence (gradient u.toClosureC1Holder.extZero) x := by
        exact fderivDivergence_congr_eventuallyEq (hgradU_ev x hx)
      rw [h1, ← MeasureTheory.laplacian_eq_fderivDivergence_gradient
        (hu_cd2.contDiffAt (hΩ.isOpen.mem_nhds hx))]
      exact u.laplacian_eq_zero (fun y hy ↦ by
        rw [u.toClosureC1Holder.extZero_of_mem (subset_closure (interior_subset hy)),
          HolderPotential.HarmonicClosureC1Holder.toClosureC1Holder_apply])
        (hΩ.isOpen.interior_eq.symm ▸ hx)
    have hgv_eq : gradient v.toClosureC1Holder.extZero x =
        InnerProductSpace.toDualSymmL (v.gradHolder ⟨x, subset_closure hx⟩) := by
      have hfd : HasFDerivAt v.toClosureC1Holder.extZero
          (v.gradHolder ⟨x, subset_closure hx⟩) x := by
        rw [v.gradHolder_eq]
        exact v.toClosureC1Holder.hasFDerivAt_extZero (hΩ.isOpen.interior_eq.symm ▸ hx)
      rw [gradient, hfd.fderiv, InnerProductSpace.toDualSymmL_apply]
    change MeasureTheory.fderivDivergence (fun y ↦ v.toClosureC1Holder.extZero y • gradU y) x = _
    rw [MeasureTheory.fderivDivergence_smul hv_diff hgradU_diff, hdiv0, mul_zero, add_zero, hgv_eq,
      hgradU_eq x (subset_closure hx), real_inner_comm]
  have hdiv_bd : ∃ B : ℝ, ∀ x ∈ Ω, |MeasureTheory.fderivDivergence F x| ≤ B := by
    have : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hΩ.isBounded.isCompact_closure
    obtain ⟨Cu, hCu⟩ := (isCompact_univ (X := closure Ω)).exists_bound_of_continuousOn
      u.gradHolder.continuous.continuousOn
    obtain ⟨Cv, hCv⟩ := (isCompact_univ (X := closure Ω)).exists_bound_of_continuousOn
      v.gradHolder.continuous.continuousOn
    refine ⟨max Cu 0 * max Cv 0, fun x hx ↦ ?_⟩
    rw [hdiv_eq x hx]
    have hu_bd : ‖InnerProductSpace.toDualSymmL (u.gradHolder ⟨x, subset_closure hx⟩)‖ ≤
        max Cu 0 := by
      rw [InnerProductSpace.toDualSymmL_apply, LinearIsometryEquiv.norm_map]
      exact (hCu _ (mem_univ _)).trans (le_max_left _ _)
    have hv_bd : ‖InnerProductSpace.toDualSymmL (v.gradHolder ⟨x, subset_closure hx⟩)‖ ≤
        max Cv 0 := by
      rw [InnerProductSpace.toDualSymmL_apply, LinearIsometryEquiv.norm_map]
      exact (hCv _ (mem_univ _)).trans (le_max_left _ _)
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hu_bd hv_bd (norm_nonneg _) (le_max_right _ _))
  obtain ⟨B, hB⟩ := hdiv_bd
  obtain ⟨_, _, hgg⟩ := gaussGreen_ckHolder hΩ hF_cont hF_cd hB
  have hLHS : (∫ x in Ω, @dite ℝ (x ∈ Ω) (Classical.propDecidable (x ∈ Ω))
      (fun hx ↦ ⟪InnerProductSpace.toDualSymmL (u.gradHolder ⟨x, subset_closure hx⟩),
         InnerProductSpace.toDualSymmL (v.gradHolder ⟨x, subset_closure hx⟩)⟫_ℝ)
      (fun _ ↦ 0)) = ∫ x in Ω, MeasureTheory.fderivDivergence F x := by
    refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ ?_
    rw [dite_eq_left hx, hdiv_eq x hx]
  have hRHS : (∫ x, ⟪F x, TauCeti.PDE.c1OutwardNormal hn Ω x⟫_ℝ
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)) =
      ∫ x, HolderPotential.extFrontierFun Ω (fun w ↦ v ⟨w.1, frontier_subset_closure w.2⟩) x *
        HolderPotential.extFrontierFun Ω
          (fun w ↦ HolderPotential.HarmonicClosureC1Holder.normalDerivCLM hΩ u w) x
      ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
    refine integral_congr_ae ?_
    rw [Filter.EventuallyEq, TauCeti.PDE.euclideanSurfaceMeasure_def,
      ae_restrict_iff' isClosed_frontier.measurableSet]
    refine Eventually.of_forall fun x hxfr ↦ ?_
    rw [HolderPotential.extFrontierFun_of_mem _ hxfr,
      HolderPotential.extFrontierFun_of_mem _ hxfr,
      hF_eq_cl x (frontier_subset_closure hxfr), real_inner_smul_left,
      HolderPotential.HarmonicClosureC1Holder.normalDerivCLM_apply,
      InnerProductSpace.toDualSymmL_apply, InnerProductSpace.toDual_symm_apply]
  rw [hLHS, hgg, hRHS]

/- Non-degenerate witness for `greenFirstIdentity_interior` on the three-dimensional unit ball
`B = ball 0 1 ⊆ ℝ³` using the harmonic coordinate function `u(x) = x₀`, with `u ≠ 0` and
strictly positive Dirichlet integral `∫_B ‖∇u‖² = volume.real B > 0`. -/
example {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) :
    let B : Set (EuclideanSpace ℝ (Fin 3)) := ball 0 1
    ∃ (hB : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) B)
      (u : HolderPotential.HarmonicClosureC1Holder α B),
      u ≠ 0 ∧
      0 < (∫ x in B, @dite ℝ (x ∈ B) (Classical.propDecidable (x ∈ B))
        (fun hx ↦ ⟪InnerProductSpace.toDualSymmL (u.gradHolder ⟨x, subset_closure hx⟩),
           InnerProductSpace.toDualSymmL (u.gradHolder ⟨x, subset_closure hx⟩)⟫_ℝ)
        (fun _ ↦ 0)) ∧
      (∫ x in B, @dite ℝ (x ∈ B) (Classical.propDecidable (x ∈ B))
        (fun hx ↦ ⟪InnerProductSpace.toDualSymmL (u.gradHolder ⟨x, subset_closure hx⟩),
           InnerProductSpace.toDualSymmL (u.gradHolder ⟨x, subset_closure hx⟩)⟫_ℝ)
        (fun _ ↦ 0)) =
      ∫ x, HolderPotential.extFrontierFun B (fun w ↦ u ⟨w.1, frontier_subset_closure w.2⟩) x *
        HolderPotential.extFrontierFun B
          (fun w ↦ HolderPotential.HarmonicClosureC1Holder.normalDerivCLM hB u w) x
      ∂(TauCeti.PDE.euclideanSurfaceMeasure B) := by
  intro B
  have hB : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) B :=
    TauCeti.PDE.isBoundedCkHolderDomain_ball (by omega) le_rfl α.coe_nonneg hα one_pos 0
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  obtain ⟨u, hu⟩ :=
    HolderPotential.HarmonicClosureC1Holder.exists_nontrivial_harmonicClosureC1Holder_ball hα L
  refine ⟨hB, u, ?_, ?_, greenFirstIdentity_interior hB u u⟩
  · intro hu0
    let p : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 / 2 : ℝ)
    have hp_mem : p ∈ closure B := subset_closure (by
      rw [mem_ball_zero_iff, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      norm_num)
    have hval := hu ⟨p, hp_mem⟩
    rw [hu0, HolderPotential.HarmonicClosureC1Holder.zero_apply] at hval
    have hL : L p = (1 / 2 : ℝ) := by simp [L, p]
    linarith
  · have hB_open : IsOpen B := isOpen_ball
    have hgrad_pt : ∀ x (hx : x ∈ B),
        ⟪InnerProductSpace.toDualSymmL (u.gradHolder ⟨x, subset_closure hx⟩),
          InnerProductSpace.toDualSymmL (u.gradHolder ⟨x, subset_closure hx⟩)⟫_ℝ = 1 := by
      intro x hx
      have hev : u.toClosureC1Holder.extZero =ᶠ[𝓝 x] L := by
        filter_upwards [hB_open.mem_nhds hx] with y hy
        rw [u.toClosureC1Holder.extZero_of_mem (subset_closure hy),
          HolderPotential.HarmonicClosureC1Holder.toClosureC1Holder_apply]
        exact hu ⟨y, subset_closure hy⟩
      have hfd1 : HasFDerivAt u.toClosureC1Holder.extZero
          (u.gradHolder ⟨x, subset_closure hx⟩) x := by
        rw [u.gradHolder_eq]
        exact u.toClosureC1Holder.hasFDerivAt_extZero (hB_open.interior_eq.symm ▸ hx)
      have hfd2 : HasFDerivAt u.toClosureC1Holder.extZero L x :=
        L.hasFDerivAt.congr_of_eventuallyEq hev
      rw [hfd1.unique hfd2, InnerProductSpace.toDualSymmL_apply, real_inner_self_eq_norm_sq]
      have hL_norm : ‖L‖ = 1 := by
        refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_) ?_
        · rw [one_mul]; exact PiLp.norm_apply_le v 0
        · have h1 := ContinuousLinearMap.le_opNorm L (EuclideanSpace.single (0 : Fin 3) 1)
          have hL_eval : L (EuclideanSpace.single (0 : Fin 3) 1) = 1 := by simp [L]
          rw [hL_eval, norm_one, PiLp.norm_single, norm_one, mul_one] at h1
          exact h1
      rw [LinearIsometryEquiv.norm_map, hL_norm, one_pow]
    have hint_eq : (∫ x in B, @dite ℝ (x ∈ B) (Classical.propDecidable (x ∈ B))
        (fun hx ↦ ⟪InnerProductSpace.toDualSymmL (u.gradHolder ⟨x, subset_closure hx⟩),
           InnerProductSpace.toDualSymmL (u.gradHolder ⟨x, subset_closure hx⟩)⟫_ℝ)
        (fun _ ↦ 0)) = volume.real B := by
      calc (∫ x in B, @dite ℝ (x ∈ B) (Classical.propDecidable (x ∈ B))
          (fun hx ↦ ⟪InnerProductSpace.toDualSymmL (u.gradHolder ⟨x, subset_closure hx⟩),
             InnerProductSpace.toDualSymmL (u.gradHolder ⟨x, subset_closure hx⟩)⟫_ℝ)
          (fun _ ↦ 0))
        = ∫ _x in B, (1 : ℝ) := setIntegral_congr_fun hB_open.measurableSet fun x hx ↦ by
            rw [dite_eq_left hx]; exact hgrad_pt x hx
        _ = volume.real B := by simp
    rw [hint_eq]
    exact ENNReal.toReal_pos
      (hB_open.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩).ne'
      (isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := 1)).measure_lt_top.ne

end GreenFirstIdentityAndWitness

end PaperLib.Analysis.PDE.SchauderLayerFoundation

end
