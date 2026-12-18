/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSpaces
public import PaperLib.Analysis.ParabolicEllipticSchauder.UnitBallWitness

import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannApprox
import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannEnergy
import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSchauderProof.InteriorSmoothing
import PaperLib.Analysis.Calculus.FullSpaceDivergence
import PaperLib.Analysis.ParabolicEllipticSchauder.ParabolicStepping
import PaperLib.Analysis.PDE.SchauderLayerFoundation.ChartGeometry
import PaperLib.Analysis.PDE.SchauderLayerFoundation.CkHolderGreen
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Bridging Bounded `C^{2,\theta}` Domains to Smooth Parabolic Neumann Schauder Theory

This module bridges the geometric `TauCeti.PDE.IsBoundedCkHolderDomain 2 θ Ω` predicate to the
analytic `MeasureTheory.GaussGreenBundle` and `TauCeti.PDE.IsSmoothNeumannDomain` interfaces under
standard Lean axioms.

## Main definitions

* `PaperLib.Analysis.PDE.SchauderLayerFoundation.ckHolderGaussGreenBundle`:
  canonical `GaussGreenBundle n`
  equipping a bounded `C^{2,\theta}` domain `Ω ⊆ ℝⁿ` (`n ≥ 2`) with Lebesgue volume, Euclidean
  surface measure `TauCeti.PDE.euclideanSurfaceMeasure Ω`, and canonical outward unit normal
  `TauCeti.PDE.c1OutwardNormal`.

## Main results

* `PaperLib.Analysis.PDE.SchauderLayerFoundation.hasCkHolderBoundary_one_of_two` and
  `PaperLib.Analysis.PDE.SchauderLayerFoundation.isBoundedCkHolderDomain_one_of_two`:
  regularity monotonicity
  from `C^{2,\theta}` to `C^{1,\theta}` boundaries and bounded domains.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation`
  `isGaussGreenBoundaryDomain_ckHolderGaussGreenBundle` and
  `PaperLib.Analysis.PDE.SchauderLayerFoundation.isSmoothNeumannDomain_ckHolderGaussGreenBundle`:
  verification of
  `MeasureTheory.IsGaussGreenBoundaryDomain`
  (via `PaperLib.Analysis.PDE.SchauderLayerFoundation.gaussGreen_ckHolder`) and
  `TauCeti.PDE.IsSmoothNeumannDomain θ`.
* Lifted linear parabolic Neumann Schauder regularity, existence-uniqueness, Lipschitz stability,
  interior smoothing, and Neumann-compatible initial-data approximation theorems on bounded
  `C^{2,\theta}` domains
  (`PaperLib.Analysis.PDE.SchauderLayerFoundation.parabolic_neumann_schauder_ckHolder`,
  `PaperLib.Analysis.PDE.SchauderLayerFoundation.parabolic_neumann_existsUnique_ckHolder`,
  `PaperLib.Analysis.PDE.SchauderLayerFoundation.parabolic_neumann_lipschitz_stability_ckHolder`,
  `PaperLib.Analysis.PDE.SchauderLayerFoundation.parabolic_neumann_interior_smoothing_ckHolder`,
  `PaperLib.Analysis.PDE.SchauderLayerFoundation.neumann_compatible_holder_approximation_ckHolder`).

## References

* O. A. Ladyženskaja, V. A. Solonnikov, and N. N. Ural'ceva, *Linear and Quasilinear Equations
  of Parabolic Type*, Amer. Math. Soc., Providence, RI, 1968.
* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.SchauderLayerFoundation

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open TauCeti ParabolicSpaceTime
open scoped BigOperators ContDiff ENNReal Gradient NNReal RealInnerProductSpace

section RegularityMonotonicity

private lemma inter_subset_eq_of_eq {α : Type*} {A B B' : Set α} {P : α → Prop}
    (hsub : B' ⊆ B) (h : A ∩ B = {y | y ∈ B ∧ P y}) :
    A ∩ B' = {y | y ∈ B' ∧ P y} := by
  ext y
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨ha, hb'⟩ ↦ ⟨hb', ?_⟩, fun ⟨hb', hp⟩ ↦ ⟨?_, hb'⟩⟩
  · have hm : y ∈ A ∩ B := ⟨ha, hsub hb'⟩
    rw [h, Set.mem_ofPred_eq] at hm
    exact hm.2
  · have hm : y ∈ {w | w ∈ B ∧ P w} := ⟨hsub hb', hp⟩
    rw [← h, Set.mem_inter_iff] at hm
    exact hm.1

/-- Regularity monotonicity for uniform boundary charts: every `C^{2,\theta}` boundary with
parameters `(r₀, M)` is a `C^{1,\theta}` boundary with parameters `(r₀ / 2, 2 * M)` (shrinking the
chart cylinder radius to `r₀ / 2` ensures `boundaryCylinder n (r₀ / 2) (2 * M) ⊆
boundaryCylinder n r₀ M`, matching `TauCeti.PDE.hasCkHolderBoundary_mono_exponent`). -/
theorem hasCkHolderBoundary_one_of_two {n : ℕ} {θ r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hck : MeasureTheory.HasCkHolderBoundary 2 θ r₀ M Ω) :
    MeasureTheory.HasCkHolderBoundary 1 θ (r₀ / 2) (2 * M) Ω := by
  rcases MeasureTheory.hasCkHolderBoundary_iff.mp hck with
    ⟨hn, _, hθ₀, hθ₁, hr₀, hM, hopen, hcharts⟩
  have hcyl_sub : MeasureTheory.boundaryCylinder n (r₀ / 2) (2 * M) ⊆
      MeasureTheory.boundaryCylinder n r₀ M := by
    intro y hy
    rw [MeasureTheory.mem_boundaryCylinder] at hy ⊢
    exact ⟨hy.1.trans (half_lt_self hr₀), hy.2.trans (by nlinarith)⟩
  refine MeasureTheory.hasCkHolderBoundary_iff.mpr
    ⟨hn, le_rfl, hθ₀, hθ₁, half_pos hr₀, by positivity, hopen, fun z hz ↦ ?_⟩
  obtain ⟨C, hcent, h0, hcd, hbd, _, hmatch⟩ := hcharts z hz
  refine ⟨C, hcent, h0, hcd.of_le (by norm_num),
    fun m hm x ↦ (hbd m (hm.trans (by norm_num)) x).trans (by linarith), fun _ a b ↦ ?_, ?_⟩
  · rcases le_or_gt ‖a - b‖ 1 with hle | hgt
    · rcases eq_or_lt_of_le (norm_nonneg (a - b)) with hzero | hpos
      · have hab : a = b := sub_eq_zero.mp (norm_eq_zero.mp hzero.symm)
        subst hab
        rw [sub_self, norm_zero]
        exact mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)
      · have hfd_diff : Differentiable ℝ (fderiv ℝ C.profile) :=
          (hcd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
        have hfd_bd : ∀ x : EuclideanSpace ℝ (Fin (n - 1)),
            ‖fderiv ℝ (fderiv ℝ C.profile) x‖ ≤ M := fun x ↦ by
          rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
          exact hbd 2 le_rfl x
        have hmvt : ‖fderiv ℝ C.profile a - fderiv ℝ C.profile b‖ ≤ M * ‖a - b‖ := by
          simpa only [Real.norm_eq_abs] using
            convex_univ.norm_image_sub_le_of_norm_fderiv_le
              (fun x _ ↦ hfd_diff x) (fun x _ ↦ hfd_bd x) (mem_univ b) (mem_univ a)
        have hit_le : ‖iteratedFDeriv ℝ 1 C.profile a - iteratedFDeriv ℝ 1 C.profile b‖ ≤
            ‖fderiv ℝ C.profile a - fderiv ℝ C.profile b‖ := by
          refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_
          have hv : ‖(iteratedFDeriv ℝ 1 C.profile a - iteratedFDeriv ℝ 1 C.profile b) v‖ =
              ‖(fderiv ℝ C.profile a - fderiv ℝ C.profile b) (v 0)‖ := by
            simp [iteratedFDeriv_one_apply]
          rw [hv]
          simpa using (fderiv ℝ C.profile a - fderiv ℝ C.profile b).le_opNorm (v 0)
        have hrpow : ‖a - b‖ ≤ ‖a - b‖ ^ θ := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge hpos hle hθ₁
        calc ‖iteratedFDeriv ℝ 1 C.profile a - iteratedFDeriv ℝ 1 C.profile b‖
          _ ≤ ‖fderiv ℝ C.profile a - fderiv ℝ C.profile b‖ := hit_le
          _ ≤ M * ‖a - b‖ := hmvt
          _ ≤ M * ‖a - b‖ ^ θ := mul_le_mul_of_nonneg_left hrpow hM.le
          _ ≤ (2 * M) * ‖a - b‖ ^ θ :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)
    · calc ‖iteratedFDeriv ℝ 1 C.profile a - iteratedFDeriv ℝ 1 C.profile b‖
        _ ≤ ‖iteratedFDeriv ℝ 1 C.profile a‖ + ‖iteratedFDeriv ℝ 1 C.profile b‖ :=
            norm_sub_le _ _
        _ ≤ M + M := add_le_add (hbd 1 (by norm_num) a) (hbd 1 (by norm_num) b)
        _ = (2 * M) * 1 := by ring
        _ ≤ (2 * M) * ‖a - b‖ ^ θ :=
            mul_le_mul_of_nonneg_left (Real.one_le_rpow hgt.le hθ₀) (by positivity)
  · obtain ⟨h1, h2⟩ := MeasureTheory.BoundaryGraphChart.matchesCylinder_iff.mp hmatch
    rw [MeasureTheory.BoundaryGraphChart.matchesCylinder_iff]
    exact ⟨inter_subset_eq_of_eq hcyl_sub h1, inter_subset_eq_of_eq hcyl_sub h2⟩

/-- Every bounded `C^{2,\theta}` domain in `ℝⁿ` is a bounded `C^{1,\theta}` domain. -/
theorem isBoundedCkHolderDomain_one_of_two {n : ℕ} {θ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 2 θ Ω) :
    TauCeti.PDE.IsBoundedCkHolderDomain 1 θ Ω := by
  obtain ⟨hd, hbdd, hne, r₀, M, hck⟩ := TauCeti.PDE.isBoundedCkHolderDomain_iff.mp hΩ
  exact TauCeti.PDE.isBoundedCkHolderDomain_iff.mpr
    ⟨hd, hbdd, hne, r₀ / 2, 2 * M, hasCkHolderBoundary_one_of_two hck⟩

end RegularityMonotonicity

section GaussGreenAndNeumannBridge

/-- Canonical `MeasureTheory.GaussGreenBundle` attached to a bounded `C^{2,\theta}` domain
`Ω ⊆ ℝⁿ` (`n ≥ 2`), equipping `Ω` with Lebesgue volume, `TauCeti.PDE.euclideanSurfaceMeasure Ω`,
and the chart-independent outward unit normal `TauCeti.PDE.c1OutwardNormal`. -/
def ckHolderGaussGreenBundle {n : ℕ} {θ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 2 θ Ω) :
    MeasureTheory.GaussGreenBundle n :=
  ⟨Ω, frontier Ω, volume, TauCeti.PDE.euclideanSurfaceMeasure Ω,
    TauCeti.PDE.c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω⟩

/-- Definitional unfolding of `ckHolderGaussGreenBundle`. -/
theorem ckHolderGaussGreenBundle_def {n : ℕ} {θ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 2 θ Ω) :
    ckHolderGaussGreenBundle hΩ =
      ⟨Ω, frontier Ω, volume, TauCeti.PDE.euclideanSurfaceMeasure Ω,
        TauCeti.PDE.c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω⟩ := by
  rfl

/-- Interior set of `ckHolderGaussGreenBundle hΩ`. -/
@[simp, grind =] theorem ckHolderGaussGreenBundle_interiorSet {n : ℕ} {θ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 2 θ Ω) :
    (ckHolderGaussGreenBundle hΩ).interiorSet = Ω := by rfl

/-- Boundary set of `ckHolderGaussGreenBundle hΩ`. -/
@[simp, grind =] theorem ckHolderGaussGreenBundle_boundarySet {n : ℕ} {θ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 2 θ Ω) :
    (ckHolderGaussGreenBundle hΩ).boundarySet = frontier Ω := by rfl

/-- Interior measure of `ckHolderGaussGreenBundle hΩ`. -/
@[simp, grind =] theorem ckHolderGaussGreenBundle_interiorMeasure {n : ℕ} {θ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 2 θ Ω) :
    (ckHolderGaussGreenBundle hΩ).interiorMeasure = volume := by rfl

/-- Boundary surface measure of `ckHolderGaussGreenBundle hΩ`. -/
@[simp, grind =] theorem ckHolderGaussGreenBundle_boundaryMeasure {n : ℕ} {θ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 2 θ Ω) :
    (ckHolderGaussGreenBundle hΩ).boundaryMeasure = TauCeti.PDE.euclideanSurfaceMeasure Ω := by
  rfl

/-- Outward unit normal field of `ckHolderGaussGreenBundle hΩ`. -/
@[simp, grind =] theorem ckHolderGaussGreenBundle_outwardNormal {n : ℕ} {θ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 2 θ Ω) :
    (ckHolderGaussGreenBundle hΩ).outwardNormal =
      TauCeti.PDE.c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω := by
  rfl

/-- Every bounded `C^{2,\theta}` domain `Ω ⊆ ℝⁿ` (`n ≥ 2`) satisfies
`MeasureTheory.IsGaussGreenBoundaryDomain` with respect to `ckHolderGaussGreenBundle hΩ`. -/
theorem isGaussGreenBoundaryDomain_ckHolderGaussGreenBundle {n : ℕ} {θ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 2 θ Ω) :
    MeasureTheory.IsGaussGreenBoundaryDomain Ω (ckHolderGaussGreenBundle hΩ) := by
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim
  have hΩ1 : TauCeti.PDE.IsBoundedCkHolderDomain 1 θ Ω := isBoundedCkHolderDomain_one_of_two hΩ
  have hθ_nn : 0 ≤ θ := by
    obtain ⟨_, _, _, _, _, hck⟩ := TauCeti.PDE.isBoundedCkHolderDomain_iff.mp hΩ1
    exact (MeasureTheory.hasCkHolderBoundary_iff.mp hck).2.2.1
  let α : ℝ≥0 := ⟨θ, hθ_nn⟩
  have hΩ1α : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω := hΩ1
  have hC1 := HolderPotential.isC1Domain_of_isBoundedCkHolderDomain hΩ1
  have hfin : IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure Ω) :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedCkHolderDomain hΩ1
  have hcompl : TauCeti.PDE.euclideanSurfaceMeasure Ω (frontier Ω)ᶜ = 0 := by
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def,
      Measure.restrict_apply isClosed_frontier.measurableSet.compl, compl_inter_self, measure_empty]
  have hmeas : Measurable (TauCeti.PDE.c1OutwardNormal hn Ω) := by
    classical
    have hpw : TauCeti.PDE.c1OutwardNormal hn Ω =
        (frontier Ω).piecewise (TauCeti.PDE.c1OutwardNormal hn Ω) 0 := by
      funext x
      by_cases hx : x ∈ frontier Ω <;> simp [Set.piecewise, hx]
    rw [hpw]
    exact (TauCeti.PDE.continuousOn_c1OutwardNormal hC1).measurable_piecewise
      continuousOn_const isClosed_frontier.measurableSet
  have hunit : ∀ x ∈ frontier Ω, ‖TauCeti.PDE.c1OutwardNormal hn Ω x‖ = 1 :=
    fun x hx ↦ TauCeti.PDE.norm_c1OutwardNormal hC1 hx
  refine MeasureTheory.isGaussGreenBoundaryDomain_iff.mpr
    ⟨rfl, rfl, rfl, hfin, hcompl, hmeas, hunit, fun F hF ↦ ?_⟩
  have hdiv_cont : ContinuousOn (MeasureTheory.fderivDivergence F) (closure Ω) :=
    (hF.contDiffOn.continuousOn_fderivDivergence isOpen_univ).mono (subset_univ _)
  obtain ⟨B, hB⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn hdiv_cont
  have hdiv_bd : ∀ x ∈ Ω, |MeasureTheory.fderivDivergence F x| ≤ B :=
    fun x hx ↦ hB x (subset_closure hx)
  obtain ⟨hInt_vol, hInt_surf, hgg⟩ :=
    gaussGreen_ckHolder hΩ1α hF.continuous.continuousOn hF.contDiffOn hdiv_bd
  refine ⟨hInt_vol, hInt_surf.integrableOn, ?_⟩
  have hsurf_eq :
      (∫ x in frontier Ω, ⟪F x, (ckHolderGaussGreenBundle hΩ).outwardNormal x⟫_ℝ
          ∂(ckHolderGaussGreenBundle hΩ).boundaryMeasure) =
        ∫ x, ⟪F x, TauCeti.PDE.c1OutwardNormal hn Ω x⟫_ℝ
          ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
    rw [ckHolderGaussGreenBundle_boundaryMeasure, ckHolderGaussGreenBundle_outwardNormal]
    change ∫ x, ⟪F x, TauCeti.PDE.c1OutwardNormal hn Ω x⟫_ℝ
        ∂((TauCeti.PDE.euclideanSurfaceMeasure Ω).restrict (frontier Ω)) = _
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def, Measure.restrict_restrict_of_subset subset_rfl]
  rw [hgg, hsurf_eq]

/-- Every bounded `C^{2,\theta}` domain `Ω ⊆ ℝⁿ` (`n ≥ 2`, `0 < θ < 1`) forms a smooth Neumann
domain `TauCeti.PDE.IsSmoothNeumannDomain θ (ckHolderGaussGreenBundle hΩ)`. -/
theorem isSmoothNeumannDomain_ckHolderGaussGreenBundle {n : ℕ} {θ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 2 θ Ω) :
    TauCeti.PDE.IsSmoothNeumannDomain θ (ckHolderGaussGreenBundle hΩ) := by
  have hC1 := HolderPotential.isC1Domain_of_isBoundedCkHolderDomain hΩ
  refine TauCeti.PDE.isSmoothNeumannDomain_iff.mpr
    ⟨hΩ.two_le_dim, hθ₀, hθ₁, hΩ.nonempty, hΩ.isBounded,
      isGaussGreenBoundaryDomain_ckHolderGaussGreenBundle hΩ,
      TauCeti.PDE.continuousOn_c1OutwardNormal hC1,
      (TauCeti.PDE.isBoundedCkHolderDomain_iff.mp hΩ).2.2.2⟩

end GaussGreenAndNeumannBridge

section LiftedParabolicNeumannSchauder

/-- Lifted parabolic Neumann Schauder existence and a priori estimate on any bounded `C^{2,\theta}`
domain `Ω ⊆ ℝⁿ` (`n ≥ 2`, `0 < δ ≤ θ < 1`, `T > 0`). -/
theorem parabolic_neumann_schauder_ckHolder {n : ℕ} {θ δ T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 2 θ Ω)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hδ₀ : 0 < δ) (hδθ : δ ≤ θ) (hT : 0 < T)
    {b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    {c : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hbc : TauCeti.PDE.IsHolderRegularParabolicCoeffs δ Ω T b c) :
    ∃ C_par : ℝ, 0 ≤ C_par ∧
      ∀ (f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ)
        (u₀ : EuclideanSpace ℝ (Fin n) → ℝ),
        TauCeti.PDE.MemParabolicHolder δ Ω T f →
        TauCeti.PDE.MemSpatialC2Holder δ Ω u₀ →
        (∀ x ∈ frontier Ω,
          ⟪gradient u₀ x, TauCeti.PDE.c1OutwardNormal
            (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω x⟫_ℝ = 0) →
        ∃ u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ,
          TauCeti.PDE.MemParabolicC21Holder δ Ω T u ∧
            TauCeti.PDE.IsClassicalParabolicNeumannSolution
              (ckHolderGaussGreenBundle hΩ) T b c f u₀ u ∧
            TauCeti.PDE.parabolicC21HolderNorm δ Ω T u ≤
              C_par * (TauCeti.PDE.spatialC2HolderNorm δ Ω u₀ +
                TauCeti.PDE.parabolicHolderNorm δ Ω T f) := by
  let α : ℝ≥0 := ⟨δ, hδ₀.le⟩
  have hα : (α : ℝ) = δ := rfl
  have hD := isSmoothNeumannDomain_ckHolderGaussGreenBundle hθ₀ hθ₁ hΩ
  have hDδ : TauCeti.PDE.IsSmoothNeumannDomain (α : ℝ) (ckHolderGaussGreenBundle hΩ) := by
    rw [hα]; exact hD.mono_exponent hδ₀ hδθ
  have hδ₁ : α < 1 := NNReal.coe_lt_coe.mp (by rw [hα]; exact hδθ.trans_lt hθ₁)
  have hα₀ : 0 < α := NNReal.coe_lt_coe.mp (by rw [hα]; exact hδ₀)
  have hbc' : TauCeti.PDE.IsHolderRegularParabolicCoeffs (α : ℝ)
      (ckHolderGaussGreenBundle hΩ).interiorSet T b c := by
    rw [ckHolderGaussGreenBundle_interiorSet, hα]; exact hbc
  obtain ⟨C_par, hC_nn, hsol⟩ :=
    TauCeti.PDE.parabolic_neumann_schauder_same_exponent hα₀ hδ₁ hT hDδ hbc'
  refine ⟨C_par, hC_nn, fun f u₀ hf hu₀ hcompat ↦ ?_⟩
  obtain ⟨u, hu_reg, hu_sol, hu_est⟩ := hsol f u₀
    (by rw [ckHolderGaussGreenBundle_interiorSet, hα]; exact hf)
    (by rw [ckHolderGaussGreenBundle_interiorSet, hα]; exact hu₀)
    (by
      rw [ckHolderGaussGreenBundle_boundarySet, ckHolderGaussGreenBundle_outwardNormal]
      exact hcompat)
  rw [ckHolderGaussGreenBundle_interiorSet, hα] at hu_reg hu_est
  exact ⟨u, hu_reg, hu_sol, hu_est⟩

/-- Lifted existence, uniqueness on `closure (parabolicCylinder Ω T)`, and Schauder estimate for
the linear parabolic Neumann problem on any bounded `C^{2,\theta}` domain `Ω ⊆ ℝⁿ`. -/
theorem parabolic_neumann_existsUnique_ckHolder {n : ℕ} {θ δ T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 2 θ Ω)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hδ₀ : 0 < δ) (hδθ : δ ≤ θ) (hT : 0 < T)
    {b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    {c : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hbc : TauCeti.PDE.IsHolderRegularParabolicCoeffs δ Ω T b c) :
    ∃ C_par : ℝ, 0 ≤ C_par ∧
      ∀ (f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ)
        (u₀ : EuclideanSpace ℝ (Fin n) → ℝ),
        TauCeti.PDE.MemParabolicHolder δ Ω T f →
        TauCeti.PDE.MemSpatialC2Holder δ Ω u₀ →
        (∀ x ∈ frontier Ω,
          ⟪gradient u₀ x, TauCeti.PDE.c1OutwardNormal
            (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω x⟫_ℝ = 0) →
        ∃ u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ,
          TauCeti.PDE.MemParabolicC21Holder δ Ω T u ∧
            TauCeti.PDE.IsClassicalParabolicNeumannSolution
              (ckHolderGaussGreenBundle hΩ) T b c f u₀ u ∧
            TauCeti.PDE.parabolicC21HolderNorm δ Ω T u ≤
              C_par * (TauCeti.PDE.spatialC2HolderNorm δ Ω u₀ +
                TauCeti.PDE.parabolicHolderNorm δ Ω T f) ∧
            ∀ v : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ,
              TauCeti.PDE.MemParabolicC21Holder δ Ω T v →
              TauCeti.PDE.IsClassicalParabolicNeumannSolution
                (ckHolderGaussGreenBundle hΩ) T b c f u₀ v →
              EqOn v u (closure (TauCeti.PDE.parabolicCylinder Ω T)) := by
  obtain ⟨C_par, hC_nn, hsol⟩ :=
    parabolic_neumann_schauder_ckHolder hΩ hθ₀ hθ₁ hδ₀ hδθ hT hbc
  have hD := isSmoothNeumannDomain_ckHolderGaussGreenBundle hθ₀ hθ₁ hΩ
  have hbc' : TauCeti.PDE.IsHolderRegularParabolicCoeffs δ
      (ckHolderGaussGreenBundle hΩ).interiorSet T b c := by
    simpa only [ckHolderGaussGreenBundle_interiorSet] using hbc
  refine ⟨C_par, hC_nn, fun f u₀ hf hu₀ hcompat ↦ ?_⟩
  obtain ⟨u, hu_reg, hu_sol, hu_est⟩ := hsol f u₀ hf hu₀ hcompat
  refine ⟨u, hu_reg, hu_sol, hu_est, fun v hv_reg hv_sol ↦ ?_⟩
  have heq := hD.eqOn_of_isClassicalParabolicNeumannSolution hbc'
    (by simpa only [ckHolderGaussGreenBundle_interiorSet] using hv_reg)
    (by simpa only [ckHolderGaussGreenBundle_interiorSet] using hu_reg)
    hv_sol hu_sol
  simpa only [ckHolderGaussGreenBundle_interiorSet] using heq

/-- Lifted quantitative `C^{2+\delta, 1+\delta/2}` Lipschitz stability of parabolic Neumann
solutions on any bounded `C^{2,\theta}` domain `Ω ⊆ ℝⁿ`. -/
theorem parabolic_neumann_lipschitz_stability_ckHolder {n : ℕ} {θ δ T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 2 θ Ω)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hδ₀ : 0 < δ) (hδθ : δ ≤ θ) (hT : 0 < T)
    {b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    {c : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hbc : TauCeti.PDE.IsHolderRegularParabolicCoeffs δ Ω T b c) :
    ∃ C_par : ℝ, 0 ≤ C_par ∧
      ∀ {f₁ f₂ u₁ u₂ : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
        {u₀₁ u₀₂ : EuclideanSpace ℝ (Fin n) → ℝ},
        TauCeti.PDE.MemParabolicHolder δ Ω T (fun p ↦ f₁ p - f₂ p) →
        TauCeti.PDE.MemSpatialC2Holder δ Ω (fun x ↦ u₀₁ x - u₀₂ x) →
        (∀ x ∈ frontier Ω,
          ⟪gradient (fun y ↦ u₀₁ y - u₀₂ y) x, TauCeti.PDE.c1OutwardNormal
            (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω x⟫_ℝ = 0) →
        TauCeti.PDE.MemParabolicC21Holder δ Ω T u₁ →
        TauCeti.PDE.MemParabolicC21Holder δ Ω T u₂ →
        TauCeti.PDE.IsClassicalParabolicNeumannSolution
          (ckHolderGaussGreenBundle hΩ) T b c f₁ u₀₁ u₁ →
        TauCeti.PDE.IsClassicalParabolicNeumannSolution
          (ckHolderGaussGreenBundle hΩ) T b c f₂ u₀₂ u₂ →
        ∃ w : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ,
          TauCeti.PDE.MemParabolicC21Holder δ Ω T w ∧
            EqOn (fun p ↦ u₁ p - u₂ p) w (closure (TauCeti.PDE.parabolicCylinder Ω T)) ∧
            TauCeti.PDE.parabolicC21HolderNorm δ Ω T w ≤
              C_par * (TauCeti.PDE.spatialC2HolderNorm δ Ω (fun x ↦ u₀₁ x - u₀₂ x) +
                TauCeti.PDE.parabolicHolderNorm δ Ω T (fun p ↦ f₁ p - f₂ p)) ∧
            ∀ p ∈ closure (TauCeti.PDE.parabolicCylinder Ω T),
              |u₁ p - u₂ p| ≤
                C_par * (TauCeti.PDE.spatialC2HolderNorm δ Ω (fun x ↦ u₀₁ x - u₀₂ x) +
                  TauCeti.PDE.parabolicHolderNorm δ Ω T (fun p ↦ f₁ p - f₂ p)) := by
  obtain ⟨C_par, hC_nn, hsol⟩ :=
    parabolic_neumann_schauder_ckHolder hΩ hθ₀ hθ₁ hδ₀ hδθ hT hbc
  have hD := isSmoothNeumannDomain_ckHolderGaussGreenBundle hθ₀ hθ₁ hΩ
  have hbc' : TauCeti.PDE.IsHolderRegularParabolicCoeffs δ
      (ckHolderGaussGreenBundle hΩ).interiorSet T b c := by
    simpa only [ckHolderGaussGreenBundle_interiorSet] using hbc
  refine ⟨C_par, hC_nn,
    fun {f₁ f₂ u₁ u₂ u₀₁ u₀₂} hf_diff hu₀_diff hcompat hu₁_reg hu₂_reg hu₁_sol hu₂_sol ↦ ?_⟩
  obtain ⟨w, hw_reg, hw_sol, hw_est⟩ := hsol _ _ hf_diff hu₀_diff hcompat
  let D := ckHolderGaussGreenBundle hΩ
  obtain ⟨_, _, _, hdiff₁, _, _, _⟩ :=
    TauCeti.PDE.isClassicalParabolicNeumannSolution_iff.mp hu₁_sol
  obtain ⟨_, _, _, hdiff₂, _, _, _⟩ :=
    TauCeti.PDE.isClassicalParabolicNeumannSolution_iff.mp hu₂_sol
  obtain ⟨_, _, _, hdiffw, _, _, _⟩ :=
    TauCeti.PDE.isClassicalParabolicNeumannSolution_iff.mp hw_sol
  let z : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ := fun p ↦ (u₁ p - u₂ p) - w p
  let z_dt : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ := fun p ↦
    (TauCeti.PDE.parabolicTimeDeriv u₁ p - TauCeti.PDE.parabolicTimeDeriv u₂ p) -
      TauCeti.PDE.parabolicTimeDeriv w p
  have hz_sol : TauCeti.PDE.IsClassicalParabolicNeumannSolution D T b c
      (fun _ ↦ 0) (fun _ ↦ 0) z := by
    have hsub := (hu₁_sol.sub hu₂_sol).sub hw_sol
    have hf0 : (fun p ↦ (f₁ p - f₂ p) - (f₁ p - f₂ p)) = fun _ ↦ 0 := funext fun _ ↦ sub_self _
    have hu0 : (fun x ↦ (u₀₁ x - u₀₂ x) - (u₀₁ x - u₀₂ x)) = fun _ ↦ 0 :=
      funext fun _ ↦ sub_self _
    rwa [hf0, hu0] at hsub
  have hdt1 := hu₁_reg.memParabolicHolder_timeDeriv
  have hdt2 := hu₂_reg.memParabolicHolder_timeDeriv
  have hdtw := hw_reg.memParabolicHolder_timeDeriv
  have hz_dt_cont :
      ContinuousOn z_dt (closure (TauCeti.PDE.parabolicCylinder D.interiorSet T)) := by
    rw [ckHolderGaussGreenBundle_interiorSet]
    exact ((TauCeti.PDE.memParabolicHolder_iff.mp hdt1).2.2.1.sub
      (TauCeti.PDE.memParabolicHolder_iff.mp hdt2).2.2.1).sub
      (TauCeti.PDE.memParabolicHolder_iff.mp hdtw).2.2.1
  have hz_zero : EqOn z 0 (closure (TauCeti.PDE.parabolicCylinder Ω T)) := by
    have hz_d := hD.eqOn_zero_of_isClassicalParabolicNeumannSolution hbc' hz_sol
      (w_dt := z_dt) hz_dt_cont
      (M_w := TauCeti.PDE.parabolicHolderNorm δ Ω T u₁ +
        TauCeti.PDE.parabolicHolderNorm δ Ω T u₂ + TauCeti.PDE.parabolicHolderNorm δ Ω T w)
      (M_dt := TauCeti.PDE.parabolicHolderNorm δ Ω T (TauCeti.PDE.parabolicTimeDeriv u₁) +
        TauCeti.PDE.parabolicHolderNorm δ Ω T (TauCeti.PDE.parabolicTimeDeriv u₂) +
        TauCeti.PDE.parabolicHolderNorm δ Ω T (TauCeti.PDE.parabolicTimeDeriv w))
      (fun x hx t ht ↦ by
        rw [ckHolderGaussGreenBundle_interiorSet] at hx
        have hp : ofCoords x t ∈ closure (TauCeti.PDE.parabolicCylinder Ω T) :=
          (TauCeti.PDE.mem_closure_parabolicCylinder_iff hT).mpr
            (by rw [space_ofCoords, time_ofCoords]; exact ⟨hx, ht⟩)
        have h12 : |u₁ (ofCoords x t) - u₂ (ofCoords x t)| ≤
            TauCeti.PDE.parabolicHolderNorm δ Ω T u₁ +
              TauCeti.PDE.parabolicHolderNorm δ Ω T u₂ :=
          (abs_sub _ _).trans (add_le_add
            (TauCeti.PDE.abs_le_parabolicHolderNorm hu₁_reg.memParabolicHolder hp)
            (TauCeti.PDE.abs_le_parabolicHolderNorm hu₂_reg.memParabolicHolder hp))
        exact (abs_sub _ _).trans
          (add_le_add h12 (TauCeti.PDE.abs_le_parabolicHolderNorm hw_reg.memParabolicHolder hp)))
      (fun x hx t ht ↦ by
        rw [ckHolderGaussGreenBundle_interiorSet] at hx
        have hp : ofCoords x t ∈ closure (TauCeti.PDE.parabolicCylinder Ω T) :=
          (TauCeti.PDE.mem_closure_parabolicCylinder_iff hT).mpr
            (by rw [space_ofCoords, time_ofCoords]; exact ⟨hx, ht⟩)
        have h12 : |TauCeti.PDE.parabolicTimeDeriv u₁ (ofCoords x t) -
              TauCeti.PDE.parabolicTimeDeriv u₂ (ofCoords x t)| ≤
            TauCeti.PDE.parabolicHolderNorm δ Ω T (TauCeti.PDE.parabolicTimeDeriv u₁) +
              TauCeti.PDE.parabolicHolderNorm δ Ω T (TauCeti.PDE.parabolicTimeDeriv u₂) :=
          (abs_sub _ _).trans (add_le_add
            (TauCeti.PDE.abs_le_parabolicHolderNorm hdt1 hp)
            (TauCeti.PDE.abs_le_parabolicHolderNorm hdt2 hp))
        exact (abs_sub _ _).trans
          (add_le_add h12 (TauCeti.PDE.abs_le_parabolicHolderNorm hdtw hp)))
      (fun x hx t ht ↦ by
        have h1 := (hdiff₁ x hx t ⟨ht.1, ht.2.le⟩).hasDerivAt
        have h2 := (hdiff₂ x hx t ⟨ht.1, ht.2.le⟩).hasDerivAt
        have hw' := (hdiffw x hx t ⟨ht.1, ht.2.le⟩).hasDerivAt
        have hsub : HasDerivAt (fun s ↦ z (ofCoords x s)) (z_dt (ofCoords x t)) t := by
          simpa only [z, z_dt, TauCeti.PDE.parabolicTimeDeriv_apply, space_ofCoords,
            time_ofCoords] using (h1.fun_sub h2).fun_sub hw'
        exact hsub)
    simpa only [ckHolderGaussGreenBundle_interiorSet] using hz_d
  have heq : EqOn (fun p ↦ u₁ p - u₂ p) w (closure (TauCeti.PDE.parabolicCylinder Ω T)) :=
    fun p hp ↦ sub_eq_zero.mp (hz_zero hp)
  have hw_le_c21 :
      TauCeti.PDE.parabolicHolderNorm δ Ω T w ≤ TauCeti.PDE.parabolicC21HolderNorm δ Ω T w := by
    rw [TauCeti.PDE.parabolicHolderNorm_apply, TauCeti.PDE.parabolicC21HolderNorm_apply]
    have hfin := (TauCeti.PDE.memParabolicC21Holder_iff.mp hw_reg).2.2.2.2.2.2.2.2.2
    rw [TauCeti.PDE.parabolicC21HolderENorm_apply] at hfin ⊢
    exact ENNReal.toReal_mono hfin.ne ((le_self_add.trans le_self_add).trans le_self_add)
  refine ⟨w, hw_reg, heq, hw_est, fun p hp ↦ ?_⟩
  have hp_eq : u₁ p - u₂ p = w p := heq hp
  rw [hp_eq]
  exact ((TauCeti.PDE.abs_le_parabolicHolderNorm hw_reg.memParabolicHolder hp).trans
    hw_le_c21).trans hw_est

/-- Lifted interior-in-time parabolic Neumann Schauder smoothing on any bounded `C^{2,\theta}`
domain `Ω ⊆ ℝⁿ` for arbitrary continuous initial data `u₀ ∈ C⁰(closure Ω)`. -/
theorem parabolic_neumann_interior_smoothing_ckHolder {n : ℕ} {θ δ T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 2 θ Ω)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hδ₀ : 0 < δ) (hδθ : δ ≤ θ) (hT : 0 < T)
    {b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    {c : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hbc : TauCeti.PDE.IsHolderRegularParabolicCoeffs δ Ω T b c) :
    ∃ C_int : ℝ → ℝ, (∀ τ ∈ Ioo (0 : ℝ) T, 0 ≤ C_int τ) ∧
      ∀ (f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ)
        (u₀ : EuclideanSpace ℝ (Fin n) → ℝ),
        TauCeti.PDE.MemParabolicHolder δ Ω T f →
        ContinuousOn u₀ (closure Ω) →
        ∃ u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ,
          TauCeti.PDE.MemParabolicInteriorC21Holder δ Ω T u ∧
            TauCeti.PDE.IsClassicalParabolicNeumannSolution
              (ckHolderGaussGreenBundle hΩ) T b c f u₀ u ∧
            ∀ τ ∈ Ioo (0 : ℝ) T,
              TauCeti.PDE.parabolicC21HolderNorm δ Ω (T - τ) (fun p ↦ u (timeShift τ p)) ≤
                C_int τ * (TauCeti.PDE.spatialC0Norm Ω u₀ +
                  TauCeti.PDE.parabolicHolderNorm δ Ω T f) := by
  have hD := isSmoothNeumannDomain_ckHolderGaussGreenBundle hθ₀ hθ₁ hΩ
  have hbc' : TauCeti.PDE.IsHolderRegularParabolicCoeffs δ
      (ckHolderGaussGreenBundle hΩ).interiorSet T b c := by
    simpa only [ckHolderGaussGreenBundle_interiorSet] using hbc
  obtain ⟨C_int, hC_nn, hsol⟩ := TauCeti.PDE.parabolic_neumann_interior_smoothing_proof
    hD hδ₀ hδθ hT hbc'
  refine ⟨C_int, hC_nn, fun f u₀ hf hu₀ ↦ ?_⟩
  obtain ⟨u, hu_int, hu_sol, hu_est⟩ := hsol f u₀
    (by simpa only [ckHolderGaussGreenBundle_interiorSet] using hf)
    (by simpa only [ckHolderGaussGreenBundle_interiorSet] using hu₀)
  refine ⟨u, by simpa only [ckHolderGaussGreenBundle_interiorSet] using hu_int, hu_sol,
    fun τ hτ ↦ ?_⟩
  simpa only [ckHolderGaussGreenBundle_interiorSet] using hu_est τ hτ

/-- Lifted Neumann-compatible `C^{2,\delta}` uniform approximation of nonnegative
`C^\theta(closure Ω)` initial data on any bounded `C^{2,\theta}` domain `Ω ⊆ ℝⁿ`. -/
theorem neumann_compatible_holder_approximation_ckHolder {n : ℕ} {θ δ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 2 θ Ω)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hδ₀ : 0 < δ) (hδθ : δ < θ) :
    ∃ C_app : ℝ, 1 ≤ C_app ∧
      ∀ u₀ : EuclideanSpace ℝ (Fin n) → ℝ,
        TauCeti.PDE.MemSpatialHolder θ Ω u₀ →
        (∀ x ∈ closure Ω, 0 ≤ u₀ x) →
        ∃ u₀_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
          (∀ m : ℕ, TauCeti.PDE.MemSpatialC2Holder δ Ω (u₀_seq m)) ∧
          (∀ m : ℕ, ∀ x ∈ frontier Ω,
            ⟪gradient (u₀_seq m) x, TauCeti.PDE.c1OutwardNormal
              (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω x⟫_ℝ = 0) ∧
          (∀ m : ℕ, ∀ x ∈ closure Ω,
            0 ≤ u₀_seq m x ∧ u₀_seq m x ≤ TauCeti.PDE.spatialC0Norm Ω u₀) ∧
          (∀ m : ℕ, TauCeti.PDE.spatialHolderNorm δ Ω (u₀_seq m) ≤
            C_app * TauCeti.PDE.spatialHolderNorm θ Ω u₀) ∧
          ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
            ∀ x ∈ closure Ω, |u₀_seq m x - u₀ x| < ε := by
  have hD := isSmoothNeumannDomain_ckHolderGaussGreenBundle hθ₀ hθ₁ hΩ
  obtain ⟨C_app, hC_ge, happrox⟩ := TauCeti.PDE.neumann_compatible_holder_approximation_proof
    hD hδ₀ hδθ
  refine ⟨C_app, hC_ge, fun u₀ hu₀ hu₀_nn ↦ ?_⟩
  obtain ⟨u₀_seq, hc2, hcompat, hbd, hhold, hconv⟩ := happrox u₀
    (by simpa only [ckHolderGaussGreenBundle_interiorSet] using hu₀)
    (by simpa only [ckHolderGaussGreenBundle_interiorSet] using hu₀_nn)
  refine ⟨u₀_seq,
    fun m ↦ by simpa only [ckHolderGaussGreenBundle_interiorSet] using hc2 m,
    fun m x hx ↦ by
      simpa only [ckHolderGaussGreenBundle_boundarySet,
        ckHolderGaussGreenBundle_outwardNormal] using hcompat m x
        (by simpa only [ckHolderGaussGreenBundle_boundarySet] using hx),
    fun m x hx ↦ by
      simpa only [ckHolderGaussGreenBundle_interiorSet] using hbd m x
        (by simpa only [ckHolderGaussGreenBundle_interiorSet] using hx),
    fun m ↦ by simpa only [ckHolderGaussGreenBundle_interiorSet] using hhold m,
    fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hconv ε hε
  refine ⟨N, fun m hm x hx ↦ ?_⟩
  exact hN m hm x (by simpa only [ckHolderGaussGreenBundle_interiorSet] using hx)

end LiftedParabolicNeumannSchauder

section Witness

/- Non-degenerate three-dimensional unit-ball witness: `B = ball 0 1 ⊆ ℝ³` is a bounded
`C^{2, 1/2}` domain whose `ckHolderGaussGreenBundle hB` is a smooth `C^{2, 1/2}` Neumann domain
supporting the non-constant classical parabolic Neumann solution
`TauCeti.PDE.radialParabolicProfile` for every horizon `T > 0`. -/
example :
    let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    ∃ hB : TauCeti.PDE.IsBoundedCkHolderDomain 2 (1 / 2 : ℝ) B,
      TauCeti.PDE.IsSmoothNeumannDomain (1 / 2) (ckHolderGaussGreenBundle hB) ∧
        ∀ T : ℝ, 0 < T →
          TauCeti.PDE.MemParabolicC21Holder (1 / 2) B T
            (TauCeti.PDE.radialParabolicProfile (n := 3)) ∧
          TauCeti.PDE.IsHolderRegularParabolicCoeffs (1 / 2) B T
            (TauCeti.PDE.radialParabolicDrift (n := 3))
            (TauCeti.PDE.radialParabolicPotential (n := 3)) ∧
          TauCeti.PDE.IsClassicalParabolicNeumannSolution (ckHolderGaussGreenBundle hB) T
            (TauCeti.PDE.radialParabolicDrift (n := 3))
            (TauCeti.PDE.radialParabolicPotential (n := 3))
            (TauCeti.PDE.parabolicNeumannOp TauCeti.PDE.radialParabolicDrift
              TauCeti.PDE.radialParabolicPotential TauCeti.PDE.radialParabolicProfile)
            TauCeti.PDE.radialQuarticProfile TauCeti.PDE.radialParabolicProfile := by
  intro B
  have hB : TauCeti.PDE.IsBoundedCkHolderDomain 2 (1 / 2 : ℝ) B :=
    TauCeti.PDE.isBoundedCkHolderDomain_ball (by omega) (by omega) (by norm_num) (by norm_num)
      one_pos 0
  refine ⟨hB, isSmoothNeumannDomain_ckHolderGaussGreenBundle (by norm_num) (by norm_num) hB,
    fun T hT ↦ ?_⟩
  have hreg := TauCeti.PDE.memParabolicC21Holder_radialParabolicProfile 3
    (δ := 1 / 2) (by norm_num) (by norm_num) hT
  have hbc := TauCeti.PDE.isHolderRegularParabolicCoeffs_radial 3
    (δ := 1 / 2) (by norm_num) (by norm_num) hT
  have hsol := TauCeti.PDE.isClassicalParabolicNeumannSolution_radialParabolicProfile 3 hT
  rw [TauCeti.PDE.unitBallNeumannDomain_interiorSet] at hreg hbc
  obtain ⟨_, hcont, hsp2, htdiff, hpde, hneu, hic⟩ :=
    TauCeti.PDE.isClassicalParabolicNeumannSolution_iff.mp hsol
  rw [TauCeti.PDE.unitBallNeumannDomain_interiorSet] at hcont htdiff hpde hic
  rw [TauCeti.PDE.unitBallNeumannDomain_boundarySet,
    TauCeti.PDE.unitBallNeumannDomain_outwardNormal] at hneu
  refine ⟨hreg, hbc, TauCeti.PDE.isClassicalParabolicNeumannSolution_iff.mpr ?_⟩
  refine ⟨hT, ?_, hsp2, ?_, ?_, ?_, ?_⟩
  · simpa only [ckHolderGaussGreenBundle_interiorSet] using hcont
  · simpa only [ckHolderGaussGreenBundle_interiorSet] using htdiff
  · simpa only [ckHolderGaussGreenBundle_interiorSet] using hpde
  · intro x hx t ht
    rw [ckHolderGaussGreenBundle_boundarySet] at hx
    have hxs : x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      rwa [frontier_ball 0 one_ne_zero] at hx
    have hnorm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hxs
    have hν : (ckHolderGaussGreenBundle hB).outwardNormal x = ‖x‖⁻¹ • x := by
      rw [ckHolderGaussGreenBundle_outwardNormal,
        TauCeti.PDE.c1OutwardNormal_ball (by omega : 0 < 3) 0 one_pos hx, hnorm,
        inv_one, one_smul, sub_zero, one_smul]
    rw [hν]
    exact hneu x hxs t ht
  · simpa only [ckHolderGaussGreenBundle_interiorSet] using hic

end Witness

end PaperLib.Analysis.PDE.SchauderLayerFoundation

end
