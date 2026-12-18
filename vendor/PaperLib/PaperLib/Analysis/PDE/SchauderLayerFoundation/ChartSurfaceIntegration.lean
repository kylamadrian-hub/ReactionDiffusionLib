module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry
public import PaperLib.Analysis.ParabolicEllipticSchauder.BoundaryNormal

import PaperLib.Analysis.PDE.SchauderLayerFoundation.ChartGeometry
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient

/-!
# Chart Surface Integration, Ball Measure Bounds, and Weakly Singular Integrals

This module establishes the surface integration infrastructure on `BoundaryGraphChart` and bounded
Lipschitz / `C^{1,α}` domains in `ℝⁿ`, together with smooth finite partitions of unity on compact
sets. All results are proved under standard Lean axioms.

## Main results

* `PaperLib.Analysis.PDE.SchauderLayerFoundation.graphPoint_mem_ball_of_norm_lt`,
  `PaperLib.Analysis.PDE.SchauderLayerFoundation.inter_ball_frontier_eq_graphPoint`,
  `PaperLib.Analysis.PDE.SchauderLayerFoundation.lintegral_euclideanSurfaceMeasure_inter_ball_eq`,
  `integrableOn_euclideanSurfaceMeasure_inter_ball_iff`,
  `PaperLib.Analysis.PDE.SchauderLayerFoundation.integral_euclideanSurfaceMeasure_inter_ball_eq`,
  `PaperLib.Analysis.PDE.SchauderLayerFoundation.integral_inwardNormal_eq_euclideanSurfaceMeasure`:
  exact graph area formulas for `TauCeti.PDE.euclideanSurfaceMeasure` on a `BoundaryGraphChart n`,
  including normal-Jacobian cancellation with `MeasureTheory.BoundaryGraphChart.inwardNormal` and
  `TauCeti.PDE.c1OutwardNormal`.
* `exists_surfaceMeasure_ball_le_of_isBoundedLipschitzDomain`,
  `exists_surfaceMeasure_ball_le_of_isBoundedCkHolderDomain`:
  uniform `(n - 1)`-dimensional surface-measure upper bound `σ(B(x, r)) ≤ C r^{n - 1}` on any
  bounded Lipschitz or `C^{1,α}` domain.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.exists_integral_norm_sub_rpow_neg_ball_le`,
  `PaperLib.Analysis.PDE.SchauderLayerFoundation.integrable_norm_sub_rpow_neg_surfaceMeasure`,
  `PaperLib.Analysis.PDE.SchauderLayerFoundation.exists_integral_norm_sub_rpow_neg_compl_ball_le`:
  uniform small-ball integral decay (`0 ≤ β < n - 1`) and exterior-ball decay (`γ > n - 1`).
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.exists_contDiff_partitionOfUnity_of_isCompact`:
  smooth
  compactly supported finite partitions of unity subordinate to any finite open cover of a
  compact subset of a finite-dimensional normed space.

## References

* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, rev. ed.,
  CRC Press, 2015, Chapter 3.
* G. B. Folland, *Introduction to Partial Differential Equations*, 2nd ed., Princeton Univ. Press,
  1995, Chapters 2–3.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer-Verlag, Berlin, 1983, Chapters 2 and 4.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.SchauderLayerFoundation

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff

section ChartSurfaceArea

variable {n : ℕ}

/-- On an $M$-Lipschitz chart vanishing at $0$, graph points with $\|y'\| < r_0 / \sqrt{1 + M^2}$
lie inside the Euclidean chart ball $B(C.\mathrm{center}, r_0)$. -/
theorem graphPoint_mem_ball_of_norm_lt (hn : 0 < n) (C : BoundaryGraphChart n)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 ≤ M) (h0 : C.profile 0 = 0)
    (hlip : ∀ a b : EuclideanSpace ℝ (Fin (n - 1)), |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    {y' : EuclideanSpace ℝ (Fin (n - 1))} (hy' : ‖y'‖ < r₀ / Real.sqrt (1 + M ^ 2)) :
    C.graphPoint y' ∈ Metric.ball C.center r₀ := by
  rw [Metric.mem_ball, dist_eq_norm, BoundaryGraphChart.graphPoint_apply,
    BoundaryGraphChart.fromCoord_apply, add_sub_cancel_left, C.rotation.symm.norm_map]
  have hsqrt_pos : 0 < Real.sqrt (1 + M ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hlt : ‖y'‖ * Real.sqrt (1 + M ^ 2) < r₀ := (lt_div_iff₀ hsqrt_pos).mp hy'
  have hsq_lt : (‖y'‖ * Real.sqrt (1 + M ^ 2)) ^ 2 < r₀ ^ 2 :=
    (sq_lt_sq₀ (by positivity) hr₀.le).mpr hlt
  have hprof : |C.profile y'| ≤ M * ‖y'‖ := by simpa [h0] using hlip y' 0
  have hprof_sq : C.profile y' ^ 2 ≤ (M * ‖y'‖) ^ 2 := by
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hprof
  have hnorm_sq :
      ‖@euclideanSplitJoin n y' (C.profile y')‖ ^ 2 = ‖y'‖ ^ 2 + C.profile y' ^ 2 :=
    norm_sq_euclideanSplitJoin hn y' (C.profile y')
  have hbound : ‖@euclideanSplitJoin n y' (C.profile y')‖ ^ 2 < r₀ ^ 2 := by
    calc
      ‖@euclideanSplitJoin n y' (C.profile y')‖ ^ 2
        = ‖y'‖ ^ 2 + C.profile y' ^ 2 := hnorm_sq
      _ ≤ ‖y'‖ ^ 2 + (M * ‖y'‖) ^ 2 := add_le_add_right hprof_sq _
      _ = ‖y'‖ ^ 2 * (1 + M ^ 2) := by ring
      _ = (‖y'‖ * Real.sqrt (1 + M ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
      _ < r₀ ^ 2 := hsq_lt
  exact (sq_lt_sq₀ (norm_nonneg _) hr₀.le).mp hbound

/-- Every chart-ball subset `E ⊆ ball C.center r₀` intersects `frontier Ω` precisely
along the graph image of `C.graphPoint ⁻¹' E`. -/
theorem inter_ball_frontier_eq_graphPoint (hn : 0 < n) (C : BoundaryGraphChart n)
    {r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hr₀ : 0 < r₀) (hM : 0 ≤ M)
    (hmatch : C.MatchesCylinder r₀ M Ω) {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE : E ⊆ Metric.ball C.center r₀) :
    E ∩ frontier Ω = C.graphPoint '' (C.graphPoint ⁻¹' E) := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨hzE, hzf⟩
    have hzb : z ∈ Metric.ball C.center r₀ ∩ frontier Ω := ⟨hE hzE, hzf⟩
    rw [C.inter_ball_frontier_eq hmatch hr₀ hM, Set.mem_ofPred_eq] at hzb
    refine ⟨tangentialCoord (C.toCoord z), ?_, ?_⟩
    · have hz_eq : C.graphPoint (tangentialCoord (C.toCoord z)) = z := by
        rw [BoundaryGraphChart.graphPoint_apply, ← hzb.2,
          euclideanSplitJoin_tangentialCoord_verticalCoord (C.toCoord z), C.fromCoord_toCoord]
      rwa [hz_eq]
    · rw [BoundaryGraphChart.graphPoint_apply, ← hzb.2,
        euclideanSplitJoin_tangentialCoord_verticalCoord (C.toCoord z), C.fromCoord_toCoord]
  · rintro ⟨y', hy'E, rfl⟩
    refine ⟨hy'E, ?_⟩
    have hmem : C.graphPoint y' ∈ Metric.ball C.center r₀ ∩ frontier Ω := by
      rw [C.inter_ball_frontier_eq hmatch hr₀ hM, Set.mem_ofPred_eq]
      refine ⟨hE hy'E, ?_⟩
      rw [BoundaryGraphChart.graphPoint_apply, C.toCoord_fromCoord,
        verticalCoord_euclideanSplitJoin hn, tangentialCoord_euclideanSplitJoin]
    exact hmem.2

private lemma continuous_graphPoint (C : BoundaryGraphChart n) (hprof : Continuous C.profile) :
    Continuous C.graphPoint := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
  have hjoin : Continuous fun y' : EuclideanSpace ℝ (Fin (n - 1)) ↦
      @euclideanSplitJoin n y' (C.profile y') := by
    have hpi : Continuous fun (y' : EuclideanSpace ℝ (Fin (n - 1))) (i : Fin n) ↦
        if hi : i.1 < n - 1 then y' ⟨i.1, hi⟩ else C.profile y' := by
      rw [continuous_pi_iff]
      intro i
      split_ifs with hi
      · exact ((EuclideanSpace.proj (⟨i.1, hi⟩ : Fin (n - 1)) :
          EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ)).continuous
      · exact hprof
    have heq : (fun y' : EuclideanSpace ℝ (Fin (n - 1)) ↦
        @euclideanSplitJoin n y' (C.profile y')) =
        fun y' ↦ e (fun i ↦ if hi : i.1 < n - 1 then y' ⟨i.1, hi⟩ else C.profile y') := by
      ext y' i
      simp [e, euclideanSplitJoin_apply]
    rw [heq]
    exact e.continuous.comp hpi
  have hfrom : Continuous C.fromCoord := by
    rw [BoundaryGraphChart.fromCoord_def]
    exact continuous_const.add C.rotation.symm.continuous
  have hdef : C.graphPoint =
      C.fromCoord ∘ fun y' ↦ @euclideanSplitJoin n y' (C.profile y') := by
    ext y'
    rw [Function.comp_apply, BoundaryGraphChart.graphPoint_apply]
  rw [hdef]
  exact hfrom.comp hjoin

private lemma norm_inwardNormal_eq_sqrt (hn : 0 < n) (C : BoundaryGraphChart n)
    (y' : EuclideanSpace ℝ (Fin (n - 1))) :
    ‖C.inwardNormal y'‖ = Real.sqrt (1 + ‖fderiv ℝ C.profile y'‖ ^ 2) := by
  rw [← TauCeti.norm_gradient_eq_norm_fderiv, ← C.norm_sq_inwardNormal hn y',
    Real.sqrt_sq (norm_nonneg _)]

private lemma measurePreserving_affineIsometryEquiv_hausdorff {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    (e : X ≃ᵃⁱ[ℝ] Y) (d : ℕ) :
    MeasurePreserving e (μHE[d] : Measure X) (μHE[d] : Measure Y) :=
  ⟨e.continuous.measurable, Measure.ext fun s hs ↦ by
    rw [Measure.map_apply e.continuous.measurable hs,
      e.isometry.euclideanHausdorffMeasure_preimage, e.surjective.range_eq, Set.inter_univ]⟩

private lemma graphPoint_image_eq_normalGraphEmbedding (hn : 0 < n) (C : BoundaryGraphChart n)
    (U : Set (EuclideanSpace ℝ (Fin (n - 1)))) :
    C.graphPoint '' U =
      (chartRigidEquiv hn C).symm '' (TauCeti.normalGraphEmbedding C.profile '' U) := by
  ext z
  simp only [Set.mem_image, graphPoint_eq_symm_normalGraphEmbedding hn C]
  constructor
  · rintro ⟨y', hy', rfl⟩
    exact ⟨TauCeti.normalGraphEmbedding C.profile y', ⟨y', hy', rfl⟩, rfl⟩
  · rintro ⟨w, ⟨y', hy', rfl⟩, rfl⟩
    exact ⟨y', hy', rfl⟩

private lemma restrict_euclideanSurfaceMeasure_inter_ball_eq (hn : 0 < n) (C : BoundaryGraphChart n)
    {r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hr₀ : 0 < r₀) (hM : 0 ≤ M)
    (hmatch : C.MatchesCylinder r₀ M Ω) {E : Set (EuclideanSpace ℝ (Fin n))}
    (hEm : MeasurableSet E) (hE : E ⊆ Metric.ball C.center r₀) :
    (TauCeti.PDE.euclideanSurfaceMeasure Ω).restrict E =
      (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict
        ((chartRigidEquiv hn C).symm ''
          (TauCeti.normalGraphEmbedding C.profile '' (C.graphPoint ⁻¹' E))) := by
  rw [TauCeti.PDE.euclideanSurfaceMeasure_def, Measure.restrict_restrict hEm,
    inter_ball_frontier_eq_graphPoint hn C hr₀ hM hmatch hE,
    graphPoint_image_eq_normalGraphEmbedding hn C (C.graphPoint ⁻¹' E)]

private lemma measurableSet_preimage_graphPoint {C : BoundaryGraphChart n}
    (hprof : Continuous C.profile) {E : Set (EuclideanSpace ℝ (Fin n))} (hEm : MeasurableSet E) :
    MeasurableSet (C.graphPoint ⁻¹' E) :=
  hEm.preimage (continuous_graphPoint C hprof).measurable

/-- Graph-chart change of variables for `lintegral` with respect to
`TauCeti.PDE.euclideanSurfaceMeasure` on any measurable subset `E ⊆ ball C.center r₀`. -/
theorem lintegral_euclideanSurfaceMeasure_inter_ball_eq (hn : 0 < n) (C : BoundaryGraphChart n)
    {r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hr₀ : 0 < r₀) (hM : 0 ≤ M)
    (hprof : Differentiable ℝ C.profile) (hmatch : C.MatchesCylinder r₀ M Ω)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hEm : MeasurableSet E)
    (hE : E ⊆ Metric.ball C.center r₀) (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    ∫⁻ z in E, g z ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) =
      ∫⁻ y' in C.graphPoint ⁻¹' E,
        ENNReal.ofReal ‖C.inwardNormal y'‖ * g (C.graphPoint y') := by
  have hU_meas := measurableSet_preimage_graphPoint hprof.continuous hEm
  let e := (chartRigidEquiv hn C).symm
  change ∫⁻ z, g z ∂((TauCeti.PDE.euclideanSurfaceMeasure Ω).restrict E) = _
  rw [restrict_euclideanSurfaceMeasure_inter_ball_eq hn C hr₀ hM hmatch hEm hE]
  change ∫⁻ z in e '' (TauCeti.normalGraphEmbedding C.profile '' (C.graphPoint ⁻¹' E)),
      g z ∂μHE[n - 1] = _
  rw [← (measurePreserving_affineIsometryEquiv_hausdorff e (n - 1)).setLIntegral_comp_preimage_emb
      e.toHomeomorph.measurableEmbedding,
    e.injective.preimage_image]
  have hgraph :=
    TauCeti.lintegral_normalGraphEmbedding_image_eq_lintegral_sqrt_one_add_norm_fderiv_sq_mul
      (E := EuclideanSpace ℝ (Fin (n - 1))) hU_meas (fun y' _ ↦ hprof y') (fun w ↦ g (e w))
  rw [finrank_euclideanSpace_fin] at hgraph
  rw [hgraph]
  refine setLIntegral_congr_fun hU_meas fun y' _ ↦ ?_
  rw [norm_inwardNormal_eq_sqrt hn C y',
    graphPoint_eq_symm_normalGraphEmbedding hn C y']

/-- Integrability characterization on a chart-ball subset `E ⊆ ball C.center r₀` with respect to
`TauCeti.PDE.euclideanSurfaceMeasure Ω`. -/
theorem integrableOn_euclideanSurfaceMeasure_inter_ball_iff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hn : 0 < n) (C : BoundaryGraphChart n) {r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hr₀ : 0 < r₀) (hM : 0 ≤ M)
    (hprof : Differentiable ℝ C.profile) (hmatch : C.MatchesCylinder r₀ M Ω)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hEm : MeasurableSet E)
    (hE : E ⊆ Metric.ball C.center r₀) (g : EuclideanSpace ℝ (Fin n) → F) :
    IntegrableOn g E (TauCeti.PDE.euclideanSurfaceMeasure Ω) ↔
      IntegrableOn (fun y' ↦ ‖C.inwardNormal y'‖ • g (C.graphPoint y'))
        (C.graphPoint ⁻¹' E) volume := by
  have hU_meas := measurableSet_preimage_graphPoint hprof.continuous hEm
  let e := (chartRigidEquiv hn C).symm
  change Integrable g ((TauCeti.PDE.euclideanSurfaceMeasure Ω).restrict E) ↔ _
  rw [restrict_euclideanSurfaceMeasure_inter_ball_eq hn C hr₀ hM hmatch hEm hE]
  change IntegrableOn g (e '' (TauCeti.normalGraphEmbedding C.profile ''
      (C.graphPoint ⁻¹' E))) μHE[n - 1] ↔ _
  have h1 : IntegrableOn g (e '' (TauCeti.normalGraphEmbedding C.profile ''
        (C.graphPoint ⁻¹' E))) μHE[n - 1] ↔
      IntegrableOn (fun w ↦ g (e w)) (TauCeti.normalGraphEmbedding C.profile ''
        (C.graphPoint ⁻¹' E)) μHE[n - 1] := by
    rw [← (measurePreserving_affineIsometryEquiv_hausdorff e (n - 1)).integrableOn_comp_preimage
        e.toHomeomorph.measurableEmbedding,
      e.injective.preimage_image]
    exact Iff.rfl
  rw [h1]
  open TauCeti in
  have hgraph :=
    integrableOn_normalGraphEmbedding_image_iff_integrableOn_sqrt_one_add_norm_fderiv_sq_smul
      (E := EuclideanSpace ℝ (Fin (n - 1))) hU_meas (fun y' _ ↦ hprof y') (fun w ↦ g (e w))
  rw [finrank_euclideanSpace_fin] at hgraph
  rw [hgraph]
  refine integrableOn_congr_fun (fun y' _ ↦ ?_) hU_meas
  rw [norm_inwardNormal_eq_sqrt hn C y',
    graphPoint_eq_symm_normalGraphEmbedding hn C y']

/-- Graph-chart change of variables for Bochner integrals over a measurable subset
`E ⊆ ball C.center r₀`. -/
theorem integral_euclideanSurfaceMeasure_inter_ball_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hn : 0 < n) (C : BoundaryGraphChart n) {r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hr₀ : 0 < r₀) (hM : 0 ≤ M)
    (hprof : Differentiable ℝ C.profile) (hmatch : C.MatchesCylinder r₀ M Ω)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hEm : MeasurableSet E)
    (hE : E ⊆ Metric.ball C.center r₀) (g : EuclideanSpace ℝ (Fin n) → F) :
    ∫ z in E, g z ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) =
      ∫ y' in C.graphPoint ⁻¹' E,
        ‖C.inwardNormal y'‖ • g (C.graphPoint y') := by
  have hU_meas := measurableSet_preimage_graphPoint hprof.continuous hEm
  let e := (chartRigidEquiv hn C).symm
  change ∫ z, g z ∂((TauCeti.PDE.euclideanSurfaceMeasure Ω).restrict E) = _
  rw [restrict_euclideanSurfaceMeasure_inter_ball_eq hn C hr₀ hM hmatch hEm hE]
  change ∫ z in e '' (TauCeti.normalGraphEmbedding C.profile '' (C.graphPoint ⁻¹' E)),
      g z ∂μHE[n - 1] = _
  rw [← (measurePreserving_affineIsometryEquiv_hausdorff e (n - 1)).setIntegral_preimage_emb
      e.toHomeomorph.measurableEmbedding,
    e.injective.preimage_image]
  have hgraph :=
    TauCeti.integral_normalGraphEmbedding_image_eq_integral_sqrt_one_add_norm_fderiv_sq_smul
      (E := EuclideanSpace ℝ (Fin (n - 1))) hU_meas (fun y' _ ↦ hprof y') (fun w ↦ g (e w))
  rw [finrank_euclideanSpace_fin] at hgraph
  rw [hgraph]
  refine setIntegral_congr_fun hU_meas fun y' _ ↦ ?_
  rw [norm_inwardNormal_eq_sqrt hn C y',
    graphPoint_eq_symm_normalGraphEmbedding hn C y']

/-- Normal-Jacobian cancellation pairing on a $C^1$ graph chart: integrating
`⟪F (C.graphPoint y'), -C.inwardNormal y'⟫` over `C.graphPoint ⁻¹' E` equals the surface integral
of `⟪F x, c1OutwardNormal Ω x⟫` over `E`. -/
theorem integral_inwardNormal_eq_euclideanSurfaceMeasure {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {C : BoundaryGraphChart n} {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 ≤ M)
    (hcd : ContDiff ℝ 1 C.profile) (hmatch : C.MatchesCylinder r₀ M Ω)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hEm : MeasurableSet E)
    (hE : E ⊆ Metric.ball C.center r₀) (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    (∫ y' in C.graphPoint ⁻¹' E, ⟪F (C.graphPoint y'), -C.inwardNormal y'⟫_ℝ) =
      ∫ x in E,
        ⟪F x, TauCeti.PDE.c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω x⟫_ℝ
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim
  have hprof : Differentiable ℝ C.profile := hcd.differentiable one_ne_zero
  rw [integral_euclideanSurfaceMeasure_inter_ball_eq hn C hr₀ hM hprof hmatch hEm hE]
  have hU_meas : MeasurableSet (C.graphPoint ⁻¹' E) :=
    hEm.preimage (continuous_graphPoint C hprof.continuous).measurable
  refine setIntegral_congr_fun hU_meas fun y' hy' ↦ ?_
  have hball : C.graphPoint y' ∈ Metric.ball C.center r₀ := hE hy'
  have hnu := c1OutwardNormal_graphPoint_eq hΩ hr₀ hM hcd hmatch hball
  rw [hnu, BoundaryGraphChart.unitOutwardNormal_apply, smul_eq_mul, inner_neg_right,
    inner_neg_right, real_inner_smul_right]
  have hpos : 0 < ‖C.inwardNormal y'‖ := C.norm_inwardNormal_pos hn y'
  field_simp [hpos.ne']

end ChartSurfaceArea

section SurfaceMeasureBallBounds

variable {n : ℕ}

private lemma surfaceMeasure_univ_lt_top_of_isBoundedLipschitzDomain
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedLipschitzDomain Ω) :
    TauCeti.PDE.euclideanSurfaceMeasure Ω Set.univ < ⊤ := by
  rw [TauCeti.PDE.euclideanSurfaceMeasure_univ]
  have h := TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ
  rwa [TauCeti.PDE.euclideanSurfaceMeasure_apply Ω isClosed_frontier.measurableSet,
    Set.inter_self] at h

private lemma isFiniteMeasure_surfaceMeasure_of_isBoundedLipschitzDomain
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedLipschitzDomain Ω) :
    IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure Ω) :=
  ⟨surfaceMeasure_univ_lt_top_of_isBoundedLipschitzDomain hΩ⟩

private lemma volume_ball_euclidean (k : ℕ) [Nonempty (Fin k)]
    (p : EuclideanSpace ℝ (Fin k)) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball p r) =
      ENNReal.ofReal (r ^ k) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1) := by
  rw [EuclideanSpace.volume_ball (Fin k) p r,
    EuclideanSpace.volume_ball (Fin k) (0 : EuclideanSpace ℝ (Fin k)) 1,
    Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, ENNReal.ofReal_pow hr]

/-- Uniform $(n - 1)$-dimensional surface-measure upper bound $\sigma(B(x, r)) \le C r^{n - 1}$ on
every bounded Lipschitz domain in $\mathbb{R}^n$ ($n \ge 1$). -/
theorem exists_surfaceMeasure_ball_le_of_isBoundedLipschitzDomain
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedLipschitzDomain Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 ≤ r →
      (TauCeti.PDE.euclideanSurfaceMeasure Ω (Metric.ball x r)).toReal ≤ C * r ^ (n - 1) := by
  rcases isBoundedLipschitzDomain_iff.mp hΩ with ⟨_, r₀, M, hL⟩
  rcases hasLipschitzBoundary_iff.mp hL with ⟨hn, hr₀, hM, _, hcharts⟩
  have hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω Set.univ < ⊤ :=
    surfaceMeasure_univ_lt_top_of_isBoundedLipschitzDomain hΩ
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨(TauCeti.PDE.euclideanSurfaceMeasure Ω Set.univ).toReal + 1, by positivity,
      fun x r _ ↦ ?_⟩
    have hmeas_le : (TauCeti.PDE.euclideanSurfaceMeasure Ω (Metric.ball x r)).toReal ≤
        (TauCeti.PDE.euclideanSurfaceMeasure Ω Set.univ).toReal :=
      ENNReal.toReal_mono hfin.ne (measure_mono (Set.subset_univ _))
    simpa only [Nat.sub_self, pow_zero, mul_one] using
      hmeas_le.trans (le_add_of_nonneg_right zero_le_one)
  · have hn2 : 2 ≤ n := by omega
    have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
    let V₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1)
    let C_lip : ℝ := (M + 1) ^ (n - 1) * V₁
    let C_glob : ℝ := (TauCeti.PDE.euclideanSurfaceMeasure Ω Set.univ).toReal / (r₀ / 2) ^ (n - 1)
    let C : ℝ := max C_lip C_glob + 1
    have hC_pos : 0 < C := by positivity
    refine ⟨C, hC_pos, fun x r hr ↦ ?_⟩
    by_cases hlarge : r₀ / 2 ≤ r
    · have hr_half_pos : 0 < (r₀ / 2) ^ (n - 1) := pow_pos (half_pos hr₀) _
      have hpow : (r₀ / 2) ^ (n - 1) ≤ r ^ (n - 1) := pow_le_pow_left₀ (half_pos hr₀).le hlarge _
      have hmeas_le : (TauCeti.PDE.euclideanSurfaceMeasure Ω (Metric.ball x r)).toReal ≤
          (TauCeti.PDE.euclideanSurfaceMeasure Ω Set.univ).toReal :=
        ENNReal.toReal_mono hfin.ne (measure_mono (Set.subset_univ _))
      have hdiv : (TauCeti.PDE.euclideanSurfaceMeasure Ω Set.univ).toReal =
          C_glob * (r₀ / 2) ^ (n - 1) := by
        dsimp only [C_glob]
        rw [div_mul_cancel₀ _ hr_half_pos.ne']
      calc
        (TauCeti.PDE.euclideanSurfaceMeasure Ω (Metric.ball x r)).toReal
          ≤ C_glob * (r₀ / 2) ^ (n - 1) := hmeas_le.trans_eq hdiv
        _ ≤ C * r ^ (n - 1) := mul_le_mul ((le_max_right C_lip C_glob).trans (le_add_of_nonneg_right
            zero_le_one)) hpow (by positivity) hC_pos.le
    · push Not at hlarge
      by_cases hr0 : r = 0
      · subst hr0
        simp only [Metric.ball_zero, measure_empty, ENNReal.toReal_zero]
        positivity
      · by_cases hne : (Metric.ball x r ∩ frontier Ω).Nonempty
        · obtain ⟨z, hzx, hzf⟩ := hne
          obtain ⟨C_z, hC_cent, _, hC_lip, hC_match⟩ := hcharts z hzf
          have hball_sub : Metric.ball x r ⊆ Metric.ball C_z.center r₀ := by
            intro w hw
            rw [Metric.mem_ball] at hw hzx ⊢
            rw [hC_cent]
            have hzx' : dist x z < r := by simpa only [dist_comm] using hzx
            have hd : dist w z ≤ dist w x + dist x z := dist_triangle w x z
            linarith
          have hinter : Metric.ball x r ∩ frontier Ω =
              C_z.graphPoint '' (C_z.graphPoint ⁻¹' Metric.ball x r) :=
            inter_ball_frontier_eq_graphPoint hn C_z hr₀ hM.le hC_match hball_sub
          let p : EuclideanSpace ℝ (Fin (n - 1)) := tangentialCoord (C_z.toCoord x)
          have hpre_sub : C_z.graphPoint ⁻¹' Metric.ball x r ⊆ Metric.ball p r := by
            intro y' hy'
            rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hy'
            rw [Metric.mem_ball, dist_eq_norm]
            dsimp only [p]
            have hrot : C_z.toCoord (C_z.graphPoint y') - C_z.toCoord x =
                C_z.rotation (C_z.graphPoint y' - x) := by
              rw [BoundaryGraphChart.toCoord_apply, BoundaryGraphChart.toCoord_apply, ← map_sub,
                sub_sub_sub_cancel_right]
            have htan : tangentialCoord (C_z.toCoord (C_z.graphPoint y')) = y' := by
              rw [BoundaryGraphChart.graphPoint_apply, C_z.toCoord_fromCoord,
                tangentialCoord_euclideanSplitJoin]
            have hsub_eq : y' - tangentialCoord (C_z.toCoord x) =
                tangentialCoord (C_z.rotation (C_z.graphPoint y' - x)) := by
              conv_lhs => rw [← htan]
              rw [← hrot]
              ext i
              simp
            rw [hsub_eq]
            refine (norm_tangentialCoord_le _).trans_lt ?_
            rwa [C_z.rotation.norm_map]
          have hsub_img : Metric.ball x r ∩ frontier Ω ⊆ C_z.graphPoint '' Metric.ball p r :=
            hinter ▸ Set.image_mono hpre_sub
          let e := (chartRigidEquiv hn C_z).symm
          have he_img : C_z.graphPoint '' Metric.ball p r =
              e '' (TauCeti.normalGraphEmbedding C_z.profile '' Metric.ball p r) := by
            ext w
            simp only [Set.mem_image, graphPoint_eq_symm_normalGraphEmbedding hn C_z]
            constructor
            · rintro ⟨y', hy', rfl⟩
              exact ⟨TauCeti.normalGraphEmbedding C_z.profile y', ⟨y', hy', rfl⟩, rfl⟩
            · rintro ⟨u, ⟨y', hy', rfl⟩, rfl⟩
              exact ⟨y', hy', rfl⟩
          have hprof_lip : LipschitzWith M.toNNReal C_z.profile :=
            LipschitzWith.of_dist_le_mul fun a b ↦ by
              simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal M hM.le] using hC_lip a b
          have hgraph_le := hprof_lip.euclideanHausdorffMeasure_normalGraphEmbedding_image_le
            (Metric.ball p r)
          have hfin_rank : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n - 1))) = n - 1 :=
            finrank_euclideanSpace_fin
          rw [hfin_rank] at hgraph_le
          have hmeas_le : TauCeti.PDE.euclideanSurfaceMeasure Ω (Metric.ball x r) ≤
              (↑(M.toNNReal + 1) : ℝ≥0∞) ^ (n - 1) * volume (Metric.ball p r) := by
            rw [TauCeti.PDE.euclideanSurfaceMeasure_apply Ω measurableSet_ball]
            calc
              μHE[n - 1] (Metric.ball x r ∩ frontier Ω)
                ≤ μHE[n - 1] (C_z.graphPoint '' Metric.ball p r) := measure_mono hsub_img
              _ = μHE[n - 1]
                    (e '' (TauCeti.normalGraphEmbedding C_z.profile '' Metric.ball p r)) := by
                  rw [he_img]
              _ = μHE[n - 1] (TauCeti.normalGraphEmbedding C_z.profile '' Metric.ball p r) :=
                  e.isometry.euclideanHausdorffMeasure_image _
              _ ≤ (↑(M.toNNReal + 1) : ℝ≥0∞) ^ (n - 1) * volume (Metric.ball p r) := hgraph_le
          have hrhs_lt : (↑(M.toNNReal + 1) : ℝ≥0∞) ^ (n - 1) * volume (Metric.ball p r) < ⊤ :=
            ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) measure_ball_lt_top
          have htoReal := ENNReal.toReal_mono hrhs_lt.ne hmeas_le
          rw [volume_ball_euclidean (n - 1) p hr, ENNReal.toReal_mul, ENNReal.toReal_mul,
            ENNReal.toReal_pow, ENNReal.coe_toReal, NNReal.coe_add, NNReal.coe_one,
            Real.coe_toNNReal M hM.le, ENNReal.toReal_ofReal (pow_nonneg hr _)] at htoReal
          have hV₁_eq : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1)).toReal = V₁ :=
            rfl
          rw [hV₁_eq] at htoReal
          have hring : (M + 1) ^ (n - 1) * (r ^ (n - 1) * V₁) = C_lip * r ^ (n - 1) := by
            dsimp only [C_lip]; ring
          rw [hring] at htoReal
          exact htoReal.trans (mul_le_mul_of_nonneg_right
            ((le_max_left C_lip C_glob).trans (le_add_of_nonneg_right zero_le_one))
            (pow_nonneg hr _))
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          rw [TauCeti.PDE.euclideanSurfaceMeasure_apply Ω measurableSet_ball, hne, measure_empty,
            ENNReal.toReal_zero]
          positivity

/-- Uniform $(n - 1)$-dimensional surface-measure upper bound $\sigma(B(x, r)) \le C r^{n - 1}$ on
every bounded $C^{1,\alpha}$ domain in $\mathbb{R}^n$. -/
theorem exists_surfaceMeasure_ball_le_of_isBoundedCkHolderDomain {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 ≤ r →
      (TauCeti.PDE.euclideanSurfaceMeasure Ω (Metric.ball x r)).toReal ≤ C * r ^ (n - 1) :=
  exists_surfaceMeasure_ball_le_of_isBoundedLipschitzDomain hΩ.isBoundedLipschitzDomain

end SurfaceMeasureBallBounds

section WeaklySingularIntegrals

variable {n : ℕ}

private lemma surfaceMeasure_singleton_eq_zero (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedLipschitzDomain Ω)
    (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.PDE.euclideanSurfaceMeasure Ω {x} = 0 := by
  obtain ⟨C, _, hC⟩ := exists_surfaceMeasure_ball_le_of_isBoundedLipschitzDomain hΩ
  have := isFiniteMeasure_surfaceMeasure_of_isBoundedLipschitzDomain hΩ
  suffices h0 : (TauCeti.PDE.euclideanSurfaceMeasure Ω {x}).toReal = 0 from
    ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right (measure_ne_top _ _)
  have hle : ∀ ε : ℝ, 0 < ε →
      (TauCeti.PDE.euclideanSurfaceMeasure Ω {x}).toReal ≤ C * ε ^ (n - 1) := fun ε hε ↦ by
    have hsub : ({x} : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.ball x ε :=
      Set.singleton_subset_iff.mpr (Metric.mem_ball_self hε)
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans (hC x hε.le)
  have htend : Filter.Tendsto (fun k : ℕ ↦ C * ((1 : ℝ) / ((k : ℝ) + 1)) ^ (n - 1))
      Filter.atTop (𝓝 0) := by
    have hinv : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hpow : Filter.Tendsto (fun k : ℕ ↦ ((1 : ℝ) / ((k : ℝ) + 1)) ^ (n - 1))
        Filter.atTop (𝓝 (0 ^ (n - 1))) := hinv.pow (n - 1)
    have hn1 : n - 1 ≠ 0 := by omega
    rw [zero_pow hn1] at hpow
    simpa only [mul_zero] using hpow.const_mul C
  have hle0 : (TauCeti.PDE.euclideanSurfaceMeasure Ω {x}).toReal ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend (Filter.Eventually.of_forall fun k : ℕ ↦
      hle ((1 : ℝ) / ((k : ℝ) + 1)) (one_div_pos.mpr (Nat.cast_add_one_pos k)))
  exact le_antisymm hle0 ENNReal.toReal_nonneg

private lemma ball_diff_singleton_subset_dyadic (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    Metric.ball x δ \ {x} ⊆
      ⋃ k : ℕ, Metric.ball x (δ / (2 : ℝ) ^ k) \ Metric.ball x (δ / (2 : ℝ) ^ (k + 1)) := by
  intro y ⟨hyb, hyx⟩
  rw [Metric.mem_ball] at hyb
  have hpos : 0 < dist y x := dist_pos.mpr (by simpa [Set.mem_singleton_iff] using hyx)
  have hex : ∃ k : ℕ, δ / (2 : ℝ) ^ (k + 1) ≤ dist y x := by
    have htend : Filter.Tendsto (fun k : ℕ ↦ δ * ((1 / 2 : ℝ) ^ (k + 1))) Filter.atTop (𝓝 0) := by
      have h0 : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) Filter.atTop (𝓝 0) :=
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 1))
      simpa only [mul_zero] using h0.const_mul δ
    obtain ⟨k, hk⟩ := (htend.eventually (eventually_le_nhds hpos)).exists
    refine ⟨k, ?_⟩
    simpa [div_eq_mul_inv, one_div, inv_pow] using hk
  classical
  refine Set.mem_iUnion.mpr ⟨Nat.find hex, ?_, ?_⟩
  · rw [Metric.mem_ball]
    rcases Nat.eq_zero_or_pos (Nat.find hex) with hk0 | hkpos
    · rw [hk0]; simpa using hyb
    · have hm := Nat.find_min hex (Nat.sub_lt hkpos zero_lt_one)
      push Not at hm
      have hk1 : Nat.find hex - 1 + 1 = Nat.find hex := Nat.sub_add_cancel hkpos
      rwa [hk1] at hm
  · rw [Metric.mem_ball, not_lt]
    exact Nat.find_spec hex

private lemma compl_ball_subset_dyadic (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    (Metric.ball x r)ᶜ ⊆
      ⋃ k : ℕ, Metric.ball x (r * (2 : ℝ) ^ (k + 1)) \ Metric.ball x (r * (2 : ℝ) ^ k) := by
  intro y hy
  rw [Set.mem_compl_iff, Metric.mem_ball, not_lt] at hy
  have hex : ∃ k : ℕ, dist y x < r * (2 : ℝ) ^ (k + 1) := by
    have htend : Filter.Tendsto (fun k : ℕ ↦ r * (2 : ℝ) ^ (k + 1)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hr
        ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp (tendsto_add_atTop_nat 1))
    exact (htend.eventually_gt_atTop (dist y x)).exists
  classical
  refine Set.mem_iUnion.mpr ⟨Nat.find hex, ?_, ?_⟩
  · rw [Metric.mem_ball]
    exact Nat.find_spec hex
  · rw [Metric.mem_ball, not_lt]
    rcases Nat.eq_zero_or_pos (Nat.find hex) with hk0 | hkpos
    · rw [hk0]; simpa using hy
    · have hm := Nat.find_min hex (Nat.sub_lt hkpos zero_lt_one)
      push Not at hm
      have hk1 : Nat.find hex - 1 + 1 = Nat.find hex := Nat.sub_add_cancel hkpos
      rwa [hk1] at hm

/-- Uniform small-ball integral estimate for weakly singular kernels on a bounded Lipschitz domain:
for `2 ≤ n` and `0 ≤ β < n - 1`, `‖x - y‖^(-β)` is integrable on `ball x δ` with integral bounded
by `C * δ^(n - 1 - β)`, with `C` independent of `x` and `δ > 0`. -/
theorem exists_integral_norm_sub_rpow_neg_ball_le (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedLipschitzDomain Ω)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < (n : ℝ) - 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : EuclideanSpace ℝ (Fin n)) {δ : ℝ}, 0 < δ →
      IntegrableOn (fun y ↦ ‖x - y‖ ^ (-β)) (Metric.ball x δ)
        (TauCeti.PDE.euclideanSurfaceMeasure Ω) ∧
      ∫ y in Metric.ball x δ, ‖x - y‖ ^ (-β) ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) ≤
        C * δ ^ ((n : ℝ) - 1 - β) := by
  obtain ⟨C_σ, hC_σ_pos, hσ_ball⟩ := exists_surfaceMeasure_ball_le_of_isBoundedLipschitzDomain hΩ
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω
  have : IsFiniteMeasure σ := isFiniteMeasure_surfaceMeasure_of_isBoundedLipschitzDomain hΩ
  let q : ℝ := (2 : ℝ) ^ (β - ((n : ℝ) - 1))
  have hq_lt : q < 1 := by
    have hexp : β - ((n : ℝ) - 1) < 0 := sub_neg.mpr hβ₁
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hexp
  have hq_nn : 0 ≤ q := by positivity
  let C : ℝ := C_σ * (2 : ℝ) ^ β / (1 - q)
  have hC_pos : 0 < C := by
    have : 0 < 1 - q := sub_pos.mpr hq_lt
    positivity
  refine ⟨C, hC_pos, fun x δ hδ ↦ ?_⟩
  have hmeas_fun : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ ^ (-β)) :=
    (continuous_const.sub continuous_id).norm.measurable.pow_const (-β)
  have hsing : σ {x} = 0 := surfaceMeasure_singleton_eq_zero hn hΩ x
  have hball_ae : (Metric.ball x δ : Set _) ≤ᵐ[σ]
      ((⋃ k : ℕ, Metric.ball x (δ / (2 : ℝ) ^ k) \ Metric.ball x (δ / (2 : ℝ) ^ (k + 1))) :
        Set _) := by
    rw [ae_subset]
    have hsub : (Metric.ball x δ \ ⋃ k : ℕ,
        Metric.ball x (δ / (2 : ℝ) ^ k) \ Metric.ball x (δ / (2 : ℝ) ^ (k + 1))) ⊆ {x} := by
      intro y ⟨hyb, hyn⟩
      by_contra hyx
      exact hyn (ball_diff_singleton_subset_dyadic x δ ⟨hyb, hyx⟩)
    exact measure_mono_null hsub hsing
  have hlint_le : ∫⁻ y in Metric.ball x δ, ENNReal.ofReal (‖x - y‖ ^ (-β)) ∂σ ≤
      ENNReal.ofReal (C * δ ^ ((n : ℝ) - 1 - β)) := by
    have h1 : ∫⁻ y in Metric.ball x δ, ENNReal.ofReal (‖x - y‖ ^ (-β)) ∂σ ≤
        ∫⁻ y in ⋃ k : ℕ,
            Metric.ball x (δ / (2 : ℝ) ^ k) \ Metric.ball x (δ / (2 : ℝ) ^ (k + 1)),
          ENNReal.ofReal (‖x - y‖ ^ (-β)) ∂σ :=
      lintegral_mono' (Measure.restrict_mono_ae hball_ae) le_rfl
    have h2 : ∫⁻ y in ⋃ k : ℕ,
          Metric.ball x (δ / (2 : ℝ) ^ k) \ Metric.ball x (δ / (2 : ℝ) ^ (k + 1)),
          ENNReal.ofReal (‖x - y‖ ^ (-β)) ∂σ ≤
        ∑' k : ℕ, ∫⁻ y in Metric.ball x (δ / (2 : ℝ) ^ k) \ Metric.ball x (δ / (2 : ℝ) ^ (k + 1)),
          ENNReal.ofReal (‖x - y‖ ^ (-β)) ∂σ :=
      lintegral_iUnion_le _ _
    have hterm : ∀ k : ℕ,
        ∫⁻ y in Metric.ball x (δ / (2 : ℝ) ^ k) \ Metric.ball x (δ / (2 : ℝ) ^ (k + 1)),
          ENNReal.ofReal (‖x - y‖ ^ (-β)) ∂σ ≤
        ENNReal.ofReal (C_σ * (2 : ℝ) ^ β * δ ^ ((n : ℝ) - 1 - β)) * (ENNReal.ofReal q) ^ k := by
      intro k
      let A_k := Metric.ball x (δ / (2 : ℝ) ^ k) \ Metric.ball x (δ / (2 : ℝ) ^ (k + 1))
      have hA_meas : MeasurableSet A_k := measurableSet_ball.diff measurableSet_ball
      have hpt : ∀ y ∈ A_k, ‖x - y‖ ^ (-β) ≤ (δ / (2 : ℝ) ^ (k + 1)) ^ (-β) := by
        intro y ⟨_, hyn⟩
        rw [Metric.mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at hyn
        have hpos : 0 < δ / (2 : ℝ) ^ (k + 1) := by positivity
        exact Real.rpow_le_rpow_of_nonpos hpos hyn (neg_nonpos.mpr hβ₀)
      have hmono_int : ∫⁻ y in A_k, ENNReal.ofReal (‖x - y‖ ^ (-β)) ∂σ ≤
          ∫⁻ _ in A_k, ENNReal.ofReal ((δ / (2 : ℝ) ^ (k + 1)) ^ (-β)) ∂σ :=
        setLIntegral_mono' hA_meas fun y hy ↦ ENNReal.ofReal_le_ofReal (hpt y hy)
      rw [setLIntegral_const] at hmono_int
      have hσ_le : σ A_k ≤ ENNReal.ofReal (C_σ * (δ / (2 : ℝ) ^ k) ^ (n - 1)) := by
        have h1' : σ A_k ≤ σ (Metric.ball x (δ / (2 : ℝ) ^ k)) := measure_mono Set.sdiff_subset
        have h2' : σ (Metric.ball x (δ / (2 : ℝ) ^ k)) =
            ENNReal.ofReal (σ (Metric.ball x (δ / (2 : ℝ) ^ k))).toReal :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        exact h1'.trans (h2'.trans_le (ENNReal.ofReal_le_ofReal (hσ_ball x (by positivity))))
      refine hmono_int.trans ((mul_le_mul' le_rfl hσ_le).trans_eq ?_)
      rw [← ENNReal.ofReal_pow hq_nn, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        simpa using Nat.cast_sub (by omega : 1 ≤ n)
      rw [← Real.rpow_natCast (δ / (2 : ℝ) ^ k) (n - 1), hn1,
        Real.div_rpow hδ.le (by positivity), Real.div_rpow hδ.le (by positivity),
        ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_natCast (2 : ℝ) (k + 1),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
        div_eq_mul_inv, div_eq_mul_inv,
        ← Real.rpow_neg (by positivity), ← Real.rpow_neg (by positivity)]
      have hqpow : q ^ k = (2 : ℝ) ^ ((k : ℝ) * (β - ((n : ℝ) - 1))) := by
        dsimp only [q]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (β - ((n : ℝ) - 1))) k, ← Real.rpow_mul (by positivity)]
        ring_nf
      rw [hqpow]
      have hδ_pow : δ ^ (-β) * δ ^ ((n : ℝ) - 1) = δ ^ ((n : ℝ) - 1 - β) := by
        rw [← Real.rpow_add hδ]; congr 1; ring
      have h2_pow : (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * -β)) * (2 : ℝ) ^ (-((k : ℝ) * ((n : ℝ) - 1))) =
          (2 : ℝ) ^ β * (2 : ℝ) ^ ((k : ℝ) * (β - ((n : ℝ) - 1))) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; push_cast; ring
      calc
        δ ^ (-β) * (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * -β)) *
            (C_σ * (δ ^ ((n : ℝ) - 1) * (2 : ℝ) ^ (-((k : ℝ) * ((n : ℝ) - 1)))))
          = C_σ * (δ ^ (-β) * δ ^ ((n : ℝ) - 1)) *
              ((2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * -β)) *
                (2 : ℝ) ^ (-((k : ℝ) * ((n : ℝ) - 1)))) := by ring
        _ = C_σ * δ ^ ((n : ℝ) - 1 - β) *
              ((2 : ℝ) ^ β * (2 : ℝ) ^ ((k : ℝ) * (β - ((n : ℝ) - 1)))) := by rw [hδ_pow, h2_pow]
        _ = C_σ * (2 : ℝ) ^ β * δ ^ ((n : ℝ) - 1 - β) *
              (2 : ℝ) ^ ((k : ℝ) * (β - ((n : ℝ) - 1))) := by ring
    have hsum : ∑' k : ℕ,
          ENNReal.ofReal (C_σ * (2 : ℝ) ^ β * δ ^ ((n : ℝ) - 1 - β)) * (ENNReal.ofReal q) ^ k =
        ENNReal.ofReal (C * δ ^ ((n : ℝ) - 1 - β)) := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub 1 hq_nn, ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hq_lt),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp only [C]
      ring
    exact h1.trans (h2.trans ((tsum_le_tsum hterm).trans_eq hsum))
  have hint : IntegrableOn (fun y ↦ ‖x - y‖ ^ (-β)) (Metric.ball x δ) σ := by
    refine ⟨hmeas_fun.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine (lintegral_mono fun y ↦ ?_).trans_lt (hlint_le.trans_lt ENNReal.ofReal_lt_top)
    have hnn : 0 ≤ ‖x - y‖ ^ (-β) := Real.rpow_nonneg (norm_nonneg _) _
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn]
  refine ⟨hint, ?_⟩
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  have heq : ENNReal.ofReal (∫ y in Metric.ball x δ, ‖x - y‖ ^ (-β) ∂σ) =
      ∫⁻ y in Metric.ball x δ, ENNReal.ofReal (‖x - y‖ ^ (-β)) ∂σ :=
    ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun y ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have hpos_int : 0 ≤ ∫ y in Metric.ball x δ, ‖x - y‖ ^ (-β) ∂σ :=
    setIntegral_nonneg measurableSet_ball fun y _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rwa [← heq, ENNReal.toReal_ofReal hpos_int] at hreal

/-- Global integrability and uniform $L^1(\partial\Omega)$ bound for `y ↦ ‖x - y‖^(-β)` on a
bounded Lipschitz domain (`2 ≤ n`, `0 ≤ β < n - 1`). -/
theorem integrable_norm_sub_rpow_neg_surfaceMeasure (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedLipschitzDomain Ω)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < (n : ℝ) - 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : EuclideanSpace ℝ (Fin n),
      Integrable (fun y ↦ ‖x - y‖ ^ (-β)) (TauCeti.PDE.euclideanSurfaceMeasure Ω) ∧
      ∫ y, ‖x - y‖ ^ (-β) ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) ≤ C := by
  obtain ⟨C₁, hC₁, hball⟩ := exists_integral_norm_sub_rpow_neg_ball_le hn hΩ hβ₀ hβ₁
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω
  have : IsFiniteMeasure σ := isFiniteMeasure_surfaceMeasure_of_isBoundedLipschitzDomain hΩ
  let C : ℝ := C₁ + (σ Set.univ).toReal + 1
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun x ↦ ?_⟩
  obtain ⟨hint_ball, hle_ball⟩ := hball x one_pos
  have hmeas_fun : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ ^ (-β)) :=
    (continuous_const.sub continuous_id).norm.measurable.pow_const (-β)
  have hint_compl : IntegrableOn (fun y ↦ ‖x - y‖ ^ (-β)) (Metric.ball x 1)ᶜ σ := by
    refine IntegrableOn.of_bound (measure_lt_top _ _) hmeas_fun.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
    rw [Set.mem_compl_iff, Metric.mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at hy
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact (Real.rpow_le_rpow_of_nonpos one_pos hy (neg_nonpos.mpr hβ₀)).trans_eq (Real.one_rpow _)
  have hint : Integrable (fun y ↦ ‖x - y‖ ^ (-β)) σ := by
    have hunion := integrableOn_union.mpr ⟨hint_ball, hint_compl⟩
    rwa [Set.union_compl_self, integrableOn_univ] at hunion
  refine ⟨hint, ?_⟩
  have hsplit := integral_add_compl (s := Metric.ball x 1) measurableSet_ball hint
  have hle_compl : ∫ y in (Metric.ball x 1)ᶜ, ‖x - y‖ ^ (-β) ∂σ ≤ (σ Set.univ).toReal := by
    have hbd : ∀ y ∈ (Metric.ball x 1)ᶜ, ‖x - y‖ ^ (-β) ≤ (1 : ℝ) := fun y hy ↦ by
      rw [Set.mem_compl_iff, Metric.mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at hy
      exact (Real.rpow_le_rpow_of_nonpos one_pos hy (neg_nonpos.mpr hβ₀)).trans_eq (Real.one_rpow _)
    have hmono := setIntegral_mono_on hint_compl (integrableOn_const (measure_ne_top _ _))
      measurableSet_ball.compl hbd
    refine hmono.trans ?_
    simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
  rw [← hsplit]
  have hball_le' : ∫ y in Metric.ball x 1, ‖x - y‖ ^ (-β) ∂σ ≤ C₁ := by
    simpa only [Real.one_rpow, mul_one] using hle_ball
  linarith

/-- Uniform exterior-ball integral estimate for mildly hypersingular kernels on a bounded Lipschitz
domain: for `2 ≤ n`, `n - 1 < γ`, and `r > 0`, `‖x - y‖^(-γ)` is integrable on `(ball x r)ᶜ` with
integral bounded by `C * r^(n - 1 - γ)`. -/
theorem exists_integral_norm_sub_rpow_neg_compl_ball_le (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedLipschitzDomain Ω)
    {γ : ℝ} (hγ : (n : ℝ) - 1 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
      IntegrableOn (fun y ↦ ‖x - y‖ ^ (-γ)) (Metric.ball x r)ᶜ
        (TauCeti.PDE.euclideanSurfaceMeasure Ω) ∧
      ∫ y in (Metric.ball x r)ᶜ, ‖x - y‖ ^ (-γ) ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) ≤
        C * r ^ ((n : ℝ) - 1 - γ) := by
  obtain ⟨C_σ, hC_σ_pos, hσ_ball⟩ := exists_surfaceMeasure_ball_le_of_isBoundedLipschitzDomain hΩ
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω
  have : IsFiniteMeasure σ := isFiniteMeasure_surfaceMeasure_of_isBoundedLipschitzDomain hΩ
  have hγ_pos : 0 < γ := by
    have : (1 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    linarith
  let q : ℝ := (2 : ℝ) ^ ((n : ℝ) - 1 - γ)
  have hq_lt : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hγ)
  have hq_nn : 0 ≤ q := by positivity
  let C : ℝ := C_σ * (2 : ℝ) ^ (n - 1) / (1 - q)
  have hC_pos : 0 < C := by
    have : 0 < 1 - q := sub_pos.mpr hq_lt
    positivity
  refine ⟨C, hC_pos, fun x r hr ↦ ?_⟩
  have hmeas_fun : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ ^ (-γ)) :=
    (continuous_const.sub continuous_id).norm.measurable.pow_const (-γ)
  have hint : IntegrableOn (fun y ↦ ‖x - y‖ ^ (-γ)) (Metric.ball x r)ᶜ σ := by
    refine IntegrableOn.of_bound (measure_lt_top _ _) hmeas_fun.aestronglyMeasurable
      (r ^ (-γ)) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
    rw [Set.mem_compl_iff, Metric.mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at hy
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow_of_nonpos hr hy (neg_nonpos.mpr hγ_pos.le)
  have hlint_le : ∫⁻ y in (Metric.ball x r)ᶜ, ENNReal.ofReal (‖x - y‖ ^ (-γ)) ∂σ ≤
      ENNReal.ofReal (C * r ^ ((n : ℝ) - 1 - γ)) := by
    have h1 := lintegral_mono_set (μ := σ) (f := fun y ↦ ENNReal.ofReal (‖x - y‖ ^ (-γ)))
      (compl_ball_subset_dyadic x hr)
    have h2 : ∫⁻ y in ⋃ k : ℕ,
          Metric.ball x (r * (2 : ℝ) ^ (k + 1)) \ Metric.ball x (r * (2 : ℝ) ^ k),
          ENNReal.ofReal (‖x - y‖ ^ (-γ)) ∂σ ≤
        ∑' k : ℕ, ∫⁻ y in Metric.ball x (r * (2 : ℝ) ^ (k + 1)) \ Metric.ball x (r * (2 : ℝ) ^ k),
          ENNReal.ofReal (‖x - y‖ ^ (-γ)) ∂σ :=
      lintegral_iUnion_le _ _
    have hterm : ∀ k : ℕ,
        ∫⁻ y in Metric.ball x (r * (2 : ℝ) ^ (k + 1)) \ Metric.ball x (r * (2 : ℝ) ^ k),
          ENNReal.ofReal (‖x - y‖ ^ (-γ)) ∂σ ≤
        ENNReal.ofReal (C_σ * (2 : ℝ) ^ (n - 1) * r ^ ((n : ℝ) - 1 - γ)) *
          (ENNReal.ofReal q) ^ k := by
      intro k
      let A_k := Metric.ball x (r * (2 : ℝ) ^ (k + 1)) \ Metric.ball x (r * (2 : ℝ) ^ k)
      have hA_meas : MeasurableSet A_k := measurableSet_ball.diff measurableSet_ball
      have hpt : ∀ y ∈ A_k, ‖x - y‖ ^ (-γ) ≤ (r * (2 : ℝ) ^ k) ^ (-γ) := by
        intro y ⟨_, hyn⟩
        rw [Metric.mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at hyn
        exact Real.rpow_le_rpow_of_nonpos (by positivity) hyn (neg_nonpos.mpr hγ_pos.le)
      have hmono_int : ∫⁻ y in A_k, ENNReal.ofReal (‖x - y‖ ^ (-γ)) ∂σ ≤
          ∫⁻ _ in A_k, ENNReal.ofReal ((r * (2 : ℝ) ^ k) ^ (-γ)) ∂σ :=
        setLIntegral_mono' hA_meas fun y hy ↦ ENNReal.ofReal_le_ofReal (hpt y hy)
      rw [setLIntegral_const] at hmono_int
      have hσ_le : σ A_k ≤ ENNReal.ofReal (C_σ * (r * (2 : ℝ) ^ (k + 1)) ^ (n - 1)) := by
        have h1' : σ A_k ≤ σ (Metric.ball x (r * (2 : ℝ) ^ (k + 1))) :=
          measure_mono Set.sdiff_subset
        have h2' : σ (Metric.ball x (r * (2 : ℝ) ^ (k + 1))) =
            ENNReal.ofReal (σ (Metric.ball x (r * (2 : ℝ) ^ (k + 1)))).toReal :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        exact h1'.trans (h2'.trans_le (ENNReal.ofReal_le_ofReal (hσ_ball x (by positivity))))
      refine hmono_int.trans ((mul_le_mul' le_rfl hσ_le).trans_eq ?_)
      rw [← ENNReal.ofReal_pow hq_nn, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        simpa using Nat.cast_sub (by omega : 1 ≤ n)
      rw [Real.mul_rpow hr.le (by positivity), ← Real.rpow_natCast (2 : ℝ) k,
        ← Real.rpow_mul (by positivity), mul_pow, pow_succ, ← Real.rpow_natCast (r : ℝ) (n - 1),
        hn1]
      have hpow_2 : ((2 : ℝ) ^ k * 2) ^ (n - 1) =
          (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ ((k : ℝ) * ((n : ℝ) - 1)) := by
        rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ k) (n - 1), ← Real.rpow_natCast (2 : ℝ) k,
          ← Real.rpow_mul (by positivity), hn1, mul_comm]
      have hqpow : q ^ k = (2 : ℝ) ^ ((k : ℝ) * ((n : ℝ) - 1 - γ)) := by
        dsimp only [q]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) - 1 - γ)) k,
          ← Real.rpow_mul (by positivity)]
        ring_nf
      rw [hqpow, hpow_2]
      have hr_pow : r ^ (-γ) * r ^ ((n : ℝ) - 1) = r ^ ((n : ℝ) - 1 - γ) := by
        rw [← Real.rpow_add hr]; congr 1; ring
      have h2_pow : (2 : ℝ) ^ ((k : ℝ) * (-γ)) * (2 : ℝ) ^ ((k : ℝ) * ((n : ℝ) - 1)) =
          (2 : ℝ) ^ ((k : ℝ) * ((n : ℝ) - 1 - γ)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      calc
        r ^ (-γ) * (2 : ℝ) ^ ((k : ℝ) * (-γ)) *
            (C_σ * (r ^ ((n : ℝ) - 1) * ((2 : ℝ) ^ (n - 1) *
              (2 : ℝ) ^ ((k : ℝ) * ((n : ℝ) - 1)))))
          = C_σ * (2 : ℝ) ^ (n - 1) * (r ^ (-γ) * r ^ ((n : ℝ) - 1)) *
              ((2 : ℝ) ^ ((k : ℝ) * (-γ)) * (2 : ℝ) ^ ((k : ℝ) * ((n : ℝ) - 1))) := by ring
        _ = C_σ * (2 : ℝ) ^ (n - 1) * r ^ ((n : ℝ) - 1 - γ) *
              (2 : ℝ) ^ ((k : ℝ) * ((n : ℝ) - 1 - γ)) := by rw [hr_pow, h2_pow]
    have hsum : ∑' k : ℕ,
          ENNReal.ofReal (C_σ * (2 : ℝ) ^ (n - 1) * r ^ ((n : ℝ) - 1 - γ)) *
            (ENNReal.ofReal q) ^ k =
        ENNReal.ofReal (C * r ^ ((n : ℝ) - 1 - γ)) := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub 1 hq_nn, ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hq_lt),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp only [C]
      ring
    exact h1.trans (h2.trans ((tsum_le_tsum hterm).trans_eq hsum))
  refine ⟨hint, ?_⟩
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  have heq : ENNReal.ofReal (∫ y in (Metric.ball x r)ᶜ, ‖x - y‖ ^ (-γ) ∂σ) =
      ∫⁻ y in (Metric.ball x r)ᶜ, ENNReal.ofReal (‖x - y‖ ^ (-γ)) ∂σ :=
    ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun y ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have hpos_int : 0 ≤ ∫ y in (Metric.ball x r)ᶜ, ‖x - y‖ ^ (-γ) ∂σ :=
    setIntegral_nonneg measurableSet_ball.compl fun y _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rwa [← heq, ENNReal.toReal_ofReal hpos_int] at hreal

end WeaklySingularIntegrals

section SmoothPartitionOfUnity

private lemma telescoping_product_identity {E : Type*} (η : ℕ → E → ℝ) (x : E) :
    ∀ k : ℕ,
      1 - ∑ j ∈ Finset.range k, η j x * ∏ l ∈ Finset.range j, (1 - η l x) =
        ∏ j ∈ Finset.range k, (1 - η j x)
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, Finset.prod_range_succ, sub_add_eq_sub_sub,
      telescoping_product_identity η x k]
    ring

private lemma contDiff_finset_range_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ∞ω} (f : ℕ → E → ℝ) (hf : ∀ l, ContDiff ℝ m (f l)) :
    ∀ k : ℕ, ContDiff ℝ m fun x ↦ ∏ l ∈ Finset.range k, f l x
  | 0 => by simpa using contDiff_const
  | k + 1 => by
    simpa only [Finset.prod_range_succ] using (contDiff_finset_range_prod f hf k).mul (hf k)

/-- Finite smooth compactly supported partition of unity subordinate to any finite open cover of
a compact subset of a finite-dimensional normed space. -/
theorem exists_contDiff_partitionOfUnity_of_isCompact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) {m : ℕ}
    {U : Fin m → Set E} (hU_open : ∀ i, IsOpen (U i)) (hcov : K ⊆ ⋃ i, U i) :
    ∃ ψ : Fin m → E → ℝ,
      (∀ i, ContDiff ℝ ∞ (ψ i)) ∧
      (∀ i, HasCompactSupport (ψ i)) ∧
      (∀ i, tsupport (ψ i) ⊆ U i) ∧
      (∀ i x, 0 ≤ ψ i x ∧ ψ i x ≤ 1) ∧
      (∀ x ∈ K, ∑ i : Fin m, ψ i x = 1) := by
  have hball : ∀ x ∈ K, ∃ i : Fin m, ∃ δ : ℝ, 0 < δ ∧ Metric.closedBall x δ ⊆ U i := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hx)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU_open i) x hi
    exact ⟨i, ε / 2, half_pos hε, (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball⟩
  choose i_of δ_of hδ_pos hδ_sub using fun x : K ↦ hball x.1 x.2
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K ↦ Metric.ball x.1 (δ_of x))
    (fun _ ↦ Metric.isOpen_ball)
    (fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hδ_pos ⟨z, hz⟩)⟩)
  let K_i : Fin m → Set E := fun i ↦
    ⋃ x ∈ t.filter (fun y ↦ i_of y = i), Metric.closedBall x.1 (δ_of x)
  have hK_i_comp : ∀ i, IsCompact (K_i i) := fun i ↦
    (t.filter (fun y ↦ i_of y = i)).isCompact_biUnion fun x _ ↦ isCompact_closedBall x.1 (δ_of x)
  have hK_i_sub : ∀ i, K_i i ⊆ U i := fun i z hz ↦ by
    rcases Set.mem_iUnion₂.mp hz with ⟨x, hx, hzx⟩
    rw [Finset.mem_filter] at hx
    exact hx.2 ▸ hδ_sub x hzx
  have hK_cov : K ⊆ ⋃ i, K_i i := fun z hz ↦ by
    rcases Set.mem_iUnion₂.mp (ht hz) with ⟨x, hxt, hzx⟩
    refine Set.mem_iUnion.mpr
      ⟨i_of x, Set.mem_iUnion₂.mpr ⟨x, ?_, Metric.ball_subset_closedBall hzx⟩⟩
    exact Finset.mem_filter.mpr ⟨hxt, rfl⟩
  choose η hη_cd hη_rng hη_int hη_cs hη_tsupp using
    fun i : Fin m ↦ (hK_i_comp i).exists_contDiff_cutoff (hU_open i) (hK_i_sub i)
  let ηNat : ℕ → E → ℝ := fun j x ↦ if hj : j < m then η ⟨j, hj⟩ x else 0
  let ψ : Fin m → E → ℝ := fun i x ↦ η i x * ∏ l ∈ Finset.range i.1, (1 - ηNat l x)
  have hηNat_cd : ∀ l : ℕ, ContDiff ℝ ∞ (fun x ↦ 1 - ηNat l x) := fun l ↦ by
    by_cases hl : l < m
    · have heq : (fun x ↦ 1 - ηNat l x) = fun x ↦ 1 - η ⟨l, hl⟩ x := by
        ext x; simp [ηNat, hl]
      rw [heq]
      exact contDiff_const.sub (hη_cd ⟨l, hl⟩)
    · have heq : (fun x ↦ 1 - ηNat l x) = fun _ ↦ 1 := by
        ext x; simp [ηNat, hl]
      rw [heq]
      exact contDiff_const
  refine ⟨ψ, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (hη_cd i).mul (contDiff_finset_range_prod (fun l x ↦ 1 - ηNat l x) hηNat_cd i.1)
  · intro i
    exact (hη_cs i).mul_right
  · intro i
    exact (tsupport_mul_subset_left (f := η i)).trans (hη_tsupp i)
  · intro i x
    have hη_mem : ∀ j : Fin m, η j x ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ hη_rng j ⟨x, rfl⟩
    have hprod_nn : 0 ≤ ∏ l ∈ Finset.range i.1, (1 - ηNat l x) :=
      Finset.prod_nonneg fun l _ ↦ by
        dsimp only [ηNat]
        split_ifs with hl
        · linarith [(hη_mem ⟨l, hl⟩).2]
        · norm_num
    have hprod_le : ∏ l ∈ Finset.range i.1, (1 - ηNat l x) ≤ 1 :=
      Finset.prod_le_one₀ (fun l _ ↦ by
        dsimp only [ηNat]
        split_ifs with hl
        · linarith [(hη_mem ⟨l, hl⟩).2]
        · norm_num) (fun l _ ↦ by
        dsimp only [ηNat]
        split_ifs with hl
        · linarith [(hη_mem ⟨l, hl⟩).1]
        · norm_num)
    exact ⟨mul_nonneg (hη_mem i).1 hprod_nn,
      (mul_le_mul_of_nonneg_left hprod_le (hη_mem i).1).trans (by simpa using (hη_mem i).2)⟩
  · intro x hx
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hK_cov hx)
    have hηi₀ : η i₀ x = 1 :=
      Set.mem_preimage.mp (interior_subset (hη_int i₀ hi₀))
    have hid := telescoping_product_identity ηNat x m
    have hprod0 : ∏ j ∈ Finset.range m, (1 - ηNat j x) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_range.mpr i₀.isLt) ?_
      dsimp only [ηNat]
      split_ifs with h
      · linarith [hηi₀]
      · exact absurd i₀.isLt h
    rw [hprod0, sub_eq_zero] at hid
    have hsum_eq : ∑ i : Fin m, ψ i x =
        ∑ j ∈ Finset.range m, ηNat j x * ∏ l ∈ Finset.range j, (1 - ηNat l x) := by
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ ηNat j x * ∏ l ∈ Finset.range j, (1 - ηNat l x)) m]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [ψ, ηNat]
      split_ifs with h
      · rfl
      · exact absurd i.isLt h
    rw [hsum_eq, ← hid]

end SmoothPartitionOfUnity

section Witnesses

/- Non-degenerate witness on the unit ball `ball (0 : EuclideanSpace ℝ (Fin 3)) 1`: surface
balls have uniform $(2)$-dimensional area control and `1 / ‖x - y‖` is integrable on `∂B(0, 1)`. -/
example :
    let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      (∀ (x : EuclideanSpace ℝ (Fin 3)) {r : ℝ}, 0 ≤ r →
        (TauCeti.PDE.euclideanSurfaceMeasure B (Metric.ball x r)).toReal ≤ C₁ * r ^ 2) ∧
      Integrable (fun y ↦ ‖(0 : EuclideanSpace ℝ (Fin 3)) - y‖ ^ (-(1 : ℝ)))
        (TauCeti.PDE.euclideanSurfaceMeasure B) ∧
      ∫ y, ‖(0 : EuclideanSpace ℝ (Fin 3)) - y‖ ^ (-(1 : ℝ))
        ∂(TauCeti.PDE.euclideanSurfaceMeasure B) ≤ C₂ := by
  let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
  have hB : TauCeti.PDE.IsBoundedCkHolderDomain 1 ((1 / 2 : ℝ≥0) : ℝ) B :=
    TauCeti.PDE.isBoundedCkHolderDomain_ball (by omega) le_rfl (by norm_num) (by norm_num)
      one_pos 0
  obtain ⟨C₁, hC₁, hball⟩ := exists_surfaceMeasure_ball_le_of_isBoundedCkHolderDomain hB
  obtain ⟨C₂, hC₂, hsing⟩ := integrable_norm_sub_rpow_neg_surfaceMeasure (by omega : 2 ≤ 3)
    hB.isBoundedLipschitzDomain (β := 1) (by norm_num) (by norm_num)
  obtain ⟨hint, hle⟩ := hsing 0
  exact ⟨C₁, C₂, hC₁, hC₂, fun x r hr ↦ by simpa using hball x hr, hint, hle⟩

end Witnesses

end PaperLib.Analysis.PDE.SchauderLayerFoundation

end
