/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ParabolicEllipticSchauder.ReflectedCoeffs

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Even Reflection of Sobolev Functions and Weak Screened Neumann Solutions

Given a local conormal $C^{2,\theta}$ boundary-flattening chart $\chi$ around
$z \in \partial\Omega$ and any concentric radius $0 < r_2 < \chi.\mathrm{radius}$, this module:

1. Constructs the Sobolev even reflection $\hat{u} \in H^1(B_{r_2})$ of any $u \in H^1(\Omega)$
   for an arbitrary open domain $\Omega \subseteq \mathbb{R}^{m+1}$
   (`ConormalChart.exists_evenReflected_sob`), with quantitative $H^1$ norm bound and explicit
   upper/lower half-ball value and gradient representations; and
2. Shows that every weak screened Neumann solution $u \in H^1(\Omega)$ of
   $-\Delta u + \lambda u = g$ ($\lambda > 0$, $g \in C^\theta(\overline{\Omega})$) reflects across
   $\{y_m = 0\}$ to an even Sobolev function $\hat{u} \in H^1(B_{r_2})$ satisfying the reflected
   divergence-form weak PDE on $B_{r_2}$ via symmetrized test-function transfer with zero trace
   theory (`ConormalChart.exists_evenReflected_weakSolution`).

All results are proved unconditionally under standard Lean axioms.

## Main declarations

* `PaperLib.Analysis.ParabolicEllipticSchauder.ConormalChart.exists_evenReflected_sob`: Sobolev
  even reflection across a flattened boundary patch on any concentric ball $B(0, r_2)$ with
  $0 < r_2 < \chi.\mathrm{radius}$.
* `PaperLib.Analysis.ParabolicEllipticSchauder.ConormalChart.exists_evenReflected_weakSolution`:
  even reflection of a weak screened Neumann solution with quantitative $H^1$/$L^\infty$ bounds and
  reflected weak PDE.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Grad. Stud. Math. **19**, Amer. Math.
  Soc., 2010, DOI: 10.1090/gsm/019.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, DOI: 10.1007/978-3-642-61798-0.
* G. M. Lieberman, *Oblique Derivative Problems for Elliptic Equations*, World Scientific, 2012,
  DOI: 10.1142/8679.
* J.-L. Lions and E. Magenes, *Non-Homogeneous Boundary Value Problems and Applications*, Vol. I,
  Springer, 1972, DOI: 10.1007/978-3-642-65217-2.
* Companion exposition (`EvenReflection.tex`):
  `\label{sec:pes-even-reflection}`, `\label{thm:pes-even-reflected-sob}`,
  `\label{thm:pes-even-reflected-weak}`.
-/

noncomputable section

open MeasureTheory Metric Set Filter Topology TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal

namespace PaperLib.Analysis.ParabolicEllipticSchauder

/-! ### Even Reflection of Sobolev Functions and Weak Screened Neumann Solutions -/

section WeakReflection

private theorem continuous_verticalCoord (m : ℕ) :
    Continuous (verticalCoord (n := m + 1)) := by
  have h : (verticalCoord (n := m + 1)) = ⇑(verticalCLM m) :=
    funext fun y ↦ (verticalCLM_apply m y).symm
  rw [h]
  exact (verticalCLM m).continuous

private lemma measurePreserving_vertReflect_restrict (m : ℕ)
    {s t : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hpre : s = scrVertRefl m ⁻¹' t) :
    MeasurePreserving (scrVertRefl m) (volume.restrict s) (volume.restrict t) := by
  rw [hpre]
  exact (scr_mp_vertReflect m).restrict_preimage_emb
    (scrVertRefl m).toHomeomorph.measurableEmbedding t

private lemma measurePreserving_vertReflect_pos_neg (m : ℕ) (r : ℝ) :
    MeasurePreserving (scrVertRefl m)
      (volume.restrict
        (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r ∩ {y | 0 < verticalCoord y}))
      (volume.restrict
        (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r ∩ {y | verticalCoord y < 0})) := by
  refine measurePreserving_vertReflect_restrict m ?_
  ext y
  constructor
  · rintro ⟨hyB, hyP⟩
    have hP : 0 < verticalCoord y := hyP
    refine ⟨mem_ball_vertReflect.mpr hyB, ?_⟩
    change verticalCoord (scrVertRefl m y) < 0
    rw [verticalCoord_vertReflect]; linarith
  · rintro ⟨hyB, hyN⟩
    have hN : verticalCoord (scrVertRefl m y) < 0 := hyN
    rw [verticalCoord_vertReflect] at hN
    exact ⟨mem_ball_vertReflect.mp hyB, show 0 < verticalCoord y by linarith⟩

private lemma measurePreserving_vertReflect_neg_pos (m : ℕ) (r : ℝ) :
    MeasurePreserving (scrVertRefl m)
      (volume.restrict
        (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r ∩ {y | verticalCoord y < 0}))
      (volume.restrict
        (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r ∩ {y | 0 < verticalCoord y})) := by
  refine measurePreserving_vertReflect_restrict m ?_
  ext y
  constructor
  · rintro ⟨hyB, hyN⟩
    have hN : verticalCoord y < 0 := hyN
    refine ⟨mem_ball_vertReflect.mpr hyB, ?_⟩
    change 0 < verticalCoord (scrVertRefl m y)
    rw [verticalCoord_vertReflect]; linarith
  · rintro ⟨hyB, hyP⟩
    have hP : 0 < verticalCoord (scrVertRefl m y) := hyP
    rw [verticalCoord_vertReflect] at hP
    exact ⟨mem_ball_vertReflect.mp hyB, show verticalCoord y < 0 by linarith⟩

private lemma upper_union_lower_ae_eq_ball (m : ℕ) (r : ℝ) :
    ((ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r ∩ {y | 0 < verticalCoord y}) ∪
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r ∩ {y | verticalCoord y < 0})) =ᵐ[volume]
    ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r := by
  have hdiff : ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r \
      ((ball 0 r ∩ {y | 0 < verticalCoord y}) ∪ (ball 0 r ∩ {y | verticalCoord y < 0})) ⊆
      {y | verticalCoord y = 0} := by
    intro y ⟨hyB, hnot⟩
    rcases lt_trichotomy (verticalCoord y) 0 with hlt | heq | hgt
    · exact absurd (Or.inr ⟨hyB, hlt⟩) hnot
    · exact heq
    · exact absurd (Or.inl ⟨hyB, hgt⟩) hnot
  have hsub : (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r ∩ {y | 0 < verticalCoord y}) ∪
      (ball 0 r ∩ {y | verticalCoord y < 0}) ⊆ ball 0 r :=
    union_subset inter_subset_left inter_subset_left
  have hemp : ((ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r ∩ {y | 0 < verticalCoord y}) ∪
      (ball 0 r ∩ {y | verticalCoord y < 0})) \ ball 0 r = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨h1, h2⟩ ↦ h2 (hsub h1)
  exact ae_eq_set.mpr ⟨by rw [hemp, measure_empty],
    measure_mono_null hdiff (volume_verticalCoord_eq_zero m)⟩

/-- Helper: symmetrizing a test function `φ ∈ 𝓓(B(0, r₂), ℝ)` and pushing forward along
`χ.homeomorph.symm` produces a globally $C^2$ function vanishing off `χ.homeomorph '' K` for a
compact `K ⊆ ball 0 r₂`. -/
private lemma exists_symmetrized_pushforward {m : ℕ} {θ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {z : EuclideanSpace ℝ (Fin (m + 1))}
    (χ : ConormalChart m θ Ω z) {r₂ : ℝ} (hr₂_lt : r₂ < χ.radius)
    (φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂, isOpen_ball⟩, ℝ)) :
    ∃ v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
      ContDiff ℝ 2 v ∧
      (∀ x ∈ Ω, x ∉ χ.map '' (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂ ∩
          {y | 0 < verticalCoord y}) → v x = 0 ∧ ∇ v x = 0) ∧
      (∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂,
        v (χ.map y) = φ y + φ (scrVertRefl m y) ∧
        (fderiv ℝ χ.map y).adjoint (∇ v (χ.map y)) =
          ∇ (fun w ↦ φ w + φ (scrVertRefl m w)) y) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let ψ : E → ℝ := fun y ↦ φ y + φ (scrVertRefl m y)
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    φ.contDiff.add (φ.contDiff.comp (scrVertRefl m).toContinuousLinearMap.contDiff)
  set K : Set E := tsupport (φ : E → ℝ) ∪ scrVertRefl m ⁻¹' tsupport (φ : E → ℝ)
  have hK_comp : IsCompact K :=
    φ.hasCompactSupport.isCompact.union
      ((scrVertRefl m).toHomeomorph.isCompact_preimage.mpr φ.hasCompactSupport.isCompact)
  have hK_ball : K ⊆ ball (0 : E) r₂ := by
    rintro y (hy | hy)
    · exact φ.tsupport_subset hy
    · exact mem_ball_vertReflect.mp (φ.tsupport_subset hy)
  have hK_src : K ⊆ χ.homeomorph.source :=
    hK_ball.trans ((ball_subset_closedBall.trans
      (closedBall_subset_closedBall hr₂_lt.le)).trans χ.closedBall_subset_source)
  have hψ_zero_off_K : ∀ y ∉ K, ψ y = 0 := fun y hy ↦ by
    have h1 : y ∉ tsupport (φ : E → ℝ) := fun h ↦ hy (Or.inl h)
    have h2 : scrVertRefl m y ∉ tsupport (φ : E → ℝ) := fun h ↦ hy (Or.inr h)
    simp [ψ, image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2]
  set T : Set E := χ.homeomorph '' K
  have hT_comp : IsCompact T :=
    hK_comp.image_of_continuousOn (χ.homeomorph.continuousOn.mono hK_src)
  have hT_closed : IsClosed T := hT_comp.isClosed
  have hT_tgt : T ⊆ χ.homeomorph.target := by
    rintro x ⟨y, hyK, rfl⟩
    exact χ.homeomorph.map_source (hK_src hyK)
  let v : E → ℝ := χ.homeomorph.target.indicator (fun x ↦ ψ (χ.homeomorph.symm x))
  have hv_zero_off_T : ∀ x ∉ T, v x = 0 := fun x hx ↦ by
    dsimp only [v]
    by_cases hxt : x ∈ χ.homeomorph.target
    · rw [indicator_of_mem hxt]
      refine hψ_zero_off_K _ fun hKsymm ↦ hx ⟨χ.homeomorph.symm x, hKsymm, ?_⟩
      exact χ.homeomorph.right_inv hxt
    · exact indicator_of_notMem hxt _
  have hv_cd2 : ContDiff ℝ 2 v := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxt : x ∈ χ.homeomorph.target
    · have hev : v =ᶠ[𝓝 x] fun x' ↦ ψ (χ.homeomorph.symm x') :=
        Filter.eventually_of_mem (χ.homeomorph.open_target.mem_nhds hxt) fun x' hx' ↦
          indicator_of_mem hx' _
      have hcd_comp : ContDiffAt ℝ 2 (fun x' ↦ ψ (χ.homeomorph.symm x')) x :=
        (hψ_cd.of_le (by simp)).contDiffAt.comp x
          (χ.contDiffOn_symm.contDiffAt (χ.homeomorph.open_target.mem_nhds hxt))
      exact hcd_comp.congr_of_eventuallyEq hev
    · have hxT : x ∉ T := fun hxT ↦ hxt (hT_tgt hxT)
      have hev : v =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (hT_closed.isOpen_compl.mem_nhds hxT) fun x' hx' ↦
          hv_zero_off_T x' hx'
      exact contDiffAt_const.congr_of_eventuallyEq hev
  refine ⟨v, hv_cd2, ?_, ?_⟩
  · intro x hxΩ hxnot
    have hxT : x ∉ T := by
      rintro ⟨y, hyK, rfl⟩
      have hy_ball : y ∈ ball (0 : E) r₂ := hK_ball hyK
      have hy_cball : y ∈ closedBall (0 : E) χ.radius :=
        closedBall_subset_closedBall hr₂_lt.le (ball_subset_closedBall hy_ball)
      have hy_pos : 0 < verticalCoord y := by
        rw [← χ.mem_domain_iff y hy_cball]
        simpa [χ.coe_homeomorph] using hxΩ
      exact hxnot ⟨y, ⟨hy_ball, hy_pos⟩, by rw [← χ.coe_homeomorph]⟩
    have hev : v =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (hT_closed.isOpen_compl.mem_nhds hxT) fun x' hx' ↦
        hv_zero_off_T x' hx'
    refine ⟨hv_zero_off_T x hxT, ?_⟩
    simp [gradient, hev.fderiv_eq]
  · intro y hy
    have hy_src : y ∈ χ.homeomorph.source :=
      χ.closedBall_subset_source
        (closedBall_subset_closedBall hr₂_lt.le (ball_subset_closedBall hy))
    have hmap_tgt : χ.map y ∈ χ.homeomorph.target := by
      rw [← χ.coe_homeomorph]; exact χ.homeomorph.map_source hy_src
    have hsymm_map : χ.homeomorph.symm (χ.map y) = y := by
      rw [← χ.coe_homeomorph]; exact χ.homeomorph.left_inv hy_src
    have hval : v (χ.map y) = ψ y := by
      dsimp only [v]; rw [indicator_of_mem hmap_tgt, hsymm_map]
    have hcomp_ev : (fun w ↦ v (χ.map w)) =ᶠ[𝓝 y] ψ := by
      have hpre := χ.homeomorph.open_source.mem_nhds hy_src
      filter_upwards [hpre] with w hw
      have hmt : χ.map w ∈ χ.homeomorph.target := by
        rw [← χ.coe_homeomorph]; exact χ.homeomorph.map_source hw
      have hsm : χ.homeomorph.symm (χ.map w) = w := by
        rw [← χ.coe_homeomorph]; exact χ.homeomorph.left_inv hw
      dsimp only [v]; rw [indicator_of_mem hmt, hsm]
    have hfd_comp : fderiv ℝ ψ y = (fderiv ℝ v (χ.map y)).comp (fderiv ℝ χ.map y) := by
      rw [← hcomp_ev.fderiv_eq]
      exact fderiv_comp y (hv_cd2.differentiable (by norm_num) (χ.map y))
        (χ.contDiff_map.differentiable (by norm_num) y)
    refine ⟨hval, ?_⟩
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, gradient, gradient,
      InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply, hfd_comp,
      ContinuousLinearMap.comp_apply]

/-- Helper: even reflection of a half-space Sobolev function `u_half ∈ H¹({y_m > 0})`
to the whole space `H¹(ℝ^{m+1})` via `scrSplitEq m` and `W1p.extendByReflectionL`. -/
private lemma exists_evenExtend_halfSpace {m : ℕ}
    (u_half : W1p volume
      ⟨{y : EuclideanSpace ℝ (Fin (m + 1)) | 0 < verticalCoord y},
        isOpen_lt continuous_const (continuous_verticalCoord m)⟩ 2) :
    ∃ u_ext : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) 2,
      ‖u_ext‖ ≤ 2 * ‖u_half‖ ∧
      (∀ᵐ y ∂volume,
        W1p.value u_ext y =
          {w : EuclideanSpace ℝ (Fin (m + 1)) | 0 < verticalCoord w}.indicator
            (W1p.value u_half) y +
          {w : EuclideanSpace ℝ (Fin (m + 1)) | 0 < verticalCoord w}.indicator
            (W1p.value u_half) (scrVertRefl m y)) ∧
      (∀ᵐ y ∂volume,
        W1p.gradient u_ext y =
          {w : EuclideanSpace ℝ (Fin (m + 1)) | 0 < verticalCoord w}.indicator
            (W1p.gradient u_half) y +
          scrVertRefl m
            ({w : EuclideanSpace ℝ (Fin (m + 1)) | 0 < verticalCoord w}.indicator
              (W1p.gradient u_half) (scrVertRefl m y))) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let H_pos : Opens E :=
    ⟨{y | 0 < verticalCoord y}, isOpen_lt continuous_const (continuous_verticalCoord m)⟩
  have h_eq_half : (normalHalfSpace (E := EuclideanSpace ℝ (Fin m)) 0 :
      Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) =
      (scrSplitEq m).toAffineIsometryEquiv ⁻¹' (H_pos : Set E) :=
    preimage_splitEquiv_upperHalf m
  have h_eq_top : ((⊤ : Opens E) : Set E) =
      (scrSplitEq m).symm.toAffineIsometryEquiv ⁻¹'
        ((⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) :
          Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) := by simp
  let u_prod : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin m)) 0) 2 :=
    W1p.compAffineIsometryEquivL (scrSplitEq m).toAffineIsometryEquiv h_eq_half u_half
  let u_ext_prod : W1p volume ⊤ 2 := W1p.extendByReflectionL 0 u_prod
  let u_ext : W1p volume ⊤ 2 :=
    W1p.compAffineIsometryEquivL (scrSplitEq m).symm.toAffineIsometryEquiv h_eq_top u_ext_prod
  have hnorm : ‖u_ext‖ ≤ 2 * ‖u_half‖ :=
    (W1p.norm_compAffineIsometryEquivL_le _ _ _).trans
      ((W1p.norm_extendByReflectionL_le 0 u_prod).trans
        (mul_le_mul_of_nonneg_left (W1p.norm_compAffineIsometryEquivL_le _ _ _) two_pos.le))
  have hmp_symm : MeasurePreserving (scrSplitEq m).symm volume volume :=
    (scrSplitEq m).symm.toAffineIsometryEquiv.measurePreserving
  have hmem1 : ∀ y : E, (scrSplitEq m).symm y ∈
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin m)) 0 :
        Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) ↔
      y ∈ (H_pos : Set E) := fun y ↦ by
    simp [mem_normalHalfSpace, scrSplitEq_symm_apply, H_pos]
  have hmem2 : ∀ y : E,
      normalReflection (EuclideanSpace ℝ (Fin m)) 0 ((scrSplitEq m).symm y) ∈
        (normalHalfSpace (E := EuclideanSpace ℝ (Fin m)) 0 :
          Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) ↔
      scrVertRefl m y ∈ (H_pos : Set E) := fun y ↦ by
    rw [SetLike.mem_coe, mem_normalHalfSpace, normalReflection_apply, scrSplitEq_symm_apply]
    change 0 < 2 * 0 - verticalCoord y ↔ 0 < verticalCoord (scrVertRefl m y)
    rw [verticalCoord_vertReflect]
    ring_nf
  have hsp2 : ∀ y : E, scrSplitEq m (normalReflection (EuclideanSpace ℝ (Fin m)) 0
      ((scrSplitEq m).symm y)) = scrVertRefl m y := fun y ↦ by
    rw [splitEquiv_normalReflection, (scrSplitEq m).apply_symm_apply]
  have hval_ext : ∀ᵐ y ∂volume,
      W1p.value u_ext y =
        (H_pos : Set E).indicator (W1p.value u_half) y +
        (H_pos : Set E).indicator (W1p.value u_half) (scrVertRefl m y) := by
    have h1 : W1p.value u_ext =ᵐ[volume]
        fun y ↦ W1p.value u_ext_prod ((scrSplitEq m).symm y) := by
      have h := W1p.value_compAffineIsometryEquivL_ae (scrSplitEq m).symm.toAffineIsometryEquiv
        h_eq_top u_ext_prod
      simp only [Opens.coe_top, Measure.restrict_univ,
        LinearIsometryEquiv.coe_toAffineIsometryEquiv] at h
      exact h
    have h2 := hmp_symm.quasiMeasurePreserving.ae (W1p.value_extendByReflectionL_ae 0 u_prod)
    have hI := (ae_eq_restrict_iff_indicator_ae_eq
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin m)) 0).isOpen.measurableSet).mp
      (W1p.value_compAffineIsometryEquivL_ae (scrSplitEq m).toAffineIsometryEquiv h_eq_half u_half)
    have h3 := hmp_symm.quasiMeasurePreserving.ae hI
    have h4 := hmp_symm.quasiMeasurePreserving.ae
      ((measurePreserving_normalReflection (E := EuclideanSpace ℝ (Fin m)) 0
        ).quasiMeasurePreserving.ae hI)
    filter_upwards [h1, h2, h3, h4] with y hy1 hy2 hy3 hy4
    rw [hy1, hy2, hy3, hy4]
    congr 1
    · by_cases hyH : y ∈ (H_pos : Set E)
      · rw [indicator_of_mem ((hmem1 y).mpr hyH), indicator_of_mem hyH]
        exact congrArg (W1p.value u_half) ((scrSplitEq m).apply_symm_apply y)
      · rw [indicator_of_notMem (mt (hmem1 y).mp hyH), indicator_of_notMem hyH]
    · by_cases hyH : scrVertRefl m y ∈ (H_pos : Set E)
      · rw [indicator_of_mem ((hmem2 y).mpr hyH), indicator_of_mem hyH]
        exact congrArg (W1p.value u_half) (hsp2 y)
      · rw [indicator_of_notMem (mt (hmem2 y).mp hyH), indicator_of_notMem hyH]
  have hgrad_ext : ∀ᵐ y ∂volume,
      W1p.gradient u_ext y =
        (H_pos : Set E).indicator (W1p.gradient u_half) y +
        scrVertRefl m ((H_pos : Set E).indicator (W1p.gradient u_half) (scrVertRefl m y)) := by
    have h1 : W1p.gradient u_ext =ᵐ[volume]
        fun y ↦ scrSplitEq m (W1p.gradient u_ext_prod ((scrSplitEq m).symm y)) := by
      have h := W1p.gradient_compAffineIsometryEquivL_ae (scrSplitEq m).symm.toAffineIsometryEquiv
        h_eq_top u_ext_prod
      simp only [Opens.coe_top, Measure.restrict_univ,
        LinearIsometryEquiv.coe_toAffineIsometryEquiv,
        LinearIsometryEquiv.toAffineIsometryEquiv_linearIsometryEquiv,
        LinearIsometryEquiv.symm_symm] at h
      exact h
    have h2 := hmp_symm.quasiMeasurePreserving.ae (W1p.gradient_extendByReflectionL_ae 0 u_prod)
    have hI := (ae_eq_restrict_iff_indicator_ae_eq
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin m)) 0).isOpen.measurableSet).mp
      (W1p.gradient_compAffineIsometryEquivL_ae (scrSplitEq m).toAffineIsometryEquiv
        h_eq_half u_half)
    have h3 := hmp_symm.quasiMeasurePreserving.ae hI
    have h4 := hmp_symm.quasiMeasurePreserving.ae
      ((measurePreserving_normalReflection (E := EuclideanSpace ℝ (Fin m)) 0
        ).quasiMeasurePreserving.ae hI)
    filter_upwards [h1, h2, h3, h4] with y hy1 hy2 hy3 hy4
    rw [hy1, hy2, map_add, splitEquiv_normalLinearReflection, hy3, hy4]
    congr 1
    · by_cases hyH : y ∈ (H_pos : Set E)
      · rw [indicator_of_mem ((hmem1 y).mpr hyH), indicator_of_mem hyH,
          LinearIsometryEquiv.toAffineIsometryEquiv_linearIsometryEquiv,
          LinearIsometryEquiv.coe_toAffineIsometryEquiv, (scrSplitEq m).apply_symm_apply]
        exact congrArg (W1p.gradient u_half) ((scrSplitEq m).apply_symm_apply y)
      · rw [indicator_of_notMem (mt (hmem1 y).mp hyH), indicator_of_notMem hyH, map_zero]
    · congr 1
      by_cases hyH : scrVertRefl m y ∈ (H_pos : Set E)
      · rw [indicator_of_mem ((hmem2 y).mpr hyH), indicator_of_mem hyH,
          LinearIsometryEquiv.toAffineIsometryEquiv_linearIsometryEquiv,
          LinearIsometryEquiv.coe_toAffineIsometryEquiv, (scrSplitEq m).apply_symm_apply]
        exact congrArg (W1p.gradient u_half) (hsp2 y)
      · rw [indicator_of_notMem (mt (hmem2 y).mp hyH), indicator_of_notMem hyH, map_zero]
  exact ⟨u_ext, hnorm, hval_ext, hgrad_ext⟩

/-- Helper: smooth radial cutoff `η` equal to `1` on `B(0, r₂)` and supported inside `B(0, r₁)`,
with explicit global $C^1$ bound `Mη`. -/
private lemma exists_radial_cutoff_ball (m : ℕ) {r₂ r₁ : ℝ}
    (hr₂_pos : 0 < r₂) (hr₂_lt : r₂ < r₁) :
    ∃ (η : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (Mη : ℝ),
      ContDiff ℝ ∞ η ∧ 0 ≤ Mη ∧
      (∀ y, |η y| ≤ Mη) ∧
      (∀ y, ‖∇ η y‖ ≤ Mη) ∧
      tsupport η ⊆ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₁ ∧
      (∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂,
        η y = 1 ∧ ∇ η y = 0) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let rOut : ℝ := (r₂ + r₁) / 2
  let η : ContDiffBump (0 : E) :=
    { rIn := r₂
      rOut := rOut
      rIn_pos := hr₂_pos
      rIn_lt_rOut := by dsimp only [rOut]; linarith }
  obtain ⟨M_grad, hM_grad⟩ :=
    (isCompact_closedBall (0 : E) rOut).exists_bound_of_continuousOn
      (contDiff_gradient (k := 0) (η.contDiff (n := 1))).continuous.continuousOn
  let Mη : ℝ := max 1 M_grad
  have hMη_nn : 0 ≤ Mη := zero_le_one.trans (le_max_left _ _)
  refine ⟨η, Mη, η.contDiff, hMη_nn, fun y ↦ ?_, fun y ↦ ?_, ?_, fun y hy ↦ ?_⟩
  · rw [abs_of_nonneg η.nonneg]
    exact η.le_one.trans (le_max_left _ _)
  · by_cases hy : y ∈ closedBall (0 : E) rOut
    · exact (hM_grad y hy).trans (le_max_right _ _)
    · have hnot : y ∉ tsupport (η : E → ℝ) := by rw [η.tsupport_eq]; exact hy
      rw [gradient, fderiv_of_notMem_tsupport ℝ hnot, map_zero, norm_zero]
      exact hMη_nn
  · rw [η.tsupport_eq]
    exact closedBall_subset_ball (show η.rOut < r₁ by dsimp only [η, rOut]; linarith)
  · have hev : (η : E → ℝ) =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun w hw ↦
        η.one_of_mem_closedBall (ball_subset_closedBall hw)
    refine ⟨η.one_of_mem_closedBall (ball_subset_closedBall hy), ?_⟩
    simp [gradient, hev.fderiv_eq]

/-- Helper: pulling back `u ∈ H¹(Ω)` along `χ.map` on `U_pos` and localizing to the upper
half-space `H_pos` via a smooth radial bump equal to `1` on `B(0, r₂)`. -/
private lemma exists_localized_pullback_sob {m : ℕ} {θ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsOpen Ω)
    {z : EuclideanSpace ℝ (Fin (m + 1))} (χ : TauCeti.PDE.ConormalChart m θ Ω z)
    {r₂ : ℝ} (hr₂_pos : 0 < r₂) (hr₂_lt : r₂ < χ.radius) :
    ∃ C_loc : ℝ, 0 ≤ C_loc ∧
      ∀ u : W1p volume ⟨Ω, hΩ⟩ 2,
        ∃ u_half : W1p volume
            ⟨{y : EuclideanSpace ℝ (Fin (m + 1)) | 0 < verticalCoord y},
              isOpen_lt continuous_const (continuous_verticalCoord m)⟩ 2,
          ‖u_half‖ ≤ C_loc * ‖u‖ ∧
          (W1p.value u_half =ᵐ[volume.restrict
              (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂ ∩
                {y | 0 < verticalCoord y})]
            fun y ↦ W1p.value u (χ.map y)) ∧
          (W1p.gradient u_half =ᵐ[volume.restrict
              (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂ ∩
                {y | 0 < verticalCoord y})]
            fun y ↦ (fderiv ℝ χ.map y).adjoint (W1p.gradient u (χ.map y))) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let Ω_op : Opens E := ⟨Ω, hΩ⟩
  let r₁ : ℝ := χ.radius
  let U_pos : Opens E := ⟨ball (0 : E) r₁ ∩ {y | 0 < verticalCoord y},
    isOpen_ball.inter (isOpen_lt continuous_const (continuous_verticalCoord m))⟩
  let H_pos : Opens E := ⟨{y | 0 < verticalCoord y},
    isOpen_lt continuous_const (continuous_verticalCoord m)⟩
  have hU_le_H : U_pos ≤ H_pos := fun _ hy ↦ hy.2
  obtain ⟨c₀, hc₀, hdet⟩ := χ.det_lower
  obtain ⟨L, hL_pos, hL⟩ := χ.fderiv_upper
  have hU_cball : (U_pos : Set E) ⊆ closedBall (0 : E) r₁ := fun _ hy ↦
    ball_subset_closedBall hy.1
  have hΦ_diff : DifferentiableOn ℝ χ.map U_pos :=
    (χ.contDiff_map.differentiable (by norm_num)).differentiableOn
  have hΦ_inj : InjOn χ.map U_pos := by
    rw [← χ.coe_homeomorph]
    exact χ.homeomorph.injOn.mono (hU_cball.trans χ.closedBall_subset_source)
  have hΦ_maps : MapsTo χ.map U_pos Ω_op := fun y hy ↦
    (χ.mem_domain_iff y (hU_cball hy)).mpr hy.2
  have hΦ_L : ∀ y ∈ (U_pos : Set E), ‖fderiv ℝ χ.map y‖ ≤ L :=
    fun y hy ↦ hL y (hU_cball hy)
  have hΦ_det : ∀ y ∈ (U_pos : Set E), c₀ ≤ |(fderiv ℝ χ.map y).det| :=
    fun y hy ↦ hdet y (hU_cball hy)
  obtain ⟨η, Mη, hη_cd, hMη_nn, hη_bd, hη_gbd, hη_tsupp, hη_one⟩ :=
    exists_radial_cutoff_ball m hr₂_pos hr₂_lt
  have hη_supp : (H_pos : Set E) ∩ tsupport η ⊆ U_pos :=
    fun _ ⟨hyH, hyS⟩ ↦ ⟨hη_tsupp hyS, hyH⟩
  let B₂_pos : Set E := ball (0 : E) r₂ ∩ {y | 0 < verticalCoord y}
  have hB₂_pos_H : B₂_pos ⊆ (H_pos : Set E) := inter_subset_right
  have hB₂_pos_U : B₂_pos ⊆ (U_pos : Set E) := fun _ ⟨hyB, hyP⟩ ↦
    ⟨ball_subset_ball hr₂_lt.le hyB, hyP⟩
  have hpos_meas : MeasurableSet B₂_pos :=
    measurableSet_ball.inter
      (isOpen_lt continuous_const (continuous_verticalCoord m)).measurableSet
  let C_loc : ℝ := 2 * Mη * (max 1 L * c₀⁻¹ ^ (1 / (2 : ENNReal)).toReal)
  refine ⟨C_loc, by positivity, fun u ↦ ?_⟩
  let u_pull : W1p volume U_pos 2 :=
    W1p.compL χ.map ENNReal.ofNat_ne_top hΦ_diff hΦ_inj hΦ_maps hΦ_L hc₀ hΦ_det u
  let u_half : W1p volume H_pos 2 :=
    W1p.localizeL hU_le_H η hη_cd hMη_nn (fun y _ ↦ hη_bd y) (fun y _ ↦ hη_gbd y)
      hη_supp u_pull
  have hnorm : ‖u_half‖ ≤ C_loc * ‖u‖ := by
    have h5 : ‖u_half‖ ≤ 2 * Mη * ‖u_pull‖ :=
      W1p.norm_localizeL_le hU_le_H hη_cd hMη_nn (fun y _ ↦ hη_bd y) (fun y _ ↦ hη_gbd y)
        hη_supp u_pull
    have h6 : ‖u_pull‖ ≤ max 1 L * c₀⁻¹ ^ (1 / (2 : ENNReal)).toReal * ‖u‖ :=
      W1p.norm_compL_le χ.map ENNReal.ofNat_ne_top hΦ_diff hΦ_inj hΦ_maps hΦ_L hc₀ hΦ_det u
    calc ‖u_half‖
        ≤ 2 * Mη * (max 1 L * c₀⁻¹ ^ (1 / (2 : ENNReal)).toReal * ‖u‖) := by
          nlinarith [norm_nonneg u_pull]
      _ = C_loc * ‖u‖ := by dsimp only [C_loc]; ring
  refine ⟨u_half, hnorm, ?_, ?_⟩
  · have hloc := ae_restrict_of_ae_restrict_of_subset hB₂_pos_H
      (W1p.value_localizeL_ae hU_le_H hη_cd hMη_nn (fun y _ ↦ hη_bd y) (fun y _ ↦ hη_gbd y)
        hη_supp u_pull)
    have hcomp := ae_restrict_of_ae_restrict_of_subset hB₂_pos_U
      (W1p.value_compL_ae χ.map ENNReal.ofNat_ne_top hΦ_diff hΦ_inj hΦ_maps hΦ_L
        hc₀ hΦ_det u)
    filter_upwards [hloc, hcomp, ae_restrict_mem hpos_meas] with y hy1 hy2 hy
    rw [hy1, indicator_of_mem (hB₂_pos_U hy), hy2, (hη_one y hy.1).1, one_smul]
  · have hloc := ae_restrict_of_ae_restrict_of_subset hB₂_pos_H
      (W1p.gradient_localizeL_ae hU_le_H hη_cd hMη_nn (fun y _ ↦ hη_bd y)
        (fun y _ ↦ hη_gbd y) hη_supp u_pull)
    have hcompV := ae_restrict_of_ae_restrict_of_subset hB₂_pos_U
      (W1p.value_compL_ae χ.map ENNReal.ofNat_ne_top hΦ_diff hΦ_inj hΦ_maps hΦ_L
        hc₀ hΦ_det u)
    have hcompG := ae_restrict_of_ae_restrict_of_subset hB₂_pos_U
      (W1p.gradient_compL_ae χ.map ENNReal.ofNat_ne_top hΦ_diff hΦ_inj hΦ_maps hΦ_L
        hc₀ hΦ_det u)
    filter_upwards [hloc, hcompV, hcompG, ae_restrict_mem hpos_meas] with y hy1 hyV hyG hy
    rw [hy1, indicator_of_mem (hB₂_pos_U hy), hyV, hyG, (hη_one y hy.1).1,
      (hη_one y hy.1).2, one_smul, smul_zero, add_zero]

/-- **Sobolev even reflection across a conormal chart**: for any open domain
$\Omega \subseteq \mathbb{R}^{m+1}$, any conormal boundary-flattening chart $\chi$, and any
concentric radius $0 < r_2 < \chi.\mathrm{radius}$, every $u \in H^1(\Omega)$ reflects across
$\{y_m = 0\}$ to $\hat{u} \in H^1(B(0, r_2))$ with quantitative $H^1$ norm bound
$\|\hat{u}\| \le C_{\mathrm{ref}} \|u\|$ and explicit upper/lower half-ball value and gradient
representations. -/
public theorem ConormalChart.exists_evenReflected_sob {m : ℕ} {θ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsOpen Ω)
    {z : EuclideanSpace ℝ (Fin (m + 1))} (χ : TauCeti.PDE.ConormalChart m θ Ω z)
    {r₂ : ℝ} (hr₂_pos : 0 < r₂) (hr₂_lt : r₂ < χ.radius) :
    ∃ C_ref : ℝ, 0 ≤ C_ref ∧
      ∀ u : W1p volume ⟨Ω, hΩ⟩ 2,
        ∃ u_hat : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂,
            isOpen_ball⟩ 2,
          ‖u_hat‖ ≤ C_ref * ‖u‖ ∧
          (W1p.value u_hat =ᵐ[volume.restrict
              (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂ ∩
                {y | 0 < verticalCoord y})]
            fun y ↦ W1p.value u (χ.map y)) ∧
          (W1p.gradient u_hat =ᵐ[volume.restrict
              (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂ ∩
                {y | 0 < verticalCoord y})]
            fun y ↦ (fderiv ℝ χ.map y).adjoint (W1p.gradient u (χ.map y))) ∧
          (W1p.value u_hat =ᵐ[volume.restrict
              (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂ ∩
                {y | verticalCoord y < 0})]
            fun y ↦ W1p.value u (χ.map (scrVertRefl m y))) ∧
          (W1p.gradient u_hat =ᵐ[volume.restrict
              (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂ ∩
                {y | verticalCoord y < 0})]
            fun y ↦ scrVertRefl m ((fderiv ℝ χ.map (scrVertRefl m y)).adjoint
              (W1p.gradient u (χ.map (scrVertRefl m y))))) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let B₂ : Opens E := ⟨ball (0 : E) r₂, isOpen_ball⟩
  let B₂_pos : Set E := ball (0 : E) r₂ ∩ {y | 0 < verticalCoord y}
  let B₂_neg : Set E := ball (0 : E) r₂ ∩ {y | verticalCoord y < 0}
  have hpos_meas : MeasurableSet B₂_pos :=
    measurableSet_ball.inter
      (isOpen_lt continuous_const (continuous_verticalCoord m)).measurableSet
  have hneg_meas : MeasurableSet B₂_neg :=
    measurableSet_ball.inter
      (isOpen_lt (continuous_verticalCoord m) continuous_const).measurableSet
  have hmp_neg_pos : MeasurePreserving (scrVertRefl m)
      (volume.restrict B₂_neg) (volume.restrict B₂_pos) :=
    measurePreserving_vertReflect_neg_pos m r₂
  obtain ⟨C_loc, hC_loc, hloc⟩ := exists_localized_pullback_sob hΩ χ hr₂_pos hr₂_lt
  refine ⟨2 * C_loc, by positivity, fun u ↦ ?_⟩
  obtain ⟨u_half, hnorm_half, hv_pos_half, hg_pos_half⟩ := hloc u
  obtain ⟨u_ext, hnorm_ext, hval_ext, hgrad_ext⟩ := exists_evenExtend_halfSpace u_half
  let u_hat : W1p volume B₂ 2 := W1p.restrictL (le_top : B₂ ≤ ⊤) u_ext
  have hnorm : ‖u_hat‖ ≤ 2 * C_loc * ‖u‖ :=
    (W1p.norm_restrictL_le le_top u_ext).trans (hnorm_ext.trans (by linarith))
  have hval_r := W1p.value_restrictL_ae (le_top : B₂ ≤ ⊤) u_ext
  have hgrad_r := W1p.gradient_restrictL_ae (le_top : B₂ ≤ ⊤) u_ext
  have hv_r_pos :=
    ae_restrict_of_ae_restrict_of_subset (inter_subset_left : B₂_pos ⊆ B₂) hval_r
  have hg_r_pos :=
    ae_restrict_of_ae_restrict_of_subset (inter_subset_left : B₂_pos ⊆ B₂) hgrad_r
  have hv_r_neg :=
    ae_restrict_of_ae_restrict_of_subset (inter_subset_left : B₂_neg ⊆ B₂) hval_r
  have hg_r_neg :=
    ae_restrict_of_ae_restrict_of_subset (inter_subset_left : B₂_neg ⊆ B₂) hgrad_r
  refine ⟨u_hat, hnorm, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hv_r_pos, ae_restrict_of_ae hval_ext, hv_pos_half, ae_restrict_mem hpos_meas]
      with y hr he hh ⟨_, hyP⟩
    have hρH : scrVertRefl m y ∉ {w : E | 0 < verticalCoord w} := fun h ↦ by
      have h' : 0 < verticalCoord (scrVertRefl m y) := h
      rw [verticalCoord_vertReflect] at h'; linarith [show 0 < verticalCoord y from hyP]
    rw [hr, he, indicator_of_mem hyP, indicator_of_notMem hρH, add_zero, hh]
  · filter_upwards [hg_r_pos, ae_restrict_of_ae hgrad_ext, hg_pos_half, ae_restrict_mem hpos_meas]
      with y hr he hh ⟨_, hyP⟩
    have hρH : scrVertRefl m y ∉ {w : E | 0 < verticalCoord w} := fun h ↦ by
      have h' : 0 < verticalCoord (scrVertRefl m y) := h
      rw [verticalCoord_vertReflect] at h'; linarith [show 0 < verticalCoord y from hyP]
    rw [hr, he, indicator_of_mem hyP, indicator_of_notMem hρH, map_zero, add_zero, hh]
  · filter_upwards [hv_r_neg, ae_restrict_of_ae hval_ext,
      hmp_neg_pos.quasiMeasurePreserving.ae hv_pos_half, ae_restrict_mem hneg_meas]
      with y hr he hh ⟨_, hyN⟩
    have hρP : scrVertRefl m y ∈ {w : E | 0 < verticalCoord w} := by
      change 0 < verticalCoord (scrVertRefl m y)
      rw [verticalCoord_vertReflect]; linarith [show verticalCoord y < 0 from hyN]
    have hyH : y ∉ {w : E | 0 < verticalCoord w} := fun h ↦
      lt_asymm (show 0 < verticalCoord y from h) hyN
    rw [hr, he, indicator_of_notMem hyH, zero_add, indicator_of_mem hρP, hh]
  · filter_upwards [hg_r_neg, ae_restrict_of_ae hgrad_ext,
      hmp_neg_pos.quasiMeasurePreserving.ae hg_pos_half, ae_restrict_mem hneg_meas]
      with y hr he hh ⟨_, hyN⟩
    have hρP : scrVertRefl m y ∈ {w : E | 0 < verticalCoord w} := by
      change 0 < verticalCoord (scrVertRefl m y)
      rw [verticalCoord_vertReflect]; linarith [show verticalCoord y < 0 from hyN]
    have hyH : y ∉ {w : E | 0 < verticalCoord w} := fun h ↦
      lt_asymm (show 0 < verticalCoord y from h) hyN
    rw [hr, he, indicator_of_notMem hyH, zero_add, indicator_of_mem hρP, hh]

/-- Helper: pulling the weak screened Neumann PDE back to the upper half-ball `B₂_pos`
against the even symmetrization `ψ(y) = φ(y) + φ(scrVertRefl m y)`. -/
private lemma evenReflected_pos_weakPDE {m : ℕ} {θ lam : ℝ}
    {D : GaussGreenBundle (m + 1)} (hD : IsSmoothNeumannDomain θ D)
    {z : EuclideanSpace ℝ (Fin (m + 1))} (χ : TauCeti.PDE.ConormalChart m θ D.interiorSet z)
    {r₂ : ℝ} (hr₂_lt : r₂ < χ.radius)
    {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {u : W1p volume ⟨D.interiorSet, hD.isOpen⟩ 2}
    (hu : IsWeakScreenedNeumannSolution lam g u)
    {u_hat : W1p volume
      ⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂, isOpen_ball⟩ 2}
    (hv_pos : W1p.value u_hat =ᵐ[volume.restrict
        (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂ ∩
          {y | 0 < verticalCoord y})]
      fun y ↦ W1p.value u (χ.map y))
    (hg_pos : W1p.gradient u_hat =ᵐ[volume.restrict
        (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂ ∩
          {y | 0 < verticalCoord y})]
      fun y ↦ (fderiv ℝ χ.map y).adjoint (W1p.gradient u (χ.map y)))
    (φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂, isOpen_ball⟩, ℝ)) :
    ∫ y in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂ ∩
        {y | 0 < verticalCoord y},
      (matrixBilinearForm (χ.reflectedPrincipal y)
          (∇ (fun w ↦ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) w +
            (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (scrVertRefl m w)) y)
          (W1p.gradient u_hat y) +
        lam * χ.reflectedJacobian y * W1p.value u_hat y *
          ((φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y +
            (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (scrVertRefl m y))) =
    ∫ y in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂ ∩
        {y | 0 < verticalCoord y},
      (χ.reflectedJacobian y * χ.reflectedForcing g y) *
        ((φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y +
          (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (scrVertRefl m y)) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let Ω : Opens E := ⟨D.interiorSet, hD.isOpen⟩
  let r₁ : ℝ := χ.radius
  let B₂_pos : Set E := ball (0 : E) r₂ ∩ {y | 0 < verticalCoord y}
  have hpos_open : IsOpen B₂_pos :=
    isOpen_ball.inter (isOpen_lt continuous_const (continuous_verticalCoord m))
  have hpos_meas : MeasurableSet B₂_pos := hpos_open.measurableSet
  have hpos_cball : B₂_pos ⊆ closedBall (0 : E) r₁ :=
    inter_subset_left.trans
      (ball_subset_closedBall.trans (closedBall_subset_closedBall hr₂_lt.le))
  have hpos_maps : MapsTo χ.map B₂_pos D.interiorSet :=
    fun y hy ↦ (χ.mem_domain_iff y (hpos_cball hy)).mpr hy.2
  have hpos_inj : InjOn χ.map B₂_pos := by
    rw [← χ.coe_homeomorph]
    exact χ.homeomorph.injOn.mono (hpos_cball.trans χ.closedBall_subset_source)
  obtain ⟨v, hv_cd2, hv_off, hv_on⟩ := exists_symmetrized_pushforward χ hr₂_lt φ
  obtain ⟨v_sob, hv_val, hv_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := Ω)
      (p := 2) isOpen_univ (hv_cd2.of_le one_le_two).contDiffOn
      hD.isBounded.isCompact_closure subset_closure (subset_univ _)
  have hweak := (isWeakScreenedNeumannSolution_iff.mp hu) v_sob
  have himg_open : IsOpen (χ.map '' B₂_pos) := by
    rw [← χ.coe_homeomorph]
    exact χ.homeomorph.isOpen_image_of_subset_source hpos_open
      (hpos_cball.trans χ.closedBall_subset_source)
  have himg_sub : χ.map '' B₂_pos ⊆ D.interiorSet := hpos_maps.image_subset
  have hlhs_Ω : energyFormH1 (fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) 0
      (fun _ ↦ lam) u v_sob =
      ∫ x in χ.map '' B₂_pos,
        (matrixBilinearForm (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
          (∇ v x) (W1p.gradient u x) + lam * W1p.value u x * v x) := by
    rw [energyFormH1_def]
    have hcongr : ∀ᵐ x ∂volume.restrict D.interiorSet,
        energyIntegrand (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ((0 : E → E) x) lam
          (jetField u x) (jetField v_sob x) =
        (χ.map '' B₂_pos).indicator (fun w ↦
          matrixBilinearForm (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
            (∇ v w) (W1p.gradient u w) + lam * W1p.value u w * v w) x := by
      filter_upwards [hv_val, hv_grad, ae_restrict_mem hD.isOpen.measurableSet] with x hxv hxg hxΩ
      have h0 : energyIntegrand (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
          ((0 : E → E) x) lam (jetField u x) (jetField v_sob x) =
          matrixBilinearForm (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
            (∇ v x) (W1p.gradient u x) + lam * W1p.value u x * v x := by
        simp [hxv, hxg]
      rw [h0]
      by_cases hxi : x ∈ χ.map '' B₂_pos
      · rw [indicator_of_mem hxi]
      · rw [indicator_of_notMem hxi, (hv_off x hxΩ hxi).1, (hv_off x hxΩ hxi).2]
        simp
    change ∫ x in D.interiorSet, _ = _
    rw [integral_congr_ae hcongr, setIntegral_indicator himg_open.measurableSet,
      inter_eq_self_of_subset_right himg_sub]
  have hrhs_Ω : ∫ x in D.interiorSet, g x * W1p.value v_sob x =
      ∫ x in χ.map '' B₂_pos, g x * v x := by
    have hcongr : ∀ᵐ x ∂volume.restrict D.interiorSet,
        g x * W1p.value v_sob x =
          (χ.map '' B₂_pos).indicator (fun w ↦ g w * v w) x := by
      filter_upwards [hv_val, ae_restrict_mem hD.isOpen.measurableSet] with x hxv hxΩ
      rw [hxv]
      by_cases hxi : x ∈ χ.map '' B₂_pos
      · rw [indicator_of_mem hxi]
      · rw [indicator_of_notMem hxi, (hv_off x hxΩ hxi).1, mul_zero]
    rw [integral_congr_ae hcongr, setIntegral_indicator himg_open.measurableSet,
      inter_eq_self_of_subset_right himg_sub]
  have hcov_lhs := integral_image_eq_integral_abs_det_fderiv_smul volume hpos_meas
    (fun y _ ↦ (χ.contDiff_map.differentiable (by norm_num) y).hasFDerivAt.hasFDerivWithinAt)
    hpos_inj fun x ↦
      matrixBilinearForm (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (∇ v x) (W1p.gradient u x) +
        lam * W1p.value u x * v x
  have hcov_rhs := integral_image_eq_integral_abs_det_fderiv_smul volume hpos_meas
    (fun y _ ↦ (χ.contDiff_map.differentiable (by norm_num) y).hasFDerivAt.hasFDerivWithinAt)
    hpos_inj fun x ↦ g x * v x
  let ψ : E → ℝ := fun y ↦ φ y + φ (scrVertRefl m y)
  have hlhs_pos : ∫ x in χ.map '' B₂_pos,
      (matrixBilinearForm (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
        (∇ v x) (W1p.gradient u x) + lam * W1p.value u x * v x) =
      ∫ y in B₂_pos,
        (matrixBilinearForm (χ.reflectedPrincipal y) (∇ ψ y) (W1p.gradient u_hat y) +
          lam * χ.reflectedJacobian y * W1p.value u_hat y * ψ y) := by
    rw [hcov_lhs]
    refine setIntegral_congr_ae hpos_meas ?_
    filter_upwards [ae_restrict_iff' hpos_meas |>.mp hv_pos,
      ae_restrict_iff' hpos_meas |>.mp hg_pos] with y hvy hgy hy
    have hvy' := hvy hy
    have hgy' := hgy hy
    have hdet0 : (fderiv ℝ χ.map y).det ≠ 0 :=
      χ.det_ne_zero_of_mem_closedBall (hpos_cball hy)
    have hbil := matrixBilinearForm_pullbackPrincipal (Φ := χ.map)
      (fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) hdet0
      (∇ v (χ.map y)) (W1p.gradient u (χ.map y))
    rw [smul_eq_mul, mul_add, ← hbil, (hv_on y hy.1).1, (hv_on y hy.1).2, ← hvy', ← hgy',
      ← χ.reflectedPrincipal_of_nonneg hy.2.le]
    have hJ : |(fderiv ℝ χ.map y).det| = χ.reflectedJacobian y := by
      rw [χ.reflectedJacobian_apply, vertFold_of_nonneg hy.2.le]
    rw [hJ]
    ring
  have hrhs_pos : ∫ x in χ.map '' B₂_pos, g x * v x =
      ∫ y in B₂_pos, (χ.reflectedJacobian y * χ.reflectedForcing g y) * ψ y := by
    rw [hcov_rhs]
    refine setIntegral_congr_fun hpos_meas fun y hy ↦ ?_
    rw [smul_eq_mul, (hv_on y hy.1).1]
    have hJ : |(fderiv ℝ χ.map y).det| = χ.reflectedJacobian y := by
      rw [χ.reflectedJacobian_apply, vertFold_of_nonneg hy.2.le]
    have hg_eq : g (χ.map y) = χ.reflectedForcing g y := by
      rw [χ.reflectedForcing_apply, vertFold_of_nonneg hy.2.le]
    rw [hJ, hg_eq]
    ring
  rw [← hlhs_pos, ← hlhs_Ω, ← hrhs_pos, ← hrhs_Ω]
  exact hweak

/-- Helper: unfolding the symmetrized half-ball weak identity into the full-ball reflected
divergence-form weak PDE on `B(0, r₂)`. -/
private lemma evenReflected_weakPDE {m : ℕ} {θ lam : ℝ}
    {D : GaussGreenBundle (m + 1)} (hD : IsSmoothNeumannDomain θ D)
    {z : EuclideanSpace ℝ (Fin (m + 1))} (χ : TauCeti.PDE.ConormalChart m θ D.interiorSet z)
    {r₂ : ℝ} (hr₂_lt : r₂ < χ.radius)
    {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hg : MemSpatialHolder θ D.interiorSet g)
    {u : W1p volume ⟨D.interiorSet, hD.isOpen⟩ 2}
    (hu : IsWeakScreenedNeumannSolution lam g u)
    {u_hat : W1p volume
      ⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂, isOpen_ball⟩ 2}
    (hv_pos : W1p.value u_hat =ᵐ[volume.restrict
        (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂ ∩
          {y | 0 < verticalCoord y})]
      fun y ↦ W1p.value u (χ.map y))
    (hg_pos : W1p.gradient u_hat =ᵐ[volume.restrict
        (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂ ∩
          {y | 0 < verticalCoord y})]
      fun y ↦ (fderiv ℝ χ.map y).adjoint (W1p.gradient u (χ.map y)))
    (hv_neg : W1p.value u_hat =ᵐ[volume.restrict
        (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂ ∩
          {y | verticalCoord y < 0})]
      fun y ↦ W1p.value u (χ.map (scrVertRefl m y)))
    (hg_neg : W1p.gradient u_hat =ᵐ[volume.restrict
        (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂ ∩
          {y | verticalCoord y < 0})]
      fun y ↦ scrVertRefl m ((fderiv ℝ χ.map (scrVertRefl m y)).adjoint
        (W1p.gradient u (χ.map (scrVertRefl m y)))))
    (φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂, isOpen_ball⟩, ℝ)) :
    energyFormH1 χ.reflectedPrincipal 0 0 u_hat (W1p.ofTestFunctionₗ volume _ 2 φ) =
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂,
        (χ.reflectedJacobian y * χ.reflectedForcing g y -
          (lam * χ.reflectedJacobian y) * W1p.value u_hat y) * φ y := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let r₁ : ℝ := χ.radius
  let B₂ : Opens E := ⟨ball (0 : E) r₂, isOpen_ball⟩
  let B₂_pos : Set E := ball (0 : E) r₂ ∩ {y | 0 < verticalCoord y}
  let B₂_neg : Set E := ball (0 : E) r₂ ∩ {y | verticalCoord y < 0}
  have hpos_meas : MeasurableSet B₂_pos :=
    measurableSet_ball.inter
      (isOpen_lt continuous_const (continuous_verticalCoord m)).measurableSet
  have hneg_meas : MeasurableSet B₂_neg :=
    measurableSet_ball.inter
      (isOpen_lt (continuous_verticalCoord m) continuous_const).measurableSet
  have hdisj : Disjoint B₂_pos B₂_neg := Set.disjoint_iff.mpr fun y ⟨hy1, hy2⟩ ↦
    lt_asymm (show 0 < verticalCoord y from hy1.2) (show verticalCoord y < 0 from hy2.2)
  have hunion_ae : (B₂_pos ∪ B₂_neg : Set E) =ᵐ[volume] (B₂ : Set E) :=
    upper_union_lower_ae_eq_ball m r₂
  have hB₂_cball : (B₂ : Set E) ⊆ closedBall (0 : E) r₁ :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall hr₂_lt.le)
  have hθ0 : 0 ≤ θ := hD.theta_pos.le
  have hθ1 : θ ≤ 1 := hD.theta_lt_one.le
  obtain ⟨lam_A, Lam_A, hEll⟩ := χ.uniformlyEllipticOn_reflectedPrincipal
  have hA_meas : AEStronglyMeasurable χ.reflectedPrincipal (volume.restrict (B₂ : Set E)) := by
    have hcont_pi : ContinuousOn
        (fun y (i j : Fin (m + 1)) ↦ χ.reflectedPrincipal y i j) (B₂ : Set E) :=
      continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
        (continuous_apply_apply i j).comp_continuousOn
          ((χ.continuousOn_reflectedPrincipal hθ0 hθ1).mono hB₂_cball)
    exact continuous_id.comp_aestronglyMeasurable
      (hcont_pi.aestronglyMeasurable measurableSet_ball)
  obtain ⟨-, -, L_J, hLJ⟩ := χ.lipschitzOnWith_reflectedJacobian hθ0 hθ1
  let ψ : E → ℝ := fun y ↦ φ y + φ (scrVertRefl m y)
  have hpos_id : ∫ y in B₂_pos,
      (matrixBilinearForm (χ.reflectedPrincipal y) (∇ ψ y) (W1p.gradient u_hat y) +
        lam * χ.reflectedJacobian y * W1p.value u_hat y * ψ y) =
      ∫ y in B₂_pos, (χ.reflectedJacobian y * χ.reflectedForcing g y) * ψ y :=
    evenReflected_pos_weakPDE hD χ hr₂_lt hu hv_pos hg_pos φ
  have hgrad_ψ : ∀ y,
      ∇ ψ y = ∇ (φ : E → ℝ) y + scrVertRefl m (∇ (φ : E → ℝ) (scrVertRefl m y)) :=
    fun y ↦ by
      have hd1 : HasFDerivAt (φ : E → ℝ) (fderiv ℝ (φ : E → ℝ) y) y :=
        (φ.contDiff.differentiable (by norm_num) y).hasFDerivAt
      have hd2 : HasFDerivAt (fun w ↦ (φ : E → ℝ) (scrVertRefl m w))
          ((fderiv ℝ (φ : E → ℝ) (scrVertRefl m y)).comp
            (scrVertRefl m).toContinuousLinearMap) y :=
        (φ.contDiff.differentiable (by norm_num) _).hasFDerivAt.comp y
          (scrVertRefl m).toContinuousLinearMap.hasFDerivAt
      refine ext_inner_right ℝ fun w ↦ ?_
      rw [gradient, InnerProductSpace.toDual_symm_apply, (hd1.fun_add hd2).fderiv, add_apply,
        ContinuousLinearMap.comp_apply, inner_add_left]
      have h1 : (fderiv ℝ (φ : E → ℝ) y) w = ⟪∇ (φ : E → ℝ) y, w⟫_ℝ := by
        simp [gradient, InnerProductSpace.toDual_symm_apply]
      have h2 : (fderiv ℝ (φ : E → ℝ) (scrVertRefl m y))
            ((scrVertRefl m).toContinuousLinearMap w) =
          ⟪scrVertRefl m (∇ (φ : E → ℝ) (scrVertRefl m y)), w⟫_ℝ := by
        have hinner : ⟪scrVertRefl m (∇ (φ : E → ℝ) (scrVertRefl m y)), w⟫_ℝ =
            ⟪∇ (φ : E → ℝ) (scrVertRefl m y), scrVertRefl m w⟫_ℝ := by
          rw [← (scrVertRefl m).inner_map_map, scrVertRefl_scrVertRefl]
        rw [hinner]
        simp [gradient, InnerProductSpace.toDual_symm_apply]
      rw [h1, h2]
  have hφ_grad :
      (gradientTestFunctionLp (mu := volume) 2 φ : E → E) =ᵐ[volume.restrict (B₂ : Set E)]
        ∇ (φ : E → ℝ) :=
    gradientTestFunctionLp_apply_ae 2 φ
  have hint_A_B₂ : IntegrableOn (fun y ↦
      matrixBilinearForm (χ.reflectedPrincipal y) (∇ (φ : E → ℝ) y) (W1p.gradient u_hat y))
      (B₂ : Set E) volume := by
    have hEll_B₂ := hEll.mono_set hB₂_cball
    have hint_raw := hEll_B₂.integrable_energyIntegrand_jetField hA_meas
      (b := 0) (c := 0) (beta := 0) (gamma := 0)
      aestronglyMeasurable_zero aestronglyMeasurable_zero
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
      u_hat (W1p.ofTestFunctionₗ volume B₂ 2 φ)
    refine hint_raw.congr ?_
    filter_upwards [hφ_grad] with y hgy
    have hgy' : gradientTestFunctionLp (mu := volume) 2 φ y = ∇ (φ : E → ℝ) y := hgy
    simp [energyIntegrand_apply, jetField_apply, hgy']
  have hint_mass_B₂ : IntegrableOn (fun y ↦
      (lam * χ.reflectedJacobian y) * W1p.value u_hat y * (φ : E → ℝ) y)
      (B₂ : Set E) volume := by
    have hcont_Jφ : ContinuousOn (fun y ↦ (lam * χ.reflectedJacobian y) * (φ : E → ℝ) y)
        (closedBall (0 : E) r₂) :=
      (continuousOn_const.mul
        (hLJ.continuousOn.mono (closedBall_subset_closedBall hr₂_lt.le))).mul
        φ.contDiff.continuous.continuousOn
    have hmem2 : MemLp (fun y ↦ (lam * χ.reflectedJacobian y) * (φ : E → ℝ) y) 2
        (volume.restrict (B₂ : Set E)) :=
      hcont_Jφ.memLp_restrict_of_subset_isCompact (isCompact_closedBall 0 r₂)
        measurableSet_ball ball_subset_closedBall 2
    have hmul := (Lp.memLp (W1p.value u_hat)).integrable_mul hmem2
    exact hmul.congr (Eventually.of_forall fun y ↦ by dsimp only [Pi.mul_apply]; ring)
  have hint_rhs_B₂ : IntegrableOn (fun y ↦
      (χ.reflectedJacobian y * χ.reflectedForcing g y) * (φ : E → ℝ) y)
      (B₂ : Set E) volume := by
    obtain ⟨C_g, _, hCg⟩ := χ.holderOnWith_reflectedForcing hθ0 hθ1
    have hcont_Jg : ContinuousOn (fun y ↦ χ.reflectedJacobian y * χ.reflectedForcing g y)
        (closedBall (0 : E) r₁) :=
      (hCg g hg).2.continuousOn (Real.toNNReal_pos.mpr hD.theta_pos)
    have hcont : ContinuousOn (fun y ↦
        (χ.reflectedJacobian y * χ.reflectedForcing g y) * (φ : E → ℝ) y)
        (closedBall (0 : E) r₂) :=
      (hcont_Jg.mono (closedBall_subset_closedBall hr₂_lt.le)).mul
        φ.contDiff.continuous.continuousOn
    exact (hcont.integrableOn_compact (isCompact_closedBall 0 r₂)).mono_set ball_subset_closedBall
  have hmp_pos_neg : MeasurePreserving (scrVertRefl m)
      (volume.restrict B₂_pos) (volume.restrict B₂_neg) :=
    measurePreserving_vertReflect_pos_neg m r₂
  have hA_neg_eq : ∫ y in B₂_neg,
      matrixBilinearForm (χ.reflectedPrincipal y) (∇ (φ : E → ℝ) y) (W1p.gradient u_hat y) =
      ∫ y in B₂_pos,
        matrixBilinearForm (χ.reflectedPrincipal y)
          (scrVertRefl m (∇ (φ : E → ℝ) (scrVertRefl m y))) (W1p.gradient u_hat y) := by
    rw [← hmp_pos_neg.integral_comp (scrVertRefl m).toHomeomorph.measurableEmbedding _]
    refine setIntegral_congr_ae hpos_meas ?_
    have h1 := ae_restrict_iff' hpos_meas |>.mp hg_pos
    have h2 := ae_restrict_iff' hpos_meas |>.mp (hmp_pos_neg.quasiMeasurePreserving.ae hg_neg)
    filter_upwards [h1, h2] with y hgp hgn hy
    have hρN : verticalCoord (scrVertRefl m y) < 0 := by
      rw [verticalCoord_vertReflect]; linarith [show 0 < verticalCoord y from hy.2]
    have hgp' := hgp hy
    have hgn' : W1p.gradient u_hat (scrVertRefl m y) = scrVertRefl m (W1p.gradient u_hat y) := by
      have h := hgn hy
      simp only [scrVertRefl_scrVertRefl] at h
      rw [h, hgp']
    rw [χ.reflectedPrincipal_of_neg hρN, scrVertRefl_scrVertRefl,
      matrixBilinearForm_conj_reflectMat, hgn', scrVertRefl_scrVertRefl,
      ← χ.reflectedPrincipal_of_nonneg hy.2.le]
  have hmass_neg_eq : ∫ y in B₂_neg,
      (lam * χ.reflectedJacobian y) * W1p.value u_hat y * (φ : E → ℝ) y =
      ∫ y in B₂_pos,
        (lam * χ.reflectedJacobian y) * W1p.value u_hat y *
          (φ : E → ℝ) (scrVertRefl m y) := by
    rw [← hmp_pos_neg.integral_comp (scrVertRefl m).toHomeomorph.measurableEmbedding _]
    refine setIntegral_congr_ae hpos_meas ?_
    have h1 := ae_restrict_iff' hpos_meas |>.mp hv_pos
    have h2 := ae_restrict_iff' hpos_meas |>.mp (hmp_pos_neg.quasiMeasurePreserving.ae hv_neg)
    filter_upwards [h1, h2] with y hvp hvn hy
    have hvp' := hvp hy
    have hvn' : W1p.value u_hat (scrVertRefl m y) = W1p.value u_hat y := by
      have h := hvn hy
      simp only [scrVertRefl_scrVertRefl] at h
      exact h.trans hvp'.symm
    rw [χ.reflectedJacobian_vertReflect, hvn']
  have hrhs_neg_eq : ∫ y in B₂_neg,
      (χ.reflectedJacobian y * χ.reflectedForcing g y) * (φ : E → ℝ) y =
      ∫ y in B₂_pos,
        (χ.reflectedJacobian y * χ.reflectedForcing g y) *
          (φ : E → ℝ) (scrVertRefl m y) := by
    rw [← hmp_pos_neg.integral_comp (scrVertRefl m).toHomeomorph.measurableEmbedding _]
    refine setIntegral_congr_fun hpos_meas fun y _ ↦ ?_
    rw [χ.reflectedJacobian_vertReflect, χ.reflectedForcing_vertReflect]
  have hsplit_int : ∀ {F : E → ℝ}, IntegrableOn F (B₂ : Set E) volume →
      ∫ y in (B₂ : Set E), F y =
        (∫ y in B₂_pos, F y) + ∫ y in B₂_neg, F y := fun hF ↦ by
    rw [← setIntegral_congr_set hunion_ae,
      setIntegral_union hdisj hneg_meas (hF.mono_set inter_subset_left)
        (hF.mono_set inter_subset_left)]
  have hint_A_pos1 : IntegrableOn (fun y ↦
      matrixBilinearForm (χ.reflectedPrincipal y) (∇ (φ : E → ℝ) y) (W1p.gradient u_hat y))
      B₂_pos volume := hint_A_B₂.mono_set inter_subset_left
  have hint_A_pos2 : IntegrableOn (fun y ↦
      matrixBilinearForm (χ.reflectedPrincipal y)
        (scrVertRefl m (∇ (φ : E → ℝ) (scrVertRefl m y))) (W1p.gradient u_hat y))
      B₂_pos volume := by
    have hcomp := (hmp_pos_neg.integrable_comp_emb
      (scrVertRefl m).toHomeomorph.measurableEmbedding).mpr (hint_A_B₂.mono_set inter_subset_left)
    refine hcomp.congr ?_
    filter_upwards [hg_pos, hmp_pos_neg.quasiMeasurePreserving.ae hg_neg,
      ae_restrict_mem hpos_meas] with y hgp hgn hy
    have hρN : verticalCoord (scrVertRefl m y) < 0 := by
      rw [verticalCoord_vertReflect]; linarith [show 0 < verticalCoord y from hy.2]
    have hgn' : W1p.gradient u_hat (scrVertRefl m y) = scrVertRefl m (W1p.gradient u_hat y) := by
      rw [scrVertRefl_scrVertRefl] at hgn
      rw [hgn, hgp]
    dsimp only [Function.comp_apply]
    rw [χ.reflectedPrincipal_of_neg hρN, scrVertRefl_scrVertRefl,
      matrixBilinearForm_conj_reflectMat, hgn', scrVertRefl_scrVertRefl,
      ← χ.reflectedPrincipal_of_nonneg hy.2.le]
  have hint_mass_pos1 : IntegrableOn (fun y ↦
      (lam * χ.reflectedJacobian y) * W1p.value u_hat y * (φ : E → ℝ) y)
      B₂_pos volume := hint_mass_B₂.mono_set inter_subset_left
  have hint_mass_pos2 : IntegrableOn (fun y ↦
      (lam * χ.reflectedJacobian y) * W1p.value u_hat y * (φ : E → ℝ) (scrVertRefl m y))
      B₂_pos volume := by
    have hcomp := (hmp_pos_neg.integrable_comp_emb
      (scrVertRefl m).toHomeomorph.measurableEmbedding).mpr
      (hint_mass_B₂.mono_set inter_subset_left)
    refine hcomp.congr ?_
    filter_upwards [hv_pos, hmp_pos_neg.quasiMeasurePreserving.ae hv_neg] with y hvp hvn
    dsimp only [Function.comp_apply] at hvn ⊢
    rw [scrVertRefl_scrVertRefl] at hvn
    rw [χ.reflectedJacobian_vertReflect, hvn, ← hvp]
  have hint_rhs_pos1 : IntegrableOn (fun y ↦
      (χ.reflectedJacobian y * χ.reflectedForcing g y) * (φ : E → ℝ) y)
      B₂_pos volume := hint_rhs_B₂.mono_set inter_subset_left
  have hint_rhs_pos2 : IntegrableOn (fun y ↦
      (χ.reflectedJacobian y * χ.reflectedForcing g y) * (φ : E → ℝ) (scrVertRefl m y))
      B₂_pos volume := by
    have hcomp := (hmp_pos_neg.integrable_comp_emb
      (scrVertRefl m).toHomeomorph.measurableEmbedding).mpr
      (hint_rhs_B₂.mono_set inter_subset_left)
    refine hcomp.congr (Eventually.of_forall fun y ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [χ.reflectedJacobian_vertReflect, χ.reflectedForcing_vertReflect]
  have hpos_lhs_expand : ∫ y in B₂_pos,
      (matrixBilinearForm (χ.reflectedPrincipal y) (∇ ψ y) (W1p.gradient u_hat y) +
        lam * χ.reflectedJacobian y * W1p.value u_hat y * ψ y) =
      ((∫ y in B₂_pos, matrixBilinearForm (χ.reflectedPrincipal y)
          (∇ (φ : E → ℝ) y) (W1p.gradient u_hat y)) +
        ∫ y in B₂_pos, matrixBilinearForm (χ.reflectedPrincipal y)
          (scrVertRefl m (∇ (φ : E → ℝ) (scrVertRefl m y))) (W1p.gradient u_hat y)) +
      ((∫ y in B₂_pos,
          (lam * χ.reflectedJacobian y) * W1p.value u_hat y * (φ : E → ℝ) y) +
        ∫ y in B₂_pos,
          (lam * χ.reflectedJacobian y) * W1p.value u_hat y *
            (φ : E → ℝ) (scrVertRefl m y)) := by
    have hfun : (fun y ↦
        matrixBilinearForm (χ.reflectedPrincipal y) (∇ ψ y) (W1p.gradient u_hat y) +
          lam * χ.reflectedJacobian y * W1p.value u_hat y * ψ y) =
        fun y ↦
          (matrixBilinearForm (χ.reflectedPrincipal y)
              (∇ (φ : E → ℝ) y) (W1p.gradient u_hat y) +
            matrixBilinearForm (χ.reflectedPrincipal y)
              (scrVertRefl m (∇ (φ : E → ℝ) (scrVertRefl m y)))
              (W1p.gradient u_hat y)) +
          ((lam * χ.reflectedJacobian y) * W1p.value u_hat y * (φ : E → ℝ) y +
            (lam * χ.reflectedJacobian y) * W1p.value u_hat y *
              (φ : E → ℝ) (scrVertRefl m y)) := by
      funext y
      rw [hgrad_ψ y, map_add, add_apply]
      dsimp only [ψ]
      ring
    have hA_sum : Integrable (fun y ↦
        matrixBilinearForm (χ.reflectedPrincipal y)
          (∇ (φ : E → ℝ) y) (W1p.gradient u_hat y) +
        matrixBilinearForm (χ.reflectedPrincipal y)
          (scrVertRefl m (∇ (φ : E → ℝ) (scrVertRefl m y))) (W1p.gradient u_hat y))
        (volume.restrict B₂_pos) := hint_A_pos1.add hint_A_pos2
    have hm_sum : Integrable (fun y ↦
        (lam * χ.reflectedJacobian y) * W1p.value u_hat y * (φ : E → ℝ) y +
        (lam * χ.reflectedJacobian y) * W1p.value u_hat y * (φ : E → ℝ) (scrVertRefl m y))
        (volume.restrict B₂_pos) := hint_mass_pos1.add hint_mass_pos2
    rw [hfun, integral_add hA_sum hm_sum,
      integral_add hint_A_pos1 hint_A_pos2, integral_add hint_mass_pos1 hint_mass_pos2]
  have hpos_rhs_expand : ∫ y in B₂_pos,
      (χ.reflectedJacobian y * χ.reflectedForcing g y) * ψ y =
      (∫ y in B₂_pos, (χ.reflectedJacobian y * χ.reflectedForcing g y) * (φ : E → ℝ) y) +
        ∫ y in B₂_pos,
          (χ.reflectedJacobian y * χ.reflectedForcing g y) *
            (φ : E → ℝ) (scrVertRefl m y) := by
    have hfun : (fun y ↦ (χ.reflectedJacobian y * χ.reflectedForcing g y) * ψ y) =
        fun y ↦ (χ.reflectedJacobian y * χ.reflectedForcing g y) * (φ : E → ℝ) y +
          (χ.reflectedJacobian y * χ.reflectedForcing g y) *
            (φ : E → ℝ) (scrVertRefl m y) := by
      funext y; dsimp only [ψ]; ring
    rw [hfun, integral_add hint_rhs_pos1 hint_rhs_pos2]
  have hfull_eq : (∫ y in (B₂ : Set E), matrixBilinearForm (χ.reflectedPrincipal y)
        (∇ (φ : E → ℝ) y) (W1p.gradient u_hat y)) +
      (∫ y in (B₂ : Set E),
        (lam * χ.reflectedJacobian y) * W1p.value u_hat y * (φ : E → ℝ) y) =
      ∫ y in (B₂ : Set E),
        (χ.reflectedJacobian y * χ.reflectedForcing g y) * (φ : E → ℝ) y := by
    rw [hsplit_int hint_A_B₂, hsplit_int hint_mass_B₂, hsplit_int hint_rhs_B₂,
      hA_neg_eq, hmass_neg_eq, hrhs_neg_eq, ← hpos_lhs_expand, ← hpos_rhs_expand]
    exact hpos_id
  have hlhs_energy : energyFormH1 χ.reflectedPrincipal 0 0 u_hat
      (W1p.ofTestFunctionₗ volume B₂ 2 φ) =
      ∫ y in (B₂ : Set E), matrixBilinearForm (χ.reflectedPrincipal y)
        (∇ (φ : E → ℝ) y) (W1p.gradient u_hat y) := by
    rw [energyFormH1_def]
    refine integral_congr_ae ?_
    filter_upwards [hφ_grad] with y hgy
    have hgy' : gradientTestFunctionLp (mu := volume) 2 φ y = ∇ (φ : E → ℝ) y := hgy
    simp only [Pi.zero_apply, jetField_apply, Opens.coe_mk, energyIntegrand_apply,
      matrixBilinearForm_apply, driftForm_apply, inner_zero_left, zero_mul, add_zero,
      massForm_apply]
    rw [W1p.gradient_ofTestFunctionₗ, hgy']
  have hrhs_sub : ∫ y in (B₂ : Set E),
      (χ.reflectedJacobian y * χ.reflectedForcing g y -
        (lam * χ.reflectedJacobian y) * W1p.value u_hat y) * (φ : E → ℝ) y =
      (∫ y in (B₂ : Set E),
        (χ.reflectedJacobian y * χ.reflectedForcing g y) * (φ : E → ℝ) y) -
        ∫ y in (B₂ : Set E),
          (lam * χ.reflectedJacobian y) * W1p.value u_hat y * (φ : E → ℝ) y := by
    have hfun : (fun y ↦ (χ.reflectedJacobian y * χ.reflectedForcing g y -
          (lam * χ.reflectedJacobian y) * W1p.value u_hat y) * (φ : E → ℝ) y) =
        fun y ↦ (χ.reflectedJacobian y * χ.reflectedForcing g y) * (φ : E → ℝ) y -
          (lam * χ.reflectedJacobian y) * W1p.value u_hat y * (φ : E → ℝ) y := by
      funext y; ring
    rw [hfun, integral_sub hint_rhs_B₂ hint_mass_B₂]
  change energyFormH1 χ.reflectedPrincipal 0 0 u_hat (W1p.ofTestFunctionₗ volume B₂ 2 φ) =
    ∫ y in (B₂ : Set E),
      (χ.reflectedJacobian y * χ.reflectedForcing g y -
        (lam * χ.reflectedJacobian y) * W1p.value u_hat y) * (φ : E → ℝ) y
  rw [hlhs_energy, hrhs_sub]
  linarith

/-- **Even reflection of a weak screened Neumann solution**: on any concentric ball
$B(0, r_2)$ with $0 < r_2 < \chi.\mathrm{radius}$, every weak screened Neumann solution
$u \in H^1(\Omega)$ of $-\Delta u + \lambda u = g$ ($\lambda > 0$,
$g \in C^\theta(\overline{\Omega})$) reflects across $\{y_m = 0\}$ to an even Sobolev function
$\hat{u} \in H^1(B(0, r_2))$ satisfying the reflected divergence-form weak PDE with coefficients
$\hat{A}$, $\hat{J}$, $\hat{g}$, together with uniform $H^1$ and $L^\infty$ bounds. -/
public theorem ConormalChart.exists_evenReflected_weakSolution {m : ℕ} {θ lam : ℝ}
    {D : GaussGreenBundle (m + 1)} (hD : IsSmoothNeumannDomain θ D) (hlam : 0 < lam)
    {z : EuclideanSpace ℝ (Fin (m + 1))} (χ : TauCeti.PDE.ConormalChart m θ D.interiorSet z)
    {r₂ : ℝ} (hr₂_pos : 0 < r₂) (hr₂_lt : r₂ < χ.radius) :
    ∃ C_ref : ℝ, 0 ≤ C_ref ∧
      ∀ (g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ), MemSpatialHolder θ D.interiorSet g →
      ∀ (u : W1p volume ⟨D.interiorSet, hD.isOpen⟩ 2),
        IsWeakScreenedNeumannSolution lam g u →
        ∃ u_hat : W1p volume
            ⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂, isOpen_ball⟩ 2,
          ‖u_hat‖ ≤ C_ref * ‖u‖ ∧
          (W1p.value u_hat =ᵐ[volume.restrict
              (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂ ∩
                {y | 0 < verticalCoord y})]
            fun y ↦ W1p.value u (χ.map y)) ∧
          (W1p.value u_hat ∘ scrVertRefl m =ᵐ[volume.restrict
              (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂)]
            W1p.value u_hat) ∧
          (∀ᵐ y ∂volume.restrict
              (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂),
            |W1p.value u_hat y| ≤ spatialHolderNorm θ D.interiorSet g / lam) ∧
          (∀ φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂, isOpen_ball⟩, ℝ),
            energyFormH1 χ.reflectedPrincipal 0 0 u_hat
                (W1p.ofTestFunctionₗ volume _ 2 φ) =
              ∫ y in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂,
                (χ.reflectedJacobian y * χ.reflectedForcing g y -
                  (lam * χ.reflectedJacobian y) * W1p.value u_hat y) * φ y) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let r₁ : ℝ := χ.radius
  let B₂ : Opens E := ⟨ball (0 : E) r₂, isOpen_ball⟩
  let B₂_pos : Set E := ball (0 : E) r₂ ∩ {y | 0 < verticalCoord y}
  let B₂_neg : Set E := ball (0 : E) r₂ ∩ {y | verticalCoord y < 0}
  have hpos_open : IsOpen B₂_pos :=
    isOpen_ball.inter (isOpen_lt continuous_const (continuous_verticalCoord m))
  have hneg_open : IsOpen B₂_neg :=
    isOpen_ball.inter (isOpen_lt (continuous_verticalCoord m) continuous_const)
  have hpos_meas : MeasurableSet B₂_pos := hpos_open.measurableSet
  have hneg_meas : MeasurableSet B₂_neg := hneg_open.measurableSet
  have hdisj : Disjoint B₂_pos B₂_neg := Set.disjoint_iff.mpr fun y ⟨hy1, hy2⟩ ↦
    lt_asymm (show 0 < verticalCoord y from hy1.2) (show verticalCoord y < 0 from hy2.2)
  have hunion_ae : (B₂_pos ∪ B₂_neg : Set E) =ᵐ[volume] (B₂ : Set E) :=
    upper_union_lower_ae_eq_ball m r₂
  have hmp_pos_neg : MeasurePreserving (scrVertRefl m)
      (volume.restrict B₂_pos) (volume.restrict B₂_neg) :=
    measurePreserving_vertReflect_pos_neg m r₂
  have hmp_neg_pos : MeasurePreserving (scrVertRefl m)
      (volume.restrict B₂_neg) (volume.restrict B₂_pos) :=
    measurePreserving_vertReflect_neg_pos m r₂
  have hB₂_cball : (B₂ : Set E) ⊆ closedBall (0 : E) r₁ :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall hr₂_lt.le)
  have hpos_cball : B₂_pos ⊆ closedBall (0 : E) r₁ := inter_subset_left.trans hB₂_cball
  have hpos_maps : MapsTo χ.map B₂_pos D.interiorSet :=
    fun y hy ↦ (χ.mem_domain_iff y (hpos_cball hy)).mpr hy.2
  have hpos_inj : InjOn χ.map B₂_pos := by
    rw [← χ.coe_homeomorph]
    exact χ.homeomorph.injOn.mono (hpos_cball.trans χ.closedBall_subset_source)
  have hpos_diff : DifferentiableOn ℝ χ.map B₂_pos :=
    (χ.contDiff_map.differentiable (by norm_num)).differentiableOn
  obtain ⟨c₀, hc₀, hdet⟩ := χ.det_lower
  obtain ⟨C_ref, hC_ref_nn, href⟩ :=
    ConormalChart.exists_evenReflected_sob hD.isOpen χ hr₂_pos hr₂_lt
  refine ⟨C_ref, hC_ref_nn, fun g hg u hu ↦ ?_⟩
  obtain ⟨u_hat, hnorm, hv_pos, hg_pos, hv_neg, hg_neg⟩ := href u
  let u_val : E → ℝ := W1p.value u_hat
  have heven_u : u_val ∘ scrVertRefl m =ᵐ[volume.restrict (B₂ : Set E)] u_val := by
    change ∀ᵐ y ∂volume.restrict (B₂ : Set E), u_val (scrVertRefl m y) = u_val y
    rw [← Measure.restrict_congr_set hunion_ae, Measure.restrict_union hdisj hneg_meas,
      ae_add_measure_iff]
    refine ⟨?_, ?_⟩
    · filter_upwards [hv_pos, hmp_pos_neg.quasiMeasurePreserving.ae hv_neg] with y h1 h2
      have h2' : u_val (scrVertRefl m y) = W1p.value u (χ.map y) := by
        simpa only [Function.comp_apply, scrVertRefl_scrVertRefl] using h2
      exact h2'.trans h1.symm
    · filter_upwards [hv_neg, hmp_neg_pos.quasiMeasurePreserving.ae hv_pos] with y h1 h2
      exact h2.trans h1.symm
  have hg_cont : ContinuousOn g (closure D.interiorSet) := (memSpatialHolder_iff.mp hg).2.2.1
  have hg_memLp : MemLp g 2 (volume.restrict D.interiorSet) :=
    hg_cont.memLp_restrict_of_subset_isCompact hD.isBounded.isCompact_closure
      hD.isOpen.measurableSet subset_closure 2
  have hM_nn : 0 ≤ spatialHolderNorm θ D.interiorSet g := by
    rw [spatialHolderNorm_apply]; exact ENNReal.toReal_nonneg
  have hg_abs : ∀ᵐ x ∂volume.restrict D.interiorSet,
      |g x| ≤ spatialHolderNorm θ D.interiorSet g := by
    filter_upwards [ae_restrict_mem hD.isOpen.measurableSet] with x hx
    exact abs_le_spatialHolderNorm hg (subset_closure hx)
  have hu_linf := ae_abs_value_le_of_isWeakScreenedNeumannSolution hlam hM_nn hg_memLp hg_abs hu
  have hmap_ac : Measure.map χ.map (volume.restrict B₂_pos) ≪
      volume.restrict D.interiorSet :=
    Measure.absolutelyContinuous_of_le_smul
      (map_restrict_le_smul_restrict_of_differentiableOn volume hpos_open hpos_diff hpos_inj
        hpos_maps hc₀ (fun y hy ↦ hdet y (hpos_cball hy)))
  have hlinf_pos : ∀ᵐ y ∂volume.restrict B₂_pos,
      |u_val y| ≤ spatialHolderNorm θ D.interiorSet g / lam := by
    have h1 := ae_comp_of_map_absolutelyContinuous
      (hpos_diff.continuousOn.aemeasurable hpos_meas) hmap_ac hu_linf
    filter_upwards [hv_pos, h1] with y hvy hbd
    have hvy' : u_val y = W1p.value u (χ.map y) := hvy
    rw [hvy']
    exact hbd
  have hlinf_hat : ∀ᵐ y ∂volume.restrict (B₂ : Set E),
      |u_val y| ≤ spatialHolderNorm θ D.interiorSet g / lam := by
    rw [← Measure.restrict_congr_set hunion_ae, Measure.restrict_union hdisj hneg_meas,
      ae_add_measure_iff]
    refine ⟨hlinf_pos, ?_⟩
    filter_upwards [hv_neg, hmp_neg_pos.quasiMeasurePreserving.ae hv_pos,
      hmp_neg_pos.quasiMeasurePreserving.ae hlinf_pos] with y h1 h2 h3
    dsimp only [Function.comp_apply, u_val] at h2 h3 ⊢
    rw [h1, ← h2]
    exact h3
  exact ⟨u_hat, hnorm, hv_pos, heven_u, hlinf_hat, fun φ ↦
    evenReflected_weakPDE hD χ hr₂_lt hg hu hv_pos hg_pos hv_neg hg_neg φ⟩

end WeakReflection

end PaperLib.Analysis.ParabolicEllipticSchauder
