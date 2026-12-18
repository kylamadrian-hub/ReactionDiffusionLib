/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ParabolicEllipticSchauder.BoundaryExtension
public import PaperLib.Analysis.ParabolicEllipticSchauder.InteriorLift
public import PaperLib.Analysis.ParabolicEllipticSchauder.EvenReflection
public import PaperLib.Analysis.ParabolicEllipticSchauder.LocalGradientHolder

import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Boundary Cutoff Weak PDE and Whole-Space Identification

This module provides the PDE-level machinery behind the boundary $C^{2,\theta}$ Schauder lift,
proved unconditionally under standard Lean axioms:

1. **Measure-zero pushforward** (`ae_pushforward_of_openPartialHomeomorph`,
   `ae_pushforward_along_conormalChart`): transfers an a.e. equality from an open domain subset
   along a differentiable `OpenPartialHomeomorph` (and in particular from an upper half-ball in
   `ConormalChart` coordinates) via `addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero`.
2. **Boundary cutoff weak PDE** (`boundary_cutoff_weak_pde`): multiplies the $C^{1,\theta}$
   representative `u_rep` of the reflected solution `u_hat` on `ball 0 r_int` by a smooth cutoff
   `η` supported inside `closedBall 0 r_supp` (for arbitrary nested radii `r_supp < r_int`,
   `r_supp < r_agree`, `r_int ≤ r_weak ≤ χ.radius`). Integration by parts on each entry
   `g_{ij} = φ * Ā_{ij} * ∂_j η` produces the exact drift cancellation
   `± ∑ d_{ij} ∂_j η u_rep φ` against `⟪b_A, ∇ (η u_rep)⟫ φ`, leaving only
   `∑ d_{ij} (η ∂_j u_rep)`.
3. **Whole-space elliptic identification** (`boundary_c2_eq_cutoff`): identifies any global
   `C2HolderSpace` solution `w` of `∑ Ā_{ij} ∂_i ∂_j w - γ w = -H_hs` with a compactly supported
   $C^1$ weak solution `w₀` via `eq_zero_of_weak_wholeSpace_coercive`.

## Main declarations

* `PaperLib.Analysis.ParabolicEllipticSchauder.ae_pushforward_of_openPartialHomeomorph`
* `PaperLib.Analysis.ParabolicEllipticSchauder.ae_pushforward_along_conormalChart`
* `PaperLib.Analysis.ParabolicEllipticSchauder.boundary_cutoff_weak_pde`
* `PaperLib.Analysis.ParabolicEllipticSchauder.boundary_c2_eq_cutoff`

## References

* S. Agmon, A. Douglis, and L. Nirenberg, *Estimates near the boundary for solutions of elliptic
  partial differential equations satisfying general boundary conditions. I*, Comm. Pure Appl. Math.
  **12** (1959), 623–727, DOI: 10.1002/cpa.3160120405.
* G. M. Lieberman, *Oblique Derivative Problems for Elliptic Equations*, World Scientific, 2012,
  DOI: 10.1142/8679.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, DOI: 10.1007/978-3-642-61798-0.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Amer. Math. Soc., 2010,
  DOI: 10.1090/gsm/019.
* Companion exposition (`BoundaryCutoff.tex`):
  `\label{sec:pes-boundary-cutoff}`, `\label{thm:pes-ae-pushforward-diffeo}`,
  `\label{cor:pes-ae-pushforward-conormal}`, `\label{thm:pes-boundary-cutoff-weak-pde}`,
  `\label{thm:pes-boundary-c2-eq-cutoff}`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Topology TopologicalSpace Filter
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal
open scoped BoundedContinuousFunction

namespace PaperLib.Analysis.ParabolicEllipticSchauder

section BoundaryLiftHelpers

/-- Measure-zero pushforward of an a.e. equality along a differentiable `OpenPartialHomeomorph`
from an open subset `S ⊆ φ.source` to its image `φ '' S`. -/
theorem ae_pushforward_of_openPartialHomeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {α : Type*}
    (φ : OpenPartialHomeomorph E E) {S : Set E}
    (hS_open : IsOpen S) (hS_sub : S ⊆ φ.source)
    (hφ_diff : DifferentiableOn ℝ φ S)
    {f_y f_x : E → α}
    (hae : f_y =ᵐ[μ.restrict S] fun y ↦ f_x (φ y)) :
    f_x =ᵐ[μ.restrict (φ '' S)] fun x ↦ f_y (φ.symm x) := by
  have himg_open : IsOpen (φ '' S) :=
    φ.isOpen_image_of_subset_source hS_open hS_sub
  let N : Set E := {y ∈ S | f_y y ≠ f_x (φ y)}
  have hN_zero : μ N = 0 := by
    have h1 := (ae_restrict_iff' hS_open.measurableSet).mp hae
    rw [ae_iff] at h1
    have hEq : N = {y : E | ¬ (y ∈ S → f_y y = f_x (φ y))} := by
      ext y; simp [N]
    rwa [hEq]
  have hmap_N_zero : μ (φ '' N) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
      (hφ_diff.mono fun y hy ↦ hy.1) hN_zero
  change ∀ᵐ x ∂μ.restrict (φ '' S), f_x x = f_y (φ.symm x)
  rw [ae_restrict_iff' himg_open.measurableSet]
  have hcompl_ae : ∀ᵐ x ∂μ, x ∉ φ '' N := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hmap_N_zero
  filter_upwards [hcompl_ae] with x hxN hx_img
  rcases hx_img with ⟨y, hyS, rfl⟩
  rw [φ.left_inv (hS_sub hyS)]
  by_contra hne
  exact hxN ⟨y, ⟨hyS, Ne.symm hne⟩, rfl⟩

/-- Measure-zero pushforward of an a.e. equality along a `ConormalChart` diffeomorphism from the
upper half-ball `ball 0 r ∩ {y_m > 0}` to its image under `χ.homeomorph`. -/
theorem ae_pushforward_along_conormalChart {m : ℕ} {θ r : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {z : EuclideanSpace ℝ (Fin (m + 1))}
    (χ : TauCeti.PDE.ConormalChart m θ Ω z) (hr : r ≤ χ.radius)
    {α : Type*} {f_y f_x : EuclideanSpace ℝ (Fin (m + 1)) → α}
    (hae : f_y =ᵐ[volume.restrict
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r ∩
        {y | 0 < MeasureTheory.verticalCoord y})]
      fun y ↦ f_x (χ.map y)) :
    f_x =ᵐ[volume.restrict
      (χ.homeomorph ''
        (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r ∩
          {y | 0 < MeasureTheory.verticalCoord y}))]
      fun x ↦ f_y (χ.homeomorph.symm x) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let S : Set E := ball (0 : E) r ∩ {y | 0 < MeasureTheory.verticalCoord y}
  have hS_open : IsOpen S :=
    isOpen_ball.inter (isOpen_lt continuous_const (MeasureTheory.continuous_verticalCoord (m + 1)))
  have hS_sub : S ⊆ χ.homeomorph.source :=
    inter_subset_left.trans ((ball_subset_closedBall.trans (closedBall_subset_closedBall hr)).trans
      χ.closedBall_subset_source)
  have hφ_diff : DifferentiableOn ℝ χ.homeomorph S := by
    rw [χ.coe_homeomorph]
    exact (χ.contDiff_map.differentiable (by norm_num)).differentiableOn
  have hae' : f_y =ᵐ[volume.restrict S] fun y ↦ f_x (χ.homeomorph y) := by
    simpa only [χ.coe_homeomorph] using hae
  exact ae_pushforward_of_openPartialHomeomorph χ.homeomorph hS_open hS_sub hφ_diff hae'

private lemma continuousOn_finset_sum_local {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} {t : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma lipschitzWith_mul_of_hasCompactSupport {m : ℕ}
    {f g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {Lf Lg : ℝ≥0}
    (hf_lip : LipschitzWith Lf f) (hf_cpt : HasCompactSupport f)
    (hg_lip : LipschitzWith Lg g) :
    ∃ L : ℝ≥0, LipschitzWith L (fun y ↦ f y * g y) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  obtain ⟨Mf0, hMf0⟩ := hf_cpt.exists_bound_of_continuous hf_lip.continuous
  let Mf : ℝ := max 0 Mf0
  have hMf_nn : 0 ≤ Mf := le_max_left _ _
  have hMf_bd : ∀ y : E, |f y| ≤ Mf := fun y ↦
    (Real.norm_eq_abs _ ▸ hMf0 y).trans (le_max_right _ _)
  obtain ⟨Mg0, hMg0⟩ := hf_cpt.exists_bound_of_continuousOn hg_lip.continuous.continuousOn
  let Mg : ℝ := max 0 Mg0
  have hMg_nn : 0 ≤ Mg := le_max_left _ _
  have hMg_bd : ∀ y ∈ tsupport f, |g y| ≤ Mg := fun y hy ↦
    (Real.norm_eq_abs _ ▸ hMg0 y hy).trans (le_max_right _ _)
  let L : ℝ≥0 := Lf * Mg.toNNReal + Mf.toNNReal * Lg
  refine ⟨L, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.dist_eq, dist_eq_norm]
  by_cases hx : x ∈ tsupport f
  · by_cases hy : y ∈ tsupport f
    · have hsplit : f x * g x - f y * g y = (f x - f y) * g x + f y * (g x - g y) := by ring
      rw [hsplit]
      have h1 : |(f x - f y) * g x| ≤ (Lf : ℝ) * Mg * ‖x - y‖ := by
        rw [abs_mul]
        have hfd : |f x - f y| ≤ (Lf : ℝ) * ‖x - y‖ := by
          simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using hf_lip.dist_le_mul x y
        calc |f x - f y| * |g x| ≤ ((Lf : ℝ) * ‖x - y‖) * Mg :=
              mul_le_mul hfd (hMg_bd x hx) (abs_nonneg _) (by positivity)
          _ = (Lf : ℝ) * Mg * ‖x - y‖ := by ring
      have h2 : |f y * (g x - g y)| ≤ Mf * (Lg : ℝ) * ‖x - y‖ := by
        rw [abs_mul]
        have hgd : |g x - g y| ≤ (Lg : ℝ) * ‖x - y‖ := by
          simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using hg_lip.dist_le_mul x y
        calc |f y| * |g x - g y| ≤ Mf * ((Lg : ℝ) * ‖x - y‖) :=
              mul_le_mul (hMf_bd y) hgd (abs_nonneg _) hMf_nn
          _ = Mf * (Lg : ℝ) * ‖x - y‖ := by ring
      calc |(f x - f y) * g x + f y * (g x - g y)|
          ≤ |(f x - f y) * g x| + |f y * (g x - g y)| := abs_add_le _ _
        _ ≤ (Lf : ℝ) * Mg * ‖x - y‖ + Mf * (Lg : ℝ) * ‖x - y‖ := add_le_add h1 h2
        _ = (L : ℝ) * ‖x - y‖ := by
            simp only [L, NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ hMg_nn,
              Real.coe_toNNReal _ hMf_nn]
            ring
    · have hfy : f y = 0 := image_eq_zero_of_notMem_tsupport hy
      rw [hfy, zero_mul, sub_zero, abs_mul]
      have hfd : |f x| ≤ (Lf : ℝ) * ‖x - y‖ := by
        simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs, hfy, sub_zero] using
          hf_lip.dist_le_mul x y
      calc |f x| * |g x| ≤ ((Lf : ℝ) * ‖x - y‖) * Mg :=
            mul_le_mul hfd (hMg_bd x hx) (abs_nonneg _) (by positivity)
        _ ≤ ((Lf : ℝ) * Mg + Mf * (Lg : ℝ)) * ‖x - y‖ := by
            have hnn : 0 ≤ Mf * (Lg : ℝ) * ‖x - y‖ := by positivity
            linarith
        _ = (L : ℝ) * ‖x - y‖ := by
            simp only [L, NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ hMg_nn,
              Real.coe_toNNReal _ hMf_nn]
  · by_cases hy : y ∈ tsupport f
    · have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [hfx, zero_mul, zero_sub, abs_neg, abs_mul]
      have hfd : |f y| ≤ (Lf : ℝ) * ‖x - y‖ := by
        simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs, hfx, sub_zero,
          norm_sub_rev] using hf_lip.dist_le_mul y x
      calc |f y| * |g y| ≤ ((Lf : ℝ) * ‖x - y‖) * Mg :=
            mul_le_mul hfd (hMg_bd y hy) (abs_nonneg _) (by positivity)
        _ ≤ ((Lf : ℝ) * Mg + Mf * (Lg : ℝ)) * ‖x - y‖ := by
            have hnn : 0 ≤ Mf * (Lg : ℝ) * ‖x - y‖ := by positivity
            linarith
        _ = (L : ℝ) * ‖x - y‖ := by
            simp only [L, NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ hMg_nn,
              Real.coe_toNNReal _ hMf_nn]
    · rw [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hy,
        zero_mul, zero_mul, sub_self, abs_zero]
      positivity

private lemma integrable_piecewise_of_compact_ball {m : ℕ} {r₀ R : ℝ}
    (hr : r₀ < R) {f f_pos f_neg : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf_pos : ContinuousOn f_pos (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R))
    (hf_neg : ContinuousOn f_neg (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R))
    (hf_eq : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r₀,
      f y = if 0 ≤ MeasureTheory.verticalCoord y then f_pos y else f_neg y)
    (hf_zero : ∀ y ∉ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r₀, f y = 0) :
    Integrable f volume := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let K : Set E := closedBall (0 : E) r₀
  have hK_sub : K ⊆ ball (0 : E) R := closedBall_subset_ball hr
  let S_pos : Set E := K ∩ {y | 0 ≤ MeasureTheory.verticalCoord y}
  let S_neg : Set E := K ∩ {y | MeasureTheory.verticalCoord y < 0}
  have hS_pos_meas : MeasurableSet S_pos :=
    isClosed_closedBall.measurableSet.inter
      (isClosed_le continuous_const (MeasureTheory.continuous_verticalCoord (m + 1))).measurableSet
  have hS_neg_meas : MeasurableSet S_neg :=
    isClosed_closedBall.measurableSet.inter
      (isOpen_lt (MeasureTheory.continuous_verticalCoord (m + 1)) continuous_const).measurableSet
  have hpos_int : Integrable (S_pos.indicator f_pos) volume :=
    (integrable_indicator_iff hS_pos_meas).mpr
      (((hf_pos.mono hK_sub).integrableOn_compact
        (isCompact_closedBall (0 : E) r₀)).mono_set inter_subset_left)
  have hneg_int : Integrable (S_neg.indicator f_neg) volume :=
    (integrable_indicator_iff hS_neg_meas).mpr
      (((hf_neg.mono hK_sub).integrableOn_compact
        (isCompact_closedBall (0 : E) r₀)).mono_set inter_subset_left)
  refine (hpos_int.add hneg_int).congr (Eventually.of_forall fun y ↦ ?_)
  dsimp only [Pi.add_apply]
  by_cases hyK : y ∈ K
  · rw [hf_eq y hyK]
    by_cases hv : 0 ≤ MeasureTheory.verticalCoord y
    · have h1 : y ∈ S_pos := ⟨hyK, hv⟩
      have h2 : y ∉ S_neg := fun h ↦ not_lt_of_ge hv h.2
      rw [indicator_of_mem h1, indicator_of_notMem h2, add_zero]
      simp only [hv, ↓reduceIte]
    · have h1 : y ∉ S_pos := fun h ↦ hv h.2
      have h2 : y ∈ S_neg := ⟨hyK, not_le.mp hv⟩
      rw [indicator_of_notMem h1, indicator_of_mem h2, zero_add]
      simp only [hv, ↓reduceIte]
  · have h1 : y ∉ S_pos := fun h ↦ hyK h.1
    have h2 : y ∉ S_neg := fun h ↦ hyK h.1
    rw [indicator_of_notMem h1, indicator_of_notMem h2, add_zero, hf_zero y hyK]

private lemma boundary_cutoff_ibp_coord {m : ℕ} {θ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {z : EuclideanSpace ℝ (Fin (m + 1))}
    (χ : TauCeti.PDE.ConormalChart m θ Ω z)
    {r_supp r_agree r_int : ℝ}
    (hr_supp_int : r_supp < r_int)
    (hr_supp_agree : r_supp < r_agree)
    (hr_int_rad : r_int ≤ χ.radius)
    {A_bar : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {d p_pos p_neg : Fin (m + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hA_agree : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r_agree,
      A_bar y = χ.reflectedPrincipal y)
    (hA_lip : ∀ i j, ∃ L : ℝ≥0, LipschitzWith L (fun y ↦ A_bar y i j))
    (hA_diff_off : ∀ y, MeasureTheory.verticalCoord y ≠ 0 → ∀ i j,
      DifferentiableAt ℝ (fun w ↦ A_bar w i j) y)
    (hd_def : ∀ i j y,
      d i j y = if 0 ≤ MeasureTheory.verticalCoord y then p_pos i j y else p_neg i j y)
    (hd_eq : ∀ i j, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius,
      MeasureTheory.verticalCoord y ≠ 0 →
        fderiv ℝ (fun w ↦ χ.reflectedPrincipal w i j) y (EuclideanSpace.single i 1) = d i j y)
    (hp_pos_cont : ∀ i j, ContinuousOn (p_pos i j)
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius))
    (hp_neg_cont : ∀ i j, ContinuousOn (p_neg i j)
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius))
    {u_rep η : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu_cd1 : ContDiffOn ℝ 1 u_rep
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_int))
    (hη_cd : ContDiff ℝ ∞ η)
    (hη_tsupp : tsupport η ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r_supp)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))), ℝ))
    (i j : Fin (m + 1)) :
    let φf : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := φ
    let ei := EuclideanSpace.single i (1 : ℝ)
    let ej := EuclideanSpace.single j (1 : ℝ)
    Integrable
      (fun y ↦ A_bar y i j * fderiv ℝ φf y ei * fderiv ℝ η y ej * u_rep y) volume ∧
    Integrable
      (fun y ↦ A_bar y i j * fderiv ℝ η y ej * fderiv ℝ u_rep y ei * φf y) volume ∧
    Integrable (fun y ↦ d i j y * fderiv ℝ η y ej * u_rep y * φf y) volume ∧
    Integrable
      (fun y ↦ A_bar y i j * fderiv ℝ (fderiv ℝ η) y ei ej * u_rep y * φf y) volume ∧
    (∫ y, A_bar y i j * fderiv ℝ φf y ei * fderiv ℝ η y ej * u_rep y) =
      -(∫ y, A_bar y i j * fderiv ℝ η y ej * fderiv ℝ u_rep y ei * φf y) -
      (∫ y, d i j y * fderiv ℝ η y ej * u_rep y * φf y) -
      (∫ y, A_bar y i j * fderiv ℝ (fderiv ℝ η) y ei ej * u_rep y * φf y) := by
  intro φf ei ej
  let E := EuclideanSpace ℝ (Fin (m + 1))
  have hsub_ball : closedBall (0 : E) r_supp ⊆ ball (0 : E) r_int :=
    closedBall_subset_ball hr_supp_int
  have hsub_agree : closedBall (0 : E) r_supp ⊆ ball (0 : E) r_agree :=
    closedBall_subset_ball hr_supp_agree
  have hsub_rad : ball (0 : E) r_int ⊆ ball (0 : E) χ.radius :=
    ball_subset_ball hr_int_rad
  have hφ_cd : ContDiff ℝ ∞ φf := φ.contDiff
  have hη_zero_out : ∀ y ∉ closedBall (0 : E) r_supp, η y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport (fun hm ↦ hy (hη_tsupp hm))
  have hηj_zero_out : ∀ y ∉ closedBall (0 : E) r_supp,
      fderiv ℝ η y ej = 0 := fun y hy ↦ by
    have hev : η =ᶠ[𝓝 y] 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with w hw
      exact hη_zero_out w hw
    simp [hev.fderiv_eq]
  have hηij_zero_out : ∀ y ∉ closedBall (0 : E) r_supp,
      fderiv ℝ (fderiv ℝ η) y ei ej = 0 := fun y hy ↦ by
    have hev : fderiv ℝ η =ᶠ[𝓝 y] 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with w hw
      have hev2 : η =ᶠ[𝓝 w] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hw] with u hu
        exact hη_zero_out u hu
      simp [hev2.fderiv_eq]
    simp [hev.fderiv_eq]
  obtain ⟨LA, hLA⟩ := hA_lip i j
  have hA_cont : Continuous (fun y ↦ A_bar y i j) := hLA.continuous
  have hηj_cd : ContDiff ℝ 1 (fun y ↦ fderiv ℝ η y ej) :=
    (ContinuousLinearMap.apply ℝ ℝ ej).contDiff.comp (hη_cd.fderiv_right (m := 1) (by simp))
  have hφi_cont : Continuous (fun y ↦ fderiv ℝ φf y ei) :=
    (ContinuousLinearMap.apply ℝ ℝ ei).continuous.comp
      (hφ_cd.fderiv_right (m := 1) (by simp)).continuous
  have hηij_cont : Continuous (fun y ↦ fderiv ℝ (fderiv ℝ η) y ei ej) :=
    (ContinuousLinearMap.apply ℝ ℝ ej).continuous.comp
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) ei).continuous.comp
        ((hη_cd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := 1) (by simp)).continuous)
  have hdu_cont : ContinuousOn (fun y ↦ fderiv ℝ u_rep y ei) (ball (0 : E) r_int) :=
    (ContinuousLinearMap.apply ℝ ℝ ei).continuous.comp_continuousOn
      (hu_cd1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  have hint_cont : ∀ F : E → ℝ, ContinuousOn F (ball (0 : E) r_int) →
      (∀ y ∉ closedBall (0 : E) r_supp, F y = 0) →
      Integrable F volume := fun F hF hF0 ↦ by
    have hK_int : IntegrableOn F (closedBall (0 : E) r_supp) volume :=
      (hF.mono hsub_ball).integrableOn_compact (isCompact_closedBall (0 : E) r_supp)
    rw [← integrable_indicator_iff isClosed_closedBall.measurableSet] at hK_int
    refine hK_int.congr (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ closedBall (0 : E) r_supp
    · simp [hy]
    · simp [hy, hF0 y hy]
  have hint1 : Integrable (fun y ↦ A_bar y i j * fderiv ℝ φf y ei *
      fderiv ℝ η y ej * u_rep y) volume :=
    hint_cont _ (((hA_cont.continuousOn.mul hφi_cont.continuousOn).mul
      hηj_cd.continuous.continuousOn).mul hu_cd1.continuousOn)
      (fun y hy ↦ by simp [hηj_zero_out y hy])
  have hint2 : Integrable (fun y ↦ A_bar y i j * fderiv ℝ η y ej *
      fderiv ℝ u_rep y ei * φf y) volume :=
    hint_cont _ (((hA_cont.continuousOn.mul hηj_cd.continuous.continuousOn).mul
      hdu_cont).mul hφ_cd.continuous.continuousOn)
      (fun y hy ↦ by simp [hηj_zero_out y hy])
  have hint3 : Integrable (fun y ↦ d i j y * fderiv ℝ η y ej * u_rep y * φf y) volume := by
    refine integrable_piecewise_of_compact_ball hr_supp_int
      (f_pos := fun y ↦ p_pos i j y * fderiv ℝ η y ej * u_rep y * φf y)
      (f_neg := fun y ↦ p_neg i j y * fderiv ℝ η y ej * u_rep y * φf y) ?_ ?_ ?_ ?_
    · exact ((((hp_pos_cont i j).mono hsub_rad).mul hηj_cd.continuous.continuousOn).mul
        hu_cd1.continuousOn).mul hφ_cd.continuous.continuousOn
    · exact ((((hp_neg_cont i j).mono hsub_rad).mul hηj_cd.continuous.continuousOn).mul
        hu_cd1.continuousOn).mul hφ_cd.continuous.continuousOn
    · intro y _; rw [hd_def i j y]; split_ifs <;> rfl
    · intro y hy; simp [hηj_zero_out y hy]
  have hint4 : Integrable (fun y ↦ A_bar y i j * fderiv ℝ (fderiv ℝ η) y ei ej *
      u_rep y * φf y) volume :=
    hint_cont _ (((hA_cont.continuousOn.mul hηij_cont.continuousOn).mul
      hu_cd1.continuousOn).mul hφ_cd.continuous.continuousOn)
      (fun y hy ↦ by simp [hηij_zero_out y hy])
  -- Lipschitz IBP for `g_ij y := (φf y * ∂_j η y) * A_bar y i j` in direction `ei`.
  let h_sm : E → ℝ := fun y ↦ φf y * fderiv ℝ η y ej
  have hh_cd : ContDiff ℝ 1 h_sm := (hφ_cd.of_le (by simp)).mul hηj_cd
  have hh_tsupp : tsupport h_sm ⊆ closedBall (0 : E) r_supp :=
    closure_minimal (fun y hy ↦ by
      by_contra hnot; exact hy (by simp [h_sm, hηj_zero_out y hnot])) isClosed_closedBall
  have hh_cpt : HasCompactSupport h_sm :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r_supp)
      ((subset_tsupport h_sm).trans hh_tsupp)
  obtain ⟨Lh, hLh⟩ := hh_cd.lipschitzWith_of_hasCompactSupport hh_cpt one_ne_zero
  let g_ij : E → ℝ := fun y ↦ h_sm y * A_bar y i j
  obtain ⟨Lg, hLg⟩ := lipschitzWith_mul_of_hasCompactSupport hLh hh_cpt hLA
  have hg_tsupp : tsupport g_ij ⊆ closedBall (0 : E) r_supp :=
    closure_minimal (fun y hy ↦ by
      by_contra hnot; exact hy (by simp [g_ij, h_sm, hηj_zero_out y hnot])) isClosed_closedBall
  have hg_cpt : HasCompactSupport g_ij :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r_supp)
      ((subset_tsupport g_ij).trans hg_tsupp)
  have hibp := TauCeti.integral_lineDeriv_mul_eq_neg_of_contDiffOn (μ := volume) isOpen_ball
    hu_cd1 hLg hg_cpt (hg_tsupp.trans hsub_ball) ei
  have hzero_ae : ∀ᵐ (y : E) ∂volume, MeasureTheory.verticalCoord y ≠ 0 := by
    rw [ae_iff]
    have hset : {y : E | ¬ MeasureTheory.verticalCoord y ≠ 0} =
        {y : E | MeasureTheory.verticalCoord y = 0} := by ext y; simp
    rw [hset]
    exact TauCeti.PDE.volume_verticalCoord_eq_zero m
  have hld_ae : (fun y ↦ lineDeriv ℝ g_ij y ei * u_rep y) =ᵐ[volume]
      fun y ↦ A_bar y i j * fderiv ℝ φf y ei * fderiv ℝ η y ej * u_rep y +
        d i j y * fderiv ℝ η y ej * u_rep y * φf y +
        A_bar y i j * fderiv ℝ (fderiv ℝ η) y ei ej * u_rep y * φf y := by
    filter_upwards [hzero_ae] with y hy0
    by_cases hyK : y ∈ closedBall (0 : E) r_supp
    · have hdφ := (hφ_cd.differentiable (by simp) y).hasFDerivAt
      have hdη1 :=
        ((hη_cd.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero y).hasFDerivAt
      have hdηj : HasFDerivAt (fun w ↦ fderiv ℝ η w ej)
          ((ContinuousLinearMap.apply ℝ ℝ ej).comp (fderiv ℝ (fderiv ℝ η) y)) y :=
        (ContinuousLinearMap.apply ℝ ℝ ej).hasFDerivAt.comp y hdη1
      have hdh : HasFDerivAt h_sm
          (φf y • ((ContinuousLinearMap.apply ℝ ℝ ej).comp (fderiv ℝ (fderiv ℝ η) y)) +
            fderiv ℝ η y ej • fderiv ℝ φf y) y := hdφ.mul hdηj
      have hdA : HasFDerivAt (fun w ↦ A_bar w i j) (fderiv ℝ (fun w ↦ A_bar w i j) y) y :=
        (hA_diff_off y hy0 i j).hasFDerivAt
      have hdg : HasFDerivAt g_ij
          (h_sm y • fderiv ℝ (fun w ↦ A_bar w i j) y +
            A_bar y i j •
              (φf y •
                  ((ContinuousLinearMap.apply ℝ ℝ ej).comp (fderiv ℝ (fderiv ℝ η) y)) +
                fderiv ℝ η y ej • fderiv ℝ φf y)) y := hdh.mul hdA
      rw [hdg.differentiableAt.lineDeriv_eq_fderiv, hdg.fderiv]
      simp only [h_sm, add_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_eq_mul]
      have hdA_eq : fderiv ℝ (fun w ↦ A_bar w i j) y ei = d i j y := by
        have hev : (fun w ↦ A_bar w i j) =ᶠ[𝓝 y] fun w ↦ χ.reflectedPrincipal w i j := by
          filter_upwards [isOpen_ball.mem_nhds (hsub_agree hyK)] with w hw
          exact congrArg (fun M : Matrix _ _ _ ↦ M i j) (hA_agree w (ball_subset_closedBall hw))
        rw [hev.fderiv_eq]
        exact hd_eq i j y (hsub_rad (hsub_ball hyK)) hy0
      rw [hdA_eq]
      ring
    · have hev_g : g_ij =ᶠ[𝓝 y] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hyK] with w hw
        simp [g_ij, h_sm, hηj_zero_out w hw]
      have hdg0 : lineDeriv ℝ g_ij y ei = 0 := by
        have hd0 : HasFDerivAt g_ij (0 : E →L[ℝ] ℝ) y :=
          (hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq hev_g
        rw [hd0.differentiableAt.lineDeriv_eq_fderiv, hd0.fderiv]; simp
      rw [hdg0, hηj_zero_out y hyK, hηij_zero_out y hyK]; ring
  have hlhs_split : ∫ y, lineDeriv ℝ g_ij y ei * u_rep y =
      (∫ y, A_bar y i j * fderiv ℝ φf y ei * fderiv ℝ η y ej * u_rep y) +
      (∫ y, d i j y * fderiv ℝ η y ej * u_rep y * φf y) +
      (∫ y, A_bar y i j * fderiv ℝ (fderiv ℝ η) y ei ej * u_rep y * φf y) := by
    have hint13 : Integrable
        (fun y ↦ A_bar y i j * fderiv ℝ φf y ei * fderiv ℝ η y ej * u_rep y +
          d i j y * fderiv ℝ η y ej * u_rep y * φf y) volume := hint1.add hint3
    rw [integral_congr_ae hld_ae, integral_add hint13 hint4, integral_add hint1 hint3]
  have hrhs_eq : ∫ y, g_ij y * fderiv ℝ u_rep y ei =
      ∫ y, A_bar y i j * fderiv ℝ η y ej * fderiv ℝ u_rep y ei * φf y := by
    congr 1; funext y; dsimp only [g_ij, h_sm]; ring
  refine ⟨hint1, hint2, hint3, hint4, ?_⟩
  linarith [hibp, hlhs_split, hrhs_eq]

/-- Whole-space coercive weak PDE satisfied by the cut-off reflected solution `w₀ = η * u_rep`,
with exact cancellation of `± ∑ d_{ij} ∂_j η u_rep φ` against the divergence drift `b_A`. -/
theorem boundary_cutoff_weak_pde {m : ℕ} {θ lam γ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {z : EuclideanSpace ℝ (Fin (m + 1))}
    (χ : TauCeti.PDE.ConormalChart m θ Ω z)
    {r_supp r_agree r_int r_weak : ℝ}
    (hr_supp_int : r_supp < r_int)
    (hr_supp_agree : r_supp < r_agree)
    (hr_int_weak : r_int ≤ r_weak)
    (hr_weak_rad : r_weak ≤ χ.radius)
    {A_bar : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {d p_pos p_neg : Fin (m + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hA_agree : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r_agree,
      A_bar y = χ.reflectedPrincipal y)
    (hA_lip : ∀ i j, ∃ L : ℝ≥0, LipschitzWith L (fun y ↦ A_bar y i j))
    (hA_diff_off : ∀ y, MeasureTheory.verticalCoord y ≠ 0 → ∀ i j,
      DifferentiableAt ℝ (fun w ↦ A_bar w i j) y)
    (hbA_aesm : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦
        WithLp.toLp 2 fun j : Fin (m + 1) ↦
          ∑ i : Fin (m + 1),
            fderiv ℝ (fun w ↦ A_bar w i j) y (EuclideanSpace.single i 1)) volume)
    (hd_def : ∀ i j y,
      d i j y = if 0 ≤ MeasureTheory.verticalCoord y then p_pos i j y else p_neg i j y)
    (hd_eq : ∀ i j, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius,
      MeasureTheory.verticalCoord y ≠ 0 →
        fderiv ℝ (fun w ↦ χ.reflectedPrincipal w i j) y (EuclideanSpace.single i 1) = d i j y)
    (hp_pos_cont : ∀ i j, ContinuousOn (p_pos i j)
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius))
    (hp_neg_cont : ∀ i j, ContinuousOn (p_neg i j)
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius))
    {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hg_cont : ContinuousOn (fun y ↦ χ.reflectedJacobian y * χ.reflectedForcing g y)
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_int))
    (hJ_cont : ContinuousOn χ.reflectedJacobian
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_int))
    {u_hat : TauCeti.W1p volume
      ⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_weak, isOpen_ball⟩ 2}
    (hweak : ∀ φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_weak,
        isOpen_ball⟩, ℝ),
      TauCeti.PDE.energyFormH1 χ.reflectedPrincipal 0 0 u_hat
          (TauCeti.W1p.ofTestFunctionₗ volume _ 2 φ) =
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_weak,
          (χ.reflectedJacobian y * χ.reflectedForcing g y -
            (lam * χ.reflectedJacobian y) * TauCeti.W1p.value u_hat y) *
            (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y)
    {u_rep η : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu_cd1 : ContDiffOn ℝ 1 u_rep
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_int))
    (hu_val : TauCeti.W1p.value u_hat =ᵐ[volume.restrict
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_int)] u_rep)
    (hu_grad : TauCeti.W1p.gradient u_hat =ᵐ[volume.restrict
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_int)]
      (fun y ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))).symm
        (fderiv ℝ u_rep y)))
    (hη_cd : ContDiff ℝ ∞ η)
    (hη_tsupp : tsupport η ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r_supp) :
    let w₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦ η y * u_rep y
    let b_A : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) := fun y ↦
      WithLp.toLp 2 fun j : Fin (m + 1) ↦
        ∑ i : Fin (m + 1),
          fderiv ℝ (fun w ↦ A_bar w i j) y (EuclideanSpace.single i 1)
    let H_full : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦
      η y * (χ.reflectedJacobian y * χ.reflectedForcing g y) +
      η y * (γ - lam * χ.reflectedJacobian y) * u_rep y -
      2 * (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        χ.reflectedPrincipal y i j *
          fderiv ℝ η y (EuclideanSpace.single i 1) *
          fderiv ℝ u_rep y (EuclideanSpace.single j 1)) -
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        χ.reflectedPrincipal y i j *
          fderiv ℝ (fderiv ℝ η) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) *
        u_rep y +
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        d i j y * (η y * fderiv ℝ u_rep y (EuclideanSpace.single j 1)))
    ContDiff ℝ 1 w₀ ∧ HasCompactSupport w₀ ∧
      ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))), ℝ),
        ∫ y : EuclideanSpace ℝ (Fin (m + 1)),
          (TauCeti.PDE.matrixBilinearForm (A_bar y)
              (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y) (∇ w₀ y) +
            ⟪b_A y, ∇ w₀ y⟫_ℝ * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y +
            γ * w₀ y * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y) =
          ∫ y : EuclideanSpace ℝ (Fin (m + 1)),
            H_full y * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y := by
  intro w₀ b_A H_full
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let B_weak : Opens E := ⟨ball (0 : E) r_weak, isOpen_ball⟩
  have hsub_ball : closedBall (0 : E) r_supp ⊆ ball (0 : E) r_int :=
    closedBall_subset_ball hr_supp_int
  have hsub_agree : closedBall (0 : E) r_supp ⊆ ball (0 : E) r_agree :=
    closedBall_subset_ball hr_supp_agree
  have hsub_int_weak : ball (0 : E) r_int ⊆ ball (0 : E) r_weak :=
    ball_subset_ball hr_int_weak
  have hr_int_rad : r_int ≤ χ.radius := hr_int_weak.trans hr_weak_rad
  have hsub_rad : ball (0 : E) r_int ⊆ ball (0 : E) χ.radius :=
    ball_subset_ball hr_int_rad
  have hη_zero_out : ∀ y ∉ closedBall (0 : E) r_supp, η y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport (fun hm ↦ hy (hη_tsupp hm))
  have hη_tsupp_open : tsupport η ⊆ ball (0 : E) r_int := hη_tsupp.trans hsub_ball
  have hw₀_cd1 : ContDiff ℝ 1 w₀ := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ ball (0 : E) r_int
    · exact ((hη_cd.of_le (by simp)).contDiffAt).mul (hu_cd1.contDiffAt (isOpen_ball.mem_nhds hy))
    · have hnot : y ∉ closedBall (0 : E) r_supp := fun hm ↦ hy (hsub_ball hm)
      have hev : w₀ =ᶠ[𝓝 y] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnot] with w hw
        simp [w₀, hη_zero_out w hw]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hw₀_tsupp : tsupport w₀ ⊆ closedBall (0 : E) r_supp :=
    closure_minimal (fun y hy ↦ by
      by_contra hnot; exact hy (by simp [w₀, hη_zero_out y hnot])) isClosed_closedBall
  have hw₀_cpt : HasCompactSupport w₀ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r_supp)
      ((subset_tsupport w₀).trans hw₀_tsupp)
  refine ⟨hw₀_cd1, hw₀_cpt, fun φ ↦ ?_⟩
  let φf : E → ℝ := φ
  have hφ_cd : ContDiff ℝ ∞ φf := φ.contDiff
  let ψf : E → ℝ := fun y ↦ η y * φf y
  have hψ_cd : ContDiff ℝ ∞ ψf := hη_cd.mul hφ_cd
  have hψ_tsupp : tsupport ψf ⊆ closedBall (0 : E) r_supp :=
    closure_minimal (fun y hy ↦ by
      by_contra hnot; exact hy (by simp [ψf, hη_zero_out y hnot])) isClosed_closedBall
  have hψ_cpt : HasCompactSupport ψf :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r_supp)
      ((subset_tsupport ψf).trans hψ_tsupp)
  let ψ : 𝓓(B_weak, ℝ) :=
    TestFunction.mk ψf hψ_cd hψ_cpt (hψ_tsupp.trans (hsub_ball.trans hsub_int_weak))
  have hψ_coe : (ψ : E → ℝ) = ψf := rfl
  -- Step 1: Test `hweak` with `ψ` and replace `u_hat` by `u_rep` and `Â` by `A_bar`.
  have hpsi_eq : ∫ y : E, TauCeti.PDE.matrixBilinearForm (A_bar y) (∇ ψf y) (∇ u_rep y) =
      ∫ y : E, (η y * (χ.reflectedJacobian y * χ.reflectedForcing g y) -
        lam * χ.reflectedJacobian y * η y * u_rep y) * φf y := by
    have hweak_ψ := hweak ψ
    have hlhs : TauCeti.PDE.energyFormH1 χ.reflectedPrincipal 0 0 u_hat
        (TauCeti.W1p.ofTestFunctionₗ volume B_weak 2 ψ) =
        ∫ y : E, TauCeti.PDE.matrixBilinearForm (A_bar y) (∇ ψf y) (∇ u_rep y) := by
      rw [TauCeti.PDE.energyFormH1_def]
      simp only [Pi.zero_apply]
      have hsub_int : ∫ y in (B_weak : Set E),
          TauCeti.PDE.energyIntegrand (χ.reflectedPrincipal y) 0 0
            (TauCeti.PDE.jetField u_hat y)
            (TauCeti.PDE.jetField (TauCeti.W1p.ofTestFunctionₗ volume B_weak 2 ψ) y) =
          ∫ y in (B_weak : Set E),
            TauCeti.PDE.matrixBilinearForm (A_bar y) (∇ ψf y) (∇ u_rep y) := by
        refine setIntegral_congr_ae isOpen_ball.measurableSet ?_
        have hgrad_ae :
            TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume B_weak 2 ψ) =ᵐ[
              volume.restrict (ball (0 : E) r_weak)] ∇ ψf := by
          rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
          exact (TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := B_weak) 2 ψ).mono
            fun y hy ↦ by simpa [hψ_coe] using hy
        have hu_grad_weak : ∀ᵐ y ∂volume, y ∈ ball (0 : E) r_int →
            TauCeti.W1p.gradient u_hat y =
              (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ u_rep y) :=
          (ae_restrict_iff' isOpen_ball.measurableSet).mp hu_grad
        have hgrad_all := (ae_restrict_iff' isOpen_ball.measurableSet).mp hgrad_ae
        filter_upwards [hu_grad_weak, hgrad_all] with y hgu hgψ hyB
        have hgψ' : TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume B_weak 2 ψ) y =
            ∇ ψf y :=
          hgψ hyB
        by_cases hyK : y ∈ closedBall (0 : E) r_supp
        · have hy6 : y ∈ ball (0 : E) r_int := hsub_ball hyK
          have hA_eq : A_bar y = χ.reflectedPrincipal y :=
            hA_agree y (ball_subset_closedBall (hsub_agree hyK))
          simp only [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.jetField_apply, hgψ',
            hgu hy6, hA_eq, TauCeti.PDE.driftForm_apply, TauCeti.PDE.massForm_apply,
            inner_zero_left, zero_mul, add_zero]
          rfl
        · have hev : ψf =ᶠ[𝓝 y] 0 := by
            filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hyK] with w hw
            simp [ψf, hη_zero_out w hw]
          have hg0 : ∇ ψf y = 0 := by simp [gradient, hev.fderiv_eq]
          simp only [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.jetField_apply, hgψ', hg0,
            map_zero, zero_apply, TauCeti.PDE.driftForm_apply, TauCeti.PDE.massForm_apply,
            inner_zero_left, zero_mul, add_zero]
      rw [hsub_int]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
      have hnot : y ∉ closedBall (0 : E) r_supp :=
        fun hm ↦ hy (hsub_int_weak (hsub_ball hm))
      have hev : ψf =ᶠ[𝓝 y] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnot] with w hw
        simp [ψf, hη_zero_out w hw]
      have hg0 : ∇ ψf y = 0 := by simp [gradient, hev.fderiv_eq]
      simp [hg0]
    have hrhs : ∫ y in (B_weak : Set E),
          (χ.reflectedJacobian y * χ.reflectedForcing g y -
            (lam * χ.reflectedJacobian y) * TauCeti.W1p.value u_hat y) * ψf y =
        ∫ y : E, (η y * (χ.reflectedJacobian y * χ.reflectedForcing g y) -
          lam * χ.reflectedJacobian y * η y * u_rep y) * φf y := by
      have hsub_int : ∫ y in (B_weak : Set E),
            (χ.reflectedJacobian y * χ.reflectedForcing g y -
              (lam * χ.reflectedJacobian y) * TauCeti.W1p.value u_hat y) * ψf y =
          ∫ y in (B_weak : Set E),
            (η y * (χ.reflectedJacobian y * χ.reflectedForcing g y) -
              lam * χ.reflectedJacobian y * η y * u_rep y) * φf y := by
        refine setIntegral_congr_ae isOpen_ball.measurableSet ?_
        have hu_val_all := (ae_restrict_iff' isOpen_ball.measurableSet).mp hu_val
        filter_upwards [hu_val_all] with y hvu _
        by_cases hyK : y ∈ closedBall (0 : E) r_supp
        · rw [hvu (hsub_ball hyK)]; dsimp only [ψf]; ring
        · simp [ψf, hη_zero_out y hyK]
      rw [hsub_int]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
      have hnot : y ∉ closedBall (0 : E) r_supp :=
        fun hm ↦ hy (hsub_int_weak (hsub_ball hm))
      simp [hη_zero_out y hnot]
    rw [← hlhs, ← hrhs]
    exact hweak_ψ
  -- Step 2: Per-entry IBP for all `(i, j)`.
  have hibp_all := fun i j ↦
    boundary_cutoff_ibp_coord χ hr_supp_int hr_supp_agree hr_int_rad
      hA_agree hA_lip hA_diff_off hd_def hd_eq
      hp_pos_cont hp_neg_cont hu_cd1 hη_cd hη_tsupp φ i j
  have hint1 : ∀ i j, Integrable
      (fun y ↦ A_bar y i j * fderiv ℝ φf y (EuclideanSpace.single i 1) *
        fderiv ℝ η y (EuclideanSpace.single j 1) * u_rep y) volume :=
    fun i j ↦ (hibp_all i j).1
  have hint2 : ∀ i j, Integrable
      (fun y ↦ A_bar y i j * fderiv ℝ η y (EuclideanSpace.single j 1) *
        fderiv ℝ u_rep y (EuclideanSpace.single i 1) * φf y) volume :=
    fun i j ↦ (hibp_all i j).2.1
  have hint3 : ∀ i j, Integrable
      (fun y ↦ d i j y * fderiv ℝ η y (EuclideanSpace.single j 1) *
        u_rep y * φf y) volume := fun i j ↦ (hibp_all i j).2.2.1
  have hint4 : ∀ i j, Integrable (fun y ↦ A_bar y i j *
      fderiv ℝ (fderiv ℝ η) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
      u_rep y * φf y) volume := fun i j ↦ (hibp_all i j).2.2.2.1
  have hibp_eq : ∀ i j,
      (∫ y, A_bar y i j * fderiv ℝ φf y (EuclideanSpace.single i 1) *
        fderiv ℝ η y (EuclideanSpace.single j 1) * u_rep y) =
      -(∫ y, A_bar y i j * fderiv ℝ η y (EuclideanSpace.single j 1) *
        fderiv ℝ u_rep y (EuclideanSpace.single i 1) * φf y) -
      (∫ y, d i j y * fderiv ℝ η y (EuclideanSpace.single j 1) * u_rep y * φf y) -
      (∫ y, A_bar y i j *
        fderiv ℝ (fderiv ℝ η) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
        u_rep y * φf y) := fun i j ↦ (hibp_all i j).2.2.2.2
  -- Additional integrability helpers.
  have hA_cont : ∀ i j, Continuous (fun y ↦ A_bar y i j) := fun i j ↦
    (hA_lip i j).choose_spec.continuous
  have hint_cont : ∀ F : E → ℝ, ContinuousOn F (ball (0 : E) r_int) →
      (∀ y ∉ closedBall (0 : E) r_supp, F y = 0) →
      Integrable F volume := fun F hF hF0 ↦ by
    have hK_int : IntegrableOn F (closedBall (0 : E) r_supp) volume :=
      (hF.mono hsub_ball).integrableOn_compact (isCompact_closedBall (0 : E) r_supp)
    rw [← integrable_indicator_iff isClosed_closedBall.measurableSet] at hK_int
    refine hK_int.congr (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ closedBall (0 : E) r_supp
    · simp [hy]
    · simp [hy, hF0 y hy]
  have hint_bil : ∀ (v₁ v₂ : E → ℝ), ContDiffOn ℝ 1 v₁ (ball (0 : E) r_int) →
      ContDiffOn ℝ 1 v₂ (ball (0 : E) r_int) →
      (∀ y ∉ closedBall (0 : E) r_supp, ∇ v₁ y = 0 ∨ ∇ v₂ y = 0) →
      Integrable (fun y ↦ TauCeti.PDE.matrixBilinearForm (A_bar y) (∇ v₁ y) (∇ v₂ y)) volume :=
    fun v₁ v₂ hv₁ hv₂ hzero ↦ by
      refine hint_cont _ ?_ (fun y hy ↦ ?_)
      · have hfun : (fun y ↦ TauCeti.PDE.matrixBilinearForm (A_bar y) (∇ v₁ y) (∇ v₂ y)) =
            fun y ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              A_bar y i j * (∇ v₁ y i) * (∇ v₂ y j) := by
          funext y
          simp only [TauCeti.PDE.matrixBilinearForm_apply, dotProduct, Matrix.mulVec,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hfun]
        have hg1 : ContinuousOn (∇ v₁) (ball (0 : E) r_int) :=
          (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
            (hv₁.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
        have hg2 : ContinuousOn (∇ v₂) (ball (0 : E) r_int) :=
          (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
            (hv₂.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
        refine continuousOn_finset_sum_local Finset.univ fun i _ ↦
          continuousOn_finset_sum_local Finset.univ fun j _ ↦ ?_
        exact ((hA_cont i j).continuousOn.mul
          ((EuclideanSpace.proj i).continuous.comp_continuousOn hg1)).mul
          ((EuclideanSpace.proj j).continuous.comp_continuousOn hg2)
      · rcases hzero y hy with h1 | h2
        · simp [h1]
        · simp [h2]
  have hint_bil_w₀ : Integrable
      (fun y ↦ TauCeti.PDE.matrixBilinearForm (A_bar y) (∇ φf y) (∇ w₀ y)) volume :=
    hint_bil φf w₀ (hφ_cd.of_le (by simp)).contDiffOn hw₀_cd1.contDiffOn
      fun y hy ↦ Or.inr <| by
      have hev : w₀ =ᶠ[𝓝 y] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with w hw
        simp [w₀, hη_zero_out w hw]
      simp [gradient, hev.fderiv_eq]
  have hint_bil_ψ : Integrable
      (fun y ↦ TauCeti.PDE.matrixBilinearForm (A_bar y) (∇ ψf y) (∇ u_rep y)) volume :=
    hint_bil ψf u_rep (hψ_cd.of_le (by simp)).contDiffOn hu_cd1 fun y hy ↦ Or.inl <| by
      have hev : ψf =ᶠ[𝓝 y] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with w hw
        simp [ψf, hη_zero_out w hw]
      simp [gradient, hev.fderiv_eq]
  choose LA hLA_lip using hA_lip
  let B_A : ℝ := ∑ j : Fin (m + 1), ∑ i : Fin (m + 1), (LA i j : ℝ)
  have hbA_bd : ∀ y : E, ‖b_A y‖ ≤ B_A := fun y ↦ by
    have hcomp : ∀ i j : Fin (m + 1),
        |fderiv ℝ (fun w ↦ A_bar w i j) y (EuclideanSpace.single i (1 : ℝ))| ≤
          (LA i j : ℝ) := fun i j ↦ by
      by_cases hdiff : DifferentiableAt ℝ (fun w ↦ A_bar w i j) y
      · have hfd : ‖fderiv ℝ (fun w ↦ A_bar w i j) y‖ ≤ (LA i j : ℝ) :=
          norm_fderiv_le_of_lipschitz ℝ (hLA_lip i j)
        calc |fderiv ℝ (fun w ↦ A_bar w i j) y (EuclideanSpace.single i (1 : ℝ))|
            ≤ ‖fderiv ℝ (fun w ↦ A_bar w i j) y‖ *
                ‖EuclideanSpace.single i (1 : ℝ)‖ := by
              rw [← Real.norm_eq_abs]
              exact ContinuousLinearMap.le_opNorm _ _
          _ ≤ (LA i j : ℝ) * 1 := by
              have hei : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
              rw [hei]
              exact mul_le_mul_of_nonneg_right hfd zero_le_one
          _ = (LA i j : ℝ) := mul_one _
      · rw [fderiv_zero_of_not_differentiableAt hdiff]
        simp [(LA i j).coe_nonneg]
    have hsq : ‖b_A y‖ ^ 2 ≤ B_A ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∑ j : Fin (m + 1), ‖b_A y j‖ ^ 2 ≤
          ∑ j : Fin (m + 1), (∑ i : Fin (m + 1), (LA i j : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [Real.norm_eq_abs]
        have hj : |b_A y j| ≤ ∑ i : Fin (m + 1), (LA i j : ℝ) := by
          calc |b_A y j| = |∑ i : Fin (m + 1),
                fderiv ℝ (fun w ↦ A_bar w i j) y (EuclideanSpace.single i 1)| := rfl
            _ ≤ ∑ i : Fin (m + 1),
                |fderiv ℝ (fun w ↦ A_bar w i j) y (EuclideanSpace.single i 1)| :=
              Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i : Fin (m + 1), (LA i j : ℝ) :=
              Finset.sum_le_sum fun i _ ↦ hcomp i j
        exact pow_le_pow_left₀ (abs_nonneg _) hj 2
      exact hterm.trans (Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦
        Finset.sum_nonneg fun i _ ↦ (LA i j).coe_nonneg)
    have hBA_nn : 0 ≤ B_A :=
      Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ (LA i j).coe_nonneg
    exact le_of_sq_le_sq hsq hBA_nn
  have hint_bA_w₀ : Integrable (fun y ↦ ⟪b_A y, ∇ w₀ y⟫_ℝ * φf y) volume := by
    have hdom : Integrable (fun y : E ↦ B_A * ‖∇ w₀ y‖ * |φf y|) volume := by
      have hcont : Continuous (fun y : E ↦ B_A * ‖∇ w₀ y‖ * |φf y|) :=
        (continuous_const.mul (TauCeti.PDE.contDiff_gradient (k := 0) hw₀_cd1).continuous.norm).mul
          hφ_cd.continuous.abs
      refine hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r_supp) ?_)
      intro y hy
      by_contra hnot
      have hev : w₀ =ᶠ[𝓝 y] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnot] with w hw
        simp [w₀, hη_zero_out w hw]
      exact hy (by simp [gradient, hev.fderiv_eq])
    refine hdom.mono'
      ((hbA_aesm.inner
        (TauCeti.PDE.contDiff_gradient (k := 0) hw₀_cd1).continuous.aestronglyMeasurable).mul
        hφ_cd.continuous.aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |⟪b_A y, ∇ w₀ y⟫_ℝ| * |φf y|
        ≤ (‖b_A y‖ * ‖∇ w₀ y‖) * |φf y| :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (abs_nonneg _)
      _ ≤ (B_A * ‖∇ w₀ y‖) * |φf y| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hbA_bd y) (norm_nonneg _)) (abs_nonneg _)
  have hint_γw₀ : Integrable (fun y ↦ γ * w₀ y * φf y) volume :=
    ((continuous_const.mul hw₀_cd1.continuous).mul hφ_cd.continuous
      ).integrable_of_hasCompactSupport ((hw₀_cpt.mul_left).mul_right)
  have hint_5 : ∀ i j, Integrable
      (fun y ↦ d i j y *
        (η y * fderiv ℝ u_rep y (EuclideanSpace.single j 1)) * φf y) volume := by
    intro i j
    let ej := EuclideanSpace.single j (1 : ℝ)
    have hduj : ContinuousOn (fun y ↦ fderiv ℝ u_rep y ej) (ball (0 : E) r_int) :=
      (ContinuousLinearMap.apply ℝ ℝ ej).continuous.comp_continuousOn
        (hu_cd1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
    refine integrable_piecewise_of_compact_ball hr_supp_int
      (f_pos := fun y ↦ p_pos i j y * (η y * fderiv ℝ u_rep y ej) * φf y)
      (f_neg := fun y ↦ p_neg i j y * (η y * fderiv ℝ u_rep y ej) * φf y) ?_ ?_ ?_ ?_
    · exact (((hp_pos_cont i j).mono hsub_rad).mul
        (hη_cd.continuous.continuousOn.mul hduj)).mul hφ_cd.continuous.continuousOn
    · exact (((hp_neg_cont i j).mono hsub_rad).mul
        (hη_cd.continuous.continuousOn.mul hduj)).mul hφ_cd.continuous.continuousOn
    · intro y _; rw [hd_def i j y]; split_ifs <;> rfl
    · intro y hy; simp [hη_zero_out y hy]
  -- Step 3: Pointwise identity for `⟨A_bar ∇ w₀, ∇ φ⟩ - ⟨A_bar ∇ u_rep, ∇ ψ⟩`.
  have hpt_grad : ∀ y : E,
      TauCeti.PDE.matrixBilinearForm (A_bar y) (∇ φf y) (∇ w₀ y) -
        TauCeti.PDE.matrixBilinearForm (A_bar y) (∇ ψf y) (∇ u_rep y) =
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        A_bar y i j * fderiv ℝ φf y (EuclideanSpace.single i 1) *
          fderiv ℝ η y (EuclideanSpace.single j 1) * u_rep y) -
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        A_bar y i j * fderiv ℝ η y (EuclideanSpace.single i 1) *
          fderiv ℝ u_rep y (EuclideanSpace.single j 1) * φf y) := by
    intro y
    by_cases hy : y ∈ ball (0 : E) r_int
    · have hdη := (hη_cd.differentiable (by simp) y).hasFDerivAt
      have hdφ := (hφ_cd.differentiable (by simp) y).hasFDerivAt
      have hdu := ((hu_cd1.differentiableOn one_ne_zero y hy).differentiableAt
        (isOpen_ball.mem_nhds hy)).hasFDerivAt
      have hdw₀ : fderiv ℝ w₀ y =
          u_rep y • fderiv ℝ η y + η y • fderiv ℝ u_rep y := by
        have h : HasFDerivAt w₀ (η y • fderiv ℝ u_rep y + u_rep y • fderiv ℝ η y) y :=
          hdη.mul hdu
        rw [h.fderiv]; ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
      have hdψ : fderiv ℝ ψf y = φf y • fderiv ℝ η y + η y • fderiv ℝ φf y := by
        have h : HasFDerivAt ψf (η y • fderiv ℝ φf y + φf y • fderiv ℝ η y) y :=
          hdη.mul hdφ
        rw [h.fderiv]; ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
      simp only [TauCeti.PDE.matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Finset.mul_sum,
        TauCeti.PDE.gradient_apply_eq_fderiv, hdw₀, hdψ, add_apply, smul_apply, smul_eq_mul]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    · have hnot : y ∉ closedBall (0 : E) r_supp := fun hm ↦ hy (hsub_ball hm)
      have hev_η : η =ᶠ[𝓝 y] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnot] with w hw
        exact hη_zero_out w hw
      have hev_w₀ : w₀ =ᶠ[𝓝 y] 0 := hev_η.mono fun w hw ↦ by simp [w₀, hw]
      have hev_ψ : ψf =ᶠ[𝓝 y] 0 := hev_η.mono fun w hw ↦ by simp [ψf, hw]
      have hg_w₀ : ∇ w₀ y = 0 := by simp [gradient, hev_w₀.fderiv_eq]
      have hg_ψ : ∇ ψf y = 0 := by simp [gradient, hev_ψ.fderiv_eq]
      have hf_η : fderiv ℝ η y = 0 := by simp [hev_η.fderiv_eq]
      simp [hg_w₀, hg_ψ, hf_η]
  -- Step 4: Symmetry of `Â` replaces `A_bar` by `Â` and identifies the two gradient sums.
  have hsym_eq : ∀ y : E,
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        A_bar y i j * fderiv ℝ η y (EuclideanSpace.single j 1) *
          fderiv ℝ u_rep y (EuclideanSpace.single i 1) * φf y) =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        χ.reflectedPrincipal y i j * fderiv ℝ η y (EuclideanSpace.single i 1) *
          fderiv ℝ u_rep y (EuclideanSpace.single j 1) * φf y := by
    intro y
    by_cases hyK : y ∈ closedBall (0 : E) r_supp
    · have hA_eq : A_bar y = χ.reflectedPrincipal y :=
        hA_agree y (ball_subset_closedBall (hsub_agree hyK))
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hsym : χ.reflectedPrincipal y j i = χ.reflectedPrincipal y i j := by
        have hs := χ.reflectedPrincipal_isSymm y
        exact congrArg (fun M : Matrix _ _ _ ↦ M i j) hs
      rw [hA_eq, hsym]
    · have hf_η : fderiv ℝ η y = 0 := by
        have hev : η =ᶠ[𝓝 y] 0 := by
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hyK] with w hw
          exact hη_zero_out w hw
        simp [hev.fderiv_eq]
      simp [hf_η]
  have hA_to_ref_grad : ∀ y : E,
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        A_bar y i j * fderiv ℝ η y (EuclideanSpace.single i 1) *
          fderiv ℝ u_rep y (EuclideanSpace.single j 1) * φf y) =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        χ.reflectedPrincipal y i j * fderiv ℝ η y (EuclideanSpace.single i 1) *
          fderiv ℝ u_rep y (EuclideanSpace.single j 1) * φf y := by
    intro y
    by_cases hyK : y ∈ closedBall (0 : E) r_supp
    · rw [hA_agree y (ball_subset_closedBall (hsub_agree hyK))]
    · have hf_η : fderiv ℝ η y = 0 := by
        have hev : η =ᶠ[𝓝 y] 0 := by
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hyK] with w hw
          exact hη_zero_out w hw
        simp [hev.fderiv_eq]
      simp [hf_η]
  have hA_to_ref_hess : ∀ y : E,
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        A_bar y i j *
          fderiv ℝ (fderiv ℝ η) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
          u_rep y * φf y) =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        χ.reflectedPrincipal y i j *
          fderiv ℝ (fderiv ℝ η) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
          u_rep y * φf y := by
    intro y
    by_cases hyK : y ∈ closedBall (0 : E) r_supp
    · rw [hA_agree y (ball_subset_closedBall (hsub_agree hyK))]
    · have hf_η2 : fderiv ℝ (fderiv ℝ η) y = 0 := by
        have hev : fderiv ℝ η =ᶠ[𝓝 y] 0 := by
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hyK] with w hw
          have hev2 : η =ᶠ[𝓝 w] 0 := by
            filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hw] with u hu
            exact hη_zero_out u hu
          simp [hev2.fderiv_eq]
        simp [hev.fderiv_eq]
      simp [hf_η2]
  -- Step 5: Exact a.e. expansion of `⟪b_A y, ∇ w₀ y⟫_ℝ * φf y`.
  have hbA_split : ∫ y, ⟪b_A y, ∇ w₀ y⟫_ℝ * φf y =
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        ∫ y, d i j y * fderiv ℝ η y (EuclideanSpace.single j 1) * u_rep y * φf y) +
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        ∫ y, d i j y * (η y * fderiv ℝ u_rep y (EuclideanSpace.single j 1)) * φf y) := by
    have hzero_ae : ∀ᵐ (y : E) ∂volume, MeasureTheory.verticalCoord y ≠ 0 := by
      rw [ae_iff]
      have hset : {y : E | ¬ MeasureTheory.verticalCoord y ≠ 0} =
          {y : E | MeasureTheory.verticalCoord y = 0} := by
        ext y; simp
      rw [hset]
      exact TauCeti.PDE.volume_verticalCoord_eq_zero m
    have hae_eq : (fun y ↦ ⟪b_A y, ∇ w₀ y⟫_ℝ * φf y) =ᵐ[volume]
        fun y ↦ (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          d i j y * fderiv ℝ η y (EuclideanSpace.single j 1) * u_rep y * φf y) +
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          d i j y * (η y * fderiv ℝ u_rep y (EuclideanSpace.single j 1)) * φf y) := by
      filter_upwards [hzero_ae] with y hy0
      by_cases hyK : y ∈ closedBall (0 : E) r_supp
      · have hy6 : y ∈ ball (0 : E) r_int := hsub_ball hyK
        have hdη := (hη_cd.differentiable (by simp) y).hasFDerivAt
        have hdu := ((hu_cd1.differentiableOn one_ne_zero y hy6).differentiableAt
          (isOpen_ball.mem_nhds hy6)).hasFDerivAt
        have hdw₀ : fderiv ℝ w₀ y =
            u_rep y • fderiv ℝ η y + η y • fderiv ℝ u_rep y := by
          have h : HasFDerivAt w₀ (η y • fderiv ℝ u_rep y + u_rep y • fderiv ℝ η y) y :=
            hdη.mul hdu
          rw [h.fderiv]; ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
        have hdA_eq : ∀ i j,
            fderiv ℝ (fun w ↦ A_bar w i j) y (EuclideanSpace.single i 1) =
              d i j y := fun i j ↦ by
          have hev : (fun w ↦ A_bar w i j) =ᶠ[𝓝 y]
              fun w ↦ χ.reflectedPrincipal w i j := by
            filter_upwards [isOpen_ball.mem_nhds (hsub_agree hyK)] with w hw
            exact congrArg (fun M : Matrix _ _ _ ↦ M i j) (hA_agree w (ball_subset_closedBall hw))
          rw [hev.fderiv_eq]
          exact hd_eq i j y (hsub_rad hy6) hy0
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
        simp only [b_A, TauCeti.PDE.gradient_apply_eq_fderiv, hdw₀, add_apply,
          smul_apply, smul_eq_mul, hdA_eq, Finset.mul_sum, Finset.sum_mul]
        rw [← Finset.sum_add_distrib]
        conv_rhs =>
          arg 2; ext i
          rw [← Finset.sum_add_distrib]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      · have hev_η : η =ᶠ[𝓝 y] 0 := by
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hyK] with w hw
          exact hη_zero_out w hw
        have hev_w₀ : w₀ =ᶠ[𝓝 y] 0 := hev_η.mono fun w hw ↦ by simp [w₀, hw]
        have hg_w₀ : ∇ w₀ y = 0 := by simp [gradient, hev_w₀.fderiv_eq]
        have hf_η : fderiv ℝ η y = 0 := by simp [hev_η.fderiv_eq]
        simp [hg_w₀, hf_η, hη_zero_out y hyK]
    have hint_s3 : Integrable (fun y ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        d i j y * fderiv ℝ η y (EuclideanSpace.single j 1) * u_rep y * φf y) volume :=
      integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint3 i j
    have hint_s5 : Integrable (fun y ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        d i j y * (η y * fderiv ℝ u_rep y (EuclideanSpace.single j 1)) * φf y) volume :=
      integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint_5 i j
    rw [integral_congr_ae hae_eq, integral_add hint_s3 hint_s5,
      integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint3 i j,
      integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_5 i j]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint3 i j
    · refine Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint_5 i j
  -- Step 6: Assemble all integrals so `± ∑∫ d_ij ∂_j η u_rep φ` cancels identically.
  let S1 : ℝ := ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
    ∫ y, A_bar y i j * fderiv ℝ φf y (EuclideanSpace.single i 1) *
      fderiv ℝ η y (EuclideanSpace.single j 1) * u_rep y
  let S2 : ℝ := ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
    ∫ y, A_bar y i j * fderiv ℝ η y (EuclideanSpace.single j 1) *
      fderiv ℝ u_rep y (EuclideanSpace.single i 1) * φf y
  let S3 : ℝ := ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
    ∫ y, d i j y * fderiv ℝ η y (EuclideanSpace.single j 1) * u_rep y * φf y
  let S4 : ℝ := ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
    ∫ y, A_bar y i j *
      fderiv ℝ (fderiv ℝ η) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
      u_rep y * φf y
  let S5 : ℝ := ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
    ∫ y, d i j y * (η y * fderiv ℝ u_rep y (EuclideanSpace.single j 1)) * φf y
  have hS1_eq : S1 = -S2 - S3 - S4 := by
    dsimp only [S1, S2, S3, S4]
    simp_rw [hibp_eq, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hint_S2_int : Integrable (fun y ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      A_bar y i j * fderiv ℝ η y (EuclideanSpace.single j 1) *
        fderiv ℝ u_rep y (EuclideanSpace.single i 1) * φf y) volume :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint2 i j
  have hint_S2_swap : Integrable (fun y ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      A_bar y i j * fderiv ℝ η y (EuclideanSpace.single i 1) *
        fderiv ℝ u_rep y (EuclideanSpace.single j 1) * φf y) volume :=
    hint_S2_int.congr (Eventually.of_forall fun y ↦ (hsym_eq y).trans (hA_to_ref_grad y).symm)
  have hS2_swap_eq : ∫ y, (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        A_bar y i j * fderiv ℝ η y (EuclideanSpace.single i 1) *
          fderiv ℝ u_rep y (EuclideanSpace.single j 1) * φf y) = S2 := by
    have h1 : (fun y ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        A_bar y i j * fderiv ℝ η y (EuclideanSpace.single i 1) *
          fderiv ℝ u_rep y (EuclideanSpace.single j 1) * φf y) =
        fun y ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          A_bar y i j * fderiv ℝ η y (EuclideanSpace.single j 1) *
            fderiv ℝ u_rep y (EuclideanSpace.single i 1) * φf y :=
      funext fun y ↦ (hA_to_ref_grad y).trans (hsym_eq y).symm
    rw [h1, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint2 i j]
    refine Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint2 i j
  have hdiff_int : (∫ y, TauCeti.PDE.matrixBilinearForm (A_bar y) (∇ φf y) (∇ w₀ y)) -
      (∫ y, TauCeti.PDE.matrixBilinearForm (A_bar y) (∇ ψf y) (∇ u_rep y)) = S1 - S2 := by
    have hint_S1 : Integrable (fun y ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        A_bar y i j * fderiv ℝ φf y (EuclideanSpace.single i 1) *
          fderiv ℝ η y (EuclideanSpace.single j 1) * u_rep y) volume :=
      integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint1 i j
    rw [← integral_sub hint_bil_w₀ hint_bil_ψ, ← hS2_swap_eq]
    have hS1_int : S1 = ∫ y, (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        A_bar y i j * fderiv ℝ φf y (EuclideanSpace.single i 1) *
          fderiv ℝ η y (EuclideanSpace.single j 1) * u_rep y) := by
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint1 i j]
      refine Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hint1 i j).symm
    rw [hS1_int, ← integral_sub hint_S1 hint_S2_swap]
    congr 1; funext y; exact hpt_grad y
  have hint_g_term : Integrable (fun y ↦
      (η y * (χ.reflectedJacobian y * χ.reflectedForcing g y) -
        lam * χ.reflectedJacobian y * η y * u_rep y) * φf y) volume :=
    hint_cont _ (((hη_cd.continuous.continuousOn.mul hg_cont).sub
      (((continuousOn_const.mul hJ_cont).mul hη_cd.continuous.continuousOn).mul
        hu_cd1.continuousOn)).mul hφ_cd.continuous.continuousOn)
      (fun y hy ↦ by simp [hη_zero_out y hy])
  have hLHS_split : ∫ y, (TauCeti.PDE.matrixBilinearForm (A_bar y) (∇ φf y) (∇ w₀ y) +
      ⟪b_A y, ∇ w₀ y⟫_ℝ * φf y + γ * w₀ y * φf y) =
      (∫ y, TauCeti.PDE.matrixBilinearForm (A_bar y) (∇ φf y) (∇ w₀ y)) +
      (S3 + S5) + ∫ y, γ * w₀ y * φf y := by
    have hint_bd : Integrable
        (fun y ↦ TauCeti.PDE.matrixBilinearForm (A_bar y) (∇ φf y) (∇ w₀ y) +
          ⟪b_A y, ∇ w₀ y⟫_ℝ * φf y) volume := hint_bil_w₀.add hint_bA_w₀
    rw [integral_add hint_bd hint_γw₀, integral_add hint_bil_w₀ hint_bA_w₀, hbA_split]
  have hRHS_split : ∫ y, H_full y * φf y =
      (∫ y, (η y * (χ.reflectedJacobian y * χ.reflectedForcing g y) -
        lam * χ.reflectedJacobian y * η y * u_rep y) * φf y) +
      (∫ y, γ * w₀ y * φf y) - 2 * S2 - S4 + S5 := by
    have hfun : (fun y ↦ H_full y * φf y) = fun y ↦
        (((η y * (χ.reflectedJacobian y * χ.reflectedForcing g y) -
            lam * χ.reflectedJacobian y * η y * u_rep y) * φf y + γ * w₀ y * φf y) -
          2 * (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            A_bar y i j * fderiv ℝ η y (EuclideanSpace.single j 1) *
              fderiv ℝ u_rep y (EuclideanSpace.single i 1) * φf y) -
          (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            A_bar y i j *
              fderiv ℝ (fderiv ℝ η) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
              u_rep y * φf y)) +
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          d i j y * (η y * fderiv ℝ u_rep y (EuclideanSpace.single j 1)) * φf y) := by
      funext y
      rw [hsym_eq y, hA_to_ref_hess y]
      dsimp only [H_full, w₀]
      simp only [add_mul, sub_mul, mul_assoc, Finset.sum_mul]
      ring
    have hint_S4 : Integrable (fun y ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        A_bar y i j *
          fderiv ℝ (fderiv ℝ η) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
          u_rep y * φf y) volume :=
      integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint4 i j
    have hint_S5 : Integrable (fun y ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        d i j y * (η y * fderiv ℝ u_rep y (EuclideanSpace.single j 1)) * φf y) volume :=
      integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint_5 i j
    have hint_gw : Integrable (fun y ↦
        (η y * (χ.reflectedJacobian y * χ.reflectedForcing g y) -
          lam * χ.reflectedJacobian y * η y * u_rep y) * φf y + γ * w₀ y * φf y) volume :=
      hint_g_term.add hint_γw₀
    have hint_2S2 : Integrable (fun y ↦ 2 * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        A_bar y i j * fderiv ℝ η y (EuclideanSpace.single j 1) *
          fderiv ℝ u_rep y (EuclideanSpace.single i 1) * φf y) volume := hint_S2_int.const_mul 2
    have hint_gw2 : Integrable (fun y ↦
        ((η y * (χ.reflectedJacobian y * χ.reflectedForcing g y) -
          lam * χ.reflectedJacobian y * η y * u_rep y) * φf y + γ * w₀ y * φf y) -
        2 * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          A_bar y i j * fderiv ℝ η y (EuclideanSpace.single j 1) *
            fderiv ℝ u_rep y (EuclideanSpace.single i 1) * φf y) volume := hint_gw.sub hint_2S2
    have hint_gw24 : Integrable (fun y ↦
        (((η y * (χ.reflectedJacobian y * χ.reflectedForcing g y) -
          lam * χ.reflectedJacobian y * η y * u_rep y) * φf y + γ * w₀ y * φf y) -
        2 * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          A_bar y i j * fderiv ℝ η y (EuclideanSpace.single j 1) *
            fderiv ℝ u_rep y (EuclideanSpace.single i 1) * φf y) -
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          A_bar y i j *
            fderiv ℝ (fderiv ℝ η) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
            u_rep y * φf y) volume := hint_gw2.sub hint_S4
    rw [hfun, integral_add hint_gw24 hint_S5, integral_sub hint_gw2 hint_S4,
      integral_sub hint_gw hint_2S2, integral_add hint_g_term hint_γw₀, integral_const_mul,
      integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint2 i j,
      integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint4 i j,
      integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_5 i j]
    have h2 : (∑ i : Fin (m + 1), ∫ y, ∑ j : Fin (m + 1),
        A_bar y i j * fderiv ℝ η y (EuclideanSpace.single j 1) *
          fderiv ℝ u_rep y (EuclideanSpace.single i 1) * φf y) = S2 :=
      Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint2 i j
    have h4 : (∑ i : Fin (m + 1), ∫ y, ∑ j : Fin (m + 1),
        A_bar y i j *
          fderiv ℝ (fderiv ℝ η) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
          u_rep y * φf y) = S4 :=
      Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint4 i j
    have h5 : (∑ i : Fin (m + 1), ∫ y, ∑ j : Fin (m + 1),
        d i j y * (η y * fderiv ℝ u_rep y (EuclideanSpace.single j 1)) * φf y) = S5 :=
      Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint_5 i j
    rw [h2, h4, h5]
  rw [hLHS_split, hRHS_split]
  linarith [hdiff_int, hS1_eq, hpsi_eq]

/-- Whole-space coercive uniqueness identification: any global `C2HolderSpace` solution `w` of
`∑ Ā_{ij} ∂_i ∂_j w - γ w = -H_hs` agrees everywhere with a compactly supported `C¹` weak
solution `w₀` of the corresponding divergence-plus-drift equation. -/
theorem boundary_c2_eq_cutoff {m : ℕ} {θnn : ℝ≥0} {lam_bar Lam_bar B_A γ R₀ : ℝ}
    {A_bar : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn univ A_bar lam_bar Lam_bar)
    (hA_lip : ∀ i j, ∃ L : ℝ≥0, LipschitzWith L (fun y ↦ A_bar y i j))
    (hA_diff : ∀ᵐ y ∂volume, ∀ i j, DifferentiableAt ℝ (fun w ↦ A_bar w i j) y)
    (hbA_aesm : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦
        WithLp.toLp 2 fun j : Fin (m + 1) ↦
          ∑ i : Fin (m + 1),
            fderiv ℝ (fun w ↦ A_bar w i j) y (EuclideanSpace.single i 1)) volume)
    (hBA_nn : 0 ≤ B_A)
    (hbA_bd : ∀ y : EuclideanSpace ℝ (Fin (m + 1)),
      ‖WithLp.toLp 2 (fun j : Fin (m + 1) ↦
        ∑ i : Fin (m + 1),
          fderiv ℝ (fun w ↦ A_bar w i j) y (EuclideanSpace.single i 1))‖ ≤ B_A)
    (hγ_coer : B_A ^ 2 / (2 * lam_bar) + 1 ≤ γ)
    (w : TauCeti.C2HolderSpace θnn (EuclideanSpace ℝ (Fin (m + 1))) ℝ)
    (H_hs : TauCeti.HolderSpace θnn (EuclideanSpace ℝ (Fin (m + 1))) ℝ)
    (w₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (hw₀_cd1 : ContDiff ℝ 1 w₀) (hw₀_cpt : HasCompactSupport w₀)
    (hH_supp : ∀ y, y ∉ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R₀ → H_hs y = 0)
    (hw_pde : ∀ y,
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), A_bar y i j *
        fderiv ℝ (fderiv ℝ (w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
      γ * w y = -H_hs y)
    (hw₀_weak : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))), ℝ),
      ∫ y : EuclideanSpace ℝ (Fin (m + 1)),
        (TauCeti.PDE.matrixBilinearForm (A_bar y)
            (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y) (∇ w₀ y) +
          ⟪WithLp.toLp 2 (fun j : Fin (m + 1) ↦
            ∑ i : Fin (m + 1),
              fderiv ℝ (fun w ↦ A_bar w i j) y (EuclideanSpace.single i 1)),
            ∇ w₀ y⟫_ℝ * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y +
          γ * w₀ y * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y) =
        ∫ y : EuclideanSpace ℝ (Fin (m + 1)),
          H_hs y * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y) :
    ∀ y, w y = w₀ y := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let b_A : E → E := fun y ↦
    WithLp.toLp 2 fun j : Fin (m + 1) ↦
      ∑ i : Fin (m + 1), fderiv ℝ (fun w ↦ A_bar w i j) y (EuclideanSpace.single i 1)
  have hγ_pos : 0 < γ := by
    have hnn : 0 ≤ B_A ^ 2 / (2 * lam_bar) := div_nonneg (sq_nonneg _) (by linarith [hEll.pos])
    linarith
  have hA_cont : ∀ i j, Continuous (fun y ↦ A_bar y i j) := fun i j ↦
    (hA_lip i j).choose_spec.continuous
  have hw_int : Integrable (w : E → ℝ) volume := by
    have hH_bd : ∀ y, |H_hs y| ≤ ‖H_hs‖ := fun y ↦ by
      simpa only [Real.norm_eq_abs] using H_hs.norm_apply_le y
    have hw_bd : ∃ M₀ : ℝ, ∀ y, |w y| ≤ M₀ := ⟨‖w‖, fun y ↦ by
      have h := (w.toBoundedContinuousFunction.norm_coe_le_norm y).trans
        w.norm_toBoundedContinuousFunction_le
      simpa only [Real.norm_eq_abs,
        TauCeti.C2HolderSpace.toBoundedContinuousFunction_apply] using h⟩
    exact TauCeti.PDE.integrable_of_nondivergence_compactForcing hEll hγ_pos (norm_nonneg H_hs)
      w.contDiff_two hw_bd hH_supp hH_bd hw_pde
  let e_diff : E → ℝ := fun y ↦ w y - w₀ y
  have he_cd1 : ContDiff ℝ 1 e_diff := (w.contDiff_two.of_le one_le_two).sub hw₀_cd1
  have he_int : Integrable e_diff volume :=
    hw_int.sub (hw₀_cd1.continuous.integrable_of_hasCompactSupport hw₀_cpt)
  have he_grad_bd : ∃ M₁ : ℝ, ∀ y, ‖fderiv ℝ e_diff y‖ ≤ M₁ := by
    obtain ⟨Mw₀, hMw₀⟩ := (hw₀_cpt.fderiv ℝ).exists_bound_of_continuous
      (hw₀_cd1.continuous_fderiv one_ne_zero)
    refine ⟨‖w‖ + Mw₀, fun y ↦ ?_⟩
    have hfd : fderiv ℝ e_diff y = fderiv ℝ (w : E → ℝ) y - fderiv ℝ w₀ y :=
      ((w.contDiff_two.differentiable (by norm_num) y).hasFDerivAt.sub
        (hw₀_cd1.differentiable one_ne_zero y).hasFDerivAt).fderiv
    rw [hfd]
    have h1 : ‖fderiv ℝ (w : E → ℝ) y‖ ≤ ‖w‖ := by
      rw [w.fderiv_eq y]
      exact (w.fderiv.norm_coe_le_norm y).trans w.norm_fderiv_le
    exact (norm_sub_le _ _).trans (add_le_add h1 (hMw₀ y))
  have he_weak : ∀ φ : 𝓓((⊤ : Opens E), ℝ),
      ∫ y : E, (TauCeti.PDE.matrixBilinearForm (A_bar y) (∇ (φ : E → ℝ) y) (∇ e_diff y) +
        ⟪b_A y, ∇ e_diff y⟫_ℝ * (φ : E → ℝ) y +
          γ * e_diff y * (φ : E → ℝ) y) = 0 := by
    intro φ
    let φf : E → ℝ := φ
    have hint_bil : ∀ (v : E → ℝ), ContDiff ℝ 1 v →
        Integrable (fun y ↦ TauCeti.PDE.matrixBilinearForm (A_bar y) (∇ φf y) (∇ v y))
          volume := fun v hv ↦ by
      have hfun : (fun y ↦ TauCeti.PDE.matrixBilinearForm (A_bar y) (∇ φf y) (∇ v y)) =
          fun y ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            A_bar y i j * (∇ φf y i) * (∇ v y j) := by
        funext y
        simp only [TauCeti.PDE.matrixBilinearForm_apply, dotProduct, Matrix.mulVec,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hfun]
      have hcont : Continuous (fun y ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          A_bar y i j * (∇ φf y i) * (∇ v y j)) :=
        continuousOn_univ.mp <|
          continuousOn_finset_sum_local Finset.univ fun i _ ↦
            continuousOn_finset_sum_local Finset.univ fun j _ ↦
              (((hA_cont i j).mul ((EuclideanSpace.proj i).continuous.comp
                (TauCeti.PDE.contDiff_gradient (k := 0)
                  (φ.contDiff.of_le (by simp))).continuous)).mul
                ((EuclideanSpace.proj j).continuous.comp
                  (TauCeti.PDE.contDiff_gradient (k := 0) hv).continuous)).continuousOn
      refine hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun y hy ↦ ?_)
      by_contra hnot
      have hev : φf =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isClosed_tsupport φf).isOpen_compl.mem_nhds hnot] with u hu
        exact image_eq_zero_of_notMem_tsupport hu
      exact hy (by simp [gradient, hev.fderiv_eq])
    have hint_drift : ∀ (v : E → ℝ), ContDiff ℝ 1 v →
        Integrable (fun y ↦ ⟪b_A y, ∇ v y⟫_ℝ * φf y) volume := fun v hv ↦ by
      have hdom : Integrable (fun y : E ↦ B_A * ‖∇ v y‖ * |φf y|) volume :=
        ((continuous_const.mul (TauCeti.PDE.contDiff_gradient (k := 0) hv).continuous.norm).mul
          φ.contDiff.continuous.abs).integrable_of_hasCompactSupport
          (φ.hasCompactSupport.comp_left abs_zero).mul_left
      refine hdom.mono'
        ((hbA_aesm.inner
          (TauCeti.PDE.contDiff_gradient (k := 0) hv).continuous.aestronglyMeasurable).mul
          φ.contDiff.continuous.aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      calc |⟪b_A y, ∇ v y⟫_ℝ| * |φf y|
          ≤ (‖b_A y‖ * ‖∇ v y‖) * |φf y| :=
            mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (abs_nonneg _)
        _ ≤ (B_A * ‖∇ v y‖) * |φf y| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hbA_bd y) (norm_nonneg _)) (abs_nonneg _)
    have hint_w_bil := hint_bil (w : E → ℝ) (w.contDiff_two.of_le one_le_two)
    have hint_w_dr := hint_drift (w : E → ℝ) (w.contDiff_two.of_le one_le_two)
    have hint_w_γ : Integrable (fun y ↦ γ * w y * φf y) volume :=
      ((continuous_const.mul w.contDiff_two.continuous).mul
        φ.contDiff.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
    have hw_weak_φ :
        ∫ y : E, (TauCeti.PDE.matrixBilinearForm (A_bar y) (∇ φf y) (∇ (w : E → ℝ) y) +
          ⟪b_A y, ∇ (w : E → ℝ) y⟫_ℝ * φf y + γ * w y * φf y) =
        ∫ y : E, H_hs y * φf y := by
      have hibp_w := TauCeti.PDE.integral_matrixBilinearForm_eq_neg_nondivergence hA_lip hA_diff
        w.contDiff_two φ
      have hinner_eq : ∀ y : E,
          (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            fderiv ℝ (fun z ↦ A_bar z i j) y (EuclideanSpace.single i 1) *
              fderiv ℝ (w : E → ℝ) y (EuclideanSpace.single j 1)) =
          ⟪b_A y, ∇ (w : E → ℝ) y⟫_ℝ := fun y ↦ by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hgw : (∇ (w : E → ℝ) y).ofLp j =
            fderiv ℝ (w : E → ℝ) y (EuclideanSpace.single j 1) :=
          TauCeti.PDE.gradient_apply_eq_fderiv (w : E → ℝ) y j
        rw [hgw]
        simp only [b_A, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hint_Hφ : Integrable (fun y ↦ H_hs y * φf y) volume :=
        (H_hs.continuous.mul φ.contDiff.continuous).integrable_of_hasCompactSupport
          φ.hasCompactSupport.mul_left
      have hbil_w :
          ∫ y : E, TauCeti.PDE.matrixBilinearForm (A_bar y) (∇ φf y) (∇ (w : E → ℝ) y) =
          (∫ y : E, H_hs y * φf y) - (∫ y : E, γ * w y * φf y) -
            ∫ y : E, ⟪b_A y, ∇ (w : E → ℝ) y⟫_ℝ * φf y := by
        rw [hibp_w, ← integral_neg]
        have hfun : (fun y : E ↦ -(((∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            A_bar y i j * fderiv ℝ (fderiv ℝ (w : E → ℝ)) y
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
            ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              fderiv ℝ (fun z ↦ A_bar z i j) y (EuclideanSpace.single i 1) *
                fderiv ℝ (w : E → ℝ) y (EuclideanSpace.single j 1)) * φf y)) =
            fun y ↦ (H_hs y * φf y - γ * w y * φf y) -
              ⟪b_A y, ∇ (w : E → ℝ) y⟫_ℝ * φf y := by
          funext y
          rw [hinner_eq y]
          have hp := hw_pde y
          have h2nd : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              A_bar y i j * fderiv ℝ (fderiv ℝ (w : E → ℝ)) y
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
              γ * w y - H_hs y := by linarith
          rw [h2nd]; ring
        have hint_Hw : Integrable (fun y ↦ H_hs y * φf y - γ * w y * φf y) volume :=
          hint_Hφ.sub hint_w_γ
        rw [hfun, integral_sub hint_Hw hint_w_dr, integral_sub hint_Hφ hint_w_γ]
      have hint_w_bd : Integrable
          (fun y ↦ TauCeti.PDE.matrixBilinearForm (A_bar y) (∇ φf y) (∇ (w : E → ℝ) y) +
            ⟪b_A y, ∇ (w : E → ℝ) y⟫_ℝ * φf y) volume := hint_w_bil.add hint_w_dr
      rw [integral_add hint_w_bd hint_w_γ, integral_add hint_w_bil hint_w_dr, hbil_w]
      ring
    have hint_w_tot : Integrable
        (fun y ↦ TauCeti.PDE.matrixBilinearForm (A_bar y) (∇ φf y) (∇ (w : E → ℝ) y) +
          ⟪b_A y, ∇ (w : E → ℝ) y⟫_ℝ * φf y + γ * w y * φf y) volume :=
      (hint_w_bil.add hint_w_dr).add hint_w_γ
    have hint_w₀_γ : Integrable (fun y ↦ γ * w₀ y * φf y) volume :=
      ((continuous_const.mul hw₀_cd1.continuous).mul
        φ.contDiff.continuous).integrable_of_hasCompactSupport ((hw₀_cpt.mul_left).mul_right)
    have hint_w₀_tot : Integrable
        (fun y ↦ TauCeti.PDE.matrixBilinearForm (A_bar y) (∇ φf y) (∇ w₀ y) +
          ⟪b_A y, ∇ w₀ y⟫_ℝ * φf y + γ * w₀ y * φf y) volume :=
      ((hint_bil w₀ hw₀_cd1).add (hint_drift w₀ hw₀_cd1)).add hint_w₀_γ
    have hfun_eq : (fun y : E ↦ TauCeti.PDE.matrixBilinearForm (A_bar y) (∇ φf y) (∇ e_diff y) +
          ⟪b_A y, ∇ e_diff y⟫_ℝ * φf y + γ * e_diff y * φf y) =
        fun y ↦ (TauCeti.PDE.matrixBilinearForm (A_bar y) (∇ φf y) (∇ (w : E → ℝ) y) +
          ⟪b_A y, ∇ (w : E → ℝ) y⟫_ℝ * φf y + γ * w y * φf y) -
        (TauCeti.PDE.matrixBilinearForm (A_bar y) (∇ φf y) (∇ w₀ y) +
          ⟪b_A y, ∇ w₀ y⟫_ℝ * φf y + γ * w₀ y * φf y) := by
      funext y
      have hge : ∇ e_diff y = ∇ (w : E → ℝ) y - ∇ w₀ y := by
        have hfd : fderiv ℝ e_diff y = fderiv ℝ (w : E → ℝ) y - fderiv ℝ w₀ y :=
          ((w.contDiff_two.differentiable (by norm_num) y).hasFDerivAt.sub
            (hw₀_cd1.differentiable one_ne_zero y).hasFDerivAt).fderiv
        simp only [gradient, hfd, map_sub]
        rfl
      rw [hge, map_sub, inner_sub_right]
      dsimp only [e_diff]; ring
    rw [hfun_eq, integral_sub hint_w_tot hint_w₀_tot, hw_weak_φ, hw₀_weak φ, sub_self]
  have he_zero := TauCeti.PDE.eq_zero_of_weak_wholeSpace_coercive hEll hA_cont hbA_aesm hBA_nn
    (Eventually.of_forall hbA_bd) hγ_coer he_cd1 he_int he_grad_bd he_weak
  exact fun y ↦ sub_eq_zero.mp (he_zero y)

end BoundaryLiftHelpers

end PaperLib.Analysis.ParabolicEllipticSchauder
