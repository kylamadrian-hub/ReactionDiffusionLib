/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.Internal.MinimizerExistence
public import ReactionDiffusionLib.Papers.CalvezLam.Internal.SubsolutionAE
public import ReactionDiffusionLib.Papers.CalvezLam.Internal.Lagrangian
import ReactionDiffusionLib.Papers.CalvezLam.Internal.LagrangianVariation
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable

/-!
# Theorem 2: subsolutions lie below the variational solution

Calvez–Lam (arXiv:1809.05317v1), Appendix A, Proposition 12 (p. 14): "sub-solutions in the
almost everywhere sense, and viscosity sub-solutions in particular, lie automatically below the
variational solution"; from `∂ₜu + H(I(t), x, dₓu) ≤ 0` a.e. (A.1) one gets, along a curve `γ`,
`d/ds u(s, γ(s)) ≤ L(I(s), γ(s), γ̇(s))`; integrating along a minimising curve gives `u ≤ V`.

Here (`coe_le_variationalSolution_of_subsolution`): for a locally Lipschitz subsolution in the
sense of Lions–Perthame (9) with `u(0, ·) = g`, `u(t, x) ≤ V(t, x)` on `[0, T) × ℝᵈ`. Route:
* `apply_le_lagrangian_of_hasFDerivAt`: at a point of differentiability `(s, y)` of `u` with `I`
  continuous at `s`, `du(s, y)(1, v) ≤ L(I(s), y, v)` (Fenchel–Young);
* `sub_le_integral_of_ae`: integration of this inequality along a Lipschitz curve whose points
  are almost all such points;
* `ae_ae_notMem_of_measure_zero`: almost every translate `γ + z` of a curve meets a null set of
  `ℝ × ℝᵈ` only at a null set of times (Fubini);
* `nonneg_of_ae_nonneg_of_continuousAt`: the limit `z → 0`.
-/

public section

namespace CalvezLam.Internal

open MeasureTheory Filter Set Topology Metric InnerProductSpace ReactionDiffusionLib.Viscosity
open scoped NNReal RealInnerProductSpace

variable {d : ℕ}

/-- The space `ℝᵈ`, for the section variable `d`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `d)))

variable {H : ℝ → 𝔼 → 𝔼 → ℝ} {I : ℝ → ℝ} {T : ℝ} {u : ℝ → 𝔼 → ℝ}

/-- **The subsolution inequality along a direction.** At a point `(s, y)` of differentiability
of `u` such that `I` is continuous at `s`, `du(s, y)(1, v) ≤ L(I(s), y, v)` for every `v`. -/
theorem apply_le_lagrangian_of_hasFDerivAt
    (hH : ContDiff ℝ 2 (fun z : ℝ × 𝔼 × 𝔼 ↦ H z.1 z.2.1 z.2.2)) (hH1 : SatisfiesH1 H)
    (hu : LocallyLipschitzOn (Ico 0 T ×ˢ univ) (fun z : ℝ × 𝔼 ↦ u z.1 z.2))
    (hsub : IsTimeMeasurableHJSubsolution (fun t x p ↦ H (I t) x p) T u)
    {s : ℝ} (hs : s ∈ Ioo 0 T) (hI : ContinuousAt I s) {y : 𝔼} {D : ℝ × 𝔼 →L[ℝ] ℝ}
    (hD : HasFDerivAt (fun z : ℝ × 𝔼 ↦ u z.1 z.2) D (s, y)) (v : 𝔼) :
    D (1, v) ≤ lagrangian H (I s) y v := by
  set q₀ : ℝ := D (1, 0) with hq₀
  set p₀ : 𝔼 := (toDual ℝ 𝔼).symm (D.comp (ContinuousLinearMap.inr ℝ ℝ 𝔼)) with hp₀
  have hinner : ∀ b : 𝔼, ⟪p₀, b⟫_ℝ = D (0, b) := fun b ↦ by
    rw [hp₀, toDual_symm_apply]
    rfl
  have hsplit : ∀ z : ℝ × 𝔼, D z = q₀ * z.1 + ⟪p₀, z.2⟫_ℝ := fun z ↦ by
    have h1 : z = z.1 • ((1 : ℝ), (0 : 𝔼)) + ((0 : ℝ), z.2) := by
      ext <;> simp
    rw [hinner]
    conv_lhs => rw [h1]
    rw [map_add, map_smul, smul_eq_mul, hq₀, mul_comm]
  have hDeq : D = q₀ • ContinuousLinearMap.fst ℝ ℝ 𝔼 +
      (innerSL ℝ p₀).comp (ContinuousLinearMap.snd ℝ ℝ 𝔼) := by
    refine ContinuousLinearMap.ext fun z ↦ ?_
    rw [hsplit z]
    simp
  have h1 := add_le_zero_of_isTimeMeasurableHJSubsolution hH.continuous hu hsub hs hI
    (hDeq ▸ hD)
  have h2 := inner_le_add_lagrangian hH hH1 (I s) y p₀ v
  rw [hsplit]
  simp only [mul_one]
  linarith

/-- **Integration along a curve.** If `U` is Lipschitz on `[0, t] × S`, `c` is a Lipschitz curve
in `S`, and at almost every `s ∈ (0, t)` the map `U` is differentiable at `(s, c(s))` with
`dU(s, c(s))(1, v) ≤ L(I(s), c(s), v)`, then
`U(t, c(t)) − U(0, c(0)) ≤ ∫₀ᵗ L(I(s), c(s), ċ(s)) ds`. -/
theorem sub_le_integral_of_ae {L : ℝ → 𝔼 → 𝔼 → ℝ}
    (hL : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ L z.1 z.2.1 z.2.2))
    (hI : BoundedVariationOn I (Ioo 0 T)) {t : ℝ} (ht : t ∈ Ico 0 T) {U : ℝ × 𝔼 → ℝ}
    {S : Set 𝔼} {Lu : ℝ≥0} (hU : LipschitzOnWith Lu U (Icc 0 t ×ˢ S)) {c : ℝ → 𝔼} {R : ℝ≥0}
    (hc : LipschitzWith R c) (hcS : ∀ s ∈ Icc 0 t, c s ∈ S) {K : ℝ}
    (hcK : ∀ s ∈ Icc 0 t, ‖c s‖ ≤ K)
    (hgood : ∀ᵐ s, s ∈ Ioo 0 t → DifferentiableAt ℝ U (s, c s) ∧
      ∀ v, fderiv ℝ U (s, c s) (1, v) ≤ L (I s) (c s) v) :
    U (t, c t) - U (0, c 0) ≤ ∫ s in (0 : ℝ)..t, L (I s) (c s) (deriv c s) := by
  set f : ℝ → ℝ := fun s ↦ U (s, c s) with hf
  have hpath : LipschitzWith (max 1 R) (fun s : ℝ ↦ (s, c s)) := LipschitzWith.id.prodMk hc
  have hfL : LipschitzOnWith (Lu * max 1 R) f (uIcc 0 t) := by
    rw [uIcc_of_le ht.1]
    exact hU.comp hpath.lipschitzOnWith fun s hs ↦ ⟨hs, hcS s hs⟩
  have hac : AbsolutelyContinuousOnInterval f 0 t := hfL.absolutelyContinuousOnInterval
  have hFTC : U (t, c t) - U (0, c 0) = ∫ s in (0 : ℝ)..t, deriv f s :=
    hac.integral_deriv_eq_sub.symm
  have hint : IntervalIntegrable (fun s ↦ L (I s) (c s) (deriv c s)) volume 0 t :=
    intervalIntegrable_comp_of_bounded hL hI ht hc.continuous.aestronglyMeasurable
      (measurable_deriv c).aestronglyMeasurable (fun s hs ↦ hcK s ⟨hs.1.le, hs.2⟩)
      (fun _ _ ↦ norm_deriv_le_of_lipschitz hc)
  have hle : ∀ᵐ s, s ∈ Ioo 0 t → deriv f s ≤ L (I s) (c s) (deriv c s) := by
    filter_upwards [hgood, hc.ae_differentiableAt] with s hs hcs hmem
    obtain ⟨hU', hineq⟩ := hs hmem
    have h1 : HasDerivAt (fun s : ℝ ↦ (s, c s)) ((1 : ℝ), deriv c s) s :=
      (hasDerivAt_id' s).prodMk hcs.hasDerivAt
    have h2 : HasDerivAt f (fderiv ℝ U (s, c s) (1, deriv c s)) s :=
      hU'.hasFDerivAt.comp_hasDerivAt s h1
    rw [h2.deriv]
    exact hineq _
  rw [hFTC]
  refine intervalIntegral.integral_mono_ae_restrict ht.1 hac.intervalIntegrable_deriv hint ?_
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact (ae_restrict_iff' measurableSet_Ioo).mpr hle

/-- **Fubini over translated curves.** For a continuous curve `γ` and a null set `B` of
`ℝ × ℝᵈ`, for almost every `z`, the point `(s, γ(s) + z)` lies outside `B` for almost every
`s`. -/
theorem ae_ae_notMem_of_measure_zero {γ : ℝ → 𝔼} (hγ : Continuous γ) {B : Set (ℝ × 𝔼)}
    (hB : volume B = 0) : ∀ᵐ z : 𝔼, ∀ᵐ s : ℝ, (s, γ s + z) ∉ B := by
  have hΨ : MeasurePreserving (fun p : ℝ × 𝔼 ↦ (id p.1, (fun s z ↦ γ s + z) p.1 p.2))
      ((volume : Measure ℝ).prod (volume : Measure 𝔼))
      ((volume : Measure ℝ).prod (volume : Measure 𝔼)) :=
    MeasurePreserving.skew_product (MeasurePreserving.id volume)
      ((hγ.comp continuous_fst).add continuous_snd).measurable
      (Eventually.of_forall fun s ↦ map_add_left_eq_self volume (γ s))
  have hΦ := hΨ.comp (Measure.measurePreserving_swap (μ := (volume : Measure 𝔼))
    (ν := (volume : Measure ℝ)))
  have h1 := hΦ.preimage_null (s := B) hB
  have h2 : ∀ᵐ p ∂(volume : Measure 𝔼).prod (volume : Measure ℝ), (p.2, γ p.2 + p.1) ∉ B :=
    measure_eq_zero_iff_ae_notMem.mp h1
  exact Measure.ae_ae_of_ae_prod h2

/-- A function continuous at `0` and non-negative almost everywhere near `0` is non-negative
at `0`. -/
theorem nonneg_of_ae_nonneg_of_continuousAt {F : 𝔼 → ℝ} (hF : ContinuousAt F 0) {r : ℝ}
    (hr : 0 < r) (h : ∀ᵐ z ∂volume, ‖z‖ < r → 0 ≤ F z) : 0 ≤ F 0 := by
  by_contra hneg
  rw [not_le] at hneg
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hF.eventually (Iio_mem_nhds hneg))
  have h1 : volume (ball (0 : 𝔼) (min δ r)) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.mpr ?_
    filter_upwards [h] with z hz hmem
    have hz' : ‖z‖ < min δ r := by simpa using hmem
    have h2 : F z < 0 := hball z (by simpa using hz'.trans_le (min_le_left _ _))
    linarith [hz (hz'.trans_le (min_le_right _ _))]
  exact (measure_ball_pos volume (0 : 𝔼) (lt_min hδ hr)).ne' h1

/-- The action of the translated curve `γ + z` is continuous in `z`. -/
theorem continuousAt_integral_add {L : ℝ → 𝔼 → 𝔼 → ℝ}
    (hL : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ L z.1 z.2.1 z.2.2))
    (hI : BoundedVariationOn I (Ioo 0 T)) {t : ℝ} (ht : t ∈ Ico 0 T) {γ : ℝ → 𝔼} {R : ℝ≥0}
    (hγ : LipschitzWith R γ) {K : ℝ} (hγK : ∀ s ∈ Icc 0 t, ‖γ s‖ ≤ K) :
    ContinuousAt (fun z : 𝔼 ↦ ∫ s in (0 : ℝ)..t, L (I s) (γ s + z) (deriv γ s)) 0 := by
  obtain ⟨J, -, hIJ⟩ := exists_mem_Ioo_of_boundedVariationOn hI
  have hcomp : IsCompact
      (Icc (-J) J ×ˢ (closedBall (0 : 𝔼) (K + 1) ×ˢ closedBall (0 : 𝔼) R)) :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hL.continuousOn
  have hball : ball (0 : 𝔼) 1 ∈ 𝓝 (0 : 𝔼) := ball_mem_nhds _ one_pos
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ C) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [hball] with z hz
    have h1 := intervalIntegrable_comp_of_bounded hL hI ht (γ := fun s ↦ γ s + z)
      (w := deriv γ) (hγ.continuous.add continuous_const).aestronglyMeasurable
      (measurable_deriv γ).aestronglyMeasurable (K := K + ‖z‖)
      (fun s hs ↦ by linarith [norm_add_le (γ s) z, hγK s ⟨hs.1.le, hs.2⟩])
      (fun _ _ ↦ norm_deriv_le_of_lipschitz hγ)
    exact h1.def'.aestronglyMeasurable
  · filter_upwards [hball] with z hz
    refine Eventually.of_forall fun s hs ↦ ?_
    rw [uIoc_of_le ht.1] at hs
    have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hz1 : ‖z‖ < 1 := by simpa using hz
    refine hC (I s, γ s + z, deriv γ s) ⟨⟨(hIJ s hsT).1.le, (hIJ s hsT).2.le⟩, ?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right]
      linarith [norm_add_le (γ s) z, hγK s ⟨hs.1.le, hs.2⟩]
    · simpa using norm_deriv_le_of_lipschitz hγ
  · refine Eventually.of_forall fun s _ ↦ ?_
    exact (hL.comp (continuous_const.prodMk ((continuous_const.add continuous_id).prodMk
      continuous_const))).continuousAt

/-- **Calvez–Lam, Theorem 2, subsolution side.** A locally Lipschitz subsolution (Lions–Perthame
(9)) of `∂ₜu + H(I(t), x, dₓu) = 0` with `u(0, ·) = g` lies below the variational solution (1.4)
on `[0, T) × ℝᵈ`. -/
theorem coe_le_variationalSolution_of_subsolution {H : ℝ → 𝔼 → 𝔼 → ℝ} {g : 𝔼 → ℝ} {T : ℝ}
    {I : ℝ → ℝ} {u : ℝ → 𝔼 → ℝ}
    (hH : ContDiff ℝ 2 (fun z : ℝ × 𝔼 × 𝔼 ↦ H z.1 z.2.1 z.2.2)) (hH1 : SatisfiesH1 H)
    (hL3 : SatisfiesL3 (lagrangian H)) (hL4 : SatisfiesL4 (lagrangian H))
    (hgL : LocallyLipschitz g) (hg0 : ∀ x, 0 ≤ g x) (hI : BoundedVariationOn I (Set.Ioo 0 T))
    (hu : LocallyLipschitzOn (Set.Ico 0 T ×ˢ Set.univ) (fun z : ℝ × 𝔼 ↦ u z.1 z.2))
    (hsub : IsTimeMeasurableHJSubsolution (fun t x p ↦ H (I t) x p) T u)
    (hu0 : ∀ x, u 0 x = g x) :
    ∀ t ∈ Set.Ico 0 T, ∀ x, ((u t x : ℝ) : EReal) ≤
      variationalSolution (lagrangian H) I g t x := by
  intro t ht x
  rcases ht.1.eq_or_lt with h0 | htpos
  · subst h0
    simp [variationalSolution_zero, hu0]
  have hLc := continuous_lagrangian hH hH1
  have hp := continuous_momentum hH hH1
  obtain ⟨R₀, hR₀⟩ := exists_lipschitz_minimizer hLc hp
    (fun i y v v' ↦ lagrangian_add_inner_momentum_le hH hH1 i y v v')
    (fun i v ↦ differentiable_lagrangian_x hH hH1 i v) hL3 hL4 hgL hg0 hI ‖x‖
  obtain ⟨γ, hγ, hγx, hval, -⟩ := hR₀ t ht x le_rfl
  rw [hval, EReal.coe_le_coe_iff]
  set K : ℝ := ‖x‖ + R₀ * t + 2 with hK
  have hγK : ∀ s ∈ Icc 0 t, ‖γ s‖ ≤ ‖x‖ + R₀ * t := fun s hs ↦
    norm_le_of_lipschitzWith_of_eq hγ hγx hs
  set U : ℝ × 𝔼 → ℝ := fun z ↦ u z.1 z.2 with hU
  have hsubset : Icc 0 t ×ˢ closedBall (0 : 𝔼) K ⊆ Ico 0 T ×ˢ (univ : Set 𝔼) :=
    fun z hz ↦ ⟨⟨hz.1.1, hz.1.2.trans_lt ht.2⟩, mem_univ _⟩
  obtain ⟨Lu, hLu⟩ := (hu.mono hsubset).exists_lipschitzOnWith_of_compact
    (isCompact_Icc.prod (isCompact_closedBall _ _))
  -- the null set of bad points
  set Ω : Set (ℝ × 𝔼) := Ioo 0 t ×ˢ ball (0 : 𝔼) K with hΩ
  have hΩo : IsOpen Ω := isOpen_Ioo.prod isOpen_ball
  set Dc : Set ℝ := {s ∈ Ioo 0 T | ¬ContinuousAt I s} with hDc
  have hDcc : Dc.Countable := by
    obtain ⟨p, q, hp, hq, hpq⟩ := hI.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
    refine (hp.countable_not_continuousWithinAt.union
      hq.countable_not_continuousWithinAt).mono ?_
    rintro s ⟨hs, hns⟩
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_and, not_not] at hcon
    refine hns ?_
    rw [hpq]
    exact ((hcon.1 hs).sub (hcon.2 hs)).continuousAt (isOpen_Ioo.mem_nhds hs)
  set B : Set (ℝ × 𝔼) := {z ∈ Ω | ¬DifferentiableAt ℝ U z} ∪ Dc ×ˢ univ with hB
  have hB0 : (volume : Measure ℝ).prod (volume : Measure 𝔼) B = 0 := by
    refine measure_union_null ?_ ?_
    · have h1 := (hLu.mono (prod_mono Ioo_subset_Icc_self ball_subset_closedBall)
        ).ae_differentiableWithinAt_of_mem
        (μ := (volume : Measure ℝ).prod (volume : Measure 𝔼))
      refine measure_eq_zero_iff_ae_notMem.mpr ?_
      filter_upwards [h1] with z hz hmem
      exact hmem.2 ((hz hmem.1).differentiableAt (hΩo.mem_nhds hmem.1))
    · rw [Measure.prod_prod, hDcc.measure_zero volume, zero_mul]
  have hae := ae_ae_notMem_of_measure_zero hγ.continuous hB0
  -- the inequality along almost every translate of `γ`
  have hz : ∀ᵐ z : 𝔼, ‖z‖ < 1 → 0 ≤ (∫ s in (0 : ℝ)..t,
      lagrangian H (I s) (γ s + z) (deriv γ s)) + g (γ 0 + z) - u t (x + z) := by
    filter_upwards [hae] with z hzB hz1
    have hcK : ∀ s ∈ Icc 0 t, ‖γ s + z‖ ≤ K - 1 := fun s hs ↦ by
      linarith [norm_add_le (γ s) z, hγK s hs]
    have hcL : LipschitzWith R₀ (fun s ↦ γ s + z) := LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [dist_add_right]
      exact hγ.dist_le_mul a b
    have h1 := sub_le_integral_of_ae hLc hI ht (U := U) hLu hcL
      (fun s hs ↦ by
        rw [mem_closedBall, dist_zero_right]
        linarith [hcK s hs]) hcK (by
      filter_upwards [hzB] with s hs hmem
      have hΩs : (s, γ s + z) ∈ Ω := ⟨hmem, by
        rw [mem_ball, dist_zero_right]
        linarith [hcK s ⟨hmem.1.le, hmem.2.le⟩]⟩
      have hdiff : DifferentiableAt ℝ U (s, γ s + z) := by
        by_contra hnd
        exact hs (Or.inl ⟨hΩs, hnd⟩)
      have hsT : s ∈ Ioo 0 T := ⟨hmem.1, hmem.2.trans ht.2⟩
      have hIs : ContinuousAt I s := by
        by_contra hnc
        exact hs (Or.inr ⟨⟨hsT, hnc⟩, mem_univ _⟩)
      exact ⟨hdiff, fun v ↦ apply_le_lagrangian_of_hasFDerivAt hH hH1 hu hsub hsT hIs
        hdiff.hasFDerivAt v⟩)
    simp only [deriv_add_const] at h1
    have h2 : u t (x + z) - u 0 (γ 0 + z) ≤
        ∫ s in (0 : ℝ)..t, lagrangian H (I s) (γ s + z) (deriv γ s) := by
      rw [← hγx]
      exact h1
    rw [hu0] at h2
    linarith
  have hF : ContinuousAt (fun z : 𝔼 ↦ (∫ s in (0 : ℝ)..t,
      lagrangian H (I s) (γ s + z) (deriv γ s)) + g (γ 0 + z) - u t (x + z)) 0 := by
    refine ((continuousAt_integral_add hLc hI ht hγ hγK).add ?_).sub ?_
    · exact (hgL.continuous.comp (continuous_const.add continuous_id)).continuousAt
    · have h2 : ContinuousAt U (t, x) :=
        (hu.continuousOn.continuousWithinAt ⟨⟨ht.1, ht.2⟩, mem_univ _⟩).continuousAt
          (prod_mem_nhds (Ico_mem_nhds htpos ht.2) univ_mem)
      have h3 : ContinuousAt (fun z : 𝔼 ↦ U (t, x + z)) 0 :=
        ContinuousAt.comp_of_eq (g := U) (f := fun z : 𝔼 ↦ (t, x + z)) h2 (by fun_prop)
          (by simp)
      exact h3
  have h0 := nonneg_of_ae_nonneg_of_continuousAt hF one_pos hz
  simp only [add_zero] at h0
  linarith

end CalvezLam.Internal
