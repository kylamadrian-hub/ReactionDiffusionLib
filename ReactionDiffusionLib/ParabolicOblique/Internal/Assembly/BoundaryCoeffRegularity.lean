/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.Rademacher
public import PaperLib.Topology.MetricSpace.McShaneWhitney
public import ReactionDiffusionLib.Krylov.Internal.Ch02.W12pUnique
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Solvability
import Mathlib.Analysis.BoundedVariation

/-!
# Regularity of the boundary coefficients

A weak product rule for coefficients that are Lipschitz along a direction, and the regularity
of the boundary coefficients `β`, `γ` used by the closedness input.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* Weak product rule for a coefficient that is Lipschitz along a direction
* Regularity of the boundary coefficients `β`, `γ` and the closedness input `hBclosed`

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
* See also L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*,
  revised ed., CRC Press, 2015.
* See also E. J. McShane, *Extension of range of functions*, Bull. Amer. Math. Soc. 40
  (1934), 837–842.
-/

/-!
## Weak product rule for a coefficient that is Lipschitz along a direction

Let `m` be continuous on a finite-dimensional space and Lipschitz along every line in the
direction `e`, uniformly (`|m(z + s e) − m(z + s' e)| ≤ C|s − s'|`). Then `m` has a line
derivative `∂_e m` along `e` almost everywhere (the one-dimensional Lipschitz case of
Rademacher's theorem on each line and Fubini, `ae_lineDifferentiableAt_of_lipschitz_line`),
`|∂_e m| ≤ C`, and `∂_e m` is the weak derivative of `m`: for `F` with a continuous derivative
`F'` along `e` in an open `Ω` and vanishing off a compact subset of `Ω`,
`∫ (∂_e m) F = −∫ m F'` (`integral_lineDeriv_mul_eq_neg_of_lipschitz_line`), by difference
quotients, translation invariance of the Haar measure and dominated convergence.

Passing to the limit along a defining sequence gives the weak product rule
`∫_Ω ((∂_e m) u + m u') φ = −∫_Ω m u ∂_e φ` whenever `u'` is the `L_p(Ω)` limit of the
derivatives along `e` of continuous approximants of `u`
(`integral_lipLine_mul_eq_neg_of_tendsto`). For `u ∈ W^{1,2}_p(Q)` this is applied to the pairs
`(u, D_k u)` and `(D_i u, D_{ik} u)` (`IsW12pSobolev.integral_lipLine_ux`,
`IsW12pSobolev.integral_lipLine_uxx`).

### References

* See also L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*,
  revised ed., CRC Press, 2015.
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Definition 2.2.1.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

section LineLip

omit [MeasurableSpace E] [BorelSpace E] in
/-- The line derivative of a function that is `C`-Lipschitz along every line in the direction
`e` is bounded by `C`. -/
theorem norm_lineDeriv_le_of_lipschitz_line {m : E → ℝ} {e : E} {C : ℝ≥0}
    (hmL : ∀ z, LipschitzWith C (fun s : ℝ => m (z + s • e))) (z : E) :
    ‖lineDeriv ℝ m z e‖ ≤ C :=
  norm_deriv_le_of_lipschitz (hmL z)

variable [FiniteDimensional ℝ E]

/-- **Almost everywhere differentiability along a direction.** A continuous function that is
Lipschitz along every line in the direction `e` has a line derivative along `e` almost
everywhere (as in `LipschitzWith.ae_lineDifferentiableAt`). -/
theorem ae_lineDifferentiableAt_of_lipschitz_line (μ : Measure E) [μ.IsAddHaarMeasure]
    {m : E → ℝ} (hm : Continuous m) {e : E} {C : ℝ≥0}
    (hmL : ∀ z, LipschitzWith C (fun s : ℝ => m (z + s • e))) :
    ∀ᵐ z ∂μ, LineDifferentiableAt ℝ m z e := by
  let L : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e
  suffices A : ∀ p, ∀ᵐ (t : ℝ) ∂volume, LineDifferentiableAt ℝ m (p + t • e) e from
    ae_mem_of_ae_add_linearMap_mem L.toLinearMap volume μ
      (measurableSet_lineDifferentiableAt hm) A
  intro p
  have : ∀ᵐ (s : ℝ), DifferentiableAt ℝ (fun t ↦ m (p + t • e)) s :=
    LipschitzWith.ae_differentiableAt_real (hmL p)
  filter_upwards [this] with s hs
  have h's : DifferentiableAt ℝ (fun t ↦ m (p + t • e)) (s + 0) := by simpa using hs
  have : DifferentiableAt ℝ (fun t ↦ s + t) 0 := differentiableAt_id.const_add _
  simp only [LineDifferentiableAt]
  convert! h's.comp 0 this with _ t
  simp only [add_assoc, Function.comp_apply, add_smul]

end LineLip

section Integrals

variable [ProperSpace E]

omit [NormedSpace ℝ E] [ProperSpace E] in
/-- `f ψ` is integrable on `Ω` for `f ∈ L_p(Ω)`, `p ≥ 1`, and `ψ` a.e.-strongly measurable,
bounded and vanishing outside a compact set. -/
theorem integrable_mul_of_memLp_of_bound (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    {Ω K : Set E} (hK : IsCompact K) {p : ℝ≥0∞} (hp : 1 ≤ p) {f ψ : E → ℂ}
    (hf : MemLp f p (μ.restrict Ω)) (hψ : AEStronglyMeasurable ψ (μ.restrict Ω)) {C : ℝ}
    (hψC : ∀ z, ‖ψ z‖ ≤ C) (hψK : ∀ z ∉ K, ψ z = 0) :
    Integrable (fun z => f z * ψ z) (μ.restrict Ω) := by
  refine ⟨hf.aestronglyMeasurable.mul hψ, ?_⟩
  refine (lintegral_eNorm_mul_le μ hK hp hf.aestronglyMeasurable hψC hψK).trans_lt ?_
  refine ENNReal.mul_lt_top eNorm_lt_top (ENNReal.mul_lt_top hf.eLpNorm_lt_top ?_)
  refine ENNReal.rpow_lt_top_of_nonneg ?_ hK.measure_lt_top.ne
  rw [one_div, sub_nonneg]
  rcases eq_or_ne p ⊤ with rfl | hpt
  · simp
  · exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hpt hp)

omit [NormedSpace ℝ E] [ProperSpace E] in
/-- `L_p(Ω)` convergence implies convergence of the integrals against an a.e.-strongly
measurable bounded function vanishing outside a compact set. -/
theorem tendsto_integral_mul_of_tendsto_eLpNorm_of_bound (μ : Measure E)
    [IsFiniteMeasureOnCompacts μ] {Ω K : Set E} (hK : IsCompact K) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {g : ℕ → E → ℂ} {G : E → ℂ} (hg : ∀ n, MemLp (g n) p (μ.restrict Ω))
    (hG : MemLp G p (μ.restrict Ω))
    (hgG : Tendsto (fun n => eLpNorm (g n - G) p (μ.restrict Ω)) atTop (𝓝 0))
    {ψ : E → ℂ} (hψ : AEStronglyMeasurable ψ (μ.restrict Ω)) {C : ℝ} (hψC : ∀ z, ‖ψ z‖ ≤ C)
    (hψK : ∀ z ∉ K, ψ z = 0) :
    Tendsto (fun n => ∫ z in Ω, g n z * ψ z ∂μ) atTop (𝓝 (∫ z in Ω, G z * ψ z ∂μ)) := by
  refine tendsto_integral_of_L1 _ (hG.aestronglyMeasurable.mul hψ)
    (Eventually.of_forall fun n =>
      integrable_mul_of_memLp_of_bound μ hK hp (hg n) hψ hψC hψK) ?_
  have hc : μ K ^ (1 - 1 / p.toReal) ≠ ⊤ := by
    refine (ENNReal.rpow_lt_top_of_nonneg ?_ hK.measure_lt_top.ne).ne
    rw [one_div, sub_nonneg]
    rcases eq_or_ne p ⊤ with rfl | hpt
    · simp
    · exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hpt hp)
  have hup : Tendsto (fun n => ‖C‖ₑ * (eLpNorm (g n - G) p (μ.restrict Ω) *
      μ K ^ (1 - 1 / p.toReal))) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const hgG (Or.inr hc))
      (Or.inr eNorm_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun _ => bot_le)
    fun n => ?_
  have h := lintegral_eNorm_mul_le μ hK hp
    ((hg n).aestronglyMeasurable.sub hG.aestronglyMeasurable) hψC hψK
  simpa [sub_mul] using h

/-- **Difference quotients of a function with a continuous line derivative.** If `F` has the
continuous derivative `F'` along `e` in the open set `Ω`, and `F`, `F'` vanish off a compact
`K ⊆ Ω`, then `∫ ψ (F(· + h e) − F)/h → ∫ ψ F'` as `h → 0+`, for every continuous `ψ`. -/
theorem tendsto_integral_mul_slope (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    {Ω K : Set E} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) {F F' ψ : E → ℂ} {e : E}
    (hF : ∀ z ∈ Ω, HasDerivAt (fun s : ℝ => F (z + s • e)) (F' z) 0)
    (hFc : ContinuousOn F Ω) (hF'c : ContinuousOn F' Ω) (hFK : ∀ z ∉ K, F z = 0)
    (hF'K : ∀ z ∉ K, F' z = 0) (hψ : Continuous ψ) :
    Tendsto (fun h : ℝ => ∫ z, ψ z * ((h : ℂ)⁻¹ * (F (z + h • e) - F z)) ∂μ) (𝓝[>] 0)
      (𝓝 (∫ z, ψ z * F' z ∂μ)) := by
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  have hKδ : IsCompact (cthickening δ K) := hK.cthickening
  obtain ⟨M, hM⟩ := hKδ.exists_bound_of_continuousOn (hF'c.mono hδΩ)
  obtain ⟨Mψ, hMψ⟩ := hKδ.exists_bound_of_continuousOn hψ.continuousOn
  have hFcont := continuous_of_continuousOn_of_eq_zero hΩ hK hKΩ hFc hFK
  set ε : ℝ := δ / (‖e‖ + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have hεe : ∀ h, h < ε → h * ‖e‖ ≤ δ := by
    intro h hh
    have h1 : ε * ‖e‖ ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg e]
    nlinarith [norm_nonneg e]
  have hseg : ∀ z : E, ∀ h, 0 < h → h < ε → (z ∈ K ∨ z + h • e ∈ K) →
      ∀ s ∈ Icc (0 : ℝ) h, z + s • e ∈ cthickening δ K := by
    intro z h h0 hh hzK s hs
    rcases hzK with hz | hz
    · refine mem_cthickening_of_dist_le _ z δ K hz ?_
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
      exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg e)).trans (hεe h hh)
    · refine mem_cthickening_of_dist_le _ _ δ K hz ?_
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
        abs_of_nonpos (by linarith [hs.2]), neg_sub]
      refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg e)).trans (hεe h hh)
      linarith [hs.1]
  set D : ℝ → E → ℂ := fun h z => (h : ℂ)⁻¹ * (F (z + h • e) - F z) with hDdef
  have hbound : ∀ z : E, ∀ h, 0 < h → h < ε →
      ‖ψ z * D h z‖ ≤ (cthickening δ K).indicator (fun _ => max Mψ 0 * max M 0) z := by
    intro z h h0 hh
    by_cases hzK : z ∈ K ∨ z + h • e ∈ K
    · have hzKδ : z ∈ cthickening δ K := by
        simpa using hseg z h h0 hh hzK 0 ⟨le_rfl, h0.le⟩
      rw [indicator_of_mem hzKδ, norm_mul]
      have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
        (f := fun s : ℝ => F (z + s • e)) (f' := fun s => F' (z + s • e)) (C := max M 0)
        (a := 0) (b := h) (fun s hs => ?_) (fun s hs => ?_) h ⟨h0.le, le_rfl⟩
      · simp only [zero_smul, add_zero, sub_zero] at hmv
        have hD : ‖D h z‖ ≤ max M 0 := by
          simp only [D, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h0.le]
          rw [inv_mul_le_iff₀ h0]
          linarith
        exact mul_le_mul ((hMψ z hzKδ).trans (le_max_left _ _)) hD (norm_nonneg _)
          (le_max_right _ _)
      · refine (hasDerivAt_line_of_shift ?_).hasDerivWithinAt
        exact hF _ (hδΩ (hseg z h h0 hh hzK s hs))
      · exact (hM _ (hseg z h h0 hh hzK s (Ico_subset_Icc_self hs))).trans (le_max_left _ _)
    · simp only [not_or] at hzK
      simp only [D, hFK _ hzK.1, hFK _ hzK.2, sub_self, mul_zero, norm_zero]
      exact indicator_nonneg (fun _ _ => by positivity) _
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h < ε := Ioo_mem_nhdsGT hε
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => (cthickening δ K).indicator (fun _ => max Mψ 0 * max M 0) z) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun h => Continuous.aestronglyMeasurable ?_
    fun_prop
  · filter_upwards [hev] with h hh
    exact Eventually.of_forall fun z => hbound z h hh.1 hh.2
  · exact (integrable_indicator_iff hK.cthickening.measurableSet).2
      (integrableOn_const hKδ.measure_lt_top.ne)
  · refine Eventually.of_forall fun z => ?_
    refine Tendsto.const_mul (ψ z) ?_
    by_cases hz : z ∈ Ω
    · have := (hF z hz).tendsto_slope_zero_right
      simpa [D, Complex.real_smul] using this
    · have hzK : z ∉ K := fun h' => hz (hKΩ h')
      rw [hF'K z hzK]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with h hh
      have hzhK : z + h • e ∉ K := by
        intro h'
        exact hz (hδΩ (by simpa using hseg z h hh.1 hh.2 (Or.inr h') 0 ⟨le_rfl, hh.1.le⟩))
      simp [hFK _ hzK, hFK _ hzhK]

variable [FiniteDimensional ℝ E]

/-- **The a.e. line derivative of a Lipschitz-along-lines function is its weak derivative.**
Let `m` be continuous and `C`-Lipschitz along every line in the direction `e`, and let `F`
have the continuous derivative `F'` along `e` in the open set `Ω`, with `F`, `F'` vanishing
off a compact `K ⊆ Ω`. Then `∫ (∂_e m) F = −∫ m F'`. -/
theorem integral_lineDeriv_mul_eq_neg_of_lipschitz_line (μ : Measure E) [μ.IsAddHaarMeasure]
    {Ω K : Set E} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {m : E → ℝ} (hm : Continuous m) {e : E} {C : ℝ≥0}
    (hmL : ∀ z, LipschitzWith C (fun s : ℝ => m (z + s • e)))
    {F F' : E → ℂ} (hF : ∀ z ∈ Ω, HasDerivAt (fun s : ℝ => F (z + s • e)) (F' z) 0)
    (hFc : ContinuousOn F Ω) (hF'c : ContinuousOn F' Ω) (hFK : ∀ z ∉ K, F z = 0)
    (hF'K : ∀ z ∉ K, F' z = 0) :
    ∫ z, ((lineDeriv ℝ m z e : ℝ) : ℂ) * F z ∂μ = -∫ z, (m z : ℂ) * F' z ∂μ := by
  have hFcont := continuous_of_continuousOn_of_eq_zero hΩ hK hKΩ hFc hFK
  have hFs : HasCompactSupport F := HasCompactSupport.intro hK hFK
  have hmc : Continuous fun z => (m z : ℂ) := Complex.continuous_ofReal.comp hm
  -- the `m` side: dominated convergence of the difference quotients of `m`
  have A : Tendsto (fun h : ℝ => ∫ z, (((h⁻¹ * (m (z + h • e) - m z) : ℝ)) : ℂ) * F z ∂μ)
      (𝓝[>] 0) (𝓝 (∫ z, ((lineDeriv ℝ m z e : ℝ) : ℂ) * F z ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => C * ‖F z‖) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun h => Continuous.aestronglyMeasurable ?_
      fun_prop
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      refine Eventually.of_forall fun z => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hh]
      gcongr
      have := (hmL z).dist_le_mul h 0
      simp only [zero_smul, add_zero, Real.dist_eq, sub_zero, abs_of_pos hh] at this
      rw [inv_mul_le_iff₀ hh]
      linarith
    · exact (hFcont.integrable_of_hasCompactSupport hFs).norm.const_mul _
    · filter_upwards [ae_lineDifferentiableAt_of_lipschitz_line μ hm hmL] with z hz
      have h1 := hz.hasLineDerivAt.tendsto_slope_zero_right
      have h2 := (Complex.continuous_ofReal.tendsto _).comp h1
      exact h2.mul_const (F z) |>.congr fun h => by simp [smul_eq_mul]
  -- the `F` side: difference quotients of `F` in the direction `-e`
  have hFneg : ∀ z ∈ Ω, HasDerivAt (fun s : ℝ => F (z + s • (-e))) (-F' z) 0 := by
    intro z hz
    have h1 : HasDerivAt (fun s : ℝ => F (z + s • e)) (F' z) (-0) := by
      rw [neg_zero]; exact hF z hz
    have h2 := h1.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    simpa [Function.comp_def, smul_neg, neg_smul] using h2
  have B := tendsto_integral_mul_slope μ hΩ hK hKΩ (e := -e) hFneg hFc hF'c.neg hFK
    (fun z hz => by simp [hF'K z hz]) hmc
  -- at fixed `h > 0`, the integrals coincide by translation invariance
  have S : ∀ h : ℝ, ∫ z, (((h⁻¹ * (m (z + h • e) - m z) : ℝ)) : ℂ) * F z ∂μ =
      ∫ z, (m z : ℂ) * ((h : ℂ)⁻¹ * (F (z + h • (-e)) - F z)) ∂μ := by
    intro h
    have hi1 : Integrable (fun z => (m (z + h • e) : ℂ) * F z) μ :=
      ((hmc.comp (continuous_id.add continuous_const)).mul hFcont).integrable_of_hasCompactSupport
        hFs.mul_left
    have hi2 : Integrable (fun z => (m z : ℂ) * F z) μ :=
      (hmc.mul hFcont).integrable_of_hasCompactSupport hFs.mul_left
    have hi3 : Integrable (fun z => (m z : ℂ) * F (z + h • (-e))) μ :=
      (hmc.mul (hFcont.comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport
        (hFs.comp_homeomorph (Homeomorph.addRight (h • (-e)))).mul_left
    have hT : ∫ z, (m (z + h • e) : ℂ) * F z ∂μ = ∫ z, (m z : ℂ) * F (z + h • (-e)) ∂μ := by
      rw [← integral_add_right_eq_self (fun z => (m (z + h • e) : ℂ) * F z) (h • (-e))]
      congr 1
      funext z
      simp [smul_neg]
    calc ∫ z, (((h⁻¹ * (m (z + h • e) - m z) : ℝ)) : ℂ) * F z ∂μ
        = ∫ z, (h : ℂ)⁻¹ * ((m (z + h • e) : ℂ) * F z - (m z : ℂ) * F z) ∂μ := by
          congr 1; funext z; push_cast; ring
      _ = (h : ℂ)⁻¹ * (∫ z, (m (z + h • e) : ℂ) * F z ∂μ - ∫ z, (m z : ℂ) * F z ∂μ) := by
          rw [integral_const_mul, integral_sub hi1 hi2]
      _ = (h : ℂ)⁻¹ * (∫ z, (m z : ℂ) * F (z + h • (-e)) ∂μ - ∫ z, (m z : ℂ) * F z ∂μ) := by
          rw [hT]
      _ = ∫ z, (m z : ℂ) * ((h : ℂ)⁻¹ * (F (z + h • (-e)) - F z)) ∂μ := by
          rw [← integral_sub hi3 hi2, ← integral_const_mul]
          congr 1; funext z; ring
  simp only [S] at A
  rw [tendsto_nhds_unique A B, ← integral_neg]
  congr 1
  funext z
  simp

/-- **Weak product rule along a direction.** Let `m` be continuous and `C`-Lipschitz along every
line in the direction `e`. If `v n → u`, `w n → u'` in `L_p(Ω)` (`p ≥ 1`, `Ω` open), where
`w n` is the continuous derivative of the continuous `v n` along `e` in `Ω`, then
`∫_Ω ((∂_e m) u + m u') φ = −∫_Ω m u ∂_e φ` for every real `C^1` function `φ` with compact
support in `Ω`. -/
theorem integral_lipLine_mul_eq_neg_of_tendsto (μ : Measure E) [μ.IsAddHaarMeasure]
    {Ω : Set E} (hΩ : IsOpen Ω) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {m : E → ℝ} (hm : Continuous m) {e : E} {C : ℝ≥0}
    (hmL : ∀ z, LipschitzWith C (fun s : ℝ => m (z + s • e)))
    {v w : ℕ → E → ℂ} {u u' : E → ℂ}
    (hv : ∀ n, ∀ z ∈ Ω, HasDerivAt (fun s : ℝ => v n (z + s • e)) (w n z) 0)
    (hvc : ∀ n, ContinuousOn (v n) Ω) (hwc : ∀ n, ContinuousOn (w n) Ω)
    (hvL : ∀ n, MemLp (v n) p (μ.restrict Ω)) (hwL : ∀ n, MemLp (w n) p (μ.restrict Ω))
    (hu : MemLp u p (μ.restrict Ω)) (hu' : MemLp u' p (μ.restrict Ω))
    (h1 : Tendsto (fun n => eLpNorm (v n - u) p (μ.restrict Ω)) atTop (𝓝 0))
    (h2 : Tendsto (fun n => eLpNorm (w n - u') p (μ.restrict Ω)) atTop (𝓝 0))
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
    ∫ z in Ω, (((lineDeriv ℝ m z e : ℝ) : ℂ) * u z + (m z : ℂ) * u' z) * φ z ∂μ =
      -∫ z in Ω, (m z : ℂ) * u z * (fderiv ℝ φ z e : ℂ) ∂μ := by
  set K := tsupport φ
  have hφc : Continuous fun z => (φ z : ℂ) := Complex.continuous_ofReal.comp hφ.continuous
  have hφ'c : Continuous fun z => (fderiv ℝ φ z e : ℂ) :=
    Complex.continuous_ofReal.comp ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hmc : Continuous fun z => (m z : ℂ) := Complex.continuous_ofReal.comp hm
  have hK0 : ∀ z ∉ K, (φ z : ℂ) = 0 := fun z hz => by
    simp [image_eq_zero_of_notMem_tsupport hz]
  have hK1 : ∀ z ∉ K, (fderiv ℝ φ z e : ℂ) = 0 := fun z hz => by
    simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) hz]
  -- the three test functions
  set ψ1 : E → ℂ := fun z => ((lineDeriv ℝ m z e : ℝ) : ℂ) * φ z
  set ψ2 : E → ℂ := fun z => (m z : ℂ) * φ z
  set ψ3 : E → ℂ := fun z => (m z : ℂ) * (fderiv ℝ φ z e : ℂ)
  obtain ⟨C0, hC0⟩ := (HasCompactSupport.intro hφs hK0).exists_bound_of_continuous hφc
  have hψ1C : ∀ z, ‖ψ1 z‖ ≤ C * C0 := fun z => by
    simp only [ψ1, norm_mul, Complex.norm_real]
    exact mul_le_mul (norm_lineDeriv_le_of_lipschitz_line hmL z) (by simpa using hC0 z)
      (norm_nonneg _)
      C.coe_nonneg
  have hψ1K : ∀ z ∉ K, ψ1 z = 0 := fun z hz => by simp [ψ1, hK0 z hz]
  have hψ1m : AEStronglyMeasurable ψ1 (μ.restrict Ω) :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (aestronglyMeasurable_lineDeriv hm _)).mul hφc.aestronglyMeasurable
  have hψ2K : ∀ z ∉ K, ψ2 z = 0 := fun z hz => by simp [ψ2, hK0 z hz]
  have hψ3K : ∀ z ∉ K, ψ3 z = 0 := fun z hz => by simp [ψ3, hK1 z hz]
  have hψ2c : Continuous ψ2 := hmc.mul hφc
  have hψ3c : Continuous ψ3 := hmc.mul hφ'c
  obtain ⟨C2, hC2⟩ := (HasCompactSupport.intro hφs hψ2K).exists_bound_of_continuous
    hψ2c
  obtain ⟨C3, hC3⟩ := (HasCompactSupport.intro hφs hψ3K).exists_bound_of_continuous
    hψ3c
  -- the identity for the approximants
  have heq : ∀ n, ∫ z in Ω, v n z * ψ1 z ∂μ + ∫ z in Ω, w n z * ψ2 z ∂μ =
      -∫ z in Ω, v n z * ψ3 z ∂μ := by
    intro n
    have hFc : ContinuousOn (fun z => v n z * φ z) Ω := (hvc n).mul hφc.continuousOn
    have hF'c : ContinuousOn (fun z => w n z * φ z + v n z * (fderiv ℝ φ z e : ℂ)) Ω :=
      ((hwc n).mul hφc.continuousOn).add ((hvc n).mul hφ'c.continuousOn)
    have hI := integral_lineDeriv_mul_eq_neg_of_lipschitz_line μ hΩ hφs hφΩ hm hmL
      (F := fun z => v n z * φ z)
      (F' := fun z => w n z * φ z + v n z * (fderiv ℝ φ z e : ℂ))
      (fun z hz => by
        simpa using (hv n z hz).fun_mul (hasDerivAt_dir_of_contDiff hφ z e))
      hFc hF'c (fun z hz => by simp [hK0 z hz]) (fun z hz => by simp [hK0 z hz, hK1 z hz])
    have e1 : ∫ z, ((lineDeriv ℝ m z e : ℝ) : ℂ) * (v n z * φ z) ∂μ =
        ∫ z in Ω, v n z * ψ1 z ∂μ := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        simp [ψ1, hK0 z fun h => hz (hφΩ h)]]
      congr 1; funext z; simp only [ψ1]; ring
    have e2 : ∫ z, (m z : ℂ) * (w n z * φ z + v n z * (fderiv ℝ φ z e : ℂ)) ∂μ =
        ∫ z in Ω, w n z * ψ2 z ∂μ + ∫ z in Ω, v n z * ψ3 z ∂μ := by
      rw [← integral_add (integrable_mul_of_memLp μ hφs hp (hwL n) hψ2c hC2 hψ2K)
        (integrable_mul_of_memLp μ hφs hp (hvL n) hψ3c hC3 hψ3K),
        setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
          simp [ψ2, ψ3, hK0 z fun h => hz (hφΩ h), hK1 z fun h => hz (hφΩ h)]]
      congr 1; funext z; simp only [ψ2, ψ3]; ring
    rw [e1, e2] at hI
    rw [hI]
    ring
  have hA := (tendsto_integral_mul_of_tendsto_eLpNorm_of_bound μ hφs hp hvL hu h1 hψ1m hψ1C
    hψ1K).add (tendsto_integral_mul_of_tendsto_eLpNorm μ hφs hp hwL hu' h2 hψ2c hC2
      hψ2K)
  have hB := tendsto_integral_mul_of_tendsto_eLpNorm μ hφs hp hvL hu h1 hψ3c hC3 hψ3K
  simp_rw [heq] at hA
  have hlim := tendsto_nhds_unique hA hB.neg
  calc ∫ z in Ω, (((lineDeriv ℝ m z e : ℝ) : ℂ) * u z + (m z : ℂ) * u' z) * φ z ∂μ
      = ∫ z in Ω, (u z * ψ1 z + u' z * ψ2 z) ∂μ := by
        congr 1; funext z; simp only [ψ1, ψ2]; ring
    _ = ∫ z in Ω, u z * ψ1 z ∂μ + ∫ z in Ω, u' z * ψ2 z ∂μ :=
        integral_add (integrable_mul_of_memLp_of_bound μ hφs hp hu hψ1m hψ1C hψ1K)
          (integrable_mul_of_memLp μ hφs hp hu' hψ2c hC2 hψ2K)
    _ = -∫ z in Ω, u z * ψ3 z ∂μ := hlim
    _ = -∫ z in Ω, (m z : ℂ) * u z * (fderiv ℝ φ z e : ℂ) ∂μ := by
        congr 2; funext z; simp only [ψ3]; ring

end Integrals

section Sobolev

variable {d : ℕ}

attribute [local instance] volume_isAddHaarMeasure_prod

/-- **Weak product rule, `(u, D_k u)`.** For `u ∈ W^{1,2}_p(Ω)` (`Ω` open, `p ≥ 1`) and `m`
continuous and `C`-Lipschitz along every line in the direction `e_k`:
`∫_Ω ((∂_k m) u + m D_k u) φ = −∫_Ω m u ∂_k φ`. -/
theorem IsW12pSobolev.integral_lipLine_ux {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω : Set (ℝ × (Fin d → ℝ))} (hΩ : IsOpen Ω) {u ut : ℝ × (Fin d → ℝ) → ℂ}
    {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p Ω u ut ux uxx) (k : Fin d) {m : ℝ × (Fin d → ℝ) → ℝ}
    (hm : Continuous m) {C : ℝ≥0}
    (hmL : ∀ z, LipschitzWith C (fun s : ℝ => m (z + s • ((0 : ℝ), (Pi.single k 1 : Fin d → ℝ)))))
    {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ)
    (hφΩ : tsupport φ ⊆ Ω) :
    ∫ z in Ω, (((lineDeriv ℝ m z ((0 : ℝ), (Pi.single k 1 : Fin d → ℝ)) : ℝ) : ℂ) * u z +
        (m z : ℂ) * ux k z) * φ z =
      -∫ z in Ω, (m z : ℂ) * u z *
        (fderiv ℝ φ z ((0 : ℝ), (Pi.single k 1 : Fin d → ℝ)) : ℂ) := by
  obtain ⟨hu1, -, hu3, -, v, vt, vx, vxx, hv, hvL, hc1, -, hc3, -⟩ := hu
  exact integral_lipLine_mul_eq_neg_of_tendsto volume hΩ hp hm hmL
    (fun n z hz => hasDerivAt_dir_space k ((hv n).2.1 k z hz)) (fun n => (hv n).2.2.2.1.2.1)
    (fun n => ((hv n).2.2.2.2.2.1 k).2.1) (fun n => (hvL n).1) (fun n => (hvL n).2.2.1 k) hu1
    (hu3 k) hc1 (hc3 k) hφ hφs hφΩ

/-- **Weak product rule, `(D_i u, D_{ik} u)`.** For `u ∈ W^{1,2}_p(Ω)` (`Ω` open, `p ≥ 1`) and
`m` continuous and `C`-Lipschitz along every line in the direction `e_k`:
`∫_Ω ((∂_k m) D_i u + m D_k D_i u) φ = −∫_Ω m D_i u ∂_k φ`. -/
theorem IsW12pSobolev.integral_lipLine_uxx {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω : Set (ℝ × (Fin d → ℝ))} (hΩ : IsOpen Ω) {u ut : ℝ × (Fin d → ℝ) → ℂ}
    {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p Ω u ut ux uxx) (i k : Fin d) {m : ℝ × (Fin d → ℝ) → ℝ}
    (hm : Continuous m) {C : ℝ≥0}
    (hmL : ∀ z, LipschitzWith C (fun s : ℝ => m (z + s • ((0 : ℝ), (Pi.single k 1 : Fin d → ℝ)))))
    {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ)
    (hφΩ : tsupport φ ⊆ Ω) :
    ∫ z in Ω, (((lineDeriv ℝ m z ((0 : ℝ), (Pi.single k 1 : Fin d → ℝ)) : ℝ) : ℂ) * ux i z +
        (m z : ℂ) * uxx i k z) * φ z =
      -∫ z in Ω, (m z : ℂ) * ux i z *
        (fderiv ℝ φ z ((0 : ℝ), (Pi.single k 1 : Fin d → ℝ)) : ℂ) := by
  obtain ⟨-, -, hu3, hu4, v, vt, vx, vxx, hv, hvL, -, -, hc3, hc4⟩ := hu
  exact integral_lipLine_mul_eq_neg_of_tendsto volume hΩ hp hm hmL
    (fun n z hz => hasDerivAt_dir_space k ((hv n).2.2.1 i k z hz))
    (fun n => ((hv n).2.2.2.2.2.1 i).2.1) (fun n => ((hv n).2.2.2.2.2.2 i k).2.1)
    (fun n => (hvL n).2.2.1 i) (fun n => (hvL n).2.2.2 i k) (hu3 i) (hu4 i k) (hc3 i)
    (hc4 i k) hφ hφs hφΩ

end Sobolev

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## Regularity of the boundary coefficients `β`, `γ` and the closedness input `hBclosed`

The coefficients `β^i`, `γ` of the boundary operator `Bu = β^iD_iu + γu` of
`parabolic_obliqueRobin_W12p` are given on `ℝ × Ω̄`, Lipschitz in `x` uniformly in `t` and
Hölder of order `θ` in `t` uniformly in `x`. For each `t` we extend `β(t, ·)` from `Ω̄` to
`ℝ^d` by the Whitney (upper McShane) formula
`βe(t, x) = inf_{y ∈ Ω̄} (β(t, y) + L|x − y|)` (`xLipExt`). The extension

* agrees with `β` on `ℝ × Ω̄` (`xLipExt_eq`),
* is `L`-Lipschitz in `x` (`abs_xLipExt_sub_le_x`) and Hölder of order `θ` in `t` with the same
  constant as `β` (`abs_xLipExt_sub_le_t`), hence jointly continuous (`continuous_xLipExt`),
* is `L`-Lipschitz along every line in a spatial coordinate direction
  (`lipschitzWith_xLipExt_line`).

Its line derivatives `∂_k βe` (which exist almost everywhere) are measurable and bounded by `L`,
and they satisfy the weak product rule for `u ∈ W^{1,2}_p(Q)`
(`integral_obliqueOpDB_mul_eq_neg`, from `IsW12pSobolev.integral_lipLine_ux`/`_uxx`). With
`Q = (T, ∞) × Ω` this discharges every input of `isW01pZero_obliqueOpB_of_tendsto` and gives
the hypothesis `hBclosed` of `exists_solution_of_regulariser` from the hypotheses of
`parabolic_obliqueRobin_W12p` on `β`, `γ` (`hBclosed_of_frozen`).

### References

* See also E. J. McShane, *Extension of range of functions*, Bull. Amer. Math. Soc. 40
  (1934), 837–842.
* See also L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*,
  revised ed., CRC Press, 2015.
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Definition 2.2.1.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal ContDiff

variable {d : ℕ}

section Extension

variable {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- The extension of `f(t, ·)` from `Ω̄` to `ℝ^d`, for each `t`, by the Whitney formula
`inf_{y ∈ Ω̄} (f(t, y) + L|x − y|)`. -/
noncomputable def xLipExt (Ω : Set (EuclideanSpace ℝ (Fin d))) (f : ℝ × (Fin d → ℝ) → ℝ)
    (L : ℝ) (z : ℝ × (Fin d → ℝ)) : ℝ :=
  Metric.whitneyExt (closure Ω) (fun y => f (z.1, WithLp.ofLp y.1)) L (WithLp.toLp 2 z.2)

/-- The extension agrees with `f` on `ℝ × Ω̄`. -/
theorem xLipExt_eq {f : ℝ × (Fin d → ℝ) → ℝ} {L : ℝ}
    (hf : ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |f (t, WithLp.ofLp x) - f (t, WithLp.ofLp y)| ≤ L * dist x y)
    {z : ℝ × (Fin d → ℝ)} (hz : WithLp.toLp 2 z.2 ∈ closure Ω) : xLipExt Ω f L z = f z := by
  have := Metric.whitneyExt_eq_on (S := closure Ω)
    (φ₀ := fun y => f (z.1, WithLp.ofLp y.1)) (K := L)
    (fun u w => hf z.1 u.1 u.2 w.1 w.2) ⟨_, hz⟩
  simpa [xLipExt] using this

/-- The extension is `L`-Lipschitz in `x`. -/
theorem abs_xLipExt_sub_le_x {f : ℝ × (Fin d → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |f (t, WithLp.ofLp x) - f (t, WithLp.ofLp y)| ≤ L * dist x y)
    (t : ℝ) (x y : Fin d → ℝ) :
    |xLipExt Ω f L (t, x) - xLipExt Ω f L (t, y)| ≤
      L * dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 y) := by
  rcases (closure Ω).eq_empty_or_nonempty with h | h
  · have : IsEmpty (closure Ω) := Set.isEmpty_coe_sort.2 h
    simp only [xLipExt, Metric.whitneyExt_def, Real.iInf_of_isEmpty, sub_self, abs_zero]
    positivity
  · exact Metric.whitneyExt_abs_sub_le hL (fun u w => hf t u.1 u.2 w.1 w.2) h _ _

/-- Monotonicity in the data: if `f(t, ·) ≤ f(s, ·) + c` on `Ω̄`, `c ≥ 0`, then the same holds
for the extensions. -/
theorem xLipExt_le_add {f : ℝ × (Fin d → ℝ) → ℝ} {L c : ℝ} (hL : 0 ≤ L) (hc : 0 ≤ c)
    (hf : ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |f (t, WithLp.ofLp x) - f (t, WithLp.ofLp y)| ≤ L * dist x y)
    {t s : ℝ} (hts : ∀ y ∈ closure Ω, f (t, WithLp.ofLp y) ≤ f (s, WithLp.ofLp y) + c)
    (x : Fin d → ℝ) : xLipExt Ω f L (t, x) ≤ xLipExt Ω f L (s, x) + c := by
  rcases (closure Ω).eq_empty_or_nonempty with h | h
  · have : IsEmpty (closure Ω) := Set.isEmpty_coe_sort.2 h
    simp only [xLipExt, Metric.whitneyExt_def, Real.iInf_of_isEmpty, zero_add]
    exact hc
  · have : Nonempty (closure Ω) := h.to_subtype
    rw [← sub_le_iff_le_add]
    simp only [xLipExt, Metric.whitneyExt_def]
    refine le_ciInf fun u => ?_
    have h1 := ciInf_le (Metric.bddBelow_whitneyExt_range hL
      (fun u w => hf t u.1 u.2 w.1 w.2) h (WithLp.toLp 2 x)) u
    have h2 := hts u.1 u.2
    simp only at h1
    linarith

/-- The extension is Hölder in `t` with the constant of `f`. -/
theorem abs_xLipExt_sub_le_t {f : ℝ × (Fin d → ℝ) → ℝ} {L H θ : ℝ} (hL : 0 ≤ L) (hH : 0 ≤ H)
    (hf : ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |f (t, WithLp.ofLp x) - f (t, WithLp.ofLp y)| ≤ L * dist x y)
    (hft : ∀ t s : ℝ, ∀ x ∈ closure Ω,
      |f (t, WithLp.ofLp x) - f (s, WithLp.ofLp x)| ≤ H * |t - s| ^ θ)
    (t s : ℝ) (x : Fin d → ℝ) :
    |xLipExt Ω f L (t, x) - xLipExt Ω f L (s, x)| ≤ H * |t - s| ^ θ := by
  have hc : 0 ≤ H * |t - s| ^ θ := mul_nonneg hH (Real.rpow_nonneg (abs_nonneg _) _)
  have h1 := xLipExt_le_add hL hc hf (t := t) (s := s) (fun y hy => by
    have := hft t s y hy; linarith [le_abs_self (f (t, WithLp.ofLp y) - f (s, WithLp.ofLp y))]) x
  have h2 := xLipExt_le_add hL hc hf (t := s) (s := t) (fun y hy => by
    have := hft t s y hy; linarith [neg_abs_le (f (t, WithLp.ofLp y) - f (s, WithLp.ofLp y))]) x
  rw [abs_le]
  constructor <;> linarith

/-- The extension is jointly continuous. -/
theorem continuous_xLipExt {f : ℝ × (Fin d → ℝ) → ℝ} {L H θ : ℝ} (hL : 0 ≤ L) (hH : 0 ≤ H)
    (hθ : 0 < θ)
    (hf : ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |f (t, WithLp.ofLp x) - f (t, WithLp.ofLp y)| ≤ L * dist x y)
    (hft : ∀ t s : ℝ, ∀ x ∈ closure Ω,
      |f (t, WithLp.ofLp x) - f (s, WithLp.ofLp x)| ≤ H * |t - s| ^ θ) :
    Continuous (xLipExt Ω f L) := by
  have hb : ∀ z w : ℝ × (Fin d → ℝ), |xLipExt Ω f L w - xLipExt Ω f L z| ≤
      L * dist (WithLp.toLp 2 w.2 : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 z.2) +
        H * |w.1 - z.1| ^ θ := by
    intro z w
    have h1 := abs_xLipExt_sub_le_x hL hf w.1 w.2 z.2
    have h2 := abs_xLipExt_sub_le_t hL hH hf hft w.1 z.1 z.2
    calc |xLipExt Ω f L w - xLipExt Ω f L z|
        = |(xLipExt Ω f L (w.1, w.2) - xLipExt Ω f L (w.1, z.2)) +
            (xLipExt Ω f L (w.1, z.2) - xLipExt Ω f L (z.1, z.2))| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h2)
  refine continuous_iff_continuousAt.2 fun z => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hcb : Continuous fun w : ℝ × (Fin d → ℝ) =>
      L * dist (WithLp.toLp 2 w.2 : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 z.2) +
        H * |w.1 - z.1| ^ θ := by
    refine (continuous_const.mul (((PiLp.continuous_toLp 2 _).comp continuous_snd).dist
      continuous_const)).add (continuous_const.mul ?_)
    exact ((continuous_fst.sub continuous_const).abs).rpow_const fun _ => Or.inr hθ.le
  have h0 := hcb.tendsto z
  simp only [dist_self, mul_zero, sub_self, abs_zero, Real.zero_rpow hθ.ne', zero_add] at h0
  exact squeeze_zero (fun _ => dist_nonneg) (fun w => by rw [Real.dist_eq]; exact hb z w) h0

/-- The extension is `L`-Lipschitz along every line in a spatial coordinate direction. -/
theorem lipschitzWith_xLipExt_line {f : ℝ × (Fin d → ℝ) → ℝ} {L : ℝ≥0}
    (hf : ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |f (t, WithLp.ofLp x) - f (t, WithLp.ofLp y)| ≤ L * dist x y)
    (k : Fin d) (z : ℝ × (Fin d → ℝ)) :
    LipschitzWith L (fun s : ℝ => xLipExt Ω f L (z + s • eX k)) := by
  refine LipschitzWith.of_dist_le_mul fun s s' => ?_
  rw [Real.dist_eq]
  have e : ∀ r : ℝ, z + r • eX k = (z.1, z.2 + r • (Pi.single k 1 : Fin d → ℝ)) := by
    intro r; ext <;> simp
  have hd : dist (WithLp.toLp 2 (z.2 + s • (Pi.single k 1 : Fin d → ℝ)) :
      EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 (z.2 + s' • (Pi.single k 1 : Fin d → ℝ))) =
        dist s s' := by
    have hv : (WithLp.toLp 2 (z.2 + s • (Pi.single k 1 : Fin d → ℝ)) :
        EuclideanSpace ℝ (Fin d)) - WithLp.toLp 2 (z.2 + s' • (Pi.single k 1 : Fin d → ℝ)) =
          EuclideanSpace.single k (s - s') := by
      ext j
      by_cases hj : j = k
      · subst hj; simp
      · simp [hj]
    rw [dist_eq_norm, hv, EuclideanSpace.single, PiLp.norm_single, Real.dist_eq,
      Real.norm_eq_abs]
  rw [e, e]
  have h := abs_xLipExt_sub_le_x L.coe_nonneg hf z.1 (z.2 + s • (Pi.single k 1 : Fin d → ℝ))
    (z.2 + s' • (Pi.single k 1 : Fin d → ℝ))
  rwa [hd] at h

end Extension

section Cylinder

variable {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- `ℝ × Ω̄ ⊆ closure (ℝ × Ω)`. -/
theorem mem_closure_parabolicCyl_bot {t : ℝ} {x : Fin d → ℝ}
    (hx : WithLp.toLp 2 x ∈ closure Ω) :
    ((t, x) : ℝ × (Fin d → ℝ)) ∈ closure (parabolicCyl Ω ⊥) := by
  have hc : Continuous fun y : EuclideanSpace ℝ (Fin d) =>
      ((t, WithLp.ofLp y) : ℝ × (Fin d → ℝ)) :=
    continuous_const.prodMk (PiLp.continuous_ofLp 2 _)
  have := map_mem_closure hc hx (t := parabolicCyl Ω ⊥) fun y hy => by
    simp only [parabolicCyl, halfSpace, mem_inter_iff, mem_ofPred_eq, WithLp.toLp_ofLp]
    exact ⟨WithBot.bot_lt_coe t, hy⟩
  simpa using this

/-- `(T, ∞) × Ω ⊆ ℝ × Ω`. -/
theorem parabolicCyl_subset_bot (T : WithBot ℝ) : parabolicCyl Ω T ⊆ parabolicCyl Ω ⊥ :=
  fun z hz => ⟨WithBot.bot_lt_coe z.1, hz.2⟩

/-- `(T, ∞) × Ω` is open for open `Ω`. -/
theorem isOpen_parabolicCyl (hΩ : IsOpen Ω) (T : WithBot ℝ) : IsOpen (parabolicCyl Ω T) :=
  (isOpen_halfSpace d T).inter (hΩ.preimage ((PiLp.continuous_toLp 2 _).comp continuous_snd))

end Cylinder

section ProductRule

attribute [local instance] volume_isAddHaarMeasure_prod

/-- `(a f) χ` is integrable on `Q` for `f ∈ L_p(Q)`, `a` continuous and `χ` continuous with
compact support. -/
theorem integrable_cont_mul_mul {p : ℝ≥0∞} (hp1 : 1 ≤ p) {Q : Set (ℝ × (Fin d → ℝ))}
    {f : ℝ × (Fin d → ℝ) → ℂ} (hf : MemLp f p (volume.restrict Q))
    {a χ : ℝ × (Fin d → ℝ) → ℝ} (ha : Continuous a) (hχ : Continuous χ)
    (hχs : HasCompactSupport χ) :
    Integrable (fun z => (a z : ℂ) * f z * (χ z : ℂ)) (volume.restrict Q) := by
  set ψ : ℝ × (Fin d → ℝ) → ℂ := fun z => (a z : ℂ) * (χ z : ℂ)
  have hψc : Continuous ψ :=
    (Complex.continuous_ofReal.comp ha).mul (Complex.continuous_ofReal.comp hχ)
  have hψK : ∀ z ∉ tsupport χ, ψ z = 0 := fun z hz => by
    simp [ψ, image_eq_zero_of_notMem_tsupport hz]
  obtain ⟨C, hC⟩ := (HasCompactSupport.intro hχs hψK).exists_bound_of_continuous hψc
  refine (integrable_mul_of_memLp volume hχs hp1 hf hψc hC hψK).congr
    (Eventually.of_forall fun z => ?_)
  simp only [ψ]
  ring

/-- `(a f) χ` is integrable on `Q` for `f ∈ L_p(Q)`, `a` a.e.-strongly measurable and bounded,
and `χ` continuous with compact support. -/
theorem integrable_bdd_mul_mul {p : ℝ≥0∞} (hp1 : 1 ≤ p) {Q : Set (ℝ × (Fin d → ℝ))}
    {f : ℝ × (Fin d → ℝ) → ℂ} (hf : MemLp f p (volume.restrict Q))
    {a χ : ℝ × (Fin d → ℝ) → ℝ} (ha : AEStronglyMeasurable a (volume.restrict Q)) {A : ℝ}
    (hA : ∀ z, |a z| ≤ A) (hχ : Continuous χ) (hχs : HasCompactSupport χ) :
    Integrable (fun z => (a z : ℂ) * f z * (χ z : ℂ)) (volume.restrict Q) := by
  set ψ : ℝ × (Fin d → ℝ) → ℂ := fun z => (a z : ℂ) * (χ z : ℂ)
  have hψK : ∀ z ∉ tsupport χ, ψ z = 0 := fun z hz => by
    simp [ψ, image_eq_zero_of_notMem_tsupport hz]
  have hχK : ∀ z ∉ tsupport χ, (χ z : ℂ) = 0 := fun z hz => by
    simp [image_eq_zero_of_notMem_tsupport hz]
  obtain ⟨C, hC⟩ := (HasCompactSupport.intro hχs hχK).exists_bound_of_continuous
    (Complex.continuous_ofReal.comp hχ)
  have hψC : ∀ z, ‖ψ z‖ ≤ A * C := fun z => by
    simp only [ψ, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hA z) (by simpa using hC z) (abs_nonneg _)
      ((abs_nonneg _).trans (hA z))
  have hψm : AEStronglyMeasurable ψ (volume.restrict Q) :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable ha).mul
      (Complex.continuous_ofReal.comp hχ).aestronglyMeasurable
  refine (integrable_mul_of_memLp_of_bound volume hχs hp1 hf hψm hψC hψK).congr
    (Eventually.of_forall fun z => ?_)
  simp only [ψ]
  ring

/-- **The weak product rule for `Bu`.** Let `βe^i`, `γe` be continuous, Lipschitz along every
line in a spatial coordinate direction, and equal to `β^i`, `γ` on the open set `Q`. Then for
`u ∈ W^{1,2}_p(Q)` the function `D_B u_k` built from the line derivatives `∂_kβe^i`, `∂_kγe`
(`obliqueOpDB`) is the weak derivative `D_k(Bu)` in `Q`. -/
theorem integral_obliqueOpDB_mul_eq_neg {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {Q : Set (ℝ × (Fin d → ℝ))} (hQ : IsOpen Q)
    {β βe : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ γe : ℝ × (Fin d → ℝ) → ℝ}
    (hβe : ∀ i, Continuous (βe i)) (hγe : Continuous γe) {Lβ : Fin d → ℝ≥0} {Lγ : ℝ≥0}
    (hβL : ∀ i k z, LipschitzWith (Lβ i) (fun s : ℝ => βe i (z + s • eX k)))
    (hγL : ∀ k z, LipschitzWith Lγ (fun s : ℝ => γe (z + s • eX k)))
    (hβQ : ∀ i, ∀ z ∈ Q, β i z = βe i z) (hγQ : ∀ z ∈ Q, γ z = γe z)
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hu : IsW12pSobolev p Q u ut ux uxx)
    (k : Fin d) {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    (hφQ : tsupport φ ⊆ Q) :
    ∫ z in Q, obliqueOpDB β γ (fun i k z => lineDeriv ℝ (βe i) z (eX k))
        (fun k z => lineDeriv ℝ γe z (eX k)) u ux uxx k z * φ z =
      -∫ z in Q, obliqueOpB β γ u ux z * (fderiv ℝ φ z (eX k) : ℂ) := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have hφ'c : Continuous fun z => fderiv ℝ φ z (eX k) :=
    (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hφ's : HasCompactSupport fun z => fderiv ℝ φ z (eX k) :=
    hφs.fderiv_apply (𝕜 := ℝ) (eX k)
  -- the product rule for each term
  have hP : ∀ i, ∫ z in Q, (((lineDeriv ℝ (βe i) z (eX k) : ℝ) : ℂ) * ux i z +
      (βe i z : ℂ) * uxx i k z) * φ z =
        -∫ z in Q, (βe i z : ℂ) * ux i z * (fderiv ℝ φ z (eX k) : ℂ) := fun i =>
    IsW12pSobolev.integral_lipLine_uxx hp1 hQ hu i k (hβe i) (hβL i k) hφ1 hφs hφQ
  have hP0 : ∫ z in Q, (((lineDeriv ℝ γe z (eX k) : ℝ) : ℂ) * u z +
      (γe z : ℂ) * ux k z) * φ z =
        -∫ z in Q, (γe z : ℂ) * u z * (fderiv ℝ φ z (eX k) : ℂ) :=
    IsW12pSobolev.integral_lipLine_ux hp1 hQ hu k hγe (hγL k) hφ1 hφs hφQ
  -- integrability
  have hbx : ∀ i, Integrable (fun z => ((lineDeriv ℝ (βe i) z (eX k) : ℝ) : ℂ) * ux i z *
      (φ z : ℂ)) (volume.restrict Q) := fun i =>
    integrable_bdd_mul_mul hp1 (hu.2.2.1 i) (aestronglyMeasurable_lineDeriv (hβe i) _)
      (fun z => by simpa using norm_lineDeriv_le_of_lipschitz_line (hβL i k) z)
      hφ1.continuous hφs
  have hgx : Integrable (fun z => ((lineDeriv ℝ γe z (eX k) : ℝ) : ℂ) * u z *
      (φ z : ℂ)) (volume.restrict Q) :=
    integrable_bdd_mul_mul hp1 hu.1 (aestronglyMeasurable_lineDeriv hγe _)
      (fun z => by simpa using norm_lineDeriv_le_of_lipschitz_line (hγL k) z)
      hφ1.continuous hφs
  have hA : ∀ i, Integrable (fun z => (((lineDeriv ℝ (βe i) z (eX k) : ℝ) : ℂ) * ux i z +
      (βe i z : ℂ) * uxx i k z) * φ z) (volume.restrict Q) := fun i =>
    ((hbx i).add (integrable_cont_mul_mul hp1 (hu.2.2.2.1 i k) (hβe i) hφ1.continuous
      hφs)).congr (Eventually.of_forall fun z => by simp only [Pi.add_apply]; ring)
  have hA0 : Integrable (fun z => (((lineDeriv ℝ γe z (eX k) : ℝ) : ℂ) * u z +
      (γe z : ℂ) * ux k z) * φ z) (volume.restrict Q) :=
    (hgx.add (integrable_cont_mul_mul hp1 (hu.2.2.1 k) hγe hφ1.continuous hφs)).congr
      (Eventually.of_forall fun z => by simp only [Pi.add_apply]; ring)
  have hB : ∀ i, Integrable (fun z => (βe i z : ℂ) * ux i z * (fderiv ℝ φ z (eX k) : ℂ))
      (volume.restrict Q) := fun i =>
    integrable_cont_mul_mul hp1 (hu.2.2.1 i) (hβe i) hφ'c hφ's
  have hB0 : Integrable (fun z => (γe z : ℂ) * u z * (fderiv ℝ φ z (eX k) : ℂ))
      (volume.restrict Q) :=
    integrable_cont_mul_mul hp1 hu.1 hγe hφ'c hφ's
  -- rewrite both sides on `Q`
  have hL : ∫ z in Q, obliqueOpDB β γ (fun i k z => lineDeriv ℝ (βe i) z (eX k))
        (fun k z => lineDeriv ℝ γe z (eX k)) u ux uxx k z * φ z =
      ∫ z in Q, (∑ i, (((lineDeriv ℝ (βe i) z (eX k) : ℝ) : ℂ) * ux i z +
        (βe i z : ℂ) * uxx i k z) * φ z + (((lineDeriv ℝ γe z (eX k) : ℝ) : ℂ) * u z +
          (γe z : ℂ) * ux k z) * φ z) := by
    refine setIntegral_congr_fun hQ.measurableSet fun z hz => ?_
    have hb : ∀ i, (β i z : ℂ) = (βe i z : ℂ) := fun i => by rw [hβQ i z hz]
    simp only [obliqueOpDB, hb, hγQ z hz, ← Finset.sum_mul, Finset.sum_add_distrib]
    ring
  have hR : ∫ z in Q, obliqueOpB β γ u ux z * (fderiv ℝ φ z (eX k) : ℂ) =
      ∫ z in Q, (∑ i, (βe i z : ℂ) * ux i z * (fderiv ℝ φ z (eX k) : ℂ) +
        (γe z : ℂ) * u z * (fderiv ℝ φ z (eX k) : ℂ)) := by
    refine setIntegral_congr_fun hQ.measurableSet fun z hz => ?_
    have hb : ∀ i, (β i z : ℂ) = (βe i z : ℂ) := fun i => by rw [hβQ i z hz]
    simp only [obliqueOpB, hb, hγQ z hz, ← Finset.sum_mul]
    ring
  rw [hL, hR, integral_add (integrable_finsetSum _ fun i _ => hA i) hA0,
    integral_add (integrable_finsetSum _ fun i _ => hB i) hB0,
    integral_finsetSum _ fun i _ => hA i, integral_finsetSum _ fun i _ => hB i, hP0]
  simp only [hP, Finset.sum_neg_distrib]
  ring

end ProductRule

/-- **The input `hBclosed` from the hypotheses on `β`, `γ`.** Under the hypotheses of
`parabolic_obliqueRobin_W12p` on the boundary coefficients (`Ω` open, `β`, `γ` bounded by `K`
on `ℝ × Ω̄`, Lipschitz in `x` and Hölder of order `θ > 0` in `t` there), for every `T` and with
`Q = (T, ∞) × Ω`: if `u_n → u` in `W^{1,2}_p(Q)` and `Bu_n ∈ W̊^{0,1}_p(Q)` for all `n`, then
`Bu ∈ W̊^{0,1}_p(Q)`. This is exactly the hypothesis `hBclosed` of
`exists_solution_of_regulariser` for `Q = parabolicCyl Ω T`. -/
theorem hBclosed_of_frozen {p : ℝ≥0∞} (hp1 : 1 ≤ p) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) {K θ : ℝ} (hK : 0 ≤ K) (hθ : 0 < θ)
    {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ}
    (hβ_lipx : ∀ i, ∃ L : ℝ≥0, ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |β i (t, WithLp.ofLp x) - β i (t, WithLp.ofLp y)| ≤ L * dist x y)
    (hβ_holt : ∀ i, ∃ L : ℝ≥0, ∀ t s : ℝ, ∀ x ∈ closure Ω,
      |β i (t, WithLp.ofLp x) - β i (s, WithLp.ofLp x)| ≤ L * |t - s| ^ θ)
    (hβ_bdd : ∀ i, ∀ z ∈ closure (parabolicCyl Ω ⊥), |β i z| ≤ K)
    (hγ_lipx : ∃ L : ℝ≥0, ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (t, WithLp.ofLp y)| ≤ L * dist x y)
    (hγ_holt : ∃ L : ℝ≥0, ∀ t s : ℝ, ∀ x ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (s, WithLp.ofLp x)| ≤ L * |t - s| ^ θ)
    (hγ_bdd : ∀ z ∈ closure (parabolicCyl Ω ⊥), |γ z| ≤ K) (T : WithBot ℝ) :
    ∀ (un utn : ℕ → ℝ × (Fin d → ℝ) → ℂ) (uxn : ℕ → Fin d → ℝ × (Fin d → ℝ) → ℂ)
      (uxxn : ℕ → Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) (u ut : ℝ × (Fin d → ℝ) → ℂ)
      (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
      (∀ n, IsW12pSobolev p (parabolicCyl Ω T) (un n) (utn n) (uxn n) (uxxn n)) →
      IsW12pSobolev p (parabolicCyl Ω T) u ut ux uxx →
      Tendsto (fun n => w12pNorm p (parabolicCyl Ω T) (un n - u) (utn n - ut) (uxn n - ux)
        (uxxn n - uxx)) atTop (𝓝 0) →
      (∀ n, IsW01pZero p (parabolicCyl Ω T) (obliqueOpB β γ (un n) (uxn n))) →
      IsW01pZero p (parabolicCyl Ω T) (obliqueOpB β γ u ux) := by
  choose Lb hLb using hβ_lipx
  choose Hb hHb using hβ_holt
  obtain ⟨Lg, hLg⟩ := hγ_lipx
  obtain ⟨Hg, hHg⟩ := hγ_holt
  set Q := parabolicCyl Ω T
  have hQ : IsOpen Q := isOpen_parabolicCyl hΩ T
  set βe : Fin d → ℝ × (Fin d → ℝ) → ℝ := fun i => xLipExt Ω (β i) (Lb i)
  set γe : ℝ × (Fin d → ℝ) → ℝ := xLipExt Ω γ Lg
  have hβe : ∀ i, Continuous (βe i) := fun i =>
    continuous_xLipExt (Lb i).coe_nonneg (Hb i).coe_nonneg hθ (hLb i) (hHb i)
  have hγe : Continuous γe := continuous_xLipExt Lg.coe_nonneg Hg.coe_nonneg hθ hLg hHg
  have hβL : ∀ i k z, LipschitzWith (Lb i) (fun s : ℝ => βe i (z + s • eX k)) :=
    fun i k z => lipschitzWith_xLipExt_line (hLb i) k z
  have hγL : ∀ k z, LipschitzWith Lg (fun s : ℝ => γe (z + s • eX k)) :=
    fun k z => lipschitzWith_xLipExt_line hLg k z
  have hQcl : ∀ z ∈ Q, WithLp.toLp 2 z.2 ∈ closure Ω := fun z hz => subset_closure hz.2
  have hQbot : ∀ z ∈ Q, z ∈ closure (parabolicCyl Ω ⊥) := fun z hz =>
    subset_closure (parabolicCyl_subset_bot T hz)
  have hβQ : ∀ i, ∀ z ∈ Q, β i z = βe i z := fun i z hz => (xLipExt_eq (hLb i) (hQcl z hz)).symm
  have hγQ : ∀ z ∈ Q, γ z = γe z := fun z hz => (xLipExt_eq hLg (hQcl z hz)).symm
  -- one bound for all coefficients
  set Kc : ℝ := K + ∑ i, (Lb i : ℝ) + Lg
  have hS : 0 ≤ ∑ i, (Lb i : ℝ) := Finset.sum_nonneg fun i _ => (Lb i).coe_nonneg
  have hKc : K ≤ Kc := by have := Lg.coe_nonneg; simp only [Kc]; linarith
  have hLbKc : ∀ i, (Lb i : ℝ) ≤ Kc := fun i => by
    have := Finset.single_le_sum (f := fun i => (Lb i : ℝ))
      (fun j _ => (Lb j).coe_nonneg) (Finset.mem_univ i)
    have := Lg.coe_nonneg
    simp only [Kc]; linarith
  have hLgKc : (Lg : ℝ) ≤ Kc := by simp only [Kc]; linarith
  have hμ : ∀ {P : ℝ × (Fin d → ℝ) → Prop}, (∀ z ∈ Q, P z) →
      ∀ᵐ z ∂(volume.restrict Q), P z := fun h => ae_restrict_of_forall_mem hQ.measurableSet h
  intro un utn uxn uxxn u ut ux uxx hn hu hlim hB
  refine isW01pZero_obliqueOpB_of_tendsto hp1 hQ (K := Kc)
    (βx := fun i k z => lineDeriv ℝ (βe i) z (eX k)) (γx := fun k z => lineDeriv ℝ γe z (eX k))
    (fun i => (hβe i).aestronglyMeasurable.congr (hμ fun z hz => (hβQ i z hz).symm))
    (hγe.aestronglyMeasurable.congr (hμ fun z hz => (hγQ z hz).symm))
    (fun i k => aestronglyMeasurable_lineDeriv (hβe i) _)
    (fun k => aestronglyMeasurable_lineDeriv hγe _)
    (fun i => hμ fun z hz => (hβ_bdd i z (hQbot z hz)).trans hKc)
    (hμ fun z hz => (hγ_bdd z (hQbot z hz)).trans hKc)
    (fun i k => Eventually.of_forall fun z => by
      have := norm_lineDeriv_le_of_lipschitz_line (hβL i k) z
      rw [Real.norm_eq_abs] at this
      exact this.trans (hLbKc i))
    (fun k => Eventually.of_forall fun z => by
      have := norm_lineDeriv_le_of_lipschitz_line (hγL k) z
      rw [Real.norm_eq_abs] at this
      exact this.trans hLgKc)
    (fun v vt vx vxx hv k φ hφ hφs hφQ =>
      integral_obliqueOpDB_mul_eq_neg hp1 hQ hβe hγe hβL hγL hβQ hγQ hv k hφ hφs hφQ)
    un utn uxn uxxn u ut ux uxx hn hu hlim hB

end ReactionDiffusionLib.ParabolicOblique.Assembly

end
