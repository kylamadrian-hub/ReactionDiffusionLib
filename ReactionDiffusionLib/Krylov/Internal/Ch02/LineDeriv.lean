/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Integration by parts along a direction

Infrastructure for Krylov, GSM 96, Chapter 2. The classes `C^2(ℝ^d)` and `C^{1,2}(Ω̄)` of the
definitions of Chapter 2 record their classical derivatives as derivatives along coordinate lines
(`HasDerivAt` of `s ↦ v (z + s • e)`). This file proves that the integral of such a line
derivative of a function supported in a compact subset of an open set vanishes, by difference
quotients, translation invariance of the measure and dominated convergence; and the resulting
integration by parts formula.

## Main statements

* `ReactionDiffusionLib.Krylov.integral_lineDeriv_eq_zero`
* `ReactionDiffusionLib.Krylov.integral_lineDeriv_mul_eq_neg`
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Topology Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A line derivative at the point `z + s • e`, read as the derivative of `r ↦ F (z + r • e)`
at `s`. -/
theorem hasDerivAt_line_of_shift {F : E → ℂ} {c : ℂ} {e z : E} {s : ℝ}
    (h : HasDerivAt (fun r : ℝ => F ((z + s • e) + r • e)) c 0) :
    HasDerivAt (fun r : ℝ => F (z + r • e)) c s := by
  have h1 : HasDerivAt (fun r : ℝ => F ((z + s • e) + r • e)) c (s - s) := by rwa [sub_self]
  convert h1.comp_sub_const s s using 1
  funext r
  simp only [sub_smul]
  congr 1
  abel

/-- A function continuous on an open set `Ω` and vanishing off a compact `K ⊆ Ω` is
continuous. -/
theorem continuous_of_continuousOn_of_eq_zero {X : Type*} [TopologicalSpace X] [T2Space X]
    {Ω K : Set X} (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) {F : X → ℂ} (hFc : ContinuousOn F Ω) (hFK : ∀ z ∉ K, F z = 0) :
    Continuous F := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ Ω
  · exact hFc.continuousAt (hΩ.mem_nhds hz)
  · have : F =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds (fun h => hz (hKΩ h))] with w hw
      exact hFK w hw
    exact continuousAt_const.congr this.symm

variable [MeasurableSpace E] [BorelSpace E] [ProperSpace E]

/-- **The integral of a line derivative vanishes.** If `F` is continuous on an open set `Ω`,
vanishes outside a compact `K ⊆ Ω`, and has the continuous derivative `F'` along the direction
`e` at every point of `Ω`, then `∫_Ω F' = 0`. -/
theorem integral_lineDeriv_eq_zero (μ : Measure E) [μ.IsAddRightInvariant]
    [IsFiniteMeasureOnCompacts μ] {Ω K : Set E} (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) {F F' : E → ℂ} {e : E}
    (hF : ∀ z ∈ Ω, HasDerivAt (fun s : ℝ => F (z + s • e)) (F' z) 0)
    (hFc : ContinuousOn F Ω) (hF'c : ContinuousOn F' Ω) (hFK : ∀ z ∉ K, F z = 0) :
    ∫ z in Ω, F' z ∂μ = 0 := by
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  have hKδ : IsCompact (cthickening δ K) := hK.cthickening
  obtain ⟨M, hM⟩ := hKδ.exists_bound_of_continuousOn (hF'c.mono hδΩ)
  have hFcont := continuous_of_continuousOn_of_eq_zero hΩ hK hKΩ hFc hFK
  have hFint : Integrable F μ :=
    hFcont.integrable_of_hasCompactSupport (HasCompactSupport.intro hK hFK)
  set D : ℝ → E → ℂ := fun h z => h⁻¹ • (F (z + h • e) - F z) with hDdef
  have hD0 : ∀ h, ∫ z, D h z ∂μ = 0 := by
    intro h
    simp only [D]
    rw [integral_smul, integral_sub (hFint.comp_add_right (h • e)) hFint,
      integral_add_right_eq_self (μ := μ) F (h • e), sub_self, smul_zero]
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
  have hout : ∀ z ∉ Ω, ∀ h, 0 < h → h < ε → D h z = 0 := by
    intro z hz h h0 hh
    have hzK : z ∉ K := fun h' => hz (hKΩ h')
    have hzhK : z + h • e ∉ K := by
      intro h'
      exact hz (hδΩ (by simpa using hseg z h h0 hh (Or.inr h') 0 ⟨le_rfl, h0.le⟩))
    simp [D, hFK _ hzK, hFK _ hzhK]
  have hbound : ∀ z : E, ∀ h, 0 < h → h < ε →
      ‖D h z‖ ≤ max M 0 * (cthickening δ K).indicator 1 z := by
    intro z h h0 hh
    by_cases hzK : z ∈ K ∨ z + h • e ∈ K
    · have hzKδ : z ∈ cthickening δ K := by
        simpa using hseg z h h0 hh hzK 0 ⟨le_rfl, h0.le⟩
      rw [indicator_of_mem hzKδ, Pi.one_apply, mul_one]
      have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
        (f := fun s : ℝ => F (z + s • e)) (f' := fun s => F' (z + s • e)) (C := max M 0)
        (a := 0) (b := h) (fun s hs => ?_) (fun s hs => ?_) h ⟨h0.le, le_rfl⟩
      · simp only [zero_smul, add_zero, sub_zero] at hmv
        simp only [D, norm_smul, norm_inv, Real.norm_of_nonneg h0.le]
        rw [inv_mul_le_iff₀ h0]
        linarith
      · refine (hasDerivAt_line_of_shift ?_).hasDerivWithinAt
        exact hF _ (hδΩ (hseg z h h0 hh hzK s hs))
      · exact (hM _ (hseg z h h0 hh hzK s (Ico_subset_Icc_self hs))).trans (le_max_left _ _)
    · simp only [not_or] at hzK
      simp only [D, hFK _ hzK.1, hFK _ hzK.2, sub_self, smul_zero, norm_zero]
      exact mul_nonneg (le_max_right _ _) (indicator_nonneg (fun _ _ => zero_le_one) _)
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h < ε :=
    Ioo_mem_nhdsGT hε
  have hlim : Tendsto (fun h => ∫ z, D h z ∂μ) (𝓝[>] 0) (𝓝 (∫ z, Ω.indicator F' z ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z => max M 0 * (cthickening δ K).indicator 1 z) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun h => Continuous.aestronglyMeasurable ?_
      simp only [D]
      fun_prop
    · filter_upwards [hev] with h hh
      exact Eventually.of_forall fun z => hbound z h hh.1 hh.2
    · exact ((integrable_indicator_iff hK.cthickening.measurableSet).2
        (integrableOn_const hKδ.measure_lt_top.ne)).const_mul _
    · refine Eventually.of_forall fun z => ?_
      by_cases hz : z ∈ Ω
      · rw [indicator_of_mem hz]
        simpa [D] using (hF z hz).tendsto_slope_zero_right
      · rw [indicator_of_notMem hz]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with h hh
        exact (hout z hz h hh.1 hh.2).symm
  simp only [hD0] at hlim
  rw [← integral_indicator hΩ.measurableSet]
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- **Integration by parts along a direction.** Let `g, φ` be continuous on an open set `Ω`
with continuous derivatives `g', φ'` along `e` at every point of `Ω`, and let `g φ`, `g' φ` and
`g φ'` vanish outside a compact `K ⊆ Ω`. Then `∫_Ω g' φ = -∫_Ω g φ'`. -/
theorem integral_lineDeriv_mul_eq_neg (μ : Measure E) [μ.IsAddRightInvariant]
    [IsFiniteMeasureOnCompacts μ] {Ω K : Set E} (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) {g g' φ φ' : E → ℂ} {e : E}
    (hg : ∀ z ∈ Ω, HasDerivAt (fun s : ℝ => g (z + s • e)) (g' z) 0)
    (hφ : ∀ z ∈ Ω, HasDerivAt (fun s : ℝ => φ (z + s • e)) (φ' z) 0)
    (hgc : ContinuousOn g Ω) (hg'c : ContinuousOn g' Ω) (hφc : ContinuousOn φ Ω)
    (hφ'c : ContinuousOn φ' Ω)
    (hsupp : ∀ z ∉ K, g z * φ z = 0 ∧ g' z * φ z = 0 ∧ g z * φ' z = 0) :
    ∫ z in Ω, g' z * φ z ∂μ = -∫ z in Ω, g z * φ' z ∂μ := by
  have hint : ∀ f : E → ℂ, ContinuousOn f Ω → (∀ z ∉ K, f z = 0) → IntegrableOn f Ω μ :=
    fun f hf hfK => ((hf.mono hKΩ).integrableOn_compact hK).of_forall_sdiff_eq_zero
      hΩ.measurableSet fun z hz => hfK z hz.2
  have h0 := integral_lineDeriv_eq_zero μ hΩ hK hKΩ (F := fun z => g z * φ z)
    (F' := fun z => g' z * φ z + g z * φ' z) (e := e)
    (fun z hz => by simpa using (hg z hz).fun_mul (hφ z hz)) (hgc.mul hφc)
    ((hg'c.mul hφc).add (hgc.mul hφ'c)) (fun z hz => (hsupp z hz).1)
  rw [integral_add (hint (fun z => g' z * φ z) (hg'c.mul hφc) fun z hz => (hsupp z hz).2.1)
    (hint (fun z => g z * φ' z) (hgc.mul hφ'c) fun z hz => (hsupp z hz).2.2)] at h0
  exact eq_neg_of_add_eq_zero_left h0

end ReactionDiffusionLib.Krylov

end
