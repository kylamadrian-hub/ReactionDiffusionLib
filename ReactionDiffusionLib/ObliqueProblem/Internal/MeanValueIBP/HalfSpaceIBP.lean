/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Integration by parts in a half-space against a function vanishing on the boundary

Let `H = {x ∈ ℝ^{m+1} : xₙ > 0}`, where `xₙ = x (Fin.last m)`. If `Θ` is a `C¹` function with
compact support that vanishes on the hyperplane `∂H = {xₙ = 0}`, and `z` is `C¹` up to the flat
boundary on the support of `Θ`, then for every direction `b`

`∫_H (Dz · b) Θ = - ∫_H z (DΘ · b)`,

with no boundary term.

## The argument

Extend `zΘ` by zero to the lower half-space. Because `Θ = 0` on `∂H`, the extension `W` is
continuous on the whole space, compactly supported, and differentiable off `∂H` with
derivative `D = 1_H (z DΘ + Θ Dz)`. The key lemma
`integral_eq_zero_of_hasFDerivAt_off_hyperplane` shows `∫ D = 0` for every such `W`: by
Fubini along each coordinate direction, it suffices that the integral of the directional
derivative of `W` along every line vanishes. A line either meets `∂H` in at most one point, so
that the fundamental theorem of calculus with a countable exceptional set applies, or lies in
`∂H`, where `D = 0`. Instead of integrating along the oblique lines `p + s b`, the identity is
proved for the coordinate directions and extended to every `b` by linearity.

## Main declarations

* `integral_eq_zero_of_hasFDerivAt_off_hyperplane`: the derivative of a continuous compactly
  supported function, differentiable off the hyperplane `xₙ = 0`, has integral zero.
* `integral_halfSpace_fderiv_apply_mul_eq_neg`: integration by parts in the half-space
  with no boundary term.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  proof of Theorem 6.26.
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem

open MeasureTheory Set Filter Topology

variable {m : ℕ}

/-- The chart of `ℝ^{m+1}` isolating the `i`-th coordinate. -/
private noncomputable def lineChart (i : Fin (m + 1)) :
    ℝ × (Fin m → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (m + 1)) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm.trans
    (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ))

private theorem lineChart_apply (i : Fin (m + 1)) (z : ℝ × (Fin m → ℝ)) :
    lineChart i z = WithLp.toLp 2 (i.insertNth z.1 z.2) := rfl

private theorem lineChart_eq_add_smul (i : Fin (m + 1)) (y : Fin m → ℝ) (t : ℝ) :
    lineChart i (t, y) = lineChart i (0, y) + t • EuclideanSpace.single i (1 : ℝ) := by
  have hpi : i.insertNth t y = i.insertNth (0 : ℝ) y + t • Pi.single i (1 : ℝ) := by
    funext j
    refine Fin.succAboveCases i ?_ ?_ j <;> simp
  simp [lineChart_apply, hpi]

private theorem measurePreserving_lineChart (i : Fin (m + 1)) :
    MeasurePreserving (lineChart i) (volume.prod volume) volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm
      ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ)))
      (volume : Measure (Fin (m + 1) → ℝ)) := by
    simpa [volume_pi] using
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure ℝ)) i).symm
  exact (PiLp.volume_preserving_toLp (Fin (m + 1))).comp h1

variable {W : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
  {D : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}

/-- One line: the integral of the directional derivative along a full line vanishes. -/
private theorem integral_line_eq_zero (hW : Continuous W) (hWc : HasCompactSupport W)
    (hD : ∀ x, x (Fin.last m) ≠ 0 → HasFDerivAt W (D x) x)
    (hD0 : ∀ x, x (Fin.last m) = 0 → D x = 0) (p e : EuclideanSpace ℝ (Fin (m + 1)))
    (hi : Integrable fun t : ℝ => D (p + t • e) e) :
    ∫ t : ℝ, D (p + t • e) e = 0 := by
  by_cases he : e = 0
  · simp [he]
  by_cases hpe : e (Fin.last m) = 0 ∧ p (Fin.last m) = 0
  · have : ∀ t : ℝ, D (p + t • e) e = 0 := fun t => by
      rw [hD0 _ (by simp [hpe.1, hpe.2])]
      rfl
    simp [this]
  -- The set of parameters at which the line meets the hyperplane is countable.
  set s : Set ℝ := {t | (p + t • e) (Fin.last m) = 0} with hs_def
  have hs : s.Countable := by
    by_cases hen : e (Fin.last m) = 0
    · have hpn : p (Fin.last m) ≠ 0 := fun h => hpe ⟨hen, h⟩
      have : s = ∅ := by
        ext t
        simp [hs_def, hen, hpn]
      rw [this]
      exact countable_empty
    · refine Subsingleton.countable fun t₁ h₁ t₂ h₂ => ?_
      simp only [hs_def, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h₁ h₂
      exact mul_right_cancel₀ hen (by linarith)
  -- The restriction of `W` to the line vanishes for large parameters.
  obtain ⟨R₀, hR₀⟩ := hWc.isCompact.isBounded.subset_closedBall 0
  have hepos : 0 < ‖e‖ := norm_pos_iff.2 he
  set R : ℝ := (|R₀| + ‖p‖ + 1) / ‖e‖ with hR_def
  have hzero : ∀ t : ℝ, R ≤ |t| → W (p + t • e) = 0 := by
    intro t ht
    refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
    have h1 := mem_closedBall_zero_iff.1 (hR₀ hmem)
    have h2 : |R₀| + ‖p‖ + 1 ≤ |t| * ‖e‖ := by
      rwa [hR_def, div_le_iff₀ hepos] at ht
    have h3 : ‖t • e‖ ≤ ‖p + t • e‖ + ‖p‖ := by
      simpa using norm_sub_le (p + t • e) p
    rw [norm_smul, Real.norm_eq_abs] at h3
    linarith [le_abs_self R₀]
  have hderiv : ∀ t : ℝ, HasDerivAt (fun t : ℝ => p + t • e) e t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const e).const_add p
  have hint : ∀ T : ℝ, R ≤ T → ∫ t in -T..T, D (p + t • e) e = 0 := by
    intro T hT
    have hR0 : 0 ≤ R := by positivity
    have hc : Continuous fun t : ℝ => W (p + t • e) :=
      hW.comp (continuous_const.add (continuous_id.smul continuous_const))
    rw [integral_eq_of_hasDerivAt_off_countable_of_le (fun t => W (p + t • e)) _
      (by linarith) hs hc.continuousOn
      (fun t ht => (hD _ ht.2).comp_hasDerivAt t (hderiv t)) hi.intervalIntegrable]
    rw [hzero T (by rw [abs_of_nonneg (by linarith)]; exact hT),
      hzero (-T) (by rw [abs_neg, abs_of_nonneg (by linarith)]; exact hT), sub_zero]
  have hlim := intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop R] with T hT
  exact (hint T hT).symm

/-- Fubini along the `i`-th coordinate direction. -/
private theorem integral_apply_single_eq_zero (hW : Continuous W) (hWc : HasCompactSupport W)
    (hD : ∀ x, x (Fin.last m) ≠ 0 → HasFDerivAt W (D x) x)
    (hD0 : ∀ x, x (Fin.last m) = 0 → D x = 0) (hDi : Integrable D) (i : Fin (m + 1)) :
    ∫ x, D x (EuclideanSpace.single i 1) = 0 := by
  set F : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x => D x (EuclideanSpace.single i 1)
  have hF : Integrable F := hDi.apply_continuousLinearMap _
  have hmp := measurePreserving_lineChart (m := m) i
  have hFc : Integrable (F ∘ lineChart i) (volume.prod volume) :=
    (hmp.integrable_comp_emb (lineChart i).measurableEmbedding).2 hF
  change ∫ x, F x = 0
  rw [← hmp.integral_comp' F, integral_prod_symm (fun z => F (lineChart i z)) hFc]
  refine (integral_congr_ae ?_).trans (integral_zero _ ℝ)
  filter_upwards [hFc.prod_left_ae] with y hy
  have heq : (fun t : ℝ => F (lineChart i (t, y))) = fun t : ℝ =>
      D (lineChart i (0, y) + t • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i 1) :=
    funext fun t => by simp only [F]; rw [lineChart_eq_add_smul i y t]
  change Integrable (fun t : ℝ => F (lineChart i (t, y))) at hy
  rw [heq] at hy ⊢
  exact integral_line_eq_zero hW hWc hD hD0 _ _ hy

/-- Let `W` be continuous with compact support and differentiable, with derivative `D x`, at every
point off the hyperplane `xₙ = 0`, and let `D = 0` on the hyperplane. If `D` is integrable, then
`∫ D = 0`. -/
theorem integral_eq_zero_of_hasFDerivAt_off_hyperplane (hW : Continuous W)
    (hWc : HasCompactSupport W) (hD : ∀ x, x (Fin.last m) ≠ 0 → HasFDerivAt W (D x) x)
    (hD0 : ∀ x, x (Fin.last m) = 0 → D x = 0) (hDi : Integrable D) :
    ∫ x, D x = 0 := by
  refine ContinuousLinearMap.coe_injective
    ((EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis.ext fun i => ?_)
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.coe_coe, zero_apply]
  rw [ContinuousLinearMap.integral_apply hDi]
  exact integral_apply_single_eq_zero hW hWc hD hD0 hDi i

section HalfSpace

variable {z Θ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
  {G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
  {U : Set (EuclideanSpace ℝ (Fin (m + 1)))}

private theorem continuous_last :
    Continuous fun x : EuclideanSpace ℝ (Fin (m + 1)) => x (Fin.last m) :=
  (EuclideanSpace.proj (Fin.last m) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).continuous

/-- A function continuous on `{xₙ ≥ 0} ∩ tsupport Θ` and vanishing off `tsupport Θ` is integrable
on the open half-space. -/
private theorem integrableOn_halfSpace {F : Type*} [NormedAddCommGroup F]
    (hΘc : HasCompactSupport Θ) {f : EuclideanSpace ℝ (Fin (m + 1)) → F}
    (hf : ContinuousOn f ({x | 0 ≤ x (Fin.last m)} ∩ tsupport Θ))
    (h0 : ∀ x ∉ tsupport Θ, f x = 0) :
    IntegrableOn f {x | 0 < x (Fin.last m)} := by
  have hK : IsCompact ({x : EuclideanSpace ℝ (Fin (m + 1)) | 0 ≤ x (Fin.last m)} ∩ tsupport Θ) :=
    hΘc.isCompact.inter_left (isClosed_le continuous_const continuous_last)
  refine (hf.integrableOn_compact hK).of_forall_sdiff_eq_zero
    (isOpen_lt continuous_const continuous_last).measurableSet fun x hx => h0 x fun hxΘ => ?_
  exact hx.2 ⟨(show (0 : ℝ) < x (Fin.last m) from hx.1).le, hxΘ⟩

/-- **Integration by parts in a half-space with no boundary term.** Let `H = {xₙ > 0}`. Let `Θ`
be a `C¹` function with compact support contained in an open set `U`, vanishing on the hyperplane
`xₙ = 0`. Let `z` be continuous on `H̄ ∩ U`, differentiable at every point of `H ∩ U` with
derivative `G x`, and let `G` extend continuously to `H̄ ∩ U`. Then for every direction `b`,
`∫_H (Dz · b) Θ = - ∫_H z (DΘ · b)`. -/
theorem integral_halfSpace_fderiv_apply_mul_eq_neg (hU : IsOpen U) (hΘ : ContDiff ℝ 1 Θ)
    (hΘc : HasCompactSupport Θ) (hΘU : tsupport Θ ⊆ U)
    (hΘ0 : ∀ x, x (Fin.last m) = 0 → Θ x = 0)
    (hz : ContinuousOn z ({x | 0 ≤ x (Fin.last m)} ∩ U))
    (hzG : ∀ x ∈ U, 0 < x (Fin.last m) → HasFDerivAt z (G x) x)
    (hG : ContinuousOn G ({x | 0 ≤ x (Fin.last m)} ∩ U)) (b : EuclideanSpace ℝ (Fin (m + 1))) :
    ∫ x in {x | 0 < x (Fin.last m)}, G x b * Θ x =
      -∫ x in {x | 0 < x (Fin.last m)}, z x * fderiv ℝ Θ x b := by
  set H : Set (EuclideanSpace ℝ (Fin (m + 1))) := {x | 0 < x (Fin.last m)} with hH_def
  have hHo : IsOpen H := isOpen_lt continuous_const continuous_last
  have hΘcont : Continuous Θ := hΘ.continuous
  have hΘ' : Continuous (fderiv ℝ Θ) := hΘ.continuous_fderiv one_ne_zero
  have hΘz : ∀ x ∉ tsupport Θ, Θ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hΘz' : ∀ x ∉ tsupport Θ, fderiv ℝ Θ x = 0 := fun x hx => fderiv_of_notMem_tsupport ℝ hx
  have hKU : {x | 0 ≤ x (Fin.last m)} ∩ tsupport Θ ⊆ {x | 0 ≤ x (Fin.last m)} ∩ U :=
    inter_subset_inter_right _ hΘU
  set f : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
    fun x => z x • fderiv ℝ Θ x + Θ x • G x with hf_def
  set W := H.indicator fun x => z x * Θ x with hW_def
  set D := H.indicator f with hD_def
  have hWpos : ∀ y ∈ H, W y = z y * Θ y := fun y hy => indicator_of_mem hy _
  have hWnonpos : ∀ y, y (Fin.last m) ≤ 0 → W y = 0 := fun y hy =>
    indicator_of_notMem (fun h : 0 < y (Fin.last m) => absurd h (not_lt.2 hy)) _
  have hWnn : ∀ y, 0 ≤ y (Fin.last m) → W y = z y * Θ y := by
    intro y hy
    rcases hy.lt_or_eq with hy | hy
    · exact hWpos y hy
    · rw [hWnonpos y hy.ge, hΘ0 y hy.symm, mul_zero]
  have hWout : ∀ x ∉ tsupport Θ, W =ᶠ[𝓝 x] fun _ => 0 := by
    intro x hx
    filter_upwards [(isClosed_tsupport Θ).isOpen_compl.mem_nhds hx] with y hy
    by_cases hyH : y ∈ H
    · rw [hWpos y hyH, hΘz y hy, mul_zero]
    · exact indicator_of_notMem hyH _
  have hneg : ∀ x : EuclideanSpace ℝ (Fin (m + 1)), x (Fin.last m) < 0 →
      W =ᶠ[𝓝 x] fun _ => 0 := by
    intro x hx
    filter_upwards [(isOpen_lt continuous_last continuous_const).mem_nhds hx] with y hy
    exact hWnonpos y (le_of_lt hy)
  have hDout : ∀ x ∉ tsupport Θ, D x = 0 := by
    intro x hx
    by_cases hxH : x ∈ H
    · rw [hD_def, indicator_of_mem hxH, hf_def]
      simp [hΘz x hx, hΘz' x hx]
    · exact indicator_of_notMem hxH _
  -- `W` is continuous.
  have hWc : Continuous W := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hxΘ : x ∉ tsupport Θ
    · exact continuousAt_const.congr (hWout x hxΘ).symm
    have hxU : x ∈ U := hΘU (not_not.1 hxΘ)
    rcases lt_trichotomy (x (Fin.last m)) 0 with hx | hx | hx
    · exact continuousAt_const.congr (hneg x hx).symm
    · rw [← continuousWithinAt_univ, ← union_compl_self {y : EuclideanSpace ℝ (Fin (m + 1)) |
        0 ≤ y (Fin.last m)}]
      refine ContinuousWithinAt.union ?_ ?_
      · have h1 : ContinuousWithinAt (fun y => z y * Θ y)
            ({y | 0 ≤ y (Fin.last m)} ∩ U) x :=
          (hz x ⟨hx.ge, hxU⟩).mul hΘcont.continuousWithinAt
        exact ((continuousWithinAt_inter (hU.mem_nhds hxU)).1 h1).congr
          (fun y hy => hWnn y hy) (hWnn x hx.ge)
      · exact continuousWithinAt_const.congr
          (fun y hy => hWnonpos y (le_of_lt (not_le.1 hy))) (hWnonpos x hx.le)
    · have h1 : ContinuousAt (fun y => z y * Θ y) x :=
        (hzG x hxU hx).continuousAt.mul hΘcont.continuousAt
      exact h1.congr (eventually_of_mem (hHo.mem_nhds hx) fun y hy => (hWpos y hy).symm)
  -- `W` has derivative `D` off the hyperplane.
  have hWD : ∀ x, x (Fin.last m) ≠ 0 → HasFDerivAt W (D x) x := by
    intro x hx
    rcases hx.lt_or_gt with hx | hx
    · rw [show D x = 0 from indicator_of_notMem (fun h : 0 < x (Fin.last m) => by linarith) _]
      exact (hasFDerivAt_const 0 x).congr_of_eventuallyEq (hneg x hx)
    by_cases hxΘ : x ∉ tsupport Θ
    · rw [hDout x hxΘ]
      exact (hasFDerivAt_const 0 x).congr_of_eventuallyEq (hWout x hxΘ)
    have hxU : x ∈ U := hΘU (not_not.1 hxΘ)
    have h1 : HasFDerivAt (fun y => z y * Θ y) (f x) x := by
      have := (hzG x hxU hx).mul ((hΘ.differentiable one_ne_zero x).hasFDerivAt)
      exact this
    rw [show D x = f x from indicator_of_mem (show x ∈ H from hx) _]
    exact h1.congr_of_eventuallyEq
      (eventually_of_mem (hHo.mem_nhds hx) fun y hy => hWpos y hy)
  have hD0 : ∀ x, x (Fin.last m) = 0 → D x = 0 := fun x hx =>
    indicator_of_notMem (fun h : 0 < x (Fin.last m) => by linarith) _
  -- Integrability.
  have hfK : ContinuousOn f ({x | 0 ≤ x (Fin.last m)} ∩ tsupport Θ) :=
    ((hz.mono hKU).smul hΘ'.continuousOn).add (hΘcont.continuousOn.smul (hG.mono hKU))
  have hfH : IntegrableOn f H := integrableOn_halfSpace hΘc hfK fun x hx => by
    simp [hf_def, hΘz x hx, hΘz' x hx]
  have hDi : Integrable D := (integrable_indicator_iff hHo.measurableSet).2 hfH
  have hWcs : HasCompactSupport W := HasCompactSupport.intro hΘc.isCompact fun x hx =>
    (hWout x hx).self_of_nhds
  have hkey := integral_eq_zero_of_hasFDerivAt_off_hyperplane hWc hWcs hWD hD0 hDi
  have h2 := congrArg (fun L => L b) hkey
  simp only [zero_apply] at h2
  rw [ContinuousLinearMap.integral_apply hDi] at h2
  have hDb : (fun x => D x b) = H.indicator fun x => z x * fderiv ℝ Θ x b + G x b * Θ x := by
    funext x
    by_cases hx : x ∈ H
    · simp [hD_def, hx, hf_def, mul_comm]
    · simp [hD_def, hx]
  rw [hDb, integral_indicator hHo.measurableSet] at h2
  have i1 : IntegrableOn (fun x => z x * fderiv ℝ Θ x b) H :=
    integrableOn_halfSpace hΘc ((hz.mono hKU).mul
      ((hΘ'.clm_apply continuous_const).continuousOn)) fun x hx => by simp [hΘz' x hx]
  have i2 : IntegrableOn (fun x => G x b * Θ x) H :=
    integrableOn_halfSpace hΘc
      (((hG.mono hKU).clm_apply continuousOn_const).mul hΘcont.continuousOn)
      fun x hx => by simp [hΘz x hx]
  rw [integral_add i1 i2] at h2
  linarith

end HalfSpace

end ReactionDiffusionLib.ObliqueProblem
