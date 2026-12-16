/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Portions copyright (c) 2026 The Tau Ceti contributors
(TauCeti/Analysis/Sobolev/WeakDeriv/MeasurePreserving.lean).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# A directional weak chain rule under a `C¹` change of variables (internal)

Let `G` be `C¹`, injective and with invertible derivative on an open set `U` of a
finite-dimensional real normed space, mapping `U` into an open set `V`. Suppose `g` has weak
derivatives `g' j` on `V` only in finitely many directions `b j`, and that in a direction `w` the
derivative of `G` stays in their span, `DG(y) w = ∑ⱼ cⱼ(y) bⱼ` with continuous coefficients. Then
`g ∘ G` has the weak derivative `∑ⱼ cⱼ(y) g'ⱼ(G y)` in the direction `w` on `U`
(`hasWeakLineDerivOn_comp_of_fderiv_apply_eq_sum`).

The full weak Fréchet derivative of `g` is not needed. This is what a change of the space
variables `(x, t) ↦ (Ψ x, t)` requires for the spatial derivatives of a function of the class
`W^{2,1}_p`, which has no mixed derivative `D_t D_x`. The proof follows the measure-preserving
chain rule of Tau Ceti (`TauCeti.HasWeakFDerivOn.comp_measurePreserving`): on a relatively compact
`W ⊆ U`, mollify the zero extension of `g` from a thickening of `G (closure W)`; the classical
chain rule holds for the mollifications, and the change of variables formula with a lower bound
of the Jacobian on `closure W` passes the `L¹` convergence to the compositions.

## References

* See also L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010.
* See also R. A. Adams, J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Academic Press, 2003.
-/

@[expose] public section
noncomputable section

namespace ReactionDiffusionLib.ParabolicEmbedding.Bounded

open MeasureTheory Set Filter TopologicalSpace Metric TauCeti ContinuousLinearMap
open scoped ENNReal NNReal Topology Convolution ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- `L¹` bound for a precomposition on a set with a Jacobian lower bound. -/
theorem setLIntegral_enorm_comp_le {U W : Set E} {G : E → E} (hU : IsOpen U)
    (hG : DifferentiableOn ℝ G U) (hinj : InjOn G U) (hWU : W ⊆ U) (hW : MeasurableSet W)
    {c : ℝ} (hc : 0 < c) (hdet : ∀ x ∈ W, c ≤ |(fderiv ℝ G x).det|) {h : E → F}
    (hh : AEStronglyMeasurable h μ)
    (hhG : AEStronglyMeasurable (fun y => h (G y)) (μ.restrict W)) :
    ∫⁻ y in W, ‖h (G y)‖ₑ ∂μ ≤ (ENNReal.ofReal c)⁻¹ * ∫⁻ x, ‖h x‖ₑ ∂μ := by
  have key := eLpNorm_comp_restrict_le (μ := μ) (p := 1) hU hG (hinj.mono hWU) hWU hW hc hdet h
  rw [eLpNorm_one_eq_lintegral_eNorm hhG, eLpNorm_one_eq_lintegral_eNorm hh.restrict] at key
  norm_num at key
  exact key.trans (by gcongr; exact Measure.restrict_le_self)

/-- **Directional weak chain rule.** If `g` has weak derivatives `g' j` in the directions `b j` on
`V`, and `G` is a `C¹` change of variables on `U` with `DG(y) w = ∑ⱼ cⱼ(y) bⱼ`, then `g ∘ G` has
weak derivative `∑ⱼ cⱼ(y) g'ⱼ(G y)` in the direction `w` on `U`. -/
theorem hasWeakLineDerivOn_comp_of_fderiv_apply_eq_sum {ι : Type*} [Fintype ι]
    {U V : Opens E} {G : E → E} (hG : ContDiffOn ℝ 1 G U) (hinj : InjOn G U)
    (hdet : ∀ x ∈ (U : Set E), (fderiv ℝ G x).det ≠ 0) (hmaps : MapsTo G U V)
    {g : E → F} {g' : ι → E → F} {b : ι → E} (hgl : LocallyIntegrableOn g V μ)
    (hg : ∀ j, HasWeakLineDerivOn μ V g (g' j) (b j))
    {w : E} {c : ι → E → ℝ} (hc : ∀ j, ContinuousOn (c j) U)
    (hw : ∀ y ∈ (U : Set E), fderiv ℝ G y w = ∑ j, c j y • b j) :
    HasWeakLineDerivOn μ U (fun y => g (G y)) (fun y => ∑ j, c j y • g' j (G y)) w := by
  rw [hasWeakLineDerivOn_iff_forall_isCompact_closure]
  intro W hWc hWU
  have hWU' : (W : Set E) ⊆ U := subset_closure.trans hWU
  have hGc : ContinuousOn G U := hG.continuousOn
  have hGd : DifferentiableOn ℝ G U := hG.differentiableOn one_ne_zero
  set K := G '' closure (W : Set E)
  have hK : IsCompact K := hWc.image_of_continuousOn (hGc.mono hWU)
  have hKV : K ⊆ V := image_subset_iff.2 fun x hx => hmaps (hWU hx)
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_cthickening_subset_open V.isOpen hKV
  set O : Set E := thickening δ K
  have hOo : IsOpen O := isOpen_thickening
  have hOV : O ⊆ V := (thickening_subset_cthickening δ K).trans hδV
  have hKO : K ⊆ O := self_subset_thickening hδ K
  have hWK : ∀ y ∈ (W : Set E), G y ∈ K := fun y hy => mem_image_of_mem G (subset_closure hy)
  have hIO {f : E → F} (hf : LocallyIntegrableOn f V μ) : MemLp (O.indicator f) 1 μ := by
    rw [memLp_one_iff_integrable, integrable_indicator_iff hOo.measurableSet]
    exact (hf.integrableOn_compact_subset hδV hK.cthickening).mono_set
      (thickening_subset_cthickening δ K)
  set O' : Opens E := ⟨O, hOo⟩
  have hgO : ∀ j, HasWeakLineDerivOn μ O' (O.indicator g) (O.indicator (g' j)) (b j) :=
    fun j => ((hg j).mono (show O' ≤ V from hOV)).indicator
  have hg'l : ∀ j, LocallyIntegrableOn (g' j) V μ := fun j => (hg j).locallyIntegrableOn_deriv
  let φ : ℕ → ContDiffBump (0 : E) := fun k =>
    ⟨δ / (k + 2) / 2, δ / (k + 2), by positivity, half_lt_self (by positivity)⟩
  have hφδ : ∀ k, (φ k).rOut < δ := fun k =>
    div_lt_self hδ (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
  have hφ : Tendsto (fun k => (φ k).rOut) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let f : ℕ → E → F := fun k => O.indicator g ⋆[(lsmul ℝ ℝ).flip, μ] (φ k).normed μ
  let f' : ι → ℕ → E → F := fun j k =>
    O.indicator (g' j) ⋆[(lsmul ℝ ℝ).flip, μ] (φ k).normed μ
  have hloc : LocallyIntegrable (O.indicator g) μ := (hIO hgl).locallyIntegrable le_rfl
  have hloc' : ∀ j, LocallyIntegrable (O.indicator (g' j)) μ := fun j =>
    (hIO (hg'l j)).locallyIntegrable le_rfl
  have hfd : ∀ k, Differentiable ℝ (f k) := fun k =>
    ((φ k).hasCompactSupport_normed.contDiff_convolution_right _ hloc
      ((φ k).contDiff_normed (n := 1))).differentiable one_ne_zero
  have hf'c : ∀ j k, Continuous (f' j k) := fun j k =>
    (φ k).hasCompactSupport_normed.continuous_convolution_right _ (hloc' j)
      (φ k).continuous_normed
  have hsupp : ∀ k, ∀ y ∈ (W : Set E), ∀ z ∈ tsupport ((φ k).normed μ), G y - z ∈ O' := by
    intro k y hy z hz
    rw [(φ k).tsupport_normed_eq, mem_closedBall, dist_zero_right] at hz
    refine mem_thickening_iff.2 ⟨G y, hWK y hy, ?_⟩
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
    exact hz.trans_lt (hφδ k)
  -- the classical chain rule for the mollifications
  have hline : ∀ k, ∀ y ∈ (W : Set E),
      HasLineDerivAt ℝ (fun y => f k (G y)) (∑ j, c j y • f' j k (G y)) y w := by
    intro k y hy
    have hGy : HasFDerivAt G (fderiv ℝ G y) y :=
      ((hGd y (hWU' hy)).differentiableAt (U.isOpen.mem_nhds (hWU' hy))).hasFDerivAt
    have hl : ∀ j, fderiv ℝ (f k) (G y) (b j) = f' j k (G y) := fun j => by
      rw [← (hfd k (G y)).lineDeriv_eq_fderiv]
      exact (hgO j).lineDeriv_convolution_right hloc _ (φ k).contDiff_normed
        (φ k).hasCompactSupport_normed (G y) (hsupp k y hy)
    have hc := ((hfd k (G y)).hasFDerivAt.comp y hGy).hasLineDerivAt w
    rw [ContinuousLinearMap.comp_apply, hw y (hWU' hy), map_sum] at hc
    simp only [map_smul, hl] at hc
    exact hc
  have hweak : ∀ k, HasWeakLineDerivOn μ W (fun y => f k (G y))
      (fun y => ∑ j, c j y • f' j k (G y)) w := fun k =>
    hasWeakLineDerivOn_of_hasLineDerivAt
      (((hfd k).continuous.comp_continuousOn (hGc.mono hWU')).locallyIntegrableOn
        W.isOpen.measurableSet)
      ((continuousOn_finsetSum _ fun j _ => ((hc j).mono hWU').smul
        ((hf'c j k).comp_continuousOn (hGc.mono hWU'))).locallyIntegrableOn
        W.isOpen.measurableSet)
      (hline k)
  -- the Jacobian is bounded below on `closure W`
  obtain ⟨cd, -, hcd, hdetK, -⟩ := exists_det_bounds_of_isCompact U.isOpen hG hWc hWU
    (fun x hx => hdet x (hWU hx))
  have hdetW : ∀ x ∈ (W : Set E), cd ≤ |(fderiv ℝ G x).det| := fun x hx =>
    hdetK x (subset_closure hx)
  have hcomp {h : E → F} (hh : AEStronglyMeasurable h μ)
      (hhG : AEStronglyMeasurable (fun y => h (G y)) (μ.restrict W)) :
      ∫⁻ y in (W : Set E), ‖h (G y)‖ₑ ∂μ ≤ (ENNReal.ofReal cd)⁻¹ * ∫⁻ x, ‖h x‖ₑ ∂μ :=
    setLIntegral_enorm_comp_le U.isOpen hGd hinj hWU' W.isOpen.measurableSet hcd hdetW hh hhG
  have hconv {f₀ : E → F} (hf₀ : LocallyIntegrableOn f₀ V μ) :
      Tendsto (fun k => ∫⁻ y in (W : Set E),
        ‖(O.indicator f₀ ⋆[(lsmul ℝ ℝ).flip, μ] (φ k).normed μ) (G y) - f₀ (G y)‖ₑ ∂μ)
        atTop (𝓝 0) := by
    have ht := tendsto_eLpNorm_normed_convolution_sub ENNReal.one_ne_top hφ (hIO hf₀)
    have hb : ∀ k, ∫⁻ y in (W : Set E),
        ‖(O.indicator f₀ ⋆[(lsmul ℝ ℝ).flip, μ] (φ k).normed μ) (G y) - f₀ (G y)‖ₑ ∂μ ≤
        (ENNReal.ofReal cd)⁻¹ * eLpNorm ((φ k).normed μ ⋆[lsmul ℝ ℝ, μ] O.indicator f₀ -
          O.indicator f₀) 1 μ := by
      intro k
      have hcc : Continuous (O.indicator f₀ ⋆[(lsmul ℝ ℝ).flip, μ] (φ k).normed μ) :=
        (φ k).hasCompactSupport_normed.continuous_convolution_right _
          ((hIO hf₀).locallyIntegrable le_rfl) (φ k).continuous_normed
      have heq : ∀ y ∈ (W : Set E),
          (O.indicator f₀ ⋆[(lsmul ℝ ℝ).flip, μ] (φ k).normed μ) (G y) - f₀ (G y) =
          ((φ k).normed μ ⋆[lsmul ℝ ℝ, μ] O.indicator f₀ - O.indicator f₀) (G y) :=
        fun y hy => by rw [Pi.sub_apply, convolution_flip, indicator_of_mem (hKO (hWK y hy))]
      have hm1 : AEStronglyMeasurable
          ((φ k).normed μ ⋆[lsmul ℝ ℝ, μ] O.indicator f₀ - O.indicator f₀) μ := by
        rw [← convolution_flip]
        exact hcc.aestronglyMeasurable.sub (hIO hf₀).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable
          (fun y => ((φ k).normed μ ⋆[lsmul ℝ ℝ, μ] O.indicator f₀ - O.indicator f₀) (G y))
          (μ.restrict W) := by
        refine AEStronglyMeasurable.congr ?_ ((ae_restrict_iff' W.isOpen.measurableSet).2
          (Eventually.of_forall heq))
        exact ((hcc.comp_continuousOn (hGc.mono hWU')).aestronglyMeasurable
          W.isOpen.measurableSet).sub
          ((hf₀.comp_contDiffOn_diffeo U.isOpen hG hinj hdet hmaps).mono_set
            hWU').aestronglyMeasurable
      rw [eLpNorm_one_eq_lintegral_eNorm hm1]
      exact le_trans (le_of_eq (setLIntegral_congr_fun W.isOpen.measurableSet
        fun y hy => by simp only [heq y hy]))
        (hcomp hm1 hm2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ => zero_le) hb
    simpa using ENNReal.Tendsto.const_mul ht (Or.inr (ENNReal.inv_ne_top.2
      (ENNReal.ofReal_pos.2 hcd).ne'))
  -- coefficient bounds on `closure W`
  have hM : ∀ j, ∃ M : ℝ, ∀ x ∈ closure (W : Set E), ‖c j x‖ ≤ M := fun j =>
    hWc.exists_bound_of_continuousOn ((hc j).mono hWU)
  choose M hM using hM
  have hgGl : LocallyIntegrableOn (fun y => g (G y)) U μ :=
    hgl.comp_contDiffOn_diffeo U.isOpen hG hinj hdet hmaps
  have hg'Gl : ∀ j, LocallyIntegrableOn (fun y => g' j (G y)) U μ := fun j =>
    (hg'l j).comp_contDiffOn_diffeo U.isOpen hG hinj hdet hmaps
  have hDl : LocallyIntegrableOn (fun y => ∑ j, c j y • g' j (G y)) U μ := by
    refine (locallyIntegrableOn_iff U.isOpen.isLocallyClosed).2 fun L hLU hL => ?_
    refine integrable_finsetSum _ fun j _ => ?_
    exact ((hg'Gl j).continuousOn_smul_of_isOpen U.isOpen (hc j)).integrableOn_compact_subset
      hLU hL
  refine hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub (l := atTop)
    (hgGl.mono_set hWU') (hDl.mono_set hWU') hweak (hconv hgl) ?_
  -- the derivatives converge
  have hmeas : ∀ j k, AEMeasurable (fun y => ‖f' j k (G y) - g' j (G y)‖ₑ)
      (μ.restrict (W : Set E)) := fun j k =>
    ((((hf'c j k).comp_continuousOn (hGc.mono hWU')).aestronglyMeasurable
      W.isOpen.measurableSet).sub
      ((hg'Gl j).mono_set hWU').aestronglyMeasurable).eNorm
  have hb : ∀ k, ∫⁻ y in (W : Set E),
      ‖(∑ j, c j y • f' j k (G y)) - ∑ j, c j y • g' j (G y)‖ₑ ∂μ ≤
      ∑ j, ENNReal.ofReal (M j) * ∫⁻ y in (W : Set E), ‖f' j k (G y) - g' j (G y)‖ₑ ∂μ := by
    intro k
    calc ∫⁻ y in (W : Set E), ‖(∑ j, c j y • f' j k (G y)) - ∑ j, c j y • g' j (G y)‖ₑ ∂μ
        ≤ ∫⁻ y in (W : Set E), ∑ j, ENNReal.ofReal (M j) * ‖f' j k (G y) - g' j (G y)‖ₑ ∂μ := by
          refine setLIntegral_mono' W.isOpen.measurableSet fun y hy => ?_
          rw [← Finset.sum_sub_distrib]
          refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [← smul_sub, eNorm_smul]
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hM j y (subset_closure hy))
      _ = ∑ j, ENNReal.ofReal (M j) *
          ∫⁻ y in (W : Set E), ‖f' j k (G y) - g' j (G y)‖ₑ ∂μ := by
          rw [lintegral_finsetSum' _ fun j _ => (hmeas j k).const_mul _]
          exact Finset.sum_congr rfl fun j _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hb
  have := tendsto_finsetSum (Finset.univ : Finset ι) fun j _ =>
    ENNReal.Tendsto.const_mul (hconv (hg'l j)) (Or.inr ENNReal.ofReal_ne_top)
      (a := ENNReal.ofReal (M j))
  simpa using this

end ReactionDiffusionLib.ParabolicEmbedding.Bounded

end

end
