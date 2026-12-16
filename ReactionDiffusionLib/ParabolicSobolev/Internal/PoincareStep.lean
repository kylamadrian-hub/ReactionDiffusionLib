/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Building blocks of the `L¹` Poincaré inequality on parabolic boxes

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Lemma 4.2.2 (p. 99) and Theorem 10.2.5 (Poincaré's inequality). The `L¹` Poincaré inequality on a
box `B = I × Π_i J_i` is obtained one coordinate at a time:

* `norm_sub_le_integral_norm_deriv`: on an interval, `‖g s − g s'‖ ≤ ∫_a^b ‖g'‖` (fundamental
  theorem of calculus), the one-dimensional step;
* `lintegral_prod_enorm_sub_le`: the double oscillation
  `∫∫ ‖v(x,y) − v(x',y')‖ d(μ⊗ν)²` of a function on a product is at most
  `ν(Y) ∫_Y ∫∫ ‖v(x,y) − v(x',y)‖ dμ² dν + μ(X) ∫_X ∫∫ ‖v(x,y) − v(x,y')‖ dν² dμ`, which splits
  the oscillation over a product into oscillations along the factors.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicSobolev

open MeasureTheory Set intervalIntegral
open scoped ENNReal

/-- One-dimensional step: if `g` has derivative `g'` at every point of `[a, b]` and `g'` is
continuous on `[a, b]`, then `‖g s − g s'‖ ≤ ∫_a^b ‖g'‖` for `s, s' ∈ [a, b]`. -/
theorem norm_sub_le_integral_norm_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g g' : ℝ → E} {a b : ℝ}
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t) (hg' : ContinuousOn g' (Icc a b))
    {s s' : ℝ} (hs : s ∈ Icc a b) (hs' : s' ∈ Icc a b) :
    ‖g s - g s'‖ ≤ ∫ t in Icc a b, ‖g' t‖ := by
  have hsub : uIcc s' s ⊆ Icc a b := uIcc_subset_Icc hs' hs
  have hint : IntervalIntegrable g' volume s' s :=
    (hg'.mono hsub).intervalIntegrable
  have hftc : ∫ t in s'..s, g' t = g s - g s' :=
    integral_eq_sub_of_hasDerivAt (fun t ht => hg t (hsub ht)) hint
  rw [← hftc]
  have hnorm : IntegrableOn (fun t => ‖g' t‖) (Icc a b) volume :=
    (hg'.norm).integrableOn_compact isCompact_Icc
  calc ‖∫ t in s'..s, g' t‖ ≤ |∫ t in s'..s, ‖g' t‖| := norm_integral_le_abs_integral_norm
    _ = ∫ t in uIoc s' s, ‖g' t‖ := by
        rw [intervalIntegral.abs_integral_eq_abs_integral_uIoc,
          abs_of_nonneg (setIntegral_nonneg measurableSet_uIoc fun _ _ => norm_nonneg _)]
    _ ≤ ∫ t in Icc a b, ‖g' t‖ :=
        setIntegral_mono_set hnorm (ae_of_all _ fun _ => norm_nonneg _)
          (Filter.Eventually.of_forall fun _ hx => hsub (uIoc_subset_uIcc hx))

/-- One-dimensional double oscillation: `∫∫_{[a,b]²} ‖g s − g s'‖ ≤ (b − a)² ∫_a^b ‖g'‖`. -/
theorem lintegral_lintegral_enorm_sub_le_of_deriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g g' : ℝ → E} {a b : ℝ}
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t) (hg' : ContinuousOn g' (Icc a b)) :
    ∫⁻ s in Icc a b, ∫⁻ s' in Icc a b, ‖g s - g s'‖ₑ ≤
      ENNReal.ofReal (∫ t in Icc a b, ‖g' t‖) * ENNReal.ofReal (b - a) *
        ENNReal.ofReal (b - a) := by
  calc ∫⁻ s in Icc a b, ∫⁻ s' in Icc a b, ‖g s - g s'‖ₑ
      ≤ ∫⁻ _ in Icc a b, ENNReal.ofReal (∫ t in Icc a b, ‖g' t‖) * ENNReal.ofReal (b - a) := by
        refine setLIntegral_mono measurable_const fun s hs => ?_
        calc ∫⁻ s' in Icc a b, ‖g s - g s'‖ₑ
            ≤ ∫⁻ _ in Icc a b, ENNReal.ofReal (∫ t in Icc a b, ‖g' t‖) :=
              setLIntegral_mono measurable_const fun s' hs' => by
                rw [← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal (norm_sub_le_integral_norm_deriv hg hg' hs hs')
          _ = _ := by rw [setLIntegral_const, Real.volume_Icc]
    _ = _ := by rw [setLIntegral_const, Real.volume_Icc]

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  [SFinite μ] [SFinite ν]
variable {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
  [SecondCountableTopology F]

/-- Splitting the double oscillation over a product into oscillations along the two factors:
`∫∫ ‖v p − v q‖ ≤ ν(Y) ∫_Y ∫∫ ‖v(x,y) − v(x',y)‖ dμ dμ dν + μ(X) ∫_X ∫∫ ‖v(x,y) − v(x,y')‖`. -/
theorem lintegral_prod_enorm_sub_le {v : X × Y → F} (hv : Measurable v) :
    ∫⁻ p, ∫⁻ q, ‖v p - v q‖ₑ ∂(μ.prod ν) ∂(μ.prod ν) ≤
      ν univ * ∫⁻ y, ∫⁻ x, ∫⁻ x', ‖v (x, y) - v (x', y)‖ₑ ∂μ ∂μ ∂ν +
        μ univ * ∫⁻ x, ∫⁻ y, ∫⁻ y', ‖v (x, y) - v (x, y')‖ₑ ∂ν ∂ν ∂μ := by
  -- pointwise triangle inequality through `(q.1, p.2)`
  have htri : ∀ p q : X × Y, ‖v p - v q‖ₑ ≤
      ‖v p - v (q.1, p.2)‖ₑ + ‖v (q.1, p.2) - v q‖ₑ := fun p q => by
    rw [show v p - v q = (v p - v (q.1, p.2)) + (v (q.1, p.2) - v q) by abel]
    exact eNorm_add_le _ _
  set G1 : X × Y → ℝ≥0∞ := fun p => ∫⁻ x', ‖v p - v (x', p.2)‖ₑ ∂μ with hG1def
  set G2 : Y → ℝ≥0∞ := fun y => ∫⁻ x', ∫⁻ y', ‖v (x', y) - v (x', y')‖ₑ ∂ν ∂μ with hG2def
  have hG1 : Measurable G1 :=
    (((hv.comp measurable_fst).sub (hv.comp (measurable_snd.prodMk measurable_fst.snd))).eNorm :
      Measurable fun px : (X × Y) × X => ‖v px.1 - v (px.2, px.1.2)‖ₑ).lintegral_prod_right'
  have h4 : Measurable fun yx : Y × X => ∫⁻ y', ‖v (yx.2, yx.1) - v (yx.2, y')‖ₑ ∂ν :=
    (((hv.comp (measurable_fst.snd.prodMk measurable_fst.fst)).sub
      (hv.comp (measurable_fst.snd.prodMk measurable_snd))).eNorm :
      Measurable fun w : (Y × X) × Y => ‖v (w.1.2, w.1.1) - v (w.1.2, w.2)‖ₑ).lintegral_prod_right'
  have hG2 : Measurable G2 := h4.lintegral_prod_right'
  have hT1 : ∀ p : X × Y, ∫⁻ q, ‖v p - v (q.1, p.2)‖ₑ ∂(μ.prod ν) = ν univ * G1 p := by
    intro p
    rw [lintegral_prod _ (by fun_prop :
      Measurable fun q : X × Y => ‖v p - v (q.1, p.2)‖ₑ).aemeasurable]
    simp only [lintegral_const]
    rw [lintegral_mul_const _ (by fun_prop :
      Measurable fun x' : X => ‖v p - v (x', p.2)‖ₑ), mul_comm]
  have hT2 : ∀ p : X × Y, ∫⁻ q, ‖v (q.1, p.2) - v q‖ₑ ∂(μ.prod ν) = G2 p.2 := by
    intro p
    rw [lintegral_prod _ (by fun_prop :
      Measurable fun q : X × Y => ‖v (q.1, p.2) - v q‖ₑ).aemeasurable]
  calc ∫⁻ p, ∫⁻ q, ‖v p - v q‖ₑ ∂(μ.prod ν) ∂(μ.prod ν)
      ≤ ∫⁻ p, (ν univ * G1 p + G2 p.2) ∂(μ.prod ν) := by
        refine lintegral_mono fun p => ?_
        calc ∫⁻ q, ‖v p - v q‖ₑ ∂(μ.prod ν)
            ≤ ∫⁻ q, (‖v p - v (q.1, p.2)‖ₑ + ‖v (q.1, p.2) - v q‖ₑ) ∂(μ.prod ν) :=
              lintegral_mono (htri p)
          _ = ∫⁻ q, ‖v p - v (q.1, p.2)‖ₑ ∂(μ.prod ν) +
                ∫⁻ q, ‖v (q.1, p.2) - v q‖ₑ ∂(μ.prod ν) :=
              lintegral_add_left (by fun_prop) _
          _ = ν univ * G1 p + G2 p.2 := by rw [hT1, hT2]
    _ = ν univ * ∫⁻ p, G1 p ∂(μ.prod ν) + ∫⁻ p, G2 p.2 ∂(μ.prod ν) := by
        rw [lintegral_add_left (hG1.const_mul _), lintegral_const_mul _ hG1]
    _ = _ := by
        congr 1
        · rw [lintegral_prod _ hG1.aemeasurable]
          exact congrArg _ (lintegral_lintegral_swap (f := fun x y => G1 (x, y))
            hG1.aemeasurable)
        · rw [lintegral_prod (fun p : X × Y => G2 p.2) (hG2.comp measurable_snd).aemeasurable]
          simp only [lintegral_const]
          rw [mul_comm]
          exact congrArg _ (lintegral_lintegral_swap
            (f := fun y x' => ∫⁻ y', ‖v (x', y) - v (x', y')‖ₑ ∂ν) h4.aemeasurable)

end ReactionDiffusionLib.ParabolicSobolev

end
