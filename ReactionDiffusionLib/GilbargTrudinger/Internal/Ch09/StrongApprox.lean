/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Portions copyright (c) 2026 The Tau Ceti contributors
(TauCeti/Analysis/Sobolev/Wkp/Local/Approximation.lean,
TauCeti/Analysis/PDE/MaximumPrinciple/NonDivergence/Sobolev.lean).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.GilbargTrudinger.Internal.Ch09.ClassicalCutoff
public import TauCeti.Analysis.Sobolev.Wkp.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.Matrix.Contraction
import TauCeti.Analysis.Sobolev.Wkp.Local.Approximation

/-!
# Approximation of strong subsolutions with lower-order terms by classical ones

Let `u ∈ W^{2,p}(Ω)`, `p < ∞`, have a continuous representative `ū`, and let
`aⁱʲ ∂ᵢ∂ⱼu + bⁱ ∂ᵢu + c₀ u ≥ f` almost everywhere on `S ⊆ K ⊆ Ω`, `K` compact, with the weak
derivatives and with bounded coefficients. Mollifying `u` gives smooth `w` with `ū - η ≤ w ≤ ū`
on `K` that are classical subsolutions at every point of `S`, with right-hand sides whose negative
parts have `Lᵖ(S)` norm at most `‖f⁻‖_{Lᵖ(S)} + η`. This extends Tau Ceti's
`TauCeti.PDE.exists_contDiff_sub_le_and_le_sum_mul_fderiv_fderiv_of_wkp` (the case `b = c₀ = 0`):
the mollifications also approximate the weak gradient. No measurability of the coefficients is
needed.

## Main statements

* `ReactionDiffusionLib.GilbargTrudinger.exists_contDiff_approx_wkp_two`
* `ReactionDiffusionLib.GilbargTrudinger.exists_contDiff_sub_le_and_le_lot_of_wkp`
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ENNReal Gradient Topology RealInnerProductSpace

namespace ReactionDiffusionLib.GilbargTrudinger

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- **Smooth approximation of a `W^{2,p}` function on a compact set** (Tau Ceti's
`TauCeti.Wkp.exists_contDiff_abs_sub_le_and_eLpNorm_fderiv_gradient_sub_le`, with the gradient).
For every `η > 0` there is a smooth `v` with `|v - ū| ≤ η` on `K` whose Hessian and gradient are
within `η` of the weak ones in `Lᵖ(K)`. -/
theorem exists_contDiff_approx_wkp_two {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {Ω : Opens (EuclideanSpace ℝ ι)} (u : Wkp volume Ω p 2) {ū : EuclideanSpace ℝ ι → ℝ}
    (hcont : ContinuousOn ū Ω)
    (hū : (Wkp.value 2 u : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume.restrict Ω] ū)
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) {η : ℝ} (hη : 0 < η) :
    ∃ v : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ (⊤ : ℕ∞) v ∧ (∀ y ∈ K, |v y - ū y| ≤ η) ∧
      eLpNorm (fun y ↦ fderiv ℝ (∇ v) y - Wkp.iteratedGradient 1 u y) p
        (volume.restrict K) ≤ ENNReal.ofReal η ∧
      eLpNorm (fun y ↦ ∇ v y - Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) y) p
        (volume.restrict K) ≤ ENNReal.ofReal η := by
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open Ω.isOpen hKΩ
  obtain ⟨ρ, hρ, hucont⟩ := Metric.uniformContinuousOn_iff.1
    ((hK.cthickening (r := δ)).uniformContinuousOn_of_continuous (hcont.mono hδΩ)) η hη
  set r : ℕ → ℝ := fun j => min δ ρ / ((j : ℝ) + 2)
  have hr (j : ℕ) : 0 < r j := by have := lt_min hδ hρ; positivity
  have hrlt (j : ℕ) : r j < min δ ρ :=
    div_lt_self (lt_min hδ hρ) (by linarith [Nat.cast_nonneg (α := ℝ) j])
  let phi : ℕ → ContDiffBump (0 : EuclideanSpace ℝ ι) := fun j => ⟨r j / 2, r j,
    half_pos (hr j), half_lt_self (hr j)⟩
  have hphi : Tendsto (fun j => (phi j).rOut) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := min δ ρ)).div_atTop
      (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hball (j : ℕ) {y : EuclideanSpace ℝ ι} (hy : y ∈ K) {z : EuclideanSpace ℝ ι}
      (hz : z ∈ Metric.ball y (δ - r j)) : Metric.closedBall z (phi j).rOut ⊆ Ω := by
    refine Subset.trans ?_ ((Metric.closedBall_subset_cthickening hy δ).trans hδΩ)
    refine Metric.closedBall_subset_closedBall' ?_
    have hzy := Metric.mem_ball.1 hz
    have hrj : (phi j).rOut = r j := rfl
    rw [hrj]
    linarith
  have hrδ (j : ℕ) : 0 < δ - r j := sub_pos.2 ((hrlt j).trans_le (min_le_left _ _))
  obtain ⟨j, hj, hj'⟩ := (((Wkp.tendsto_eLpNorm_smoothField_sub hp hphi
    (Wkp.iteratedGradient 1 u)).eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hη))).and
    ((Wkp.tendsto_eLpNorm_smoothField_sub hp hphi
      (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u))).eventually
        (ge_mem_nhds (ENNReal.ofReal_pos.2 hη)))).exists
  refine ⟨Wkp.smoothField (phi j) (Wkp.value 2 u), Wkp.contDiff_smoothField _ _,
    fun y hy => ?_, ?_, ?_⟩
  · rw [← Real.dist_eq]
    refine Wkp.dist_smoothField_le (phi j) hū
      (Metric.ball_subset_closedBall.trans (hball j hy (Metric.mem_ball_self (hrδ j))))
      fun z hz => (hucont z ?_ y (Metric.self_subset_cthickening K hy) ?_).le
    · exact Metric.mem_cthickening_of_dist_le z y δ K hy
        ((Metric.mem_ball.1 hz).le.trans ((hrlt j).le.trans (min_le_left _ _)))
    · exact (Metric.mem_ball.1 hz).trans ((hrlt j).trans_le (min_le_right _ _))
  · refine le_trans (le_of_eq (eLpNorm_congr_ae ?_))
      ((eLpNorm_mono_measure _ (Measure.restrict_mono hKΩ le_rfl)).trans hj)
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    rw [Pi.sub_apply, Wkp.fderiv_gradient_smoothField_value u (phi j)
      (hball j hy (Metric.mem_ball_self (hrδ j)))]
  · refine le_trans (le_of_eq (eLpNorm_congr_ae ?_))
      ((eLpNorm_mono_measure _ (Measure.restrict_mono hKΩ le_rfl)).trans hj')
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    rw [Pi.sub_apply, Wkp.value_succ, Wkp.gradient_smoothField (Wkp.lowerOrder 1 u) (phi j) y
      (hball j hy (Metric.mem_ball_self (hrδ j)))]

/-- The principal parts of a `C²` function `v` and of a second-order field `T` differ by at most
`N ‖D²v - T‖`, where `N = n² max Λ 0 + 1` and `Λ` bounds the coefficient entries (Tau Ceti). -/
theorem abs_sum_mul_fderiv_fderiv_sub_le_lot {v : EuclideanSpace ℝ ι → ℝ}
    {x : EuclideanSpace ℝ ι} (hv : ContDiffAt ℝ 2 v x) {A : Matrix ι ι ℝ} {Λ : ℝ}
    (hA : ∀ i j, |A i j| ≤ Λ) (T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    |∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ v) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
      ∑ i, ∑ j, A i j * T (EuclideanSpace.single j 1) i| ≤
      ((Fintype.card ι : ℝ) ^ 2 * max Λ 0 + 1) * ‖fderiv ℝ (∇ v) x - T‖ := by
  have h : ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ v) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
      ∑ i, ∑ j, A i j * T (EuclideanSpace.single j 1) i =
      ∑ i, ∑ j, A i j * (fderiv ℝ (∇ v) x - T) (EuclideanSpace.single j 1) i := by
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fderiv_gradient, ← hessianOperator_single_apply hv]
    simp
  rw [h]
  refine (Matrix.abs_sum_sum_mul_apply_single_le _ _).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  calc ∑ i, ∑ j, |A i j| ≤ ∑ _i : ι, ∑ _j : ι, max Λ 0 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (hA i j).trans (le_max_left _ _)
    _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        nlinarith [le_max_right Λ 0]

/-- A partial derivative is a coordinate of the gradient. -/
theorem fderiv_apply_single_eq_gradient (v : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι)
    (i : ι) : fderiv ℝ v x (EuclideanSpace.single i 1) = (∇ v x) i := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right]
  simp

omit [DecidableEq ι] in
/-- The drift `∑ᵢ bⁱ Dᵢ` of two gradient fields differs by at most `‖b‖ ‖D₁ - D₂‖`. -/
theorem abs_sum_mul_sub_le (b D₁ D₂ : EuclideanSpace ℝ ι) :
    |∑ i, b i * D₁ i - ∑ i, b i * D₂ i| ≤ ‖b‖ * ‖D₁ - D₂‖ := by
  classical
  have h := abs_sum_mul_fderiv_single_le b (innerSL ℝ (D₁ - D₂))
  rw [innerSL_apply_norm] at h
  have e : ∑ i, b i * D₁ i - ∑ i, b i * D₂ i =
      ∑ i, b i * innerSL ℝ (D₁ - D₂) (EuclideanSpace.single i 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [innerSL_apply_apply, EuclideanSpace.inner_single_right]
    simp [mul_sub]
  rw [e]
  exact h

/-- **Approximation of a strong subsolution with lower-order terms.** Let `u ∈ W^{2,p}(Ω)`,
`p < ∞`, have a representative `ū` continuous on `Ω`, let `K ⊆ Ω` be compact and `S ⊆ K`
measurable, and let `aⁱʲ ∂ᵢ∂ⱼu + bⁱ ∂ᵢu + c₀ u ≥ f` almost everywhere on `S` with the weak
derivatives, `|aⁱʲ| ≤ Λ`, `‖b‖ ≤ β`, `|c₀| ≤ γ₀` on `S`. For every `η > 0` there are a smooth
`w` with `ū - η ≤ w ≤ ū` on `K` and `g` with `aⁱʲ ∂ᵢ∂ⱼw + bⁱ ∂ᵢw + c₀ w ≥ g` at every point of
`S` and `‖g⁻‖_{Lᵖ(S)} ≤ ‖f⁻‖_{Lᵖ(S)} + η`. The coefficients need not be measurable. -/
theorem exists_contDiff_sub_le_and_le_lot_of_wkp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {Ω : Opens (EuclideanSpace ℝ ι)} (u : Wkp volume Ω p 2) {ū : EuclideanSpace ℝ ι → ℝ}
    (hcont : ContinuousOn ū Ω)
    (hū : (Wkp.value 2 u : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume.restrict Ω] ū)
    {K S : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hS : MeasurableSet S)
    (hSK : S ⊆ K) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c₀ f : EuclideanSpace ℝ ι → ℝ}
    {Λ β γ₀ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ₀)
    (ha : ∀ x ∈ S, ∀ i j, |a x i j| ≤ Λ) (hb : ∀ x ∈ S, ‖b x‖ ≤ β)
    (hc₀ : ∀ x ∈ S, |c₀ x| ≤ γ₀)
    (hf : ∀ᵐ x ∂volume.restrict S, f x ≤
      ∑ i, ∑ j, a x i j * Wkp.iteratedGradient 1 u x (EuclideanSpace.single j 1) i +
        ∑ i, b x i * Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x i + c₀ x * ū x)
    {η : ℝ} (hη : 0 < η) :
    ∃ w g : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ (⊤ : ℕ∞) w ∧
      (∀ y ∈ K, ū y - η ≤ w y ∧ w y ≤ ū y) ∧
      (∀ x ∈ S, g x ≤ ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ w) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          ∑ i, b x i * fderiv ℝ w x (EuclideanSpace.single i 1) + c₀ x * w x) ∧
      eLpNorm (fun x ↦ (g x)⁻) p (volume.restrict S) ≤
        eLpNorm (fun x ↦ (f x)⁻) p (volume.restrict S) + ENNReal.ofReal η := by
  have hSfin : volume S ≠ ∞ := ((measure_mono hSK).trans_lt hK.measure_lt_top).ne
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hSfin
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  set N : ℝ := (Fintype.card ι : ℝ) ^ 2 * max Λ 0 + 1
  have hN : 0 < N := by positivity
  set one : EuclideanSpace ℝ ι → ℝ := fun _ ↦ 1
  have hone : eLpNorm one p (volume.restrict S) ≠ ∞ := (memLp_const (1 : ℝ)).eLpNorm_ne_top
  set V : ℝ := (eLpNorm one p (volume.restrict S)).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  set T : ℝ := N + β + 2 * γ₀ * V + 1
  have hT : 1 ≤ T := by
    have : 0 ≤ 2 * γ₀ * V := by positivity
    linarith
  set δ := η / (2 * T)
  have hδ : 0 < δ := by positivity
  have hδT : δ * T = η / 2 := by
    simp only [δ]
    field_simp
  have hδη : 2 * δ ≤ η := by nlinarith
  obtain ⟨v, hv, hvK, hvH, hvG⟩ := exists_contDiff_approx_wkp_two hp u hcont hū hK hKΩ hδ
  have hv2 : ContDiff ℝ 2 v := contDiff_infty.1 hv 2
  set w : EuclideanSpace ℝ ι → ℝ := fun y ↦ v y - δ
  have hw1 : fderiv ℝ w = fderiv ℝ v := funext fun y ↦ fderiv_sub_const _
  have hw2 : fderiv ℝ (fderiv ℝ w) = fderiv ℝ (fderiv ℝ v) := by rw [hw1]
  set D2 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    fun x ↦ fderiv ℝ (∇ v) x - Wkp.iteratedGradient 1 u x
  set D1 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun x ↦ ∇ v x - Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x
  set e : EuclideanSpace ℝ ι → ℝ :=
    (N • fun x ↦ ‖D2 x‖) + (β • fun x ↦ ‖D1 x‖) + (2 * γ₀ * δ) • one
  have hex (x : EuclideanSpace ℝ ι) : e x = N * ‖D2 x‖ + β * ‖D1 x‖ + 2 * γ₀ * δ := by
    simp [e, one]
  have he0 (x : EuclideanSpace ℝ ι) : 0 ≤ e x := by rw [hex]; positivity
  set L : EuclideanSpace ℝ ι → ℝ := fun x ↦ ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ w) x
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      ∑ i, b x i * fderiv ℝ w x (EuclideanSpace.single i 1) + c₀ x * w x
  set h : EuclideanSpace ℝ ι → ℝ := fun x ↦ -(f x)⁻ - e x
  -- Off a null set of `S`, the operator applied to `w` is at least `-f⁻ - e`.
  have hL : ∀ᵐ x ∂volume.restrict S, h x ≤ L x := by
    filter_upwards [hf, ae_restrict_mem hS] with x hfx hxS
    have h2 := (abs_sub_le_iff.1 (abs_sum_mul_fderiv_fderiv_sub_le_lot (hv2.contDiffAt (x := x))
      (ha x hxS) (Wkp.iteratedGradient 1 u x))).2
    have h1 : ∑ i, b x i * Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x i -
        ∑ i, b x i * fderiv ℝ w x (EuclideanSpace.single i 1) ≤ β * ‖D1 x‖ := by
      simp only [hw1, fderiv_apply_single_eq_gradient]
      calc _ ≤ |∑ i, b x i * (∇ v x) i -
            ∑ i, b x i * Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x i| := by
            rw [abs_sub_comm]
            exact le_abs_self _
        _ ≤ ‖b x‖ * ‖D1 x‖ := abs_sum_mul_sub_le _ _ _
        _ ≤ β * ‖D1 x‖ := mul_le_mul_of_nonneg_right (hb x hxS) (norm_nonneg _)
    have h0 : c₀ x * ū x - c₀ x * w x ≤ 2 * γ₀ * δ := by
      have hvx := hvK x (hSK hxS)
      have e1 : c₀ x * ū x - c₀ x * w x = c₀ x * (ū x - v x + δ) := by
        simp only [w]
        ring
      have e2 : |ū x - v x + δ| ≤ 2 * δ := by
        rw [abs_sub_comm] at hvx
        calc |ū x - v x + δ| ≤ |ū x - v x| + |δ| := abs_add_le _ _
          _ ≤ δ + δ := by rw [abs_of_pos hδ]; gcongr
          _ = 2 * δ := by ring
      rw [e1]
      calc c₀ x * (ū x - v x + δ) ≤ |c₀ x * (ū x - v x + δ)| := le_abs_self _
        _ = |c₀ x| * |ū x - v x + δ| := abs_mul _ _
        _ ≤ γ₀ * (2 * δ) := mul_le_mul (hc₀ x hxS) e2 (abs_nonneg _) hγ
        _ = 2 * γ₀ * δ := by ring
    simp only [h, L, hex, hw2]
    linarith [posPart_sub_negPart (f x), posPart_nonneg (f x)]
  have hgh : (fun x ↦ min (L x) (h x)) =ᵐ[volume.restrict S] h := by
    filter_upwards [hL] with x hx
    exact min_eq_right hx
  refine ⟨w, fun x ↦ min (L x) (h x), hv.sub contDiff_const, fun y hy ↦ ?_,
    fun x _ ↦ min_le_left _ _, ?_⟩
  · have h1 := abs_le.1 (hvK y hy)
    constructor <;> simp only [w] <;> linarith [h1.1, h1.2]
  -- Almost everywhere on `S`, the negative part of the right-hand side is `f⁻ + e`.
  have hae : (fun x ↦ (min (L x) (h x))⁻) =ᵐ[volume.restrict S] (fun x ↦ (f x)⁻) + e := by
    filter_upwards [hgh] with x hx
    have hx0 : h x ≤ 0 := by
      simp only [h]
      linarith [negPart_nonneg (f x), he0 x]
    rw [hx, negPart_eq_neg.2 hx0]
    simp only [h, Pi.add_apply]
    ring
  have hD2m : AEStronglyMeasurable D2 (volume.restrict S) :=
    (measurable_fderiv ℝ (∇ v)).aestronglyMeasurable.sub ((Lp.aestronglyMeasurable _).mono_measure
      (Measure.restrict_mono (hSK.trans hKΩ) le_rfl))
  have hD1m : AEStronglyMeasurable D1 (volume.restrict S) :=
    (measurable_gradient v).aestronglyMeasurable.sub ((Lp.aestronglyMeasurable _).mono_measure
      (Measure.restrict_mono (hSK.trans hKΩ) le_rfl))
  have hD2 : eLpNorm (fun x ↦ ‖D2 x‖) p (volume.restrict S) ≤ ENNReal.ofReal δ := by
    rw [eLpNorm_norm _ hD2m]
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono hSK le_rfl)).trans hvH
  have hD1 : eLpNorm (fun x ↦ ‖D1 x‖) p (volume.restrict S) ≤ ENNReal.ofReal δ := by
    rw [eLpNorm_norm _ hD1m]
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono hSK le_rfl)).trans hvG
  have hγδ : 0 ≤ 2 * γ₀ * δ := by positivity
  have hE : eLpNorm e p (volume.restrict S) ≤ ENNReal.ofReal (η / 2) := by
    calc eLpNorm e p (volume.restrict S)
        ≤ eLpNorm (N • fun x ↦ ‖D2 x‖) p (volume.restrict S) +
            eLpNorm (β • fun x ↦ ‖D1 x‖) p (volume.restrict S) +
            eLpNorm ((2 * γ₀ * δ) • one) p (volume.restrict S) :=
          (eLpNorm_add_le hp1).trans (add_le_add (eLpNorm_add_le hp1) le_rfl)
      _ = ENNReal.ofReal N * eLpNorm (fun x ↦ ‖D2 x‖) p (volume.restrict S) +
            ENNReal.ofReal β * eLpNorm (fun x ↦ ‖D1 x‖) p (volume.restrict S) +
            ENNReal.ofReal (2 * γ₀ * δ) * ENNReal.ofReal V := by
          rw [eLpNorm_const_smul, eLpNorm_const_smul, eLpNorm_const_smul,
            Real.eNorm_of_nonneg hN.le, Real.eNorm_of_nonneg hβ, Real.eNorm_of_nonneg hγδ,
            ENNReal.ofReal_toReal hone]
      _ ≤ ENNReal.ofReal N * ENNReal.ofReal δ + ENNReal.ofReal β * ENNReal.ofReal δ +
            ENNReal.ofReal (2 * γ₀ * δ) * ENNReal.ofReal V := by gcongr
      _ = ENNReal.ofReal (N * δ + β * δ + 2 * γ₀ * δ * V) := by
          rw [← ENNReal.ofReal_mul hN.le, ← ENNReal.ofReal_mul hβ, ← ENNReal.ofReal_mul hγδ,
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal (η / 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have e3 : N * δ + β * δ + 2 * γ₀ * δ * V = δ * T - δ := by
            simp only [T]
            ring
          linarith
  calc eLpNorm (fun x ↦ (min (L x) (h x))⁻) p (volume.restrict S)
      = eLpNorm ((fun x ↦ (f x)⁻) + e) p (volume.restrict S) := eLpNorm_congr_ae hae
    _ ≤ eLpNorm (fun x ↦ (f x)⁻) p (volume.restrict S) + eLpNorm e p (volume.restrict S) :=
        eLpNorm_add_le hp1
    _ ≤ _ := by
        gcongr
        exact hE.trans (ENNReal.ofReal_le_ofReal (by linarith))

end ReactionDiffusionLib.GilbargTrudinger
