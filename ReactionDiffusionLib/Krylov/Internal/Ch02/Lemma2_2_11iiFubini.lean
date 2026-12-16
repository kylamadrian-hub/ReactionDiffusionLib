/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.FourierX
public import ReactionDiffusionLib.Krylov.Internal.Ch02.Lemma2_2_11Bound
public import ReactionDiffusionLib.Krylov.Internal.Ch02.SliceFourier
import ReactionDiffusionLib.Krylov.Internal.Ch02.Lemma2_2_11Kernel
import ReactionDiffusionLib.Krylov.Internal.Ch02.Lemma2_2_11iiLimit
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral

/-!
# The Fourier transform in `x` of `𝒢_λ F` (Krylov, Remark 2.1.3)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 2, §1, Remark 2.1.3, p. 48, (6):
`𝒢_λ f(t, x) = ∫_0^∞ e^{−λr} ∫_{ℝ^d} f(t + r, x − y) p(t, t + r, y) dy dr`.

For a measurable `F` with `|F(s, x)| ≤ C 1_{|x| ≤ R}`, the function `x ↦ 𝒢_λ F(t, x)` is
integrable and continuous (if the slices of `F` are continuous), and its Fourier transform is
`∫_0^∞ e^{−λr} F̂(t + r, ξ) p̂(t, t + r, ξ) dr` (Fubini and translation invariance; the
convolution theorem in `x`).

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008, Chapter 2, §1, Remark 2.1.3.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.Lemma2211

open MeasureTheory Set Filter Metric
open scoped ENNReal Real

variable {d : ℕ}

/-- The phase is multiplicative: `e^{−2πi (x+y)·ξ} = e^{−2πi x·ξ} e^{−2πi y·ξ}`. -/
private theorem fourierPhase_add (ξ x y : Fin d → ℝ) :
    fourierPhase ξ (x + y) = fourierPhase ξ x * fourierPhase ξ y := by
  simp only [fourierPhase, ← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  push_cast
  ring

/-- The convolution theorem for one slice: `∫ F(x − y) e^{−2πi x·ξ} dx = e^{−2πi y·ξ} F̂(ξ)`. -/
private theorem integral_sub_mul_fourierPhase (g : (Fin d → ℝ) → ℂ) (ξ y : Fin d → ℝ) :
    ∫ x, g (x - y) * fourierPhase ξ x = fourierPhase ξ y * fourierX g ξ := by
  have h := integral_sub_right_eq_self (μ := (volume : Measure (Fin d → ℝ)))
    (fun x => g x * fourierPhase ξ (x + y)) y
  simp only [sub_add_cancel] at h
  rw [h, fourierX, ← integral_const_mul]
  congr 1
  funext x
  rw [fourierPhase_add]
  ring

variable {κ : ℝ} {a : ℝ → Matrix (Fin d) (Fin d) ℝ} {lam : ℝ} {F : ℝ × (Fin d → ℝ) → ℂ}
  {C R : ℝ}

/-- A translated slice of `F` has lower integral at most that of the majorant `C 1_{B_R}`. -/
private theorem lintegral_slice_le
    (hFC : ∀ s x, ‖F (s, x)‖ ≤ C * (closedBall (0 : Fin d → ℝ) R).indicator 1 x) (s : ℝ)
    (y : Fin d → ℝ) :
    ∫⁻ x, ‖F (s, x - y)‖ₑ ≤
      ∫⁻ x, ENNReal.ofReal (C * (closedBall (0 : Fin d → ℝ) R).indicator 1 x) := by
  rw [lintegral_sub_right_eq_self (fun x => ‖F (s, x)‖ₑ) y]
  exact lintegral_mono fun x => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hFC s x)

/-- The majorant `‖F‖ ≤ C 1_{B_R}` gives the uniform bound `‖F z‖ₑ ≤ |C|`. -/
private theorem enorm_le_ofReal_abs
    (hFC : ∀ s x, ‖F (s, x)‖ ≤ C * (closedBall (0 : Fin d → ℝ) R).indicator 1 x)
    (z : ℝ × (Fin d → ℝ)) : ‖F z‖ₑ ≤ ENNReal.ofReal |C| := by
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ((hFC z.1 z.2).trans ?_)
  by_cases hx : z.2 ∈ closedBall (0 : Fin d → ℝ) R
  · simp [indicator_of_mem hx, le_abs_self]
  · simp [indicator_of_notMem hx]

/-- The double integrand of (6) at `(t, x)` is integrable for every `x`. -/
theorem integrable_integrand (hκ : 0 < κ) (ha : IsCh4Coeff κ a) (hlam : 0 < lam)
    (hF : Measurable F)
    (hFC : ∀ s x, ‖F (s, x)‖ ≤ C * (closedBall (0 : Fin d → ℝ) R).indicator 1 x)
    (z : ℝ × (Fin d → ℝ)) :
    Integrable (integrand a lam F z)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (Fin d → ℝ))) := by
  refine ⟨((measurable_integrand ha hκ lam hF).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  simp_rw [eNorm_integrand hlam]
  calc ∫⁻ q, ENNReal.ofReal lam⁻¹ * (kern a lam z.1 q * ‖F (z.1 + q.1, z.2 - q.2)‖ₑ)
        ∂((volume.restrict (Ioi (0 : ℝ))).prod volume)
      ≤ ∫⁻ q, ENNReal.ofReal lam⁻¹ * (kern a lam z.1 q * ENNReal.ofReal |C|)
        ∂((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
        lintegral_mono fun q => by gcongr; exact enorm_le_ofReal_abs hFC _
    _ = ENNReal.ofReal lam⁻¹ * ENNReal.ofReal |C| := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_mul_const' _ _
          ENNReal.ofReal_ne_top, lintegral_kern ha hκ hlam, one_mul]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- The double integrand of (6), as a function of `(x, (r, y))`, is integrable. -/
theorem integrable_integrand_prod (hκ : 0 < κ) (ha : IsCh4Coeff κ a) (hlam : 0 < lam)
    (hF : Measurable F)
    (hFC : ∀ s x, ‖F (s, x)‖ ≤ C * (closedBall (0 : Fin d → ℝ) R).indicator 1 x) (t : ℝ) :
    Integrable (fun w : (Fin d → ℝ) × (ℝ × (Fin d → ℝ)) => integrand a lam F (t, w.1) w.2)
      ((volume : Measure (Fin d → ℝ)).prod
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (Fin d → ℝ)))) := by
  have hm : Measurable fun w : (Fin d → ℝ) × (ℝ × (Fin d → ℝ)) =>
      integrand a lam F (t, w.1) w.2 :=
    (measurable_integrand ha hκ lam hF).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  set B := ∫⁻ x, ENNReal.ofReal (C * (closedBall (0 : Fin d → ℝ) R).indicator 1 x) with hB
  have hBt : B < ⊤ := (integrable_ball_indicator C R).lintegral_lt_top
  rw [lintegral_prod_symm _ hm.eNorm.aemeasurable]
  simp_rw [eNorm_integrand hlam]
  calc ∫⁻ q, (∫⁻ x : Fin d → ℝ,
          ENNReal.ofReal lam⁻¹ * (kern a lam t q * ‖F (t + q.1, x - q.2)‖ₑ))
        ∂((volume.restrict (Ioi (0 : ℝ))).prod volume)
      ≤ ∫⁻ q, ENNReal.ofReal lam⁻¹ * (kern a lam t q * B)
        ∂((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
        refine lintegral_mono fun q => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        rw [lintegral_const_mul' _ _ (by
          unfold kern; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
        gcongr
        exact lintegral_slice_le hFC _ _
    _ = ENNReal.ofReal lam⁻¹ * B := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_mul_const' _ _ hBt.ne,
          lintegral_kern ha hκ hlam, one_mul]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBt

/-- `𝒢_λ F(t, x)` is the integral of the double integrand over the product. -/
theorem greenOp_eq_integral_integrand (hκ : 0 < κ) (ha : IsCh4Coeff κ a) (hlam : 0 < lam)
    (hF : Measurable F)
    (hFC : ∀ s x, ‖F (s, x)‖ ≤ C * (closedBall (0 : Fin d → ℝ) R).indicator 1 x)
    (z : ℝ × (Fin d → ℝ)) :
    greenOp a lam F z = ∫ q, integrand a lam F z q
      ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (Fin d → ℝ))) :=
  greenOp_eq_integral_prod (integrable_integrand hκ ha hlam hF hFC z)

/-- `x ↦ 𝒢_λ F(t, x)` is integrable. -/
theorem integrable_greenOp_slice (hκ : 0 < κ) (ha : IsCh4Coeff κ a) (hlam : 0 < lam)
    (hF : Measurable F)
    (hFC : ∀ s x, ‖F (s, x)‖ ≤ C * (closedBall (0 : Fin d → ℝ) R).indicator 1 x) (t : ℝ) :
    Integrable fun x : Fin d → ℝ => greenOp a lam F (t, x) := by
  have h := (integrable_integrand_prod hκ ha hlam hF hFC t).integral_prod_left
  refine h.congr (Eventually.of_forall fun x => ?_)
  exact (greenOp_eq_integral_integrand hκ ha hlam hF hFC (t, x)).symm

/-- **The Fourier transform in `x` of `𝒢_λ F`**:
`(𝒢_λ F(t, ·))^(ξ) = ∫_0^∞ e^{−λr} F̂(t + r, ξ) p̂(t, t + r, ξ) dr`. -/
theorem fourierX_greenOp (hκ : 0 < κ) (ha : IsCh4Coeff κ a) (hlam : 0 < lam)
    (hF : Measurable F)
    (hFC : ∀ s x, ‖F (s, x)‖ ≤ C * (closedBall (0 : Fin d → ℝ) R).indicator 1 x)
    (t : ℝ) (ξ : Fin d → ℝ) :
    fourierX (fun x => greenOp a lam F (t, x)) ξ =
      ∫ r in Ioi (0 : ℝ), (Real.exp (-(lam * r)) : ℂ) *
        (fourierX (fun x => F (t + r, x)) ξ *
          fourierX (fun y => (heatKernelP a t (t + r) y : ℂ)) ξ) := by
  set ν := (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (Fin d → ℝ)) with hν
  have hA := integrable_integrand_prod hκ ha hlam hF hFC t
  have hAφ : Integrable (Function.uncurry fun (x : Fin d → ℝ) (q : ℝ × (Fin d → ℝ)) =>
      integrand a lam F (t, x) q * fourierPhase ξ x) ((volume : Measure (Fin d → ℝ)).prod ν) := by
    refine hA.mono ?_ (Eventually.of_forall fun w => ?_)
    · exact hA.1.mul ((continuous_fourierPhase ξ).comp continuous_fst).aestronglyMeasurable
    · simp [Function.uncurry, norm_fourierPhase]
  conv_lhs => rw [fourierX]
  simp_rw [greenOp_eq_integral_integrand hκ ha hlam hF hFC, ← integral_mul_const]
  rw [integral_integral_swap hAφ]
  -- the inner integral in `x`
  have hin : ∀ q : ℝ × (Fin d → ℝ), ∫ x, integrand a lam F (t, x) q * fourierPhase ξ x =
      (Real.exp (-(lam * q.1)) : ℂ) * (heatKernelP a t (t + q.1) q.2 : ℂ) *
        (fourierPhase ξ q.2 * fourierX (fun x => F (t + q.1, x)) ξ) := by
    intro q
    rw [← integral_sub_mul_fourierPhase (fun x => F (t + q.1, x)) ξ q.2, ← integral_const_mul]
    congr 1
    funext x
    simp only [integrand]
    ring
  simp_rw [hin]
  have hI : Integrable (fun q : ℝ × (Fin d → ℝ) => (Real.exp (-(lam * q.1)) : ℂ) *
      (heatKernelP a t (t + q.1) q.2 : ℂ) *
        (fourierPhase ξ q.2 * fourierX (fun x => F (t + q.1, x)) ξ)) ν := by
    have := hAφ.integral_prod_right
    refine this.congr (Eventually.of_forall fun q => ?_)
    exact hin q
  rw [integral_prod _ hI]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  dsimp only
  rw [show fourierX (fun y => (heatKernelP a t (t + r) y : ℂ)) ξ =
    ∫ y, (heatKernelP a t (t + r) y : ℂ) * fourierPhase ξ y from rfl, ← integral_const_mul,
    ← integral_const_mul]
  congr 1
  funext y
  ring

/-- `x ↦ 𝒢_λ F(t, x)` is continuous if the slices `F(s, ·)` are continuous. -/
theorem continuous_greenOp_slice (hκ : 0 < κ) (ha : IsCh4Coeff κ a) (hlam : 0 < lam)
    (hF : Measurable F)
    (hFC : ∀ s x, ‖F (s, x)‖ ≤ C * (closedBall (0 : Fin d → ℝ) R).indicator 1 x)
    (hFc : ∀ s, Continuous fun x => F (s, x)) (t : ℝ) :
    Continuous fun x : Fin d → ℝ => greenOp a lam F (t, x) := by
  have h1 : Integrable (integrand a lam (fun _ => (1 : ℂ)) (t, 0))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (Fin d → ℝ))) := by
    refine ⟨((measurable_integrand ha hκ lam measurable_const).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp_rw [eNorm_integrand hlam, eNorm_one, mul_one]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_kern ha hκ hlam, mul_one]
    exact ENNReal.ofReal_lt_top
  simp_rw [greenOp_eq_integral_integrand hκ ha hlam hF hFC]
  refine continuous_of_dominated (bound := fun q => |C| * ‖integrand a lam (fun _ => (1 : ℂ))
    (t, 0) q‖) (fun x => (integrable_integrand hκ ha hlam hF hFC (t, x)).1)
    (fun x => Eventually.of_forall fun q => ?_) (h1.norm.const_mul _)
    (Eventually.of_forall fun q => ?_)
  · simp only [integrand, norm_mul, one_mul]
    have hb : ‖F (t + q.1, x - q.2)‖ ≤ |C| := by
      refine (hFC _ _).trans ?_
      by_cases hx : x - q.2 ∈ closedBall (0 : Fin d → ℝ) R
      · simp [indicator_of_mem hx, le_abs_self]
      · simp [indicator_of_notMem hx]
    calc ‖(Real.exp (-(lam * q.1)) : ℂ)‖ * (‖F (t + q.1, x - q.2)‖ *
          ‖(heatKernelP a t (t + q.1) q.2 : ℂ)‖)
        ≤ ‖(Real.exp (-(lam * q.1)) : ℂ)‖ * (|C| * ‖(heatKernelP a t (t + q.1) q.2 : ℂ)‖) := by
          gcongr
      _ = _ := by ring
  · simp only [integrand]
    exact continuous_const.mul (((hFc _).comp (continuous_id.sub continuous_const)).mul
      continuous_const)

end ReactionDiffusionLib.Krylov.Lemma2211

end
