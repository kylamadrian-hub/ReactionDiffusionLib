/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.GreenOp
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.ParabolicHalfSpace
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsC12BarWitness
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.IsCh4Coeff
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.ModelOperator
public import ReactionDiffusionLib.Krylov.Internal.Ch02.FourierX
public import ReactionDiffusionLib.Krylov.Internal.Ch02.Lemma2_2_11Kernel
import ReactionDiffusionLib.Krylov.Internal.Ch02.Lemma2_2_11iiFubini
import ReactionDiffusionLib.Krylov.Internal.Ch02.Lemma2_2_11iiGauss
import ReactionDiffusionLib.Krylov.Internal.Ch02.Lemma2_2_11iiODE
import ReactionDiffusionLib.Krylov.Internal.Ch02.Lemma2_2_11Bound
import ReactionDiffusionLib.Krylov.Internal.Ch02.SliceFourier
import ReactionDiffusionLib.Krylov.Internal.Ch02.W12pBasic
import ReactionDiffusionLib.Krylov.Internal.Ch02.Lemma2_1_1Aux
import Mathlib.Analysis.Fourier.Inversion

/-!
# Krylov, Remark 2.1.3 (5) for `C_0^{1,2}` functions

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 2, §1, Remark 2.1.3, p. 48: "Then as in Section 1.7 from (4) we find that, if
`u ∈ C_0^{1,2}(ℝ^{d+1}_T)`, then `u = 𝒢_λ(λu − u_t − Lu)` (5) in `ℝ^{d+1}_T`".

Proof (Fourier transform in `x`, as in the proof of Lemma 2.1.1). Fix `t > T`. Both
`x ↦ u(t, x)` and `x ↦ 𝒢_λ f(t, x)` (`f = λu − u_t − Lu`) are continuous and integrable. The
Fourier transform of the second is `∫_0^∞ e^{−λr} f̂(t + r, ξ) e^{−4π²(A_{t,t+r}ξ, ξ)} dr`
(`fourierX_greenOp`, `fourierX_heatKernelP`), and `f̂ = (λ + 4π² a^{ij}ξ^iξ^j) û − ∂_t û`; the
one-dimensional identity `integral_ode_repr` gives `û(t, ξ)`. A continuous integrable function
with vanishing Fourier transform is zero (Mathlib's Fourier inversion, as in Tau Ceti's
`Continuous.eq_zero_of_fourier_eq_zero`).
Coefficients that are only almost everywhere equal to measurable ones are reduced to measurable
ones (`greenOp` depends on `a` only through its integrals).

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008, Chapter 2, §1, Remark 2.1.3 and Lemma 2.1.1.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.Lemma2211

open MeasureTheory Set Filter Metric Matrix
open scoped ENNReal Real

variable {d : ℕ}

/-- Multiplying an integrable function by the phase `e^{−2πi x·ξ}` keeps it integrable. -/
private theorem integrable_mul_fourierPhase {g : (Fin d → ℝ) → ℂ} (hg : Integrable g)
    (ξ : Fin d → ℝ) :
    Integrable fun x => g x * fourierPhase ξ x :=
  hg.mono (hg.1.mul (continuous_fourierPhase ξ).aestronglyMeasurable)
    (Eventually.of_forall fun x => by simp [norm_fourierPhase])

/-- A continuous integrable function on `ℝ^d` whose Fourier transform vanishes is zero. -/
theorem eq_zero_of_fourierX_eq_zero {w : (Fin d → ℝ) → ℂ} (hc : Continuous w)
    (hi : Integrable w) (h0 : ∀ ξ, fourierX w ξ = 0) : w = 0 := by
  set W : EuclideanSpace ℝ (Fin d) → ℂ := fun y => w (WithLp.ofLp y) with hW
  have hWc : Continuous W := hc.comp (PiLp.continuous_ofLp 2 _)
  have hWi : Integrable W :=
    (PiLp.volume_preserving_ofLp (Fin d)).integrable_comp_of_integrable hi
  have hWF : FourierTransform.fourier W = 0 := by
    funext y
    have := h0 (WithLp.ofLp y)
    rw [fourierX_eq_fourier] at this
    simpa using this
  have hinv := hWc.fourierInv_fourier_eq hWi (by rw [hWF]; exact integrable_zero _ _ _)
  have : W = 0 := by
    rw [← hinv, hWF]
    funext v
    simp [Real.fourierInv_eq]
  funext x
  have hx := congrFun this (WithLp.toLp 2 x)
  simpa [hW] using hx

/-- `(A_{ts} ξ, ξ) = ∫_t^s a^{ij}(r) ξ^i ξ^j dr`. -/
theorem quadForm_covMat {κ : ℝ} {a : ℝ → Matrix (Fin d) (Fin d) ℝ} (ha : IsCh4Coeff κ a)
    (hκ : 0 < κ) (ξ : Fin d → ℝ) (t s : ℝ) :
    ξ ⬝ᵥ (covMat a t s *ᵥ ξ) = ∫ r in t..s, ∑ i, ∑ j, a r i j * ξ i * ξ j := by
  have hint := intervalIntegrable_entry ha hκ
  simp only [dotProduct, Matrix.mulVec, covMat, Matrix.of_apply]
  rw [intervalIntegral.integral_finsetSum fun i _ =>
    intervalIntegrable_finset_sum _ fun j _ => ((hint i j t s).mul_const _).mul_const _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, intervalIntegral.integral_finsetSum fun j _ =>
    ((hint i j t s).mul_const _).mul_const _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  ring

/-- **Krylov, Remark 2.1.3 (5) (p. 48), measurable coefficients.** If `u ∈ C_0^{1,2}(ℝ̄^{d+1}_T)`,
then `u = 𝒢_λ(λu − Lu − u_t)` at every point of `ℝ^{d+1}_T`. -/
theorem smooth_repr_of_measurable {κ : ℝ} (hκ : 0 < κ) {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) (ham : ∀ i j, Measurable fun t => a t i j) {lam : ℝ} (hlam : 0 < lam)
    {T : WithBot ℝ} {v vt : ℝ × (Fin d → ℝ) → ℂ} {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hv : IsC12BarWitness (halfSpace d T) v vt vx vxx) {R : ℝ}
    (hR : ∀ z ∈ halfSpace d T, R < |z.1| + ‖z.2‖ → v z = 0) :
    ∀ z ∈ halfSpace d T,
      v z = greenOp a lam (fun z => (lam : ℂ) * v z - modelOp a vxx z - vt z) z := by
  classical
  have hw := hv.isC12Witness
  obtain ⟨hv0, hvt0, hvx0, hvxx0⟩ := hw.isC0On hR
  set H := halfSpace d T with hHdef
  have hH : MeasurableSet H := measurableSet_halfSpace d T
  have hmeas : ∀ g : ℝ × (Fin d → ℝ) → ℂ, ContinuousOn g H → Measurable (H.indicator g) := by
    intro g hg
    rw [← Set.piecewise_eq_indicator]
    exact hg.measurable_piecewise continuousOn_const hH
  set F : ℝ × (Fin d → ℝ) → ℂ := fun z => (lam : ℂ) * H.indicator v z -
      ∑ i, ∑ j, (a z.1 i j : ℂ) * H.indicator (vxx i j) z - H.indicator vt z with hFdef
  have hFm : Measurable F := by
    refine ((measurable_const.mul (hmeas v hv0.1)).sub (Finset.measurable_sum _ fun i _ =>
      Finset.measurable_sum _ fun j _ => ?_)).sub (hmeas vt hvt0.1)
    exact (Complex.measurable_ofReal.comp ((ham i j).comp measurable_fst)).mul
      (hmeas _ (hvxx0 i j).1)
  have hFeq : ∀ z ∈ H, F z = (lam : ℂ) * v z - modelOp a vxx z - vt z := by
    intro z hz
    simp only [hFdef, indicator_of_mem hz, modelOp]
  have hF0 : ∀ z ∉ H, F z = 0 := by
    intro z hz
    simp [hFdef, indicator_of_notMem hz]
  -- the bound `|F(s, x)| ≤ C 1_{|x| ≤ R}`
  obtain ⟨Cv, hCv⟩ := hv0.exists_bound
  obtain ⟨Ct, hCt⟩ := hvt0.exists_bound
  choose Cx hCx using fun i j => (hvxx0 i j).exists_bound
  set C : ℝ := lam * |Cv| + ∑ i, ∑ j, κ⁻¹ * |Cx i j| + |Ct| with hCdef
  have hFC : ∀ s x, ‖F (s, x)‖ ≤ C * (closedBall (0 : Fin d → ℝ) R).indicator 1 x := by
    intro s x
    set I := (closedBall (0 : Fin d → ℝ) R).indicator (1 : (Fin d → ℝ) → ℝ) x with hI
    have hI0 : 0 ≤ I := Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have hab : ∀ c : ℝ, c * I ≤ |c| * I := fun c => mul_le_mul_of_nonneg_right (le_abs_self c) hI0
    by_cases hs : (s, x) ∈ H
    · rw [hFeq _ hs]
      have h1 := (hCv s hs x).trans (hab Cv)
      have h2 := (hCt s hs x).trans (hab Ct)
      have h3 : ∀ i j, ‖(a s i j : ℂ) * vxx i j (s, x)‖ ≤ κ⁻¹ * |Cx i j| * I := by
        intro i j
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul (ha.abs_entry_le hκ s i j) ((hCx i j s hs x).trans (hab _))
          (norm_nonneg _) (inv_pos.2 hκ).le
      have hL : ‖modelOp a vxx (s, x)‖ ≤ ∑ i, ∑ j, κ⁻¹ * |Cx i j| * I :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => h3 i j))
      calc ‖(lam : ℂ) * v (s, x) - modelOp a vxx (s, x) - vt (s, x)‖
          ≤ ‖(lam : ℂ) * v (s, x)‖ + ‖modelOp a vxx (s, x)‖ + ‖vt (s, x)‖ := by
            linarith [norm_sub_le ((lam : ℂ) * v (s, x)) (modelOp a vxx (s, x)),
              norm_sub_le ((lam : ℂ) * v (s, x) - modelOp a vxx (s, x)) (vt (s, x))]
        _ ≤ lam * (|Cv| * I) + ∑ i, ∑ j, κ⁻¹ * |Cx i j| * I + |Ct| * I := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
            gcongr
        _ = C * I := by
            rw [hCdef, add_mul, add_mul, Finset.sum_mul]
            simp only [Finset.sum_mul]
            ring
    · rw [hF0 _ hs, norm_zero]
      have hC0 : 0 ≤ C := by
        rw [hCdef]
        have : 0 ≤ ∑ i, ∑ j, κ⁻¹ * |Cx i j| := Finset.sum_nonneg fun i _ =>
          Finset.sum_nonneg fun j _ => mul_nonneg (inv_pos.2 hκ).le (abs_nonneg _)
        positivity
      exact mul_nonneg hC0 hI0
  have hFc : ∀ s, Continuous fun x => F (s, x) := by
    intro s
    by_cases hs : (s : WithBot ℝ) > T
    · have hsl : (fun x => F (s, x)) = fun x => (lam : ℂ) * v (s, x) -
          ∑ i, ∑ j, (a s i j : ℂ) * vxx i j (s, x) - vt (s, x) :=
        funext fun x => by rw [hFeq (s, x) hs]; rfl
      rw [hsl]
      refine ((continuous_const.mul (hv0.slice_continuous hs)).sub
        (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          continuous_const.mul ((hvxx0 i j).slice_continuous hs))).sub
        (hvt0.slice_continuous hs)
    · have : (fun x => F (s, x)) = fun _ => 0 := funext fun x => hF0 (s, x) hs
      rw [this]
      exact continuous_const
  intro z hz
  -- replace `f` by `F` under the integral
  have hGF : greenOp a lam (fun z => (lam : ℂ) * v z - modelOp a vxx z - vt z) z =
      greenOp a lam F z := by
    unfold greenOp
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [hFeq _ (mem_halfSpace_add hz hr _)]
  rw [hGF]
  have hzT : T < (z.1 : WithBot ℝ) := hz
  have hmemt : ∀ s : ℝ, z.1 ≤ s → T < (s : WithBot ℝ) := fun s hs =>
    lt_of_lt_of_le hzT (WithBot.coe_le_coe.2 hs)
  -- the slices at time `z.1`
  have hGc := continuous_greenOp_slice hκ ha hlam hFm hFC hFc z.1
  have hGi := integrable_greenOp_slice hκ ha hlam hFm hFC z.1
  have hvc : Continuous fun x => v (z.1, x) := hv0.slice_continuous hzT
  have hvi : Integrable fun x => v (z.1, x) :=
    hvc.integrable_of_hasCompactSupport (hv0.slice_hasCompactSupport hzT)
  -- the Fourier transform of the slices of `F`
  set q : (Fin d → ℝ) → ℝ → ℝ := fun ξ s => 4 * π ^ 2 * ∑ i, ∑ j, a s i j * ξ i * ξ j with hq
  have hint : ∀ g : ℝ × (Fin d → ℝ) → ℂ, IsC0On H R g → ∀ s : ℝ, T < (s : WithBot ℝ) →
      ∀ ξ, Integrable fun x => g (s, x) * fourierPhase ξ x := fun g hg s hs ξ =>
    ((hg.slice_continuous hs).mul (continuous_fourierPhase ξ)).integrable_of_hasCompactSupport
      (hg.slice_hasCompactSupport hs).mul_right
  have hFhat : ∀ s : ℝ, T < (s : WithBot ℝ) → ∀ ξ : Fin d → ℝ,
      fourierX (fun x => F (s, x)) ξ =
        ((lam + q ξ s : ℝ) : ℂ) * fxs v (s, ξ) - fxs vt (s, ξ) := by
    intro s hs ξ
    have hsH : (s, ξ) ∈ H := hs
    have hsx : ∀ i, fxs (vx i) (s, ξ) = (2 * π * Complex.I * ξ i) * fxs v (s, ξ) :=
      fun i => fxs_lineDeriv hv0 (hvx0 i) i (hw.2.1 i) hsH
    have hxx : ∀ i j, fxs (vxx i j) (s, ξ) = -((4 * π ^ 2 * ξ i * ξ j : ℝ) : ℂ) * fxs v (s, ξ) := by
      intro i j
      rw [fxs_lineDeriv (hvx0 i) (hvxx0 i j) j (hw.2.2.1 i j) hsH, hsx i]
      push_cast
      linear_combination (4 * (π : ℂ) ^ 2 * ξ i * ξ j * fxs v (s, ξ)) * Complex.I_sq
    have hsl : (fun x => F (s, x)) = fun x => (lam : ℂ) * v (s, x) -
        ∑ i, ∑ j, (a s i j : ℂ) * vxx i j (s, x) - vt (s, x) :=
      funext fun x => by rw [hFeq (s, x) hs]; rfl
    have I1 := (hint v hv0 s hs ξ).const_mul (lam : ℂ)
    have IS : Integrable fun x => ∑ i, ∑ j, (a s i j : ℂ) * (vxx i j (s, x) * fourierPhase ξ x) :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (hint _ (hvxx0 i j) s hs ξ).const_mul _
    have I3 := hint vt hvt0 s hs ξ
    have hexp : (fun x => ((lam : ℂ) * v (s, x) - ∑ i, ∑ j, (a s i j : ℂ) * vxx i j (s, x) -
        vt (s, x)) * fourierPhase ξ x) = fun x => (lam : ℂ) * (v (s, x) * fourierPhase ξ x) -
        ∑ i, ∑ j, (a s i j : ℂ) * (vxx i j (s, x) * fourierPhase ξ x) -
          vt (s, x) * fourierPhase ξ x := by
      funext x
      simp only [sub_mul, Finset.sum_mul, mul_assoc]
    have I12 : Integrable (fun x => (lam : ℂ) * (v (s, x) * fourierPhase ξ x) -
        ∑ i, ∑ j, (a s i j : ℂ) * (vxx i j (s, x) * fourierPhase ξ x)) := I1.sub IS
    rw [hsl, fourierX, hexp, integral_sub I12 I3, integral_sub I1 IS,
      integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (hint _ (hvxx0 i j) s hs ξ).const_mul _]
    have hS : ∑ i, ∫ x, ∑ j, (a s i j : ℂ) * (vxx i j (s, x) * fourierPhase ξ x) =
        -((q ξ s : ℝ) : ℂ) * fxs v (s, ξ) := by
      have e : ∀ i, ∫ x, ∑ j, (a s i j : ℂ) * (vxx i j (s, x) * fourierPhase ξ x) =
          ∑ j, (a s i j : ℂ) * (-((4 * π ^ 2 * ξ i * ξ j : ℝ) : ℂ) * fxs v (s, ξ)) := by
        intro i
        rw [integral_finsetSum _ fun j _ => (hint _ (hvxx0 i j) s hs ξ).const_mul _]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_const_mul, ← hxx i j]
        rfl
      rw [Finset.sum_congr rfl fun i _ => e i, hq]
      push_cast
      simp only [Finset.mul_sum, Finset.sum_mul, neg_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hS]
    simp only [fxs, fourierX]
    push_cast
    ring
  -- the Fourier transforms agree
  have hfour : ∀ ξ, fourierX (fun x => greenOp a lam F (z.1, x)) ξ = fxs v (z.1, ξ) := by
    intro ξ
    have hqm : AEStronglyMeasurable (q ξ) volume :=
      (measurable_const.mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _
        fun j _ => ((ham i j).mul_const _).mul_const _)).aestronglyMeasurable
    set M : ℝ := 4 * π ^ 2 * ∑ i, ∑ j, κ⁻¹ * |ξ i| * |ξ j| with hM
    have hqM : ∀ s, |q ξ s| ≤ M := by
      intro s
      rw [hq, hM, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * π ^ 2)]
      gcongr
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_mul]
      gcongr
      exact ha.abs_entry_le hκ s i j
    set R0 : ℝ := |R| + |z.1| + 1 with hR0
    have hvanish : ∀ g : ℝ × (Fin d → ℝ) → ℂ, IsC0On H R g → ∀ s, z.1 + R0 ≤ s →
        fxs g (s, ξ) = 0 := by
      intro g hg s hs
      have hsT := hmemt s (by linarith [hR0, abs_nonneg R, abs_nonneg z.1])
      have hzero : ∀ x, g (s, x) = 0 := fun x => hg.2.2 (s, x) hsT (by
        have h1 : R < |s| := by
          rw [abs_of_nonneg (by linarith [hR0, abs_nonneg R, neg_abs_le z.1])]
          linarith [hR0, le_abs_self R, neg_abs_le z.1]
        linarith [norm_nonneg x])
      simp [fxs, fourierX, hzero]
    have hode := integral_ode_repr (t := z.1) (lam := lam) (M := M) (R := R0) hqm hqM
      (h := fun s => fxs v (s, ξ)) (h' := fun s => fxs vt (s, ξ))
      (fun s hs => hasDerivAt_fxs_time hv0 hvt0 hw.1 (hmemt s hs) ξ)
      (hvt0.continuousOn_fxs.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs => hmemt s hs)
      (fun s hs => ⟨hvanish v hv0 s hs, hvanish vt hvt0 s hs⟩)
    rw [fourierX_greenOp hκ ha hlam hFm hFC z.1 ξ, ← hode]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr' : (0 : ℝ) < r := hr
    rw [hFhat (z.1 + r) (hmemt _ (by linarith)) ξ,
      fourierX_heatKernelP ha hκ (lt_add_of_pos_right _ hr') ξ, quadForm_covMat ha hκ,
      show (∫ s in z.1..z.1 + r, q ξ s) =
        4 * π ^ 2 * ∫ s in z.1..z.1 + r, ∑ i, ∑ j, a s i j * ξ i * ξ j by
          rw [hq, intervalIntegral.integral_const_mul]]
    congr 2
    ring_nf
  have hw0 : (fun x => greenOp a lam F (z.1, x) - v (z.1, x)) = 0 := by
    refine eq_zero_of_fourierX_eq_zero (hGc.sub hvc) (hGi.sub hvi) fun ξ => ?_
    have h1 := integrable_mul_fourierPhase hGi ξ
    have h2 := integrable_mul_fourierPhase hvi ξ
    have : fourierX (fun x => greenOp a lam F (z.1, x) - v (z.1, x)) ξ =
        fourierX (fun x => greenOp a lam F (z.1, x)) ξ - fourierX (fun x => v (z.1, x)) ξ := by
      simp only [fourierX]
      rw [← integral_sub h1 h2]
      congr 1
      funext x
      ring
    rw [this, hfour]
    simp [fxs]
  have := congrFun hw0 z.2
  simp only [Pi.zero_apply, sub_eq_zero] at this
  exact this.symm

/-- A coefficient as in §2.1 agrees, off a null set of times, with a measurable one. -/
theorem exists_measurable_coeff {κ : ℝ} {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) :
    ∃ b : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ b ∧ (∀ i j, Measurable fun t => b t i j) ∧
      ∃ N : Set ℝ, volume N = 0 ∧ ∀ t ∉ N, b t = a t := by
  classical
  set mk : Fin d → Fin d → ℝ → ℝ := fun i j => (ha.1 i j).mk _ with hmk
  have hae : ∀ᵐ t, ∀ i j, a t i j = mk i j t := by
    simp only [ae_all_iff]
    exact fun i j => (ha.1 i j).ae_eq_mk
  set N := toMeasurable volume {t | ¬ ∀ i j, a t i j = mk i j t} with hNdef
  have hN0 : volume N = 0 := by rw [hNdef, measure_toMeasurable]; exact ae_iff.mp hae
  have hNc : ∀ t ∉ N, ∀ i j, a t i j = mk i j t := fun t ht => by
    by_contra h
    exact ht (subset_toMeasurable _ _ h)
  set b : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t => if t ∈ N then a 0 else a t with hb
  have hbm : ∀ i j, Measurable fun t => b t i j := by
    intro i j
    have : (fun t => b t i j) = N.piecewise (fun _ => a 0 i j) (mk i j) := by
      funext t
      by_cases ht : t ∈ N
      · simp [hb, ht, Set.piecewise]
      · simp [hb, ht, Set.piecewise, hNc t ht i j]
    rw [this]
    exact Measurable.piecewise (measurableSet_toMeasurable _ _) measurable_const
      (ha.1 i j).measurable_mk
  refine ⟨b, ⟨fun i j => (hbm i j).aemeasurable, fun t i j => ?_, fun t ξ => ?_⟩, hbm, N, hN0,
    fun t ht => by simp [hb, ht]⟩
  · by_cases ht : t ∈ N <;> simp [hb, ht, ha.2.1]
  · by_cases ht : t ∈ N <;> simp only [hb, ht, ↓reduceIte] <;> exact ha.2.2 _ ξ

/-- **Krylov, Remark 2.1.3 (5) (p. 48).** If `u ∈ C_0^{1,2}(ℝ̄^{d+1}_T)`, then
`u = 𝒢_λ(λu − Lu − u_t)` at every point of `ℝ^{d+1}_T`. -/
theorem smooth_repr {κ : ℝ} (hκ : 0 < κ) {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) {lam : ℝ} (hlam : 0 < lam)
    {T : WithBot ℝ} {v vt : ℝ × (Fin d → ℝ) → ℂ} {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hv : IsC12BarWitness (halfSpace d T) v vt vx vxx) {R : ℝ}
    (hR : ∀ z ∈ halfSpace d T, R < |z.1| + ‖z.2‖ → v z = 0) :
    ∀ z ∈ halfSpace d T,
      v z = greenOp a lam (fun z => (lam : ℂ) * v z - modelOp a vxx z - vt z) z := by
  obtain ⟨b, hb, hbm, N, hN0, hbN⟩ := exists_measurable_coeff ha
  have hNae : ∀ᵐ t, t ∉ N := measure_eq_zero_iff_ae_notMem.mp hN0
  have hp : heatKernelP b = heatKernelP a := by
    funext t s x
    have hA : (Matrix.of fun i j => ∫ r in t..s, b r i j) =
        Matrix.of fun i j => ∫ r in t..s, a r i j := by
      ext i j
      simp only [Matrix.of_apply]
      exact intervalIntegral.integral_congr_ae (hNae.mono fun r hr _ => by rw [hbN r hr])
    simp only [heatKernelP, hA]
  intro z hz
  rw [smooth_repr_of_measurable hκ hb hbm hlam hv hR z hz]
  unfold greenOp
  rw [hp]
  have hN' : ∀ᵐ r : ℝ, z.1 + r ∉ N := by
    have h0 : volume ((fun r => z.1 + r) ⁻¹' N) = 0 := by rw [measure_preimage_add]; exact hN0
    exact measure_eq_zero_iff_ae_notMem.mp h0
  refine setIntegral_congr_ae measurableSet_Ioi (hN'.mono fun r hr _ => ?_)
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [modelOp, hbN _ hr]

end ReactionDiffusionLib.Krylov.Lemma2211

end
