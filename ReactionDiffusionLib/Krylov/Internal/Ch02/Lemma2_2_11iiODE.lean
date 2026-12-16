/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The one-dimensional identity behind Krylov, Remark 2.1.3 (5)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 2, §1, Remark 2.1.3, p. 48: "Then as in Section 1.7 from (4) we find that, if
`u ∈ C_0^{1,2}(ℝ^{d+1}_T)`, then `u = 𝒢_λ(λu − u_t − Lu)` (5)".

After the Fourier transform in `x`, (5) becomes, for each frequency `ξ`, the identity
`h(t) = ∫_0^∞ e^{−λr} ((λ + q(t+r)) h(t+r) − h'(t+r)) e^{−∫_t^{t+r} q} dr` for a `C^1` function
`h` vanishing for large times and a bounded measurable `q` (`q(s) = 4π² a^{ij}(s) ξ^i ξ^j`).
Since `q` is only measurable, the weight `e^{−λr − ∫_t^{t+r} q}` is only absolutely continuous;
the identity is proved with Mathlib's Lebesgue differentiation theorem and the fact that an
absolutely continuous function with vanishing derivative almost everywhere is constant.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008, Chapter 2, §1, Remark 2.1.3.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.Lemma2211

open MeasureTheory Set Filter

/-- The primitive of a complex interval integrable function is absolutely continuous. -/
theorem absolutelyContinuousOnInterval_primitive {g : ℝ → ℂ} {a b c : ℝ}
    (hg : IntervalIntegrable g volume a b) (hc : c ∈ uIcc a b) :
    AbsolutelyContinuousOnInterval (fun x => ∫ v in c..x, g v) a b := by
  have hre : IntervalIntegrable (fun v => (g v).re) volume a b := ⟨hg.1.re, hg.2.re⟩
  have him : IntervalIntegrable (fun v => (g v).im) volume a b := ⟨hg.1.im, hg.2.im⟩
  have h1 := Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval
    (hre.absolutelyContinuousOnInterval_intervalIntegral hc)
  have h2 := Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval
    (him.absolutelyContinuousOnInterval_intervalIntegral hc)
  refine (h1.add (h2.const_smul Complex.I)).congr fun x hx => ?_
  have hgx : IntervalIntegrable g volume c x := hg.mono_set (uIcc_subset_uIcc hc hx)
  simp only [Pi.add_apply, Function.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    exact intervalIntegral.intervalIntegral_re hgx
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add]
    exact intervalIntegral.intervalIntegral_im hgx

/-- **The one-dimensional form of Krylov, Remark 2.1.3 (5).** For a bounded measurable `q`, and
`h` differentiable on `[t, ∞)` with derivative `h'` continuous there and `h = h' = 0` on
`[t + R, ∞)`,
`∫_0^∞ e^{−λr} ((λ + q(t+r)) h(t+r) − h'(t+r)) e^{−∫_t^{t+r} q} dr = h(t)`. -/
theorem integral_ode_repr {t lam M R : ℝ} {q : ℝ → ℝ} (hqm : AEStronglyMeasurable q volume)
    (hqM : ∀ s, |q s| ≤ M) {h h' : ℝ → ℂ} (hd : ∀ s, t ≤ s → HasDerivAt h (h' s) s)
    (hc : ContinuousOn h' (Ici t)) (hR : ∀ s, t + R ≤ s → h s = 0 ∧ h' s = 0) :
    ∫ r in Ioi (0 : ℝ), (Real.exp (-(lam * r)) : ℂ) *
      ((((lam + q (t + r) : ℝ) : ℂ) * h (t + r) - h' (t + r)) *
        (Real.exp (-∫ s in t..t + r, q s) : ℂ)) = h t := by
  set R' : ℝ := max R 0 + 1 with hR'def
  have hR'pos : 0 < R' := by positivity
  have hRR' : R ≤ R' := by rw [hR'def]; linarith [le_max_left R 0]
  have hM : 0 ≤ M := (abs_nonneg _).trans (hqM 0)
  have hqi : ∀ a b, IntervalIntegrable q volume a b := fun a b =>
    (intervalIntegrable_const (c := M)).mono_fun' hqm.restrict
      (Eventually.of_forall fun s => by simpa [Real.norm_eq_abs] using hqM s)
  have hqtm : AEStronglyMeasurable (fun r => q (t + r)) volume :=
    hqm.comp_quasiMeasurePreserving (measurePreserving_add_left volume t).quasiMeasurePreserving
  have hqt : ∀ a b, IntervalIntegrable (fun r => q (t + r)) volume a b := fun a b =>
    (intervalIntegrable_const (c := M)).mono_fun' hqtm.restrict
      (Eventually.of_forall fun s => by simpa [Real.norm_eq_abs] using hqM (t + s))
  set Q : ℝ → ℝ := fun r => ∫ s in t..t + r, q s with hQdef
  set φ : ℝ → ℝ := fun r => -(lam * r) - Q r with hφdef
  set E : ℝ → ℝ := fun r => Real.exp (φ r) with hEdef
  set g : ℝ → ℂ := fun r => (E r : ℂ) * (((lam + q (t + r) : ℝ) : ℂ) * h (t + r) - h' (t + r))
    with hgdef
  -- the integrand is `g`
  have hint_eq : ∀ r, (Real.exp (-(lam * r)) : ℂ) *
      ((((lam + q (t + r) : ℝ) : ℂ) * h (t + r) - h' (t + r)) *
        (Real.exp (-∫ s in t..t + r, q s) : ℂ)) = g r := by
    intro r
    simp only [hgdef, hEdef, hφdef, hQdef]
    have hx : Real.exp (-(lam * r) - ∫ s in t..t + r, q s) =
        Real.exp (-(lam * r)) * Real.exp (-∫ s in t..t + r, q s) := by
      rw [sub_eq_add_neg, Real.exp_add]
    rw [hx, Complex.ofReal_mul]
    ring
  -- `Q` is Lipschitz
  have hQlip : ∀ r1 r2, |Q r1 - Q r2| ≤ M * |r1 - r2| := by
    intro r1 r2
    have hsub : Q r1 - Q r2 = ∫ s in t + r2..t + r1, q s :=
      intervalIntegral.integral_interval_sub_left (hqi _ _) (hqi _ _)
    rw [hsub]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := t + r2) (b := t + r1)
      (C := M) (f := q) fun s _ => by simpa [Real.norm_eq_abs] using hqM s
    simpa [Real.norm_eq_abs, show t + r1 - (t + r2) = r1 - r2 by ring] using this
  have hQ0 : Q 0 = 0 := by simp [hQdef]
  have hφlip : LipschitzWith (Real.toNNReal (|lam| + M)) φ := by
    refine LipschitzWith.of_dist_le_mul fun r1 r2 => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    have h1 := hQlip r1 r2
    have h2 : φ r1 - φ r2 = -(lam * (r1 - r2)) - (Q r1 - Q r2) := by
      simp only [hφdef]; ring
    rw [h2]
    calc |-(lam * (r1 - r2)) - (Q r1 - Q r2)| ≤ |lam * (r1 - r2)| + |Q r1 - Q r2| := by
          rw [sub_eq_add_neg]
          exact (abs_add_le _ _).trans (by rw [abs_neg, abs_neg])
      _ ≤ |lam| * |r1 - r2| + M * |r1 - r2| := by rw [abs_mul]; linarith
      _ = (|lam| + M) * |r1 - r2| := by ring
  -- absolute continuity of the pieces
  set C : ℝ := (|lam| + M) * R' with hCdef
  have hφmaps : MapsTo φ (uIcc 0 R') (Metric.closedBall 0 C) := by
    intro r hr
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    have hr' : |r| ≤ R' := by
      rw [uIcc_of_le hR'pos.le] at hr
      rw [abs_of_nonneg hr.1]; exact hr.2
    have := hφlip.dist_le_mul r 0
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at this
    have hφ0 : φ 0 = 0 := by simp [hφdef, hQ0]
    rw [hφ0, sub_zero, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left hr' (by positivity))
  obtain ⟨Kexp, hKexp⟩ := (Real.contDiff_exp.contDiffOn (s := Metric.closedBall (0 : ℝ) C)
    (n := 1)).exists_lipschitzOnWith one_ne_zero (convex_closedBall 0 C)
    (isCompact_closedBall 0 C)
  have hEac : AbsolutelyContinuousOnInterval E 0 R' :=
    hKexp.comp_absolutelyContinuousOnInterval hφmaps
      hφlip.lipschitzOnWith.absolutelyContinuousOnInterval
  have hEcac : AbsolutelyContinuousOnInterval (fun r => (E r : ℂ)) 0 R' :=
    Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hEac
  have hEcont : Continuous E :=
    Real.continuous_exp.comp ((continuous_const.mul continuous_id).neg.sub
      ((intervalIntegral.continuous_primitive hqi t).comp (continuous_const.add continuous_id)))
  have hmem : ∀ r ∈ uIcc 0 R', t ≤ t + r := fun r hr => by
    rw [uIcc_of_le hR'pos.le] at hr; linarith [hr.1]
  have hht : ∀ r ∈ uIcc 0 R', HasDerivAt (fun r => h (t + r)) (h' (t + r)) r :=
    fun r hr => (hd (t + r) (hmem r hr)).comp_const_add t r
  obtain ⟨B, hB⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := R')).exists_bound_of_continuousOn
    (f := fun r => h' (t + r))
    (hc.comp (continuous_const.add continuous_id).continuousOn fun r hr => hmem r hr)
  have hhac : AbsolutelyContinuousOnInterval (fun r => h (t + r)) 0 R' :=
    (Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (C := Real.toNNReal B) (convex_uIcc 0 R')
      (fun r hr => (hht r hr).hasDerivWithinAt) fun r hr => by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (hB r hr).trans (Real.le_coe_toNNReal B)).absolutelyContinuousOnInterval
  have hhcont : ContinuousOn (fun r => h (t + r)) (uIcc 0 R') :=
    fun r hr => (hht r hr).continuousAt.continuousWithinAt
  have hh'cont : ContinuousOn (fun r => h' (t + r)) (uIcc 0 R') :=
    hc.comp (continuous_const.add continuous_id).continuousOn fun r hr => hmem r hr
  have hgi : IntervalIntegrable g volume 0 R' := by
    have hqc : IntervalIntegrable (fun r => (((lam + q (t + r)) : ℝ) : ℂ)) volume 0 R' := by
      have := (intervalIntegrable_const (c := lam)).add (hqt 0 R')
      exact ⟨this.1.ofReal, this.2.ofReal⟩
    have heq : g = fun r => (E r : ℂ) * (((lam + q (t + r)) : ℝ) : ℂ) * h (t + r) -
        (E r : ℂ) * h' (t + r) := by
      funext r; simp only [hgdef]; ring
    rw [heq]
    have hEc := (Complex.continuous_ofReal.comp hEcont).continuousOn (s := uIcc 0 R')
    exact ((hqc.continuousOn_mul hEc).mul_continuousOn hhcont).sub
      ((hEc.mul hh'cont).intervalIntegrable)
  have hΨac : AbsolutelyContinuousOnInterval
      (fun r => (E r : ℂ) * h (t + r) + ∫ ρ in (0 : ℝ)..r, g ρ) 0 R' :=
    (hEcac.smul hhac).add (absolutelyContinuousOnInterval_primitive hgi (by simp))
  -- the derivative vanishes almost everywhere
  have hQd : ∀ᵐ r, t + r ∈ uIcc t (t + R') →
      HasDerivAt (fun x => ∫ s in t..x, q s) (q (t + r)) (t + r) := by
    have := (hqi t (t + R')).ae_hasDerivAt_integral
    have h2 := (measurePreserving_add_left volume t).quasiMeasurePreserving.ae this
    filter_upwards [h2] with r hr hr'
    exact hr hr' t left_mem_uIcc
  have hgd := hgi.ae_hasDerivAt_integral
  have hzero : ∀ᵐ r, r ∈ uIcc 0 R' →
      HasDerivAt (fun r => (E r : ℂ) * h (t + r) + ∫ ρ in (0 : ℝ)..r, g ρ) 0 r := by
    filter_upwards [hQd, hgd] with r hr1 hr2 hr
    have htr : t + r ∈ uIcc t (t + R') := by
      rw [uIcc_of_le hR'pos.le] at hr
      rw [uIcc_of_le (by linarith)]
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hQr : HasDerivAt Q (q (t + r)) r := (hr1 htr).comp_const_add t r
    have hφr : HasDerivAt φ (-(lam * 1) - q (t + r)) r :=
      ((hasDerivAt_id r).const_mul lam).neg.sub hQr
    have hEr : HasDerivAt (fun r => (E r : ℂ)) ((Real.exp (φ r) * (-(lam * 1) - q (t + r)) : ℝ)
        : ℂ) r := hφr.exp.ofReal_comp
    have := (hEr.mul (hht r hr)).add (hr2 hr 0 (by simp))
    convert this using 1
    simp only [hgdef, hEdef]
    push_cast
    ring
  obtain ⟨K0, hK0⟩ := hΨac.const_of_ae_hasDerivAt_zero hzero
  have hΨ0 := hK0 0 (by simp)
  have hΨR := hK0 R' (by simp)
  have hE0 : E 0 = 1 := by simp [hEdef, hφdef, hQ0]
  simp only [hE0, Complex.ofReal_one, one_mul, add_zero, intervalIntegral.integral_same] at hΨ0
  rw [(hR (t + R') (by linarith)).1, mul_zero, zero_add] at hΨR
  simp only [hint_eq]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Ioc 0 R') measurableSet_Ioi
    Ioc_subset_Ioi_self, ← intervalIntegral.integral_of_le hR'pos.le, hΨR, ← hΨ0]
  · intro r hr
    have hr' : R' < r := by
      by_contra hcon
      exact hr.2 ⟨hr.1, not_lt.mp hcon⟩
    obtain ⟨h1, h2⟩ := hR (t + r) (by linarith)
    simp [hgdef, h1, h2]

end ReactionDiffusionLib.Krylov.Lemma2211

end
