/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.IsW12pZeroInitial
public import ReactionDiffusionLib.ParabolicOblique.Internal.IVP.TimeReversal
public import ReactionDiffusionLib.Krylov.Internal.Ch02.W12pUnique
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Non-vacuity of `IsW12pZeroInitial`

For `T > 0`, `1 ≤ p` and a nonempty open `Ω`, the constant `1` (with zero Sobolev derivatives)
does not have zero initial value in the sense of Krylov's Definition 2.5.1. So the predicate
`ReactionDiffusionLib.ParabolicOblique.IsW12pZeroInitial` is not trivially true.

Proof: otherwise the zero extension `1_{t > 0}` would lie in `W^{1,2}_p((−∞, T) × Ω)` with time
derivative `0`. Testing the weak-derivative identity against `φ(t, x) = χ(t) ψ(x)`, with `χ` a
bump on `(−T, T)`, `χ(0) = 1`, and `ψ ≥ 0` a bump in `Ω`, gives
`0 = ∫_0^∞ χ′(t) dt ∫ ψ = −∫ ψ < 0`.

## Main statements

* `ReactionDiffusionLib.ParabolicOblique.IVP.not_isW12pZeroInitial_one`

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS 2008, Definition 2.2.1, p. 51, and Definition 2.5.1, p. 68.
-/

public section

namespace ReactionDiffusionLib.ParabolicOblique.IVP

open MeasureTheory Set Filter Topology ReactionDiffusionLib.Krylov
open scoped ENNReal ContDiff

variable {d : ℕ}

/-- For a `C¹` function `χ` with compact support on `ℝ`, `∫_{(0, ∞)} χ′ = −χ(0)`. -/
theorem integral_Ioi_deriv_of_hasCompactSupport {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hs : HasCompactSupport χ) : ∫ t in Ioi 0, deriv χ t = -χ 0 := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (f := χ) (f' := deriv χ) (m := 0) (a := 0)
    hχ.continuous.continuousWithinAt
    (fun x _ => (hχ.differentiable one_ne_zero x).hasDerivAt)
    ((hχ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hs.deriv).integrableOn
    (hs.is_zero_at_infty.mono_left atTop_le_cocompact)
  simpa using h

/-- **Non-vacuity of `IsW12pZeroInitial`.** For `T > 0`, `1 ≤ p` and a nonempty open `Ω`, the
constant `1` (with zero derivatives) does not have zero initial value. -/
theorem not_isW12pZeroInitial_one {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩo : IsOpen Ω) (hΩn : Ω.Nonempty) {T : ℝ} (hT : 0 < T) :
    ¬ IsW12pZeroInitial p Ω T 1 0 0 0 := by
  rintro ⟨-, h⟩
  set U : Set (Fin d → ℝ) := (fun x => WithLp.toLp 2 x) ⁻¹' Ω with hU
  have hUo : IsOpen U := hΩo.preimage (PiLp.continuous_toLp 2 _)
  have hQ : parabolicCyl Ω ⊥ ∩ {z : ℝ × (Fin d → ℝ) | z.1 < T} =
      {z : ℝ × (Fin d → ℝ) | z.2 ∈ U} ∩ {z | z.1 < T} := by
    ext z
    simp [mem_parabolicCyl_bot, hU]
  rw [hQ] at h
  have hQo : IsOpen ({z : ℝ × (Fin d → ℝ) | z.2 ∈ U} ∩ {z | z.1 < T}) :=
    (hUo.preimage continuous_snd).inter (isOpen_lt continuous_fst continuous_const)
  obtain ⟨x0, hx0⟩ : U.Nonempty := ⟨WithLp.ofLp hΩn.some, by simpa [hU] using hΩn.some_mem⟩
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hUo x0 hx0
  let ψ : ContDiffBump x0 := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let χ : ContDiffBump (0 : ℝ) := ⟨T / 4, T / 2, by positivity, by linarith⟩
  set φ : ℝ × (Fin d → ℝ) → ℝ := fun z => χ z.1 * ψ z.2 with hφdef
  have hφ : ContDiff ℝ 1 φ :=
    (χ.contDiff.comp contDiff_fst).mul (ψ.contDiff.comp contDiff_snd)
  set K : Set (ℝ × (Fin d → ℝ)) := Metric.closedBall 0 (T / 2) ×ˢ Metric.closedBall x0 (r / 2)
  have hsuppK : ∀ z, z ∉ K → φ z = 0 := by
    intro z hz
    simp only [K, mem_prod, not_and_or] at hz
    rcases hz with hz | hz
    · have : χ z.1 = 0 := by
        rw [← Function.notMem_support, χ.support_eq]
        exact fun h' => hz (Metric.ball_subset_closedBall h')
      simp [φ, this]
    · have : ψ z.2 = 0 := by
        rw [← Function.notMem_support, ψ.support_eq]
        exact fun h' => hz (Metric.ball_subset_closedBall h')
      simp [φ, this]
  have hKc : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hφs : HasCompactSupport φ := HasCompactSupport.intro hKc hsuppK
  have hKQ : K ⊆ {z : ℝ × (Fin d → ℝ) | z.2 ∈ U} ∩ {z | z.1 < T} := by
    rintro z ⟨h1, h2⟩
    refine ⟨hrU (Metric.closedBall_subset_ball (by linarith) h2), ?_⟩
    have := (abs_le.1 (by simpa [Real.dist_eq] using (Metric.mem_closedBall.1 h1))).2
    change z.1 < T
    linarith
  have hφQ : tsupport φ ⊆ {z : ℝ × (Fin d → ℝ) | z.2 ∈ U} ∩ {z | z.1 < T} :=
    (closure_minimal (fun z hz => by_contra fun hzK => (Function.mem_support.1 hz) (hsuppK z hzK))
      hKc.isClosed).trans hKQ
  have key := h.integral_ut_mul hp hQo hφ hφs hφQ
  simp only [Set.indicator_zero', Pi.zero_apply, zero_mul, integral_zero] at key
  -- the time derivative of `φ`
  have hderiv : ∀ z, fderiv ℝ φ z ((1 : ℝ), (0 : Fin d → ℝ)) = deriv χ z.1 * ψ z.2 := by
    intro z
    have hχd : HasFDerivAt (fun z : ℝ × (Fin d → ℝ) => χ z.1)
        ((fderiv ℝ χ z.1).comp (ContinuousLinearMap.fst ℝ ℝ (Fin d → ℝ))) z :=
      ((χ.contDiff (n := 1)).differentiable one_ne_zero z.1).hasFDerivAt.comp z
        hasFDerivAt_fst
    have hψd : HasFDerivAt (fun z : ℝ × (Fin d → ℝ) => ψ z.2)
        ((fderiv ℝ ψ z.2).comp (ContinuousLinearMap.snd ℝ ℝ (Fin d → ℝ))) z :=
      ((ψ.contDiff (n := 1)).differentiable one_ne_zero z.2).hasFDerivAt.comp z
        hasFDerivAt_snd
    have e : HasFDerivAt φ _ z := hχd.mul hψd
    rw [e.fderiv]
    simp [mul_comm]
  have hsplit : ∀ z : ℝ × (Fin d → ℝ),
      (halfSpace d (0 : ℝ)).indicator (1 : ℝ × (Fin d → ℝ) → ℂ) z *
        ((fderiv ℝ φ z ((1 : ℝ), (0 : Fin d → ℝ)) : ℝ) : ℂ) =
      (((Ioi (0 : ℝ)).indicator (deriv χ) z.1 * ψ z.2 : ℝ) : ℂ) := by
    intro z
    rw [hderiv]
    by_cases hz : 0 < z.1
    · have h1 : z ∈ halfSpace d ((0 : ℝ) : WithBot ℝ) := WithBot.coe_lt_coe.2 hz
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem (show z.1 ∈ Ioi (0 : ℝ) from hz)]
      simp
    · have h1 : z ∉ halfSpace d ((0 : ℝ) : WithBot ℝ) := fun h' => hz (WithBot.coe_lt_coe.1 h')
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (show z.1 ∉ Ioi (0 : ℝ) from hz)]
      simp
  have hout : ∀ z ∉ {z : ℝ × (Fin d → ℝ) | z.2 ∈ U} ∩ {z | z.1 < T},
      (halfSpace d (0 : ℝ)).indicator (1 : ℝ × (Fin d → ℝ) → ℂ) z *
        ((fderiv ℝ φ z ((1 : ℝ), (0 : Fin d → ℝ)) : ℝ) : ℂ) = 0 := by
    intro z hz
    have : fderiv ℝ φ z = 0 := by
      by_contra hne
      exact hz (hφQ (support_fderiv_subset ℝ hne))
    simp [this]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hout] at key
  simp_rw [hsplit] at key
  rw [integral_complex_ofReal, Measure.volume_eq_prod, integral_prod_mul, integral_indicator
    measurableSet_Ioi, integral_Ioi_deriv_of_hasCompactSupport (χ.contDiff (n := 1))
    χ.hasCompactSupport, χ.one_of_mem_closedBall
    (by simp only [Metric.mem_closedBall, dist_self]; positivity)] at key
  have hpos : 0 < ∫ x, ψ x := ψ.integral_pos
  have h0 : ((∫ x, ψ x : ℝ) : ℂ) = 0 := by
    simpa using key.symm
  linarith [Complex.ofReal_eq_zero.1 h0]

end ReactionDiffusionLib.ParabolicOblique.IVP

end
