/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.HeatExpTailAheadOfFront.LinearRightTailRepresentation
public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.HeatUpperBoundDecay
public import
    ReactionDiffusionLib.Foundations.CauchyProblemRegularity.ShiftSolutionComPrinUniqueness

/-!
# The tail ahead of the front of `w_t − w_xx = w(1 − a − w)` (Bouin–Lam–Wu, Lemma B.2(i))

The Lean statement `logistic_rightTail_asymptotics` is Lemma B.2(i) of É. Bouin, K.-Y. Lam,
C.-H. Wu, *Logarithmic corrections and interacting fronts in shifting environments and
competition systems*, arXiv:2610.26702: for data with tail `x^q e^{−λx}`, the solution `w` of
the logistic equation `w_t − w_xx = w(1 − a − w)` has the tail `(x − 2λt)^q e^{−λ(x − c_λ t)}`
uniformly on `x ≥ (c_λ + δ)t`. Its proof combines Proposition 3.1 of K.-Y. Lam, C.-H. Wu,
*On the logarithmic correction of transition fronts in shifting environments* (Indiana Univ.
Math. J., to appear; arXiv:2509.11521), which compares `w` far ahead of its front with the
solution `ψ` of the linear equation `ψ_t − ψ_xx = (1 − a)ψ` with the same datum (here in the case
`f(w) = w(1 − a − w)`, `R = 1 − a`), with the right-tail asymptotics of `ψ` of Lemma B.1 of
Bouin–Lam–Wu (`linearHeat_rightTail_asymptotics`, module `LinearRightTailRepresentation`). The
statements (3.1)–(3.3) of Lam–Wu, Proposition 3.1, are not formalized as such.

Let `R = 1 − a`, `ψ = e^{Rt} G_t ∗ ψ₀` and `w` the solution of `w_t − w_xx = w(R − w)` (class
`IsShiftSolution (fun _ => 1 − a) s ψ₀ w`), with the same datum `ψ₀`.

* `logistic_eq_linearHeat_sub_remainder` (Lam–Wu (3.5)): `w = ψ − I`,
  `I(t, x) = ∫₀ᵗ e^{R(t−τ)} G_{t−τ} ∗ w(τ)² dτ ≥ 0`.
* `linearHeat_le_exp_of_tail`: `ψ(t, z) ≤ C₀ e^{(R + μ²)t − μz}` for any `μ ∈ (0, λ)`.
* `logisticRemainder_le`: with `w ≤ min(N, ψ)`, `w² ≤ K e^{−νz + βτ}` (`ν = (1+σ)μ`,
  `β = (1+σ)(R + μ²)`), so `I(t, x) ≤ K t e^{ρt − νx}`, `ρ = max(R + ν², β)`. This is used in
  place of Lam–Wu, Lemma 3.3 (`E(t, z + m(t)) ≤ Ce^{−(1+σ)λz}` for `z ≥ 2δt`), as an analogue
  with different hypotheses (a given exponential bound on the solution).
* `logistic_rightTail_asymptotics`: for each `δ > 0`,
  `sup_{x ≥ (c_λ + δ)t} |(x − 2λt)^{−q} e^{λ(x − c_λ t)} w(t, x) − 1| → 0`. With
  Lemma B.1 (`linearHeat_rightTail_asymptotics`) for `ψ`, it remains that
  `(x − 2λt)^{−q} e^{λ(x − c_λ t)} I → 0`, which holds for `σ = δ/(δ + λ)` and `μ` close to `λ`
  (`exists_remainder_exponents`).

Everything is proved here; no result is assumed.
-/

public section

namespace ReactionDiffusionLib.LamWu

open Set Filter Topology MeasureTheory ReactionDiffusionLib.Cauchy
open scoped Interval

/-! ## Elementary bounds -/

/-- `y^p ≤ C e^{κy}` for `y ≥ 1`. -/
theorem exists_rpow_le_mul_exp (p : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 1 ≤ y → y ^ p ≤ C * Real.exp (κ * y) := by
  rcases le_or_gt p 0 with hp | hp
  · refine ⟨1, one_pos, fun y hy => ?_⟩
    rw [one_mul]
    exact (Real.rpow_le_one_of_one_le_of_nonpos hy hp).trans
      (Real.one_le_exp (by nlinarith))
  · refine ⟨Real.exp (-p - p * Real.log (κ / p)), Real.exp_pos _, fun y hy => ?_⟩
    have hy0 : 0 < y := by linarith
    have hκp : 0 < κ / p := div_pos hκ hp
    rw [Real.rpow_def_of_pos hy0, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have h := Real.log_le_sub_one_of_pos (mul_pos hκp hy0)
    rw [Real.log_mul hκp.ne' hy0.ne'] at h
    have h2 : p * (κ / p * y) = κ * y := by field_simp
    nlinarith

/-- **Interpolation**: `0 ≤ u ≤ N`, `u ≤ e^p`, `0 ≤ σ ≤ 1` give
`u² ≤ exp((1+σ)p + (1−σ) ln N)`. -/
theorem sq_le_exp_interpolate {u N p σ : ℝ} (hu : 0 ≤ u) (hN : 0 < N) (huN : u ≤ N)
    (hup : u ≤ Real.exp p) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    u ^ 2 ≤ Real.exp ((1 + σ) * p + (1 - σ) * Real.log N) := by
  have h1 : u ≤ Real.exp (σ * p + (1 - σ) * Real.log N) := by
    rcases le_or_gt p (Real.log N) with h | h
    · exact hup.trans (Real.exp_le_exp.2 (by nlinarith))
    · refine huN.trans ?_
      calc N = Real.exp (Real.log N) := (Real.exp_log hN).symm
        _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  calc u ^ 2 = u * u := sq u
    _ ≤ Real.exp p * Real.exp (σ * p + (1 - σ) * Real.log N) :=
        mul_le_mul hup h1 hu (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-! ## Duhamel's formula for the remainder (Lam–Wu (3.5)) -/

/-- **Lam–Wu (3.5)**: for the solution of `w_t − w_xx = w(R − w)` in the class `IsShiftSolution`,
`w(t, x) = e^{Rt} G_t ∗ ψ₀ − ∫₀ᵗ e^{R(t−τ)} G_{t−τ} ∗ w(τ)² dτ` for `t > 0` (here `w` is cut
off to `0` for `t ≤ 0`, which does not change the integral). -/
theorem logistic_eq_linearHeat_sub_remainder {R M₀ : ℝ} {s ψ₀ : ℝ → ℝ} {w : ℝ × ℝ → ℝ} (hR : 0 < R)
    (hmeas : Measurable ψ₀) (hnn : ∀ x, 0 ≤ ψ₀ x) (hM₀ : ∀ x, ψ₀ x ≤ M₀)
    (hw : IsShiftSolution (fun _ => R) s ψ₀ w) :
    ∃ N, 0 < N ∧ Measurable (posTime.indicator w) ∧
      (∀ q, 0 ≤ posTime.indicator w q ∧ posTime.indicator w q ≤ N) ∧
      ∀ t x, 0 < t → w (t, x) = Real.exp (R * t) * heatConv t ψ₀ x -
        ∫ τ in (0 : ℝ)..t, Real.exp (R * (t - τ)) *
          ∫ z, heatKernel (t - τ) (x - z) * posTime.indicator w (τ, z) ^ 2 := by
  have hw' : IsShiftSolution (fun _ => R) (fun _ => (0 : ℝ)) ψ₀ w := hw
  obtain ⟨N, hN0, hum, hub, hFm, hFb, hD⟩ :=
    shiftSolution_duhamel_data (C := R) measurable_const (fun _ => (abs_of_pos hR).le)
        measurable_const hw'
  have hM0 : 0 ≤ M₀ := (hnn 0).trans (hM₀ 0)
  set M := N + N * (R + N) + M₀ with hM
  have hNR : 0 ≤ N * (R + N) := by positivity
  refine ⟨N + 1, by linarith, hum, fun q => ⟨(hub q).1, (hub q).2.trans (by linarith)⟩,
    fun t x ht => ?_⟩
  have h := duhamel_exp_shift (-R) hum (M := M)
    (fun q => by rw [abs_of_nonneg (hub q).1]; linarith [(hub q).2]) hmeas
    (fun z => by rw [abs_of_nonneg (hnn z)]; linarith [hM₀ z]) hFm
    (fun q => by linarith [hFb q]) hD ht x
  rw [posTime_indicator_of_pos ht] at h
  rw [h]
  have hF : ∀ τ z, shiftF (fun _ => R) (fun _ => (0 : ℝ)) w (τ, z) +
      -(R * posTime.indicator w (τ, z)) = -(posTime.indicator w (τ, z) ^ 2) := by
    intro τ z; simp only [shiftF]; ring
  simp only [neg_mul, neg_neg, hF, mul_neg, integral_neg, intervalIntegral.integral_neg]
  ring

/-- The remainder `I = ψ − w` is nonnegative. -/
theorem logisticRemainder_nonneg {R t x : ℝ} {u : ℝ × ℝ → ℝ} (ht : 0 ≤ t) :
    0 ≤ ∫ τ in (0 : ℝ)..t, Real.exp (R * (t - τ)) *
      ∫ z, heatKernel (t - τ) (x - z) * u (τ, z) ^ 2 :=
  intervalIntegral.integral_nonneg ht fun _ _ => mul_nonneg (Real.exp_pos _).le
    (integral_nonneg fun _ => mul_nonneg (Heat.heatKernel_nonneg _ _) (sq_nonneg _))

/-! ## Exponential bounds -/

/-- `ψ(t, z) = e^{Rt} G_t ∗ ψ₀ ≤ C₀ e^{(R + μ²)t − μz}` for `0 < μ < λ`. -/
theorem linearHeat_le_exp_of_tail {R q lam x₀ μ M₀ : ℝ} {ψ₀ : ℝ → ℝ} (hx₀ : 1 ≤ x₀) (hμ : 0 < μ)
    (hμl : μ < lam) (hmeas : Measurable ψ₀) (hnn : ∀ x, 0 ≤ ψ₀ x) (hM₀ : ∀ x, ψ₀ x ≤ M₀)
    (htail : ∀ x, x₀ ≤ x → ψ₀ x = x ^ q * Real.exp (-(lam * x))) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ t z, 0 < t →
      Real.exp (R * t) * heatConv t ψ₀ z ≤ C₀ * Real.exp ((R + μ ^ 2) * t - μ * z) := by
  obtain ⟨C, hC, hCb⟩ := exists_rpow_le_mul_exp q (sub_pos.2 hμl)
  have hM0 : 0 ≤ M₀ := (hnn 0).trans (hM₀ 0)
  set C₀ := C + M₀ * Real.exp (μ * x₀) with hC₀
  have hC₀0 : 0 < C₀ := by positivity
  have hpt : ∀ z, ψ₀ z ≤ C₀ * Real.exp (μ * (0 - z)) := by
    intro z
    rcases le_or_gt x₀ z with hz | hz
    · rw [htail z hz]
      have h1 := hCb z (hx₀.trans hz)
      calc z ^ q * Real.exp (-(lam * z)) ≤ C * Real.exp ((lam - μ) * z) *
            Real.exp (-(lam * z)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = C * Real.exp (μ * (0 - z)) := by
            rw [mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ C₀ * Real.exp (μ * (0 - z)) := by
            gcongr; rw [hC₀]; have := Real.exp_pos (μ * x₀); nlinarith
    · calc ψ₀ z ≤ M₀ := hM₀ z
        _ = M₀ * Real.exp (μ * x₀) * Real.exp (-(μ * x₀)) := by
            rw [mul_assoc, ← Real.exp_add]; simp
        _ ≤ M₀ * Real.exp (μ * x₀) * Real.exp (μ * (0 - z)) := by
            gcongr; nlinarith
        _ ≤ C₀ * Real.exp (μ * (0 - z)) := by gcongr; rw [hC₀]; linarith
  refine ⟨C₀, hC₀0, fun t z ht => ?_⟩
  have hle : heatConv t ψ₀ z ≤ C₀ * Real.exp (μ ^ 2 * t + μ * (0 - z)) := by
    unfold heatConv
    rw [← dec_conv_exp ht, ← integral_const_mul]
    refine integral_mono (integrable_heatKernel_mul t z hmeas.aestronglyMeasurable
      (fun x => by rw [abs_of_nonneg (hnn x)]; exact hM₀ x))
      ((dec_integrable_exp ht μ z 0).const_mul C₀) fun x => ?_
    simp only
    calc heatKernel t (z - x) * ψ₀ x ≤ heatKernel t (z - x) * (C₀ * Real.exp (μ * (0 - x))) :=
          mul_le_mul_of_nonneg_left (hpt x) (Heat.heatKernel_nonneg _ _)
      _ = C₀ * (heatKernel t (z - x) * Real.exp (μ * (0 - x))) := by ring
  calc Real.exp (R * t) * heatConv t ψ₀ z
      ≤ Real.exp (R * t) * (C₀ * Real.exp (μ ^ 2 * t + μ * (0 - z))) :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = C₀ * Real.exp ((R + μ ^ 2) * t - μ * z) := by
        rw [mul_left_comm, ← Real.exp_add]; ring_nf

/-- **The remainder estimate** (an analogue of Lam–Wu Lemma 3.3, with different hypotheses):
if `0 ≤ u ≤ N` is measurable and `u(τ, z) ≤ C₀ e^{(R + μ²)τ − μz}` for `τ > 0`, then for
`0 ≤ σ ≤ 1`, `ν = (1+σ)μ`, `β = (1+σ)(R + μ²)` and `ρ ≥ R + ν²`, `ρ ≥ β`:
`∫₀ᵗ e^{R(t−τ)} G_{t−τ} ∗ u(τ)² dτ ≤ t K e^{ρt − νx}`, `K = exp((1+σ) ln C₀ + (1−σ) ln N)`. -/
theorem logisticRemainder_le {R μ σ N C₀ ρ : ℝ} {u : ℝ × ℝ → ℝ} (hN : 0 < N) (hC₀ : 0 < C₀)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hum : Measurable u) (hu : ∀ q, 0 ≤ u q ∧ u q ≤ N)
    (hψ : ∀ τ z, 0 < τ → u (τ, z) ≤ C₀ * Real.exp ((R + μ ^ 2) * τ - μ * z))
    (hρ1 : R + ((1 + σ) * μ) ^ 2 ≤ ρ) (hρ2 : (1 + σ) * (R + μ ^ 2) ≤ ρ)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ∫ τ in (0 : ℝ)..t, Real.exp (R * (t - τ)) *
        ∫ z, heatKernel (t - τ) (x - z) * u (τ, z) ^ 2 ≤
      t * (Real.exp ((1 + σ) * Real.log C₀ + (1 - σ) * Real.log N) *
        Real.exp (ρ * t - (1 + σ) * μ * x)) := by
  set K := Real.exp ((1 + σ) * Real.log C₀ + (1 - σ) * Real.log N) with hK
  set ν := (1 + σ) * μ with hν
  set β := (1 + σ) * (R + μ ^ 2) with hβ
  -- the square, pointwise
  have hsq : ∀ τ z, 0 < τ → u (τ, z) ^ 2 ≤ K * Real.exp (β * τ + ν * (0 - z)) := by
    intro τ z hτ
    have h1 : u (τ, z) ≤ Real.exp (Real.log C₀ + ((R + μ ^ 2) * τ - μ * z)) := by
      rw [Real.exp_add, Real.exp_log hC₀]; exact hψ τ z hτ
    refine (sq_le_exp_interpolate (hu _).1 hN (hu _).2 h1 hσ0 hσ1).trans (le_of_eq ?_)
    rw [hK, hβ, hν, ← Real.exp_add]; ring_nf
  have hpt : ∀ τ ∈ Ι (0 : ℝ) t, ‖Real.exp (R * (t - τ)) *
      ∫ z, heatKernel (t - τ) (x - z) * u (τ, z) ^ 2‖ ≤ K * Real.exp (ρ * t - ν * x) := by
    intro τ hτ
    rw [Set.uIoc_of_le ht.le] at hτ
    obtain ⟨hτ0, hτt⟩ := hτ
    have hin0 : 0 ≤ ∫ z, heatKernel (t - τ) (x - z) * u (τ, z) ^ 2 :=
      integral_nonneg fun _ => mul_nonneg (Heat.heatKernel_nonneg _ _) (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hin0)]
    have hin : ∫ z, heatKernel (t - τ) (x - z) * u (τ, z) ^ 2 ≤
        K * Real.exp (β * τ + ν ^ 2 * (t - τ) + ν * (0 - x)) := by
      rcases eq_or_lt_of_le hτt with h | h
      · subst h
        simp only [sub_self, heatKernel_of_nonpos le_rfl, zero_mul, integral_zero]
        positivity
      · have hs : 0 < t - τ := by linarith
        have hm : AEStronglyMeasurable (fun z => u (τ, z) ^ 2) volume :=
          ((hum.comp measurable_prodMk_left).pow_const 2).aestronglyMeasurable
        calc ∫ z, heatKernel (t - τ) (x - z) * u (τ, z) ^ 2
            ≤ ∫ z, K * Real.exp (β * τ) *
                (heatKernel (t - τ) (x - z) * Real.exp (ν * (0 - z))) := by
              refine integral_mono (integrable_heatKernel_mul _ x hm (M := N ^ 2) fun z => ?_)
                ((dec_integrable_exp hs ν x 0).const_mul _) fun z => ?_
              · rw [abs_of_nonneg (sq_nonneg _)]
                exact pow_le_pow_left₀ (hu _).1 (hu _).2 2
              · simp only
                calc heatKernel (t - τ) (x - z) * u (τ, z) ^ 2 ≤ heatKernel (t - τ) (x - z) *
                      (K * Real.exp (β * τ + ν * (0 - z))) :=
                      mul_le_mul_of_nonneg_left (hsq τ z hτ0) (Heat.heatKernel_nonneg _ _)
                  _ = K * Real.exp (β * τ) *
                      (heatKernel (t - τ) (x - z) * Real.exp (ν * (0 - z))) := by
                      rw [Real.exp_add]; ring
          _ = K * Real.exp (β * τ + ν ^ 2 * (t - τ) + ν * (0 - x)) := by
              rw [integral_const_mul, dec_conv_exp hs, mul_assoc, ← Real.exp_add]; ring_nf
    calc Real.exp (R * (t - τ)) * ∫ z, heatKernel (t - τ) (x - z) * u (τ, z) ^ 2
        ≤ Real.exp (R * (t - τ)) * (K * Real.exp (β * τ + ν ^ 2 * (t - τ) + ν * (0 - x))) :=
          mul_le_mul_of_nonneg_left hin (Real.exp_pos _).le
      _ = K * Real.exp ((R + ν ^ 2) * (t - τ) + β * τ - ν * x) := by
          rw [mul_left_comm, ← Real.exp_add]; ring_nf
      _ ≤ K * Real.exp (ρ * t - ν * x) := by
          gcongr
          nlinarith
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [sub_zero, abs_of_pos ht] at h
  calc _ ≤ ‖∫ τ in (0 : ℝ)..t, Real.exp (R * (t - τ)) *
        ∫ z, heatKernel (t - τ) (x - z) * u (τ, z) ^ 2‖ := Real.le_norm_self _
    _ ≤ _ := by rw [mul_comm] at h; exact h

/-! ## The choice of the exponents -/

/-- With `σ λ < δ`, `c ≥ 2λ` and `λc = λ² + R`, there is `e ∈ (0, λ)` such that, for
`μ = λ − e`, `ν = (1+σ)μ`, `h = ν − λ`: `h > e`, and both margins
`(h − e)(c − 2λ + δ) + 2λh − (ν² − λ²)` and `(h − e)(c − 2λ + δ) + 2λh − (1+σ)(R + μ²) + λc`
are positive (at `e = 0` they are `σλ(c − 2λ + δ − σλ)` and `σλδ`). -/
theorem exists_remainder_exponents {lam c δ R σ : ℝ} (hlam : 0 < lam) (hc2 : 2 * lam ≤ c)
    (hlc : lam * c = lam ^ 2 + R) (hσ : 0 < σ) (hσδ : σ * lam < δ) :
    ∃ e Δ : ℝ, 0 < e ∧ e < lam ∧ 0 < Δ ∧ e < (1 + σ) * (lam - e) - lam ∧
      R + ((1 + σ) * (lam - e)) ^ 2 ≤ ((1 + σ) * (lam - e) - lam - e) * (c - 2 * lam + δ) +
        2 * lam * ((1 + σ) * (lam - e) - lam) + lam * c - Δ ∧
      (1 + σ) * (R + (lam - e) ^ 2) ≤ ((1 + σ) * (lam - e) - lam - e) * (c - 2 * lam + δ) +
        2 * lam * ((1 + σ) * (lam - e) - lam) + lam * c - Δ := by
  have hσl : 0 < σ * lam := mul_pos hσ hlam
  have h1 : ∀ᶠ e in 𝓝 (0 : ℝ), e < lam :=
    (continuous_id.tendsto 0).eventually_lt_const (by simpa using hlam)
  have h2 : ∀ᶠ e in 𝓝 (0 : ℝ), e < (1 + σ) * (lam - e) - lam := by
    have hc : Continuous fun e : ℝ => (1 + σ) * (lam - e) - lam - e := by fun_prop
    filter_upwards [(hc.tendsto 0).eventually_const_lt (show (0 : ℝ) < _ by ring_nf; linarith)]
      with e he
    linarith
  have h3 : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < ((1 + σ) * (lam - e) - lam - e) * (c - 2 * lam + δ) +
      2 * lam * ((1 + σ) * (lam - e) - lam) - (((1 + σ) * (lam - e)) ^ 2 - lam ^ 2) := by
    have hc : Continuous fun e : ℝ => ((1 + σ) * (lam - e) - lam - e) * (c - 2 * lam + δ) +
        2 * lam * ((1 + σ) * (lam - e) - lam) - (((1 + σ) * (lam - e)) ^ 2 - lam ^ 2) := by
      fun_prop
    refine (hc.tendsto 0).eventually_const_lt ?_
    have he : ((1 + σ) * (lam - 0) - lam - 0) * (c - 2 * lam + δ) +
        2 * lam * ((1 + σ) * (lam - 0) - lam) - (((1 + σ) * (lam - 0)) ^ 2 - lam ^ 2) =
        σ * lam * (c - 2 * lam + (δ - σ * lam)) := by ring
    rw [he]
    exact mul_pos hσl (by linarith)
  have h4 : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < ((1 + σ) * (lam - e) - lam - e) * (c - 2 * lam + δ) +
      2 * lam * ((1 + σ) * (lam - e) - lam) - (1 + σ) * (R + (lam - e) ^ 2) + lam * c := by
    have hc : Continuous fun e : ℝ => ((1 + σ) * (lam - e) - lam - e) * (c - 2 * lam + δ) +
        2 * lam * ((1 + σ) * (lam - e) - lam) - (1 + σ) * (R + (lam - e) ^ 2) + lam * c := by
      fun_prop
    refine (hc.tendsto 0).eventually_const_lt ?_
    have he : ((1 + σ) * (lam - 0) - lam - 0) * (c - 2 * lam + δ) +
        2 * lam * ((1 + σ) * (lam - 0) - lam) - (1 + σ) * (R + (lam - 0) ^ 2) + lam * c =
        σ * lam * δ := by linear_combination (1 + σ) * hlc
    rw [he]
    exact mul_pos hσl (by linarith)
  obtain ⟨ε, hε, hall⟩ := Metric.eventually_nhds_iff.1 (((h1.and h2).and h3).and h4)
  have hd : dist (ε / 2) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
  obtain ⟨⟨⟨ha, hb⟩, hc⟩, hd'⟩ := hall hd
  refine ⟨ε / 2, min _ _, by linarith, ha, lt_min hc hd', hb, ?_, ?_⟩
  · have := min_le_left (((1 + σ) * (lam - ε / 2) - lam - ε / 2) * (c - 2 * lam + δ) +
      2 * lam * ((1 + σ) * (lam - ε / 2) - lam) - (((1 + σ) * (lam - ε / 2)) ^ 2 - lam ^ 2))
      (((1 + σ) * (lam - ε / 2) - lam - ε / 2) * (c - 2 * lam + δ) +
      2 * lam * ((1 + σ) * (lam - ε / 2) - lam) - (1 + σ) * (R + (lam - ε / 2) ^ 2) + lam * c)
    linarith
  · have := min_le_right (((1 + σ) * (lam - ε / 2) - lam - ε / 2) * (c - 2 * lam + δ) +
      2 * lam * ((1 + σ) * (lam - ε / 2) - lam) - (((1 + σ) * (lam - ε / 2)) ^ 2 - lam ^ 2))
      (((1 + σ) * (lam - ε / 2) - lam - ε / 2) * (c - 2 * lam + δ) +
      2 * lam * ((1 + σ) * (lam - ε / 2) - lam) - (1 + σ) * (R + (lam - ε / 2) ^ 2) + lam * c)
    linarith

/-- The exponent of the remainder: with `x = Y + 2λt`, `Y ≥ (c − 2λ + δ)t`,
`eY + λ(x − ct) + ρt − νx ≤ −Δt`. -/
theorem remainder_exponent_le {lam c δ e ν ρ Δ Y x t : ℝ} (ht : 0 ≤ t) (hY : Y = x - 2 * lam * t)
    (hYlow : (c - 2 * lam + δ) * t ≤ Y) (hνe : 0 ≤ ν - lam - e)
    (hρΔ : ρ ≤ (ν - lam - e) * (c - 2 * lam + δ) + 2 * lam * (ν - lam) + lam * c - Δ) :
    e * Y + lam * (x - c * t) + ρ * t - ν * x ≤ -Δ * t := by
  have hex : e * Y + lam * (x - c * t) + ρ * t - ν * x =
      -((ν - lam - e) * Y) - 2 * lam * (ν - lam) * t + (ρ - lam * c) * t := by
    rw [hY]; ring
  rw [hex]
  nlinarith [mul_le_mul_of_nonneg_left hYlow hνe, mul_le_mul_of_nonneg_right hρΔ ht]

/-! ## Bouin–Lam–Wu Lemma B.2(i): Lam–Wu Proposition 3.1 combined with Lemma B.1 -/

/-- **Bouin–Lam–Wu, Lemma B.2(i)** (arXiv:2610.26702), whose proof combines Lam–Wu,
Proposition 3.1 (arXiv:2509.11521; here `f(w) = w(1 − a − w)`, `R = 1 − a`), with Lemma B.1.
Let `0 < a < 1`, `λ ∈ (0, √(1−a)]`, `x₀ ≥ 1`, `ψ₀` bounded measurable with `ψ₀ ≥ 0`,
`liminf_{x→−∞} ψ₀ > 0`, `ψ₀(x) = x^q e^{−λx}` for `x ≥ x₀`, and `w` the solution of
`w_t − w_xx = w(1 − a − w)`, `w(0) = ψ₀` (class `IsShiftSolution` with the constant environment
`1 − a`; the shift `s` plays no role). Then for each `δ > 0`,
`lim_{t→∞} sup_{x ≥ (c_λ + δ)t} |(x − 2λt)^{−q} e^{λ(x − c_λ t)} w(t, x) − 1| = 0`. -/
theorem logistic_rightTail_asymptotics {a q lam x₀ : ℝ} {s ψ₀ : ℝ → ℝ} {w : ℝ × ℝ → ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hlam : 0 < lam) (hlam1 : lam ≤ Real.sqrt (1 - a))
    (hx₀ : 1 ≤ x₀) (hmeas : Measurable ψ₀) (hnn : ∀ x, 0 ≤ ψ₀ x)
    (hbdd : BddAbove (Set.range ψ₀)) (hleft : ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in atBot, c ≤ ψ₀ x)
    (htail : ∀ x, x₀ ≤ x → ψ₀ x = x ^ q * Real.exp (-(lam * x)))
    (hw : IsShiftSolution (fun _ => 1 - a) s ψ₀ w) (δ : ℝ) (hδ : 0 < δ) :
    ∀ ε > 0, ∃ T, ∀ t, T ≤ t → ∀ x, (cLam a lam + δ) * t ≤ x →
      |(x - 2 * lam * t) ^ (-q) * Real.exp (lam * (x - cLam a lam * t)) * w (t, x) - 1| ≤ ε := by
  intro ε hε
  obtain ⟨R, hRdef⟩ : ∃ R, R = 1 - a := ⟨_, rfl⟩
  rw [← hRdef] at hlam1
  have hw' : IsShiftSolution (fun _ => R) s ψ₀ w := hRdef ▸ hw
  have hR : 0 < R := by rw [hRdef]; linarith
  obtain ⟨c, hcdef⟩ : ∃ c, c = cLam a lam := ⟨_, rfl⟩
  have hlc : lam * c = lam ^ 2 + R := by rw [hcdef, hRdef]; unfold cLam; field_simp
  have hlam2 : lam ^ 2 ≤ R := by
    have := pow_le_pow_left₀ hlam.le hlam1 2
    rwa [Real.sq_sqrt hR.le] at this
  have hc2 : 2 * lam ≤ c := by nlinarith
  obtain ⟨M₀, hM₀⟩ := hbdd
  have hM₀' : ∀ x, ψ₀ x ≤ M₀ := fun x => hM₀ ⟨x, rfl⟩
  -- the linear part: Lemma B.1
  obtain ⟨T₁, hT₁⟩ := (linearHeat_rightTail_asymptotics (ψ := fun p => Real.exp ((1 - a) * p.1) *
      ∫ z, heatKernel p.1 (p.2 - z) * ψ₀ z) ha0 ha1 hlam (hRdef ▸ hlam1) hx₀ hmeas hnn
      ⟨M₀, hM₀⟩ hleft htail (fun _ _ _ => rfl) δ hδ).1 (ε / 2) (by linarith)
  -- Duhamel's formula
  obtain ⟨N, hN, hum, hub, hdu⟩ := logistic_eq_linearHeat_sub_remainder hR hmeas hnn hM₀' hw'
  -- the exponents
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = δ / (δ + lam) := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσdef]; positivity
  have hσ1 : σ ≤ 1 := by rw [hσdef, div_le_one (by linarith)]; linarith
  have hσδ : σ * lam < δ := by
    rw [hσdef, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
  obtain ⟨e, Δ, he, hel, hΔ0, heh, hρ1, hρ2⟩ := exists_remainder_exponents hlam hc2 hlc hσ0 hσδ
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = lam - e := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = (1 + σ) * μ := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = max (R + ν ^ 2) ((1 + σ) * (R + μ ^ 2)) := ⟨_, rfl⟩
  rw [← hμ, ← hν] at hρ1 heh
  rw [← hμ, ← hν] at hρ2
  have hρΔ : ρ ≤ (ν - lam - e) * (c - 2 * lam + δ) + 2 * lam * (ν - lam) + lam * c - Δ := by
    rw [hρ]; exact max_le hρ1 hρ2
  -- bounds on the linear solution and on the remainder
  obtain ⟨C₀, hC₀, hψb⟩ := linearHeat_le_exp_of_tail (R := R) hx₀ (show 0 < μ by rw [hμ]; linarith)
    (show μ < lam by rw [hμ]; linarith) hmeas hnn hM₀' htail
  have hu : ∀ τ z, 0 < τ → posTime.indicator w (τ, z) ≤
      C₀ * Real.exp ((R + μ ^ 2) * τ - μ * z) := by
    intro τ z hτ
    rw [posTime_indicator_of_pos hτ, hdu τ z hτ]
    have := logisticRemainder_nonneg (R := R) (x := z) (u := posTime.indicator w) hτ.le
    linarith [hψb τ z hτ]
  obtain ⟨K, hK⟩ : ∃ K, K = Real.exp ((1 + σ) * Real.log C₀ + (1 - σ) * Real.log N) :=
    ⟨_, rfl⟩
  have hI : ∀ t x, 0 < t → ∫ τ in (0 : ℝ)..t, Real.exp (R * (t - τ)) *
      ∫ z, heatKernel (t - τ) (x - z) * posTime.indicator w (τ, z) ^ 2 ≤
        t * (K * Real.exp (ρ * t - ν * x)) := by
    intro t x ht
    rw [hK, hν]
    exact logisticRemainder_le hN hC₀ hσ0.le hσ1 hum hub hu
        (by rw [hρ, ← hν]; exact le_max_left _ _)
      (by rw [hρ]; exact le_max_right _ _) ht x
  obtain ⟨Cq, hCq, hCqb⟩ := exists_rpow_le_mul_exp (-q) he
  have hK0 : 0 < K := by rw [hK]; exact Real.exp_pos _
  -- `K Cq t e^{−Δt} → 0`
  have hlim : Tendsto (fun t : ℝ => K * Cq * (t ^ (1 : ℝ) * Real.exp (-Δ * t))) atTop
      (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 Δ hΔ0).const_mul (K * Cq)
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 (ε / 2) (by linarith))
  refine ⟨max (max T₁ T₂) (max 1 (1 / δ)), fun t ht x hx => ?_⟩
  rw [← hcdef] at hx ⊢
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have htδ : 1 / δ ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  have hT₁t : T₁ ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have hT₂t : T₂ ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have ht0 : 0 < t := by linarith
  obtain ⟨Y, hY⟩ : ∃ Y, Y = x - 2 * lam * t := ⟨_, rfl⟩
  have hYlow : (c - 2 * lam + δ) * t ≤ Y := by rw [hY]; nlinarith
  have hY1 : 1 ≤ Y := by
    have : 1 ≤ δ * t := by rwa [div_le_iff₀ hδ, mul_comm] at htδ
    nlinarith
  have hY0 : 0 < Y := by linarith
  obtain ⟨P, hP⟩ : ∃ P, P = Y ^ (-q) * Real.exp (lam * (x - c * t)) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  -- the linear part
  have hlin := hT₁ t hT₁t x (by
    have := mul_le_mul_of_nonneg_right hc2 ht0.le
    have h' : (2 * lam + δ) * t = 2 * lam * t + δ * t := by ring
    have h'' : (c + δ) * t = c * t + δ * t := by ring
    linarith)
  -- the remainder
  obtain ⟨I, hIdef⟩ : ∃ I, I = ∫ τ in (0 : ℝ)..t, Real.exp (R * (t - τ)) *
      ∫ z, heatKernel (t - τ) (x - z) * posTime.indicator w (τ, z) ^ 2 := ⟨_, rfl⟩
  have hI0 : 0 ≤ I := hIdef ▸ logisticRemainder_nonneg ht0.le
  have hνe : 0 ≤ ν - lam - e := by linarith
  have hPI : P * I ≤ K * Cq * (t ^ (1 : ℝ) * Real.exp (-Δ * t)) := by
    have h1 : P * I ≤ Cq * Real.exp (e * Y) * Real.exp (lam * (x - c * t)) *
        (t * (K * Real.exp (ρ * t - ν * x))) := by
      rw [hP]
      refine mul_le_mul ?_ (hIdef ▸ hI t x ht0) hI0 (by positivity)
      exact mul_le_mul_of_nonneg_right (hCqb Y hY1) (Real.exp_pos _).le
    have h2 : Cq * Real.exp (e * Y) * Real.exp (lam * (x - c * t)) *
        (t * (K * Real.exp (ρ * t - ν * x))) =
        K * Cq * t * Real.exp (e * Y + lam * (x - c * t) + ρ * t - ν * x) := by
      simp only [Real.exp_sub, Real.exp_add]; ring
    have h3 := remainder_exponent_le ht0.le hY hYlow hνe hρΔ
    rw [h2] at h1
    refine h1.trans ?_
    rw [Real.rpow_one, ← mul_assoc]
    gcongr
  have hw2 : w (t, x) = Real.exp ((1 - a) * t) * (∫ z, heatKernel t (x - z) * ψ₀ z) - I := by
    rw [hdu t x ht0, hIdef, hRdef]; rfl
  have hsplit : (x - 2 * lam * t) ^ (-q) * Real.exp (lam * (x - c * t)) * w (t, x) - 1 =
      ((x - 2 * lam * t) ^ (-q) * Real.exp (lam * (x - c * t)) *
        (Real.exp ((1 - a) * t) * ∫ z, heatKernel t (x - z) * ψ₀ z) - 1) - P * I := by
    rw [hw2, hP, hY]; ring
  rw [hsplit]
  have hPI0 : 0 ≤ P * I := mul_nonneg hP0 hI0
  have hrem := hT₂ t hT₂t
  rw [hcdef]
  calc _ ≤ |(x - 2 * lam * t) ^ (-q) * Real.exp (lam * (x - cLam a lam * t)) *
        (Real.exp ((1 - a) * t) * ∫ z, heatKernel t (x - z) * ψ₀ z) - 1| + |P * I| :=
        abs_sub _ _
    _ ≤ ε / 2 + ε / 2 := by
        gcongr
        rw [abs_of_nonneg hPI0]; linarith
    _ = ε := by ring

end ReactionDiffusionLib.LamWu
