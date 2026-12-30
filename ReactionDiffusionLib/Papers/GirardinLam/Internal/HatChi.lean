/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.GirardinLam.Internal.KPPHalfWave
import ReactionDiffusionLib.Foundations.LinearODETools.ExpC2SecondDerivTest

/-!
# The auxiliary profile `χ̂` used in place of `χ_c` in §4.5.1

L. Girardin, K.-Y. Lam, *Invasion of open space by two competitors*, Proc. London Math. Soc. 2019
(arXiv:1803.00454v5), §4.5.1 (Lemma 4.18). Our route differs from the paper's: the profile `χ_c` of
§4.1.11 is replaced by `χ̂` (see `docs/ERRATA-AND-DEVIATIONS.md`). For `0 < λ` and `λ² < k`, `χ̂` is
the KPP wave of `u_t = u_xx + u(k − u)` at speed `c' = λ + k/λ` (`hatSpeed`), normalised by
`χ̂(0) = k/2`. Its decay rate is exactly `λ` (`kppLam k c' = λ`, the smaller root of
`m² − c'm + k = 0`), and `−χ̂' ≤ λχ̂` everywhere (`h = λχ̂ + χ̂'` solves `h' + (k/λ)h = χ̂² > 0` and
`h(−∞) = 0`). Moved at a speed `c ≥ c'` with `(c − c')λ = 1 − a − k`, i.e. `c = λ + (1 − a)/λ`, it
is a subsolution of `w_t − w_xx = w(1 − a − w)` (used in `SpeedUpSub`).

## Main definitions

* `GirardinLam.Internal.hatSpeed`, `GirardinLam.Internal.hatChi`

## Main statements

* `GirardinLam.Internal.hatChi_facts`
-/

@[expose] public section

namespace GirardinLam.Internal

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.KPP

/-- The speed `c' = λ + k/λ` of the profile `χ̂`. -/
noncomputable def hatSpeed (k lm : ℝ) : ℝ := lm + k / lm

/-- The profile `χ̂`: the normalised KPP wave of `u(k − u)` at speed `λ + k/λ`. -/
noncomputable def hatChi (k lm : ℝ) : ℝ → ℝ := kppHalfWave k (hatSpeed k lm)

theorem two_mul_sqrt_lt_hatSpeed {k lm : ℝ} (hlm : 0 < lm) (hk : lm ^ 2 < k) :
    2 * Real.sqrt k < hatSpeed k lm := by
  have hk0 : 0 < k := lt_of_le_of_lt (sq_nonneg lm) hk
  have hpos : 0 < hatSpeed k lm := by unfold hatSpeed; positivity
  have hsq : (hatSpeed k lm) ^ 2 - 4 * k = (k / lm - lm) ^ 2 := by
    unfold hatSpeed; field_simp; ring
  have hne : 0 < (k / lm - lm) ^ 2 := by
    have : lm < k / lm := by rw [lt_div_iff₀ hlm]; nlinarith
    positivity
  have hs : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk0.le
  nlinarith [Real.sqrt_nonneg k]

theorem kppLam_hatSpeed {k lm : ℝ} (hlm : 0 < lm) (hk : lm ^ 2 < k) :
    kppLam k (hatSpeed k lm) = lm := by
  have h1 : lm < k / lm := by rw [lt_div_iff₀ hlm]; nlinarith
  have hsq : (hatSpeed k lm) ^ 2 - 4 * k = (k / lm - lm) ^ 2 := by
    unfold hatSpeed; field_simp; ring
  unfold kppLam
  rw [hsq, Real.sqrt_sq (by linarith)]
  unfold hatSpeed
  ring

/-- **Properties of `χ̂`.** `C²`, `χ̂'' + c'χ̂' + χ̂(k − χ̂) = 0`, `0 < χ̂ < k`, strictly
decreasing, `χ̂(−∞) = k`, `−χ̂' ≤ λχ̂`, and `k₁ e^{−λξ} ≤ χ̂ ≤ K₁ e^{−λξ}` for `ξ ≥ ξ₀`. -/
theorem hatChi_facts {k lm : ℝ} (hlm : 0 < lm) (hk : lm ^ 2 < k) :
    ContDiff ℝ 2 (hatChi k lm) ∧
      (∀ ξ, deriv (deriv (hatChi k lm)) ξ + hatSpeed k lm * deriv (hatChi k lm) ξ +
        hatChi k lm ξ * (k - hatChi k lm ξ) = 0) ∧
      (∀ ξ, 0 < hatChi k lm ξ ∧ hatChi k lm ξ < k) ∧ StrictAnti (hatChi k lm) ∧
      Tendsto (hatChi k lm) atBot (𝓝 k) ∧
      (∀ ξ, -deriv (hatChi k lm) ξ ≤ lm * hatChi k lm ξ) ∧
      ∃ k₁ K₁ ξ₀ : ℝ, 0 < k₁ ∧ 0 < K₁ ∧ ∀ ξ, ξ₀ ≤ ξ →
        k₁ * exp (-(lm * ξ)) ≤ hatChi k lm ξ ∧ hatChi k lm ξ ≤ K₁ * exp (-(lm * ξ)) := by
  have hk0 : 0 < k := lt_of_le_of_lt (sq_nonneg lm) hk
  have hc := two_mul_sqrt_lt_hatSpeed hlm hk
  set c' := hatSpeed k lm with hc'
  have hc'0 : 0 < c' := lt_of_le_of_lt (by positivity) hc
  obtain ⟨hW, -⟩ := kppHalfWave_spec hk0 hc.le
  obtain ⟨hr, hneg, hanti⟩ := kppHalfWave_shape hk0 hc.le
  have hW' := hW
  obtain ⟨hC2, hode, hbot, -⟩ := hW'
  set χ := hatChi k lm with hχ
  change IsKPPTravelingWave k c' χ at hW
  change ContDiff ℝ 2 χ at hC2
  change ∀ ξ, c' * deriv χ ξ + deriv (deriv χ) ξ + χ ξ * (k - χ ξ) = 0 at hode
  change Tendsto χ atBot (𝓝 k) at hbot
  change ∀ x, 0 < χ x ∧ χ x < k at hr
  change ∀ x, deriv χ x < 0 at hneg
  change StrictAnti χ at hanti
  have hnd := kpp_wave_neg_deriv_le hk0 hc.le hW
  obtain ⟨hd1, hd2⟩ := ODE.hasDerivAt_of_contDiff_two hC2
  -- `h = λχ + χ'` is nonnegative
  set μ := k / lm with hμ
  have hcμ : c' = lm + μ := rfl
  set h : ℝ → ℝ := fun ξ => lm * χ ξ + deriv χ ξ with hh
  set g : ℝ → ℝ := fun ξ => exp (μ * ξ) * h ξ with hg
  have hg' : ∀ ξ, HasDerivAt g (exp (μ * ξ) * χ ξ ^ 2) ξ := by
    intro ξ
    have h1 : HasDerivAt h (lm * deriv χ ξ + deriv (deriv χ) ξ) ξ :=
      ((hd1 ξ).const_mul lm).add (hd2 ξ)
    have h2 : HasDerivAt (fun ξ => exp (μ * ξ)) (exp (μ * ξ) * μ) ξ := by
      have := ((hasDerivAt_id ξ).const_mul μ).exp
      simpa using this
    have := h2.mul h1
    refine this.congr_deriv ?_
    have e := hode ξ
    rw [hcμ] at e
    simp only [hh]
    have hlmμ : lm * μ = k := by rw [hμ]; field_simp
    linear_combination exp (μ * ξ) * e + (exp (μ * ξ) * χ ξ) * hlmμ
  have hgmono : StrictMono g := strictMono_of_hasDerivAt_pos hg' fun ξ => by
    have := (hr ξ).1
    positivity
  have hgbot : Tendsto g atBot (𝓝 0) := by
    have hB : ∀ ξ, |h ξ| ≤ lm * k + k / c' * k := by
      intro ξ
      have h1 := hnd ξ
      have h2 := hneg ξ
      have h3 := hr ξ
      rw [abs_le]
      have : k / c' * (k - χ ξ) ≤ k / c' * k :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      constructor <;> nlinarith
    have hexp : Tendsto (fun ξ => exp (μ * ξ)) atBot (𝓝 0) := by
      have : Tendsto (fun ξ => μ * ξ) atBot atBot :=
        tendsto_id.const_mul_atBot (by positivity)
      exact tendsto_exp_atBot.comp this
    have := hexp.mul_const (lm * k + k / c' * k)
    rw [zero_mul] at this
    refine squeeze_zero_norm (fun ξ => ?_) this
    rw [Real.norm_eq_abs, hg, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hB ξ) (exp_pos _).le
  have hgnn : ∀ ξ, 0 ≤ g ξ := by
    intro ξ
    refine le_of_tendsto hgbot ?_
    filter_upwards [eventually_le_atBot ξ] with s hs
    exact hgmono.monotone hs
  have hhnn : ∀ ξ, 0 ≤ h ξ := by
    intro ξ
    have := hgnn ξ
    rw [hg] at this
    exact nonneg_of_mul_nonneg_right (by simpa [mul_comm] using this) (exp_pos _)
  obtain ⟨k₁, K₁, ξ₀, hk₁, htail⟩ := wave_tail_supercritical hk0 hc hW
  rw [kppLam_hatSpeed hlm hk] at htail
  have hK₁ : 0 < K₁ := by
    obtain ⟨t1, t2⟩ := htail ξ₀ le_rfl
    have := (hr ξ₀).1
    by_contra hcon
    push Not at hcon
    have : K₁ * exp (-(lm * ξ₀)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcon (exp_pos _).le
    linarith
  exact ⟨hC2, fun ξ => by linarith [hode ξ], hr, hanti, hbot,
    fun ξ => by have := hhnn ξ; simp only [hh] at this; linarith,
    k₁, K₁, ξ₀, hk₁, hK₁, htail⟩

end GirardinLam.Internal

end
