/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.GirardinLam.Internal.Rescale
public import Mathlib.Analysis.SpecialFunctions.Exp
import ReactionDiffusionLib.Papers.GirardinLam.Internal.SpeedUpperSemicont
import ReactionDiffusionLib.Papers.GirardinLam.Internal.WaveFacts
import ReactionDiffusionLib.Competition.Internal.Wave.NonnegWave
import ReactionDiffusionLib.LVTravelingWaves.FasterWaveExistence
import ReactionDiffusionLib.LVTravelingWaves.StrictMonoOfMonotoneWave
import ReactionDiffusionLib.LVTravelingWaves.LVWaveSpeedTailBounds

/-!
# Slow-tail waves of the `F_δ` systems

L. Girardin, K.-Y. Lam, *Invasion of open space by two competitors*,
Proc. London Math. Soc. 2019 (arXiv:1803.00454v5), §4.1.5 and Lemma 4.1 ("Let `c > c_LLW` and
`(φ, ψ)` be a profile … Then … `φ(ξ) = A e^{−λ(c)ξ} + h.o.t.` as `ξ → +∞`").

Lean route (differs from the paper's): the slow decay is not proved for every wave, only for a
chosen one. If the Lotka–Volterra system has a nonnegative wave of speed `c₀ < c` (`b > 1`),
then for all small `δ > 0` the `F_δ` system
`(u, v) ↦ (u(1 + δ − u − av), rv(1 − 2δ − v − bu))` has a strictly monotone wave of speed `c`
with `κ e^{−λ_δ ξ} ≤ φ(ξ) ≤ C e^{−λ_δ ξ}` on a right half-line, where `λ_δ` is the smaller root
of `λ² − cλ + (1 + δ − (1 − 2δ)a) = 0` (`deltaLam`). The wave of the rescaled system at a speed
below `c/√(1 + δ)` comes from
`exists_lvWave_of_params_near`, the slow-tail wave from the
library's `exists_fasterWave_of_one_lt`, strict monotonicity from `lvWave_deriv_strict_of_monotone`.

## Main definitions

* `GirardinLam.Internal.deltaLam`: the decay rate `λ_δ(c)`.

## Main statements

* `GirardinLam.Internal.exists_slowTail_lvDeltaWave`
-/

@[expose] public section

namespace GirardinLam.Internal

open Set Filter Topology ReactionDiffusionLib ReactionDiffusionLib.Competition.Internal.Wave

/-- The decay rate `λ_δ(c) = (c − √(c² − 4(1 + δ − (1 − 2δ)a)))/2` of the slow `F_δ` waves
(§4.1.3: `λ_δ` is `λ` with `1 − a` replaced by `(1 + δ)(1 − a_δ)`). -/
noncomputable def deltaLam (a δ c : ℝ) : ℝ :=
  (c - Real.sqrt (c ^ 2 - 4 * (1 + δ - (1 - 2 * δ) * a))) / 2

theorem deltaLam_zero (a c : ℝ) : deltaLam a 0 c = (c - Real.sqrt (c ^ 2 - 4 * (1 - a))) / 2 := by
  simp [deltaLam]

/-- `λ_δ(c)` is a root of `λ² − cλ + (1 + δ − (1 − 2δ)a) = 0`. -/
theorem deltaLam_char {a δ c : ℝ} (h : 4 * (1 + δ - (1 - 2 * δ) * a) ≤ c ^ 2) :
    deltaLam a δ c ^ 2 - c * deltaLam a δ c + (1 + δ - (1 - 2 * δ) * a) = 0 := by
  have hs : Real.sqrt (c ^ 2 - 4 * (1 + δ - (1 - 2 * δ) * a)) ^ 2 =
      c ^ 2 - 4 * (1 + δ - (1 - 2 * δ) * a) := Real.sq_sqrt (by linarith)
  unfold deltaLam
  nlinarith [hs]

/-- `λ_δ(c) > 0` when `1 + δ − (1 − 2δ)a > 0` and `c > 0`. -/
theorem deltaLam_pos {a δ c : ℝ} (hK : 0 < 1 + δ - (1 - 2 * δ) * a) (hc : 0 < c) :
    0 < deltaLam a δ c := by
  unfold deltaLam
  have h1 : Real.sqrt (c ^ 2 - 4 * (1 + δ - (1 - 2 * δ) * a)) < c := by
    rw [Real.sqrt_lt' hc]
    linarith
  linarith

theorem continuous_deltaLam (a c : ℝ) : Continuous fun δ => deltaLam a δ c := by
  unfold deltaLam
  fun_prop

/-- `√(1 + δ) · λ(a_δ, c/√(1 + δ)) = λ_δ(c)`: the decay rate in the original variables. -/
theorem sqrt_mul_lam_eq {a δ c : ℝ} (hδ₁ : -1 < δ) :
    Real.sqrt (1 + δ) * ((c / Real.sqrt (1 + δ) -
      Real.sqrt ((c / Real.sqrt (1 + δ)) ^ 2 - 4 * (1 - deltaA a δ))) / 2) = deltaLam a δ c := by
  have h1 : 0 < 1 + δ := by linarith
  have hs := sqrt_one_add_pos hδ₁
  have hss : Real.sqrt (1 + δ) ^ 2 = 1 + δ := Real.sq_sqrt h1.le
  have e : (c / Real.sqrt (1 + δ)) ^ 2 - 4 * (1 - deltaA a δ) =
      (c ^ 2 - 4 * (1 + δ - (1 - 2 * δ) * a)) / (1 + δ) := by
    rw [div_pow, hss, deltaA]
    field_simp
  rw [e, Real.sqrt_div' _ h1.le]
  unfold deltaLam
  field_simp

/-- **Slow-tail wave of `F_δ`.** If the Lotka–Volterra system (`b > 1`) has a nonnegative wave of
speed `c₀ < c`, then for every small `δ > 0` the `F_δ` system has a wave `(φ, ψ)` of speed `c` with
`φ' < 0 < ψ'`, `0 < φ < 1 + δ`, `0 < ψ < 1 − 2δ`, and the slow decay
`κ e^{−λ_δ ξ} ≤ φ(ξ) ≤ C e^{−λ_δ ξ}` for `ξ ≥ ξs`. -/
theorem exists_slowTail_lvDeltaWave {d r a b : ℝ} (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a)
    (ha₁ : a < 1) (hb : 1 < b) {c₀ c : ℝ} (hc : c₀ < c)
    (h₀ : ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c₀ U V ∧ ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ φ ψ : ℝ → ℝ, IsLVDeltaWave d r a b δ c φ ψ ∧
      (∀ ξ, deriv φ ξ < 0 ∧ 0 < deriv ψ ξ) ∧
      (∀ ξ, 0 < φ ξ ∧ φ ξ < 1 + δ ∧ 0 < ψ ξ ∧ ψ ξ < 1 - 2 * δ) ∧
      ∃ κ C ξs : ℝ, 0 < κ ∧ ∀ ξ, ξs ≤ ξ →
        κ * Real.exp (-(deltaLam a δ c * ξ)) ≤ φ ξ ∧
          φ ξ ≤ C * Real.exp (-(deltaLam a δ c * ξ)) := by
  have hb0 : 0 < b := by linarith
  set c₁ := (c₀ + c) / 2 with hc₁
  obtain ⟨ρ, hρ, hnear⟩ := exists_lvWave_of_params_near hd hr ha₀ ha₁ hb
    (show c₀ < c₁ by linarith) h₀
  -- `c/√(1 + δ) > c₁` for small `δ`
  have hcont : ContinuousAt (fun δ : ℝ => c / Real.sqrt (1 + δ)) 0 :=
    ContinuousAt.div continuousAt_const (by fun_prop) (by simp)
  have hspeed : ∀ᶠ δ in 𝓝 (0 : ℝ), c₁ < c / Real.sqrt (1 + δ) :=
    hcont.eventually (lt_mem_nhds (by simp; linarith))
  have hsmall : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < 1 / 2 := gt_mem_nhds (by norm_num)
  filter_upwards [nhdsWithin_le_nhds ((eventually_delta_params_near r a b hρ).and
    (hspeed.and hsmall)), self_mem_nhdsWithin] with δ ⟨⟨hrδ, haδ, hbδ⟩, hspδ, hδ₂⟩ (hδ₀ : 0 < δ)
  have hδ₁ : -1 < δ := by linarith
  have hr' := deltaR_pos hr hδ₁ hδ₂
  have ha' := deltaA_pos ha₀ hδ₁ hδ₂
  have ha1' := deltaA_lt_one ha₀ ha₁ hδ₀.le
  have hb' := one_lt_deltaB hb hδ₀.le hδ₂
  obtain ⟨U₀, V₀, hw₀, hn₀, hm₀⟩ := hnear _ _ _ hrδ haδ hbδ
  have hc₁a := lvWave_two_mul_sqrt_le ha' ha1' (by linarith) hw₀ hn₀
  set ĉ := c / Real.sqrt (1 + δ) with hĉ
  set D := ĉ ^ 2 - 4 * (1 - deltaA a δ) with hD
  have hsq1 : Real.sqrt (1 - deltaA a δ) ^ 2 = 1 - deltaA a δ := Real.sq_sqrt (by linarith)
  have hc₁0 : 0 ≤ c₁ := le_trans (by positivity) hc₁a
  have hDpos : 0 < D := by
    rw [hD]
    nlinarith [Real.sqrt_nonneg (1 - deltaA a δ)]
  have hsD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hDpos.le
  have hsDpos : 0 < Real.sqrt D := Real.sqrt_pos.2 hDpos
  have hĉ0 : 0 < ĉ := by linarith
  have hsDlt : Real.sqrt D < ĉ := by
    rw [Real.sqrt_lt' hĉ0, hD]
    linarith
  obtain ⟨β₀, hβ₀, hwave⟩ := LV.exists_fasterWave_of_one_lt (lam := (ĉ - Real.sqrt D) / 2)
    (Lam := (ĉ + Real.sqrt D) / 2) hd hr' ha' ha1' hb' hspδ (by ring)
    (by nlinarith [hsD]) (by linarith) (by linarith) hw₀ hm₀
  obtain ⟨U, V, hw, hUa, hVm, hbd, κ, C, ξs, hκ, htail⟩ := hwave _ le_rfl hβ₀.le
  have hmono := LV.lvWave_deriv_strict_of_monotone hd hr' ha'.le ha1' (by linarith) hw hUa hVm
  obtain ⟨-, -, hUb, hVb⟩ := LV.lvWave_bounds hw hmono
  have hus : lvUStar (deltaA a δ) (deltaB b δ) = 1 := by simp [lvUStar, hb'.le]
  have hvs : lvVStar (deltaA a δ) (deltaB b δ) = 0 := by simp [lvVStar, hb'.le]
  rw [hus] at hUb
  rw [hvs] at hVb
  have hs := sqrt_one_add_pos hδ₁
  have h1 : 0 < 1 + δ := by linarith
  have h2 : 0 < 1 - 2 * δ := by linarith
  refine ⟨unrescaleU δ U, unrescaleV δ V, (isLVWave_rescale_iff hδ₁ hδ₂).2 ?_, fun ξ => ?_,
    fun ξ => ?_, (1 + δ) * κ, (1 + δ) * C, ξs / Real.sqrt (1 + δ), by positivity,
    fun ξ hξ => ?_⟩
  · rw [rescaleU_unrescaleU hδ₁, rescaleV_unrescaleV hδ₁ hδ₂]
    exact hw
  · refine ⟨(deriv_rescaleU_neg_iff hδ₁).1 ?_ ξ, (deriv_rescaleV_pos_iff hδ₁ hδ₂).1 ?_ ξ⟩
    · rw [rescaleU_unrescaleU hδ₁]; exact fun x => (hmono x).1
    · rw [rescaleV_unrescaleV hδ₁ hδ₂]; exact fun x => (hmono x).2
  · simp only [unrescaleU, unrescaleV]
    obtain ⟨u0, u1⟩ := hUb (Real.sqrt (1 + δ) * ξ)
    obtain ⟨v0, v1⟩ := hVb (Real.sqrt (1 + δ) * ξ)
    refine ⟨mul_pos h1 u0, ?_, mul_pos h2 v0, ?_⟩
    · nlinarith
    · nlinarith
  · have hξ' : ξs ≤ Real.sqrt (1 + δ) * ξ := by
      rw [div_le_iff₀ hs] at hξ; linarith
    obtain ⟨t1, t2⟩ := htail _ hξ'
    have e : (ĉ - Real.sqrt D) / 2 * (Real.sqrt (1 + δ) * ξ) = deltaLam a δ c * ξ := by
      rw [← sqrt_mul_lam_eq (a := a) (c := c) hδ₁]
      ring
    rw [e] at t1 t2
    simp only [unrescaleU, mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left t1 h1.le, mul_le_mul_of_nonneg_left t2 h1.le⟩

end GirardinLam.Internal

end
