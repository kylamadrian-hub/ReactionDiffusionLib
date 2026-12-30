/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.GirardinLam.Internal.Rescale
import ReactionDiffusionLib.Competition.ExistsMinimalLVWaveSpeed

/-!
# Waves of the `F_δ` systems: existence for all speeds above a least one

L. Girardin, K.-Y. Lam, *Invasion of open space by two competitors*, Proc. London Math. Soc. 2019
(arXiv:1803.00454v5), §4.1.4: "`c_LLW^δ = √(1 + δ) ĉ_LLW^δ`, where `ĉ_LLW^δ` is the minimal wave
speed of (1.1) where `(r, a, b)` is replaced by `((1 − 2δ)r/(1 + δ), a_δ, (1 + δ)b/(1 − 2δ))`. As
such, `c_LLW^δ` satisfies `2√((1 − a_δ)(1 + δ)) ≤ c_LLW^δ ≤ 2√(1 + δ)`", and §4.1.5 (existence of
component-wise monotonic profiles for all `c ≥ c_LLW^δ`).

## Main statements

* `GirardinLam.Internal.exists_strictMono_lvWave_of_nn`
* `GirardinLam.Internal.exists_nn_lvDeltaWave_iff`, `exists_strictMono_lvDeltaWave_iff`
* `GirardinLam.Internal.exists_minimal_lvDeltaWave_speed`
* `GirardinLam.Internal.exists_strictMono_lvDeltaWave_of_nn`
-/

public section

namespace GirardinLam.Internal

open ReactionDiffusionLib

/-- If there is a nonnegative wave of speed `c'`, then for every `c ≥ c'` there is a nonnegative
wave of speed `c` with `U' < 0 < V'`. -/
theorem exists_strictMono_lvWave_of_nn {d r a b : ℝ} (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a)
    (ha₁ : a < 1) (hb₀ : 0 < b) {c' c : ℝ}
    (h : ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c' U V ∧ ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ)
    (hc : c' ≤ c) :
    ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c U V ∧ (∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) ∧
      ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ := by
  obtain ⟨cStar, -, -, hex, hmin⟩ := Competition.exists_minimal_lvWave_speed hd hr ha₀ ha₁ hb₀
  obtain ⟨U, V, hw, hn⟩ := h
  exact hex c ((hmin c' U V hw hn).trans hc)

/-- Nonnegative waves of the `F_δ` system at speed `c` correspond to nonnegative waves of the
rescaled system at speed `c/√(1 + δ)`. -/
theorem exists_nn_lvDeltaWave_iff {d r a b δ c : ℝ} (hδ₁ : -1 < δ) (hδ₂ : δ < 1 / 2) :
    (∃ U V : ℝ → ℝ, IsLVDeltaWave d r a b δ c U V ∧ ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) ↔
      ∃ U V : ℝ → ℝ, IsLVTravelingWave d (deltaR r δ) (deltaA a δ) (deltaB b δ)
        (c / Real.sqrt (1 + δ)) U V ∧ ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ := by
  constructor
  · rintro ⟨U, V, hw, hn⟩
    exact ⟨rescaleU δ U, rescaleV δ V, (isLVWave_rescale_iff hδ₁ hδ₂).1 hw, fun ξ =>
      ⟨(rescaleU_nonneg_iff hδ₁).2 (fun x => (hn x).1) ξ,
        (rescaleV_nonneg_iff hδ₁ hδ₂).2 (fun x => (hn x).2) ξ⟩⟩
  · rintro ⟨U, V, hw, hn⟩
    refine ⟨unrescaleU δ U, unrescaleV δ V, (isLVWave_rescale_iff hδ₁ hδ₂).2 ?_, fun x =>
      ⟨(rescaleU_nonneg_iff hδ₁).1 ?_ x, (rescaleV_nonneg_iff hδ₁ hδ₂).1 ?_ x⟩⟩
    · rw [rescaleU_unrescaleU hδ₁, rescaleV_unrescaleV hδ₁ hδ₂]
      exact hw
    · rw [rescaleU_unrescaleU hδ₁]
      exact fun ξ => (hn ξ).1
    · rw [rescaleV_unrescaleV hδ₁ hδ₂]
      exact fun ξ => (hn ξ).2

/-- The same for nonnegative waves with `U' < 0 < V'`. -/
theorem exists_strictMono_lvDeltaWave_iff {d r a b δ c : ℝ} (hδ₁ : -1 < δ) (hδ₂ : δ < 1 / 2) :
    (∃ U V : ℝ → ℝ, IsLVDeltaWave d r a b δ c U V ∧ (∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) ∧
        ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ) ↔
      ∃ U V : ℝ → ℝ, IsLVTravelingWave d (deltaR r δ) (deltaA a δ) (deltaB b δ)
        (c / Real.sqrt (1 + δ)) U V ∧ (∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) ∧
        ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ := by
  constructor
  · rintro ⟨U, V, hw, hn, hm⟩
    exact ⟨rescaleU δ U, rescaleV δ V, (isLVWave_rescale_iff hδ₁ hδ₂).1 hw, fun ξ =>
      ⟨(rescaleU_nonneg_iff hδ₁).2 (fun x => (hn x).1) ξ,
        (rescaleV_nonneg_iff hδ₁ hδ₂).2 (fun x => (hn x).2) ξ⟩, fun ξ =>
      ⟨(deriv_rescaleU_neg_iff hδ₁).2 (fun x => (hm x).1) ξ,
        (deriv_rescaleV_pos_iff hδ₁ hδ₂).2 (fun x => (hm x).2) ξ⟩⟩
  · rintro ⟨U, V, hw, hn, hm⟩
    refine ⟨unrescaleU δ U, unrescaleV δ V, (isLVWave_rescale_iff hδ₁ hδ₂).2 ?_, fun x =>
      ⟨(rescaleU_nonneg_iff hδ₁).1 ?_ x, (rescaleV_nonneg_iff hδ₁ hδ₂).1 ?_ x⟩, fun x =>
      ⟨(deriv_rescaleU_neg_iff hδ₁).1 ?_ x, (deriv_rescaleV_pos_iff hδ₁ hδ₂).1 ?_ x⟩⟩
    · rw [rescaleU_unrescaleU hδ₁, rescaleV_unrescaleV hδ₁ hδ₂]
      exact hw
    · rw [rescaleU_unrescaleU hδ₁]
      exact fun ξ => (hn ξ).1
    · rw [rescaleV_unrescaleV hδ₁ hδ₂]
      exact fun ξ => (hn ξ).2
    · rw [rescaleU_unrescaleU hδ₁]
      exact fun ξ => (hm ξ).1
    · rw [rescaleV_unrescaleV hδ₁ hδ₂]
      exact fun ξ => (hm ξ).2

/-- **The least wave speed `c_LLW^δ` of the `F_δ` system** (§4.1.4–4.1.5). For `δ ∈ (−1, 1/2)`
with `a_δ < 1` there is `c_δ` with `2√((1 − a_δ)(1 + δ)) ≤ c_δ ≤ 2√(1 + δ)` such that for every
`c ≥ c_δ` the `F_δ` system has a nonnegative wave of speed `c` with `U' < 0 < V'`, and every
nonnegative wave of the `F_δ` system has speed `≥ c_δ`. -/
theorem exists_minimal_lvDeltaWave_speed {d r a b δ : ℝ} (hd : 0 < d) (hr : 0 < r)
    (ha₀ : 0 < a) (hb₀ : 0 < b) (hδ₁ : -1 < δ) (hδ₂ : δ < 1 / 2) (ha' : deltaA a δ < 1) :
    ∃ cδ : ℝ, 2 * Real.sqrt ((1 - deltaA a δ) * (1 + δ)) ≤ cδ ∧ cδ ≤ 2 * Real.sqrt (1 + δ) ∧
      (∀ c : ℝ, cδ ≤ c → ∃ U V : ℝ → ℝ, IsLVDeltaWave d r a b δ c U V ∧
        (∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) ∧ ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ) ∧
      ∀ (c : ℝ) (U V : ℝ → ℝ), IsLVDeltaWave d r a b δ c U V → (∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) →
        cδ ≤ c := by
  have hs := sqrt_one_add_pos hδ₁
  obtain ⟨cHat, h1, h2, hex, hmin⟩ := Competition.exists_minimal_lvWave_speed hd
    (deltaR_pos hr hδ₁ hδ₂) (deltaA_pos ha₀ hδ₁ hδ₂) ha' (deltaB_pos hb₀ hδ₁ hδ₂)
  refine ⟨cHat * Real.sqrt (1 + δ), ?_, ?_, fun c hc => ?_, fun c U V hw hn => ?_⟩
  · rw [Real.sqrt_mul (by linarith), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 hs.le
  · exact mul_le_mul_of_nonneg_right h2 hs.le
  · exact (exists_strictMono_lvDeltaWave_iff hδ₁ hδ₂).2 (hex _ ((le_div_iff₀ hs).2 hc))
  · obtain ⟨U', V', hw', hn'⟩ := (exists_nn_lvDeltaWave_iff hδ₁ hδ₂).1 ⟨U, V, hw, hn⟩
    exact (le_div_iff₀ hs).1 (hmin _ U' V' hw' hn')

/-- If the `F_δ` system has a nonnegative wave of speed `c'`, then for every `c ≥ c'` it has a
nonnegative wave of speed `c` with `U' < 0 < V'`. -/
theorem exists_strictMono_lvDeltaWave_of_nn {d r a b δ : ℝ} (hd : 0 < d) (hr : 0 < r)
    (ha₀ : 0 < a) (hb₀ : 0 < b) (hδ₁ : -1 < δ) (hδ₂ : δ < 1 / 2) (ha' : deltaA a δ < 1)
    {c' c : ℝ} (h : ∃ U V : ℝ → ℝ, IsLVDeltaWave d r a b δ c' U V ∧ ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ)
    (hc : c' ≤ c) :
    ∃ U V : ℝ → ℝ, IsLVDeltaWave d r a b δ c U V ∧ (∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) ∧
      ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ := by
  obtain ⟨cδ, -, -, hex, hmin⟩ := exists_minimal_lvDeltaWave_speed hd hr ha₀ hb₀ hδ₁ hδ₂ ha'
    (b := b)
  obtain ⟨U, V, hw, hn⟩ := h
  exact hex c ((hmin c' U V hw hn).trans hc)

end GirardinLam.Internal

end
