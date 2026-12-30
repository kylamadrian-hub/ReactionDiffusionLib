/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmAA2
import ReactionDiffusionLib.Competition.ExistsMinimalLVWaveSpeed
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Lemma A.2 of part III: the reachable speeds

Q. Liu, S. Liu, K.-Y. Lam III (arXiv:1910.04217v2), Lemma A.2, case `a₂₃ < 1 − a₂₁`. With
`R = r₃(1 − a₃₂(1 − a₂₁))` and `λ(c) = (c − √(c² − 4d₃R))/(2d₃)` (the smaller root of
`d₃λ² − cλ + R`): for every speed `c` above some speed of a nonnegative wave of (1.11) (i.e.
`c > c_LLW`) with `λ(c)(ĉ − c) < μ`, the conclusion of Lemma A.2 holds on `[ct, ĉt]`
(`tendsto_u₃_zero_aa2_of_lt`). Every speed `c₁` of a nonnegative wave of (1.11) satisfies
`c₁ ≥ 2√(d₃R)` (`llwSpeeds3_sq_ge`), so `λ(c)` is a root.

## Main statements

* `LiuLiuLam.Internal.ThmAA2.llwSpeeds3_sq_ge`
* `LiuLiuLam.Internal.ThmAA2.tendsto_u₃_zero_aa2_of_lt`
-/

public section

namespace LiuLiuLam.Internal.ThmAA2

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  LiuLiuLam.III

/-- **Linear lower bound for the speeds of (1.11)**: `c₁ > 0` and
`4d₃r₃(1 − a₃₂(1 − a₂₁)) ≤ c₁²`. -/
theorem llwSpeeds3_sq_ge {d₃ r₃ a₂₁ a₂₃ a₃₂ : ℝ} (hd₃ : 0 < d₃) (hr₃ : 0 < r₃)
    (ha₂₁ : a₂₁ < 1) (ha₂₃ : 0 < a₂₃) (ha₃₂ : 0 < a₃₂) (ha₃₂₁ : a₃₂ * (1 - a₂₁) < 1) {c₁ : ℝ}
    (hc₁ : c₁ ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂) :
    0 < c₁ ∧ 4 * d₃ * (r₃ * (1 - a₃₂ * (1 - a₂₁))) ≤ c₁ ^ 2 := by
  have hκ : 0 < 1 - a₂₁ := by linarith
  obtain ⟨α, hα, hαd⟩ : ∃ α : ℝ, 0 < α ∧ d₃ * α ^ 2 = r₃ :=
    ⟨Real.sqrt (r₃ / d₃), Real.sqrt_pos.2 (div_pos hr₃ hd₃), by
      rw [Real.sq_sqrt (div_pos hr₃ hd₃).le]; field_simp⟩
  have hσ : 0 < d₃ * α := mul_pos hd₃ hα
  obtain ⟨U₁, V₁, hW₁, hn₁⟩ := std_wave_of_llwSpeeds3 hd₃ hκ hα hαd hc₁
  obtain ⟨cS, hcS1, -, -, hmin⟩ := exists_minimal_lvWave_speed (d := 1 / d₃)
    (r := (1 - a₂₁) / r₃) (a := a₃₂ * (1 - a₂₁)) (b := a₂₃ / (1 - a₂₁)) (by positivity)
    (div_pos hκ hr₃) (mul_pos ha₃₂ hκ) ha₃₂₁ (div_pos ha₂₃ hκ)
  have h := hcS1.trans (hmin _ _ _ hW₁ hn₁)
  rw [le_div_iff₀ hσ] at h
  have hs0 : 0 < Real.sqrt (1 - a₃₂ * (1 - a₂₁)) := Real.sqrt_pos.2 (by linarith)
  have hs2 : Real.sqrt (1 - a₃₂ * (1 - a₂₁)) ^ 2 = 1 - a₃₂ * (1 - a₂₁) :=
    Real.sq_sqrt (by linarith)
  have hpos : 0 < 2 * Real.sqrt (1 - a₃₂ * (1 - a₂₁)) * (d₃ * α) := by positivity
  refine ⟨hpos.trans_le h, ?_⟩
  have h2 := pow_le_pow_left₀ hpos.le h 2
  have e : (2 * Real.sqrt (1 - a₃₂ * (1 - a₂₁)) * (d₃ * α)) ^ 2 =
      4 * d₃ * (r₃ * (1 - a₃₂ * (1 - a₂₁))) := by
    rw [← hαd]; linear_combination (4 * d₃ ^ 2 * α ^ 2) * hs2
  linarith

variable {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℝ} {u₀ : Fin 3 → ℝ → ℝ}
  {u : Fin 3 → ℝ → ℝ → ℝ}

/-- **Lemma A.2 of part III at every reachable speed** (case `a₂₃ < 1 − a₂₁`): if `c` exceeds
some speed of a nonnegative wave of (1.11), `c_L < c`, `c_L ≤ ĉ`, `0 < μ` and
`λ(c)(ĉ − c) < μ` with `λ(c) = (c − √(c² − 4d₃r₃(1 − a₃₂(1 − a₂₁))))/(2d₃)`, then for some
`ε > 0`, `T₀ ≥ 0` and every `T ≥ T₀`: the order `u₃ ≤ v* + ε`, `u* − ε ≤ u₂` at `t = T` on
`[c_L T, ĉT]` and on `x = c_L t`, with `u₃(t, ĉt) ≤ e^{−μt}`, `1 − a₂₁ − ε ≤ u₂(t, ĉt)`
(`t ≥ T`), implies `sup_{ct ≤ x ≤ ĉt} u₃(t, x) → 0`. -/
theorem tendsto_u₃_zero_aa2_of_lt (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₂₁ : 0 ≤ a₂₁)
    (ha₂₃ : 0 < a₂₃) (hb₁ : a₂₃ < 1 - a₂₁) (ha₃₁ : 0 ≤ a₃₁) (ha₃₂ : 0 < a₃₂) (ha₃₂₁ : a₃₂ < 1)
    (hmem : ∀ i, ∀ t, 0 ≤ t → ∀ x, 0 ≤ u i t x ∧ u i t x ≤ 1)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    {c cL ĉ μ : ℝ} (hc : ∃ c₁ ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂, c₁ < c) (hcL : cL < c)
    (hcLĉ : cL ≤ ĉ) (hμ0 : 0 < μ)
    (hμ : (c - Real.sqrt (c ^ 2 - 4 * d₃ * (r₃ * (1 - a₃₂ * (1 - a₂₁))))) / (2 * d₃) *
      (ĉ - c) < μ) :
    ∃ ε > 0, ∃ T₀ ≥ 0, ∀ T ≥ T₀,
      (∀ x, cL * T ≤ x → x ≤ ĉ * T →
        u 2 T x ≤ (auxStar a₂₁ a₂₃ a₃₂).2 + ε ∧ (auxStar a₂₁ a₂₃ a₃₂).1 - ε ≤ u 1 T x) →
      (∀ t ≥ T, u 2 t (cL * t) ≤ (auxStar a₂₁ a₂₃ a₃₂).2 + ε ∧
        (auxStar a₂₁ a₂₃ a₃₂).1 - ε ≤ u 1 t (cL * t)) →
      (∀ t ≥ T, u 2 t (ĉ * t) ≤ exp (-(μ * t)) ∧ 1 - a₂₁ - ε ≤ u 1 t (ĉ * t)) →
      ∀ ε' > 0, ∃ T' : ℝ, ∀ t ≥ T', ∀ x, c * t ≤ x → x ≤ ĉ * t → u 2 t x ≤ ε' := by
  obtain ⟨c₁, hc₁, hc₁c⟩ := hc
  have hκ : 0 < 1 - a₂₁ := by linarith
  have ha₁ : a₃₂ * (1 - a₂₁) < 1 := by
    have : a₃₂ * (1 - a₂₁) ≤ a₃₂ := mul_le_of_le_one_right ha₃₂.le (by linarith)
    linarith
  obtain ⟨hc₁0, hc₁2⟩ := llwSpeeds3_sq_ge hd₃ hr₃ (by linarith) ha₂₃ ha₃₂ ha₁ hc₁
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = r₃ * (1 - a₃₂ * (1 - a₂₁)) := ⟨_, rfl⟩
  rw [← hR] at hμ hc₁2
  have hR0 : 0 < R := by rw [hR]; exact mul_pos hr₃ (by linarith)
  have hc0 : 0 < c := hc₁0.trans hc₁c
  have hc2 : 4 * d₃ * R < c ^ 2 := by nlinarith
  -- continuity of `M ↦ λ(M)(ĉ − M)`
  have hcont : Continuous fun M : ℝ =>
      (M - Real.sqrt (M ^ 2 - 4 * d₃ * R)) / (2 * d₃) * (ĉ - M) := by
    fun_prop
  have hev : ∀ᶠ M in 𝓝 c, (M - Real.sqrt (M ^ 2 - 4 * d₃ * R)) / (2 * d₃) * (ĉ - M) < μ ∧
      4 * d₃ * R < M ^ 2 ∧ c₁ < M ∧ cL < M ∧ 0 < M := by
    have h1 := (hcont.tendsto c).eventually (gt_mem_nhds hμ)
    have h2 : ∀ᶠ M in 𝓝 c, 4 * d₃ * R < M ^ 2 :=
      ((continuous_pow 2).tendsto c).eventually (lt_mem_nhds hc2)
    exact h1.and (h2.and ((lt_mem_nhds hc₁c).and ((lt_mem_nhds hcL).and (lt_mem_nhds hc0))))
  obtain ⟨M, ⟨hMμ, hM2, hMc₁, hMcL, hM0⟩, hMc⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio c))).exists
  have hMc' : M < c := hMc
  set s := Real.sqrt (M ^ 2 - 4 * d₃ * R) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = M ^ 2 - 4 * d₃ * R := Real.sq_sqrt (by linarith)
  have hsM : s < M := by
    have := mul_pos (mul_pos (four_pos : (0 : ℝ) < 4) hd₃) hR0
    exact (Real.sqrt_lt' hM0).2 (by linarith)
  have hL0 : 0 < (M - s) / (2 * d₃) := div_pos (by linarith) (by positivity)
  refine tendsto_u₃_zero_aa2 hd₃ hr₃ ha₂₁ ha₂₃ hb₁ ha₃₁ ha₃₂ ha₃₂₁ hmem hsol hc₁
    (M := M) (c₀ := (M + c) / 2) (lM := (M - s) / (2 * d₃)) (by linarith) (by linarith)
    (by linarith) (by linarith) hcLĉ hL0 ?_ ?_ hμ0 ?_
  · rw [← hR]
    field_simp
    linear_combination hs2
  · rw [mul_div_assoc']
    rw [mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) * d₃ ≠ 0)]
    linarith
  · have : (M - s) / (2 * d₃) * (ĉ - (M + c) / 2) ≤ (M - s) / (2 * d₃) * (ĉ - M) :=
      mul_le_mul_of_nonneg_left (by linarith) hL0.le
    linarith

end LiuLiuLam.Internal.ThmAA2

end
