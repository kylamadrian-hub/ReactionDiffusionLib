/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.IsSolution
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.SatisfiesHc1c2
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.IsRhoNlp
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.LlwSpeeds3
public import ReactionDiffusionLib.Spreading.LowerSpeedSet
import ReactionDiffusionLib.Proof.LiuLiuLam_III_ThmA

/-!
# Theorem A: the speed of the third species

Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
species* (arXiv:1910.04217v2), Theorem A, p. 5: "Assume the hierarchy condition (1.2), and, in
addition, `d₁ = 1` and `a₃₁a₁₂ ≤ a₃₂` (1.12). Let `(uᵢ)` be any solution of (1.1) such that
`(H_{c₁,c₂,λ})` holds for some `c₁ > c₂ > 0` and `λ ∈ (0,∞]`. Then the maximal and minimal speeds
`c̄₃, c̲₃` can be estimated as follows.
`2√(d₃r₃(1 − a₃₁ − a₃₂)) ≤ c̲₃ ≤ c̄₃ ≤ max{s_nlp(c₁,c₂,λ), c_LLW} < c₂`. Furthermore, for each
`η > 0` small, the following spreading results hold:
`lim_{t→∞} sup_{x>(c₁+η)t} (|u₁(t,x)| + |u₂(t,x)| + |u₃(t,x)|) = 0`,
`lim_{t→∞} sup_{(c₂+η)t<x<(c₁−η)t} (|u₁(t,x) − 1| + |u₂(t,x)| + |u₃(t,x)|) = 0`,
`lim_{t→∞} sup_{(c̄₃+η)t<x<(c₂−η)t} (|u₁(t,x)| + |u₂(t,x) − 1| + |u₃(t,x)|) = 0`,
`liminf_{t→∞} inf_{0≤x<(c̲₃−η)t} u₃(t,x) > 0`. If, in addition, `s_nlp(c₁,c₂,λ) ≥ c_LLW`, then the
spreading speed of `u₃` is fully determined by `c̲₃ = c̄₃ = s_nlp(c₁,c₂,λ)`." (1.2), p. 1:
"`d₃r₃ < 1 < d₁r₁`, `a₂₁ < 1 < a₁₂`, and `a₃₁ + a₃₂ < 1`" (assumed throughout); all `dᵢ, rᵢ, aᵢⱼ`
are positive constants.

## Main statements

* `LiuLiuLam.III.thmA`
-/

public section

namespace LiuLiuLam.III

open Filter ReactionDiffusionLib.Spreading
open scoped ENNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Liu–Liu–Lam III, Theorem A** (p. 5). Encodings: `Sₗ = lowerSpeedSet (u 2)`,
`Sᵤ = upperSpeedSet (u 2)`, `c̲₃ = sup Sₗ`, `c̄₃ = inf Sᵤ`; `W = llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂`
(speeds of nonnegative waves of (1.11)), `c_LLW = inf W`; `s_nlp = sSup {s ≥ 0 | ρ(s) = 0}` for
every solution `ρ` of (1.9) (`IsRhoNlp`; none of these numbers is introduced as an object):
* `m ≤ c̲₃`: `∀ c < m, ∃ c' ∈ Sₗ, c < c'`; `c̲₃ ≤ c̄₃`: every element of `Sₗ` is `≤` every element
  of `Sᵤ`; `c̄₃ ≤ max{s_nlp, c_LLW}`: every `c > s_nlp` above some element of `W` is above some
  element of `Sᵤ`; `max{s_nlp, c_LLW} < c₂`: `s_nlp < c₂ ∧ ∃ c' ∈ W, c' < c₂`;
* `c₀ > c̄₃`: `∃ c' ∈ Sᵤ, c' < c₀`; `c₀ < c̲₃`: `∃ c' ∈ Sₗ, c₀ < c'`; `liminf inf … > 0`:
  `∃ δ > 0, eventually … δ ≤ u₃`;
* `s_nlp ≥ c_LLW`: `∀ c > s_nlp, ∃ c' ∈ W, c' < c`; `c̲₃ = c̄₃ = s_nlp`:
  `IsLUB Sₗ s_nlp ∧ IsGLB Sᵤ s_nlp`. Limits for every admissible `c₀` and every `ε > 0` (equivalent
  to "each small `η > 0`"). -/
theorem thmA {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℝ} {c₁ c₂ : ℝ}
    {lam : ℝ≥0∞} {u₀ : Fin 3 → ℝ → ℝ} {u : Fin 3 → ℝ → ℝ → ℝ}
    (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃) (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃)
    (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂)
    (hdr₃ : d₃ * r₃ < 1) (hdr₁ : 1 < d₁ * r₁) (ha₂₁₁ : a₂₁ < 1) (ha₁₂₁ : 1 < a₁₂)
    (ha₃ : a₃₁ + a₃₂ < 1)
    (hd₁₁ : d₁ = 1) (ha₃₁₂ : a₃₁ * a₁₂ ≤ a₃₂) (hc₂ : 0 < c₂) (hc : c₂ < c₁) (hlam : 0 < lam)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u) :
    ((∀ c < 2 * Real.sqrt (d₃ * r₃ * (1 - a₃₁ - a₃₂)), ∃ c' ∈ lowerSpeedSet (u 2), c < c') ∧
      (∀ c ∈ lowerSpeedSet (u 2), ∀ c' ∈ upperSpeedSet (u 2), c ≤ c') ∧
      (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (c₁ + ε) * t < x →
        |u 0 t x| + |u 1 t x| + |u 2 t x| ≤ η) ∧
      (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (c₂ + ε) * t < x →
        x < (c₁ - ε) * t → |u 0 t x - 1| + |u 1 t x| + |u 2 t x| ≤ η) ∧
      (∀ c₀ : ℝ, (∃ c' ∈ upperSpeedSet (u 2), c' < c₀) → ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ),
        ∀ᶠ t in atTop, ∀ x, c₀ * t < x → x < (c₂ - ε) * t →
          |u 0 t x| + |u 1 t x - 1| + |u 2 t x| ≤ η) ∧
      (∀ c₀ : ℝ, (∃ c' ∈ lowerSpeedSet (u 2), c₀ < c') →
        ∃ δ > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 0 ≤ x → x < c₀ * t → δ ≤ u 2 t x)) ∧
    ∀ ρ : ℝ → ℝ, IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ →
      (∀ c > sSup {s | 0 ≤ s ∧ ρ s = 0}, (∃ c' ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂, c' < c) →
        ∃ c' ∈ upperSpeedSet (u 2), c' < c) ∧
      (sSup {s | 0 ≤ s ∧ ρ s = 0} < c₂ ∧ ∃ c' ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂, c' < c₂) ∧
      ((∀ c > sSup {s | 0 ≤ s ∧ ρ s = 0}, ∃ c' ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂, c' < c) →
        IsLUB (lowerSpeedSet (u 2)) (sSup {s | 0 ≤ s ∧ ρ s = 0}) ∧
          IsGLB (upperSpeedSet (u 2)) (sSup {s | 0 ≤ s ∧ ρ s = 0})) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.LiuLiuLam.III.thmA
      hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂
      hdr₃ hdr₁ ha₂₁₁ ha₁₂₁ ha₃ hd₁₁ ha₃₁₂ hc₂ hc hlam hsol hH
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LiuLiuLam.III

end
-- FROZEN_ANCHOR_SUFFIX_END
