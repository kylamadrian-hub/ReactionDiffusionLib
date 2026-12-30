/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.IsSolution
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.SatisfiesHc1c2
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.SHatNlp
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.HatLlwSpeeds
import ReactionDiffusionLib.Proof.LiuLiuLam_III_Thm1_2

/-!
# Theorem 1.2: spreading of the two faster species

Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
species* (arXiv:1910.04217v2), Theorem 1.2, pp. 3–4: "Assume that (1.2) holds and that
`ĉ_LLW = 2√(1 − a₂₁)` (i.e. `ĉ_LLW` is linearly determined). Let `(uᵢ)` be a solution to (1.1), such
that one of the following conditions hold: (i) `(H_∞)` holds and `2√(d₃r₃) < ŝ_nlp(2√(d₁r₁))`; or
(ii) `(H_λ)` holds for some `λ ∈ (0,∞)`, and `σ₃(λ) < ŝ_nlp(2√(d₁r₁))`, where `σ₃(λ)` is given by
(1.7). Then, letting `c₁ = 2√(d₁r₁)` and `c₂ = ŝ_nlp(2√(d₁r₁))`, we have `c₁ > c₂ > σ₃(λ) ≥ c̄₃`.
Furthermore, the spreading dynamics of the first two species satisfy, for each `η > 0` small,
(1.8)." (1.2), p. 1: "`d₃r₃ < 1 < d₁r₁`, `a₂₁ < 1 < a₁₂`, and `a₃₁ + a₃₂ < 1`" (assumed throughout);
all `dᵢ, rᵢ, aᵢⱼ` are positive constants.

## Main statements

* `LiuLiuLam.III.thm1_2`
-/

public section

namespace LiuLiuLam.III

open ReactionDiffusionLib.Spreading
open scoped ENNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Liu–Liu–Lam III, Theorem 1.2** (pp. 3–4). Cases (i) and (ii) are the cases `lam = ∞` and
`lam < ∞` of `SatisfiesH lam u₀` (`σ₃(∞) = 2√(d₃r₃)`). `ĉ_LLW = inf hatLlwSpeeds d₁ r₁ a₁₂ a₂₁`
(speeds of nonnegative waves) is not introduced as a number; the hypothesis `ĉ_LLW = 2√(1 − a₂₁)` is
used in the weaker form `ĉ_LLW ≤ 2√(1 − a₂₁)`, i.e.
`∀ c > 2√(1 − a₂₁), ∃ c' ∈ hatLlwSpeeds …, c' < c` (the reverse inequality is the linearisation
bound recalled on p. 2). The conclusion is `σ₃(λ) ≥ c̄₃`
(`∀ c > σ₃(λ), ∃ c' ∈ upperSpeedSet (u 2), c' < c`) together with `(H_{c₁,c₂,λ})`, which contains
`c₁ > c₂ > σ₃(λ)` and (1.8) (the paper: "The conclusion of Theorem 1.2 can be rephrased as
`(H_{c₁,c₂,λ})` being satisfied"). "A solution": a bounded classical solution. -/
theorem thm1_2 {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℝ} {lam : ℝ≥0∞}
    {u₀ : Fin 3 → ℝ → ℝ} {u : Fin 3 → ℝ → ℝ → ℝ}
    (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃) (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃)
    (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂)
    (hdr₃ : d₃ * r₃ < 1) (hdr₁ : 1 < d₁ * r₁) (ha₂₁₁ : a₂₁ < 1) (ha₁₂₁ : 1 < a₁₂)
    (ha₃ : a₃₁ + a₃₂ < 1)
    (hlin : ∀ c > 2 * Real.sqrt (1 - a₂₁), ∃ c' ∈ hatLlwSpeeds d₁ r₁ a₁₂ a₂₁, c' < c)
    (hlam : 0 < lam) (hH : SatisfiesH lam u₀)
    (hσ : sigma3 d₃ r₃ lam < sHatNlp a₂₁ (2 * Real.sqrt (d₁ * r₁)))
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u) :
    (∀ c > sigma3 d₃ r₃ lam, ∃ c' ∈ upperSpeedSet (u 2), c' < c) ∧
      SatisfiesHc1c2 d₃ r₃ (2 * Real.sqrt (d₁ * r₁)) (sHatNlp a₂₁ (2 * Real.sqrt (d₁ * r₁))) lam
        u₀ u :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.LiuLiuLam.III.thm1_2
      hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hdr₃ hdr₁ ha₂₁₁ ha₁₂₁ ha₃ hlin hlam hH hσ hsol
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LiuLiuLam.III

end
-- FROZEN_ANCHOR_SUFFIX_END
