/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.IsRhoNlp
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.Sigma3
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.SNlpFormula
import ReactionDiffusionLib.Proof.LiuLiuLam_III_ThmC

/-!
# Theorem C: explicit formula for `s_nlp`

Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
species* (arXiv:1910.04217v2), Theorem C, p. 6: "Let `s_nlp` be defined by (1.10) for given
`c₁ > c₂ > 0` and `λ ∈ (0,∞]`. Then `s_nlp = …` (1.17), where `ζ₁, ζ₂, λ_nlp1, λ_nlp2` are given by
(1.18)." (1.17), (1.18): see `LiuLiuLam.III.sNlpFormula`. Standing assumption (1.2), p. 1.

## Main statements

* `LiuLiuLam.III.thmC`
-/

public section

namespace LiuLiuLam.III

open scoped ENNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Liu–Liu–Lam III, Theorem C** (pp. 6–7), closest true reading. Of the standing assumption
(1.2) only the parts on the parameters of (1.9) are kept (`d₃r₃ < 1`, `a₃₁ + a₃₂ < 1`; weaker
hypotheses). The hypothesis `σ₃(λ) < c₂` is added (Definition 1.4(i), the setting of Theorem A, in
which Theorem C is used): with only `c₁ > c₂ > 0` the formula fails for small `c₂` (e.g.
`d₃ = 1`, `r₃ = 0.9`, `a₃₁ = 0.05`, `a₃₂ = 0.9`, `c₁ = 10`, `c₂ = 0.5`, `λ = ∞`: first branch,
`λ_nlp1 < 0`, and (1.17) gives a negative number, while `s_nlp ≥ 0` because `ρ(0) = 0`). The
conclusion also asserts that a solution `ρ` of (1.9) exists (Definition 1.5 asserts it; the proof
constructs it), and `s_nlp = sSup {s ≥ 0 | ρ(s) = 0}` for every solution `ρ`. -/
theorem thmC {d₃ r₃ a₃₁ a₃₂ c₁ c₂ : ℝ} {lam : ℝ≥0∞}
    (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂) (hdr₃ : d₃ * r₃ < 1)
    (ha₃ : a₃₁ + a₃₂ < 1) (hc₂ : 0 < c₂) (hc : c₂ < c₁) (hlam : 0 < lam)
    (hσ : sigma3 d₃ r₃ lam < c₂) :
    (∃ ρ : ℝ → ℝ, IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ) ∧
      ∀ ρ : ℝ → ℝ, IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ →
        sSup {s | 0 ≤ s ∧ ρ s = 0} = sNlpFormula d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.LiuLiuLam.III.thmC
      hd₃ hr₃ ha₃₁ ha₃₂ hdr₃ ha₃ hc₂ hc hlam hσ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LiuLiuLam.III

end
-- FROZEN_ANCHOR_SUFFIX_END
