/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.Zeta1
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.Zeta2
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.LambdaNlp1
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.LambdaNlp2

/-!
# The explicit formula (1.17) for `s_nlp`

Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
species* (arXiv:1910.04217v2), Theorem C, (1.17), p. 6:
"`s_nlp = d₃λ_nlp1 + r₃(1 − a₃₂)/λ_nlp1` for `ζ₁ > c₂/(2d₃)`, `a₃₁ < a₃₂`, and
`λ_nlp1 ≤ √(r₃(1 − a₃₂)/d₃)`; `s_nlp = d₃λ_nlp2 + r₃(1 − a₃₂)/λ_nlp2` for `ζ₁ ≤ c₂/(2d₃)`,
`λ_nlp2 ≤ √(r₃(1 − a₃₂)/d₃)` and (i) `a₃₁ < a₃₂` or (ii) `a₃₁ ≥ a₃₂` and `ζ₁ + ζ₂ < c₂/d₃`;
`s_nlp = 2√(d₃r₃(1 − a₃₂))` otherwise."

## Main definitions

* `LiuLiuLam.III.sNlpFormula`
-/

@[expose] public section

namespace LiuLiuLam.III

open scoped ENNReal

/-- **Right-hand side of (1.17)** (pp. 6–7), with `ζ₁ = zeta1 d₃ r₃ a₃₁ c₁ lam`, `ζ₂`, `λ_nlp1`,
`λ_nlp2` as in (1.18). -/
noncomputable def sNlpFormula (d₃ r₃ a₃₁ a₃₂ c₁ c₂ : ℝ) (lam : ℝ≥0∞) : ℝ :=
  let ζ₁ := zeta1 d₃ r₃ a₃₁ c₁ lam
  let l₁ := lambdaNlp1 d₃ r₃ a₃₁ a₃₂ c₂
  let l₂ := lambdaNlp2 d₃ r₃ a₃₁ a₃₂ c₂ ζ₁
  if c₂ / (2 * d₃) < ζ₁ ∧ a₃₁ < a₃₂ ∧ l₁ ≤ Real.sqrt (r₃ * (1 - a₃₂) / d₃) then
    d₃ * l₁ + r₃ * (1 - a₃₂) / l₁
  else if ζ₁ ≤ c₂ / (2 * d₃) ∧ l₂ ≤ Real.sqrt (r₃ * (1 - a₃₂) / d₃) ∧
      (a₃₁ < a₃₂ ∨ (a₃₂ ≤ a₃₁ ∧ ζ₁ + zeta2 d₃ r₃ a₃₁ a₃₂ c₂ < c₂ / d₃)) then
    d₃ * l₂ + r₃ * (1 - a₃₂) / l₂
  else 2 * Real.sqrt (d₃ * r₃ * (1 - a₃₂))

end LiuLiuLam.III

end
