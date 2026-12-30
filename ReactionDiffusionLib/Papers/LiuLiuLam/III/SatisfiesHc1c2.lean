/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.SatisfiesH
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.Sigma3
public import ReactionDiffusionLib.Spreading.UpperSpeedSet

/-!
# Hypothesis `(H_{c₁,c₂,λ})`

Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
species* (arXiv:1910.04217v2), Definition 1.4, p. 4: "Given `c₁, c₂ ∈ (0,∞)` and
`λ ∈ (0,∞]`. We say that `(H_{c₁,c₂,λ})` holds if (i) `c₁ > c₂ > σ₃(λ)`, (ii) the solution `(uᵢ)` of
(1.1) has initial condition satisfying `(H_λ)`, and (iii) the spreading conditions (1.8) hold."
(1.8), p. 4: "`lim_{t→∞} sup_{x>(c₁+η)t} (|u₁(t,x)| + |u₂(t,x)|) = 0`,
`lim_{t→∞} sup_{(c₂+η)t<x<(c₁−η)t} (|u₁(t,x) − 1| + |u₂(t,x)|) = 0`,
`lim_{t→∞} sup_{(c̄₃+η)t<x<(c₂−η)t} (|u₁(t,x)| + |u₂(t,x) − 1|) = 0`,
`lim_{t→∞} sup_{x>(c̄₃+η)t} |u₃(x,t)| = 0`" (for each small `η > 0`; `|u₃(x,t)|` read as
`|u₃(t,x)|`).

## Main definitions

* `LiuLiuLam.III.SatisfiesHc1c2`
-/

@[expose] public section

namespace LiuLiuLam.III

open Filter ReactionDiffusionLib.Spreading
open scoped ENNReal

/-- **`(H_{c₁,c₂,λ})`** (Definition 1.4, p. 4) for `λ = lam`, data `u₀` and solution `u`
(`u 0, u 1, u 2 = u₁, u₂, u₃`): `c₁ > c₂ > σ₃(λ)`, `(H_λ)`, and (1.8).
`c̄₃ = inf upperSpeedSet (u 2)` is not introduced as a number: `c₀ > c̄₃` is
`∃ c' ∈ upperSpeedSet (u 2), c' < c₀`. Limits for every `ε > 0` (equivalent to "each small `η > 0`")
and every admissible `c₀`. -/
def SatisfiesHc1c2 (d₃ r₃ c₁ c₂ : ℝ) (lam : ℝ≥0∞) (u₀ : Fin 3 → ℝ → ℝ)
    (u : Fin 3 → ℝ → ℝ → ℝ) : Prop :=
  (c₂ < c₁ ∧ sigma3 d₃ r₃ lam < c₂) ∧ SatisfiesH lam u₀ ∧
    (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (c₁ + ε) * t < x →
      |u 0 t x| + |u 1 t x| ≤ η) ∧
    (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (c₂ + ε) * t < x →
      x < (c₁ - ε) * t → |u 0 t x - 1| + |u 1 t x| ≤ η) ∧
    (∀ c₀ : ℝ, (∃ c' ∈ upperSpeedSet (u 2), c' < c₀) → ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ),
      ∀ᶠ t in atTop, ∀ x, c₀ * t < x → x < (c₂ - ε) * t → |u 0 t x| + |u 1 t x - 1| ≤ η) ∧
    (∀ c₀ : ℝ, (∃ c' ∈ upperSpeedSet (u 2), c' < c₀) → ∀ η > (0 : ℝ),
      ∀ᶠ t in atTop, ∀ x, c₀ * t < x → |u 2 t x| ≤ η)

end LiuLiuLam.III

end
