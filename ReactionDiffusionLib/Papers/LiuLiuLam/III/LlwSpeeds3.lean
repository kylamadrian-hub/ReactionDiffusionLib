/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.IsLVWaveConnecting
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.AuxStar

/-!
# Speeds of nonnegative waves of (1.11) (the set behind `c_LLW`)

Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
species* (arXiv:1910.04217v2), Definition 1.8, p. 5: "Let `c_LLW` be the minimal speed of traveling
wave solutions (i.e. `(u, v) = (φ(x − ct), ψ(x − ct))`) of (1.11) such that
`lim_{ξ→∞}(φ, ψ)(ξ) = (1 − a₂₁, 0)` and `lim_{ξ→−∞}(φ, ψ)(ξ) = (u*, v*)`". Nonnegativity of the
profiles is added (as for the minimal wave speed in Girardin–Lam and in Bouin–Lam–Wu,
arXiv:2610.26702): sign-changing profiles are not traveling waves of the population model.

## Main definitions

* `LiuLiuLam.III.llwSpeeds3`
-/

@[expose] public section

namespace LiuLiuLam.III

open ReactionDiffusionLib.Competition

/-- **Speeds of nonnegative waves of (1.11) from `(u*, v*)` to `(1 − a₂₁, 0)`**; `c_LLW` of
Definition 1.8 is the infimum of this set. -/
def llwSpeeds3 (d₃ r₃ a₂₁ a₂₃ a₃₂ : ℝ) : Set ℝ :=
  {c | ∃ U V : ℝ → ℝ,
    IsLVWaveConnecting 1 d₃ 1 r₃ (1 - a₂₁) 1 a₂₃ a₃₂ c (auxStar a₂₁ a₂₃ a₃₂) (1 - a₂₁, 0) U V ∧
      ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ}

end LiuLiuLam.III

end
