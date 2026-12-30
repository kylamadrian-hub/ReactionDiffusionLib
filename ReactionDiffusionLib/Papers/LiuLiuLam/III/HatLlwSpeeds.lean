/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.IsLVTravelingWave

/-!
# Speeds of nonnegative waves of the `(u₁, u₂)` system (the set behind `ĉ_LLW`)

Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
species* (arXiv:1910.04217v2), p. 2: "there exists `ĉ_LLW ∈ [2√(1 − a₂₁), 2]` such that `u₂` invades
into the territory of `u₁` with speed `ĉ_LLW` […] Furthermore, `ĉ_LLW` coincides with the minimal
wave speed for the existence of a traveling wave solution of (1.3) connecting `(1, 0)` and
`(0, 1)`." In `IsLVTravelingWave d₁ r₁ a₂₁ a₁₂ c U V` the invader `U` is `u₂` and `V` is `u₁`; for
`a₁₂ > 1`, `(U, V)(−∞) = (1, 0)`, `(U, V)(+∞) = (0, 1)`.

## Main definitions

* `LiuLiuLam.III.hatLlwSpeeds`
-/

@[expose] public section

namespace LiuLiuLam.III

open ReactionDiffusionLib

/-- **Speeds of nonnegative waves of (1.3) connecting `(u₁, u₂) = (1, 0)` (ahead) to `(0, 1)`
(behind)**; `ĉ_LLW` is the infimum of this set. -/
def hatLlwSpeeds (d₁ r₁ a₁₂ a₂₁ : ℝ) : Set ℝ :=
  {c | ∃ U V : ℝ → ℝ, IsLVTravelingWave d₁ r₁ a₂₁ a₁₂ c U V ∧ ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ}

end LiuLiuLam.III

end
