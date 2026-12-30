/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.IsLVnClassicalSolution
public import Mathlib.Data.Fin.VecNotation

/-!
# Solutions of the three-species system (1.1)

Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
species* (arXiv:1910.04217v2), (1.1), p. 1: "`∂ₜu₁ − d₁∂ₓₓu₁ = r₁u₁(1 − u₁ − a₁₂u₂ − a₁₃u₃)`,
`∂ₜu₂ − ∂ₓₓu₂ = u₂(1 − a₂₁u₁ − u₂ − a₂₃u₃)`, `∂ₜu₃ − d₃∂ₓₓu₃ = r₃u₃(1 − a₃₁u₁ − a₃₂u₂ − u₃)` in
`(0,∞) × ℝ`, `uᵢ(0,x) = u_{i,0}(x)` on `ℝ`, `i = 1,2,3`"; "(we may assume `d₂ = r₂ = 1` by scaling
the variables `x` and `t`)".

## Main definitions

* `LiuLiuLam.III.IsSolution`
-/

@[expose] public section

namespace LiuLiuLam.III

open ReactionDiffusionLib.Competition

/-- **Bounded classical solution of (1.1)** (p. 1). Species are indexed by `Fin 3`: `u 0, u 1, u 2`
are `u₁, u₂, u₃` (and `u₀ 0, u₀ 1, u₀ 2` the data `u_{1,0}, u_{2,0}, u_{3,0}`). -/
def IsSolution (d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℝ) (u₀ : Fin 3 → ℝ → ℝ)
    (u : Fin 3 → ℝ → ℝ → ℝ) : Prop :=
  IsLVnClassicalSolution ![d₁, 1, d₃] ![r₁, 1, r₃]
    ![![1, a₁₂, a₁₃], ![a₂₁, 1, a₂₃], ![a₃₁, a₃₂, 1]] u₀ u

end LiuLiuLam.III

end
