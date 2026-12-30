/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.IsC12On
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Bounded classical solutions of an `n`-species Lotka–Volterra competition–diffusion system

Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
species* (arXiv:1910.04217v2), system (1.1), p. 1: "`∂ₜu₁ − d₁∂ₓₓu₁ = r₁u₁(1 − u₁ − a₁₂u₂ − a₁₃u₃)`,
`∂ₜu₂ − ∂ₓₓu₂ = u₂(1 − a₂₁u₁ − u₂ − a₂₃u₃)`, `∂ₜu₃ − d₃∂ₓₓu₃ = r₃u₃(1 − a₃₁u₁ − a₃₂u₂ − u₃)` in
`(0,∞) × ℝ`, `uᵢ(0,x) = u_{i,0}(x)` on `ℝ`, `i = 1,2,3`." This is the case `n = 3`,
`d = (d₁, 1, d₃)`, `r = (r₁, 1, r₃)`, `A = (aᵢⱼ)` with `aᵢᵢ = 1`, of the general system
`∂ₜuᵢ − dᵢ∂ₓₓuᵢ = rᵢuᵢ(1 − Σⱼ Aᵢⱼuⱼ)`.

## Main definitions

* `ReactionDiffusionLib.Competition.IsLVnClassicalSolution`
-/

@[expose] public section

namespace ReactionDiffusionLib.Competition

/-- **Bounded classical solution of the `n`-species competition–diffusion system** with data `u₀`:
each `uᵢ` is continuous on `[0,∞) × ℝ`, of class `C^{1,2}` on `(0,∞) × ℝ`, bounded on
`[0,∞) × ℝ`, takes the initial value `uᵢ(0,·) = u₀ᵢ`, and satisfies
`∂ₜuᵢ − dᵢ∂ₓₓuᵢ = rᵢuᵢ(1 − Σⱼ Aᵢⱼuⱼ)` at every point of `(0,∞) × ℝ`. No sign or range condition on
the parameters or the data is built in. -/
def IsLVnClassicalSolution {n : ℕ} (d r : Fin n → ℝ) (A : Fin n → Fin n → ℝ)
    (u₀ : Fin n → ℝ → ℝ) (u : Fin n → ℝ → ℝ → ℝ) : Prop :=
  ∀ i : Fin n,
    ContinuousOn (Function.uncurry (u i)) (Set.Ici 0 ×ˢ Set.univ) ∧
      IsC12On (u i) (Set.Ioi 0 ×ˢ Set.univ) ∧
      (∃ M : ℝ, ∀ t, 0 ≤ t → ∀ x, |u i t x| ≤ M) ∧
      (∀ x, u i 0 x = u₀ i x) ∧
      ∀ t, 0 < t → ∀ x,
        deriv (fun s => u i s x) t - d i * deriv (deriv (u i t)) x =
          r i * u i t x * (1 - ∑ j, A i j * u j t x)

end ReactionDiffusionLib.Competition

end
