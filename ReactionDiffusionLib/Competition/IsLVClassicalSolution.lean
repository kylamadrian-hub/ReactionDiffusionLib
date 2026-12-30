/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.IsC12On

/-!
# Bounded classical solutions of the Lotka–Volterra competition–diffusion system on `ℝ`

L. Girardin, K.-Y. Lam, *Invasion of open space by two competitors*, Proc. London Math. Soc. 2019
(arXiv:1803.00454v5), system (1.1), p. 2: "`∂ₜu − ∂ₓₓu = u(1 − u − av)` in `(0,+∞) × ℝ`,
`∂ₜv − d∂ₓₓv = rv(1 − v − bu)` in `(0,+∞) × ℝ`, `u(0,x) = u₀(x)`, `v(0,x) = v₀(x)` for all `x ∈ ℝ`."

## Main definitions

* `ReactionDiffusionLib.Competition.IsLVClassicalSolution`
-/

@[expose] public section

namespace ReactionDiffusionLib.Competition

/-- **Bounded classical solution of the competition–diffusion system (1.1)** of Girardin–Lam (p. 2)
with data `(u₀, v₀)`: `u`, `v` are continuous on `[0,+∞) × ℝ`, of class `C^{1,2}` on `(0,+∞) × ℝ`,
bounded on `[0,+∞) × ℝ`, take the initial values `u(0,·) = u₀`, `v(0,·) = v₀`, and satisfy
`∂ₜu − ∂ₓₓu = u(1 − u − av)`, `∂ₜv − d∂ₓₓv = rv(1 − v − bu)` at every point of `(0,+∞) × ℝ`. No sign
or range condition on the parameters or the data is built in. -/
def IsLVClassicalSolution (d r a b : ℝ) (u₀ v₀ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (Set.Ici 0 ×ˢ Set.univ) ∧
    ContinuousOn (Function.uncurry v) (Set.Ici 0 ×ˢ Set.univ) ∧
    IsC12On u (Set.Ioi 0 ×ˢ Set.univ) ∧ IsC12On v (Set.Ioi 0 ×ˢ Set.univ) ∧
    (∃ M : ℝ, ∀ t, 0 ≤ t → ∀ x, |u t x| ≤ M ∧ |v t x| ≤ M) ∧
    (∀ x, u 0 x = u₀ x ∧ v 0 x = v₀ x) ∧
    ∀ t, 0 < t → ∀ x,
      deriv (fun s => u s x) t - deriv (deriv (u t)) x = u t x * (1 - u t x - a * v t x) ∧
        deriv (fun s => v s x) t - d * deriv (deriv (v t)) x =
          r * v t x * (1 - v t x - b * u t x)

end ReactionDiffusionLib.Competition

end
