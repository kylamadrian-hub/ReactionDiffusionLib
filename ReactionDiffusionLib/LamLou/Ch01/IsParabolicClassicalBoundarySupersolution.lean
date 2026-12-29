/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Classical boundary inequality `B u ≥ g` on `SΩ_T` (Lam–Lou, Definition 1.1.1(2))

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §1.1,
Definition 1.1.1(2) (p. 4): "We say that `u ∈ C^{1,0}(Ω̄_T)` satisfies
`B u(x, t) ≤ g(x, t)` (resp. `B u ≥ g(x, t)`) on `SΩ_T`, in the classical sense if the
inequality is satisfied everywhere on `SΩ_T`." Here `B u = p^i D_i u + p^0 u` (1.2).

## Main definitions

* `ReactionDiffusionLib.LamLou.IsParabolicClassicalBoundarySupersolution`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, (1.2),
  p. 3; Definition 1.1.1(2), p. 4.
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

/-- **Lam–Lou, Definition 1.1.1(2) (p. 4).** `u ∈ C^{1,0}(Ω̄ × I)` satisfies `B u ≥ g` at every
point of `∂Ω × J`, in the classical sense:
* `u` is continuous on `Ω̄ × I`;
* there is `Du`, continuous on `Ω̄ × I`, which is the derivative of `u(·, t)` at `x` for every
  `(x, t) ∈ Ω × I` (so `Du` is the spatial gradient, extended continuously to `∂Ω × I`);
* `B u = Du(x, t) p(x, t) + p^0(x, t) u(x, t) ≥ g(x, t)` for every `(x, t) ∈ ∂Ω × J`.
In Definition 1.1.1(2), `I = [0, T]` and `J = (0, T]` (`Ω̄_T`, `SΩ_T`); Corollary 1.2.4 uses
`I = J = (0, T]` (`C^{1,0}(Ω̄ × (0, T])`). -/
def IsParabolicClassicalBoundarySupersolution {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (I J : Set ℝ) (p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (p0 g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop :=
  ContinuousOn u (closure Ω ×ˢ I) ∧
    ∃ Du : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ,
      ContinuousOn Du (closure Ω ×ˢ I) ∧
      (∀ X ∈ Ω ×ˢ I, HasFDerivAt (fun y => u (y, X.2)) (Du X) X.1) ∧
      ∀ X ∈ frontier Ω ×ˢ J, g X ≤ Du X (p X) + p0 X * u X

end ReactionDiffusionLib.LamLou

end
