/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The divergence-form parabolic operator `∂_t + L` (Lam–Lou, (4.15))

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §4.2, (4.15)
(p. 80): the linear elliptic operator in divergence form (summation over repeated indices from
1 to `N`), `L φ := −∂_{x_i}(a^{ij}(x, t) ∂_{x_j} φ) + ∂_{x_i}(b^i(x, t) φ)` for `x ∈ Ω`.

## Main definitions

* `ReactionDiffusionLib.LamLou.divParabolicOp`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §4.2, (4.15),
  p. 80; (4.18), p. 81; (4.23), p. 82.
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

/-- **Lam–Lou, (4.15) (p. 80).** The value at `X = (x, t)` of
`∂_t φ + L φ = ∂_t φ − ∂_{x_i}(a^{ij}(x, t) ∂_{x_j} φ) + ∂_{x_i}(b^i(x, t) φ)`: the time derivative
is `(d/ds) φ(x, s)|_{s=t}` and `∂_{x_i} g(x) = D g(x) e_i` is the partial derivative of the time
slice at time `t`. It is the classical operator only where these derivatives exist; every use is at
a point of `Ω × ℝ` where `φ` is of class `C^{2,1}` and the coefficients `a^{ij}, b^i` are of class
`C^1` in `x`. -/
noncomputable def divParabolicOp {N : ℕ}
    (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (X : EuclideanSpace ℝ (Fin N) × ℝ) : ℝ :=
  deriv (fun s => φ (X.1, s)) X.2 -
    ∑ i, fderiv ℝ (fun y => ∑ j, a (y, X.2) i j *
        fderiv ℝ (fun z => φ (z, X.2)) y (EuclideanSpace.single j 1)) X.1
      (EuclideanSpace.single i 1) +
    ∑ i, fderiv ℝ (fun y => b (y, X.2) i * φ (y, X.2)) X.1 (EuclideanSpace.single i 1)

end ReactionDiffusionLib.LamLou

end
