/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The adjoint operator `−∂_t + L*` (Lam–Lou, (4.19))

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §4.2 (p. 81):
"`L* ψ = −∂_{x_j}(a^{ij} ∂_{x_i} ψ) − b^i ∂_{x_i} ψ`", used in (4.19)
`−∂_t ψ + L* ψ = c(x, t) ψ + H(t) ψ`.

## Main definitions

* `ReactionDiffusionLib.LamLou.adjointDivParabolicOp`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §4.2, (4.19),
  p. 81.
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

/-- **Lam–Lou, (4.19) (p. 81).** The value at `X = (x, t)` of
`−∂_t ψ + L* ψ = −∂_t ψ − ∂_{x_j}(a^{ij}(x, t) ∂_{x_i} ψ) − b^i(x, t) ∂_{x_i} ψ` (summation over
`i, j`; partial derivatives of the time slice at time `t`, as in `divParabolicOp`). It is the
classical operator only where these derivatives exist. -/
noncomputable def adjointDivParabolicOp {N : ℕ}
    (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (X : EuclideanSpace ℝ (Fin N) × ℝ) : ℝ :=
  -deriv (fun s => ψ (X.1, s)) X.2 -
    ∑ j, fderiv ℝ (fun y => ∑ i, a (y, X.2) i j *
        fderiv ℝ (fun z => ψ (z, X.2)) y (EuclideanSpace.single i 1)) X.1
      (EuclideanSpace.single j 1) -
    ∑ i, b X i * fderiv ℝ (fun z => ψ (z, X.2)) X.1 (EuclideanSpace.single i 1)

end ReactionDiffusionLib.LamLou

end
