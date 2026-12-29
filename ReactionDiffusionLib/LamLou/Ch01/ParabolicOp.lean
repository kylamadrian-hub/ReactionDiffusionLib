/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PaperLib.Analysis.EllipticPDE.NonDivergence

/-!
# The parabolic operator `u_t + L u` (Lam–Lou, (1.1))

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §1.1, (1.1)
(p. 3): "Consider the linear parabolic operator in non-divergence form with continuous
coefficients `u_t + L u ≡ u_t − a^{ij} D_{ij} u − b^i D_i u − c u = f` in `Ω_T`."

## Main definitions

* `ReactionDiffusionLib.LamLou.parabolicOp`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, (1.1), p. 3.
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

open TauCeti.PDE

/-- **Lam–Lou, (1.1) (p. 3).** The value at `X = (x, t)` of
`θ_t + L θ = θ_t − a^{ij}(x, t) D_{ij} θ − b^i(x, t) D_i θ − c(x, t) θ`, where the time derivative
is `(d/ds) θ(x, s)|_{s = t}` and the spatial part is `−nonDivergenceOp` applied to the time slice
`θ(·, t)` with the coefficients frozen at time `t`. It is the classical operator only where these
derivatives exist; every use in this batch is at a point of an open set on which `θ` is of class
`C^{2,1}` (`IsC21On`). -/
noncomputable def parabolicOp {N : ℕ}
    (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (X : EuclideanSpace ℝ (Fin N) × ℝ) : ℝ :=
  deriv (fun s => θ (X.1, s)) X.2 -
    nonDivergenceOp (fun y => a (y, X.2)) (fun y => b (y, X.2)) (fun y => c (y, X.2))
      (fun y => θ (y, X.2)) X.1

end ReactionDiffusionLib.LamLou

end
