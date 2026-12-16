/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# The time derivative `∂_t u` (Krylov, p. 45)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 2, §1, p. 45: "Quite often we use the notation `∂_t u` instead of `u_t`". Points of
`ℝ^{d+1}` are `(t, x)`, encoded as `ℝ × (Fin d → ℝ)`.

`∂_t u(z)` is the partial derivative along the coordinate line through `z = (t, x)`:
`lineDeriv ℝ u z (1, 0) = (d/ds) u(t + s, x)|_{s=0}`. It is the classical partial derivative
wherever that exists (no differentiability of `u` in `(t, x)` is needed), and Mathlib's junk
value `0` only where the book's `∂_t u(z)` is undefined.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

variable {d : ℕ}

/-- `∂_t u(z) = (d/ds) u(t + s, x)|_{s=0}` for `z = (t, x)` (Krylov, p. 45). -/
noncomputable def dTc (u : ℝ × (Fin d → ℝ) → ℂ) (z : ℝ × (Fin d → ℝ)) : ℂ :=
  lineDeriv ℝ u z ((1 : ℝ), 0)

end ReactionDiffusionLib.Krylov

end
