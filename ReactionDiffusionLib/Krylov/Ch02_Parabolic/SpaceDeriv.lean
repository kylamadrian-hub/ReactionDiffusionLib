/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# The space derivative `D_i u` (Krylov, Preface, p. xiv)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Preface, p. xiv: "`D_i u = ∂u/∂x^i`", and for functions of `(t, x)` the operator `D` acts in
`x` only (p. xv). Points of `ℝ^{d+1}` are `(t, x)`, encoded as `ℝ × (Fin d → ℝ)`.

`D_i u(z)` is the partial derivative along the coordinate line through `z = (t, x)`:
`lineDeriv ℝ u z (0, e_i) = (d/ds) u(t, x + s e_i)|_{s=0}`. It is the classical partial
derivative wherever that exists, and Mathlib's junk value `0` only where the book's
`D_i u(z)` is undefined.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

variable {d : ℕ}

/-- `D_i u(z) = (d/ds) u(t, x + s e_i)|_{s=0}` for `z = (t, x)` (Krylov, Preface,
p. xiv). -/
noncomputable def dXc (u : ℝ × (Fin d → ℝ) → ℂ) (i : Fin d) (z : ℝ × (Fin d → ℝ)) : ℂ :=
  lineDeriv ℝ u z ((0 : ℝ), Pi.single i 1)

end ReactionDiffusionLib.Krylov

end
