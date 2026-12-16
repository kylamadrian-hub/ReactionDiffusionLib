/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.SpaceDeriv

/-!
# Second space derivatives `u_{x^i x^j}` (Krylov, Preface, p. xiv)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Preface, p. xiv: "`D_{ij} u = u_{x^i x^j}`". As in `IsC12BarWitness`, the
convention is `dXXc u i j = D_j D_i u`, the iterated partial derivative along coordinate
lines (`dXc` twice). It is the classical iterated partial derivative wherever that exists (and
symmetric in `i, j` for `C^2` functions).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

variable {d : ℕ}

/-- `dXXc u i j = D_j D_i u = u_{x^i x^j}` (Krylov, Preface, p. xiv). -/
noncomputable def dXXc (u : ℝ × (Fin d → ℝ) → ℂ) (i j : Fin d) (z : ℝ × (Fin d → ℝ)) : ℂ :=
  lineDeriv ℝ (dXc u i) z ((0 : ℝ), Pi.single j 1)

end ReactionDiffusionLib.Krylov

end
