/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# The operator `L` with constant coefficients (Krylov, Theorem 4.3.8(ii), p. 109)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Theorem 4.3.8(ii), p. 109: "Assume that the coefficients of `L` are independent of `t` (that is,
they are constant)." Then `Lu(x) = a^{ij} u_{x^i x^j}(x)` (p. 93, (1)) acts on functions on
`ℝ^d`; the summation convention is used (Preface, p. xiv).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

variable {d : ℕ}

/-- The elliptic operator `Lu(x) = a^{ij} u_{x^i x^j}(x)` with constant coefficients
(Krylov, Theorem 4.3.8(ii), p. 109). -/
noncomputable def constOp (A : Matrix (Fin d) (Fin d) ℝ) (uxx : Fin d → Fin d → (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) : ℂ :=
  ∑ i, ∑ j, (A i j : ℂ) * uxx i j x

end ReactionDiffusionLib.Krylov

end
