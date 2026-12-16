/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# The model operator `L = a^{ij}(t) D_{ij}` of Chapter 4 (Krylov, p. 93)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 4, p. 93: "In this chapter we consider the operator `Lu(t,x) = a^{ij}(t) u_{x^i x^j}(t,x)`
(1) with coefficients depending only on `t ∈ ℝ` [...]". The summation convention is used
(Preface, p. xiv). The conditions on `a` are `IsCh4Coeff`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

variable {d : ℕ}

/-- `Lu(t,x) = a^{ij}(t) u_{x^i x^j}(t,x)` (Krylov, p. 93, (1)), in terms of a matrix
`uxx i j = u_{x^i x^j}` of (Sobolev) second derivatives. -/
noncomputable def modelOp (a : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) (z : ℝ × (Fin d → ℝ)) : ℂ :=
  ∑ i, ∑ j, (a z.1 i j : ℂ) * uxx i j z

end ReactionDiffusionLib.Krylov

end
