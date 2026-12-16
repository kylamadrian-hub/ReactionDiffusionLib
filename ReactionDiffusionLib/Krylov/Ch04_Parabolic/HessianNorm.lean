/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Complex.Basic

/-!
# The pointwise norm `|u_xx|` (Krylov, Preface, p. xiv)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Preface, p. xiv: "By `|D^n u(x)|` we mean any fixed norm of `D^n u(x)`". The Euclidean
(Frobenius) norm `(Σ_{i,j} |u_{x^i x^j}|²)^{1/2}` of the matrix of second derivatives is fixed
here; it enters `‖u_xx‖_{L_p}` in Theorem 4.3.8, (7) and (8), p. 109.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

variable {d : ℕ}

/-- The pointwise norm `|u_xx| = (Σ_{i,j} |u_{x^i x^j}|²)^{1/2}` (Krylov, Preface, p. xiv:
"any fixed norm"). -/
noncomputable def hessNorm {X : Type*} (uxx : Fin d → Fin d → X → ℂ) (z : X) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ‖uxx i j z‖ ^ 2)

end ReactionDiffusionLib.Krylov

end
