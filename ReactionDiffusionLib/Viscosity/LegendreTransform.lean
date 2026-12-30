/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The Legendre transform (convex conjugate) of a real function

For `f : E → ℝ` on a real inner product space, the Legendre transform is
`f^*(v) = sup_{p ∈ E} (⟪p, v⟫ - f p)`.

Calvez–Lam (arXiv:1809.05317v1), (1.5) (p. 4):
"`L(I, x, v) = sup_{p∈ℝᵈ} {p · v − H(I, x, p)}`".

The supremum is the real `iSup`. When `p ↦ ⟪p, v⟫ - f p` is not bounded above (for instance
when `f` is not superlinear), Mathlib's convention gives the value `0`; every statement that uses
this definition assumes superlinearity of `f`, under which the supremum is finite and attained.

## Main definitions

* `ReactionDiffusionLib.Viscosity.legendreTransform`

## References

* V. Calvez, K.-Y. Lam, *Uniqueness of the viscosity solution of a constrained Hamilton–Jacobi
  equation*, arXiv:1809.05317v1, 2018, (1.5).
* R. T. Rockafellar, *Convex analysis*, Princeton University Press, 1970, §12.
-/

@[expose] public section

namespace ReactionDiffusionLib.Viscosity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Legendre transform (convex conjugate) `f^*(v) = sup_p (⟪p, v⟫ - f p)` of `f : E → ℝ`
(Calvez–Lam (1.5)). Real-valued; the value is meaningful when the supremum is finite (e.g. `f`
superlinear). -/
noncomputable def legendreTransform (f : E → ℝ) (v : E) : ℝ :=
  ⨆ p : E, (inner ℝ p v - f p)

end ReactionDiffusionLib.Viscosity
