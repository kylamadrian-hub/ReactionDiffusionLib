/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Viscosity.LegendreTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Lagrangian `L(I, x, v)` of the Hamiltonian `H(I, x, p)`

Calvez–Lam (arXiv:1809.05317v1), (1.5) (p. 4): "Here `L : ℝ × ℝᵈ × ℝᵈ → ℝ` is the Lagrangian
function, i.e. the Legendre transform (or convex conjugate) of `H` defined as:
`L(I, x, v) = sup_{p∈ℝᵈ} {p · v − H(I, x, p)}`."

The transform is taken in `p` for fixed `(I, x)`; see
`ReactionDiffusionLib.Viscosity.legendreTransform` for the junk-value convention (irrelevant
under (H1), which makes the supremum finite).

## Main definitions

* `CalvezLam.lagrangian`

## References

* V. Calvez, K.-Y. Lam, *Uniqueness of the viscosity solution of a constrained Hamilton–Jacobi
  equation*, arXiv:1809.05317v1, 2018.
-/

@[expose] public section

namespace CalvezLam

open ReactionDiffusionLib.Viscosity

/-- The Lagrangian `L(I, x, v) = sup_p (p · v − H(I, x, p))` of a Hamiltonian
`H : ℝ × ℝᵈ × ℝᵈ → ℝ` (Calvez–Lam (1.5)). -/
noncomputable def lagrangian {d : ℕ}
    (H : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (I : ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  legendreTransform (H I x) v

end CalvezLam
