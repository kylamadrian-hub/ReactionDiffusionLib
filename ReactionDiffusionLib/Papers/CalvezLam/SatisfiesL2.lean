/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Assumption (L2): monotonicity of `L` in `I`

Calvez–Lam (arXiv:1809.05317v1), p. 4: "(L2): `(∀ I, x, v) ∂L/∂I (I, x, v) > 0`."

## Main definitions

* `CalvezLam.SatisfiesL2`

## References

* V. Calvez, K.-Y. Lam, *Uniqueness of the viscosity solution of a constrained Hamilton–Jacobi
  equation*, arXiv:1809.05317v1, 2018.
-/

@[expose] public section

namespace CalvezLam

/-- Assumption (L2) of Calvez–Lam (p. 4): `∂L/∂I (I, x, v) > 0` for all `(I, x, v)`. -/
def SatisfiesL2 {d : ℕ} (L : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (I : ℝ) (x v : EuclideanSpace ℝ (Fin d)), 0 < deriv (fun J => L J x v) I

end CalvezLam
