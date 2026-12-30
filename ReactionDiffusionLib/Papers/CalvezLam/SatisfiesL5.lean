/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Assumption (L5): `v = 0` minimizes `L(I, x, ·)`

Calvez–Lam (arXiv:1809.05317v1), Theorem 9 (p. 13):
"(L5): `(∀ I, x, v)  L(I, x, v) ≥ L(I, x, 0)`."

## Main definitions

* `CalvezLam.SatisfiesL5`

## References

* V. Calvez, K.-Y. Lam, *Uniqueness of the viscosity solution of a constrained Hamilton–Jacobi
  equation*, arXiv:1809.05317v1, 2018.
-/

@[expose] public section

namespace CalvezLam

/-- Assumption (L5) of Calvez–Lam (p. 13): `L(I, x, v) ≥ L(I, x, 0)` for all `(I, x, v)`. -/
def SatisfiesL5 {d : ℕ} (L : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (I : ℝ) (x v : EuclideanSpace ℝ (Fin d)), L I x 0 ≤ L I x v

end CalvezLam
