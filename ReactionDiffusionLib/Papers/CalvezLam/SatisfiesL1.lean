/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Assumption (L1): strict convexity of `L` in `v`

Calvez–Lam (arXiv:1809.05317v1), p. 4: "(L1): `(∀ I, x, v) d²_{v,v} L(I, x, v) > 0`."

Encoding: positive definiteness of the second Fréchet derivative of `v ↦ L(I, x, v)`.

## Main definitions

* `CalvezLam.SatisfiesL1`

## References

* V. Calvez, K.-Y. Lam, *Uniqueness of the viscosity solution of a constrained Hamilton–Jacobi
  equation*, arXiv:1809.05317v1, 2018.
-/

@[expose] public section

namespace CalvezLam

/-- Assumption (L1) of Calvez–Lam (p. 4): `d²_{v,v} L(I, x, v)` is positive definite for all
`(I, x, v)`. -/
def SatisfiesL1 {d : ℕ} (L : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (I : ℝ) (x v w : EuclideanSpace ℝ (Fin d)), w ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (L I x)) v w w

end CalvezLam
