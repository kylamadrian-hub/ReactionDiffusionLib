/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Assumption (H1): strict convexity and superlinearity of `H` in `p`

Calvez–Lam (arXiv:1809.05317v1), p. 3: "We restrict to `𝒞²` Hamiltonian functions `H(I, x, p)`
which are convex and super-linear with respect to the third variable `p`:
(H1): `(∀ I, x, p) d²_{p,p} H(I, x, p) > 0`, `(∀ I, x) lim_{|p|→+∞} H(I, x, p)/|p| = +∞`."

Encoding: `d²_{p,p} H > 0` as positive definiteness of the second Fréchet derivative of
`p ↦ H(I, x, p)`; `|p| → +∞` as the cocompact filter of `ℝᵈ`. The `𝒞²` regularity of `H` is a
separate hypothesis of each statement.

## Main definitions

* `CalvezLam.SatisfiesH1`

## References

* V. Calvez, K.-Y. Lam, *Uniqueness of the viscosity solution of a constrained Hamilton–Jacobi
  equation*, arXiv:1809.05317v1, 2018.
-/

@[expose] public section

namespace CalvezLam

open Filter

/-- Assumption (H1) of Calvez–Lam (p. 3): `d²_{p,p} H(I, x, p)` is positive definite for all
`(I, x, p)`, and `H(I, x, p) / |p| → +∞` as `|p| → ∞`, for all `(I, x)`. -/
def SatisfiesH1 {d : ℕ} (H : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ (I : ℝ) (x p w : EuclideanSpace ℝ (Fin d)), w ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (H I x)) p w w) ∧
    ∀ (I : ℝ) (x : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun p => H I x p / ‖p‖) (cocompact (EuclideanSpace ℝ (Fin d))) atTop

end CalvezLam
