/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Assumption (G) on the initial data

Calvez–Lam (arXiv:1809.05317v1), p. 4: "Finally, we assume the initial data `g` to be locally
Lipschitz continuous, non-negative and coercive:
(G): `g ∈ W^{1,∞}_loc(ℝᵈ)`, `min_{x∈ℝᵈ} g(x) = 0`, and `lim_{|x|→∞} g(x) = +∞`."

Encoding: `W^{1,∞}_loc(ℝᵈ)` as `LocallyLipschitz` (the continuous representative; equivalent);
`min g = 0` as `g ≥ 0` with a zero; `|x| → ∞` as the cocompact filter.

## Main definitions

* `CalvezLam.SatisfiesG`

## References

* V. Calvez, K.-Y. Lam, *Uniqueness of the viscosity solution of a constrained Hamilton–Jacobi
  equation*, arXiv:1809.05317v1, 2018.
-/

@[expose] public section

namespace CalvezLam

open Filter

/-- Assumption (G) of Calvez–Lam (p. 4): `g` is locally Lipschitz, `min g = 0`, and
`g(x) → +∞` as `|x| → ∞`. -/
def SatisfiesG {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  LocallyLipschitz g ∧ (∀ x, 0 ≤ g x) ∧ (∃ x, g x = 0) ∧
    Tendsto g (cocompact (EuclideanSpace ℝ (Fin d))) atTop

end CalvezLam
