/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Assumption (L4): control of `dₓL` by `L`

Calvez–Lam (arXiv:1809.05317v1), p. 4: "We need two supplementary conditions, to be satisfied
locally in `I ∈ (−J, J)` for any constant `J > 0`: [...]
(L4): For each `K > 0`, there exists positive constants `α_K, β_K` such that
`(∀ I, x, v) ∈ (−J, J) × B(0, K) × ℝᵈ   |dₓL(I, x, v)| ≤ α_K + β_K L(I, x, v)`."

Encoding: for every `J > 0` and `K > 0` there are `α, β > 0` (depending on `J` and `K`);
`B(0, K)` is the open ball `{|x| < K}` (the closed ball gives an equivalent assumption, since
`K` is arbitrary); `|dₓL|` is the operator norm of the Fréchet derivative of
`x ↦ L(I, x, v)` (= the Euclidean norm of the gradient).

## Main definitions

* `CalvezLam.SatisfiesL4`

## References

* V. Calvez, K.-Y. Lam, *Uniqueness of the viscosity solution of a constrained Hamilton–Jacobi
  equation*, arXiv:1809.05317v1, 2018.
-/

@[expose] public section

namespace CalvezLam

/-- Assumption (L4) of Calvez–Lam (p. 4): for every `J > 0` and `K > 0` there are `α, β > 0`
with `|dₓL(I, x, v)| ≤ α + β L(I, x, v)` for `I ∈ (−J, J)`, `|x| < K`, `v ∈ ℝᵈ`. -/
def SatisfiesL4 {d : ℕ} (L : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ J > (0 : ℝ), ∀ K > (0 : ℝ), ∃ α > (0 : ℝ), ∃ β > (0 : ℝ),
    ∀ I ∈ Set.Ioo (-J) J, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) K,
      ∀ v : EuclideanSpace ℝ (Fin d),
      ‖fderiv ℝ (fun y => L I y v) x‖ ≤ α + β * L I x v

end CalvezLam
