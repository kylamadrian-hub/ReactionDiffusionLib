/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import PaperLib.Analysis.EllipticPDE.NonDivergence

/-!
# Classical subequilibria of (1.13) (Lam–Lou, Definition 1.2.2)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Definition
1.2.2 (p. 10). In the book: for `f = f(x, u, Du)` independent of `t`, a function
`θ ∈ C²(Ω) ∩ C¹(Ω̄)` is a classical subequilibrium of (1.13) if it satisfies (1.15)
`L θ ≤ f(x, θ, Dθ)` in `Ω`, `B θ ≤ 0` on `∂Ω` in the classical sense; superequilibria (classical
and generalized) are defined "by reversing the above inequalities".

## Main definitions

* `ReactionDiffusionLib.LamLou.IsObliqueClassicalSubequilibrium`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, (1.13),
  p. 9; Definition 1.2.2, (1.15), p. 10.
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

open TauCeti.PDE

/-- **Lam–Lou, Definition 1.2.2 (p. 10), subequilibrium in the classical sense.** For
time-independent coefficients and `f = f(x, s, ξ)`: `θ ∈ C²(Ω) ∩ C¹(Ω̄)` with
`L θ ≤ f(x, θ, Dθ)` at every point of `Ω` and `B θ = p · Dθ + p^0 θ ≤ 0` at every point of
`∂Ω`, where `Dθ` is the continuous extension of `fderiv ℝ θ` to `Ω̄` (as in
`IsObliqueClassicalSolution`), `L θ = −nonDivergenceOp a b c θ` and `f` is evaluated at the
gradient `∇θ(x)` (the vector `(D_1 θ, …, D_N θ)`). -/
def IsObliqueClassicalSubequilibrium {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (c : EuclideanSpace ℝ (Fin N) → ℝ)
    (p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (p0 : EuclideanSpace ℝ (Fin N) → ℝ)
    (f : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (θ : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ContDiffOn ℝ 2 θ Ω ∧ ContinuousOn θ (closure Ω) ∧
    ∃ Dθ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ,
      ContinuousOn Dθ (closure Ω) ∧ Set.EqOn Dθ (fderiv ℝ θ) Ω ∧
      (∀ x ∈ Ω, -nonDivergenceOp a b c θ x ≤ f x (θ x) (gradient θ x)) ∧
      ∀ x ∈ frontier Ω, Dθ x (p x) + p0 x * θ x ≤ 0

end ReactionDiffusionLib.LamLou

end
