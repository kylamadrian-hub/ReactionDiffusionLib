/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import PaperLib.Analysis.EllipticPDE.NonDivergence

/-!
# Generalized superequilibria of (1.13) (Lam–Lou, Definition 1.2.2)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Definition
1.2.2 (p. 10): "And we say that `θ ∈ C(Ω̄)` is a subequilibrium of (1.13) in the generalized
sense if for each `x_0 ∈ Ω̄`, there exist a neighborhood `U` of `x_0` in `Ω̄` and a function
`θ̃ ∈ C^{2,1}(Ω̄)` such that `θ ≥ θ̃` in `U`, `θ(x_0) = θ̃(x_0)`, and `θ̃` satisfies
`L θ̃(x_0) ≤ f(x_0, θ̃(x_0), Dθ̃(x_0))` if `x_0 ∈ Ω`, or `B θ̃(x_0) ≤ 0` if `x_0 ∈ ∂Ω`.
Analogously, we define the notion of superequilibrium in the classical and generalized sense by
reversing the above inequalities."

## Main definitions

* `ReactionDiffusionLib.LamLou.IsObliqueGenSuperequilibrium`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Definition
  1.2.2, p. 10.
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

open TauCeti.PDE

/-- **Lam–Lou, Definition 1.2.2 (p. 10), superequilibrium in the generalized sense.** For
time-independent coefficients and `f = f(x, s, ξ)`: for each `x_0 ∈ Ω̄` there are an open
neighbourhood `V` of `x_0` and `φ` of class `C²` on `V` with `θ ≤ θ̃` in `U` read on `V ∩ Ω̄`,
`φ(x_0) = θ(x_0)`, and `L φ(x_0) ≥ f(x_0, φ(x_0), ∇φ(x_0))` if `x_0 ∈ Ω`,
`B φ(x_0) = p(x_0) · ∇φ(x_0) + p^0(x_0) φ(x_0) ≥ 0` if `x_0 ∈ ∂Ω`. The touching function is
read as in `IsObliqueGenSupersolution` (`C²` on an open neighbourhood in `ℝ^N`); for
`f(x, s, ξ) = μ s` this definition coincides with `IsObliqueGenSupersolution Ω Ω a b c p p0 μ`. -/
def IsObliqueGenSuperequilibrium {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (c : EuclideanSpace ℝ (Fin N) → ℝ)
    (p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (p0 : EuclideanSpace ℝ (Fin N) → ℝ)
    (f : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (θ : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∀ x₀ ∈ closure Ω, ∃ V : Set (EuclideanSpace ℝ (Fin N)), IsOpen V ∧ x₀ ∈ V ∧
    ∃ φ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiffOn ℝ 2 φ V ∧
      (∀ x ∈ V ∩ closure Ω, θ x ≤ φ x) ∧ φ x₀ = θ x₀ ∧
      (x₀ ∈ Ω → f x₀ (φ x₀) (gradient φ x₀) ≤ -nonDivergenceOp a b c φ x₀) ∧
      (x₀ ∈ frontier Ω → 0 ≤ fderiv ℝ φ x₀ (p x₀) + p0 x₀ * φ x₀)

end ReactionDiffusionLib.LamLou

end
