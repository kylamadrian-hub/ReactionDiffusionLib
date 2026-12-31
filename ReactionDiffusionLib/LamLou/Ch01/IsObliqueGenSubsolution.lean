/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import PaperLib.Analysis.EllipticPDE.NonDivergence

/-!
# Generalized subsolutions of `L u ≤ μ u` in `D`, `B u ≤ 0` on `∂D ∩ ∂Ω` (Lam–Lou)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Definition
1.2.2 (p. 10), subequilibria in the generalized sense, for `f(x, θ, Dθ) = μ θ`. In the book:
every `x_0 ∈ Ω̄` has a neighborhood `U` in `Ω̄` with a function `θ̃ ∈ C^{2,1}(Ω̄_T)` such that
`θ ≥ θ̃` in `U`, `θ(x_0) = θ̃(x_0)`, and `L θ̃(x_0) ≤ f(x_0, θ̃(x_0), Dθ̃(x_0))` when `x_0 ∈ Ω`,
`B θ̃(x_0) ≤ 0` when `x_0 ∈ ∂Ω`. Here `f`
does not depend on `t`, and `θ̃` is taken of class `C²` on an open neighbourhood of `x_0` in
`ℝ^N`. Used on a subdomain `D = Ω'` in Lemma 1.3.9 ((1.32)) and with `D = Ω` in Corollary 1.3.10
and Lemma 1.3.13.

## Main definitions

* `ReactionDiffusionLib.LamLou.IsObliqueGenSubsolution`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Definition
  1.1.1 (pp. 4–5), Definition 1.2.2 (p. 10), (1.32), (1.34), (1.36).
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

open TauCeti.PDE

/-- **Lam–Lou, Definition 1.2.2 (p. 10), subequilibrium in the generalized sense, on a
subdomain `D ⊆ Ω`.** `u` satisfies `L u ≤ μ u` in `D` and `B u ≤ 0` on `(∂D) ∩ (∂Ω)` in the
generalized sense: for each `x_0 ∈ D ∪ ((∂D) ∩ (∂Ω))` there are an open neighbourhood `V` of `x_0`
and a function `θ` of class `C²` on `V` with `θ ≤ u` on `V ∩ D̄`, `θ(x_0) = u(x_0)`, and
`L θ(x_0) ≤ μ θ(x_0)` if `x_0 ∈ D`, `B θ(x_0) = p(x_0) · ∇θ(x_0) + p_0(x_0) θ(x_0) ≤ 0` if
`x_0 ∈ (∂D) ∩ (∂Ω)`. Here `L θ = −nonDivergenceOp a b c θ = −a_{ij} D_{ij} θ − b_i D_i θ − c θ`.
For `D = Ω` the points are those of `Ω̄`, as in Definition 1.2.2. -/
def IsObliqueGenSubsolution {N : ℕ} (Ω D : Set (EuclideanSpace ℝ (Fin N)))
    (a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (c : EuclideanSpace ℝ (Fin N) → ℝ)
    (p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (p0 : EuclideanSpace ℝ (Fin N) → ℝ) (μ : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∀ x₀ ∈ D ∪ (frontier D ∩ frontier Ω),
    ∃ V : Set (EuclideanSpace ℝ (Fin N)), IsOpen V ∧ x₀ ∈ V ∧
      ∃ θ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiffOn ℝ 2 θ V ∧
        (∀ x ∈ V ∩ closure D, θ x ≤ u x) ∧ θ x₀ = u x₀ ∧
        (x₀ ∈ D → -nonDivergenceOp a b c θ x₀ ≤ μ * θ x₀) ∧
        (x₀ ∈ frontier D ∩ frontier Ω → fderiv ℝ θ x₀ (p x₀) + p0 x₀ * θ x₀ ≤ 0)

end ReactionDiffusionLib.LamLou

end
