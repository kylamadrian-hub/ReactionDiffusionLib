/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import PaperLib.Analysis.EllipticPDE.NonDivergence

/-!
# Generalized supersolutions of `L w ≥ μ w` in `D`, `B w ≥ 0` on `∂D ∩ ∂Ω` (Lam–Lou)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Definition
1.2.2 (p. 10), superequilibria in the generalized sense, defined from subequilibria "by
reversing the above inequalities", for `f(x, θ, Dθ) = μ θ`. In the definition of
subequilibria, every `x_0 ∈ Ω̄` has a neighbourhood `U` in `Ω̄` and a function
`θ̃ ∈ C^{2,1}(Ω̄_T)` with `θ ≥ θ̃` in `U` and `θ(x_0) = θ̃(x_0)`, where `θ̃` satisfies
`L θ̃(x_0) ≤ f(x_0, θ̃(x_0), Dθ̃(x_0))` if `x_0 ∈ Ω`, or `B θ̃(x_0) ≤ 0` if `x_0 ∈ ∂Ω`.
Reversed: `θ ≤ θ̃` in `U`, `L θ̃(x_0) ≥ f(x_0, θ̃(x_0), Dθ̃(x_0))`, `B θ̃(x_0) ≥ 0`. Here `f`
does not depend on `t`, and `θ̃` is taken of class `C²` on an open neighbourhood of `x_0` in
`ℝ^N`. Used on a subdomain `D = Ω'` in Lemma 1.3.9 ((1.31): "`L w ≥ 0` in `Ω'`,
`B w ≥ 0` in `(∂Ω') ∩ (∂Ω)` in the generalized sense") and with `D = Ω` in Corollary 1.3.10 and
Lemma 1.3.12.

## Main definitions

* `ReactionDiffusionLib.LamLou.IsObliqueGenSupersolution`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Definition
  1.1.1 (pp. 4–5), Definition 1.2.2 (p. 10), (1.31), (1.33), (1.35).
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

open TauCeti.PDE

/-- **Lam–Lou, Definition 1.2.2 (p. 10), superequilibrium in the generalized sense, on a
subdomain `D ⊆ Ω`.** `w` satisfies `L w ≥ μ w` in `D` and `B w ≥ 0` on `(∂D) ∩ (∂Ω)` in the
generalized sense: for each `x_0 ∈ D ∪ ((∂D) ∩ (∂Ω))` there are an open neighbourhood `V` of `x_0`
and a function `θ` of class `C²` on `V` with `w ≤ θ` on `V ∩ D̄`, `θ(x_0) = w(x_0)`, and
`L θ(x_0) ≥ μ θ(x_0)` if `x_0 ∈ D`, `B θ(x_0) = p(x_0) · ∇θ(x_0) + p_0(x_0) θ(x_0) ≥ 0` if
`x_0 ∈ (∂D) ∩ (∂Ω)`. Here `L θ = −nonDivergenceOp a b c θ = −a_{ij} D_{ij} θ − b_i D_i θ − c θ`.
For `D = Ω` the points are those of `Ω̄`, as in Definition 1.2.2. -/
def IsObliqueGenSupersolution {N : ℕ} (Ω D : Set (EuclideanSpace ℝ (Fin N)))
    (a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (c : EuclideanSpace ℝ (Fin N) → ℝ)
    (p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (p0 : EuclideanSpace ℝ (Fin N) → ℝ) (μ : ℝ) (w : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∀ x₀ ∈ D ∪ (frontier D ∩ frontier Ω),
    ∃ V : Set (EuclideanSpace ℝ (Fin N)), IsOpen V ∧ x₀ ∈ V ∧
      ∃ θ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiffOn ℝ 2 θ V ∧
        (∀ x ∈ V ∩ closure D, w x ≤ θ x) ∧ θ x₀ = w x₀ ∧
        (x₀ ∈ D → μ * θ x₀ ≤ -nonDivergenceOp a b c θ x₀) ∧
        (x₀ ∈ frontier D ∩ frontier Ω → 0 ≤ fderiv ℝ θ x₀ (p x₀) + p0 x₀ * θ x₀)

end ReactionDiffusionLib.LamLou

end
