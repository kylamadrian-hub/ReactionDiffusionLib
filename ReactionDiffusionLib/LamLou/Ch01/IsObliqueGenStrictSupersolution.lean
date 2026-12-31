/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import PaperLib.Analysis.EllipticPDE.NonDivergence

/-!
# Strict generalized supersolutions of `L w > μ w` in `D`, `B w ≥ 0` on `∂D ∩ ∂Ω` (Lam–Lou)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Remark
1.1.2(1) (p. 5): `u_t + L u < f(x, t, u, Du)` in `Ω_T` in the generalized sense means statement
3 of Definition 1.1.1 with the inequality in (1.6) made strict, and `u_t + L u > f(x, t, u, Du)`
is defined in the same way. Used, with the elliptic (time-independent) form of Definition 1.2.2
(p. 10), in Remark 1.3.11 (p. 19), which concerns a "strict positive supersolution" `w` and
compares it with the principal eigenfunction `φ_1 > 0`. The strict inequality concerns the
equation only; the boundary inequality `B w ≥ 0` is not strict (the eigenfunction `φ_1` named in the
remark has `B φ_1 = 0`).

## Main definitions

* `ReactionDiffusionLib.LamLou.IsObliqueGenStrictSupersolution`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Definition
  1.1.1 (pp. 4–5), Remark 1.1.2(1) (p. 5), Definition 1.2.2 (p. 10), Remark 1.3.11 (p. 19).
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

open TauCeti.PDE

/-- **Lam–Lou, Remark 1.1.2(1) (p. 5) with Definition 1.2.2 (p. 10): strict superequilibrium in
the generalized sense, on a subdomain `D ⊆ Ω`.** `w` satisfies `L w > μ w` in `D` and `B w ≥ 0`
on `(∂D) ∩ (∂Ω)` in the generalized sense: for each `x_0 ∈ D ∪ ((∂D) ∩ (∂Ω))` there are an open
neighbourhood `V` of `x_0` and a function `θ` of class `C²` on `V` with `w ≤ θ` on `V ∩ D̄`,
`θ(x_0) = w(x_0)`, and `L θ(x_0) > μ θ(x_0)` if `x_0 ∈ D`,
`B θ(x_0) = p(x_0) · ∇θ(x_0) + p_0(x_0) θ(x_0) ≥ 0` if `x_0 ∈ (∂D) ∩ (∂Ω)`. Here
`L θ = −nonDivergenceOp a b c θ = −a_{ij} D_{ij} θ − b_i D_i θ − c θ`. This is
`IsObliqueGenSupersolution` with the interior inequality made strict. -/
def IsObliqueGenStrictSupersolution {N : ℕ} (Ω D : Set (EuclideanSpace ℝ (Fin N)))
    (a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (c : EuclideanSpace ℝ (Fin N) → ℝ)
    (p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (p0 : EuclideanSpace ℝ (Fin N) → ℝ) (μ : ℝ) (w : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∀ x₀ ∈ D ∪ (frontier D ∩ frontier Ω),
    ∃ V : Set (EuclideanSpace ℝ (Fin N)), IsOpen V ∧ x₀ ∈ V ∧
      ∃ θ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiffOn ℝ 2 θ V ∧
        (∀ x ∈ V ∩ closure D, w x ≤ θ x) ∧ θ x₀ = w x₀ ∧
        (x₀ ∈ D → μ * θ x₀ < -nonDivergenceOp a b c θ x₀) ∧
        (x₀ ∈ frontier D ∩ frontier Ω → 0 ≤ fderiv ℝ θ x₀ (p x₀) + p0 x₀ * θ x₀)

end ReactionDiffusionLib.LamLou

end
