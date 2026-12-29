/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import PaperLib.Analysis.EllipticPDE.NonDivergence

/-!
# Classical solutions of `L w = μ w` in `Ω`, `B w = 0` on `∂Ω` (Lam–Lou)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Definition
1.1.1(1)–(2) (p. 4) and Definition 1.2.2 (p. 10), the classical sense: "`θ ∈ C²(Ω) ∩ C¹(Ω̄)`
[...] satisfies in the classical sense" the relations everywhere in `Ω` and on `∂Ω`. Used for
"equalities hold in (1.33) in the classical sense" (Corollary 1.3.10) and "equalities hold in
(1.35)" / "equality holds in (1.36)" (Lemmas 1.3.12, 1.3.13).

## Main definitions

* `ReactionDiffusionLib.LamLou.IsObliqueClassicalSolution`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Definition
  1.1.1 (p. 4), Definition 1.2.2 (p. 10), (1.33), (1.35), (1.36).
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

open TauCeti.PDE

/-- **Lam–Lou, Definition 1.2.2 (p. 10), the classical sense.** `w ∈ C²(Ω) ∩ C¹(Ω̄)` satisfies
`L w = μ w` at every point of `Ω` and `B w = p · Dw + p_0 w = 0` at every point of `∂Ω`, where
`Dw` is the continuous extension of `fderiv ℝ w` to `Ω̄` (as in
`ReactionDiffusionLib.GilbargTrudinger.gt_thm_6_31`) and
`L w = −nonDivergenceOp a b c w = −a_{ij} D_{ij} w − b_i D_i w − c w`. -/
def IsObliqueClassicalSolution {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (c : EuclideanSpace ℝ (Fin N) → ℝ)
    (p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (p0 : EuclideanSpace ℝ (Fin N) → ℝ) (μ : ℝ) (w : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ContDiffOn ℝ 2 w Ω ∧ ContinuousOn w (closure Ω) ∧
    ∃ Dw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ,
      ContinuousOn Dw (closure Ω) ∧ Set.EqOn Dw (fderiv ℝ w) Ω ∧
      (∀ x ∈ Ω, -nonDivergenceOp a b c w x = μ * w x) ∧
      ∀ x ∈ frontier Ω, Dw x (p x) + p0 x * w x = 0

end ReactionDiffusionLib.LamLou

end
