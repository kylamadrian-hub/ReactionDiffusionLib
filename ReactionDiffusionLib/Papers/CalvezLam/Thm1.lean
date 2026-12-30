/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.Lagrangian
public import ReactionDiffusionLib.Papers.CalvezLam.SatisfiesG
public import ReactionDiffusionLib.Papers.CalvezLam.SatisfiesH1
public import ReactionDiffusionLib.Papers.CalvezLam.SatisfiesL1
public import ReactionDiffusionLib.Papers.CalvezLam.SatisfiesL2
public import ReactionDiffusionLib.Papers.CalvezLam.SatisfiesL3
public import ReactionDiffusionLib.Papers.CalvezLam.SatisfiesL4
public import ReactionDiffusionLib.Papers.CalvezLam.VariationalSolution
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import ReactionDiffusionLib.Proof.CalvezLam_Thm1

/-!
# Theorem 1: uniqueness of the constrained variational solution

Calvez–Lam (arXiv:1809.05317v1), Theorem 1 (p. 4): "Under the assumptions (L1)-(L4), suppose
that `I₁` and `I₂` are two non-negative BV functions associated with two variational solutions
`V₁` and `V₂` of (1.4) with the same initial data `g` satisfying (G). Then, `I₁` and `I₂` coincide
almost everywhere, and so do `V₁` and `V₂`."

Standing assumptions (p. 3): `H : ℝ × ℝᵈ × ℝᵈ → ℝ` is of class `𝒞²` and satisfies (H1); `L` is its
Legendre transform (1.5). "Associated": `Iⱼ` is the function attached to the constraint of (1.1),
i.e. `Vⱼ` "satisfies the constraint: `min V(t, ·) = 0`" (p. 4; (1.6) in the variational form),
for `t ∈ (0, T)` (the range of (1.1) and (1.4)), with the minimum attained (`EReal` values). The
non-negativity of `I₁`, `I₂` is not assumed (more general). `BV` on `(0, T)`: finite pointwise
variation on `(0, T)` (equivalent for this statement to the a.e.-class reading, since `V` depends
on `I` only a.e.).
The conclusion `V₁ = V₂` is stated at every `(t, x) ∈ (0, T) × ℝᵈ`.

## Main statements

* `CalvezLam.thm1`

## References

* V. Calvez, K.-Y. Lam, *Uniqueness of the viscosity solution of a constrained Hamilton–Jacobi
  equation*, arXiv:1809.05317v1, 2018.
-/

@[expose] public section

namespace CalvezLam

open MeasureTheory

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Calvez–Lam, Theorem 1.** Under (H1), (L1)–(L4) and (G), if `I₁, I₂` have bounded variation
on `(0, T)` and their variational solutions satisfy the constraint
`min_x Vⱼ(t, x) = 0` for `t ∈ (0, T)`, then `I₁ = I₂` a.e. on `(0, T)` and `V₁ = V₂` on
`(0, T) × ℝᵈ`. -/
theorem thm1 {d : ℕ} (H : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ) (I₁ I₂ : ℝ → ℝ)
    (hH : ContDiff ℝ 2
      (fun z : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => H z.1 z.2.1 z.2.2))
    (hH1 : SatisfiesH1 H)
    (hL1 : SatisfiesL1 (lagrangian H)) (hL2 : SatisfiesL2 (lagrangian H))
    (hL3 : SatisfiesL3 (lagrangian H)) (hL4 : SatisfiesL4 (lagrangian H))
    (hg : SatisfiesG g)
    (hI₁ : BoundedVariationOn I₁ (Set.Ioo 0 T)) (hI₂ : BoundedVariationOn I₂ (Set.Ioo 0 T))
    (hV₁ : ∀ t ∈ Set.Ioo 0 T, (∀ x, 0 ≤ variationalSolution (lagrangian H) I₁ g t x) ∧
      ∃ x, variationalSolution (lagrangian H) I₁ g t x = 0)
    (hV₂ : ∀ t ∈ Set.Ioo 0 T, (∀ x, 0 ≤ variationalSolution (lagrangian H) I₂ g t x) ∧
      ∃ x, variationalSolution (lagrangian H) I₂ g t x = 0) :
    I₁ =ᵐ[volume.restrict (Set.Ioo 0 T)] I₂ ∧
      ∀ t ∈ Set.Ioo 0 T, ∀ x,
        variationalSolution (lagrangian H) I₁ g t x =
          variationalSolution (lagrangian H) I₂ g t x :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.CalvezLam.thm1
      H g T I₁ I₂ hH hH1 hL1 hL2 hL3 hL4 hg hI₁ hI₂ hV₁ hV₂
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end CalvezLam
-- FROZEN_ANCHOR_SUFFIX_END
