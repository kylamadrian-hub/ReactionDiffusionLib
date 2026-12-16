/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.Condition947
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.HasW2pWeakDerivs
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.StrongOp
import ReactionDiffusionLib.GilbargTrudinger.Internal.Ch09.Eq951

/-!
# Provider of Gilbarg–Trudinger, (9.51) (the mean value inequality)

Registered in `frozen-manifest.json` as the provider of the theorem
`ReactionDiffusionLib.GilbargTrudinger.gt_eq_9_51`; it exports
`ReactionDiffusionLib.Proof.gt_eq_9_51` with exactly the type of that statement.

The proof (`ReactionDiffusionLib.GilbargTrudinger.gt_eq_9_51_core`) applies Theorem 9.20 with
`p = 1`, `f = 0`, `Ω = B_R(y)` at radius `R/2`, and passes from almost every point of
`B_{R/2}(y)` to `y` by continuity.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.GilbargTrudinger MeasureTheory Metric
open scoped ENNReal

/-- Gilbarg–Trudinger, (9.51) (the mean value inequality) (provider). -/
theorem gt_eq_9_51 {n : ℕ} (hn : 0 < n) (γ K : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c u : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
        {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {lam ν R : ℝ}
        {y : EuclideanSpace ℝ (Fin n)},
        0 < R → Condition947 (ball y R) a b c lam γ ν →
        HasW2pWeakDerivs (ball y R) n u Du D2u → ContinuousOn u (ball y R) →
        (∀ᵐ x ∂(volume.restrict (ball y R)), 0 ≤ strongOp a b c u Du D2u x) →
        (∀ᵐ x ∂(volume.restrict (ball y R)), 0 ≤ u x) →
        ν * R ^ 2 ≤ K →
        u y ≤ C / R ^ n * ∫ x in ball y R, u x :=
  gt_eq_9_51_core hn γ K

end ReactionDiffusionLib.Proof

end
