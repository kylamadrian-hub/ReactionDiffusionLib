/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.Condition947
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.HasW2pWeakDerivs
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.StrongOp
import ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.Thm922

/-!
# Provider of Gilbarg–Trudinger, Corollary 9.25 (the Harnack inequality, (9.63))

Registered in `frozen-manifest.json` as the provider of the theorem
`ReactionDiffusionLib.GilbargTrudinger.gt_cor_9_25`; it exports
`ReactionDiffusionLib.Proof.gt_cor_9_25` with exactly the type of that statement.

The proof (`ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.gt_cor_9_25_proof`) combines
Theorem 9.20 (local maximum principle) and Theorem 9.22 (weak Harnack inequality), as in
Gilbarg–Trudinger, p. 250.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.GilbargTrudinger MeasureTheory Metric

/-- Gilbarg–Trudinger, Corollary 9.25 (the Harnack inequality, (9.63)) (provider). -/
theorem gt_cor_9_25 {n : ℕ} (hn : 0 < n) (γ K : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}
        {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c u : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
        {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {lam ν R : ℝ}
        {y : EuclideanSpace ℝ (Fin n)},
        IsOpen Ω → Condition947 Ω a b c lam γ ν →
        HasW2pWeakDerivs Ω n u Du D2u →
        (∀ᵐ x ∂(volume.restrict Ω), strongOp a b c u Du D2u x = 0) →
        (∀ᵐ x ∂(volume.restrict Ω), 0 ≤ u x) →
        ball y (2 * R) ⊆ Ω → ν * R ^ 2 ≤ K →
        ∀ᵐ x' ∂(volume.restrict (ball y R)), ∀ᵐ x ∂(volume.restrict (ball y R)),
          u x ≤ C * u x' :=
  ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.gt_cor_9_25_proof hn γ K

end ReactionDiffusionLib.Proof

end
