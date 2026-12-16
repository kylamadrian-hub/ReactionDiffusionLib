/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.Condition947
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.HasW2pWeakDerivs
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.StrongOp
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.Thm922

/-!
# Provider of Gilbarg–Trudinger, Theorem 9.22 (the weak Harnack inequality, (9.52))

Registered in `frozen-manifest.json` as the provider of the theorem
`ReactionDiffusionLib.GilbargTrudinger.gt_thm_9_22`; it exports
`ReactionDiffusionLib.Proof.gt_thm_9_22` with exactly the type of that statement.

The proof (`ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.gt_thm_9_22_proof`) follows
Gilbarg–Trudinger's route: the measure estimate of §9.7 with lower-order terms, the weak Harnack
inequality at small scales via Lemma 9.23, and its extension to `B_R(y)` by chains of balls.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.GilbargTrudinger MeasureTheory Metric
open scoped ENNReal

/-- Gilbarg–Trudinger, Theorem 9.22 (the weak Harnack inequality, (9.52)) (provider). -/
theorem gt_thm_9_22 {n : ℕ} (hn : 0 < n) (γ K : ℝ) :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}
        {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c u f : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
        {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {lam ν R : ℝ}
        {y : EuclideanSpace ℝ (Fin n)},
        IsOpen Ω → Condition947 Ω a b c lam γ ν →
        HasW2pWeakDerivs Ω n u Du D2u →
        (∀ᵐ x ∂(volume.restrict Ω), strongOp a b c u Du D2u x ≤ f x) →
        MemLp f n (volume.restrict Ω) →
        ball y (2 * R) ⊆ Ω → (∀ᵐ x ∂(volume.restrict (ball y (2 * R))), 0 ≤ u x) →
        ν * R ^ 2 ≤ K →
        ∀ᵐ x' ∂(volume.restrict (ball y R)),
          ((volume (ball y R))⁻¹ * ∫⁻ z in ball y R, ENNReal.ofReal (u z) ^ p) ^ p⁻¹ ≤
            ENNReal.ofReal C *
              (ENNReal.ofReal (u x') +
                ENNReal.ofReal (R / lam) * eLpNorm f n (volume.restrict (ball y (2 * R)))) :=
  ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.gt_thm_9_22_proof hn γ K

end ReactionDiffusionLib.Proof

end
