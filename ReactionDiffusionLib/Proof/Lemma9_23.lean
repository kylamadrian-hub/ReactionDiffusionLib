/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.Lemma923

/-!
# Provider of Gilbarg–Trudinger, Lemma 9.23 (the cube decomposition lemma, (9.59))

Registered in `frozen-manifest.json` as the provider of the theorem
`ReactionDiffusionLib.GilbargTrudinger.gt_lemma_9_23`; it exports
`ReactionDiffusionLib.Proof.gt_lemma_9_23` with exactly the type of that statement.

The proof (`ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.gt_lemma_9_23_proof`) is
Gilbarg–Trudinger's induction on `m` (p. 249), with the cube decomposition (9.20) of §9.2 given
by Tau Ceti's Krylov–Safonov covering lemma on dyadic cubes, transported to `K₀`.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.GilbargTrudinger MeasureTheory

/-- Gilbarg–Trudinger, Lemma 9.23 (the cube decomposition lemma, (9.59)) (provider). -/
theorem gt_lemma_9_23 {n : ℕ} {z₀ : EuclideanSpace ℝ (Fin n)} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : IntegrableOn w {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z₀ i| < r₀})
    {δ C : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hC : 0 < C)
    (h957 : ∀ (k : ℝ) (z : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z i| < r} ⊆
          {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z₀ i| < r₀} →
        ENNReal.ofReal δ * volume {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z i| < r} ≤
            volume ({x : EuclideanSpace ℝ (Fin n) | (∀ i, |x i - z₀ i| < r₀) ∧ w x ≤ k} ∩
              {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z i| < r}) →
          ∀ᵐ x ∂(volume.restrict
              ({x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z₀ i| < r₀} ∩
                {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z i| < 3 * r})),
            w x - k ≤ C)
    (k : ℝ)
    (hk : 0 < volume {x : EuclideanSpace ℝ (Fin n) | (∀ i, |x i - z₀ i| < r₀) ∧ w x ≤ k}) :
    ∀ᵐ x ∂(volume.restrict {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z₀ i| < r₀}),
      w x - k ≤ C * (1 +
        Real.log
            ((volume {x : EuclideanSpace ℝ (Fin n) | (∀ i, |x i - z₀ i| < r₀) ∧ w x ≤ k}).toReal /
              (volume {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z₀ i| < r₀}).toReal) /
          Real.log δ) :=
  ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.gt_lemma_9_23_proof hr₀ hw hδ hδ1 hC h957 k hk

end ReactionDiffusionLib.Proof

end
