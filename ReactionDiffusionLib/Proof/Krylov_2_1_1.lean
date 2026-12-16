/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.ParabolicHalfSpace
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsC1k2Witness
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.DnNorm
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.IsCh4Coeff
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import ReactionDiffusionLib.Krylov.Internal.Ch02.HigherKLemma211

/-!
# Provider of Krylov, Lemma 2.1.1 (p. 46)

Registered in `frozen-manifest.json` as the provider of the theorem
`ReactionDiffusionLib.Krylov.krylov_lemma_2_1_1`;
it exports `ReactionDiffusionLib.Proof.krylov_lemma_2_1_1` with exactly the
type of that statement.

The internal `HigherK.krylov_lemma_2_1_1_all_k` has exactly this statement.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.Krylov
open MeasureTheory
open scoped NNReal ENNReal

/-- Krylov, Lemma 2.1.1 (p. 46) (provider). -/
theorem krylov_lemma_2_1_1 (d : ℕ) {κ : ℝ} (hκ : 0 < κ) (k : ℕ) :
    ∃ N : ℝ≥0, ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a → ∀ lam : ℝ, 0 < lam →
      ∀ (T : WithBot ℝ) (D Dt : (Fin d → ℕ) → ℝ × (Fin d → ℝ) → ℂ),
        IsC1k2Witness k (halfSpace d T) D Dt →
        (∃ R : ℝ, ∀ z ∈ halfSpace d T, R < |z.1| + ‖z.2‖ → D 0 z = 0) →
        ∀ n : ℕ, n ≤ k →
          eLpNorm (dnNorm n fun α (_ : Unit) => Dt α) 2 (volume.restrict (halfSpace d T)) +
              eLpNorm (dnNorm n fun α (c : Fin d × Fin d) =>
                D (α + Pi.single c.1 1 + Pi.single c.2 1)) 2
                (volume.restrict (halfSpace d T)) +
              ENNReal.ofReal (Real.sqrt lam) *
                eLpNorm (dnNorm n fun α (i : Fin d) => D (α + Pi.single i 1)) 2
                  (volume.restrict (halfSpace d T)) +
              ENNReal.ofReal lam *
                eLpNorm (dnNorm n fun α (_ : Unit) => D α) 2 (volume.restrict (halfSpace d T)) ≤
            (N : ℝ≥0∞) * eLpNorm (dnNorm n fun α (_ : Unit) z =>
                Dt α z + ∑ i, ∑ j, (a z.1 i j : ℂ) * D (α + Pi.single i 1 + Pi.single j 1) z -
                  (lam : ℂ) * D α z) 2 (volume.restrict (halfSpace d T)) :=
  HigherK.krylov_lemma_2_1_1_all_k d hκ k

end ReactionDiffusionLib.Proof

end
