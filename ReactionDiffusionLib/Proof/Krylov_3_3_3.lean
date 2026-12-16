/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.DyadicSharp
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.DyadicPartition
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.ParabolicDyadicPartition
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.CylSharp
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.BallSharp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import ReactionDiffusionLib.Krylov.Internal.Ch03.BridgeEuclidean
import ReactionDiffusionLib.Krylov.Internal.Ch03.ComplexEuclideanThms

/-!
# Provider of Krylov, Corollary 3.3.3 (p. 90)

Registered in `frozen-manifest.json` as the provider of the theorem
`ReactionDiffusionLib.Krylov.krylov_cor_3_3_3`;
it exports `ReactionDiffusionLib.Proof.krylov_cor_3_3_3` with exactly the
type of that statement.

The balls, cylinders, maximal and sharp functions of the statement are the internal `…V` ones at
`E = ℂ` (`ReactionDiffusionLib.Krylov.Internal.Ch03.BridgeEuclidean`); the internal complex result
is applied.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.Krylov
open MeasureTheory
open scoped ENNReal NNReal

/-- Krylov, Corollary 3.3.3 (p. 90) (provider). -/
theorem krylov_cor_3_3_3 (d : ℕ) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ⊤) :
    ∃ N : ℝ≥0,
      (∀ g : ℝ × (Fin d → ℝ) → ℂ, MemLp g p volume →
        eLpNorm (cylSharp g) p volume ≤
          N * eLpNorm (dyadicSharp volume (parabolicDyadicPartition d) g) p volume) ∧
      ∀ f : (Fin d → ℝ) → ℂ, MemLp f p volume →
        eLpNorm (ballSharp f) p volume ≤
          N * eLpNorm (dyadicSharp volume (dyadicPartition d) f) p volume :=
  by
  simp_rw [cylSharp_eq_cylSharpV, ballSharp_eq_ballSharpV]
  exact cor_3_3_3_full_complex d hp hp'.ne

end ReactionDiffusionLib.Proof

end
