/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.CylMaximal
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.BallMaximal
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import ReactionDiffusionLib.Krylov.Internal.Ch03.BridgeEuclidean
import ReactionDiffusionLib.Krylov.Internal.Ch03.ComplexEuclideanThms

/-!
# Provider of Krylov, Theorem 3.3.2 (p. 87)

Registered in `frozen-manifest.json` as the provider of the theorem
`ReactionDiffusionLib.Krylov.krylov_thm_3_3_2`;
it exports `ReactionDiffusionLib.Proof.krylov_thm_3_3_2` with exactly the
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

/-- Krylov, Theorem 3.3.2 (p. 87) (provider). -/
theorem krylov_thm_3_3_2 (d : ℕ) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ⊤) :
    ∃ N : ℝ≥0,
      (∀ g : ℝ × (Fin d → ℝ) → ℂ, MemLp g p volume →
        MemLp (cylMaximal g) p volume ∧
          eLpNorm (cylMaximal g) p volume ≤ N * eLpNorm g p volume) ∧
      ∀ f : (Fin d → ℝ) → ℂ, MemLp f p volume →
        MemLp (ballMaximal f) p volume ∧
          eLpNorm (ballMaximal f) p volume ≤ N * eLpNorm f p volume :=
  by
  simp_rw [cylMaximal_eq_cylMaximalV, ballMaximal_eq_ballMaximalV]
  exact thm_3_3_2_full_complex d hp hp'.ne

end ReactionDiffusionLib.Proof

end
