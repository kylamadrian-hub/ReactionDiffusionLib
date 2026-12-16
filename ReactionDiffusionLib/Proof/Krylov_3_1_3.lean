/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.IsFiltrationOfPartitions
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.ParabolicDyadicPartition
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import ReactionDiffusionLib.Krylov.Internal.Ch03.BridgeCc
import ReactionDiffusionLib.Krylov.Internal.Ch03.BridgeFiltration
import ReactionDiffusionLib.Krylov.Internal.Ch03.ParabolicDyadic

/-!
# Provider of Krylov, Example 3.1.3 (p. 74)

Registered in `frozen-manifest.json` as the provider of the theorem
`ReactionDiffusionLib.Krylov.krylov_example_3_1_3`;
it exports `ReactionDiffusionLib.Proof.krylov_example_3_1_3` with exactly the
type of that statement.

The internal real filtration of the parabolic dyadic cubes (`N₀ = 2^{d+2}`) is turned into the
complex one (`IsFiltrationOfPartitionsR.toComplex`, `𝕃 = C_c`).
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.Krylov
open MeasureTheory
open scoped NNReal

/-- Krylov, Example 3.1.3 (p. 74) (provider). -/
theorem krylov_example_3_1_3 (d : ℕ) :
    ∃ N₀ : ℝ≥0, IsFiltrationOfPartitions volume
      {f : ℝ × (Fin d → ℝ) → ℂ | Continuous f ∧ HasCompactSupport f}
      (parabolicDyadicPartition d) N₀ :=
  ⟨2 ^ (d + 2), (isFiltrationOfPartitions_parabolicDyadic d).toComplex _
    (fun _ hf => ccRe_im hf) fun _ hg₁ _ hg₂ => cc_mk hg₁ hg₂⟩

end ReactionDiffusionLib.Proof

end
