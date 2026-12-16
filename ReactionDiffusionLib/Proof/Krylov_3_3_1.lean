/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.DyadicSharp
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.ParabolicDyadicPartition
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.CylSharp
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.BallSharp
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import ReactionDiffusionLib.Krylov.Internal.Ch03.BridgeEuclidean
import ReactionDiffusionLib.Krylov.Internal.Ch03.ComplexEuclideanThms

/-!
# Provider of Krylov, Theorem 3.3.1 (p. 87)

Registered in `frozen-manifest.json` as the provider of the theorem
`ReactionDiffusionLib.Krylov.krylov_thm_3_3_1`;
it exports `ReactionDiffusionLib.Proof.krylov_thm_3_3_1` with exactly the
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

/-- Krylov, Theorem 3.3.1 (p. 87) (provider). -/
theorem krylov_thm_3_3_1 (d : ℕ) :
    (∃ N : ℝ≥0, ∀ g : ℝ × (Fin d → ℝ) → ℂ, LocallyIntegrable g volume → ∀ z,
      dyadicSharp volume (parabolicDyadicPartition d) g z ≤ N * cylSharp g z) ∧
    ∀ p : ℝ≥0∞, 1 < p → p < ⊤ → ∃ N : ℝ≥0,
      (∀ g : ℝ × (Fin d → ℝ) → ℂ, MemLp g p volume →
        eLpNorm g p volume ≤ N * eLpNorm (cylSharp g) p volume) ∧
      (0 < d → ∀ f : (Fin d → ℝ) → ℂ, MemLp f p volume →
        eLpNorm f p volume ≤ N * eLpNorm (ballSharp f) p volume) :=
  by
  simp_rw [cylSharp_eq_cylSharpV, ballSharp_eq_ballSharpV]
  refine ⟨(thm_3_3_1_complex d).1, fun p hp hp' => ?_⟩
  obtain ⟨N₁, h₁⟩ := (thm_3_3_1_complex d).2 p hp hp'.ne
  rcases Nat.eq_zero_or_pos d with hd | hd
  · exact ⟨N₁, h₁, fun hd' => absurd hd (Nat.pos_iff_ne_zero.1 hd')⟩
  obtain ⟨N₂, h₂⟩ := thm_3_3_1_elliptic_complex hd hp hp'.ne
  refine ⟨max N₁ N₂, fun g hg => (h₁ g hg).trans ?_, fun _ f hf => (h₂ f hf).trans ?_⟩
  · gcongr
    exact_mod_cast le_max_left N₁ N₂
  · gcongr
    exact_mod_cast le_max_right N₁ N₂

end ReactionDiffusionLib.Proof

end
