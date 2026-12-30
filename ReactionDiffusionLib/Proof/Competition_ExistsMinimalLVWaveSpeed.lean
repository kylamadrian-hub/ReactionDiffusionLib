/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.IsLVTravelingWave
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import ReactionDiffusionLib.Competition.Internal.Wave.MinimalSpeed

/-!
# Provider of the minimal wave speed of the Lotka–Volterra competition system

Registered in `frozen-manifest.json` as the provider of the frozen theorem
`ReactionDiffusionLib.Competition.exists_minimal_lvWave_speed`; it exports
`ReactionDiffusionLib.Proof.exists_minimal_lvWave_speed` with exactly the type of that statement.

The proof is in `ReactionDiffusionLib.Competition.Internal.Wave.MinimalSpeed`. It follows
A. I. Volpert, V. A. Volpert, V. A. Volpert, *Traveling wave solutions of parabolic systems*,
Transl. Math. Monogr. 140, AMS 1994, Chapter 3, §4.2: waves are limits of solutions of half-line
problems constructed below an upper function. `c⋆` is the infimum of the speeds of the waves
with `U, V ≥ 0`, `U' < 0 < V'`; a wave of speed `2` exists; a wave of speed `c⋆` is obtained
from waves of speeds `c n → c⋆`; a wave of speed `c⋆` is an upper function for every `c ≥ c⋆`;
and an arbitrary nonnegative wave of speed `c` is an upper function for the speed `c`, so that
`c ≥ c⋆`. The bound `c ≥ 2√(1 − a)` comes from the linearisation at `(0, 1)`.
-/

public section

namespace ReactionDiffusionLib.Proof

/-- **Minimal wave speed of the Lotka–Volterra competition system** (provider). -/
theorem exists_minimal_lvWave_speed {d r a b : ℝ} (hd : 0 < d) (hr : 0 < r)
    (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b) :
    ∃ cStar : ℝ, 2 * Real.sqrt (1 - a) ≤ cStar ∧ cStar ≤ 2 ∧
      (∀ c : ℝ, cStar ≤ c → ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c U V ∧
        (∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) ∧ ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ) ∧
      ∀ (c : ℝ) (U V : ℝ → ℝ), IsLVTravelingWave d r a b c U V → (∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) →
        cStar ≤ c :=
  Competition.Internal.Wave.exists_minimal_lvWave_speed hd hr ha₀ ha₁ hb₀

end ReactionDiffusionLib.Proof

end
