/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.IsFiltrationOfPartitions
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.DyadicSharp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ReactionDiffusionLib.Krylov.Internal.Ch03.BridgeFiltration
import ReactionDiffusionLib.Krylov.Internal.Ch03.ComplexFeffermanStein

/-!
# Provider of Krylov, Theorem 3.2.10 (p. 81)

Registered in `frozen-manifest.json` as the provider of the theorem
`ReactionDiffusionLib.Krylov.krylov_thm_3_2_10`;
it exports `ReactionDiffusionLib.Proof.krylov_thm_3_2_10` with exactly the
type of that statement.

The filtration `IsFiltrationOfPartitions` is turned into the internal real one
(`IsFiltrationOfPartitions.toR`, with `𝕃` the real parts of `L`) and the complex-valued internal
result is applied.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.Krylov
open MeasureTheory
open scoped ENNReal NNReal

/-- Krylov, Theorem 3.2.10 (p. 81) (provider). -/
theorem krylov_thm_3_2_10 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]
    {L : Set (Ω → ℂ)} {C : ℤ → Set (Set Ω)} {N₀ : ℝ≥0}
    (hC : IsFiltrationOfPartitions μ L C N₀) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ⊤)
    {f : Ω → ℂ} (hf : MemLp f p μ) :
    eLpNorm f p μ ≤ ENNReal.ofReal ((2 * (p.toReal / (p.toReal - 1))) ^ p.toReal *
      (N₀ : ℝ) ^ (p.toReal - 1)) * eLpNorm (dyadicSharp μ C f) p μ :=
  hC.toR.thm_3_2_10_complex hp hp'.ne hf

end ReactionDiffusionLib.Proof

end
