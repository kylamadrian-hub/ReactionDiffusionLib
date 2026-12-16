/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.IsFiltrationOfPartitions
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.DyadicMaximal
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.DyadicSharp
public import Mathlib.Analysis.Complex.Order
import ReactionDiffusionLib.Krylov.Internal.Ch03.BridgeFiltration
import ReactionDiffusionLib.Krylov.Internal.Ch03.ComplexFeffermanStein

/-!
# Provider of Krylov, Lemma 3.2.9 (p. 80)

Registered in `frozen-manifest.json` as the provider of the theorem
`ReactionDiffusionLib.Krylov.krylov_lemma_3_2_9`;
it exports `ReactionDiffusionLib.Proof.krylov_lemma_3_2_9` with exactly the
type of that statement.

The filtration `IsFiltrationOfPartitions` is turned into the internal real one
(`IsFiltrationOfPartitions.toR`, with `𝕃` the real parts of `L`) and the complex-valued internal
result is applied.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.Krylov
open MeasureTheory
open scoped ENNReal NNReal ComplexOrder

/-- Krylov, Lemma 3.2.9 (p. 80) (provider). -/
theorem krylov_lemma_3_2_9 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {L : Set (Ω → ℂ)}
    {C : ℤ → Set (Set Ω)} {N₀ : ℝ≥0} (hC : IsFiltrationOfPartitions μ L C N₀) {c : ℝ}
    (hc : 0 < c) {f : Ω → ℂ} (hf : Integrable f μ) :
    μ {x | ENNReal.ofReal c ≤ ‖f x‖ₑ} ≤ ENNReal.ofReal (4 / c) *
        ∫⁻ x in {x | ENNReal.ofReal ((2 * N₀ : ℝ)⁻¹ * c) < dyadicMaximal μ C f x},
          dyadicSharp μ C f x ∂μ ∧
      (0 ≤ f → μ {x | ENNReal.ofReal c ≤ ‖f x‖ₑ} ≤ ENNReal.ofReal (2 / c) *
        ∫⁻ x in {x | ENNReal.ofReal ((2 * N₀ : ℝ)⁻¹ * c) < dyadicMaximal μ C f x},
          dyadicSharp μ C f x ∂μ) :=
  hC.toR.lemma_3_2_9_complex hf hc

end ReactionDiffusionLib.Proof

end
