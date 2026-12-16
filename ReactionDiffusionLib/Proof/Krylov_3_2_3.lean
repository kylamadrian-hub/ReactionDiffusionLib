/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.IsFiltrationOfPartitions
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.DyadicMaximal
public import Mathlib.Analysis.Complex.Order
import ReactionDiffusionLib.Krylov.Internal.Ch03.BridgeFiltration

/-!
# Provider of Krylov, Corollary 3.2.3 (p. 78)

Registered in `frozen-manifest.json` as the provider of the theorem
`ReactionDiffusionLib.Krylov.krylov_cor_3_2_3`;
it exports `ReactionDiffusionLib.Proof.krylov_cor_3_2_3` with exactly the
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

/-- Krylov, Corollary 3.2.3 (p. 78) (provider). -/
theorem krylov_cor_3_2_3 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]
    {L : Set (Ω → ℂ)} {C : ℤ → Set (Set Ω)} {N₀ : ℝ≥0}
    (hC : IsFiltrationOfPartitions μ L C N₀) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ⊤)
    {g : Ω → ℂ} (hg : Integrable g μ) (hg0 : 0 ≤ g) :
    eLpNorm (dyadicMaximal μ C g) p μ ≤
      ENNReal.ofReal (p.toReal / (p.toReal - 1)) * eLpNorm g p μ :=
  by have _hg0 := hg0; exact hC.toR.cor_3_2_3_complex hp hp'.ne hg

end ReactionDiffusionLib.Proof

end
