/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.IsFiltrationOfPartitions
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.DyadicSharp
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.DyadicSharpP
import ReactionDiffusionLib.Krylov.Internal.Ch03.Remark3_2_12

/-!
# Provider of Krylov, Remark 3.2.12, (4) (p. 82)

Registered in `frozen-manifest.json` as the provider of the theorem
`ReactionDiffusionLib.Krylov.krylov_remark_3_2_12`;
it exports `ReactionDiffusionLib.Proof.krylov_remark_3_2_12` with exactly the
type of that statement.

Proved in `ReactionDiffusionLib.Krylov.Internal.Ch03.Remark3_2_12`: `f^#_p ≤ 2(𝓜(|f|^p))^{1/p}`,
Theorem 3.2.4 at the exponent `q/p` and Theorem 3.2.10 at `q`.
-/

public section

namespace ReactionDiffusionLib.Proof

universe u

open ReactionDiffusionLib.Krylov
open MeasureTheory
open scoped ENNReal NNReal

/-- Krylov, Remark 3.2.12, (4) (p. 82) (provider). -/
theorem krylov_remark_3_2_12 {p q : ℝ≥0∞} (hp : 1 < p) (hpq : p < q) (hq : q < ⊤)
    (N₀ : ℝ≥0) :
    ∃ N : ℝ≥0, ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
      (L : Set (Ω → ℂ)) (C : ℤ → Set (Set Ω)), IsFiltrationOfPartitions μ L C N₀ →
      ∀ f : Ω → ℂ, MemLp f q μ →
        eLpNorm (dyadicSharpP μ C p f) q μ ≤ (N : ℝ≥0∞) * eLpNorm (dyadicSharp μ C f) q μ :=
  krylov_remark_3_2_12_internal hp hpq hq N₀

end ReactionDiffusionLib.Proof

end
