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
import ReactionDiffusionLib.Proof.Krylov_3_2_9

/-!
# Krylov, Lemma 3.2.9 (p. 80)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
p. 80: "**9. Lemma.** For `α = (2N₀)⁻¹`, any constant `c > 0`, and `f ∈ 𝓛₁(Ω)`, we have
`|{x : |f(x)| ≥ c}| ≤ (4/c) ∫_Ω I_{𝓜f(x)>αc} f^#(x) μ(dx)`
and if `f ≥ 0`, then one can replace `4/c` with `2/c`."

Encoding. `(ℂ_n)` is a filtration of partitions with constant `N₀`; `f` is complex-valued,
`f ≥ 0` in the order of `ℂ`; `𝓜f`, `f^#` and the integral are in `[0, ∞]`. No standing
assumption on `(Ω, 𝓕, μ)` is used.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory
open scoped ENNReal NNReal ComplexOrder

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Krylov, Lemma 3.2.9 (p. 80).** With `α = (2N₀)⁻¹`, for `c > 0` and `f ∈ 𝓛₁(Ω)`:
`|{|f| ≥ c}| ≤ (4/c) ∫_Ω I_{𝓜f>αc} f^# dμ`, and the same with `2/c` if `f ≥ 0`. -/
theorem krylov_lemma_3_2_9 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {L : Set (Ω → ℂ)}
    {C : ℤ → Set (Set Ω)} {N₀ : ℝ≥0} (hC : IsFiltrationOfPartitions μ L C N₀) {c : ℝ}
    (hc : 0 < c) {f : Ω → ℂ} (hf : Integrable f μ) :
    μ {x | ENNReal.ofReal c ≤ ‖f x‖ₑ} ≤ ENNReal.ofReal (4 / c) *
        ∫⁻ x in {x | ENNReal.ofReal ((2 * N₀ : ℝ)⁻¹ * c) < dyadicMaximal μ C f x},
          dyadicSharp μ C f x ∂μ ∧
      (0 ≤ f → μ {x | ENNReal.ofReal c ≤ ‖f x‖ₑ} ≤ ENNReal.ofReal (2 / c) *
        ∫⁻ x in {x | ENNReal.ofReal ((2 * N₀ : ℝ)⁻¹ * c) < dyadicMaximal μ C f x},
          dyadicSharp μ C f x ∂μ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.krylov_lemma_3_2_9 hC hc hf
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.Krylov

end
-- FROZEN_ANCHOR_SUFFIX_END
