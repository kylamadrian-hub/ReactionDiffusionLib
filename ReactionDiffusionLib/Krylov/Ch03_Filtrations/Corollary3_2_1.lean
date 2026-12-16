/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.IsFiltrationOfPartitions
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.DyadicMaximal
public import Mathlib.Analysis.Complex.Order
import ReactionDiffusionLib.Proof.Krylov_3_2_1

/-!
# Krylov, Corollary 3.2.1 (p. 78)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
p. 78: "**1. Corollary** (Maximal inequality). For `λ > 0` and nonnegative `g ∈ 𝓛₁(Ω)`, the
maximal inequality holds: `|{x : 𝓜g(x) > λ}| ≤ λ⁻¹ ∫_Ω g(x) I_{𝓜g>λ} μ(dx)`. (1)"

Encoding. `(ℂ_n)` is a filtration of partitions (the setting of §3.2: "we keep using the
notation and the definitions from Section 1"). `g` is complex-valued and `g ≥ 0` in the order
of `ℂ`; `𝓜g` takes values in `[0, ∞]`; the integral of `g = |g| ≥ 0` over `{𝓜g > λ}` is taken in
`[0, ∞]`. No standing assumption on `(Ω, 𝓕, μ)` is used.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory
open scoped ENNReal NNReal ComplexOrder

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Krylov, Corollary 3.2.1 (p. 78).** For `λ > 0` and `g ∈ 𝓛₁(Ω)`, `g ≥ 0`:
`|{𝓜g > λ}| ≤ λ⁻¹ ∫_Ω g I_{𝓜g>λ} dμ`. -/
theorem krylov_cor_3_2_1 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {L : Set (Ω → ℂ)}
    {C : ℤ → Set (Set Ω)} {N₀ : ℝ≥0} (hC : IsFiltrationOfPartitions μ L C N₀) {lam : ℝ}
    (hlam : 0 < lam) {g : Ω → ℂ} (hg : Integrable g μ) (hg0 : 0 ≤ g) :
    μ {x | ENNReal.ofReal lam < dyadicMaximal μ C g x} ≤
      (ENNReal.ofReal lam)⁻¹ *
        ∫⁻ x in {x | ENNReal.ofReal lam < dyadicMaximal μ C g x}, ‖g x‖ₑ ∂μ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.krylov_cor_3_2_1 hC hlam hg hg0
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.Krylov

end
-- FROZEN_ANCHOR_SUFFIX_END
