/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.IsFiltrationOfPartitions
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.DyadicMaximal
public import Mathlib.Analysis.Complex.Order
import ReactionDiffusionLib.Proof.Krylov_3_2_3

/-!
# Krylov, Corollary 3.2.3 (p. 78)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
p. 78: "**3. Corollary.** Let `p ∈ (1,∞)`, `g ∈ 𝓛₁(Ω)`, `g ≥ 0`. Then
`‖𝓜g‖_{𝓛_p(Ω)} ≤ q‖g‖_{𝓛_p(Ω)}`, where `q = p/(p − 1)`."

Encoding. `(ℂ_n)` is a filtration of partitions; `μ` is σ-finite (standing assumption of
Chapter 3, p. 73; the other standing assumptions are not used). `g` is complex-valued, `g ≥ 0`
in the order of `ℂ`. The norms are `eLpNorm` in `[0, ∞]` (`‖g‖_{𝓛_p}` may be infinite for
`g ∈ 𝓛₁`).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory
open scoped ENNReal NNReal ComplexOrder

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Krylov, Corollary 3.2.3 (p. 78).** For `p ∈ (1,∞)` and `g ∈ 𝓛₁(Ω)`, `g ≥ 0`:
`‖𝓜g‖_{𝓛_p(Ω)} ≤ q‖g‖_{𝓛_p(Ω)}`, `q = p/(p − 1)`. -/
theorem krylov_cor_3_2_3 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]
    {L : Set (Ω → ℂ)} {C : ℤ → Set (Set Ω)} {N₀ : ℝ≥0}
    (hC : IsFiltrationOfPartitions μ L C N₀) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ⊤)
    {g : Ω → ℂ} (hg : Integrable g μ) (hg0 : 0 ≤ g) :
    eLpNorm (dyadicMaximal μ C g) p μ ≤
      ENNReal.ofReal (p.toReal / (p.toReal - 1)) * eLpNorm g p μ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.krylov_cor_3_2_3 hC hp hp' hg hg0
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.Krylov

end
-- FROZEN_ANCHOR_SUFFIX_END
