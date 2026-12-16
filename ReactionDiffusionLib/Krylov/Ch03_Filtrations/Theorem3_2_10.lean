/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.IsFiltrationOfPartitions
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.DyadicSharp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ReactionDiffusionLib.Proof.Krylov_3_2_10

/-!
# Krylov, Theorem 3.2.10 (Fefferman–Stein) (p. 81)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
p. 81: "**10. Theorem** (Fefferman–Stein). Let `p ∈ (1,∞)`. Then for any `f ∈ 𝓛_p(Ω)` we have
`‖f‖_{𝓛_p(Ω)} ≤ N‖f^#‖_{𝓛_p(Ω)}`, where `N = (2q)^p N₀^{p−1}`, `q = p/(p − 1)`."

Encoding. `(ℂ_n)` is a filtration of partitions with constant `N₀`; `μ` is σ-finite (standing
assumption, p. 73; the other standing assumptions are not used); `f` is complex-valued. The
printed constant is kept.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory
open scoped ENNReal NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Krylov, Theorem 3.2.10 (p. 81).** For `p ∈ (1,∞)` and `f ∈ 𝓛_p(Ω)`:
`‖f‖_{𝓛_p(Ω)} ≤ N‖f^#‖_{𝓛_p(Ω)}` with `N = (2q)^p N₀^{p−1}`, `q = p/(p − 1)`. -/
theorem krylov_thm_3_2_10 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]
    {L : Set (Ω → ℂ)} {C : ℤ → Set (Set Ω)} {N₀ : ℝ≥0}
    (hC : IsFiltrationOfPartitions μ L C N₀) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ⊤)
    {f : Ω → ℂ} (hf : MemLp f p μ) :
    eLpNorm f p μ ≤ ENNReal.ofReal ((2 * (p.toReal / (p.toReal - 1))) ^ p.toReal *
      (N₀ : ℝ) ^ (p.toReal - 1)) * eLpNorm (dyadicSharp μ C f) p μ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.krylov_thm_3_2_10 hC hp hp' hf
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.Krylov

end
-- FROZEN_ANCHOR_SUFFIX_END
