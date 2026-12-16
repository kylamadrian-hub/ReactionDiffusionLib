/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.IsFiltrationOfPartitions
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.DyadicMaximal
import ReactionDiffusionLib.Proof.Krylov_3_2_4

/-!
# Krylov, Theorem 3.2.4 (p. 79)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
p. 79: "Next we extend Corollary 3 to `g ∈ 𝓛_p(Ω)`. **4. Theorem.** For any `p ∈ (1,∞)` and
`g ∈ 𝓛_p(Ω)`, `‖𝓜g‖_{𝓛_p(Ω)} ≤ q‖g‖_{𝓛_p(Ω)}`." Here `q = p/(p − 1)` (Corollary 3.2.3).

Encoding. `(ℂ_n)` is a filtration of partitions; `μ` is σ-finite (standing assumption,
p. 73); `g` is complex-valued; `g ∈ 𝓛_p(Ω)` is `MemLp g p μ`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory
open scoped ENNReal NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Krylov, Theorem 3.2.4 (p. 79).** For `p ∈ (1,∞)` and `g ∈ 𝓛_p(Ω)`:
`‖𝓜g‖_{𝓛_p(Ω)} ≤ q‖g‖_{𝓛_p(Ω)}`, `q = p/(p − 1)`. -/
theorem krylov_thm_3_2_4 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]
    {L : Set (Ω → ℂ)} {C : ℤ → Set (Set Ω)} {N₀ : ℝ≥0}
    (hC : IsFiltrationOfPartitions μ L C N₀) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ⊤)
    {g : Ω → ℂ} (hg : MemLp g p μ) :
    eLpNorm (dyadicMaximal μ C g) p μ ≤
      ENNReal.ofReal (p.toReal / (p.toReal - 1)) * eLpNorm g p μ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.krylov_thm_3_2_4 hC hp hp' hg
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.Krylov

end
-- FROZEN_ANCHOR_SUFFIX_END
