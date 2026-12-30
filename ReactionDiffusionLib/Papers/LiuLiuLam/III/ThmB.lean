/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.IsSolution
public import ReactionDiffusionLib.Spreading.LowerSpeedSet
import ReactionDiffusionLib.Proof.LiuLiuLam_III_ThmB

/-!
# Theorem B: the final zone when `u₃` is a strong competitor

Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
species* (arXiv:1910.04217v2), Theorem B, p. 6: "Let `(uᵢ)` be any solution of (1.1) with the
initial data `u_{3,0} ≢ 0`. Suppose that `a₁₃, a₂₃ > 1` and (1.2) hold. Then
`c̲₃ ≥ 2√(d₃r₃)√(1 − a₃₁ − a₃₂)`, and for each small `η > 0`,
`lim_{t→∞} sup_{0<x<(c̲₃−η)t} (|u₁(t,x)| + |u₂(t,x)| + |u₃(t,x) − 1|) = 0`." (1.2), p. 1:
"`d₃r₃ < 1 < d₁r₁`, `a₂₁ < 1 < a₁₂`, and `a₃₁ + a₃₂ < 1`" (assumed throughout); all `dᵢ, rᵢ, aᵢⱼ`
are positive constants.

## Main statements

* `LiuLiuLam.III.thmB`
-/

public section

namespace LiuLiuLam.III

open Filter ReactionDiffusionLib.Spreading

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Liu–Liu–Lam III, Theorem B** (p. 6). "Any solution of (1.1) with `u_{3,0} ≢ 0`": a bounded
classical solution with data in `C(ℝ; [0,1])` (the class of `(H_∞)`, `(H_λ)`, read as the standing
class) and `u_{3,0} ≢ 0`. `c̲₃ = sup Sₗ`, `Sₗ = lowerSpeedSet (u 2)`: `c̲₃ ≥ m` is
`∀ c < m, ∃ c' ∈ Sₗ, c < c'`, and `c₀ < c̲₃` is `∃ c' ∈ Sₗ, c₀ < c'`. -/
theorem thmB {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℝ} {u₀ : Fin 3 → ℝ → ℝ}
    {u : Fin 3 → ℝ → ℝ → ℝ}
    (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃) (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃)
    (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂)
    (hdr₃ : d₃ * r₃ < 1) (hdr₁ : 1 < d₁ * r₁) (ha₂₁₁ : a₂₁ < 1) (ha₁₂₁ : 1 < a₁₂)
    (ha₃ : a₃₁ + a₃₂ < 1)
    (ha₁₃₁ : 1 < a₁₃) (ha₂₃₁ : 1 < a₂₃)
    (hu₀ : ∀ i, Continuous (u₀ i) ∧ ∀ x, u₀ i x ∈ Set.Icc (0 : ℝ) 1) (hu₃ : u₀ 2 ≠ 0)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u) :
    (∀ c < 2 * Real.sqrt (d₃ * r₃) * Real.sqrt (1 - a₃₁ - a₃₂), ∃ c' ∈ lowerSpeedSet (u 2),
      c < c') ∧
    ∀ c₀ : ℝ, (∃ c' ∈ lowerSpeedSet (u 2), c₀ < c') → ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x,
      0 < x → x < c₀ * t → |u 0 t x| + |u 1 t x| + |u 2 t x - 1| ≤ η :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.LiuLiuLam.III.thmB
      hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂
      hdr₃ hdr₁ ha₂₁₁ ha₁₂₁ ha₃ ha₁₃₁ ha₂₃₁ hu₀ hu₃ hsol
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LiuLiuLam.III

end
-- FROZEN_ANCHOR_SUFFIX_END
