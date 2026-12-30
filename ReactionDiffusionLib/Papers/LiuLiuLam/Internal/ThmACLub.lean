/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmABlock1
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.LlwSpeeds3

/-!
# Theorem A of part III: `c̲₃ = c̄₃ = s` from the two one-sided bounds

Q. Liu, S. Liu, K.-Y. Lam III (arXiv:1910.04217v2), Theorem A, p. 5, and Remark 3.19: if
`c̄₃ ≤ s` (every `c > s` is above an element of the upper speed set) and `c̲₃ ≥ s` (every
`c < s` is below an element of the lower speed set), then `s` is the least upper bound of the
lower speed set and the greatest lower bound of the upper speed set (with `c̲₃ ≤ c̄₃`,
`lowerSpeed_le_upperSpeed`).

* `isLUB_isGLB_of_bounds`: the order-theoretic bookkeeping;
* `thmA_third_of_bounds`: the third conjunct of the second block of Theorem A, from the first
  conjunct (`c̄₃ ≤ max{s_nlp, c_LLW}`) and the lower bound `c̲₃ ≥ s_nlp`.
-/

public section

namespace LiuLiuLam.Internal.ThmAC

open ReactionDiffusionLib.Spreading LiuLiuLam.III

/-- **`c̲ = c̄ = S`** from `c̄ ≤ S` and `c̲ ≥ S`. -/
theorem isLUB_isGLB_of_bounds {w : ℝ → ℝ → ℝ} {S : ℝ}
    (hup : ∀ c > S, ∃ c' ∈ upperSpeedSet w, c' < c)
    (hlow : ∀ c < S, ∃ c' ∈ lowerSpeedSet w, c < c') :
    IsLUB (lowerSpeedSet w) S ∧ IsGLB (upperSpeedSet w) S := by
  have hle := LiuLiuLam.Internal.ThmB.lowerSpeed_le_upperSpeed (w := w)
  refine ⟨⟨fun c hc => ?_, fun b hb => ?_⟩, ⟨fun c hc => ?_, fun b hb => ?_⟩⟩
  · refine not_lt.1 fun h => ?_
    obtain ⟨c', hc', hlt⟩ := hup c h
    exact absurd (hle c hc c' hc') (not_le.2 hlt)
  · refine not_lt.1 fun h => ?_
    obtain ⟨c', hc', hlt⟩ := hlow b h
    exact absurd (hb hc') (not_le.2 hlt)
  · refine not_lt.1 fun h => ?_
    obtain ⟨c', hc', hlt⟩ := hlow c h
    exact absurd (hle c' hc' c hc) (not_le.2 hlt)
  · refine not_lt.1 fun h => ?_
    obtain ⟨c', hc', hlt⟩ := hup b h
    exact absurd (hb hc') (not_le.2 hlt)

/-- **The third conjunct of the second block of Theorem A** from the first conjunct
(`c̄₃ ≤ max{s_nlp, c_LLW}`) and the lower bound `c̲₃ ≥ s_nlp`. -/
theorem thmA_third_of_bounds {d₃ r₃ a₂₁ a₂₃ a₃₂ S : ℝ} {u : Fin 3 → ℝ → ℝ → ℝ}
    (hA : ∀ c > S, (∃ c' ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂, c' < c) →
      ∃ c' ∈ upperSpeedSet (u 2), c' < c)
    (hlow : ∀ c < S, ∃ c' ∈ lowerSpeedSet (u 2), c < c') :
    (∀ c > S, ∃ c' ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂, c' < c) →
      IsLUB (lowerSpeedSet (u 2)) S ∧ IsGLB (upperSpeedSet (u 2)) S := fun hW =>
  isLUB_isGLB_of_bounds (fun c hc => hA c hc (hW c hc)) hlow

end LiuLiuLam.Internal.ThmAC

end
