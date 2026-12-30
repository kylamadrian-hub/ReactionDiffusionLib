/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmA312
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmCFinal

/-!
# Proposition 3.14 of part III for the explicit left parts

Internal lemma for Q. Liu, S. Liu, K.-Y. Lam III (arXiv:1910.04217v2), Proposition 3.14
(case `a₂₃ < 1 − a₂₁`, left-edge order of Lemma A.2 as a hypothesis). On `[0, c₂]` every function
`ρ^μ_nlp` of the paper is `max(0, P)` with `P = rightPart d₃ (r₃(1 − a₃₂)) m` for a slope `m > 0`
(the explicit solutions of Theorem C; `P` is `C¹`, a classical solution, positive beyond its zero
point `zeroPt d₃ (r₃(1 − a₃₂)) m`). If `P(c₂) ≤ w_{3,*}(1, c₂)` (that is, `μ ∈ 𝓔`), then
`c̄₃ ≤ max{zeroPt, c_W}` for every speed `c_W` of a wave of (1.11)
(`exists_upper_lt_of_rightPart`). For the slope of `ρ_nlp` itself the zero point is `s_nlp`, so
`1 ∈ 𝓔` gives conjunct (A) of Theorem A in this case.
-/

public section

namespace LiuLiuLam.Internal.ThmAMu

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Spreading LiuLiuLam.III
  LiuLiuLam.Internal LiuLiuLam.Internal.Rate LiuLiuLam.Internal.ThmB LiuLiuLam.Internal.ThmAC
  LiuLiuLam.Internal.ThmAA2
open scoped ENNReal

variable {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ c₁ c₂ : ℝ} {lam : ℝ≥0∞}
  {u₀ : Fin 3 → ℝ → ℝ} {u : Fin 3 → ℝ → ℝ → ℝ}

/-- **Proposition 3.14 for an explicit left part** (case `a₂₃ < 1 − a₂₁`, left-edge order of
Lemma A.2 as the hypothesis `hleft`). -/
theorem exists_upper_lt_of_rightPart (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃)
    (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃) (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (ha₃ : a₃₁ + a₃₂ < 1) (hb₂₃ : a₂₃ < 1 - a₂₁) (hlam : 0 < lam)
    (hc₂0 : 0 < c₂) (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u) {cW : ℝ}
    (hcW : cW ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂)
    (hleft : ∀ b c, cW < c → c < b → b < c₂ → ∃ cL, cL < c ∧ ∀ ε > (0 : ℝ), ∀ᶠ T in atTop,
      (∀ x, cL * T ≤ x → x ≤ b * T →
        u 2 T x ≤ (auxStar a₂₁ a₂₃ a₃₂).2 + ε ∧ (auxStar a₂₁ a₂₃ a₃₂).1 - ε ≤ u 1 T x) ∧
      (∀ t ≥ T, u 2 t (cL * t) ≤ (auxStar a₂₁ a₂₃ a₃₂).2 + ε ∧
        (auxStar a₂₁ a₂₃ a₃₂).1 - ε ≤ u 1 t (cL * t)))
    {m : ℝ} (hm : 0 < m) (hE : rightPart d₃ (r₃ * (1 - a₃₂)) m c₂ ≤ lowerRate (u 2) c₂) :
    ∀ c > max cW (zeroPt d₃ (r₃ * (1 - a₃₂)) m), ∃ c' ∈ upperSpeedSet (u 2), c' < c := by
  intro c hc
  set z := zeroPt d₃ (r₃ * (1 - a₃₂)) m with hz
  have hR₂ : 0 < r₃ * (1 - a₃₂) := mul_pos hr₃ (by linarith)
  rcases le_or_gt c c₂ with hcc₂ | hcc₂
  · -- `c ≤ c₂`: the continuity argument with `b₁ ∈ (max{c_W, z}, c)`
    set b₁ := (max cW z + c) / 2 with hb₁
    have hmx1 := le_max_left cW z
    have hmx2 := le_max_right cW z
    have hcWb : cW < b₁ := by rw [hb₁]; linarith
    have hb₁c : b₁ < c := by rw [hb₁]; linarith
    have key := exists_upper_lt_of_mem_E hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ ha₃
      (by linarith) hlam hsol hH hcW hcWb (hb₁c.trans_le hcc₂)
      (f := rightPart d₃ (r₃ * (1 - a₃₂)) m) (contDiff_rightPart hd₃)
      (fun s _ => by
        rw [(hasDerivAt_rightPart hd₃ s).deriv]; exact (rightPart_residual hd₃ s).le)
      (fun s hs => rightPart_pos_of_gt hd₃ hR₂ hm (by rw [← hz]; linarith [hs.1]))
      hE (h312_of_left hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ ha₃ hb₂₃ hsol hH hcW hleft)
    exact key c hb₁c
  · -- `c > c₂`: `c₂` itself is in the upper speed set
    exact ⟨c₂, mem_upperSpeedSet_of_sigma3_lt hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂
      hlam hsol hH hc₂0 hH.1.2, hcc₂⟩

end LiuLiuLam.Internal.ThmAMu

end
