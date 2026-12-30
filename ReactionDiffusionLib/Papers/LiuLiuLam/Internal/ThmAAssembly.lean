/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmABlock1
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmACFinal
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmAFamily

/-!
# Theorem A of part III from the bound `c̄₃ ≤ max{s_nlp, c_LLW}`

Internal lemma for Q. Liu, S. Liu, K.-Y. Lam III (arXiv:1910.04217v2), Theorem A: the full
conclusion of the statement `LiuLiuLam.III.thmA`, under its hypotheses, from the single
remaining input `hA` (`c̄₃ ≤ max{s_nlp, c_LLW}` for every solution `ρ` of (1.9), in the encoding of
the statement): `thmA_of_first`, combining `ThmB.thmA_block1` and
`ThmAC.thmA_block2_of_first`.

`first_of_mem_E`: in the case `a₂₃ < 1 − a₂₁`, the input `hA` for a solution `ρ` follows from the
left-edge order of Lemma A.2 (`hleft`, for every wave speed) and from `1 ∈ 𝓔` in the form: some
explicit left part `rightPart d₃ (r₃(1 − a₃₂)) m` with zero point at most `s_nlp` lies below
`w_{3,*}(1, ·)` at `c₂`.
-/

public section

namespace LiuLiuLam.Internal.ThmAMu

open Filter ReactionDiffusionLib.Spreading LiuLiuLam.III
open scoped ENNReal

/-- **Theorem A from its conjunct (A).** Hypotheses as in `LiuLiuLam.III.thmA`, plus `hA`. -/
theorem thmA_of_first {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℝ} {c₁ c₂ : ℝ}
    {lam : ℝ≥0∞} {u₀ : Fin 3 → ℝ → ℝ} {u : Fin 3 → ℝ → ℝ → ℝ}
    (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃) (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃)
    (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂)
    (hdr₃ : d₃ * r₃ < 1) (ha₂₁₁ : a₂₁ < 1) (ha₃ : a₃₁ + a₃₂ < 1) (hc₂ : 0 < c₂)
    (hlam : 0 < lam)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u)
    (hA : ∀ ρ : ℝ → ℝ, IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ →
      ∀ c > sSup {s | 0 ≤ s ∧ ρ s = 0}, (∃ c' ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂, c' < c) →
        ∃ c' ∈ upperSpeedSet (u 2), c' < c) :
    ((∀ c < 2 * Real.sqrt (d₃ * r₃ * (1 - a₃₁ - a₃₂)), ∃ c' ∈ lowerSpeedSet (u 2), c < c') ∧
      (∀ c ∈ lowerSpeedSet (u 2), ∀ c' ∈ upperSpeedSet (u 2), c ≤ c') ∧
      (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (c₁ + ε) * t < x →
        |u 0 t x| + |u 1 t x| + |u 2 t x| ≤ η) ∧
      (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (c₂ + ε) * t < x →
        x < (c₁ - ε) * t → |u 0 t x - 1| + |u 1 t x| + |u 2 t x| ≤ η) ∧
      (∀ c₀ : ℝ, (∃ c' ∈ upperSpeedSet (u 2), c' < c₀) → ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ),
        ∀ᶠ t in atTop, ∀ x, c₀ * t < x → x < (c₂ - ε) * t →
          |u 0 t x| + |u 1 t x - 1| + |u 2 t x| ≤ η) ∧
      (∀ c₀ : ℝ, (∃ c' ∈ lowerSpeedSet (u 2), c₀ < c') →
        ∃ δ > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 0 ≤ x → x < c₀ * t → δ ≤ u 2 t x)) ∧
    ∀ ρ : ℝ → ℝ, IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ →
      (∀ c > sSup {s | 0 ≤ s ∧ ρ s = 0}, (∃ c' ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂, c' < c) →
        ∃ c' ∈ upperSpeedSet (u 2), c' < c) ∧
      (sSup {s | 0 ≤ s ∧ ρ s = 0} < c₂ ∧ ∃ c' ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂, c' < c₂) ∧
      ((∀ c > sSup {s | 0 ≤ s ∧ ρ s = 0}, ∃ c' ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂, c' < c) →
        IsLUB (lowerSpeedSet (u 2)) (sSup {s | 0 ≤ s ∧ ρ s = 0}) ∧
          IsGLB (upperSpeedSet (u 2)) (sSup {s | 0 ≤ s ∧ ρ s = 0})) :=
  ⟨ThmB.thmA_block1 hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ ha₃ hlam hsol hH,
    ThmAC.thmA_block2_of_first hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hdr₃ ha₂₁₁ ha₃ hc₂
      hlam hsol hH hA⟩

/-- **Conjunct (A) from `1 ∈ 𝓔`** (case `a₂₃ < 1 − a₂₁`, left-edge order of Lemma A.2 as the
hypothesis `hleft`). -/
theorem first_of_mem_E {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℝ} {c₁ c₂ : ℝ}
    {lam : ℝ≥0∞} {u₀ : Fin 3 → ℝ → ℝ} {u : Fin 3 → ℝ → ℝ → ℝ}
    (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃) (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃)
    (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂) (ha₃ : a₃₁ + a₃₂ < 1)
    (hb₂₃ : a₂₃ < 1 - a₂₁) (hc₂ : 0 < c₂) (hlam : 0 < lam)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u)
    (hleft : ∀ cW ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂, ∀ b c, cW < c → c < b → b < c₂ →
      ∃ cL, cL < c ∧ ∀ ε > (0 : ℝ), ∀ᶠ T in atTop,
      (∀ x, cL * T ≤ x → x ≤ b * T →
        u 2 T x ≤ (auxStar a₂₁ a₂₃ a₃₂).2 + ε ∧ (auxStar a₂₁ a₂₃ a₃₂).1 - ε ≤ u 1 T x) ∧
      (∀ t ≥ T, u 2 t (cL * t) ≤ (auxStar a₂₁ a₂₃ a₃₂).2 + ε ∧
        (auxStar a₂₁ a₂₃ a₃₂).1 - ε ≤ u 1 t (cL * t)))
    {ρ : ℝ → ℝ} {m : ℝ} (hm : 0 < m)
    (hz : Internal.zeroPt d₃ (r₃ * (1 - a₃₂)) m ≤ sSup {s | 0 ≤ s ∧ ρ s = 0})
    (hE : Internal.rightPart d₃ (r₃ * (1 - a₃₂)) m c₂ ≤ Internal.Rate.lowerRate (u 2) c₂) :
    ∀ c > sSup {s | 0 ≤ s ∧ ρ s = 0}, (∃ c' ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂, c' < c) →
      ∃ c' ∈ upperSpeedSet (u 2), c' < c := by
  rintro c hc ⟨cW, hcW, hcWc⟩
  exact exists_upper_lt_of_rightPart hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ ha₃ hb₂₃ hlam
    hc₂ hsol hH hcW (hleft cW hcW) hm hE c (max_lt hcWc (hz.trans_lt hc))

end LiuLiuLam.Internal.ThmAMu

end
