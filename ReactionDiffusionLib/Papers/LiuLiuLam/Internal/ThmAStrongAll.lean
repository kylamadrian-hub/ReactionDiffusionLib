/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmABoot
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmAStrongEq

/-!
# Theorem A of part III

Q. Liu, S. Liu, K.-Y. Lam III (arXiv:1910.04217v2), Lemma 3.12 and Theorem A in the case
`a₂₃ ≥ 1 − a₂₁` (`h312_ge'`, `thmA_ge`), and the whole conclusion of the statement
`LiuLiuLam.III.thmA` under its hypotheses (`thmA_all`): the case `a₂₃ < 1 − a₂₁` is `thmA_weak`.
Lemma 3.12 is applied to `(u₂, u₃)` itself with the right-edge data of `(H_{c₁,c₂,λ})` and of the
lower rate; Lemma A.2 for `a₂₃ ≥ 1 − a₂₁` is `tendsto_u₃_zero_aa2_ge'` (no left-edge order).

## Main statements

* `LiuLiuLam.Internal.ThmAMu.h312_ge'`
* `LiuLiuLam.Internal.ThmAMu.thmA_ge`
* `LiuLiuLam.Internal.ThmAMu.thmA_all`
-/

public section

namespace LiuLiuLam.Internal.ThmAMu

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Spreading LiuLiuLam.III
  LiuLiuLam.Internal LiuLiuLam.Internal.Rate LiuLiuLam.Internal.ThmB LiuLiuLam.Internal.ThmAC
  LiuLiuLam.Internal.ThmAA2 LiuLiuLam.Internal.ThmAStrong
open scoped ENNReal

variable {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ c₁ c₂ : ℝ} {lam : ℝ≥0∞}
  {u₀ : Fin 3 → ℝ → ℝ} {u : Fin 3 → ℝ → ℝ → ℝ}

/-- **Lemma 3.12, case `a₂₃ ≥ 1 − a₂₁`.** -/
theorem h312_ge' (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃)
    (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃) (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (ha₃ : a₃₁ + a₃₂ < 1) (ha₂₁₁ : a₂₁ < 1) (hb₂₃ : 1 - a₂₁ ≤ a₂₃)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u) {cW : ℝ}
    (hcW : cW ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂) :
    ∀ b, (∃ c' ∈ upperSpeedSet (u 2), c' < b) → b < c₂ → ∀ μ, 0 < μ →
      μ < lowerRate (u 2) b → ∀ c, cW < c → c < b →
        lamM d₃ (r₃ * (1 - a₃₂ * (1 - a₂₁))) c * (b - c) < μ →
        ∀ c₄ > c, ∃ c' ∈ upperSpeedSet (u 2), c' < c₄ := by
  intro b ⟨c'', hc'', hc''b⟩ hb2 μ hμ hμb c hc1 hc2 hc3 c₄ hc₄
  obtain ⟨hmem, hpos⟩ := u3_basic hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hsol hH
  have h1 : ∀ t, 0 < t → ∀ x, u 2 t x ≤ 1 := fun t ht x => (hmem 2 t ht.le x).2
  have ha₁ : a₃₂ * (1 - a₂₁) < 1 := by
    have : a₃₂ * (1 - a₂₁) ≤ a₃₂ := mul_le_of_le_one_right ha₃₂.le (by linarith)
    linarith
  have hcW0 := (llwSpeeds3_sq_ge hd₃ hr₃ ha₂₁₁ ha₂₃ ha₃₂ ha₁ hcW).1
  have hb0 : 0 < b := hcW0.trans (hc1.trans hc2)
  have hμ' : (c - Real.sqrt (c ^ 2 - 4 * d₃ * (r₃ * (1 - a₃₂ * (1 - a₂₁))))) / (2 * d₃) *
      (b - c) < μ := hc3
  obtain ⟨T₀, -, hA2⟩ := tendsto_u₃_zero_aa2_ge' hd₃ hr₃ ha₂₁.le ha₂₁₁ hb₂₃ ha₃₁.le ha₃₂
    (by linarith) hmem hsol ⟨cW, hcW, hc1⟩ hb0.le hμ hμ'
  -- right-edge data
  have hray := ray_upper_of_lowerRate hpos h1 hμb
  set c₀ := (c'' + b) / 2 with hc₀
  have h5 := hH.2.2.2.2.1 c₀ ⟨c'', hc'', by rw [hc₀]; linarith⟩ ((c₂ - b) / 2)
    (by linarith) a₂₁ ha₂₁
  have hu2 : ∀ᶠ t in atTop, 1 - a₂₁ ≤ u 1 t (b * t) := by
    filter_upwards [h5, eventually_gt_atTop 0] with t ht ht0
    have := ht (b * t) (by rw [hc₀]; nlinarith) (by nlinarith)
    have := neg_abs_le (u 1 t (b * t) - 1)
    have := abs_nonneg (u 0 t (b * t))
    linarith
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hray.and hu2)
  have hdec := hA2 (max T₀ T₁) (le_max_left _ _) (fun t ht => by
    have := hT₁ t ((le_max_right T₀ T₁).trans ht)
    refine ⟨?_, this.2⟩
    have e : t * μ = μ * t := mul_comm _ _
    rw [← e]; exact this.1)
  -- `c` is in the upper speed set
  have hcmem : c ∈ upperSpeedSet (u 2) := by
    refine mem_upperSpeedSet_of_decay (hcW0.trans hc1) (b := b) (fun η hη => ?_) (fun η hη => ?_)
    · obtain ⟨T', hT'⟩ := hdec η hη
      filter_upwards [eventually_ge_atTop T'] with t ht x hx1 hx2
      exact hT' t ht x hx1 hx2
    · filter_upwards [hH.2.2.2.2.2 b ⟨c'', hc'', hc''b⟩ η hη] with t ht x hx
      exact (le_abs_self _).trans (ht x hx)
  exact ⟨c, hcmem, hc₄⟩

/-- **Theorem A when `a₂₃ ≥ 1 − a₂₁`.** -/
theorem thmA_ge {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℝ} {c₁ c₂ : ℝ}
    {lam : ℝ≥0∞} {u₀ : Fin 3 → ℝ → ℝ} {u : Fin 3 → ℝ → ℝ → ℝ}
    (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃) (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃)
    (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂)
    (hdr₃ : d₃ * r₃ < 1) (ha₂₁₁ : a₂₁ < 1) (ha₁₂₁ : 1 < a₁₂)
    (ha₃ : a₃₁ + a₃₂ < 1) (hd₁₁ : d₁ = 1) (ha₃₁₂ : a₃₁ * a₁₂ ≤ a₃₂) (hc₂ : 0 < c₂)
    (hlam : 0 < lam) (hb₂₃ : 1 - a₂₁ ≤ a₂₃)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u) :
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
          IsGLB (upperSpeedSet (u 2)) (sSup {s | 0 ≤ s ∧ ρ s = 0})) := by
  subst hd₁₁
  exact thmA_of_first hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hdr₃ ha₂₁₁ ha₃ hc₂ hlam hsol
    hH (first_gen hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hdr₃ ha₂₁₁ ha₁₂₁ ha₃ ha₃₁₂ hc₂ hlam
      (fun cW hcW => h312_ge' hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ ha₃ ha₂₁₁ hb₂₃
        hsol hH hcW) hsol hH)

/-- **Theorem A of part III** (the whole conclusion of `LiuLiuLam.III.thmA`). -/
theorem thmA_all {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℝ} {c₁ c₂ : ℝ}
    {lam : ℝ≥0∞} {u₀ : Fin 3 → ℝ → ℝ} {u : Fin 3 → ℝ → ℝ → ℝ}
    (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃) (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃)
    (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂)
    (hdr₃ : d₃ * r₃ < 1) (ha₂₁₁ : a₂₁ < 1) (ha₁₂₁ : 1 < a₁₂)
    (ha₃ : a₃₁ + a₃₂ < 1) (hd₁₁ : d₁ = 1) (ha₃₁₂ : a₃₁ * a₁₂ ≤ a₃₂) (hc₂ : 0 < c₂)
    (hlam : 0 < lam)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u) :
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
          IsGLB (upperSpeedSet (u 2)) (sSup {s | 0 ≤ s ∧ ρ s = 0})) := by
  rcases lt_or_ge a₂₃ (1 - a₂₁) with h | h
  · exact thmA_weak hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hdr₃ ha₂₁₁ ha₁₂₁ ha₃ hd₁₁
      ha₃₁₂ hc₂ hlam h hsol hH
  · exact thmA_ge hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hdr₃ ha₂₁₁ ha₁₂₁ ha₃ hd₁₁
      ha₃₁₂ hc₂ hlam h hsol hH

end LiuLiuLam.Internal.ThmAMu

end
