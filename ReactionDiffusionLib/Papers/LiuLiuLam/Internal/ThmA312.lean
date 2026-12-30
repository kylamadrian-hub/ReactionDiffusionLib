/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmAInst

/-!
# Lemma 3.12 of part III from Lemma A.2, given the order at the left edge

Internal lemma for Q. Liu, S. Liu, K.-Y. Lam III (arXiv:1910.04217v2), Lemma 3.12, case
`a₂₃ < 1 − a₂₁`, in the form used by `exists_upper_lt_of_mem_E`: at a point `b ∈ (c̄₃, c₂)` with
`μ < w_{3,*}(1, b)`, every speed `c > c_W` with `λ₋(c)(b − c) < μ` lies in the upper speed set of
`u₃` (`h312_of_left`). The comparison is applied to the pair `(u₂, u₃)` itself (no auxiliary
initial-boundary value problem); the right-edge data come from `(H_{c₁,c₂,λ})` (`u₂ → 1` at
`x = bt`) and from the lower rate (`u₃(t, bt) ≤ e^{−μt}`). The
left-edge order `u₃ ≤ v* + ε`, `u* − ε ≤ u₂` on a line `x = c_L t` (`c_L < c`) and at one late
time on `[c_L T, bT]` is a hypothesis (`hleft`).
-/

public section

namespace LiuLiuLam.Internal.ThmAMu

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Spreading LiuLiuLam.III
  LiuLiuLam.Internal LiuLiuLam.Internal.Rate LiuLiuLam.Internal.ThmB LiuLiuLam.Internal.ThmAC
  LiuLiuLam.Internal.ThmAA2
open scoped ENNReal

variable {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ c₁ c₂ : ℝ} {lam : ℝ≥0∞}
  {u₀ : Fin 3 → ℝ → ℝ} {u : Fin 3 → ℝ → ℝ → ℝ}

/-- **Lemma 3.12 (case `a₂₃ < 1 − a₂₁`) given the left-edge order.** -/
theorem h312_of_left (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃)
    (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃) (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (ha₃ : a₃₁ + a₃₂ < 1) (hb₂₃ : a₂₃ < 1 - a₂₁)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u) {cW : ℝ}
    (hcW : cW ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂)
    (hleft : ∀ b c, cW < c → c < b → b < c₂ → ∃ cL, cL < c ∧ ∀ ε > (0 : ℝ), ∀ᶠ T in atTop,
      (∀ x, cL * T ≤ x → x ≤ b * T →
        u 2 T x ≤ (auxStar a₂₁ a₂₃ a₃₂).2 + ε ∧ (auxStar a₂₁ a₂₃ a₃₂).1 - ε ≤ u 1 T x) ∧
      (∀ t ≥ T, u 2 t (cL * t) ≤ (auxStar a₂₁ a₂₃ a₃₂).2 + ε ∧
        (auxStar a₂₁ a₂₃ a₃₂).1 - ε ≤ u 1 t (cL * t))) :
    ∀ b, (∃ c' ∈ upperSpeedSet (u 2), c' < b) → b < c₂ → ∀ μ, 0 < μ →
      μ < lowerRate (u 2) b → ∀ c, cW < c → c < b →
        lamM d₃ (r₃ * (1 - a₃₂ * (1 - a₂₁))) c * (b - c) < μ →
        ∀ c₄ > c, ∃ c' ∈ upperSpeedSet (u 2), c' < c₄ := by
  intro b ⟨c'', hc'', hc''b⟩ hb2 μ hμ hμb c hc1 hc2 hc3 c₄ hc₄
  obtain ⟨hmem, hpos⟩ := u3_basic hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hsol hH
  have h1 : ∀ t, 0 < t → ∀ x, u 2 t x ≤ 1 := fun t ht x => (hmem 2 t ht.le x).2
  have ha₂₁₁ : a₂₁ < 1 := by linarith
  have ha₁ : a₃₂ * (1 - a₂₁) < 1 := by
    have : a₃₂ * (1 - a₂₁) ≤ a₃₂ := mul_le_of_le_one_right ha₃₂.le (by linarith)
    linarith
  have hcW0 := (llwSpeeds3_sq_ge hd₃ hr₃ ha₂₁₁ ha₂₃ ha₃₂ ha₁ hcW).1
  obtain ⟨cL, hcL, hL⟩ := hleft b c hc1 hc2 hb2
  have hμ' : (c - Real.sqrt (c ^ 2 - 4 * d₃ * (r₃ * (1 - a₃₂ * (1 - a₂₁))))) / (2 * d₃) *
      (b - c) < μ := hc3
  obtain ⟨ε, hε, T₀, -, hA2⟩ := tendsto_u₃_zero_aa2_of_lt hd₃ hr₃ ha₂₁.le ha₂₃ hb₂₃ ha₃₁.le ha₃₂
    (by linarith) hmem hsol ⟨cW, hcW, hc1⟩ hcL (hcL.trans hc2).le hμ hμ'
  -- right-edge data
  have hray := ray_upper_of_lowerRate hpos h1 hμb
  set c₀ := (c'' + b) / 2 with hc₀
  have h5 := hH.2.2.2.2.1 c₀ ⟨c'', hc'', by rw [hc₀]; linarith⟩ ((c₂ - b) / 2)
    (by linarith) ε hε
  have hu2 : ∀ᶠ t in atTop, 1 - a₂₁ - ε ≤ u 1 t (b * t) := by
    filter_upwards [h5, eventually_gt_atTop 0] with t ht ht0
    have hb0 : 0 < b := hcW0.trans (hc1.trans hc2)
    have := ht (b * t) (by rw [hc₀]; nlinarith) (by nlinarith)
    have := neg_abs_le (u 1 t (b * t) - 1)
    have := abs_nonneg (u 0 t (b * t))
    linarith
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hray.and hu2)
  obtain ⟨T, hTL, hT⟩ := ((hL ε hε).and (eventually_ge_atTop (max T₀ T₁))).exists
  have hdec := hA2 T ((le_max_left _ _).trans hT) hTL.1 hTL.2 (fun t ht => by
    have := hT₁ t ((le_max_right T₀ T₁).trans (hT.trans ht))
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

end LiuLiuLam.Internal.ThmAMu

end
