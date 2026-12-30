/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.Thm12Partial

/-!
# Theorem A of part III: the first block of conclusions

Q. Liu, S. Liu, K.-Y. Lam III (arXiv:1910.04217v2), Theorem A, p. 5. Proved here
(`thmA_block1`), under the hypotheses of `LiuLiuLam.III.thmA`: the six conclusions of
the first block, i.e. `c̲₃ ≥ 2√(d₃r₃(1 − a₃₁ − a₃₂))` (hair-trigger cone of `u₃`), `c̲₃ ≤ c̄₃`,
the three limits of (1.13) on `x > (c₁ + ε)t`, `(c₂ + ε)t < x < (c₁ − ε)t`,
`c₀t < x < (c₂ − ε)t` (from `(H_{c₁,c₂,λ})` and `u₃ → 0` beyond `σ₃(λ)` resp. `c̄₃`), and the
positive lower bound of `u₃` on `0 ≤ x < c₀t` for `c₀ < c̲₃` (cone and minimum principle,
`strip_lower`). The second block (the characterization of `c̲₃, c̄₃` through `s_nlp` and
`c_LLW`, III §3) remains open.
-/

public section

namespace LiuLiuLam.Internal.ThmB

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  ReactionDiffusionLib.Comparison ReactionDiffusionLib.Spreading LiuLiuLam.III
open scoped ENNReal

variable {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℝ} {lam : ℝ≥0∞} {u₀ : Fin 3 → ℝ → ℝ}
  {u : Fin 3 → ℝ → ℝ → ℝ}

/-- `c̲ ≤ c̄`: every element of `lowerSpeedSet w` is at most every element of
`upperSpeedSet w`. -/
theorem lowerSpeed_le_upperSpeed {w : ℝ → ℝ → ℝ} :
    ∀ c ∈ lowerSpeedSet w, ∀ c' ∈ upperSpeedSet w, c ≤ c' := by
  intro c ⟨_, δ, hδ, hl⟩ c' ⟨_, hu⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hl.and ((hu (δ / 2) (by positivity)).and
    (eventually_gt_atTop (2 / (c - c')))))
  obtain ⟨h1, h2, h3⟩ := hT T le_rfl
  have hcc : 0 < c - c' := by linarith
  have hT0 : 0 < T := lt_trans (by positivity) h3
  have hc : 2 < (c - c') * T := by rwa [div_lt_iff₀ (by linarith), mul_comm] at h3
  have hx1 : c * T - 1 < c * T - 1 / 2 := by linarith
  have hx2 : c * T - 1 / 2 < c * T := by linarith
  have hx3 : c' * T < c * T - 1 / 2 := by nlinarith
  have := h1 (c * T - 1 / 2) hx1 hx2
  have := h2 (c * T - 1 / 2) hx3
  linarith

/-- **Theorem A of part III, the first block of conclusions.** -/
theorem thmA_block1 {c₁ c₂ : ℝ} (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃)
    (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃) (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (ha₃ : a₃₁ + a₃₂ < 1) (hlam : 0 < lam)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u) :
    (∀ c < 2 * Real.sqrt (d₃ * r₃ * (1 - a₃₁ - a₃₂)), ∃ c' ∈ lowerSpeedSet (u 2), c < c') ∧
      (∀ c ∈ lowerSpeedSet (u 2), ∀ c' ∈ upperSpeedSet (u 2), c ≤ c') ∧
      (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (c₁ + ε) * t < x →
        |u 0 t x| + |u 1 t x| + |u 2 t x| ≤ η) ∧
      (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (c₂ + ε) * t < x →
        x < (c₁ - ε) * t → |u 0 t x - 1| + |u 1 t x| + |u 2 t x| ≤ η) ∧
      (∀ c₀ : ℝ, (∃ c' ∈ upperSpeedSet (u 2), c' < c₀) → ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ),
        ∀ᶠ t in atTop, ∀ x, c₀ * t < x → x < (c₂ - ε) * t →
          |u 0 t x| + |u 1 t x - 1| + |u 2 t x| ≤ η) ∧
      (∀ c₀ : ℝ, (∃ c' ∈ lowerSpeedSet (u 2), c₀ < c') →
        ∃ δ > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 0 ≤ x → x < c₀ * t → δ ≤ u 2 t x) := by
  obtain ⟨⟨hc₂c₁, hσc₂⟩, hHl, h3, h4, h5, -⟩ := hH
  obtain ⟨hmem, hposf⟩ := sol_mem hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hHl.1 hsol
  have hne : u₀ 2 ≠ 0 := by
    have h := hHl.2.2
    split_ifs at h with htop
    · exact h.1
    · intro h0
      have := h.1 0
      rw [h0] at this
      simp at this
  have hpos := hposf hne
  have hC : ∀ i, HasC21d (u i) (Ioi 0 ×ˢ univ) := fun i => lvn_hasC21 hsol i
  have hcont : ∀ i, ContinuousOn (Function.uncurry (u i)) (Ici 0 ×ˢ univ) := fun i => (hsol i).1
  set μ := 1 - a₃₁ - a₃₂ with hμ
  have hμ0 : 0 < μ := by rw [hμ]; linarith
  have hsup3 : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), r₃ * u 2 p.1 p.2 * (μ - u 2 p.1 p.2) ≤
      deriv (fun s => u 2 s p.2) p.1 - d₃ * deriv (deriv (u 2 p.1)) p.2 := by
    intro p hp
    rw [sol_eq₂ hsol p hp]
    have h0 := hmem 0 p.1 (le_of_lt hp.1) p.2
    have h1 := hmem 1 p.1 (le_of_lt hp.1) p.2
    have h2 := hmem 2 p.1 (le_of_lt hp.1) p.2
    have h3 : 0 ≤ r₃ * u 2 p.1 p.2 := mul_nonneg hr₃.le h2.1
    have h4 : μ - u 2 p.1 p.2 ≤ 1 - a₃₁ * u 0 p.1 p.2 - a₃₂ * u 1 p.1 p.2 - u 2 p.1 p.2 := by
      have := mul_le_mul_of_nonneg_left h0.2 ha₃₁.le
      have := mul_le_mul_of_nonneg_left h1.2 ha₃₂.le
      rw [hμ]; linarith
    exact mul_le_mul_of_nonneg_left h4 h3
  have hcone : ∀ c < 2 * Real.sqrt (d₃ * r₃ * μ), ∃ κ > (0 : ℝ), ∃ T : ℝ, ∀ t, T ≤ t → ∀ x,
      |x| ≤ c * t → κ ≤ u 2 t x := fun c hc =>
    cone_lower (w := Function.uncurry (u 2)) hd₃ hr₃ hμ0 (hC 2) (hcont 2)
      (fun p hp => hmem 2 p.1 hp p.2) (fun x => hpos 1 one_pos x) hsup3 hc
  have hm0 : 0 < Real.sqrt (d₃ * r₃ * μ) := Real.sqrt_pos.2 (by positivity)
  -- `u₃` beyond `σ₃(λ)`
  obtain ⟨μ₃, hμ₃, C₃, hC₃, hgC₃, hspeed⟩ := exists_rate hd₃ hr₃ hlam
    (fun x => (hHl.1 2).2 x |>.2) hHl.2.2
  have hb3 := exp_ahead (w := u 2) hd₃ hr₃ hμ₃ hC₃ (hC 2) (hcont 2) (hmem 2) (fun p hp => by
      rw [sol_eq₂ hsol p hp]
      have h0 := hmem 0 p.1 (le_of_lt hp.1) p.2
      have h1 := hmem 1 p.1 (le_of_lt hp.1) p.2
      have h2 := hmem 2 p.1 (le_of_lt hp.1) p.2
      have := mul_nonneg ha₃₁.le h0.1
      have := mul_nonneg ha₃₂.le h1.1
      exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hr₃.le h2.1))
    (fun x => by rw [(hsol 2).2.2.2.1 x]; exact hgC₃ x)
  rw [hspeed] at hb3
  have hu3small : ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (c₂ + ε) * t < x →
      u 2 t x ≤ η := fun ε hε η hη =>
    eventually_le_of_exp hμ₃ hC₃ (by linarith) hη hb3
  refine ⟨fun c hc => ?_, lowerSpeed_le_upperSpeed, fun ε hε η hη => ?_,
    fun ε hε η hη => ?_, fun c₀ ⟨c', hc', hc'c₀⟩ ε hε η hη => ?_,
    fun c₀ ⟨c', hc'mem, hc₀⟩ => ?_⟩
  · -- the cone
    set m := 2 * Real.sqrt (d₃ * r₃ * μ) with hm
    set c' := (max c 0 + m) / 2 with hc'
    have hcc' : max c 0 < c' := by
      have := max_lt hc (by linarith : (0 : ℝ) < m); rw [hc']; linarith
    have hc'm : c' < m := by
      have := max_lt hc (by linarith : (0 : ℝ) < m); rw [hc']; linarith
    have hc'0 : 0 < c' := lt_of_le_of_lt (le_max_right c 0) hcc'
    obtain ⟨κ, hκ, T, hT⟩ := hcone ((c' + m) / 2) (by linarith)
    refine ⟨c', ⟨hc'0, κ, hκ, eventually_atTop.2 ⟨max T (1 / (c' + (c' + m) / 2)),
      fun t ht x hx1 hx2 => ?_⟩⟩, lt_of_le_of_lt (le_max_left c 0) hcc'⟩
    have htT : T ≤ t := (le_max_left _ _).trans ht
    have ht1 : 1 / (c' + (c' + m) / 2) ≤ t := (le_max_right _ _).trans ht
    have hpos' : 0 < c' + (c' + m) / 2 := by linarith
    have h1 : 1 ≤ t * (c' + (c' + m) / 2) := by rwa [div_le_iff₀ hpos'] at ht1
    have ht0 : 0 ≤ t := by
      have : 0 < 1 / (c' + (c' + m) / 2) := by positivity
      linarith
    exact hT t htT x (abs_le.2 ⟨by nlinarith, by nlinarith⟩)
  · -- beyond `c₁ + ε`
    filter_upwards [h3 ε hε (η / 2) (by positivity),
      hu3small (c₁ - c₂ + ε) (by linarith) (η / 2) (by positivity),
      eventually_ge_atTop 0] with t ha hb ht x hx
    have := ha x hx
    have hu := hb x (by linarith)
    rw [abs_of_nonneg (hmem 2 t ht x).1]
    linarith
  · -- the zone `(c₂ + ε, c₁ − ε)`
    filter_upwards [h4 ε hε (η / 2) (by positivity), hu3small ε hε (η / 2) (by positivity),
      eventually_ge_atTop 0] with t ha hb ht x hx1 hx2
    have := ha x hx1 hx2
    have hu := hb x hx1
    rw [abs_of_nonneg (hmem 2 t ht x).1]
    linarith
  · -- the zone `(c₀, c₂ − ε)`
    filter_upwards [h5 c₀ ⟨c', hc', hc'c₀⟩ ε hε (η / 2) (by positivity),
      hc'.2 (η / 2) (by positivity), eventually_ge_atTop 0] with t ha hb ht x hx1 hx2
    have := ha x hx1 hx2
    have hu := hb x (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc'c₀.le ht) hx1)
    rw [abs_of_nonneg (hmem 2 t ht x).1]
    linarith
  · -- lower bound behind `c₀ < c̲₃`
    obtain ⟨hc'0, δ, hδ, hwin⟩ := hc'mem
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 hwin
    set c₃ := min (c' / 2) (Real.sqrt (d₃ * r₃ * μ)) with hc₃
    have hc₃0 : 0 < c₃ := lt_min (by linarith) hm0
    have hc₃c' : c₃ < c' := (min_le_left _ _).trans_lt (by linarith)
    obtain ⟨κ, hκ, T₂, hT₂⟩ := hcone c₃ ((min_le_right _ _).trans_lt (by linarith))
    obtain ⟨δ', hδ', T₃, hT₃⟩ := strip_lower hd₃ hr₃ hμ0 hκ hδ hc₃0 hc₃c' (hC 2) (hcont 2)
      (fun t ht x => hmem 2 t ht x) hpos hsup3 hT₂ (fun t ht x h1 h2 => hT₁ t ht x h1 h2)
    rcases le_or_gt c₀ 0 with hc₀0 | hc₀0
    · refine ⟨1, one_pos, eventually_atTop.2 ⟨1, fun t ht x hx0 hx => ?_⟩⟩
      exfalso
      have := mul_le_mul_of_nonneg_right hc₀0 (by linarith : (0 : ℝ) ≤ t)
      linarith
    refine ⟨δ', hδ', eventually_atTop.2 ⟨max (max T₃ 1) (1 / (2 * (c' - c₀))),
      fun t ht x hx0 hx => ?_⟩⟩
    have ht3 : T₃ ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
    have ht1 : 1 ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
    have htb : 1 / (2 * (c' - c₀)) ≤ t := (le_max_right _ _).trans ht
    have h1 : 1 ≤ t * (2 * (c' - c₀)) := by rwa [div_le_iff₀ (by linarith)] at htb
    refine hT₃ t ht3 x ?_ (by nlinarith)
    have : 0 ≤ c₃ * t := by positivity
    linarith

end LiuLiuLam.Internal.ThmB

end
