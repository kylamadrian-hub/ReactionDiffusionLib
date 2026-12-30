/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.Thm12Rate
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.RateSub
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.RatePos
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.RateFin

/-!
# Theorem 1.2 of part III: the back zone

Q. Liu, S. Liu, K.-Y. Lam III (arXiv:1910.04217v2), Theorem 1.2, third line of (1.8):
`(u₁, u₂) → (0, 1)` on `c₀t < x < (ŝ_nlp − ε)t` for every `c₀ > c̄₃` (`thm1_2_back`). Route:
`upperRate u₂` is a viscosity sub-solution on `(c₀′, ∞)` with `R = 1 − a₂₁χ_{s ≤ c₁}` (the
sub-solution property of the upper rate function; `u₃ → 0` beyond `c̄₃`, `u₁ → 0` beyond `c₁`),
hence vanishes on `(c₀′, ŝ_nlp)` (`le_zero_of_isSpeedSub_hatR`); the persistence lemma
(zero rate implies persistence) gives
`u₂ ≥ (1 − a₂₁)/2` there; the box iteration `m ↦ 1 − a₂₁(1 − m)` (`a₁₂ > 1`) gives the limit.
-/

public section

namespace LiuLiuLam.Internal.ThmB

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  ReactionDiffusionLib.Comparison ReactionDiffusionLib.Spreading LiuLiuLam.III
  LiuLiuLam.Internal.Rate
open scoped ENNReal

/-- Eventual upper bound `M` for one function on every cone strictly inside `α₀t ≤ x ≤ β₀t`. -/
@[expose] def GoodUpper1 (v : ℝ → ℝ → ℝ) (M α₀ β₀ : ℝ) : Prop :=
  ∀ α β, α₀ < α → β < β₀ → ∃ T : ℝ, ∀ t, T ≤ t → ∀ x, α * t ≤ x → x ≤ β * t → v t x ≤ M

/-- **Lower bound from separate upper bounds of two competitors.** -/
theorem lower_of_good2 {D ρ a₁ a₂ M₁ M₂ m₀ ε α₀ β₀ : ℝ} (hD : 0 < D) (hρ : 0 < ρ)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hm₀ : 0 < m₀) (hε : 0 < ε) {w v₁ v₂ : ℝ → ℝ → ℝ}
    (hw : HasC21d w (Ioi 0 ×ˢ univ))
    (hwc : ContinuousOn (Function.uncurry w) (Ici 0 ×ˢ univ))
    (h01 : ∀ t, 0 ≤ t → ∀ x, 0 ≤ w t x ∧ w t x ≤ 1)
    (hineq : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
      ρ * w p.1 p.2 * (1 - a₁ * v₁ p.1 p.2 - a₂ * v₂ p.1 p.2 - w p.1 p.2) ≤
        deriv (fun s => w s p.2) p.1 - D * deriv (deriv (w p.1)) p.2)
    (hgood : GoodLower w m₀ α₀ β₀) (hup₁ : GoodUpper1 v₁ M₁ α₀ β₀)
    (hup₂ : GoodUpper1 v₂ M₂ α₀ β₀) :
    GoodLower w (1 - a₁ * M₁ - a₂ * M₂ - ε) α₀ β₀ := by
  obtain ⟨τ, hτ, L, hL, hbox⟩ := box_lower (k := 1 - a₁ * M₁ - a₂ * M₂) hD hρ hm₀ hε
  intro α β hα hβ
  obtain ⟨T₁, hT₁⟩ := hgood ((α₀ + α) / 2) ((β + β₀) / 2) (by linarith) (by linarith)
  obtain ⟨T₂, hT₂⟩ := hup₁ ((α₀ + α) / 2) ((β + β₀) / 2) (by linarith) (by linarith)
  obtain ⟨T₃, hT₃⟩ := hup₂ ((α₀ + α) / 2) ((β + β₀) / 2) (by linarith) (by linarith)
  obtain ⟨T', hT'⟩ := box_in_cone (α' := (α₀ + α) / 2) (β' := (β + β₀) / 2)
    (T := max T₁ (max T₂ T₃)) (L := L)
    (by linarith : (α₀ + α) / 2 < α) (by linarith : β < (β + β₀) / 2) hτ
  refine ⟨T', fun t ht x hx1 hx2 => ?_⟩
  obtain ⟨ht0, hin⟩ := hT' t ht x hx1 hx2
  have key := hbox (t - τ) x (Function.uncurry w) _ _ _
    (hw.mono (boxO_subset_Ioi ht0)) (hwc.mono (boxC_subset_Ici ht0))
    (fun p hp => by
      obtain ⟨h1, h2, h3⟩ := hin p hp
      exact ⟨hT₁ p.1 ((le_max_left _ _).trans h1) p.2 h2 h3,
        (h01 p.1 (ht0.trans hp.1.1) p.2).2⟩)
    (fun p hp => by
      obtain ⟨h1, h2, h3⟩ := hin p (boxO_subset _ _ _ _ hp)
      have hv₁ := hT₂ p.1 (((le_max_left _ _).trans (le_max_right _ _)).trans h1) p.2 h2 h3
      have hv₂ := hT₃ p.1 (((le_max_right _ _).trans (le_max_right _ _)).trans h1) p.2 h2 h3
      have h4 := hineq p (boxO_subset_Ioi ht0 hp)
      have h5 := (h01 p.1 (ht0.trans (le_of_lt hp.1.1)) p.2).1
      have h6 : 0 ≤ ρ * w p.1 p.2 := mul_nonneg hρ.le h5
      have h7 := mul_le_mul_of_nonneg_left hv₁ ha₁
      have h8 := mul_le_mul_of_nonneg_left hv₂ ha₂
      have h9 : ρ * w p.1 p.2 * (1 - a₁ * M₁ - a₂ * M₂ - w p.1 p.2) ≤
          ρ * w p.1 p.2 * (1 - a₁ * v₁ p.1 p.2 - a₂ * v₂ p.1 p.2 - w p.1 p.2) :=
        mul_le_mul_of_nonneg_left (by linarith) h6
      rw [show Function.uncurry w p = w p.1 p.2 from rfl]
      linarith)
  simpa [Function.uncurry_apply_pair] using key

theorem liminf_hatR_le {a c₁ s₀ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    liminf (hatR a c₁) (𝓝 s₀) ≤ hatR a c₁ s₀ :=
  liminf_le_of_frequently_le (frequently_iff.2 fun hU => ⟨s₀, mem_of_mem_nhds hU, le_rfl⟩)
    (isBoundedUnder_of_eventually_ge (a := -1) (Eventually.of_forall fun s =>
      (abs_le.1 (abs_hatR_le ha0 ha1 s)).1))

variable {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℝ} {lam : ℝ≥0∞} {u₀ : Fin 3 → ℝ → ℝ}
  {u : Fin 3 → ℝ → ℝ → ℝ}

/-- `w_t − w_xx ≥ −K w` for `u₂`. -/
theorem u2_linear (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃)
    (hmem : ∀ i, ∀ t, 0 ≤ t → ∀ x, 0 ≤ u i t x ∧ u i t x ≤ 1)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u) :
    ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), -((a₂₁ + 1 + a₂₃) * u 1 p.1 p.2) ≤
      deriv (fun s => u 1 s p.2) p.1 - 1 * deriv (deriv (u 1 p.1)) p.2 := by
  intro p hp
  rw [sol_eq₁ hsol p hp]
  have h0 := hmem 0 p.1 (le_of_lt hp.1) p.2
  have h1 := hmem 1 p.1 (le_of_lt hp.1) p.2
  have h2 := hmem 2 p.1 (le_of_lt hp.1) p.2
  have h3 : -(a₂₁ + 1 + a₂₃) ≤ 1 - a₂₁ * u 0 p.1 p.2 - u 1 p.1 p.2 - a₂₃ * u 2 p.1 p.2 := by
    have := mul_le_mul_of_nonneg_left h0.2 ha₂₁.le
    have := mul_le_mul_of_nonneg_left h2.2 ha₂₃.le
    linarith
  have := mul_le_mul_of_nonneg_left h3 h1.1
  linarith

/-- **The upper rate of `u₂` vanishes on `(c₀′, ŝ_nlp)`.** -/
theorem u2_rate_zero (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃)
    (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃) (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (hdr₁ : 1 < d₁ * r₁) (ha₂₁₁ : a₂₁ < 1)
    (hlam : 0 < lam) (hH : SatisfiesH lam u₀)
    (hσ : sigma3 d₃ r₃ lam < sHatNlp a₂₁ (2 * Real.sqrt (d₁ * r₁)))
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    {c' c₀ : ℝ} (hc' : c' ∈ upperSpeedSet (u 2)) (hcc : c' < c₀) :
    ∀ s, c₀ < s → s < sHatNlp a₂₁ (2 * Real.sqrt (d₁ * r₁)) → upperRate (u 1) s ≤ 0 := by
  obtain ⟨hmem, hpos2⟩ := sol_mem hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hH.1 hsol
  obtain ⟨-, -, h3, -⟩ := thm1_2_partial hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hdr₁
    ha₂₁₁ hlam hH hσ hsol
  have hd : ∀ i, 0 < (![d₁, 1, d₃] : Fin 3 → ℝ) i := by
    intro i; fin_cases i <;> simp [hd₁, hd₃]
  have hr : ∀ i, 0 < (![r₁, 1, r₃] : Fin 3 → ℝ) i := by
    intro i; fin_cases i <;> simp [hr₁, hr₃]
  have hA : ∀ i j, 0 ≤ (![![1, a₁₂, a₁₃], ![a₂₁, 1, a₂₃], ![a₃₁, a₃₂, 1]] : Fin 3 → Fin 3 → ℝ)
      i j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
  have hAii : ∀ i, (![![1, a₁₂, a₁₃], ![a₂₁, 1, a₂₃], ![a₃₁, a₃₂, 1]] : Fin 3 → Fin 3 → ℝ)
      i i = 1 := by
    intro i; fin_cases i <;> simp
  have hpos : ∀ t, 0 < t → ∀ x, 0 < u 1 t x :=
    lvn_pos hd hr hA hAii (fun i x => (hH.1 i).2 x) hsol 1 (hH.2.1 1 (by decide)).1
  have h1 : ∀ t, 0 < t → ∀ x, u 1 t x ≤ 1 := fun t ht x => (hmem 1 t ht.le x).2
  have hC1 : HasC21d (u 1) (Ioi 0 ×ˢ univ) := lvn_hasC21 hsol 1
  have hcont : ContinuousOn (Function.uncurry (u 1)) (Ici 0 ×ˢ univ) := (hsol 1).1
  have hc₁ : 2 < 2 * Real.sqrt (d₁ * r₁) := by
    have : 1 < Real.sqrt (d₁ * r₁) := by rw [Real.lt_sqrt zero_le_one]; simpa using hdr₁
    linarith
  set c₁ := 2 * Real.sqrt (d₁ * r₁) with hc₁def
  have hc'0 : 0 < c' := hc'.1
  have hfin := rateFin_of_linear (D := 1) (K := a₂₁ + 1 + a₂₃) one_pos (by positivity) hC1 hcont
    hpos h1 (u2_linear ha₂₁ ha₂₃ hmem hsol) (Ioi c₀)
  have hsub : IsSpeedSub 1 (hatR a₂₁ c₁) (Ioi c₀) (upperRate (u 1)) := by
    refine isSpeedSub_upperRate one_pos isOpen_Ioi hC1 hcont hpos h1 hfin ?_
    intro s₀ hs₀ η hη
    have hs₀' : c₀ < s₀ := hs₀
    obtain ⟨T₃, hT₃⟩ := eventually_atTop.1 (hc'.2 (η / (2 * a₂₃)) (by positivity))
    have hL := liminf_hatR_le (c₁ := c₁) (s₀ := s₀) ha₂₁.le ha₂₁₁.le
    by_cases hsc : s₀ ≤ c₁
    · refine ⟨1, max T₃ 1, (s₀ - c₀) / 2, by linarith, fun t ht x hx => ?_⟩
      have ht0 : 0 < t := by linarith [le_max_right T₃ 1]
      have hxc : c' * t < x := by
        have := (abs_lt.1 hx).1
        nlinarith
      have hu3 := hT₃ t ((le_max_left _ _).trans ht) x hxc
      have hR : hatR a₂₁ c₁ s₀ = 1 - a₂₁ := by simp [hatR, hsc]
      have e := sol_eq₁ hsol (t, x) ⟨ht0, trivial⟩
      simp only at e
      rw [e]
      have g0 := hmem 0 t ht0.le x
      have g1 := hmem 1 t ht0.le x
      have h4 : liminf (hatR a₂₁ c₁) (𝓝 s₀) - η - 1 * u 1 t x ≤
          1 - a₂₁ * u 0 t x - u 1 t x - a₂₃ * u 2 t x := by
        have := mul_le_mul_of_nonneg_left g0.2 ha₂₁.le
        have := mul_le_mul_of_nonneg_left hu3 ha₂₃.le
        have : a₂₃ * (η / (2 * a₂₃)) = η / 2 := by field_simp
        linarith
      have := mul_le_mul_of_nonneg_left h4 g1.1
      linarith
    · push Not at hsc
      obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (h3 ((s₀ - c₁) / 2) (by linarith) (η / (2 * a₂₁))
        (by positivity))
      refine ⟨1, max (max T₃ T₁) 1, min ((s₀ - c₀) / 2) ((s₀ - c₁) / 2),
        lt_min (by linarith) (by linarith), fun t ht x hx => ?_⟩
      have ht0 : 0 < t := by linarith [le_max_right (max T₃ T₁) 1]
      have hx1 := (abs_lt.1 hx).1
      have hxc : c' * t < x := by
        have : min ((s₀ - c₀) / 2) ((s₀ - c₁) / 2) * t ≤ (s₀ - c₀) / 2 * t :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) ht0.le
        nlinarith
      have hxc₁ : (c₁ + (s₀ - c₁) / 2) * t < x := by
        have : min ((s₀ - c₀) / 2) ((s₀ - c₁) / 2) * t ≤ (s₀ - c₁) / 2 * t :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) ht0.le
        nlinarith
      have hu3 := hT₃ t ((le_max_left _ _).trans ((le_max_left _ _).trans ht)) x hxc
      have hu1 := hT₁ t ((le_max_right _ _).trans ((le_max_left _ _).trans ht)) x hxc₁
      have hR : hatR a₂₁ c₁ s₀ = 1 := by simp [hatR, not_le.2 hsc]
      have e := sol_eq₁ hsol (t, x) ⟨ht0, trivial⟩
      simp only at e
      rw [e]
      have g0 := hmem 0 t ht0.le x
      have g1 := hmem 1 t ht0.le x
      have hu1' : u 0 t x ≤ η / (2 * a₂₁) := by
        have := abs_nonneg (u 1 t x)
        rw [abs_of_nonneg g0.1] at hu1
        linarith
      have h4 : liminf (hatR a₂₁ c₁) (𝓝 s₀) - η - 1 * u 1 t x ≤
          1 - a₂₁ * u 0 t x - u 1 t x - a₂₃ * u 2 t x := by
        have := mul_le_mul_of_nonneg_left hu1' ha₂₁.le
        have := mul_le_mul_of_nonneg_left hu3 ha₂₃.le
        have : a₂₃ * (η / (2 * a₂₃)) = η / 2 := by field_simp
        have : a₂₁ * (η / (2 * a₂₁)) = η / 2 := by field_simp
        linarith
      have := mul_le_mul_of_nonneg_left h4 g1.1
      linarith
  have hc₀0 : 0 < c₀ := hc'0.trans hcc
  exact le_zero_of_isSpeedSub_hatR ha₂₁ ha₂₁₁ hc₁ hc₀0 hsub

/-- **Theorem 1.2 of part III, the back zone** (third line of (1.8)). -/
theorem thm1_2_back (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃)
    (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃) (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (hdr₁ : 1 < d₁ * r₁) (ha₂₁₁ : a₂₁ < 1) (ha₁₂₁ : 1 < a₁₂)
    (hlam : 0 < lam) (hH : SatisfiesH lam u₀)
    (hσ : sigma3 d₃ r₃ lam < sHatNlp a₂₁ (2 * Real.sqrt (d₁ * r₁)))
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u) :
    ∀ c₀ : ℝ, (∃ c' ∈ upperSpeedSet (u 2), c' < c₀) → ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ),
      ∀ᶠ t in atTop, ∀ x, c₀ * t < x → x < (sHatNlp a₂₁ (2 * Real.sqrt (d₁ * r₁)) - ε) * t →
        |u 0 t x| + |u 1 t x - 1| ≤ η := by
  intro c₀ ⟨c', hc', hc'c₀⟩ ε hε η hη
  set ŝ := sHatNlp a₂₁ (2 * Real.sqrt (d₁ * r₁)) with hŝ
  obtain ⟨hmem, -⟩ := sol_mem hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hH.1 hsol
  by_cases hreg : c₀ < ŝ - ε
  swap
  · push Not at hreg
    filter_upwards [eventually_gt_atTop 0] with t ht x hx1 hx2
    exfalso
    have := mul_le_mul_of_nonneg_right hreg ht.le
    linarith
  have hd : ∀ i, 0 < (![d₁, 1, d₃] : Fin 3 → ℝ) i := by
    intro i; fin_cases i <;> simp [hd₁, hd₃]
  have hr : ∀ i, 0 < (![r₁, 1, r₃] : Fin 3 → ℝ) i := by
    intro i; fin_cases i <;> simp [hr₁, hr₃]
  have hA : ∀ i j, 0 ≤ (![![1, a₁₂, a₁₃], ![a₂₁, 1, a₂₃], ![a₃₁, a₃₂, 1]] : Fin 3 → Fin 3 → ℝ)
      i j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
  have hAii : ∀ i, (![![1, a₁₂, a₁₃], ![a₂₁, 1, a₂₃], ![a₃₁, a₃₂, 1]] : Fin 3 → Fin 3 → ℝ)
      i i = 1 := by
    intro i; fin_cases i <;> simp
  have hpos : ∀ t, 0 < t → ∀ x, 0 < u 1 t x :=
    lvn_pos hd hr hA hAii (fun i x => (hH.1 i).2 x) hsol 1 (hH.2.1 1 (by decide)).1
  have h1 : ∀ t, 0 < t → ∀ x, u 1 t x ≤ 1 := fun t ht x => (hmem 1 t ht.le x).2
  have hC : ∀ i, HasC21d (u i) (Ioi 0 ×ˢ univ) := fun i => lvn_hasC21 hsol i
  have hcont : ∀ i, ContinuousOn (Function.uncurry (u i)) (Ici 0 ×ˢ univ) := fun i => (hsol i).1
  have hc'0 : 0 < c' := hc'.1
  set c₀' := (c' + c₀) / 2 with hc₀'
  have hzero := u2_rate_zero hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hdr₁ ha₂₁₁ hlam hH
    hσ hsol hc' (show c' < c₀' by linarith)
  set α := (c₀' + c₀) / 2 with hα
  set β := ŝ - ε / 2 with hβ
  have hαc : c' < α := by linarith
  -- smallness of the rate on `[α, β]`
  have hsmall := rate_small_of_upperRate_nonpos
    (rateFin_of_linear (D := 1) (K := a₂₁ + 1 + a₂₃) one_pos (by positivity) (hC 1) (hcont 1)
      hpos h1 (u2_linear ha₂₁ ha₂₃ hmem hsol) (Icc α β))
    (fun s hs => hzero s (by linarith [hs.1]) (by linarith [hs.2]))
  -- `u₃` is small beyond `c't`
  have hu3 : ∀ M > (0 : ℝ), GoodUpper1 (u 2) M α β := by
    intro M hM α' β' hα' _
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hc'.2 M hM)
    refine ⟨max T 1, fun t ht x hx1 _ => hT t ((le_max_left _ _).trans ht) x ?_⟩
    have ht0 : 0 < t := by linarith [le_max_right T 1]
    have := mul_lt_mul_of_pos_right (hαc.trans hα') ht0
    linarith
  -- persistence lemma: `u₂ ≥ (1 − a₂₁)/4` on cones in `(α, β)`
  set k := (1 - a₂₁) / 2 with hk
  have hk0 : 0 < k := by rw [hk]; linarith
  obtain ⟨T₃, hT₃⟩ := eventually_atTop.1 (hc'.2 ((1 - a₂₁) / (2 * a₂₃)) (by
    apply div_pos <;> linarith))
  have hW3 := ge_of_rate_small (D := 1) (ρ := 1) (k := k) (T₀ := max T₃ 1) one_pos one_pos
    (hC 1) (hcont 1) hpos h1 hsmall (fun t ht x hx1 _ => by
      have ht0 : 0 < t := by linarith [le_max_right T₃ 1]
      have hxc : c' * t < x := by
        have := mul_lt_mul_of_pos_right hαc ht0; linarith
      have hu := hT₃ t ((le_max_left _ _).trans ht) x hxc
      rw [sol_eq₁ hsol (t, x) ⟨ht0, trivial⟩]
      simp only
      have g0 := hmem 0 t ht0.le x
      have g1 := hmem 1 t ht0.le x
      have h4 : k - u 1 t x ≤ 1 - a₂₁ * u 0 t x - u 1 t x - a₂₃ * u 2 t x := by
        have := mul_le_mul_of_nonneg_left g0.2 ha₂₁.le
        have := mul_le_mul_of_nonneg_left hu ha₂₃.le
        have : a₂₃ * ((1 - a₂₁) / (2 * a₂₃)) = (1 - a₂₁) / 2 := by field_simp
        rw [hk]; linarith
      have := mul_le_mul_of_nonneg_left h4 g1.1
      linarith)
  have hgood0 : GoodLower (u 1) (k / 2) α β := fun α' β' hα' hβ' => by
    obtain ⟨T, hT⟩ := hW3 α' β' hα' hβ' (k / 2) (by positivity)
    exact ⟨T, fun t ht x h1' h2' => by linarith [hT t ht x h1' h2']⟩
  -- upper bounds of `u₁`
  have hU : ∀ m ε', 0 < ε' → GoodLower (u 1) m α β →
      GoodUpper1 (u 0) (max (1 - a₁₂ * m) 0 + ε') α β := fun m ε' hε' hg =>
    upper_of_good (D := d₁) (ρ := r₁) (a := a₁₂) hd₁ hr₁ ha₁₂.le hε' (hC 0) (hcont 0) (hmem 0)
      (fun p hp => by
        rw [sol_eq₀ hsol p hp]
        have h0 := hmem 0 p.1 (le_of_lt hp.1) p.2
        have h2 := hmem 2 p.1 (le_of_lt hp.1) p.2
        have h3 : 0 ≤ r₁ * u 0 p.1 p.2 := mul_nonneg hr₁.le h0.1
        have := mul_nonneg ha₁₃.le h2.1
        exact mul_le_mul_of_nonneg_left (by linarith) h3) hg
  -- the iteration
  have hstep : ∀ m, 0 ≤ m → m ≤ 1 → GoodLower (u 1) m α β → ∀ ε' > (0 : ℝ),
      GoodLower (u 1) (1 - a₂₁ * (1 - m) - ε') α β := by
    intro m hm0 hm1 hg ε' hε'
    have hl := lower_of_good2 (D := 1) (ρ := 1) (a₁ := a₂₁) (a₂ := a₂₃) (m₀ := k / 2)
      (ε := ε' / 4) one_pos one_pos ha₂₁.le ha₂₃.le (by positivity) (by positivity) (hC 1)
      (hcont 1) (hmem 1) (fun p hp => le_of_eq (by rw [sol_eq₁ hsol p hp]; ring)) hgood0
      (hU m (ε' / 4) (by positivity) hg) (hu3 (ε' / (4 * a₂₃)) (by positivity))
    refine hl.mono ?_
    have e1 : max (1 - a₁₂ * m) 0 ≤ 1 - m := max_le (by nlinarith) (by linarith)
    have e2 : a₂₃ * (ε' / (4 * a₂₃)) = ε' / 4 := by field_simp
    have e3 := mul_le_mul_of_nonneg_left e1 ha₂₁.le
    have e4 : a₂₁ * (ε' / 4) ≤ ε' / 4 := by nlinarith
    have e5 : a₂₁ * (max (1 - a₁₂ * m) 0 + ε' / 4) =
        a₂₁ * max (1 - a₁₂ * m) 0 + a₂₁ * (ε' / 4) := by ring
    have e6 : a₂₁ * (1 - m) = a₂₁ * (1 - m) := rfl
    linarith
  have hall := goodLower_all (s := a₂₁) (m₀ := min (k / 2) 1) ha₂₁.le ha₂₁₁ (min_le_right _ _)
    (fun t ht x => (hmem 1 t ht x).1) (hgood0.mono (min_le_left _ _)) hstep
  -- conclusion
  set m := max (1 - η / 3) (1 / a₁₂) with hm
  have hm1 : m < 1 := max_lt (by linarith) ((div_lt_one (by linarith)).2 ha₁₂₁)
  have hgm := hall m hm1
  have hma : 1 ≤ a₁₂ * m := by
    have : 1 / a₁₂ ≤ m := le_max_right _ _
    rw [div_le_iff₀ (by linarith)] at this; linarith
  have hup := hU m (η / 3) (by positivity) hgm
  rw [max_eq_right (by linarith : 1 - a₁₂ * m ≤ 0), zero_add] at hup
  obtain ⟨Ta, hTa⟩ := hgm c₀ (ŝ - ε) (by linarith) (by linarith)
  obtain ⟨Tb, hTb⟩ := hup c₀ (ŝ - ε) (by linarith) (by linarith)
  refine eventually_atTop.2 ⟨max (max Ta Tb) 0, fun t ht x hx1 hx2 => ?_⟩
  have hta : Ta ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have htb : Tb ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
  have hu2 := hTa t hta x hx1.le hx2.le
  have hu1 := hTb t htb x hx1.le hx2.le
  have g0 := hmem 0 t ht0 x
  have g1 := hmem 1 t ht0 x
  have hm' : 1 - η / 3 ≤ m := le_max_left _ _
  rw [abs_of_nonneg g0.1, abs_of_nonpos (by linarith [g1.2])]
  linarith

/-- **Reduction of Theorem 1.2** to the middle zone of (1.8): the conclusion follows from
`(u₁, u₂) → (1, 0)` on `(ŝ_nlp + ε)t < x < (c₁ − ε)t`. -/
theorem thm1_2_of_mid (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃)
    (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃) (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (hdr₁ : 1 < d₁ * r₁) (ha₂₁₁ : a₂₁ < 1) (ha₁₂₁ : 1 < a₁₂)
    (hlam : 0 < lam) (hH : SatisfiesH lam u₀)
    (hσ : sigma3 d₃ r₃ lam < sHatNlp a₂₁ (2 * Real.sqrt (d₁ * r₁)))
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hmid : ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x,
      (sHatNlp a₂₁ (2 * Real.sqrt (d₁ * r₁)) + ε) * t < x →
      x < (2 * Real.sqrt (d₁ * r₁) - ε) * t → |u 0 t x - 1| + |u 1 t x| ≤ η) :
    (∀ c > sigma3 d₃ r₃ lam, ∃ c' ∈ upperSpeedSet (u 2), c' < c) ∧
      SatisfiesHc1c2 d₃ r₃ (2 * Real.sqrt (d₁ * r₁)) (sHatNlp a₂₁ (2 * Real.sqrt (d₁ * r₁))) lam
        u₀ u :=
  thm1_2_of_zones hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hdr₁ ha₂₁₁ hlam hH hσ hsol hmid
    (thm1_2_back hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hdr₁ ha₂₁₁ ha₁₂₁ hlam hH hσ hsol)

end LiuLiuLam.Internal.ThmB

end
