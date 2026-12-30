/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmAInterface

/-!
# The lower rate of `u₃` is a super-solution with `𝓡` behind the front of `u₃`

Internal lemma for Q. Liu, S. Liu, K.-Y. Lam III (arXiv:1910.04217v2), proof of Proposition 3.16:
if every speed above `S` is above an element of the upper speed set of `u₃`, then
`w_{3,*}(1, ·) = lowerRate (u 2)` is a viscosity super-solution of
`min{ρ − sρ' + d₃|ρ'|² + 𝓡(s), ρ} = 0` on `(S, ∞)` (`u3_isSpeedSuper_calR`). On `(S, c₂)`,
`u₂ → 1`; on `(c₂, c₁)`, `u₁ → 1` (both from `(H_{c₁,c₂,λ})`); at the ray `x = c₂t`,
Proposition A.4 (`interface_lower`) bounds the growth rate of `u₃` by `r₃(1 − a₃₁)`.
-/

public section

namespace LiuLiuLam.Internal.ThmAMu

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Spreading
  ReactionDiffusionLib.Competition LiuLiuLam.III LiuLiuLam.Internal LiuLiuLam.Internal.Rate
  LiuLiuLam.Internal.ThmB LiuLiuLam.Internal.ThmAC
open scoped ENNReal

variable {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ c₁ c₂ : ℝ} {lam : ℝ≥0∞}
  {u₀ : Fin 3 → ℝ → ℝ} {u : Fin 3 → ℝ → ℝ → ℝ}

/-- Growth rate near a ray `s₀ ∈ (S, c₂)`. -/
theorem growth_lt (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂)
    (hmem : ∀ i, ∀ t, 0 ≤ t → ∀ x, 0 ≤ u i t x ∧ u i t x ≤ 1)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u) {S s₀ : ℝ}
    (hup : ∀ c > S, ∃ c' ∈ upperSpeedSet (u 2), c' < c) (hs₀ : S < s₀) (hs₀c : s₀ < c₂)
    (η : ℝ) (hη : 0 < η) :
    ∃ T r : ℝ, 0 < r ∧ ∀ t, T ≤ t → ∀ x, |x - s₀ * t| < r * t →
      r₃ * (1 - a₃₁ * u 0 t x - a₃₂ * u 1 t x) ≤ limsup (calR r₃ a₃₁ a₃₂ c₁ c₂) (𝓝 s₀) + η := by
  have hlim : limsup (calR r₃ a₃₁ a₃₂ c₁ c₂) (𝓝 s₀) = r₃ * (1 - a₃₂) :=
    (calR_envelopes_of_eventually ((eventually_lt_nhds hs₀c).mono fun s hs =>
      calR_eq_of_lt hs)).1
  rw [hlim]
  obtain ⟨c', hc', hlt⟩ := hup ((S + s₀) / 2) (by linarith)
  set ε := (c₂ - s₀) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hH.2.2.2.2.1 ((S + s₀) / 2) ⟨c', hc', hlt⟩ ε hε0
    (η / (r₃ * a₃₂)) (by positivity))
  set r := min (s₀ - (S + s₀) / 2) ε with hr
  have hr0 : 0 < r := lt_min (by linarith) hε0
  refine ⟨max T 1, r, hr0, fun t ht x hx => ?_⟩
  have ht0 : 0 < t := by linarith [le_max_right T 1]
  have hx1 := (abs_lt.1 hx).1
  have hx2 := (abs_lt.1 hx).2
  have hm1 : r * t ≤ (s₀ - (S + s₀) / 2) * t :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) ht0.le
  have hm2 : r * t ≤ ε * t := mul_le_mul_of_nonneg_right (min_le_right _ _) ht0.le
  have hb := hT t ((le_max_left _ _).trans ht) x (by linarith) (by rw [hε] at hm2 ⊢; linarith)
  have g0 := hmem 0 t ht0.le x
  rw [abs_of_nonneg g0.1] at hb
  have hu : 1 - η / (r₃ * a₃₂) ≤ u 1 t x := by
    have := neg_abs_le (u 1 t x - 1); linarith
  have e : r₃ * a₃₂ * (η / (r₃ * a₃₂)) = η := by field_simp
  have h1 := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ r₃ * a₃₂)
  have h2 := mul_nonneg (mul_nonneg hr₃.le ha₃₁.le) g0.1
  have e2 : r₃ * (1 - a₃₁ * u 0 t x - a₃₂ * u 1 t x) =
      r₃ - r₃ * a₃₁ * u 0 t x - r₃ * a₃₂ * u 1 t x := by ring
  have e3 : r₃ * a₃₂ * (1 - η / (r₃ * a₃₂)) = r₃ * a₃₂ - η := by rw [mul_sub, e]; ring
  rw [e2]
  linarith

/-- Growth rate near the ray `x = c₂t` (Proposition A.4). -/
theorem growth_c₂ (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃)
    (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃) (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (ha₂₁₁ : a₂₁ < 1) (ha₁₂₁ : 1 < a₁₂)
    (ha₃₁₂ : a₃₁ * a₁₂ ≤ a₃₂) (hc₂ : 0 < c₂) (hlam : 0 < lam)
    (hsol : IsSolution 1 d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u) (η : ℝ) (hη : 0 < η) :
    ∃ T r : ℝ, 0 < r ∧ ∀ t, T ≤ t → ∀ x, |x - c₂ * t| < r * t →
      r₃ * (1 - a₃₁ * u 0 t x - a₃₂ * u 1 t x) ≤ limsup (calR r₃ a₃₁ a₃₂ c₁ c₂) (𝓝 c₂) + η := by
  have hc := hH.1.1
  have hfreq : ∃ᶠ s in 𝓝 c₂, calR r₃ a₃₁ a₃₂ c₁ c₂ s = r₃ * (1 - a₃₁) := by
    have hev : ∀ᶠ s in 𝓝[>] c₂, calR r₃ a₃₁ a₃₂ c₁ c₂ s = r₃ * (1 - a₃₁) := by
      filter_upwards [Ioo_mem_nhdsGT hc] with s hs
      exact calR_eq_of_mem hs.1 hs.2.le
    exact hev.frequently.filter_mono nhdsWithin_le_nhds
  have hlim := (calR_envelopes_of_frequently hr₃ ha₃₁ ha₃₂ hfreq).1
  obtain ⟨η', hη', T, hT⟩ := interface_lower hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ ha₂₁₁
    ha₁₂₁ ha₃₁₂ hc₂ hlam hsol hH (η / r₃) (by positivity)
  refine ⟨max T 0, η', hη', fun t ht x hx => ?_⟩
  have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
  have hx1 := (abs_lt.1 hx).1
  have hx2 := (abs_lt.1 hx).2
  have h := hT t ((le_max_left _ _).trans ht) x (by linarith) (by linarith)
  have e : r₃ * (η / r₃) = η := by field_simp
  have h1 := mul_le_mul_of_nonneg_left h hr₃.le
  have e2 : r₃ * (1 - a₃₁ * u 0 t x - a₃₂ * u 1 t x) =
      r₃ - r₃ * (a₃₁ * u 0 t x + a₃₂ * u 1 t x) := by ring
  have e3 : r₃ * (a₃₁ - η / r₃) = r₃ * a₃₁ - η := by rw [mul_sub, e]
  rw [e2]
  have : r₃ * (1 - a₃₁) = r₃ - r₃ * a₃₁ := by ring
  linarith

/-- Growth rate near a ray `s₀ ∈ (c₂, c₁)`. -/
theorem growth_mid (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂)
    (hmem : ∀ i, ∀ t, 0 ≤ t → ∀ x, 0 ≤ u i t x ∧ u i t x ≤ 1)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u) {s₀ : ℝ} (hs₀ : c₂ < s₀) (hs₀c : s₀ < c₁)
    (η : ℝ) (hη : 0 < η) :
    ∃ T r : ℝ, 0 < r ∧ ∀ t, T ≤ t → ∀ x, |x - s₀ * t| < r * t →
      r₃ * (1 - a₃₁ * u 0 t x - a₃₂ * u 1 t x) ≤ limsup (calR r₃ a₃₁ a₃₂ c₁ c₂) (𝓝 s₀) + η := by
  have hlim : limsup (calR r₃ a₃₁ a₃₂ c₁ c₂) (𝓝 s₀) = r₃ * (1 - a₃₁) :=
    (calR_envelopes_of_eventually (Filter.mem_of_superset (Ioo_mem_nhds hs₀ hs₀c)
      fun s hs => calR_eq_of_mem hs.1 hs.2.le)).1
  rw [hlim]
  set ε := min (s₀ - c₂) (c₁ - s₀) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; have := lt_min (sub_pos.2 hs₀) (sub_pos.2 hs₀c); linarith
  have hε1 : ε ≤ (s₀ - c₂) / 2 := by
    rw [hε]; have := min_le_left (s₀ - c₂) (c₁ - s₀); linarith
  have hε2 : ε ≤ (c₁ - s₀) / 2 := by
    rw [hε]; have := min_le_right (s₀ - c₂) (c₁ - s₀); linarith
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hH.2.2.2.1 ε hε0 (η / (r₃ * a₃₁)) (by positivity))
  refine ⟨max T 1, ε, hε0, fun t ht x hx => ?_⟩
  have ht0 : 0 < t := by linarith [le_max_right T 1]
  have hx1 := (abs_lt.1 hx).1
  have hx2 := (abs_lt.1 hx).2
  have hε1t := mul_le_mul_of_nonneg_right hε1 ht0.le
  have hε2t := mul_le_mul_of_nonneg_right hε2 ht0.le
  have hb := hT t ((le_max_left _ _).trans ht) x (by linarith) (by linarith)
  have g1 := hmem 1 t ht0.le x
  rw [abs_of_nonneg g1.1] at hb
  have hu : 1 - η / (r₃ * a₃₁) ≤ u 0 t x := by
    have := neg_abs_le (u 0 t x - 1); linarith
  have e : r₃ * a₃₁ * (η / (r₃ * a₃₁)) = η := by field_simp
  have h1 := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ r₃ * a₃₁)
  have h2 := mul_nonneg (mul_nonneg hr₃.le ha₃₂.le) g1.1
  have e2 : r₃ * (1 - a₃₁ * u 0 t x - a₃₂ * u 1 t x) =
      r₃ - r₃ * a₃₁ * u 0 t x - r₃ * a₃₂ * u 1 t x := by ring
  have e3 : r₃ * a₃₁ * (1 - η / (r₃ * a₃₁)) = r₃ * a₃₁ - η := by rw [mul_sub, e]; ring
  rw [e2]
  linarith

/-- Growth rate near a ray `s₀ ≥ c₁`. -/
theorem growth_ge (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂) (hc : c₂ < c₁)
    (hmem : ∀ i, ∀ t, 0 ≤ t → ∀ x, 0 ≤ u i t x ∧ u i t x ≤ 1) {s₀ : ℝ} (hs₀ : c₁ ≤ s₀)
    (η : ℝ) (hη : 0 < η) :
    ∃ T r : ℝ, 0 < r ∧ ∀ t, T ≤ t → ∀ x, |x - s₀ * t| < r * t →
      r₃ * (1 - a₃₁ * u 0 t x - a₃₂ * u 1 t x) ≤ limsup (calR r₃ a₃₁ a₃₂ c₁ c₂) (𝓝 s₀) + η := by
  have hfreq : ∃ᶠ s in 𝓝 s₀, calR r₃ a₃₁ a₃₂ c₁ c₂ s = r₃ := by
    have hev : ∀ᶠ s in 𝓝[>] s₀, calR r₃ a₃₁ a₃₂ c₁ c₂ s = r₃ := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact calR_eq_of_gt hc (lt_of_le_of_lt hs₀ hs)
    exact hev.frequently.filter_mono nhdsWithin_le_nhds
  have hlim := (calR_envelopes_of_frequently hr₃ ha₃₁ ha₃₂ hfreq).1
  refine ⟨1, 1, one_pos, fun t ht x _ => ?_⟩
  have g0 := hmem 0 t (by linarith) x
  have g1 := hmem 1 t (by linarith) x
  have h1 := mul_nonneg (mul_nonneg hr₃.le ha₃₁.le) g0.1
  have h2 := mul_nonneg (mul_nonneg hr₃.le ha₃₂.le) g1.1
  have e2 : r₃ * (1 - a₃₁ * u 0 t x - a₃₂ * u 1 t x) =
      r₃ - r₃ * a₃₁ * u 0 t x - r₃ * a₃₂ * u 1 t x := by ring
  rw [e2]
  linarith

/-- **The lower rate of `u₃` is a super-solution with `𝓡` on `(S, ∞)`** when every speed above
`S` is above an element of the upper speed set of `u₃` (`d₁ = 1`, `a₃₁a₁₂ ≤ a₃₂`). -/
theorem u3_isSpeedSuper_calR (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃)
    (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃) (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (ha₂₁₁ : a₂₁ < 1) (ha₁₂₁ : 1 < a₁₂)
    (ha₃₁₂ : a₃₁ * a₁₂ ≤ a₃₂) (hc₂ : 0 < c₂) (hlam : 0 < lam)
    (hsol : IsSolution 1 d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u) {S : ℝ}
    (hup : ∀ c > S, ∃ c' ∈ upperSpeedSet (u 2), c' < c) :
    IsSpeedSuper d₃ (calR r₃ a₃₁ a₃₂ c₁ c₂) (Ioi S) (lowerRate (u 2)) := by
  obtain ⟨hmem, -⟩ := u3_basic one_pos hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hsol hH
  refine u3_isSpeedSuper_of one_pos hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hsol hH isOpen_Ioi
    (fun s₀ hs₀ η hη => ?_)
  rcases lt_trichotomy s₀ c₂ with h | h | h
  · exact growth_lt hr₃ ha₃₁ ha₃₂ hmem hH hup hs₀ h η hη
  · subst h
    exact growth_c₂ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ ha₂₁₁ ha₁₂₁ ha₃₁₂ hc₂ hlam hsol hH
      η hη
  · rcases lt_or_ge s₀ c₁ with h' | h'
    · exact growth_mid hr₃ ha₃₁ ha₃₂ hmem hH h h' η hη
    · exact growth_ge hr₃ ha₃₁ ha₃₂ hH.1.1 hmem h' η hη

end LiuLiuLam.Internal.ThmAMu

end
