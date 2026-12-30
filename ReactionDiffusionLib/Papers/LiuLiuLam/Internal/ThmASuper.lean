/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmACLower
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.RateSuper

/-!
# Theorem A of part III: the lower rate of `u₃` is a super-solution

Internal lemmas for Q. Liu, S. Liu, K.-Y. Lam III (arXiv:1910.04217v2), proofs of
Propositions 3.13 (Step 2) and 3.16: the lower rate `w_{3,*}(1, ·)` of `u₃` is a viscosity
super-solution of `min{ρ − sρ' + d₃|ρ'|² + R, ρ} = 0` on an open set `Ω`, whenever near every ray
`s₀ ∈ Ω` the growth rate `r₃(1 − a₃₁u₁ − a₃₂u₂)` of `u₃` is eventually at most `R*(s₀) + η`
(`u3_isSpeedSuper_of`). In particular, on `(c', c₂)` with `c' > c̄₃` (where `u₂ → 1` by
`(H_{c₁,c₂,λ})`) with the constant `r₃(1 − a₃₂)` (`u3_isSpeedSuper_mid`), and on `(0, ∞)` with the
constant `r₃` (`u3_isSpeedSuper_r₃`).
-/

public section

namespace LiuLiuLam.Internal.ThmAMu

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Spreading LiuLiuLam.III
  LiuLiuLam.Internal LiuLiuLam.Internal.Rate LiuLiuLam.Internal.ThmB LiuLiuLam.Internal.ThmAC
open scoped ENNReal

variable {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ c₁ c₂ : ℝ} {lam : ℝ≥0∞}
  {u₀ : Fin 3 → ℝ → ℝ} {u : Fin 3 → ℝ → ℝ → ℝ}

/-- **The lower rate of `u₃` is a super-solution** wherever the growth rate of `u₃` is controlled
near every ray. -/
theorem u3_isSpeedSuper_of (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃)
    (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃) (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u) {Ω : Set ℝ} (hΩ : IsOpen Ω) {R : ℝ → ℝ}
    (hgr : ∀ s₀ ∈ Ω, ∀ η > (0 : ℝ), ∃ T r : ℝ, 0 < r ∧ ∀ t, T ≤ t → ∀ x,
      |x - s₀ * t| < r * t → r₃ * (1 - a₃₁ * u 0 t x - a₃₂ * u 1 t x) ≤ limsup R (𝓝 s₀) + η) :
    IsSpeedSuper d₃ R Ω (lowerRate (u 2)) := by
  obtain ⟨hmem, hpos⟩ := u3_basic hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hsol hH
  have h1 : ∀ t, 0 < t → ∀ x, u 2 t x ≤ 1 := fun t ht x => (hmem 2 t ht.le x).2
  have hC : HasC21d (u 2) (Ioi 0 ×ˢ univ) := lvn_hasC21 hsol 2
  have hcont : ContinuousOn (Function.uncurry (u 2)) (Ici 0 ×ˢ univ) := (hsol 2).1
  have hfin := rateFin_of_linear (D := d₃) (K := r₃ * (a₃₁ + a₃₂ + 1)) hd₃ (by positivity) hC
    hcont hpos h1 (u3_linear hr₃ ha₃₁ ha₃₂ hmem hsol) Ω
  refine isSpeedSuper_lowerRate hd₃ hΩ hC hcont hpos h1 hfin ?_
  intro s₀ hs₀ η hη
  obtain ⟨T, r, hr, hT⟩ := hgr s₀ hs₀ η hη
  refine ⟨max T 1, r, hr, fun t ht x hx => ?_⟩
  have ht0 : 0 < t := by linarith [le_max_right T 1]
  have e := sol_eq₂ hsol (t, x) ⟨ht0, trivial⟩
  simp only at e
  rw [e]
  have hg := hT t ((le_max_left _ _).trans ht) x hx
  have g2 := hmem 2 t ht0.le x
  have h4 : r₃ * (1 - a₃₁ * u 0 t x - a₃₂ * u 1 t x) - r₃ * u 2 t x ≤
      limsup R (𝓝 s₀) + η := by nlinarith
  have := mul_le_mul_of_nonneg_left h4 g2.1
  nlinarith

/-- **Behind the `u₂`-front**: for `c' > c̄₃` (some element of the upper speed set of `u₃` lies
below `c'`), the lower rate of `u₃` is a super-solution on `(c', c₂)` with the constant
`r₃(1 − a₃₂)`. -/
theorem u3_isSpeedSuper_mid (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃)
    (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃) (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u) {c' : ℝ}
    (hc' : ∃ c'' ∈ upperSpeedSet (u 2), c'' < c') :
    IsSpeedSuper d₃ (fun _ => r₃ * (1 - a₃₂)) (Ioo c' c₂) (lowerRate (u 2)) := by
  obtain ⟨hmem, -⟩ := u3_basic hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hsol hH
  have h5 := hH.2.2.2.2.1
  refine u3_isSpeedSuper_of hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hsol hH isOpen_Ioo
    fun s₀ hs₀ η hη => ?_
  rw [limsup_const]
  set ε := (c₂ - s₀) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith [hs₀.2]
  obtain ⟨T, hT⟩ := eventually_atTop.1 (h5 c' hc' ε hε0 (η / (r₃ * a₃₂)) (by positivity))
  refine ⟨max T 1, min (s₀ - c') ε, lt_min (by linarith [hs₀.1]) hε0, fun t ht x hx => ?_⟩
  have ht0 : 0 < t := by linarith [le_max_right T 1]
  have hx1 := (abs_lt.1 hx).1
  have hx2 := (abs_lt.1 hx).2
  have hm1 : min (s₀ - c') ε * t ≤ (s₀ - c') * t :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) ht0.le
  have hm2 : min (s₀ - c') ε * t ≤ ε * t :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) ht0.le
  have hb := hT t ((le_max_left _ _).trans ht) x (by nlinarith)
    (by rw [hε] at hm2 ⊢; nlinarith)
  have g0 := hmem 0 t ht0.le x
  rw [abs_of_nonneg g0.1] at hb
  have hu : 1 - η / (r₃ * a₃₂) ≤ u 1 t x := by
    have := neg_abs_le (u 1 t x - 1); linarith
  have e : r₃ * a₃₂ * (η / (r₃ * a₃₂)) = η := by field_simp
  have := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ r₃ * a₃₂)
  have := mul_nonneg (mul_nonneg hr₃.le ha₃₁.le) g0.1
  nlinarith

/-- **Everywhere**: the lower rate of `u₃` is a super-solution on `(0, ∞)` with the constant
`r₃`. -/
theorem u3_isSpeedSuper_r₃ (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃)
    (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃) (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u) :
    IsSpeedSuper d₃ (fun _ => r₃) (Ioi 0) (lowerRate (u 2)) := by
  obtain ⟨hmem, -⟩ := u3_basic hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hsol hH
  refine u3_isSpeedSuper_of hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hsol hH isOpen_Ioi
    fun s₀ _ η hη => ⟨1, 1, one_pos, fun t ht x _ => ?_⟩
  rw [limsup_const]
  have g0 := hmem 0 t (by linarith) x
  have g1 := hmem 1 t (by linarith) x
  have := mul_nonneg (mul_nonneg hr₃.le ha₃₁.le) g0.1
  have := mul_nonneg (mul_nonneg hr₃.le ha₃₂.le) g1.1
  nlinarith

/-- **Every speed above `σ₃(λ)` is in the upper speed set of `u₃`** (exponential barrier ahead
of the front). -/
theorem mem_upperSpeedSet_of_sigma3_lt (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁)
    (hr₃ : 0 < r₃) (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃) (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃)
    (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂) (hlam : 0 < lam)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u) {c : ℝ} (hc0 : 0 < c)
    (hc : sigma3 d₃ r₃ lam < c) : c ∈ upperSpeedSet (u 2) := by
  obtain ⟨hmem, -⟩ := u3_basic hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hsol hH
  have hHl := hH.2.1
  obtain ⟨μ₃, hμ₃, C₃, hC₃, hgC₃, hspeed⟩ := exists_rate hd₃ hr₃ hlam
    (fun x => (hHl.1 2).2 x |>.2) hHl.2.2
  have hb3 := exp_ahead (w := u 2) hd₃ hr₃ hμ₃ hC₃ (lvn_hasC21 hsol 2) (hsol 2).1 (hmem 2)
    (fun p hp => by
      rw [sol_eq₂ hsol p hp]
      have h0 := hmem 0 p.1 (le_of_lt hp.1) p.2
      have h1 := hmem 1 p.1 (le_of_lt hp.1) p.2
      have h2 := hmem 2 p.1 (le_of_lt hp.1) p.2
      have := mul_nonneg ha₃₁.le h0.1
      have := mul_nonneg ha₃₂.le h1.1
      exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hr₃.le h2.1))
    (fun x => by rw [(hsol 2).2.2.2.1 x]; exact hgC₃ x)
  rw [hspeed] at hb3
  exact ⟨hc0, fun η hη => eventually_le_of_exp hμ₃ hC₃ hc hη hb3⟩

end LiuLiuLam.Internal.ThmAMu

end
