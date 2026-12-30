/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmALeft
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmAInterfaceTools

/-!
# Proposition A.4 of part III: the competition felt by `u₃` at the interface `x = c₂t`

Internal lemma for Q. Liu, S. Liu, K.-Y. Lam III (arXiv:1910.04217v2), Proposition A.4: if
`d₁ = 1` and `a₃₁a₁₂ ≤ a₃₂` (hypotheses of Theorem A), then
`a₃₁u₁ + a₃₂u₂ ≥ min{a₃₁, a₃₂} − ε = a₃₁ − ε` eventually on a cone `(c₂ − η)t ≤ x ≤ (c₂ + η)t`
(`interface_lower`).

Route as in the paper: `v = a₃₁u₁ + a₃₂u₂` satisfies `v_t − v_xx ≥ (r₁u₁ + κu₂)(a₃₁ − ℓu₃ − v)`
(`interface_super`, with `κ = max{1, a₃₂a₂₁/a₃₁}`, `ℓ = a₃₁a₁₃ + a₃₂a₂₃`); `v` is bounded below
on the two edges of the cone (from `(H_{c₁,c₂,λ})`), hence on the cone (`strip_between`); then
comparison on parabolic boxes (`box_lower_lin`) instead of the limits of translates and the
Liouville argument.
-/

public section

namespace LiuLiuLam.Internal.ThmAMu

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Spreading
  ReactionDiffusionLib.Competition ReactionDiffusionLib.Comparison LiuLiuLam.III
  LiuLiuLam.Internal LiuLiuLam.Internal.ThmB LiuLiuLam.Internal.ThmAC
open scoped ENNReal

variable {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ c₁ c₂ : ℝ} {lam : ℝ≥0∞}
  {u₀ : Fin 3 → ℝ → ℝ} {u : Fin 3 → ℝ → ℝ → ℝ}

/-- `u₁, u₂ > 0` for `t > 0`. -/
theorem u_pos_of_ne (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃)
    (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃) (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u) (i : Fin 3) (hi : i ≠ 2) :
    ∀ t, 0 < t → ∀ x, 0 < u i t x := by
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
  exact lvn_pos hd hr hA hAii (fun i x => (hH.2.1.1 i).2 x) hsol i (hH.2.1.2.1 i hi).1

/-- The algebra of `interface_super`. -/
theorem interface_alg {r₁ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ κ ℓ x₁ x₂ x₃ : ℝ} (hr₁ : 0 < r₁)
    (hκ1 : 1 ≤ κ) (hκa : a₃₂ * a₂₁ ≤ κ * a₃₁) (hκb : κ * a₃₁ ≤ a₃₂) (ha₃₂ : 0 < a₃₂)
    (ha₃₁₂ : a₃₁ * a₁₂ ≤ a₃₂) (hℓ : ℓ = a₃₁ * a₁₃ + a₃₂ * a₂₃) (ha₁₃ : 0 ≤ a₁₃)
    (ha₂₃ : 0 ≤ a₂₃) (ha₃₁ : 0 ≤ a₃₁)
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃) :
    (r₁ * x₁ + κ * x₂) * (a₃₁ - ℓ * x₃ - (a₃₁ * x₁ + a₃₂ * x₂)) ≤
      a₃₁ * (r₁ * x₁ * (1 - x₁ - a₁₂ * x₂ - a₁₃ * x₃)) +
        a₃₂ * (1 * x₂ * (1 - a₂₁ * x₁ - x₂ - a₂₃ * x₃)) := by
  have key : a₃₁ * (r₁ * x₁ * (1 - x₁ - a₁₂ * x₂ - a₁₃ * x₃)) +
        a₃₂ * (1 * x₂ * (1 - a₂₁ * x₁ - x₂ - a₂₃ * x₃)) -
      (r₁ * x₁ + κ * x₂) * (a₃₁ - ℓ * x₃ - (a₃₁ * x₁ + a₃₂ * x₂)) =
      r₁ * (a₃₂ - a₃₁ * a₁₂) * (x₁ * x₂) + (κ * a₃₁ - a₃₂ * a₂₁) * (x₁ * x₂) +
        (a₃₂ - κ * a₃₁) * x₂ + (κ - 1) * a₃₂ * (x₂ * x₂) + r₁ * (a₃₂ * a₂₃) * (x₁ * x₃) +
        (κ * ℓ - a₃₂ * a₂₃) * (x₂ * x₃) := by
    rw [hℓ]; ring
  have hℓ0 : a₃₂ * a₂₃ ≤ κ * ℓ := by
    rw [hℓ]
    have : 0 ≤ a₃₁ * a₁₃ := mul_nonneg ha₃₁ ha₁₃
    have : 0 ≤ a₃₂ * a₂₃ := mul_nonneg ha₃₂.le ha₂₃
    nlinarith
  have h1 : 0 ≤ r₁ * (a₃₂ - a₃₁ * a₁₂) * (x₁ * x₂) :=
    mul_nonneg (mul_nonneg hr₁.le (by linarith)) (mul_nonneg hx₁ hx₂)
  have h2 : 0 ≤ (κ * a₃₁ - a₃₂ * a₂₁) * (x₁ * x₂) :=
    mul_nonneg (by linarith) (mul_nonneg hx₁ hx₂)
  have h3 : 0 ≤ (a₃₂ - κ * a₃₁) * x₂ := mul_nonneg (by linarith) hx₂
  have h4 : 0 ≤ (κ - 1) * a₃₂ * (x₂ * x₂) :=
    mul_nonneg (mul_nonneg (by linarith) ha₃₂.le) (mul_nonneg hx₂ hx₂)
  have h5 : 0 ≤ r₁ * (a₃₂ * a₂₃) * (x₁ * x₃) :=
    mul_nonneg (mul_nonneg hr₁.le (mul_nonneg ha₃₂.le ha₂₃)) (mul_nonneg hx₁ hx₃)
  have h6 : 0 ≤ (κ * ℓ - a₃₂ * a₂₃) * (x₂ * x₃) := mul_nonneg (by linarith) (mul_nonneg hx₂ hx₃)
  linarith


/-- The inequality for `v = a₃₁u₁ + a₃₂u₂` (with `d₁ = 1`). -/
theorem interface_super {κ ℓ : ℝ} (hr₁ : 0 < r₁) (ha₁₃ : 0 < a₁₃) (ha₂₃ : 0 < a₂₃)
    (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂) (hκ1 : 1 ≤ κ) (hκa : a₃₂ * a₂₁ ≤ κ * a₃₁)
    (hκb : κ * a₃₁ ≤ a₃₂) (ha₃₁₂ : a₃₁ * a₁₂ ≤ a₃₂) (hℓ : ℓ = a₃₁ * a₁₃ + a₃₂ * a₂₃)
    (hmem : ∀ i, ∀ t, 0 ≤ t → ∀ x, 0 ≤ u i t x ∧ u i t x ≤ 1)
    (hsol : IsSolution 1 d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u) :
    ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
      (r₁ * u 0 p.1 p.2 + κ * u 1 p.1 p.2) * ((a₃₁ - ℓ * u 2 p.1 p.2) -
        (a₃₁ * Function.uncurry (u 0) p + a₃₂ * Function.uncurry (u 1) p)) ≤
      (a₃₁ * deriv (fun s => u 0 s p.2) p.1 + a₃₂ * deriv (fun s => u 1 s p.2) p.1) -
        (a₃₁ * deriv (deriv (u 0 p.1)) p.2 + a₃₂ * deriv (deriv (u 1 p.1)) p.2) := by
  intro p hp
  have e0 := sol_eq₀ hsol p hp
  have e1 := sol_eq₁ hsol p hp
  have g0 := hmem 0 p.1 (le_of_lt hp.1) p.2
  have g1 := hmem 1 p.1 (le_of_lt hp.1) p.2
  have g2 := hmem 2 p.1 (le_of_lt hp.1) p.2
  have halg := interface_alg (a₁₂ := a₁₂) (a₁₃ := a₁₃) (a₂₁ := a₂₁) (a₂₃ := a₂₃) hr₁ hκ1 hκa
    hκb ha₃₂ ha₃₁₂ hℓ ha₁₃.le ha₂₃.le ha₃₁.le g0.1 g1.1 g2.1
  have e : (a₃₁ * deriv (fun s => u 0 s p.2) p.1 + a₃₂ * deriv (fun s => u 1 s p.2) p.1) -
      (a₃₁ * deriv (deriv (u 0 p.1)) p.2 + a₃₂ * deriv (deriv (u 1 p.1)) p.2) =
      a₃₁ * (deriv (fun s => u 0 s p.2) p.1 - 1 * deriv (deriv (u 0 p.1)) p.2) +
        a₃₂ * (deriv (fun s => u 1 s p.2) p.1 - 1 * deriv (deriv (u 1 p.1)) p.2) := by ring
  rw [e, e0, e1]
  exact halg

/-- The two edges of the cone around `x = c₂t`. -/
theorem interface_edges (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂) (ha₃₁₃₂ : a₃₁ ≤ a₃₂)
    (hmem : ∀ i, ∀ t, 0 ≤ t → ∀ x, 0 ≤ u i t x ∧ u i t x ≤ 1)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u) {c₀ η : ℝ}
    (hup : ∃ c' ∈ upperSpeedSet (u 2), c' < c₀) (hη : 0 < η) (hc₀ : c₀ < c₂ - η)
    (hc₁ : c₂ + 2 * η < c₁) :
    ∃ T : ℝ, ∀ t, T ≤ t →
      a₃₁ / 2 ≤ a₃₁ * Function.uncurry (u 0) (t, (c₂ - η) * t) +
        a₃₂ * Function.uncurry (u 1) (t, (c₂ - η) * t) ∧
      a₃₁ / 2 ≤ a₃₁ * Function.uncurry (u 0) (t, (c₂ + η) * t) +
        a₃₂ * Function.uncurry (u 1) (t, (c₂ + η) * t) := by
  obtain ⟨T₄, hT₄⟩ := eventually_atTop.1 (hH.2.2.2.1 (η / 2) (by positivity) (1 / 2)
    (by norm_num))
  obtain ⟨T₅, hT₅⟩ := eventually_atTop.1 (hH.2.2.2.2.1 c₀ hup (η / 2) (by positivity) (1 / 2)
    (by norm_num))
  refine ⟨max (max T₄ T₅) 1, fun t ht => ?_⟩
  have ht4 : T₄ ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have ht5 : T₅ ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ((le_max_right _ _).trans ht)
  simp only [Function.uncurry_apply_pair]
  constructor
  · have h1 := mul_pos (by linarith : (0 : ℝ) < c₂ - η - c₀) ht0
    have h2 := mul_pos (by linarith : (0 : ℝ) < η / 2) ht0
    have h := hT₅ t ht5 ((c₂ - η) * t) (by linarith) (by linarith)
    have g0 := hmem 0 t ht0.le ((c₂ - η) * t)
    rw [abs_of_nonneg g0.1] at h
    have h3 : 1 / 2 ≤ u 1 t ((c₂ - η) * t) := by
      have := neg_abs_le (u 1 t ((c₂ - η) * t) - 1); linarith
    have := mul_le_mul_of_nonneg_left h3 ha₃₂.le
    have := mul_nonneg ha₃₁.le g0.1
    linarith
  · have h1 := mul_pos (by linarith : (0 : ℝ) < η / 2) ht0
    have h2 := mul_pos (by linarith : (0 : ℝ) < c₁ - η / 2 - (c₂ + η)) ht0
    have h := hT₄ t ht4 ((c₂ + η) * t) (by linarith) (by linarith)
    have g1 := hmem 1 t ht0.le ((c₂ + η) * t)
    rw [abs_of_nonneg g1.1] at h
    have h3 : 1 / 2 ≤ u 0 t ((c₂ + η) * t) := by
      have := neg_abs_le (u 0 t ((c₂ + η) * t) - 1); linarith
    have := mul_le_mul_of_nonneg_left h3 ha₃₁.le
    have := mul_nonneg ha₃₂.le g1.1
    linarith

theorem mul_div_two_succ_le {ℓ m : ℝ} (hℓ : 0 ≤ ℓ) (hm : 0 ≤ m) :
    ℓ * (m / (2 * (ℓ + 1))) ≤ m / 2 := by
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- Constants of the interface argument. -/
theorem interface_consts (ha₂₁₁ : a₂₁ < 1) (ha₁₂₁ : 1 < a₁₂) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂)
    (ha₃₁₂ : a₃₁ * a₁₂ ≤ a₃₂) :
    a₃₁ ≤ a₃₂ ∧ 1 ≤ max 1 (a₃₂ * a₂₁ / a₃₁) ∧ a₃₂ * a₂₁ ≤ max 1 (a₃₂ * a₂₁ / a₃₁) * a₃₁ ∧
      max 1 (a₃₂ * a₂₁ / a₃₁) * a₃₁ ≤ a₃₂ := by
  have h13 : a₃₁ ≤ a₃₂ := by
    have := mul_le_mul_of_nonneg_left ha₁₂₁.le ha₃₁.le
    linarith
  refine ⟨h13, le_max_left _ _, ?_, ?_⟩
  · have := le_max_right 1 (a₃₂ * a₂₁ / a₃₁)
    rwa [div_le_iff₀ ha₃₁] at this
  · rcases le_total 1 (a₃₂ * a₂₁ / a₃₁) with h | h
    · rw [max_eq_right h, div_mul_cancel₀ _ ha₃₁.ne']
      exact mul_le_of_le_one_right ha₃₂.le ha₂₁₁.le
    · rw [max_eq_left h, one_mul]; exact h13

/-- **Positivity of `a₃₁u₁ + a₃₂u₂` on a cone around `x = c₂t`.** -/
theorem interface_pos (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃)
    (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃) (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (ha₂₁₁ : a₂₁ < 1) (ha₁₂₁ : 1 < a₁₂)
    (ha₃₁₂ : a₃₁ * a₁₂ ≤ a₃₂) (hc₂ : 0 < c₂) (hlam : 0 < lam)
    (hsol : IsSolution 1 d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u) :
    ∃ c₀ η, 0 < η ∧ (∃ c' ∈ upperSpeedSet (u 2), c' < c₀) ∧ c₀ < c₂ - η ∧
      ∃ δ' > (0 : ℝ), ∃ T : ℝ, ∀ t, T ≤ t → ∀ x, (c₂ - η) * t ≤ x → x ≤ (c₂ + η) * t →
        δ' ≤ a₃₁ * u 0 t x + a₃₂ * u 1 t x := by
  obtain ⟨hmem, -⟩ := u3_basic one_pos hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hsol hH
  have hpos0 := u_pos_of_ne one_pos hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hsol hH 0
    (by decide)
  have hpos1 := u_pos_of_ne one_pos hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hsol hH 1
    (by decide)
  obtain ⟨h13, hκ1, hκa, hκb⟩ := interface_consts ha₂₁₁ ha₁₂₁ ha₃₁ ha₃₂ ha₃₁₂
  set κ := max 1 (a₃₂ * a₂₁ / a₃₁) with hκ
  set ℓ := a₃₁ * a₁₃ + a₃₂ * a₂₃ with hℓ
  have hℓ0 : 0 ≤ ℓ := by positivity
  -- speeds
  have hσ := hH.1.2
  have hc := hH.1.1
  set q := max (sigma3 d₃ r₃ lam) 0 with hq
  have hqc : q < c₂ := max_lt hσ hc₂
  set g₀ := min (c₂ - q) (c₁ - c₂) with hg₀
  have hg₀0 : 0 < g₀ := lt_min (by linarith) (by linarith)
  have hg₀1 : g₀ ≤ c₂ - q := min_le_left _ _
  have hg₀2 : g₀ ≤ c₁ - c₂ := min_le_right _ _
  have hq0 : 0 ≤ q := le_max_right _ _
  have hqσ : sigma3 d₃ r₃ lam ≤ q := le_max_left _ _
  have hsmem : q + g₀ / 8 ∈ upperSpeedSet (u 2) :=
    mem_upperSpeedSet_of_sigma3_lt one_pos hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hlam hsol
      hH (by positivity) (by linarith)
  have hup : ∃ c' ∈ upperSpeedSet (u 2), c' < q + g₀ / 4 := ⟨_, hsmem, by linarith⟩
  refine ⟨q + g₀ / 4, g₀ / 8, by positivity, hup, by linarith, ?_⟩
  obtain ⟨Te, hTe⟩ := interface_edges (η := g₀ / 8) ha₃₁ ha₃₂ h13 hmem hH hup (by positivity)
    (by linarith) (by linarith)
  -- smallness of `u₃`
  set ζ := a₃₁ / (2 * (ℓ + 1)) with hζ
  have hζ0 : 0 < ζ := by positivity
  have hℓζ : ℓ * ζ ≤ a₃₁ / 2 := mul_div_two_succ_le hℓ0 ha₃₁.le
  obtain ⟨T₆, hT₆⟩ := eventually_atTop.1 (hH.2.2.2.2.2 (q + g₀ / 4) hup ζ hζ0)
  have hC0 := lvn_hasC21 hsol 0
  have hC1 := lvn_hasC21 hsol 1
  obtain ⟨δ', hδ', T₇, hT₇⟩ := strip_between (α := c₂ - g₀ / 8) (β := c₂ + g₀ / 8)
    (δ := a₃₁ / 2) (δ₁ := a₃₁ / 2) (T₂ := max T₆ 1) (A := r₁ + κ) (M := a₃₁ + a₃₂)
    (a := fun p => r₁ * u 0 p.1 p.2 + κ * u 1 p.1 p.2)
    (g := fun p => a₃₁ - ℓ * u 2 p.1 p.2) (by linarith) (by positivity) (by positivity)
    (hasC21_lincomb hC0 hC1 a₃₁ a₃₂) (((hsol 0).1.const_smul a₃₁).add ((hsol 1).1.const_smul a₃₂))
    (fun p hp => by
      have g0 := hmem 0 p.1 hp p.2
      have g1 := hmem 1 p.1 hp p.2
      simp only [Function.uncurry]
      have := mul_le_of_le_one_right ha₃₁.le g0.2
      have := mul_le_of_le_one_right ha₃₂.le g1.2
      have := mul_nonneg ha₃₁.le g0.1
      have := mul_nonneg ha₃₂.le g1.1
      rw [abs_of_nonneg (by linarith)]
      linarith)
    (fun p hp => by
      have := hpos0 p.1 hp p.2
      have := hpos1 p.1 hp p.2
      simp only [Function.uncurry]
      positivity)
    (fun p hp => by
      have g0 := hmem 0 p.1 hp.le p.2
      have g1 := hmem 1 p.1 hp.le p.2
      have := mul_nonneg hr₁.le g0.1
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ κ) g1.1
      have := mul_le_of_le_one_right hr₁.le g0.2
      have := mul_le_of_le_one_right (by linarith : (0 : ℝ) ≤ κ) g1.2
      exact ⟨by linarith, by linarith⟩)
    (fun t ht x hx1 _ => by
      have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
      have h1 := mul_pos (by linarith : (0 : ℝ) < c₂ - g₀ / 8 - (q + g₀ / 4)) (by linarith : 0 < t)
      have := hT₆ t ((le_max_left _ _).trans ht) x (by linarith)
      have h2 := hmem 2 t (by linarith) x
      rw [abs_of_nonneg h2.1] at this
      have := mul_le_mul_of_nonneg_left this hℓ0
      linarith)
    (interface_super hr₁ ha₁₃ ha₂₃ ha₃₁ ha₃₂ hκ1 hκa hκb ha₃₁₂ hℓ hmem hsol) hTe
  exact ⟨δ', hδ', T₇, fun t ht x hx1 hx2 => hT₇ t ht x hx1 hx2⟩

/-- **Proposition A.4**: `a₃₁u₁ + a₃₂u₂ ≥ a₃₁ − ε` near the ray `x = c₂t`. -/
theorem interface_lower (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃)
    (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃) (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (ha₂₁₁ : a₂₁ < 1) (ha₁₂₁ : 1 < a₁₂)
    (ha₃₁₂ : a₃₁ * a₁₂ ≤ a₃₂) (hc₂ : 0 < c₂) (hlam : 0 < lam)
    (hsol : IsSolution 1 d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u) :
    ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ T : ℝ, ∀ t, T ≤ t → ∀ x, (c₂ - η) * t ≤ x →
      x ≤ (c₂ + η) * t → a₃₁ - ε ≤ a₃₁ * u 0 t x + a₃₂ * u 1 t x := by
  intro ε hε
  obtain ⟨hmem, -⟩ := u3_basic one_pos hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hsol hH
  obtain ⟨h13, hκ1, hκa, hκb⟩ := interface_consts ha₂₁₁ ha₁₂₁ ha₃₁ ha₃₂ ha₃₁₂
  set κ := max 1 (a₃₂ * a₂₁ / a₃₁) with hκ
  set ℓ := a₃₁ * a₁₃ + a₃₂ * a₂₃ with hℓ
  have hℓ0 : 0 ≤ ℓ := by positivity
  obtain ⟨c₀, η, hη, hup, hc₀, δ', hδ', T₇, hT₇⟩ := interface_pos hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁
    ha₂₃ ha₃₁ ha₃₂ ha₂₁₁ ha₁₂₁ ha₃₁₂ hc₂ hlam hsol hH
  set ζ := ε / (2 * (ℓ + 1)) with hζ
  have hζ0 : 0 < ζ := by positivity
  have hℓζ : ℓ * ζ ≤ ε / 2 := mul_div_two_succ_le hℓ0 hε.le
  obtain ⟨T₆, hT₆⟩ := eventually_atTop.1 (hH.2.2.2.2.2 c₀ hup ζ hζ0)
  set cc := min (r₁ / a₃₁) (κ / a₃₂) with hcc
  have hcc0 : 0 < cc := lt_min (by positivity) (by positivity)
  have hc1 : cc * a₃₁ ≤ r₁ := by
    have := min_le_left (r₁ / a₃₁) (κ / a₃₂)
    rwa [le_div_iff₀ ha₃₁] at this
  have hc2 : cc * a₃₂ ≤ κ := by
    have := min_le_right (r₁ / a₃₁) (κ / a₃₂)
    rwa [le_div_iff₀ ha₃₂] at this
  obtain ⟨τ, hτ, L, hL, hbox⟩ := box_lower_lin (a₀ := cc * δ') (k := a₃₁ - ε / 2)
    (m := δ') (ε := ε / 2) (by positivity) hδ' (by positivity)
  obtain ⟨T', hT'⟩ := box_in_cone (α' := c₂ - η) (α := c₂ - η / 2) (β := c₂ + η / 2)
    (β' := c₂ + η) (τ := τ) (L := L) (T := max (max T₇ T₆) 1) (by linarith)
    (by linarith) hτ
  refine ⟨η / 2, by positivity, T', fun t ht x hx1 hx2 => ?_⟩
  obtain ⟨ht0, hin⟩ := hT' t ht x hx1 hx2
  have hin' : ∀ p ∈ boxC (t - τ) τ x L, T₇ ≤ p.1 ∧ T₆ ≤ p.1 ∧ 1 ≤ p.1 ∧
      (c₂ - η) * p.1 ≤ p.2 ∧ p.2 ≤ (c₂ + η) * p.1 := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := hin p hp
    exact ⟨(le_max_left _ _).trans ((le_max_left _ _).trans h1),
      (le_max_right _ _).trans ((le_max_left _ _).trans h1), (le_max_right _ _).trans h1, h2, h3⟩
  have hC0 := lvn_hasC21 hsol 0
  have hC1 := lvn_hasC21 hsol 1
  have key := hbox (t - τ) x (r₁ + κ) (a₃₁ + a₃₂) _ _ _ _
    (fun p => r₁ * u 0 p.1 p.2 + κ * u 1 p.1 p.2) (fun p => a₃₁ - ℓ * u 2 p.1 p.2)
    ((hasC21_lincomb hC0 hC1 a₃₁ a₃₂).mono (boxO_subset_Ioi ht0))
    ((((hsol 0).1.const_smul a₃₁).add ((hsol 1).1.const_smul a₃₂)).mono
      (boxC_subset_Ici ht0))
    (fun p hp => by
      obtain ⟨h7, -, h1, h2, h3⟩ := hin' p hp
      have g0 := hmem 0 p.1 (by linarith) p.2
      have g1 := hmem 1 p.1 (by linarith) p.2
      have := mul_le_of_le_one_right ha₃₁.le g0.2
      have := mul_le_of_le_one_right ha₃₂.le g1.2
      exact ⟨hT₇ p.1 h7 p.2 h2 h3, by simp only [Function.uncurry]; linarith⟩)
    (fun p hp => by
      obtain ⟨h7, h6, h1, h2, h3⟩ := hin' p (boxO_subset _ _ _ _ hp)
      have g0 := hmem 0 p.1 (by linarith) p.2
      have g1 := hmem 1 p.1 (by linarith) p.2
      have g2 := hmem 2 p.1 (by linarith) p.2
      refine ⟨?_, ?_, ?_⟩
      · have hv := hT₇ p.1 h7 p.2 h2 h3
        have := mul_le_mul_of_nonneg_left hv hcc0.le
        have := mul_le_mul_of_nonneg_right hc1 g0.1
        have := mul_le_mul_of_nonneg_right hc2 g1.1
        linarith
      · have := mul_le_of_le_one_right hr₁.le g0.2
        have := mul_le_of_le_one_right (by linarith : (0 : ℝ) ≤ κ) g1.2
        linarith
      · have h4 := mul_pos (by linarith : (0 : ℝ) < c₂ - η - c₀) (by linarith : 0 < p.1)
        have := hT₆ p.1 h6 p.2 (by linarith)
        rw [abs_of_nonneg g2.1] at this
        have := mul_le_mul_of_nonneg_left this hℓ0
        linarith)
    (fun p hp => interface_super hr₁ ha₁₃ ha₂₃ ha₃₁ ha₃₂ hκ1 hκa hκb ha₃₁₂ hℓ hmem hsol p
      (boxO_subset_Ioi ht0 hp))
  rw [sub_add_cancel] at key
  simp only [Function.uncurry_apply_pair] at key
  linarith

end LiuLiuLam.Internal.ThmAMu

end
