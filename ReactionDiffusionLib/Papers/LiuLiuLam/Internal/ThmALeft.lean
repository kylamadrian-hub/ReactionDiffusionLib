/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmAAssembly
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmBFinal

/-!
# The order at the left edge of Lemma A.2 (case `a₂₃ < 1 − a₂₁`)

Internal lemma for Q. Liu, S. Liu, K.-Y. Lam III (arXiv:1910.04217v2), Lemma 3.12 and Lemma A.2,
case `a₂₃ < 1 − a₂₁`. Behind the front of `u₂`, the pair `(u₂, u₃)` is eventually above the
worst-case coexistence state in the competitive order: `u₂ ≥ u* − ε` and `u₃ ≤ v* + ε`, where
`(u*, v*) = auxStar a₂₁ a₂₃ a₃₂` is the coexistence state of
`u_t = u_xx + u(1 − a₂₁ − u − a₂₃v)`, `v_t = d₃v_xx + r₃v(1 − a₃₂u − v)` (`u₁ ≤ 1`).

* `u2_pos`: `u₂ > 0` for `t > 0`;
* `goodLower_div`: rescaling of the cone lower bounds;
* `weak_left_order`: the order on every cone `αt ≤ x ≤ bt` with `α` above some negative `α₀`
  and `b < c₂`. Route: `u₂` is a supersolution of the logistic equation with rate
  `1 − a₂₁ − a₂₃ > 0` (hair-trigger cone `cone_lower`), it is close to `1` on a window behind
  `c₂t` (from `(H_{c₁,c₂,λ})`), so it has a positive lower bound between the two
  (`strip_lower`); then the box iteration `m ↦ 1 − a₂₁ − a₂₃(1 − a₃₂m)` of lower bounds of `u₂`
  (contraction factor `a₂₃a₃₂ < 1`), with the upper bounds `u₃ ≤ 1 − a₃₂m` in between;
* `hleft_weak`: the left-edge hypothesis `hleft` of `h312_of_left` and `first_of_mem_E`.
-/

public section

namespace LiuLiuLam.Internal.ThmAMu

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Spreading
  ReactionDiffusionLib.Competition ReactionDiffusionLib.Comparison LiuLiuLam.III
  LiuLiuLam.Internal LiuLiuLam.Internal.ThmB LiuLiuLam.Internal.ThmAC LiuLiuLam.Internal.ThmAA2
open scoped ENNReal

variable {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ c₁ c₂ : ℝ} {lam : ℝ≥0∞}
  {u₀ : Fin 3 → ℝ → ℝ} {u : Fin 3 → ℝ → ℝ → ℝ}

/-- `u₂ > 0` for `t > 0`. -/
theorem u2_pos (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃)
    (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃) (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u) : ∀ t, 0 < t → ∀ x, 0 < u 1 t x := by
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
  exact lvn_pos hd hr hA hAii (fun i x => (hH.2.1.1 i).2 x) hsol 1
    (hH.2.1.2.1 1 (by decide)).1

/-- Rescaling of cone lower bounds. -/
theorem goodLower_div {w : ℝ → ℝ → ℝ} {m k α₀ β₀ : ℝ} (hk : 0 < k) :
    GoodLower (fun t x => w t x / k) (m / k) α₀ β₀ ↔ GoodLower w m α₀ β₀ := by
  unfold GoodLower
  simp only [div_le_div_iff_of_pos_right hk]

/-- **The order behind the front** (case `a₂₃ < 1 − a₂₁`), with
`k = u* = (1 − a₂₁ − a₂₃)/(1 − a₂₃a₃₂)` and `v* = 1 − a₃₂k`. -/
theorem weak_left_order (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃)
    (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃) (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (ha₃ : a₃₁ + a₃₂ < 1) (hb₂₃ : a₂₃ < 1 - a₂₁) (hlam : 0 < lam)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u) {b : ℝ} (hb0 : 0 < b) (hb : b < c₂) :
    ∃ α₀ < (0 : ℝ), ∀ ε > (0 : ℝ), ∀ α, α₀ < α → ∃ T : ℝ, ∀ t, T ≤ t → ∀ x, α * t ≤ x →
      x ≤ b * t →
      u 2 t x ≤ 1 - a₃₂ * ((1 - a₂₁ - a₂₃) / (1 - a₂₃ * a₃₂)) + ε ∧
        (1 - a₂₁ - a₂₃) / (1 - a₂₃ * a₃₂) - ε ≤ u 1 t x := by
  obtain ⟨hmem, -⟩ := u3_basic hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hsol hH
  have hpos1 := u2_pos hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hsol hH
  have hC : ∀ i, HasC21d (u i) (Ioi 0 ×ˢ univ) := fun i => lvn_hasC21 hsol i
  have hcont : ∀ i, ContinuousOn (Function.uncurry (u i)) (Ici 0 ×ˢ univ) := fun i => (hsol i).1
  have E1 := sol_eq₁ hsol
  have E2 := sol_eq₂ hsol
  have ha₂₃1 : a₂₃ < 1 := by linarith
  have ha₃₂1 : a₃₂ < 1 := by linarith
  set s := a₂₃ * a₃₂ with hs
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s < 1 := by
    have : a₂₃ * a₃₂ < 1 * 1 := mul_lt_mul'' ha₂₃1 ha₃₂1 ha₂₃.le ha₃₂.le
    linarith
  set μ := 1 - a₂₁ - a₂₃ with hμ
  have hμ0 : 0 < μ := by rw [hμ]; linarith
  set k := μ / (1 - s) with hk
  have hk0 : 0 < k := div_pos hμ0 (by linarith)
  have hks : k * (1 - s) = μ := by rw [hk]; field_simp
  have hk1 : k ≤ 1 := by
    rw [hk, div_le_one (by linarith)]
    have : a₂₃ * a₃₂ ≤ a₂₃ := mul_le_of_le_one_right ha₂₃.le ha₃₂1.le
    rw [hμ]; linarith
  -- `u₂` is a supersolution of the logistic equation with rate `μ`
  have hsup1 : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), 1 * u 1 p.1 p.2 * (μ - u 1 p.1 p.2) ≤
      deriv (fun s => u 1 s p.2) p.1 - 1 * deriv (deriv (u 1 p.1)) p.2 := by
    intro p hp
    rw [E1 p hp]
    have h0 := hmem 0 p.1 (le_of_lt hp.1) p.2
    have h1 := hmem 1 p.1 (le_of_lt hp.1) p.2
    have h2 := hmem 2 p.1 (le_of_lt hp.1) p.2
    have h3 : 0 ≤ 1 * u 1 p.1 p.2 := by linarith [h1.1]
    have h4 : μ - u 1 p.1 p.2 ≤ 1 - a₂₁ * u 0 p.1 p.2 - u 1 p.1 p.2 - a₂₃ * u 2 p.1 p.2 := by
      have := mul_le_mul_of_nonneg_left h0.2 ha₂₁.le
      have := mul_le_mul_of_nonneg_left h2.2 ha₂₃.le
      rw [hμ]; linarith
    exact mul_le_mul_of_nonneg_left h4 h3
  -- the window behind `c₂t` where `u₂ ≥ 1/2`
  have hσ := hH.1.2
  set p := max (sigma3 d₃ r₃ lam) b with hp
  have hpb : b ≤ p := le_max_right _ _
  have hpσ : sigma3 d₃ r₃ lam ≤ p := le_max_left _ _
  have hpc : p < c₂ := max_lt hσ hb
  set g := c₂ - p with hg
  have hg0 : 0 < g := by rw [hg]; linarith
  have hsmem : p + g / 4 ∈ upperSpeedSet (u 2) :=
    mem_upperSpeedSet_of_sigma3_lt hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hlam hsol hH
      (by linarith) (by linarith)
  have h5 := hH.2.2.2.2.1 (p + g / 2) ⟨p + g / 4, hsmem, by linarith⟩ (g / 8) (by positivity)
    (1 / 2) (by norm_num)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 h5
  set c' := p + 3 * g / 4 with hc'
  have hwin : ∀ t, max T₁ (4 / g) ≤ t → ∀ x, c' * t - 1 < x → x < c' * t →
      1 / 2 ≤ u 1 t x := by
    intro t ht x hx1 hx2
    have ht1 : T₁ ≤ t := (le_max_left _ _).trans ht
    have ht2 : 4 / g ≤ t := (le_max_right _ _).trans ht
    have h4g : 0 < 4 / g := by positivity
    have ht0 : 0 < t := h4g.trans_le ht2
    have h1 : 4 ≤ t * g := by rwa [div_le_iff₀ hg0] at ht2
    have := hT₁ t ht1 x (by rw [hc'] at hx1; nlinarith) (by rw [hc'] at hx2; nlinarith)
    have := neg_abs_le (u 1 t x - 1)
    have := abs_nonneg (u 0 t x)
    linarith
  -- the cone and the strip
  set c₀ := min (c' / 2) (Real.sqrt μ) with hc₀
  have hc'0 : 0 < c' := by rw [hc']; linarith
  have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ0
  have hc₀0 : 0 < c₀ := lt_min (by linarith) hsμ
  have hc₀c' : c₀ < c' := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨κ, hκ, T₂, hT₂⟩ := cone_lower (w := Function.uncurry (u 1)) one_pos one_pos hμ0
    (hC 1) (hcont 1) (fun p hp => hmem 1 p.1 hp p.2) (fun x => hpos1 1 one_pos x) hsup1
    (c := c₀) (by rw [one_mul, one_mul]; linarith [min_le_right (c' / 2) (Real.sqrt μ)])
  obtain ⟨δ', hδ', T₃, hT₃⟩ := strip_lower one_pos one_pos hμ0 hκ (by norm_num : (0 : ℝ) < 1 / 2)
    hc₀0 hc₀c' (hC 1) (hcont 1) (fun t ht x => hmem 1 t ht x) hpos1 hsup1 hT₂ hwin
  set α₀ := -c₀ with hα₀
  have hgood0 : GoodLower (u 1) δ' α₀ c' := by
    intro α β hα hβ
    refine ⟨max (max T₃ 0) (1 / (2 * (c' - β))), fun t ht x hx1 hx2 => ?_⟩
    have ht3 : T₃ ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
    have ht0 : 0 ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
    have htb : 1 / (2 * (c' - β)) ≤ t := (le_max_right _ _).trans ht
    have h1 : 1 ≤ t * (2 * (c' - β)) := by rwa [div_le_iff₀ (by linarith)] at htb
    refine hT₃ t ht3 x ?_ (by nlinarith)
    have : -c₀ * t ≤ α * t := mul_le_mul_of_nonneg_right hα.le ht0
    linarith
  set m₀ := min δ' k with hm₀
  have hm₀0 : 0 < m₀ := lt_min hδ' hk0
  have hgood₀ : GoodLower (u 1) m₀ α₀ c' := hgood0.mono (min_le_left _ _)
  -- upper bounds of `u₃` from lower bounds of `u₂`
  have hU : ∀ m ε, 0 < ε → GoodLower (u 1) m α₀ c' → ∀ α β, α₀ < α → β < c' →
      ∃ T : ℝ, ∀ t, T ≤ t → ∀ x, α * t ≤ x → x ≤ β * t → u 2 t x ≤ max (1 - a₃₂ * m) 0 + ε :=
    fun m ε hε hg => upper_of_good (D := d₃) (ρ := r₃) (a := a₃₂) hd₃ hr₃ ha₃₂.le hε
      (hC 2) (hcont 2) (hmem 2) (fun p hp => by
        rw [E2 p hp]
        have h0 := hmem 0 p.1 (le_of_lt hp.1) p.2
        have h2 := hmem 2 p.1 (le_of_lt hp.1) p.2
        have h3 : 0 ≤ r₃ * u 2 p.1 p.2 := mul_nonneg hr₃.le h2.1
        have := mul_nonneg ha₃₁.le h0.1
        exact mul_le_mul_of_nonneg_left (by linarith) h3) hg
  -- the step, for `w = u₂ / k`
  set w : ℝ → ℝ → ℝ := fun t x => u 1 t x / k with hw
  have hstep : ∀ m', 0 ≤ m' → m' ≤ 1 → GoodLower w m' α₀ c' → ∀ ε > (0 : ℝ),
      GoodLower w (1 - s * (1 - m') - ε) α₀ c' := by
    intro m' hm'0 hm'1 hg' ε hε
    have hg : GoodLower (u 1) (k * m') α₀ c' :=
      (goodLower_div hk0).1 (by rw [mul_div_cancel_left₀ _ hk0.ne']; exact hg')
    set ε₁ := k * ε / (2 * a₂₃) with hε₁
    have hε₁0 : 0 < ε₁ := by positivity
    have hkm : k * m' ≤ 1 := by nlinarith
    have hakm : a₃₂ * (k * m') ≤ a₃₂ := mul_le_of_le_one_right ha₃₂.le hkm
    set M := 1 - a₃₂ * (k * m') + ε₁ with hM
    have hM0 : 0 < M := by rw [hM]; linarith
    have hup : GoodUpper (fun _ _ => M) (u 2) M α₀ c' := by
      intro α β hα hβ
      obtain ⟨T, hT⟩ := hU (k * m') ε₁ hε₁0 hg α β hα hβ
      refine ⟨T, fun t ht x h1 h2 => ⟨le_rfl, (hT t ht x h1 h2).trans ?_⟩⟩
      rw [hM, max_eq_left (by linarith)]
    have hl := lower_of_good (D := 1) (ρ := 1) (a₁ := a₂₁ / M) (a₂ := a₂₃) (M := M)
      (ε := k * ε / 2) one_pos one_pos (div_nonneg ha₂₁.le hM0.le) ha₂₃.le hm₀0
      (by positivity) (hC 1) (hcont 1) (hmem 1) (fun p hp => by
        rw [E1 p hp, div_mul_cancel₀ _ hM0.ne']
        have h0 := hmem 0 p.1 (le_of_lt hp.1) p.2
        have h1 := hmem 1 p.1 (le_of_lt hp.1) p.2
        have h3 : 0 ≤ 1 * u 1 p.1 p.2 := by linarith [h1.1]
        have := mul_le_mul_of_nonneg_left h0.2 ha₂₁.le
        exact mul_le_mul_of_nonneg_left (by linarith) h3) hgood₀ hup
    have e1 : (a₂₁ / M + a₂₃) * M = a₂₁ + a₂₃ * M := by field_simp
    rw [e1] at hl
    have hl' := (goodLower_div (w := u 1) hk0).2 hl
    refine hl'.mono ?_
    rw [le_div_iff₀ hk0]
    have e2 : a₂₃ * ε₁ = k * ε / 2 := by rw [hε₁]; field_simp
    have e3 : (1 - s * (1 - m') - ε) * k = μ + s * (k * m') - k * ε := by
      linear_combination hks
    have e4 : a₂₃ * M = a₂₃ - s * (k * m') + k * ε / 2 := by
      rw [hM, hs]; linear_combination e2
    rw [e3]
    linarith
  have hw0 : ∀ t, 0 ≤ t → ∀ x, 0 ≤ w t x := fun t ht x => div_nonneg (hmem 1 t ht x).1 hk0.le
  have hall := goodLower_all hs0 hs1 ((div_le_one hk0).2 (min_le_right _ _)) hw0
    ((goodLower_div hk0).2 hgood₀) hstep
  -- conclusion
  refine ⟨α₀, by rw [hα₀]; linarith, fun ε hε α hα => ?_⟩
  have hlow : GoodLower (u 1) (k - ε / 2) α₀ c' :=
    (goodLower_div hk0).1 (hall _ (by rw [div_lt_one hk0]; linarith))
  have hb' : b < c' := by rw [hc']; linarith
  obtain ⟨Ta, hTa⟩ := hlow α b hα hb'
  obtain ⟨Tb, hTb⟩ := hU (k - ε / 2) (ε / 2) (by linarith) hlow α b hα hb'
  refine ⟨max Ta Tb, fun t ht x hx1 hx2 => ⟨?_, ?_⟩⟩
  · refine (hTb t ((le_max_right _ _).trans ht) x hx1 hx2).trans ?_
    have h1 : a₃₂ * k ≤ a₃₂ := mul_le_of_le_one_right ha₃₂.le hk1
    have h2 : a₃₂ * (ε / 2) ≤ ε / 2 := mul_le_of_le_one_left (by positivity) ha₃₂1.le
    have e : a₃₂ * (k - ε / 2) = a₃₂ * k - a₃₂ * (ε / 2) := mul_sub _ _ _
    have hmx : max (1 - a₃₂ * (k - ε / 2)) 0 ≤ 1 - a₃₂ * k + ε / 2 :=
      max_le (by rw [e]; linarith only [h2]) (by linarith only [h1, ha₃₂1, hε])
    linarith only [hmx]
  · have := hTa t ((le_max_left _ _).trans ht) x hx1 hx2
    linarith

/-- **The left-edge order of Lemma A.2** (case `a₂₃ < 1 − a₂₁`), in the form of the hypothesis
`hleft` of `h312_of_left` and `first_of_mem_E` (with `c_L = 0`). -/
theorem hleft_weak (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃)
    (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃) (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (ha₃ : a₃₁ + a₃₂ < 1) (hb₂₃ : a₂₃ < 1 - a₂₁) (hlam : 0 < lam)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u) :
    ∀ cW ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂, ∀ b c, cW < c → c < b → b < c₂ →
      ∃ cL, cL < c ∧ ∀ ε > (0 : ℝ), ∀ᶠ T in atTop,
      (∀ x, cL * T ≤ x → x ≤ b * T →
        u 2 T x ≤ (auxStar a₂₁ a₂₃ a₃₂).2 + ε ∧ (auxStar a₂₁ a₂₃ a₃₂).1 - ε ≤ u 1 T x) ∧
      (∀ t ≥ T, u 2 t (cL * t) ≤ (auxStar a₂₁ a₂₃ a₃₂).2 + ε ∧
        (auxStar a₂₁ a₂₃ a₃₂).1 - ε ≤ u 1 t (cL * t)) := by
  intro cW hcW b c h1 h2 h3
  have ha₂₁₁ : a₂₁ < 1 := by linarith
  have ha₁ : a₃₂ * (1 - a₂₁) < 1 := by
    have : a₃₂ * (1 - a₂₁) ≤ a₃₂ := mul_le_of_le_one_right ha₃₂.le (by linarith)
    linarith
  have hcW0 := (llwSpeeds3_sq_ge hd₃ hr₃ ha₂₁₁ ha₂₃ ha₃₂ ha₁ hcW).1
  obtain ⟨α₀, hα₀, hord⟩ := weak_left_order hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ ha₃
    hb₂₃ hlam hsol hH (by linarith) h3
  have hs1 : a₂₃ * a₃₂ < 1 := by
    have : a₂₃ * a₃₂ < 1 * 1 := mul_lt_mul'' (by linarith) (by linarith) ha₂₃.le ha₃₂.le
    linarith
  have hne : 1 - a₂₃ * a₃₂ ≠ 0 := by linarith
  have hstar : auxStar a₂₁ a₂₃ a₃₂ = ((1 - a₂₁ - a₂₃) / (1 - a₂₃ * a₃₂),
      1 - a₃₂ * ((1 - a₂₁ - a₂₃) / (1 - a₂₃ * a₃₂))) := by
    simp only [auxStar, show ¬ (1 - a₂₁ ≤ a₂₃) from not_le.2 hb₂₃, ↓reduceIte]
    refine Prod.ext rfl ?_
    simp only
    rw [mul_div_assoc', eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hne]
    ring
  rw [hstar]
  refine ⟨0, by linarith, fun ε hε => ?_⟩
  obtain ⟨T, hT⟩ := hord ε hε 0 hα₀
  filter_upwards [eventually_ge_atTop (max T 0)] with T' hT'
  have hT'0 : 0 ≤ T' := (le_max_right _ _).trans hT'
  refine ⟨fun x hx1 hx2 => hT T' ((le_max_left _ _).trans hT') x hx1 hx2, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := hT'0.trans ht
  exact hT t ((le_max_left _ _).trans (hT'.trans ht)) _ le_rfl
    (mul_le_mul_of_nonneg_right (by linarith) ht0)

/-- **Conjunct (A) from `1 ∈ 𝓔`** (case `a₂₃ < 1 − a₂₁`), the left-edge order being proved. -/
theorem first_of_mem_E_weak {ρ : ℝ → ℝ} {m : ℝ}
    (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃) (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃)
    (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂) (ha₃ : a₃₁ + a₃₂ < 1)
    (hb₂₃ : a₂₃ < 1 - a₂₁) (hc₂ : 0 < c₂) (hlam : 0 < lam)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u) (hm : 0 < m)
    (hz : Internal.zeroPt d₃ (r₃ * (1 - a₃₂)) m ≤ sSup {s | 0 ≤ s ∧ ρ s = 0})
    (hE : Internal.rightPart d₃ (r₃ * (1 - a₃₂)) m c₂ ≤ Internal.Rate.lowerRate (u 2) c₂) :
    ∀ c > sSup {s | 0 ≤ s ∧ ρ s = 0}, (∃ c' ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂, c' < c) →
      ∃ c' ∈ upperSpeedSet (u 2), c' < c :=
  first_of_mem_E hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ ha₃ hb₂₃ hc₂ hlam hsol hH
    (hleft_weak hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ ha₃ hb₂₃ hlam hsol hH) hm hz hE

end LiuLiuLam.Internal.ThmAMu

end
