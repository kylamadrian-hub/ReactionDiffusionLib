/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.Thm12Back
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.SpeedVICompare

/-!
# Theorem A of part III: the lower bound `c̲₃ ≥ s` from the rate of `u₃`

Q. Liu, S. Liu, K.-Y. Lam III (arXiv:1910.04217v2), Lemma 3.20 and Proposition 3.18 (Step 1).
Let `0 < s < c₂` and assume `c̄₃ ≤ s` (every `c > s` is above an element of the
upper speed set of `u₃`). Then `u₁ → 0`, `u₂ ≤ 1` on cones inside `st < x < c₂t`, so the upper
rate `w₃*(1, ·)` of `u₃` is a viscosity sub-solution on `(0, ∞)` of
`min{ρ − sρ' + d₃|ρ'|² + R̃, ρ} = 0`, where `R̃ = r₃(1 − a₃₂)` on `(s, c₂)`, `r₃(1 − a₃₁)` on
`(c₂, c₁)`, `r₃` on `(c₁, ∞)` and `r₃(1 − a₃₁ − a₃₂)` elsewhere (`u3_isSpeedSub`). If moreover
the upper rate vanishes at `s`, it vanishes on `(0, s)` (comparison with positive constants,
which are upper barriers since `R̃ > 0`; `le_zero_of_le_zero_at`), and the persistence lemma
(zero rate implies persistence) gives `c̲₃ ≥ s` (`lower_of_rate_zero_at`).

* `rtil`: the coefficient `R̃`;
* `u3_growth_cone`: the growth rate of `u₃` near every ray;
* `u3_isSpeedSub`: the sub-solution property of the upper rate of `u₃`;
* `le_zero_of_le_zero_at`: vanishing to the left of a zero of a sub-solution, for `R ≥ m > 0`;
* `lower_of_rate_zero_at`: the lower bound `c̲₃ ≥ s`.
-/

public section

namespace LiuLiuLam.Internal.ThmAC

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Spreading LiuLiuLam.III
  LiuLiuLam.Internal LiuLiuLam.Internal.Rate LiuLiuLam.Internal.ThmB
open scoped ENNReal

/-- The coefficient `R̃` of the rate of `u₃` when `c̄₃ ≤ S`. -/
@[expose] noncomputable def rtil (r₃ a₃₁ a₃₂ c₁ c₂ S : ℝ) (s : ℝ) : ℝ :=
  if S < s ∧ s < c₂ then r₃ * (1 - a₃₂) else if c₂ < s ∧ s < c₁ then r₃ * (1 - a₃₁)
    else if c₁ < s then r₃ else r₃ * (1 - a₃₁ - a₃₂)

variable {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ c₁ c₂ S : ℝ} {lam : ℝ≥0∞}
  {u₀ : Fin 3 → ℝ → ℝ} {u : Fin 3 → ℝ → ℝ → ℝ}

theorem rtil_ge (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂) (s : ℝ) :
    r₃ * (1 - a₃₁ - a₃₂) ≤ rtil r₃ a₃₁ a₃₂ c₁ c₂ S s := by
  unfold rtil; split_ifs <;> nlinarith

theorem rtil_le (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂) (s : ℝ) :
    rtil r₃ a₃₁ a₃₂ c₁ c₂ S s ≤ r₃ := by
  unfold rtil; split_ifs <;> nlinarith

theorem abs_rtil_le (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂) (ha₃ : a₃₁ + a₃₂ < 1)
    (s : ℝ) : |rtil r₃ a₃₁ a₃₂ c₁ c₂ S s| ≤ r₃ := by
  have h1 := rtil_ge (c₁ := c₁) (c₂ := c₂) (S := S) hr₃ ha₃₁ ha₃₂ s
  have h2 := rtil_le (c₁ := c₁) (c₂ := c₂) (S := S) hr₃ ha₃₁ ha₃₂ s
  have : 0 ≤ r₃ * (1 - a₃₁ - a₃₂) := mul_nonneg hr₃.le (by linarith)
  rw [abs_le]; constructor <;> linarith

theorem locBdd_rtil (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂) (ha₃ : a₃₁ + a₃₂ < 1)
    (Ω : Set ℝ) : LocBdd (rtil r₃ a₃₁ a₃₂ c₁ c₂ S) Ω :=
  fun _ _ => ⟨r₃, Eventually.of_forall (abs_rtil_le hr₃ ha₃₁ ha₃₂ ha₃)⟩

theorem liminf_rtil_le (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂) (ha₃ : a₃₁ + a₃₂ < 1)
    (s₀ : ℝ) : liminf (rtil r₃ a₃₁ a₃₂ c₁ c₂ S) (𝓝 s₀) ≤ rtil r₃ a₃₁ a₃₂ c₁ c₂ S s₀ :=
  liminf_le_of_frequently_le (frequently_iff.2 fun hU => ⟨s₀, mem_of_mem_nhds hU, le_rfl⟩)
    (isBoundedUnder_of_eventually_ge (a := -r₃) (Eventually.of_forall fun s =>
      (abs_le.1 (abs_rtil_le hr₃ ha₃₁ ha₃₂ ha₃ s)).1))

/-- **The growth rate of `u₃` near the ray of speed `s₀`** when `c̄₃ ≤ S`, `S < c₂`. -/
theorem u3_growth_cone (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂) (ha₃ : a₃₁ + a₃₂ < 1)
    (hmem : ∀ i, ∀ t, 0 ≤ t → ∀ x, 0 ≤ u i t x ∧ u i t x ≤ 1)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u)
    (hup : ∀ c > S, ∃ c' ∈ upperSpeedSet (u 2), c' < c) (s₀ η : ℝ) (hη : 0 < η) :
    ∃ T r : ℝ, 0 < r ∧ ∀ t, T ≤ t → ∀ x, |x - s₀ * t| < r * t →
      rtil r₃ a₃₁ a₃₂ c₁ c₂ S s₀ - η ≤ r₃ * (1 - a₃₁ * u 0 t x - a₃₂ * u 1 t x) := by
  obtain ⟨-, -, h3, h4, h5, -⟩ := hH
  unfold rtil
  split_ifs with B1 B2 B3
  · -- `S < s₀ < c₂`: `u₁ → 0`
    obtain ⟨c', hc', hlt⟩ := hup ((S + s₀) / 2) (by linarith [B1.1])
    set ε := (c₂ - s₀) / 2 with hε
    have hε0 : 0 < ε := by rw [hε]; linarith [B1.2]
    obtain ⟨T, hT⟩ := eventually_atTop.1 (h5 ((S + s₀) / 2) ⟨c', hc', hlt⟩ ε hε0
      (η / (r₃ * a₃₁)) (by positivity))
    refine ⟨max T 1, min (s₀ - (S + s₀) / 2) ε, lt_min (by linarith [B1.1]) hε0,
      fun t ht x hx => ?_⟩
    have ht0 : 0 < t := by linarith [le_max_right T 1]
    have hx1 := (abs_lt.1 hx).1
    have hx2 := (abs_lt.1 hx).2
    have hm1 : min (s₀ - (S + s₀) / 2) ε * t ≤ (s₀ - (S + s₀) / 2) * t :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) ht0.le
    have hm2 : min (s₀ - (S + s₀) / 2) ε * t ≤ ε * t :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) ht0.le
    have hb := hT t ((le_max_left _ _).trans ht) x (by nlinarith) (by rw [hε] at hm2 ⊢; nlinarith)
    have g0 := hmem 0 t ht0.le x
    have g1 := hmem 1 t ht0.le x
    rw [abs_of_nonneg g0.1] at hb
    have hu : u 0 t x ≤ η / (r₃ * a₃₁) := by linarith [abs_nonneg (u 1 t x - 1)]
    have e : r₃ * a₃₁ * (η / (r₃ * a₃₁)) = η := by field_simp
    have := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ r₃ * a₃₁)
    have := mul_le_mul_of_nonneg_left g1.2 (by positivity : (0 : ℝ) ≤ r₃ * a₃₂)
    nlinarith
  · -- `c₂ < s₀ < c₁`: `u₂ → 0`
    set ε := min (s₀ - c₂) (c₁ - s₀) / 2 with hε
    have hε0 : 0 < ε := by rw [hε]; have := lt_min (sub_pos.2 B2.1) (sub_pos.2 B2.2); linarith
    have hε1 : ε ≤ (s₀ - c₂) / 2 := by
      rw [hε]; have := min_le_left (s₀ - c₂) (c₁ - s₀); linarith
    have hε2 : ε ≤ (c₁ - s₀) / 2 := by
      rw [hε]; have := min_le_right (s₀ - c₂) (c₁ - s₀); linarith
    obtain ⟨T, hT⟩ := eventually_atTop.1 (h4 ε hε0 (η / (r₃ * a₃₂)) (by positivity))
    refine ⟨max T 1, ε, hε0, fun t ht x hx => ?_⟩
    have ht0 : 0 < t := by linarith [le_max_right T 1]
    have hx1 := (abs_lt.1 hx).1
    have hx2 := (abs_lt.1 hx).2
    have hb := hT t ((le_max_left _ _).trans ht) x (by nlinarith) (by nlinarith)
    have g0 := hmem 0 t ht0.le x
    have g1 := hmem 1 t ht0.le x
    rw [abs_of_nonneg g1.1] at hb
    have hu : u 1 t x ≤ η / (r₃ * a₃₂) := by linarith [abs_nonneg (u 0 t x - 1)]
    have e : r₃ * a₃₂ * (η / (r₃ * a₃₂)) = η := by field_simp
    have := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ r₃ * a₃₂)
    have := mul_le_mul_of_nonneg_left g0.2 (by positivity : (0 : ℝ) ≤ r₃ * a₃₁)
    nlinarith
  · -- `c₁ < s₀`: `u₁, u₂ → 0`
    set ε := (s₀ - c₁) / 2 with hε
    have hε0 : 0 < ε := by rw [hε]; linarith
    obtain ⟨T, hT⟩ := eventually_atTop.1 (h3 ε hε0 (η / r₃) (by positivity))
    refine ⟨max T 1, ε, hε0, fun t ht x hx => ?_⟩
    have ht0 : 0 < t := by linarith [le_max_right T 1]
    have hx1 := (abs_lt.1 hx).1
    have hb := hT t ((le_max_left _ _).trans ht) x (by rw [hε] at hx1 ⊢; nlinarith)
    have g0 := hmem 0 t ht0.le x
    have g1 := hmem 1 t ht0.le x
    rw [abs_of_nonneg g0.1, abs_of_nonneg g1.1] at hb
    have e : r₃ * (η / r₃) = η := by field_simp
    have h6 : a₃₁ * u 0 t x + a₃₂ * u 1 t x ≤ η / r₃ := by
      have := mul_le_mul_of_nonneg_right (by linarith : a₃₁ ≤ 1) g0.1
      have := mul_le_mul_of_nonneg_right (by linarith : a₃₂ ≤ 1) g1.1
      linarith
    have := mul_le_mul_of_nonneg_left h6 hr₃.le
    nlinarith
  · -- elsewhere: `u₁, u₂ ≤ 1`
    refine ⟨1, 1, one_pos, fun t ht x _ => ?_⟩
    have g0 := hmem 0 t (by linarith) x
    have g1 := hmem 1 t (by linarith) x
    have := mul_le_mul_of_nonneg_left g0.2 (by positivity : (0 : ℝ) ≤ r₃ * a₃₁)
    have := mul_le_mul_of_nonneg_left g1.2 (by positivity : (0 : ℝ) ≤ r₃ * a₃₂)
    nlinarith

/-- Positivity, bounds and regularity of `u₃` under the hypotheses of Theorem A. -/
theorem u3_basic (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃)
    (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃) (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u) :
    (∀ i, ∀ t, 0 ≤ t → ∀ x, 0 ≤ u i t x ∧ u i t x ≤ 1) ∧ (∀ t, 0 < t → ∀ x, 0 < u 2 t x) := by
  obtain ⟨-, hHl, -⟩ := hH
  obtain ⟨hmem, hposf⟩ := sol_mem hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hHl.1 hsol
  have hne : u₀ 2 ≠ 0 := by
    have h := hHl.2.2
    split_ifs at h with htop
    · exact h.1
    · intro h0
      have := h.1 0
      rw [h0] at this
      simp at this
  exact ⟨hmem, hposf hne⟩

/-- `w_t − d₃w_xx ≥ −K w` for `u₃`. -/
theorem u3_linear (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂)
    (hmem : ∀ i, ∀ t, 0 ≤ t → ∀ x, 0 ≤ u i t x ∧ u i t x ≤ 1)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u) :
    ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), -(r₃ * (a₃₁ + a₃₂ + 1) * u 2 p.1 p.2) ≤
      deriv (fun s => u 2 s p.2) p.1 - d₃ * deriv (deriv (u 2 p.1)) p.2 := by
  intro p hp
  rw [sol_eq₂ hsol p hp]
  have h0 := hmem 0 p.1 (le_of_lt hp.1) p.2
  have h1 := hmem 1 p.1 (le_of_lt hp.1) p.2
  have h2 := hmem 2 p.1 (le_of_lt hp.1) p.2
  have h3 : -(a₃₁ + a₃₂ + 1) ≤ 1 - a₃₁ * u 0 p.1 p.2 - a₃₂ * u 1 p.1 p.2 - u 2 p.1 p.2 := by
    have := mul_le_mul_of_nonneg_left h0.2 ha₃₁.le
    have := mul_le_mul_of_nonneg_left h1.2 ha₃₂.le
    linarith
  have := mul_le_mul_of_nonneg_left h3 (mul_nonneg hr₃.le h2.1)
  linarith

/-- **The upper rate of `u₃` is a viscosity sub-solution** with coefficient `R̃` on `(0, ∞)`,
when `c̄₃ ≤ S`. -/
theorem u3_isSpeedSub (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃)
    (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃) (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (ha₃ : a₃₁ + a₃₂ < 1)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u)
    (hup : ∀ c > S, ∃ c' ∈ upperSpeedSet (u 2), c' < c) :
    IsSpeedSub d₃ (rtil r₃ a₃₁ a₃₂ c₁ c₂ S) (Ioi 0) (upperRate (u 2)) := by
  obtain ⟨hmem, hpos⟩ := u3_basic hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hsol hH
  have h1 : ∀ t, 0 < t → ∀ x, u 2 t x ≤ 1 := fun t ht x => (hmem 2 t ht.le x).2
  have hC : HasC21d (u 2) (Ioi 0 ×ˢ univ) := lvn_hasC21 hsol 2
  have hcont : ContinuousOn (Function.uncurry (u 2)) (Ici 0 ×ˢ univ) := (hsol 2).1
  have hfin := rateFin_of_linear (D := d₃) (K := r₃ * (a₃₁ + a₃₂ + 1)) hd₃ (by positivity) hC
    hcont hpos h1 (u3_linear hr₃ ha₃₁ ha₃₂ hmem hsol) (Ioi 0)
  refine isSpeedSub_upperRate hd₃ isOpen_Ioi hC hcont hpos h1 hfin ?_
  intro s₀ _ η hη
  obtain ⟨T, r, hr, hT⟩ := u3_growth_cone hr₃ ha₃₁ ha₃₂ ha₃ hmem hH hup s₀ η hη
  refine ⟨r₃, max T 1, r, hr, fun t ht x hx => ?_⟩
  have ht0 : 0 < t := by linarith [le_max_right T 1]
  have e := sol_eq₂ hsol (t, x) ⟨ht0, trivial⟩
  simp only at e
  rw [e]
  have hL := liminf_rtil_le (c₁ := c₁) (c₂ := c₂) (S := S) hr₃ ha₃₁ ha₃₂ ha₃ s₀
  have hg := hT t ((le_max_left _ _).trans ht) x hx
  have g2 := hmem 2 t ht0.le x
  have h4 : liminf (rtil r₃ a₃₁ a₃₂ c₁ c₂ S) (𝓝 s₀) - η - r₃ * u 2 t x ≤
      r₃ * (1 - a₃₁ * u 0 t x - a₃₂ * u 1 t x) - r₃ * u 2 t x := by linarith
  have := mul_le_mul_of_nonneg_left h4 g2.1
  nlinarith

/-- **Vanishing to the left of a zero**: a sub-solution on `(0, ∞)` with `R ≥ m > 0` that is
`≤ 0` at `S > 0` is `≤ 0` on `(0, S)`. -/
theorem le_zero_of_le_zero_at {D m : ℝ} {R ρ : ℝ → ℝ} (hD : 0 < D) (hm : 0 < m)
    (hRb : LocBdd R (Ioi 0)) (hRm : ∀ s, m ≤ R s) (hsub : IsSpeedSub D R (Ioi 0) ρ)
    (hS : 0 < S) (hρS : ρ S ≤ 0) : ∀ s, 0 < s → s < S → ρ s ≤ 0 := by
  set q := Real.sqrt (D * m) with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 (by positivity)
  have hq2 : q ^ 2 = D * m := Real.sq_sqrt (by positivity)
  -- zero below `2√(Dm)`: the envelope bound
  have hlow : ∀ s, 0 < s → s < 2 * q → ρ s ≤ 0 := by
    intro s hs hs2
    refine not_lt.1 fun hpos => ?_
    have h1 := hsub.le_sq_div_sub hD isOpen_Ioi hRb hs hpos (m := m)
      (Eventually.of_forall hRm)
    have h2 : s ^ 2 < 4 * (D * m) := by rw [← hq2]; nlinarith
    have h3 : s ^ 2 / (4 * D) < m := by rw [div_lt_iff₀ (by positivity)]; linarith
    linarith
  intro s hs hsS
  by_cases hs2 : s < 2 * q
  · exact hlow s hs hs2
  push Not at hs2
  set a := min q (S / 2) with ha
  have ha0 : 0 < a := lt_min hq0 (by linarith)
  have has : a < s := (min_le_left _ _).trans_lt (by linarith)
  have haq : a < 2 * q := (min_le_left _ _).trans_lt (by linarith)
  have hsubset : Ioo a S ⊆ Ioi 0 := fun t ht => ha0.trans ht.1
  refine le_of_forall_pos_le_add fun κ hκ => ?_
  have hcmp := le_of_isSpeedSub_of_isUpperBarrier (ρu := fun _ => κ) hD (hRb.mono hsubset)
    (hsub.mono isOpen_Ioo hsubset) ⟨continuousOn_const, fun _ _ => hκ.le, fun t₀ ht₀ =>
      ⟨fun _ => κ, contDiff_const, rfl, Eventually.of_forall fun _ => le_rfl, ?_⟩⟩ ?_ ?_
      s ⟨has, hsS⟩
  · simpa using hcmp
  · obtain ⟨M, hM⟩ := hRb t₀ (hsubset ht₀)
    have hl : m ≤ liminf R (𝓝[≠] t₀) :=
      le_liminf_of_abs_le (nhdsWithin_le_nhds hM) (Eventually.of_forall hRm)
    simp only [deriv_const', mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    linarith
  · intro ε hε
    filter_upwards [Ioo_mem_nhdsGT haq] with t ht
    have := hlow t (ha0.trans ht.1) ht.2
    linarith
  · intro ε hε
    have h1 := hsub.1 S hS (ρ S + ε) (by linarith)
    rw [nhdsWithin_eq_nhds.2 (Ioi_mem_nhds hS)] at h1
    filter_upwards [nhdsWithin_le_nhds h1] with t ht
    linarith

/-- **`c̲₃ ≥ S`** when `c̄₃ ≤ S` and the upper rate of `u₃` vanishes at `S ∈ (0, c₂)`. -/
theorem lower_of_rate_zero_at (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃)
    (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃) (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (ha₃ : a₃₁ + a₃₂ < 1)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u) (hS : 0 < S)
    (hup : ∀ c > S, ∃ c' ∈ upperSpeedSet (u 2), c' < c) (hkey : upperRate (u 2) S ≤ 0) :
    ∀ c < S, ∃ c' ∈ lowerSpeedSet (u 2), c < c' := by
  obtain ⟨hmem, hpos⟩ := u3_basic hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hsol hH
  have h1 : ∀ t, 0 < t → ∀ x, u 2 t x ≤ 1 := fun t ht x => (hmem 2 t ht.le x).2
  have hC : HasC21d (u 2) (Ioi 0 ×ˢ univ) := lvn_hasC21 hsol 2
  have hcont : ContinuousOn (Function.uncurry (u 2)) (Ici 0 ×ˢ univ) := (hsol 2).1
  set μ := 1 - a₃₁ - a₃₂ with hμ
  have hμ0 : 0 < μ := by rw [hμ]; linarith
  have hsub := u3_isSpeedSub hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ ha₃ hsol hH hup
  have hzero := le_zero_of_le_zero_at (m := r₃ * μ) hd₃ (by positivity)
    (locBdd_rtil hr₃ ha₃₁ ha₃₂ ha₃ _) (rtil_ge hr₃ ha₃₁ ha₃₂) hsub hS hkey
  intro c hc
  set c' := (max c 0 + S) / 2 with hc'
  have hcc' : max c 0 < c' := by have := max_lt hc hS; rw [hc']; linarith
  have hc'S : c' < S := by have := max_lt hc hS; rw [hc']; linarith
  have hc'0 : 0 < c' := lt_of_le_of_lt (le_max_right c 0) hcc'
  set α := c' / 2 with hα
  set β := (c' + S) / 2 with hβ
  have hsmall := rate_small_of_upperRate_nonpos
    (rateFin_of_linear (D := d₃) (K := r₃ * (a₃₁ + a₃₂ + 1)) hd₃ (by positivity) hC hcont hpos
      h1 (u3_linear hr₃ ha₃₁ ha₃₂ hmem hsol) (Icc α β))
    (fun s hs => hzero s (by linarith [hs.1]) (by linarith [hs.2]))
  have hW3 := ge_of_rate_small (D := d₃) (ρ := r₃) (k := μ) (T₀ := 1) hd₃ hr₃ hC hcont hpos h1
    hsmall (fun t ht x _ _ => by
      have ht0 : 0 < t := by linarith
      rw [sol_eq₂ hsol (t, x) ⟨ht0, trivial⟩]
      have g0 := hmem 0 t ht0.le x
      have g1 := hmem 1 t ht0.le x
      have g2 := hmem 2 t ht0.le x
      have h4 : μ - u 2 t x ≤ 1 - a₃₁ * u 0 t x - a₃₂ * u 1 t x - u 2 t x := by
        have := mul_le_mul_of_nonneg_left g0.2 ha₃₁.le
        have := mul_le_mul_of_nonneg_left g1.2 ha₃₂.le
        rw [hμ]; linarith
      have := mul_le_mul_of_nonneg_left h4 (mul_nonneg hr₃.le g2.1)
      linarith)
  obtain ⟨T, hT⟩ := hW3 (3 * c' / 4) c' (by linarith) (by linarith) (μ / 2) (by positivity)
  refine ⟨c', ⟨hc'0, μ / 2, by positivity, eventually_atTop.2 ⟨max T (4 / c'),
    fun t ht x hx1 hx2 => ?_⟩⟩, lt_of_le_of_lt (le_max_left c 0) hcc'⟩
  have htT : T ≤ t := (le_max_left _ _).trans ht
  have ht4 : 4 / c' ≤ t := (le_max_right _ _).trans ht
  have h4 : 4 ≤ c' * t := by rwa [div_le_iff₀ hc'0, mul_comm] at ht4
  have := hT t htT x (by linarith) hx2.le
  linarith

end LiuLiuLam.Internal.ThmAC

end
