/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.KPPAhead
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmBFinal
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.SatisfiesHc1c2
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.SHatNlp
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.HatLlwSpeeds
public import ReactionDiffusionLib.Spreading.UpperSpeedSet

/-!
# Theorem 1.2 of part III: the parts ahead of the fronts

Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
species* (arXiv:1910.04217v2), Theorem 1.2, pp. 3–4. Proved here (`thm1_2_partial`), for every
bounded classical solution under the hypotheses of `LiuLiuLam.III.thm1_2`:

* `c̄₃ ≤ σ₃(λ)` (exponential barrier with rate `min(λ, √(r₃/d₃))`);
* `ŝ_nlp(c₁) < c₁` for `c₁ = 2√(d₁r₁) > 2` (`sHatNlp_lt`), and `σ₃(λ) < ŝ_nlp(c₁)` (hypothesis);
* `(u₁, u₂) → (0, 0)` on `x > (c₁ + ε)t` (`u₁` spreads at most at `c₁`, `u₂` at most at `2`);
* `u₃ → 0` on `x > c₀t` for `c₀ > c̄₃` (definition of `upperSpeedSet`).

`thm1_2_of_zones`: the conclusion follows from these and the two zone limits of (1.8)
(`(u₁, u₂) → (1, 0)` on `(c₂ + ε)t < x < (c₁ − ε)t`, `→ (0, 1)` on `c₀t < x < (c₂ − ε)t`),
which are `thm1_2_mid` (`Thm12Left`) and `thm1_2_back` (`Thm12Back`); the full theorem is
assembled in `Thm12Left` (`thm1_2_internal`).
-/

public section

namespace LiuLiuLam.Internal.ThmB

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  ReactionDiffusionLib.Comparison ReactionDiffusionLib.Spreading LiuLiuLam.III
open scoped ENNReal

theorem speed_sqrt {d r : ℝ} (hd : 0 < d) (hr : 0 < r) :
    d * Real.sqrt (r / d) + r / Real.sqrt (r / d) = 2 * Real.sqrt (d * r) := by
  have h1 : 0 < Real.sqrt (r / d) := Real.sqrt_pos.2 (by positivity)
  have h2 : Real.sqrt (r / d) ^ 2 = r / d := Real.sq_sqrt (by positivity)
  have h3 : Real.sqrt (d * r) = d * Real.sqrt (r / d) := by
    rw [show d * r = (d * Real.sqrt (r / d)) ^ 2 by rw [mul_pow, h2]; field_simp,
      Real.sqrt_sq (by positivity)]
  rw [h3]
  field_simp
  rw [h2]; field_simp; ring

/-- `ŝ_nlp(c₁) < c₁` for `c₁ > 2`, `0 < a < 1`. -/
theorem sHatNlp_lt {a c₁ : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (hc : 2 < c₁) : sHatNlp a c₁ < c₁ := by
  have hsa : Real.sqrt a < 1 := by
    rw [Real.sqrt_lt' one_pos]; simpa using ha₁
  have hsa2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha₀.le
  have hsa0 : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  unfold sHatNlp
  split_ifs with h
  · set y := c₁ / 2 - Real.sqrt a with hy
    have hy0 : 0 < y := by rw [hy]; linarith
    rw [add_div' _ _ _ hy0.ne', div_lt_iff₀ hy0]
    have : c₁ = 2 * y + 2 * Real.sqrt a := by rw [hy]; ring
    rw [this]
    nlinarith
  · have : Real.sqrt (1 - a) < 1 := by
      rw [Real.sqrt_lt' one_pos]; linarith
    linarith

/-- Rate and speed of the barrier for `u₃` under `(H_λ)`. -/
theorem exists_rate {d₃ r₃ : ℝ} {lam : ℝ≥0∞} {g : ℝ → ℝ} (hd₃ : 0 < d₃) (hr₃ : 0 < r₃)
    (hlam : 0 < lam) (hg1 : ∀ x, g x ≤ 1)
    (hH : if lam = ∞ then g ≠ 0 ∧ HasCompactSupport g
      else (∀ x, 0 < g x) ∧ LiuLiuLam.II.simExpAtTop g lam.toReal) :
    ∃ μ > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧ (∀ x, g x ≤ C * exp (-(μ * x))) ∧
      d₃ * μ + r₃ / μ = sigma3 d₃ r₃ lam := by
  set μ₀ := Real.sqrt (r₃ / d₃) with hμ₀
  have hμ₀0 : 0 < μ₀ := Real.sqrt_pos.2 (by positivity)
  by_cases htop : lam = ∞
  · rw [ite_eq_left htop] at hH
    obtain ⟨R, hR⟩ := exists_eq_zero_of_hasCompactSupport hH.2
    refine ⟨μ₀, hμ₀0, exp (μ₀ * R), (exp_pos _).le, init_le_of_support hμ₀0 hg1 hR, ?_⟩
    rw [speed_sqrt hd₃ hr₃, sigma3, ite_eq_right (by rw [htop]; exact not_top_lt)]
  · rw [ite_eq_right htop] at hH
    have hℓ : 0 < lam.toReal := ENNReal.toReal_pos hlam.ne' htop
    by_cases hlt : lam < ENNReal.ofReal μ₀
    · have hℓμ : lam.toReal < μ₀ := by
        rwa [← ENNReal.ofReal_toReal htop, ENNReal.ofReal_lt_ofReal_iff hμ₀0] at hlt
      obtain ⟨C, hC, hgC⟩ := init_le_of_simExp hℓ le_rfl hg1 hH.2
      exact ⟨lam.toReal, hℓ, C, hC, hgC, by rw [sigma3, ite_eq_left hlt]⟩
    · have hℓμ : μ₀ ≤ lam.toReal := by
        rw [not_lt, ← ENNReal.ofReal_toReal htop,
          ENNReal.ofReal_le_ofReal_iff hℓ.le] at hlt
        exact hlt
      obtain ⟨C, hC, hgC⟩ := init_le_of_simExp hμ₀0 hℓμ hg1 hH.2
      exact ⟨μ₀, hμ₀0, C, hC, hgC, by rw [speed_sqrt hd₃ hr₃, sigma3, ite_eq_right hlt]⟩

/-- **Theorem 1.2 of part III, the parts ahead of the fronts.** -/
theorem thm1_2_partial {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℝ} {lam : ℝ≥0∞}
    {u₀ : Fin 3 → ℝ → ℝ} {u : Fin 3 → ℝ → ℝ → ℝ}
    (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃) (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃)
    (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂)
    (hdr₁ : 1 < d₁ * r₁) (ha₂₁₁ : a₂₁ < 1)
    (hlam : 0 < lam) (hH : SatisfiesH lam u₀)
    (hσ : sigma3 d₃ r₃ lam < sHatNlp a₂₁ (2 * Real.sqrt (d₁ * r₁)))
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u) :
    (∀ c > sigma3 d₃ r₃ lam, ∃ c' ∈ upperSpeedSet (u 2), c' < c) ∧
    (sHatNlp a₂₁ (2 * Real.sqrt (d₁ * r₁)) < 2 * Real.sqrt (d₁ * r₁) ∧
      sigma3 d₃ r₃ lam < sHatNlp a₂₁ (2 * Real.sqrt (d₁ * r₁))) ∧
    (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (2 * Real.sqrt (d₁ * r₁) + ε) * t < x →
      |u 0 t x| + |u 1 t x| ≤ η) ∧
    (∀ c₀ : ℝ, (∃ c' ∈ upperSpeedSet (u 2), c' < c₀) → ∀ η > (0 : ℝ),
      ∀ᶠ t in atTop, ∀ x, c₀ * t < x → |u 2 t x| ≤ η) := by
  obtain ⟨hmem, -⟩ := sol_mem hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hH.1 hsol
  have hC : ∀ i, HasC21d (u i) (Ioi 0 ×ˢ univ) := fun i => lvn_hasC21 hsol i
  have hcont : ∀ i, ContinuousOn (Function.uncurry (u i)) (Ici 0 ×ˢ univ) := fun i => (hsol i).1
  have hinit : ∀ i x, u i 0 x = u₀ i x := fun i x => (hsol i).2.2.2.1 x
  have hc₁ : 2 < 2 * Real.sqrt (d₁ * r₁) := by
    have : 1 < Real.sqrt (d₁ * r₁) := by rw [Real.lt_sqrt zero_le_one]; simpa using hdr₁
    linarith
  -- `u₃`
  obtain ⟨μ, hμ, C, hC0, hgC, hspeed⟩ := exists_rate hd₃ hr₃ hlam (fun x => (hH.1 2).2 x |>.2)
    hH.2.2
  have hb3 := exp_ahead (w := u 2) hd₃ hr₃ hμ hC0 (hC 2) (hcont 2) (hmem 2) (fun p hp => by
      rw [sol_eq₂ hsol p hp]
      have h0 := hmem 0 p.1 (le_of_lt hp.1) p.2
      have h1 := hmem 1 p.1 (le_of_lt hp.1) p.2
      have h2 := hmem 2 p.1 (le_of_lt hp.1) p.2
      have := mul_nonneg ha₃₁.le h0.1
      have := mul_nonneg ha₃₂.le h1.1
      exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hr₃.le h2.1))
    (fun x => by rw [hinit]; exact hgC x)
  rw [hspeed] at hb3
  have hσ0 : 0 < sigma3 d₃ r₃ lam := by rw [← hspeed]; positivity
  refine ⟨fun c hc => ⟨(sigma3 d₃ r₃ lam + c) / 2, ⟨by linarith, fun η hη =>
      eventually_le_of_exp hμ hC0 (by linarith) hη hb3⟩, by linarith⟩,
    ⟨sHatNlp_lt ha₂₁ ha₂₁₁ hc₁, hσ⟩, fun ε hε η hη => ?_, fun c₀ ⟨c', hc', hc'c₀⟩ η hη => ?_⟩
  · -- `u₁` and `u₂` ahead of `c₁`
    obtain ⟨R₀, hR₀⟩ := exists_eq_zero_of_hasCompactSupport (hH.2.1 0 (by decide)).2
    obtain ⟨R₁, hR₁⟩ := exists_eq_zero_of_hasCompactSupport (hH.2.1 1 (by decide)).2
    set μ₁ := Real.sqrt (r₁ / d₁) with hμ₁
    have hμ₁0 : 0 < μ₁ := Real.sqrt_pos.2 (by positivity)
    have hb0 := exp_ahead (w := u 0) hd₁ hr₁ hμ₁0 (exp_pos (μ₁ * R₀)).le (hC 0) (hcont 0)
      (hmem 0) (fun p hp => by
        rw [sol_eq₀ hsol p hp]
        have h0 := hmem 0 p.1 (le_of_lt hp.1) p.2
        have h1 := hmem 1 p.1 (le_of_lt hp.1) p.2
        have h2 := hmem 2 p.1 (le_of_lt hp.1) p.2
        have := mul_nonneg ha₁₂.le h1.1
        have := mul_nonneg ha₁₃.le h2.1
        exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hr₁.le h0.1))
      (fun x => by
        rw [hinit]
        exact init_le_of_support hμ₁0 (fun x => ((hH.1 0).2 x).2) (fun x hx => hR₀ x hx) x)
    rw [speed_sqrt hd₁ hr₁] at hb0
    have hb1 := exp_ahead (w := u 1) (D := 1) (ρ := 1) one_pos one_pos one_pos
      (exp_pos (1 * R₁)).le (by simpa using hC 1) (hcont 1) (hmem 1) (fun p hp => by
        have e := sol_eq₁ hsol p hp
        have h0 := hmem 0 p.1 (le_of_lt hp.1) p.2
        have h1 := hmem 1 p.1 (le_of_lt hp.1) p.2
        have h2 := hmem 2 p.1 (le_of_lt hp.1) p.2
        have := mul_nonneg ha₂₁.le h0.1
        have := mul_nonneg ha₂₃.le h2.1
        have h3 : 1 * u 1 p.1 p.2 * (1 - a₂₁ * u 0 p.1 p.2 - u 1 p.1 p.2 - a₂₃ * u 2 p.1 p.2) ≤
            1 * u 1 p.1 p.2 * (1 - u 1 p.1 p.2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith [h1.1])
        linarith)
      (fun x => by
        rw [hinit]
        exact init_le_of_support one_pos (fun x => ((hH.1 1).2 x).2) (fun x hx => hR₁ x hx) x)
    have e2 : (1 : ℝ) * 1 + 1 / 1 = 2 := by norm_num
    rw [e2] at hb1
    filter_upwards [eventually_le_of_exp hμ₁0 (exp_pos _).le
        (by linarith : 2 * Real.sqrt (d₁ * r₁) < 2 * Real.sqrt (d₁ * r₁) + ε)
        (by linarith : (0 : ℝ) < η / 2) hb0,
      eventually_le_of_exp one_pos (exp_pos _).le
        (by linarith : (2 : ℝ) < 2 * Real.sqrt (d₁ * r₁) + ε)
        (by linarith : (0 : ℝ) < η / 2) hb1, eventually_ge_atTop 0] with t h0 h1 ht x hx
    rw [abs_of_nonneg (hmem 0 t ht x).1, abs_of_nonneg (hmem 1 t ht x).1]
    linarith [h0 x hx, h1 x hx]
  · -- `u₃` ahead of `c₀ > c̄₃`
    filter_upwards [hc'.2 η hη, eventually_ge_atTop 0] with t h ht x hx
    rw [abs_of_nonneg (hmem 2 t ht x).1]
    exact h x (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc'c₀.le ht) hx)

/-- **Reduction of Theorem 1.2** to the two zone limits of (1.8). -/
theorem thm1_2_of_zones {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℝ} {lam : ℝ≥0∞}
    {u₀ : Fin 3 → ℝ → ℝ} {u : Fin 3 → ℝ → ℝ → ℝ}
    (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃) (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃)
    (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂)
    (hdr₁ : 1 < d₁ * r₁) (ha₂₁₁ : a₂₁ < 1)
    (hlam : 0 < lam) (hH : SatisfiesH lam u₀)
    (hσ : sigma3 d₃ r₃ lam < sHatNlp a₂₁ (2 * Real.sqrt (d₁ * r₁)))
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hmid : ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x,
      (sHatNlp a₂₁ (2 * Real.sqrt (d₁ * r₁)) + ε) * t < x →
      x < (2 * Real.sqrt (d₁ * r₁) - ε) * t → |u 0 t x - 1| + |u 1 t x| ≤ η)
    (hback : ∀ c₀ : ℝ, (∃ c' ∈ upperSpeedSet (u 2), c' < c₀) → ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ),
      ∀ᶠ t in atTop, ∀ x, c₀ * t < x → x < (sHatNlp a₂₁ (2 * Real.sqrt (d₁ * r₁)) - ε) * t →
        |u 0 t x| + |u 1 t x - 1| ≤ η) :
    (∀ c > sigma3 d₃ r₃ lam, ∃ c' ∈ upperSpeedSet (u 2), c' < c) ∧
      SatisfiesHc1c2 d₃ r₃ (2 * Real.sqrt (d₁ * r₁)) (sHatNlp a₂₁ (2 * Real.sqrt (d₁ * r₁))) lam
        u₀ u := by
  obtain ⟨h1, h2, h3, h6⟩ := thm1_2_partial hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hdr₁
    ha₂₁₁ hlam hH hσ hsol
  exact ⟨h1, h2, hH, h3, hmid, hback, h6⟩

end LiuLiuLam.Internal.ThmB

end
