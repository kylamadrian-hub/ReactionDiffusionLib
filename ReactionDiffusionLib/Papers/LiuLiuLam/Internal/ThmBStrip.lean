/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmBIter

/-!
# Theorem B: the minimum principle between the cone and a window

Tool for Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with
three species* (arXiv:1910.04217v2), Theorem B, p. 6. A positive supersolution of
`w_t − D w_xx = ρ w (μ − w)` with `w ≥ κ` on the cone `|x| ≤ c₁t` and `w ≥ δ` on the window
`c′t − 1 < x < c′t` (`c₁ < c′`) is bounded below by a positive constant on
`−c₁t ≤ x ≤ c′t − 1/2` (`strip_lower`): the constant `min(δ, κ, μ, m₀)` is a subsolution on the
moving strip `c₁t < x < c′t − 1/2` (`m₀` the minimum of `w(T₀, ·)` on the initial slice).
-/

public section

namespace LiuLiuLam.Internal.ThmB

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Comparison
  GirardinLam.Internal

/-- **Lower bound on the strip between the cone and the window.** -/
theorem strip_lower {D ρ μ c₁ c' κ δ T₁ T₂ : ℝ} (hD : 0 < D) (hρ : 0 < ρ) (hμ : 0 < μ)
    (hκ : 0 < κ) (hδ : 0 < δ) (hc₁ : 0 < c₁) (hc : c₁ < c') {w : ℝ → ℝ → ℝ}
    (hw : HasC21d w (Ioi 0 ×ˢ univ))
    (hwc : ContinuousOn (Function.uncurry w) (Ici 0 ×ˢ univ))
    (h01 : ∀ t, 0 ≤ t → ∀ x, 0 ≤ w t x ∧ w t x ≤ 1) (hpos : ∀ t, 0 < t → ∀ x, 0 < w t x)
    (hsup : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), ρ * w p.1 p.2 * (μ - w p.1 p.2) ≤
      deriv (fun s => w s p.2) p.1 - D * deriv (deriv (w p.1)) p.2)
    (hcone : ∀ t, T₂ ≤ t → ∀ x, |x| ≤ c₁ * t → κ ≤ w t x)
    (hwin : ∀ t, T₁ ≤ t → ∀ x, c' * t - 1 < x → x < c' * t → δ ≤ w t x) :
    ∃ δ' > (0 : ℝ), ∃ T : ℝ, ∀ t, T ≤ t → ∀ x, -(c₁ * t) ≤ x → x ≤ c' * t - 1 / 2 →
      δ' ≤ w t x := by
  set T₀ := max (max T₁ T₂) 1 with hT₀
  have hT₀1 : 1 ≤ T₀ := le_max_right _ _
  have hT₀0 : 0 < T₀ := by linarith
  have hT₁ : T₁ ≤ T₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hT₂ : T₂ ≤ T₀ := (le_max_right _ _).trans (le_max_left _ _)
  -- minimum on the initial slice
  have hsl : ContinuousOn (fun x => w T₀ x) (Icc (c₁ * T₀) (c' * T₀)) :=
    (hwc.comp (Continuous.prodMk_right T₀).continuousOn
      (fun x _ => ⟨hT₀0.le, trivial⟩)).mono (subset_univ _)
  obtain ⟨xm, hxm, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 (by nlinarith)) hsl
  set m₀ := w T₀ xm with hm₀
  have hm₀0 : 0 < m₀ := hpos T₀ hT₀0 xm
  set δ' := min (min δ κ) (min μ m₀) with hδ'
  have hδ'0 : 0 < δ' := lt_min (lt_min hδ hκ) (lt_min hμ hm₀0)
  have hδ'δ : δ' ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ'κ : δ' ≤ κ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ'μ : δ' ≤ μ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ'm : δ' ≤ m₀ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ', hδ'0, T₀, fun t ht x hx1 hx2 => ?_⟩
  rcases le_or_gt x (c₁ * t) with hxc | hxc
  · exact hδ'κ.trans (hcone t (hT₂.trans ht) x (abs_le.2 ⟨hx1, hxc⟩))
  -- the strip
  set Dm : Set (ℝ × ℝ) := {p | T₀ < p.1} ∩ ({p | c₁ * p.1 < p.2} ∩ {p | p.2 < c' * p.1 - 1 / 2})
    with hDm
  set C : Set (ℝ × ℝ) := {p | T₀ ≤ p.1} ∩ ({p | c₁ * p.1 ≤ p.2} ∩ {p | p.2 ≤ c' * p.1 - 1 / 2})
    with hC
  have hDo : IsOpen Dm := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt (by fun_prop) continuous_snd).inter (isOpen_lt continuous_snd (by fun_prop)))
  have hCc : IsClosed C := (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le (by fun_prop) continuous_snd).inter (isClosed_le continuous_snd (by fun_prop)))
  have hDC : Dm ⊆ C := fun p hp => by
    obtain ⟨h1, h2, h3⟩ := hp
    simp only [hC, mem_inter_iff, mem_ofPred_eq] at h1 h2 h3 ⊢
    exact ⟨h1.le, h2.le, h3.le⟩
  have hDt : Dm ⊆ {p | T₀ < p.1} := fun p hp => hp.1
  have hDs : Dm ⊆ Ioi 0 ×ˢ univ := fun p hp => ⟨hT₀0.trans hp.1, trivial⟩
  have hCs : C ⊆ Ici 0 ×ˢ univ := fun p hp => ⟨hT₀0.le.trans hp.1, trivial⟩
  set f : ℝ × ℝ → ℝ → ℝ := fun _ z => ρ * z * (μ - z) with hf
  have hsub : IsGenSubD D (fun _ => 0) f (fun _ => δ') Dm :=
    isGenSubD_const hDo fun p _ => by
      simp only [hf]; exact mul_nonneg (mul_nonneg hρ.le hδ'0.le) (by linarith)
  have hsupw : IsGenSuperD D (fun _ => 0) f (Function.uncurry w) Dm :=
    isGenSuperD_of_isClassicalSuperD hDo ⟨_, _, _, hw.mono hDs, fun p hp => by
      simp only [parabolicOpD, hf]
      have := hsup p (hDs hp)
      rw [show Function.uncurry w p = w p.1 p.2 from rfl]
      linarith⟩
  have key := scalar_comparisonD_closed (t₀ := T₀) (T₁ := t) hD.le hDo hDt hDC hCc
    (lip_logistic_const ρ μ Dm) continuousOn_const (hwc.mono (inter_subset_left.trans hCs))
    ⟨max δ' 1, fun p hp => ⟨by rw [abs_of_pos hδ'0]; exact le_max_left _ _, by
      have h := h01 p.1 (hT₀0.le.trans hp.1.1) p.2
      rw [show Function.uncurry w p = w p.1 p.2 from rfl, abs_of_nonneg h.1]
      exact h.2.trans (le_max_right _ _)⟩⟩
    hsub hsupw (fun p hp hpD hpT => by
      obtain ⟨h1, h2, h3⟩ := hp
      simp only [mem_ofPred_eq] at h1 h2 h3
      change δ' ≤ w p.1 p.2
      by_cases e1 : T₀ < p.1
      · by_cases e2 : c₁ * p.1 < p.2
        · have e3 : p.2 = c' * p.1 - 1 / 2 := by
            by_contra hne
            exact hpD ⟨e1, e2, lt_of_le_of_ne h3 hne⟩
          exact hδ'δ.trans (hwin p.1 (hT₁.trans h1) p.2 (by linarith) (by linarith))
        · have e3 : p.2 = c₁ * p.1 := le_antisymm (not_lt.1 e2) h2
          refine hδ'κ.trans (hcone p.1 (hT₂.trans h1) p.2 (abs_le.2 ⟨?_, e3.le⟩))
          have : 0 ≤ c₁ * p.1 := mul_nonneg hc₁.le (by linarith)
          linarith
      · have e3 : p.1 = T₀ := le_antisymm (not_lt.1 e1) h1
        have hp2 : p.2 ∈ Icc (c₁ * T₀) (c' * T₀) := ⟨by rw [← e3]; exact h2, by
          rw [← e3]; linarith⟩
        rw [e3]
        exact hδ'm.trans (hmin hp2))
  exact key (t, x) ⟨ht, hxc.le, hx2⟩ le_rfl

end LiuLiuLam.Internal.ThmB

end
