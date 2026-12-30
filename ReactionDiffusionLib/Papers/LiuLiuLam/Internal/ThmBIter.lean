/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmBBox

/-!
# Theorem B: the iteration on cones

Tools for Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with
three species* (arXiv:1910.04217v2), Theorem B, p. 6 (second claim). `GoodLower w m α₀ β₀`: for
every cone `αt ≤ x ≤ βt` strictly inside `α₀t ≤ x ≤ β₀t`, eventually `w ≥ m` there.

* `box_in_cone`: boxes of fixed size around points of a smaller cone lie in a larger cone;
* `upper_of_good`: a lower bound `v ≥ m` and `w_t − D w_xx ≤ ρ w (1 − a v − w)` give
  `w ≤ max (1 − am) 0 + ε` on smaller cones (`box_upper`);
* `lower_of_good`: upper bounds `v₁, v₂ ≤ M` and `w_t − D w_xx ≥ ρ w (1 − a₁v₁ − a₂v₂ − w)`, with a
  positive lower bound for `w`, give `w ≥ 1 − (a₁ + a₂)M − ε` (`box_lower`);
* `goodLower_all`: the iteration `m ↦ 1 − s(1 − m)` (`0 ≤ s < 1`) gives every `m < 1`.
-/

public section

namespace LiuLiuLam.Internal.ThmB

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Comparison

/-- Eventual lower bound `m` on every cone strictly inside `α₀t ≤ x ≤ β₀t`. -/
@[expose] def GoodLower (w : ℝ → ℝ → ℝ) (m α₀ β₀ : ℝ) : Prop :=
  ∀ α β, α₀ < α → β < β₀ → ∃ T : ℝ, ∀ t, T ≤ t → ∀ x, α * t ≤ x → x ≤ β * t → m ≤ w t x

/-- Eventual upper bound `M` for `v₁, v₂` on every cone strictly inside `α₀t ≤ x ≤ β₀t`. -/
@[expose] def GoodUpper (v₁ v₂ : ℝ → ℝ → ℝ) (M α₀ β₀ : ℝ) : Prop :=
  ∀ α β, α₀ < α → β < β₀ → ∃ T : ℝ, ∀ t, T ≤ t → ∀ x, α * t ≤ x → x ≤ β * t →
    v₁ t x ≤ M ∧ v₂ t x ≤ M

theorem GoodLower.mono {w : ℝ → ℝ → ℝ} {m m' α₀ β₀ : ℝ} (h : GoodLower w m α₀ β₀)
    (hm : m' ≤ m) : GoodLower w m' α₀ β₀ := fun α β hα hβ => by
  obtain ⟨T, hT⟩ := h α β hα hβ
  exact ⟨T, fun t ht x h1 h2 => hm.trans (hT t ht x h1 h2)⟩

theorem GoodUpper.mono {v₁ v₂ : ℝ → ℝ → ℝ} {M M' α₀ β₀ : ℝ} (h : GoodUpper v₁ v₂ M α₀ β₀)
    (hM : M ≤ M') : GoodUpper v₁ v₂ M' α₀ β₀ := fun α β hα hβ => by
  obtain ⟨T, hT⟩ := h α β hα hβ
  exact ⟨T, fun t ht x h1 h2 => ⟨(hT t ht x h1 h2).1.trans hM, (hT t ht x h1 h2).2.trans hM⟩⟩

theorem goodLower_zero {w : ℝ → ℝ → ℝ} (hw : ∀ t, 0 ≤ t → ∀ x, 0 ≤ w t x) (α₀ β₀ : ℝ) :
    GoodLower w 0 α₀ β₀ := fun _ _ _ _ => ⟨0, fun t ht x _ _ => hw t ht x⟩

/-- **Boxes in cones.** -/
theorem box_in_cone {α' α β β' τ L T : ℝ} (hα : α' < α) (hβ : β < β') (hτ : 0 < τ) :
    ∃ T' : ℝ, ∀ t, T' ≤ t → ∀ x, α * t ≤ x → x ≤ β * t → 0 ≤ t - τ ∧
      ∀ p ∈ boxC (t - τ) τ x L, T ≤ p.1 ∧ α' * p.1 ≤ p.2 ∧ p.2 ≤ β' * p.1 := by
  set A := (L + |α'| * (τ + 1)) / (α - α') with hA
  set B := (L + |β'| * (τ + 1)) / (β' - β) with hB
  refine ⟨max (max (|T| + τ) A) B, fun t ht x hx1 hx2 => ?_⟩
  have ht1 : |T| + τ ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have htA : A ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have htB : B ≤ t := (le_max_right _ _).trans ht
  have hA' : L + |α'| * (τ + 1) ≤ t * (α - α') := by
    rwa [hA, div_le_iff₀ (by linarith)] at htA
  have hB' : L + |β'| * (τ + 1) ≤ t * (β' - β) := by
    rwa [hB, div_le_iff₀ (by linarith)] at htB
  refine ⟨by linarith [abs_nonneg T], fun p hp => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  have hpt : |p.1 - t| ≤ τ + 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have e1 : α' * (p.1 - t) ≤ |α'| * (τ + 1) := by
    calc α' * (p.1 - t) ≤ |α' * (p.1 - t)| := le_abs_self _
      _ = |α'| * |p.1 - t| := abs_mul _ _
      _ ≤ |α'| * (τ + 1) := mul_le_mul_of_nonneg_left hpt (abs_nonneg _)
  have e2 : -(β' * (p.1 - t)) ≤ |β'| * (τ + 1) := by
    calc -(β' * (p.1 - t)) ≤ |β' * (p.1 - t)| := neg_le_abs _
      _ = |β'| * |p.1 - t| := abs_mul _ _
      _ ≤ |β'| * (τ + 1) := mul_le_mul_of_nonneg_left hpt (abs_nonneg _)
  refine ⟨by linarith [le_abs_self T], by nlinarith, by nlinarith⟩

/-- `HasC21` of an uncurried function, with the `deriv` derivatives. -/
abbrev HasC21d (w : ℝ → ℝ → ℝ) (O : Set (ℝ × ℝ)) : Prop :=
  HasC21 (Function.uncurry w) (fun p => deriv (fun s => w s p.2) p.1)
    (fun p => deriv (w p.1) p.2) (fun p => deriv (deriv (w p.1)) p.2) O

theorem boxO_subset_Ioi {t₀ τ x₀ L : ℝ} (h : 0 ≤ t₀) :
    boxO t₀ τ x₀ L ⊆ Ioi 0 ×ˢ univ := fun _ hp => ⟨lt_of_le_of_lt h hp.1.1, trivial⟩

theorem boxC_subset_Ici {t₀ τ x₀ L : ℝ} (h : 0 ≤ t₀) :
    boxC t₀ τ x₀ L ⊆ Ici 0 ×ˢ univ := fun _ hp => ⟨h.trans hp.1.1, trivial⟩

/-- **Upper bound from a lower bound of the competitor.** -/
theorem upper_of_good {D ρ a m ε α₀ β₀ : ℝ} (hD : 0 < D) (hρ : 0 < ρ) (ha : 0 ≤ a)
    (hε : 0 < ε) {w v : ℝ → ℝ → ℝ} (hw : HasC21d w (Ioi 0 ×ˢ univ))
    (hwc : ContinuousOn (Function.uncurry w) (Ici 0 ×ˢ univ))
    (h01 : ∀ t, 0 ≤ t → ∀ x, 0 ≤ w t x ∧ w t x ≤ 1)
    (hineq : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), deriv (fun s => w s p.2) p.1 -
      D * deriv (deriv (w p.1)) p.2 ≤ ρ * w p.1 p.2 * (1 - a * v p.1 p.2 - w p.1 p.2))
    (hgood : GoodLower v m α₀ β₀) :
    ∀ α β, α₀ < α → β < β₀ → ∃ T : ℝ, ∀ t, T ≤ t → ∀ x, α * t ≤ x → x ≤ β * t →
      w t x ≤ max (1 - a * m) 0 + ε := by
  obtain ⟨τ, hτ, L, hL, hbox⟩ := box_upper hD hρ hε
  intro α β hα hβ
  obtain ⟨T, hT⟩ := hgood ((α₀ + α) / 2) ((β + β₀) / 2) (by linarith) (by linarith)
  obtain ⟨T', hT'⟩ := box_in_cone (α' := (α₀ + α) / 2) (β' := (β + β₀) / 2) (T := T) (L := L)
    (by linarith : (α₀ + α) / 2 < α) (by linarith : β < (β + β₀) / 2) hτ
  refine ⟨T', fun t ht x hx1 hx2 => ?_⟩
  obtain ⟨ht0, hin⟩ := hT' t ht x hx1 hx2
  have key := hbox (1 - a * m) (t - τ) x (Function.uncurry w) _ _ _
    (hw.mono (boxO_subset_Ioi ht0)) (hwc.mono (boxC_subset_Ici ht0))
    (fun p hp => h01 p.1 (ht0.trans hp.1.1) p.2)
    (fun p hp => by
      obtain ⟨h1, h2, h3⟩ := hin p (boxO_subset _ _ _ _ hp)
      have hv := hT p.1 h1 p.2 h2 h3
      have h4 := hineq p (boxO_subset_Ioi ht0 hp)
      have h5 := (h01 p.1 (ht0.trans (le_of_lt hp.1.1)) p.2).1
      have h6 : 0 ≤ ρ * w p.1 p.2 := mul_nonneg hρ.le h5
      have h7 := mul_le_mul_of_nonneg_left hv ha
      have h8 : ρ * w p.1 p.2 * (1 - a * v p.1 p.2 - w p.1 p.2) ≤
          ρ * w p.1 p.2 * (1 - a * m - w p.1 p.2) :=
        mul_le_mul_of_nonneg_left (by linarith) h6
      rw [show Function.uncurry w p = w p.1 p.2 from rfl]
      linarith)
  simpa [Function.uncurry_apply_pair] using key

/-- **Lower bound from upper bounds of the competitors.** -/
theorem lower_of_good {D ρ a₁ a₂ M m₀ ε α₀ β₀ : ℝ} (hD : 0 < D) (hρ : 0 < ρ) (ha₁ : 0 ≤ a₁)
    (ha₂ : 0 ≤ a₂) (hm₀ : 0 < m₀) (hε : 0 < ε) {w v₁ v₂ : ℝ → ℝ → ℝ}
    (hw : HasC21d w (Ioi 0 ×ˢ univ))
    (hwc : ContinuousOn (Function.uncurry w) (Ici 0 ×ˢ univ))
    (h01 : ∀ t, 0 ≤ t → ∀ x, 0 ≤ w t x ∧ w t x ≤ 1)
    (hineq : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
      ρ * w p.1 p.2 * (1 - a₁ * v₁ p.1 p.2 - a₂ * v₂ p.1 p.2 - w p.1 p.2) ≤
        deriv (fun s => w s p.2) p.1 - D * deriv (deriv (w p.1)) p.2)
    (hgood : GoodLower w m₀ α₀ β₀) (hup : GoodUpper v₁ v₂ M α₀ β₀) :
    GoodLower w (1 - (a₁ + a₂) * M - ε) α₀ β₀ := by
  obtain ⟨τ, hτ, L, hL, hbox⟩ := box_lower (k := 1 - (a₁ + a₂) * M) hD hρ hm₀ hε
  intro α β hα hβ
  obtain ⟨T₁, hT₁⟩ := hgood ((α₀ + α) / 2) ((β + β₀) / 2) (by linarith) (by linarith)
  obtain ⟨T₂, hT₂⟩ := hup ((α₀ + α) / 2) ((β + β₀) / 2) (by linarith) (by linarith)
  obtain ⟨T', hT'⟩ := box_in_cone (α' := (α₀ + α) / 2) (β' := (β + β₀) / 2)
    (T := max T₁ T₂) (L := L)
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
      obtain ⟨hv₁, hv₂⟩ := hT₂ p.1 ((le_max_right _ _).trans h1) p.2 h2 h3
      have h4 := hineq p (boxO_subset_Ioi ht0 hp)
      have h5 := (h01 p.1 (ht0.trans (le_of_lt hp.1.1)) p.2).1
      have h6 : 0 ≤ ρ * w p.1 p.2 := mul_nonneg hρ.le h5
      have h7 := mul_le_mul_of_nonneg_left hv₁ ha₁
      have h8 := mul_le_mul_of_nonneg_left hv₂ ha₂
      have h9 : ρ * w p.1 p.2 * (1 - (a₁ + a₂) * M - w p.1 p.2) ≤
          ρ * w p.1 p.2 * (1 - a₁ * v₁ p.1 p.2 - a₂ * v₂ p.1 p.2 - w p.1 p.2) :=
        mul_le_mul_of_nonneg_left (by linarith) h6
      rw [show Function.uncurry w p = w p.1 p.2 from rfl]
      linarith)
  simpa [Function.uncurry_apply_pair] using key

/-- **The iteration.** -/
theorem goodLower_all {w : ℝ → ℝ → ℝ} {s m₀ α₀ β₀ : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hm₀ : m₀ ≤ 1) (hw0 : ∀ t, 0 ≤ t → ∀ x, 0 ≤ w t x) (h0 : GoodLower w m₀ α₀ β₀)
    (hstep : ∀ m, 0 ≤ m → m ≤ 1 → GoodLower w m α₀ β₀ → ∀ ε > (0 : ℝ),
      GoodLower w (1 - s * (1 - m) - ε) α₀ β₀) :
    ∀ m < 1, GoodLower w m α₀ β₀ := by
  have hind : ∀ n : ℕ, ∀ ε > (0 : ℝ), GoodLower w (1 - s ^ n * (1 - m₀) - ε) α₀ β₀ := by
    intro n
    induction n with
    | zero => exact fun ε hε => h0.mono (by simp; linarith)
    | succ n ih =>
      intro ε hε
      set m := max (1 - s ^ n * (1 - m₀) - ε / 2) 0 with hm
      have hsn : 0 ≤ s ^ n * (1 - m₀) := mul_nonneg (pow_nonneg hs0 n) (by linarith)
      have hgood : GoodLower w m α₀ β₀ := by
        rcases le_total (1 - s ^ n * (1 - m₀) - ε / 2) 0 with h | h
        · rw [hm, max_eq_right h]; exact goodLower_zero hw0 α₀ β₀
        · rw [hm, max_eq_left h]; exact ih (ε / 2) (by linarith)
      have hm1 : m ≤ 1 := max_le (by linarith) zero_le_one
      refine (hstep m (le_max_right _ _) hm1 hgood (ε / 2) (by linarith)).mono ?_
      have h1 : 1 - m ≤ s ^ n * (1 - m₀) + ε / 2 := by
        have := le_max_left (1 - s ^ n * (1 - m₀) - ε / 2) 0; linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hs0
      have h3 : s * (ε / 2) ≤ ε / 2 := by nlinarith
      rw [pow_succ]
      nlinarith
  intro m hm
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < (1 - m) / (2 * (2 - m₀)) by
    apply div_pos <;> linarith) hs1
  refine (hind n ((1 - m) / 2) (by linarith)).mono ?_
  have h2 : 0 < 2 - m₀ := by linarith
  have h3 : s ^ n * (1 - m₀) ≤ s ^ n * (2 - m₀) :=
    mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hs0 n)
  have h4 : s ^ n * (2 - m₀) < (1 - m) / 2 := by
    have := mul_lt_mul_of_pos_right hn h2
    rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ h2.ne'] at this
  linarith

end LiuLiuLam.Internal.ThmB

end
