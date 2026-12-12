/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.HeatKernelDuhamel.DiagonalArzelaAscoli

/-!
# Uniform continuity of `w`, `w_x`, `w_xx`

* `uniformContinuous_of_moduli`: a Lipschitz bound in space plus an `ε`–`δ` modulus in time
  give uniform continuity on `ℝ²`;
* `small_mw`: the time modulus of `w` tends to `0`;
* `classical_uniformContinuous`: `w`, `w_x`, `w_xx` are uniformly continuous on `ℝ²`, and `w_x`,
  `w_xx` are bounded, for a bounded classical solution whose source is `C¹` in space with Lipschitz
  derivative.
-/

public section

namespace ReactionDiffusionLib.Heat

open Set MeasureTheory Real Filter Topology Function

theorem uniformContinuous_of_moduli {f : ℝ × ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hx : ∀ t y₁ y₂, |f (t, y₁) - f (t, y₂)| ≤ L * |y₁ - y₂|)
    (ht : ∀ ε > 0, ∃ δ > 0, ∀ t₁ t₂ y, |t₁ - t₂| < δ → |f (t₁, y) - f (t₂, y)| < ε) :
    UniformContinuous f := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, h1⟩ := ht (ε / 2) (by linarith)
  refine ⟨min δ₁ (ε / (2 * (L + 1))), lt_min hδ₁ (by positivity), fun {p q} hpq => ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hpq
  have a := h1 p.1 q.1 p.2 (lt_of_lt_of_le hpq.1 (min_le_left _ _))
  have b := hx q.1 p.2 q.2
  have hb2 : L * |p.2 - q.2| ≤ L * (ε / (2 * (L + 1))) :=
    mul_le_mul_of_nonneg_left (lt_of_lt_of_le hpq.2 (min_le_right _ _)).le hL
  have hb3 : L * (ε / (2 * (L + 1))) < ε / 2 := by
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  rw [Real.dist_eq]
  calc |f p - f q| ≤ |f (p.1, p.2) - f (q.1, p.2)| + |f (q.1, p.2) - f (q.1, q.2)| :=
        abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

/-- The time modulus `L(|c| h + 2Dh/√(πDh)) + F h` tends to `0`. -/
private theorem small_mw {L c D F : ℝ} (hL : 0 ≤ L) (hD : 0 < D) :
    ∀ ε > 0, ∃ δ > 0, ∀ h, 0 < h → h < δ →
      L * (|c| * h + 2 * (D * h) / √(π * (D * h))) + F * h < ε := by
  intro ε hε
  have hc : Continuous fun h : ℝ => L * (|c| * h + 2 * √(D * h)) + F * h := by fun_prop
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.1 hc.continuousAt ε hε
  refine ⟨δ, hδ, fun h hh hhδ => ?_⟩
  have := hδc (x := h) (by rw [Real.dist_eq, sub_zero, abs_of_pos hh]; exact hhδ)
  simp only [mul_zero, Real.sqrt_zero, add_zero, Real.dist_eq, sub_zero] at this
  have hT := two_mul_div_sqrt_le (T := D * h) (by positivity)
  have h1 : L * (|c| * h + 2 * (D * h) / √(π * (D * h))) + F * h ≤
      L * (|c| * h + 2 * √(D * h)) + F * h := by gcongr
  exact lt_of_le_of_lt h1 (lt_of_le_of_lt (le_abs_self _) this)

/-- A one-sided `ε`–`δ` time modulus gives the symmetric one. -/
theorem time_modulus_symm {f : ℝ × ℝ → ℝ}
    (h : ∀ ε > 0, ∃ δ > 0, ∀ t₁ t₂ y, t₁ < t₂ → t₂ - t₁ < δ → |f (t₂, y) - f (t₁, y)| < ε) :
    ∀ ε > 0, ∃ δ > 0, ∀ t₁ t₂ y, |t₁ - t₂| < δ → |f (t₁, y) - f (t₂, y)| < ε := by
  intro ε hε
  obtain ⟨δ, hδ, hh⟩ := h ε hε
  refine ⟨δ, hδ, fun t₁ t₂ y hd => ?_⟩
  rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
  · rw [abs_sub_comm]
    exact hh t₁ t₂ y hlt (by rw [abs_sub_comm, abs_of_pos (sub_pos.2 hlt)] at hd; exact hd)
  · subst heq; simpa using hε
  · exact hh t₂ t₁ y hgt (by rw [abs_of_pos (sub_pos.2 hgt)] at hd; exact hd)

/-- **Uniform continuity of `w`, `w_x`, `w_xx`** and bounds on `w_x`, `w_xx`. -/
theorem classical_uniformContinuous {D c M F Lg Lgx : ℝ} (hD : 0 < D) {w wt wx wxx g gx : ℝ → ℝ → ℝ}
    (cw : Continuous (uncurry w)) (cwt : Continuous (uncurry wt))
    (cwx : Continuous (uncurry wx)) (cwxx : Continuous (uncurry wxx))
    (cg : Continuous (uncurry g))
    (hwt : ∀ τ x, HasDerivAt (fun τ => w τ x) (wt τ x) τ)
    (hwx : ∀ τ x, HasDerivAt (w τ) (wx τ x) x) (hwxx : ∀ τ x, HasDerivAt (wx τ) (wxx τ x) x)
    (hM : ∀ τ x, |w τ x| ≤ M) (hF : ∀ τ x, |g τ x| ≤ F)
    (heq : ∀ τ x, wt τ x = D * wxx τ x + c * wx τ x + g τ x)
    (hgL : ∀ τ x y, |g τ x - g τ y| ≤ Lg * |x - y|)
    (hgx : ∀ τ x, HasDerivAt (g τ) (gx τ x) x)
    (hgxL : ∀ τ x y, |gx τ x - gx τ y| ≤ Lgx * |x - y|) :
    UniformContinuous (uncurry w) ∧ UniformContinuous (uncurry wx) ∧
      UniformContinuous (uncurry wxx) ∧
      (∀ τ x, |wx τ x| ≤ (M + 2 * F) / √(π * D)) ∧
      (∀ τ x, |wxx τ x| ≤ ((M + 2 * F) / √(π * D) + 2 * Lg) / √(π * D)) := by
  set L := (M + 2 * F) / √(π * D)
  set L₁ := (L + 2 * Lg) / √(π * D)
  set K₂ := (L₁ + 2 * Lgx) / √(π * D)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0)
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF 0 0)
  have hLg0 : 0 ≤ Lg := by
    have := (abs_nonneg _).trans (hgL 0 1 0); norm_num at this; exact this
  have hLgx0 : 0 ≤ Lgx := by
    have := (abs_nonneg _).trans (hgxL 0 1 0); norm_num at this; exact this
  have hL0 : 0 ≤ L := by positivity
  have hL₁0 : 0 ≤ L₁ := by positivity
  have hK₂0 : 0 ≤ K₂ := by positivity
  have hsm := small_mw (L := L) (c := c) (F := F) hL0 hD
  -- `w`
  have uc0 : UniformContinuous (uncurry w) := by
    refine uniformContinuous_of_moduli hL0
      (fun t y₁ y₂ => classical_lipschitz hD cw cwt cwx cwxx cg hwt hwx hwxx hM hF heq t y₁ y₂)
      (time_modulus_symm fun ε hε => ?_)
    obtain ⟨δ, hδ, hh⟩ := hsm ε hε
    exact ⟨δ, hδ, fun t₁ t₂ y h12 hlt => lt_of_le_of_lt
      (classical_time_modulus hD cw cwt cwx cwxx cg hwt hwx hwxx hM hF heq h12 y)
      (hh _ (sub_pos.2 h12) hlt)⟩
  -- `w_x`
  have uc1 : UniformContinuous (uncurry wx) := by
    refine uniformContinuous_of_moduli hL₁0
      (fun t y₁ y₂ => classical_wx_lipschitz hD cw cwt cwx cwxx cg hwt hwx hwxx hM hF heq hgL
        t y₁ y₂) (time_modulus_symm fun ε hε => ?_)
    set δ' := ε / (4 * (L₁ + 1))
    have hδ' : 0 < δ' := by positivity
    obtain ⟨δ, hδ, hh⟩ := hsm (ε * δ' / 4) (by positivity)
    refine ⟨δ, hδ, fun t₁ t₂ y h12 hlt => ?_⟩
    have hb := classical_wx_timeModulus hD cw cwt cwx cwxx cg hwt hwx hwxx hM hF heq hgL h12 hδ' y
    have hm := hh _ (sub_pos.2 h12) hlt
    have e1 : 2 * (L * (|c| * (t₂ - t₁) + 2 * (D * (t₂ - t₁)) / √(π * (D * (t₂ - t₁)))) +
        F * (t₂ - t₁)) / δ' < ε / 2 := by
      rw [div_lt_iff₀ hδ']; linarith
    have e2 : 2 * L₁ * δ' < ε / 2 := by
      simp only [δ']; rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    change |wx t₂ y - wx t₁ y| < ε
    linarith
  -- `w_xx`
  have uc2 : UniformContinuous (uncurry wxx) := by
    refine uniformContinuous_of_moduli hK₂0
      (fun t y₁ y₂ => classical_wxx_lipschitz hD cw cwt cwx cwxx cg hwt hwx hwxx hM hF heq hgL
        hgx hgxL t y₁ y₂) (time_modulus_symm fun ε hε => ?_)
    set δ := ε / (8 * (K₂ + 1))
    have hδ : 0 < δ := by positivity
    set δ₁ := ε * δ / (16 * (L₁ + 1))
    have hδ₁ : 0 < δ₁ := by positivity
    obtain ⟨η, hη, hh⟩ := hsm (ε * δ₁ * δ / 16) (by positivity)
    refine ⟨η, hη, fun t₁ t₂ y h12 hlt => ?_⟩
    have hb := classical_wxx_timeModulus hD cw cwt cwx cwxx cg hwt hwx hwxx hM hF heq
        hgL hgx hgxL h12
      hδ hδ₁ y
    have hm := hh _ (sub_pos.2 h12) hlt
    set m := L * (|c| * (t₂ - t₁) + 2 * (D * (t₂ - t₁)) / √(π * (D * (t₂ - t₁)))) +
      F * (t₂ - t₁)
    have e1 : 2 * (2 * m / δ₁ + 2 * L₁ * δ₁) / δ = 4 * m / (δ₁ * δ) + 4 * L₁ * δ₁ / δ := by
      field_simp; ring
    have e2 : 4 * m / (δ₁ * δ) < ε / 4 := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    have e3 : 4 * L₁ * δ₁ / δ < ε / 4 := by
      simp only [δ₁]
      rw [div_lt_iff₀ hδ]
      have : 4 * L₁ * (ε * δ / (16 * (L₁ + 1))) = ε * δ * (L₁ / (4 * (L₁ + 1))) := by
        field_simp; ring
      rw [this]
      have : L₁ / (4 * (L₁ + 1)) < 1 / 4 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      nlinarith [mul_pos hε hδ]
    have e4 : 2 * K₂ * δ < ε / 4 := by
      simp only [δ]; rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    change |wxx t₂ y - wxx t₁ y| < ε
    linarith
  refine ⟨uc0, uc1, uc2,
    fun τ x => classical_wx_bound hD cw cwt cwx cwxx cg hwt hwx hwxx hM hF heq τ x,
    fun τ x => ?_⟩
  have h := (hwxx τ x).le_of_lip' hL₁0 (Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact classical_wx_lipschitz hD cw cwt cwx cwxx cg hwt hwx hwxx hM hF heq hgL τ y x)
  rwa [Real.norm_eq_abs] at h

end ReactionDiffusionLib.Heat
