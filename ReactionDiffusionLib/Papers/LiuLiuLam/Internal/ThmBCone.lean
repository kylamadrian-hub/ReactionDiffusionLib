/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmBBasic
public import ReactionDiffusionLib.Papers.GirardinLam.Internal.CosBump

/-!
# Theorem B: the hair-trigger cone for a scalar supersolution

Tool for Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with
three species* (arXiv:1910.04217v2), Theorem B, p. 6 (first claim, `c̲₃ ≥ 2√(d₃r₃)√(1−a₃₁−a₃₂)`).
Let `0 ≤ w ≤ 1` be `C^{2,1}` on `(0, ∞) × ℝ`, `w(1, ·) > 0`, and
`w_t − D w_xx ≥ ρ w (μ − w)`. For `c < 2√(Dρμ)` there are `κ > 0`, `T` with `w ≥ κ` on
`|x| ≤ ct`, `t ≥ T` (`cone_lower`). The moving cosine bumps `ε e^{−c̃ξ/(2D)} cos(ωξ)`,
`ξ = x − c̃(t − 1)`, `|c̃| ≤ c′ < 2√(Dρμ)`, are generalized subsolutions below `w(1, ·)`
(`bump_le`), as in `GirardinLam.Internal.cosBump_moving_le` (diffusion `1`, rate `1` there).
-/

public section

namespace LiuLiuLam.Internal.ThmB

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Comparison
  GirardinLam.Internal

/-- The moving bump is `C^{2,1}`. -/
theorem hasC21_cosBump_movingD (D c ε ω xs : ℝ) (O : Set (ℝ × ℝ)) :
    HasC21 (fun q => cosBump D c ε ω (q.2 - xs - c * (q.1 - 1)))
      (fun q => cosBumpDeriv D c ε ω (q.2 - xs - c * (q.1 - 1)) * -c)
      (fun q => cosBumpDeriv D c ε ω (q.2 - xs - c * (q.1 - 1)))
      (fun q => cosBumpDeriv2 D c ε ω (q.2 - xs - c * (q.1 - 1))) O := by
  refine ⟨fun q _ => ?_, fun q _ => ?_, fun q _ => ?_, ?_, ?_, ?_⟩
  · have hin : HasDerivAt (fun s => q.2 - xs - c * (s - 1)) (-c) q.1 := by
      have := ((hasDerivAt_id q.1).sub_const 1).const_mul c |>.const_sub (q.2 - xs)
      exact this.congr_deriv (by simp)
    exact (hasDerivAt_cosBump _).comp q.1 hin
  · have hin : HasDerivAt (fun y => y - xs - c * (q.1 - 1)) 1 q.2 :=
      ((hasDerivAt_id q.2).sub_const xs).sub_const _
    exact ((hasDerivAt_cosBump _).comp q.2 hin).congr_deriv (mul_one _)
  · have hin : HasDerivAt (fun y => y - xs - c * (q.1 - 1)) 1 q.2 :=
      ((hasDerivAt_id q.2).sub_const xs).sub_const _
    exact ((hasDerivAt_cosBumpDeriv _).comp q.2 hin).congr_deriv (mul_one _)
  · unfold cosBumpDeriv; fun_prop
  · unfold cosBumpDeriv; fun_prop
  · unfold cosBumpDeriv2; fun_prop

variable {D ρ μ : ℝ} {w wt wx wxx : ℝ × ℝ → ℝ}

/-- **Moving bump below `w`.** -/
theorem bump_le (hD : 0 < D) (hρ : 0 < ρ) (hw : HasC21 w wt wx wxx (Ioi 0 ×ˢ univ))
    (hwc : ContinuousOn w (Ici 0 ×ˢ univ)) (h01 : ∀ p : ℝ × ℝ, 0 ≤ p.1 → 0 ≤ w p ∧ w p ≤ 1)
    (hsup : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), ρ * w p * (μ - w p) ≤ wt p - D * wxx p)
    {c c' ε ω xs : ℝ} (hε : 0 < ε) (hω : 0 < ω) (hc : |c| ≤ c')
    (hμ : D * ω ^ 2 + c' ^ 2 / (4 * D) + ρ * (ε * exp (c' / (2 * D) * (π / (2 * ω)))) ≤ ρ * μ)
    (hinit : ∀ x, |x - xs| ≤ π / (2 * ω) → ε * exp (c' / (2 * D) * (π / (2 * ω))) ≤ w (1, x)) :
    ∀ t, 1 ≤ t → ∀ x, cosBump D c ε ω (max (-(π / (2 * ω)))
      (min (x - xs - c * (t - 1)) (π / (2 * ω)))) ≤ w (t, x) := by
  set R := π / (2 * ω) with hR
  have hR0 : 0 < R := by positivity
  set E := exp (c' / (2 * D) * R) with hE
  have hc'0 : 0 ≤ c' := (abs_nonneg c).trans hc
  set f : ℝ × ℝ → ℝ → ℝ := fun _ z => ρ * z * (μ - z) with hf
  have hO : IsOpen (Ioi (1 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hOs : Ioi (1 : ℝ) ×ˢ (univ : Set ℝ) ⊆ Ioi 0 ×ˢ univ :=
    prod_mono (Ioi_subset_Ioi zero_le_one) subset_rfl
  set ξ : ℝ × ℝ → ℝ := fun q => q.2 - xs - c * (q.1 - 1) with hξ
  set cl : ℝ → ℝ := fun y => max (-R) (min y R) with hcl
  have hclR : ∀ y, |cl y| ≤ R := fun y => by
    simp only [hcl]; rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hclω : ∀ y, |ω * cl y| ≤ π / 2 := fun y => by
    rw [abs_mul, abs_of_pos hω]
    have := mul_le_mul_of_nonneg_left (hclR y) hω.le
    rw [hR, mul_div_assoc', mul_comm ω π, mul_div_mul_right _ _ hω.ne'] at this
    linarith
  set W : ℝ × ℝ → ℝ := fun q => cosBump D c ε ω (cl (ξ q)) with hW
  have hWc : Continuous W := by simp only [hW, hcl, hξ, cosBump]; fun_prop
  have hW0 : ∀ q, 0 ≤ W q := fun q => cosBump_nonneg hε.le (hclω _)
  have hexp : exp (|c| / (2 * D) * R) ≤ E := by
    apply exp_le_exp.2
    have : |c| / (2 * D) ≤ c' / (2 * D) := div_le_div_of_nonneg_right hc (by positivity)
    nlinarith
  have hWle : ∀ q, W q ≤ ε * E := fun q =>
    (cosBump_le (c := c) (ω := ω) hD hε.le (hclR (ξ q))).trans
      (mul_le_mul_of_nonneg_left hexp hε.le)
  have hsub : IsGenSubD D (fun _ => 0) f W (Ioi 1 ×ˢ univ) := by
    refine ⟨hWc.continuousOn, fun q hq => ?_⟩
    by_cases hin : |ξ q| < R
    · set Op := Ioi (1 : ℝ) ×ˢ (univ : Set ℝ) ∩ {q | |ξ q| < R}
      have hOp : IsOpen Op := hO.inter (isOpen_lt (by fun_prop) continuous_const)
      have hclin : ∀ q' ∈ Op, cl (ξ q') = ξ q' := fun q' hq' => by
        have h := abs_lt.1 (show |ξ q'| < R from hq'.2)
        simp only [hcl, min_eq_left h.2.le, max_eq_right h.1.le]
      refine ⟨Op, hOp, ⟨hq, hin⟩, inter_subset_left, fun q => cosBump D c ε ω (ξ q), _, _, _,
        hasC21_cosBump_movingD D c ε ω xs Op, fun q' hq' => by
          simp only [hW]; rw [hclin q' hq'],
        by simp only [hW]; rw [hclin q ⟨hq, hin⟩], ?_⟩
      simp only [parabolicOpD, hf]
      have hxR : |ξ q| ≤ R := hin.le
      have hωξ : |ω * ξ q| ≤ π / 2 := by
        have := hclω (ξ q); rwa [hclin q ⟨hq, hin⟩] at this
      have h1 : c ^ 2 ≤ c' ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg c) hc 2
        rw [sq_abs] at h
        exact h
      have h2 : c ^ 2 / (4 * D) ≤ c' ^ 2 / (4 * D) :=
        div_le_div_of_nonneg_right h1 (by positivity)
      have hode := cosBump_ode (c := c) (ε := ε) (ω := ω) hD.ne' (ξ q)
      have hb0 := cosBump_nonneg (D := D) (c := c) hε.le hωξ
      have hb1 := (cosBump_le (c := c) (ω := ω) hD hε.le hxR).trans
        (mul_le_mul_of_nonneg_left hexp hε.le)
      set B := cosBump D c ε ω (ξ q)
      have h3 : D * ω ^ 2 + c ^ 2 / (4 * D) ≤ ρ * μ - ρ * B := by
        have := mul_le_mul_of_nonneg_left hb1 hρ.le
        linarith
      have h4 := mul_le_mul_of_nonneg_right h3 hb0
      have e : cosBumpDeriv D c ε ω (ξ q) * -c - D * cosBumpDeriv2 D c ε ω (ξ q) =
          (D * ω ^ 2 + c ^ 2 / (4 * D)) * B := by linarith
      simp only [zero_mul, sub_zero]
      rw [e]
      nlinarith
    · push Not at hin
      have hq0 : W q = 0 := by
        simp only [hW, hcl]
        rcases le_abs'.1 hin with h | h
        · rw [min_eq_left (by linarith), max_eq_left h]
          apply cosBump_eq_zero
          rw [abs_mul, abs_of_pos hω, abs_neg, abs_of_pos hR0, hR]; field_simp
        · rw [min_eq_right h, max_eq_right (by linarith)]
          apply cosBump_eq_zero
          rw [abs_mul, abs_of_pos hω, abs_of_pos hR0, hR]; field_simp
      refine ⟨Ioi 1 ×ˢ univ, hO, hq, subset_rfl, fun _ => 0, _, _, _,
        hasC21_const 0 _, fun q' _ => hW0 q', hq0.symm, ?_⟩
      simp [parabolicOpD, hf]
  have hsupw : IsGenSuperD D (fun _ => 0) f w (Ioi 1 ×ˢ univ) :=
    isGenSuperD_of_isClassicalSuperD hO ⟨_, _, _, hw.mono hOs, fun p hp => by
      simp only [parabolicOpD, hf]; linarith [hsup p (hOs hp)]⟩
  intro t ht x
  have key := scalar_comparisonD (t₀ := 1) (T₁ := t) (D := D) hD.le (f := f)
    (w₁ := W) (w₂ := w)
    (fun M' _ => ⟨|ρ| * (|μ| + 2 * M'), fun _ _ z z' hz hz' => lip_logisticG le_rfl hz hz'⟩)
    hWc.continuousOn (hwc.mono (prod_mono (fun s hs => zero_le_one.trans hs.1) subset_rfl))
    ⟨max (ε * E) 1, fun p hp => ⟨by
      rw [abs_of_nonneg (hW0 p)]; exact (hWle p).trans (le_max_left _ _), by
      have h1 := h01 p (zero_le_one.trans hp.1.1)
      exact (abs_le.2 ⟨by linarith [h1.1], h1.2⟩).trans (le_max_right _ _)⟩⟩
    hsub hsupw (fun y => by
      by_cases hy : |y - xs| ≤ R
      · exact (hWle _).trans (hinit y hy)
      · push Not at hy
        have : W (1, y) = 0 := by
          simp only [hW, hcl, hξ, sub_self, mul_zero, sub_zero]
          rcases lt_abs.1 hy with h | h
          · rw [min_eq_right h.le, max_eq_right (by linarith)]
            apply cosBump_eq_zero
            rw [abs_mul, abs_of_pos hω, abs_of_pos hR0, hR]; field_simp
          · rw [min_eq_left (by linarith), max_eq_left (by linarith)]
            apply cosBump_eq_zero
            rw [abs_mul, abs_of_pos hω, abs_neg, abs_of_pos hR0, hR]; field_simp
        rw [this]
        exact (h01 (1, y) zero_le_one).1) t ⟨ht, le_rfl⟩ x
  exact key

/-- **Hair-trigger cone** for a scalar supersolution. -/
theorem cone_lower (hD : 0 < D) (hρ : 0 < ρ) (hμ0 : 0 < μ)
    (hw : HasC21 w wt wx wxx (Ioi 0 ×ˢ univ))
    (hwc : ContinuousOn w (Ici 0 ×ˢ univ)) (h01 : ∀ p : ℝ × ℝ, 0 ≤ p.1 → 0 ≤ w p ∧ w p ≤ 1)
    (hpos : ∀ x, 0 < w (1, x))
    (hsup : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), ρ * w p * (μ - w p) ≤ wt p - D * wxx p)
    {c : ℝ} (hc : c < 2 * Real.sqrt (D * ρ * μ)) :
    ∃ κ > (0 : ℝ), ∃ T : ℝ, ∀ t, T ≤ t → ∀ x, |x| ≤ c * t → κ ≤ w (t, x) := by
  have hDρμ : 0 < D * ρ * μ := by positivity
  set sμ := Real.sqrt (D * ρ * μ) with hsμ
  have hsμ0 : 0 < sμ := Real.sqrt_pos.2 hDρμ
  have hsμ2 : sμ ^ 2 = D * ρ * μ := Real.sq_sqrt hDρμ.le
  set c₀ := max c 0 with hc₀
  have hc₀0 : 0 ≤ c₀ := le_max_right _ _
  have hc₀s : c₀ < 2 * sμ := max_lt hc (by linarith)
  set c' := (c₀ + 2 * sμ) / 2 with hc'
  have hc'0 : c₀ < c' := by rw [hc']; linarith
  have hc's : c' < 2 * sμ := by rw [hc']; linarith
  set g₀ := ρ * μ - c' ^ 2 / (4 * D) with hg₀
  have hg₀0 : 0 < g₀ := by
    have h1 : c' ^ 2 < (2 * sμ) ^ 2 := by nlinarith
    have h2 : c' ^ 2 / (4 * D) < ρ * μ := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    rw [hg₀]; linarith
  set ω := Real.sqrt (g₀ / (2 * D)) with hω
  have hω0 : 0 < ω := Real.sqrt_pos.2 (by positivity)
  have hω2 : D * ω ^ 2 = g₀ / 2 := by
    rw [hω, Real.sq_sqrt (by positivity)]; field_simp
  set R := π / (2 * ω) with hR
  have hR0 : 0 < R := by positivity
  set E := exp (c' / (2 * D) * R) with hE
  have hE0 : 0 < E := exp_pos _
  have hc1 : ContinuousOn (fun x => w (1, x)) (Icc (-R) R) :=
    (hwc.comp (Continuous.prodMk_right (1 : ℝ)).continuousOn
      (fun x _ => ⟨zero_le_one, trivial⟩)).mono (subset_univ _)
  obtain ⟨xm, hxm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by linarith)) hc1
  set m := w (1, xm) with hm
  have hm0 : 0 < m := hpos xm
  set ε := min (g₀ / 2 / (ρ * E)) (m / E) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hεE : ρ * (ε * E) ≤ g₀ / 2 := by
    have := mul_le_mul_of_nonneg_right (min_le_left (g₀ / 2 / (ρ * E)) (m / E))
      (show 0 ≤ ρ * E by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at this
    linarith [mul_assoc ρ ε E, mul_comm ρ ε]
  have hεm : ε * E ≤ m := by
    have := mul_le_mul_of_nonneg_right (min_le_right (g₀ / 2 / (ρ * E)) (m / E)) hE0.le
    rwa [div_mul_cancel₀ _ hE0.ne'] at this
  have hμ : D * ω ^ 2 + c' ^ 2 / (4 * D) + ρ * (ε * exp (c' / (2 * D) * (π / (2 * ω)))) ≤
      ρ * μ := by
    rw [← hR, ← hE, hω2]
    linarith
  have hinit : ∀ x, |x - 0| ≤ π / (2 * ω) → ε * exp (c' / (2 * D) * (π / (2 * ω))) ≤
      w (1, x) := by
    intro x hx
    rw [sub_zero, abs_le] at hx
    rw [← hR, ← hE]
    exact hεm.trans (hmin ⟨hx.1, hx.2⟩)
  refine ⟨ε, hε0, max 2 (c' / (c' - c₀)), fun t ht x hx => ?_⟩
  have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
  have htc : c' / (c' - c₀) ≤ t := (le_max_right _ _).trans ht
  have ht1 : 0 < t - 1 := by linarith
  set ct := x / (t - 1) with hct
  have hx' : |x| ≤ c₀ * t :=
    hx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  have hctc : |ct| ≤ c' := by
    rw [hct, abs_div, abs_of_pos ht1, div_le_iff₀ ht1]
    have h1 : c' ≤ t * (c' - c₀) := by
      rwa [div_le_iff₀ (by linarith)] at htc
    nlinarith
  have key := bump_le hD hρ hw hwc h01 hsup (c := ct) (c' := c') (xs := 0)
    hε0 hω0 hctc hμ hinit t (by linarith) x
  have e : x - 0 - ct * (t - 1) = 0 := by rw [hct]; field_simp; ring
  rw [e, min_eq_left (by positivity), max_eq_right (by linarith [hR0.le])] at key
  simpa [cosBump] using key

end LiuLiuLam.Internal.ThmB

end
