/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmBCone
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmBIter
public import ReactionDiffusionLib.Papers.GirardinLam.Internal.LVComparison

/-!
# Lower bounds for `u` on half-lines

Tool for Q. Liu, S. Liu, K.-Y. Lam I. For a classical solution of
`u_t − u_xx = u(1 − u − av)`, `v_t − dv_xx = rv(1 − v − bu)` with data in `[0, 1]`, `0 < a < 1`,
and `u₀ ≥ θ₀ > 0` on `(−∞, 0]`:

* `stationary_bump_le`: a stationary cosine bump below a scalar supersolution at time `0` stays
  below it for all times;
* `half_line_lower`: for `β < 2√(1 − a)`, `u ≥ κ > 0` on `x ≤ βt` for large `t` (stationary
  bumps cover `x ≤ −R`, moving bumps launched at time `1` with speeds in `[0, β']` cover the rest);
* `half_line_lower_of_v_small`: if `u ≥ κ > 0` and `v ≤ δ` on `x ≤ γt` for large `t`, then
  `u ≥ 1 − aδ − ε` on `x ≤ (γ − ε′)t` for large `t` (lower barriers on boxes).
-/

public section

namespace LiuLiuLam.Internal.PartI

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  ReactionDiffusionLib.Comparison GirardinLam.Internal LiuLiuLam.Internal.ThmB

section Bump

variable {D ρ μ : ℝ} {w wt wx wxx : ℝ × ℝ → ℝ}

/-- `stationary_bump_le`, with the speed `c = 0` kept as a variable. -/
theorem stationary_bump_le_aux {c : ℝ} (hc0 : c = 0) (hD : 0 < D) (hρ : 0 < ρ)
    (hw : HasC21 w wt wx wxx (Ioi 0 ×ˢ univ))
    (hwc : ContinuousOn w (Ici 0 ×ˢ univ)) (h01 : ∀ p : ℝ × ℝ, 0 ≤ p.1 → 0 ≤ w p ∧ w p ≤ 1)
    (hsup : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), ρ * w p * (μ - w p) ≤ wt p - D * wxx p)
    {ε ω xs : ℝ} (hε : 0 < ε) (hω : 0 < ω) (hμ : D * ω ^ 2 + ρ * ε ≤ ρ * μ)
    (hinit : ∀ x, |x - xs| ≤ π / (2 * ω) → ε ≤ w (0, x)) :
    ∀ t, 0 ≤ t → ε ≤ w (t, xs) := by
  set R := π / (2 * ω) with hR
  have hR0 : 0 < R := by positivity
  set f : ℝ × ℝ → ℝ → ℝ := fun _ z => ρ * z * (μ - z) with hf
  have hO : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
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
  have hWle : ∀ q, W q ≤ ε := fun q => by
    simp only [hW, hc0, cosBump, zero_div, zero_mul, neg_zero, exp_zero, mul_one]
    exact mul_le_of_le_one_right hε.le (cos_le_one _)
  have hsub : IsGenSubD D (fun _ => 0) f W (Ioi 0 ×ˢ univ) := by
    refine ⟨hWc.continuousOn, fun q hq => ?_⟩
    by_cases hin : |ξ q| < R
    · set Op := Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) ∩ {q | |ξ q| < R}
      have hOp : IsOpen Op := hO.inter (isOpen_lt (by fun_prop) continuous_const)
      have hclin : ∀ q' ∈ Op, cl (ξ q') = ξ q' := fun q' hq' => by
        have h := abs_lt.1 (show |ξ q'| < R from hq'.2)
        simp only [hcl, min_eq_left h.2.le, max_eq_right h.1.le]
      refine ⟨Op, hOp, ⟨hq, hin⟩, inter_subset_left, fun q => cosBump D c ε ω (ξ q), _, _, _,
        hasC21_cosBump_movingD D c ε ω xs Op, fun q' hq' => by
          simp only [hW]; rw [hclin q' hq'],
        by simp only [hW]; rw [hclin q ⟨hq, hin⟩], ?_⟩
      simp only [parabolicOpD, hf]
      have hωξ : |ω * ξ q| ≤ π / 2 := by
        have := hclω (ξ q); rwa [hclin q ⟨hq, hin⟩] at this
      have hode := cosBump_ode (c := c) (ε := ε) (ω := ω) hD.ne' (ξ q)
      have hb0 := cosBump_nonneg (D := D) (c := c) hε.le hωξ
      have hb1 : cosBump D c ε ω (ξ q) ≤ ε := by
        have := hWle q; simp only [hW] at this; rwa [hclin q ⟨hq, hin⟩] at this
      set B := cosBump D c ε ω (ξ q)
      have h3 : D * ω ^ 2 ≤ ρ * μ - ρ * B := by
        have := mul_le_mul_of_nonneg_left hb1 hρ.le
        linarith
      have h4 := mul_le_mul_of_nonneg_right h3 hb0
      have e : cosBumpDeriv D c ε ω (ξ q) * -c - D * cosBumpDeriv2 D c ε ω (ξ q) =
          (D * ω ^ 2) * B := by
        have e1 : cosBumpDeriv D c ε ω (ξ q) * -c = 0 := by rw [hc0]; ring
        have e2 : c ^ 2 / (4 * D) = 0 := by rw [hc0]; ring
        have e3 : c * cosBumpDeriv D c ε ω (ξ q) = 0 := by rw [hc0]; ring
        rw [e2, add_zero] at hode
        linarith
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
      refine ⟨Ioi 0 ×ˢ univ, hO, hq, subset_rfl, fun _ => 0, _, _, _,
        hasC21_const 0 _, fun q' _ => hW0 q', hq0.symm, ?_⟩
      simp [parabolicOpD, hf]
  have hsupw : IsGenSuperD D (fun _ => 0) f w (Ioi 0 ×ˢ univ) :=
    isGenSuperD_of_isClassicalSuperD hO ⟨_, _, _, hw, fun p hp => by
      simp only [parabolicOpD, hf]; linarith [hsup p hp]⟩
  intro t ht
  have key := scalar_comparisonD (t₀ := 0) (T₁ := t) (D := D) hD.le (f := f)
    (w₁ := W) (w₂ := w)
    (fun M' _ => ⟨|ρ| * (|μ| + 2 * M'), fun _ _ z z' hz hz' => lip_logisticG le_rfl hz hz'⟩)
    hWc.continuousOn (hwc.mono (prod_mono (fun s hs => hs.1) subset_rfl))
    ⟨max ε 1, fun p hp => ⟨by
      rw [abs_of_nonneg (hW0 p)]; exact (hWle p).trans (le_max_left _ _), by
      have h1 := h01 p hp.1.1
      exact (abs_le.2 ⟨by linarith [h1.1], h1.2⟩).trans (le_max_right _ _)⟩⟩
    hsub hsupw (fun y => by
      by_cases hy : |y - xs| ≤ R
      · exact (hWle _).trans (hinit y hy)
      · push Not at hy
        have : W (0, y) = 0 := by
          simp only [hW, hcl, hξ, hc0, zero_mul, sub_zero]
          rcases lt_abs.1 hy with h | h
          · rw [min_eq_right h.le, max_eq_right (by linarith)]
            apply cosBump_eq_zero
            rw [abs_mul, abs_of_pos hω, abs_of_pos hR0, hR]; field_simp
          · rw [min_eq_left (by linarith), max_eq_left (by linarith)]
            apply cosBump_eq_zero
            rw [abs_mul, abs_of_pos hω, abs_neg, abs_of_pos hR0, hR]; field_simp
        rw [this]
        exact (h01 (0, y) le_rfl).1) t ⟨ht, le_rfl⟩ xs
  have e : W (t, xs) = ε := by
    simp only [hW, hcl, hξ, hc0, zero_mul, sub_zero, sub_self, cosBump]
    rw [min_eq_left hR0.le, max_eq_right (by linarith)]
    simp
  rwa [e] at key

/-- **Stationary bump below `w` from time `0`.** If `0 ≤ w ≤ 1`, `w_t − Dw_xx ≥ ρw(μ − w)`,
`Dω² + ρε ≤ ρμ` and `w(0, ·) ≥ ε` on `|x − x_s| ≤ π/(2ω)`, then `w(t, x_s) ≥ ε` for all
`t ≥ 0` (comparison with `ε cos(ω(x − x_s))`). -/
theorem stationary_bump_le (hD : 0 < D) (hρ : 0 < ρ) (hw : HasC21 w wt wx wxx (Ioi 0 ×ˢ univ))
    (hwc : ContinuousOn w (Ici 0 ×ˢ univ)) (h01 : ∀ p : ℝ × ℝ, 0 ≤ p.1 → 0 ≤ w p ∧ w p ≤ 1)
    (hsup : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), ρ * w p * (μ - w p) ≤ wt p - D * wxx p)
    {ε ω xs : ℝ} (hε : 0 < ε) (hω : 0 < ω) (hμ : D * ω ^ 2 + ρ * ε ≤ ρ * μ)
    (hinit : ∀ x, |x - xs| ≤ π / (2 * ω) → ε ≤ w (0, x)) :
    ∀ t, 0 ≤ t → ε ≤ w (t, xs) :=
  stationary_bump_le_aux rfl hD hρ hw hwc h01 hsup hε hω hμ hinit

end Bump

section LV

variable {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- `u` is a supersolution of `w_t − w_xx = w(1 − a − w)` (`0 ≤ v ≤ 1`). -/
theorem u_superKPP (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc 0 1) (hv₀I : ∀ x, v₀ x ∈ Icc 0 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) :
    ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
      1 * Function.uncurry u p * ((1 - a) - Function.uncurry u p) ≤
        deriv (fun s => u s p.2) p.1 - 1 * deriv (deriv (u p.1)) p.2 := by
  intro p hp
  obtain ⟨-, -, hUeq, -⟩ := lvClassical_hasC21 hsol
  have hm := lvClassical_mem_Icc hd hr ha₀.le hb hu₀I hv₀I hsol p.1 hp.1.le p.2
  rw [hUeq p hp]
  change 1 * u p.1 p.2 * ((1 - a) - u p.1 p.2) ≤ _
  have : a * v p.1 p.2 ≤ a := mul_le_of_le_one_right ha₀.le hm.2.2
  nlinarith [hm.1.1]

/-- **(H1) Positive lower bound on half-lines.** If `u₀ ≥ θ₀ > 0` on `(−∞, 0]` and
`β < 2√(1 − a)`, then `u ≥ κ > 0` on `x ≤ βt` for all large `t`. -/
theorem half_line_lower (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc 0 1) (hv₀I : ∀ x, v₀ x ∈ Icc 0 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (hθ : ∀ x, x ≤ 0 → θ₀ ≤ u₀ x) {β : ℝ} (hβ : β < 2 * Real.sqrt (1 - a)) :
    ∃ κ > (0 : ℝ), ∃ T : ℝ, ∀ t, T ≤ t → ∀ x, x ≤ β * t → κ ≤ u t x := by
  obtain ⟨hU, -, -, -⟩ := lvClassical_hasC21 hsol
  have hmem := lvClassical_mem_Icc hd hr ha₀.le hb hu₀I hv₀I hsol
  set μ := 1 - a with hμdef
  have hμ0 : 0 < μ := by linarith
  have h01 : ∀ p : ℝ × ℝ, 0 ≤ p.1 → 0 ≤ Function.uncurry u p ∧ Function.uncurry u p ≤ 1 :=
    fun p hp => ⟨(hmem p.1 hp p.2).1.1, (hmem p.1 hp p.2).1.2⟩
  have hsup := u_superKPP hd hr ha₀ hb hu₀I hv₀I hsol
  -- stationary bumps
  set ω₁ := Real.sqrt (μ / 2) with hω₁def
  have hω₁ : 0 < ω₁ := Real.sqrt_pos.2 (by positivity)
  have hω₁2 : ω₁ ^ 2 = μ / 2 := Real.sq_sqrt (by positivity)
  set ε₁ := min θ₀ (μ / 2) with hε₁def
  have hε₁ : 0 < ε₁ := lt_min hθ₀ (by positivity)
  set R₁ := π / (2 * ω₁) with hR₁def
  have hR₁ : 0 < R₁ := by positivity
  have hstat : ∀ xs, xs ≤ -R₁ → ∀ t, 0 ≤ t → ε₁ ≤ u t xs := by
    intro xs hxs t ht
    have := stationary_bump_le one_pos one_pos hU hsol.1 h01 hsup (xs := xs) hε₁ hω₁
      (by have := min_le_right θ₀ (μ / 2); nlinarith) (fun x hx => by
        have hx' := (abs_le.1 hx).2
        change ε₁ ≤ u 0 x
        rw [(hsol.2.2.2.2.2.1 x).1]
        exact (min_le_left _ _).trans (hθ x (by linarith))) t ht
    exact this
  -- moving bumps
  set sμ := Real.sqrt μ with hsμ
  have hsμ0 : 0 < sμ := Real.sqrt_pos.2 hμ0
  have hsμ2 : sμ ^ 2 = μ := Real.sq_sqrt hμ0.le
  set β₀ := max β 0 with hβ₀
  have hβ₀0 : 0 ≤ β₀ := le_max_right _ _
  have hβ₀s : β₀ < 2 * sμ := max_lt hβ (by linarith)
  set c' := (β₀ + 2 * sμ) / 2 with hc'
  have hc'0 : β₀ < c' := by rw [hc']; linarith
  have hc's : c' < 2 * sμ := by rw [hc']; linarith
  set g₀ := μ - c' ^ 2 / 4 with hg₀
  have hg₀0 : 0 < g₀ := by
    have h1 : c' ^ 2 < (2 * sμ) ^ 2 := by nlinarith
    rw [hg₀]; nlinarith
  set ω₂ := Real.sqrt (g₀ / 2) with hω₂def
  have hω₂ : 0 < ω₂ := Real.sqrt_pos.2 (by positivity)
  have hω₂2 : ω₂ ^ 2 = g₀ / 2 := Real.sq_sqrt (by positivity)
  set R₂ := π / (2 * ω₂) with hR₂def
  have hR₂ : 0 < R₂ := by positivity
  set E := exp (c' / (2 * 1) * R₂) with hE
  have hE0 : 0 < E := exp_pos _
  set ε₂ := min (g₀ / 2 / E) (ε₁ / E) with hε₂def
  have hε₂ : 0 < ε₂ := lt_min (by positivity) (by positivity)
  have hε₂E : ε₂ * E ≤ g₀ / 2 := by
    have := mul_le_mul_of_nonneg_right (min_le_left (g₀ / 2 / E) (ε₁ / E)) hE0.le
    rwa [div_mul_cancel₀ _ hE0.ne'] at this
  have hε₂m : ε₂ * E ≤ ε₁ := by
    have := mul_le_mul_of_nonneg_right (min_le_right (g₀ / 2 / E) (ε₁ / E)) hE0.le
    rwa [div_mul_cancel₀ _ hE0.ne'] at this
  have hμ2 : 1 * ω₂ ^ 2 + c' ^ 2 / (4 * 1) + 1 * (ε₂ * exp (c' / (2 * 1) * (π / (2 * ω₂)))) ≤
      1 * μ := by
    rw [← hR₂def, ← hE, hω₂2]
    linarith
  set xs := -R₁ - R₂ with hxs
  have hinit : ∀ x, |x - xs| ≤ π / (2 * ω₂) → ε₂ * exp (c' / (2 * 1) * (π / (2 * ω₂))) ≤
      Function.uncurry u (1, x) := by
    intro x hx
    rw [← hR₂def, ← hE]
    have hx' := (abs_le.1 hx).2
    exact hε₂m.trans (hstat x (by linarith) 1 zero_le_one)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, max 2 ((c' + R₁ + R₂) / (c' - β₀)),
    fun t ht x hx => ?_⟩
  have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
  have htc : (c' + R₁ + R₂) / (c' - β₀) ≤ t := (le_max_right _ _).trans ht
  rcases le_or_gt x (-R₁) with hxR | hxR
  · exact (min_le_left _ _).trans (hstat x hxR t (by linarith))
  have ht1 : 0 < t - 1 := by linarith
  set ct := (x - xs) / (t - 1) with hct
  have hct0 : 0 ≤ ct := div_nonneg (by linarith) ht1.le
  have hctc : |ct| ≤ c' := by
    rw [abs_of_nonneg hct0, hct, div_le_iff₀ ht1]
    have h1 : c' + R₁ + R₂ ≤ t * (c' - β₀) := by
      rwa [div_le_iff₀ (by linarith)] at htc
    have h2 : β * t ≤ β₀ * t := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    nlinarith
  have key := bump_le one_pos one_pos hU hsol.1 h01 hsup (c := ct) (c' := c') (xs := xs)
    hε₂ hω₂ hctc hμ2 hinit t (by linarith) x
  have e : x - xs - ct * (t - 1) = 0 := by rw [hct]; field_simp; ring
  rw [e, min_eq_left (by positivity), max_eq_right (by linarith [hR₂.le])] at key
  have : ε₂ ≤ u t x := by simpa [cosBump] using key
  exact (min_le_right _ _).trans this

/-- **(H2) Lower bound from a small competitor.** If `u ≥ κ > 0` and `v ≤ δ` on `x ≤ γt` for
`t ≥ T`, then for all `ε, ε' > 0`, `u ≥ 1 − aδ − ε` on `x ≤ (γ − ε')t` for all large `t`. -/
theorem half_line_lower_of_v_small (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc 0 1) (hv₀I : ∀ x, v₀ x ∈ Icc 0 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {κ δ γ T : ℝ} (hκ : 0 < κ)
    (hu : ∀ t, T ≤ t → ∀ x, x ≤ γ * t → κ ≤ u t x)
    (hv : ∀ t, T ≤ t → ∀ x, x ≤ γ * t → v t x ≤ δ) {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε') :
    ∃ T' : ℝ, ∀ t, T' ≤ t → ∀ x, x ≤ (γ - ε') * t → 1 - a * δ - ε ≤ u t x := by
  obtain ⟨hU, -, hUeq, -⟩ := lvClassical_hasC21 hsol
  have hmem := lvClassical_mem_Icc hd hr ha₀.le hb hu₀I hv₀I hsol
  obtain ⟨τ, hτ, L, hL, hbox⟩ := box_lower (D := 1) (ρ := 1) (k := 1 - a * δ) one_pos one_pos
    hκ hε
  refine ⟨max (max T 0 + τ) ((L + |γ| * (τ + 1)) / ε'), fun t ht x hx => ?_⟩
  have htT : max T 0 + τ ≤ t := (le_max_left _ _).trans ht
  have htε : (L + |γ| * (τ + 1)) / ε' ≤ t := (le_max_right _ _).trans ht
  have ht0 : 0 ≤ t - τ := by linarith [le_max_right T 0]
  have hTt : T ≤ t - τ := by linarith [le_max_left T 0]
  have hεt : L + |γ| * (τ + 1) ≤ ε' * t := by
    rw [div_le_iff₀ hε'] at htε; linarith
  have hin : ∀ p ∈ boxC (t - τ) τ x L, T ≤ p.1 ∧ 0 ≤ p.1 ∧ p.2 ≤ γ * p.1 := by
    intro p hp
    obtain ⟨⟨h1, h2⟩, -, h4⟩ := hp
    refine ⟨hTt.trans h1, ht0.trans h1, ?_⟩
    have hg : γ * t - |γ| * (τ + 1) ≤ γ * p.1 := by
      have h5 : |γ * p.1 - γ * t| ≤ |γ| * (τ + 1) := by
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
      linarith [(abs_le.1 h5).1]
    nlinarith
  have key := hbox (t - τ) x (Function.uncurry u) _ _ _
    (hU.mono (boxO_subset_Ioi ht0)) (hsol.1.mono (boxC_subset_Ici ht0))
    (fun p hp => by
      obtain ⟨h1, h2, h3⟩ := hin p hp
      exact ⟨hu p.1 h1 p.2 h3, (hmem p.1 h2 p.2).1.2⟩)
    (fun p hp => by
      obtain ⟨h1, h2, h3⟩ := hin p (boxO_subset _ _ _ _ hp)
      have hp0 := boxO_subset_Ioi ht0 hp
      have hvp := hv p.1 h1 p.2 h3
      have hm := hmem p.1 h2 p.2
      rw [one_mul, hUeq p hp0]
      change u p.1 p.2 * (1 - a * δ - u p.1 p.2) ≤ _
      have h7 := mul_le_mul_of_nonneg_left hvp ha₀.le
      nlinarith [hm.1.1])
  have e : t - τ + τ = t := by ring
  rw [e] at key
  simpa [Function.uncurry_apply_pair] using key

end LV

end LiuLiuLam.Internal.PartI

end
