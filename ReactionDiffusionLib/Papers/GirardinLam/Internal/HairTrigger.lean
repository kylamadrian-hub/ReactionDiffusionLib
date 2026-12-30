/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.GirardinLam.Internal.LVPositivity
public import ReactionDiffusionLib.Papers.GirardinLam.Internal.CosBump

/-!
# Hair-trigger cone for `u` (`exists_cone_lower_bound`)

If `u₀ ≢ 0` and `0 ≤ c < 2√(1 − a)`, then `u ≥ κ > 0` on the cone
`|x − x⋆| ≤ ct` for large `t`. Since `v ≤ 1`, `u` is a supersolution of `w_t − w_xx = w(μ − w)`,
`μ = 1 − a`. For every `c̃ ∈ [−c', c']` (`c < c' < 2√μ`) the moving cosine bump
`max(ε e^{−c̃ξ/2} cos(ωξ), 0)`, `ξ = x − x⋆ − c̃(t − 1)`, is a generalized subsolution
(`cosBump_sub`; `ω`, `ε` uniform in `c̃`), lies below `u(1, ·)` (positivity of `u`), hence below `u`
for `t ≥ 1`; its value on `|ξ| ≤ R/2` is at least `κ = ε e^{−c'R/4} cos(π/4)`.

## Main statements

* `cosBump_moving_le`, `exists_cone_lower_bound`
-/

public section

namespace GirardinLam.Internal

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  ReactionDiffusionLib.Comparison

variable {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- `C^{2,1}` structure of the moving bump `q ↦ φ(q.2 − x⋆ − c(q.1 − 1))`. -/
theorem hasC21_cosBump_moving (c ε ω xs : ℝ) (O : Set (ℝ × ℝ)) :
    HasC21 (fun q => cosBump 1 c ε ω (q.2 - xs - c * (q.1 - 1)))
      (fun q => cosBumpDeriv 1 c ε ω (q.2 - xs - c * (q.1 - 1)) * -c)
      (fun q => cosBumpDeriv 1 c ε ω (q.2 - xs - c * (q.1 - 1)))
      (fun q => cosBumpDeriv2 1 c ε ω (q.2 - xs - c * (q.1 - 1))) O := by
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

/-- **Moving bump below `u`.** Let `|c̃| ≤ c'`, `ω² + c'²/4 + εE ≤ 1 − a` with
`E = e^{c'R/2}`, `R = π/(2ω)`, and `εE ≤ u(1, x)` on `|x − x⋆| ≤ R`. Then for `t ≥ 1`, `u` lies
above the moving bump `φ(clamp(ξ, −R, R))`, `φ = ε e^{−c̃ξ/2} cos(ωξ)`, `ξ = x − x⋆ − c̃(t − 1)`
(the clamp makes it `0` outside `|ξ| ≤ R`). -/
theorem cosBump_moving_le (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {c c' ε ω xs : ℝ} (hε : 0 < ε)
    (hω : 0 < ω) (hc : |c| ≤ c')
    (hμ : 1 * ω ^ 2 + c' ^ 2 / (4 * 1) + ε * exp (c' / (2 * 1) * (π / (2 * ω))) ≤ 1 - a)
    (hinit : ∀ x, |x - xs| ≤ π / (2 * ω) → ε * exp (c' / (2 * 1) * (π / (2 * ω))) ≤ u 1 x) :
    ∀ t, 1 ≤ t → ∀ x, cosBump 1 c ε ω (max (-(π / (2 * ω)))
      (min (x - xs - c * (t - 1)) (π / (2 * ω)))) ≤ u t x := by
  have hmem := lvClassical_mem_Icc hd hr ha₀.le hb hu₀I hv₀I hsol
  obtain ⟨hU, -, hUeq, -⟩ := lvClassical_hasC21 hsol
  set R := π / (2 * ω) with hR
  have hR0 : 0 < R := by positivity
  set E := exp (c' / (2 * 1) * R) with hE
  have hc'0 : 0 ≤ c' := (abs_nonneg c).trans hc
  set μ := 1 - a with hμdef
  set f : ℝ × ℝ → ℝ → ℝ := fun _ z => z * (μ - z) with hf
  have hO : IsOpen (Ioi (1 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hOs : Ioi (1 : ℝ) ×ˢ (univ : Set ℝ) ⊆ Ioi 0 ×ˢ univ :=
    prod_mono (Ioi_subset_Ioi zero_le_one) subset_rfl
  set ξ : ℝ × ℝ → ℝ := fun q => q.2 - xs - c * (q.1 - 1) with hξ
  have hξc : Continuous ξ := by fun_prop
  set cl : ℝ → ℝ := fun y => max (-R) (min y R) with hcl
  have hclR : ∀ y, |cl y| ≤ R := fun y => by
    simp only [hcl]; rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hclω : ∀ y, |ω * cl y| ≤ π / 2 := fun y => by
    rw [abs_mul, abs_of_pos hω]
    have := mul_le_mul_of_nonneg_left (hclR y) hω.le
    rw [hR, mul_div_assoc', mul_comm ω π, mul_div_mul_right _ _ hω.ne'] at this
    linarith
  set W : ℝ × ℝ → ℝ := fun q => cosBump 1 c ε ω (cl (ξ q)) with hW
  have hWc : Continuous W := by simp only [hW, hcl, cosBump]; fun_prop
  have hW0 : ∀ q, 0 ≤ W q := fun q => cosBump_nonneg hε.le (hclω _)
  have hWle : ∀ q, W q ≤ ε * E := fun q => by
    have h1 := cosBump_le (c := c) (ω := ω) one_pos hε.le (hclR (ξ q))
    have h2 : exp (|c| / (2 * 1) * R) ≤ E := by
      apply exp_le_exp.2
      have : |c| / (2 * 1) ≤ c' / (2 * 1) := by linarith
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hε.le)
  -- `W` is a generalized subsolution
  have hsub : IsGenSubD 1 (fun _ => 0) f W (Ioi 1 ×ˢ univ) := by
    refine ⟨hWc.continuousOn, fun q hq => ?_⟩
    by_cases hin : |ξ q| < R
    · set Op := Ioi (1 : ℝ) ×ˢ (univ : Set ℝ) ∩ {q | |ξ q| < R}
      have hOp : IsOpen Op := hO.inter (isOpen_lt (by fun_prop) continuous_const)
      have hclin : ∀ q' ∈ Op, cl (ξ q') = ξ q' := fun q' hq' => by
        have h := abs_lt.1 (show |ξ q'| < R from hq'.2)
        simp only [hcl, min_eq_left h.2.le, max_eq_right h.1.le]
      refine ⟨Op, hOp, ⟨hq, hin⟩, inter_subset_left, fun q => cosBump 1 c ε ω (ξ q), _, _, _,
        hasC21_cosBump_moving c ε ω xs Op, fun q' hq' => by simp only [hW]; rw [hclin q' hq'],
        by simp only [hW]; rw [hclin q ⟨hq, hin⟩], ?_⟩
      simp only [parabolicOpD, hf]
      have hxR : |ξ q| ≤ R := hin.le
      have hωξ : |ω * ξ q| ≤ π / 2 := by
        have := hclω (ξ q); rwa [hclin q ⟨hq, hin⟩] at this
      have hμ' : 1 * ω ^ 2 + c ^ 2 / (4 * 1) + ε * exp (|c| / (2 * 1) * R) ≤ μ := by
        have h1 : c ^ 2 ≤ c' ^ 2 := by
          have h := pow_le_pow_left₀ (abs_nonneg c) hc 2
          rw [sq_abs] at h
          exact h
        have h2 : exp (|c| / (2 * 1) * R) ≤ E := by
          apply exp_le_exp.2
          have : |c| / (2 * 1) ≤ c' / (2 * 1) := by linarith
          nlinarith
        have h3 := mul_le_mul_of_nonneg_left h2 hε.le
        linarith
      have key := cosBump_sub (D := 1) (c := c) (ε := ε) (ω := ω) (μ := μ) one_pos hε.le hμ'
        hxR hωξ
      linarith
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
  -- `u` is a supersolution
  have hsup : IsGenSuperD 1 (fun _ => 0) f (Function.uncurry u) (Ioi 1 ×ˢ univ) := by
    refine isGenSuperD_of_isClassicalSuperD hO ⟨_, _, _, hU.mono hOs, fun p hp => ?_⟩
    have hp' := hOs hp
    have h1 := hmem p.1 (le_of_lt hp'.1) p.2
    simp only [parabolicOpD, hf]
    have e := hUeq p hp'
    change 0 ≤ deriv (fun s => u s p.2) p.1 - 1 * deriv (deriv (u p.1)) p.2 - 0 * _ -
      u p.1 p.2 * (μ - u p.1 p.2)
    rw [e, hμdef]
    have := mul_nonneg (mul_nonneg ha₀.le h1.1.1) (show 0 ≤ 1 - v p.1 p.2 by linarith [h1.2.2])
    nlinarith
  intro t ht x
  have key := scalar_comparisonD (t₀ := 1) (T₁ := t) (D := 1) zero_le_one (f := f)
    (w₁ := W) (w₂ := Function.uncurry u)
    (fun M' _ => ⟨|μ| + 2 * M', fun p _ z z' hz hz' => by
      simp only [hf]
      have e : z * (μ - z) - z' * (μ - z') = (z - z') * (μ - z - z') := by ring
      rw [e, abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have := abs_le.1 hz
      have := abs_le.1 hz'
      have := le_abs_self μ
      have := neg_abs_le μ
      rw [abs_le]; constructor <;> linarith⟩)
    hWc.continuousOn (hsol.1.mono (prod_mono (fun s hs => zero_le_one.trans hs.1) subset_rfl))
    ⟨max (ε * E) 1, fun p hp => ⟨by
      rw [abs_of_nonneg (hW0 p)]; exact (hWle p).trans (le_max_left _ _), by
      have h1 := hmem p.1 (zero_le_one.trans hp.1.1) p.2
      exact (abs_le.2 ⟨by linarith [h1.1.1], h1.1.2⟩).trans (le_max_right _ _)⟩⟩
    hsub hsup (fun y => by
      change W (1, y) ≤ u 1 y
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
        exact (hmem 1 zero_le_one y).1.1) t ⟨ht, le_rfl⟩ x
  exact key

/-- **Hair-trigger cone**: for `u₀ ≢ 0` and
`c < 2√(1 − a)` there are `κ > 0`, `T`, `x⋆` with `u ≥ κ` on `|x − x⋆| ≤ ct`, `t ≥ T`. -/
theorem exists_cone_lower_bound (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hb : 0 ≤ b) (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) (hu₀ne : u₀ ≠ 0) {c : ℝ}
    (hc : c < 2 * Real.sqrt (1 - a)) :
    ∃ κ > (0 : ℝ), ∃ T xs : ℝ, ∀ t, T ≤ t → ∀ x, |x - xs| ≤ c * t → κ ≤ u t x := by
  have hμ0 : 0 < 1 - a := by linarith
  set sμ := Real.sqrt (1 - a) with hsμ
  have hsμ0 : 0 < sμ := Real.sqrt_pos.2 hμ0
  have hsμ2 : sμ ^ 2 = 1 - a := Real.sq_sqrt hμ0.le
  set c₀ := max c 0 with hc₀
  have hc₀0 : 0 ≤ c₀ := le_max_right _ _
  have hc₀s : c₀ < 2 * sμ := max_lt hc (by linarith)
  set c' := (c₀ + 2 * sμ) / 2 with hc'
  have hc'0 : c₀ < c' := by rw [hc']; linarith
  have hc's : c' < 2 * sμ := by rw [hc']; linarith
  set g₀ := (1 - a) - c' ^ 2 / 4 with hg₀
  have hg₀0 : 0 < g₀ := by
    have : c' ^ 2 < (2 * sμ) ^ 2 := by nlinarith
    rw [hg₀]; nlinarith
  set ω := Real.sqrt (g₀ / 2) with hω
  have hω0 : 0 < ω := Real.sqrt_pos.2 (by positivity)
  have hω2 : ω ^ 2 = g₀ / 2 := Real.sq_sqrt (by positivity)
  set R := π / (2 * ω) with hR
  have hR0 : 0 < R := by positivity
  set E := exp (c' / (2 * 1) * R) with hE
  have hE0 : 0 < E := exp_pos _
  -- a positive lower bound of `u(1, ·)` on `[−R, R]`
  have hpos := lvClassical_u_pos hd hr ha₀.le hb hu₀I hv₀I hsol hu₀ne
  have hc1 : ContinuousOn (fun x => u 1 x) (Icc (-R) R) :=
    (hsol.1.comp (Continuous.prodMk_right (1 : ℝ)).continuousOn
      (fun x _ => ⟨zero_le_one, trivial⟩)).mono (subset_univ _)
  obtain ⟨xm, hxm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by linarith)) hc1
  set m := u 1 xm with hm
  have hm0 : 0 < m := hpos 1 one_pos xm
  set ε := min (g₀ / 2 / E) (m / E) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hεE : ε * E ≤ g₀ / 2 := by
    have := mul_le_mul_of_nonneg_right (min_le_left (g₀ / 2 / E) (m / E)) hE0.le
    rwa [div_mul_cancel₀ _ hE0.ne'] at this
  have hεm : ε * E ≤ m := by
    have := mul_le_mul_of_nonneg_right (min_le_right (g₀ / 2 / E) (m / E)) hE0.le
    rwa [div_mul_cancel₀ _ hE0.ne'] at this
  have hμ : 1 * ω ^ 2 + c' ^ 2 / (4 * 1) + ε * exp (c' / (2 * 1) * (π / (2 * ω))) ≤ 1 - a := by
    rw [← hR, ← hE, hω2]
    linarith
  have hinit : ∀ x, |x - 0| ≤ π / (2 * ω) → ε * exp (c' / (2 * 1) * (π / (2 * ω))) ≤ u 1 x := by
    intro x hx
    rw [sub_zero, abs_le] at hx
    rw [← hR, ← hE]
    exact hεm.trans (hmin ⟨hx.1, hx.2⟩)
  refine ⟨ε, hε0, max 2 (c' / (c' - c₀)), 0, fun t ht x hx => ?_⟩
  have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
  have htc : c' / (c' - c₀) ≤ t := (le_max_right _ _).trans ht
  have ht1 : 0 < t - 1 := by linarith
  set ct := x / (t - 1) with hct
  have hx' : |x| ≤ c₀ * t := by
    rw [sub_zero] at hx
    exact hx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  have hctc : |ct| ≤ c' := by
    rw [hct, abs_div, abs_of_pos ht1, div_le_iff₀ ht1]
    have h1 : c' ≤ t * (c' - c₀) := by
      rwa [div_le_iff₀ (by linarith)] at htc
    nlinarith
  have key := cosBump_moving_le hd hr ha₀ ha₁ hb hu₀I hv₀I hsol (c := ct) (c' := c') (xs := 0)
    hε0 hω0 hctc hμ hinit t (by linarith) x
  have e : x - 0 - ct * (t - 1) = 0 := by rw [hct]; field_simp; ring
  rw [e, min_eq_left (by positivity), max_eq_right (by linarith [hR0.le])] at key
  simpa [cosBump] using key

end GirardinLam.Internal

end
