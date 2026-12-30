/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmBCone
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.RateDefs
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmBIter

/-!
# Finiteness of the rates

Tool for the rate-function layer (Q. Liu, S. Liu, K.-Y. Lam I–III). If `0 < w ≤ 1` and
`w_t − D w_xx ≥ −K w`, then the rates of `w` are finite near every speed (`rateFin_of_linear`):
the moving decaying cosine bump `e^{−λ(t−1)} ε e^{−cξ/(2D)} cos(ωξ)`, `ξ = x − c(t − 1)`,
`λ ≥ K + Dω² + c²/(4D)`, is a subsolution below `w(1, ·)` (`decay_bump_le`), so
`w(t, x) ≥ ε e^{−λ(t−1)}` at its centre `x = c(t − 1)`, uniformly for `|c| ≤ C`.
-/

public section

namespace LiuLiuLam.Internal.Rate

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Comparison
  LiuLiuLam.Internal.ThmB GirardinLam.Internal

variable {D K : ℝ} {w wt wx wxx : ℝ × ℝ → ℝ}

/-- **Moving decaying bump below `w`.** -/
theorem decay_bump_le (hD : 0 < D) (hK : 0 ≤ K) (hw : HasC21 w wt wx wxx (Ioi 0 ×ˢ univ))
    (hwc : ContinuousOn w (Ici 0 ×ˢ univ)) (h01 : ∀ p : ℝ × ℝ, 1 ≤ p.1 → 0 ≤ w p ∧ w p ≤ 1)
    (hsup : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), -(K * w p) ≤ wt p - D * wxx p)
    {c ε ω lam xs : ℝ} (hε : 0 < ε) (hω : 0 < ω)
    (hlam : K + D * ω ^ 2 + c ^ 2 / (4 * D) ≤ lam)
    (hinit : ∀ x, |x - xs| ≤ π / (2 * ω) →
      ε * exp (|c| / (2 * D) * (π / (2 * ω))) ≤ w (1, x)) :
    ∀ t, 1 ≤ t → ∀ x, exp (-(lam * (t - 1))) * cosBump D c ε ω (max (-(π / (2 * ω)))
      (min (x - xs - c * (t - 1)) (π / (2 * ω)))) ≤ w (t, x) := by
  set R := π / (2 * ω) with hR
  have hR0 : 0 < R := by positivity
  set E := exp (|c| / (2 * D) * R) with hE
  set f : ℝ × ℝ → ℝ → ℝ := fun _ z => -(K * z) with hf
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
  set ed : ℝ → ℝ := fun t => exp (-(lam * (t - 1))) with hed
  set W : ℝ × ℝ → ℝ := fun q => ed q.1 * cosBump D c ε ω (cl (ξ q)) with hW
  have hWc : Continuous W := by simp only [hW, hed, hcl, hξ, cosBump]; fun_prop
  have hW0 : ∀ q, 0 ≤ W q := fun q => mul_nonneg (exp_pos _).le (cosBump_nonneg hε.le (hclω _))
  have hed1 : ∀ t, 1 ≤ t → ed t ≤ 1 := fun t ht => exp_le_one_iff.2 (by
    have : 0 ≤ lam := by
      have : 0 ≤ c ^ 2 / (4 * D) := by positivity
      nlinarith
    nlinarith)
  have hWle : ∀ q, 1 ≤ q.1 → W q ≤ ε * E := fun q hq => by
    have h1 := cosBump_le (c := c) (ω := ω) hD hε.le (hclR (ξ q))
    have h2 := cosBump_nonneg (D := D) (c := c) hε.le (hclω (ξ q))
    calc W q ≤ 1 * cosBump D c ε ω (cl (ξ q)) :=
          mul_le_mul_of_nonneg_right (hed1 q.1 hq) h2
      _ ≤ ε * E := by rw [one_mul]; exact h1
  have hsub : IsGenSubD D (fun _ => 0) f W (Ioi 1 ×ˢ univ) := by
    refine ⟨hWc.continuousOn, fun q hq => ?_⟩
    by_cases hin : |ξ q| < R
    · set Op := Ioi (1 : ℝ) ×ˢ (univ : Set ℝ) ∩ {q | |ξ q| < R}
      have hOp : IsOpen Op := hO.inter (isOpen_lt (by fun_prop) continuous_const)
      have hclin : ∀ q' ∈ Op, cl (ξ q') = ξ q' := fun q' hq' => by
        have h := abs_lt.1 (show |ξ q'| < R from hq'.2)
        simp only [hcl, min_eq_left h.2.le, max_eq_right h.1.le]
      have hC := hasC21_cosBump_movingD D c ε ω xs Op
      set V : ℝ × ℝ → ℝ := fun q => ed q.1 * cosBump D c ε ω (ξ q) with hV
      have hVC : HasC21 V
          (fun q => ed q.1 * (-lam) * cosBump D c ε ω (ξ q) +
            ed q.1 * (cosBumpDeriv D c ε ω (ξ q) * -c))
          (fun q => ed q.1 * cosBumpDeriv D c ε ω (ξ q))
          (fun q => ed q.1 * cosBumpDeriv2 D c ε ω (ξ q)) Op := by
        refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, ?_, ?_, ?_⟩
        · have h1 : HasDerivAt ed (ed p.1 * (-lam)) p.1 := by
            have := (((hasDerivAt_id p.1).sub_const 1).const_mul lam).neg.exp
            exact this.congr_deriv (by simp [hed])
          exact h1.mul (hC.hasDerivAt_t p hp)
        · exact (hC.hasDerivAt_x p hp).const_mul (ed p.1)
        · exact (hC.hasDerivAt_xx p hp).const_mul (ed p.1)
        · exact Continuous.continuousOn (by simp only [hed, hξ, cosBump, cosBumpDeriv]; fun_prop)
        · exact Continuous.continuousOn (by simp only [hed, hξ, cosBumpDeriv]; fun_prop)
        · exact Continuous.continuousOn (by simp only [hed, hξ, cosBumpDeriv2]; fun_prop)
      refine ⟨Op, hOp, ⟨hq, hin⟩, inter_subset_left, V, _, _, _, hVC, fun q' hq' => by
          simp only [hW, hV]; rw [hclin q' hq'],
        by simp only [hW, hV]; rw [hclin q ⟨hq, hin⟩], ?_⟩
      simp only [parabolicOpD, hf, hV]
      have hode := cosBump_ode (c := c) (ε := ε) (ω := ω) hD.ne' (ξ q)
      have hωξ : |ω * ξ q| ≤ π / 2 := by
        have := hclω (ξ q); rwa [hclin q ⟨hq, hin⟩] at this
      have hb0 := cosBump_nonneg (D := D) (c := c) hε.le hωξ
      have he0 : 0 < ed q.1 := exp_pos _
      set B := cosBump D c ε ω (ξ q)
      have e : ed q.1 * -lam * B + ed q.1 * (cosBumpDeriv D c ε ω (ξ q) * -c) -
          D * (ed q.1 * cosBumpDeriv2 D c ε ω (ξ q)) - 0 * (ed q.1 * cosBumpDeriv D c ε ω (ξ q)) -
          -(K * (ed q.1 * B)) = ed q.1 * B * (D * ω ^ 2 + c ^ 2 / (4 * D) + K - lam) := by
        have : D * cosBumpDeriv2 D c ε ω (ξ q) + c * cosBumpDeriv D c ε ω (ξ q) =
          -((D * ω ^ 2 + c ^ 2 / (4 * D)) * B) := by linarith
        linear_combination (-(ed q.1)) * this
      rw [e]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg he0.le hb0) (by linarith)
    · push Not at hin
      have hq0 : W q = 0 := by
        simp only [hW, hcl]
        rcases le_abs'.1 hin with h | h
        · rw [min_eq_left (by linarith), max_eq_left h, cosBump_eq_zero, mul_zero]
          rw [abs_mul, abs_of_pos hω, abs_neg, abs_of_pos hR0, hR]; field_simp
        · rw [min_eq_right h, max_eq_right (by linarith), cosBump_eq_zero, mul_zero]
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
    (fun _ _ => ⟨|K|, fun _ _ z z' _ _ => by
      simp only [hf]; rw [show -(K * z) - -(K * z') = -(K * (z - z')) by ring, abs_neg,
        abs_mul]⟩)
    hWc.continuousOn (hwc.mono (prod_mono (fun s hs => zero_le_one.trans hs.1) subset_rfl))
    ⟨max (ε * E) 1, fun p hp => ⟨by
      rw [abs_of_nonneg (hW0 p)]; exact (hWle p hp.1.1).trans (le_max_left _ _), by
      have h1 := h01 p hp.1.1
      exact (abs_le.2 ⟨by linarith [h1.1], h1.2⟩).trans (le_max_right _ _)⟩⟩
    hsub hsupw (fun y => by
      by_cases hy : |y - xs| ≤ R
      · exact (hWle _ le_rfl).trans (hinit y hy)
      · push Not at hy
        have : W (1, y) = 0 := by
          simp only [hW, hcl, hξ, sub_self, mul_zero, sub_zero]
          rcases lt_abs.1 hy with h | h
          · rw [min_eq_right h.le, max_eq_right (by linarith), cosBump_eq_zero, mul_zero]
            rw [abs_mul, abs_of_pos hω, abs_of_pos hR0, hR]; field_simp
          · rw [min_eq_left (by linarith), max_eq_left (by linarith), cosBump_eq_zero, mul_zero]
            rw [abs_mul, abs_of_pos hω, abs_neg, abs_of_pos hR0, hR]; field_simp
        rw [this]
        exact (h01 (1, y) le_rfl).1) t ⟨ht, le_rfl⟩ x
  exact key

/-- **Rate bound** under `w_t − D w_xx ≥ −K w`: near the speed `s₀`, `|s₀| < C`,
`−log w(t, st)/t ≤ K + Dω² + C²/(4D) + B/t`. -/
theorem rate_bound_of_linear (hD : 0 < D) (hK : 0 ≤ K) {u : ℝ → ℝ → ℝ}
    (hw : HasC21d u (Ioi 0 ×ˢ univ)) (hwc : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ))
    (hpos : ∀ t, 0 < t → ∀ x, 0 < u t x) (h1 : ∀ t, 0 < t → ∀ x, u t x ≤ 1)
    (hlin : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), -(K * u p.1 p.2) ≤
      deriv (fun s => u s p.2) p.1 - D * deriv (deriv (u p.1)) p.2)
    {s₀ ω C : ℝ} (hω : 0 < ω) (hC : |s₀| < C) :
    ∃ B : ℝ, ∀ᶠ p in atTop ×ˢ 𝓝 s₀,
      rateFn u p ≤ K + D * ω ^ 2 + C ^ 2 / (4 * D) + B / p.1 := by
  set R := π / (2 * ω) with hR
  have hR0 : 0 < R := by positivity
  set lam := K + D * ω ^ 2 + C ^ 2 / (4 * D) with hlam
  set E := exp (C / (2 * D) * R) with hE
  have hc1 : ContinuousOn (fun x => u 1 x) (Icc (-R) R) :=
    (hwc.comp (Continuous.prodMk_right (1 : ℝ)).continuousOn
      (fun x _ => ⟨zero_le_one, trivial⟩)).mono (subset_univ _)
  obtain ⟨xm, hxm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by linarith)) hc1
  have hm0 : 0 < u 1 xm := hpos 1 one_pos xm
  have hE0 : 0 < E := exp_pos _
  set ε := u 1 xm / E with hε
  have hε0 : 0 < ε := by positivity
  have h01 : ∀ p : ℝ × ℝ, 1 ≤ p.1 → 0 ≤ Function.uncurry u p ∧ Function.uncurry u p ≤ 1 :=
    fun p hp => ⟨(hpos p.1 (by linarith) p.2).le, h1 p.1 (by linarith) p.2⟩
  have hC0 : 0 < C := lt_of_le_of_lt (abs_nonneg s₀) hC
  have hbump : ∀ c, |c| ≤ C → ∀ t, 1 ≤ t → ε * exp (-(lam * (t - 1))) ≤ u t (c * (t - 1)) := by
    intro c hc t ht
    have hlc : K + D * ω ^ 2 + c ^ 2 / (4 * D) ≤ lam := by
      have : c ^ 2 ≤ C ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg c) hc 2; rwa [sq_abs] at this
      have : c ^ 2 / (4 * D) ≤ C ^ 2 / (4 * D) := div_le_div_of_nonneg_right this (by positivity)
      rw [hlam]; linarith
    have key := decay_bump_le (w := Function.uncurry u) hD hK hw hwc h01 hlin (c := c)
      (xs := 0) hε0 hω hlc (fun x hx => by
        have h2 : exp (|c| / (2 * D) * R) ≤ E := exp_le_exp.2
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc (by positivity)) hR0.le)
        calc ε * exp (|c| / (2 * D) * (π / (2 * ω))) ≤ ε * E :=
              mul_le_mul_of_nonneg_left h2 hε0.le
          _ = u 1 xm := by rw [hε]; field_simp
          _ ≤ u 1 x := hmin ⟨by rw [sub_zero] at hx; linarith [(abs_le.1 hx).1],
              by rw [sub_zero] at hx; linarith [(abs_le.1 hx).2]⟩) t ht (c * (t - 1))
    simp only [sub_self, sub_zero] at key
    rw [min_eq_left (by positivity : (0 : ℝ) ≤ π / (2 * ω)),
      max_eq_right (neg_nonpos.2 (by positivity : (0 : ℝ) ≤ π / (2 * ω)))] at key
    change exp (-(lam * (t - 1))) * cosBump D c ε ω 0 ≤ u t (c * (t - 1)) at key
    have e : cosBump D c ε ω 0 = ε := by simp [cosBump]
    rw [e] at key
    linarith [mul_comm ε (exp (-(lam * (t - 1))))]
  set r := (C - |s₀|) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  refine ⟨|Real.log ε|, ?_⟩
  filter_upwards [prod_mem_prod (eventually_ge_atTop (max 2 (C / r)))
    (Metric.ball_mem_nhds s₀ hr0)] with p hp
  obtain ⟨ht, hs⟩ := hp
  have ht : max 2 (C / r) ≤ p.1 := ht
  have hs' : |p.2 - s₀| < r := by
    have := Metric.mem_ball.1 hs; rwa [Real.dist_eq] at this
  have ht1 : 1 < p.1 := by linarith [le_max_left 2 (C / r)]
  have ht0 : 0 < p.1 := by linarith
  have htC : C ≤ p.1 * r := by
    have := (le_max_right 2 (C / r)).trans ht
    rwa [div_le_iff₀ hr0] at this
  set c := p.2 * p.1 / (p.1 - 1) with hc
  have hc' : c * (p.1 - 1) = p.2 * p.1 := by rw [hc]; field_simp
  have hcC : |c| ≤ C := by
    rw [hc, abs_div, abs_mul, abs_of_pos ht0, abs_of_pos (by linarith : 0 < p.1 - 1),
      div_le_iff₀ (by linarith)]
    have h2 : |p.2| ≤ |s₀| + r := by
      have := abs_sub_abs_le_abs_sub p.2 s₀; linarith
    have h3 : |p.2| * p.1 ≤ (|s₀| + r) * p.1 := mul_le_mul_of_nonneg_right h2 ht0.le
    have h4 : (|s₀| + r) * p.1 = C * p.1 - r * p.1 := by rw [hr]; ring
    nlinarith
  have hb := hbump c hcC p.1 ht1.le
  rw [hc'] at hb
  have hw0 := hpos p.1 ht0 (p.2 * p.1)
  unfold rateFn
  have h3 : Real.log (ε * exp (-(lam * (p.1 - 1)))) ≤ Real.log (u p.1 (p.2 * p.1)) :=
    Real.log_le_log (by positivity) hb
  rw [Real.log_mul hε0.ne' (exp_pos _).ne', Real.log_exp] at h3
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  have h4 := neg_abs_le (Real.log ε)
  rw [div_le_iff₀ ht0, add_mul, div_mul_cancel₀ _ ht0.ne']
  nlinarith [abs_nonneg (Real.log ε)]

/-- **Finite rates** under `w_t − D w_xx ≥ −K w`. -/
theorem rateFin_of_linear (hD : 0 < D) (hK : 0 ≤ K) {u : ℝ → ℝ → ℝ}
    (hw : HasC21d u (Ioi 0 ×ˢ univ)) (hwc : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ))
    (hpos : ∀ t, 0 < t → ∀ x, 0 < u t x) (h1 : ∀ t, 0 < t → ∀ x, u t x ≤ 1)
    (hlin : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), -(K * u p.1 p.2) ≤
      deriv (fun s => u s p.2) p.1 - D * deriv (deriv (u p.1)) p.2) (Ω : Set ℝ) :
    RateFin u Ω := by
  intro s₀ _
  obtain ⟨B, hB⟩ := rate_bound_of_linear hD hK hw hwc hpos h1 hlin (s₀ := s₀) (ω := 1)
    (C := |s₀| + 1) one_pos (by linarith)
  refine ⟨K + D * 1 ^ 2 + (|s₀| + 1) ^ 2 / (4 * D) + |B|, ?_⟩
  filter_upwards [hB, tendsto_fst.eventually (eventually_ge_atTop 1)] with p hp hp1
  have : B / p.1 ≤ |B| := by
    rw [div_le_iff₀ (by linarith)]
    have := le_abs_self B
    nlinarith [abs_nonneg B]
  linarith

/-- **Upper rate bound** `upperRate w s₀ ≤ K + s₀²/(4D)` under `w_t − D w_xx ≥ −K w`. -/
theorem upperRate_le_of_linear (hD : 0 < D) (hK : 0 ≤ K) {u : ℝ → ℝ → ℝ}
    (hw : HasC21d u (Ioi 0 ×ˢ univ)) (hwc : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ))
    (hpos : ∀ t, 0 < t → ∀ x, 0 < u t x) (h1 : ∀ t, 0 < t → ∀ x, u t x ≤ 1)
    (hlin : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), -(K * u p.1 p.2) ≤
      deriv (fun s => u s p.2) p.1 - D * deriv (deriv (u p.1)) p.2) (s₀ : ℝ) :
    upperRate u s₀ ≤ K + s₀ ^ 2 / (4 * D) := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  -- parameters: `Dω² ≤ δ/3`, `C²/(4D) ≤ s₀²/(4D) + δ/3`
  set ω := Real.sqrt (δ / (3 * D)) with hω
  have hω0 : 0 < ω := Real.sqrt_pos.2 (by positivity)
  have hω2 : D * ω ^ 2 = δ / 3 := by rw [hω, Real.sq_sqrt (by positivity)]; field_simp
  set C := Real.sqrt (s₀ ^ 2 + 4 * D * δ / 3) with hC
  have hC2 : C ^ 2 = s₀ ^ 2 + 4 * D * δ / 3 := Real.sq_sqrt (by positivity)
  have hCs : |s₀| < C := by
    rw [hC, ← Real.sqrt_sq_eq_abs]
    have h4 : 0 < 4 * D * δ / 3 := by positivity
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  obtain ⟨B, hB⟩ := rate_bound_of_linear hD hK hw hwc hpos h1 hlin hω0 hCs
  refine upperRate_le_of_eventually hpos h1 ?_
  have hT : ∀ᶠ t in atTop, B / t ≤ δ / 3 :=
    (tendsto_const_nhds.div_atTop tendsto_id).eventually (ge_mem_nhds (by positivity))
  filter_upwards [hB, tendsto_fst.eventually hT] with p hp hp2
  have e : C ^ 2 / (4 * D) = s₀ ^ 2 / (4 * D) + δ / 3 := by rw [hC2]; field_simp
  linarith

end LiuLiuLam.Internal.Rate

end
