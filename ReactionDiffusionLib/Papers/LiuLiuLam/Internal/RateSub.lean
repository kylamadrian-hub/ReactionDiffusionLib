/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.RateCone
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.RateSmooth
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.SpeedVIBasic

/-!
# The upper rate function is a viscosity sub-solution

Q. Liu, S. Liu, K.-Y. Lam III (arXiv:1910.04217v2), Lemma 2.2 (sub-solution part), in the speed
variable. Let `0 < w ≤ 1` solve `w_t − D w_xx ≥ w (R_*(s₀) − η − K w)` near every ray `x = s₀t`,
`s₀ ∈ Ω`, for large `t`, with finite rates. Then `upperRate w` is a viscosity sub-solution of
`min{ρ − sρ′ + D|ρ′|² + R, ρ} = 0` on `Ω` (`isSpeedSub_upperRate`).

Route: no half-relaxed limits in `(t, x)` and no doubling; if the test
inequality failed at `s₀` for a `C¹` function `φ`, the `C²` average `ψ` of `φ` (lowered by `γ`
at `s₀`) gives a subsolution `δ₀ exp(−tψ(x/t))` on the cone `|x − s₀t| < rt`, below `w` on the
rays `x = (s₀ ± r)t` (strict maximum) and on the slice `t = T`; the comparison `cone_sub_le`
yields `upperRate w s₀ ≤ ρ(s₀) − γ/2`.
-/

public section

namespace LiuLiuLam.Internal.Rate

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Comparison
  LiuLiuLam.Internal.ThmB

/-- Lipschitz bound from a derivative bound on an interval. -/
theorem abs_sub_le_of_deriv {f f' : ℝ → ℝ} {a b C : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hC : ∀ x ∈ Icc a b, |f' x| ≤ C) {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f y - f x| ≤ C * |y - x| := by
  have := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hf z).hasDerivWithinAt) (fun z hz => by rw [Real.norm_eq_abs]; exact hC z hz)
    hx hy
  simpa [Real.norm_eq_abs] using this

variable {D : ℝ} {R : ℝ → ℝ} {Ω : Set ℝ} {w : ℝ → ℝ → ℝ}

/-- Arithmetic for the Hamiltonian of the averaged test function. -/
theorem hamilton_bound {ψs ψ₀ a q s s₀ r ε₁ D H L A : ℝ} (hD : 0 ≤ D) (hr : 0 ≤ r)
    (hε₁ : 0 ≤ ε₁) (hψ : |ψs - ψ₀| ≤ A * r) (ha : |a - q| ≤ ε₁) (hab : |a| ≤ A)
    (hs : |s - s₀| ≤ r) (hε : |s₀| * ε₁ + D * ε₁ * (2 * |q| + ε₁) ≤ H / 8)
    (hrA : 2 * r * A ≤ H / 8) (hH0 : 0 ≤ H) :
    ψ₀ - s₀ * q + D * q ^ 2 + L - 3 * H / 8 ≤ ψs - s * a + D * a ^ 2 + L := by
  have e3 : |s * a - s₀ * q| ≤ r * A + |s₀| * ε₁ := by
    have : s * a - s₀ * q = (s - s₀) * a + s₀ * (a - q) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul hs hab (abs_nonneg _) hr
    have h2 := mul_le_mul_of_nonneg_left ha (abs_nonneg s₀)
    linarith
  have e4 : |a ^ 2 - q ^ 2| ≤ ε₁ * (2 * |q| + ε₁) := by
    have : a ^ 2 - q ^ 2 = (a - q) * (a - q + 2 * q) := by ring
    rw [this, abs_mul]
    refine mul_le_mul ha ?_ (abs_nonneg _) hε₁
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_two]; linarith
  have e5 := (abs_le.1 hψ).1
  have e6 := (abs_le.1 e3).2
  have e7 := (abs_le.1 e4).1
  have e8 : -(D * (ε₁ * (2 * |q| + ε₁))) ≤ D * (a ^ 2 - q ^ 2) := by
    have := mul_le_mul_of_nonneg_left e7 hD
    linarith [show D * -(ε₁ * (2 * |q| + ε₁)) = -(D * (ε₁ * (2 * |q| + ε₁))) by ring]
  have e9 : D * a ^ 2 = D * q ^ 2 + D * (a ^ 2 - q ^ 2) := by ring
  have e10 : D * (ε₁ * (2 * |q| + ε₁)) = D * ε₁ * (2 * |q| + ε₁) := by ring
  have e11 : r * A ≤ H / 16 := by linarith
  linarith

/-- **Core of the sub-solution property**: comparison on a cone with `δ₀ exp(−tψ(x/t))`. -/
theorem rate_le_of_cone {s₀ r ρ₀ θ L' K T₀ Tr B'' : ℝ} {ψ ψ' ψ'' : ℝ → ℝ} (hD : 0 < D)
    (hw : HasC21d w (Ioi 0 ×ˢ univ)) (hwc : ContinuousOn (Function.uncurry w) (Ici 0 ×ˢ univ))
    (hpos : ∀ t, 0 < t → ∀ x, 0 < w t x) (h1 : ∀ t, 0 < t → ∀ x, w t x ≤ 1)
    (hr : 0 < r) (hρ₀ : 0 < ρ₀) (hθ : 0 < θ)
    (hψ : ∀ s, HasDerivAt ψ (ψ' s) s) (hψ' : ∀ s, HasDerivAt ψ' (ψ'' s) s)
    (hc'' : Continuous ψ'')
    (hB'' : ∀ s ∈ Icc (s₀ - r) (s₀ + r), |ψ'' s| ≤ B'')
    (hψpos : ∀ s ∈ Icc (s₀ - r) (s₀ + r), ρ₀ / 2 ≤ ψ s)
    (hG : ∀ s ∈ Icc (s₀ - r) (s₀ + r), -(ψ s - s * ψ' s + D * ψ' s ^ 2) ≤ L' - 2 * θ)
    (hK : ∀ t, T₀ ≤ t → ∀ x, |x - s₀ * t| < r * t → w t x * (L' - K * w t x) ≤
      deriv (fun s => w s x) t - D * deriv (deriv (w t)) x)
    (hray : ∀ t, Tr ≤ t → exp (-(t * ψ (s₀ + r))) ≤ w t ((s₀ + r) * t) ∧
      exp (-(t * ψ (s₀ - r))) ≤ w t ((s₀ - r) * t)) :
    ∃ T > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ t, T ≤ t → ∀ s, |s - s₀| ≤ r →
      rateFn w (t, s) ≤ ψ s + Real.log (1 / δ₀) / t := by
  set I := Icc (s₀ - r) (s₀ + r) with hI
  have hKexp : ∀ᶠ t in atTop, |K| * exp (-(t * (ρ₀ / 2))) ≤ θ := by
    have : Tendsto (fun t : ℝ => |K| * exp (-(t * (ρ₀ / 2)))) atTop (𝓝 (|K| * 0)) :=
      (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.atTop_mul_const (by positivity)))).const_mul _
    rw [mul_zero] at this
    exact this.eventually (ge_mem_nhds hθ)
  obtain ⟨TK, hTK⟩ := eventually_atTop.1 hKexp
  set T := max (max (max T₀ 1) Tr) (max TK (D * |B''| / θ)) with hT
  have hT1 : 1 ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hT0 : 0 < T := by linarith
  have hTT₀ : T₀ ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hTr : Tr ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hTKT : TK ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hTB : D * |B''| / θ ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have hsl : ContinuousOn (fun x => w T x) (Icc ((s₀ - r) * T) ((s₀ + r) * T)) :=
    (hwc.comp (Continuous.prodMk_right T).continuousOn
      (fun x _ => ⟨hT0.le, trivial⟩)).mono (subset_univ _)
  obtain ⟨xm, hxm, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 (mul_le_mul_of_nonneg_right (by linarith) hT0.le)) hsl
  set δ₀ := min 1 (w T xm) with hδ₀
  have hδ₀0 : 0 < δ₀ := lt_min one_pos (hpos T hT0 xm)
  have hδ₀1 : δ₀ ≤ 1 := min_le_left _ _
  have hdiv : ∀ p : ℝ × ℝ, p ∈ coneC T s₀ r → p.2 / p.1 ∈ I := by
    intro p hp
    obtain ⟨h1', h2'⟩ := hp
    simp only [mem_ofPred_eq] at h1' h2'
    have ht : 0 < p.1 := lt_of_lt_of_le hT0 h1'
    have : |p.2 / p.1 - s₀| ≤ r := by
      rw [show p.2 / p.1 - s₀ = (p.2 - s₀ * p.1) / p.1 by field_simp, abs_div, abs_of_pos ht,
        div_le_iff₀ ht]
      exact h2'
    exact ⟨by linarith [(abs_le.1 this).1], by linarith [(abs_le.1 this).2]⟩
  have hZle1 : ∀ p : ℝ × ℝ, p ∈ coneC T s₀ r →
      expRate δ₀ ψ p ≤ δ₀ * exp (-(p.1 * (ρ₀ / 2))) := by
    intro p hp
    have ht : 0 < p.1 := lt_of_lt_of_le hT0 hp.1
    unfold expRate
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hδ₀0.le
    have := mul_le_mul_of_nonneg_left (hψpos _ (hdiv p hp)) ht.le
    linarith
  have hexp1 : ∀ p : ℝ × ℝ, p ∈ coneC T s₀ r → δ₀ * exp (-(p.1 * (ρ₀ / 2))) ≤ δ₀ := by
    intro p hp
    have ht : 0 < p.1 := lt_of_lt_of_le hT0 hp.1
    have h2 : exp (-(p.1 * (ρ₀ / 2))) ≤ 1 := exp_le_one_iff.2 (by
      have := mul_pos ht (by positivity : (0 : ℝ) < ρ₀ / 2); linarith)
    exact mul_le_of_le_one_right hδ₀0.le h2
  have key := fun T₁ => cone_sub_le (T₁ := T₁) (ψ := ψ) (ψ' := ψ') (ψ'' := ψ'') (L := L') (K := K)
    (s₀ := s₀) (r := r) (T := T) (δ₀ := δ₀) (w := w) hD hT0 hψ hψ' hc'' hδ₀0.le hw hwc
    (fun t ht x => ⟨(hpos t (hT0.trans_le ht) x).le, h1 t (hT0.trans_le ht) x⟩)
    (fun p hp => hK p.1 (hTT₀.trans (le_of_lt (hp.1 : T < p.1))) p.2 hp.2)
    (fun p hp => by
      have ht : T < p.1 := hp.1
      have ht0 : 0 < p.1 := hT0.trans ht
      have hs := hdiv p (coneO_subset _ _ _ hp)
      have e1 := hG _ hs
      have e2 : D * (ψ'' (p.2 / p.1) / p.1) ≤ θ := by
        have h3 : ψ'' (p.2 / p.1) ≤ |B''| := (le_abs_self _).trans ((hB'' _ hs).trans
          (le_abs_self _))
        have h4 : D * |B''| ≤ θ * p.1 := by
          rw [div_le_iff₀ hθ] at hTB
          have := mul_le_mul_of_nonneg_left ht.le hθ.le
          linarith
        rw [mul_div_assoc', div_le_iff₀ ht0]
        have := mul_le_mul_of_nonneg_left h3 hD.le
        linarith
      have e3 : K * expRate δ₀ ψ p ≤ θ := by
        have h3 := (hZle1 p (coneO_subset _ _ _ hp)).trans (hexp1 p (coneO_subset _ _ _ hp))
        have h3' := hZle1 p (coneO_subset _ _ _ hp)
        have h4 := hTK p.1 (hTKT.trans ht.le)
        have h5 : 0 ≤ expRate δ₀ ψ p := by unfold expRate; positivity
        have h6 : K * expRate δ₀ ψ p ≤ |K| * expRate δ₀ ψ p :=
          mul_le_mul_of_nonneg_right (le_abs_self K) h5
        have h8 : δ₀ * exp (-(p.1 * (ρ₀ / 2))) ≤ exp (-(p.1 * (ρ₀ / 2))) :=
          mul_le_of_le_one_left (exp_pos _).le hδ₀1
        have h7 : |K| * expRate δ₀ ψ p ≤ |K| * exp (-(p.1 * (ρ₀ / 2))) :=
          mul_le_mul_of_nonneg_left (h3'.trans h8) (abs_nonneg K)
        linarith
      linarith)
    (fun p hp => ((hZle1 p hp).trans (hexp1 p hp)).trans hδ₀1)
    (fun p hp hpO _ => by
      have ht : 0 < p.1 := lt_of_lt_of_le hT0 hp.1
      rcases coneC_boundary hp hpO with he | he | he
      · have hp2 : p.2 ∈ Icc ((s₀ - r) * T) ((s₀ + r) * T) := by
          have h2' := hp.2
          simp only [mem_ofPred_eq] at h2'
          rw [he] at h2'
          exact ⟨by linarith [(abs_le.1 h2').1], by linarith [(abs_le.1 h2').2]⟩
        calc expRate δ₀ ψ p ≤ δ₀ := (hZle1 p hp).trans (hexp1 p hp)
          _ ≤ w T xm := min_le_right _ _
          _ ≤ w p.1 p.2 := by rw [he]; exact hmin hp2
      · have hw' := (hray p.1 (hTr.trans hp.1)).1
        unfold expRate
        rw [show p.2 = (s₀ + r) * p.1 from he,
          show (s₀ + r) * p.1 / p.1 = s₀ + r by field_simp]
        exact (mul_le_of_le_one_left (exp_pos _).le hδ₀1).trans hw'
      · have hw' := (hray p.1 (hTr.trans hp.1)).2
        unfold expRate
        rw [show p.2 = (s₀ - r) * p.1 from he,
          show (s₀ - r) * p.1 / p.1 = s₀ - r by field_simp]
        exact (mul_le_of_le_one_left (exp_pos _).le hδ₀1).trans hw')
  refine ⟨T, hT0, δ₀, hδ₀0, fun t ht s hs => ?_⟩
  have ht0 : 0 < t := hT0.trans_le ht
  have hpC : (t, s * t) ∈ coneC T s₀ r := by
    refine ⟨ht, ?_⟩
    change |s * t - s₀ * t| ≤ r * t
    rw [← sub_mul, abs_mul, abs_of_pos ht0]
    exact mul_le_mul_of_nonneg_right hs ht0.le
  have h2 := key t (t, s * t) hpC le_rfl
  unfold expRate at h2
  simp only at h2
  rw [show s * t / t = s by field_simp] at h2
  have hw0 := hpos t ht0 (s * t)
  unfold rateFn
  simp only
  rw [div_le_iff₀ ht0]
  have h3 : Real.log (δ₀ * exp (-(t * ψ s))) ≤ Real.log (w t (s * t)) :=
    Real.log_le_log (by positivity) h2
  rw [Real.log_mul hδ₀0.ne' (exp_pos _).ne', Real.log_exp] at h3
  have h4 : Real.log (1 / δ₀) = -Real.log δ₀ := by rw [one_div, Real.log_inv]
  have h5 : (ψ s + Real.log (1 / δ₀) / t) * t = ψ s * t + Real.log (1 / δ₀) := by
    field_simp
  rw [h5, h4]
  linarith [mul_comm t (ψ s)]

/-- From the cone bound back to the upper rate. -/
theorem upperRate_le_of_rate_bound {ψ : ℝ → ℝ} {s₀ r T δ₀ A ε : ℝ}
    (hpos : ∀ t, 0 < t → ∀ x, 0 < w t x) (h1 : ∀ t, 0 < t → ∀ x, w t x ≤ 1)
    (hr : 0 < r) (hε : 0 < ε) (hA : 0 ≤ A)
    (hlip : ∀ s, |s - s₀| ≤ r → |ψ s - ψ s₀| ≤ A * |s - s₀|)
    (hfinal : ∀ t, T ≤ t → ∀ s, |s - s₀| ≤ r → rateFn w (t, s) ≤ ψ s + Real.log (1 / δ₀) / t) :
    upperRate w s₀ ≤ ψ s₀ + ε := by
  refine upperRate_le_of_eventually hpos h1 ?_
  have hT' : ∀ᶠ t in atTop, Real.log (1 / δ₀) / t ≤ ε / 2 := by
    have : Tendsto (fun t : ℝ => Real.log (1 / δ₀) / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    exact this.eventually (ge_mem_nhds (by positivity))
  have hpos' : (0 : ℝ) < min r (ε / (2 * (A + 1))) := lt_min hr (by positivity)
  filter_upwards [prod_mem_prod (hT'.and (eventually_ge_atTop T))
    (Metric.ball_mem_nhds s₀ hpos')] with p hp
  obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hp
  have hp3 : |p.2 - s₀| < min r (ε / (2 * (A + 1))) := by
    have := Metric.mem_ball.1 hp3; rwa [Real.dist_eq] at this
  have h2 := hfinal p.1 hp2 p.2 ((hp3.trans_le (min_le_left _ _)).le)
  have h3 := hlip p.2 ((hp3.trans_le (min_le_left _ _)).le)
  have h4 : A * |p.2 - s₀| ≤ ε / 2 := by
    have h5 : |p.2 - s₀| ≤ ε / (2 * (A + 1)) := (hp3.trans_le (min_le_right _ _)).le
    rw [le_div_iff₀ (by positivity)] at h5
    nlinarith [abs_nonneg (p.2 - s₀)]
  have h5 := (abs_le.1 h3).2
  have : rateFn w p = rateFn w (p.1, p.2) := rfl
  linarith

/-- Eventual lower bound of `w` on a ray from the upper rate. -/
theorem ray_lower_of_upperRate {s y Q : ℝ} (hpos : ∀ t, 0 < t → ∀ x, 0 < w t x)
    (hQ : ∀ᶠ p in atTop ×ˢ 𝓝 s, rateFn w p ≤ Q) (hy : upperRate w s < y) :
    ∀ᶠ t in atTop, exp (-(t * y)) ≤ w t (s * t) := by
  have hev := eventually_ray (eventually_lt_of_upperRate_lt hQ hy)
  filter_upwards [hev, eventually_gt_atTop 0] with t ht ht0
  have hw0 := hpos t ht0 (s * t)
  unfold rateFn at ht
  simp only at ht
  rw [div_lt_iff₀ ht0] at ht
  calc exp (-(t * y)) ≤ exp (Real.log (w t (s * t))) := exp_le_exp.2 (by linarith)
    _ = w t (s * t) := exp_log hw0

/-- **The upper rate function is a viscosity sub-solution.** -/
theorem isSpeedSub_upperRate (hD : 0 < D) (hΩ : IsOpen Ω) (hw : HasC21d w (Ioi 0 ×ˢ univ))
    (hwc : ContinuousOn (Function.uncurry w) (Ici 0 ×ˢ univ))
    (hpos : ∀ t, 0 < t → ∀ x, 0 < w t x) (h1 : ∀ t, 0 < t → ∀ x, w t x ≤ 1)
    (hfin : RateFin w Ω)
    (hlow : ∀ s₀ ∈ Ω, ∀ η > (0 : ℝ), ∃ K T r : ℝ, 0 < r ∧ ∀ t, T ≤ t → ∀ x,
      |x - s₀ * t| < r * t → w t x * (liminf R (𝓝 s₀) - η - K * w t x) ≤
        deriv (fun s => w s x) t - D * deriv (deriv (w t)) x) :
    IsSpeedSub D R Ω (upperRate w) := by
  refine ⟨upperSemicontinuousOn_upperRate hpos h1 hfin, fun φ hφ s₀ hs₀ hmax hρpos => ?_⟩
  set ρ₀ := upperRate w s₀ with hρ₀
  set q := deriv φ s₀ with hq
  set L := liminf R (𝓝 s₀) with hL
  by_contra hcon
  push Not at hcon
  set H := ρ₀ - s₀ * q + D * q ^ 2 + L with hH
  have hH0 : 0 < H := hcon
  obtain ⟨δ, hδ, hstrict⟩ := hmax
  set θ := H / 8 with hθ
  have hθ0 : 0 < θ := by positivity
  obtain ⟨K, T₀, r₀, hr₀, hK⟩ := hlow s₀ hs₀ θ hθ0
  obtain ⟨rΩ, hrΩ, hballΩ⟩ := Metric.isOpen_iff.1 hΩ s₀ hs₀
  have hφ'c : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  set ε₁ := min 1 (H / (8 * (|s₀| + D * (2 * |q| + 1) + 1))) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min one_pos (by positivity)
  have hε₁1 : ε₁ ≤ 1 := min_le_left _ _
  have hε₁H : |s₀| * ε₁ + D * ε₁ * (2 * |q| + ε₁) ≤ H / 8 := by
    have h2 : ε₁ ≤ H / (8 * (|s₀| + D * (2 * |q| + 1) + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h2
    have h3 : D * ε₁ * (2 * |q| + ε₁) ≤ D * ε₁ * (2 * |q| + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h4 : |s₀| * ε₁ + D * ε₁ * (2 * |q| + 1) ≤
        ε₁ * (|s₀| + D * (2 * |q| + 1) + 1) := by
      have := mul_nonneg hε₁0.le zero_le_one; nlinarith
    linarith
  obtain ⟨r₂, hr₂, hcont'⟩ := Metric.continuousAt_iff.1 hφ'c.continuousAt ε₁ hε₁0
  set r := min (min (min (δ / 2) (r₀ / 2)) (min (rΩ / 2) (r₂ / 2)))
    (min (H / (16 * (|q| + 1))) (ρ₀ / (4 * (|q| + 1)))) with hr
  have hr0 : 0 < r := lt_min (lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by positivity))) (lt_min (by positivity) (by positivity))
  have hrδ : r < δ := by
    have : r ≤ δ / 2 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    linarith
  have hrr₀ : r ≤ r₀ := by
    have : r ≤ r₀ / 2 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have hrΩ' : r < rΩ := by
    have : r ≤ rΩ / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hrr₂ : r ≤ r₂ / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrH : 2 * r * (|q| + 1) ≤ H / 8 := by
    have : r ≤ H / (16 * (|q| + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hrρ : (|q| + 1) * r ≤ ρ₀ / 4 := by
    have : r ≤ ρ₀ / (4 * (|q| + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hmemΩ : ∀ s, |s - s₀| ≤ r → s ∈ Ω := fun s hs => hballΩ (by
    rw [Metric.mem_ball, Real.dist_eq]; linarith)
  have hsp : s₀ + r ∈ Ω := hmemΩ _ (by simp [abs_of_pos hr0])
  have hsm : s₀ - r ∈ Ω := hmemΩ _ (by simp [abs_of_pos hr0])
  set mp := (ρ₀ - φ s₀) - (upperRate w (s₀ + r) - φ (s₀ + r)) with hmp
  set mm := (ρ₀ - φ s₀) - (upperRate w (s₀ - r) - φ (s₀ - r)) with hmm
  have hmp0 : 0 < mp := by
    have := hstrict (s₀ + r) hsp (by simp [abs_of_pos hr0, hrδ]) (by linarith)
    rw [hmp]; linarith
  have hmm0 : 0 < mm := by
    have := hstrict (s₀ - r) hsm (by simp [abs_of_pos hr0, hrδ]) (by linarith)
    rw [hmm]; linarith
  set m := min mp mm with hm
  have hm0 : 0 < m := lt_min hmp0 hmm0
  set γ := min (H / 8) (min (ρ₀ / 4) (m / 4)) with hγ
  have hγ0 : 0 < γ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hγH : γ ≤ H / 8 := min_le_left _ _
  have hγρ : γ ≤ ρ₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hγm : γ ≤ m / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hcφ : ∀ a, ∃ ha > (0 : ℝ), ∀ c, |c - a| < ha → |φ c - φ a| ≤ m / 8 := fun a => by
    obtain ⟨e, he, hb⟩ := Metric.continuousAt_iff.1 hφ.continuous.continuousAt (m / 8)
      (by positivity)
    exact ⟨e, he, fun c hc => by
      have := hb (by rwa [Real.dist_eq]); rw [Real.dist_eq] at this; exact this.le⟩
  obtain ⟨h₀, hh₀, hb₀⟩ := hcφ s₀
  obtain ⟨hp', hhp, hbp⟩ := hcφ (s₀ + r)
  obtain ⟨hm', hhm, hbm⟩ := hcφ (s₀ - r)
  set h := min (min h₀ hp') (min hm' (r₂ / 4)) with hhdef
  have hh0 : 0 < h := lt_min (lt_min hh₀ hhp) (lt_min hhm (by positivity))
  have hhr : h ≤ r₂ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have havg : ∀ a, (∀ c, |c - a| < h → |φ c - φ a| ≤ m / 8) →
      |avgFn φ h a - φ a| ≤ m / 8 := by
    intro a ha
    obtain ⟨c, hc, he⟩ := exists_avgFn_eq hφ.continuous hh0 a
    rw [he]
    exact ha c (by rw [abs_lt]; constructor <;> linarith [hc.1, hc.2])
  have ha₀ := havg s₀ fun c hc => hb₀ c (lt_of_lt_of_le hc ((min_le_left _ _).trans
    (min_le_left _ _)))
  have hap := havg (s₀ + r) fun c hc => hbp c (lt_of_lt_of_le hc ((min_le_left _ _).trans
    (min_le_right _ _)))
  have ham := havg (s₀ - r) fun c hc => hbm c (lt_of_lt_of_le hc ((min_le_right _ _).trans
    (min_le_left _ _)))
  set c₀ := ρ₀ - γ - avgFn φ h s₀ with hc₀
  set ψ : ℝ → ℝ := fun s => avgFn φ h s + c₀ with hψdef
  have hψ : ∀ s, HasDerivAt ψ (avgFn' φ h s) s := fun s =>
    (hasDerivAt_avgFn hφ.continuous s).add_const c₀
  have hψ' : ∀ s, HasDerivAt (avgFn' φ h) (avgFn'' φ h s) s := fun s => hasDerivAt_avgFn' hφ s
  have hc'' : Continuous (avgFn'' φ h) := continuous_avgFn'' hφ
  have hψs₀ : ψ s₀ = ρ₀ - γ := by simp only [hψdef, hc₀]; ring
  set I := Icc (s₀ - r) (s₀ + r) with hI
  have hψ'q : ∀ s ∈ I, |avgFn' φ h s - q| ≤ ε₁ := by
    intro s hs
    obtain ⟨c, hc, he⟩ := exists_avgFn'_eq hφ hh0 s
    rw [he]
    have : dist c s₀ < r₂ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hc.1, hc.2, hs.1, hs.2]
    exact (hcont' this).le
  have hψ'b : ∀ s ∈ I, |avgFn' φ h s| ≤ |q| + 1 := fun s hs => by
    have := hψ'q s hs
    have := abs_sub_abs_le_abs_sub (avgFn' φ h s) q
    linarith
  have hψlip : ∀ s ∈ I, |ψ s - ψ s₀| ≤ (|q| + 1) * r := fun s hs => by
    refine (abs_sub_le_of_deriv hψ hψ'b ⟨by linarith, by linarith⟩ hs).trans ?_
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      (by positivity)
  have hψpos : ∀ s ∈ I, ρ₀ / 2 ≤ ψ s := fun s hs => by
    have := hψlip s hs; rw [hψs₀] at this
    have := (abs_le.1 this).1; linarith
  have hG : ∀ s ∈ I, -(ψ s - s * avgFn' φ h s + D * avgFn' φ h s ^ 2) ≤ (L - θ) - 2 * θ := by
    intro s hs
    have := hamilton_bound (L := L) (H := H) (s := s) (s₀ := s₀) hD.le hr0.le hε₁0.le
      (hψlip s hs) (hψ'q s hs)
      (hψ'b s hs) (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩) hε₁H hrH hH0.le
    rw [hψs₀] at this
    linarith
  obtain ⟨B'', hB''⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := I) hc''.continuousOn
  have hray : ∀ s ∈ ({s₀ + r, s₀ - r} : Set ℝ), ∀ᶠ t in atTop,
      exp (-(t * ψ s)) ≤ w t (s * t) := by
    intro s hs
    have hsΩ : s ∈ Ω := by rcases hs with rfl | rfl <;> assumption
    have hmarg : upperRate w s + m / 4 ≤ ψ s := by
      rcases hs with rfl | rfl
      · have : ψ (s₀ + r) = avgFn φ h (s₀ + r) - avgFn φ h s₀ + ρ₀ - γ := by
          simp only [hψdef, hc₀]; ring
        rw [this]
        have := (abs_le.1 hap).1; have := (abs_le.1 ha₀).2
        have : m ≤ mp := min_le_left _ _
        rw [hmp] at this; linarith
      · have : ψ (s₀ - r) = avgFn φ h (s₀ - r) - avgFn φ h s₀ + ρ₀ - γ := by
          simp only [hψdef, hc₀]; ring
        rw [this]
        have := (abs_le.1 ham).1; have := (abs_le.1 ha₀).2
        have : m ≤ mm := min_le_right _ _
        rw [hmm] at this; linarith
    obtain ⟨Q, hQ⟩ := hfin s hsΩ
    exact (ray_lower_of_upperRate hpos hQ (by linarith : upperRate w s < ψ s)).mono
      fun t ht => ht
  obtain ⟨Tp, hTp⟩ := eventually_atTop.1 (hray (s₀ + r) (by simp))
  obtain ⟨Tm, hTm⟩ := eventually_atTop.1 (hray (s₀ - r) (by simp))
  obtain ⟨T, hT0, δ₀, hδ₀0, hfinal⟩ := rate_le_of_cone (ψ := ψ) (ψ' := avgFn' φ h)
    (ψ'' := avgFn'' φ h) (B'' := B'') (s₀ := s₀) (r := r) (ρ₀ := ρ₀) (θ := θ) (L' := L - θ)
    (K := K) (T₀ := T₀) (Tr := max Tp Tm) hD hw hwc hpos h1 hr0 hρpos hθ0 hψ hψ' hc''
    (fun s hs => by have := hB'' s hs; rwa [Real.norm_eq_abs] at this) hψpos hG
    (fun t ht x hx => hK t ht x (lt_of_lt_of_le hx (mul_le_mul_of_nonneg_right hrr₀
      (by nlinarith [abs_nonneg (x - s₀ * t)]))))
    (fun t ht => ⟨hTp t ((le_max_left _ _).trans ht), hTm t ((le_max_right _ _).trans ht)⟩)
  have hle := upperRate_le_of_rate_bound (ε := γ / 2) (A := |q| + 1) hpos h1 hr0
    (by positivity) (by positivity)
    (fun s hs => abs_sub_le_of_deriv hψ hψ'b ⟨by linarith, by linarith⟩
      ⟨by linarith [(abs_le.1 hs).1], by linarith [(abs_le.1 hs).2]⟩) hfinal
  rw [hψs₀] at hle
  linarith

end LiuLiuLam.Internal.Rate

end
