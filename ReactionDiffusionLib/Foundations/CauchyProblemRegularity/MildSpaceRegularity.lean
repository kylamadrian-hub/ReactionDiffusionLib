/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.HeatSemigroupRegularity

/-!
# Space regularity of whole-line mild solutions with a bounded measurable source

`IsWholeLineMild u Q a b M`: on the time interval `(a, b)`, `u` is a bounded continuous function
that satisfies the Duhamel formula of `u_t − u_xx = Q` restarted at every time of `(a, b)`, where
the source `Q` is bounded and measurable (not assumed continuous).

For such `u`:
* `wholeLineMild_hasDerivAt_space`: `u(t, ·)` is differentiable, with a bounded derivative;
* `wholeLineMild_deriv_lipschitz`: if `u` is Lipschitz in time, then `u_x(t, ·)` is Lipschitz, for
  every `t`;
* `wholeLineMild_deriv_continuousOn`: if `u_x(t, ·)` is uniformly Lipschitz, then `u_x` is jointly
  continuous.
-/

public section

namespace ReactionDiffusionLib.Cauchy

open Set Filter Topology MeasureTheory

/-- **Whole-line mild solution of `u_t − u_xx = Q` on the time interval `(a, b)`**, with a
bounded measurable source `Q` (no continuity of `Q` is assumed): `u` is continuous and bounded on
`(a, b) × ℝ` and satisfies the Duhamel formula restarted at every time `t₁ ∈ (a, b)`:
`u(t₁ + T) = G_T ⋆ u(t₁) + ∫₀ᵀ G_{T−τ} ⋆ Q(t₁ + τ) dτ`. -/
structure IsWholeLineMild (u Q : ℝ × ℝ → ℝ) (a b M : ℝ) : Prop where
  /-- The source is measurable. -/
  src_measurable : Measurable Q
  /-- The source is bounded. -/
  src_bound : ∀ q, |Q q| ≤ M
  /-- `u` is continuous on `(a, b) × ℝ`. -/
  continuousOn : ContinuousOn u (Ioo a b ×ˢ univ)
  /-- `u` is bounded on `(a, b) × ℝ`. -/
  bound : ∀ t ∈ Ioo a b, ∀ x, |u (t, x)| ≤ M
  /-- The Duhamel formula restarted at `t₁`. -/
  restart : ∀ t₁ T x, a < t₁ → 0 < T → t₁ + T < b →
    u (t₁ + T, x) = heatConv T (fun y => u (t₁, y)) x +
      ∫ τ in (0:ℝ)..T, ∫ z, heatKernel (T - τ) (x - z) * Q (t₁ + τ, z)

/-- A time slice of a mild solution is continuous. -/
lemma IsWholeLineMild.continuous_slice {u Q : ℝ × ℝ → ℝ} {a b M : ℝ}
    (hu : IsWholeLineMild u Q a b M) {t : ℝ}
    (ht : t ∈ Ioo a b) : Continuous (fun y => u (t, y)) :=
  hu.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
    (fun _ => ⟨ht, mem_univ _⟩)

/-- The interval of a mild solution can be shrunk. -/
lemma IsWholeLineMild.mono {u Q : ℝ × ℝ → ℝ} {a b M a' b' : ℝ}
    (hu : IsWholeLineMild u Q a b M) (ha : a ≤ a')
    (hb : b' ≤ b) : IsWholeLineMild u Q a' b' M where
  src_measurable := hu.src_measurable
  src_bound := hu.src_bound
  continuousOn := hu.continuousOn.mono (prod_mono (Ioo_subset_Ioo ha hb) Subset.rfl)
  bound t ht x := hu.bound t (Ioo_subset_Ioo ha hb ht) x
  restart t₁ T x h1 h2 h3 := hu.restart t₁ T x (by linarith) h2 (by linarith)

/-- **Space derivative of a mild solution.** `u(t, ·)` is differentiable; if `(t − T, t)` lies in
the interval of definition, the derivative is bounded by `2M/√T + 4M√T`. -/
theorem wholeLineMild_hasDerivAt_space {u Q : ℝ × ℝ → ℝ} {a b M : ℝ}
    (hu : IsWholeLineMild u Q a b M) {t T : ℝ}
    (hT : 0 < T) (hat : a < t - T) (htb : t < b) (x : ℝ) :
    HasDerivAt (fun y => u (t, y)) (deriv (fun y => u (t, y)) x) x ∧
      |deriv (fun y => u (t, y)) x| ≤ 2 * M / Real.sqrt T + 4 * M * Real.sqrt T := by
  obtain ⟨t₁, ht₁def⟩ : ∃ t₁, t₁ = t - T := ⟨_, rfl⟩
  have ht₁T : t₁ + T = t := by rw [ht₁def]; ring
  have hat₁ : a < t₁ := by rw [ht₁def]; exact hat
  have ht₁ : t₁ ∈ Ioo a b := ⟨hat₁, by linarith⟩
  have hφm : Measurable (fun y => u (t₁, y)) := (IsWholeLineMild.continuous_slice hu ht₁).measurable
  have hφM : ∀ y, |u (t₁, y)| ≤ M := hu.bound t₁ ht₁
  have h1 := hasDerivAt_heatConv_drift (c := 0) hT hφm.aestronglyMeasurable hφM x
  have hQm : Measurable (fun p : ℝ × ℝ => Q (t₁ + p.1, p.2)) :=
    hu.src_measurable.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)
  obtain ⟨-, -, h2⟩ :=
      hasDerivAt_heatPotential_drift (T := T) (M := M) (MA := 0) hT (a := fun _ => 0)
    (c := fun _ => 0) (f := fun τ z => Q (t₁ + τ, z)) continuousOn_const continuousOn_const
    (fun _ _ => le_rfl) hQm.aestronglyMeasurable
    (fun τ _ => (hu.src_measurable.comp measurable_prodMk_left).aestronglyMeasurable)
    (fun τ _ z => hu.src_bound _) x
  simp only [Real.exp_zero, one_mul, sub_zero] at h1 h2
  have hfun : (fun y => u (t, y)) = fun y => (∫ z, heatKernel T (y - z) * u (t₁, z)) +
      ∫ τ in (0:ℝ)..T, ∫ z, heatKernel (T - τ) (y - z) * Q (t₁ + τ, z) := by
    funext y
    have := hu.restart t₁ T y hat₁ hT (by linarith)
    rw [ht₁T] at this
    exact this
  have hd : HasDerivAt (fun y => u (t, y)) ((∫ z, eqK T (x - z) * u (t₁, z)) +
      ∫ τ in (0:ℝ)..T, ∫ z, eqK (T - τ) (x - z) * Q (t₁ + τ, z)) x := by
    rw [hfun]; exact h1.add h2
  refine ⟨by rw [hd.deriv]; exact hd, ?_⟩
  rw [hd.deriv]
  have hb1 : |∫ z, eqK T (x - z) * u (t₁, z)| ≤ 2 * M / Real.sqrt T := by
    have := abs_conv_heatKernelDeriv_le (c := 0) (y := x) hT hφM
    simpa only [sub_zero] using this
  have hb2 : |∫ τ in (0:ℝ)..T, ∫ z, eqK (T - τ) (x - z) * Q (t₁ + τ, z)| ≤
      2 * (2 * M) * Real.sqrt (T - 0) := by
    refine abs_integral_le_of_inv_sqrt hT.le fun ϑ h0 hϑ => ?_
    have := abs_conv_heatKernelDeriv_le (c := 0) (y := x) (s := T - ϑ) (by linarith)
      (f := fun z => Q (t₁ + ϑ, z)) (fun z => hu.src_bound _)
    simpa only [sub_zero] using this
  rw [sub_zero] at hb2
  refine (abs_add_le _ _).trans ?_
  linarith

/-- For a mild solution that is Lipschitz in time, `‖G_h ⋆ u(t) − u(t)‖_∞ ≤ (Λ + M) h`. -/
private lemma st_heat_incr {u Q : ℝ × ℝ → ℝ} {a b M Λ : ℝ} (hu : IsWholeLineMild u Q a b M)
    (hlip : ∀ t ∈ Ioo a b, ∀ t' ∈ Ioo a b, ∀ x, |u (t', x) - u (t, x)| ≤ Λ * |t' - t|)
    {t h : ℝ} (ht : a < t) (hh : 0 < h) (hth : t + h < b) (x : ℝ) :
    |heatConv h (fun y => u (t, y)) x - u (t, x)| ≤ (Λ + M) * h := by
  have hr := hu.restart t h x ht hh hth
  have hD : |∫ τ in (0:ℝ)..h, ∫ z, heatKernel (h - τ) (x - z) * Q (t + τ, z)| ≤ M * h := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := h) (C := M)
      (f := fun τ => ∫ z, heatKernel (h - τ) (x - z) * Q (t + τ, z))
      (fun τ _ => by rw [Real.norm_eq_abs]; exact dh_conv_abs_le _ _ fun z => hu.src_bound _)
    rwa [Real.norm_eq_abs, sub_zero, abs_of_pos hh] at this
  have hl := hlip t ⟨ht, by linarith⟩ (t + h) ⟨by linarith, hth⟩ x
  rw [show t + h - t = h by ring, abs_of_pos hh] at hl
  have e : heatConv h (fun y => u (t, y)) x - u (t, x) = (u (t + h, x) - u (t, x)) -
      ∫ τ in (0:ℝ)..h, ∫ z, heatKernel (h - τ) (x - z) * Q (t + τ, z) := by
    rw [hr]; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  linarith

/-- **`u_x(t, ·)` is Lipschitz, for every `t`**, for a mild solution that is Lipschitz in time. -/
theorem wholeLineMild_deriv_lipschitz {u Q : ℝ × ℝ → ℝ} {a b M Λ : ℝ}
    (hu : IsWholeLineMild u Q a b M)
    (hlip : ∀ t ∈ Ioo a b, ∀ t' ∈ Ioo a b, ∀ x, |u (t', x) - u (t, x)| ≤ Λ * |t' - t|)
    {t : ℝ} (ht : t ∈ Ioo a b) (x x' : ℝ) :
    |deriv (fun y => u (t, y)) x' - deriv (fun y => u (t, y)) x| ≤ (Λ + M) * |x' - x| := by
  have hT : 0 < (t - a) / 2 := by linarith [ht.1]
  have hTa : a < t - (t - a) / 2 := by linarith [ht.1]
  exact lipschitz_of_heatConv_incr (h₀ := b - t) (by linarith [ht.2])
    (IsWholeLineMild.continuous_slice hu ht).measurable (hu.bound t ht)
    (fun y => (wholeLineMild_hasDerivAt_space hu hT hTa ht.2 y).1)
    (fun h hh hhb y => st_heat_incr hu hlip ht.1 hh (by linarith) y) x x'

/-- Difference quotients of `u(t, ·)` approximate `u_x(t, ·)` at rate `Λ' c`. -/
private lemma st_dx_quot {u Q : ℝ × ℝ → ℝ} {a b M Λ' : ℝ}
    (hu : IsWholeLineMild u Q a b M) (hΛ' : 0 ≤ Λ')
    {t : ℝ} (ht : t ∈ Ioo a b)
    (hpl : ∀ x x', |deriv (fun y => u (t, y)) x' - deriv (fun y => u (t, y)) x| ≤ Λ' * |x' - x|)
    (x : ℝ) {c : ℝ} (hc : 0 < c) :
    |u (t, x + c) - u (t, x) - c * deriv (fun y => u (t, y)) x| ≤ Λ' * c * c := by
  have hT : 0 < (t - a) / 2 := by linarith [ht.1]
  have hTa : a < t - (t - a) / 2 := by linarith [ht.1]
  have hd : ∀ y, HasDerivAt (fun y => u (t, y)) (deriv (fun y => u (t, y)) y) y := fun y =>
    (wholeLineMild_hasDerivAt_space hu hT hTa ht.2 y).1
  obtain ⟨p, hp⟩ : ∃ p : ℝ → ℝ, p = deriv (fun y => u (t, y)) := ⟨_, rfl⟩
  rw [← hp] at hd hpl ⊢
  have h := (convex_Icc (0:ℝ) c).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => u (t, x + r) - r * p x) (f' := fun r => p (x + r) - p x) (C := Λ' * c)
    (fun r _ => by
      have h0 : HasDerivAt (fun r => u (t, x + r) - r * p x) (p (x + r) - 1 * p x) r :=
        (HasDerivAt.comp_const_add x r (hd (x + r))).sub ((hasDerivAt_id r).mul_const (p x))
      have h0' : HasDerivAt (fun r => u (t, x + r) - r * p x) (p (x + r) - p x) r :=
        h0.congr_deriv (by ring)
      exact h0'.hasDerivWithinAt)
    (fun r hr => by
      rw [Real.norm_eq_abs]
      have h1 := hpl x (x + r)
      rw [show x + r - x = r by ring, abs_of_nonneg hr.1] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hr.2 hΛ'))
    (left_mem_Icc.2 hc.le) (right_mem_Icc.2 hc.le)
  simp only [add_zero, zero_mul, sub_zero, Real.norm_eq_abs] at h
  rw [abs_of_pos hc] at h
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- **`u_x` is jointly continuous** when `u_x(t, ·)` is uniformly Lipschitz. -/
theorem wholeLineMild_deriv_continuousOn {u Q : ℝ × ℝ → ℝ} {a b M Λ' : ℝ}
    (hu : IsWholeLineMild u Q a b M)
    (hΛ' : 0 ≤ Λ')
    (hpl : ∀ t ∈ Ioo a b, ∀ x x',
      |deriv (fun y => u (t, y)) x' - deriv (fun y => u (t, y)) x| ≤ Λ' * |x' - x|) :
    ContinuousOn (fun q : ℝ × ℝ => deriv (fun y => u (q.1, y)) q.2) (Ioo a b ×ˢ univ) := by
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ × ℝ → ℝ, F = fun (k : ℕ) (q : ℝ × ℝ) =>
      ((k : ℝ) + 1) * (u (q.1, q.2 + 1 / ((k : ℝ) + 1)) - u (q.1, q.2)) := ⟨_, rfl⟩
  have hFc : ∀ k, ContinuousOn (F k) (Ioo a b ×ˢ univ) := by
    intro k
    rw [hF]
    have hmap : Continuous (fun q : ℝ × ℝ => ((q.1, q.2 + 1 / ((k : ℝ) + 1)) : ℝ × ℝ)) := by
      fun_prop
    have h1 : ContinuousOn (fun q : ℝ × ℝ => u (q.1, q.2 + 1 / ((k : ℝ) + 1)))
        (Ioo a b ×ˢ univ) :=
      hu.continuousOn.comp hmap.continuousOn (fun q hq => ⟨hq.1, mem_univ _⟩)
    exact continuousOn_const.mul (h1.sub hu.continuousOn)
  have hunif : TendstoUniformlyOn F (fun q : ℝ × ℝ => deriv (fun y => u (q.1, y)) q.2) atTop
      (Ioo a b ×ˢ univ) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hlim : Tendsto (fun k : ℕ => Λ' * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul Λ'
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with k hk q hq
    have hk1 : (0:ℝ) < (k : ℝ) + 1 := by positivity
    have hq1 : q.1 ∈ Ioo a b := hq.1
    obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = 1 / ((k : ℝ) + 1) := ⟨_, rfl⟩
    have hc : 0 < c := by rw [hcdef]; positivity
    have hkc : ((k : ℝ) + 1) * c = 1 := by rw [hcdef]; field_simp
    have hk' : Λ' * c < ε := by rw [hcdef]; exact hk
    have h1 := st_dx_quot hu hΛ' hq1 (hpl q.1 hq1) q.2 hc
    have hFk : F k q = ((k : ℝ) + 1) * (u (q.1, q.2 + c) - u (q.1, q.2)) := by
      rw [hF, hcdef]
    rw [Real.dist_eq, hFk]
    generalize u (q.1, q.2 + c) - u (q.1, q.2) = D at h1 ⊢
    generalize deriv (fun y => u (q.1, y)) q.2 = P at h1 ⊢
    have e : P - ((k : ℝ) + 1) * D = -(((k : ℝ) + 1) * (D - c * P)) := by
      have : ((k : ℝ) + 1) * (c * P) = P := by rw [← mul_assoc, hkc, one_mul]
      rw [mul_sub, this]; ring
    rw [e, abs_neg, abs_mul, abs_of_pos hk1]
    calc ((k : ℝ) + 1) * |D - c * P| ≤ ((k : ℝ) + 1) * (Λ' * c * c) :=
          mul_le_mul_of_nonneg_left h1 hk1.le
      _ = Λ' * c * (((k : ℝ) + 1) * c) := by ring
      _ = Λ' * c := by rw [hkc, mul_one]
      _ < ε := hk'
  exact hunif.continuousOn (Eventually.of_forall hFc).frequently

end ReactionDiffusionLib.Cauchy
