/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.MovingFrameMildSuper
public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.WeakComPrinQuadrant

/-!
# Calculus in the class `HasAEDerivs`: chain rule, bounded supersolutions, gluing

Tools for building whole-line weak supersolutions, in the form consumed by
`cauchy_le_of_movingSuper`, from barriers in the class `HasAEDerivs`.

* `gl_vy_bdd`, `gl_vy_aemeasurable`: for `v` in `HasAEDerivs`, `v_y` is bounded on compact subsets
  of the quadrant and a.e.-measurable there (these are not fields of `HasAEDerivs`).
* `HasAEDerivs.comp`: **chain rule**. If `F` is `C¹` with `F'` continuous, and `F' ∘ p` is
  absolutely continuous with a.e. derivative `F''(p) p'` along every `C¹` path `p` (true for `C²`
  functions, `gl_comp_ac_of_C2`, and for the truncation `smoothTrunc`, `smoothTrunc'_comp_ac`), then
  `F(v) ∈ HasAEDerivs` with `(F(v))_t = F'(v) v_t`, `(F(v))_y = F'(v) v_y`,
  `(F(v))_yy = F''(v) v_y² + F'(v) v_yy`.
* `HasAEDerivs.one_sub_exp_neg`: a nonnegative weak supersolution `V` of the *linear* equation
  `V_t = V_yy + β V_y + G V` (`0 ≤ G ≤ 1`) gives the bounded weak supersolution
  `1 − e^{−V} ∈ [0, 1)` of the *nonlinear* equation `W_t = W_yy + β W_y + G W − W²`: with
  `Ψ(v) = 1 − e^{−v}`, `G(Ψ'(v) v − Ψ(v)) + Ψ(v)² ≥ e^{−v}(v − 1 + e^{−v}) ≥ 0`.
  `HasAEDerivs.one_sub_exp_neg_translate`: the same on every
  translate, in the form consumed by `cauchy_le_of_movingSuper`.
* `HasAEDerivs.glue`: `w = v₁ − trn_η(v₁ − v₂ + 3η/2)`, a smoothed `min(v₁, v₂)`, is a weak
  supersolution of the linear equation (`G ≥ 0`) if `v₁` is one where `v₁ < v₂ + η/2` and `v₂`
  is one where `v₂ < v₁ + η/2`; `min(v₁, v₂) − 3η/2 ≤ w ≤ min(v₁, v₂)`. Key inequality:
  `smoothTrunc'(r)(r − 3η/2) ≤ smoothTrunc(r)` (`smoothTrunc'_mul_le`).
* `HasAEDerivs.mul_time`, `gl_mul_time_ineq`: multiplication by a positive `C¹` function `ζ(t)`; a
  supersolution with reaction `G − ζ'/ζ` becomes one with reaction `G`. Used to make the gluing
  scale invariant: glue `V₁/ζ`, `V₂/ζ` (reaction `g − ζ'/ζ ≥ 0`), then multiply back by `ζ`.
-/

public section

namespace ReactionDiffusionLib.Cauchy

open Set Filter Topology MeasureTheory ReactionDiffusionLib.Comparison

/-! ## `v_y` is bounded on compacts and measurable -/

private lemma gl_quadrant_subset (t₀ : ℝ) : quadrant t₀ ⊆ Ici t₀ ×ˢ Ici 0 := fun _ hq =>
  ⟨mem_Ici.2 (le_of_lt hq.1), mem_Ici.2 (le_of_lt hq.2)⟩

private lemma gl_quadrant_measurable (t₀ : ℝ) : MeasurableSet (quadrant t₀) :=
  measurableSet_Ioi.prod measurableSet_Ioi

/-- `v_y` is bounded on compact subsets of the quadrant: mean value theorem on `[y, y + 1]` and
the bound on `v_yy`. -/
private theorem gl_vy_bdd {v vt vy vyy : ℝ × ℝ → ℝ} {t₀ : ℝ} (hv : HasAEDerivs v vt vy vyy t₀)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKq : K ⊆ quadrant t₀) :
    ∃ B, ∀ q ∈ K, |vy q| ≤ B := by
  set e : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun p => (p.1.1, p.1.2 + p.2) with he
  have hec : Continuous e :=
    (continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).add
      continuous_snd)
  set K' := e '' (K ×ˢ Icc (0 : ℝ) 1) with hK'
  have hK'c : IsCompact K' := (hK.prod isCompact_Icc).image hec
  have hK'q : K' ⊆ quadrant t₀ := by
    rintro _ ⟨p, hp, rfl⟩
    have h1 := hKq hp.1
    exact ⟨h1.1, show 0 < p.1.2 + p.2 by have := hp.2.1; have : (0 : ℝ) < p.1.2 := h1.2; linarith⟩
  have hKK' : ∀ q ∈ K, ∀ s ∈ Icc (0 : ℝ) 1, (q.1, q.2 + s) ∈ K' := fun q hq s hs =>
    ⟨(q, s), ⟨hq, hs⟩, rfl⟩
  obtain ⟨A, hA⟩ := hK'c.exists_bound_of_continuousOn
    (hv.continuousOn.mono (hK'q.trans (gl_quadrant_subset t₀)))
  obtain ⟨M, hM⟩ := hv.bddOnCompact K' hK'c hK'q
  refine ⟨2 * A + M, fun q hq => ?_⟩
  have hq0 := hKq hq
  have hy : 0 < q.2 := hq0.2
  have ht : t₀ < q.1 := hq0.1
  -- mean value theorem on `[q.2, q.2 + 1]`
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun z => v (q.1, z)) (fun z => vy (q.1, z))
    (show q.2 < q.2 + 1 by linarith)
    (fun z hz => (hv.hasDerivAt_y q.1 z ht (hy.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun z hz => hv.hasDerivAt_y q.1 z ht (hy.trans hz.1))
  have hslope : |vy (q.1, ξ)| ≤ 2 * A := by
    rw [hξeq, show q.2 + 1 - q.2 = 1 by ring, div_one]
    have h1 := hA _ (hKK' q hq 1 ⟨zero_le_one, le_rfl⟩)
    have h0 := hA _ (hKK' q hq 0 ⟨le_rfl, zero_le_one⟩)
    simp only [add_zero, Real.norm_eq_abs] at h1 h0
    calc |v (q.1, q.2 + 1) - v (q.1, q.2)| ≤ |v (q.1, q.2 + 1)| + |v (q.1, q.2)| := abs_sub _ _
      _ ≤ 2 * A := by linarith
  have hdiff : |vy (q.1, ξ) - vy (q.1, q.2)| ≤ M := by
    rw [hv.eq_integral_yy q.1 q.2 ξ ht hy (hy.trans hξ.1)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := q.2) (b := ξ) (C := M)
      (f := fun z => vyy (q.1, z)) (fun z hz => by
        rw [uIoc_of_le hξ.1.le] at hz
        have hmem : (q.1, z) ∈ K' := by
          have := hKK' q hq (z - q.2) ⟨by linarith [hz.1], by linarith [hz.2, hξ.2]⟩
          simpa using this
        rw [Real.norm_eq_abs]; exact (hM _ hmem).2)
    rw [Real.norm_eq_abs] at this
    have hξ1 : |ξ - q.2| ≤ 1 := by
      rw [abs_of_pos (by linarith [hξ.1])]; linarith [hξ.2]
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM _ (hKK' q hq 0 ⟨le_rfl, zero_le_one⟩)).2
    calc _ ≤ M * |ξ - q.2| := this
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left hξ1 hM0
      _ = M := mul_one M
  have : vy q = vy (q.1, q.2) := rfl
  rw [this]
  calc |vy (q.1, q.2)| ≤ |vy (q.1, ξ)| + |vy (q.1, ξ) - vy (q.1, q.2)| := by
        have := abs_sub_abs_le_abs_sub (vy (q.1, ξ)) (vy (q.1, q.2))
        have := abs_sub_comm (vy (q.1, ξ)) (vy (q.1, q.2))
        linarith [abs_sub_abs_le_abs_sub (vy (q.1, q.2)) (vy (q.1, ξ))]
    _ ≤ 2 * A + M := by linarith

/-- `v_y` is a.e.-measurable on the quadrant: it is the pointwise limit of the continuous
difference quotients `(n + 1)(v(t, y + 1/(n+1)) − v(t, y))`. -/
private theorem gl_vy_aemeasurable {v vt vy vyy : ℝ × ℝ → ℝ} {t₀ : ℝ}
    (hv : HasAEDerivs v vt vy vyy t₀) :
    AEMeasurable vy (volume.restrict (quadrant t₀)) := by
  set f : ℕ → ℝ × ℝ → ℝ := fun n q =>
    (1 / ((n : ℝ) + 1))⁻¹ * (v (q.1, q.2 + 1 / ((n : ℝ) + 1)) - v q) with hf
  refine aemeasurable_of_tendsto_metrizable_ae atTop (f := f) (fun n => ?_) ?_
  · have hc : ContinuousOn (f n) (quadrant t₀) := by
      have h1 : ContinuousOn (fun q : ℝ × ℝ => v (q.1, q.2 + 1 / ((n : ℝ) + 1))) (quadrant t₀) := by
        refine hv.continuousOn.comp (continuous_fst.prodMk
          (continuous_snd.add continuous_const)).continuousOn fun q hq => ?_
        exact ⟨mem_Ici.2 hq.1.le, mem_Ici.2 (le_of_lt (add_pos hq.2 (by positivity)))⟩
      exact continuousOn_const.mul (h1.sub (hv.continuousOn.mono (gl_quadrant_subset t₀)))
    exact hc.aemeasurable (gl_quadrant_measurable t₀)
  · refine (ae_restrict_iff' (gl_quadrant_measurable t₀)).2 (Eventually.of_forall fun q hq => ?_)
    have hd := (hv.hasDerivAt_y q.1 q.2 hq.1 hq.2).tendsto_slope_zero_right
    have hseq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun n => by simp only [mem_Ioi]; positivity⟩
    have := hd.comp hseq
    refine this.congr fun n => ?_
    simp only [Function.comp, hf, smul_eq_mul]

/-! ## The chain rule -/

/-- A `C¹` function is Lipschitz on `[−M, M]`. -/
private lemma gl_lipschitzOn {F F' : ℝ → ℝ} (hF : ∀ r, HasDerivAt F (F' r) r) (hF'c : Continuous F')
    (M : ℝ) : ∃ K : NNReal, LipschitzOnWith K F (Icc (-M) M) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-M) M) hF'c.continuousOn
  refine ⟨C.toNNReal, Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (convex_Icc _ _) (fun x _ => (hF x).hasDerivWithinAt) fun x hx => ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
  exact (hC x hx).trans (le_max_left _ _)

/-- **Chain rule in `HasAEDerivs`.** -/
theorem HasAEDerivs.comp {v vt vy vyy : ℝ × ℝ → ℝ} {t₀ : ℝ} {F F' F'' : ℝ → ℝ}
    (hv : HasAEDerivs v vt vy vyy t₀)
    (hF : ∀ r, HasDerivAt F (F' r) r) (hF'c : Continuous F') (hF''m : Measurable F'')
    (hF''b : ∀ M, ∃ B, ∀ r, |r| ≤ M → |F'' r| ≤ B)
    (hcomp : ∀ (p py : ℝ → ℝ) (a b : ℝ), (∀ y ∈ uIcc a b, HasDerivAt p (py y) y) →
      ContinuousOn py (uIcc a b) →
      AbsolutelyContinuousOnInterval (fun y => F' (p y)) a b ∧
        ∀ᵐ y, y ∈ uIcc a b → HasDerivAt (fun y => F' (p y)) (F'' (p y) * py y) y) :
    HasAEDerivs (fun q => F (v q)) (fun q => F' (v q) * vt q) (fun q => F' (v q) * vy q)
      (fun q => F'' (v q) * vy q ^ 2 + F' (v q) * vyy q) t₀ := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun r => (hF r).continuousAt
  -- the time direction
  have htime : ∀ y t₁ t₂, 0 < y → t₀ < t₁ → t₀ < t₂ →
      IntervalIntegrable (fun s => F' (v (s, y)) * vt (s, y)) volume t₁ t₂ ∧
      F (v (t₂, y)) - F (v (t₁, y)) = ∫ s in t₁..t₂, F' (v (s, y)) * vt (s, y) := by
    intro y t₁ t₂ hy h1 h2
    have hint := hv.intervalIntegrable_t y t₁ t₂ hy h1 h2
    have heq : ∀ x ∈ Ioi t₀, v (x, y) = v (t₁, y) + ∫ s in t₁..x, vt (s, y) := fun x hx => by
      have := hv.eq_integral_t y t₁ x hy h1 hx; linarith
    have hsubI := uIcc_subset_Ioi_of_pos h1 h2
    have hac := ac_of_eq_intervalIntegral (G := fun x => v (x, y)) hint
      (fun x hx => heq x (hsubI hx))
    have hd := ae_hasDerivAt_of_eq_integral (G := fun x => v (x, y)) isOpen_Ioi hsubI hint heq
    obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn (s := uIcc t₁ t₂) hac.continuousOn
    obtain ⟨K, hK⟩ := gl_lipschitzOn hF hF'c M
    have hcac : AbsolutelyContinuousOnInterval (fun s => F (v (s, y))) t₁ t₂ :=
      hK.comp_absolutelyContinuousOnInterval (g := fun s => v (s, y)) (fun s hs => by
        have := hM s hs; rw [Real.norm_eq_abs, abs_le] at this; exact ⟨this.1, this.2⟩) hac
    have hcd : ∀ᵐ s, s ∈ uIcc t₁ t₂ →
        HasDerivAt (fun s => F (v (s, y))) (F' (v (s, y)) * vt (s, y)) s := by
      filter_upwards [hd] with s hs hsI
      exact (hF (v (s, y))).comp s (hs hsI)
    exact ftc_of_ac_ae hcac hcd
  -- the space direction
  have hspace : ∀ t y₁ y₂, t₀ < t → 0 < y₁ → 0 < y₂ →
      IntervalIntegrable (fun z => F'' (v (t, z)) * vy (t, z) ^ 2 + F' (v (t, z)) * vyy (t, z))
        volume y₁ y₂ ∧
      F' (v (t, y₂)) * vy (t, y₂) - F' (v (t, y₁)) * vy (t, y₁) =
        ∫ z in y₁..y₂, (F'' (v (t, z)) * vy (t, z) ^ 2 + F' (v (t, z)) * vyy (t, z)) := by
    intro t y₁ y₂ ht h1 h2
    have hyint := hv.intervalIntegrable_yy t y₁ y₂ ht h1 h2
    have heqy : ∀ z ∈ Ioi (0 : ℝ), vy (t, z) = vy (t, y₁) + ∫ w in y₁..z, vyy (t, w) :=
      fun z hz => by have := hv.eq_integral_yy t y₁ z ht h1 hz; linarith
    have hsubI := uIcc_subset_Ioi_of_pos h1 h2
    have hpyac := ac_of_eq_intervalIntegral (G := fun z => vy (t, z)) hyint
      (fun z hz => heqy z (hsubI hz))
    have hpyd := ae_hasDerivAt_of_eq_integral (G := fun z => vy (t, z)) isOpen_Ioi hsubI
      hyint heqy
    obtain ⟨hFac, hFd⟩ := hcomp (fun z => v (t, z)) (fun z => vy (t, z)) y₁ y₂
      (fun z hz => hv.hasDerivAt_y t z ht (hsubI hz)) hpyac.continuousOn
    have hd : ∀ᵐ z, z ∈ uIcc y₁ y₂ → HasDerivAt (fun z => F' (v (t, z)) * vy (t, z))
        (F'' (v (t, z)) * vy (t, z) ^ 2 + F' (v (t, z)) * vyy (t, z)) z := by
      filter_upwards [hFd, hpyd] with z h1 h2 hz
      exact ((h1 hz).mul (h2 hz)).congr_deriv (by ring)
    exact ftc_of_ac_ae (hFac.fun_mul hpyac) hd
  refine
    { continuousOn := hFc.comp_continuousOn hv.continuousOn
      hasDerivAt_y := fun t y ht hy => (hF (v (t, y))).comp y (hv.hasDerivAt_y t y ht hy)
      intervalIntegrable_t := fun y t₁ t₂ hy h1 h2 => (htime y t₁ t₂ hy h1 h2).1
      eq_integral_t := fun y t₁ t₂ hy h1 h2 => (htime y t₁ t₂ hy h1 h2).2
      intervalIntegrable_yy := fun t y₁ y₂ ht h1 h2 => (hspace t y₁ y₂ ht h1 h2).1
      eq_integral_yy := fun t y₁ y₂ ht h1 h2 => (hspace t y₁ y₂ ht h1 h2).2
      aemeasurable_t := ?_
      aemeasurable_yy := ?_
      bddOnCompact := ?_ }
  · have h1 : AEMeasurable (fun q => F' (v q)) (volume.restrict (quadrant t₀)) :=
      (hF'c.comp_continuousOn (hv.continuousOn.mono (gl_quadrant_subset t₀))).aemeasurable
        (gl_quadrant_measurable t₀)
    exact h1.mul hv.aemeasurable_t
  · have hvm : AEMeasurable v (volume.restrict (quadrant t₀)) :=
      (hv.continuousOn.mono (gl_quadrant_subset t₀)).aemeasurable (gl_quadrant_measurable t₀)
    have h1 : AEMeasurable (fun q => F' (v q)) (volume.restrict (quadrant t₀)) :=
      (hF'c.comp_continuousOn (hv.continuousOn.mono (gl_quadrant_subset t₀))).aemeasurable
        (gl_quadrant_measurable t₀)
    have h2 : AEMeasurable (fun q => F'' (v q)) (volume.restrict (quadrant t₀)) :=
      hF''m.comp_aemeasurable hvm
    exact (h2.mul ((gl_vy_aemeasurable hv).pow_const 2)).add (h1.mul hv.aemeasurable_yy)
  · intro K hK hKq
    obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn
      (hv.continuousOn.mono (hKq.trans (gl_quadrant_subset t₀)))
    obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-A) A)
      hF'c.continuousOn
    obtain ⟨B₂, hB₂⟩ := hF''b A
    obtain ⟨M, hM⟩ := hv.bddOnCompact K hK hKq
    obtain ⟨Bv, hBv⟩ := gl_vy_bdd hv hK hKq
    refine ⟨|B₁| * |M| + |B₂| * Bv ^ 2 + |B₁| * |M|, fun q hq => ?_⟩
    have hvA : |v q| ≤ A := by simpa [Real.norm_eq_abs] using hA q hq
    have hF1 : |F' (v q)| ≤ |B₁| := by
      have := hB₁ (v q) (abs_le.1 hvA |>.elim fun a b => ⟨a, b⟩)
      rw [Real.norm_eq_abs] at this; exact this.trans (le_abs_self _)
    have hF2 : |F'' (v q)| ≤ |B₂| := (hB₂ (v q) hvA).trans (le_abs_self _)
    have hvt : |vt q| ≤ |M| := (hM q hq).1.trans (le_abs_self _)
    have hvyy : |vyy q| ≤ |M| := (hM q hq).2.trans (le_abs_self _)
    have hvy : |vy q| ≤ Bv := hBv q hq
    have hvy2 : vy q ^ 2 ≤ Bv ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hvy 2
    constructor
    · rw [abs_mul]
      calc |F' (v q)| * |vt q| ≤ |B₁| * |M| := mul_le_mul hF1 hvt (abs_nonneg _) (abs_nonneg _)
        _ ≤ _ := by nlinarith [abs_nonneg B₁, abs_nonneg M, abs_nonneg B₂, sq_nonneg Bv]
    · calc |F'' (v q) * vy q ^ 2 + F' (v q) * vyy q|
          ≤ |F'' (v q) * vy q ^ 2| + |F' (v q) * vyy q| := abs_add_le _ _
        _ ≤ |B₂| * Bv ^ 2 + |B₁| * |M| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (vy q))]
          exact add_le_add (mul_le_mul hF2 hvy2 (sq_nonneg _) (abs_nonneg _))
            (mul_le_mul hF1 hvyy (abs_nonneg _) (abs_nonneg _))
        _ ≤ _ := by nlinarith [abs_nonneg B₁, abs_nonneg M]

/-- The composition hypothesis of `HasAEDerivs.comp` for a `C²` function. -/
private lemma gl_comp_ac_of_C2 {F' F'' : ℝ → ℝ} (hF' : ∀ r, HasDerivAt F' (F'' r) r)
    (hF''c : Continuous F'') (p py : ℝ → ℝ) (a b : ℝ)
    (hp : ∀ y ∈ uIcc a b, HasDerivAt p (py y) y) (hpy : ContinuousOn py (uIcc a b)) :
    AbsolutelyContinuousOnInterval (fun y => F' (p y)) a b ∧
      ∀ᵐ y, y ∈ uIcc a b → HasDerivAt (fun y => F' (p y)) (F'' (p y) * py y) y := by
  have hd : ∀ y ∈ uIcc a b, HasDerivAt (fun y => F' (p y)) (F'' (p y) * py y) y :=
    fun y hy => (hF' (p y)).comp y (hp y hy)
  have hpc : ContinuousOn p (uIcc a b) := fun y hy => (hp y hy).continuousAt.continuousWithinAt
  exact ⟨ac_of_hasDerivAt_of_continuousOn hd ((hF''c.comp_continuousOn hpc).mul hpy),
    ae_of_all _ hd⟩

/-! ## From a linear to a bounded nonlinear supersolution -/

/-- **`1 − e^{−V}`.** A nonnegative weak supersolution `V` of the linear equation
`V_t = V_yy + β V_y + G V` (`0 ≤ G ≤ 1`) gives the weak supersolution `W = 1 − e^{−V}` of
`W_t = W_yy + β W_y + G W − W²`. -/
theorem HasAEDerivs.one_sub_exp_neg {v vt vy vyy G : ℝ × ℝ → ℝ} {β : ℝ → ℝ} {t₀ : ℝ}
    (hv : HasAEDerivs v vt vy vyy t₀)
    (hsup : ∀ᵐ q ∂(volume.restrict (quadrant t₀)), G q * v q ≤ vt q - vyy q - β q.1 * vy q)
    (hv0 : ∀ q ∈ quadrant t₀, 0 ≤ v q) (hG : ∀ q, 0 ≤ G q ∧ G q ≤ 1) :
    HasAEDerivs (fun q => 1 - Real.exp (-v q)) (fun q => Real.exp (-v q) * vt q)
      (fun q => Real.exp (-v q) * vy q)
      (fun q => -Real.exp (-v q) * vy q ^ 2 + Real.exp (-v q) * vyy q) t₀ ∧
    ∀ᵐ q ∂(volume.restrict (quadrant t₀)),
      G q * (1 - Real.exp (-v q)) - (1 - Real.exp (-v q)) ^ 2 ≤
        Real.exp (-v q) * vt q - (-Real.exp (-v q) * vy q ^ 2 + Real.exp (-v q) * vyy q) -
          β q.1 * (Real.exp (-v q) * vy q) := by
  have hF : ∀ r, HasDerivAt (fun r => 1 - Real.exp (-r)) (Real.exp (-r)) r := fun r => by
    have := ((hasDerivAt_neg r).exp).const_sub 1
    convert this using 1; ring
  have hF' : ∀ r, HasDerivAt (fun r => Real.exp (-r)) (-Real.exp (-r)) r := fun r => by
    have := (hasDerivAt_neg r).exp
    convert this using 1; ring
  have hc : Continuous (fun r : ℝ => Real.exp (-r)) := by fun_prop
  have hc' : Continuous (fun r : ℝ => -Real.exp (-r)) := by fun_prop
  refine ⟨HasAEDerivs.comp (F := fun r => 1 - Real.exp (-r)) (F' := fun r => Real.exp (-r))
    (F'' := fun r => -Real.exp (-r)) hv hF hc hc'.measurable (fun M => ⟨Real.exp M, fun r hr => by
      rw [abs_neg, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (by linarith [neg_abs_le r, abs_le.1 hr])⟩)
    (fun p py a b hp hpy => gl_comp_ac_of_C2 hF' hc' p py a b hp hpy), ?_⟩
  filter_upwards [hsup, ae_restrict_mem (gl_quadrant_measurable t₀)] with q hq hqm
  have hv0q := hv0 q hqm
  set E := Real.exp (-v q) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have h1 : 1 - v q ≤ E := by have := Real.add_one_le_exp (-v q); linarith
  have h2 : E * (1 + v q) ≤ 1 := by
    have h := Real.add_one_le_exp (v q)
    have hEe : E * Real.exp (v q) = 1 := by rw [hE, ← Real.exp_add]; simp
    nlinarith
  have hG0 := (hG q).1
  have hG1 := (hG q).2
  have key : G q * (1 - E) - (1 - E) ^ 2 ≤ E * (G q * v q) := by
    have h3 : G q * (E * v q - 1 + E) ≥ E * v q - 1 + E := by
      have : E * v q - 1 + E ≤ 0 := by nlinarith
      nlinarith
    nlinarith [mul_nonneg hE0.le (show 0 ≤ v q - 1 + E by linarith)]
  have hmul := mul_le_mul_of_nonneg_left hq hE0.le
  nlinarith [mul_nonneg hE0.le (sq_nonneg (vy q))]

/-- `HasAEDerivs.one_sub_exp_neg` on every translate (the form consumed by
`cauchy_le_of_movingSuper`). -/
theorem HasAEDerivs.one_sub_exp_neg_translate {V : ℝ × ℝ → ℝ} {g β : ℝ → ℝ} {t₀ : ℝ}
    (hV : ∀ c : ℝ, ∃ vt vy vyy : ℝ × ℝ → ℝ,
      HasAEDerivs (fun q => V (q.1, q.2 + c)) vt vy vyy t₀ ∧
      ∀ᵐ q ∂(volume.restrict (quadrant t₀)),
        g (q.2 + c) * V (q.1, q.2 + c) ≤ vt q - vyy q - β q.1 * vy q)
    (hV0 : ∀ t y, t₀ < t → 0 ≤ V (t, y)) (hg : ∀ y, 0 ≤ g y ∧ g y ≤ 1) :
    ∀ c : ℝ, ∃ wt wy wyy : ℝ × ℝ → ℝ,
      HasAEDerivs (fun q => 1 - Real.exp (-V (q.1, q.2 + c))) wt wy wyy t₀ ∧
      ∀ᵐ q ∂(volume.restrict (quadrant t₀)),
        g (q.2 + c) * (1 - Real.exp (-V (q.1, q.2 + c))) -
          (1 - Real.exp (-V (q.1, q.2 + c))) ^ 2 ≤ wt q - wyy q - β q.1 * wy q := by
  intro c
  obtain ⟨vt, vy, vyy, hd, hi⟩ := hV c
  obtain ⟨h1, h2⟩ := HasAEDerivs.one_sub_exp_neg (G := fun q => g (q.2 + c)) hd hi
    (fun q hq => hV0 _ _ hq.1) (fun q => hg _)
  exact ⟨_, _, _, h1, h2⟩

/-! ## Gluing two linear supersolutions -/

lemma smoothTrunc_eq_of_ge {η r : ℝ} (hη : 0 < η)
    (hr : 2 * η ≤ r) : smoothTrunc η r = r - 3 * η / 2 := by
  unfold smoothTrunc
  rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  field_simp
  ring

lemma sub_le_smoothTrunc {η r : ℝ} (hη : 0 < η) : r - 3 * η / 2 ≤ smoothTrunc η r := by
  rcases le_total (2 * η) r with h | h
  · rw [smoothTrunc_eq_of_ge hη h]
  · rcases le_total r η with h' | h'
    · rw [smoothTrunc_eq_zero hη h']; linarith
    · unfold smoothTrunc
      rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (r - 2 * η)]

private lemma gl_trn_le {η r : ℝ} (hη : 0 < η) : smoothTrunc η r ≤ max r 0 := by
  rcases le_total r η with h | h
  · rw [smoothTrunc_eq_zero hη h]; exact le_max_right _ _
  · exact (smoothTrunc_le_self hη (by linarith)).trans (le_max_left _ _)

/-- The key inequality of the gluing: `smoothTrunc'(r) (r − 3η/2) ≤ smoothTrunc(r)`. -/
lemma smoothTrunc'_mul_le {η r : ℝ} (hη : 0 < η) : smoothTrunc' η r *
    (r - 3 * η / 2) ≤ smoothTrunc η r := by
  rcases le_total (2 * η) r with h | h
  · rw [smoothTrunc_eq_of_ge hη h, smoothTrunc'_eq_one hη h]; ring_nf; rfl
  · rcases le_total r η with h' | h'
    · rw [smoothTrunc_eq_zero hη h', smoothTrunc'_eq_zero hη h']; ring_nf; rfl
    · unfold smoothTrunc smoothTrunc'
      rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hη (by positivity)]
      nlinarith [mul_nonneg (show 0 ≤ r - η by linarith) (show 0 ≤ 2 * η - r by linarith)]

private lemma gl_trn''_measurable (η : ℝ) : Measurable (smoothTrunc'' η) := by
  unfold smoothTrunc''
  refine ((Measurable.ite measurableSet_Ioi measurable_const measurable_const).sub
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)).div_const η

private lemma gl_trn''_abs_le {η : ℝ} (hη : 0 < η) (r : ℝ) : |smoothTrunc'' η r| ≤ 1 / η := by
  unfold smoothTrunc''
  rw [abs_div, abs_of_pos hη]
  refine div_le_div_of_nonneg_right ?_ hη.le
  split_ifs <;> norm_num

private lemma gl_add_const {v vt vy vyy : ℝ × ℝ → ℝ} {t₀ : ℝ} (hv : HasAEDerivs v vt vy vyy t₀)
    (c : ℝ) : HasAEDerivs (fun q => v q + c) vt vy vyy t₀ where
  continuousOn := hv.continuousOn.add continuousOn_const
  hasDerivAt_y t y ht hy := (hv.hasDerivAt_y t y ht hy).add_const c
  intervalIntegrable_t := hv.intervalIntegrable_t
  eq_integral_t y t₁ t₂ h0 h1 h2 := by rw [← hv.eq_integral_t y t₁ t₂ h0 h1 h2]; ring
  intervalIntegrable_yy := hv.intervalIntegrable_yy
  eq_integral_yy := hv.eq_integral_yy
  aemeasurable_t := hv.aemeasurable_t
  aemeasurable_yy := hv.aemeasurable_yy
  bddOnCompact := hv.bddOnCompact

/-- **Gluing two linear supersolutions** (in the class `HasAEDerivs`). Let `v₁`, `v₂` be in
`HasAEDerivs` on the quadrant, `G ≥ 0`, and suppose that `v₁` is a weak supersolution of
`v_t = v_yy + β v_y + G v` a.e. where `v₁ < v₂ + η/2`, and `v₂` is one a.e. where
`v₂ < v₁ + η/2`. Then `w = v₁ − trn_η(v₁ − v₂ + 3η/2)` (a smoothed `min(v₁, v₂)`, equal to `v₁`
where `v₁ ≤ v₂ − η/2` and to `v₂` where `v₂ ≤ v₁ − η/2`) is in `HasAEDerivs` and is a weak
supersolution everywhere; `min(v₁, v₂) − 3η/2 ≤ w ≤ min(v₁, v₂)`. -/
theorem HasAEDerivs.glue {v₁ v₁t v₁y v₁yy v₂ v₂t v₂y v₂yy G : ℝ × ℝ → ℝ} {β : ℝ → ℝ} {t₀ η : ℝ}
    (hη : 0 < η) (hv₁ : HasAEDerivs v₁ v₁t v₁y v₁yy t₀) (hv₂ : HasAEDerivs v₂ v₂t v₂y v₂yy t₀)
    (hs₁ : ∀ᵐ q ∂(volume.restrict (quadrant t₀)), v₁ q < v₂ q + η / 2 →
      G q * v₁ q ≤ v₁t q - v₁yy q - β q.1 * v₁y q)
    (hs₂ : ∀ᵐ q ∂(volume.restrict (quadrant t₀)), v₂ q < v₁ q + η / 2 →
      G q * v₂ q ≤ v₂t q - v₂yy q - β q.1 * v₂y q)
    (hG : ∀ q, 0 ≤ G q) :
    HasAEDerivs (fun q => v₁ q - smoothTrunc η (v₁ q - v₂ q + 3 * η / 2))
      (fun q => v₁t q - smoothTrunc' η (v₁ q - v₂ q + 3 * η / 2) * (v₁t q - v₂t q))
      (fun q => v₁y q - smoothTrunc' η (v₁ q - v₂ q + 3 * η / 2) * (v₁y q - v₂y q))
      (fun q => v₁yy q - (smoothTrunc'' η (v₁ q - v₂ q + 3 * η / 2) * (v₁y q - v₂y q) ^ 2 +
        smoothTrunc' η (v₁ q - v₂ q + 3 * η / 2) * (v₁yy q - v₂yy q))) t₀ ∧
    (∀ᵐ q ∂(volume.restrict (quadrant t₀)),
      G q * (v₁ q - smoothTrunc η (v₁ q - v₂ q + 3 * η / 2)) ≤
        (v₁t q - smoothTrunc' η (v₁ q - v₂ q + 3 * η / 2) * (v₁t q - v₂t q)) -
        (v₁yy q - (smoothTrunc'' η (v₁ q - v₂ q + 3 * η / 2) * (v₁y q - v₂y q) ^ 2 +
          smoothTrunc' η (v₁ q - v₂ q + 3 * η / 2) * (v₁yy q - v₂yy q))) -
        β q.1 * (v₁y q - smoothTrunc' η (v₁ q - v₂ q + 3 * η / 2) * (v₁y q - v₂y q))) ∧
    (∀ q, v₁ q - smoothTrunc η (v₁ q - v₂ q + 3 * η / 2) ≤ min (v₁ q) (v₂ q)) ∧
    (∀ q, min (v₁ q) (v₂ q) - 3 * η / 2 ≤ v₁ q - smoothTrunc η (v₁ q - v₂ q + 3 * η / 2)) := by
  have hd := gl_add_const (hasAEDerivs_sub hv₁ hv₂) (3 * η / 2)
  have hT := HasAEDerivs.comp (F := smoothTrunc η) (F' := smoothTrunc' η) (F'' := smoothTrunc'' η)
      hd (smoothTrunc_hasDerivAt hη)
    (smoothTrunc'_continuous η) (gl_trn''_measurable η) (fun M => ⟨1 / η, fun r _ =>
        gl_trn''_abs_le hη r⟩)
    (fun p py a b hp hpy => smoothTrunc'_comp_ac hp hpy)
  refine ⟨hasAEDerivs_sub hv₁ hT, ?_, fun q => ?_, fun q => ?_⟩
  · filter_upwards [hs₁, hs₂] with q h1 h2
    set d := v₁ q - v₂ q + 3 * η / 2 with hdd
    set T' := smoothTrunc' η d with hT'
    have hT'0 : 0 ≤ T' := smoothTrunc'_nonneg hη d
    have hT'1 : T' ≤ 1 := smoothTrunc'_le_one hη d
    have hT''0 : 0 ≤ smoothTrunc'' η d * (v₁y q - v₂y q) ^ 2 :=
      mul_nonneg (smoothTrunc''_nonneg hη d) (sq_nonneg _)
    -- the two weighted supersolution inequalities
    have e1 : (1 - T') * (G q * v₁ q) ≤ (1 - T') * (v₁t q - v₁yy q - β q.1 * v₁y q) := by
      rcases (sub_nonneg.2 hT'1).lt_or_eq with hlt | heq
      · refine mul_le_mul_of_nonneg_left (h1 ?_) hlt.le
        by_contra hc
        have : smoothTrunc' η d = 1 := smoothTrunc'_eq_one hη (by rw [hdd]; linarith)
        rw [← hT'] at this; linarith
      · rw [← heq]; simp
    have e2 : T' * (G q * v₂ q) ≤ T' * (v₂t q - v₂yy q - β q.1 * v₂y q) := by
      rcases hT'0.lt_or_eq with hlt | heq
      · refine mul_le_mul_of_nonneg_left (h2 ?_) hlt.le
        by_contra hc
        have : smoothTrunc' η d = 0 := smoothTrunc'_eq_zero hη (by rw [hdd]; linarith)
        rw [← hT'] at this; linarith
      · rw [← heq]; simp
    have hkey : T' * (d - 3 * η / 2) ≤ smoothTrunc η d := smoothTrunc'_mul_le hη
    have hGk := mul_le_mul_of_nonneg_left hkey (hG q)
    have hdiff : d - 3 * η / 2 = v₁ q - v₂ q := by rw [hdd]; ring
    rw [hdiff] at hGk
    nlinarith
  · have h1 := smoothTrunc_nonneg hη (v₁ q - v₂ q + 3 * η / 2)
    have h2 := sub_le_smoothTrunc (r := v₁ q - v₂ q + 3 * η / 2) hη
    exact le_min (by linarith) (by linarith)
  · have h := gl_trn_le (r := v₁ q - v₂ q + 3 * η / 2) hη
    rcases le_total (v₁ q - v₂ q + 3 * η / 2) 0 with h' | h'
    · rw [max_eq_right h'] at h
      have := min_le_left (v₁ q) (v₂ q)
      linarith
    · rw [max_eq_left h'] at h
      have := min_le_right (v₁ q) (v₂ q)
      linarith

/-! ## Multiplying by a function of time -/

/-- **Product with a `C¹` function of time.** -/
theorem HasAEDerivs.mul_time {v vt vy vyy : ℝ × ℝ → ℝ} {ζ ζ' : ℝ → ℝ} {t₀ : ℝ}
    (hv : HasAEDerivs v vt vy vyy t₀) (hζ : ∀ t, HasDerivAt ζ (ζ' t) t) (hζ' : Continuous ζ') :
    HasAEDerivs (fun q => ζ q.1 * v q) (fun q => ζ' q.1 * v q + ζ q.1 * vt q)
      (fun q => ζ q.1 * vy q) (fun q => ζ q.1 * vyy q) t₀ := by
  have hζc : Continuous ζ := continuous_iff_continuousAt.2 fun t => (hζ t).continuousAt
  have htime : ∀ y t₁ t₂, 0 < y → t₀ < t₁ → t₀ < t₂ →
      IntervalIntegrable (fun s => ζ' s * v (s, y) + ζ s * vt (s, y)) volume t₁ t₂ ∧
      ζ t₂ * v (t₂, y) - ζ t₁ * v (t₁, y) = ∫ s in t₁..t₂, (ζ' s * v (s, y) + ζ s * vt (s, y)) := by
    intro y t₁ t₂ hy h1 h2
    have hint := hv.intervalIntegrable_t y t₁ t₂ hy h1 h2
    have heq : ∀ x ∈ Ioi t₀, v (x, y) = v (t₁, y) + ∫ s in t₁..x, vt (s, y) := fun x hx => by
      have := hv.eq_integral_t y t₁ x hy h1 hx; linarith
    have hsubI := uIcc_subset_Ioi_of_pos h1 h2
    have hac := ac_of_eq_intervalIntegral (G := fun x => v (x, y)) hint
      (fun x hx => heq x (hsubI hx))
    have hd := ae_hasDerivAt_of_eq_integral (G := fun x => v (x, y)) isOpen_Ioi hsubI hint heq
    have hζac := ac_of_hasDerivAt_of_continuousOn (fun t _ => hζ t) hζ'.continuousOn
      (a := t₁) (b := t₂)
    exact ftc_of_ac_ae (hζac.fun_mul hac) (ae_hasDerivAt_mul (ae_of_all _ fun t _ => hζ t) hd)
  refine
    { continuousOn := (hζc.comp continuous_fst).continuousOn.mul hv.continuousOn
      hasDerivAt_y := fun t y ht hy => (hv.hasDerivAt_y t y ht hy).const_mul (ζ t)
      intervalIntegrable_t := fun y t₁ t₂ hy h1 h2 => (htime y t₁ t₂ hy h1 h2).1
      eq_integral_t := fun y t₁ t₂ hy h1 h2 => (htime y t₁ t₂ hy h1 h2).2
      intervalIntegrable_yy := fun t y₁ y₂ ht h1 h2 =>
        (hv.intervalIntegrable_yy t y₁ y₂ ht h1 h2).const_mul (ζ t)
      eq_integral_yy := fun t y₁ y₂ ht h1 h2 => by
        simp only
        rw [intervalIntegral.integral_const_mul, ← hv.eq_integral_yy t y₁ y₂ ht h1 h2]; ring
      aemeasurable_t := ?_
      aemeasurable_yy := ?_
      bddOnCompact := ?_ }
  · have hvm : AEMeasurable v (volume.restrict (quadrant t₀)) :=
      (hv.continuousOn.mono (gl_quadrant_subset t₀)).aemeasurable (gl_quadrant_measurable t₀)
    exact ((hζ'.comp continuous_fst).aemeasurable.mul hvm).add
      ((hζc.comp continuous_fst).aemeasurable.mul hv.aemeasurable_t)
  · exact (hζc.comp continuous_fst).aemeasurable.mul hv.aemeasurable_yy
  · intro K hK hKq
    obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn
      (hv.continuousOn.mono (hKq.trans (gl_quadrant_subset t₀)))
    obtain ⟨Z, hZ⟩ := hK.exists_bound_of_continuousOn (hζc.comp continuous_fst).continuousOn
    obtain ⟨Z', hZ'⟩ := hK.exists_bound_of_continuousOn (hζ'.comp continuous_fst).continuousOn
    obtain ⟨M, hM⟩ := hv.bddOnCompact K hK hKq
    refine ⟨|Z'| * |A| + |Z| * |M|, fun q hq => ?_⟩
    have h1 : |ζ q.1| ≤ |Z| := by
      have := hZ q hq; rw [Real.norm_eq_abs] at this; exact this.trans (le_abs_self _)
    have h2 : |ζ' q.1| ≤ |Z'| := by
      have := hZ' q hq; rw [Real.norm_eq_abs] at this; exact this.trans (le_abs_self _)
    have h3 : |v q| ≤ |A| := by
      have := hA q hq; rw [Real.norm_eq_abs] at this; exact this.trans (le_abs_self _)
    have h4 : |vt q| ≤ |M| := (hM q hq).1.trans (le_abs_self _)
    have h5 : |vyy q| ≤ |M| := (hM q hq).2.trans (le_abs_self _)
    constructor
    · calc |ζ' q.1 * v q + ζ q.1 * vt q| ≤ |ζ' q.1 * v q| + |ζ q.1 * vt q| := abs_add_le _ _
        _ ≤ |Z'| * |A| + |Z| * |M| := by
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul h2 h3 (abs_nonneg _) (abs_nonneg _))
            (mul_le_mul h1 h4 (abs_nonneg _) (abs_nonneg _))
    · rw [abs_mul]
      calc |ζ q.1| * |vyy q| ≤ |Z| * |M| := mul_le_mul h1 h5 (abs_nonneg _) (abs_nonneg _)
        _ ≤ _ := by nlinarith [abs_nonneg Z', abs_nonneg A]

/-- Transfer of the supersolution inequality through `ζ(t) ·`: if
`(G − ζ'/ζ) v ≤ v_t − v_yy − β v_y` and `ζ > 0`, then `G (ζ v) ≤ (ζ v)_t − (ζ v)_yy − β (ζ v)_y`. -/
private lemma gl_mul_time_ineq {G v vt vy vyy β ζ ζ' : ℝ} (hζ : 0 < ζ)
    (h : (G - ζ' / ζ) * v ≤ vt - vyy - β * vy) :
    G * (ζ * v) ≤ (ζ' * v + ζ * vt) - ζ * vyy - β * (ζ * vy) := by
  have := mul_le_mul_of_nonneg_left h hζ.le
  have e : ζ * ((G - ζ' / ζ) * v) = G * (ζ * v) - ζ' * v := by field_simp
  nlinarith

end ReactionDiffusionLib.Cauchy
