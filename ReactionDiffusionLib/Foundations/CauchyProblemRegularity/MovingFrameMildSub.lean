/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.WeakMaxPrinRectangle
public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.CauchySolutionStrongClass

/-!
# A Dirichlet subsolution in a moving frame is a mild subsolution in the fixed frame

Setting: `v` is a weak subsolution (`IsAESub`, class `HasAEDerivs`) of
`v_t = v_yy + β(t) v_y + S` on the quadrants `t > t₀ > 0`, with `v(t, 0) = 0`, `0 ≤ v ≤ 1`.
The calculus is done on `v` only (no shear of a `W^{2,1}_p` function is needed).

1. `smoothTrunc η`: a `C^{1,1}` convex truncation, `0` on `(−∞, η]`, with `0 ≤ smoothTrunc' ≤ 1`.
2. `ms_time`, `ms_space`: the product rule along a time line, and the double integration by parts
   along a space line (the term `ψ smoothTrunc''(v) v_y² ≥ 0` is dropped).
3. `dirichletSub_rect_ineq`: on a rectangle `[τ₁, τ₂] × [a, R]` inside the quadrant, for a
   nonnegative weight `ψ` vanishing with `ψ_y` at `y = R`, and `v ≤ η` at `y = a`, `∫ ψ
   smoothTrunc(v) |_{τ₁}^{τ₂} ≤ ∫∫ ((ψ_t + ψ_yy − β ψ_y) smoothTrunc(v) + ψ smoothTrunc'(v) S)`.
4. `dirichletSub_weighted_rect_ineq`: the case `ψ = k χ_R` with `k(τ, y) = e^{−L(T−τ)} G(T − τ, z −
   Y(τ) − y)` (`heatWeight`, `Y' = β`) and `χ_R(y) = (1 − y/R)³`. Since `k_τ + k_yy − β k_y = L k`,
   no derivative of `v` is left: `∫_a^R k χ_R smoothTrunc(v) |_{τ₁}^{τ₂} ≤ ∫∫ k [(L χ_R + 2P χ_R' +
   χ_R'' − β χ_R') smoothTrunc(v) + χ_R smoothTrunc'(v) S]`.

The limits are taken in `MildSubLimits`: choose `a` with `v ≤ η` on
`[τ₁, τ₂] × [0, a]`; let `R → ∞`, `η → 0` (dominated convergence, Gaussian domination
`C (1 + |y|) e^{−y²/(8(T−τ₁))}`); change variables `w = Y(τ) + y` (with `V = 0` left of `Y`);
let `τ₂ → T` (approximate identity, joint continuity of `V`) and `τ₁ → 0` (continuity of `v` up
to `τ = 0`). This yields the shifted mild inequality used by `cauchy_ge_of_mildSub`
(`MildComPrinPositivity`).
-/

public section

namespace ReactionDiffusionLib.Cauchy

open Set Filter Topology MeasureTheory ReactionDiffusionLib.Comparison

/-! ## The truncation -/

/-- `C^{1,1}` convex truncation: `smoothTrunc η r = ((r − η)₊² − (r − 2η)₊²) / (2η)`. It vanishes
for `r ≤ η` and equals `r − 3η/2` for `r ≥ 2η`. -/
@[expose] noncomputable def smoothTrunc (η r : ℝ) : ℝ :=
  (max (r - η) 0 ^ 2 - max (r - 2 * η) 0 ^ 2) / (2 * η)

/-- The derivative of `smoothTrunc η`: `((r − η)₊ − (r − 2η)₊) / η ∈ [0, 1]`. -/
@[expose] noncomputable def smoothTrunc' (η r : ℝ) : ℝ := (max (r - η) 0 - max (r - 2 * η) 0) / η

/-- The a.e. second derivative of `smoothTrunc η`: `(1_{r > η} − 1_{r > 2η}) / η ≥ 0`. -/
@[expose] noncomputable def smoothTrunc'' (η r : ℝ) : ℝ :=
  ((if η < r then (1:ℝ) else 0) - (if 2 * η < r then (1:ℝ) else 0)) / η

private lemma ms_hasDerivAt_sq_posPart (c x : ℝ) :
    HasDerivAt (fun r => max (r - c) 0 ^ 2) (2 * max (x - c) 0) x := by
  rcases lt_trichotomy x c with h | h | h
  · have : (fun r => max (r - c) 0 ^ 2) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [gt_mem_nhds h] with r hr
      rw [max_eq_right (by linarith)]; ring
    rw [max_eq_right (by linarith), mul_zero]
    exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq this
  · subst h
    rw [sub_self, max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsLittleO.of_bound fun ε hε => ?_
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hε] with r hr
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hr
    simp only [sub_self, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, smul_zero, add_sub_cancel_left, Real.norm_eq_abs]
    have h1 : max r 0 ^ 2 ≤ r ^ 2 := by
      rcases le_total r 0 with h | h
      · rw [max_eq_right h, zero_pow two_ne_zero]; exact sq_nonneg r
      · rw [max_eq_left h]
    rw [abs_of_nonneg (by positivity)]
    calc max r 0 ^ 2 ≤ r ^ 2 := h1
      _ = |r| * |r| := by rw [← sq_abs, sq]
      _ ≤ ε * |r| := mul_le_mul_of_nonneg_right hr.le (abs_nonneg _)
  · have : (fun r => max (r - c) 0 ^ 2) =ᶠ[𝓝 x] fun r => (r - c) ^ 2 := by
      filter_upwards [lt_mem_nhds h] with r hr
      rw [max_eq_left (by linarith)]
    rw [max_eq_left (by linarith)]
    have hd : HasDerivAt (fun r => (r - c) ^ 2) (2 * (x - c)) x := by
      have h := ((hasDerivAt_id x).sub_const c).mul ((hasDerivAt_id x).sub_const c)
      convert h using 1
      · funext r; simp [sq]
      · simp; ring
    exact hd.congr_of_eventuallyEq this

lemma smoothTrunc_hasDerivAt {η : ℝ} (hη : 0 < η) (r : ℝ) : HasDerivAt (smoothTrunc η)
    (smoothTrunc' η r) r := by
  have h := ((ms_hasDerivAt_sq_posPart η r).sub (ms_hasDerivAt_sq_posPart (2 * η) r)).div_const
    (2 * η)
  unfold smoothTrunc smoothTrunc'
  convert h using 1
  field_simp

lemma smoothTrunc'_nonneg {η : ℝ} (hη : 0 < η) (r : ℝ) : 0 ≤ smoothTrunc' η r := by
  unfold smoothTrunc'
  refine div_nonneg ?_ hη.le
  rcases le_total (r - 2 * η) 0 with h | h
  · rw [max_eq_right h]; simp
  · rw [max_eq_left h, max_eq_left (by linarith)]; linarith

lemma smoothTrunc'_le_one {η : ℝ} (hη : 0 < η) (r : ℝ) : smoothTrunc' η r ≤ 1 := by
  unfold smoothTrunc'
  rw [div_le_one hη]
  rcases le_total (r - 2 * η) 0 with h | h
  · rw [max_eq_right h, sub_zero]
    rcases le_total (r - η) 0 with h' | h'
    · rw [max_eq_right h']; exact hη.le
    · rw [max_eq_left h']; linarith
  · rw [max_eq_left h, max_eq_left (by linarith)]; linarith

lemma smoothTrunc_eq_zero {η r : ℝ} (hη : 0 < η) (hr : r ≤ η) : smoothTrunc η r = 0 := by
  unfold smoothTrunc
  rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring

lemma smoothTrunc'_eq_zero {η r : ℝ} (hη : 0 < η) (hr : r ≤ η) : smoothTrunc' η r = 0 := by
  unfold smoothTrunc'
  rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring

lemma smoothTrunc''_nonneg {η : ℝ} (hη : 0 < η) (r : ℝ) : 0 ≤ smoothTrunc'' η r := by
  unfold smoothTrunc''
  refine div_nonneg ?_ hη.le
  split_ifs with h1 h2 h2 <;> norm_num
  exact absurd (lt_trans (by linarith) h2) h1

lemma smoothTrunc_lipschitz {η : ℝ} (hη : 0 < η) : LipschitzWith 1 (smoothTrunc η) := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun r => (smoothTrunc_hasDerivAt hη r).differentiableAt)
    fun r => ?_
  rw [(smoothTrunc_hasDerivAt hη r).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
    abs_of_nonneg (smoothTrunc'_nonneg hη r)]
  exact smoothTrunc'_le_one hη r

lemma smoothTrunc_nonneg {η : ℝ} (hη : 0 < η) (r : ℝ) : 0 ≤ smoothTrunc η r := by
  unfold smoothTrunc
  refine div_nonneg ?_ (by positivity)
  rcases le_total (r - 2 * η) 0 with h | h
  · rw [max_eq_right h]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero]; positivity
  · rw [max_eq_left h, max_eq_left (by linarith)]; nlinarith

lemma smoothTrunc_le_self {η r : ℝ} (hη : 0 < η) (hr : 0 ≤ r) : smoothTrunc η r ≤ r := by
  unfold smoothTrunc
  rw [div_le_iff₀ (by positivity)]
  rcases le_total (r - 2 * η) 0 with h | h
  · rw [max_eq_right h]
    rcases le_total (r - η) 0 with h' | h'
    · rw [max_eq_right h']; nlinarith
    · rw [max_eq_left h']; nlinarith
  · rw [max_eq_left h, max_eq_left (by linarith)]; nlinarith

/-- `smoothTrunc' η ∘ p` is absolutely continuous with a.e. derivative `smoothTrunc''(p) p'` when
`p` is `C¹`. -/
lemma smoothTrunc'_comp_ac {p py : ℝ → ℝ} {a b η : ℝ}
    (hp : ∀ y ∈ uIcc a b, HasDerivAt p (py y) y) (hpy : ContinuousOn py (uIcc a b)) :
    AbsolutelyContinuousOnInterval (fun y => smoothTrunc' η (p y)) a b ∧
      ∀ᵐ y, y ∈ uIcc a b → HasDerivAt (fun y => smoothTrunc' η (p y))
          (smoothTrunc'' η (p y) * py y) y := by
  have hpac := ac_of_hasDerivAt_of_continuousOn hp hpy
  have hpd : ∀ᵐ y, y ∈ uIcc a b → HasDerivAt p (py y) y := ae_of_all _ hp
  obtain ⟨h1ac, h1d⟩ := posPart_ac_ae (m := η) hpac hpd
  obtain ⟨h2ac, h2d⟩ := posPart_ac_ae (m := 2 * η) hpac hpd
  refine ⟨((h1ac.fun_sub h2ac).const_mul (1 / η)).congr fun y _ => ?_, ?_⟩
  · simp only [smoothTrunc']; ring
  · filter_upwards [h1d, h2d] with y hy1 hy2 hy
    have := ((hy1 hy).sub (hy2 hy)).div_const η
    have h3 : smoothTrunc'' η (p y) * py y = ((if η < p y then py y else 0) -
        (if 2 * η < p y then py y else 0)) / η := by
      unfold smoothTrunc''; split_ifs <;> ring
    rw [h3]
    exact this

/-! ## The two one-dimensional steps -/

/-- **Time step**: product rule for `ψ · smoothTrunc(p)` along a time line, `p` absolutely
continuous. -/
private lemma ms_time {p pt ψ ψt : ℝ → ℝ} {τ₁ τ₂ η : ℝ} (hη : 0 < η)
    (hpac : AbsolutelyContinuousOnInterval p τ₁ τ₂)
    (hpd : ∀ᵐ τ, τ ∈ uIcc τ₁ τ₂ → HasDerivAt p (pt τ) τ)
    (hψ : ∀ τ ∈ uIcc τ₁ τ₂, HasDerivAt ψ (ψt τ) τ) (hψtc : ContinuousOn ψt (uIcc τ₁ τ₂)) :
    ψ τ₂ * smoothTrunc η (p τ₂) - ψ τ₁ * smoothTrunc η (p τ₁) =
      ∫ τ in τ₁..τ₂, (ψt τ * smoothTrunc η (p τ) + ψ τ * smoothTrunc' η (p τ) * pt τ) := by
  have hψac := ac_of_hasDerivAt_of_continuousOn hψ hψtc
  have htac : AbsolutelyContinuousOnInterval (fun τ => smoothTrunc η (p τ)) τ₁ τ₂ :=
    (smoothTrunc_lipschitz hη).comp_absolutelyContinuousOnInterval hpac
  have htd : ∀ᵐ τ, τ ∈ uIcc τ₁ τ₂ →
      HasDerivAt (fun τ => smoothTrunc η (p τ)) (smoothTrunc' η (p τ) * pt τ) τ := by
    filter_upwards [hpd] with τ h hτ
    exact (smoothTrunc_hasDerivAt hη (p τ)).comp τ (h hτ)
  have h := (ftc_of_ac_ae (hψac.fun_mul htac)
    (ae_hasDerivAt_mul (ae_of_all _ hψ) htd)).2
  rw [h]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  ring

/-- **Space step**: integration by parts twice along a space line. With `p ≤ η` at `y = a` and
`ψ = ψ_y = 0` at `y = R`, `ψ ≥ 0`:
`∫_a^R ψ smoothTrunc'(p) (p'' + β p') ≤ ∫_a^R (ψ'' − β ψ') smoothTrunc(p)`. -/
private lemma ms_space {p py pyy ψ ψy ψyy : ℝ → ℝ} {a R η β : ℝ} (hη : 0 < η) (haR : a ≤ R)
    (hp : ∀ y ∈ Icc a R, HasDerivAt p (py y) y)
    (hpyac : AbsolutelyContinuousOnInterval py a R)
    (hpyd : ∀ᵐ y, y ∈ uIcc a R → HasDerivAt py (pyy y) y)
    (hψ : ∀ y ∈ Icc a R, HasDerivAt ψ (ψy y) y) (hψy : ∀ y ∈ Icc a R, HasDerivAt ψy (ψyy y) y)
    (hψyyc : ContinuousOn ψyy (Icc a R))
    (hψ0 : ∀ y ∈ Icc a R, 0 ≤ ψ y) (hψR : ψ R = 0) (hψyR : ψy R = 0) (hpa : p a ≤ η) :
    IntervalIntegrable (fun y => ψ y * smoothTrunc' η (p y) * (pyy y + β * py y)) volume a R ∧
    ∫ y in a..R, ψ y * smoothTrunc' η (p y) * (pyy y + β * py y) ≤
      ∫ y in a..R, (ψyy y - β * ψy y) * smoothTrunc η (p y) := by
  have hI : uIcc a R = Icc a R := uIcc_of_le haR
  have hp' : ∀ y ∈ uIcc a R, HasDerivAt p (py y) y := fun y hy => hp y (hI ▸ hy)
  have hψ' : ∀ y ∈ uIcc a R, HasDerivAt ψ (ψy y) y := fun y hy => hψ y (hI ▸ hy)
  have hψy' : ∀ y ∈ uIcc a R, HasDerivAt ψy (ψyy y) y := fun y hy => hψy y (hI ▸ hy)
  have hpyc : ContinuousOn py (uIcc a R) := hpyac.continuousOn
  have hψc : ContinuousOn ψ (uIcc a R) := fun y hy => (hψ' y hy).continuousAt.continuousWithinAt
  have hψyc : ContinuousOn ψy (uIcc a R) := fun y hy =>
    (hψy' y hy).continuousAt.continuousWithinAt
  have hpc : ContinuousOn p (uIcc a R) := fun y hy => (hp' y hy).continuousAt.continuousWithinAt
  obtain ⟨hTac, hTd⟩ := smoothTrunc'_comp_ac (η := η) hp' hpyc
  have hψac := ac_of_hasDerivAt_of_continuousOn hψ' hψyc
  have hψyac := ac_of_hasDerivAt_of_continuousOn hψy' (hI ▸ hψyyc)
  have hWac : AbsolutelyContinuousOnInterval (fun y => smoothTrunc η (p y)) a R :=
    (smoothTrunc_lipschitz hη).comp_absolutelyContinuousOnInterval
      (ac_of_hasDerivAt_of_continuousOn hp' hpyc)
  have hWd : ∀ᵐ y, y ∈ uIcc a R →
      HasDerivAt (fun y => smoothTrunc η (p y)) (smoothTrunc' η (p y) * py y) y :=
    ae_of_all _ fun y hy => (smoothTrunc_hasDerivAt hη (p y)).comp y (hp' y hy)
  -- the function `Q = ψ smoothTrunc'(p) p' − ψ' smoothTrunc(p) + β ψ smoothTrunc(p)`
  set Q : ℝ → ℝ := fun y => ψ y * smoothTrunc' η (p y) * py y - ψy y * smoothTrunc η (p y) +
    β * (ψ y * smoothTrunc η (p y)) with hQ
  set Q' : ℝ → ℝ := fun y =>
      (ψy y * smoothTrunc' η (p y) + ψ y * (smoothTrunc'' η (p y) * py y)) * py y +
      ψ y * smoothTrunc' η (p y) * pyy y -
      (ψyy y * smoothTrunc η (p y) + ψy y * (smoothTrunc' η (p y) * py y)) +
      β * (ψy y * smoothTrunc η (p y) + ψ y * (smoothTrunc' η (p y) * py y)) with hQ'
  have hQac : AbsolutelyContinuousOnInterval Q a R :=
    ((((hψac.fun_mul hTac).fun_mul hpyac).fun_sub (hψyac.fun_mul hWac)).fun_add
      ((hψac.fun_mul hWac).const_mul β))
  have hQd : ∀ᵐ y, y ∈ uIcc a R → HasDerivAt Q (Q' y) y := by
    filter_upwards [hTd, hpyd, hWd] with y h1 h2 h3 hy
    exact ((((hψ' y hy).mul (h1 hy)).mul (h2 hy)).sub ((hψy' y hy).mul (h3 hy))).add
      (((hψ' y hy).mul (h3 hy)).const_mul β)
  obtain ⟨hQ'i, hQftc⟩ := ftc_of_ac_ae hQac hQd
  have hQa : Q a = 0 := by
    simp only [hQ, smoothTrunc_eq_zero hη hpa, smoothTrunc'_eq_zero hη hpa]; ring
  have hQR : Q R = 0 := by
    simp only [hQ, hψR, hψyR]; ring
  -- integrability of the pieces
  have hpyyi : IntervalIntegrable pyy volume a R := (ftc_of_ac_ae hpyac hpyd).1
  have hTc : ContinuousOn (fun y => smoothTrunc' η (p y)) (uIcc a R) := hTac.continuousOn
  have hWc : ContinuousOn (fun y => smoothTrunc η (p y)) (uIcc a R) := hWac.continuousOn
  have hLi : IntervalIntegrable (fun y => ψ y * smoothTrunc' η (p y) *
      (pyy y + β * py y)) volume a R := by
    have h1 : IntervalIntegrable (fun y => ψ y * smoothTrunc' η (p y) * pyy y) volume a R :=
      hpyyi.continuousOn_mul (hψc.mul hTc)
    have h2 : ContinuousOn (fun y => ψ y * smoothTrunc' η (p y) * (β * py y)) (uIcc a R) :=
      (hψc.mul hTc).mul (continuousOn_const.mul hpyc)
    refine (h1.add (h2.intervalIntegrable)).congr fun y _ => ?_
    ring
  have hRi : IntervalIntegrable (fun y => (ψyy y - β * ψy y) * smoothTrunc η (p y)) volume a R :=
    (((hI ▸ hψyyc).sub (continuousOn_const.mul hψyc)).mul hWc).intervalIntegrable
  refine ⟨hLi, ?_⟩
  -- pointwise: L − R ≤ Q'
  have hpt : ∀ y ∈ Icc a R, ψ y * smoothTrunc' η (p y) * (pyy y + β * py y) -
      (ψyy y - β * ψy y) * smoothTrunc η (p y) ≤ Q' y := by
    intro y hy'
    have h0 : 0 ≤ ψ y * (smoothTrunc'' η (p y) * py y) * py y := by
      have := mul_nonneg (hψ0 y hy') (smoothTrunc''_nonneg hη (p y)); nlinarith [sq_nonneg (py y)]
    simp only [hQ']
    nlinarith
  have hmono : ∫ y in a..R, (ψ y * smoothTrunc' η (p y) * (pyy y + β * py y) -
      (ψyy y - β * ψy y) * smoothTrunc η (p y)) ≤ ∫ y in a..R, Q' y :=
    intervalIntegral.integral_mono_ae_restrict haR (hLi.sub hRi) hQ'i
      ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hpt))
  rw [intervalIntegral.integral_sub hLi hRi, ← hQftc, hQa, hQR] at hmono
  linarith

/-! ## The rectangle inequality -/

/-- An a.e.-strongly measurable function bounded on the compact rectangle is integrable for the
product of the restricted measures. -/
lemma ms_rect_integrable {f : ℝ × ℝ → ℝ} {τ₁ τ₂ a R C : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc τ₁ τ₂ ×ˢ Icc a R)))
    (hC : ∀ q ∈ Icc τ₁ τ₂ ×ˢ Icc a R, |f q| ≤ C) :
    Integrable f ((volume.restrict (Ioc τ₁ τ₂)).prod (volume.restrict (Ioc a R))) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hsubτ : Ioc τ₁ τ₂ ×ˢ Ioc a R ⊆ Icc τ₁ τ₂ ×ˢ Icc a R :=
    prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hcpt : IsCompact (Icc τ₁ τ₂ ×ˢ Icc a R) := isCompact_Icc.prod isCompact_Icc
  refine ⟨hf.mono_set hsubτ, HasFiniteIntegral.restrict_of_bounded C
    ((measure_mono hsubτ).trans_lt hcpt.measure_lt_top) ?_⟩
  refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun q hq => ?_
  rw [Real.norm_eq_abs]; exact hC q (hsubτ hq)
/-- **The weak subsolution inequality on a rectangle.** Let `v` have weak derivatives
(`HasAEDerivs`) with `v_t − v_yy − β(t) v_y ≤ S` a.e. on the quadrant `t > t₀`. Let
`[τ₁, τ₂] × [a, R]` lie in the quadrant, `ψ ≥ 0` a weight, `C¹` in `t`, `C²` in `y`, with
`ψ(·, R) = ψ_y(·, R) = 0`, and `v(·, a) ≤ η`. Then
`∫_a^R ψ smoothTrunc(v) |_{τ₁}^{τ₂} ≤ ∫_{τ₁}^{τ₂} ∫_a^R ((ψ_t + ψ_yy − β ψ_y) smoothTrunc(v) + ψ
smoothTrunc'(v) S)`. -/
theorem dirichletSub_rect_ineq {v vt vy vyy ψ ψt ψy ψyy S : ℝ × ℝ → ℝ} {β : ℝ → ℝ}
    {t₀ τ₁ τ₂ a R η CS : ℝ}
    (hv : HasAEDerivs v vt vy vyy t₀)
    (hsub : ∀ᵐ q ∂(volume.restrict (quadrant t₀)), vt q - vyy q - β q.1 * vy q ≤ S q)
    (hτ₁ : t₀ < τ₁) (h12 : τ₁ ≤ τ₂) (ha : 0 < a) (haR : a ≤ R) (hη : 0 < η)
    (hSm : AEStronglyMeasurable S (volume.restrict (Icc τ₁ τ₂ ×ˢ Icc a R)))
    (hSb : ∀ q ∈ Icc τ₁ τ₂ ×ˢ Icc a R, |S q| ≤ CS)
    (hβ : ContinuousOn β (Icc τ₁ τ₂))
    (hψt : ∀ τ ∈ Icc τ₁ τ₂, ∀ y ∈ Icc a R, HasDerivAt (fun s => ψ (s, y)) (ψt (τ, y)) τ)
    (hψy : ∀ τ ∈ Icc τ₁ τ₂, ∀ y ∈ Icc a R, HasDerivAt (fun z => ψ (τ, z)) (ψy (τ, y)) y)
    (hψyy : ∀ τ ∈ Icc τ₁ τ₂, ∀ y ∈ Icc a R, HasDerivAt (fun z => ψy (τ, z)) (ψyy (τ, y)) y)
    (hψc : ContinuousOn ψ (Icc τ₁ τ₂ ×ˢ Icc a R))
    (hψtc : ContinuousOn ψt (Icc τ₁ τ₂ ×ˢ Icc a R))
    (hψyc : ContinuousOn ψy (Icc τ₁ τ₂ ×ˢ Icc a R))
    (hψyyc : ContinuousOn ψyy (Icc τ₁ τ₂ ×ˢ Icc a R))
    (hψ0 : ∀ q ∈ Icc τ₁ τ₂ ×ˢ Icc a R, 0 ≤ ψ q)
    (hψR : ∀ τ ∈ Icc τ₁ τ₂, ψ (τ, R) = 0) (hψyR : ∀ τ ∈ Icc τ₁ τ₂, ψy (τ, R) = 0)
    (hva : ∀ τ ∈ Icc τ₁ τ₂, v (τ, a) ≤ η) :
    (∫ y in a..R, ψ (τ₂, y) * smoothTrunc η (v (τ₂, y))) -
    (∫ y in a..R, ψ (τ₁, y) * smoothTrunc η (v (τ₁, y))) ≤
      ∫ τ in τ₁..τ₂, ∫ y in a..R,
        ((ψt (τ, y) + ψyy (τ, y) - β τ * ψy (τ, y)) * smoothTrunc η (v (τ, y)) +
          ψ (τ, y) * smoothTrunc' η (v (τ, y)) * S (τ, y)) := by
  have hsubQ : Icc τ₁ τ₂ ×ˢ Icc a R ⊆ quadrant t₀ := fun q hq =>
    ⟨lt_of_lt_of_le hτ₁ hq.1.1, lt_of_lt_of_le ha hq.2.1⟩
  have hsubC : Icc τ₁ τ₂ ×ˢ Icc a R ⊆ Ici t₀ ×ˢ Ici 0 := fun q hq =>
    ⟨(hτ₁.trans_le hq.1.1).le, (ha.trans_le hq.2.1).le⟩
  have hcpt : IsCompact (Icc τ₁ τ₂ ×ˢ Icc a R) := isCompact_Icc.prod isCompact_Icc
  have hmeas : MeasurableSet (Icc τ₁ τ₂ ×ˢ Icc a R) := measurableSet_Icc.prod measurableSet_Icc
  obtain ⟨M, hM⟩ := hv.bddOnCompact _ hcpt hsubQ
  have hvc : ContinuousOn v (Icc τ₁ τ₂ ×ˢ Icc a R) := hv.continuousOn.mono hsubC
  have htrnc : ContinuousOn (fun q => smoothTrunc η (v q)) (Icc τ₁ τ₂ ×ˢ Icc a R) :=
    (smoothTrunc_lipschitz hη).continuous.comp_continuousOn hvc
  have htrn'c : ContinuousOn (fun q => smoothTrunc' η (v q)) (Icc τ₁ τ₂ ×ˢ Icc a R) := by
    have : Continuous (smoothTrunc' η) := by unfold smoothTrunc'; fun_prop
    exact this.comp_continuousOn hvc
  have hβc : ContinuousOn (fun q : ℝ × ℝ => β q.1) (Icc τ₁ τ₂ ×ˢ Icc a R) :=
    hβ.comp continuousOn_fst (fun q hq => hq.1)
  obtain ⟨Ft, hFt⟩ : ∃ Ft : ℝ × ℝ → ℝ,
      Ft = fun q => ψt q * smoothTrunc η (v q) + ψ q * smoothTrunc' η (v q) * vt q := ⟨_, rfl⟩
  obtain ⟨Gc, hGc⟩ : ∃ Gc : ℝ × ℝ → ℝ,
      Gc = fun q => (ψt q + ψyy q - β q.1 * ψy q) * smoothTrunc η (v q) := ⟨_, rfl⟩
  obtain ⟨Gf, hGf⟩ : ∃ Gf : ℝ × ℝ → ℝ,
      Gf = fun q => Gc q + ψ q * smoothTrunc' η (v q) * S q := ⟨_, rfl⟩
  have hc1 : ContinuousOn (fun q => ψt q * smoothTrunc η (v q)) (Icc τ₁ τ₂ ×ˢ Icc a R)
      := hψtc.mul htrnc
  have hc2 : ContinuousOn (fun q => ψ q * smoothTrunc' η (v q)) (Icc τ₁ τ₂ ×ˢ Icc a R)
      := hψc.mul htrn'c
  have hc3 : ContinuousOn Gc (Icc τ₁ τ₂ ×ˢ Icc a R) := by
    rw [hGc]; exact ((hψtc.add hψyyc).sub (hβc.mul hψyc)).mul htrnc
  obtain ⟨B1, hB1⟩ := exists_abs_le_of_continuousOn hcpt (subset_refl _) hc1
  obtain ⟨B2, hB2⟩ := exists_abs_le_of_continuousOn hcpt (subset_refl _) hc2
  obtain ⟨B3, hB3⟩ := exists_abs_le_of_continuousOn hcpt (subset_refl _) hc3
  -- integrability on the product
  have hFtint : Integrable Ft ((volume.restrict (Ioc τ₁ τ₂)).prod (volume.restrict (Ioc a R))) := by
    refine ms_rect_integrable (C := B1 + B2 * M) ?_ fun q hq => ?_
    · rw [hFt]
      exact ((hc1.aemeasurable hmeas).add ((hc2.aemeasurable hmeas).mul
        (hv.aemeasurable_t.mono_set hsubQ))).aestronglyMeasurable
    · rw [hFt]; exact abs_add_mul_le' (hB1 q hq) (hB2 q hq) (hM q hq).1
  have hSint : Integrable S ((volume.restrict (Ioc τ₁ τ₂)).prod (volume.restrict (Ioc a R))) :=
    ms_rect_integrable hSm hSb
  have hGint : Integrable Gf ((volume.restrict (Ioc τ₁ τ₂)).prod (volume.restrict (Ioc a R))) := by
    refine ms_rect_integrable (C := B3 + B2 * CS) ?_ fun q hq => ?_
    · rw [hGf]
      exact (hc3.aemeasurable hmeas).aestronglyMeasurable.add
        ((hc2.aemeasurable hmeas).aestronglyMeasurable.mul hSm)
    · rw [hGf]; exact abs_add_mul_le' (hB3 q hq) (hB2 q hq) (hSb q hq)
  -- time step on each vertical line
  have stepT : ∀ y ∈ Icc a R, ψ (τ₂, y) * smoothTrunc η (v (τ₂, y)) - ψ (τ₁, y) *
      smoothTrunc η (v (τ₁, y)) =
      ∫ τ in τ₁..τ₂, Ft (τ, y) := by
    intro y hy
    have hy0 : 0 < y := ha.trans_le hy.1
    have hτ₂ : t₀ < τ₂ := hτ₁.trans_le h12
    have hint := hv.intervalIntegrable_t y τ₁ τ₂ hy0 hτ₁ hτ₂
    have heq : ∀ x ∈ Ioi t₀, v (x, y) = v (τ₁, y) + ∫ s in τ₁..x, vt (s, y) := fun x hx => by
      have := hv.eq_integral_t y τ₁ x hy0 hτ₁ hx; linarith
    have hsubI := uIcc_subset_Ioi_of_pos hτ₁ hτ₂
    have hac := ac_of_eq_intervalIntegral (G := fun x => v (x, y)) hint
      (fun x hx => heq x (hsubI hx))
    have hd := ae_hasDerivAt_of_eq_integral (G := fun x => v (x, y)) isOpen_Ioi hsubI hint heq
    have hψt' : ∀ τ ∈ uIcc τ₁ τ₂, HasDerivAt (fun s => ψ (s, y)) (ψt (τ, y)) τ := by
      rw [uIcc_of_le h12]; exact fun τ hτ => hψt τ hτ y hy
    have hψtc' : ContinuousOn (fun s => ψt (s, y)) (uIcc τ₁ τ₂) := by
      rw [uIcc_of_le h12]; exact continuousOn_slice_t hψtc (fun s hs => ⟨hs, hy⟩)
    have h := ms_time (p := fun x => v (x, y)) (pt := fun s => vt (s, y))
      (ψ := fun s => ψ (s, y)) (ψt := fun s => ψt (s, y)) hη hac hd hψt' hψtc'
    rw [h, hFt]
  -- Fubini
  have hi : ∀ τ ∈ Icc τ₁ τ₂,
      IntervalIntegrable (fun y => ψ (τ, y) * smoothTrunc η (v (τ, y))) volume a R :=
    fun τ hτ => ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le haR]
      exact continuousOn_slice_y (hψc.mul htrnc) (fun z hz => ⟨hτ, hz⟩))
  have hswap : (∫ y in a..R, ψ (τ₂, y) * smoothTrunc η (v (τ₂, y))) -
      (∫ y in a..R, ψ (τ₁, y) * smoothTrunc η (v (τ₁, y))) =
      ∫ τ in Ioc τ₁ τ₂, ∫ y in Ioc a R, Ft (τ, y) := by
    rw [← intervalIntegral.integral_sub (hi τ₂ ⟨h12, le_rfl⟩) (hi τ₁ ⟨le_rfl, h12⟩),
      intervalIntegral.integral_of_le haR,
      setIntegral_congr_fun measurableSet_Ioc (fun y hy => stepT y (Ioc_subset_Icc_self hy))]
    simp_rw [intervalIntegral.integral_of_le h12]
    exact (integral_integral_swap (f := fun τ y => Ft (τ, y)) hFtint).symm
  -- the slice inequality for a.e. time
  have hprod : ∀ᵐ τ ∂(volume.restrict (Icc τ₁ τ₂)), ∀ᵐ y ∂(volume.restrict (Icc a R)),
      vt (τ, y) - vyy (τ, y) - β τ * vy (τ, y) ≤ S (τ, y) := by
    have h := ae_restrict_of_ae_restrict_of_subset hsubQ hsub
    rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at h
    exact Measure.ae_ae_of_ae_prod h
  have hprod' := ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hprod
  have hslice : ∀ᵐ τ ∂(volume.restrict (Ioc τ₁ τ₂)),
      ∫ y in Ioc a R, Ft (τ, y) ≤ ∫ y in Ioc a R, Gf (τ, y) := by
    filter_upwards [hprod', hFtint.prod_right_ae, hSint.prod_right_ae,
      ae_restrict_mem measurableSet_Ioc] with τ hτa hFi hSi hτm
    have hτI : τ ∈ Icc τ₁ τ₂ := Ioc_subset_Icc_self hτm
    have hτ0 : t₀ < τ := hτ₁.trans hτm.1
    have hyint := hv.intervalIntegrable_yy τ a R hτ0 ha (ha.trans_le haR)
    have heqy : ∀ z ∈ Ioi (0:ℝ), vy (τ, z) = vy (τ, a) + ∫ w in a..z, vyy (τ, w) :=
      fun z hz => by
        have := hv.eq_integral_yy τ a z hτ0 ha hz; linarith
    have hsubI := uIcc_subset_Ioi_of_pos ha (ha.trans_le haR)
    have hpyac := ac_of_eq_intervalIntegral (G := fun z => vy (τ, z)) hyint
      (fun z hz => heqy z (hsubI hz))
    have hpyd := ae_hasDerivAt_of_eq_integral (G := fun z => vy (τ, z)) isOpen_Ioi hsubI
      hyint heqy
    obtain ⟨hLi, hsp⟩ := ms_space (p := fun z => v (τ, z)) (py := fun z => vy (τ, z))
      (pyy := fun z => vyy (τ, z)) (ψ := fun z => ψ (τ, z)) (ψy := fun z => ψy (τ, z))
      (ψyy := fun z => ψyy (τ, z)) (β := β τ) hη haR
      (fun z hz => hv.hasDerivAt_y τ z hτ0 (ha.trans_le hz.1)) hpyac hpyd
      (fun z hz => hψy τ hτI z hz) (fun z hz => hψyy τ hτI z hz)
      (continuousOn_slice_y hψyyc (fun z hz => ⟨hτI, hz⟩)) (fun z hz => hψ0 (τ, z) ⟨hτI, hz⟩)
      (hψR τ hτI) (hψyR τ hτI) (hva τ hτI)
    have hFi' : IntervalIntegrable (fun y => Ft (τ, y)) volume a R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le haR).2 hFi
    have hSi' : IntervalIntegrable (fun y => S (τ, y)) volume a R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le haR).2 hSi
    have hc1' : ContinuousOn (fun y => ψt (τ, y) * smoothTrunc η (v (τ, y))) (uIcc a R) := by
      rw [uIcc_of_le haR]; exact continuousOn_slice_y hc1 (fun z hz => ⟨hτI, hz⟩)
    have hc2' : ContinuousOn (fun y => ψ (τ, y) * smoothTrunc' η (v (τ, y))) (uIcc a R) := by
      rw [uIcc_of_le haR]; exact continuousOn_slice_y hc2 (fun z hz => ⟨hτI, hz⟩)
    have hc4' : ContinuousOn (fun y => (ψyy (τ, y) - β τ * ψy (τ, y)) * smoothTrunc η (v (τ, y)))
        (uIcc a R) := by
      rw [uIcc_of_le haR]
      exact ((continuousOn_slice_y hψyyc (fun z hz => ⟨hτI, hz⟩)).sub
        (continuousOn_const.mul (continuousOn_slice_y hψyc (fun z hz => ⟨hτI, hz⟩)))).mul
        (continuousOn_slice_y htrnc (fun z hz => ⟨hτI, hz⟩))
    have hK1 : IntervalIntegrable (fun y => ψt (τ, y) * smoothTrunc η (v (τ, y)) +
        ψ (τ, y) * smoothTrunc' η (v (τ, y)) * S (τ, y)) volume a R :=
      hc1'.intervalIntegrable.add (hSi'.continuousOn_mul hc2')
    have hstep1 : ∫ y in a..R, Ft (τ, y) ≤ ∫ y in a..R, ((ψt (τ, y) * smoothTrunc η (v (τ, y)) +
        ψ (τ, y) * smoothTrunc' η (v (τ, y)) * S (τ, y)) +
        ψ (τ, y) * smoothTrunc' η (v (τ, y)) * (vyy (τ, y) + β τ * vy (τ, y))) := by
      refine intervalIntegral.integral_mono_ae_restrict haR hFi' (hK1.add hLi) ?_
      filter_upwards [hτa, ae_restrict_mem measurableSet_Icc] with y hy hyI
      have h0 : 0 ≤ ψ (τ, y) * smoothTrunc' η (v (τ, y)) :=
        mul_nonneg (hψ0 _ ⟨hτI, hyI⟩) (smoothTrunc'_nonneg hη _)
      have h1 := mul_le_mul_of_nonneg_left hy h0
      rw [hFt]
      nlinarith
    rw [intervalIntegral.integral_add hK1 hLi] at hstep1
    have hGsplit : ∫ y in a..R, Gf (τ, y) = (∫ y in a..R, (ψt (τ, y) * smoothTrunc η (v (τ, y)) +
        ψ (τ, y) * smoothTrunc' η (v (τ, y)) * S (τ, y))) +
        ∫ y in a..R, (ψyy (τ, y) - β τ * ψy (τ, y)) * smoothTrunc η (v (τ, y)) := by
      rw [← intervalIntegral.integral_add hK1 hc4'.intervalIntegrable]
      refine intervalIntegral.integral_congr fun y _ => ?_
      rw [hGf, hGc]; ring
    rw [← intervalIntegral.integral_of_le haR, ← intervalIntegral.integral_of_le haR, hGsplit]
    linarith
  rw [hswap, intervalIntegral.integral_of_le h12]
  have hfin : ∀ τ, ∫ y in Ioc a R, Gf (τ, y) = ∫ y in a..R,
      ((ψt (τ, y) + ψyy (τ, y) - β τ * ψy (τ, y)) * smoothTrunc η (v (τ, y)) +
        ψ (τ, y) * smoothTrunc' η (v (τ, y)) * S (τ, y)) := by
    intro τ
    rw [intervalIntegral.integral_of_le haR, hGf, hGc]
  calc ∫ τ in Ioc τ₁ τ₂, ∫ y in Ioc a R, Ft (τ, y)
      ≤ ∫ τ in Ioc τ₁ τ₂, ∫ y in Ioc a R, Gf (τ, y) :=
        integral_mono_ae hFtint.integral_prod_left hGint.integral_prod_left hslice
    _ = _ := by simp_rw [hfin]

/-! ## The heat-kernel weight in the moving frame -/

/-- The weight `k(τ, y) = e^{−L(T−τ)} G(T − τ, z − Y(τ) − y)`, written explicitly. -/
@[expose] noncomputable def heatWeight (L T z : ℝ) (Y : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  Real.exp (-(L * (T - q.1)) - (z - Y q.1 - q.2) ^ 2 / (4 * (T - q.1))) /
    Real.sqrt (4 * Real.pi * (T - q.1))

/-- `∂_y k = k P`. -/
@[expose] noncomputable def heatWeightLogDerivY (T z : ℝ) (Y : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (z - Y q.1 - q.2) / (2 * (T - q.1))

/-- `∂_yy k = k A`. -/
@[expose] noncomputable def heatWeightSecondY (T z : ℝ) (Y : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  heatWeightLogDerivY T z Y q ^ 2 - 1 / (2 * (T - q.1))

lemma heatWeight_eq (L T z : ℝ) (Y : ℝ → ℝ) (q : ℝ × ℝ) :
    heatWeight L T z Y q = Real.exp (-(L * (T - q.1))) * heatKernel (T - q.1)
    (z - Y q.1 - q.2) := by
  unfold heatWeight heatKernel
  rw [sub_eq_add_neg, Real.exp_add, mul_div_assoc, neg_div]

lemma heatWeight_nonneg (L T z : ℝ) (Y : ℝ → ℝ) (q : ℝ × ℝ) : 0 ≤ heatWeight L T z Y q := by
  unfold heatWeight; positivity

lemma heatWeight_hasDerivAt_y {L T z τ : ℝ} {Y : ℝ → ℝ} (hτ : τ < T) (y : ℝ) :
    HasDerivAt (fun y => heatWeight L T z Y (τ, y))
    (heatWeight L T z Y (τ, y) * heatWeightLogDerivY T z Y (τ, y)) y := by
  have hs : 0 < T - τ := sub_pos.2 hτ
  have h1 : HasDerivAt (fun y => z - Y τ - y) (-1) y := by
    simpa using (hasDerivAt_id y).const_sub (z - Y τ)
  have h3 := ((h1.fun_pow 2).div_const (4 * (T - τ))).const_sub (-(L * (T - τ)))
  have := h3.exp.div_const (Real.sqrt (4 * Real.pi * (T - τ)))
  unfold heatWeight heatWeightLogDerivY
  convert this using 1
  field_simp
  ring

lemma msKP_hasDerivAt_y {L T z τ : ℝ} {Y : ℝ → ℝ} (hτ : τ < T) (y : ℝ) :
    HasDerivAt (fun y => heatWeight L T z Y (τ, y) * heatWeightLogDerivY T z Y (τ, y))
      (heatWeight L T z Y (τ, y) * heatWeightSecondY T z Y (τ, y)) y := by
  have hs : 0 < T - τ := sub_pos.2 hτ
  have hP : HasDerivAt (fun y => heatWeightLogDerivY T z Y (τ, y)) (-(1 / (2 * (T - τ)))) y := by
    have h1 : HasDerivAt (fun y => z - Y τ - y) (-1) y := by
      simpa using (hasDerivAt_id y).const_sub (z - Y τ)
    unfold heatWeightLogDerivY
    convert h1.div_const (2 * (T - τ)) using 1
    ring
  have := (heatWeight_hasDerivAt_y (L := L) (z := z) (Y := Y) hτ y).mul hP
  convert this using 1
  unfold heatWeightSecondY; ring

lemma heatWeight_hasDerivAt_t {L T z b τ y : ℝ} {Y : ℝ → ℝ} (hτ : τ < T) (hY : HasDerivAt Y b τ) :
    HasDerivAt (fun s => heatWeight L T z Y (s, y))
      (heatWeight L T z Y (τ, y) *
          (L + b * heatWeightLogDerivY T z Y (τ, y) - heatWeightSecondY T z Y (τ, y))) τ := by
  have hs : 0 < T - τ := sub_pos.2 hτ
  have hw : HasDerivAt (fun s => z - Y s - y) (-b) τ := by
    simpa using (hY.const_sub z).sub_const y
  have hden : HasDerivAt (fun s => 4 * (T - s)) (-4) τ := by
    simpa using ((hasDerivAt_id τ).const_sub T).const_mul 4
  have hq := (hw.fun_pow 2).div hden (by positivity : (4 * (T - τ)) ≠ 0)
  have hlin : HasDerivAt (fun s => -(L * (T - s))) L τ := by
    have h0 : HasDerivAt (fun s => L * s) L τ := by simpa using (hasDerivAt_id τ).const_mul L
    convert h0.sub_const (L * T) using 1
    funext s; ring
  have hE := (hlin.sub hq).exp
  have h4 : HasDerivAt (fun s => 4 * Real.pi * (T - s)) (-(4 * Real.pi)) τ := by
    have := ((hasDerivAt_id τ).const_sub T).const_mul (4 * Real.pi)
    convert this using 1
    · rfl
    · ring
  have hD := h4.sqrt (by positivity)
  have hDpos : 0 < Real.sqrt (4 * Real.pi * (T - τ)) := Real.sqrt_pos.2 (by positivity)
  have hk := hE.div hD hDpos.ne'
  have hD2 : Real.sqrt (4 * Real.pi * (T - τ)) ^ 2 = 4 * Real.pi * (T - τ) :=
    Real.sq_sqrt (by positivity)
  simp only [Pi.sub_apply, Pi.div_apply] at hk
  unfold heatWeightSecondY heatWeight heatWeightLogDerivY
  convert hk using 1
  generalize Real.exp (-(L * (T - τ)) - (z - Y τ - y) ^ 2 / (4 * (T - τ))) = E
  generalize Real.sqrt (4 * Real.pi * (T - τ)) = D at hD2 hDpos ⊢
  field_simp
  rw [hD2]
  ring

/-! ## The weight `k χ_R` in the rectangle inequality -/

/-- Cutoff `χ_R(y) = (1 − y/R)³` on `[0, R]`: `χ_R(R) = χ_R'(R) = 0`, `χ_R → 1` as `R → ∞`. -/
@[expose] noncomputable def dirichletCutoff (R y : ℝ) : ℝ := (1 - y / R) ^ 3
/-- `χ_R'`. -/
@[expose] noncomputable def dirichletCutoff' (R y : ℝ) : ℝ := (-3 / R) * (1 - y / R) ^ 2
/-- `χ_R''`. -/
@[expose] noncomputable def dirichletCutoff'' (R y : ℝ) : ℝ := 6 * (1 - y / R) / R ^ 2

private lemma msChi_hasDerivAt {R : ℝ} (_hR : R ≠ 0) (y : ℝ) : HasDerivAt (dirichletCutoff R)
    (dirichletCutoff' R y) y := by
  have h := (((hasDerivAt_id' y).div_const R).const_sub 1).fun_pow 3
  unfold dirichletCutoff dirichletCutoff'
  convert h using 1
  norm_num
  ring

private lemma msChi'_hasDerivAt {R : ℝ} (hR : R ≠ 0) (y : ℝ) : HasDerivAt (dirichletCutoff' R)
    (dirichletCutoff'' R y) y := by
  have h := ((((hasDerivAt_id' y).div_const R).const_sub 1).fun_pow 2).const_mul (-3 / R)
  unfold dirichletCutoff' dirichletCutoff''
  convert h using 1
  norm_num
  field_simp
  ring

/-- The weight is continuous on the rectangle (`Y` continuous, `τ < T`). -/
lemma heatWeight_continuousOn {L T z τ₁ τ₂ a R : ℝ} {Y : ℝ → ℝ} (hYc : ContinuousOn Y (Icc τ₁ τ₂))
    (hτ₂ : τ₂ < T) : ContinuousOn (heatWeight L T z Y) (Icc τ₁ τ₂ ×ˢ Icc a R) := by
  have hs : ∀ q ∈ Icc τ₁ τ₂ ×ˢ Icc a R, 0 < T - q.1 := fun q hq => by linarith [hq.1.2]
  have hY' : ContinuousOn (fun q : ℝ × ℝ => Y q.1) (Icc τ₁ τ₂ ×ˢ Icc a R) :=
    hYc.comp continuousOn_fst (fun q hq => hq.1)
  unfold heatWeight
  refine ContinuousOn.div ?_ ?_ fun q hq => (Real.sqrt_pos.2 (by
    exact mul_pos (by positivity) (hs q hq))).ne'
  · refine ContinuousOn.rexp ?_
    refine (continuousOn_const.mul (continuousOn_const.sub continuousOn_fst)).neg.sub ?_
    refine ContinuousOn.div ?_ ?_ fun q hq => (mul_pos four_pos (hs q hq)).ne'
    · exact ((continuousOn_const.sub hY').sub continuousOn_snd).pow 2
    · exact continuousOn_const.mul (continuousOn_const.sub continuousOn_fst)
  · exact (continuousOn_const.mul (continuousOn_const.sub continuousOn_fst)).sqrt

lemma heatWeightLogDerivY_continuousOn {T z τ₁ τ₂ a R : ℝ} {Y : ℝ → ℝ}
    (hYc : ContinuousOn Y (Icc τ₁ τ₂))
    (hτ₂ : τ₂ < T) : ContinuousOn (heatWeightLogDerivY T z Y) (Icc τ₁ τ₂ ×ˢ Icc a R) := by
  have hY' : ContinuousOn (fun q : ℝ × ℝ => Y q.1) (Icc τ₁ τ₂ ×ˢ Icc a R) :=
    hYc.comp continuousOn_fst (fun q hq => hq.1)
  unfold heatWeightLogDerivY
  refine ContinuousOn.div ((continuousOn_const.sub hY').sub continuousOn_snd)
    (continuousOn_const.mul (continuousOn_const.sub continuousOn_fst)) fun q hq => ?_
  have : q.1 ≤ τ₂ := hq.1.2
  have : 0 < T - q.1 := by linarith
  exact (mul_pos two_pos this).ne'

lemma heatWeightSecondY_continuousOn {T z τ₁ τ₂ a R : ℝ} {Y : ℝ → ℝ}
    (hYc : ContinuousOn Y (Icc τ₁ τ₂))
    (hτ₂ : τ₂ < T) : ContinuousOn (heatWeightSecondY T z Y) (Icc τ₁ τ₂ ×ˢ Icc a R) := by
  unfold heatWeightSecondY
  refine ((heatWeightLogDerivY_continuousOn hYc hτ₂).pow 2).sub (continuousOn_const.div
    (continuousOn_const.mul (continuousOn_const.sub continuousOn_fst)) fun q hq => ?_)
  have : q.1 ≤ τ₂ := hq.1.2
  have : 0 < T - q.1 := by linarith
  exact (mul_pos two_pos this).ne'

/-- **The rectangle inequality with the heat-kernel weight.** For the weight
`k(τ, y) = e^{−L(T−τ)} G(T − τ, z − Y(τ) − y)` (`heatWeight`), where the frame `Y` has derivative
`β` (the drift of `v`), and the cutoff `χ_R(y) = (1 − y/R)³`, `dirichletSub_rect_ineq` gives `∫_a^R
k χ_R smoothTrunc(v) |_{τ₁}^{τ₂} ≤ ∫_{τ₁}^{τ₂} ∫_a^R k [(L χ_R + 2P χ_R' + χ_R'' − β χ_R')
smoothTrunc(v) + χ_R smoothTrunc'(v) S]`: the backward heat equation `k_τ + k_yy − β k_y = L k`
removes all derivatives of `v`. -/
theorem dirichletSub_weighted_rect_ineq {v vt vy vyy S : ℝ × ℝ → ℝ} {β Y : ℝ → ℝ}
    {t₀ τ₁ τ₂ a R η CS L T z : ℝ}
    (hv : HasAEDerivs v vt vy vyy t₀)
    (hsub : ∀ᵐ q ∂(volume.restrict (quadrant t₀)), vt q - vyy q - β q.1 * vy q ≤ S q)
    (hτ₁ : t₀ < τ₁) (h12 : τ₁ ≤ τ₂) (hτ₂ : τ₂ < T) (ha : 0 < a) (haR : a ≤ R) (hη : 0 < η)
    (hSm : AEStronglyMeasurable S (volume.restrict (Icc τ₁ τ₂ ×ˢ Icc a R)))
    (hSb : ∀ q ∈ Icc τ₁ τ₂ ×ˢ Icc a R, |S q| ≤ CS)
    (hβ : ContinuousOn β (Icc τ₁ τ₂)) (hY : ∀ τ ∈ Icc τ₁ τ₂, HasDerivAt Y (β τ) τ)
    (hva : ∀ τ ∈ Icc τ₁ τ₂, v (τ, a) ≤ η) :
    (∫ y in a..R, heatWeight L T z Y (τ₂, y) * dirichletCutoff R y * smoothTrunc η (v (τ₂, y))) -
      (∫ y in a..R, heatWeight L T z Y (τ₁, y) * dirichletCutoff R y * smoothTrunc η (v (τ₁, y))) ≤
      ∫ τ in τ₁..τ₂, ∫ y in a..R, heatWeight L T z Y (τ, y) *
        ((L * dirichletCutoff R y + 2 * heatWeightLogDerivY T z Y (τ, y) * dirichletCutoff' R y +
            dirichletCutoff'' R y -
          β τ * dirichletCutoff' R y) * smoothTrunc η
              (v (τ, y)) + dirichletCutoff R y * smoothTrunc' η (v (τ, y)) * S (τ, y)) := by
  have hR : 0 < R := ha.trans_le haR
  have hYc : ContinuousOn Y (Icc τ₁ τ₂) := fun τ hτ => (hY τ hτ).continuousAt.continuousWithinAt
  have hTτ : ∀ τ ∈ Icc τ₁ τ₂, τ < T := fun τ hτ => hτ.2.trans_lt hτ₂
  have hKc := heatWeight_continuousOn (L := L) (z := z) (a := a) (R := R) hYc hτ₂
  have hPc := heatWeightLogDerivY_continuousOn (z := z) (a := a) (R := R) hYc hτ₂
  have hAc := heatWeightSecondY_continuousOn (z := z) (a := a) (R := R) hYc hτ₂
  have hχc : Continuous (dirichletCutoff R) := by unfold dirichletCutoff; fun_prop
  have hχ'c : Continuous (dirichletCutoff' R) := by unfold dirichletCutoff'; fun_prop
  have hχ''c : Continuous (dirichletCutoff'' R) := by unfold dirichletCutoff''; fun_prop
  have hβ' : ContinuousOn (fun q : ℝ × ℝ => β q.1) (Icc τ₁ τ₂ ×ˢ Icc a R) :=
    hβ.comp continuousOn_fst (fun q hq => hq.1)
  have h := dirichletSub_rect_ineq (v := v) (vt := vt) (vy := vy) (vyy := vyy) (S := S) (β := β)
    (ψ := fun q => heatWeight L T z Y q * dirichletCutoff R q.2)
    (ψt := fun q => heatWeight L T z Y q *
        (L + β q.1 * heatWeightLogDerivY T z Y q - heatWeightSecondY T z Y q) *
        dirichletCutoff R q.2)
    (ψy := fun q => heatWeight L T z Y q *
        (heatWeightLogDerivY T z Y q * dirichletCutoff R q.2 + dirichletCutoff' R q.2))
    (ψyy := fun q => heatWeight L T z Y q * (heatWeightSecondY T z Y q * dirichletCutoff R q.2 +
      2 * heatWeightLogDerivY T z Y q * dirichletCutoff' R q.2 + dirichletCutoff'' R q.2))
    hv hsub hτ₁ h12 ha haR hη hSm hSb hβ
    (fun τ hτ y _ => (heatWeight_hasDerivAt_t (hTτ τ hτ) (hY τ hτ)).mul_const (dirichletCutoff R y))
    (fun τ hτ y _ => by
      have := (heatWeight_hasDerivAt_y (L := L) (z := z) (Y := Y) (hTτ τ hτ) y).mul
        (msChi_hasDerivAt hR.ne' y)
      convert this using 1; ring)
    (fun τ hτ y _ => by
      have h1 := (msKP_hasDerivAt_y (L := L) (z := z) (Y := Y) (hTτ τ hτ) y).mul
        (msChi_hasDerivAt hR.ne' y)
      have h2 := (heatWeight_hasDerivAt_y (L := L) (z := z) (Y := Y) (hTτ τ hτ) y).mul
        (msChi'_hasDerivAt hR.ne' y)
      have h3 := h1.add h2
      convert h3 using 1
      · funext w; simp only [Pi.add_apply, Pi.mul_apply]; ring
      · ring)
    (hKc.mul (hχc.comp_continuousOn continuousOn_snd))
    ((hKc.mul ((continuousOn_const.add (hβ'.mul hPc)).sub hAc)).mul
      (hχc.comp_continuousOn continuousOn_snd))
    (hKc.mul ((hPc.mul (hχc.comp_continuousOn continuousOn_snd)).add
      (hχ'c.comp_continuousOn continuousOn_snd)))
    (hKc.mul (((hAc.mul (hχc.comp_continuousOn continuousOn_snd)).add
      ((continuousOn_const.mul hPc).mul (hχ'c.comp_continuousOn continuousOn_snd))).add
      (hχ''c.comp_continuousOn continuousOn_snd)))
    (fun q hq => mul_nonneg (heatWeight_nonneg _ _ _ _ _) (by
      unfold dirichletCutoff
      have : q.2 / R ≤ 1 := (div_le_one hR).2 hq.2.2
      have : 0 ≤ 1 - q.2 / R := by linarith
      positivity))
    (fun τ _ => by simp [dirichletCutoff, hR.ne'])
    (fun τ _ => by simp [dirichletCutoff, dirichletCutoff', hR.ne'])
    hva
  refine h.trans_eq ?_
  refine intervalIntegral.integral_congr fun τ _ => ?_
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only
  ring

end ReactionDiffusionLib.Cauchy
