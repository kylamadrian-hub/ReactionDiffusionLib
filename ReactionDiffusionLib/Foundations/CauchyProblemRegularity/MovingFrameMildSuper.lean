/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.MildSubLimits

/-!
# A whole-line supersolution in a moving frame is a mild supersolution in the fixed frame

The analogue of `MovingFrameMildSub` / `MildSubLimits` (`movingDirichletSub_isMildSub`), for
supersolutions on the whole line `y ∈ ℝ` (no lateral boundary).

Setting. `W(τ, y)` (moving frame, `τ ≥ 0`, `y ∈ ℝ`) with `0 ≤ W ≤ 1` is, on every shifted
quadrant, in the class `HasAEDerivs` and a weak supersolution of
`W_t = W_yy + β(t) W_y + g(y) W − W²`. Since there is no boundary, no truncation is needed; the
cutoff `χ_R(y) = (1 − (y/R)²)²` is two-sided.

1. `msp_time`, `msp_space`: product rule along a time line, double integration by parts along a
   space line (with `ψ = ψ_y = 0` at both ends, this is an identity).
2. `msp_rect_ineq`: on a rectangle `[τ₁, τ₂] × [a, b]` inside the quadrant, for a weight `ψ ≥ 0`
   vanishing with `ψ_y` at `y = a` and `y = b`,
   `∫∫ ((ψ_t + ψ_yy − β ψ_y) v + ψ S) ≤ ∫ ψ v |_{τ₁}^{τ₂}` when `v_t − v_yy − β v_y ≥ S`.
3. `msp_rect_line`: the same on any rectangle `[τ₁, τ₂] × [a, b]`, `a < b` real, for `W`
   whose translates are in `HasAEDerivs` (translate the rectangle into the quadrant).
4. `msp_weight_ineq`: the case `ψ = k χ_R` with the heat-kernel weight `k = heatWeight`.
5. `msp_claimC`: `R → ∞` (dominated convergence with the Gaussian bound `heatWeight_gauss`).
6. `movingSuper_isMildSuper`: change of variables `w = Y(τ) + y` and `τ₂ → T`, `τ₁ → 0`: the shifted
   mild supersolution inequality in the fixed frame, for `U(τ, w) = W(τ, w − Y(τ))`
   (`movingSuperFixedFrame`).
7. `cauchy_le_of_mildSuper`: the mirror of `cauchy_ge_of_mildSub`: a mild supersolution above `n` at
   time `t₁` stays above `n`.
-/

public section

namespace ReactionDiffusionLib.Cauchy

open Set Filter Topology MeasureTheory ReactionDiffusionLib.Comparison

/-! ## The two one-dimensional steps -/

/-- **Time step**: product rule for `ψ · p` along a time line, `p` absolutely continuous. -/
private lemma msp_time {p pt ψ ψt : ℝ → ℝ} {τ₁ τ₂ : ℝ}
    (hpac : AbsolutelyContinuousOnInterval p τ₁ τ₂)
    (hpd : ∀ᵐ τ, τ ∈ uIcc τ₁ τ₂ → HasDerivAt p (pt τ) τ)
    (hψ : ∀ τ ∈ uIcc τ₁ τ₂, HasDerivAt ψ (ψt τ) τ) (hψtc : ContinuousOn ψt (uIcc τ₁ τ₂)) :
    ψ τ₂ * p τ₂ - ψ τ₁ * p τ₁ = ∫ τ in τ₁..τ₂, (ψt τ * p τ + ψ τ * pt τ) := by
  have hψac := ac_of_hasDerivAt_of_continuousOn hψ hψtc
  exact (ftc_of_ac_ae (hψac.fun_mul hpac) (ae_hasDerivAt_mul (ae_of_all _ hψ) hpd)).2

/-- **Space step**: integration by parts twice along a space line. With `ψ = ψ_y = 0` at both
ends: `∫_a^b ψ (p'' + β p') = ∫_a^b (ψ'' − β ψ') p`. -/
private lemma msp_space {p py pyy ψ ψy ψyy : ℝ → ℝ} {a b β : ℝ} (hab : a ≤ b)
    (hp : ∀ y ∈ Icc a b, HasDerivAt p (py y) y)
    (hpyac : AbsolutelyContinuousOnInterval py a b)
    (hpyd : ∀ᵐ y, y ∈ uIcc a b → HasDerivAt py (pyy y) y)
    (hψ : ∀ y ∈ Icc a b, HasDerivAt ψ (ψy y) y) (hψy : ∀ y ∈ Icc a b, HasDerivAt ψy (ψyy y) y)
    (hψyyc : ContinuousOn ψyy (Icc a b))
    (hψa : ψ a = 0) (hψya : ψy a = 0) (hψb : ψ b = 0) (hψyb : ψy b = 0) :
    IntervalIntegrable (fun y => ψ y * (pyy y + β * py y)) volume a b ∧
    ∫ y in a..b, ψ y * (pyy y + β * py y) = ∫ y in a..b, (ψyy y - β * ψy y) * p y := by
  have hI : uIcc a b = Icc a b := uIcc_of_le hab
  have hp' : ∀ y ∈ uIcc a b, HasDerivAt p (py y) y := fun y hy => hp y (hI ▸ hy)
  have hψ' : ∀ y ∈ uIcc a b, HasDerivAt ψ (ψy y) y := fun y hy => hψ y (hI ▸ hy)
  have hψy' : ∀ y ∈ uIcc a b, HasDerivAt ψy (ψyy y) y := fun y hy => hψy y (hI ▸ hy)
  have hpyc : ContinuousOn py (uIcc a b) := hpyac.continuousOn
  have hψc : ContinuousOn ψ (uIcc a b) := fun y hy => (hψ' y hy).continuousAt.continuousWithinAt
  have hψyc : ContinuousOn ψy (uIcc a b) := fun y hy =>
    (hψy' y hy).continuousAt.continuousWithinAt
  have hpc : ContinuousOn p (uIcc a b) := fun y hy => (hp' y hy).continuousAt.continuousWithinAt
  have hpac := ac_of_hasDerivAt_of_continuousOn hp' hpyc
  have hψac := ac_of_hasDerivAt_of_continuousOn hψ' hψyc
  have hψyac := ac_of_hasDerivAt_of_continuousOn hψy' (hI ▸ hψyyc)
  set Q : ℝ → ℝ := fun y => ψ y * py y - ψy y * p y + β * (ψ y * p y) with hQ
  set Q' : ℝ → ℝ := fun y => (ψy y * py y + ψ y * pyy y) - (ψyy y * p y + ψy y * py y) +
      β * (ψy y * p y + ψ y * py y) with hQ'
  have hQac : AbsolutelyContinuousOnInterval Q a b :=
    (((hψac.fun_mul hpyac).fun_sub (hψyac.fun_mul hpac)).fun_add
      ((hψac.fun_mul hpac).const_mul β))
  have hQd : ∀ᵐ y, y ∈ uIcc a b → HasDerivAt Q (Q' y) y := by
    filter_upwards [hpyd] with y h2 hy
    exact (((hψ' y hy).mul (h2 hy)).sub ((hψy' y hy).mul (hp' y hy))).add
      (((hψ' y hy).mul (hp' y hy)).const_mul β)
  obtain ⟨hQ'i, hQftc⟩ := ftc_of_ac_ae hQac hQd
  have hQa : Q a = 0 := by simp only [hQ, hψa, hψya]; ring
  have hQb : Q b = 0 := by simp only [hQ, hψb, hψyb]; ring
  have hpyyi : IntervalIntegrable pyy volume a b := (ftc_of_ac_ae hpyac hpyd).1
  have hLi : IntervalIntegrable (fun y => ψ y * (pyy y + β * py y)) volume a b := by
    have h1 : IntervalIntegrable (fun y => ψ y * pyy y) volume a b :=
      hpyyi.continuousOn_mul hψc
    have h2 : ContinuousOn (fun y => ψ y * (β * py y)) (uIcc a b) :=
      hψc.mul (continuousOn_const.mul hpyc)
    refine (h1.add (h2.intervalIntegrable)).congr fun y _ => ?_
    ring
  have hRi : IntervalIntegrable (fun y => (ψyy y - β * ψy y) * p y) volume a b :=
    (((hI ▸ hψyyc).sub (continuousOn_const.mul hψyc)).mul hpc).intervalIntegrable
  refine ⟨hLi, ?_⟩
  have heq : ∫ y in a..b, Q' y = ∫ y in a..b, (ψ y * (pyy y + β * py y) -
      (ψyy y - β * ψy y) * p y) :=
    intervalIntegral.integral_congr fun y _ => by simp only [hQ']; ring
  rw [← hQftc, hQa, hQb, intervalIntegral.integral_sub hLi hRi] at heq
  linarith

/-! ## The rectangle inequality -/

/-- **The weak supersolution inequality on a rectangle.** Let `v` have weak derivatives
(`HasAEDerivs`) with `v_t − v_yy − β(t) v_y ≥ S` a.e. on the quadrant `t > t₀`. Let
`[τ₁, τ₂] × [a, b]` lie in the quadrant, `ψ ≥ 0` a weight, `C¹` in `t`, `C²` in `y`, with
`ψ = ψ_y = 0` at `y = a` and `y = b`. Then
`∫_{τ₁}^{τ₂} ∫_a^b ((ψ_t + ψ_yy − β ψ_y) v + ψ S) ≤ ∫_a^b ψ v |_{τ₁}^{τ₂}`. -/
private theorem msp_rect_ineq {v vt vy vyy ψ ψt ψy ψyy S : ℝ × ℝ → ℝ} {β : ℝ → ℝ}
    {t₀ τ₁ τ₂ a b CS : ℝ}
    (hv : HasAEDerivs v vt vy vyy t₀)
    (hsup : ∀ᵐ q ∂(volume.restrict (quadrant t₀)), S q ≤ vt q - vyy q - β q.1 * vy q)
    (hτ₁ : t₀ < τ₁) (h12 : τ₁ ≤ τ₂) (ha : 0 < a) (hab : a ≤ b)
    (hSm : AEStronglyMeasurable S (volume.restrict (Icc τ₁ τ₂ ×ˢ Icc a b)))
    (hSb : ∀ q ∈ Icc τ₁ τ₂ ×ˢ Icc a b, |S q| ≤ CS)
    (hβ : ContinuousOn β (Icc τ₁ τ₂))
    (hψt : ∀ τ ∈ Icc τ₁ τ₂, ∀ y ∈ Icc a b, HasDerivAt (fun s => ψ (s, y)) (ψt (τ, y)) τ)
    (hψy : ∀ τ ∈ Icc τ₁ τ₂, ∀ y ∈ Icc a b, HasDerivAt (fun z => ψ (τ, z)) (ψy (τ, y)) y)
    (hψyy : ∀ τ ∈ Icc τ₁ τ₂, ∀ y ∈ Icc a b, HasDerivAt (fun z => ψy (τ, z)) (ψyy (τ, y)) y)
    (hψc : ContinuousOn ψ (Icc τ₁ τ₂ ×ˢ Icc a b))
    (hψtc : ContinuousOn ψt (Icc τ₁ τ₂ ×ˢ Icc a b))
    (hψyc : ContinuousOn ψy (Icc τ₁ τ₂ ×ˢ Icc a b))
    (hψyyc : ContinuousOn ψyy (Icc τ₁ τ₂ ×ˢ Icc a b))
    (hψ0 : ∀ q ∈ Icc τ₁ τ₂ ×ˢ Icc a b, 0 ≤ ψ q)
    (hψa : ∀ τ ∈ Icc τ₁ τ₂, ψ (τ, a) = 0) (hψya : ∀ τ ∈ Icc τ₁ τ₂, ψy (τ, a) = 0)
    (hψb : ∀ τ ∈ Icc τ₁ τ₂, ψ (τ, b) = 0) (hψyb : ∀ τ ∈ Icc τ₁ τ₂, ψy (τ, b) = 0) :
    ∫ τ in τ₁..τ₂, ∫ y in a..b,
        ((ψt (τ, y) + ψyy (τ, y) - β τ * ψy (τ, y)) * v (τ, y) + ψ (τ, y) * S (τ, y)) ≤
      (∫ y in a..b, ψ (τ₂, y) * v (τ₂, y)) - (∫ y in a..b, ψ (τ₁, y) * v (τ₁, y)) := by
  have hsubQ : Icc τ₁ τ₂ ×ˢ Icc a b ⊆ quadrant t₀ := fun q hq =>
    ⟨lt_of_lt_of_le hτ₁ hq.1.1, lt_of_lt_of_le ha hq.2.1⟩
  have hsubC : Icc τ₁ τ₂ ×ˢ Icc a b ⊆ Ici t₀ ×ˢ Ici 0 := fun q hq =>
    ⟨(hτ₁.trans_le hq.1.1).le, (ha.trans_le hq.2.1).le⟩
  have hcpt : IsCompact (Icc τ₁ τ₂ ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
  have hmeas : MeasurableSet (Icc τ₁ τ₂ ×ˢ Icc a b) := measurableSet_Icc.prod measurableSet_Icc
  obtain ⟨M, hM⟩ := hv.bddOnCompact _ hcpt hsubQ
  have hvc : ContinuousOn v (Icc τ₁ τ₂ ×ˢ Icc a b) := hv.continuousOn.mono hsubC
  have hβc : ContinuousOn (fun q : ℝ × ℝ => β q.1) (Icc τ₁ τ₂ ×ˢ Icc a b) :=
    hβ.comp continuousOn_fst (fun q hq => hq.1)
  obtain ⟨Ft, hFt⟩ : ∃ Ft : ℝ × ℝ → ℝ, Ft = fun q => ψt q * v q + ψ q * vt q := ⟨_, rfl⟩
  obtain ⟨Gc, hGc⟩ : ∃ Gc : ℝ × ℝ → ℝ,
      Gc = fun q => (ψt q + ψyy q - β q.1 * ψy q) * v q := ⟨_, rfl⟩
  obtain ⟨Gf, hGf⟩ : ∃ Gf : ℝ × ℝ → ℝ, Gf = fun q => Gc q + ψ q * S q := ⟨_, rfl⟩
  have hc1 : ContinuousOn (fun q => ψt q * v q) (Icc τ₁ τ₂ ×ˢ Icc a b) := hψtc.mul hvc
  have hc3 : ContinuousOn Gc (Icc τ₁ τ₂ ×ˢ Icc a b) := by
    rw [hGc]; exact ((hψtc.add hψyyc).sub (hβc.mul hψyc)).mul hvc
  obtain ⟨B1, hB1⟩ := exists_abs_le_of_continuousOn hcpt (subset_refl _) hc1
  obtain ⟨B2, hB2⟩ := exists_abs_le_of_continuousOn hcpt (subset_refl _) hψc
  obtain ⟨B3, hB3⟩ := exists_abs_le_of_continuousOn hcpt (subset_refl _) hc3
  have hFtint : Integrable Ft ((volume.restrict (Ioc τ₁ τ₂)).prod (volume.restrict (Ioc a b))) := by
    refine ms_rect_integrable (C := B1 + B2 * M) ?_ fun q hq => ?_
    · rw [hFt]
      exact ((hc1.aemeasurable hmeas).add ((hψc.aemeasurable hmeas).mul
        (hv.aemeasurable_t.mono_set hsubQ))).aestronglyMeasurable
    · rw [hFt]; exact abs_add_mul_le' (hB1 q hq) (hB2 q hq) (hM q hq).1
  have hSint : Integrable S ((volume.restrict (Ioc τ₁ τ₂)).prod (volume.restrict (Ioc a b))) :=
    ms_rect_integrable hSm hSb
  have hGint : Integrable Gf ((volume.restrict (Ioc τ₁ τ₂)).prod (volume.restrict (Ioc a b))) := by
    refine ms_rect_integrable (C := B3 + B2 * CS) ?_ fun q hq => ?_
    · rw [hGf]
      exact (hc3.aemeasurable hmeas).aestronglyMeasurable.add
        ((hψc.aemeasurable hmeas).aestronglyMeasurable.mul hSm)
    · rw [hGf]; exact abs_add_mul_le' (hB3 q hq) (hB2 q hq) (hSb q hq)
  -- time step on each vertical line
  have stepT : ∀ y ∈ Icc a b, ψ (τ₂, y) * v (τ₂, y) - ψ (τ₁, y) * v (τ₁, y) =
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
    have h := msp_time (p := fun x => v (x, y)) (pt := fun s => vt (s, y))
      (ψ := fun s => ψ (s, y)) (ψt := fun s => ψt (s, y)) hac hd hψt' hψtc'
    rw [h, hFt]
  -- Fubini
  have hi : ∀ τ ∈ Icc τ₁ τ₂, IntervalIntegrable (fun y => ψ (τ, y) * v (τ, y)) volume a b :=
    fun τ hτ => ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hab]
      exact continuousOn_slice_y (hψc.mul hvc) (fun z hz => ⟨hτ, hz⟩))
  have hswap : (∫ y in a..b, ψ (τ₂, y) * v (τ₂, y)) -
      (∫ y in a..b, ψ (τ₁, y) * v (τ₁, y)) =
      ∫ τ in Ioc τ₁ τ₂, ∫ y in Ioc a b, Ft (τ, y) := by
    rw [← intervalIntegral.integral_sub (hi τ₂ ⟨h12, le_rfl⟩) (hi τ₁ ⟨le_rfl, h12⟩),
      intervalIntegral.integral_of_le hab,
      setIntegral_congr_fun measurableSet_Ioc (fun y hy => stepT y (Ioc_subset_Icc_self hy))]
    simp_rw [intervalIntegral.integral_of_le h12]
    exact (integral_integral_swap (f := fun τ y => Ft (τ, y)) hFtint).symm
  -- the slice inequality for a.e. time
  have hprod : ∀ᵐ τ ∂(volume.restrict (Icc τ₁ τ₂)), ∀ᵐ y ∂(volume.restrict (Icc a b)),
      S (τ, y) ≤ vt (τ, y) - vyy (τ, y) - β τ * vy (τ, y) := by
    have h := ae_restrict_of_ae_restrict_of_subset hsubQ hsup
    rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at h
    exact Measure.ae_ae_of_ae_prod h
  have hprod' := ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hprod
  have hslice : ∀ᵐ τ ∂(volume.restrict (Ioc τ₁ τ₂)),
      ∫ y in Ioc a b, Gf (τ, y) ≤ ∫ y in Ioc a b, Ft (τ, y) := by
    filter_upwards [hprod', hFtint.prod_right_ae, hSint.prod_right_ae,
      ae_restrict_mem measurableSet_Ioc] with τ hτa hFi hSi hτm
    have hτI : τ ∈ Icc τ₁ τ₂ := Ioc_subset_Icc_self hτm
    have hτ0 : t₀ < τ := hτ₁.trans hτm.1
    have hyint := hv.intervalIntegrable_yy τ a b hτ0 ha (ha.trans_le hab)
    have heqy : ∀ z ∈ Ioi (0 : ℝ), vy (τ, z) = vy (τ, a) + ∫ w in a..z, vyy (τ, w) :=
      fun z hz => by
        have := hv.eq_integral_yy τ a z hτ0 ha hz; linarith
    have hsubI := uIcc_subset_Ioi_of_pos ha (ha.trans_le hab)
    have hpyac := ac_of_eq_intervalIntegral (G := fun z => vy (τ, z)) hyint
      (fun z hz => heqy z (hsubI hz))
    have hpyd := ae_hasDerivAt_of_eq_integral (G := fun z => vy (τ, z)) isOpen_Ioi hsubI
      hyint heqy
    obtain ⟨hLi, hsp⟩ := msp_space (p := fun z => v (τ, z)) (py := fun z => vy (τ, z))
      (pyy := fun z => vyy (τ, z)) (ψ := fun z => ψ (τ, z)) (ψy := fun z => ψy (τ, z))
      (ψyy := fun z => ψyy (τ, z)) (β := β τ) hab
      (fun z hz => hv.hasDerivAt_y τ z hτ0 (ha.trans_le hz.1)) hpyac hpyd
      (fun z hz => hψy τ hτI z hz) (fun z hz => hψyy τ hτI z hz)
      (continuousOn_slice_y hψyyc (fun z hz => ⟨hτI, hz⟩))
      (hψa τ hτI) (hψya τ hτI) (hψb τ hτI) (hψyb τ hτI)
    have hFi' : IntervalIntegrable (fun y => Ft (τ, y)) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hFi
    have hSi' : IntervalIntegrable (fun y => S (τ, y)) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hSi
    have hc1' : ContinuousOn (fun y => ψt (τ, y) * v (τ, y)) (uIcc a b) := by
      rw [uIcc_of_le hab]; exact continuousOn_slice_y hc1 (fun z hz => ⟨hτI, hz⟩)
    have hc2' : ContinuousOn (fun y => ψ (τ, y)) (uIcc a b) := by
      rw [uIcc_of_le hab]; exact continuousOn_slice_y hψc (fun z hz => ⟨hτI, hz⟩)
    have hc4' : ContinuousOn (fun y => (ψyy (τ, y) - β τ * ψy (τ, y)) * v (τ, y))
        (uIcc a b) := by
      rw [uIcc_of_le hab]
      exact ((continuousOn_slice_y hψyyc (fun z hz => ⟨hτI, hz⟩)).sub
        (continuousOn_const.mul (continuousOn_slice_y hψyc (fun z hz => ⟨hτI, hz⟩)))).mul
        (continuousOn_slice_y hvc (fun z hz => ⟨hτI, hz⟩))
    have hK1 : IntervalIntegrable (fun y => ψt (τ, y) * v (τ, y) +
        ψ (τ, y) * S (τ, y)) volume a b :=
      hc1'.intervalIntegrable.add (hSi'.continuousOn_mul hc2')
    have hstep1 : ∫ y in a..b, ((ψt (τ, y) * v (τ, y) + ψ (τ, y) * S (τ, y)) +
        ψ (τ, y) * (vyy (τ, y) + β τ * vy (τ, y))) ≤ ∫ y in a..b, Ft (τ, y) := by
      refine intervalIntegral.integral_mono_ae_restrict hab (hK1.add hLi) hFi' ?_
      filter_upwards [hτa, ae_restrict_mem measurableSet_Icc] with y hy hyI
      have h0 : 0 ≤ ψ (τ, y) := hψ0 _ ⟨hτI, hyI⟩
      have h1 := mul_le_mul_of_nonneg_left hy h0
      rw [hFt]
      simp only
      nlinarith
    rw [intervalIntegral.integral_add hK1 hLi, hsp] at hstep1
    have hGsplit : ∫ y in a..b, Gf (τ, y) = (∫ y in a..b, (ψt (τ, y) * v (τ, y) +
        ψ (τ, y) * S (τ, y))) +
        ∫ y in a..b, (ψyy (τ, y) - β τ * ψy (τ, y)) * v (τ, y) := by
      rw [← intervalIntegral.integral_add hK1 hc4'.intervalIntegrable]
      refine intervalIntegral.integral_congr fun y _ => ?_
      rw [hGf, hGc]; ring
    rw [← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab, hGsplit]
    linarith
  rw [hswap, intervalIntegral.integral_of_le h12]
  have hfin : ∀ τ, ∫ y in Ioc a b, Gf (τ, y) = ∫ y in a..b,
      ((ψt (τ, y) + ψyy (τ, y) - β τ * ψy (τ, y)) * v (τ, y) + ψ (τ, y) * S (τ, y)) := by
    intro τ
    rw [intervalIntegral.integral_of_le hab, hGf, hGc]
  calc ∫ τ in Ioc τ₁ τ₂, ∫ y in a..b,
        ((ψt (τ, y) + ψyy (τ, y) - β τ * ψy (τ, y)) * v (τ, y) + ψ (τ, y) * S (τ, y))
      = ∫ τ in Ioc τ₁ τ₂, ∫ y in Ioc a b, Gf (τ, y) := by simp_rw [hfin]
    _ ≤ ∫ τ in Ioc τ₁ τ₂, ∫ y in Ioc a b, Ft (τ, y) :=
        integral_mono_ae hGint.integral_prod_left hFtint.integral_prod_left hslice

/-! ## The whole line: translate the rectangle into the quadrant -/

/-- The translation `(t, y) ↦ (t, y + c)` preserves the Lebesgue measure. -/
private lemma msp_shift_mp (c : ℝ) :
    MeasurePreserving (fun q : ℝ × ℝ => (q.1, q.2 + c)) volume volume := by
  have := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (measurePreserving_add_right (volume : Measure ℝ) c)
  rw [Measure.volume_eq_prod]
  exact this

/-- **The rectangle inequality on the whole line.** If every translate
`(t, y) ↦ W(t, y + c)` is in `HasAEDerivs` on the quadrant `t > t₀` and a weak supersolution
there (`W_t − W_yy − β W_y ≥ S`), then `msp_rect_ineq` holds for `W` on every rectangle
`[τ₁, τ₂] × [a, b]` with `τ₁ > t₀`, `a ≤ b` real. -/
private theorem msp_rect_line {W ψ ψt ψy ψyy S : ℝ × ℝ → ℝ} {β : ℝ → ℝ} {t₀ τ₁ τ₂ a b CS : ℝ}
    (hW : ∀ c : ℝ, ∃ wt wy wyy : ℝ × ℝ → ℝ,
      HasAEDerivs (fun q => W (q.1, q.2 + c)) wt wy wyy t₀ ∧
      ∀ᵐ q ∂(volume.restrict (quadrant t₀)),
        S (q.1, q.2 + c) ≤ wt q - wyy q - β q.1 * wy q)
    (hτ₁ : t₀ < τ₁) (h12 : τ₁ ≤ τ₂) (hab : a ≤ b)
    (hSm : AEStronglyMeasurable S (volume.restrict (Icc τ₁ τ₂ ×ˢ Icc a b)))
    (hSb : ∀ q ∈ Icc τ₁ τ₂ ×ˢ Icc a b, |S q| ≤ CS)
    (hβ : ContinuousOn β (Icc τ₁ τ₂))
    (hψt : ∀ τ ∈ Icc τ₁ τ₂, ∀ y ∈ Icc a b, HasDerivAt (fun s => ψ (s, y)) (ψt (τ, y)) τ)
    (hψy : ∀ τ ∈ Icc τ₁ τ₂, ∀ y ∈ Icc a b, HasDerivAt (fun z => ψ (τ, z)) (ψy (τ, y)) y)
    (hψyy : ∀ τ ∈ Icc τ₁ τ₂, ∀ y ∈ Icc a b, HasDerivAt (fun z => ψy (τ, z)) (ψyy (τ, y)) y)
    (hψc : ContinuousOn ψ (Icc τ₁ τ₂ ×ˢ Icc a b))
    (hψtc : ContinuousOn ψt (Icc τ₁ τ₂ ×ˢ Icc a b))
    (hψyc : ContinuousOn ψy (Icc τ₁ τ₂ ×ˢ Icc a b))
    (hψyyc : ContinuousOn ψyy (Icc τ₁ τ₂ ×ˢ Icc a b))
    (hψ0 : ∀ q ∈ Icc τ₁ τ₂ ×ˢ Icc a b, 0 ≤ ψ q)
    (hψa : ∀ τ ∈ Icc τ₁ τ₂, ψ (τ, a) = 0) (hψya : ∀ τ ∈ Icc τ₁ τ₂, ψy (τ, a) = 0)
    (hψb : ∀ τ ∈ Icc τ₁ τ₂, ψ (τ, b) = 0) (hψyb : ∀ τ ∈ Icc τ₁ τ₂, ψy (τ, b) = 0) :
    ∫ τ in τ₁..τ₂, ∫ y in a..b,
        ((ψt (τ, y) + ψyy (τ, y) - β τ * ψy (τ, y)) * W (τ, y) + ψ (τ, y) * S (τ, y)) ≤
      (∫ y in a..b, ψ (τ₂, y) * W (τ₂, y)) - (∫ y in a..b, ψ (τ₁, y) * W (τ₁, y)) := by
  set c : ℝ := a - 1 with hc
  obtain ⟨wt, wy, wyy, hd, hi⟩ := hW c
  set e : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, q.2 + c) with he
  have hec : Continuous e := continuous_fst.prodMk (continuous_snd.add continuous_const)
  have hmaps : MapsTo e (Icc τ₁ τ₂ ×ˢ Icc (a - c) (b - c)) (Icc τ₁ τ₂ ×ˢ Icc a b) :=
    fun q hq => ⟨hq.1, ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩
  have hmem : ∀ y ∈ Icc (a - c) (b - c), y + c ∈ Icc a b := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hac : a - c = 1 := by rw [hc]; ring
  have hpre : e ⁻¹' (Icc τ₁ τ₂ ×ˢ Icc a b) = Icc τ₁ τ₂ ×ˢ Icc (a - c) (b - c) := by
    ext q; simp only [he, mem_preimage, mem_prod, mem_Icc]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩
  have hSm' : AEStronglyMeasurable (fun q : ℝ × ℝ => S (q.1, q.2 + c))
      (volume.restrict (Icc τ₁ τ₂ ×ˢ Icc (a - c) (b - c))) := by
    have h := hSm.comp_measurePreserving ((msp_shift_mp c).restrict_preimage
      (measurableSet_Icc.prod measurableSet_Icc))
    rw [hpre] at h
    exact h
  have h := msp_rect_ineq (v := fun q => W (q.1, q.2 + c)) (vt := wt) (vy := wy) (vyy := wyy)
    (ψ := fun q => ψ (q.1, q.2 + c)) (ψt := fun q => ψt (q.1, q.2 + c))
    (ψy := fun q => ψy (q.1, q.2 + c)) (ψyy := fun q => ψyy (q.1, q.2 + c))
    (S := fun q => S (q.1, q.2 + c)) (β := β) (a := a - c) (b := b - c) (CS := CS)
    hd hi hτ₁ h12 (by rw [hac]; exact one_pos) (by linarith) hSm'
    (fun q hq => hSb _ (hmaps hq)) hβ
    (fun τ hτ y hy => hψt τ hτ (y + c) (hmem y hy))
    (fun τ hτ y hy => (hψy τ hτ (y + c) (hmem y hy)).comp_add_const y c)
    (fun τ hτ y hy => (hψyy τ hτ (y + c) (hmem y hy)).comp_add_const y c)
    (hψc.comp hec.continuousOn hmaps) (hψtc.comp hec.continuousOn hmaps)
    (hψyc.comp hec.continuousOn hmaps) (hψyyc.comp hec.continuousOn hmaps)
    (fun q hq => hψ0 _ (hmaps hq))
    (fun τ hτ => by simp only [sub_add_cancel]; exact hψa τ hτ)
    (fun τ hτ => by simp only [sub_add_cancel]; exact hψya τ hτ)
    (fun τ hτ => by simp only [sub_add_cancel]; exact hψb τ hτ)
    (fun τ hτ => by simp only [sub_add_cancel]; exact hψyb τ hτ)
  have hcv : ∀ F : ℝ → ℝ, ∫ y in (a - c)..(b - c), F (y + c) = ∫ y in a..b, F y := fun F => by
    rw [intervalIntegral.integral_comp_add_right, sub_add_cancel, sub_add_cancel]
  simp only at h
  rw [hcv (fun y => ψ (τ₂, y) * W (τ₂, y)), hcv (fun y => ψ (τ₁, y) * W (τ₁, y))] at h
  refine le_of_eq_of_le ?_ h
  refine intervalIntegral.integral_congr fun τ _ => ?_
  exact (hcv (fun y => (ψt (τ, y) + ψyy (τ, y) - β τ * ψy (τ, y)) * W (τ, y) +
    ψ (τ, y) * S (τ, y))).symm

/-! ## The two-sided cutoff -/

/-- The two-sided cutoff `χ_R(y) = (1 − (y/R)²)²`, vanishing with its derivative at `y = ±R`. -/
@[expose] noncomputable def lineCutoff (R y : ℝ) : ℝ := (1 - (y / R) ^ 2) ^ 2

/-- `χ_R'(y) = −4y/R² (1 − (y/R)²)`. -/
@[expose] noncomputable def lineCutoff' (R y : ℝ) : ℝ := -4 * y / R ^ 2 * (1 - (y / R) ^ 2)

/-- `χ_R''(y) = −4/R² (1 − 3(y/R)²)`. -/
@[expose] noncomputable def lineCutoff'' (R y : ℝ) : ℝ := -4 / R ^ 2 * (1 - 3 * (y / R) ^ 2)

private lemma mspChi_hasDerivAt {R : ℝ} (hR : R ≠ 0) (y : ℝ) :
    HasDerivAt (lineCutoff R) (lineCutoff' R y) y := by
  have h1 : HasDerivAt (fun x : ℝ => x / R) (1 / R) y := (hasDerivAt_id' y).div_const R
  have h2 : HasDerivAt (fun x : ℝ => 1 - (x / R) ^ 2) (-(2 * (y / R) * (1 / R))) y := by
    have := (h1.fun_pow 2).const_sub 1
    convert this using 1; push_cast; ring
  have h3 := h2.fun_pow 2
  unfold lineCutoff lineCutoff'
  convert h3 using 1
  push_cast; field_simp; ring

private lemma mspChi'_hasDerivAt {R : ℝ} (hR : R ≠ 0) (y : ℝ) :
    HasDerivAt (lineCutoff' R) (lineCutoff'' R y) y := by
  have h1 : HasDerivAt (fun x : ℝ => x / R) (1 / R) y := (hasDerivAt_id' y).div_const R
  have h2 : HasDerivAt (fun x : ℝ => 1 - (x / R) ^ 2) (-(2 * (y / R) * (1 / R))) y := by
    have := (h1.fun_pow 2).const_sub 1
    convert this using 1; push_cast; ring
  have h0 : HasDerivAt (fun x : ℝ => -4 * x / R ^ 2) (-4 / R ^ 2) y := by
    have := ((hasDerivAt_id' y).const_mul (-4)).div_const (R ^ 2)
    convert this using 1; ring
  have h3 := h0.mul h2
  unfold lineCutoff' lineCutoff''
  convert h3 using 1
  field_simp; ring

private lemma mspChi_continuous (R : ℝ) : Continuous
    (lineCutoff R) := by unfold lineCutoff; fun_prop
private lemma mspChi'_continuous (R : ℝ) : Continuous
    (lineCutoff' R) := by unfold lineCutoff'; fun_prop
private lemma mspChi''_continuous (R : ℝ) : Continuous
    (lineCutoff'' R) := by unfold lineCutoff''; fun_prop

private lemma mspChi_bounds {R y : ℝ} (hR : 1 ≤ R) (hy : y ∈ Icc (-R) R) :
    0 ≤ lineCutoff R y ∧ lineCutoff R y ≤ 1 ∧ |lineCutoff' R y| ≤ 4 ∧ |lineCutoff'' R y| ≤ 8 := by
  have hR0 : 0 < R := by linarith
  have hu : |y / R| ≤ 1 := by
    rw [abs_div, abs_of_pos hR0, div_le_one hR0, abs_le]; exact ⟨hy.1, hy.2⟩
  have hu2 : (y / R) ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hu
  have hu0 : 0 ≤ (y / R) ^ 2 := sq_nonneg _
  have h1 : 0 ≤ 1 - (y / R) ^ 2 := by linarith
  have hinv : 1 / R ≤ 1 := by rw [div_le_one hR0]; exact hR
  have hinv0 : 0 < 1 / R := by positivity
  refine ⟨by unfold lineCutoff; positivity, ?_, ?_, ?_⟩
  · unfold lineCutoff; exact pow_le_one₀ h1 (by linarith)
  · unfold lineCutoff'
    have e : -4 * y / R ^ 2 * (1 - (y / R) ^ 2) =
        -4 * (1 / R) * (y / R) * (1 - (y / R) ^ 2) := by
      field_simp
    have hm : |y / R| * (1 - (y / R) ^ 2) ≤ 1 := by
      calc |y / R| * (1 - (y / R) ^ 2) ≤ 1 * 1 :=
            mul_le_mul hu (by linarith) h1 zero_le_one
        _ = 1 := by ring
    rw [e, abs_mul, abs_mul, abs_mul, abs_of_nonneg h1, abs_of_pos hinv0,
      show |(-4 : ℝ)| = 4 by norm_num]
    calc 4 * (1 / R) * |y / R| * (1 - (y / R) ^ 2) =
          4 * (1 / R) * (|y / R| * (1 - (y / R) ^ 2)) := by ring
      _ ≤ 4 * 1 * 1 := by gcongr
      _ = 4 := by ring
  · unfold lineCutoff''
    have e : -4 / R ^ 2 * (1 - 3 * (y / R) ^ 2) = -4 * (1 / R) ^ 2 * (1 - 3 * (y / R) ^ 2) := by
      field_simp
    rw [e, abs_mul, abs_mul]
    have h3 : |1 - 3 * (y / R) ^ 2| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    have h4 : |(1 / R) ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ hinv0.le hinv
    calc |(-4 : ℝ)| * |(1 / R) ^ 2| * |1 - 3 * (y / R) ^ 2| ≤ 4 * 1 * 2 := by
          rw [show |(-4 : ℝ)| = 4 by norm_num]; gcongr
      _ = 8 := by ring

private lemma mspChi_tendsto (y : ℝ) :
    Tendsto (fun n : ℕ => lineCutoff ((n : ℝ) + 1) y) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => lineCutoff' ((n : ℝ) + 1) y) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => lineCutoff'' ((n : ℝ) + 1) y) atTop (𝓝 0) := by
  have hq : Tendsto (fun n : ℕ => y / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have := tendsto_one_div_add_one.const_mul y
    simp only [mul_zero] at this
    refine this.congr fun n => ?_
    ring
  have hb : Tendsto (fun n : ℕ => 1 - (y / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 1) := by
    simpa using (hq.pow 2).const_sub 1
  refine ⟨?_, ?_, ?_⟩
  · unfold lineCutoff; simpa using hb.pow 2
  · unfold lineCutoff'
    have := (((hq.const_mul (-4)).mul tendsto_one_div_add_one)).mul hb
    simp only [mul_zero, zero_mul] at this
    refine this.congr fun n => ?_
    field_simp
  · unfold lineCutoff''
    have h3 : Tendsto (fun n : ℕ => 1 - 3 * (y / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 1) := by
      simpa using ((hq.pow 2).const_mul 3).const_sub 1
    have := ((tendsto_one_div_add_one.pow 2).const_mul (-4)).mul h3
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_mul] at this
    refine this.congr fun n => ?_
    field_simp

/-! ## The weight `k χ_R` -/

/-- **The rectangle inequality with the heat-kernel weight**, on `[τ₁, τ₂] × [−R, R]`:
`∫_{τ₁}^{τ₂} ∫_{−R}^R k [(L χ_R + 2P χ_R' + χ_R'' − β χ_R') W + χ_R S] ≤
∫_{−R}^R k χ_R W |_{τ₁}^{τ₂}`, where `k = heatWeight` (`k_τ + k_yy − β k_y = L k` when `Y' = β`). -/
private theorem msp_weight_ineq {W S : ℝ × ℝ → ℝ} {β Y : ℝ → ℝ} {t₀ τ₁ τ₂ R CS L T z : ℝ}
    (hW : ∀ c : ℝ, ∃ wt wy wyy : ℝ × ℝ → ℝ,
      HasAEDerivs (fun q => W (q.1, q.2 + c)) wt wy wyy t₀ ∧
      ∀ᵐ q ∂(volume.restrict (quadrant t₀)),
        S (q.1, q.2 + c) ≤ wt q - wyy q - β q.1 * wy q)
    (hτ₁ : t₀ < τ₁) (h12 : τ₁ ≤ τ₂) (hτ₂ : τ₂ < T) (hR : 0 < R)
    (hSm : AEStronglyMeasurable S (volume.restrict (Icc τ₁ τ₂ ×ˢ Icc (-R) R)))
    (hSb : ∀ q ∈ Icc τ₁ τ₂ ×ˢ Icc (-R) R, |S q| ≤ CS)
    (hβ : ContinuousOn β (Icc τ₁ τ₂)) (hY : ∀ τ ∈ Icc τ₁ τ₂, HasDerivAt Y (β τ) τ) :
    ∫ τ in τ₁..τ₂, ∫ y in (-R)..R, heatWeight L T z Y (τ, y) *
        ((L * lineCutoff R y + 2 * heatWeightLogDerivY T z Y (τ, y) * lineCutoff' R y +
            lineCutoff'' R y -
          β τ * lineCutoff' R y) * W (τ, y) + lineCutoff R y * S (τ, y)) ≤
      (∫ y in (-R)..R, heatWeight L T z Y (τ₂, y) * lineCutoff R y * W (τ₂, y)) -
        (∫ y in (-R)..R, heatWeight L T z Y (τ₁, y) * lineCutoff R y * W (τ₁, y)) := by
  have hYc : ContinuousOn Y (Icc τ₁ τ₂) := fun τ hτ => (hY τ hτ).continuousAt.continuousWithinAt
  have hTτ : ∀ τ ∈ Icc τ₁ τ₂, τ < T := fun τ hτ => hτ.2.trans_lt hτ₂
  have hKc := heatWeight_continuousOn (L := L) (z := z) (a := -R) (R := R) hYc hτ₂
  have hPc := heatWeightLogDerivY_continuousOn (z := z) (a := -R) (R := R) hYc hτ₂
  have hAc := heatWeightSecondY_continuousOn (z := z) (a := -R) (R := R) hYc hτ₂
  have hχc := mspChi_continuous R
  have hχ'c := mspChi'_continuous R
  have hχ''c := mspChi''_continuous R
  have hβ' : ContinuousOn (fun q : ℝ × ℝ => β q.1) (Icc τ₁ τ₂ ×ˢ Icc (-R) R) :=
    hβ.comp continuousOn_fst (fun q hq => hq.1)
  have hR0 : R ≠ 0 := hR.ne'
  have h := msp_rect_line (W := W) (S := S) (β := β)
    (ψ := fun q => heatWeight L T z Y q * lineCutoff R q.2)
    (ψt := fun q => heatWeight L T z Y q *
        (L + β q.1 * heatWeightLogDerivY T z Y q - heatWeightSecondY T z Y q) * lineCutoff R q.2)
    (ψy := fun q => heatWeight L T z Y q *
        (heatWeightLogDerivY T z Y q * lineCutoff R q.2 + lineCutoff' R q.2))
    (ψyy := fun q => heatWeight L T z Y q * (heatWeightSecondY T z Y q * lineCutoff R q.2 +
      2 * heatWeightLogDerivY T z Y q * lineCutoff' R q.2 + lineCutoff'' R q.2))
    hW hτ₁ h12 (by linarith) hSm hSb hβ
    (fun τ hτ y _ => (heatWeight_hasDerivAt_t (hTτ τ hτ) (hY τ hτ)).mul_const (lineCutoff R y))
    (fun τ hτ y _ => by
      have := (heatWeight_hasDerivAt_y (L := L) (z := z) (Y := Y) (hTτ τ hτ) y).mul
        (mspChi_hasDerivAt hR0 y)
      convert this using 1; ring)
    (fun τ hτ y _ => by
      have h1 := (msKP_hasDerivAt_y (L := L) (z := z) (Y := Y) (hTτ τ hτ) y).mul
        (mspChi_hasDerivAt hR0 y)
      have h2 := (heatWeight_hasDerivAt_y (L := L) (z := z) (Y := Y) (hTτ τ hτ) y).mul
        (mspChi'_hasDerivAt hR0 y)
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
    (fun q _ => mul_nonneg (heatWeight_nonneg _ _ _ _ _) (by unfold lineCutoff; positivity))
    (fun τ _ => by simp [lineCutoff, hR0])
    (fun τ _ => by simp [lineCutoff, lineCutoff', hR0])
    (fun τ _ => by simp [lineCutoff, hR0])
    (fun τ _ => by simp [lineCutoff, lineCutoff', hR0])
  refine le_of_eq_of_le ?_ (h.trans_eq ?_)
  · refine intervalIntegral.integral_congr fun τ _ => ?_
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only
    ring
  · congr 1

/-- Bound of the right-hand integrand. -/
private lemma msp_rhs_bound {L P β χ χ' χ'' w S Bβ : ℝ} (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) (hχ' : |χ'| ≤ 4)
    (hχ'' : |χ''| ≤ 8) (hw : |w| ≤ 1) (hS : |S| ≤ 2) (hβ : |β| ≤ Bβ) :
    |(L * χ + 2 * P * χ' + χ'' - β * χ') * w + χ * S| ≤ |L| + 10 + 4 * Bβ + 8 * |P| := by
  have hA : |L * χ + 2 * P * χ' + χ'' - β * χ'| ≤ |L| + 8 * |P| + 8 + 4 * Bβ := by
    have e1 : |L * χ| ≤ |L| := by
      rw [abs_mul, abs_of_nonneg hχ0]; exact mul_le_of_le_one_right (abs_nonneg _) hχ1
    have e2 : |2 * P * χ'| ≤ 8 * |P| := by
      rw [abs_mul, abs_mul, abs_two]; nlinarith [abs_nonneg P, abs_nonneg χ']
    have e3 : |β * χ'| ≤ 4 * Bβ := by
      rw [abs_mul]; nlinarith [abs_nonneg β, abs_nonneg χ']
    calc |L * χ + 2 * P * χ' + χ'' - β * χ'|
        ≤ |L * χ + 2 * P * χ' + χ''| + |β * χ'| := abs_sub _ _
      _ ≤ |L * χ + 2 * P * χ'| + |χ''| + |β * χ'| := by gcongr; exact abs_add_le _ _
      _ ≤ |L * χ| + |2 * P * χ'| + |χ''| + |β * χ'| := by gcongr; exact abs_add_le _ _
      _ ≤ |L| + 8 * |P| + 8 + 4 * Bβ := by linarith
  have hB : |χ * S| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg hχ0]
    calc χ * |S| ≤ 1 * 2 := by gcongr
      _ = 2 := by ring
  calc |(L * χ + 2 * P * χ' + χ'' - β * χ') * w + χ * S|
      ≤ |(L * χ + 2 * P * χ' + χ'' - β * χ') * w| + |χ * S| := abs_add_le _ _
    _ ≤ (|L| + 8 * |P| + 8 + 4 * Bβ) * 1 + 2 := by
        gcongr
        rw [abs_mul]
        exact mul_le_mul hA hw (abs_nonneg _) ((abs_nonneg _).trans hA)
    _ = |L| + 10 + 4 * Bβ + 8 * |P| := by ring

/-! ## Claim C: `R → ∞` -/

private lemma msp_mem_Ioc_eventually (y : ℝ) :
    ∀ᶠ n : ℕ in atTop, y ∈ Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |y|] with n hn
  constructor
  · linarith [neg_abs_le y]
  · linarith [le_abs_self y]

/-- **Claim C for supersolutions.** For `W` as in `movingSuper_isMildSuper`, between two positive
times `τ₁ ≤ τ₂ < T`: `∫_{τ₁}^{τ₂} ∫ k (L W + g W − W²) ≤ ∫ k W |_{τ₁}^{τ₂}`, `k = heatWeight`. -/
private theorem msp_claimC {W : ℝ × ℝ → ℝ} {g β Y : ℝ → ℝ} {L T z τ₁ τ₂ : ℝ}
    (hW : ∀ c : ℝ, ∃ wt wy wyy : ℝ × ℝ → ℝ,
      HasAEDerivs (fun q => W (q.1, q.2 + c)) wt wy wyy 0 ∧
      ∀ᵐ q ∂(volume.restrict (quadrant 0)),
        g (q.2 + c) * W (q.1, q.2 + c) - W (q.1, q.2 + c) ^ 2 ≤ wt q - wyy q - β q.1 * wy q)
    (hc : ContinuousOn W (Ici 0 ×ˢ univ))
    (h01 : ∀ t y, 0 ≤ t → 0 ≤ W (t, y) ∧ W (t, y) ≤ 1)
    (hg : Measurable g) (hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1)
    (hY : ∀ τ, 0 < τ → HasDerivAt Y (β τ) τ) (hβ : ContinuousOn β (Ioi 0))
    (hτ₁ : 0 < τ₁) (h12 : τ₁ ≤ τ₂) (hτ₂ : τ₂ < T) :
    ∫ τ in τ₁..τ₂, ∫ y, heatWeight L T z Y (τ, y) *
        (L * W (τ, y) + (g y * W (τ, y) - W (τ, y) ^ 2)) ≤
      (∫ y, heatWeight L T z Y (τ₂, y) * W (τ₂, y)) - ∫ y, heatWeight L T z Y
          (τ₁, y) * W (τ₁, y) := by
  have hIc : IsCompact (Icc τ₁ τ₂) := isCompact_Icc
  have hτpos : ∀ τ ∈ Icc τ₁ τ₂, 0 < τ := fun τ hτ => hτ₁.trans_le hτ.1
  have hτT : ∀ τ ∈ Icc τ₁ τ₂, τ < T := fun τ hτ => hτ.2.trans_lt hτ₂
  have hYc : ContinuousOn Y (Icc τ₁ τ₂) := fun τ hτ =>
    (hY τ (hτpos τ hτ)).continuousAt.continuousWithinAt
  have hβc : ContinuousOn β (Icc τ₁ τ₂) := hβ.mono fun τ hτ => hτpos τ hτ
  obtain ⟨BY, hBY⟩ := hIc.exists_bound_of_continuousOn hYc
  obtain ⟨Bβ, hBβ⟩ := hIc.exists_bound_of_continuousOn hβc
  have hBβ' : ∀ τ ∈ Icc τ₁ τ₂, |β τ| ≤ Bβ := fun τ hτ => by
    simpa [Real.norm_eq_abs] using hBβ τ hτ
  have hBβ0 : 0 ≤ Bβ := (abs_nonneg _).trans (hBβ' τ₁ ⟨le_rfl, h12⟩)
  obtain ⟨A, hA0, hA⟩ := heatWeight_gauss (L := L) (z := z) h12 hτ₂
    (fun τ hτ => by simpa [Real.norm_eq_abs] using hBY τ hτ)
  have hb0 : 0 < 1 / (8 * (T - τ₁)) := by
    have : 0 < T - τ₁ := by linarith
    positivity
  set C₀ := |L| + 10 + 4 * Bβ with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  set D : ℝ → ℝ := fun y => (C₀ + 8) * A * (1 + |y|) *
    Real.exp (-(1 / (8 * (T - τ₁))) * y ^ 2) with hD
  have hDi : Integrable D := ms_gauss_integrable hb0
  have hD0 : ∀ y, 0 ≤ D y := fun y => by simp only [hD]; positivity
  have hKD : ∀ τ ∈ Icc τ₁ τ₂, ∀ y, heatWeight L T z Y (τ, y) ≤ D y := fun τ hτ y => by
    have h1 := (hA τ hτ y).1
    have : A * (1 + |y|) * Real.exp (-(1 / (8 * (T - τ₁))) * y ^ 2) ≤ D y := by
      simp only [hD]
      have : 0 ≤ A * (1 + |y|) * Real.exp (-(1 / (8 * (T - τ₁))) * y ^ 2) := by positivity
      nlinarith
    linarith
  have hKPD : ∀ τ ∈ Icc τ₁ τ₂, ∀ y,
      heatWeight L T z Y (τ, y) * (C₀ + 8 * |heatWeightLogDerivY T z Y (τ, y)|) ≤ D y :=
          fun τ hτ y => by
    have h1 := (hA τ hτ y).1
    have h2 := (hA τ hτ y).2
    simp only [hD]
    nlinarith [heatWeight_nonneg L T z Y (τ, y)]
  have hR1 : ∀ n : ℕ, (1:ℝ) ≤ (n : ℝ) + 1 := fun n => by
    have := Nat.cast_nonneg (α := ℝ) n; linarith
  -- the integrands
  set I : ℕ → Set ℝ := fun n => Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1) with hI
  set FL : ℕ → ℝ → ℝ → ℝ := fun n τ y => heatWeight L T z Y (τ, y) * lineCutoff ((n : ℝ) + 1) y *
    W (τ, y) with hFL
  set FR : ℕ → ℝ → ℝ → ℝ := fun n τ y => heatWeight L T z Y (τ, y) *
    ((L * lineCutoff ((n : ℝ) + 1) y + 2 * heatWeightLogDerivY T z Y (τ, y) * lineCutoff'
        ((n : ℝ) + 1) y +
      lineCutoff'' ((n : ℝ) + 1) y - β τ * lineCutoff' ((n : ℝ) + 1) y) * W (τ, y) +
      lineCutoff ((n : ℝ) + 1) y * (g y * W (τ, y) - W (τ, y) ^ 2)) with hFR
  set fL : ℝ → ℝ → ℝ := fun τ y => heatWeight L T z Y (τ, y) * W (τ, y) with hfL
  set fR : ℝ → ℝ → ℝ := fun τ y => heatWeight L T z Y (τ, y) *
    (L * W (τ, y) + (g y * W (τ, y) - W (τ, y) ^ 2)) with hfR
  have hint_eq : ∀ (n : ℕ) (F : ℝ → ℝ), ∫ y in (-((n : ℝ) + 1))..((n : ℝ) + 1), F y =
      ∫ y, (I n).indicator F y := fun n F => by
    rw [intervalIntegral.integral_of_le (by linarith [hR1 n]), integral_indicator measurableSet_Ioc]
  -- the inequality for each `n`
  have hineq : ∀ n : ℕ, ∫ τ in τ₁..τ₂, ∫ y, (I n).indicator (FR n τ) y ≤
      (∫ y, (I n).indicator (FL n τ₂) y) - (∫ y, (I n).indicator (FL n τ₁) y) := by
    intro n
    have hsubR : Icc τ₁ τ₂ ×ˢ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) ⊆ Ici 0 ×ˢ univ := fun q hq =>
      ⟨hτ₁.le.trans hq.1.1, mem_univ _⟩
    have hvm : AEStronglyMeasurable W
        (volume.restrict (Icc τ₁ τ₂ ×ˢ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1))) :=
      (hc.mono hsubR).aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)
    have hSm : AEStronglyMeasurable (fun q : ℝ × ℝ => g q.2 * W q - W q ^ 2)
        (volume.restrict (Icc τ₁ τ₂ ×ˢ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1))) :=
      ((hg.comp measurable_snd).aestronglyMeasurable.mul hvm).sub (hvm.pow 2)
    have hSb : ∀ q ∈ Icc τ₁ τ₂ ×ˢ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1),
        |g q.2 * W q - W q ^ 2| ≤ 2 := fun q hq => by
      obtain ⟨h1, h2⟩ := h01 q.1 q.2 (hsubR hq).1
      have := hg01 q.2
      rw [abs_le]; constructor <;> nlinarith
    have h := msp_weight_ineq (W := W) (S := fun q => g q.2 * W q - W q ^ 2) (β := β) (Y := Y)
      (L := L) (T := T) (z := z) (R := (n : ℝ) + 1) hW hτ₁ h12 hτ₂ (by linarith [hR1 n])
      hSm hSb hβc (fun τ hτ => hY τ (hτpos τ hτ))
    rw [hint_eq n, hint_eq n] at h
    refine le_of_eq_of_le (intervalIntegral.integral_congr fun τ _ => ?_) h
    exact (hint_eq n _).symm
  -- measurability in `y`
  have hvy : ∀ τ ∈ Icc τ₁ τ₂, Continuous (fun y => W (τ, y)) := fun τ hτ =>
    hc.comp_continuous (continuous_const.prodMk continuous_id)
      (fun w => ⟨(hτpos τ hτ).le, mem_univ _⟩)
  have hmeasL : ∀ τ ∈ Icc τ₁ τ₂, ∀ n : ℕ,
      AEStronglyMeasurable ((I n).indicator (FL n τ)) volume := by
    intro τ hτ n
    rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc]
    refine Continuous.aestronglyMeasurable ?_
    simp only [hFL]
    exact ((heatWeight_continuous_y (hτT τ hτ)).mul (mspChi_continuous _)).mul (hvy τ hτ)
  have hmeasR : ∀ τ ∈ Icc τ₁ τ₂, ∀ n : ℕ,
      AEStronglyMeasurable ((I n).indicator (FR n τ)) volume := by
    intro τ hτ n
    rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc]
    simp only [hFR]
    have hvm := (hvy τ hτ).aestronglyMeasurable (μ := volume.restrict (I n))
    have hK := (heatWeight_continuous_y (L := L) (z := z) (Y := Y) (hτT τ hτ)).aestronglyMeasurable
      (μ := volume.restrict (I n))
    have hP := (heatWeightLogDerivY_continuous_y (T := T) (z := z)
        (Y := Y) (τ := τ)).aestronglyMeasurable
      (μ := volume.restrict (I n))
    have hχ := (mspChi_continuous ((n : ℝ) + 1)).aestronglyMeasurable
      (μ := volume.restrict (I n))
    have hχ' := (mspChi'_continuous ((n : ℝ) + 1)).aestronglyMeasurable
      (μ := volume.restrict (I n))
    have hχ'' := (mspChi''_continuous ((n : ℝ) + 1)).aestronglyMeasurable
      (μ := volume.restrict (I n))
    exact hK.mul (((((aestronglyMeasurable_const.mul hχ).add
      ((aestronglyMeasurable_const.mul hP).mul hχ')).add hχ'').sub
      (aestronglyMeasurable_const.mul hχ')).mul hvm |>.add
      (hχ.mul ((hg.aestronglyMeasurable.mul hvm).sub (hvm.pow 2))))
  -- pointwise limits
  have hlimL : ∀ τ ∈ Icc τ₁ τ₂, ∀ y, Tendsto
      (fun n : ℕ => (I n).indicator (FL n τ) y) atTop (𝓝 (fL τ y)) := by
    intro τ _ y
    have hev : ∀ᶠ n : ℕ in atTop, FL n τ y = (I n).indicator (FL n τ) y := by
      filter_upwards [msp_mem_Ioc_eventually y] with n hn
      exact (indicator_of_mem hn _).symm
    refine Tendsto.congr' hev ?_
    have h1 := (mspChi_tendsto y).1
    have := ((tendsto_const_nhds (x := heatWeight L T z Y (τ, y))).mul h1).mul
      (tendsto_const_nhds (x := W (τ, y)))
    simpa [hFL, hfL] using this
  have hlimR : ∀ τ ∈ Icc τ₁ τ₂, ∀ y, Tendsto
      (fun n : ℕ => (I n).indicator (FR n τ) y) atTop (𝓝 (fR τ y)) := by
    intro τ _ y
    have hev : ∀ᶠ n : ℕ in atTop, FR n τ y = (I n).indicator (FR n τ) y := by
      filter_upwards [msp_mem_Ioc_eventually y] with n hn
      exact (indicator_of_mem hn _).symm
    refine Tendsto.congr' hev ?_
    obtain ⟨h1, h2, h3⟩ := mspChi_tendsto y
    have key := (tendsto_const_nhds (x := heatWeight L T z Y (τ, y))).mul
      ((((((tendsto_const_nhds (x := L)).mul h1).add
        ((tendsto_const_nhds (x := 2 * heatWeightLogDerivY T z Y (τ, y))).mul h2)).add h3).sub
        ((tendsto_const_nhds (x := β τ)).mul h2)).mul (tendsto_const_nhds (x := W (τ, y))) |>.add
        (h1.mul (tendsto_const_nhds (x := g y * W (τ, y) - W (τ, y) ^ 2))))
    have key' : Tendsto (fun n : ℕ => FR n τ y) atTop _ := key.congr (fun n => by
      simp only [hFR])
    convert key' using 2
    simp only [hfR]
    ring
  -- domination
  have hbndL : ∀ τ ∈ Icc τ₁ τ₂, ∀ n : ℕ, ∀ y, ‖(I n).indicator (FL n τ) y‖ ≤ D y := by
    intro τ hτ n y
    by_cases hy : y ∈ I n
    · rw [indicator_of_mem hy, Real.norm_eq_abs]
      obtain ⟨hc0, hc1, -, -⟩ := mspChi_bounds (hR1 n) (Ioc_subset_Icc_self hy)
      have hv01 := h01 τ y (hτpos τ hτ).le
      have hK0 := heatWeight_nonneg L T z Y (τ, y)
      simp only [hFL]
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg hK0 hc0) hv01.1)]
      calc heatWeight L T z Y (τ, y) * lineCutoff ((n : ℝ) + 1) y * W (τ, y)
          ≤ heatWeight L T z Y (τ, y) * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hc1 hK0) hv01.2 hv01.1 (by positivity)
        _ ≤ D y := by rw [mul_one, mul_one]; exact hKD τ hτ y
    · rw [indicator_of_notMem hy, norm_zero]; exact hD0 y
  have hbndR : ∀ τ ∈ Icc τ₁ τ₂, ∀ n : ℕ, ∀ y, ‖(I n).indicator (FR n τ) y‖ ≤ D y := by
    intro τ hτ n y
    by_cases hy : y ∈ I n
    · rw [indicator_of_mem hy, Real.norm_eq_abs]
      obtain ⟨hc0, hc1, hc', hc''⟩ := mspChi_bounds (hR1 n) (Ioc_subset_Icc_self hy)
      have hv01 := h01 τ y (hτpos τ hτ).le
      have hw : |W (τ, y)| ≤ 1 := by rw [abs_of_nonneg hv01.1]; exact hv01.2
      have hS : |g y * W (τ, y) - W (τ, y) ^ 2| ≤ 2 := by
        have := hg01 y
        rw [abs_le]; constructor <;> nlinarith [hv01.1, hv01.2]
      have hK0 := heatWeight_nonneg L T z Y (τ, y)
      have hr := msp_rhs_bound (L := L) (P := heatWeightLogDerivY T z Y (τ, y)) hc0 hc1 hc' hc'' hw
        hS (hBβ' τ hτ)
      simp only [hFR]
      rw [abs_mul, abs_of_nonneg hK0]
      calc heatWeight L T z Y (τ, y) * |(L * lineCutoff ((n : ℝ) + 1) y +
            2 * heatWeightLogDerivY T z Y (τ, y) * lineCutoff' ((n : ℝ) + 1) y + lineCutoff''
                ((n : ℝ) + 1) y -
            β τ * lineCutoff' ((n : ℝ) + 1) y) * W (τ, y) +
            lineCutoff ((n : ℝ) + 1) y * (g y * W (τ, y) - W (τ, y) ^ 2)|
          ≤ heatWeight L T z Y (τ, y) * (C₀ + 8 * |heatWeightLogDerivY T z Y (τ, y)|) :=
            mul_le_mul_of_nonneg_left (by rw [hC₀]; linarith [hr]) hK0
        _ ≤ D y := hKPD τ hτ y
    · rw [indicator_of_notMem hy, norm_zero]; exact hD0 y
  -- dominated convergence
  have hDCTL : ∀ τ ∈ Icc τ₁ τ₂, Tendsto
      (fun n : ℕ => ∫ y, (I n).indicator (FL n τ) y) atTop (𝓝 (∫ y, fL τ y)) := fun τ hτ =>
    tendsto_integral_of_dominated_convergence D (hmeasL τ hτ) hDi
      (fun n => ae_of_all _ (hbndL τ hτ n)) (ae_of_all _ (hlimL τ hτ))
  have hDCTR : ∀ τ ∈ Icc τ₁ τ₂, Tendsto
      (fun n : ℕ => ∫ y, (I n).indicator (FR n τ) y) atTop (𝓝 (∫ y, fR τ y)) := fun τ hτ =>
    tendsto_integral_of_dominated_convergence D (hmeasR τ hτ) hDi
      (fun n => ae_of_all _ (hbndR τ hτ n)) (ae_of_all _ (hlimR τ hτ))
  have hcontR : ∀ n : ℕ, ContinuousOn
      (fun τ => ∫ y, (I n).indicator (FR n τ) y) (Icc τ₁ τ₂) := by
    intro n
    refine continuousOn_of_dominated (fun τ hτ => hmeasR τ hτ n)
      (fun τ hτ => ae_of_all _ (hbndR τ hτ n)) hDi (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ I n
    · simp only [indicator_of_mem hy, hFR]
      have hK : ContinuousOn (fun τ => heatWeight L T z Y (τ, y)) (Icc τ₁ τ₂) :=
        continuousOn_slice_t (heatWeight_continuousOn (a := y) (R := y) hYc hτ₂)
          (fun s hs => ⟨hs, le_rfl, le_rfl⟩)
      have hP : ContinuousOn (fun τ => heatWeightLogDerivY T z Y (τ, y)) (Icc τ₁ τ₂) :=
        continuousOn_slice_t (heatWeightLogDerivY_continuousOn (a := y) (R := y) hYc hτ₂)
          (fun s hs => ⟨hs, le_rfl, le_rfl⟩)
      have hv : ContinuousOn (fun τ => W (τ, y)) (Icc τ₁ τ₂) :=
        continuousOn_slice_t hc (fun s hs => ⟨hτ₁.le.trans hs.1, mem_univ _⟩)
      exact hK.mul (((((continuousOn_const.add ((continuousOn_const.mul hP).mul
        continuousOn_const)).add continuousOn_const).sub (hβc.mul continuousOn_const)).mul
        hv).add (continuousOn_const.mul ((continuousOn_const.mul hv).sub (hv.pow 2))))
    · simp only [indicator_of_notMem hy]
      exact continuousOn_const
  have hDCTO : Tendsto
      (fun n : ℕ => ∫ τ in τ₁..τ₂, ∫ y, (I n).indicator (FR n τ) y) atTop
      (𝓝 (∫ τ in τ₁..τ₂, ∫ y, fR τ y)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => ∫ y, D y) (Eventually.of_forall fun n => ?_)
      (Eventually.of_forall fun n => ?_) intervalIntegrable_const (ae_of_all _ fun τ hτ => ?_)
    · rw [uIoc_of_le h12]
      exact ((hcontR n).aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self
    · refine ae_of_all _ fun τ hτ => ?_
      rw [uIoc_of_le h12] at hτ
      exact norm_integral_le_of_norm_le hDi (ae_of_all _ (hbndR τ (Ioc_subset_Icc_self hτ) n))
    · rw [uIoc_of_le h12] at hτ
      exact hDCTR τ (Ioc_subset_Icc_self hτ)
  exact le_of_tendsto_of_tendsto' hDCTO ((hDCTL τ₂ ⟨h12, le_rfl⟩).sub (hDCTL τ₁ ⟨le_rfl, h12⟩))
    hineq

/-! ## The mild supersolution inequality in the fixed frame -/

/-- **Change of variables** `w = Y(τ) + y` on the whole line. -/
private lemma msp_cv {L T z τ : ℝ} {Y : ℝ → ℝ} (F : ℝ → ℝ) :
    ∫ y, heatWeight L T z Y (τ, y) * F y =
      Real.exp (-(L * (T - τ))) * ∫ w, heatKernel (T - τ) (z - w) * F (w - Y τ) := by
  have h1 : ∫ w, heatKernel (T - τ) (z - w) * F (w - Y τ) =
      ∫ y, heatKernel (T - τ) (z - Y τ - y) * F y := by
    rw [← integral_add_right_eq_self
      (fun w => heatKernel (T - τ) (z - w) * F (w - Y τ)) (Y τ)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only
    rw [add_sub_cancel_right, show z - (y + Y τ) = z - Y τ - y by ring]
  rw [h1, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  rw [heatWeight_eq]
  ring

/-- The moving-frame function placed in the fixed frame: `U(τ, w) = W(τ, w − Y τ)` for
`τ ≥ 0` (extended constantly to `τ < 0`). -/
@[expose] noncomputable def movingSuperFixedFrame (W : ℝ × ℝ → ℝ) (Y : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  W (max q.1 0, q.2 - frameExt Y q.1)

private lemma mspV_continuous {W : ℝ × ℝ → ℝ} {Y : ℝ → ℝ} (hc : ContinuousOn W (Ici 0 ×ˢ univ))
    (hYc : ContinuousOn Y (Ici 0)) : Continuous (movingSuperFixedFrame W Y) := by
  have hm : Continuous (fun q : ℝ × ℝ => (max q.1 0, q.2 - frameExt Y q.1)) :=
    (continuous_fst.max continuous_const).prodMk
      (continuous_snd.sub ((frameExt_continuous hYc).comp continuous_fst))
  exact hc.comp_continuous hm fun q => ⟨show (0 : ℝ) ≤ max q.1 0 from le_max_right _ _,
    mem_univ _⟩

private lemma mspV_of_nonneg {W : ℝ × ℝ → ℝ} {Y : ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) (w : ℝ) :
    movingSuperFixedFrame W Y (τ, w) = W (τ, w - Y τ) := by
  unfold movingSuperFixedFrame frameExt; simp only [max_eq_left hτ]

/-- **A whole-line supersolution in a moving frame is a mild supersolution.** Let `W` (moving
frame, time `τ ≥ 0`, `y ∈ ℝ`) be continuous on `[0, ∞) × ℝ` with `0 ≤ W ≤ 1`, and let every
translate `(τ, y) ↦ W(τ, y + c)` be in `HasAEDerivs` on the quadrant `τ > 0` and a weak
supersolution of `W_t = W_yy + β(t) W_y + g(y) W − W²` there. Placed in the fixed frame along a
curve `Y` with `Y' = β`, `U(τ, w) = W(τ, w − Y(τ))` satisfies, for every `L` and `T > 0`,
`e^{−LT} G_T ∗ U(0) (z) + ∫₀ᵀ e^{−L(T−τ)} G_{T−τ} ∗ [U (g(· − Y(τ)) − U) + L U](τ) dτ ≤ U(T, z)`.
This is the hypothesis `hmild` of `cauchy_le_of_mildSuper` (with `L = 2`). -/
theorem movingSuper_isMildSuper {W : ℝ × ℝ → ℝ} {g β Y : ℝ → ℝ} (L : ℝ)
    (hW : ∀ c : ℝ, ∃ wt wy wyy : ℝ × ℝ → ℝ,
      HasAEDerivs (fun q => W (q.1, q.2 + c)) wt wy wyy 0 ∧
      ∀ᵐ q ∂(volume.restrict (quadrant 0)),
        g (q.2 + c) * W (q.1, q.2 + c) - W (q.1, q.2 + c) ^ 2 ≤ wt q - wyy q - β q.1 * wy q)
    (hc : ContinuousOn W (Ici 0 ×ˢ univ))
    (h01 : ∀ t y, 0 ≤ t → 0 ≤ W (t, y) ∧ W (t, y) ≤ 1)
    (hg : Measurable g) (hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1)
    (hY : ∀ τ, 0 < τ → HasDerivAt Y (β τ) τ) (hYc : ContinuousOn Y (Ici 0))
    (hβ : ContinuousOn β (Ioi 0)) :
    ∀ T z, 0 < T → Real.exp (-(L * T)) * heatConv T (fun w => movingSuperFixedFrame W Y (0, w)) z +
      ∫ τ in (0 : ℝ)..T, Real.exp (-(L * (T - τ))) *
        ∫ w, heatKernel (T - τ) (z - w) *
            (movingSuperFixedFrame W Y (τ, w) *
            (g (w - frameExt Y τ) - movingSuperFixedFrame W Y (τ, w)) +
          L * movingSuperFixedFrame W Y (τ, w)) ≤ movingSuperFixedFrame W Y (T, z) := by
  intro T z hT
  obtain ⟨V, hV⟩ : ∃ V, V = movingSuperFixedFrame W Y := ⟨_, rfl⟩
  rw [← hV]
  have hVc : Continuous V := hV ▸ mspV_continuous hc hYc
  have hV01 : ∀ q, 0 ≤ V q ∧ V q ≤ 1 := fun q => by
    rw [hV]; exact h01 _ _ (le_max_right _ _)
  have hVτ : ∀ τ, 0 ≤ τ → ∀ w, V (τ, w) = W (τ, w - Y τ) := fun τ hτ w => by
    rw [hV, mspV_of_nonneg hτ]
  have hVB : ∀ q, |V q| ≤ 1 := fun q => by
    rw [abs_of_nonneg (hV01 q).1]; exact (hV01 q).2
  obtain ⟨H, hH⟩ : ∃ H : ℝ × ℝ → ℝ,
      H = fun q => V q * (g (q.2 - frameExt Y q.1) - V q) + L * V q := ⟨_, rfl⟩
  have hHm : Measurable H := by
    have hYm : Measurable (fun q : ℝ × ℝ => q.2 - frameExt Y q.1) :=
      measurable_snd.sub ((frameExt_continuous hYc).measurable.comp measurable_fst)
    rw [hH]
    exact (hVc.measurable.mul ((hg.comp hYm).sub hVc.measurable)).add
      (measurable_const.mul hVc.measurable)
  have hHB : ∀ q, |H q| ≤ 1 + |L| := fun q => by
    have h1 := hV01 q
    have h2 := hg01 (q.2 - frameExt Y q.1)
    have e1 : |V q * (g (q.2 - frameExt Y q.1) - V q)| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith
    have e2 : |L * V q| ≤ |L| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hVB q)
    rw [hH]
    calc |V q * (g (q.2 - frameExt Y q.1) - V q) + L * V q|
        ≤ |V q * (g (q.2 - frameExt Y q.1) - V q)| + |L * V q| := abs_add_le _ _
      _ ≤ 1 + |L| := add_le_add e1 e2
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ → ℝ, Ψ = fun τ => Real.exp (-(L * (T - τ))) *
      ∫ w, heatKernel (T - τ) (z - w) * H (τ, w) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ,
      E = fun τ => Real.exp (-(L * (T - τ))) * scaledHeatConv V T z τ := ⟨_, rfl⟩
  -- the change of variables
  have hcvL : ∀ τ, 0 ≤ τ → τ < T → ∫ y, heatWeight L T z Y (τ, y) * W (τ, y) = E τ := by
    intro τ hτ0 hτT
    rw [msp_cv (fun y => W (τ, y))]
    simp only [hE]
    rw [← scaledHeatConv_eq hτT]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [hVτ τ hτ0]
  have hcvR : ∀ τ, 0 ≤ τ → τ < T →
      ∫ y, heatWeight L T z Y (τ, y) * (L * W (τ, y) + (g y * W (τ, y) - W (τ, y) ^ 2)) = Ψ τ := by
    intro τ hτ0 hτT
    rw [msp_cv (fun y => L * W (τ, y) + (g y * W (τ, y) - W (τ, y) ^ 2)), hΨ]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [hH, hVτ τ hτ0, frameExt, max_eq_left hτ0]
    ring
  -- integrability of `Ψ` on `[0, T]`
  have hΨm : AEStronglyMeasurable Ψ volume := by
    rw [hΨ]
    have hec : Continuous (fun τ : ℝ => Real.exp (-(L * (T - τ)))) := by fun_prop
    exact hec.aestronglyMeasurable.mul
        (stronglyMeasurable_heatConv_param hHm T z).aestronglyMeasurable
  have hΨB : ∀ τ ∈ Icc 0 T, |Ψ τ| ≤ Real.exp (|L| * T) * (1 + |L|) := fun τ hτ => by
    rw [hΨ, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul (Real.exp_le_exp.2 ?_) (dh_conv_abs_le _ _ fun w => hHB _)
      (abs_nonneg _) (Real.exp_pos _).le
    nlinarith [neg_abs_le L, abs_nonneg L, hτ.1, hτ.2]
  have hΨi : IntegrableOn Ψ (Icc 0 T) := by
    refine ⟨hΨm.restrict, HasFiniteIntegral.restrict_of_bounded (Real.exp (|L| * T) * (1 + |L|))
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) ?_⟩
    refine ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ => ?_
    rw [Real.norm_eq_abs]; exact hΨB τ hτ
  have hΨii : ∀ τ ∈ Icc 0 T, IntervalIntegrable Ψ volume 0 τ := fun τ hτ =>
    (hΨi.mono_set (by rw [uIcc_of_le hτ.1]; exact Icc_subset_Icc_right hτ.2)).intervalIntegrable
  obtain ⟨Prim, hPrim⟩ : ∃ Prim : ℝ → ℝ, Prim = fun τ => ∫ s in (0 : ℝ)..τ, Ψ s := ⟨_, rfl⟩
  have hPc : ContinuousOn Prim (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := T)
      (by rw [uIcc_of_le hT.le]; exact hΨi)
    rw [uIcc_of_le hT.le] at this
    rw [hPrim]; exact this
  have hEc : Continuous E := by
    rw [hE]
    have hec : Continuous (fun τ : ℝ => Real.exp (-(L * (T - τ)))) := by fun_prop
    exact hec.mul (scaledHeatConv_continuous hVc hVB T z)
  -- the inequality between two positive times
  have hstep : ∀ τ₁ τ₂, 0 < τ₁ → τ₁ ≤ τ₂ → τ₂ < T → Prim τ₂ - Prim τ₁ ≤ E τ₂ - E τ₁ := by
    intro τ₁ τ₂ h1 h12 h2
    have hC := msp_claimC (L := L) (T := T) (z := z) hW hc h01 hg hg01 hY hβ h1 h12 h2
    rw [hcvL τ₂ (h1.le.trans h12) h2, hcvL τ₁ h1.le (h12.trans_lt h2)] at hC
    have hR : ∫ τ in τ₁..τ₂, ∫ y, heatWeight L T z Y (τ, y) *
        (L * W (τ, y) + (g y * W (τ, y) - W (τ, y) ^ 2)) = ∫ τ in τ₁..τ₂, Ψ τ := by
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [uIcc_of_le h12] at hτ
      exact hcvR τ (h1.le.trans hτ.1) (hτ.2.trans_lt h2)
    rw [hR, ← intervalIntegral.integral_interval_sub_left
      (hΨii τ₂ ⟨h1.le.trans h12, h2.le⟩) (hΨii τ₁ ⟨h1.le, (h12.trans_lt h2).le⟩)] at hC
    rw [hPrim]
    exact hC
  -- `τ₂ → T`
  have hupper : ∀ τ₁ ∈ Ioo 0 T, Prim T - Prim τ₁ ≤ E T - E τ₁ := by
    intro τ₁ hτ₁
    have hcont : ContinuousOn (fun τ₂ => E τ₂ - E τ₁ - (Prim τ₂ - Prim τ₁)) (Icc 0 T) :=
      (hEc.continuousOn.sub continuousOn_const).sub (hPc.sub continuousOn_const)
    have htend := ((hcont T ⟨hT.le, le_rfl⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLT hT)).tendsto
    have hge : ∀ᶠ τ₂ in 𝓝[<] T, 0 ≤ E τ₂ - E τ₁ - (Prim τ₂ - Prim τ₁) := by
      filter_upwards [Ioo_mem_nhdsLT hτ₁.2] with τ₂ hτ₂
      linarith [hstep τ₁ τ₂ hτ₁.1 hτ₂.1.le hτ₂.2]
    have := ge_of_tendsto htend hge
    linarith
  -- `τ₁ → 0`
  have hlower : Prim T - Prim 0 ≤ E T - E 0 := by
    have hcont : ContinuousOn (fun τ₁ => E T - E τ₁ - (Prim T - Prim τ₁)) (Icc 0 T) :=
      (continuousOn_const.sub hEc.continuousOn).sub (continuousOn_const.sub hPc)
    have htend := ((hcont 0 ⟨le_rfl, hT.le⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT hT)).tendsto
    have hge : ∀ᶠ τ₁ in 𝓝[>] 0, 0 ≤ E T - E τ₁ - (Prim T - Prim τ₁) := by
      filter_upwards [Ioo_mem_nhdsGT hT] with τ₁ hτ₁
      linarith [hupper τ₁ hτ₁]
    have := ge_of_tendsto htend hge
    linarith
  have hET : E T = V (T, z) := by
    rw [hE]
    simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul, scaledHeatConv_self]
  have hE0 : E 0 = Real.exp (-(L * T)) * heatConv T (fun w => V (0, w)) z := by
    rw [hE]
    simp only [sub_zero]
    rw [← scaledHeatConv_eq hT]
    unfold heatConv
    simp only [sub_zero]
  have hP0 : Prim 0 = 0 := by rw [hPrim]; simp
  have hPT : Prim T = ∫ τ in (0 : ℝ)..T, Real.exp (-(L * (T - τ))) *
      ∫ w, heatKernel (T - τ) (z - w) * (V (τ, w) * (g (w - frameExt Y τ) - V (τ, w)) +
        L * V (τ, w)) := by
    rw [hPrim, hΨ, hH]
  rw [hET, hE0, hP0, hPT] at hlower
  linarith

/-! ## Comparison with the solution of the Cauchy problem -/

/-- **A mild supersolution above `n` at time `t₁` stays above `n`** (mirror of
`cauchy_ge_of_mildSub`). Let `n` solve the Cauchy problem with `0 ≤ g ≤ 1` nondecreasing, and
let `V` (time counted from `t₁`) be measurable with `0 ≤ V ≤ 1`, satisfying the shifted mild
supersolution inequality (with `L = 2`)
`e^{−2T} G_T ∗ V(0) + ∫₀ᵀ e^{−2(T−τ)} G_{T−τ} ∗ [V (g(· − Y(τ)) − V) + 2V](τ) dτ ≤ V(T)`, where
the frame does not lag behind the shift, `Y(τ) ≤ s(t₁ + τ)`. If `n(t₁, ·) ≤ V(0, ·)`, then
`n(t₁ + T, z) ≤ V(T, z)` for `T > 0`. Proof: `cauchy_duhamel_exp_shift` and `mild_comparison` with
`K = 3`. -/
theorem cauchy_le_of_mildSuper {g s n₀ Y : ℝ → ℝ} {n V : ℝ × ℝ → ℝ} {t₁ : ℝ}
    (hg : Monotone g) (hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1) (hs : ContinuousOn s (Ioi 0))
    (hn₀ : Measurable n₀) (hn₀01 : ∀ x, 0 ≤ n₀ x ∧ n₀ x ≤ 1) (hn : IsCauchySol g s n₀ n)
    (ht₁ : 0 < t₁) (hV : Measurable V) (hV01 : ∀ q, 0 ≤ V q ∧ V q ≤ 1) (hY : Measurable Y)
    (hsY : ∀ τ, 0 < τ → Y τ ≤ s (t₁ + τ))
    (h₀ : ∀ z, n (t₁, z) ≤ V (0, z))
    (hmild : ∀ T z, 0 < T → Real.exp (-(2 * T)) * heatConv T (fun w => V (0, w)) z +
      ∫ τ in (0 : ℝ)..T, Real.exp (-(2 * (T - τ))) *
        ∫ w, heatKernel (T - τ) (z - w) * (V (τ, w) * (g (w - Y τ) - V (τ, w)) + 2 * V (τ, w))
        ≤ V (T, z)) :
    ∀ T z, 0 < T → n (t₁ + T, z) ≤ V (T, z) := by
  have hgm : Measurable g := hg.measurable
  have hgC : ∀ y, |g y| ≤ 1 := fun y => by rw [abs_of_nonneg (hg01 y).1]; exact (hg01 y).2
  have hn₀C : ∀ x, |n₀ x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (hn₀01 x).1]; exact (hn₀01 x).2
  set Q : Set (ℝ × ℝ) := Ioi 0 ×ˢ univ with hQ
  have hQm : MeasurableSet Q := measurableSet_Ioi.prod MeasurableSet.univ
  have hmemQ : ∀ q : ℝ × ℝ, q ∈ Q ↔ 0 < q.1 := fun q => by simp [hQ]
  set m := Q.indicator n with hm
  set r := (Ioi (0 : ℝ)).indicator s with hr
  have hmm : Measurable m := measurable_indicator_of_continuousOn (cauchy_continuousOn hn) hQm
  have hrm : Measurable r := measurable_indicator_of_continuousOn hs measurableSet_Ioi
  have hmb : ∀ q, 0 ≤ m q ∧ m q ≤ 1 := by
    intro q
    by_cases hq : q ∈ Q
    · rw [hm, Set.indicator_of_mem hq]
      exact ⟨hn.nonneg q.1 q.2 ((hmemQ q).1 hq), hn.le_one q.1 q.2 ((hmemQ q).1 hq)⟩
    · rw [hm, Set.indicator_of_notMem hq]; exact ⟨le_rfl, zero_le_one⟩
  have hmpos : ∀ t y, 0 < t → m (t, y) = n (t, y) := fun t y ht =>
    Set.indicator_of_mem ((hmemQ _).2 ht) _
  have hrpos : ∀ t, 0 < t → r t = s t := fun t ht => Set.indicator_of_mem ht _
  set H₂ : ℝ × ℝ → ℝ := fun q => V q * (g (q.2 - Y q.1) - V q) + 2 * V q with hH₂
  set H₁ : ℝ × ℝ → ℝ := fun q => m (t₁ + q.1, q.2) * (g (q.2 - r (t₁ + q.1)) -
    m (t₁ + q.1, q.2)) + 2 * m (t₁ + q.1, q.2) with hH₁
  have hshift : Measurable (fun q : ℝ × ℝ => (t₁ + q.1, q.2)) :=
    (measurable_const.add measurable_fst).prodMk measurable_snd
  have hH₂m : Measurable H₂ := by
    have : Measurable (fun q : ℝ × ℝ => q.2 - Y q.1) := measurable_snd.sub (hY.comp measurable_fst)
    exact (hV.mul ((hgm.comp this).sub hV)).add (measurable_const.mul hV)
  have hH₁m : Measurable H₁ := by
    have h1 : Measurable (fun q : ℝ × ℝ => m (t₁ + q.1, q.2)) := hmm.comp hshift
    have h2 : Measurable (fun q : ℝ × ℝ => q.2 - r (t₁ + q.1)) :=
      measurable_snd.sub (hrm.comp (measurable_const.add measurable_fst))
    exact (h1.mul ((hgm.comp h2).sub h1)).add (measurable_const.mul h1)
  have hbd : ∀ (a b : ℝ), 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → |a * (b - a) + 2 * a| ≤ 4 := by
    intro a b h1 h2 h3 h4
    rw [abs_le]; constructor <;> nlinarith
  have hH₂M : ∀ q, |H₂ q| ≤ 4 := fun q =>
    hbd _ _ (hV01 q).1 (hV01 q).2 (hg01 _).1 (hg01 _).2
  have hH₁M : ∀ q, |H₁ q| ≤ 4 := fun q =>
    hbd _ _ (hmb _).1 (hmb _).2 (hg01 _).1 (hg01 _).2
  have hn₁m : Measurable (fun y => n (t₁, y)) := by
    have : (fun y => n (t₁, y)) = fun y => m (t₁, y) := funext fun y => (hmpos t₁ y ht₁).symm
    rw [this]; exact hmm.comp measurable_prodMk_left
  have hcmp := mild_comparison (u₁ := fun q => n (t₁ + q.1, q.2)) (u₂ := V) (H₁ := H₁) (H₂ := H₂)
    (u₀₁ := fun y => n (t₁, y)) (u₀₂ := fun w => V (0, w)) (M := 4) (L := 2) (K := 3)
    (fun t x ht => by
      have := (hV01 (t, x)).1
      have := hn.le_one (t₁ + t) x (by linarith)
      simp only; linarith)
    hn₁m (fun z => by
      rw [abs_of_nonneg (hn.nonneg t₁ z ht₁)]; linarith [hn.le_one t₁ z ht₁])
    (hV.comp measurable_prodMk_left) (fun z => by
      rw [abs_of_nonneg (hV01 _).1]; linarith [(hV01 (0, z)).2])
    hH₁m hH₁M hH₂m hH₂M
    (fun T x hT => by
      rw [cauchy_duhamel_exp_shift 2 hgm hgC hs hn₀ hn₀C hn ht₁ hT x]
      refine le_of_eq (congrArg₂ _ rfl ?_)
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ => ?_)
      rw [uIoc_of_le hT.le] at hτ
      have hτ0 : 0 < t₁ + τ := by linarith [hτ.1]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      simp only [hH₁]
      rw [hmpos _ _ hτ0, hrpos _ hτ0])
    hmild h₀ (by norm_num) (by norm_num)
    (fun τ w hτ => by
      simp only [hH₁, hH₂]
      have hτ0 : 0 < t₁ + τ := by linarith
      rw [hmpos _ _ hτ0, hrpos _ hτ0]
      have hG : g (w - s (t₁ + τ)) ≤ g (w - Y τ) := hg (by linarith [hsY τ hτ])
      have a1 := (hV01 (τ, w)).1
      have a2 := (hV01 (τ, w)).2
      have b1 := hn.nonneg (t₁ + τ) w hτ0
      have b2 := hn.le_one (t₁ + τ) w hτ0
      have c1 := (hg01 (w - Y τ)).1
      have c2 := (hg01 (w - Y τ)).2
      have hstep : n (t₁ + τ, w) * (g (w - s (t₁ + τ)) - n (t₁ + τ, w)) ≤
          n (t₁ + τ, w) * (g (w - Y τ) - n (t₁ + τ, w)) :=
        mul_le_mul_of_nonneg_left (by linarith) b1
      rcases le_total (V (τ, w)) (n (t₁ + τ, w)) with h12 | h12
      · rw [max_eq_left (by linarith)]
        nlinarith
      · rw [max_eq_right (by linarith)]
        nlinarith)
  intro T z hT
  exact hcmp T z hT

/-- **Comparison with a whole-line moving-frame supersolution.** Let `n` solve the Cauchy
problem with shift `s` (`0 ≤ g ≤ 1` nondecreasing). Let `W` (moving frame, time counted from
`t₁ > 0`) satisfy the hypotheses of `movingSuper_isMildSuper` with a frame `Y` (`Y' = β`) that does
not lag behind the shift, `Y(τ) ≤ s(t₁ + τ)`, and lie above `n` at time `t₁`:
`n(t₁, x) ≤ W(0, x − Y(0))`. Then `n(t₁ + T, x) ≤ W(T, x − Y(T))` for every `T > 0`. -/
theorem cauchy_le_of_movingSuper {W : ℝ × ℝ → ℝ} {g s n₀ β Y : ℝ → ℝ} {n : ℝ × ℝ → ℝ} {t₁ : ℝ}
    (hW : ∀ c : ℝ, ∃ wt wy wyy : ℝ × ℝ → ℝ,
      HasAEDerivs (fun q => W (q.1, q.2 + c)) wt wy wyy 0 ∧
      ∀ᵐ q ∂(volume.restrict (quadrant 0)),
        g (q.2 + c) * W (q.1, q.2 + c) - W (q.1, q.2 + c) ^ 2 ≤ wt q - wyy q - β q.1 * wy q)
    (hc : ContinuousOn W (Ici 0 ×ˢ univ))
    (h01 : ∀ t y, 0 ≤ t → 0 ≤ W (t, y) ∧ W (t, y) ≤ 1)
    (hg : Monotone g) (hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1)
    (hY : ∀ τ, 0 < τ → HasDerivAt Y (β τ) τ) (hYc : ContinuousOn Y (Ici 0))
    (hβ : ContinuousOn β (Ioi 0))
    (hs : ContinuousOn s (Ioi 0)) (hn₀ : Measurable n₀) (hn₀01 : ∀ x, 0 ≤ n₀ x ∧ n₀ x ≤ 1)
    (hn : IsCauchySol g s n₀ n) (ht₁ : 0 < t₁)
    (hsY : ∀ τ, 0 < τ → Y τ ≤ s (t₁ + τ))
    (h₀ : ∀ x, n (t₁, x) ≤ W (0, x - Y 0)) :
    ∀ T x, 0 < T → n (t₁ + T, x) ≤ W (T, x - Y T) := by
  have hmild := movingSuper_isMildSuper (L := 2) hW hc h01 hg.measurable hg01 hY hYc hβ
  have hYm : Measurable (frameExt Y) := (frameExt_continuous hYc).measurable
  have hle := cauchy_le_of_mildSuper (Y := frameExt Y) (V := movingSuperFixedFrame W Y) hg hg01 hs
      hn₀ hn₀01 hn ht₁
    (mspV_continuous hc hYc).measurable (fun q => h01 _ _ (le_max_right _ _)) hYm
    (fun τ hτ => by simp only [frameExt, max_eq_left hτ.le]; exact hsY τ hτ)
    (fun z => by rw [mspV_of_nonneg le_rfl]; exact h₀ z) hmild
  intro T x hT
  have := hle T x hT
  rwa [mspV_of_nonneg hT.le] at this

end ReactionDiffusionLib.Cauchy
