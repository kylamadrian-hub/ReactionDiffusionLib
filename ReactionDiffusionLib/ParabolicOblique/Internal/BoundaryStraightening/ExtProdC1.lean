/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.ScaleMollifierBounds
public import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# `x¹ · E m` is `C¹` up to the boundary for `θ > ½`

Boundary-straightening argument (common core of Lemmas R, C and of the chain rule T). For
`m ∈ M_θ(K, L, H)` with `θ > ½` and a `C¹` probability kernel `ψ`, the function
`F(t, r, y) = r · E_ψ m(t, |r|, y)` (`extProd`) is `C¹` on all of `ℝ × ℝ × E`
(`contDiff_extProd`), with derivative (`hasFDerivAt_extProd`)
`DF(t, r, y)(h, a, k) = r⁻¹ E_{∂_s ψ} m · h + (E_ψ m + E_χ m) · a + r D_y E_ψ m · k`
(all at `(t, |r|, y)`; at `r = 0` this is `a · m(t, y)`, since `∫ ψ = 1`, `∫ χ = 0`).
Continuity of `DF` at the boundary uses `|r⁻¹ E_{∂_s ψ} m| ≤ H |r|^{2θ−1} M → 0`, which is
where `θ > ½` (strictly) enters; at `θ = ½` the time derivative of `F` is bounded but need not
be continuous at `r = 0`.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory Filter Topology Set Asymptotics ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

variable {θ K L H : ℝ} {m ψ : ℝ × E → ℝ}

/-- `F(t, r, y) = r · E_ψ m(t, |r|, y)`. -/
noncomputable def extProd (ψ m : ℝ × E → ℝ) (v : ℝ × ℝ × E) : ℝ :=
  v.2.1 * scaleMollify ψ m v.1 |v.2.1| v.2.2

/-- The three projections. -/
noncomputable abbrev prT : (ℝ × ℝ × E) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × E)

noncomputable abbrev prR : (ℝ × ℝ × E) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × E))

noncomputable abbrev prY : (ℝ × ℝ × E) →L[ℝ] E :=
  (ContinuousLinearMap.snd ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × E))

/-- The coefficients of `DF`. -/
noncomputable def extProdCt (ψ m : ℝ × E → ℝ) (v : ℝ × ℝ × E) : ℝ :=
  v.2.1⁻¹ * scaleMollify (timeKernel ψ) m v.1 |v.2.1| v.2.2

noncomputable def extProdCr (ψ m : ℝ × E → ℝ) (v : ℝ × ℝ × E) : ℝ :=
  scaleMollify ψ m v.1 |v.2.1| v.2.2 + scaleMollify (scaleKernel ψ) m v.1 |v.2.1| v.2.2

noncomputable def extProdCy (ψ m : ℝ × E → ℝ) (v : ℝ × ℝ × E) : E →L[ℝ] ℝ :=
  v.2.1 • scaleMollifySpaceDeriv ψ m v.1 |v.2.1| v.2.2

/-- `DF`. -/
noncomputable def extProdDeriv (ψ m : ℝ × E → ℝ) (v : ℝ × ℝ × E) : (ℝ × ℝ × E) →L[ℝ] ℝ :=
  extProdCt ψ m v • prT + extProdCr ψ m v • prR + (extProdCy ψ m v).comp prY

theorem hasFDerivAt_extProd_of_ne (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) {v : ℝ × ℝ × E} (hv : v.2.1 ≠ 0) :
    HasFDerivAt (extProd ψ m) (extProdDeriv ψ m v) v := by
  have ha : 0 < |v.2.1| := abs_pos.2 hv
  have hG := (hasStrictFDerivAt_scaleMollify_joint hm hθ hψ hψc
    (u := (v.1, |v.2.1|, v.2.2)) ha).hasFDerivAt
  have h2 : HasFDerivAt (fun w : ℝ × ℝ × E => w.2.1) (prR (E := E)) v := hasFDerivAt_snd.fst
  have h3 : HasFDerivAt (fun w : ℝ × ℝ × E => w.2.2) (prY (E := E)) v := hasFDerivAt_snd.snd
  have habs := (hasDerivAt_abs hv).comp_hasFDerivAt v h2
  have hmap := (hasFDerivAt_fst (p := v)).prodMk (habs.prodMk h3)
  have hcomp := hG.comp v hmap
  have hprod := h2.mul hcomp
  refine hprod.congr_fderiv ?_
  ext w
  · simp [extProdDeriv, extProdCt, extProdCr, extProdCy]
    field_simp
  · simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul, extProdDeriv, extProdCt, extProdCr,
      extProdCy]
    simp only [sq_abs, inl_apply, inr_apply, ContinuousLinearMap.prod_apply, coe_fst', smul_apply,
      comp_apply, coe_snd', smul_eq_mul, mul_one, coprod_apply, id_apply, mul_zero, map_zero,
      add_zero, zero_add, Function.comp_apply]
    have hs : v.2.1 * (SignType.sign v.2.1 : ℝ) = |v.2.1| := self_mul_sign v.2.1
    field_simp
    linear_combination (scaleMollify (scaleKernel ψ) m v.1 |v.2.1| v.2.2) * hs
  · simp [extProdDeriv, extProdCt, extProdCr, extProdCy]

theorem hasFDerivAt_extProd_of_eq_zero (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1)
    {v : ℝ × ℝ × E} (hv : v.2.1 = 0) :
    HasFDerivAt (extProd ψ m) (extProdDeriv ψ m v) v := by
  have hE : Continuous fun w : ℝ × ℝ × E => scaleMollify ψ m w.1 |w.2.1| w.2.2 :=
    (continuous_scaleMollify hm hθ hψ.continuous hψc).comp
      (by fun_prop : Continuous fun w : ℝ × ℝ × E => (w.1, |w.2.1|, w.2.2))
  have hval : scaleMollify ψ m v.1 |v.2.1| v.2.2 = m (v.1, v.2.2) := by
    rw [hv, abs_zero, scaleMollify_zero_scale, hψ1, mul_one]
  have hD : ∀ w, extProdDeriv ψ m v w = m (v.1, v.2.2) * w.2.1 := by
    intro w
    have h0 : scaleMollify (scaleKernel ψ) m v.1 0 v.2.2 = 0 := by
      rw [scaleMollify_zero_scale, integral_scaleKernel hψ hψc, mul_zero]
    simp [extProdDeriv, extProdCt, extProdCr, extProdCy, hv, h0, ← hval]
  refine HasFDerivAt.of_isLittleO (isLittleO_iff.2 fun c hc => ?_)
  have hev : ∀ᶠ w in 𝓝 v, |scaleMollify ψ m w.1 |w.2.1| w.2.2 - m (v.1, v.2.2)| ≤ c := by
    have := (Metric.tendsto_nhds.1 (hE.tendsto v)) c hc
    filter_upwards [this] with w hw
    rw [Real.dist_eq, hval] at hw
    exact hw.le
  filter_upwards [hev] with w hw
  have heq : extProd ψ m w - extProd ψ m v - extProdDeriv ψ m v (w - v) =
      w.2.1 * (scaleMollify ψ m w.1 |w.2.1| w.2.2 - m (v.1, v.2.2)) := by
    rw [hD, extProd, extProd, hv, Prod.snd_sub, Prod.fst_sub, hv]
    ring
  rw [heq, Real.norm_eq_abs, abs_mul]
  have h1 : |w.2.1| ≤ ‖w - v‖ := by
    have := norm_fst_le (w - v).2
    have h2 := norm_snd_le (w - v)
    rw [Prod.snd_sub, Prod.fst_sub, hv, sub_zero, Real.norm_eq_abs] at this
    rw [Prod.snd_sub] at h2
    linarith
  calc |w.2.1| * |scaleMollify ψ m w.1 |w.2.1| w.2.2 - m (v.1, v.2.2)| ≤ ‖w - v‖ * c :=
        mul_le_mul h1 hw (abs_nonneg _) (norm_nonneg _)
    _ = c * ‖w - v‖ := mul_comm _ _

/-- `DF` is the derivative of `F` everywhere. -/
theorem hasFDerivAt_extProd (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1) (v : ℝ × ℝ × E) :
    HasFDerivAt (extProd ψ m) (extProdDeriv ψ m v) v := by
  rcases eq_or_ne v.2.1 0 with hv | hv
  · exact hasFDerivAt_extProd_of_eq_zero hm hθ hψ hψc hψ1 hv
  · exact hasFDerivAt_extProd_of_ne hm hθ hψ hψc hv

theorem continuous_extProdCt (hm : IsBoundaryCoeff θ K L H m) (hθ : 1 / 2 < θ) (hH : 0 ≤ H)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) : Continuous (extProdCt ψ m) := by
  have hθ0 : 0 < θ := by linarith
  have hE : Continuous fun w : ℝ × ℝ × E =>
      scaleMollify (timeKernel ψ) m w.1 |w.2.1| w.2.2 :=
    (continuous_scaleMollify hm hθ0 (continuous_timeKernel hψ)
      (hasCompactSupport_timeKernel hψc)).comp
      (by fun_prop : Continuous fun w : ℝ × ℝ × E => (w.1, |w.2.1|, w.2.2))
  set M := ∫ q : ℝ × E, |q.1| ^ θ * |timeKernel ψ q|
  have hM : 0 ≤ M := integral_nonneg fun q =>
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _)
  have hbd : ∀ w : ℝ × ℝ × E, |extProdCt ψ m w| ≤ H * |w.2.1| ^ (2 * θ - 1) * M := by
    intro w
    rcases eq_or_ne w.2.1 0 with hw | hw
    · rw [extProdCt, hw, inv_zero, zero_mul, abs_zero]
      exact mul_nonneg (mul_nonneg hH (Real.rpow_nonneg le_rfl _)) hM
    · have h := abs_mul_timeDeriv_scaleMollify_le hm hθ0 hψ hψc (abs_pos.2 hw) w.1 w.2.2
      have heq : |extProdCt ψ m w| = |(|w.2.1|) * ((|w.2.1| ^ 2)⁻¹ *
          scaleMollify (timeKernel ψ) m w.1 |w.2.1| w.2.2)| := by
        have : |w.2.1| ≠ 0 := abs_ne_zero.2 hw
        simp only [extProdCt, abs_mul, abs_inv, abs_abs, abs_pow]
        field_simp
      rw [heq]
      exact h
  rw [continuous_iff_continuousAt]
  intro v
  rcases eq_or_ne v.2.1 0 with hv | hv
  · have hval : extProdCt ψ m v = 0 := by rw [extProdCt, hv, inv_zero, zero_mul]
    rw [ContinuousAt, hval]
    have hlim : Tendsto (fun w : ℝ × ℝ × E => H * |w.2.1| ^ (2 * θ - 1) * M) (𝓝 v) (𝓝 0) := by
      have hc : Continuous fun w : ℝ × ℝ × E => H * |w.2.1| ^ (2 * θ - 1) * M := by
        fun_prop (disch := linarith)
      have := hc.tendsto v
      rwa [hv, abs_zero, Real.zero_rpow (by linarith), mul_zero, zero_mul] at this
    exact squeeze_zero_norm (fun w => by rw [Real.norm_eq_abs]; exact hbd w) hlim
  · exact ((continuous_fst.comp continuous_snd).continuousAt.inv₀ hv).mul hE.continuousAt

theorem continuous_extProdCr (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) : Continuous (extProdCr ψ m) :=
  ((continuous_scaleMollify hm hθ hψ.continuous hψc).comp
      (by fun_prop : Continuous fun w : ℝ × ℝ × E => (w.1, |w.2.1|, w.2.2))).add
    ((continuous_scaleMollify hm hθ (continuous_scaleKernel hψ)
      (hasCompactSupport_scaleKernel hψ hψc)).comp
      (by fun_prop : Continuous fun w : ℝ × ℝ × E => (w.1, |w.2.1|, w.2.2)))

theorem continuous_extProdCy (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ) (hL : 0 ≤ L)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) : Continuous (extProdCy ψ m) := by
  rw [continuous_iff_continuousAt]
  intro v
  rcases eq_or_ne v.2.1 0 with hv | hv
  · have hval : extProdCy ψ m v = 0 := by rw [extProdCy, hv, zero_smul]
    rw [ContinuousAt, hval]
    set C := L * ∫ q : ℝ × E, |ψ q|
    have hbd : ∀ w : ℝ × ℝ × E, ‖extProdCy ψ m w‖ ≤ |w.2.1| * C := by
      intro w
      rcases eq_or_ne w.2.1 0 with hw | hw
      · rw [extProdCy, hw, zero_smul, norm_zero, abs_zero, zero_mul]
      · rw [extProdCy, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          (norm_scaleMollifySpaceDeriv_le hm hθ hL hψ hψc (abs_ne_zero.2 hw) _ _)
          (abs_nonneg _)
    have hlim : Tendsto (fun w : ℝ × ℝ × E => |w.2.1| * C) (𝓝 v) (𝓝 0) := by
      have hc : Continuous fun w : ℝ × ℝ × E => |w.2.1| * C := by fun_prop
      have := hc.tendsto v
      simpa [hv] using this
    exact squeeze_zero_norm hbd hlim
  · have hc : ContinuousAt (fun w : ℝ × ℝ × E =>
        scaleMollifySpaceDeriv ψ m w.1 |w.2.1| w.2.2) v := by
      have h := continuousAt_scaleMollifySpaceDeriv_joint hm hθ hψ hψc
        (u := (v.1, |v.2.1|, v.2.2)) (abs_ne_zero.2 hv)
      exact h.comp (f := fun w : ℝ × ℝ × E => (w.1, |w.2.1|, w.2.2)) (by fun_prop)
    exact (continuous_fst.comp continuous_snd).continuousAt.smul hc

/-- **`x¹ · E m` is `C¹`** on `ℝ × ℝ × E` for `θ > ½`. -/
theorem contDiff_extProd (hm : IsBoundaryCoeff θ K L H m) (hθ : 1 / 2 < θ) (hH : 0 ≤ H)
    (hL : 0 ≤ L) (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1) :
    ContDiff ℝ 1 (extProd ψ m) := by
  have hθ0 : 0 < θ := by linarith
  have hd := hasFDerivAt_extProd hm hθ0 hψ hψc hψ1
  refine contDiff_one_iff_fderiv.2 ⟨fun v => (hd v).differentiableAt, ?_⟩
  rw [show fderiv ℝ (extProd ψ m) = extProdDeriv ψ m from funext fun v => (hd v).fderiv]
  have hcy := continuous_extProdCy hm hθ0 hL hψ hψc
  exact (((continuous_extProdCt hm hθ hH hψ hψc).smul continuous_const).add
    ((continuous_extProdCr hm hθ0 hψ hψc).smul continuous_const)).add
    (((ContinuousLinearMap.compL ℝ (ℝ × ℝ × E) E ℝ).flip prY).continuous.comp hcy)

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
