/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.ScaleMollifierTime
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The boundary-scale mollifier: the tangential derivative

Boundary-straightening argument (Lemma E, (E2) for `D′`): for `ρ ≠ 0` the
map `y ↦ E_φ m(t, ρ, y)` is Fréchet differentiable, with
`D_y E_φ m(t, ρ, y) k = ρ⁻¹ E_{∂_k φ} m(t, ρ, y)`, `∂_k φ(q) = Dφ(q)(0, k)`
(`hasFDerivAt_scaleMollify_space`, `scaleMollifySpaceDeriv_apply`). As for the time derivative,
a shift of `y` is moved into the kernel by translation invariance,
`E_φ m(t, ρ, y + k) = ∫ m(t − ρ² s, y − ρ z) φ(s, z + k/ρ)`, and the parameter is differentiated
under the integral; no derivative of `m` is used. The bound `|D_y E_ψ m| ≤ L` itself needs no
derivative formula: it is the Lipschitz inheritance `abs_scaleMollify_sub_scaleMollify_space_le`.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory Filter Topology Metric Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- The tangential kernel `∂_k φ(q) = Dφ(q)(0, k)`. -/
noncomputable def spaceKernel (φ : ℝ × E → ℝ) (k : E) (q : ℝ × E) : ℝ :=
  fderiv ℝ φ q (0, k)

/-- The linear map `k ↦ (0, ρ⁻¹ k)`. -/
noncomputable def tangentialShift (ρ : ℝ) : E →L[ℝ] ℝ × E :=
  (0 : E →L[ℝ] ℝ).prod (ρ⁻¹ • ContinuousLinearMap.id ℝ E)

/-- The tangential derivative `D_y E_φ m(t, ρ, y)` as a continuous linear map. -/
noncomputable def scaleMollifySpaceDeriv (φ m : ℝ × E → ℝ) (t ρ : ℝ) (y : E) : E →L[ℝ] ℝ :=
  ∫ q : ℝ × E, m (t - ρ ^ 2 * q.1, y - ρ • q.2) • (fderiv ℝ φ q).comp (tangentialShift ρ)

variable {θ K L H : ℝ} {m φ : ℝ × E → ℝ}

/-- A shift of `y` moves into the kernel: `E_φ m(t, ρ, y + k) =
∫ m(t − ρ² s, y − ρ z) φ(s, z + ρ⁻¹ k)`. -/
theorem scaleMollify_add_space (φ m : ℝ × E → ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (t : ℝ) (y k : E) :
    scaleMollify φ m t ρ (y + k) =
      ∫ q : ℝ × E, m (t - ρ ^ 2 * q.1, y - ρ • q.2) * φ (q.1, q.2 + ρ⁻¹ • k) := by
  have : (volume : Measure (ℝ × E)).IsAddLeftInvariant := by
    rw [Measure.volume_eq_prod]; infer_instance
  rw [← integral_add_left_eq_self _ (((0 : ℝ), -(ρ⁻¹ • k)) : ℝ × E), scaleMollify]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  have h1 : y - ρ • (-(ρ⁻¹ • k) + q.2) = y + k - ρ • q.2 := by
    rw [smul_add, smul_neg, smul_smul, mul_inv_cancel₀ hρ, one_smul]; abel
  have h2 : -(ρ⁻¹ • k) + q.2 + ρ⁻¹ • k = q.2 := by abel
  simp only [Prod.fst_add, Prod.snd_add, zero_add, h1, h2, Prod.mk.eta]

/-- The tangential derivative: `D_y E_φ m(t, ρ, y) = scaleMollifySpaceDeriv φ m t ρ y`. -/
theorem hasFDerivAt_scaleMollify_space (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) {ρ : ℝ} (hρ : ρ ≠ 0) (t : ℝ) (y : E) :
    HasFDerivAt (fun y' => scaleMollify φ m t ρ y') (scaleMollifySpaceDeriv φ m t ρ y) y := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hρ' : 0 < |ρ| := abs_pos.2 hρ
  set g : ℝ × E → ℝ := fun q => m (t - ρ ^ 2 * q.1, y - ρ • q.2) with hg_def
  have hgc : Continuous g := (hm.continuous hθ).comp (by fun_prop)
  have hK : 0 ≤ K := (abs_nonneg _).trans (hm.abs_le (t, y))
  set D := tangentialShift (E := E) ρ with hD_def
  set F : E → ℝ × E → ℝ := fun k q => g q * φ (q.1, q.2 + ρ⁻¹ • k) with hF_def
  set F' : E → ℝ × E → E →L[ℝ] ℝ :=
    fun k q => g q • (fderiv ℝ φ (q.1, q.2 + ρ⁻¹ • k)).comp D with hF'_def
  have hFc : ∀ k, Continuous (F k) := fun k => hgc.mul (hφ.continuous.comp (by fun_prop))
  have hdφ : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  have hF'c : Continuous (F' 0) := by
    refine hgc.smul ((ContinuousLinearMap.compL ℝ E (ℝ × E) ℝ).flip D |>.continuous.comp
      (hdφ.comp (by fun_prop)))
  -- the bound
  have hdφc : HasCompactSupport fun q => ‖fderiv ℝ φ q‖ := (hφc.fderiv (𝕜 := ℝ)).norm
  obtain ⟨R, -, hR⟩ := exists_eq_zero_of_lt_norm_of_hasCompactSupport hdφc
  obtain ⟨C, hC⟩ := (hdφ.norm).bounded_above_of_compact_support hdφc
  set B : ℝ × E → ℝ :=
    (closedBall (0 : ℝ × E) (R + 1)).indicator fun _ => K * (C * ‖D‖) with hB_def
  have hB : Integrable B :=
    IntegrableOn.integrable_indicator
      (integrableOn_const (measure_closedBall_lt_top (x := (0 : ℝ × E)) (r := R + 1)).ne)
      measurableSet_closedBall
  have hbound : ∀ q, ∀ k ∈ ball (0 : E) |ρ|, ‖F' k q‖ ≤ B q := by
    intro q k hk
    rw [mem_ball, dist_zero_right] at hk
    have hsmall : ‖ρ⁻¹ • k‖ < 1 := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_lt_iff₀ hρ', mul_one]; exact hk
    by_cases hq : q ∈ closedBall (0 : ℝ × E) (R + 1)
    · rw [hB_def, indicator_of_mem hq]
      refine (norm_smul_le _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) hK)
      · rw [Real.norm_eq_abs]; exact hm.abs_le _
      · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        simpa using hC (q.1, q.2 + ρ⁻¹ • k)
    · rw [hB_def, indicator_of_notMem hq]
      have hfar : R < ‖((q.1, q.2 + ρ⁻¹ • k) : ℝ × E)‖ := by
        rw [mem_closedBall, dist_zero_right, not_le] at hq
        have h1 : ((q.1, q.2 + ρ⁻¹ • k) : ℝ × E) = q + (((0 : ℝ), ρ⁻¹ • k) : ℝ × E) := by
          ext <;> simp
        have h2 : ‖(((0 : ℝ), ρ⁻¹ • k) : ℝ × E)‖ = ‖ρ⁻¹ • k‖ := by
          simp only [Prod.norm_def, norm_zero]
          exact max_eq_right (norm_nonneg _)
        rw [h1]
        have := norm_sub_norm_le q (-(((0 : ℝ), ρ⁻¹ • k) : ℝ × E))
        rw [sub_neg_eq_add, norm_neg, h2] at this
        linarith
      have h0 : fderiv ℝ φ (q.1, q.2 + ρ⁻¹ • k) = 0 := norm_eq_zero.1 (hR _ hfar)
      simp [hF'_def, h0]
  have hdiff : ∀ q, ∀ k ∈ ball (0 : E) |ρ|, HasFDerivAt (F · q) (F' k q) k := by
    intro q k _
    have h1 : HasFDerivAt (fun k : E => ((q.1, q.2 + ρ⁻¹ • k) : ℝ × E)) D k := by
      have := (hasFDerivAt_const (𝕜 := ℝ) q.1 k).prodMk
        (((hasFDerivAt_id (𝕜 := ℝ) k).const_smul (ρ⁻¹ : ℝ)).const_add q.2)
      convert this using 1
      · funext x; simp
      · rw [hD_def, tangentialShift]
    have h2 := ((hφ.differentiable one_ne_zero) (q.1, q.2 + ρ⁻¹ • k)).hasFDerivAt.comp k h1
    exact h2.const_mul (g q)
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (ball_mem_nhds (0 : E) hρ') (Eventually.of_forall fun k => (hFc k).aestronglyMeasurable)
    ((hFc 0).integrable_of_hasCompactSupport (by
      have h0 : F 0 = g * φ := by funext q; simp [hF_def]
      rw [h0]; exact hφc.mul_left))
    hF'c.aestronglyMeasurable (ae_of_all _ hbound) hB (ae_of_all _ hdiff)
  have hval : ∫ q, F' 0 q = scaleMollifySpaceDeriv φ m t ρ y := by
    simp [hF'_def, hg_def, scaleMollifySpaceDeriv, hD_def]
  rw [hval] at key
  have hsub : HasFDerivAt (fun y' : E => y' - y) (ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).sub_const y
  have key2 := HasFDerivAt.comp (g := fun k => ∫ q, F k q) y (by rw [sub_self]; exact key) hsub
  rw [ContinuousLinearMap.comp_id] at key2
  refine key2.congr_of_eventuallyEq (Eventually.of_forall fun y' => ?_)
  simp only [Function.comp_apply, hF_def, hg_def]
  rw [← scaleMollify_add_space φ m hρ t y (y' - y), add_sub_cancel]

/-- `D_y E_φ m(t, ρ, y) k = ρ⁻¹ E_{∂_k φ} m(t, ρ, y)`. -/
theorem scaleMollifySpaceDeriv_apply (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (t ρ : ℝ) (y k : E) :
    scaleMollifySpaceDeriv φ m t ρ y k = ρ⁻¹ * scaleMollify (spaceKernel φ k) m t ρ y := by
  have hint : Integrable fun q : ℝ × E =>
      m (t - ρ ^ 2 * q.1, y - ρ • q.2) • (fderiv ℝ φ q).comp (tangentialShift (E := E) ρ) := by
    have hgc : Continuous fun q : ℝ × E => m (t - ρ ^ 2 * q.1, y - ρ • q.2) :=
      (hm.continuous hθ).comp (by fun_prop)
    have hc : Continuous fun q : ℝ × E =>
        m (t - ρ ^ 2 * q.1, y - ρ • q.2) • (fderiv ℝ φ q).comp (tangentialShift (E := E) ρ) :=
      hgc.smul ((ContinuousLinearMap.compL ℝ E (ℝ × E) ℝ).flip (tangentialShift ρ)
        |>.continuous.comp (hφ.continuous_fderiv one_ne_zero))
    refine hc.integrable_of_hasCompactSupport ?_
    exact ((hφc.fderiv (𝕜 := ℝ)).comp_left
      (g := fun A : ℝ × E →L[ℝ] ℝ => A.comp (tangentialShift (E := E) ρ)) (by simp)).smul_left
        (f := fun q : ℝ × E => m (t - ρ ^ 2 * q.1, y - ρ • q.2))
  rw [scaleMollifySpaceDeriv, ContinuousLinearMap.integral_apply hint, scaleMollify,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  have h1 : tangentialShift (E := E) ρ k = ρ⁻¹ • (((0 : ℝ), k) : ℝ × E) := by
    simp [tangentialShift]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, h1, map_smul,
    smul_eq_mul, spaceKernel]
  ring

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
