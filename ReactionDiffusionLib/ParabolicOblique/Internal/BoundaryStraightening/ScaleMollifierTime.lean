/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.ScaleMollifier
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Group.Integral

/-!
# The boundary-scale mollifier: the time derivative and (E3)

Boundary-straightening argument (Lemma E, (E3), with a fibrewise argument): for `ρ ≠ 0` the time
derivative of the boundary-scale mollifier is again a boundary-scale mollifier,
`∂_t E_φ m(t, ρ, y) = ρ⁻² E_{∂_s φ} m(t, ρ, y)`
(`hasDerivAt_scaleMollify_time`), proved without any derivative of `m`: a shift of `t` is moved
into the kernel by translation invariance of Lebesgue measure, `E_φ m(t + h, ρ, y) =
∫ m(t − ρ² s, y − ρ z) φ(s + h/ρ², z)`, and the parameter is then differentiated under the
integral. Since `∫ ∂_s φ(s, z) ds = 0` for each `z` (`integral_timeKernel_fiber`), the
fibrewise mean-zero bound gives (E3):
`ρ |∂_t E_ψ m(t, ρ, y)| ≤ H ρ^{2θ − 1} ∫ |s|^θ |∂_s ψ|` for `ρ > 0`
(`abs_mul_timeDeriv_scaleMollify_le`), which is `≤ H ∫ |s|^θ |∂_s ψ|` for `θ ≥ ½`, `ρ ≤ 1`
(`abs_mul_timeDeriv_scaleMollify_le_of_half_le`). This is where `θ ≥ ½` enters the
boundary-straightening argument.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory Filter Topology Metric Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The kernel `∂_s φ`, written as `Dφ(q)(1, 0)`. -/
noncomputable def timeKernel (φ : ℝ × E → ℝ) (q : ℝ × E) : ℝ :=
  fderiv ℝ φ q (1, 0)

omit [NormedSpace ℝ E] in
/-- A compactly supported function vanishes outside a closed ball about `0`. -/
theorem exists_eq_zero_of_lt_norm_of_hasCompactSupport {φ : ℝ × E → ℝ} (hφc : HasCompactSupport φ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ q, R < ‖q‖ → φ q = 0 := by
  obtain ⟨R, hR⟩ := hφc.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R 0, le_max_right _ _, fun q hq => image_eq_zero_of_notMem_tsupport fun h => ?_⟩
  have := hR h
  rw [mem_closedBall, dist_zero_right] at this
  exact (lt_of_le_of_lt (this.trans (le_max_left _ _)) hq).false

theorem hasDerivAt_kernel_fiber {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ 1 φ) (s : ℝ) (z : E) :
    HasDerivAt (fun s => φ (s, z)) (timeKernel φ (s, z)) s := by
  have h1 : HasDerivAt (fun s : ℝ => (s, z)) ((1 : ℝ), (0 : E)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s z)
  exact ((hφ.differentiable one_ne_zero) (s, z)).hasFDerivAt.comp_hasDerivAt s h1

theorem continuous_timeKernel {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (timeKernel φ) :=
  (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem hasCompactSupport_timeKernel {φ : ℝ × E → ℝ} (hφc : HasCompactSupport φ) :
    HasCompactSupport (timeKernel φ) :=
  (hφc.fderiv (𝕜 := ℝ)).comp_left (g := fun A : ℝ × E →L[ℝ] ℝ => A (1, 0)) (by simp)

/-- `∫ ∂_s φ(s, z) ds = 0` for every `z`. -/
theorem integral_timeKernel_fiber {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (z : E) : ∫ s : ℝ, timeKernel φ (s, z) = 0 := by
  have fiber : ∀ {g : ℝ × E → ℝ}, Continuous g → HasCompactSupport g →
      Integrable fun s : ℝ => g (s, z) := by
    intro g hg hgc
    obtain ⟨R, -, hR⟩ := exists_eq_zero_of_lt_norm_of_hasCompactSupport hgc
    refine (hg.comp (by fun_prop)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) R) fun s hs => hR _ ?_)
    rw [mem_closedBall, dist_zero_right, not_le] at hs
    exact hs.trans_le (le_max_left _ _)
  exact integral_eq_zero_of_hasDerivAt_of_integrable (hasDerivAt_kernel_fiber hφ · z)
    (fiber (continuous_timeKernel hφ) (hasCompactSupport_timeKernel hφc))
    (fiber hφ.continuous hφc)

variable [MeasureSpace E] [FiniteDimensional ℝ E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure]

variable {θ K L H : ℝ} {m φ : ℝ × E → ℝ}

/-- A shift of `t` moves into the kernel: `E_φ m(t + h, ρ, y) =
∫ m(t − ρ² s, y − ρ z) φ(s + h/ρ², z)`. -/
theorem scaleMollify_add_time (φ m : ℝ × E → ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (t h : ℝ) (y : E) :
    scaleMollify φ m (t + h) ρ y =
      ∫ q : ℝ × E, m (t - ρ ^ 2 * q.1, y - ρ • q.2) * φ (q.1 + h / ρ ^ 2, q.2) := by
  have : (volume : Measure (ℝ × E)).IsAddLeftInvariant := by
    rw [Measure.volume_eq_prod]; infer_instance
  rw [← integral_add_left_eq_self _ ((-(h / ρ ^ 2), 0) : ℝ × E), scaleMollify]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ
  have h1 : t - ρ ^ 2 * (-(h / ρ ^ 2) + q.1) = t + h - ρ ^ 2 * q.1 := by
    field_simp
    ring
  have h2 : -(h / ρ ^ 2) + q.1 + h / ρ ^ 2 = q.1 := by ring
  simp only [Prod.fst_add, Prod.snd_add, zero_add, h1, h2, Prod.mk.eta]

/-- The time derivative: `∂_t E_φ m(t, ρ, y) = ρ⁻² E_{∂_s φ} m(t, ρ, y)` for `ρ ≠ 0`. -/
theorem hasDerivAt_scaleMollify_time (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) {ρ : ℝ} (hρ : ρ ≠ 0) (t : ℝ) (y : E) :
    HasDerivAt (fun t' => scaleMollify φ m t' ρ y)
      ((ρ ^ 2)⁻¹ * scaleMollify (timeKernel φ) m t ρ y) t := by
  have hρ2 : 0 < ρ ^ 2 := by positivity
  set g : ℝ × E → ℝ := fun q => m (t - ρ ^ 2 * q.1, y - ρ • q.2) with hg_def
  have hgc : Continuous g := (hm.continuous hθ).comp (by fun_prop)
  set F : ℝ → ℝ × E → ℝ := fun h q => g q * φ (q.1 + h / ρ ^ 2, q.2) with hF_def
  set F' : ℝ → ℝ × E → ℝ := fun h q => g q * ((ρ ^ 2)⁻¹ * timeKernel φ (q.1 + h / ρ ^ 2, q.2))
    with hF'_def
  have hFc : ∀ h, Continuous (F h) := fun h => hgc.mul (hφ.continuous.comp (by fun_prop))
  have hF'c : ∀ h, Continuous (F' h) := fun h =>
    hgc.mul (continuous_const.mul ((continuous_timeKernel hφ).comp (by fun_prop)))
  -- the bound
  obtain ⟨R, -, hR⟩ :=
    exists_eq_zero_of_lt_norm_of_hasCompactSupport (hasCompactSupport_timeKernel hφc)
  obtain ⟨C, hC⟩ := (continuous_timeKernel hφ).bounded_above_of_compact_support
    (hasCompactSupport_timeKernel hφc)
  set B : ℝ × E → ℝ :=
    (closedBall (0 : ℝ × E) (R + 1)).indicator fun _ => K * (ρ ^ 2)⁻¹ * C with hB_def
  have hB : Integrable B :=
    IntegrableOn.integrable_indicator
      (integrableOn_const (measure_closedBall_lt_top (x := (0 : ℝ × E)) (r := R + 1)).ne)
      measurableSet_closedBall
  have hbound : ∀ q, ∀ h ∈ ball (0 : ℝ) (ρ ^ 2), ‖F' h q‖ ≤ B q := by
    intro q h hh
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hsmall : |h / ρ ^ 2| < 1 := by
      rw [abs_div, abs_of_pos hρ2, div_lt_one hρ2]; exact hh
    by_cases hq : q ∈ closedBall (0 : ℝ × E) (R + 1)
    · rw [hB_def, indicator_of_mem hq, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (inv_pos.2 hρ2), ← mul_assoc]
      have hK := (abs_nonneg _).trans (hm.abs_le (t, y))
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hm.abs_le _) (inv_nonneg.2 hρ2.le))
        (by simpa [Real.norm_eq_abs] using hC (q.1 + h / ρ ^ 2, q.2)) (abs_nonneg _)
        (mul_nonneg hK (inv_nonneg.2 hρ2.le))
    · rw [hB_def, indicator_of_notMem hq]
      have hfar : R < ‖((q.1 + h / ρ ^ 2, q.2) : ℝ × E)‖ := by
        rw [mem_closedBall, dist_zero_right, not_le] at hq
        have h1 : ((q.1 + h / ρ ^ 2, q.2) : ℝ × E) = q + ((h / ρ ^ 2, 0) : ℝ × E) := by
          ext <;> simp
        have h2 : ‖((h / ρ ^ 2, 0) : ℝ × E)‖ = |h / ρ ^ 2| := by
          simp only [Prod.norm_def, norm_zero, Real.norm_eq_abs]
          exact max_eq_left (abs_nonneg _)
        rw [h1]
        have := norm_sub_norm_le q (-((h / ρ ^ 2, 0) : ℝ × E))
        rw [sub_neg_eq_add, norm_neg, h2] at this
        linarith
      simp [hF'_def, hR _ hfar]
  have hdiff : ∀ q, ∀ h ∈ ball (0 : ℝ) (ρ ^ 2), HasDerivAt (F · q) (F' h q) h := by
    intro q h _
    have h1 : HasDerivAt (fun h : ℝ => q.1 + h / ρ ^ 2) ((ρ ^ 2)⁻¹) h := by
      simpa [div_eq_mul_inv, mul_comm] using
        ((hasDerivAt_id h).mul_const ((ρ ^ 2)⁻¹)).const_add q.1
    have h2 := (hasDerivAt_kernel_fiber hφ (q.1 + h / ρ ^ 2) q.2).comp h h1
    simpa [hF_def, hF'_def, mul_comm, mul_left_comm, mul_assoc] using h2.const_mul (g q)
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (ball_mem_nhds (0 : ℝ) hρ2) (Eventually.of_forall fun h => (hFc h).aestronglyMeasurable)
    ((hFc 0).integrable_of_hasCompactSupport ?_) (hF'c 0).aestronglyMeasurable
    (ae_of_all _ hbound) hB (ae_of_all _ hdiff)).2
  · have hval : ∫ q, F' 0 q = (ρ ^ 2)⁻¹ * scaleMollify (timeKernel φ) m t ρ y := by
      rw [scaleMollify, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      simp only [hF'_def, hg_def, zero_div, add_zero, Prod.mk.eta]
      ring
    rw [hval] at key
    have key2 := HasDerivAt.comp_sub_const t t (by rw [sub_self]; exact key)
    refine key2.congr_of_eventuallyEq (Eventually.of_forall fun t' => ?_)
    simp only [hF_def, hg_def]
    rw [← scaleMollify_add_time φ m hρ t (t' - t) y, add_sub_cancel]
  · simp only [hF_def, zero_div, add_zero, Prod.mk.eta]
    exact hφc.mul_left

/-- (E3): for `ρ > 0`, `ρ |∂_t E_ψ m| ≤ H ρ^{2θ − 1} ∫ |s|^θ |∂_s ψ|`. -/
theorem abs_mul_timeDeriv_scaleMollify_le (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) (y : E) :
    |ρ * ((ρ ^ 2)⁻¹ * scaleMollify (timeKernel φ) m t ρ y)| ≤
      H * ρ ^ (2 * θ - 1) * ∫ q : ℝ × E, |q.1| ^ θ * |timeKernel φ q| := by
  have h := abs_scaleMollify_le_of_integral_fiber_eq_zero hm hθ (continuous_timeKernel hφ)
    (hasCompactSupport_timeKernel hφc) (integral_timeKernel_fiber hφ hφc) t ρ y
  have hpow : (ρ ^ 2) ^ θ = ρ ^ (2 * θ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]; norm_num
  have hpow' : ρ * (ρ ^ 2)⁻¹ * ρ ^ (2 * θ) = ρ ^ (2 * θ - 1) := by
    rw [Real.rpow_sub hρ, Real.rpow_one]; field_simp
  rw [← mul_assoc, abs_mul, abs_of_pos (by positivity : 0 < ρ * (ρ ^ 2)⁻¹)]
  calc ρ * (ρ ^ 2)⁻¹ * |scaleMollify (timeKernel φ) m t ρ y|
      ≤ ρ * (ρ ^ 2)⁻¹ * (H * (ρ ^ 2) ^ θ * ∫ q : ℝ × E, |q.1| ^ θ * |timeKernel φ q|) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [hpow, ← hpow']; ring

/-- (E3) for `θ ≥ ½` and `0 < ρ ≤ 1`: `ρ |∂_t E_ψ m| ≤ H ∫ |s|^θ |∂_s ψ|` (assuming `H ≥ 0`). -/
theorem abs_mul_timeDeriv_scaleMollify_le_of_half_le (hm : IsBoundaryCoeff θ K L H m)
    (hθ : 1 / 2 ≤ θ) (hH : 0 ≤ H) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (t : ℝ) (y : E) :
    |ρ * ((ρ ^ 2)⁻¹ * scaleMollify (timeKernel φ) m t ρ y)| ≤
      H * ∫ q : ℝ × E, |q.1| ^ θ * |timeKernel φ q| := by
  have hθ0 : 0 < θ := by linarith
  refine (abs_mul_timeDeriv_scaleMollify_le hm hθ0 hφ hφc hρ t y).trans ?_
  have hI : 0 ≤ ∫ q : ℝ × E, |q.1| ^ θ * |timeKernel φ q| :=
    integral_nonneg fun q => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _)
  have hp : ρ ^ (2 * θ - 1) ≤ 1 := Real.rpow_le_one hρ.le hρ1 (by linarith)
  calc H * ρ ^ (2 * θ - 1) * ∫ q : ℝ × E, |q.1| ^ θ * |timeKernel φ q|
      ≤ H * 1 * ∫ q : ℝ × E, |q.1| ^ θ * |timeKernel φ q| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hH) hI
    _ = _ := by ring

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
