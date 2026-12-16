/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceLift.Smooth

/-!
# The variable-scale mollifier of the half-space lift: spatial derivative on the data

For `h : ℝ × ℝ^d → ℂ` of class `C¹` with compact support and a continuous kernel `φ` with
compact support, the spatial derivative of `P_φ h(t, x) = ∫ h(Φ_q(t, x)) φ(q) dq`,
`Φ_q(t, x) = (t − x_k² s, x − x_k z)`, can be taken on `h` (`hasDerivAt_liftMollify_space`):
`D_j P_φ h(t, x) = ∫ Dh(Φ_q(t, x)) v_j(x, q) φ(q) dq`, where
`v_j(x, q) = (−2 x_k δ_{jk} s, e_j − δ_{jk} z)` (`liftDir`) is the derivative of
`x_j ↦ Φ_q(t, x)`. This holds at every point, including `x_k ≤ 0`. Together with
`HalfSpaceLift.eLpNorm_integral_le_of_dominated` (dominate `‖Dh(·) v‖` by
`(2 |x_k| ‖q‖ + 1 + ‖q‖) ‖Dh‖`) it gives the first-order `L_p` bounds of the lift; the second
derivatives use the kernel form `HalfSpaceLift.hasDerivAt_liftMollify_kernel`.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008 (Sobolev spaces `W^{1,2}_p`, Chapter 2).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceLift

open MeasureTheory Filter Topology Set

variable {d : ℕ}

/-- The derivative of `x_j ↦ Φ_q(t, x)`: `v_j(x, q) = (−2 x_k δ_{jk} s, e_j − δ_{jk} z)`. -/
def liftDir (k j : Fin d) (x : Fin d → ℝ) (q : ℝ × (Fin d → ℝ)) : ℝ × (Fin d → ℝ) :=
  (-(2 * x k * (Pi.single j (1 : ℝ) : Fin d → ℝ) k) * q.1,
    Pi.single j 1 - (Pi.single j (1 : ℝ) : Fin d → ℝ) k • q.2)

theorem hasDerivAt_liftPt_space (k j : Fin d) (q : ℝ × (Fin d → ℝ)) (t : ℝ)
    (x : Fin d → ℝ) (s : ℝ) :
    HasDerivAt (fun s' => liftPt k q (t, Function.update x j s'))
      (liftDir k j (Function.update x j s) q) s := by
  have h1 := hasDerivAt_update x j s
  have hk := hasDerivAt_pi.1 h1 k
  have hA := (hasDerivAt_const s t).sub ((hk.pow 2).mul_const q.1)
  have hB := h1.sub (hk.smul_const q.2)
  refine (hA.prodMk hB).congr_deriv ?_
  simp only [liftDir, zero_sub, Nat.cast_ofNat, pow_one, Nat.add_one_sub_one]
  congr 1
  ring

theorem abs_single_apply_le (j k : Fin d) : |(Pi.single j (1 : ℝ) : Fin d → ℝ) k| ≤ 1 := by
  rw [Pi.single_apply]; split_ifs <;> simp

theorem norm_single_le (j : Fin d) : ‖(Pi.single j (1 : ℝ) : Fin d → ℝ)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
    rw [Real.norm_eq_abs]; exact abs_single_apply_le j i

theorem norm_liftDir_le (k j : Fin d) (x : Fin d → ℝ) (q : ℝ × (Fin d → ℝ)) :
    ‖liftDir k j x q‖ ≤ 2 * ‖x‖ * ‖q‖ + 1 + ‖q‖ := by
  have hδ := abs_single_apply_le j k
  have hxk : |x k| ≤ ‖x‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x k
  have hq1 : |q.1| ≤ ‖q‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le q
  have hq2 : ‖q.2‖ ≤ ‖q‖ := norm_snd_le q
  have hx0 := norm_nonneg x
  have hq0 := norm_nonneg q
  refine max_le ?_ ?_
  · change ‖-(2 * x k * (Pi.single j (1 : ℝ) : Fin d → ℝ) k) * q.1‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_mul, abs_two]
    have h1 : |x k| * |(Pi.single j (1 : ℝ) : Fin d → ℝ) k| ≤ ‖x‖ :=
      (mul_le_of_le_one_right (abs_nonneg _) hδ).trans hxk
    nlinarith [abs_nonneg q.1, abs_nonneg (x k), abs_nonneg ((Pi.single j (1 : ℝ) :
      Fin d → ℝ) k)]
  · change ‖Pi.single j 1 - (Pi.single j (1 : ℝ) : Fin d → ℝ) k • q.2‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have := norm_single_le j
    nlinarith [norm_nonneg q.2, abs_nonneg ((Pi.single j (1 : ℝ) : Fin d → ℝ) k)]

theorem norm_update_le (x : Fin d → ℝ) (j : Fin d) {s : ℝ} (hs : |s - x j| < 1) :
    ‖Function.update x j s‖ ≤ ‖x‖ + 1 :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    rw [Function.update_apply]
    split_ifs with hi
    · subst hi
      have := norm_le_pi_norm x i
      rw [Real.norm_eq_abs] at this ⊢
      have := abs_sub_abs_le_abs_sub s (x i)
      linarith
    · linarith [norm_le_pi_norm x i]

/-- The spatial derivative of `P_φ h` along `e_j`, taken on `h`:
`D_j P_φ h(t, x) = ∫ Dh(Φ_q(t, x)) v_j(x, q) φ(q) dq`. -/
theorem hasDerivAt_liftMollify_space (k j : Fin d) {φ : ℝ × (Fin d → ℝ) → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) {h : ℝ × (Fin d → ℝ) → ℂ}
    (hh : ContDiff ℝ 1 h) (hhc : HasCompactSupport h) (t : ℝ) (x : Fin d → ℝ) :
    HasDerivAt (fun s => liftMollify k φ h (t, Function.update x j s))
      (∫ q, fderiv ℝ h (liftPt k q (t, x)) (liftDir k j x q) * (φ q : ℂ)) (x j) := by
  obtain ⟨M, hM⟩ := (hh.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hhc.fderiv (𝕜 := ℝ))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hdc : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  have hdir : Continuous fun q => liftDir k j x q := by unfold liftDir; fun_prop
  have hbint : Integrable fun q : ℝ × (Fin d → ℝ) =>
      M * (2 * (‖x‖ + 1) * ‖q‖ + 1 + ‖q‖) * |φ q| :=
    ((continuous_const.mul (by fun_prop)).mul hφ.abs).integrable_of_hasCompactSupport
      (hφc.comp_left abs_zero).mul_left
  have hF'meas : AEStronglyMeasurable (fun q => fderiv ℝ h (liftPt k q (t, x))
      (liftDir k j x q) * (φ q : ℂ)) volume :=
    (((hdc.comp (continuous_liftPt_left k (t, x))).clm_apply hdir).mul
      (Complex.continuous_ofReal.comp hφ)).aestronglyMeasurable
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := x j) (μ := volume)
    (F := fun s q => h (liftPt k q (t, Function.update x j s)) * (φ q : ℂ))
    (F' := fun s q => fderiv ℝ h (liftPt k q (t, Function.update x j s))
      (liftDir k j (Function.update x j s) q) * (φ q : ℂ))
    (bound := fun q => M * (2 * (‖x‖ + 1) * ‖q‖ + 1 + ‖q‖) * |φ q|)
    (s := Metric.ball (x j) 1) (Metric.ball_mem_nhds _ one_pos)
    (Eventually.of_forall fun s =>
      (integrable_liftMollify_integrand k hφ hφc hh.continuous _).aestronglyMeasurable)
    (integrable_liftMollify_integrand k hφ hφc hh.continuous _)
    (by simpa only [Function.update_eq_self] using hF'meas)
    (ae_of_all _ fun q s hs => ?_) hbint (ae_of_all _ fun q s _ => ?_)
  · have h2 := key.2
    simp only [Function.update_eq_self] at h2
    exact h2
  · rw [Metric.mem_ball, Real.dist_eq] at hs
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have h1 := norm_liftDir_le k j (Function.update x j s) q
    have h2 := norm_update_le x j hs
    have hq0 := norm_nonneg q
    refine mul_le_mul (hM _) (h1.trans ?_) (norm_nonneg _) hM0
    nlinarith
  · have hdh := (hh.differentiable one_ne_zero
      (liftPt k q (t, Function.update x j s))).hasFDerivAt
    exact (hdh.comp_hasDerivAt s (hasDerivAt_liftPt_space k j q t x s)).mul_const _

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceLift

end
