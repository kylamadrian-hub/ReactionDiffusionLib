/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.Internal.Regularity.React
public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.ShiftSolutionContinuity
public import ReactionDiffusionLib.Competition.Internal.IsLVMild

/-!
# From `IsLVMild` to mild solutions

For `(u, v)` in the class `IsLVMild d r a b u₀ v₀ u v` with bounded measurable
data:

* `lv_mild_u`: `u` is a mild solution `st_Mild u (lvSrc 1 (−1) (−a) u v) 0 B N` of
  `u_t − u_xx = u(1 − u − av)` on every `(0, B)`;
* `lv_mild_v`: for `d > 0`, `ṽ = lvScale √d v`, `ṽ(t, y) = v(t, √d y)`, is a mild solution of
  `ṽ_t − ṽ_yy = rṽ(1 − bũ − ṽ)`, `ũ = lvScale √d u`, by the change of variables
  `∫ G(ds, √d y − z) φ(z) dz = ∫ G(s, y − z) φ(√d z) dz` (`lv_conv_scale`).

Continuity on `t > 0` comes from `duh_continuousOn`, the restarted formula from `dh_restart_at`.
-/

public section

open ReactionDiffusionLib.Cauchy

namespace ReactionDiffusionLib.Competition.Internal.Regularity

open Set Filter Topology MeasureTheory ReactionDiffusionLib.Competition.Internal.Cauchy Real

/-- `w` rescaled in space: `(t, y) ↦ w(t, c y)`. -/
@[expose] def lvScale (c : ℝ) (w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := w (p.1, c * p.2)

theorem measurable_lvScale {c : ℝ} {w : ℝ × ℝ → ℝ} (hw : Measurable w) :
    Measurable (lvScale c w) :=
  hw.comp (measurable_fst.prodMk (measurable_const.mul measurable_snd))

/-- `G(ds, √d w) = G(s, w)/√d`. -/
theorem heatKernel_scale {d : ℝ} (hd : 0 < d) (s w : ℝ) :
    ReactionDiffusionLib.heatKernel (d * s) (√d * w) = ReactionDiffusionLib.heatKernel s w / √d :=
        by
  unfold ReactionDiffusionLib.heatKernel
  have hsd : √d ^ 2 = d := Real.sq_sqrt hd.le
  have e1 : -((√d * w) ^ 2) / (4 * (d * s)) = -(w ^ 2) / (4 * s) := by
    rw [mul_pow, hsd, show 4 * (d * s) = d * (4 * s) by ring,
      show -(d * w ^ 2) = d * (-(w ^ 2)) by ring]
    exact mul_div_mul_left _ _ hd.ne'
  rw [e1, show 4 * π * (d * s) = d * (4 * π * s) by ring, Real.sqrt_mul hd.le, div_div,
    mul_comm (√d)]

/-- **Change of variables** `z = √d z'` in a heat convolution. -/
theorem lv_conv_scale {d : ℝ} (hd : 0 < d) (s y : ℝ) (φ : ℝ → ℝ) :
    ∫ z, ReactionDiffusionLib.heatKernel (d * s) (√d * y - z) * φ z = ∫ z,
        ReactionDiffusionLib.heatKernel s (y - z) * φ (√d * z) := by
  have hsd : 0 < √d := Real.sqrt_pos.2 hd
  have h := Measure.integral_comp_mul_left (fun z => ReactionDiffusionLib.heatKernel (d * s) (√d *
      y - z) * φ z) (√d)
  have e : (fun z => ReactionDiffusionLib.heatKernel (d * s) (√d * y - √d * z) * φ (√d * z)) =
      fun z => ReactionDiffusionLib.heatKernel s (y - z) * φ (√d * z) / √d := by
    funext z; rw [← mul_sub, heatKernel_scale hd]; ring
  simp only [e, integral_div] at h
  rw [abs_of_pos (inv_pos.2 hsd), smul_eq_mul, div_eq_inv_mul] at h
  exact (mul_left_cancel₀ (inv_ne_zero hsd.ne') h).symm

/-- Bounds of a solution in the class `IsLVMild`. -/
theorem lv_bounds {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ × ℝ → ℝ}
    (hsol : IsLVMild d r a b u₀ v₀ u v) :
    ∃ M, 0 ≤ M ∧ (∀ t x, 0 < t → |u (t, x)| ≤ M) ∧ ∀ t x, 0 < t → |v (t, x)| ≤ M := by
  obtain ⟨-, -, hnn, ⟨M, hM⟩, -, -⟩ := hsol
  refine ⟨M, (hnn 1 0 one_pos).1.trans (hM 1 0 one_pos).1, fun t x ht => ?_, fun t x ht => ?_⟩
  · rw [abs_of_nonneg (hnn t x ht).1]; exact (hM t x ht).1
  · rw [abs_of_nonneg (hnn t x ht).2]; exact (hM t x ht).2

/-- A function in Duhamel form with bounded measurable data and source is a mild solution on
every `(0, B)`. -/
theorem lv_mild_of_duhamel {w F : ℝ × ℝ → ℝ} {w₀ : ℝ → ℝ} {N : ℝ} (hw₀ : Measurable w₀)
    (hw₀N : ∀ z, |w₀ z| ≤ N) (hF : Measurable F) (hFN : ∀ q, |F q| ≤ N)
    (hwN : ∀ t x, 0 < t → |w (t, x)| ≤ N)
    (hD : ∀ t x, 0 < t → w (t, x) = heatConv t w₀ x + duhamelTerm F t x) (B : ℝ) :
    IsWholeLineMild w F 0 B N where
  src_measurable := hF
  src_bound := hFN
  continuousOn := (duhamelForm_continuousOn hw₀ hw₀N hF hFN hD).mono
    (prod_mono Ioo_subset_Ioi_self Subset.rfl)
  bound t ht x := hwN t x ht.1
  restart t₁ T x h1 h2 _ := by
    rw [duhamel_restart_at hw₀ hw₀N hF hFN hD h1 h2 x]
    rfl

/-- **The first component is a mild solution.** -/
theorem lv_mild_u {d r a b K : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ × ℝ → ℝ}
    (hsol : IsLVMild d r a b u₀ v₀ u v) (hu₀m : Measurable u₀) (hu₀ : ∀ x, |u₀ x| ≤ K) :
    ∃ N, ∀ B, IsWholeLineMild u (lvSrc 1 (-1) (-a) u v) 0 B N := by
  obtain ⟨M, hM0, hu, hv⟩ := lv_bounds hsol
  obtain ⟨hum, hvm, -, -, hDu, -⟩ := hsol
  set N0 := M * (|(1 : ℝ)| + |(-1 : ℝ)| * M + |-a| * M)
  have hFM := abs_lvSrc_le (c₁ := 1) (c₂ := -1) (c₃ := -a) hM0 hu hv
  set N := max K (max M N0)
  have hD : ∀ t x, 0 < t → u (t, x) = heatConv t u₀ x + duhamelTerm (lvSrc 1 (-1) (-a) u v) t x :=
      by
    intro t x ht
    rw [hDu t x ht]
    unfold heatConv duhamelTerm
    congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ => ?_)
    rw [uIoc_of_le ht.le] at hτ
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [lvSrc_of_pos hτ.1]
    ring
  exact ⟨N, lv_mild_of_duhamel hu₀m (fun z => (hu₀ z).trans (le_max_left _ _))
    (measurable_lvSrc hum hvm)
    (fun q => (hFM q).trans ((le_max_right _ _).trans (le_max_right _ _)))
    (fun t x ht => (hu t x ht).trans ((le_max_left _ _).trans (le_max_right _ _))) hD⟩

/-- **The second component, rescaled in space, is a mild solution.** -/
theorem lv_mild_v {d r a b K : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ × ℝ → ℝ} (hd : 0 < d)
    (hsol : IsLVMild d r a b u₀ v₀ u v) (hv₀m : Measurable v₀) (hv₀ : ∀ x, |v₀ x| ≤ K) :
    ∃ N, ∀ B, IsWholeLineMild (lvScale √d v)
      (lvSrc r (-r) (-(r * b)) (lvScale √d v) (lvScale √d u)) 0 B N := by
  obtain ⟨M, hM0, hu, hv⟩ := lv_bounds hsol
  obtain ⟨hum, hvm, -, -, -, hDv⟩ := hsol
  have hu' : ∀ t x, 0 < t → |lvScale √d u (t, x)| ≤ M := fun t x ht => hu t _ ht
  have hv' : ∀ t x, 0 < t → |lvScale √d v (t, x)| ≤ M := fun t x ht => hv t _ ht
  set N0 := M * (|r| + |-r| * M + |-(r * b)| * M)
  have hFM := abs_lvSrc_le (c₁ := r) (c₂ := -r) (c₃ := -(r * b)) hM0 hv' hu'
  set N := max K (max M N0)
  have hD : ∀ t y, 0 < t → lvScale √d v (t, y) = heatConv t (fun z => v₀ (√d * z)) y +
      duhamelTerm (lvSrc r (-r) (-(r * b)) (lvScale √d v) (lvScale √d u)) t y := by
    intro t y ht
    simp only [lvScale]
    rw [hDv t _ ht, lv_conv_scale hd]
    unfold heatConv duhamelTerm
    congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ => ?_)
    rw [uIoc_of_le ht.le] at hτ
    rw [lv_conv_scale hd (t - τ) y (fun z => r * v (τ, z) * (1 - b * u (τ, z) - v (τ, z)))]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [lvSrc_of_pos hτ.1]
    simp only [lvScale]
    ring
  exact ⟨N, lv_mild_of_duhamel (hv₀m.comp (measurable_const.mul measurable_id))
    (fun z => (hv₀ _).trans (le_max_left _ _))
    (measurable_lvSrc (measurable_lvScale hvm) (measurable_lvScale hum))
    (fun q => (hFM q).trans ((le_max_right _ _).trans (le_max_right _ _)))
    (fun t x ht => (hv' t x ht).trans ((le_max_left _ _).trans (le_max_right _ _))) hD⟩

end ReactionDiffusionLib.Competition.Internal.Regularity
