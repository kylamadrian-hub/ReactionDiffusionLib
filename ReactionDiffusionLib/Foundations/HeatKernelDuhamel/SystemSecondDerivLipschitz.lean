/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.HeatKernelDuhamel.ClassicalSecondDerivLipschitz
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# `C²` glue for the reaction term

For `H ∈ C²` and a bounded classical solution of `w_t = d_i w_yy + c w_y + H(w)_i`:

* `hasDerivAt_reaction_comp`: `y ↦ H(w(τ, y))_i` has derivative `(DH(w) · w_y)_i`;
* `system_wyy_lipschitz`: each `∂_y² w_i` is uniformly Lipschitz in space, with a constant
  depending only on `d`, `c`, `H` and `sup |w|`.
-/

public section

namespace ReactionDiffusionLib.Heat

open Set MeasureTheory Real Filter Topology Function

theorem hasDerivAt_reaction_comp {ι : Type*} [Fintype ι] {H : (ι → ℝ) → (ι → ℝ)}
    (hH : ContDiff ℝ 2 H)
    {w : ℝ × ℝ → ι → ℝ} (hcl : ∀ i, IsClassicalC12 (fun p => w p i)) (τ x : ℝ) (i : ι) :
    HasDerivAt (fun z => H (w (τ, z)) i)
      ((fderiv ℝ H (w (τ, x)) (fun j => deriv (fun z => w (τ, z) j) x)) i) x := by
  have hW : HasDerivAt (fun z => w (τ, z)) (fun j => deriv (fun z => w (τ, z) j) x) x :=
    hasDerivAt_pi.2 fun j => ((hcl j).2.2.1 τ x).hasDerivAt
  have hH' : HasFDerivAt H (fderiv ℝ H (w (τ, x))) (w (τ, x)) :=
    ((hH.differentiable (by norm_num)) _).hasFDerivAt
  exact hasDerivAt_pi.1 (hH'.comp_hasDerivAt x hW) i

/-- **System data**: uniform bounds and Lipschitz constants for the reaction term and its space
derivative, componentwise (`H ∈ C²`). -/
theorem system_bounds_lipschitz {ι : Type*} [Fintype ι] {c : ℝ} {d : ι → ℝ}
    {H : (ι → ℝ) → (ι → ℝ)} {w : ℝ × ℝ → ι → ℝ} (hd : ∀ i, 0 < d i) (hH : ContDiff ℝ 2 H)
    (hcl : ∀ i, IsClassicalC12 (fun p => w p i))
    (heq : ∀ t y i, deriv (fun s => w (s, y) i) t =
      d i * deriv (deriv (fun z => w (t, z) i)) y + c * deriv (fun z => w (t, z) i) y +
        H (w (t, y)) i)
    (hbdd : ∃ M : ℝ, ∀ p i, |w p i| ≤ M) :
    ∃ M F Lg Lgx : ℝ, 0 ≤ M ∧ 0 ≤ F ∧ ∀ i, (∀ p, |w p i| ≤ M) ∧ (∀ p, |H (w p) i| ≤ F) ∧
      (∀ τ x y, |H (w (τ, x)) i - H (w (τ, y)) i| ≤ Lg * |x - y|) ∧
      (∀ τ x y, |(fderiv ℝ H (w (τ, x)) (fun j => deriv (fun z => w (τ, z) j) x)) i -
        (fderiv ℝ H (w (τ, y)) (fun j => deriv (fun z => w (τ, z) j) y)) i| ≤
          Lgx * |x - y|) := by
  have hH1 : ContDiff ℝ 1 H := hH.of_le (by norm_num)
  obtain ⟨M, F, hM0, hF0, hall⟩ := system_component_estimates hd hH1.continuous hcl heq hbdd
  obtain ⟨K, hK0, hK⟩ := exists_lipschitz_box hH1 M
  have hDH : ContDiff ℝ 1 (fderiv ℝ H) := hH.fderiv_right (m := 1) (by norm_num)
  obtain ⟨K', hK'⟩ := (hDH.contDiffOn (s := Metric.closedBall (0 : ι → ℝ) M)).exists_lipschitzOnWith
    one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
  obtain ⟨B', hB'⟩ := (isCompact_closedBall (0 : ι → ℝ) M).exists_bound_of_continuousOn
    hDH.continuous.continuousOn
  have hB'0 : 0 ≤ B' := (norm_nonneg _).trans (hB' 0 (Metric.mem_closedBall_self hM0))
  set Ls := ∑ j, (M + 2 * F) / √(π * d j)
  set L1s := ∑ j, ((M + 2 * F) / √(π * d j) + 2 * (K * Ls)) / √(π * d j)
  have hLj : ∀ j, (M + 2 * F) / √(π * d j) ≤ Ls := fun j =>
    Finset.single_le_sum (f := fun j => (M + 2 * F) / √(π * d j))
      (fun j _ => by have := hd j; positivity) (Finset.mem_univ j)
  have hLs : 0 ≤ Ls := Finset.sum_nonneg fun j _ => by have := hd j; positivity
  have hL1j : ∀ j, ((M + 2 * F) / √(π * d j) + 2 * (K * Ls)) / √(π * d j) ≤ L1s := fun j =>
    Finset.single_le_sum (f := fun j => ((M + 2 * F) / √(π * d j) + 2 * (K * Ls)) / √(π * d j))
      (fun j _ => by have := hd j; positivity) (Finset.mem_univ j)
  have hL1s : 0 ≤ L1s := Finset.sum_nonneg fun j _ => by have := hd j; positivity
  have hwc : Continuous w := continuous_pi fun i => (hcl i).1
  have hnorm : ∀ p, ‖w p‖ ≤ M := fun p => by
    rw [pi_norm_le_iff_of_nonneg hM0]; intro j; rw [Real.norm_eq_abs]; exact (hall j).1 p
  have hmem : ∀ p, w p ∈ Metric.closedBall (0 : ι → ℝ) M := fun p => by
    rw [mem_closedBall_zero_iff]; exact hnorm p
  have hwl : ∀ j t z₁ z₂, |w (t, z₁) j - w (t, z₂) j| ≤ Ls * |z₁ - z₂| := fun j t z₁ z₂ =>
    ((hall j).2.2.2.1 t z₁ z₂).trans (mul_le_mul_of_nonneg_right (hLj j) (abs_nonneg _))
  have hwv : ∀ τ x y, ‖w (τ, x) - w (τ, y)‖ ≤ Ls * |x - y| := fun τ x y => by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro j; rw [Pi.sub_apply, Real.norm_eq_abs]; exact hwl j τ x y
  have hgl : ∀ j τ x y, |H (w (τ, x)) j - H (w (τ, y)) j| ≤ K * Ls * |x - y| := by
    intro j τ x y
    have h3 : |H (w (τ, x)) j - H (w (τ, y)) j| ≤ ‖H (w (τ, x)) - H (w (τ, y))‖ := by
      have := norm_le_pi_norm (H (w (τ, x)) - H (w (τ, y))) j
      rwa [Pi.sub_apply, Real.norm_eq_abs] at this
    calc _ ≤ _ := h3
      _ ≤ K * ‖w (τ, x) - w (τ, y)‖ := hK _ _ (hnorm _) (hnorm _)
      _ ≤ K * (Ls * |x - y|) := mul_le_mul_of_nonneg_left (hwv τ x y) hK0
      _ = K * Ls * |x - y| := by ring
  -- per-component classical data
  have hdat := fun j => IsClassicalC12.continuous_curried (hcl j)
  have cgj : ∀ j, Continuous (uncurry fun τ x => H (w (τ, x)) j) := fun j =>
    (continuous_apply j).comp (hH1.continuous.comp hwc)
  have hwyb : ∀ j τ x, |deriv (fun z => w (τ, z) j) x| ≤ Ls := by
    intro j τ x
    obtain ⟨c0, ct, cx, cxx, ht, hx, hxx⟩ := hdat j
    exact (classical_wx_bound (hd j) c0 ct cx cxx (cgj j) ht hx hxx (fun τ x => (hall j).1 _)
      (fun τ x => (hall j).2.1 _) (fun τ x => heq τ x j) τ x).trans (hLj j)
  have hwyl : ∀ j τ x y, |deriv (fun z => w (τ, z) j) x - deriv (fun z => w (τ, z) j) y| ≤
      L1s * |x - y| := by
    intro j τ x y
    obtain ⟨c0, ct, cx, cxx, ht, hx, hxx⟩ := hdat j
    exact (classical_wx_lipschitz (hd j) c0 ct cx cxx (cgj j) ht hx hxx
      (fun τ x => (hall j).1 _) (fun τ x => (hall j).2.1 _) (fun τ x => heq τ x j)
      (fun τ x y => hgl j τ x y) τ x y).trans (mul_le_mul_of_nonneg_right (hL1j j)
        (abs_nonneg _))
  set wy : ℝ × ℝ → ι → ℝ := fun p j => deriv (fun z => w (p.1, z) j) p.2
  have hwyn : ∀ τ x, ‖wy (τ, x)‖ ≤ Ls := fun τ x => by
    rw [pi_norm_le_iff_of_nonneg hLs]; intro j; rw [Real.norm_eq_abs]; exact hwyb j τ x
  have hwyv : ∀ τ x y, ‖wy (τ, x) - wy (τ, y)‖ ≤ L1s * |x - y| := fun τ x y => by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro j; rw [Pi.sub_apply, Real.norm_eq_abs]; exact hwyl j τ x y
  -- `g_x` is Lipschitz
  set Lgx := (K' : ℝ) * Ls * Ls + B' * L1s
  have hgxl : ∀ i τ x y, |(fderiv ℝ H (w (τ, x)) (wy (τ, x))) i -
      (fderiv ℝ H (w (τ, y)) (wy (τ, y))) i| ≤ Lgx * |x - y| := by
    intro i τ x y
    have h3 : |(fderiv ℝ H (w (τ, x)) (wy (τ, x))) i - (fderiv ℝ H (w (τ, y)) (wy (τ, y))) i| ≤
        ‖fderiv ℝ H (w (τ, x)) (wy (τ, x)) - fderiv ℝ H (w (τ, y)) (wy (τ, y))‖ := by
      have := norm_le_pi_norm
        (fderiv ℝ H (w (τ, x)) (wy (τ, x)) - fderiv ℝ H (w (τ, y)) (wy (τ, y))) i
      rwa [Pi.sub_apply, Real.norm_eq_abs] at this
    have e : fderiv ℝ H (w (τ, x)) (wy (τ, x)) - fderiv ℝ H (w (τ, y)) (wy (τ, y)) =
        (fderiv ℝ H (w (τ, x)) - fderiv ℝ H (w (τ, y))) (wy (τ, x)) +
          fderiv ℝ H (w (τ, y)) (wy (τ, x) - wy (τ, y)) := by
      simp only [sub_apply, map_sub]; abel
    have hd1 : ‖fderiv ℝ H (w (τ, x)) - fderiv ℝ H (w (τ, y))‖ ≤ K' * (Ls * |x - y|) := by
      have := hK'.dist_le_mul _ (hmem (τ, x)) _ (hmem (τ, y))
      rw [dist_eq_norm, dist_eq_norm] at this
      exact this.trans (mul_le_mul_of_nonneg_left (hwv τ x y) K'.2)
    have hd2 := hB' _ (hmem (τ, y))
    calc _ ≤ _ := h3
      _ = ‖(fderiv ℝ H (w (τ, x)) - fderiv ℝ H (w (τ, y))) (wy (τ, x)) +
          fderiv ℝ H (w (τ, y)) (wy (τ, x) - wy (τ, y))‖ := by rw [e]
      _ ≤ ‖fderiv ℝ H (w (τ, x)) - fderiv ℝ H (w (τ, y))‖ * ‖wy (τ, x)‖ +
          ‖fderiv ℝ H (w (τ, y))‖ * ‖wy (τ, x) - wy (τ, y)‖ :=
          (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _)
            (ContinuousLinearMap.le_opNorm _ _))
      _ ≤ K' * (Ls * |x - y|) * Ls + B' * (L1s * |x - y|) := by
          gcongr
          · exact hwyn τ x
          · exact hwyv τ x y
      _ = Lgx * |x - y| := by simp only [Lgx]; ring
  exact ⟨M, F, K * Ls, Lgx, hM0, hF0, fun i => ⟨(hall i).1, (hall i).2.1,
    fun τ x y => hgl i τ x y, fun τ x y => hgxl i τ x y⟩⟩

/-- **Componentwise Lipschitz bound for `∂_y² w`** (`H ∈ C²`). -/
theorem system_wyy_lipschitz {ι : Type*} [Fintype ι] {c : ℝ} {d : ι → ℝ}
    {H : (ι → ℝ) → (ι → ℝ)} {w : ℝ × ℝ → ι → ℝ} (hd : ∀ i, 0 < d i) (hH : ContDiff ℝ 2 H)
    (hcl : ∀ i, IsClassicalC12 (fun p => w p i))
    (heq : ∀ t y i, deriv (fun s => w (s, y) i) t =
      d i * deriv (deriv (fun z => w (t, z) i)) y + c * deriv (fun z => w (t, z) i) y +
        H (w (t, y)) i)
    (hbdd : ∃ M : ℝ, ∀ p i, |w p i| ≤ M) :
    ∃ K₂ : ι → ℝ, ∀ i t z₁ z₂,
      |deriv (deriv (fun z => w (t, z) i)) z₁ - deriv (deriv (fun z => w (t, z) i)) z₂| ≤
        K₂ i * |z₁ - z₂| := by
  obtain ⟨M, F, Lg, Lgx, -, -, hall⟩ := system_bounds_lipschitz hd hH hcl heq hbdd
  have hwc : Continuous w := continuous_pi fun i => (hcl i).1
  refine ⟨fun i => ((((M + 2 * F) / √(π * d i) + 2 * Lg) / √(π * d i) + 2 * Lgx) /
    √(π * d i)), fun i t z₁ z₂ => ?_⟩
  obtain ⟨c0, ct, cx, cxx, ht, hx, hxx⟩ := IsClassicalC12.continuous_curried (hcl i)
  obtain ⟨hM, hF, hgl, hgxl⟩ := hall i
  have cg : Continuous (uncurry fun τ x => H (w (τ, x)) i) :=
    (continuous_apply i).comp (hH.continuous.comp hwc)
  exact classical_wxx_lipschitz (hd i) c0 ct cx cxx cg ht hx hxx (fun τ x => hM _)
    (fun τ x => hF _) (fun τ x => heq τ x i) hgl
    (gx := fun τ x => (fderiv ℝ H (w (τ, x)) (fun j => deriv (fun z => w (τ, z) j) x)) i)
    (fun τ x => hasDerivAt_reaction_comp hH hcl τ x i) hgxl t z₁ z₂

end ReactionDiffusionLib.Heat
