/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.HeatKernelDuhamel.ClassicalGradientLipschitz

/-!
# Lipschitz glue and interpolation

* `exists_lipschitz_box`: a `C¹` map `H` is Lipschitz on the box `‖v‖ ≤ M`;
* `system_wy_lipschitz`: for bounded classical solutions of systems with `H ∈ C¹`, each `∂_y w_i` is
  uniformly Lipschitz in space;
* `abs_deriv_le_of_small`: if `|f| ≤ ε` and `f'` is `K`-Lipschitz, then `|f'| ≤ 2ε/δ + Kδ` for
  every `δ > 0` (mean value theorem). This turns sup bounds on time differences into time
  moduli for derivatives.
-/

public section

namespace ReactionDiffusionLib.Heat

open Set MeasureTheory Real Filter Topology Function

theorem exists_lipschitz_box {ι : Type*} [Fintype ι] {H : (ι → ℝ) → (ι → ℝ)}
    (hH : ContDiff ℝ 1 H) (M : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u v : ι → ℝ, ‖u‖ ≤ M → ‖v‖ ≤ M → ‖H u - H v‖ ≤ K * ‖u - v‖ := by
  obtain ⟨K, hK⟩ := (hH.contDiffOn (s := Metric.closedBall (0 : ι → ℝ) M)).exists_lipschitzOnWith
    one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
  refine ⟨K, K.2, fun u v hu hv => ?_⟩
  have := hK.dist_le_mul u (by rwa [mem_closedBall_zero_iff]) v (by rwa [mem_closedBall_zero_iff])
  rwa [dist_eq_norm, dist_eq_norm] at this

/-- **Interpolation**: `|f'(y)| ≤ 2ε/δ + Kδ`. -/
theorem abs_deriv_le_of_small {f f' : ℝ → ℝ} {ε K δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ y, HasDerivAt f (f' y) y) (hε : ∀ y, |f y| ≤ ε)
    (hK : ∀ y₁ y₂, |f' y₁ - f' y₂| ≤ K * |y₁ - y₂|) (y : ℝ) :
    |f' y| ≤ 2 * ε / δ + K * δ := by
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : y < y + δ)
    ((continuous_iff_continuousAt.2 fun x => (hf x).continuousAt).continuousOn)
    fun x _ => hf x
  rw [show y + δ - y = δ by ring] at hslope
  have h1 : |f' ξ| ≤ 2 * ε / δ := by
    rw [hslope, abs_div, abs_of_pos hδ, div_le_div_iff_of_pos_right hδ]
    have := abs_sub (f (y + δ)) (f y)
    linarith [hε (y + δ), hε y]
  have h2 : |f' y - f' ξ| ≤ K * δ := by
    refine (hK y ξ).trans ?_
    have hK0 : 0 ≤ K := by
      have := (abs_nonneg _).trans (hK 1 0); norm_num at this; exact this
    have : |y - ξ| ≤ δ := by rw [abs_sub_comm, abs_of_pos (by linarith [hξ.1])]; linarith [hξ.2]
    exact mul_le_mul_of_nonneg_left this hK0
  have := abs_sub_abs_le_abs_sub (f' y) (f' ξ)
  linarith

/-- **Componentwise Lipschitz bound for `∂_y w`** (`H ∈ C¹`). -/
theorem system_wy_lipschitz {ι : Type*} [Fintype ι] {c : ℝ} {d : ι → ℝ}
    {H : (ι → ℝ) → (ι → ℝ)} {w : ℝ × ℝ → ι → ℝ} (hd : ∀ i, 0 < d i) (hH : ContDiff ℝ 1 H)
    (hcl : ∀ i, IsClassicalC12 (fun p => w p i))
    (heq : ∀ t y i, deriv (fun s => w (s, y) i) t =
      d i * deriv (deriv (fun z => w (t, z) i)) y + c * deriv (fun z => w (t, z) i) y +
        H (w (t, y)) i)
    (hbdd : ∃ M : ℝ, ∀ p i, |w p i| ≤ M) :
    ∃ M F K Ls : ℝ, 0 ≤ M ∧ 0 ≤ F ∧ 0 ≤ K ∧ 0 ≤ Ls ∧ ∀ i,
      (∀ t z₁ z₂, |w (t, z₁) i - w (t, z₂) i| ≤ Ls * |z₁ - z₂|) ∧
      (∀ τ x y, |H (w (τ, x)) i - H (w (τ, y)) i| ≤ K * Ls * |x - y|) ∧
      ∀ t z₁ z₂, |deriv (fun z => w (t, z) i) z₁ - deriv (fun z => w (t, z) i) z₂| ≤
        ((M + 2 * F) / √(π * d i) + 2 * (K * Ls)) / √(π * d i) * |z₁ - z₂| := by
  obtain ⟨M, F, hM0, hF0, hall⟩ := system_component_estimates hd hH.continuous hcl heq hbdd
  obtain ⟨K, hK0, hK⟩ := exists_lipschitz_box hH M
  set Ls := ∑ j, (M + 2 * F) / √(π * d j)
  have hLj : ∀ j, (M + 2 * F) / √(π * d j) ≤ Ls := fun j =>
    Finset.single_le_sum (f := fun j => (M + 2 * F) / √(π * d j))
      (fun j _ => by have := hd j; positivity) (Finset.mem_univ j)
  have hLs : 0 ≤ Ls := Finset.sum_nonneg fun j _ => by have := hd j; positivity
  have hwl : ∀ i t z₁ z₂, |w (t, z₁) i - w (t, z₂) i| ≤ Ls * |z₁ - z₂| := fun i t z₁ z₂ =>
    ((hall i).2.2.2.1 t z₁ z₂).trans (mul_le_mul_of_nonneg_right (hLj i) (abs_nonneg _))
  have hnorm : ∀ p, ‖w p‖ ≤ M := fun p => by
    rw [pi_norm_le_iff_of_nonneg hM0]; intro j; rw [Real.norm_eq_abs]; exact (hall j).1 p
  have hgl : ∀ i τ x y, |H (w (τ, x)) i - H (w (τ, y)) i| ≤ K * Ls * |x - y| := by
    intro i τ x y
    have h1 : ‖w (τ, x) - w (τ, y)‖ ≤ Ls * |x - y| := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro j; rw [Pi.sub_apply, Real.norm_eq_abs]; exact hwl j τ x y
    have h2 := hK _ _ (hnorm (τ, x)) (hnorm (τ, y))
    have h3 : |H (w (τ, x)) i - H (w (τ, y)) i| ≤ ‖H (w (τ, x)) - H (w (τ, y))‖ := by
      have := norm_le_pi_norm (H (w (τ, x)) - H (w (τ, y))) i
      rwa [Pi.sub_apply, Real.norm_eq_abs] at this
    calc _ ≤ _ := h3
      _ ≤ K * ‖w (τ, x) - w (τ, y)‖ := h2
      _ ≤ K * (Ls * |x - y|) := mul_le_mul_of_nonneg_left h1 hK0
      _ = K * Ls * |x - y| := by ring
  refine ⟨M, F, K, Ls, hM0, hF0, hK0, hLs, fun i => ⟨hwl i, hgl i, fun t z₁ z₂ => ?_⟩⟩
  obtain ⟨c0, ct, cx, cxx, ht, hx, hxx⟩ := IsClassicalC12.continuous_curried (hcl i)
  have hwc : Continuous w := continuous_pi fun i => (hcl i).1
  have cg : Continuous (uncurry fun τ x => H (w (τ, x)) i) :=
    (continuous_apply i).comp (hH.continuous.comp hwc)
  exact classical_wx_lipschitz (hd i) c0 ct cx cxx cg ht hx hxx (fun τ x => (hall i).1 _)
    (fun τ x => (hall i).2.1 _) (fun τ x => heq τ x i) (fun τ x y => hgl i τ x y) t z₁ z₂

/-- **Time modulus of `w_x`** (scalar form): for every `δ > 0`,
`|w_x(t₂, y) − w_x(t₁, y)| ≤ 2ε/δ + 2L₁δ`, where `ε` is the time modulus of `w` and `L₁` the
Lipschitz constant of `w_x`. -/
theorem classical_wx_timeModulus {D c M F Lg : ℝ} (hD : 0 < D) {w wt wx wxx g : ℝ → ℝ → ℝ}
    (cw : Continuous (uncurry w)) (cwt : Continuous (uncurry wt))
    (cwx : Continuous (uncurry wx)) (cwxx : Continuous (uncurry wxx))
    (cg : Continuous (uncurry g))
    (hwt : ∀ τ x, HasDerivAt (fun τ => w τ x) (wt τ x) τ)
    (hwx : ∀ τ x, HasDerivAt (w τ) (wx τ x) x) (hwxx : ∀ τ x, HasDerivAt (wx τ) (wxx τ x) x)
    (hM : ∀ τ x, |w τ x| ≤ M) (hF : ∀ τ x, |g τ x| ≤ F)
    (heq : ∀ τ x, wt τ x = D * wxx τ x + c * wx τ x + g τ x)
    (hgL : ∀ τ x y, |g τ x - g τ y| ≤ Lg * |x - y|) {t₁ t₂ δ : ℝ} (h12 : t₁ < t₂)
    (hδ : 0 < δ) (y : ℝ) :
    |wx t₂ y - wx t₁ y| ≤
      2 * ((M + 2 * F) / √(π * D) * (|c| * (t₂ - t₁) +
        2 * (D * (t₂ - t₁)) / √(π * (D * (t₂ - t₁)))) + F * (t₂ - t₁)) / δ +
      2 * (((M + 2 * F) / √(π * D) + 2 * Lg) / √(π * D)) * δ := by
  set L₁ := ((M + 2 * F) / √(π * D) + 2 * Lg) / √(π * D)
  refine abs_deriv_le_of_small (f := fun z => w t₂ z - w t₁ z) hδ
    (fun z => (hwx t₂ z).sub (hwx t₁ z))
    (fun z => classical_time_modulus hD cw cwt cwx cwxx cg hwt hwx hwxx hM hF heq h12 z)
    (fun z₁ z₂ => ?_) y
  have a := classical_wx_lipschitz hD cw cwt cwx cwxx cg hwt hwx hwxx hM hF heq hgL t₂ z₁ z₂
  have b := classical_wx_lipschitz hD cw cwt cwx cwxx cg hwt hwx hwxx hM hF heq hgL t₁ z₁ z₂
  calc |wx t₂ z₁ - wx t₁ z₁ - (wx t₂ z₂ - wx t₁ z₂)|
      = |(wx t₂ z₁ - wx t₂ z₂) - (wx t₁ z₁ - wx t₁ z₂)| := by ring_nf
    _ ≤ |wx t₂ z₁ - wx t₂ z₂| + |wx t₁ z₁ - wx t₁ z₂| := abs_sub _ _
    _ ≤ L₁ * |z₁ - z₂| + L₁ * |z₁ - z₂| := add_le_add a b
    _ = 2 * L₁ * |z₁ - z₂| := by ring

end ReactionDiffusionLib.Heat
