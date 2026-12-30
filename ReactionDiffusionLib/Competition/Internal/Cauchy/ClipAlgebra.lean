/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.PicardClippedDuhamel
public import ReactionDiffusionLib.Competition.Internal.Cauchy.KernelHelpers

/-!
# Algebra of the clipped nonlinearity and a cut-off Duhamel bound

* `exClip_of_nonpos`, `exClip_of_ge`, `exClip_le_self`: values of the clip `clipTo R`;
* `ex_upper_alg`, `ex_lower_alg`: the inequalities for the clipped source `c(u)(γ − c(u))` used in
  the comparison with the constants `0` and `R`;
* `ex_duh_cut_abs_le`: a Duhamel term whose source vanishes after time `T` is bounded by `B T`;
* `ex_conv_const`, `ex_duh_zero`.
-/

public section

open ReactionDiffusionLib.Cauchy ReactionDiffusionLib.Heat

namespace ReactionDiffusionLib.Competition.Internal.Cauchy

open Set Filter Topology MeasureTheory

/-! ## Algebra of the clipped nonlinearity -/

lemma exClip_of_nonpos {R u : ℝ} (hu : u ≤ 0) : clipTo R u = 0 := by
  unfold clipTo; exact max_eq_left ((min_le_left _ _).trans hu)

lemma exClip_of_ge {R u : ℝ} (hR : 0 ≤ R) (hu : R ≤ u) : clipTo R u = R := by
  unfold clipTo; rw [min_eq_right hu, max_eq_right hR]

lemma exClip_le_self {R u : ℝ} (hu : 0 ≤ u) : clipTo R u ≤ u :=
  max_le hu (min_le_left _ _)

/-- The source `f(u) + L u` lies below `L R` up to `L (u − R)₊` when `γ ≤ R ≤ L`. -/
lemma ex_upper_alg {R L γ u : ℝ} (hR : 0 ≤ R) (hγ : γ ≤ R) (hL : R ≤ L) :
    clipTo R u * (γ - clipTo R u) + L * u - L * R ≤ L * max (u - R) 0 := by
  have hL0 : 0 ≤ L := hR.trans hL
  have hm := mul_nonneg hL0 (le_max_right (u - R) 0)
  rcases le_or_gt u 0 with h0 | h0
  · rw [exClip_of_nonpos h0]
    nlinarith [mul_nonneg hL0 (show 0 ≤ R - u by linarith)]
  rcases le_or_gt u R with h1 | h1
  · rw [exClip_of_mem h0.le h1]
    nlinarith [mul_le_mul_of_nonneg_left hγ h0.le,
      mul_nonneg (show 0 ≤ L - u by linarith) (show 0 ≤ R - u by linarith)]
  · rw [exClip_of_ge hR h1.le, max_eq_left (by linarith)]
    nlinarith [mul_nonneg hR (show 0 ≤ R - γ by linarith)]

/-- The source `f(u) + L u` is nonnegative up to `L (−u)₊` when `−M ≤ γ`, `M + R ≤ L`. -/
lemma ex_lower_alg {R L M γ u : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M) (hγ : -M ≤ γ) (hL : M + R ≤ L) :
    -(clipTo R u * (γ - clipTo R u) + L * u) ≤ L * max (-u) 0 := by
  have hL0 : 0 ≤ L := by linarith
  have hm := mul_nonneg hL0 (le_max_right (-u) 0)
  rcases le_or_gt u 0 with h0 | h0
  · rw [exClip_of_nonpos h0]
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left (-u) 0) hL0]
  · have hc0 := exClip_nonneg R u
    have hc1 := exClip_le hR u
    have hcu := exClip_le_self (R := R) h0.le
    nlinarith [mul_le_mul_of_nonneg_left (show -M - R ≤ γ - clipTo R u by linarith) hc0,
      mul_le_mul_of_nonneg_left hcu (show 0 ≤ M + R by linarith),
      mul_le_mul_of_nonneg_right hL h0.le]

/-! ## A source cut off after time `T` -/

lemma ex_duh_cut_abs_le {F : ℝ × ℝ → ℝ} (hF : Measurable F) {B T : ℝ} (hT : 0 ≤ T)
    (hFB : ∀ q, |F q| ≤ B) (hF0 : ∀ τ z, T < τ → F (τ, z) = 0) (t x : ℝ) :
    |duhamelTerm F t x| ≤ B * T := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hFB 0)
  rcases le_or_gt t 0 with ht | ht
  · rw [ex_duh_of_nonpos ht, abs_zero]; positivity
  rcases le_or_gt t T with htT | htT
  · exact (abs_duhamelTerm_le hFB ht.le x).trans (mul_le_mul_of_nonneg_left htT hB)
  · unfold duhamelTerm
    rw [← intervalIntegral.integral_add_adjacent_intervals (ex_param_ii hF hFB t x 0 T)
      (ex_param_ii hF hFB t x T t)]
    have hz : ∫ τ in T..t, ∫ z, ReactionDiffusionLib.heatKernel (t - τ) (x - z) * F (τ, z) = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ)) ?_,
        intervalIntegral.integral_zero]
      refine Eventually.of_forall fun τ hτ => ?_
      rw [uIoc_of_le htT.le] at hτ
      simp [hF0 τ _ hτ.1]
    rw [hz, add_zero, ← Real.norm_eq_abs]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T) (C := B)
      (f := fun τ => ∫ z, ReactionDiffusionLib.heatKernel (t - τ) (x - z) * F (τ, z))
      (fun τ _ => by rw [Real.norm_eq_abs]; exact dh_conv_abs_le _ _ fun z => hFB _)
    rwa [sub_zero, abs_of_nonneg hT] at this

lemma ex_conv_const {t : ℝ} (ht : 0 < t) (c x : ℝ) : heatConv t (fun _ => c) x = c := by
  unfold heatConv; rw [integral_mul_const, integral_heatKernel_sub ht, one_mul]

lemma ex_duh_zero (t x : ℝ) : duhamelTerm (fun _ => 0) t x = 0 := by
  unfold duhamelTerm; simp

end ReactionDiffusionLib.Competition.Internal.Cauchy

end
