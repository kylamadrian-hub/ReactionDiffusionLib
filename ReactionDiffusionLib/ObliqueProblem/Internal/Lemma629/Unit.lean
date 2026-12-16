/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Defs
public import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Statement
import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Scale
import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Shape
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Topology.MetricSpace.Holder

/-!
# Lemma 6.28 on half-balls of any radius

From the statement of GT Lemma 6.28 at the two fixed model domains `B₁(0) ∩ ℝⁿ₊` and
`B₁(2eₙ)` (with `diam` the diameter of the model domain), a dilation `x = ρ y + t` gives the
estimate on `G_ρ = B_ρ(x₀) ∩ ℝⁿ₊` (`x₀ₙ = 0` or `ρ ≤ x₀ₙ`) in the norms weighted by `ρ`, at
points of `G_{2ρ/3}`, with a constant depending only on `n, α, λ, Λ, bₙ/|b|`. The boundary
condition is `Du·b = φ` (`a = 0`).

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.Lemma629.unit_est`
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem.Lemma629

open Set Metric
open scoped NNReal

variable {m : ℕ}

/-- Rescaling a Hölder bound: if `ρ^{k+α} |A - B| ≤ M (ρ d)^α` then `ρ^k |A - B| ≤ M d^α`. -/
theorem rescale_holder {α : ℝ≥0} {ρ k M dd A B : ℝ} (hρ : 0 < ρ) (hdd : 0 ≤ dd)
    (h : ρ ^ (k + (α : ℝ)) * |A - B| ≤ M * (ρ * dd) ^ (α : ℝ)) :
    ρ ^ k * |A - B| ≤ M * dd ^ (α : ℝ) := by
  rw [Real.rpow_add hρ, Real.mul_rpow hρ.le hdd] at h
  have hα : 0 < ρ ^ (α : ℝ) := Real.rpow_pos_of_pos hρ _
  have : ρ ^ (α : ℝ) * (ρ ^ k * |A - B|) ≤ ρ ^ (α : ℝ) * (M * dd ^ (α : ℝ)) := by
    nlinarith
  exact le_of_mul_le_mul_left this hα

section Core

variable {α : ℝ≥0} {lam Lam θ C₀ : ℝ} {c : EuclideanSpace ℝ (Fin (m + 1))}
  {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {ρ : ℝ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
  {b : EuclideanSpace ℝ (Fin (m + 1))} {u f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
  {φ : EuclideanSpace ℝ (Fin m) → ℝ}
  {Du : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
  {M₀ Mφ Mf : ℝ}

/-- **Lemma 6.28 on `G_ρ`, one model domain.** -/
theorem unit_core (hα1 : α < 1) (hcn : 0 ≤ c (Fin.last m)) (hC₀ : 0 < C₀)
    (H : Inner628 m α lam Lam θ (diam (ball c 1 ∩ upper m)) C₀) (hρ : 0 < ρ)
    (hgeom : (c = 0 ∧ x₀ (Fin.last m) = 0) ∨
      (c = EuclideanSpace.single (Fin.last m) 2 ∧ ρ ≤ x₀ (Fin.last m)))
    (hb : 0 < b (Fin.last m)) (hθ : b (Fin.last m) / ‖b‖ = θ)
    (hA : ∀ ξ : EuclideanSpace ℝ (Fin (m + 1)),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A i j * ξ i * ξ j ∧ ∑ i, ∑ j, A i j * ξ i * ξ j ≤ Lam * ‖ξ‖ ^ 2)
    (hu : ContDiffOn ℝ 2 u (ball x₀ ρ ∩ upper m))
    (hcu : ContinuousOn u
      (ball x₀ ρ ∩ upper m ∪ Lemma627.flatEmbed m '' (Lemma627.flatEmbed m ⁻¹' ball x₀ ρ)))
    (hcDu : ContinuousOn Du
      (ball x₀ ρ ∩ upper m ∪ Lemma627.flatEmbed m '' (Lemma627.flatEmbed m ⁻¹' ball x₀ ρ)))
    (hDu : EqOn Du (fderiv ℝ u) (ball x₀ ρ ∩ upper m))
    (heq : ∀ x ∈ ball x₀ ρ ∩ upper m, ∑ i, ∑ j, A i j * d2 u x i j = f x)
    (hφ : ContDiffOn ℝ 1 φ (Lemma627.flatEmbed m ⁻¹' ball x₀ ρ))
    (hbc : ∀ x' ∈ Lemma627.flatEmbed m ⁻¹' ball x₀ ρ, Du (Lemma627.flatEmbed m x') b = φ x')
    (hM₀ : 0 ≤ M₀) (hMφ : 0 ≤ Mφ) (hMf : 0 ≤ Mf)
    (hu0 : ∀ x ∈ ball x₀ ρ ∩ upper m, |u x| ≤ M₀)
    (hφ0 : ∀ x' ∈ Lemma627.flatEmbed m ⁻¹' ball x₀ ρ, ρ * |φ x'| ≤ Mφ)
    (hφ1 : ∀ j, (∀ x' ∈ Lemma627.flatEmbed m ⁻¹' ball x₀ ρ,
        ρ ^ 2 * |fderiv ℝ φ x' (EuclideanSpace.single j 1)| ≤ Mφ) ∧
      ∀ x' ∈ Lemma627.flatEmbed m ⁻¹' ball x₀ ρ, ∀ y' ∈ Lemma627.flatEmbed m ⁻¹' ball x₀ ρ,
        ρ ^ (2 + (α : ℝ)) * |fderiv ℝ φ x' (EuclideanSpace.single j 1) -
          fderiv ℝ φ y' (EuclideanSpace.single j 1)| ≤ Mφ * dist x' y' ^ (α : ℝ))
    (hf0 : ∀ x ∈ ball x₀ ρ ∩ upper m, ρ ^ 2 * |f x| ≤ Mf)
    (hf1 : ∀ x ∈ ball x₀ ρ ∩ upper m, ∀ y ∈ ball x₀ ρ ∩ upper m,
      ρ ^ (2 + (α : ℝ)) * |f x - f y| ≤ Mf * dist x y ^ (α : ℝ)) :
    ∀ x ∈ ball x₀ (2 / 3 * ρ) ∩ upper m, ∀ i j,
      ρ * |fderiv ℝ u x (EuclideanSpace.single i 1)| ≤ 27 * C₀ * (M₀ + Mφ / ‖b‖ + Mf) ∧
      ρ ^ 2 * |d2 u x i j| ≤ 27 * C₀ * (M₀ + Mφ / ‖b‖ + Mf) ∧
      ∀ y ∈ ball x₀ (2 / 3 * ρ) ∩ upper m, ρ ^ (2 + (α : ℝ)) * |d2 u x i j - d2 u y i j| ≤
        27 * C₀ * (M₀ + Mφ / ‖b‖ + Mf) * dist x y ^ (α : ℝ) := by
  set t : EuclideanSpace ℝ (Fin (m + 1)) := x₀ - ρ • c with ht
  set x₀' := Lemma627.tangential x₀ with hx₀'
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have hg_dist : ∀ y, dist (ρ • y + t) x₀ = ρ * dist y c := by
    intro y
    rw [dist_eq_norm, dist_eq_norm, show ρ • y + t - x₀ = ρ • (y - c) by
      rw [ht, smul_sub]; abel, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
  have hg_last : ∀ y : EuclideanSpace ℝ (Fin (m + 1)), (ρ • y + t) (Fin.last m) =
      ρ * (y (Fin.last m) - c (Fin.last m)) + x₀ (Fin.last m) := by
    intro y
    simp only [ht, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  have hcoord : ∀ y : EuclideanSpace ℝ (Fin (m + 1)),
      |y (Fin.last m) - c (Fin.last m)| ≤ dist y c := fun y ↦ by
    rw [← Real.dist_eq]; exact PiLp.dist_apply_le y c (Fin.last m)
  have hmapS : MapsTo (fun y ↦ ρ • y + t) (ball c 1 ∩ upper m) (ball x₀ ρ ∩ upper m) := by
    rintro y ⟨hy1, hy2⟩
    rw [mem_ball] at hy1
    refine ⟨by rw [mem_ball, hg_dist]; nlinarith, ?_⟩
    change 0 < (ρ • y + t) (Fin.last m)
    rw [hg_last]
    change 0 < y (Fin.last m) at hy2
    rcases hgeom with ⟨rfl, h0⟩ | ⟨rfl, h1⟩
    · simp only [PiLp.zero_apply, sub_zero, h0, add_zero]
      positivity
    · have h := hcoord y
      have h2 := (abs_lt.1 (h.trans_lt hy1)).1
      nlinarith
  have hTS : ∀ y' ∈ Lemma627.flatEmbed m ⁻¹' ball c 1, c = 0 ∧ x₀ (Fin.last m) = 0 := by
    intro y' hy'
    rcases hgeom with h | ⟨rfl, -⟩
    · exact h
    exfalso
    rw [mem_preimage, mem_ball] at hy'
    have := hcoord (Lemma627.flatEmbed m y')
    simp at this
    linarith [dist_comm (Lemma627.flatEmbed m y') (EuclideanSpace.single (Fin.last m) 2)]
  have hmapT : ∀ y' ∈ Lemma627.flatEmbed m ⁻¹' ball c 1,
      ρ • Lemma627.flatEmbed m y' + t = Lemma627.flatEmbed m (ρ • y' + x₀') ∧
        ρ • y' + x₀' ∈ Lemma627.flatEmbed m ⁻¹' ball x₀ ρ := by
    intro y' hy'
    obtain ⟨hc0, hx0⟩ := hTS y' hy'
    have he : ρ • Lemma627.flatEmbed m y' + t = Lemma627.flatEmbed m (ρ • y' + x₀') := by
      rw [ht, hc0, smul_zero, sub_zero, eq_flatEmbed_of_last_eq_zero hx0]
      ext i
      induction i using Fin.lastCases with
      | last => simp
      | cast j => simp [Lemma627.tangential, hx₀']
    refine ⟨he, ?_⟩
    rw [mem_preimage, ← he, mem_ball, hg_dist]
    rw [mem_preimage, mem_ball] at hy'
    nlinarith
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ ρ • y + t) :=
    (continuous_const_smul ρ).add continuous_const
  have hmapU : MapsTo (fun y ↦ ρ • y + t)
      (ball c 1 ∩ upper m ∪ Lemma627.flatEmbed m '' (Lemma627.flatEmbed m ⁻¹' ball c 1))
      (ball x₀ ρ ∩ upper m ∪ Lemma627.flatEmbed m '' (Lemma627.flatEmbed m ⁻¹' ball x₀ ρ)) := by
    rintro y (hy | ⟨y', hy', rfl⟩)
    · exact Or.inl (hmapS hy)
    · exact Or.inr ⟨_, (hmapT y' hy').2, (hmapT y' hy').1.symm⟩
  have hbn : ‖b‖ ≠ 0 := by
    intro h0
    rw [norm_eq_zero] at h0
    rw [h0] at hb
    simp at hb
  have hφscale : (Mφ / ρ) / ‖ρ⁻¹ • b‖ = Mφ / ‖b‖ := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hρ, div_div,
      mul_inv_cancel_left₀ hρ0]
  set K := M₀ + Mφ / ‖b‖ + Mf with hK
  have hK0 : 0 ≤ K := by positivity
  have hdil : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ ρ • y + t) :=
    (contDiff_id.const_smul ρ).add contDiff_const
  have hdil' : ContDiff ℝ 1 (fun y' : EuclideanSpace ℝ (Fin m) ↦ ρ • y' + x₀') :=
    (contDiff_id.const_smul ρ).add contDiff_const
  have hgd : ∀ y z : EuclideanSpace ℝ (Fin (m + 1)), dist (ρ • y + t) (ρ • z + t) =
      ρ * dist y z := fun y z ↦ by
    rw [dist_add_right, dist_smul₀, Real.norm_eq_abs, abs_of_pos hρ]
  have hgd' : ∀ y z : EuclideanSpace ℝ (Fin m), dist (ρ • y + x₀') (ρ • z + x₀') =
      ρ * dist y z := fun y z ↦ by
    rw [dist_add_right, dist_smul₀, Real.norm_eq_abs, abs_of_pos hρ]
  have hρ2 : ρ ^ (2 : ℝ) = ρ ^ 2 := Real.rpow_two ρ
  obtain ⟨h1, h2⟩ := H (Ω := ball c 1 ∩ upper m) (T := Lemma627.flatEmbed m ⁻¹' ball c 1)
    (A := A) (a := 0) (b := ρ⁻¹ • b) (u := fun y ↦ u (ρ • y + t))
    (f := fun y ↦ ρ ^ 2 * f (ρ • y + t)) (φ := fun y' ↦ φ (ρ • y' + x₀'))
    (Du := fun y ↦ ρ • Du (ρ • y + t)) (M₀ := M₀) (Mφ := Mφ / ρ) (Mf := Mf)
    (isOpen_ball.inter (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ _)))
    (isBounded_ball.subset inter_subset_left) rfl inter_subset_right
    (isOpen_ball.preimage continuous_flatEmbed)
    (by rintro _ ⟨y', hy', rfl⟩; exact flatEmbed_mem_frontier_shape hy') le_rfl
    (by simp only [PiLp.smul_apply, smul_eq_mul]; positivity)
    (by rw [PiLp.smul_apply, smul_eq_mul, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos hρ, mul_div_mul_left _ _ (inv_ne_zero hρ0), hθ]) hA
    (hu.comp hdil.contDiffOn hmapS) (hcu.comp hcont.continuousOn hmapU)
    ((hcDu.comp hcont.continuousOn hmapU).const_smul ρ)
    (fun y hy ↦ by
      change ρ • Du (ρ • y + t) = _
      rw [fderiv_dilate u t hρ0 y, hDu (hmapS hy)])
    (fun y hy ↦ by
      simp_rw [iteratedFDeriv_two_dilate u t hρ0]
      rw [← heq _ (hmapS hy), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring)
    (hφ.comp hdil'.contDiffOn fun y' hy' ↦ (hmapT y' hy').2)
    (fun y' hy' ↦ by
      obtain ⟨he, hT⟩ := hmapT y' hy'
      rw [zero_mul, zero_add]
      change (ρ • Du (ρ • Lemma627.flatEmbed m y' + t)) (ρ⁻¹ • b) = φ (ρ • y' + x₀')
      simp only [he, FunLike.coe_smul, Pi.smul_apply, map_smul, smul_eq_mul]
      rw [hbc _ hT, inv_mul_cancel_left₀ hρ0])
    hM₀ (div_nonneg hMφ hρ.le) hMf (fun y hy ↦ hu0 _ (hmapS hy))
    (fun y' hy' ↦ by
      rw [le_div_iff₀ hρ, mul_comm]
      exact hφ0 _ (hmapT y' hy').2)
    (fun j ↦ ⟨fun y' hy' ↦ by
        simp only [fderiv_dilate φ x₀' hρ0, FunLike.coe_smul, Pi.smul_apply,
          smul_eq_mul]
        rw [abs_mul, abs_of_pos hρ, le_div_iff₀ hρ]
        have := (hφ1 j).1 _ (hmapT y' hy').2
        nlinarith,
      HolderOnWith.of_dist_le fun y' hy' z' hz' ↦ by
        simp only [fderiv_dilate φ x₀' hρ0, FunLike.coe_smul, Pi.smul_apply,
          smul_eq_mul]
        rw [Real.coe_toNNReal _ (div_nonneg hMφ hρ.le), Real.dist_eq, ← mul_sub, abs_mul,
          abs_of_pos hρ]
        have h := (hφ1 j).2 _ (hmapT y' hy').2 _ (hmapT z' hz').2
        rw [hgd'] at h
        have h' := rescale_holder hρ dist_nonneg h
        rw [hρ2] at h'
        rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
        nlinarith [h']⟩)
    (fun y hy ↦ by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact hf0 _ (hmapS hy))
    (HolderOnWith.of_dist_le fun y hy z hz ↦ by
      rw [Real.coe_toNNReal _ hMf, Real.dist_eq, ← mul_sub, abs_mul,
        abs_of_nonneg (by positivity)]
      have h := hf1 _ (hmapS hy) _ (hmapS hz)
      rw [hgd] at h
      have h' := rescale_holder hρ dist_nonneg h
      rwa [hρ2] at h')
  rw [hφscale] at h1 h2
  have hpre : ∀ x ∈ ball x₀ (2 / 3 * ρ) ∩ upper m, ∃ Y, ρ • Y + t = x ∧
      Y ∈ ball c 1 ∩ upper m ∧ Y ∈ ball c (2 / 3) := by
    rintro x ⟨hx1, hx2⟩
    have hYx : ρ • (ρ⁻¹ • (x - t)) + t = x := by rw [smul_inv_smul₀ hρ0, sub_add_cancel]
    have hYd : dist (ρ⁻¹ • (x - t)) c < 2 / 3 := by
      have := hg_dist (ρ⁻¹ • (x - t))
      rw [hYx] at this
      rw [mem_ball] at hx1
      nlinarith
    refine ⟨ρ⁻¹ • (x - t), hYx, ⟨by rw [mem_ball]; linarith, ?_⟩, by rw [mem_ball]; exact hYd⟩
    change 0 < (ρ⁻¹ • (x - t)) (Fin.last m)
    have hl := hg_last (ρ⁻¹ • (x - t))
    rw [hYx] at hl
    change 0 < x (Fin.last m) at hx2
    rcases hgeom with ⟨rfl, h0⟩ | ⟨rfl, -⟩
    · simp only [PiLp.zero_apply, sub_zero, h0, add_zero] at hl
      nlinarith
    · have h := (abs_lt.1 ((hcoord (ρ⁻¹ • (x - t))).trans_lt hYd)).1
      have h2 : (EuclideanSpace.single (Fin.last m) (2 : ℝ)) (Fin.last m) = 2 := by simp
      rw [h2] at h
      linarith
  have h13 : ∀ Y ∈ ball c (2 / 3), (1 : ℝ) / 3 ≤ infDist Y (frontier (ball c 1 ∩ upper m) \
      Lemma627.flatEmbed m '' (Lemma627.flatEmbed m ⁻¹' ball c 1)) :=
    fun Y hY ↦ third_le_infDist_shape hcn hY
  intro x hx i j
  obtain ⟨X, hXx, hXS, hX23⟩ := hpre x hx
  have hδX := h13 X hX23
  have hC0K : 0 ≤ C₀ * K := by positivity
  refine ⟨?_, ?_, fun y hy ↦ ?_⟩
  · have h := h1 i X hXS
    rw [fderiv_dilate u t hρ0, hXx] at h
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hρ] at h
    have hab := abs_nonneg (fderiv ℝ u x (EuclideanSpace.single i 1))
    have : 1 / 3 * (ρ * |fderiv ℝ u x (EuclideanSpace.single i 1)|) ≤ C₀ * K :=
      le_trans (mul_le_mul_of_nonneg_right hδX (by positivity)) h
    nlinarith
  · have h := (h2 i j).1 X hXS
    rw [iteratedFDeriv_two_dilate u t hρ0, hXx, abs_mul, abs_of_nonneg (by positivity)] at h
    have hab := abs_nonneg (d2 u x i j)
    have hsq : (1 / 3 : ℝ) ^ 2 ≤ infDist X (frontier (ball c 1 ∩ upper m) \
        Lemma627.flatEmbed m '' (Lemma627.flatEmbed m ⁻¹' ball c 1)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hδX 2
    have : (1 / 3 : ℝ) ^ 2 * (ρ ^ 2 * |d2 u x i j|) ≤ C₀ * K :=
      le_trans (mul_le_mul_of_nonneg_right hsq (by positivity)) h
    nlinarith
  · obtain ⟨Y, hYy, hYS, hY23⟩ := hpre y hy
    have hδY := h13 Y hY23
    have h := (h2 i j).2 X hXS Y hYS
    rw [iteratedFDeriv_two_dilate u t hρ0, iteratedFDeriv_two_dilate u t hρ0, hXx, hYy,
      ← mul_sub, abs_mul, abs_of_nonneg (by positivity)] at h
    have hdist : dist x y = ρ * dist X Y := by rw [← hXx, ← hYy, hgd]
    set p : ℝ := 2 + (α : ℝ) with hp
    have hp3 : p ≤ 3 := by
      have : (α : ℝ) < 1 := by exact_mod_cast hα1
      linarith
    have hmin := le_min hδX hδY
    have hpow : (1 / 27 : ℝ) ≤ min (infDist X (frontier (ball c 1 ∩ upper m) \
        Lemma627.flatEmbed m '' (Lemma627.flatEmbed m ⁻¹' ball c 1)))
        (infDist Y (frontier (ball c 1 ∩ upper m) \
        Lemma627.flatEmbed m '' (Lemma627.flatEmbed m ⁻¹' ball c 1))) ^ p := by
      calc (1 / 27 : ℝ) = (1 / 3) ^ (3 : ℝ) := by norm_num
        _ ≤ (1 / 3) ^ p := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp3
        _ ≤ _ := Real.rpow_le_rpow (by norm_num) hmin (by positivity)
    have key : 1 / 27 * (ρ ^ 2 * |d2 u x i j - d2 u y i j|) ≤
        C₀ * K * dist X Y ^ (α : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right hpow (by positivity)) h
    rw [hdist, Real.mul_rpow hρ.le dist_nonneg, hp, Real.rpow_add hρ, Real.rpow_two]
    have hρa : 0 < ρ ^ (α : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left key hρa.le]

end Core

/-- Lemma 6.28 on `G_ρ = B_ρ(x₀) ∩ ℝⁿ₊` (`x₀ₙ = 0` or `ρ ≤ x₀ₙ`) with constant `C`, for
boundary vectors `b` with `bₙ / |b| = θ` and condition `Du·b = φ`, in norms weighted by `ρ`. -/
@[expose] def UnitEstAt (m : ℕ) (α : ℝ≥0) (lam Lam θ C : ℝ) : Prop :=
  ∀ {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {ρ : ℝ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {b : EuclideanSpace ℝ (Fin (m + 1))} {u f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {Du : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
    {M₀ Mφ Mf : ℝ}, 0 < ρ → (x₀ (Fin.last m) = 0 ∨ ρ ≤ x₀ (Fin.last m)) →
    0 < b (Fin.last m) → b (Fin.last m) / ‖b‖ = θ →
    (∀ ξ : EuclideanSpace ℝ (Fin (m + 1)),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A i j * ξ i * ξ j ∧
        ∑ i, ∑ j, A i j * ξ i * ξ j ≤ Lam * ‖ξ‖ ^ 2) →
    ContDiffOn ℝ 2 u (ball x₀ ρ ∩ upper m) →
    ContinuousOn u
      (ball x₀ ρ ∩ upper m ∪ Lemma627.flatEmbed m '' (Lemma627.flatEmbed m ⁻¹' ball x₀ ρ)) →
    ContinuousOn Du
      (ball x₀ ρ ∩ upper m ∪ Lemma627.flatEmbed m '' (Lemma627.flatEmbed m ⁻¹' ball x₀ ρ)) →
    EqOn Du (fderiv ℝ u) (ball x₀ ρ ∩ upper m) →
    (∀ x ∈ ball x₀ ρ ∩ upper m, ∑ i, ∑ j, A i j * d2 u x i j = f x) →
    ContDiffOn ℝ 1 φ (Lemma627.flatEmbed m ⁻¹' ball x₀ ρ) →
    (∀ x' ∈ Lemma627.flatEmbed m ⁻¹' ball x₀ ρ, Du (Lemma627.flatEmbed m x') b = φ x') →
    0 ≤ M₀ → 0 ≤ Mφ → 0 ≤ Mf →
    (∀ x ∈ ball x₀ ρ ∩ upper m, |u x| ≤ M₀) →
    (∀ x' ∈ Lemma627.flatEmbed m ⁻¹' ball x₀ ρ, ρ * |φ x'| ≤ Mφ) →
    (∀ j, (∀ x' ∈ Lemma627.flatEmbed m ⁻¹' ball x₀ ρ,
        ρ ^ 2 * |fderiv ℝ φ x' (EuclideanSpace.single j 1)| ≤ Mφ) ∧
      ∀ x' ∈ Lemma627.flatEmbed m ⁻¹' ball x₀ ρ, ∀ y' ∈ Lemma627.flatEmbed m ⁻¹' ball x₀ ρ,
        ρ ^ (2 + (α : ℝ)) * |fderiv ℝ φ x' (EuclideanSpace.single j 1) -
          fderiv ℝ φ y' (EuclideanSpace.single j 1)| ≤ Mφ * dist x' y' ^ (α : ℝ)) →
    (∀ x ∈ ball x₀ ρ ∩ upper m, ρ ^ 2 * |f x| ≤ Mf) →
    (∀ x ∈ ball x₀ ρ ∩ upper m, ∀ y ∈ ball x₀ ρ ∩ upper m,
      ρ ^ (2 + (α : ℝ)) * |f x - f y| ≤ Mf * dist x y ^ (α : ℝ)) →
    ∀ x ∈ ball x₀ (2 / 3 * ρ) ∩ upper m, ∀ i j,
      ρ * |fderiv ℝ u x (EuclideanSpace.single i 1)| ≤ C * (M₀ + Mφ / ‖b‖ + Mf) ∧
      ρ ^ 2 * |d2 u x i j| ≤ C * (M₀ + Mφ / ‖b‖ + Mf) ∧
      ∀ y ∈ ball x₀ (2 / 3 * ρ) ∩ upper m, ρ ^ (2 + (α : ℝ)) * |d2 u x i j - d2 u y i j| ≤
        C * (M₀ + Mφ / ‖b‖ + Mf) * dist x y ^ (α : ℝ)

/-- **Lemma 6.28 on half-balls of any radius**, from the statement of Lemma 6.28. -/
theorem unit_est (h628 : Statement628) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {lam Lam θ : ℝ} (hlam : 0 < lam) (hLam : 0 < Lam) :
    ∃ C : ℝ, 0 < C ∧ UnitEstAt m α lam Lam θ C := by
  obtain ⟨C₁, hC₁, H₁⟩ := h628 (m := m) hα hα1 (lam := lam) (Lam := Lam) (θ := θ)
    (d := diam (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ∩ upper m)) hlam hLam
  obtain ⟨C₂, hC₂, H₂⟩ := h628 (m := m) hα hα1 (lam := lam) (Lam := Lam) (θ := θ)
    (d := diam (ball (EuclideanSpace.single (Fin.last m) (2 : ℝ)) 1 ∩ upper m)) hlam hLam
  refine ⟨27 * (C₁ + C₂), by positivity, ?_⟩
  intro x₀ ρ A b u f φ Du M₀ Mφ Mf hρ hgeom hb hθ hA hu hcu hcDu hDu heq hφ hbc hM₀ hMφ hMf
    hu0 hφ0 hφ1 hf0 hf1 x hx i j
  have hK : 0 ≤ M₀ + Mφ / ‖b‖ + Mf := by positivity
  have hmono : ∀ C' : ℝ, C' ≤ C₁ + C₂ → ∀ X : ℝ, 0 ≤ X →
      27 * C' * (M₀ + Mφ / ‖b‖ + Mf) * X ≤ 27 * (C₁ + C₂) * (M₀ + Mφ / ‖b‖ + Mf) * X :=
    fun C' hC' X hX ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith) hK) hX
  have hfin : ∀ C' : ℝ, C' ≤ C₁ + C₂ → (∀ x ∈ ball x₀ (2 / 3 * ρ) ∩ upper m, ∀ i j,
      ρ * |fderiv ℝ u x (EuclideanSpace.single i 1)| ≤ 27 * C' * (M₀ + Mφ / ‖b‖ + Mf) ∧
      ρ ^ 2 * |d2 u x i j| ≤ 27 * C' * (M₀ + Mφ / ‖b‖ + Mf) ∧
      ∀ y ∈ ball x₀ (2 / 3 * ρ) ∩ upper m, ρ ^ (2 + (α : ℝ)) * |d2 u x i j - d2 u y i j| ≤
        27 * C' * (M₀ + Mφ / ‖b‖ + Mf) * dist x y ^ (α : ℝ)) →
      ρ * |fderiv ℝ u x (EuclideanSpace.single i 1)| ≤
        27 * (C₁ + C₂) * (M₀ + Mφ / ‖b‖ + Mf) ∧
      ρ ^ 2 * |d2 u x i j| ≤ 27 * (C₁ + C₂) * (M₀ + Mφ / ‖b‖ + Mf) ∧
      ∀ y ∈ ball x₀ (2 / 3 * ρ) ∩ upper m, ρ ^ (2 + (α : ℝ)) * |d2 u x i j - d2 u y i j| ≤
        27 * (C₁ + C₂) * (M₀ + Mφ / ‖b‖ + Mf) * dist x y ^ (α : ℝ) := by
    intro C' hC' H
    obtain ⟨h1, h2, h3⟩ := H x hx i j
    have e := hmono C' hC' 1 zero_le_one
    simp only [mul_one] at e
    exact ⟨h1.trans e, h2.trans e, fun y hy ↦ (h3 y hy).trans (hmono C' hC' _ (by positivity))⟩
  rcases hgeom with h0 | h1
  · exact hfin C₁ (by linarith) (unit_core hα1 (by simp) hC₁ H₁ hρ (Or.inl ⟨rfl, h0⟩) hb hθ hA
      hu hcu hcDu hDu heq hφ hbc hM₀ hMφ hMf hu0 hφ0 hφ1 hf0 hf1)
  · exact hfin C₂ (by linarith) (unit_core hα1 (by simp) hC₂ H₂ hρ (Or.inr ⟨rfl, h1⟩) hb hθ hA
      hu hcu hcDu hDu heq hφ hbc hM₀ hMφ hMf hu0 hφ0 hφ1 hf0 hf1)

end ReactionDiffusionLib.ObliqueProblem.Lemma629

end
