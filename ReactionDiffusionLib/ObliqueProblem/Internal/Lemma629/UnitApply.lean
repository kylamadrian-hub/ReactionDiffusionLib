/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.BH
public import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Unit

/-!
# Lemma 6.28 on `G_{3R/2}` in norms weighted by `R`

`UnitEstAt` applied with `ρ = 3R/2`, data bounded in norms weighted by `R`, conclusion on
`G_R = G_{2ρ/3}` in norms weighted by `R` (`ρ^{2+α} ≤ 4 R^{2+α}`).

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.Lemma629.unit_apply`
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem.Lemma629

open Set Metric
open scoped NNReal

variable {m : ℕ} {α : ℝ≥0}

theorem rho_pow_le {R : ℝ} (hR : 0 < R) (hα1 : α < 1) :
    (3 / 2 * R) ^ (2 + (α : ℝ)) ≤ 4 * R ^ (2 + (α : ℝ)) := by
  rw [Real.mul_rpow (by norm_num) hR.le]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hα1' : (α : ℝ) < 1 := by exact_mod_cast hα1
  calc (3 / 2 : ℝ) ^ (2 + (α : ℝ)) ≤ (3 / 2) ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ ≤ 4 := by norm_num

theorem R_pow_le_rho {R : ℝ} (hR : 0 < R) :
    R ^ (2 + (α : ℝ)) ≤ (3 / 2 * R) ^ (2 + (α : ℝ)) :=
  Real.rpow_le_rpow hR.le (by linarith) (by positivity)

/-- **Lemma 6.28 on `G_{3R/2}`, weighted by `R`.** -/
theorem unit_apply {lam Lam' θ C : ℝ} (hα1 : α < 1) (HU : UnitEstAt m α lam Lam' θ C)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {R : ℝ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {b : EuclideanSpace ℝ (Fin (m + 1))}
    {u f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {Du : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
    {M₀ Pφ Pf : ℝ} (hR : 0 < R)
    (hgeom : x₀ (Fin.last m) = 0 ∨ 3 / 2 * R ≤ x₀ (Fin.last m))
    (hb : 0 < b (Fin.last m)) (hθ : b (Fin.last m) / ‖b‖ = θ)
    (hA : ∀ ξ : EuclideanSpace ℝ (Fin (m + 1)),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A i j * ξ i * ξ j ∧
        ∑ i, ∑ j, A i j * ξ i * ξ j ≤ Lam' * ‖ξ‖ ^ 2)
    (hu : ContDiffOn ℝ 2 u (ball x₀ (3 / 2 * R) ∩ upper m))
    (hcu : ContinuousOn u (ball x₀ (3 / 2 * R) ∩ upper m ∪
      Lemma627.flatEmbed m '' (Lemma627.flatEmbed m ⁻¹' ball x₀ (3 / 2 * R))))
    (hcDu : ContinuousOn Du (ball x₀ (3 / 2 * R) ∩ upper m ∪
      Lemma627.flatEmbed m '' (Lemma627.flatEmbed m ⁻¹' ball x₀ (3 / 2 * R))))
    (hDu : EqOn Du (fderiv ℝ u) (ball x₀ (3 / 2 * R) ∩ upper m))
    (heq : ∀ x ∈ ball x₀ (3 / 2 * R) ∩ upper m, ∑ i, ∑ j, A i j * d2 u x i j = f x)
    (hφ : ContDiffOn ℝ 1 φ (Lemma627.flatEmbed m ⁻¹' ball x₀ (3 / 2 * R)))
    (hbc : ∀ x' ∈ Lemma627.flatEmbed m ⁻¹' ball x₀ (3 / 2 * R),
      Du (Lemma627.flatEmbed m x') b = φ x')
    (hM₀ : 0 ≤ M₀) (hPφ : 0 ≤ Pφ) (hPf : 0 ≤ Pf)
    (hu0 : ∀ x ∈ ball x₀ (3 / 2 * R) ∩ upper m, |u x| ≤ M₀)
    (hφ0 : ∀ x' ∈ Lemma627.flatEmbed m ⁻¹' ball x₀ (3 / 2 * R), R * |φ x'| ≤ Pφ)
    (hφ1 : ∀ j, BH α (Lemma627.flatEmbed m ⁻¹' ball x₀ (3 / 2 * R))
      (fun x' ↦ fderiv ℝ φ x' (EuclideanSpace.single j 1)) (Pφ / R ^ 2)
      (Pφ / R ^ (2 + (α : ℝ))))
    (hf0 : ∀ x ∈ ball x₀ (3 / 2 * R) ∩ upper m, R ^ 2 * |f x| ≤ Pf)
    (hf1 : ∀ x ∈ ball x₀ (3 / 2 * R) ∩ upper m, ∀ y ∈ ball x₀ (3 / 2 * R) ∩ upper m,
      R ^ (2 + (α : ℝ)) * |f x - f y| ≤ Pf * dist x y ^ (α : ℝ)) :
    ∀ y ∈ ball x₀ R ∩ upper m, ∀ i j,
      R * |fderiv ℝ u y (EuclideanSpace.single i 1)| ≤ C * (M₀ + 4 * Pφ / ‖b‖ + 4 * Pf) ∧
      R ^ 2 * |d2 u y i j| ≤ C * (M₀ + 4 * Pφ / ‖b‖ + 4 * Pf) ∧
      ∀ z ∈ ball x₀ R ∩ upper m, R ^ (2 + (α : ℝ)) * |d2 u y i j - d2 u z i j| ≤
        C * (M₀ + 4 * Pφ / ‖b‖ + 4 * Pf) * dist y z ^ (α : ℝ) := by
  set ρ := 3 / 2 * R with hρ
  have hρ0 : 0 < ρ := by positivity
  have hRρ : R ≤ ρ := by linarith
  have hρ2 : ρ ^ 2 ≤ 4 * R ^ 2 := by rw [hρ]; nlinarith
  have hρp := rho_pow_le hR hα1
  have hRp : R ^ (2 + (α : ℝ)) ≤ ρ ^ (2 + (α : ℝ)) := R_pow_le_rho hR
  have hball : 2 / 3 * ρ = R := by rw [hρ]; ring
  have H := HU (x₀ := x₀) (ρ := ρ) (A := A) (b := b) (u := u) (f := f) (φ := φ) (Du := Du)
    (M₀ := M₀) (Mφ := 4 * Pφ) (Mf := 4 * Pf) hρ0 (hgeom.imp id id) hb hθ hA hu hcu hcDu hDu
    heq hφ hbc hM₀ (by positivity) (by positivity) hu0
    (fun x' hx' ↦ by
      have := hφ0 x' hx'
      have : ρ * |φ x'| ≤ 2 * (R * |φ x'|) := by nlinarith [abs_nonneg (φ x')]
      linarith)
    (fun j ↦ ⟨fun x' hx' ↦ by
        have h := (hφ1 j).1 x' hx'
        rw [le_div_iff₀ (by positivity)] at h
        have := mul_le_mul_of_nonneg_right hρ2 (abs_nonneg
          (fderiv ℝ φ x' (EuclideanSpace.single j 1)))
        nlinarith,
      fun x' hx' y' hy' ↦ by
        have h := (hφ1 j).2 x' hx' y' hy'
        have hd := Real.rpow_nonneg (dist_nonneg (x := x') (y := y')) (α : ℝ)
        have h' : R ^ (2 + (α : ℝ)) * |fderiv ℝ φ x' (EuclideanSpace.single j 1) -
            fderiv ℝ φ y' (EuclideanSpace.single j 1)| ≤ Pφ * dist x' y' ^ (α : ℝ) := by
          have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ R ^ (2 + (α : ℝ)))
          calc _ ≤ R ^ (2 + (α : ℝ)) * (Pφ / R ^ (2 + (α : ℝ)) * dist x' y' ^ (α : ℝ)) :=
                this
            _ = Pφ * dist x' y' ^ (α : ℝ) := by field_simp
        have := mul_le_mul_of_nonneg_right hρp (abs_nonneg (fderiv ℝ φ x'
          (EuclideanSpace.single j 1) - fderiv ℝ φ y' (EuclideanSpace.single j 1)))
        nlinarith⟩)
    (fun x hx ↦ by
      have := hf0 x hx
      have := mul_le_mul_of_nonneg_right hρ2 (abs_nonneg (f x))
      nlinarith)
    (fun x hx y hy ↦ by
      have := hf1 x hx y hy
      have := mul_le_mul_of_nonneg_right hρp (abs_nonneg (f x - f y))
      have hd := Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) (α : ℝ)
      nlinarith)
  rw [hball] at H
  intro y hy i j
  obtain ⟨h1, h2, h3⟩ := H y hy i j
  refine ⟨le_trans (mul_le_mul_of_nonneg_right hRρ (abs_nonneg _)) h1,
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le hRρ 2) (abs_nonneg _)) h2,
    fun z hz ↦ le_trans (mul_le_mul_of_nonneg_right hRp (abs_nonneg _)) (h3 z hz)⟩

end ReactionDiffusionLib.ObliqueProblem.Lemma629

end
