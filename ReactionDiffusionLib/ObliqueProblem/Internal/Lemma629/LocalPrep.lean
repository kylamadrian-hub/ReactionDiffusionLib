/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Defs
import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.FreezeF
import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Interp
import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.LocalNum
public import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Shape

/-!
# Preparation of the local estimate

On `G = G_{3R/2}` (inside `G_{2R} ⊆ Ω`, `R ≤ 1`): interpolation bounds for `Du`, `D²u`
(`R |Du|, R² |D²u| ≤ 4096 W`, `W = M₀ + R^{2+α} H₂`), the frozen right-hand side
`f₀ = a(x₁)ⁱʲ Dᵢⱼ u` (`x₁ = x₀ + (R/2) eₙ`) with its bounds, and the ellipticity of `a(x₁)`.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.Lemma629.local_prep`
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem.Lemma629

open Set Metric TauCeti.PDE
open scoped NNReal

variable {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {T : Set (EuclideanSpace ℝ (Fin m))}
  {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
  {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
  {c u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
  {β : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1))}
  {γ φ : EuclideanSpace ℝ (Fin m) → ℝ}
  {Du : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
  {M₀ Mφ Mf : ℝ} {α : ℝ≥0} {lam Lam κ : ℝ}

theorem convex_halfBall (x₀ : EuclideanSpace ℝ (Fin (m + 1))) (r : ℝ) :
    Convex ℝ (ball x₀ r ∩ upper m) :=
  (convex_ball x₀ r).inter Lemma627.convex_halfSpace_last

theorem isOpen_halfBall (x₀ : EuclideanSpace ℝ (Fin (m + 1))) (r : ℝ) :
    IsOpen (ball x₀ r ∩ upper m) :=
  isOpen_ball.inter (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ _))

/-- **Preparation.** -/
theorem local_prep (hα1 : α < 1) (hlam : 0 < lam) (hLam : 0 ≤ Lam)
    (hH : Hyp α lam Lam κ Ω T a b c u β γ φ Du M₀ Mφ Mf) {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    {R H₂ : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (hx₀ : 0 ≤ x₀ (Fin.last m))
    (hB : ball x₀ (2 * R) ∩ upper m ⊆ Ω) (hH₂ : 0 ≤ H₂)
    (hHol : ∀ i j, ∀ y ∈ ball x₀ (2 * R) ∩ upper m, ∀ z ∈ ball x₀ (2 * R) ∩ upper m,
      |d2 u y i j - d2 u z i j| ≤ H₂ * dist y z ^ (α : ℝ)) :
    ball x₀ (3 / 2 * R) ∩ upper m ⊆ ball x₀ (2 * R) ∩ upper m ∧
    x₀ + (R / 2) • eN m ∈ ball x₀ (3 / 2 * R) ∩ upper m ∧
    (∀ y ∈ ball x₀ (3 / 2 * R) ∩ upper m, ∀ i,
      R * |fderiv ℝ u y (EuclideanSpace.single i 1)| ≤ 4096 * (M₀ + R ^ (2 + (α : ℝ)) * H₂)) ∧
    (∀ y ∈ ball x₀ (3 / 2 * R) ∩ upper m, ∀ i j,
      R ^ 2 * |d2 u y i j| ≤ 4096 * (M₀ + R ^ (2 + (α : ℝ)) * H₂)) ∧
    (∀ x ∈ ball x₀ (3 / 2 * R) ∩ upper m,
      R ^ 2 * |∑ i, ∑ j, a (x₀ + (R / 2) • eN m) i j * d2 u x i j| ≤
        Mf + 81920 * (m + 1) ^ 2 * (Lam + 1) * R ^ (α : ℝ) * (M₀ + R ^ (2 + (α : ℝ)) * H₂)) ∧
    (∀ x ∈ ball x₀ (3 / 2 * R) ∩ upper m, ∀ y ∈ ball x₀ (3 / 2 * R) ∩ upper m,
      R ^ (2 + (α : ℝ)) * |∑ i, ∑ j, a (x₀ + (R / 2) • eN m) i j * d2 u x i j -
        ∑ i, ∑ j, a (x₀ + (R / 2) • eN m) i j * d2 u y i j| ≤
        (Mf + 81920 * (m + 1) ^ 2 * (Lam + 1) * R ^ (α : ℝ) *
          (M₀ + R ^ (2 + (α : ℝ)) * H₂)) * dist x y ^ (α : ℝ)) ∧
    (∀ ξ : EuclideanSpace ℝ (Fin (m + 1)),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a (x₀ + (R / 2) • eN m) i j * ξ i * ξ j ∧
        ∑ i, ∑ j, a (x₀ + (R / 2) • eN m) i j * ξ i * ξ j ≤
          ((m + 1) * Lam + lam) * ‖ξ‖ ^ 2) := by
  set G := ball x₀ (3 / 2 * R) ∩ upper m with hG
  have hGsub : G ⊆ ball x₀ (2 * R) ∩ upper m :=
    fun x hx ↦ ⟨ball_subset_ball (by linarith) hx.1, hx.2⟩
  have hGΩ : G ⊆ Ω := hGsub.trans hB
  have hx₁ : x₀ + (R / 2) • eN m ∈ G := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_single_last, abs_one,
        mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    · change 0 < (x₀ + (R / 2) • eN m) (Fin.last m)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      simp
      linarith
  have hu0 : ∀ x ∈ ball x₀ (2 * R) ∩ upper m, |u x| ≤ M₀ := fun x hx ↦ hH.hu0 x (hB hx)
  have hI2 := interp_d2 hH.isOpen hH.hu hR hB hu0 hHol hH₂
  have hI1 := interp_d1 hH.isOpen hH.hu hR hB hu0 hHol hH₂
  have hU2 : ∀ y ∈ G, ∀ i j, R ^ 2 * |d2 u y i j| ≤ 4096 * (M₀ + R ^ (2 + (α : ℝ)) * H₂) :=
    fun y hy i j ↦ hI2 y ⟨ball_subset_ball (by linarith) hy.1, hy.2⟩ i j
  have hU1 : ∀ y ∈ G, ∀ i,
      R * |fderiv ℝ u y (EuclideanSpace.single i 1)| ≤ 4096 * (M₀ + R ^ (2 + (α : ℝ)) * H₂) :=
    fun y hy i ↦ hI1 y hy i
  have hM₀ := hH.hM₀
  have hdiam : ∀ x ∈ G, ∀ y ∈ G, dist x y ≤ 3 * R := fun x hx y hy ↦ by
    have := dist_triangle x x₀ y
    have h1 : dist x x₀ < 3 / 2 * R := hx.1
    have h2 : dist y x₀ < 3 / 2 * R := hy.1
    rw [dist_comm y x₀] at h2
    linarith
  obtain ⟨hf0, hf1⟩ := f0_bound (s := G) (isOpen_halfBall x₀ _) (convex_halfBall x₀ _)
    (hH.hu.mono hGΩ) hx₁ (Λ := Lam) (M₀ := M₀) (Mf := Mf) (H₂ := H₂)
    (W := M₀ + R ^ (2 + (α : ℝ)) * H₂) hR hR1 hα1 hLam hdiam
    (fun i j ↦ bh_of_holder hLam hGΩ (hH.ha i j).1 (hH.ha i j).2)
    (fun i ↦ bh_of_holder hLam hGΩ (hH.hb i).1 (hH.hb i).2)
    (bh_of_holder hLam hGΩ hH.hc.1 hH.hc.2)
    (bh_of_holder hH.hMf hGΩ hH.hf0 hH.hfH)
    (fun x hx ↦ hH.hu0 x (hGΩ hx)) hU1 hU2
    (fun i j y hy z hz ↦ hHol i j y (hGsub hy) z (hGsub hz)) hM₀ hH.hMf hH₂
    (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left hM₀)
  refine ⟨hGsub, hx₁, hU1, hU2, hf0, hf1, fun ξ ↦ ⟨hH.ellip _ (hGΩ hx₁) ξ, ?_⟩⟩
  have := quad_le_of_abs_le hLam (fun i j ↦ (hH.ha i j).1 _ (hGΩ hx₁)) ξ
  have : 0 ≤ lam * ‖ξ‖ ^ 2 := by positivity
  nlinarith

end ReactionDiffusionLib.ObliqueProblem.Lemma629

end
