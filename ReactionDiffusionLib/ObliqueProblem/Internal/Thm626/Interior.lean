/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.Thm626.ClaimB
import ReactionDiffusionLib.ObliqueProblem.Internal.DirichletRemoval.HalfBall
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Harmonic.IteratedFDeriv

/-!
# An interior `C^{2,α}` estimate for `Δu = f` (unit scale)

Let `B₁⁺ = B₁(0) ∩ {xₙ > 0}` and `c = eₙ / 2`, so that `B_{1/2}(c) ⊆ B₁⁺`. If `u ∈ C²(B₁⁺)`
satisfies `Δu = f` in `B₁⁺` with `|u| ≤ M₀`, `|f| ≤ M_f` and `[f]_α ≤ M_f`, then on `B_{1/4}(c)`
`‖Du‖, ‖D²u‖ ≤ C (M₀ + M_f)` and `‖D²u(x) - D²u(y)‖ ≤ C (M₀ + M_f) |x - y|^α`, with
`C = C(n, α)` (`exists_interior_estimate`).

The proof subtracts the function `w` of `exists_dirichletRemoval` (`Δw = f`, `C^{2,α}` bounds on
`B₁⁺`); `u - w` is harmonic, and the interior derivative estimates for harmonic functions bound
its derivatives up to order three on `B_{1/4}(c)`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem.Thm626

open Set Metric InnerProductSpace Module
open scoped NNReal Laplacian

variable {m : ℕ}

/-- The centre `c = eₙ / 2` of the interior ball. -/
@[expose] def interiorCentre (m : ℕ) : EuclideanSpace ℝ (Fin (m + 1)) :=
  (1 / 2 : ℝ) • EuclideanSpace.single (Fin.last m) 1

theorem ball_interiorCentre_subset :
    ball (interiorCentre m) (1 / 2) ⊆ ball 0 1 ∩ {x | 0 < x (Fin.last m)} := by
  intro y hy
  have hc : ‖interiorCentre m‖ = 1 / 2 := by
    rw [interiorCentre, norm_smul]; simp
  have hcn : interiorCentre m (Fin.last m) = 1 / 2 := by simp [interiorCentre]
  refine ⟨?_, ?_⟩
  · rw [mem_ball_zero_iff]
    calc ‖y‖ = ‖(y - interiorCentre m) + interiorCentre m‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - interiorCentre m‖ + ‖interiorCentre m‖ := norm_add_le _ _
      _ < 1 / 2 + 1 / 2 := by rw [hc, ← dist_eq_norm]; linarith [mem_ball.1 hy]
      _ = 1 := by norm_num
  · have h := (abs_last_le_dist y (interiorCentre m)).trans_lt (mem_ball.1 hy)
    rw [hcn] at h
    change 0 < y (Fin.last m)
    linarith [neg_abs_le (y (Fin.last m) - 1 / 2)]

/-- **Interior estimate at unit scale.** -/
theorem exists_interior_estimate (m : ℕ) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {M₀ Mf : ℝ},
      0 ≤ M₀ → 0 ≤ Mf →
      ContDiffOn ℝ 2 u (ball 0 1 ∩ {x | 0 < x (Fin.last m)}) →
      (∀ x ∈ ball 0 1 ∩ {x | 0 < x (Fin.last m)}, Δ u x = f x) →
      (∀ x ∈ ball 0 1 ∩ {x | 0 < x (Fin.last m)}, |u x| ≤ M₀) →
      (∀ x ∈ ball 0 1 ∩ {x | 0 < x (Fin.last m)}, |f x| ≤ Mf) →
      (∀ x ∈ ball 0 1 ∩ {x | 0 < x (Fin.last m)}, ∀ y ∈ ball 0 1 ∩ {x | 0 < x (Fin.last m)},
        |f x - f y| ≤ Mf * dist x y ^ (α : ℝ)) →
      ∀ x ∈ ball (interiorCentre m) (1 / 4),
        ‖fderiv ℝ u x‖ ≤ C * (M₀ + Mf) ∧ ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (M₀ + Mf) ∧
        ∀ y ∈ ball (interiorCentre m) (1 / 4),
          ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤
            C * (M₀ + Mf) * dist x y ^ (α : ℝ) := by
  obtain ⟨CW, hCW', hW⟩ := exists_dirichletRemoval hα0 hα1 m
  have hCW : 0 ≤ CW := hCW'.le
  set d := finrank ℝ (EuclideanSpace ℝ (Fin (m + 1)))
  set Ck : ℕ → ℝ := fun k ↦ (2 ^ (d + 1) * d * k / (1 / 4)) ^ k with hCk
  have hCk0 : ∀ k, 0 ≤ Ck k := fun k ↦ by positivity
  set S := Ck 1 + Ck 2 + Ck 3
  have hS : 0 ≤ S := by have := hCk0 1; have := hCk0 2; have := hCk0 3; positivity
  refine ⟨S * (1 + CW) + CW, by positivity, ?_⟩
  intro u f M₀ Mf hM₀ hMf hu hΔ hu0 hf0 hfα
  set U : Set (EuclideanSpace ℝ (Fin (m + 1))) := ball 0 1 ∩ {x | 0 < x (Fin.last m)} with hU_def
  have hUo : IsOpen U := isOpen_ball_inter_lt 0 1 0
  have hfH : HolderOnWith Mf.toNNReal α f U := HolderOnWith.of_dist_le fun x hx y hy ↦ by
    rw [Real.dist_eq, Real.coe_toNNReal _ hMf]; exact hfα x hx y hy
  obtain ⟨w, -, hwcd, hwΔ, -, hwb, hwH⟩ := hW hMf hf0 hfH
  have hCWM : 0 ≤ CW * Mf := mul_nonneg hCW hMf
  have hzh : HarmonicOnNhd (u - w) U := harmonicOnNhd_sub_of_laplacian_eq hUo hu hwcd hΔ hwΔ
  have hzA : AnalyticOnNhd ℝ (u - w) U := hzh.analyticOnNhd
  set M := M₀ + CW * Mf
  have hzM : ∀ y ∈ U, ‖(u - w) y‖ ≤ M := fun y hy ↦ by
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add (hu0 y hy) (hwb y hy).1)
  have hsub : ball (interiorCentre m) (1 / 4) ⊆ U :=
    (ball_subset_ball (by norm_num)).trans ball_interiorCentre_subset
  -- Interior derivative estimates for the harmonic function `u - w`.
  have hk : ∀ k, ∀ x ∈ ball (interiorCentre m) (1 / 4),
      ‖iteratedFDeriv ℝ k (u - w) x‖ ≤ Ck k * M := by
    intro k x hx
    have hb : ball x (1 / 4) ⊆ U := by
      refine Subset.trans ?_ ball_interiorCentre_subset
      intro y hy
      rw [mem_ball] at hx hy ⊢
      linarith [dist_triangle y x (interiorCentre m)]
    exact (hzh.mono hb).norm_iteratedFDeriv_le_of_norm_le (fun y hy ↦ hzM y (hb hy))
      (by norm_num) k
  have hM : M ≤ (1 + CW) * (M₀ + Mf) := by nlinarith [mul_nonneg hCW hM₀]
  have hMn : 0 ≤ M := by positivity
  have hCkM : ∀ k, k = 1 ∨ k = 2 ∨ k = 3 → Ck k * M ≤ S * (1 + CW) * (M₀ + Mf) := by
    intro k hk'
    have h1 : Ck k ≤ S := by
      have := hCk0 1; have := hCk0 2; have := hCk0 3
      rcases hk' with rfl | rfl | rfl <;> simp only [S] <;> linarith
    calc Ck k * M ≤ S * ((1 + CW) * (M₀ + Mf)) := mul_le_mul h1 hM hMn hS
      _ = _ := by ring
  have hWK : CW * Mf ≤ CW * (M₀ + Mf) := mul_le_mul_of_nonneg_left (by linarith) hCW
  have huzw : u = (u - w) + w := (sub_add_cancel u w).symm
  have hcz : ∀ x ∈ U, ContDiffAt ℝ 2 (u - w) x := fun x hx ↦
    (hu.contDiffAt (hUo.mem_nhds hx)).sub (hwcd.contDiffAt (hUo.mem_nhds hx))
  have hcw : ∀ x ∈ U, ContDiffAt ℝ 2 w x := fun x hx ↦ hwcd.contDiffAt (hUo.mem_nhds hx)
  have hD2 : ∀ x ∈ U, iteratedFDeriv ℝ 2 u x =
      iteratedFDeriv ℝ 2 (u - w) x + iteratedFDeriv ℝ 2 w x := fun x hx ↦ by
    conv_lhs => rw [huzw]
    exact iteratedFDeriv_add_apply (hcz x hx) (hcw x hx)
  intro x hx
  have hxU := hsub hx
  refine ⟨?_, ?_, fun y hy ↦ ?_⟩
  · have e : fderiv ℝ u x = fderiv ℝ (u - w) x + fderiv ℝ w x := by
      conv_lhs => rw [huzw]
      exact fderiv_add ((hcz x hxU).differentiableAt two_ne_zero)
        ((hcw x hxU).differentiableAt two_ne_zero)
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 := hk 1 x hx
    rw [norm_iteratedFDeriv_one] at h1
    have h2 := (hwb x hxU).2.1
    have h3 := hCkM 1 (by simp)
    nlinarith
  · rw [hD2 x hxU]
    refine (norm_add_le _ _).trans ?_
    have h1 := hk 2 x hx
    have h2 := (hwb x hxU).2.2
    have h3 := hCkM 2 (by simp)
    nlinarith
  · have hyU := hsub hy
    rw [hD2 x hxU, hD2 y hyU]
    -- The Lipschitz bound for `D²(u - w)` from the bound on `D³(u - w)`.
    have hlip : ‖iteratedFDeriv ℝ 2 (u - w) x - iteratedFDeriv ℝ 2 (u - w) y‖ ≤
        Ck 3 * M * ‖x - y‖ :=
      (convex_ball (interiorCentre m) (1 / 4)).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz ↦ ((hzA.iteratedFDeriv 2) z (hsub hz)).differentiableAt)
        (fun z hz ↦ by rw [norm_fderiv_iteratedFDeriv]; exact hk 3 z hz) hy hx
    have hdist : dist x y < 1 := by
      have := dist_triangle x (interiorCentre m) y
      rw [dist_comm (interiorCentre m) y] at this
      linarith [mem_ball.1 hx, mem_ball.1 hy]
    have hdα : dist x y ≤ dist x y ^ (α : ℝ) :=
      Real.self_le_rpow_of_le_one dist_nonneg hdist.le (by exact_mod_cast hα1.le)
    have hw3 := hwH.dist_le hxU hyU
    rw [dist_eq_norm, Real.coe_toNNReal _ hCWM] at hw3
    rw [← dist_eq_norm x y] at hlip
    have hd : 0 ≤ dist x y ^ (α : ℝ) := by positivity
    have e : iteratedFDeriv ℝ 2 (u - w) x + iteratedFDeriv ℝ 2 w x -
        (iteratedFDeriv ℝ 2 (u - w) y + iteratedFDeriv ℝ 2 w y) =
        (iteratedFDeriv ℝ 2 (u - w) x - iteratedFDeriv ℝ 2 (u - w) y) +
          (iteratedFDeriv ℝ 2 w x - iteratedFDeriv ℝ 2 w y) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h3 := hCkM 3 (by simp)
    have h4 : Ck 3 * M * dist x y ≤ Ck 3 * M * dist x y ^ (α : ℝ) :=
      mul_le_mul_of_nonneg_left hdα (mul_nonneg (hCk0 3) hMn)
    have h5 := mul_le_mul_of_nonneg_right h3 hd
    have h6 := mul_le_mul_of_nonneg_right hWK hd
    nlinarith

end ReactionDiffusionLib.ObliqueProblem.Thm626
