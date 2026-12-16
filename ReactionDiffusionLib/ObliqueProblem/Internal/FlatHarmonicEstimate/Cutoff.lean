/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Cutting off `C^{1,α}` boundary data

Let `χ` be a fixed smooth function on `ℝ^m` with `0 ≤ χ ≤ 1`, `χ = 1` on `B̄_{3/4}` and
`χ = 0` outside `B_{7/8}`. If `ψ ∈ C¹(B₁)` satisfies `|ψ| ≤ K`, `‖Dψ‖ ≤ K` and
`‖Dψ(x) - Dψ(y)‖ ≤ K ‖x - y‖^α` on `B₁` (`0 < α ≤ 1`), then `g = χ ψ` (extended by zero) is
`C¹` on all of `ℝ^m` and satisfies the same three bounds with `K` replaced by `C K`, where `C`
depends only on `m`.

## The argument

On `B₁`, `Dg = χ Dψ + ψ Dχ`; outside `B̄_{7/8}`, `g` vanishes near every point. For two points
at distance `d < 1/16`, either both lie in `B₁` and the product rule together with the Lipschitz
bounds for `χ`, `Dχ` and `ψ` gives the bound (using `d ≤ d^α`), or both lie outside `B̄_{7/8}`
and `Dg` vanishes at both. For `d ≥ 1/16` the sup bound for `Dg` suffices.
-/

public section

open Metric Set Filter Topology

namespace ReactionDiffusionLib.ObliqueProblem

variable {m : ℕ}

/-- The fixed cut-off on `ℝ^m`: a smooth bump equal to `1` on `B̄_{3/4}` and `0` outside
`B_{7/8}`. -/
@[expose] noncomputable def flatCutoff (m : ℕ) : EuclideanSpace ℝ (Fin m) → ℝ :=
  ((⟨3 / 4, 7 / 8, by norm_num, by norm_num⟩ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m))) :
    EuclideanSpace ℝ (Fin m) → ℝ)

theorem contDiff_flatCutoff {n : ℕ∞} : ContDiff ℝ n (flatCutoff m) :=
  ContDiffBump.contDiff _

theorem flatCutoff_eq_one {x : EuclideanSpace ℝ (Fin m)} (hx : ‖x‖ ≤ 3 / 4) :
    flatCutoff m x = 1 :=
  ContDiffBump.one_of_mem_closedBall _ (by rwa [mem_closedBall_zero_iff])

theorem flatCutoff_eq_zero {x : EuclideanSpace ℝ (Fin m)} (hx : 7 / 8 ≤ ‖x‖) :
    flatCutoff m x = 0 :=
  ContDiffBump.zero_of_le_dist _ (by rwa [dist_zero_right])

theorem flatCutoff_nonneg (x : EuclideanSpace ℝ (Fin m)) : 0 ≤ flatCutoff m x :=
  ContDiffBump.nonneg _

theorem flatCutoff_le_one (x : EuclideanSpace ℝ (Fin m)) : flatCutoff m x ≤ 1 :=
  ContDiffBump.le_one _

theorem hasCompactSupport_flatCutoff : HasCompactSupport (flatCutoff m) :=
  ContDiffBump.hasCompactSupport _

/-- Near a point outside `B̄_{7/8}`, the cut-off times any function vanishes. -/
private theorem flatCutoff_mul_eventuallyEq_zero (ψ : EuclideanSpace ℝ (Fin m) → ℝ)
    {x : EuclideanSpace ℝ (Fin m)} (hx : 7 / 8 < ‖x‖) :
    (fun y ↦ flatCutoff m y * ψ y) =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
    (show x ∈ {y : EuclideanSpace ℝ (Fin m) | 7 / 8 < ‖y‖} from hx)] with y hy
  rw [flatCutoff_eq_zero (le_of_lt hy), zero_mul]

/-- **Cutting off `C^{1,α}` data.** For `0 < α ≤ 1` there is `C = C(m) ≥ 0` such that, if
`ψ ∈ C¹(B₁)` satisfies `|ψ| ≤ K`, `‖Dψ‖ ≤ K` and `‖Dψ(x) - Dψ(y)‖ ≤ K ‖x - y‖^α` on `B₁`, then
`g = χ ψ` is `C¹` on `ℝ^m` with `|g| ≤ C K`, `‖Dg‖ ≤ C K` and
`‖Dg(x) - Dg(y)‖ ≤ C K ‖x - y‖^α` everywhere. -/
theorem exists_flatCutoff_mul_bounds (m : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ψ : EuclideanSpace ℝ (Fin m) → ℝ) (K : ℝ),
      ContDiffOn ℝ 1 ψ (ball 0 1) → (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1, |ψ x| ≤ K) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1, ‖fderiv ℝ ψ x‖ ≤ K) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1,
        ‖fderiv ℝ ψ x - fderiv ℝ ψ y‖ ≤ K * ‖x - y‖ ^ α) →
      ContDiff ℝ 1 (fun x ↦ flatCutoff m x * ψ x) ∧
        (∀ x, |flatCutoff m x * ψ x| ≤ C * K) ∧
        (∀ x, ‖fderiv ℝ (fun x ↦ flatCutoff m x * ψ x) x‖ ≤ C * K) ∧
        ∀ x y, ‖fderiv ℝ (fun x ↦ flatCutoff m x * ψ x) x -
          fderiv ℝ (fun x ↦ flatCutoff m x * ψ x) y‖ ≤ C * K * ‖x - y‖ ^ α := by
  set χ := flatCutoff m
  have hχ : ContDiff ℝ 2 χ := contDiff_flatCutoff (n := 2)
  have hDχc : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv (by norm_num)
  have hDχ1 : ContDiff ℝ 1 (fderiv ℝ χ) := hχ.fderiv_right (m := 1) (by norm_num)
  have hcs : HasCompactSupport (fderiv ℝ χ) :=
    (hasCompactSupport_flatCutoff (m := m)).fderiv (𝕜 := ℝ)
  have hcs1 : HasCompactSupport (fun x ↦ ‖fderiv ℝ χ x‖) := hcs.norm
  have hc1 : Continuous (fun x ↦ ‖fderiv ℝ χ x‖) := hDχc.norm
  obtain ⟨A, hA'⟩ := hc1.bounded_above_of_compact_support hcs1
  obtain ⟨B', hB'⟩ := hDχ1.lipschitzWith_of_hasCompactSupport hcs one_ne_zero
  set B : ℝ := (B' : ℝ)
  have hA : ∀ x, ‖fderiv ℝ χ x‖ ≤ A := fun x ↦ (le_abs_self _).trans (hA' x)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hB0 : 0 ≤ B := B'.2
  have hχlip : ∀ x y, |χ x - χ y| ≤ A * ‖x - y‖ := fun x y ↦ by
    rw [← Real.norm_eq_abs]
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hχ.differentiable (by norm_num)) z) (fun z _ ↦ hA z) (mem_univ y) (mem_univ x)
  have hDχlip : ∀ x y, ‖fderiv ℝ χ x - fderiv ℝ χ y‖ ≤ B * ‖x - y‖ := fun x y ↦ by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact hB'.dist_le_mul x y
  refine ⟨34 * (1 + A + B), by positivity, fun ψ K hψ hK0 hK1 hKα ↦ ?_⟩
  have hK : 0 ≤ K := (abs_nonneg _).trans (hK0 0 (mem_ball_self one_pos))
  set g : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦ χ x * ψ x with hg
  have hψd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1, ContDiffAt ℝ 1 ψ x := fun x hx ↦
    hψ.contDiffAt (isOpen_ball.mem_nhds hx)
  have hψlip : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1,
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1, |ψ x - ψ y| ≤ K * ‖x - y‖ := by
    intro x hx y hy
    rw [← Real.norm_eq_abs]
    exact (convex_ball 0 1).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ (hψd z hz).differentiableAt one_ne_zero) hK1 hy hx
  -- The derivative of `g` inside `B₁` and outside `B̄_{7/8}`.
  have hDin : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1,
      fderiv ℝ g x = χ x • fderiv ℝ ψ x + ψ x • fderiv ℝ χ x := fun x hx ↦
    (((hχ.differentiable (by norm_num)) x).hasFDerivAt.mul
      ((hψd x hx).differentiableAt one_ne_zero).hasFDerivAt).fderiv
  have hDout : ∀ x : EuclideanSpace ℝ (Fin m), 7 / 8 < ‖x‖ → fderiv ℝ g x = 0 := fun x hx ↦ by
    rw [(flatCutoff_mul_eventuallyEq_zero ψ hx).fderiv_eq]
    exact fderiv_const_apply _
  have hcases : ∀ x : EuclideanSpace ℝ (Fin m), x ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1 ∨
      7 / 8 < ‖x‖ := fun x ↦ by
    rcases lt_or_ge ‖x‖ 1 with h | h
    · exact Or.inl (mem_ball_zero_iff.2 h)
    · exact Or.inr (by linarith)
  have hDbd : ∀ x, ‖fderiv ℝ g x‖ ≤ (1 + A) * K := fun x ↦ by
    rcases hcases x with hx | hx
    · rw [hDin x hx]
      have h1 : ‖χ x • fderiv ℝ ψ x‖ ≤ K := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (flatCutoff_nonneg x)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (flatCutoff_le_one x)).trans (hK1 x hx)
      have h2 : ‖ψ x • fderiv ℝ χ x‖ ≤ K * A := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hK0 x hx) (hA x) (norm_nonneg _) hK
      calc _ ≤ ‖χ x • fderiv ℝ ψ x‖ + ‖ψ x • fderiv ℝ χ x‖ := norm_add_le _ _
        _ ≤ (1 + A) * K := by linarith
    · rw [hDout x hx, norm_zero]
      positivity
  refine ⟨contDiff_iff_contDiffAt.2 fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rcases hcases x with hx | hx
    · exact (hχ.of_le (by norm_num)).contDiffAt.mul (hψd x hx)
    · exact contDiffAt_const.congr_of_eventuallyEq (flatCutoff_mul_eventuallyEq_zero ψ hx)
  · rcases hcases x with hx | hx
    · rw [abs_mul, abs_of_nonneg (flatCutoff_nonneg x)]
      calc χ x * |ψ x| ≤ 1 * K :=
            mul_le_mul (flatCutoff_le_one x) (hK0 x hx) (abs_nonneg _) zero_le_one
        _ ≤ 34 * (1 + A + B) * K := by nlinarith
    · rw [show χ x = 0 from flatCutoff_eq_zero hx.le, zero_mul, abs_zero]
      positivity
  · exact (hDbd x).trans (by nlinarith)
  · set d := ‖x - y‖
    have hd0 : 0 ≤ d := norm_nonneg _
    have hdα : 0 ≤ d ^ α := Real.rpow_nonneg hd0 α
    rcases lt_or_ge d (1 / 16) with hd | hd
    · rcases lt_or_ge ‖x‖ (15 / 16) with hx | hx
      · -- Both points lie in `B₁`.
        have hy : ‖y‖ < 1 := by
          have := norm_le_norm_add_norm_sub' y x
          rw [norm_sub_rev] at this
          linarith
        have hxB : x ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1 := mem_ball_zero_iff.2 (by linarith)
        have hyB : y ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1 := mem_ball_zero_iff.2 hy
        have hdle : d ≤ d ^ α := Real.self_le_rpow_of_le_one hd0 (by linarith) hα1
        rw [hDin x hxB, hDin y hyB]
        have e : χ x • fderiv ℝ ψ x + ψ x • fderiv ℝ χ x -
            (χ y • fderiv ℝ ψ y + ψ y • fderiv ℝ χ y) =
            (χ x - χ y) • fderiv ℝ ψ x + χ y • (fderiv ℝ ψ x - fderiv ℝ ψ y) +
              ((ψ x - ψ y) • fderiv ℝ χ x + ψ y • (fderiv ℝ χ x - fderiv ℝ χ y)) := by
          simp only [sub_smul, smul_sub]
          abel
        have e1 : ‖(χ x - χ y) • fderiv ℝ ψ x‖ ≤ A * d * K := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hχlip x y) (hK1 x hxB) (norm_nonneg _) (by positivity)
        have e2 : ‖χ y • (fderiv ℝ ψ x - fderiv ℝ ψ y)‖ ≤ K * d ^ α := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (flatCutoff_nonneg y)]
          exact (mul_le_of_le_one_left (norm_nonneg _) (flatCutoff_le_one y)).trans
            (hKα x hxB y hyB)
        have e3 : ‖(ψ x - ψ y) • fderiv ℝ χ x‖ ≤ K * d * A := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hψlip x hxB y hyB) (hA x) (norm_nonneg _) (by positivity)
        have e4 : ‖ψ y • (fderiv ℝ χ x - fderiv ℝ χ y)‖ ≤ K * (B * d) := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hK0 y hyB) (hDχlip x y) (norm_nonneg _) hK
        rw [e]
        calc _ ≤ ‖(χ x - χ y) • fderiv ℝ ψ x‖ + ‖χ y • (fderiv ℝ ψ x - fderiv ℝ ψ y)‖ +
              (‖(ψ x - ψ y) • fderiv ℝ χ x‖ + ‖ψ y • (fderiv ℝ χ x - fderiv ℝ χ y)‖) :=
              (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
          _ ≤ A * d * K + K * d ^ α + (K * d * A + K * (B * d)) := by linarith
          _ ≤ (2 * A + 1 + B) * K * d ^ α := by
              have h1 : A * d * K ≤ A * d ^ α * K := by gcongr
              have h2 : K * d * A ≤ K * d ^ α * A := by gcongr
              have h3 : K * (B * d) ≤ K * (B * d ^ α) := by gcongr
              nlinarith
          _ ≤ 34 * (1 + A + B) * K * d ^ α := by gcongr; linarith
      · -- Both points lie outside `B̄_{7/8}`.
        have hy : 7 / 8 < ‖y‖ := by
          have := norm_le_norm_add_norm_sub' x y
          linarith
        rw [hDout x (by linarith), hDout y hy, sub_zero, norm_zero]
        positivity
    · -- Far-apart points.
      have h16 : 1 / 16 ≤ d ^ α :=
        calc (1 / 16 : ℝ) = (1 / 16) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (1 / 16) ^ α := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hα1
          _ ≤ d ^ α := Real.rpow_le_rpow (by norm_num) hd hα0.le
      calc _ ≤ ‖fderiv ℝ g x‖ + ‖fderiv ℝ g y‖ := norm_sub_le _ _
        _ ≤ (1 + A) * K + (1 + A) * K := add_le_add (hDbd x) (hDbd y)
        _ = 32 * ((1 + A) * K) * (1 / 16) := by ring
        _ ≤ 32 * ((1 + A) * K) * d ^ α := by gcongr
        _ ≤ 34 * (1 + A + B) * K * d ^ α := by
            have : 0 ≤ K * d ^ α := by positivity
            nlinarith

end ReactionDiffusionLib.ObliqueProblem
