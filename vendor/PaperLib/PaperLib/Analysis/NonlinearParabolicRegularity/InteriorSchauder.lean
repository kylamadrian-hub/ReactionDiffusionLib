-- Modified for ReactionDiffusionLib (2026-12-31): the constants `timeCutoff*` of this module are
-- renamed `timeCutoffNP*` (see vendor/PaperLib/README.md, Local modifications).
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain

import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicCutoffs
import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicInterpolation
import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicLocalization
import PaperLib.Analysis.NonlinearParabolicRegularity.QuasilinearBarrier
import PaperLib.Analysis.ParabolicEllipticSchauder.ParabolicEstimate.Basic

/-!
# Local Interior Linear Parabolic Schauder Estimate

Establishes the local interior `C^{2,α}` a priori estimate `linear_parabolic_schauder_interior` on
the unit backward parabolic cylinder `Q_{1/2} ⊂ Q_{3/4}` for smooth solutions of
`∂_t u - a^{ij} ∂_i∂_j u - b^i ∂_i u - c u = f` with uniformly parabolic `C^{0,α}` coefficients.

Also exports two reusable helpers shared with boundary Schauder estimates:
- `parabolicDist_pos_of_ne`: strict positivity of `parabolicDist` on distinct space-time points.
- `c2_bounds_of_holder_semis`: converts `Q_{5/8} ∩ K` value and `D²u, ∂_t u` Hölder bounds into
  all six `C^{2,α}` bounds on `Q_{1/2} ∩ K` for any convex cone `K`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Set Metric Function Filter Topology TauCeti ParabolicSpaceTime
open scoped NNReal ContDiff RealInnerProductSpace

section InteriorSchauder

variable {n : ℕ}

private local instance : NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := inferInstance
private local instance : NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := inferInstance
private local instance :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  inferInstance
private local instance :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  inferInstance

/-! ### Section 1: Shared parabolic distance and `C^{2,α}` interpolation helpers -/

/-- Distinct space-time points have strictly positive parabolic distance. -/
lemma parabolicDist_pos_of_ne {z₁ z₂ : EuclideanSpace ℝ (Fin n) × ℝ} (hne : z₁ ≠ z₂) :
    0 < parabolicDist z₁ z₂ := by
  rw [parabolicDist_def]
  by_contra hle
  have h0 : ‖z₁.1 - z₂.1‖ + Real.sqrt |z₁.2 - z₂.2| ≤ 0 := le_of_not_gt hle
  have h1 : 0 ≤ ‖z₁.1 - z₂.1‖ := norm_nonneg _
  have h2 : 0 ≤ Real.sqrt |z₁.2 - z₂.2| := Real.sqrt_nonneg _
  have hx0 : z₁.1 = z₂.1 := sub_eq_zero.mp (norm_eq_zero.mp (by linarith))
  have ht0 : z₁.2 = z₂.2 :=
    sub_eq_zero.mp (abs_eq_zero.mp ((Real.sqrt_eq_zero (abs_nonneg _)).mp (by linarith)))
  exact hne (Prod.ext hx0 ht0)

/-- Deduces all six `C^{2,α}` sup and Hölder bounds on `(closedBall 0 (1/2) ∩ K) × [-1/4, 0]`
from value bound `M₀ ≤ S` and `D²u`, `∂_t u` Hölder bounds `C_mid * S` on
`(closedBall 0 (5/8) ∩ K) × [-(5/8)², 0]` for any convex cone `K`. -/
theorem c2_bounds_of_holder_semis {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_conv : Convex ℝ K)
    (hK_cone : ∀ x ∈ K, ∀ v ∈ K, ∀ s ≥ (0 : ℝ), x + s • v ∈ K)
    (hK_half : ∀ v : EuclideanSpace ℝ (Fin n), v ∈ K ∨ -v ∈ K)
    {α : ℝ≥0} (hα1 : α < 1) {C_mid M₀ S : ℝ}
    (hCmid : 0 ≤ C_mid) (hM₀ : 0 ≤ M₀) (hS : 0 ≤ S) (hM₀_le : M₀ ≤ S)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_cd : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (5 / 8) ∩ K,
      ∀ t ∈ Icc (-(5 / 8 : ℝ) ^ 2) 0, ContDiffAt ℝ 3 (uncurry u) (x, t))
    (hu_bd : ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (5 / 8) ∩ K) ×ˢ
        Icc (-(5 / 8 : ℝ) ^ 2) 0,
      |u z.1 z.2| ≤ M₀)
    (hH2_bd : ∀ z₁ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (5 / 8) ∩ K) ×ˢ
        Icc (-(5 / 8 : ℝ) ^ 2) 0,
      ∀ z₂ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (5 / 8) ∩ K) ×ˢ Icc (-(5 / 8 : ℝ) ^ 2) 0,
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z₁.2)) z₁.1 -
        fderiv ℝ (fderiv ℝ (fun y ↦ u y z₂.2)) z₂.1‖ ≤ C_mid * S * parabolicDist z₁ z₂ ^ (α : ℝ))
    (hHt_bd : ∀ z₁ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (5 / 8) ∩ K) ×ˢ
        Icc (-(5 / 8 : ℝ) ^ 2) 0,
      ∀ z₂ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (5 / 8) ∩ K) ×ˢ Icc (-(5 / 8 : ℝ) ^ 2) 0,
      |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2| ≤ C_mid * S * parabolicDist z₁ z₂ ^ (α : ℝ)) :
    let Q12 : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
      (closedBall 0 (1 / 2) ∩ K) ×ˢ Icc (-(1 / 2 : ℝ) ^ 2) 0
    let B : ℝ := 500000 * (C_mid + 1) * S
    (∀ z ∈ Q12, ‖fderiv ℝ (fun y ↦ u y z.2) z.1‖ ≤ B) ∧
    (∀ z ∈ Q12, ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z.2)) z.1‖ ≤ B) ∧
    (∀ z ∈ Q12, |deriv (u z.1) z.2| ≤ B) ∧
    (∀ z₁ ∈ Q12, ∀ z₂ ∈ Q12,
      ‖fderiv ℝ (fun y ↦ u y z₁.2) z₁.1 - fderiv ℝ (fun y ↦ u y z₂.2) z₂.1‖ ≤
        B * parabolicDist z₁ z₂ ^ (α : ℝ)) ∧
    (∀ z₁ ∈ Q12, ∀ z₂ ∈ Q12,
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z₁.2)) z₁.1 -
        fderiv ℝ (fderiv ℝ (fun y ↦ u y z₂.2)) z₂.1‖ ≤
        B * parabolicDist z₁ z₂ ^ (α : ℝ)) ∧
    (∀ z₁ ∈ Q12, ∀ z₂ ∈ Q12,
      |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2| ≤
        B * parabolicDist z₁ z₂ ^ (α : ℝ)) := by
  intro Q12 B
  have hα₀ : (0 : ℝ) ≤ (α : ℝ) := NNReal.coe_nonneg α
  have hα₁ : (α : ℝ) ≤ 1 := by exact_mod_cast hα1.le
  have hQ12_sub_58 : Q12 ⊆ (closedBall 0 (5 / 8) ∩ K) ×ˢ Icc (-(5 / 8 : ℝ) ^ 2) 0 := fun z hz ↦
    ⟨⟨closedBall_subset_closedBall (by norm_num) hz.1.1, hz.1.2⟩, ⟨by linarith [hz.2.1], hz.2.2⟩⟩
  have hDu_ray : ∀ {ρ₁ L : ℝ}, 0 < ρ₁ → ρ₁ + L ≤ 5 / 8 →
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ₁ ∩ K,
      ∀ v ∈ K, ‖v‖ ≤ 1 → ∀ t ∈ Icc (-(5 / 8 : ℝ) ^ 2) 0,
      ∀ s ∈ Icc (0 : ℝ) L,
        HasDerivWithinAt (fun τ ↦ u (x + τ • v) t)
          (fderiv ℝ (fun y ↦ u y t) (x + s • v) v) (Icc 0 L) s := by
    intro ρ₁ L _ hsum x hx v hvK hv t ht s hs
    have hpt : x + s • v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (5 / 8) ∩ K := by
      refine ⟨?_, hK_cone x hx.2 v hvK s hs.1⟩
      rw [mem_closedBall_zero_iff]
      calc ‖x + s • v‖ ≤ ‖x‖ + ‖s • v‖ := norm_add_le _ _
        _ = ‖x‖ + s * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hs.1]
        _ ≤ ρ₁ + L * 1 := add_le_add (mem_closedBall_zero_iff.mp hx.1)
            (mul_le_mul hs.2 hv (norm_nonneg v) (by linarith [hs.1, hs.2]))
        _ ≤ 5 / 8 := by linarith
    have hfd : HasFDerivAt (fun y ↦ u y t) (fderiv ℝ (fun y ↦ u y t) (x + s • v)) (x + s • v) :=
      ((contDiffAt_space_of_uncurry (hu_cd _ hpt t ht)).differentiableAt (by decide)).hasFDerivAt
    have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • v) v s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_add x
    exact (hfd.comp_hasDerivAt s hline).hasDerivWithinAt
  have hD2u_ray : ∀ {ρ₁ L : ℝ}, 0 < ρ₁ → ρ₁ + L ≤ 5 / 8 →
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ₁ ∩ K,
      ∀ v wv : EuclideanSpace ℝ (Fin n), wv ∈ K → ‖wv‖ ≤ 1 →
      ∀ t ∈ Icc (-(5 / 8 : ℝ) ^ 2) 0, ∀ s ∈ Icc (0 : ℝ) L,
        HasDerivWithinAt (fun τ ↦ fderiv ℝ (fun y ↦ u y t) (x + τ • wv) v)
          (fderiv ℝ (fderiv ℝ (fun y ↦ u y t)) (x + s • wv) wv v) (Icc 0 L) s := by
    intro ρ₁ L _ hsum x hx v wv hwvK hwv t ht s hs
    have hpt : x + s • wv ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (5 / 8) ∩ K := by
      refine ⟨?_, hK_cone x hx.2 wv hwvK s hs.1⟩
      rw [mem_closedBall_zero_iff]
      calc ‖x + s • wv‖ ≤ ‖x‖ + ‖s • wv‖ := norm_add_le _ _
        _ = ‖x‖ + s * ‖wv‖ := by rw [norm_smul, Real.norm_of_nonneg hs.1]
        _ ≤ ρ₁ + L * 1 := add_le_add (mem_closedBall_zero_iff.mp hx.1)
            (mul_le_mul hs.2 hwv (norm_nonneg wv) (by linarith [hs.1, hs.2]))
        _ ≤ 5 / 8 := by linarith
    have hfd2 : HasFDerivAt (fderiv ℝ (fun y ↦ u y t))
        (fderiv ℝ (fderiv ℝ (fun y ↦ u y t)) (x + s • wv)) (x + s • wv) :=
      (((contDiffAt_space_of_uncurry (hu_cd _ hpt t ht)).fderiv_right (m := 2)
        (by decide)).differentiableAt (by decide)).hasFDerivAt
    have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • wv) wv s := by
      simpa using ((hasDerivAt_id s).smul_const wv).const_add x
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (x + s • wv) hfd2
    exact (hcomp.comp_hasDerivAt s hline).hasDerivWithinAt
  have hD2_916 : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (9 / 16) ∩ K,
      ∀ t ∈ Icc (-(9 / 16 : ℝ) ^ 2) 0,
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y t)) x‖ ≤ (4096 + C_mid) * S := fun x hx t ht ↦ by
    have h1 := interp_hess_sup hK_cone hK_half (r := 9 / 16) (R := 5 / 8) (h := 1 / 32)
      (α := (α : ℝ)) (M₀ := M₀) (H₂ := C_mid * S)
      (u := u) (Du := fun y s ↦ fderiv ℝ (fun z ↦ u z s) y)
      (D2u := fun y s ↦ fderiv ℝ (fderiv ℝ (fun z ↦ u z s)) y)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hα₀ hM₀ (by positivity)
      (fun y hy v hvK hv s hs τ hτ ↦ hDu_ray (by norm_num) (by norm_num)
        y hy v hvK hv s ⟨by linarith [hs.1], hs.2⟩ τ hτ)
      (fun y hy v _ _ wv hwvK hwv s hs τ hτ ↦ hD2u_ray (by norm_num) (by norm_num)
        y hy v wv hwvK hwv s ⟨by linarith [hs.1], hs.2⟩ τ hτ)
      (fun y hy s hs ↦ hu_bd (y, s) ⟨hy, hs⟩) hH2_bd hx ht
    have hpow : (2 * (1 / 32 : ℝ)) ^ (α : ℝ) ≤ 1 := by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow (by norm_num) (by norm_num : (2 * (1 / 32 : ℝ)) ≤ 1) hα₀
    have h2 : C_mid * S * (2 * (1 / 32 : ℝ)) ^ (α : ℝ) ≤ C_mid * S :=
      mul_le_of_le_one_right (by positivity) hpow
    have h3 : 4 * M₀ / (1 / 32 : ℝ) ^ 2 ≤ 4096 * S := by
      have : 4 * M₀ / (1 / 32 : ℝ) ^ 2 = 4096 * M₀ := by ring
      rw [this]; linarith
    linarith
  have hut_916 : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (9 / 16) ∩ K,
      ∀ t ∈ Icc (-(9 / 16 : ℝ) ^ 2) 0,
      |deriv (u x) t| ≤ (2048 + C_mid) * S := fun x hx t ht ↦ by
    have h1 := interp_time_sup (K := K) (r := 9 / 16) (R := 5 / 8) (h := 1 / 32)
      (α := (α : ℝ)) (M₀ := M₀) (H_t := C_mid * S)
      (u := u) (ut := fun y s ↦ deriv (u y) s)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hα₀ (by positivity)
      (fun y hy s hs ↦ ((contDiffAt_time_of_uncurry
        (hu_cd y ⟨closedBall_subset_closedBall (by norm_num) hy.1, hy.2⟩ s hs)).differentiableAt
        (by decide)).hasDerivAt.hasDerivWithinAt)
      (fun y hy s hs ↦ hu_bd (y, s) ⟨hy, hs⟩) hHt_bd hx ht
    have hpow : (1 / 32 : ℝ) ^ (α : ℝ) ≤ 1 := by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow (by norm_num) (by norm_num : (1 / 32 : ℝ) ≤ 1) hα₀
    have h2 : C_mid * S * (1 / 32 : ℝ) ^ (α : ℝ) ≤ C_mid * S :=
      mul_le_of_le_one_right (by positivity) hpow
    have h3 : 2 * M₀ / (1 / 32 : ℝ) ^ 2 ≤ 2048 * S := by
      have : 2 * M₀ / (1 / 32 : ℝ) ^ 2 = 2048 * M₀ := by ring
      rw [this]; linarith
    linarith
  have hDu_12 : ∀ z ∈ Q12, ‖fderiv ℝ (fun y ↦ u y z.2) z.1‖ ≤ (288 + C_mid) * S := fun z hz ↦ by
    have h1 := interp_grad_sup hK_cone hK_half (r := 1 / 2) (R := 9 / 16) (h := 1 / 16)
      (M₀ := M₀) (M₂ := (4096 + C_mid) * S)
      (u := u) (Du := fun y s ↦ fderiv ℝ (fun z ↦ u z s) y)
      (D2u := fun y s ↦ fderiv ℝ (fderiv ℝ (fun z ↦ u z s)) y)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hM₀ (by positivity)
      (fun y hy v hvK hv s hs τ hτ ↦ hDu_ray (by norm_num) (by norm_num)
        y hy v hvK hv s ⟨by linarith [hs.1], hs.2⟩ τ hτ)
      (fun y hy v hvK hv s hs τ hτ ↦ hD2u_ray (by norm_num) (by norm_num)
        y hy v v hvK hv s ⟨by linarith [hs.1], hs.2⟩ τ hτ)
      (fun y hy s hs ↦ hu_bd (y, s) ⟨⟨closedBall_subset_closedBall (by norm_num) hy.1, hy.2⟩,
        ⟨by linarith [hs.1], hs.2⟩⟩)
      hD2_916 hz.1 hz.2
    have h2 : 2 * M₀ / (1 / 16 : ℝ) + (4096 + C_mid) * S * (1 / 16 : ℝ) ≤ (288 + C_mid) * S := by
      have : 2 * M₀ / (1 / 16 : ℝ) = 32 * M₀ := by ring
      rw [this]; nlinarith
    exact h1.trans h2
  have hDu_h_12 : ∀ z₁ ∈ Q12, ∀ z₂ ∈ Q12,
      ‖fderiv ℝ (fun y ↦ u y z₁.2) z₁.1 - fderiv ℝ (fun y ↦ u y z₂.2) z₂.1‖ ≤
        B * parabolicDist z₁ z₂ ^ (α : ℝ) := fun z₁ hz₁ z₂ hz₂ ↦ by
    have h1 := interp_grad_holder hK_conv hK_cone hK_half (r := 1 / 2) (R := 9 / 16) (h := 1 / 16)
      (α := (α : ℝ)) (M₁ := (288 + C_mid) * S) (M₂ := (4096 + C_mid) * S)
      (M_t := (2048 + C_mid) * S)
      (u := u) (Du := fun y s ↦ fderiv ℝ (fun z ↦ u z s) y)
      (D2u := fun y s ↦ fderiv ℝ (fderiv ℝ (fun z ↦ u z s)) y) (ut := fun y s ↦ deriv (u y) s)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hα₀ hα₁ (by positivity) (by positivity) (by positivity)
      (fun x hx v hvK hv t ht L hL s hs ↦ hDu_ray (by norm_num) (by linarith [hL.2])
        x hx v hvK hv t ⟨by linarith [ht.1], ht.2⟩ s hs)
      (fun x hx v hvK hv t ht L hL s hs ↦ hD2u_ray (by norm_num) (by linarith [hL.2])
        x hx v v hvK hv t ⟨by linarith [ht.1], ht.2⟩ s hs)
      (fun x hx y hy t ht wv θ hθ ↦ by
        have hconv : x + θ • (y - x) ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (5 / 8) ∩ K := by
          have heq : x + θ • (y - x) = (1 - θ) • x + θ • y := by
            rw [smul_sub, sub_smul, one_smul]; abel
          rw [heq]
          have hmem : (1 - θ) • x + θ • y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ∩ K :=
            ((convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)).inter hK_conv)
              hx hy (by linarith [hθ.2]) hθ.1 (by ring)
          exact ⟨closedBall_subset_closedBall (by norm_num) hmem.1, hmem.2⟩
        have hfd2 : HasFDerivAt (fderiv ℝ (fun z ↦ u z t))
            (fderiv ℝ (fderiv ℝ (fun z ↦ u z t)) (x + θ • (y - x))) (x + θ • (y - x)) :=
          (((contDiffAt_space_of_uncurry
            (hu_cd _ hconv t ⟨by linarith [ht.1], ht.2⟩)).fderiv_right (m := 2)
            (by decide)).differentiableAt (by decide)).hasFDerivAt
        have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) θ := by
          simpa using ((hasDerivAt_id θ).smul_const (y - x)).const_add x
        have hcomp := (ContinuousLinearMap.apply ℝ ℝ wv).hasFDerivAt.comp (x + θ • (y - x)) hfd2
        exact (hcomp.comp_hasDerivAt θ hline).hasDerivWithinAt)
      (fun x hx s hs ↦ ((contDiffAt_time_of_uncurry
        (hu_cd x ⟨closedBall_subset_closedBall (by norm_num) hx.1, hx.2⟩
          s ⟨by linarith [hs.1], hs.2⟩)).differentiableAt (by decide)).hasDerivAt.hasDerivWithinAt)
      (fun x hx t ht ↦ hDu_12 (x, t) ⟨hx, ht⟩) hD2_916 hut_916 hz₁ hz₂
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
    have hpow1 : (1 / 16 : ℝ) ^ (1 - (α : ℝ)) ≤ 1 := by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow (by norm_num) (by norm_num : (1 / 16 : ℝ) ≤ 1) (by linarith)
    have hpow2 : (1 / 16 : ℝ) ≤ (1 / 16 : ℝ) ^ (α : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (by norm_num)
        (by norm_num) hα₁
    have hdiv16 : 2 * ((288 + C_mid) * S) / (1 / 16 : ℝ) ^ (α : ℝ) ≤ 32 * ((288 + C_mid) * S) := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
      calc 2 * ((288 + C_mid) * S) = 32 * ((288 + C_mid) * S) * (1 / 16 : ℝ) := by ring
        _ ≤ 32 * ((288 + C_mid) * S) * (1 / 16 : ℝ) ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_left hpow2 (by positivity)
    have hterm2 : (3 * ((4096 + C_mid) * S) + 2 * ((2048 + C_mid) * S)) *
        (1 / 16 : ℝ) ^ (1 - (α : ℝ)) ≤ 3 * ((4096 + C_mid) * S) + 2 * ((2048 + C_mid) * S) :=
      mul_le_of_le_one_right (by positivity) hpow1
    dsimp only [B]; nlinarith
  have hCS_le : C_mid * S ≤ B := by dsimp only [B]; nlinarith
  refine ⟨fun z hz ↦ (hDu_12 z hz).trans (by dsimp only [B]; nlinarith),
    fun z hz ↦ (hD2_916 z.1 ⟨closedBall_subset_closedBall (by norm_num) hz.1.1, hz.1.2⟩ z.2
      ⟨by linarith [hz.2.1], hz.2.2⟩).trans (by dsimp only [B]; nlinarith),
    fun z hz ↦ (hut_916 z.1 ⟨closedBall_subset_closedBall (by norm_num) hz.1.1, hz.1.2⟩ z.2
      ⟨by linarith [hz.2.1], hz.2.2⟩).trans (by dsimp only [B]; nlinarith),
    hDu_h_12,
    fun z₁ hz₁ z₂ hz₂ ↦ (hH2_bd z₁ (hQ12_sub_58 hz₁) z₂ (hQ12_sub_58 hz₂)).trans
      (mul_le_mul_of_nonneg_right hCS_le (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)),
    fun z₁ hz₁ z₂ hz₂ ↦ (hHt_bd z₁ (hQ12_sub_58 hz₁) z₂ (hQ12_sub_58 hz₂)).trans
      (mul_le_mul_of_nonneg_right hCS_le (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))⟩

/-! ### Section 2: Commutator `C^{0,α}` norm bound for localized interior solutions -/

private lemma abs_add_three_le (x y z : ℝ) : |x + y + z| ≤ |x| + |y| + |z| :=
  (abs_add_le (x + y) z).trans (by linarith [abs_add_le x y])

private lemma euclideanParabolicOperatorL_eq_zero_of_derivs_zero {α : ℝ≥0} (hα1 : α ≤ 1)
    {a_ext : Fin n → Fin n → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0) ℝ}
    {b_ext : Fin n → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0) ℝ}
    {c_ext : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0) ℝ}
    {w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ (by norm_num : (-1 : ℝ) < 0)}
    {p : slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0}
    (hw0 : ParabolicC2HolderSpace.valueL w p = 0)
    (h10 : ParabolicC2HolderSpace.spatialFDerivL w p = 0)
    (h20 : ParabolicC2HolderSpace.spatialSecondFDerivL w p = 0)
    (h30 : ParabolicC2HolderSpace.timeDerivL w p = 0) :
    ParabolicC2HolderSpace.euclideanParabolicOperatorL hα1 a_ext b_ext c_ext w p = 0 := by
  rw [ParabolicC2HolderSpace.euclideanParabolicOperatorL_apply, hw0, h10, h20, h30]
  simp

private lemma pw_formula_on_cyl {α : ℝ≥0} (hα1 : α ≤ 1)
    {r_a r_b : ℝ} (hra : 0 < r_a) (hrab : r_a < r_b) (hrb : r_b ≤ 3 / 4)
    {a : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {b : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {c f u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {a_ext : Fin n → Fin n → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0) ℝ}
    {b_ext : Fin n → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0) ℝ}
    {c_ext : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0) ℝ}
    {w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ (by norm_num : (-1 : ℝ) < 0)}
    (hu_cd : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc (-1 : ℝ) 0,
      ContDiffAt ℝ 3 (uncurry u) z)
    (hext : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0,
      (p.1.space, p.1.time) ∈ closedBall 0 (3 / 4) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0 →
      (∀ i j, a_ext i j p = a i j p.1.space p.1.time) ∧
      (∀ i, b_ext i p = b i p.1.space p.1.time) ∧ c_ext p = c p.1.space p.1.time)
    (hpde : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
      ∀ t ∈ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      deriv (u x) t -
        ((∑ i, ∑ j, a i j x t * fderiv ℝ (fderiv ℝ (fun y ↦ u y t)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
         (∑ i, b i x t * fderiv ℝ (fun y ↦ u y t) x (EuclideanSpace.single i 1)) +
         c x t * u x t) = f x t)
    (hw : ∀ p, w p = if ‖p.1.space‖ < r_b
      then parabolicCutoff r_a r_b p.1.space p.1.time * u p.1.space p.1.time else 0)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0)
    (hx : ‖p.1.space‖ ≤ r_b) (ht : -r_b ^ 2 ≤ p.1.time) :
    ParabolicC2HolderSpace.euclideanParabolicOperatorL hα1 a_ext b_ext c_ext w p =
      spatialCutoff r_a r_b p.1.space * timeCutoffNP r_a r_b p.1.time * f p.1.space p.1.time +
      spatialCutoff r_a r_b p.1.space * deriv (timeCutoffNP r_a r_b) p.1.time *
        u p.1.space p.1.time -
      (∑ i, ∑ j, a i j p.1.space p.1.time * timeCutoffNP r_a r_b p.1.time *
        (fderiv ℝ (fderiv ℝ (spatialCutoff r_a r_b)) p.1.space (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) * u p.1.space p.1.time +
         fderiv ℝ (spatialCutoff r_a r_b) p.1.space (EuclideanSpace.single j 1) *
          fderiv ℝ (fun y ↦ u y p.1.time) p.1.space (EuclideanSpace.single i 1) +
         fderiv ℝ (spatialCutoff r_a r_b) p.1.space (EuclideanSpace.single i 1) *
          fderiv ℝ (fun y ↦ u y p.1.time) p.1.space (EuclideanSpace.single j 1))) -
      (∑ i, b i p.1.space p.1.time * timeCutoffNP r_a r_b p.1.time *
        (fderiv ℝ (spatialCutoff r_a r_b) p.1.space (EuclideanSpace.single i 1) *
          u p.1.space p.1.time)) := by
  let φ := spatialCutoff (n := n) r_a r_b
  let ψ := timeCutoffNP r_a r_b
  have hrb_lt_1 : r_b < 1 := by linarith
  have hrb_sq34 : r_b ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
    rw [sq, sq]; exact mul_le_mul hrb hrb (by linarith) (by norm_num)
  by_cases hx_lt : ‖p.1.space‖ < r_b
  · have hp_Q34 : (p.1.space, p.1.time) ∈
        closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0 :=
      ⟨mem_closedBall_zero_iff.mpr (hx.trans hrb), ⟨by linarith, (mem_slab.mp p.2).2⟩⟩
    obtain ⟨ha_eq, hb_eq, hc_eq⟩ := hext p hp_Q34
    obtain ⟨h1, h2, h3⟩ := localizeInterior_derivs_of_ball hrb_lt_1 hu_cd hw p hx_lt
    have hw_p : w p = φ p.1.space * ψ p.1.time * u p.1.space p.1.time := by
      rw [hw p]; simp only [hx_lt, ↓reduceIte, parabolicCutoff_apply, φ, ψ]
    have hpde_p := hpde p.1.space hp_Q34.1 p.1.time hp_Q34.2
    have hsum2 : (∑ i, ∑ j, a i j p.1.space p.1.time *
        (ψ p.1.time *
          (fderiv ℝ (fderiv ℝ φ) p.1.space (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) * u p.1.space p.1.time +
           fderiv ℝ φ p.1.space (EuclideanSpace.single j 1) *
            fderiv ℝ (fun y ↦ u y p.1.time) p.1.space (EuclideanSpace.single i 1) +
           fderiv ℝ φ p.1.space (EuclideanSpace.single i 1) *
            fderiv ℝ (fun y ↦ u y p.1.time) p.1.space (EuclideanSpace.single j 1) +
           φ p.1.space * fderiv ℝ (fderiv ℝ (fun y ↦ u y p.1.time)) p.1.space
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))) =
        (∑ i, ∑ j, a i j p.1.space p.1.time * ψ p.1.time *
          (fderiv ℝ (fderiv ℝ φ) p.1.space (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) * u p.1.space p.1.time +
           fderiv ℝ φ p.1.space (EuclideanSpace.single j 1) *
            fderiv ℝ (fun y ↦ u y p.1.time) p.1.space (EuclideanSpace.single i 1) +
           fderiv ℝ φ p.1.space (EuclideanSpace.single i 1) *
            fderiv ℝ (fun y ↦ u y p.1.time) p.1.space (EuclideanSpace.single j 1))) +
        φ p.1.space * ψ p.1.time *
          (∑ i, ∑ j, a i j p.1.space p.1.time *
            fderiv ℝ (fderiv ℝ (fun y ↦ u y p.1.time)) p.1.space
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum1 : (∑ i, b i p.1.space p.1.time *
        (ψ p.1.time *
          (fderiv ℝ φ p.1.space (EuclideanSpace.single i 1) * u p.1.space p.1.time +
           φ p.1.space *
            fderiv ℝ (fun y ↦ u y p.1.time) p.1.space (EuclideanSpace.single i 1)))) =
        (∑ i, b i p.1.space p.1.time * ψ p.1.time *
          (fderiv ℝ φ p.1.space (EuclideanSpace.single i 1) * u p.1.space p.1.time)) +
        φ p.1.space * ψ p.1.time *
          (∑ i, b i p.1.space p.1.time *
            fderiv ℝ (fun y ↦ u y p.1.time) p.1.space (EuclideanSpace.single i 1)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [ParabolicC2HolderSpace.euclideanParabolicOperatorL_apply, h3, hw_p, hc_eq]
    simp_rw [ha_eq, hb_eq, h1, h2]
    change φ p.1.space * deriv ψ p.1.time * u p.1.space p.1.time +
        φ p.1.space * ψ p.1.time * deriv (u p.1.space) p.1.time - _ = _
    rw [hsum2, hsum1, ← hpde_p]
    ring
  · have hout : (r_a + r_b) / 2 < ‖p.1.space‖ := (by linarith : (r_a + r_b) / 2 < r_b).trans_le
      (le_of_not_gt hx_lt)
    obtain ⟨hw0, h10, h20, h30⟩ := localizeInterior_eq_zero_of_out hra hrab hw p (Or.inl hout)
    have hφ_ev : φ =ᶠ[𝓝 p.1.space] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hout)
        fun y hy ↦ spatialCutoff_eq_zero hra hrab (le_of_lt hy)
    have hφ0 : φ p.1.space = 0 := hφ_ev.eq_of_nhds
    have hDφ0 : fderiv ℝ φ p.1.space = 0 := by rw [hφ_ev.fderiv_eq, fderiv_const_apply]
    have hD2φ0 : fderiv ℝ (fderiv ℝ φ) p.1.space = 0 := by
      have hev1 : fderiv ℝ φ =ᶠ[𝓝 p.1.space] fun _ ↦ 0 :=
        hφ_ev.fderiv.mono fun y hy ↦ by rw [hy, fderiv_const_apply]
      rw [hev1.fderiv_eq, fderiv_const_apply]
    rw [euclideanParabolicOperatorL_eq_zero_of_derivs_zero hα1 hw0 h10 h20 h30]
    change (0 : ℝ) = φ p.1.space * ψ p.1.time * f p.1.space p.1.time +
      φ p.1.space * deriv ψ p.1.time * u p.1.space p.1.time -
      (∑ i, ∑ j, a i j p.1.space p.1.time * ψ p.1.time *
        (fderiv ℝ (fderiv ℝ φ) p.1.space (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) * u p.1.space p.1.time +
         fderiv ℝ φ p.1.space (EuclideanSpace.single j 1) *
          fderiv ℝ (fun y ↦ u y p.1.time) p.1.space (EuclideanSpace.single i 1) +
         fderiv ℝ φ p.1.space (EuclideanSpace.single i 1) *
          fderiv ℝ (fun y ↦ u y p.1.time) p.1.space (EuclideanSpace.single j 1))) -
      (∑ i, b i p.1.space p.1.time * ψ p.1.time *
        (fderiv ℝ φ p.1.space (EuclideanSpace.single i 1) * u p.1.space p.1.time))
    rw [hφ0, hDφ0, hD2φ0]
    simp

/-- Pointwise supremum bound for the localized parabolic operator commutator. -/
theorem commutator_sup_point
    {δ K M_c M₀ M₁ M_f : ℝ} (hδ_pos : 0 < δ) (hK_pos : 0 ≤ K) (hM_c : 0 ≤ M_c)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {ψ : ℝ → ℝ}
    {a : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {b : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {z : EuclideanSpace ℝ (Fin n) × ℝ}
    (hφ_bd : |φ z.1| ≤ 1) (hψ_bd : |ψ z.2| ≤ 1)
    (hD1_bd : ∀ i, |fderiv ℝ φ z.1 (EuclideanSpace.single i 1)| ≤ K / δ)
    (hD2_bd : ∀ i j, |fderiv ℝ (fderiv ℝ φ) z.1 (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)| ≤ K / δ ^ 2)
    (hdt1_bd : |deriv ψ z.2| ≤ K / δ)
    (ha_bd : ∀ i j, |a i j z.1 z.2| ≤ M_c) (hb_bd : ∀ i, |b i z.1 z.2| ≤ M_c)
    (hf_bd : |f z.1 z.2| ≤ M_f) (hu_bd : |u z.1 z.2| ≤ M₀)
    (hDu_pt : ∀ i, |fderiv ℝ (fun y ↦ u y z.2) z.1 (EuclideanSpace.single i 1)| ≤ M₁) :
    let N : ℝ := n
    |φ z.1 * ψ z.2 * f z.1 z.2 + φ z.1 * deriv ψ z.2 * u z.1 z.2 -
      (∑ i, ∑ j, a i j z.1 z.2 * ψ z.2 *
        (fderiv ℝ (fderiv ℝ φ) z.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) * u z.1 z.2 +
         fderiv ℝ φ z.1 (EuclideanSpace.single j 1) *
          fderiv ℝ (fun y ↦ u y z.2) z.1 (EuclideanSpace.single i 1) +
         fderiv ℝ φ z.1 (EuclideanSpace.single i 1) *
          fderiv ℝ (fun y ↦ u y z.2) z.1 (EuclideanSpace.single j 1))) -
      (∑ i, b i z.1 z.2 * ψ z.2 *
        (fderiv ℝ φ z.1 (EuclideanSpace.single i 1) * u z.1 z.2))| ≤
      M_f + K * M₀ / δ + N ^ 2 * M_c * (K * M₀ / δ ^ 2 + 2 * K / δ * M₁) +
        N * M_c * (K * M₀ / δ) := by
  intro N
  have ht1 : |φ z.1 * ψ z.2 * f z.1 z.2| ≤ M_f := by
    rw [abs_mul, abs_mul]
    calc |φ z.1| * |ψ z.2| * |f z.1 z.2|
        ≤ 1 * 1 * M_f := mul_le_mul (mul_le_mul hφ_bd hψ_bd (abs_nonneg _) zero_le_one)
          hf_bd (abs_nonneg _) (by positivity)
      _ = M_f := by ring
  have ht2 : |φ z.1 * deriv ψ z.2 * u z.1 z.2| ≤ K * M₀ / δ := by
    rw [abs_mul, abs_mul]
    calc |φ z.1| * |deriv ψ z.2| * |u z.1 z.2|
        ≤ 1 * (K / δ) * M₀ := mul_le_mul (mul_le_mul hφ_bd hdt1_bd (abs_nonneg _) zero_le_one)
          hu_bd (abs_nonneg _) (by positivity)
      _ = K * M₀ / δ := by ring
  have ht3 : |∑ i, ∑ j, a i j z.1 z.2 * ψ z.2 *
      (fderiv ℝ (fderiv ℝ φ) z.1 (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) * u z.1 z.2 +
       fderiv ℝ φ z.1 (EuclideanSpace.single j 1) *
        fderiv ℝ (fun y ↦ u y z.2) z.1 (EuclideanSpace.single i 1) +
       fderiv ℝ φ z.1 (EuclideanSpace.single i 1) *
        fderiv ℝ (fun y ↦ u y z.2) z.1 (EuclideanSpace.single j 1))| ≤
      N ^ 2 * M_c * (K * M₀ / δ ^ 2 + 2 * K / δ * M₁) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hrow : ∀ i : Fin n, |∑ j, a i j z.1 z.2 * ψ z.2 *
        (fderiv ℝ (fderiv ℝ φ) z.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) * u z.1 z.2 +
         fderiv ℝ φ z.1 (EuclideanSpace.single j 1) *
          fderiv ℝ (fun y ↦ u y z.2) z.1 (EuclideanSpace.single i 1) +
         fderiv ℝ φ z.1 (EuclideanSpace.single i 1) *
          fderiv ℝ (fun y ↦ u y z.2) z.1 (EuclideanSpace.single j 1))| ≤
        N * (M_c * (K * M₀ / δ ^ 2 + 2 * K / δ * M₁)) := fun i ↦ by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j : Fin n, |a i j z.1 z.2 * ψ z.2 * _|
          ≤ ∑ _j : Fin n, M_c * (K * M₀ / δ ^ 2 + 2 * K / δ * M₁) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_mul]
            have ha1 : |a i j z.1 z.2| * |ψ z.2| ≤ M_c :=
              (mul_le_mul (ha_bd i j) hψ_bd (abs_nonneg _) hM_c).trans (by rw [mul_one])
            have hA := mul_le_mul (hD2_bd i j) hu_bd (abs_nonneg _) (by positivity)
            have hB := mul_le_mul (hD1_bd j) (hDu_pt i) (abs_nonneg _) (by positivity)
            have hC := mul_le_mul (hD1_bd i) (hDu_pt j) (abs_nonneg _) (by positivity)
            have hin : |fderiv ℝ (fderiv ℝ φ) z.1 (EuclideanSpace.single i 1)
                  (EuclideanSpace.single j 1) * u z.1 z.2 +
                fderiv ℝ φ z.1 (EuclideanSpace.single j 1) *
                  fderiv ℝ (fun y ↦ u y z.2) z.1 (EuclideanSpace.single i 1) +
                fderiv ℝ φ z.1 (EuclideanSpace.single i 1) *
                  fderiv ℝ (fun y ↦ u y z.2) z.1 (EuclideanSpace.single j 1)| ≤
                K * M₀ / δ ^ 2 + 2 * K / δ * M₁ := by
              refine (abs_add_three_le _ _ _).trans ?_
              rw [abs_mul, abs_mul, abs_mul]
              exact (add_le_add (add_le_add hA hB) hC).trans_eq (by ring)
            exact mul_le_mul ha1 hin (abs_nonneg _) hM_c
        _ = N * (M_c * (K * M₀ / δ ^ 2 + 2 * K / δ * M₁)) := by simp [N]
    calc ∑ i : Fin n, |_| ≤ ∑ _i : Fin n, N * (M_c * (K * M₀ / δ ^ 2 + 2 * K / δ * M₁)) :=
          Finset.sum_le_sum fun i _ ↦ hrow i
      _ = N ^ 2 * M_c * (K * M₀ / δ ^ 2 + 2 * K / δ * M₁) := by simp [N]; ring
  have ht4 : |∑ i, b i z.1 z.2 * ψ z.2 *
      (fderiv ℝ φ z.1 (EuclideanSpace.single i 1) * u z.1 z.2)| ≤ N * M_c * (K * M₀ / δ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin n, |_| ≤ ∑ _i : Fin n, M_c * (K * M₀ / δ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, abs_mul, abs_mul]
          have hb1 : |b i z.1 z.2| * |ψ z.2| ≤ M_c :=
            (mul_le_mul (hb_bd i) hψ_bd (abs_nonneg _) hM_c).trans (by rw [mul_one])
          have hin : |fderiv ℝ φ z.1 (EuclideanSpace.single i 1)| * |u z.1 z.2| ≤ K * M₀ / δ :=
            (mul_le_mul (hD1_bd i) hu_bd (abs_nonneg _) (by positivity)).trans_eq (by ring)
          exact mul_le_mul hb1 hin (by positivity) hM_c
      _ = N * M_c * (K * M₀ / δ) := by simp [N]; ring
  have htri : ∀ x₁ x₂ x₃ x₄ : ℝ, |x₁ + x₂ - x₃ - x₄| ≤ |x₁| + |x₂| + |x₃| + |x₄| :=
    fun x₁ x₂ x₃ x₄ ↦ by
      linarith [abs_sub (x₁ + x₂ - x₃) x₄, abs_sub (x₁ + x₂) x₃, abs_add_le x₁ x₂]
  exact (htri _ _ _ _).trans (by linarith)

/-- Pointwise `α`-Hölder difference bound for the localized parabolic operator commutator
`φ ψ f + φ ψ' u - ∑ a_{ij} ψ (D²_{ij}φ u + D_jφ D_i u + D_iφ D_j u) - ∑ b_i ψ (D_iφ u)`. -/
theorem commutator_holder_pair {α : ℝ≥0}
    {δ K M_c M₀ M₁ H₀ H₁ M_f H_f : ℝ}
    (hδ_pos : 0 < δ) (hK_ge1 : 1 ≤ K) (hM_c : 0 ≤ M_c)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {ψ : ℝ → ℝ}
    {a : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {b : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {zp zq : EuclideanSpace ℝ (Fin n) × ℝ}
    (hφ_bd : ∀ x, |φ x| ≤ 1) (hψ_bd : ∀ t, |ψ t| ≤ 1)
    (hφ_h : |φ zp.1 - φ zq.1| ≤ K / δ ^ (α : ℝ) * parabolicDist zp zq ^ (α : ℝ))
    (hψ_h : |ψ zp.2 - ψ zq.2| ≤ K / δ ^ (α : ℝ) * parabolicDist zp zq ^ (α : ℝ))
    (hD1_bd : ∀ i x, |fderiv ℝ φ x (EuclideanSpace.single i 1)| ≤ K / δ)
    (hD1_h : ∀ i, |fderiv ℝ φ zp.1 (EuclideanSpace.single i 1) -
      fderiv ℝ φ zq.1 (EuclideanSpace.single i 1)| ≤
        K / δ ^ (1 + (α : ℝ)) * parabolicDist zp zq ^ (α : ℝ))
    (hD2_bd : ∀ i j x, |fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)| ≤ K / δ ^ 2)
    (hD2_h : ∀ i j, |fderiv ℝ (fderiv ℝ φ) zp.1 (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) -
      fderiv ℝ (fderiv ℝ φ) zq.1 (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)| ≤
        4 * K / δ ^ (2 + (α : ℝ)) * parabolicDist zp zq ^ (α : ℝ))
    (hdt1_bd : ∀ t, |deriv ψ t| ≤ K / δ)
    (hdt1_h : |deriv ψ zp.2 - deriv ψ zq.2| ≤
      K / δ ^ (1 + (α : ℝ)) * parabolicDist zp zq ^ (α : ℝ))
    (ha_bd : ∀ i j, |a i j zp.1 zp.2| ≤ M_c)
    (ha_h : ∀ i j, |a i j zp.1 zp.2 - a i j zq.1 zq.2| ≤ M_c * parabolicDist zp zq ^ (α : ℝ))
    (hb_bd : ∀ i, |b i zp.1 zp.2| ≤ M_c)
    (hb_h : ∀ i, |b i zp.1 zp.2 - b i zq.1 zq.2| ≤ M_c * parabolicDist zp zq ^ (α : ℝ))
    (hf_bd : |f zq.1 zq.2| ≤ M_f)
    (hf_h : |f zp.1 zp.2 - f zq.1 zq.2| ≤ H_f * parabolicDist zp zq ^ (α : ℝ))
    (hu_bd : |u zq.1 zq.2| ≤ M₀)
    (hu_h : |u zp.1 zp.2 - u zq.1 zq.2| ≤ H₀ * parabolicDist zp zq ^ (α : ℝ))
    (hDu_pt : ∀ i, |fderiv ℝ (fun y ↦ u y zq.2) zq.1 (EuclideanSpace.single i 1)| ≤ M₁)
    (hDu_h : ∀ i, |fderiv ℝ (fun y ↦ u y zp.2) zp.1 (EuclideanSpace.single i 1) -
      fderiv ℝ (fun y ↦ u y zq.2) zq.1 (EuclideanSpace.single i 1)| ≤
        H₁ * parabolicDist zp zq ^ (α : ℝ)) :
    let N : ℝ := n
    let comm : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun z ↦
      φ z.1 * ψ z.2 * f z.1 z.2 + φ z.1 * deriv ψ z.2 * u z.1 z.2 -
      (∑ i, ∑ j, a i j z.1 z.2 * ψ z.2 *
        (fderiv ℝ (fderiv ℝ φ) z.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) * u z.1 z.2 +
         fderiv ℝ φ z.1 (EuclideanSpace.single j 1) *
          fderiv ℝ (fun y ↦ u y z.2) z.1 (EuclideanSpace.single i 1) +
         fderiv ℝ φ z.1 (EuclideanSpace.single i 1) *
          fderiv ℝ (fun y ↦ u y z.2) z.1 (EuclideanSpace.single j 1))) -
      (∑ i, b i z.1 z.2 * ψ z.2 *
        (fderiv ℝ φ z.1 (EuclideanSpace.single i 1) * u z.1 z.2))
    |comm zp - comm zq| ≤
      ((H_f + 2 * K / δ ^ (α : ℝ) * M_f) +
       (K / δ * H₀ + 2 * K ^ 2 / δ ^ (1 + (α : ℝ)) * M₀) +
       N ^ 2 * (M_c * (K / δ ^ 2 * H₀ + 4 * K / δ ^ (2 + (α : ℝ)) * M₀ +
           2 * (K / δ * H₁ + K / δ ^ (1 + (α : ℝ)) * M₁)) +
         (M_c * (1 + K / δ ^ (α : ℝ))) * (K * M₀ / δ ^ 2 + 2 * K / δ * M₁)) +
       N * (M_c * (K / δ * H₀ + K / δ ^ (1 + (α : ℝ)) * M₀) +
         (M_c * (1 + K / δ ^ (α : ℝ))) * (K * M₀ / δ))) *
        parabolicDist zp zq ^ (α : ℝ) := by
  intro N comm
  let dp : ℝ := parabolicDist zp zq ^ (α : ℝ)
  have hdp_nn : 0 ≤ dp := Real.rpow_nonneg (parabolicDist_nonneg _ _) _
  have hφψ_h : |φ zp.1 * ψ zp.2 - φ zq.1 * ψ zq.2| ≤ 2 * K / δ ^ (α : ℝ) * dp := by
    have h1 := abs_mul_sub_mul_le (f := fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ φ z.1)
      (g := fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ ψ z.2)
      (d := fun z₁ z₂ ↦ parabolicDist z₁ z₂ ^ (α : ℝ)) (x := zp) (y := zq)
      (hφ_bd _) (hψ_bd _) hφ_h hψ_h zero_le_one
    exact h1.trans (mul_le_mul_of_nonneg_right (by ring_nf; rfl) hdp_nn)
  have ht1 : |φ zp.1 * ψ zp.2 * f zp.1 zp.2 - φ zq.1 * ψ zq.2 * f zq.1 zq.2| ≤
      (H_f + 2 * K / δ ^ (α : ℝ) * M_f) * dp := by
    have hbd1 : |φ zp.1 * ψ zp.2| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul (hφ_bd _) (hψ_bd _) (abs_nonneg _) zero_le_one).trans (by norm_num)
    have h1 := abs_mul_sub_mul_le (f := fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ φ z.1 * ψ z.2)
      (g := fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ f z.1 z.2)
      (d := fun z₁ z₂ ↦ parabolicDist z₁ z₂ ^ (α : ℝ)) (x := zp) (y := zq)
      hbd1 hf_bd hφψ_h hf_h zero_le_one
    exact h1.trans (mul_le_mul_of_nonneg_right (by ring_nf; rfl) hdp_nn)
  have hφψ'_h : |φ zp.1 * deriv ψ zp.2 - φ zq.1 * deriv ψ zq.2| ≤
      2 * K ^ 2 / δ ^ (1 + (α : ℝ)) * dp := by
    have h1 := abs_mul_sub_mul_le (f := fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ φ z.1)
      (g := fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ deriv ψ z.2)
      (d := fun z₁ z₂ ↦ parabolicDist z₁ z₂ ^ (α : ℝ)) (x := zp) (y := zq)
      (hφ_bd _) (hdt1_bd _) hφ_h hdt1_h zero_le_one
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hdp_nn)
    have hpow1 : δ ^ (α : ℝ) * δ = δ ^ (1 + (α : ℝ)) := by
      rw [Real.rpow_add hδ_pos, Real.rpow_one, mul_comm]
    have hK_le : K ≤ K ^ 2 := by
      rw [sq]; exact le_mul_of_one_le_left (by positivity) hK_ge1
    have hterm1 : 1 * (K / δ ^ (1 + (α : ℝ))) ≤ K ^ 2 / δ ^ (1 + (α : ℝ)) := by
      rw [one_mul]; exact div_le_div_of_nonneg_right hK_le (Real.rpow_nonneg hδ_pos.le _)
    have hterm2 : K / δ ^ (α : ℝ) * (K / δ) = K ^ 2 / δ ^ (1 + (α : ℝ)) := by
      rw [← hpow1]; field_simp [hδ_pos.ne', (Real.rpow_pos_of_pos hδ_pos (α : ℝ)).ne']
    rw [hterm2]
    exact (add_le_add hterm1 le_rfl).trans_eq (by ring)
  have ht2 : |φ zp.1 * deriv ψ zp.2 * u zp.1 zp.2 - φ zq.1 * deriv ψ zq.2 * u zq.1 zq.2| ≤
      (K / δ * H₀ + 2 * K ^ 2 / δ ^ (1 + (α : ℝ)) * M₀) * dp := by
    have hbd2 : |φ zp.1 * deriv ψ zp.2| ≤ K / δ := by
      rw [abs_mul]
      exact (mul_le_mul (hφ_bd _) (hdt1_bd _) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    exact abs_mul_sub_mul_le (f := fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ φ z.1 * deriv ψ z.2)
      (g := fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ u z.1 z.2)
      (d := fun z₁ z₂ ↦ parabolicDist z₁ z₂ ^ (α : ℝ)) (x := zp) (y := zq)
      hbd2 hu_bd hφψ'_h hu_h (by positivity)
  have ht3 : |(∑ i, ∑ j, a i j zp.1 zp.2 * ψ zp.2 *
        (fderiv ℝ (fderiv ℝ φ) zp.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) * u zp.1 zp.2 +
         fderiv ℝ φ zp.1 (EuclideanSpace.single j 1) *
          fderiv ℝ (fun y ↦ u y zp.2) zp.1 (EuclideanSpace.single i 1) +
         fderiv ℝ φ zp.1 (EuclideanSpace.single i 1) *
          fderiv ℝ (fun y ↦ u y zp.2) zp.1 (EuclideanSpace.single j 1))) -
      (∑ i, ∑ j, a i j zq.1 zq.2 * ψ zq.2 *
        (fderiv ℝ (fderiv ℝ φ) zq.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) * u zq.1 zq.2 +
         fderiv ℝ φ zq.1 (EuclideanSpace.single j 1) *
          fderiv ℝ (fun y ↦ u y zq.2) zq.1 (EuclideanSpace.single i 1) +
         fderiv ℝ φ zq.1 (EuclideanSpace.single i 1) *
          fderiv ℝ (fun y ↦ u y zq.2) zq.1 (EuclideanSpace.single j 1)))| ≤
      N ^ 2 * (M_c * (K / δ ^ 2 * H₀ + 4 * K / δ ^ (2 + (α : ℝ)) * M₀ +
          2 * (K / δ * H₁ + K / δ ^ (1 + (α : ℝ)) * M₁)) +
        (M_c * (1 + K / δ ^ (α : ℝ))) * (K * M₀ / δ ^ 2 + 2 * K / δ * M₁)) * dp := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    let cellBd : ℝ :=
      (M_c * (K / δ ^ 2 * H₀ + 4 * K / δ ^ (2 + (α : ℝ)) * M₀ +
          2 * (K / δ * H₁ + K / δ ^ (1 + (α : ℝ)) * M₁)) +
        (M_c * (1 + K / δ ^ (α : ℝ))) * (K * M₀ / δ ^ 2 + 2 * K / δ * M₁)) * dp
    have houter : ∑ i : Fin n,
        |(∑ j, a i j zp.1 zp.2 * ψ zp.2 *
            (fderiv ℝ (fderiv ℝ φ) zp.1 (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1) * u zp.1 zp.2 +
             fderiv ℝ φ zp.1 (EuclideanSpace.single j 1) *
              fderiv ℝ (fun y ↦ u y zp.2) zp.1 (EuclideanSpace.single i 1) +
             fderiv ℝ φ zp.1 (EuclideanSpace.single i 1) *
              fderiv ℝ (fun y ↦ u y zp.2) zp.1 (EuclideanSpace.single j 1))) -
         (∑ j, a i j zq.1 zq.2 * ψ zq.2 *
            (fderiv ℝ (fderiv ℝ φ) zq.1 (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1) * u zq.1 zq.2 +
             fderiv ℝ φ zq.1 (EuclideanSpace.single j 1) *
              fderiv ℝ (fun y ↦ u y zq.2) zq.1 (EuclideanSpace.single i 1) +
             fderiv ℝ φ zq.1 (EuclideanSpace.single i 1) *
              fderiv ℝ (fun y ↦ u y zq.2) zq.1 (EuclideanSpace.single j 1)))| ≤
        ∑ _i : Fin n, (N * cellBd) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hinner : ∑ j : Fin n,
          |a i j zp.1 zp.2 * ψ zp.2 *
            (fderiv ℝ (fderiv ℝ φ) zp.1 (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1) * u zp.1 zp.2 +
             fderiv ℝ φ zp.1 (EuclideanSpace.single j 1) *
              fderiv ℝ (fun y ↦ u y zp.2) zp.1 (EuclideanSpace.single i 1) +
             fderiv ℝ φ zp.1 (EuclideanSpace.single i 1) *
              fderiv ℝ (fun y ↦ u y zp.2) zp.1 (EuclideanSpace.single j 1)) -
           a i j zq.1 zq.2 * ψ zq.2 *
            (fderiv ℝ (fderiv ℝ φ) zq.1 (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1) * u zq.1 zq.2 +
             fderiv ℝ φ zq.1 (EuclideanSpace.single j 1) *
              fderiv ℝ (fun y ↦ u y zq.2) zq.1 (EuclideanSpace.single i 1) +
             fderiv ℝ φ zq.1 (EuclideanSpace.single i 1) *
              fderiv ℝ (fun y ↦ u y zq.2) zq.1 (EuclideanSpace.single j 1))| ≤
          ∑ _j : Fin n, cellBd := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have haψ_bd : |a i j zp.1 zp.2 * ψ zp.2| ≤ M_c := by
          rw [abs_mul]
          exact (mul_le_mul (ha_bd i j) (hψ_bd _) (abs_nonneg _) hM_c).trans (by rw [mul_one])
        have haψ_h : |a i j zp.1 zp.2 * ψ zp.2 - a i j zq.1 zq.2 * ψ zq.2| ≤
            M_c * (1 + K / δ ^ (α : ℝ)) * dp := by
          have h1 := abs_mul_sub_mul_le
            (f := fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ a i j z.1 z.2)
            (g := fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ ψ z.2)
            (d := fun z₁ z₂ ↦ parabolicDist z₁ z₂ ^ (α : ℝ)) (x := zp) (y := zq)
            (ha_bd i j) (hψ_bd _) (ha_h i j) hψ_h hM_c
          exact h1.trans (mul_le_mul_of_nonneg_right (by ring_nf; rfl) hdp_nn)
        let G : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun z ↦
          fderiv ℝ (fderiv ℝ φ) z.1 (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) * u z.1 z.2 +
          fderiv ℝ φ z.1 (EuclideanSpace.single j 1) *
            fderiv ℝ (fun y ↦ u y z.2) z.1 (EuclideanSpace.single i 1) +
          fderiv ℝ φ z.1 (EuclideanSpace.single i 1) *
            fderiv ℝ (fun y ↦ u y z.2) z.1 (EuclideanSpace.single j 1)
        have hG_bd : |G zq| ≤ K * M₀ / δ ^ 2 + 2 * K / δ * M₁ := by
          dsimp only [G]
          have hA := mul_le_mul (hD2_bd i j zq.1) hu_bd (abs_nonneg _) (by positivity)
          have hB := mul_le_mul (hD1_bd j zq.1) (hDu_pt i) (abs_nonneg _) (by positivity)
          have hC := mul_le_mul (hD1_bd i zq.1) (hDu_pt j) (abs_nonneg _) (by positivity)
          refine (abs_add_three_le _ _ _).trans ?_
          rw [abs_mul, abs_mul, abs_mul]
          exact (add_le_add (add_le_add hA hB) hC).trans_eq (by ring)
        have hG_h : |G zp - G zq| ≤ (K / δ ^ 2 * H₀ + 4 * K / δ ^ (2 + (α : ℝ)) * M₀ +
            2 * (K / δ * H₁ + K / δ ^ (1 + (α : ℝ)) * M₁)) * dp := by
          have hA := abs_mul_sub_mul_le
            (f := fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
              fderiv ℝ (fderiv ℝ φ) z.1 (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1))
            (g := fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ u z.1 z.2)
            (d := fun z₁ z₂ ↦ parabolicDist z₁ z₂ ^ (α : ℝ)) (x := zp) (y := zq)
            (hD2_bd i j _) hu_bd (hD2_h i j) hu_h (by positivity)
          have hB := abs_mul_sub_mul_le
            (f := fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
              fderiv ℝ φ z.1 (EuclideanSpace.single j 1))
            (g := fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
              fderiv ℝ (fun y ↦ u y z.2) z.1 (EuclideanSpace.single i 1))
            (d := fun z₁ z₂ ↦ parabolicDist z₁ z₂ ^ (α : ℝ)) (x := zp) (y := zq)
            (hD1_bd j _) (hDu_pt i) (hD1_h j) (hDu_h i) (by positivity)
          have hC := abs_mul_sub_mul_le
            (f := fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
              fderiv ℝ φ z.1 (EuclideanSpace.single i 1))
            (g := fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
              fderiv ℝ (fun y ↦ u y z.2) z.1 (EuclideanSpace.single j 1))
            (d := fun z₁ z₂ ↦ parabolicDist z₁ z₂ ^ (α : ℝ)) (x := zp) (y := zq)
            (hD1_bd i _) (hDu_pt j) (hD1_h i) (hDu_h j) (by positivity)
          have heq : G zp - G zq =
              ((fderiv ℝ (fderiv ℝ φ) zp.1 (EuclideanSpace.single i 1)
                  (EuclideanSpace.single j 1) * u zp.1 zp.2 -
                fderiv ℝ (fderiv ℝ φ) zq.1 (EuclideanSpace.single i 1)
                  (EuclideanSpace.single j 1) * u zq.1 zq.2) +
               (fderiv ℝ φ zp.1 (EuclideanSpace.single j 1) *
                  fderiv ℝ (fun y ↦ u y zp.2) zp.1 (EuclideanSpace.single i 1) -
                fderiv ℝ φ zq.1 (EuclideanSpace.single j 1) *
                  fderiv ℝ (fun y ↦ u y zq.2) zq.1 (EuclideanSpace.single i 1))) +
              (fderiv ℝ φ zp.1 (EuclideanSpace.single i 1) *
                  fderiv ℝ (fun y ↦ u y zp.2) zp.1 (EuclideanSpace.single j 1) -
                fderiv ℝ φ zq.1 (EuclideanSpace.single i 1) *
                  fderiv ℝ (fun y ↦ u y zq.2) zq.1 (EuclideanSpace.single j 1)) := by
            dsimp only [G]; ring
          rw [heq]
          exact (abs_add_three_le _ _ _).trans
            ((add_le_add (add_le_add hA hB) hC).trans_eq (by ring))
        exact abs_mul_sub_mul_le
          (f := fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ a i j z.1 z.2 * ψ z.2)
          (g := G) (d := fun z₁ z₂ ↦ parabolicDist z₁ z₂ ^ (α : ℝ)) (x := zp) (y := zq)
          haψ_bd hG_bd haψ_h hG_h hM_c
      exact hinner.trans_eq (by simp [N])
    exact houter.trans_eq (by simp [N, cellBd]; ring)
  have ht4 : |(∑ i, b i zp.1 zp.2 * ψ zp.2 *
        (fderiv ℝ φ zp.1 (EuclideanSpace.single i 1) * u zp.1 zp.2)) -
      (∑ i, b i zq.1 zq.2 * ψ zq.2 *
        (fderiv ℝ φ zq.1 (EuclideanSpace.single i 1) * u zq.1 zq.2))| ≤
      N * (M_c * (K / δ * H₀ + K / δ ^ (1 + (α : ℝ)) * M₀) +
        (M_c * (1 + K / δ ^ (α : ℝ))) * (K * M₀ / δ)) * dp := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin n, |_| ≤ ∑ _i : Fin n,
          (M_c * (K / δ * H₀ + K / δ ^ (1 + (α : ℝ)) * M₀) +
            (M_c * (1 + K / δ ^ (α : ℝ))) * (K * M₀ / δ)) * dp := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hbψ_bd : |b i zp.1 zp.2 * ψ zp.2| ≤ M_c := by
            rw [abs_mul]
            exact (mul_le_mul (hb_bd i) (hψ_bd _) (abs_nonneg _) hM_c).trans (by rw [mul_one])
          have hbψ_h : |b i zp.1 zp.2 * ψ zp.2 - b i zq.1 zq.2 * ψ zq.2| ≤
              M_c * (1 + K / δ ^ (α : ℝ)) * dp := by
            have h1 := abs_mul_sub_mul_le
              (f := fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ b i z.1 z.2)
              (g := fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ ψ z.2)
              (d := fun z₁ z₂ ↦ parabolicDist z₁ z₂ ^ (α : ℝ)) (x := zp) (y := zq)
              (hb_bd i) (hψ_bd _) (hb_h i) hψ_h hM_c
            exact h1.trans (mul_le_mul_of_nonneg_right (by ring_nf; rfl) hdp_nn)
          have hdu_bd : |fderiv ℝ φ zq.1 (EuclideanSpace.single i 1) * u zq.1 zq.2| ≤
              K * M₀ / δ := by
            rw [abs_mul]
            exact (mul_le_mul (hD1_bd i _) hu_bd (abs_nonneg _) (by positivity)).trans_eq (by ring)
          have hdu_h : |fderiv ℝ φ zp.1 (EuclideanSpace.single i 1) * u zp.1 zp.2 -
              fderiv ℝ φ zq.1 (EuclideanSpace.single i 1) * u zq.1 zq.2| ≤
              (K / δ * H₀ + K / δ ^ (1 + (α : ℝ)) * M₀) * dp :=
            abs_mul_sub_mul_le
              (f := fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
                fderiv ℝ φ z.1 (EuclideanSpace.single i 1))
              (g := fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ u z.1 z.2)
              (d := fun z₁ z₂ ↦ parabolicDist z₁ z₂ ^ (α : ℝ)) (x := zp) (y := zq)
              (hD1_bd i _) hu_bd (hD1_h i) hu_h (by positivity)
          exact abs_mul_sub_mul_le
            (f := fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ b i z.1 z.2 * ψ z.2)
            (g := fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
              fderiv ℝ φ z.1 (EuclideanSpace.single i 1) * u z.1 z.2)
            (d := fun z₁ z₂ ↦ parabolicDist z₁ z₂ ^ (α : ℝ)) (x := zp) (y := zq)
            hbψ_bd hdu_bd hbψ_h hdu_h hM_c
      _ = _ := by simp [N]; ring
  have hsub4 : ∀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ,
      |(a₁ + a₂ - a₃ - a₄) - (b₁ + b₂ - b₃ - b₄)| ≤
        |a₁ - b₁| + |a₂ - b₂| + |a₃ - b₃| + |a₄ - b₄| := fun a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ ↦ by
    have heq : (a₁ + a₂ - a₃ - a₄) - (b₁ + b₂ - b₃ - b₄) =
        (a₁ - b₁) + (a₂ - b₂) - (a₃ - b₃) - (a₄ - b₄) := by ring
    rw [heq]
    linarith [abs_sub ((a₁ - b₁) + (a₂ - b₂) - (a₃ - b₃)) (a₄ - b₄),
      abs_sub ((a₁ - b₁) + (a₂ - b₂)) (a₃ - b₃), abs_add_le (a₁ - b₁) (a₂ - b₂)]
  dsimp only [comm]
  exact (hsub4 _ _ _ _ _ _ _ _).trans (by dsimp only [dp] at ht1 ht2 ht3 ht4; linarith)

/-- Bounds `‖P_ext (χ u)‖_{C^{0,α}(slab)}` in terms of `ε * (H₂(R) + H_t(R))` plus
`(M₀ + M_f + H_f) / (ε² (R - r)^{2+α})`, where `χ = parabolicCutoff (r + δ/4) (r + δ/2)`. -/
private lemma norm_op_localized_le {α : ℝ≥0} (hα1 : α < 1)
    {M_c : ℝ} (hM_c : 0 ≤ M_c) :
    ∃ C_ε C_rem : ℝ, 0 < C_ε ∧ 0 < C_rem ∧
      ∀ {r R ε M₀ M_f H_f H₂_R H_t_R : ℝ}
        {a : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
        {b : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
        {c f u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
        {a_ext : Fin n → Fin n → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0) ℝ}
        {b_ext : Fin n → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0) ℝ}
        {c_ext : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0) ℝ}
        {w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ (by norm_num : (-1 : ℝ) < 0)},
        1 / 2 ≤ r → r < R → R ≤ 3 / 4 →
        0 < ε → ε ≤ 1 / 16 →
        0 ≤ M₀ → 0 ≤ M_f → 0 ≤ H_f → 0 ≤ H₂_R → 0 ≤ H_t_R →
        let Q34 : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
          closedBall 0 (3 / 4) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0
        let QR : Set (EuclideanSpace ℝ (Fin n) × ℝ) := closedBall 0 R ×ˢ Icc (-R ^ 2) 0
        let δ := R - r
        let r_a := r + δ / 4
        let r_b := r + δ / 2
        (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc (-1 : ℝ) 0,
          ContDiffAt ℝ 3 (uncurry u) z) →
        (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0, (p.1.space, p.1.time) ∈ Q34 →
          (∀ i j, a_ext i j p = a i j p.1.space p.1.time) ∧
          (∀ i, b_ext i p = b i p.1.space p.1.time) ∧
          c_ext p = c p.1.space p.1.time) →
        (∀ i j, ∀ z ∈ Q34, |a i j z.1 z.2| ≤ M_c) →
        (∀ i j, ∀ z₁ ∈ Q34, ∀ z₂ ∈ Q34,
          |a i j z₁.1 z₁.2 - a i j z₂.1 z₂.2| ≤ M_c * parabolicDist z₁ z₂ ^ (α : ℝ)) →
        (∀ i, ∀ z ∈ Q34, |b i z.1 z.2| ≤ M_c) →
        (∀ i, ∀ z₁ ∈ Q34, ∀ z₂ ∈ Q34,
          |b i z₁.1 z₁.2 - b i z₂.1 z₂.2| ≤ M_c * parabolicDist z₁ z₂ ^ (α : ℝ)) →
        (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
          ∀ t ∈ Icc (-(3 / 4 : ℝ) ^ 2) 0,
            deriv (u x) t -
              ((∑ i, ∑ j, a i j x t * fderiv ℝ (fderiv ℝ (fun y ↦ u y t)) x
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
               (∑ i, b i x t * fderiv ℝ (fun y ↦ u y t) x (EuclideanSpace.single i 1)) +
               c x t * u x t) = f x t) →
        (∀ z ∈ QR, |u z.1 z.2| ≤ M₀) →
        (∀ z ∈ Q34, |f z.1 z.2| ≤ M_f) →
        (∀ z₁ ∈ Q34, ∀ z₂ ∈ Q34,
          |f z₁.1 z₁.2 - f z₂.1 z₂.2| ≤ H_f * parabolicDist z₁ z₂ ^ (α : ℝ)) →
        (∀ z₁ ∈ QR, ∀ z₂ ∈ QR,
          ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z₁.2)) z₁.1 -
            fderiv ℝ (fderiv ℝ (fun y ↦ u y z₂.2)) z₂.1‖ ≤ H₂_R * parabolicDist z₁ z₂ ^ (α : ℝ)) →
        (∀ z₁ ∈ QR, ∀ z₂ ∈ QR,
          |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2| ≤ H_t_R * parabolicDist z₁ z₂ ^ (α : ℝ)) →
        (∀ p, w p = if ‖p.1.space‖ < r_b
          then parabolicCutoff r_a r_b p.1.space p.1.time * u p.1.space p.1.time else 0) →
        ‖ParabolicC2HolderSpace.euclideanParabolicOperatorL hα1.le a_ext b_ext c_ext w‖ ≤
          C_ε * ε * (H₂_R + H_t_R) +
            C_rem * (M₀ + M_f + H_f) / (ε ^ 2 * δ ^ (2 + (α : ℝ))) := by
  have hα₀ : (0 : ℝ) ≤ (α : ℝ) := NNReal.coe_nonneg α
  have hα₁ : (α : ℝ) ≤ 1 := by exact_mod_cast hα1.le
  obtain ⟨K_h, hKh_pos, hcut_h⟩ := cutoff_holder_bounds (n := n) hα₀ hα₁
  let N : ℝ := (n : ℝ)
  let K : ℝ := 16 * (K_h + 1)
  have hK_ge1 : 1 ≤ K := by dsimp only [K]; linarith
  let C_ε : ℝ := 4000 * (N ^ 2 + N + 1) * (M_c + 1) * K ^ 2
  let C_rem : ℝ := 80000 * (N ^ 2 + N + 1) * (M_c + 1) * K ^ 2
  refine ⟨C_ε, C_rem, by positivity, by positivity, ?_⟩
  intro r R ε M₀ M_f H_f H₂_R H_t_R a b c f u a_ext b_ext c_ext w
    hr hlt hR hε_pos hε_le hM₀ hMf hHf hH2R hHtR
    Q34 QR δ r_a r_b hu_cd hext ha_bd ha_h hb_bd hb_h hpde hu_bd hf_bd hf_h hH2_bd hHt_bd hw
  have hδ_pos : 0 < δ := sub_pos.mpr hlt
  have hδ_le1 : δ ≤ 1 := by dsimp only [δ]; linarith
  have hra_ge : 1 / 2 ≤ r_a := by dsimp only [r_a]; linarith
  have hrab_lt : r_a < r_b := by dsimp only [r_a, r_b]; linarith
  have hrb_lt_R : r_b < R := by dsimp only [r_b, δ]; linarith
  have hrb_lt_1 : r_b < 1 := by linarith
  have hd_ab : r_b - r_a = δ / 4 := by dsimp only [r_a, r_b]; ring
  have hQrb_sub_QR : closedBall (0 : EuclideanSpace ℝ (Fin n)) r_b ×ˢ Icc (-r_b ^ 2) 0 ⊆ QR :=
    fun z hz ↦ ⟨closedBall_subset_closedBall hrb_lt_R.le hz.1, ⟨by nlinarith [hz.2.1], hz.2.2⟩⟩
  have hQrb_sub_Q34 : closedBall (0 : EuclideanSpace ℝ (Fin n)) r_b ×ˢ Icc (-r_b ^ 2) 0 ⊆ Q34 :=
    fun z hz ↦ ⟨closedBall_subset_closedBall (hrb_lt_R.le.trans hR) hz.1,
      ⟨by nlinarith [hz.2.1], hz.2.2⟩⟩
  -- Step 1: Interpolate `Du`, `[u]_α`, `[Du]_α` on `Q_{r_b}` from `Q_R`.
  let h : ℝ := ε * δ
  let φ_R : ℝ := H₂_R + H_t_R
  let M₁ : ℝ := 6 * M₀ / h + 2 * h ^ (1 + (α : ℝ)) * φ_R
  let H₀ : ℝ := 10 * M₀ / h ^ (α : ℝ) + 3 * h ^ 2 * φ_R
  let H₁ : ℝ := 28 * M₀ / h ^ (1 + (α : ℝ)) + 12 * h * φ_R
  obtain ⟨hDu_rb, hu_h_rb, hDu_h_rb⟩ := interp_cylinder_step (K := univ) convex_univ
    (fun _ _ _ _ _ _ ↦ mem_univ _) (fun _ ↦ Or.inl (mem_univ _))
    hr hlt hR hε_pos hε_le hα₀ hα₁ hM₀ hH2R hHtR
    (fun x hx t ht ↦ hu_cd (x, t) ⟨by
      rw [mem_ball_zero_iff]; exact (mem_closedBall_zero_iff.mp hx.1).trans_lt (by linarith),
      ⟨by nlinarith [ht.1], ht.2⟩⟩)
    (fun z hz ↦ hu_bd z ⟨hz.1.1, hz.2⟩)
    (fun z₁ hz₁ z₂ hz₂ ↦ hH2_bd z₁ ⟨hz₁.1.1, hz₁.2⟩ z₂ ⟨hz₂.1.1, hz₂.2⟩)
    (fun z₁ hz₁ z₂ hz₂ ↦ hHt_bd z₁ ⟨hz₁.1.1, hz₁.2⟩ z₂ ⟨hz₂.1.1, hz₂.2⟩)
  -- Step 2: Cutoff bounds rewritten in terms of `K = 16 * (K_h + 1)` and `δ`.
  obtain ⟨hφ_h_raw, hψ_h_raw, hD1_pt_raw, hD1_h_raw, hD2_pt_raw, hD2_h_raw,
    hdt1_raw, hdt1_h_raw⟩ := hcut_h hra_ge hrab_lt (by linarith)
  let φ := spatialCutoff (n := n) r_a r_b
  let ψ := timeCutoffNP r_a r_b
  have h4α : (4 : ℝ) ^ (α : ℝ) ≤ 4 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hα₁
  have hφ_bd : ∀ x, |φ x| ≤ 1 := fun x ↦ by
    rw [abs_of_nonneg (spatialCutoff_mem_Icc r_a r_b x).1]
    exact (spatialCutoff_mem_Icc r_a r_b x).2
  have hψ_bd : ∀ t, |ψ t| ≤ 1 := fun t ↦ by
    rw [abs_of_nonneg (timeCutoffNP_mem_Icc r_a r_b t).1]
    exact (timeCutoffNP_mem_Icc r_a r_b t).2
  have hφ_h : ∀ z₁ z₂, |φ z₁.1 - φ z₂.1| ≤ K / δ ^ (α : ℝ) * parabolicDist z₁ z₂ ^ (α : ℝ) :=
    fun z₁ z₂ ↦ (hφ_h_raw z₁ z₂).trans (mul_le_mul_of_nonneg_right (by
      rw [hd_ab, Real.div_rpow hδ_pos.le (by norm_num : (0 : ℝ) ≤ 4), div_div_eq_mul_div]
      exact div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_left h4α hKh_pos.le).trans (by dsimp only [K]; linarith))
        (Real.rpow_nonneg hδ_pos.le _)) (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
  have hψ_h : ∀ z₁ z₂, |ψ z₁.2 - ψ z₂.2| ≤ K / δ ^ (α : ℝ) * parabolicDist z₁ z₂ ^ (α : ℝ) :=
    fun z₁ z₂ ↦ (hψ_h_raw z₁ z₂).trans (mul_le_mul_of_nonneg_right (by
      rw [hd_ab, Real.div_rpow hδ_pos.le (by norm_num : (0 : ℝ) ≤ 4), div_div_eq_mul_div]
      exact div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_left h4α hKh_pos.le).trans (by dsimp only [K]; linarith))
        (Real.rpow_nonneg hδ_pos.le _)) (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
  have hD1_bd : ∀ i x, |fderiv ℝ φ x (EuclideanSpace.single i 1)| ≤ K / δ := fun i x ↦
    (hD1_pt_raw i x).trans (by
      rw [hd_ab, div_div_eq_mul_div]
      exact div_le_div_of_nonneg_right (by dsimp only [K]; linarith) hδ_pos.le)
  have hD1_h : ∀ i z₁ z₂, |fderiv ℝ φ z₁.1 (EuclideanSpace.single i 1) -
      fderiv ℝ φ z₂.1 (EuclideanSpace.single i 1)| ≤
      K / δ ^ (1 + (α : ℝ)) * parabolicDist z₁ z₂ ^ (α : ℝ) := fun i z₁ z₂ ↦
    (hD1_h_raw i z₁ z₂).trans (mul_le_mul_of_nonneg_right (by
      rw [hd_ab, Real.div_rpow hδ_pos.le (by norm_num : (0 : ℝ) ≤ 4), div_div_eq_mul_div,
        Real.rpow_add (by norm_num : (0 : ℝ) < 4), Real.rpow_one]
      have h16 : (4 : ℝ) * 4 ^ (α : ℝ) ≤ 16 := by linarith
      exact div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_left h16 hKh_pos.le).trans (by dsimp only [K]; linarith))
        (Real.rpow_nonneg hδ_pos.le _)) (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
  have hD2_bd : ∀ i j x, |fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)| ≤ K / δ ^ 2 := fun i j x ↦
    (hD2_pt_raw i j x).trans (by
      rw [hd_ab, div_pow, div_div_eq_mul_div]
      exact div_le_div_of_nonneg_right (by dsimp only [K]; linarith) (sq_nonneg δ))
  have hD2_h : ∀ i j z₁ z₂, |fderiv ℝ (fderiv ℝ φ) z₁.1 (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) - fderiv ℝ (fderiv ℝ φ) z₂.1 (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)| ≤
      4 * K / δ ^ (2 + (α : ℝ)) * parabolicDist z₁ z₂ ^ (α : ℝ) := fun i j z₁ z₂ ↦
    (hD2_h_raw i j z₁ z₂).trans (mul_le_mul_of_nonneg_right (by
      rw [hd_ab, Real.div_rpow hδ_pos.le (by norm_num : (0 : ℝ) ≤ 4), div_div_eq_mul_div,
        Real.rpow_add (by norm_num : (0 : ℝ) < 4),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h64 : (4 : ℝ) ^ 2 * 4 ^ (α : ℝ) ≤ 64 := by nlinarith
      exact div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_left h64 hKh_pos.le).trans (by dsimp only [K]; linarith))
        (Real.rpow_nonneg hδ_pos.le _)) (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
  have hdt1_bd : ∀ t, |deriv ψ t| ≤ K / δ := fun t ↦
    (hdt1_raw t).trans (by
      rw [hd_ab, div_div_eq_mul_div]
      exact div_le_div_of_nonneg_right (by dsimp only [K]; linarith) hδ_pos.le)
  have hdt1_h : ∀ z₁ z₂, |deriv ψ z₁.2 - deriv ψ z₂.2| ≤
      K / δ ^ (1 + (α : ℝ)) * parabolicDist z₁ z₂ ^ (α : ℝ) := fun z₁ z₂ ↦
    (hdt1_h_raw z₁ z₂).trans (mul_le_mul_of_nonneg_right (by
      rw [hd_ab, Real.div_rpow hδ_pos.le (by norm_num : (0 : ℝ) ≤ 4), div_div_eq_mul_div,
        Real.rpow_add (by norm_num : (0 : ℝ) < 4), Real.rpow_one]
      have h16 : (4 : ℝ) * 4 ^ (α : ℝ) ≤ 16 := by linarith
      exact div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_left h16 hKh_pos.le).trans (by dsimp only [K]; linarith))
        (Real.rpow_nonneg hδ_pos.le _)) (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
  -- Step 3: Exact algebraic formula for `Pw` on `Q_{r_b}`.
  let Pw := ParabolicC2HolderSpace.euclideanParabolicOperatorL hα1.le a_ext b_ext c_ext w
  let ρ_ab : ℝ := (r_a + r_b) / 2
  have hρab_lt_rb : ρ_ab < r_b := by dsimp only [ρ_ab]; linarith
  have hPw_formula : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0,
      ‖p.1.space‖ ≤ r_b → -r_b ^ 2 ≤ p.1.time →
      Pw p = φ p.1.space * ψ p.1.time * f p.1.space p.1.time +
        φ p.1.space * deriv ψ p.1.time * u p.1.space p.1.time -
        (∑ i, ∑ j, a i j p.1.space p.1.time * ψ p.1.time *
          (fderiv ℝ (fderiv ℝ φ) p.1.space (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) * u p.1.space p.1.time +
           fderiv ℝ φ p.1.space (EuclideanSpace.single j 1) *
            fderiv ℝ (fun y ↦ u y p.1.time) p.1.space (EuclideanSpace.single i 1) +
           fderiv ℝ φ p.1.space (EuclideanSpace.single i 1) *
            fderiv ℝ (fun y ↦ u y p.1.time) p.1.space (EuclideanSpace.single j 1))) -
        (∑ i, b i p.1.space p.1.time * ψ p.1.time *
          (fderiv ℝ φ p.1.space (EuclideanSpace.single i 1) * u p.1.space p.1.time)) :=
    fun p hx ht ↦ pw_formula_on_cyl hα1.le (by linarith) hrab_lt (by linarith)
      hu_cd hext hpde hw p hx ht
  -- Step 4: Sup bound `M_P` and `α`-Hölder bound `H_P` for `Pw` on `Q_{r_b}`.
  let M_P : ℝ := M_f + K * M₀ / δ +
    N ^ 2 * M_c * (K * M₀ / δ ^ 2 + 2 * K / δ * M₁) + N * M_c * (K * M₀ / δ)
  have hMP_nn : 0 ≤ M_P := by positivity
  have hDu_e_pt : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_b ×ˢ Icc (-r_b ^ 2) 0,
      ∀ i, |fderiv ℝ (fun y ↦ u y z.2) z.1 (EuclideanSpace.single i 1)| ≤ M₁ := fun z hz i ↦ by
    have h1 := (fderiv ℝ (fun y ↦ u y z.2) z.1).le_opNorm (EuclideanSpace.single i (1 : ℝ))
    rw [Real.norm_eq_abs, norm_euclideanSingle, mul_one] at h1
    exact h1.trans (hDu_rb z ⟨⟨hz.1, mem_univ _⟩, hz.2⟩)
  have hPw_bd : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0,
      ‖p.1.space‖ ≤ r_b → -r_b ^ 2 ≤ p.1.time → |Pw p| ≤ M_P := fun p hx ht ↦ by
    rw [hPw_formula p hx ht]
    have hp_rb : (p.1.space, p.1.time) ∈ closedBall 0 r_b ×ˢ Icc (-r_b ^ 2) 0 :=
      ⟨mem_closedBall_zero_iff.mpr hx, ⟨ht, (mem_slab.mp p.2).2⟩⟩
    have hp_Q34 : (p.1.space, p.1.time) ∈ Q34 := hQrb_sub_Q34 hp_rb
    exact commutator_sup_point hδ_pos (by linarith) hM_c
      (φ := φ) (ψ := ψ) (a := a) (b := b) (f := f) (u := u) (z := (p.1.space, p.1.time))
      (hφ_bd _) (hψ_bd _) (fun i ↦ hD1_bd i _) (fun i j ↦ hD2_bd i j _) (hdt1_bd _)
      (fun i j ↦ ha_bd i j _ hp_Q34) (fun i ↦ hb_bd i _ hp_Q34) (hf_bd _ hp_Q34)
      (hu_bd _ (hQrb_sub_QR hp_rb)) (hDu_e_pt _ hp_rb)
  let H_P : ℝ :=
    (H_f + 2 * K / δ ^ (α : ℝ) * M_f) +
    (K / δ * H₀ + 2 * K ^ 2 / δ ^ (1 + (α : ℝ)) * M₀) +
    N ^ 2 * (M_c * (K / δ ^ 2 * H₀ + 4 * K / δ ^ (2 + (α : ℝ)) * M₀ +
        2 * (K / δ * H₁ + K / δ ^ (1 + (α : ℝ)) * M₁)) +
      (M_c * (1 + K / δ ^ (α : ℝ))) * (K * M₀ / δ ^ 2 + 2 * K / δ * M₁)) +
    N * (M_c * (K / δ * H₀ + K / δ ^ (1 + (α : ℝ)) * M₀) +
      (M_c * (1 + K / δ ^ (α : ℝ))) * (K * M₀ / δ))
  have hHP_nn : 0 ≤ H_P := by positivity
  have hPw_hold : ∀ p q : slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0,
      ‖p.1.space‖ ≤ r_b → -r_b ^ 2 ≤ p.1.time →
      ‖q.1.space‖ ≤ r_b → -r_b ^ 2 ≤ q.1.time →
      |Pw p - Pw q| ≤ H_P * dist p q ^ (α : ℝ) := by
    intro p q hxp htp hxq htq
    rw [hPw_formula p hxp htp, hPw_formula q hxq htq, dist_slab_eq_parabolicDist]
    let zp := (p.1.space, p.1.time)
    let zq := (q.1.space, q.1.time)
    have hzp_rb : zp ∈ closedBall 0 r_b ×ˢ Icc (-r_b ^ 2) 0 :=
      ⟨mem_closedBall_zero_iff.mpr hxp, ⟨htp, (mem_slab.mp p.2).2⟩⟩
    have hzq_rb : zq ∈ closedBall 0 r_b ×ˢ Icc (-r_b ^ 2) 0 :=
      ⟨mem_closedBall_zero_iff.mpr hxq, ⟨htq, (mem_slab.mp q.2).2⟩⟩
    have hzp_Q34 : zp ∈ Q34 := hQrb_sub_Q34 hzp_rb
    have hzq_Q34 : zq ∈ Q34 := hQrb_sub_Q34 hzq_rb
    have hzq_QR : zq ∈ QR := hQrb_sub_QR hzq_rb
    have hDu_e_h : ∀ i, |fderiv ℝ (fun y ↦ u y p.1.time) p.1.space (EuclideanSpace.single i 1) -
        fderiv ℝ (fun y ↦ u y q.1.time) q.1.space (EuclideanSpace.single i 1)| ≤
        H₁ * parabolicDist zp zq ^ (α : ℝ) := fun i ↦ by
      have h1 := (fderiv ℝ (fun y ↦ u y p.1.time) p.1.space -
        fderiv ℝ (fun y ↦ u y q.1.time) q.1.space).le_opNorm (EuclideanSpace.single i (1 : ℝ))
      rw [sub_apply, Real.norm_eq_abs, norm_euclideanSingle, mul_one] at h1
      exact h1.trans
        (hDu_h_rb zp ⟨⟨hzp_rb.1, mem_univ _⟩, hzp_rb.2⟩ zq ⟨⟨hzq_rb.1, mem_univ _⟩, hzq_rb.2⟩)
    exact commutator_holder_pair (α := α) hδ_pos hK_ge1 hM_c
      (φ := φ) (ψ := ψ) (a := a) (b := b) (f := f) (u := u) (zp := zp) (zq := zq)
      hφ_bd hψ_bd (hφ_h zp zq) (hψ_h zp zq) hD1_bd (fun i ↦ hD1_h i zp zq)
      hD2_bd (fun i j ↦ hD2_h i j zp zq) hdt1_bd (hdt1_h zp zq)
      (fun i j ↦ ha_bd i j _ hzp_Q34) (fun i j ↦ ha_h i j zp hzp_Q34 zq hzq_Q34)
      (fun i ↦ hb_bd i _ hzp_Q34) (fun i ↦ hb_h i zp hzp_Q34 zq hzq_Q34)
      (hf_bd _ hzq_Q34) (hf_h zp hzp_Q34 zq hzq_Q34) (hu_bd _ hzq_QR)
      (hu_h_rb zp ⟨⟨hzp_rb.1, mem_univ _⟩, hzp_rb.2⟩ zq ⟨⟨hzq_rb.1, mem_univ _⟩, hzq_rb.2⟩)
      (hDu_e_pt zq hzq_rb) hDu_e_h
  -- Step 5: Extend from `Q_{r_b}` to the whole slab and collapse algebraically.
  have hPw_supp : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0,
      ((ρ_ab + r_b) / 2 ≤ ‖p.1.space‖ ∨ p.1.time ≤ -((ρ_ab + r_b) / 2) ^ 2) → Pw p = 0 := by
    intro p hp
    have hout : ρ_ab < ‖p.1.space‖ ∨ p.1.time < -ρ_ab ^ 2 := by
      rcases hp with hx | ht
      · exact Or.inl (by linarith)
      · have hρab_pos : 0 < ρ_ab := by dsimp only [ρ_ab]; linarith
        have hlt_sq : ρ_ab ^ 2 < ((ρ_ab + r_b) / 2) ^ 2 := by
          rw [sq, sq]
          exact mul_lt_mul'' (by linarith) (by linarith) hρab_pos.le hρab_pos.le
        exact Or.inr (by linarith)
    obtain ⟨hw0, h10, h20, h30⟩ :=
      localizeInterior_eq_zero_of_out (by linarith) hrab_lt hw p hout
    exact euclideanParabolicOperatorL_eq_zero_of_derivs_zero hα1.le hw0 h10 h20 h30
  have hPw_global_bd : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0, ‖Pw p‖ ≤ M_P := fun p ↦ by
    rw [Real.norm_eq_abs]
    by_cases hp : ‖p.1.space‖ ≤ r_b ∧ -r_b ^ 2 ≤ p.1.time
    · exact hPw_bd p hp.1 hp.2
    · rw [hPw_supp p (by
        rcases not_and_or.mp hp with hx | ht
        · exact Or.inl (by linarith [lt_of_not_ge hx])
        · have hmid_pos : 0 ≤ (ρ_ab + r_b) / 2 := by dsimp only [ρ_ab]; linarith
          have hle_sq : ((ρ_ab + r_b) / 2) ^ 2 ≤ r_b ^ 2 := by
            rw [sq, sq]; exact mul_le_mul (by linarith) (by linarith) hmid_pos (by linarith)
          exact Or.inr (by linarith [lt_of_not_ge ht])), abs_zero]
      exact hMP_nn
  have hPw_global_h : ∀ p q : slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0,
      |Pw p - Pw q| ≤ (H_P + M_P * (16 / δ) ^ (α : ℝ)) * dist p q ^ (α : ℝ) := fun p q ↦ by
    have h1 := holder_slab_of_support_cyl hα₀ (by dsimp only [ρ_ab]; linarith) hρab_lt_rb
      hMP_nn hHP_nn hPw_supp hPw_bd hPw_hold p q
    have hrab_diff : 2 / (r_b - ρ_ab) = 16 / δ := by
      rw [show r_b - ρ_ab = δ / 8 by dsimp only [ρ_ab, r_a, r_b]; ring, div_div_eq_mul_div]; ring
    rwa [hrab_diff] at h1
  let H_tot : ℝ := H_P + M_P * (16 / δ) ^ (α : ℝ)
  have hHtot_nn : 0 ≤ H_tot := by positivity
  have hPw_norm : ‖Pw‖ ≤ M_P + H_tot := by
    have hhw : HolderWith H_tot.toNNReal α Pw := fun p q ↦ by
      rw [edist_dist, edist_dist, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal,
        Real.coe_toNNReal H_tot hHtot_nn,
        ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα₀, ← ENNReal.ofReal_mul hHtot_nn]
      exact ENNReal.ofReal_le_ofReal (hPw_global_h p q)
    have hle := HolderSpace.norm_le_of_norm_le_of_holderWith hMP_nn hPw_global_bd hhw
    rwa [Real.coe_toNNReal H_tot hHtot_nn] at hle
  exact hPw_norm.trans (commutator_algebra_collapse hα₀ hα₁ hδ_pos hδ_le1 hε_pos (by linarith)
    (Nat.cast_nonneg n) hM_c hK_ge1 hM₀ hMf hHf (add_nonneg hH2R hHtR))

/-! ### Section 3: Local interior linear parabolic Schauder theorem -/

/-- **Local interior linear parabolic Schauder estimate** on the unit backward parabolic cylinder:
for uniformly parabolic `C^{0,α}` coefficients on `Q_{3/4}`, every `C³` solution `u` of
`∂_t u - a^{ij} ∂_i∂_j u - b^i ∂_i u - c u = f` on `Q_{3/4}` satisfies uniform `C^{2,α}` bounds
on `Q_{1/2}` controlled solely by `M₀ + M_f + H_f`. -/
theorem linear_parabolic_schauder_interior {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {lam Lam M_c : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (hM_c : 0 ≤ M_c) :
    ∃ C_S > 0,
      ∀ {a : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
        {b : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
        {c f u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
        {M₀ M_f H_f : ℝ},
        0 ≤ M₀ → 0 ≤ M_f → 0 ≤ H_f →
        let Q34 : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
          closedBall 0 (3 / 4) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0
        let Q12 : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
          closedBall 0 (1 / 2) ×ˢ Icc (-(1 / 2 : ℝ) ^ 2) 0
        (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc (-1 : ℝ) 0,
          ContDiffAt ℝ 3 (uncurry u) z) →
        (∀ z ∈ Q34, ∀ ξ : EuclideanSpace ℝ (Fin n),
          lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a i j z.1 z.2 * ξ i * ξ j ∧
            ∑ i, ∑ j, a i j z.1 z.2 * ξ i * ξ j ≤ Lam * ‖ξ‖ ^ 2) →
        (∀ i j, ∀ z ∈ Q34, |a i j z.1 z.2| ≤ M_c) →
        (∀ i j, ∀ z₁ ∈ Q34, ∀ z₂ ∈ Q34,
          |a i j z₁.1 z₁.2 - a i j z₂.1 z₂.2| ≤ M_c * parabolicDist z₁ z₂ ^ (α : ℝ)) →
        (∀ i, ∀ z ∈ Q34, |b i z.1 z.2| ≤ M_c) →
        (∀ i, ∀ z₁ ∈ Q34, ∀ z₂ ∈ Q34,
          |b i z₁.1 z₁.2 - b i z₂.1 z₂.2| ≤ M_c * parabolicDist z₁ z₂ ^ (α : ℝ)) →
        (∀ z ∈ Q34, |c z.1 z.2| ≤ M_c) →
        (∀ z₁ ∈ Q34, ∀ z₂ ∈ Q34,
          |c z₁.1 z₁.2 - c z₂.1 z₂.2| ≤ M_c * parabolicDist z₁ z₂ ^ (α : ℝ)) →
        (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
          ∀ t ∈ Icc (-(3 / 4 : ℝ) ^ 2) 0,
            deriv (u x) t -
              ((∑ i, ∑ j, a i j x t * fderiv ℝ (fderiv ℝ (fun y ↦ u y t)) x
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
               (∑ i, b i x t * fderiv ℝ (fun y ↦ u y t) x (EuclideanSpace.single i 1)) +
               c x t * u x t) = f x t) →
        (∀ z ∈ Q34, |u z.1 z.2| ≤ M₀) →
        (∀ z ∈ Q34, |f z.1 z.2| ≤ M_f) →
        (∀ z₁ ∈ Q34, ∀ z₂ ∈ Q34,
          |f z₁.1 z₁.2 - f z₂.1 z₂.2| ≤ H_f * parabolicDist z₁ z₂ ^ (α : ℝ)) →
        let B := C_S * (M₀ + M_f + H_f)
        (∀ z ∈ Q12, ‖fderiv ℝ (fun y ↦ u y z.2) z.1‖ ≤ B) ∧
        (∀ z ∈ Q12, ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z.2)) z.1‖ ≤ B) ∧
        (∀ z ∈ Q12, |deriv (u z.1) z.2| ≤ B) ∧
        (∀ z₁ ∈ Q12, ∀ z₂ ∈ Q12,
          ‖fderiv ℝ (fun y ↦ u y z₁.2) z₁.1 - fderiv ℝ (fun y ↦ u y z₂.2) z₂.1‖ ≤
            B * parabolicDist z₁ z₂ ^ (α : ℝ)) ∧
        (∀ z₁ ∈ Q12, ∀ z₂ ∈ Q12,
          ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z₁.2)) z₁.1 -
            fderiv ℝ (fderiv ℝ (fun y ↦ u y z₂.2)) z₂.1‖ ≤
            B * parabolicDist z₁ z₂ ^ (α : ℝ)) ∧
        (∀ z₁ ∈ Q12, ∀ z₂ ∈ Q12,
          |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2| ≤
            B * parabolicDist z₁ z₂ ^ (α : ℝ)) := by
  have _ := hLam
  obtain ⟨C_glob, hCglob_pos, hglob⟩ :=
    ParabolicC2HolderSpace.exists_norm_le_euclideanParabolicOperatorL_add_valueL (ι := Fin n)
      hα hα1 hlam Lam (M_coeff := 2 * M_c) (T_max := 1) (by positivity) zero_le_one
  obtain ⟨C_ε, C_rem, hCε_pos, hCrem_pos, hop_le⟩ :=
    norm_op_localized_le (n := n) hα1 hM_c
  obtain ⟨C_it, hCit_pos, hiter⟩ :=
    iteration_absorb (θ := 1 / 2) (m := 2 + (α : ℝ)) (by norm_num) (by norm_num) (by positivity)
  let ε : ℝ := min (1 / 16) (1 / (2 * C_glob * C_ε + 1))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le16 : ε ≤ 1 / 16 := min_le_left _ _
  have hε_absorb : C_glob * C_ε * ε ≤ 1 / 2 := by
    have hle : ε ≤ 1 / (2 * C_glob * C_ε + 1) := min_le_right _ _
    have hden : 0 < 2 * C_glob * C_ε + 1 := by positivity
    calc C_glob * C_ε * ε ≤ C_glob * C_ε * (1 / (2 * C_glob * C_ε + 1)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = C_glob * C_ε / (2 * C_glob * C_ε + 1) := by ring
      _ ≤ 1 / 2 := by rw [div_le_div_iff₀ hden zero_lt_two]; linarith
  let C_mid : ℝ := C_it * (C_glob * C_rem / ε ^ 2 / (1 / 8 : ℝ) ^ (2 + (α : ℝ)) + C_glob)
  have hCmid_pos : 0 < C_mid := by positivity
  let C_S : ℝ := 500000 * (C_mid + 1)
  refine ⟨C_S, by positivity, ?_⟩
  intro a b c f u M₀ M_f H_f hM₀ hMf hHf Q34 Q12
    hu_cd hellip ha_bd ha_h hb_bd hb_h hc_bd hc_h hpde hu_bd hf_bd hf_h B
  -- Step 1: Extend coefficients `a, b, c` from `Q34` to `slab (-1) 0`.
  let π := radialProjBall (n := n) (3 / 4)
  have hπ_lip : LipschitzWith 1 π := lipschitzWith_radialProjBall (by norm_num)
  have hπ_mem : ∀ x, π x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) :=
    radialProjBall_mem_closedBall (by norm_num)
  let a_ext : Fin n → Fin n → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0) ℝ :=
    fun i j ↦ extendHolderToSlab hα hM_c π hπ_lip hπ_mem (a i j) (ha_bd i j) (ha_h i j)
  let b_ext : Fin n → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0) ℝ :=
    fun i ↦ extendHolderToSlab hα hM_c π hπ_lip hπ_mem (b i) (hb_bd i) (hb_h i)
  let c_ext : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0) ℝ :=
    extendHolderToSlab hα hM_c π hπ_lip hπ_mem c hc_bd hc_h
  have ha_ext_norm : ∀ i j, ‖a_ext i j‖ ≤ 2 * M_c := fun i j ↦
    (norm_extendHolderToSlab_le hα hM_c hM_c π hπ_lip hπ_mem (a i j) (ha_bd i j) (ha_h i j)).trans
      (by linarith)
  have hb_ext_norm : ∀ i, ‖b_ext i‖ ≤ 2 * M_c := fun i ↦
    (norm_extendHolderToSlab_le hα hM_c hM_c π hπ_lip hπ_mem (b i) (hb_bd i) (hb_h i)).trans
      (by linarith)
  have hc_ext_norm : ‖c_ext‖ ≤ 2 * M_c :=
    (norm_extendHolderToSlab_le hα hM_c hM_c π hπ_lip hπ_mem c hc_bd hc_h).trans (by linarith)
  have ha_ext_low : ∀ p (ξ : EuclideanSpace ℝ (Fin n)),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a_ext i j p).toQuadraticForm' ξ := fun p ξ ↦ by
    rw [toQuadraticForm'_eq_doubleSum]
    simp only [Matrix.of_apply, a_ext, extendHolderToSlab_apply]
    exact (hellip (π p.1.space, max (-(3 / 4 : ℝ) ^ 2) (min p.1.time 0))
      ⟨hπ_mem _, ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩⟩ ξ).1
  have ha_ext_high : ∀ p (ξ : EuclideanSpace ℝ (Fin n)),
      (Matrix.of fun i j ↦ a_ext i j p).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2 := fun p ξ ↦ by
    rw [toQuadraticForm'_eq_doubleSum]
    simp only [Matrix.of_apply, a_ext, extendHolderToSlab_apply]
    exact (hellip (π p.1.space, max (-(3 / 4 : ℝ) ^ 2) (min p.1.time 0))
      ⟨hπ_mem _, ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩⟩ ξ).2
  have hext_eq : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0, (p.1.space, p.1.time) ∈ Q34 →
      (∀ i j, a_ext i j p = a i j p.1.space p.1.time) ∧
      (∀ i, b_ext i p = b i p.1.space p.1.time) ∧
      c_ext p = c p.1.space p.1.time := fun p hp ↦ by
    have hπx : π p.1.space = p.1.space := radialProjBall_of_mem hp.1
    have hcl : max (-(3 / 4 : ℝ) ^ 2) (min p.1.time 0) = p.1.time := by
      rw [min_eq_left hp.2.2, max_eq_right hp.2.1]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, ?_⟩
    · simp only [a_ext, extendHolderToSlab_apply, hπx, hcl]
    · simp only [b_ext, extendHolderToSlab_apply, hπx, hcl]
    · simp only [c_ext, extendHolderToSlab_apply, hπx, hcl]
  -- Step 2: Define the `α`-Hölder seminorm function `φ_fun(ρ) = H₂(ρ) + H_t(ρ)` on `[5/8, 3/4]`.
  let Q : ℝ → Set (EuclideanSpace ℝ (Fin n) × ℝ) := fun ρ ↦ closedBall 0 ρ ×ˢ Icc (-ρ ^ 2) 0
  let S2 : ℝ → Set ℝ := fun ρ ↦ insert 0 {q : ℝ | ∃ z₁ ∈ Q ρ, ∃ z₂ ∈ Q ρ, z₁ ≠ z₂ ∧
    q = ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z₁.2)) z₁.1 -
      fderiv ℝ (fderiv ℝ (fun y ↦ u y z₂.2)) z₂.1‖ / parabolicDist z₁ z₂ ^ (α : ℝ)}
  let St : ℝ → Set ℝ := fun ρ ↦ insert 0 {q : ℝ | ∃ z₁ ∈ Q ρ, ∃ z₂ ∈ Q ρ, z₁ ≠ z₂ ∧
    q = |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2| / parabolicDist z₁ z₂ ^ (α : ℝ)}
  let H₂ : ℝ → ℝ := fun ρ ↦ sSup (S2 ρ)
  let H_t : ℝ → ℝ := fun ρ ↦ sSup (St ρ)
  let φ_fun : ℝ → ℝ := fun ρ ↦ H₂ ρ + H_t ρ
  -- Bound `S2 ρ`, `St ρ` above using any localization `w` with inner radius `r_a > ρ`:
  have hS_le_w : ∀ {ρ r_a r_b : ℝ}
      {w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ (by norm_num : (-1 : ℝ) < 0)},
      0 < r_a → r_a < r_b → r_b < 1 → 0 ≤ ρ → ρ < r_a →
      (∀ p, w p = if ‖p.1.space‖ < r_b
        then parabolicCutoff r_a r_b p.1.space p.1.time * u p.1.space p.1.time else 0) →
      (∀ q ∈ S2 ρ, q ≤ ‖ParabolicC2HolderSpace.spatialSecondFDerivL w‖) ∧
      (∀ q ∈ St ρ, q ≤ ‖ParabolicC2HolderSpace.timeDerivL w‖) := by
    intro ρ r_a r_b w hra hrab hrb hρ0 hρa hw
    have hρsq_lt : ρ ^ 2 < r_a ^ 2 := by
      rw [sq, sq]; exact mul_lt_mul'' hρa hρa hρ0 hρ0
    have hrasq_lt : r_a ^ 2 < 1 := by
      have hra1 : r_a < 1 := hrab.trans hrb
      simpa only [one_mul, sq] using mul_lt_mul'' hra1 hra1 hra.le hra.le
    refine ⟨?_, ?_⟩
    · rintro q (rfl | ⟨z₁, hz₁, z₂, hz₂, hne, rfl⟩)
      · exact norm_nonneg _
      · have hp₁ : z₁.2 ∈ Icc (-1 : ℝ) 0 := ⟨by linarith [hz₁.2.1, hρsq_lt, hrasq_lt], hz₁.2.2⟩
        have hp₂ : z₂.2 ∈ Icc (-1 : ℝ) 0 := ⟨by linarith [hz₂.2.1, hρsq_lt, hrasq_lt], hz₂.2.2⟩
        let p₁ : slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0 := slabMk z₁.1 ⟨z₁.2, hp₁⟩
        let p₂ : slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0 := slabMk z₂.1 ⟨z₂.2, hp₂⟩
        have h1 := (localizeInterior_derivs_eq_u hra hrab hrb hu_cd hw p₁
          (by simpa [p₁] using (mem_closedBall_zero_iff.mp hz₁.1).trans_lt hρa)
          (by simpa [p₁] using show -r_a ^ 2 < z₁.2 by linarith [hz₁.2.1, hρsq_lt])).1
        have h2 := (localizeInterior_derivs_eq_u hra hrab hrb hu_cd hw p₂
          (by simpa [p₂] using (mem_closedBall_zero_iff.mp hz₂.1).trans_lt hρa)
          (by simpa [p₂] using show -r_a ^ 2 < z₂.2 by linarith [hz₂.2.1, hρsq_lt])).1
        rw [div_le_iff₀ (Real.rpow_pos_of_pos (parabolicDist_pos_of_ne hne) _)]
        have hsub := holderSpace_norm_sub_le (ParabolicC2HolderSpace.spatialSecondFDerivL w) p₁ p₂
        rw [h1, h2, dist_slab_eq_parabolicDist] at hsub
        simpa [p₁, p₂] using hsub
    · rintro q (rfl | ⟨z₁, hz₁, z₂, hz₂, hne, rfl⟩)
      · exact norm_nonneg _
      · have hp₁ : z₁.2 ∈ Icc (-1 : ℝ) 0 := ⟨by linarith [hz₁.2.1, hρsq_lt, hrasq_lt], hz₁.2.2⟩
        have hp₂ : z₂.2 ∈ Icc (-1 : ℝ) 0 := ⟨by linarith [hz₂.2.1, hρsq_lt, hrasq_lt], hz₂.2.2⟩
        let p₁ : slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0 := slabMk z₁.1 ⟨z₁.2, hp₁⟩
        let p₂ : slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0 := slabMk z₂.1 ⟨z₂.2, hp₂⟩
        have h1 := (localizeInterior_derivs_eq_u hra hrab hrb hu_cd hw p₁
          (by simpa [p₁] using (mem_closedBall_zero_iff.mp hz₁.1).trans_lt hρa)
          (by simpa [p₁] using show -r_a ^ 2 < z₁.2 by linarith [hz₁.2.1, hρsq_lt])).2
        have h2 := (localizeInterior_derivs_eq_u hra hrab hrb hu_cd hw p₂
          (by simpa [p₂] using (mem_closedBall_zero_iff.mp hz₂.1).trans_lt hρa)
          (by simpa [p₂] using show -r_a ^ 2 < z₂.2 by linarith [hz₂.2.1, hρsq_lt])).2
        rw [div_le_iff₀ (Real.rpow_pos_of_pos (parabolicDist_pos_of_ne hne) _)]
        have hsub := holderSpace_norm_sub_le (ParabolicC2HolderSpace.timeDerivL w) p₁ p₂
        rw [h1, h2, Real.norm_eq_abs, dist_slab_eq_parabolicDist] at hsub
        simpa [p₁, p₂] using hsub
  obtain ⟨w₀, hw₀_eq, _⟩ :=
    exists_localizeInteriorToSlab (α := α) hα1.le (r := 13 / 16) (R := 7 / 8)
      (by norm_num) (by norm_num) (by norm_num) hu_cd
  have hS2_bdd : ∀ ρ, 0 ≤ ρ → ρ ≤ 3 / 4 → BddAbove (S2 ρ) := fun ρ hρ0 hρ ↦
    ⟨_, (hS_le_w (by norm_num) (by norm_num) (by norm_num) hρ0 (by linarith) hw₀_eq).1⟩
  have hSt_bdd : ∀ ρ, 0 ≤ ρ → ρ ≤ 3 / 4 → BddAbove (St ρ) := fun ρ hρ0 hρ ↦
    ⟨_, (hS_le_w (by norm_num) (by norm_num) (by norm_num) hρ0 (by linarith) hw₀_eq).2⟩
  have hH2_nn : ∀ ρ, 0 ≤ ρ → ρ ≤ 3 / 4 → 0 ≤ H₂ ρ := fun ρ hρ0 hρ ↦
    le_csSup (hS2_bdd ρ hρ0 hρ) (mem_insert 0 _)
  have hHt_nn : ∀ ρ, 0 ≤ ρ → ρ ≤ 3 / 4 → 0 ≤ H_t ρ := fun ρ hρ0 hρ ↦
    le_csSup (hSt_bdd ρ hρ0 hρ) (mem_insert 0 _)
  have hH2_spec : ∀ ρ, 0 ≤ ρ → ρ ≤ 3 / 4 → ∀ z₁ ∈ Q ρ, ∀ z₂ ∈ Q ρ,
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z₁.2)) z₁.1 -
        fderiv ℝ (fderiv ℝ (fun y ↦ u y z₂.2)) z₂.1‖ ≤ H₂ ρ * parabolicDist z₁ z₂ ^ (α : ℝ) := by
    intro ρ hρ0 hρ z₁ hz₁ z₂ hz₂
    by_cases hne : z₁ = z₂
    · subst hne; rw [parabolicDist_self, Real.zero_rpow (by exact_mod_cast hα.ne'), mul_zero]; simp
    · rw [← div_le_iff₀ (Real.rpow_pos_of_pos (parabolicDist_pos_of_ne hne) _)]
      exact le_csSup (hS2_bdd ρ hρ0 hρ) (mem_insert_of_mem 0 ⟨z₁, hz₁, z₂, hz₂, hne, rfl⟩)
  have hHt_spec : ∀ ρ, 0 ≤ ρ → ρ ≤ 3 / 4 → ∀ z₁ ∈ Q ρ, ∀ z₂ ∈ Q ρ,
      |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2| ≤ H_t ρ * parabolicDist z₁ z₂ ^ (α : ℝ) := by
    intro ρ hρ0 hρ z₁ hz₁ z₂ hz₂
    by_cases hne : z₁ = z₂
    · subst hne; rw [parabolicDist_self, Real.zero_rpow (by exact_mod_cast hα.ne'), mul_zero]; simp
    · rw [← div_le_iff₀ (Real.rpow_pos_of_pos (parabolicDist_pos_of_ne hne) _)]
      exact le_csSup (hSt_bdd ρ hρ0 hρ) (mem_insert_of_mem 0 ⟨z₁, hz₁, z₂, hz₂, hne, rfl⟩)
  -- Step 3: Verify the absorption inequality on `[5/8, 3/4]` and run `iteration_absorb`.
  have hstep : ∀ r ∈ Icc (5 / 8 : ℝ) (3 / 4), ∀ R ∈ Icc (5 / 8 : ℝ) (3 / 4), r < R →
      φ_fun r ≤ (1 / 2) * φ_fun R +
        (C_glob * C_rem * (M₀ + M_f + H_f) / ε ^ 2) / (R - r) ^ (2 + (α : ℝ)) +
        C_glob * M₀ := by
    intro r hr R hR hlt
    let δ := R - r
    let r_a := r + δ / 4
    let r_b := r + δ / 2
    have hδ_pos : 0 < δ := sub_pos.mpr hlt
    have hrb_nn : 0 ≤ r_b := by dsimp only [r_b]; linarith [hr.1]
    have hrb_le34 : r_b ≤ 3 / 4 := by dsimp only [r_b, δ]; linarith [hR.2]
    have hrb_sq34 : r_b ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
      rw [sq, sq]; exact mul_le_mul hrb_le34 hrb_le34 hrb_nn (by norm_num)
    have hR_sq34 : R ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
      rw [sq, sq]; exact mul_le_mul hR.2 hR.2 (by linarith [hR.1]) (by norm_num)
    have hmid_sq : ((r_a + r_b) / 2) ^ 2 ≤ r_b ^ 2 := by
      have h1 : 0 ≤ (r_a + r_b) / 2 := by dsimp only [r_a, r_b]; linarith [hr.1]
      have h2 : (r_a + r_b) / 2 ≤ r_b := by dsimp only [r_a, r_b]; linarith
      rw [sq, sq]; exact mul_le_mul h2 h2 h1 hrb_nn
    obtain ⟨w, hw_eq, hw_tr⟩ :=
      exists_localizeInteriorToSlab (α := α) hα1.le (r := r_a) (R := r_b)
        (by dsimp only [r_a]; linarith [hr.1])
        (by dsimp only [r_a, r_b]; linarith)
        (by linarith [hrb_le34]) hu_cd
    have hval_bd : ‖ParabolicC2HolderSpace.valueL w‖ ≤ M₀ := by
      refine (BoundedContinuousFunction.norm_le hM₀).2 fun p ↦ ?_
      rw [ParabolicC2HolderSpace.valueL_apply, Real.norm_eq_abs, hw_eq p]
      split_ifs with hx
      · by_cases ht : -r_b ^ 2 ≤ p.1.time
        · rw [abs_mul]
          have hχ1 : |parabolicCutoff r_a r_b p.1.space p.1.time| ≤ 1 := by
            rw [abs_of_nonneg (parabolicCutoff_mem_Icc r_a r_b _ _).1]
            exact (parabolicCutoff_mem_Icc r_a r_b _ _).2
          have hp34 : (p.1.space, p.1.time) ∈ Q34 :=
            ⟨mem_closedBall_zero_iff.mpr (by linarith [hrb_le34]),
              ⟨by linarith [ht, hrb_sq34], (mem_slab.mp p.2).2⟩⟩
          exact (mul_le_mul hχ1 (hu_bd _ hp34) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
        · rw [parabolicCutoff_eq_zero_of_time (by dsimp only [r_a]; linarith [hr.1])
            (by dsimp only [r_a, r_b]; linarith) p.1.space
            (by linarith [lt_of_not_ge ht, hmid_sq]),
            zero_mul, abs_zero]
          exact hM₀
      · rw [abs_zero]; exact hM₀
    have hglobal_w := hglob (by norm_num : (-1 : ℝ) < 0) (by norm_num)
      a_ext b_ext c_ext ha_ext_low ha_ext_high ha_ext_norm hb_ext_norm hc_ext_norm w
    rw [hw_tr, norm_zero, add_zero] at hglobal_w
    have hop_w := hop_le (by linarith [hr.1]) hlt hR.2 hε_pos hε_le16
      hM₀ hMf hHf (hH2_nn R (by linarith [hR.1]) hR.2) (hHt_nn R (by linarith [hR.1]) hR.2)
      hu_cd hext_eq ha_bd ha_h hb_bd hb_h hpde
      (fun z hz ↦ hu_bd z ⟨closedBall_subset_closedBall hR.2 hz.1,
        ⟨by linarith [hz.2.1, hR_sq34], hz.2.2⟩⟩)
      hf_bd hf_h (hH2_spec R (by linarith [hR.1]) hR.2) (hHt_spec R (by linarith [hR.1]) hR.2) hw_eq
    have hSw := hS_le_w (ρ := r) (by dsimp only [r_a]; linarith [hr.1])
      (by dsimp only [r_a, r_b]; linarith) (by linarith [hrb_le34]) (by linarith [hr.1])
      (by dsimp only [r_a]; linarith) hw_eq
    have hH2_r : H₂ r ≤ ‖ParabolicC2HolderSpace.spatialSecondFDerivL w‖ :=
      csSup_le ⟨0, mem_insert 0 _⟩ hSw.1
    have hHt_r : H_t r ≤ ‖ParabolicC2HolderSpace.timeDerivL w‖ :=
      csSup_le ⟨0, mem_insert 0 _⟩ hSw.2
    have hφ_w : φ_fun r ≤ ‖w‖ := (add_le_add hH2_r hHt_r).trans
      (ParabolicC2HolderSpace.norm_spatialSecondFDerivL_add_norm_timeDerivL_le w)
    have hφR_nn : 0 ≤ φ_fun R :=
      add_nonneg (hH2_nn R (by linarith [hR.1]) hR.2) (hHt_nn R (by linarith [hR.1]) hR.2)
    calc φ_fun r ≤ ‖w‖ := hφ_w
      _ ≤ C_glob *
            (‖ParabolicC2HolderSpace.euclideanParabolicOperatorL hα1.le a_ext b_ext c_ext w‖ +
            ‖ParabolicC2HolderSpace.valueL w‖) := hglobal_w
      _ ≤ C_glob * ((C_ε * ε * φ_fun R +
            C_rem * (M₀ + M_f + H_f) / (ε ^ 2 * δ ^ (2 + (α : ℝ)))) + M₀) :=
          mul_le_mul_of_nonneg_left (add_le_add hop_w hval_bd) hCglob_pos.le
      _ = (C_glob * C_ε * ε) * φ_fun R +
          (C_glob * C_rem * (M₀ + M_f + H_f) / ε ^ 2) / δ ^ (2 + (α : ℝ)) + C_glob * M₀ := by ring
      _ ≤ (1 / 2) * φ_fun R +
          (C_glob * C_rem * (M₀ + M_f + H_f) / ε ^ 2) / (R - r) ^ (2 + (α : ℝ)) +
          C_glob * M₀ := by
          linarith [mul_le_mul_of_nonneg_right hε_absorb hφR_nn]
  have hφ_mono : ∀ r₁ ∈ Icc (5 / 8 : ℝ) (3 / 4), ∀ r₂ ∈ Icc (5 / 8 : ℝ) (3 / 4),
      r₁ ≤ r₂ → φ_fun r₁ ≤ φ_fun r₂ := fun r₁ hr₁ r₂ hr₂ hle ↦ by
    have hsq : r₁ ^ 2 ≤ r₂ ^ 2 := by
      rw [sq, sq]; exact mul_le_mul hle hle (by linarith [hr₁.1]) (by linarith [hr₂.1])
    have hQsub : Q r₁ ⊆ Q r₂ := fun z hz ↦
      ⟨closedBall_subset_closedBall hle hz.1, ⟨by linarith [hz.2.1, hsq], hz.2.2⟩⟩
    have h1 : H₂ r₁ ≤ H₂ r₂ := csSup_le_csSup (hS2_bdd r₂ (by linarith [hr₂.1]) hr₂.2)
      ⟨0, mem_insert 0 _⟩
      (insert_subset_insert fun q ⟨z₁, hz₁, z₂, hz₂, hne, hq⟩ ↦
        ⟨z₁, hQsub hz₁, z₂, hQsub hz₂, hne, hq⟩)
    have h2 : H_t r₁ ≤ H_t r₂ := csSup_le_csSup (hSt_bdd r₂ (by linarith [hr₂.1]) hr₂.2)
      ⟨0, mem_insert 0 _⟩
      (insert_subset_insert fun q ⟨z₁, hz₁, z₂, hz₂, hne, hq⟩ ↦
        ⟨z₁, hQsub hz₁, z₂, hQsub hz₂, hne, hq⟩)
    exact add_le_add h1 h2
  have hφ_58 : φ_fun (5 / 8) ≤ C_mid * (M₀ + M_f + H_f) := by
    have hit := hiter (r₀ := 5 / 8) (R₀ := 3 / 4)
      (A := C_glob * C_rem * (M₀ + M_f + H_f) / ε ^ 2) (B := C_glob * M₀)
      (by norm_num) (by positivity) (by positivity)
      (fun r hr ↦ add_nonneg (hH2_nn r (by linarith [hr.1]) hr.2)
        (hHt_nn r (by linarith [hr.1]) hr.2))
      hφ_mono hstep
    have hdiff : (3 / 4 : ℝ) - 5 / 8 = 1 / 8 := by norm_num
    rw [hdiff] at hit
    refine hit.trans ?_
    have hB_le : C_glob * M₀ ≤ C_glob * (M₀ + M_f + H_f) :=
      mul_le_mul_of_nonneg_left (by linarith) hCglob_pos.le
    dsimp only [C_mid]
    have heq : C_it * (C_glob * C_rem * (M₀ + M_f + H_f) / ε ^ 2 / (1 / 8 : ℝ) ^ (2 + (α : ℝ)) +
        C_glob * (M₀ + M_f + H_f)) =
        C_it * (C_glob * C_rem / ε ^ 2 / (1 / 8 : ℝ) ^ (2 + (α : ℝ)) + C_glob) *
          (M₀ + M_f + H_f) := by ring
    linarith [mul_le_mul_of_nonneg_left hB_le hCit_pos.le]
  -- Step 4: Deduce all 6 bounds on `Q12` via `c2_bounds_of_holder_semis`.
  have hH2_58 : H₂ (5 / 8) ≤ C_mid * (M₀ + M_f + H_f) := by
    linarith [hHt_nn (5 / 8) (by norm_num) (by norm_num)]
  have hHt_58 : H_t (5 / 8) ≤ C_mid * (M₀ + M_f + H_f) := by
    linarith [hH2_nn (5 / 8) (by norm_num) (by norm_num)]
  have hres := c2_bounds_of_holder_semis (K := univ) convex_univ
    (fun _ _ _ _ _ _ ↦ mem_univ _) (fun _ ↦ Or.inl (mem_univ _))
    hα1 hCmid_pos.le hM₀ (by positivity) (by linarith : M₀ ≤ M₀ + M_f + H_f)
    (fun x hx t ht ↦ hu_cd (x, t) ⟨by
      rw [mem_ball_zero_iff]; exact (mem_closedBall_zero_iff.mp hx.1).trans_lt (by norm_num),
      ⟨by linarith [ht.1], ht.2⟩⟩)
    (fun z hz ↦ hu_bd z ⟨closedBall_subset_closedBall (by norm_num) hz.1.1,
      ⟨by linarith [hz.2.1], hz.2.2⟩⟩)
    (fun z₁ hz₁ z₂ hz₂ ↦ (hH2_spec (5 / 8) (by norm_num) (by norm_num) z₁ ⟨hz₁.1.1, hz₁.2⟩
      z₂ ⟨hz₂.1.1, hz₂.2⟩).trans
      (mul_le_mul_of_nonneg_right hH2_58 (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)))
    (fun z₁ hz₁ z₂ hz₂ ↦ (hHt_spec (5 / 8) (by norm_num) (by norm_num) z₁ ⟨hz₁.1.1, hz₁.2⟩
      z₂ ⟨hz₂.1.1, hz₂.2⟩).trans
      (mul_le_mul_of_nonneg_right hHt_58 (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)))
  simpa only [inter_univ] using hres

end InteriorSchauder

end TauCeti.PDE
