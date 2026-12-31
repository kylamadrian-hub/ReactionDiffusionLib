/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.DomainGeometry
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import ReactionDiffusionLib.LamLou.Internal.Comparison.Weight
import ReactionDiffusionLib.LamLou.Internal.GenMaxPrinciple.SmoothBall

/-!
# Boundary geometry of a smooth domain for the boundary local maximum principle (internal)

* `touch_eq_smul`: if a ball `B(c, ρ) ⊆ Ω̄` touches `∂Ω` at `y` and `Ω̄` lies (to second order)
  on one side of the hyperplane through `y` with normal `ν`, then `c − y = ρ ν`.
* `exists_uniform_trap`: uniform quadratic trapping of `Ω` near each boundary point between the
  paraboloids `⟪x − y, n(y)⟫ = ± K ‖x − y‖²`, with `n = inwardUnitNormal Ω` (from
  `TauCeti.PDE.exists_uniform_exterior_sphere_and_quadratic_trap`).
* `ball_subset_of_trap`: the uniform interior ball `B(y + ρ₀ n(y), ρ₀) ⊆ Ω`.
* `exists_frontier_eq_add_smul`: a point at distance `σ` from `∂Ω` is `y + σ n(y)` for a boundary
  point `y`.
* `segment_subset_of_inner_neg`: from such a point, a segment in a direction `−d` with
  `⟪d, n(y)⟫ < 0` stays at distance `≥ σ` from `∂Ω`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Huska

open Metric Set Filter Topology TauCeti.PDE
open scoped RealInnerProductSpace

variable {N : ℕ}

/-- **Touching balls are centred on the normal.** -/
theorem touch_eq_smul {Ω : Set (EuclideanSpace ℝ (Fin N))} {c y ν : EuclideanSpace ℝ (Fin N)}
    {ρ r₀ K : ℝ} (hρ : 0 < ρ) (hr₀ : 0 < r₀) (hK : 0 < K) (hν : ‖ν‖ = 1)
    (hball : ball c ρ ⊆ closure Ω) (hcy : ‖c - y‖ = ρ)
    (hext : ∀ x ∈ ball y r₀, ⟪x - y, ν⟫ < -(K * ‖x - y‖ ^ 2) → x ∉ closure Ω) :
    c - y = ρ • ν := by
  set e : EuclideanSpace ℝ (Fin N) := ρ⁻¹ • (c - y) with he
  have hce : c - y = ρ • e := by rw [he, smul_inv_smul₀ hρ.ne']
  have hen : ‖e‖ = 1 := by
    rw [he, norm_smul, hcy, Real.norm_of_nonneg (inv_nonneg.2 hρ.le), inv_mul_cancel₀ hρ.ne']
  rw [hce]
  by_contra hne
  have hne' : e ≠ ν := fun h => hne (by rw [h])
  set w := e - ν with hw
  have hw0 : w ≠ 0 := sub_ne_zero.2 hne'
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hww : ‖w‖ ^ 2 = 2 - 2 * ⟪e, ν⟫ := by
    rw [hw, @norm_sub_sq_real, hen, hν]; ring
  have hwe : ⟪w, e⟫ = ‖w‖ ^ 2 / 2 := by
    rw [hww, hw, inner_sub_left, real_inner_self_eq_norm_sq, hen, real_inner_comm]; ring
  have hwν : ⟪w, ν⟫ = -(‖w‖ ^ 2 / 2) := by
    rw [hww, hw, inner_sub_left, real_inner_self_eq_norm_sq, hν]; ring
  have hw2 : ‖w‖ ≤ 2 := by
    calc ‖w‖ ≤ ‖e‖ + ‖ν‖ := norm_sub_le _ _
      _ = 2 := by rw [hen, hν]; norm_num
  set ε : ℝ := min ρ (min (1 / (2 * K)) (r₀ / 2)) / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hερ : ε < ρ := by
    have := min_le_left ρ (min (1 / (2 * K)) (r₀ / 2)); rw [hε]; linarith
  have hεK : ε < 1 / (2 * K) := by
    have h1 := min_le_right ρ (min (1 / (2 * K)) (r₀ / 2))
    have h2 := min_le_left (1 / (2 * K)) (r₀ / 2)
    have : 0 < 1 / (2 * K) := by positivity
    rw [hε]; linarith
  have hεr : ε < r₀ / 2 := by
    have h1 := min_le_right ρ (min (1 / (2 * K)) (r₀ / 2))
    have h2 := min_le_right (1 / (2 * K)) (r₀ / 2)
    rw [hε]; linarith
  set x := y + ε • w with hx
  have hxy : x - y = ε • w := by rw [hx]; abel
  have hin : x ∈ ball c ρ := by
    rw [mem_ball, dist_eq_norm]
    have h1 : x - c = ε • w - ρ • e := by
      have : c = y + ρ • e := by rw [← hce]; abel
      rw [this, hx]; abel
    have h2 : ‖x - c‖ ^ 2 < ρ ^ 2 := by
      rw [h1, @norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hε0.le,
        Real.norm_of_nonneg hρ.le, hen, real_inner_smul_left, real_inner_smul_right, hwe]
      have h3 : ε * ‖w‖ ^ 2 * ε < ε * ‖w‖ ^ 2 * ρ := mul_lt_mul_of_pos_left hερ (by positivity)
      nlinarith [h3]
    nlinarith [norm_nonneg (x - c)]
  refine hext x ?_ ?_ (hball hin)
  · rw [mem_ball, dist_eq_norm, hxy, norm_smul, Real.norm_of_nonneg hε0.le]
    nlinarith
  · rw [hxy, real_inner_smul_left, hwν, norm_smul, Real.norm_of_nonneg hε0.le]
    have h1 : K * ε < 1 / 2 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * K)).1 hεK
      linarith
    have h2 : 0 < ε * ‖w‖ ^ 2 := by positivity
    nlinarith

/-- **Uniform quadratic trapping with the inward unit normal.** -/
theorem exists_uniform_trap {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsSmoothConnectedDomain Ω)
    (hN : 0 < N) :
    ∃ r₀ K : ℝ, 0 < r₀ ∧ 1 ≤ K ∧ ∀ y ∈ frontier Ω, ‖inwardUnitNormal Ω y‖ = 1 ∧
      (∀ x ∈ ball y r₀, x ∈ closure Ω → -(K * ‖x - y‖ ^ 2) ≤ ⟪x - y, inwardUnitNormal Ω y⟫) ∧
      (∀ x ∈ ball y r₀, K * ‖x - y‖ ^ 2 < ⟪x - y, inwardUnitNormal Ω y⟫ → x ∈ Ω) ∧
      (∀ x ∈ ball y r₀, ⟪x - y, inwardUnitNormal Ω y⟫ < -(K * ‖x - y‖ ^ 2) → x ∉ closure Ω) := by
  obtain ⟨r₀, K, hr₀, hK, htrap⟩ := exists_uniform_exterior_sphere_and_quadratic_trap
    (Comparison.isC2AlphaDomain_of_smooth hΩ hN)
  refine ⟨r₀, K, hr₀, hK, fun y hy => ?_⟩
  obtain ⟨ν, hν, -, hlow, hin, hout⟩ := htrap y hy
  obtain ⟨hn1, R, hR, hball⟩ := exists_ball_subset_of_isSmoothBoundedDomain
    (isSmoothConnectedDomain_iff.mp hΩ).1 hy
  have heq := touch_eq_smul (c := y + R • inwardUnitNormal Ω y) hR hr₀ (by linarith) hν
    (hball.trans subset_closure) (by rw [add_sub_cancel_left, norm_smul, hn1,
      Real.norm_of_nonneg hR.le, mul_one]) hout
  rw [add_sub_cancel_left] at heq
  have hνn : inwardUnitNormal Ω y = ν := smul_right_injective _ hR.ne' heq
  rw [hνn]
  exact ⟨hν, hlow, hin, hout⟩

/-- **The uniform interior ball.** -/
theorem ball_subset_of_trap {Ω : Set (EuclideanSpace ℝ (Fin N))} {y ν : EuclideanSpace ℝ (Fin N)}
    {r₀ K ρ₀ : ℝ} (hK : 0 < K) (hρ₀ : 0 < ρ₀) (hρK : ρ₀ ≤ 1 / (2 * K)) (hρr : ρ₀ ≤ r₀ / 2)
    (hν : ‖ν‖ = 1) (hin : ∀ x ∈ ball y r₀, K * ‖x - y‖ ^ 2 < ⟪x - y, ν⟫ → x ∈ Ω) :
    ball (y + ρ₀ • ν) ρ₀ ⊆ Ω := by
  intro x hx
  rw [mem_ball, dist_eq_norm] at hx
  have h1 : x - (y + ρ₀ • ν) = (x - y) - ρ₀ • ν := by abel
  rw [h1] at hx
  have h2 : ‖(x - y) - ρ₀ • ν‖ ^ 2 < ρ₀ ^ 2 := by nlinarith [norm_nonneg ((x - y) - ρ₀ • ν)]
  rw [@norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hρ₀.le, hν, real_inner_smul_right] at h2
  have h3 : ‖x - y‖ ^ 2 < 2 * ρ₀ * ⟪x - y, ν⟫ := by nlinarith
  refine hin x ?_ ?_
  · rw [mem_ball, dist_eq_norm]
    have h4 : ⟪x - y, ν⟫ ≤ ‖x - y‖ := by
      have := real_inner_le_norm (x - y) ν; rwa [hν, mul_one] at this
    have h5 : ‖x - y‖ < 2 * ρ₀ := by
      by_contra h; push Not at h
      have : 0 ≤ ‖x - y‖ := norm_nonneg _
      nlinarith
    linarith
  · have h6 : 2 * ρ₀ * K ≤ 1 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * K)).1 hρK; linarith
    have h7 : 0 < ⟪x - y, ν⟫ := by
      by_contra h; push Not at h
      nlinarith [sq_nonneg ‖x - y‖]
    nlinarith [sq_nonneg ‖x - y‖]

/-- **Points at distance `σ` from `Ωᶜ` lie on the inward normal of a boundary point.** -/
theorem exists_frontier_eq_add_smul {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {x : EuclideanSpace ℝ (Fin N)} {σ r₀ K : ℝ} (hΩo : IsOpen Ω) (hne : (Ωᶜ).Nonempty)
    (hσ : 0 < σ) (hr₀ : 0 < r₀) (hK : 0 < K)
    (hx : infDist x Ωᶜ = σ)
    (htrap : ∀ y ∈ frontier Ω, ‖inwardUnitNormal Ω y‖ = 1 ∧
      ∀ z ∈ ball y r₀, ⟪z - y, inwardUnitNormal Ω y⟫ < -(K * ‖z - y‖ ^ 2) → z ∉ closure Ω) :
    ∃ y ∈ frontier Ω, x = y + σ • inwardUnitNormal Ω y ∧ ball x σ ⊆ Ω := by
  obtain ⟨y, hy, hxy⟩ := hΩo.isClosed_compl.exists_infDist_eq_dist hne x
  have hball : ball x σ ⊆ Ω := by
    intro z hz
    by_contra hzΩ
    have := infDist_le_dist_of_mem (x := x) (show z ∈ Ωᶜ from hzΩ)
    rw [mem_ball, dist_comm] at hz
    linarith
  have hycl : y ∈ closure Ω := by
    refine closure_mono hball ?_
    rw [closure_ball x hσ.ne', mem_closedBall, dist_comm, ← hxy, hx]
  have hyf : y ∈ frontier Ω := by
    rw [hΩo.frontier_eq]; exact ⟨hycl, hy⟩
  obtain ⟨hn, hext⟩ := htrap y hyf
  have heq := touch_eq_smul (c := x) hσ hr₀ hK hn (hball.trans subset_closure)
    (by rw [← dist_eq_norm, hxy.symm, hx]) hext
  exact ⟨y, hyf, by rw [← heq]; abel, hball⟩

/-- **Moving away from the boundary along an inward direction.** If `B(x, σ) ⊆ Ω`,
`x = y + σ ν`, `B(y + ρ₀ ν, ρ₀) ⊆ Ω` with `σ < ρ₀`, and `⟪d, ν⟫ < 0`, then for small `τ > 0`
the balls `B(x − τ d, σ)` lie in `Ω`. -/
theorem ball_sub_smul_subset {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {x y ν d : EuclideanSpace ℝ (Fin N)} {σ ρ₀ τ : ℝ} (hσρ : σ < ρ₀) (hν : ‖ν‖ = 1)
    (hd : ‖d‖ = 1) (hxy : x = y + σ • ν) (hball : ball (y + ρ₀ • ν) ρ₀ ⊆ Ω) (hτ : 0 ≤ τ)
    (hτle : τ ≤ 2 * (ρ₀ - σ) * (-⟪d, ν⟫)) :
    ball (x - τ • d) σ ⊆ Ω := by
  intro z hz
  apply hball
  rw [mem_ball, dist_eq_norm] at hz ⊢
  have h1 : x - τ • d - (y + ρ₀ • ν) = (σ - ρ₀) • ν - τ • d := by rw [hxy]; module
  have h2 : ‖(σ - ρ₀) • ν - τ • d‖ ≤ ρ₀ - σ := by
    have h3 : ‖(σ - ρ₀) • ν - τ • d‖ ^ 2 ≤ (ρ₀ - σ) ^ 2 := by
      rw [@norm_sub_sq_real, norm_smul, norm_smul, hν, hd, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hτ, real_inner_smul_left, real_inner_smul_right, abs_of_nonpos (by linarith),
        real_inner_comm]
      nlinarith
    nlinarith [norm_nonneg ((σ - ρ₀) • ν - τ • d)]
  calc ‖z - (y + ρ₀ • ν)‖ = ‖(z - (x - τ • d)) + (x - τ • d - (y + ρ₀ • ν))‖ := by
        congr 1; abel
    _ ≤ ‖z - (x - τ • d)‖ + ‖x - τ • d - (y + ρ₀ • ν)‖ := norm_add_le _ _
    _ < σ + (ρ₀ - σ) := by rw [h1]; linarith
    _ = ρ₀ := by ring

end ReactionDiffusionLib.LamLou.Internal.Ch01Huska

end
