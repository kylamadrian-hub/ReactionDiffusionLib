/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.InteriorBall

/-!
# Exterior balls at boundary points of `C^{2,α}` domains

The exterior counterpart of `ObliqueProblem.exists_ball_subset_of_isC2AlphaDomain`: at
`z ∈ ∂Ω`, with `ν` the inward unit normal, some ball `B_R(z − R ν)` does not meet `Ω`. Same proof
(boundary-flattening chart `Φ`, `φ = Φ(·)₀`, `ν = ∇φ(z)/‖∇φ(z)‖`), with the Taylor bound
`φ(x) ≤ Dφ(z)(x − z) + M‖x − z‖²`. Used for the boundary trace of `W̊^1_q` functions (the
pointwise boundary condition of a strong solution, Lam–Lou p. 15).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.exists_ball_disjoint_of_isC2AlphaDomain`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

open Set Filter Topology Metric TauCeti.PDE
open scoped InnerProductSpace NNReal

variable {n : ℕ}

/-- **Exterior sphere condition** on a `C^{2,α}` domain: for `z ∈ ∂Ω` and `ν` the inward unit
normal at `z`, some ball `B_R(z − R ν)` is disjoint from `Ω`. -/
theorem exists_ball_disjoint_of_isC2AlphaDomain {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {α : ℝ≥0} (hΩ : IsC2AlphaDomain hn Ω α)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ frontier Ω) :
    ∃ R > 0, ∀ x ∈ ball (z - R • inwardUnitNormal Ω z) R, x ∉ Ω := by
  obtain ⟨U, V, Φ, Ψ, _, hU, hV, hzU, hΦUV, hΨVU, hL, hR, hΦ, hΨ, _, _, hmem⟩ :=
    ((isC2AlphaDomain_iff hn Ω α).1 hΩ).2.2.2 z hz
  set i0 : Fin n := ⟨0, hn⟩
  set φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ Φ y i0 with hφdef
  let P : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := EuclideanSpace.proj i0
  have hφP : φ = fun y ↦ P (Φ y) := rfl
  have hφ2 : ContDiffOn ℝ 2 φ U := by
    rw [hφP]; exact P.contDiff.comp_contDiffOn hΦ
  obtain ⟨hφz, hg, hν⟩ := ObliqueProblem.inwardUnitNormal_eq_of_chart hΩ.isOpen hU hV hΦUV
    hΨVU hL hR hΦ hΨ hmem hzU hz
  set g := gradient φ z with hgdef
  have hgpos : 0 < ‖g‖ := norm_pos_iff.2 hg
  obtain ⟨r₁, hr₁, hr₁U⟩ := Metric.isOpen_iff.1 hU z hzU
  have hνnorm : ‖‖g‖⁻¹ • g‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hgpos.ne']
  set r₂ : ℝ := r₁ / 2 with hr₂
  have hr₂pos : 0 < r₂ := by positivity
  have hcb : closedBall z r₂ ⊆ U := fun x hx ↦ hr₁U (closedBall_subset_ball
    (by rw [hr₂]; linarith) hx)
  have hD1 : ContDiffOn ℝ 1 (fderiv ℝ φ) U := hφ2.fderiv_of_isOpen hU (by norm_num)
  obtain ⟨C, hC'⟩ := (isCompact_closedBall z r₂).exists_bound_of_continuousOn
    ((hD1.continuousOn_fderiv_of_isOpen hU le_rfl).mono hcb).norm
  have hC : ∀ x ∈ closedBall z r₂, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ C := fun x hx ↦ by
    simpa using hC' x hx
  set M : ℝ := max C 1 with hMdef
  have hMpos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hdiff1 : ∀ x ∈ U, DifferentiableAt ℝ (fderiv ℝ φ) x := fun x hx ↦
    (hD1.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hdiff0 : ∀ x ∈ U, DifferentiableAt ℝ φ x := fun x hx ↦
    (hφ2.contDiffAt (hU.mem_nhds hx)).differentiableAt two_ne_zero
  have hlip : ∀ y ∈ closedBall z r₂, ‖fderiv ℝ φ y - fderiv ℝ φ z‖ ≤ M * ‖y - z‖ :=
    fun y hy ↦ (convex_closedBall z r₂).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx ↦ hdiff1 x (hcb hx)) (fun x hx ↦ (hC x hx).trans (le_max_left _ _))
      (mem_closedBall_self hr₂pos.le) hy
  have htaylor : ∀ x ∈ closedBall z r₂, φ x ≤ fderiv ℝ φ z (x - z) + M * ‖x - z‖ ^ 2 := by
    intro x hx
    set ρ := ‖x - z‖
    have hsub : closedBall z ρ ⊆ closedBall z r₂ :=
      closedBall_subset_closedBall (by simpa [ρ, mem_closedBall, dist_eq_norm] using hx)
    set G : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ φ y - fderiv ℝ φ z y
    have hGd : ∀ y ∈ closedBall z ρ, HasFDerivAt G (fderiv ℝ φ y - fderiv ℝ φ z) y :=
      fun y hy ↦ (hdiff0 y (hcb (hsub hy))).hasFDerivAt.sub (fderiv ℝ φ z).hasFDerivAt
    have hbound : ∀ y ∈ closedBall z ρ, ‖fderiv ℝ φ y - fderiv ℝ φ z‖ ≤ M * ρ :=
      fun y hy ↦ (hlip y (hsub hy)).trans (mul_le_mul_of_nonneg_left
        (by simpa [mem_closedBall, dist_eq_norm] using hy) hMpos.le)
    have hb := (convex_closedBall z ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := G) (fun y hy ↦ (hGd y hy).hasFDerivWithinAt) hbound
      (mem_closedBall_self (norm_nonneg _))
      (show x ∈ closedBall z ρ by simp [ρ, mem_closedBall, dist_eq_norm])
    have hφz' : φ z = 0 := hφz
    have hGe : G x - G z = φ x - fderiv ℝ φ z (x - z) := by
      simp only [G, map_sub, hφz']; ring
    rw [hGe] at hb
    have := (abs_le.1 (Real.norm_eq_abs _ ▸ hb)).2
    nlinarith
  set R : ℝ := min (r₂ / 2) (‖g‖ / (2 * M)) with hRdef
  have hRpos : 0 < R := lt_min (by positivity) (by positivity)
  have hRr : R ≤ r₂ / 2 := min_le_left _ _
  have hRg : 2 * R * M ≤ ‖g‖ := by
    have := min_le_right (r₂ / 2) (‖g‖ / (2 * M))
    rw [← hRdef, le_div_iff₀ (by positivity)] at this
    linarith
  refine ⟨R, hRpos, fun x hx hxΩ ↦ ?_⟩
  set ν : EuclideanSpace ℝ (Fin n) := ‖g‖⁻¹ • g with hνdef
  rw [hν, mem_ball, dist_eq_norm] at hx
  have hx' : ‖(x - z) + R • ν‖ < R := by
    rwa [show x - (z - R • ν) = (x - z) + R • ν by abel] at hx
  have hxz : ‖x - z‖ < 2 * R := by
    have := norm_sub_norm_le (x - z) (-(R • ν))
    rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_of_nonneg hRpos.le, hνnorm,
      mul_one] at this
    linarith
  have hxcb : x ∈ closedBall z r₂ := by
    rw [mem_closedBall, dist_eq_norm]; linarith
  have hsq : ‖x - z‖ ^ 2 < -(2 * R * ⟪x - z, ν⟫_ℝ) := by
    have h := pow_lt_pow_left₀ hx' (norm_nonneg _) two_ne_zero
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hRpos.le,
      hνnorm] at h
    nlinarith
  have hDz : fderiv ℝ φ z (x - z) = ‖g‖ * ⟪x - z, ν⟫_ℝ := by
    rw [hνdef, real_inner_smul_right, real_inner_comm, ← mul_assoc, mul_inv_cancel₀ hgpos.ne',
      one_mul, hgdef, gradient, InnerProductSpace.toDual_symm_apply]
  have hneg : φ x < 0 := by
    have ht := htaylor x hxcb
    rw [hDz] at ht
    nlinarith [mul_lt_mul_of_pos_left hsq hgpos, mul_le_mul_of_nonneg_right hRg
      (sq_nonneg ‖x - z‖)]
  exact absurd ((hmem x (hcb hxcb)).1 hxΩ) (not_lt.mpr hneg.le)

end ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

end
