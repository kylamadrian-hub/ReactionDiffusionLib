module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.BoundaryNormal

import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Uniformly $C^{k,\gamma}$ Defining-Function Boundaries and Linear Diffeomorphism Invariance

This module develops chart-free inward unit normals and uniformly $C^{k,\gamma}$ defining-function
boundaries on `EuclideanSpace ℝ (Fin d)` under standard Lean axioms:

1. **Intrinsic inward unit normal** (`TauCeti.PDE.inwardUnitNormal`): canonical selector associated
   to `TauCeti.PDE.HasInwardUnitNormalAt`, together with existence, uniqueness, and explicit
   normalized-gradient identification `(‖∇φ z‖)⁻¹ • ∇φ z` on any local $C^1$ defining ball via
   the Banach implicit function theorem (`ContDiffAt.implicitFunction`).
2. **Uniformly $C^{k,\gamma}$ defining-function boundaries**
   (`TauCeti.PDE.HasCkHolderDefiningBoundary`): uniform radius/jet/Hölder bounds on local $C^k$
   defining functions with `1 ≤ ‖∇φ z‖`, monotonicity in `(k, γ, r₀, M)`, boundarywise inward unit
   normals, and global continuity `ContinuousOn (inwardUnitNormal Ω) (frontier Ω)`.
3. **Graph-chart bridge, continuous linear isomorphism invariance, and translation equivariance**
   (`MeasureTheory.HasCkHolderBoundary.exists_hasCkHolderDefiningBoundary`,
   `TauCeti.PDE.HasCkHolderDefiningBoundary.image_continuousLinearEquiv`,
   `TauCeti.PDE.HasCkHolderDefiningBoundary.vadd`, `TauCeti.PDE.inwardUnitNormal_add_eq`): every
   rotated $C^{k,\gamma}$ graph-chart boundary (`MeasureTheory.HasCkHolderBoundary`) admits a
   uniformly $C^{k,\gamma}$ defining-function boundary via `BoundaryGraphChart.height`; continuous
   linear equivalences `L : ℝ^d ≃L[ℝ] ℝ^d` preserve `HasCkHolderDefiningBoundary` and transform
   `inwardUnitNormal` by normalized `(L.symm)†`; translations preserve `(r₀, M)` and commute with
   `inwardUnitNormal`.
4. **Concrete positive and negative witnesses**: whole Euclidean space `Set.univ`, open coordinate
   slabs `{z | a < z i ∧ z i < b}` with explicit opposite normals `±e_i` on the two faces, closed
   Euclidean balls (non-open failure), and punctured Euclidean space `Set.univ \ {0}` (open domain
   with isolated boundary puncture failing local defining-function regularity).

## Main declarations

* `TauCeti.PDE.inwardUnitNormal`, `TauCeti.PDE.inwardUnitNormal_def`,
  `TauCeti.PDE.inwardUnitNormal_of_not_mem_frontier`,
  `TauCeti.PDE.hasInwardUnitNormalAt_of_localDefining`,
  `TauCeti.PDE.hasInwardUnitNormalAt_unique_of_localDefining`,
  `TauCeti.PDE.inwardUnitNormal_eq_of_localDefining`,
  `TauCeti.PDE.norm_inwardUnitNormal_of_localDefining`.
* `TauCeti.PDE.HasCkHolderDefiningBoundary`, `TauCeti.PDE.hasCkHolderDefiningBoundary_iff`,
  `TauCeti.PDE.HasCkHolderDefiningBoundary.mono_radius_bound`,
  `TauCeti.PDE.HasCkHolderDefiningBoundary.mono_holder`,
  `TauCeti.PDE.HasCkHolderDefiningBoundary.mono_order`,
  `TauCeti.PDE.HasCkHolderDefiningBoundary.hasInwardUnitNormalAt`,
  `TauCeti.PDE.HasCkHolderDefiningBoundary.norm_inwardUnitNormal`,
  `TauCeti.PDE.HasCkHolderDefiningBoundary.continuousOn_inwardUnitNormal`.
* `MeasureTheory.HasCkHolderBoundary.exists_hasCkHolderDefiningBoundary`,
  `TauCeti.PDE.HasCkHolderDefiningBoundary.exists_image_continuousLinearEquiv`,
  `TauCeti.PDE.HasCkHolderDefiningBoundary.inwardUnitNormal_image_continuousLinearEquiv`,
  `TauCeti.PDE.HasCkHolderDefiningBoundary.image_continuousLinearEquiv`,
  `TauCeti.PDE.HasCkHolderDefiningBoundary.vadd`,
  `TauCeti.PDE.inwardUnitNormal_image_add_right`, `TauCeti.PDE.inwardUnitNormal_add_eq`.
* `TauCeti.PDE.hasCkHolderDefiningBoundary_univ`,
  `TauCeti.PDE.hasCkHolderDefiningBoundary_slab`,
  `TauCeti.PDE.exists_hasCkHolderDefiningBoundary_slab`,
  `TauCeti.PDE.inwardUnitNormal_slab_of_eq_left`,
  `TauCeti.PDE.inwardUnitNormal_slab_of_eq_right`,
  `TauCeti.PDE.not_hasCkHolderDefiningBoundary_closedBall`,
  `TauCeti.PDE.not_hasCkHolderDefiningBoundary_compl_singleton`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace

namespace TauCeti.PDE

/-! ### 1. Intrinsic Inward Unit Normal and Local $C^1$ Defining Functions -/

section InwardUnitNormal

variable {d : ℕ}

/-- Intrinsic chart-free inward unit normal to `Ω` at `z`: selects a vector `ν` satisfying
`HasInwardUnitNormalAt Ω ν z` when one exists, and returns `0` otherwise. -/
noncomputable def inwardUnitNormal (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ ν, HasInwardUnitNormalAt Ω ν z then Classical.choose h else 0

/-- Definitional unfolding of `inwardUnitNormal`. -/
theorem inwardUnitNormal_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d)) :
    inwardUnitNormal Ω z = by
      classical
      exact if h : ∃ ν, HasInwardUnitNormalAt Ω ν z then Classical.choose h else 0 := by
  rfl

/-- Whenever an inward unit normal to `Ω` at `z` exists, `inwardUnitNormal Ω z` satisfies
`HasInwardUnitNormalAt Ω (inwardUnitNormal Ω z) z`. -/
theorem hasInwardUnitNormalAt_inwardUnitNormal {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {z : EuclideanSpace ℝ (Fin d)} (h : ∃ ν, HasInwardUnitNormalAt Ω ν z) :
    HasInwardUnitNormalAt Ω (inwardUnitNormal Ω z) z := by
  classical
  simpa only [inwardUnitNormal_def, dite_eq_left h] using Classical.choose_spec h

/-- When no inward unit normal to `Ω` exists at `z`, `inwardUnitNormal Ω z = 0`. -/
theorem inwardUnitNormal_of_not_exists {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {z : EuclideanSpace ℝ (Fin d)} (h : ¬ ∃ ν, HasInwardUnitNormalAt Ω ν z) :
    inwardUnitNormal Ω z = 0 := by
  classical
  simp [inwardUnitNormal_def, h]

/-- Outside `frontier Ω`, the intrinsic inward unit normal `inwardUnitNormal Ω z` vanishes. -/
theorem inwardUnitNormal_of_not_mem_frontier {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∉ frontier Ω) :
    inwardUnitNormal Ω z = 0 :=
  inwardUnitNormal_of_not_exists fun ⟨_, hν⟩ ↦ hz (hasInwardUnitNormalAt_iff.mp hν).1

/-- If `ν` is an inward unit normal to `Ω` at `z` and every inward unit normal at `z` equals `ν`,
then `inwardUnitNormal Ω z = ν`. -/
theorem inwardUnitNormal_eq_of_unique {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {z ν : EuclideanSpace ℝ (Fin d)} (hν : HasInwardUnitNormalAt Ω ν z)
    (huniq : ∀ ν', HasInwardUnitNormalAt Ω ν' z → ν' = ν) :
    inwardUnitNormal Ω z = ν :=
  huniq _ (hasInwardUnitNormalAt_inwardUnitNormal ⟨ν, hν⟩)

/-- Local $C^1$ defining-function inward normal theorem: if `φ` is $C^1$ on `Metric.ball z r₀`
(`r₀ > 0`) with `φ z = 0`, `gradient φ z ≠ 0`, `Ω ∩ ball z r₀ = {x ∈ ball z r₀ | 0 < φ x}`, and
`frontier Ω ∩ ball z r₀ = {x ∈ ball z r₀ | φ x = 0}`, then `‖gradient φ z‖⁻¹ • gradient φ z` is an
inward unit normal to `Ω` at `z`. -/
theorem hasInwardUnitNormalAt_of_localDefining
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {z : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hr₀ : 0 < r₀)
    (hφ : ContDiffOn ℝ 1 φ (ball z r₀)) (hφz : φ z = 0) (hgrad : gradient φ z ≠ 0)
    (hΩ : Ω ∩ ball z r₀ = {x ∈ ball z r₀ | 0 < φ x})
    (hfr : frontier Ω ∩ ball z r₀ = {x ∈ ball z r₀ | φ x = 0}) :
    HasInwardUnitNormalAt Ω (‖gradient φ z‖⁻¹ • gradient φ z) z := by
  have hz_ball : z ∈ ball z r₀ := mem_ball_self hr₀
  have hz_fr : z ∈ frontier Ω := by
    have hm : z ∈ {x ∈ ball z r₀ | φ x = 0} := ⟨hz_ball, hφz⟩
    rw [← hfr] at hm; exact hm.1
  have hφ_at : ContDiffAt ℝ 1 φ z := hφ.contDiffAt (isOpen_ball.mem_nhds hz_ball)
  let g₀ : ℝ := ‖gradient φ z‖
  have hg₀_pos : 0 < g₀ := norm_pos_iff.mpr hgrad
  let ν₀ : EuclideanSpace ℝ (Fin d) := g₀⁻¹ • gradient φ z
  have hν₀_norm : ‖ν₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg₀_pos.le), inv_mul_cancel₀ hg₀_pos.ne']
  have hinner_ν₀ : ⟪gradient φ z, ν₀⟫_ℝ = g₀ := by
    dsimp only [ν₀, g₀]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hg₀_pos.ne']
  refine hasInwardUnitNormalAt_iff.mpr ⟨hz_fr, hν₀_norm, ?_, ?_⟩
  · have hray_deriv : HasDerivAt (fun r : ℝ ↦ φ (z + r • ν₀)) g₀ 0 := by
      have hlin : HasDerivAt (fun r : ℝ ↦ z + r • ν₀) ν₀ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ν₀).const_add z
      have hfd : HasFDerivAt φ (fderiv ℝ φ z) (z + (0 : ℝ) • ν₀) := by
        simpa using (hφ_at.differentiableAt one_ne_zero).hasFDerivAt
      refine (hfd.comp_hasDerivAt 0 hlin).congr_deriv ?_
      rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)]
      exact hinner_ν₀
    have hcont_ray : Continuous (fun r : ℝ ↦ z + r • ν₀) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hball_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), z + r • ν₀ ∈ ball z r₀ :=
      nhdsWithin_le_nhds (hcont_ray.continuousAt.preimage_mem_nhds
        (by simpa using isOpen_ball.mem_nhds hz_ball))
    have hφ_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < φ (z + r • ν₀) := by
      filter_upwards [self_mem_nhdsWithin,
        hray_deriv.tendsto_slope_zero_right.eventually (lt_mem_nhds hg₀_pos)] with r hr hsr
      rw [zero_add, zero_smul, add_zero, hφz, sub_zero, smul_eq_mul] at hsr
      exact (mul_pos_iff.mp hsr).elim (fun h ↦ h.2)
        (fun h ↦ absurd h.1 (not_lt.mpr (inv_pos.mpr hr).le))
    obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhdsWithin_iff.mp (hball_ev.and hφ_ev)
    refine ⟨ε, hε_pos, fun r hr ↦ ?_⟩
    have hr_mem : r ∈ ball (0 : ℝ) ε := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr.1]; exact hr.2
    obtain ⟨h1, h2⟩ := hε ⟨hr_mem, hr.1⟩
    have hmem : z + r • ν₀ ∈ {x ∈ ball z r₀ | 0 < φ x} := ⟨h1, h2⟩
    rw [← hΩ] at hmem; exact hmem.1
  · intro τ hτ
    have hτ_grad : ⟪gradient φ z, τ⟫_ℝ = 0 := by
      have h1 : ⟪τ, g₀⁻¹ • gradient φ z⟫_ℝ = 0 := hτ
      rw [real_inner_smul_right, mul_eq_zero] at h1
      rw [real_inner_comm]
      exact h1.resolve_left (inv_ne_zero hg₀_pos.ne')
    let A : ℝ × ℝ → EuclideanSpace ℝ (Fin d) := fun p ↦ z + p.1 • τ + p.2 • ν₀
    let F : ℝ × ℝ → ℝ := fun p ↦ φ (A p)
    have hA_cd : ContDiff ℝ 1 A :=
      (contDiff_const.add (contDiff_fst.smul contDiff_const)).add
        (contDiff_snd.smul contDiff_const)
    have hA0 : A (0, 0) = z := by simp [A]
    have hF_cd : ContDiffAt ℝ 1 F (0, 0) :=
      (hA0.symm ▸ hφ_at).comp (0, 0) hA_cd.contDiffAt
    have hA_deriv : HasFDerivAt A
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight τ +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ν₀) (0, 0) := by
      have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 • τ)
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight τ) (0, 0) :=
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((0 : ℝ), (0 : ℝ)))).smul_const τ
      have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 • ν₀)
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ν₀) (0, 0) :=
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((0 : ℝ), (0 : ℝ)))).smul_const ν₀
      exact (h1.const_add z).fun_add h2
    have hF_fd : HasFDerivAt F (g₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
      have hφ_fd : HasFDerivAt φ (fderiv ℝ φ z) (A (0, 0)) := by
        rw [hA0]; exact (hφ_at.differentiableAt one_ne_zero).hasFDerivAt
      have hcomp := hφ_fd.comp (0, 0) hA_deriv
      have hfderiv_eq : (fderiv ℝ φ z).comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight τ +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ν₀) =
          g₀ • ContinuousLinearMap.snd ℝ ℝ ℝ := by
        apply ContinuousLinearMap.ext
        rintro ⟨r, s⟩
        change fderiv ℝ φ z (r • τ + s • ν₀) = g₀ * s
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          ← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ),
          ← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)]
        change r * ⟪gradient φ z, τ⟫_ℝ + s * ⟪gradient φ z, ν₀⟫_ℝ = g₀ * s
        rw [hτ_grad, hinner_ν₀]; ring
      rwa [hfderiv_eq] at hcomp
    have hcomp_inr : (fderiv ℝ F (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) =
        g₀ • ContinuousLinearMap.id ℝ ℝ := by rw [hF_fd.fderiv]; ext; simp
    have hcomp_inl : (fderiv ℝ F (0, 0) ∘L ContinuousLinearMap.inl ℝ ℝ ℝ) = 0 := by
      rw [hF_fd.fderiv]; ext; simp
    have hinv : (fderiv ℝ F (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
      rw [hcomp_inr]
      exact ⟨(LinearEquiv.smulOfNeZero ℝ ℝ g₀ hg₀_pos.ne').toContinuousLinearEquiv,
        by ext; simp⟩
    let g : ℝ → ℝ := hF_cd.implicitFunction one_ne_zero hinv
    have hg0 : g 0 = 0 := hF_cd.implicitFunction_apply_self one_ne_zero hinv
    have hg_eq : ∀ᶠ r in 𝓝 (0 : ℝ), F (r, g r) = F (0, 0) :=
      hF_cd.eventually_apply_implicitFunction one_ne_zero hinv
    have hg_deriv : HasDerivAt g 0 0 := by
      have hsf := hF_cd.hasStrictFDerivAt_implicitFunction one_ne_zero hinv
      rw [hcomp_inl, ContinuousLinearMap.comp_zero] at hsf
      simpa using hsf.hasFDerivAt.hasDerivAt
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun r ↦ z + r • τ + g r • ν₀
    have hγ0 : γ 0 = z := by simp [γ, hg0]
    have hγ_deriv : HasDerivAt γ τ 0 := by
      have h1 : HasDerivAt (fun r : ℝ ↦ z + r • τ) τ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const τ).const_add z
      simpa [γ] using h1.fun_add (hg_deriv.smul_const ν₀)
    refine ⟨γ, hγ0, hγ_deriv, ?_⟩
    have hball_γ : ∀ᶠ r in 𝓝 (0 : ℝ), γ r ∈ ball z r₀ :=
      hγ_deriv.continuousAt.preimage_mem_nhds (by rw [hγ0]; exact isOpen_ball.mem_nhds hz_ball)
    filter_upwards [hg_eq, hball_γ] with r hr_eq hr_ball
    have hφγ : φ (γ r) = 0 := by simpa [F, A, γ, hφz] using hr_eq
    have hmem : γ r ∈ {x ∈ ball z r₀ | φ x = 0} := ⟨hr_ball, hφγ⟩
    rw [← hfr] at hmem; exact hmem.1

/-- Uniqueness of the inward unit normal on a local $C^1$ defining ball: every `ν` satisfying
`HasInwardUnitNormalAt Ω ν z` equals `‖gradient φ z‖⁻¹ • gradient φ z`. -/
theorem hasInwardUnitNormalAt_unique_of_localDefining
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {z ν : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hr₀ : 0 < r₀)
    (hφ : ContDiffOn ℝ 1 φ (ball z r₀)) (hφz : φ z = 0) (hgrad : gradient φ z ≠ 0)
    (hΩ : Ω ∩ ball z r₀ = {x ∈ ball z r₀ | 0 < φ x})
    (hfr : frontier Ω ∩ ball z r₀ = {x ∈ ball z r₀ | φ x = 0})
    (hν : HasInwardUnitNormalAt Ω ν z) :
    ν = ‖gradient φ z‖⁻¹ • gradient φ z := by
  obtain ⟨_, hν_norm, ⟨ε, hε_pos, hray⟩, htan⟩ := hasInwardUnitNormalAt_iff.mp hν
  have hz_ball : z ∈ ball z r₀ := mem_ball_self hr₀
  have hφ_at : ContDiffAt ℝ 1 φ z := hφ.contDiffAt (isOpen_ball.mem_nhds hz_ball)
  have horth : ∀ τ : EuclideanSpace ℝ (Fin d), ⟪τ, ν⟫_ℝ = 0 → ⟪gradient φ z, τ⟫_ℝ = 0 := by
    intro τ hτ
    obtain ⟨γ, hγ0, hγd, hγfr⟩ := htan τ hτ
    have hball_ev : ∀ᶠ r in 𝓝 (0 : ℝ), γ r ∈ ball z r₀ :=
      hγd.continuousAt.preimage_mem_nhds (by rw [hγ0]; exact isOpen_ball.mem_nhds hz_ball)
    have hzero_ev : (fun r ↦ φ (γ r)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hγfr, hball_ev] with r hrfr hrb
      have hm : γ r ∈ frontier Ω ∩ ball z r₀ := ⟨hrfr, hrb⟩
      rw [hfr] at hm; exact hm.2
    have hcomp : HasDerivAt (fun r ↦ φ (γ r)) ⟪gradient φ z, τ⟫_ℝ 0 := by
      have hfd : HasFDerivAt φ (fderiv ℝ φ z) (γ 0) := by
        rw [hγ0]; exact (hφ_at.differentiableAt one_ne_zero).hasFDerivAt
      refine (hfd.comp_hasDerivAt 0 hγd).congr_deriv ?_
      rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)]; rfl
    exact hcomp.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero_ev)
  set α : ℝ := ⟪gradient φ z, ν⟫_ℝ
  have hdecomp : gradient φ z = α • ν := by
    set w := gradient φ z - α • ν
    have hw_orth : ⟪w, ν⟫_ℝ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_norm]
      simp [α]
    have hw_self : ⟪w, w⟫_ℝ = 0 := by
      calc ⟪w, w⟫_ℝ = ⟪gradient φ z, w⟫_ℝ - α * ⟪ν, w⟫_ℝ := by
            rw [inner_sub_left, real_inner_smul_left]
        _ = 0 - α * 0 := by rw [horth w hw_orth, real_inner_comm, hw_orth]
        _ = 0 := by ring
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hw_self)
  have hα_nonneg : 0 ≤ α := by
    have hray_deriv : HasDerivAt (fun r : ℝ ↦ φ (z + r • ν)) α 0 := by
      have hlin : HasDerivAt (fun r : ℝ ↦ z + r • ν) ν 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ν).const_add z
      have hfd : HasFDerivAt φ (fderiv ℝ φ z) (z + (0 : ℝ) • ν) := by
        simpa using (hφ_at.differentiableAt one_ne_zero).hasFDerivAt
      refine (hfd.comp_hasDerivAt 0 hlin).congr_deriv ?_
      rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)]; rfl
    have hcont_ray : Continuous (fun r : ℝ ↦ z + r • ν) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hball_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), z + r • ν ∈ ball z r₀ :=
      nhdsWithin_le_nhds (hcont_ray.continuousAt.preimage_mem_nhds
        (by simpa using isOpen_ball.mem_nhds hz_ball))
    have hIoo_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) ε :=
      Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hε_pos))
    refine ge_of_tendsto hray_deriv.tendsto_slope_zero_right ?_
    filter_upwards [hball_ev, hIoo_ev] with r hrb hrIoo
    have hmem : z + r • ν ∈ Ω ∩ ball z r₀ := ⟨hray r hrIoo, hrb⟩
    rw [hΩ] at hmem
    rw [zero_add, zero_smul, add_zero, hφz, sub_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hrIoo.1.le) hmem.2.le
  have hα_eq : α = ‖gradient φ z‖ := by
    have hnorm : ‖gradient φ z‖ = ‖α • ν‖ := congrArg norm hdecomp
    rw [norm_smul, Real.norm_of_nonneg hα_nonneg, hν_norm, mul_one] at hnorm
    exact hnorm.symm
  have hgrad_pos : 0 < ‖gradient φ z‖ := norm_pos_iff.mpr hgrad
  calc ν = ‖gradient φ z‖⁻¹ • (‖gradient φ z‖ • ν) := (inv_smul_smul₀ hgrad_pos.ne' ν).symm
    _ = ‖gradient φ z‖⁻¹ • gradient φ z := by rw [← hα_eq, ← hdecomp]

/-- On any local $C^1$ defining ball around `z`, `inwardUnitNormal Ω z` equals the normalized
gradient `‖gradient φ z‖⁻¹ • gradient φ z`. -/
theorem inwardUnitNormal_eq_of_localDefining
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {z : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hr₀ : 0 < r₀)
    (hφ : ContDiffOn ℝ 1 φ (ball z r₀)) (hφz : φ z = 0) (hgrad : gradient φ z ≠ 0)
    (hΩ : Ω ∩ ball z r₀ = {x ∈ ball z r₀ | 0 < φ x})
    (hfr : frontier Ω ∩ ball z r₀ = {x ∈ ball z r₀ | φ x = 0}) :
    inwardUnitNormal Ω z = ‖gradient φ z‖⁻¹ • gradient φ z :=
  inwardUnitNormal_eq_of_unique
    (hasInwardUnitNormalAt_of_localDefining hr₀ hφ hφz hgrad hΩ hfr)
    (fun _ hν' ↦ hasInwardUnitNormalAt_unique_of_localDefining hr₀ hφ hφz hgrad hΩ hfr hν')

/-- On any local $C^1$ defining ball around `z`, `inwardUnitNormal Ω z` has unit Euclidean norm. -/
theorem norm_inwardUnitNormal_of_localDefining
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {z : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hr₀ : 0 < r₀)
    (hφ : ContDiffOn ℝ 1 φ (ball z r₀)) (hφz : φ z = 0) (hgrad : gradient φ z ≠ 0)
    (hΩ : Ω ∩ ball z r₀ = {x ∈ ball z r₀ | 0 < φ x})
    (hfr : frontier Ω ∩ ball z r₀ = {x ∈ ball z r₀ | φ x = 0}) :
    ‖inwardUnitNormal Ω z‖ = 1 := by
  have hν := hasInwardUnitNormalAt_of_localDefining hr₀ hφ hφz hgrad hΩ hfr
  rw [inwardUnitNormal_eq_of_localDefining hr₀ hφ hφz hgrad hΩ hfr]
  exact (hasInwardUnitNormalAt_iff.mp hν).2.1

end InwardUnitNormal

/-! ### 2. Uniformly $C^{k,\gamma}$ Defining-Function Boundaries -/

section DefiningBoundary

variable {d : ℕ}

/-- Uniform $C^{k,\gamma}$ defining-function boundary predicate ($d \ge 1$, $k \ge 1$,
$\gamma \in [0, 1]$, $r_0 > 0$, $M > 0$) for an open domain $\Omega \subseteq \mathbb{R}^d$. -/
def HasCkHolderDefiningBoundary (k : ℕ) (γ r₀ M : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  1 ≤ d ∧ 1 ≤ k ∧ γ ∈ Set.Icc 0 1 ∧ 0 < r₀ ∧ 0 < M ∧ IsOpen Ω ∧
    ∀ z ∈ frontier Ω, ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ k φ ∧ φ z = 0 ∧ 1 ≤ ‖gradient φ z‖ ∧
      (∀ m : ℕ, m ≤ k → ∀ x ∈ Metric.ball z r₀, ‖iteratedFDeriv ℝ m φ x‖ ≤ M) ∧
      (0 < γ → ∀ x ∈ Metric.ball z r₀, ∀ y ∈ Metric.ball z r₀,
        ‖iteratedFDeriv ℝ k φ x - iteratedFDeriv ℝ k φ y‖ ≤ M * ‖x - y‖ ^ γ) ∧
      Ω ∩ Metric.ball z r₀ = {x ∈ Metric.ball z r₀ | 0 < φ x} ∧
      frontier Ω ∩ Metric.ball z r₀ = {x ∈ Metric.ball z r₀ | φ x = 0}

/-- Definitional unfolding of `HasCkHolderDefiningBoundary`. -/
theorem hasCkHolderDefiningBoundary_def (k : ℕ) (γ r₀ M : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    HasCkHolderDefiningBoundary k γ r₀ M Ω =
      (1 ≤ d ∧ 1 ≤ k ∧ γ ∈ Set.Icc 0 1 ∧ 0 < r₀ ∧ 0 < M ∧ IsOpen Ω ∧
        ∀ z ∈ frontier Ω, ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
          ContDiff ℝ k φ ∧ φ z = 0 ∧ 1 ≤ ‖gradient φ z‖ ∧
          (∀ m : ℕ, m ≤ k → ∀ x ∈ Metric.ball z r₀, ‖iteratedFDeriv ℝ m φ x‖ ≤ M) ∧
          (0 < γ → ∀ x ∈ Metric.ball z r₀, ∀ y ∈ Metric.ball z r₀,
            ‖iteratedFDeriv ℝ k φ x - iteratedFDeriv ℝ k φ y‖ ≤ M * ‖x - y‖ ^ γ) ∧
          Ω ∩ Metric.ball z r₀ = {x ∈ Metric.ball z r₀ | 0 < φ x} ∧
          frontier Ω ∩ Metric.ball z r₀ = {x ∈ Metric.ball z r₀ | φ x = 0}) := by
  rfl

/-- Characterization of `HasCkHolderDefiningBoundary`. -/
@[simp, grind =]
theorem hasCkHolderDefiningBoundary_iff {k : ℕ} {γ r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    HasCkHolderDefiningBoundary k γ r₀ M Ω ↔
      1 ≤ d ∧ 1 ≤ k ∧ γ ∈ Set.Icc 0 1 ∧ 0 < r₀ ∧ 0 < M ∧ IsOpen Ω ∧
        ∀ z ∈ frontier Ω, ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
          ContDiff ℝ k φ ∧ φ z = 0 ∧ 1 ≤ ‖gradient φ z‖ ∧
          (∀ m : ℕ, m ≤ k → ∀ x ∈ Metric.ball z r₀, ‖iteratedFDeriv ℝ m φ x‖ ≤ M) ∧
          (0 < γ → ∀ x ∈ Metric.ball z r₀, ∀ y ∈ Metric.ball z r₀,
            ‖iteratedFDeriv ℝ k φ x - iteratedFDeriv ℝ k φ y‖ ≤ M * ‖x - y‖ ^ γ) ∧
          Ω ∩ Metric.ball z r₀ = {x ∈ Metric.ball z r₀ | 0 < φ x} ∧
          frontier Ω ∩ Metric.ball z r₀ = {x ∈ Metric.ball z r₀ | φ x = 0} := by
  rfl

/-- Ambient dimension bound `1 ≤ d` from `HasCkHolderDefiningBoundary`. -/
theorem HasCkHolderDefiningBoundary.one_le_dim {k : ℕ} {γ r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (h : HasCkHolderDefiningBoundary k γ r₀ M Ω) :
    1 ≤ d := h.1

/-- Differentiability order bound `1 ≤ k` from `HasCkHolderDefiningBoundary`. -/
theorem HasCkHolderDefiningBoundary.one_le_order {k : ℕ} {γ r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (h : HasCkHolderDefiningBoundary k γ r₀ M Ω) :
    1 ≤ k := h.2.1

/-- Hölder exponent membership `γ ∈ Set.Icc 0 1` from `HasCkHolderDefiningBoundary`. -/
theorem HasCkHolderDefiningBoundary.holder_mem_Icc {k : ℕ} {γ r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (h : HasCkHolderDefiningBoundary k γ r₀ M Ω) :
    γ ∈ Set.Icc 0 1 := h.2.2.1

/-- Positivity `0 < r₀` of the defining ball radius from `HasCkHolderDefiningBoundary`. -/
theorem HasCkHolderDefiningBoundary.radius_pos {k : ℕ} {γ r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (h : HasCkHolderDefiningBoundary k γ r₀ M Ω) :
    0 < r₀ := h.2.2.2.1

/-- Positivity `0 < M` of the jet/Hölder bound from `HasCkHolderDefiningBoundary`. -/
theorem HasCkHolderDefiningBoundary.bound_pos {k : ℕ} {γ r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (h : HasCkHolderDefiningBoundary k γ r₀ M Ω) :
    0 < M := h.2.2.2.2.1

/-- Openness of `Ω` from `HasCkHolderDefiningBoundary`. -/
theorem HasCkHolderDefiningBoundary.isOpen {k : ℕ} {γ r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (h : HasCkHolderDefiningBoundary k γ r₀ M Ω) :
    IsOpen Ω := h.2.2.2.2.2.1

private lemma inter_subset_defining_eq {α : Type*} {A B B' : Set α} {P : α → Prop}
    (hsub : B' ⊆ B) (h : A ∩ B = {x ∈ B | P x}) :
    A ∩ B' = {x ∈ B' | P x} := by
  ext x; simp only [mem_inter_iff, mem_ofPred_eq]
  refine ⟨fun ⟨ha, hb'⟩ ↦ ⟨hb', ?_⟩, fun ⟨hb', hp⟩ ↦ ⟨?_, hb'⟩⟩
  · have hm : x ∈ A ∩ B := ⟨ha, hsub hb'⟩; rw [h] at hm; exact hm.2
  · have hm : x ∈ {w ∈ B | P w} := ⟨hsub hb', hp⟩; rw [← h] at hm; exact hm.1

/-- Monotonicity of `HasCkHolderDefiningBoundary` under shrinking the radius `0 < r₀' ≤ r₀` and
enlarging the bound `M ≤ M'`. -/
theorem HasCkHolderDefiningBoundary.mono_radius_bound {k : ℕ} {γ r₀ r₀' M M' : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (h : HasCkHolderDefiningBoundary k γ r₀ M Ω)
    (hr₀' : 0 < r₀') (hrle : r₀' ≤ r₀) (hMle : M ≤ M') :
    HasCkHolderDefiningBoundary k γ r₀' M' Ω := by
  rcases h with ⟨hd, hk, hγ, _, hM, hopen, hdef⟩
  refine ⟨hd, hk, hγ, hr₀', hM.trans_le hMle, hopen, fun z hz ↦ ?_⟩
  obtain ⟨φ, hφ, hφz, hgrad, hbd, hhold, hΩ_eq, hfr_eq⟩ := hdef z hz
  have hsub : ball z r₀' ⊆ ball z r₀ := ball_subset_ball hrle
  refine ⟨φ, hφ, hφz, hgrad, fun m hm x hx ↦ (hbd m hm x (hsub hx)).trans hMle,
    fun hγpos x hx y hy ↦ (hhold hγpos x (hsub hx) y (hsub hy)).trans
      (mul_le_mul_of_nonneg_right hMle (Real.rpow_nonneg (norm_nonneg _) _)),
    inter_subset_defining_eq hsub hΩ_eq, inter_subset_defining_eq hsub hfr_eq⟩

/-- Monotonicity of `HasCkHolderDefiningBoundary` in the Hölder exponent: for `0 ≤ δ ≤ γ`, a
uniformly $C^{k,\gamma}$ defining-function boundary with `(r₀, M)` is also uniformly $C^{k,\delta}$
with `(r₀, 2 * M)`. -/
theorem HasCkHolderDefiningBoundary.mono_holder {k : ℕ} {δ γ r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (h : HasCkHolderDefiningBoundary k γ r₀ M Ω)
    (hδ₀ : 0 ≤ δ) (hδγ : δ ≤ γ) :
    HasCkHolderDefiningBoundary k δ r₀ (2 * M) Ω := by
  rcases h with ⟨hd, hk, hγ, hr₀, hM, hopen, hdef⟩
  refine ⟨hd, hk, ⟨hδ₀, hδγ.trans hγ.2⟩, hr₀, by positivity, hopen, fun z hz ↦ ?_⟩
  obtain ⟨φ, hφ, hφz, hgrad, hbd, hhold, hΩ_eq, hfr_eq⟩ := hdef z hz
  refine ⟨φ, hφ, hφz, hgrad, fun m hm x hx ↦ (hbd m hm x hx).trans (by linarith),
    fun hδpos x hx y hy ↦ ?_, hΩ_eq, hfr_eq⟩
  have hγpos : 0 < γ := hδpos.trans_le hδγ
  rcases le_or_gt ‖x - y‖ 1 with hle | hgt
  · rcases eq_or_lt_of_le (norm_nonneg (x - y)) with hzero | hpos
    · have hxy : x = y := sub_eq_zero.mp (norm_eq_zero.mp hzero.symm)
      subst hxy; rw [sub_self, norm_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)
    · calc ‖iteratedFDeriv ℝ k φ x - iteratedFDeriv ℝ k φ y‖
          ≤ M * ‖x - y‖ ^ γ := hhold hγpos x hx y hy
        _ ≤ (2 * M) * ‖x - y‖ ^ δ :=
            mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_ge hpos hle hδγ)
              (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
  · calc ‖iteratedFDeriv ℝ k φ x - iteratedFDeriv ℝ k φ y‖
        ≤ ‖iteratedFDeriv ℝ k φ x‖ + ‖iteratedFDeriv ℝ k φ y‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hbd k le_rfl x hx) (hbd k le_rfl y hy)
      _ = (2 * M) * 1 := by ring
      _ ≤ (2 * M) * ‖x - y‖ ^ δ :=
          mul_le_mul_of_nonneg_left (Real.one_le_rpow hgt.le hδ₀) (by positivity)

/-- Monotonicity of `HasCkHolderDefiningBoundary` in the differentiability order: for `1 ≤ k' ≤ k`,
a uniformly $C^{k,\gamma}$ defining-function boundary with `(r₀, M)` is also uniformly
$C^{k',\gamma}$ with `(r₀, 2 * M)`. -/
theorem HasCkHolderDefiningBoundary.mono_order {k' k : ℕ} {γ r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (h : HasCkHolderDefiningBoundary k γ r₀ M Ω)
    (hk'₁ : 1 ≤ k') (hk'k : k' ≤ k) :
    HasCkHolderDefiningBoundary k' γ r₀ (2 * M) Ω := by
  rcases eq_or_lt_of_le hk'k with rfl | hlt
  · exact h.mono_radius_bound h.radius_pos le_rfl (by linarith [h.bound_pos])
  · have hγ_mem := h.holder_mem_Icc
    have hk1 : HasCkHolderDefiningBoundary k' 1 r₀ M Ω := by
      rcases h with ⟨hd, _, _, hr₀, hM, hopen, hdef⟩
      refine ⟨hd, hk'₁, ⟨zero_le_one, le_rfl⟩, hr₀, hM, hopen, fun z hz ↦ ?_⟩
      obtain ⟨φ, hφ, hφz, hgrad, hbd, _, hΩ_eq, hfr_eq⟩ := hdef z hz
      have hφ_k' : ContDiff ℝ k' φ := hφ.of_le (by exact_mod_cast hk'k)
      have hφ_succ : ContDiff ℝ ((k' + 1 : ℕ)) φ := hφ.of_le (by exact_mod_cast hlt)
      have hdiff_it : ∀ w : EuclideanSpace ℝ (Fin d),
          DifferentiableAt ℝ (iteratedFDeriv ℝ k' φ) w := fun w ↦
        hφ_succ.contDiffAt.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k')
      have hnorm_fd : ∀ w ∈ ball z r₀, ‖fderiv ℝ (iteratedFDeriv ℝ k' φ) w‖ ≤ M := fun w hw ↦ by
        have heq : ‖iteratedFDeriv ℝ (k' + 1) φ w‖ = ‖fderiv ℝ (iteratedFDeriv ℝ k' φ) w‖ := by
          rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, LinearIsometryEquiv.norm_map]
        rw [← heq]; exact hbd (k' + 1) hlt w hw
      refine ⟨φ, hφ_k', hφz, hgrad, fun m hm x hx ↦ hbd m (hm.trans hk'k) x hx,
        fun _ x hx y hy ↦ ?_, hΩ_eq, hfr_eq⟩
      rw [Real.rpow_one]
      exact (convex_ball z r₀).norm_image_sub_le_of_norm_fderiv_le
        (fun w _ ↦ hdiff_it w) hnorm_fd hy hx
    exact hk1.mono_holder hγ_mem.1 hγ_mem.2

/-- Every boundary point `z ∈ frontier Ω` of a domain satisfying `HasCkHolderDefiningBoundary`
admits `inwardUnitNormal Ω z` as its inward unit normal. -/
theorem HasCkHolderDefiningBoundary.hasInwardUnitNormalAt {k : ℕ} {γ r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (h : HasCkHolderDefiningBoundary k γ r₀ M Ω)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ frontier Ω) :
    HasInwardUnitNormalAt Ω (inwardUnitNormal Ω z) z := by
  rcases h with ⟨_, hk, _, hr₀, _, _, hdef⟩
  obtain ⟨φ, hφ, hφz, hgrad1, _, _, hΩ_eq, hfr_eq⟩ := hdef z hz
  have hφ_c1 : ContDiffOn ℝ 1 φ (ball z r₀) := (hφ.of_le (by exact_mod_cast hk)).contDiffOn
  have hgrad_ne : gradient φ z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hgrad1)
  exact hasInwardUnitNormalAt_inwardUnitNormal
    ⟨_, hasInwardUnitNormalAt_of_localDefining hr₀ hφ_c1 hφz hgrad_ne hΩ_eq hfr_eq⟩

/-- At every boundary point `z ∈ frontier Ω` of a domain satisfying `HasCkHolderDefiningBoundary`,
`inwardUnitNormal Ω z` has unit Euclidean norm. -/
theorem HasCkHolderDefiningBoundary.norm_inwardUnitNormal {k : ℕ} {γ r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (h : HasCkHolderDefiningBoundary k γ r₀ M Ω)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ frontier Ω) :
    ‖inwardUnitNormal Ω z‖ = 1 :=
  (hasInwardUnitNormalAt_iff.mp (h.hasInwardUnitNormalAt hz)).2.1

/-- On any domain satisfying `HasCkHolderDefiningBoundary`, `inwardUnitNormal Ω` is continuous on
`frontier Ω`. -/
theorem HasCkHolderDefiningBoundary.continuousOn_inwardUnitNormal {k : ℕ} {γ r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (h : HasCkHolderDefiningBoundary k γ r₀ M Ω) :
    ContinuousOn (inwardUnitNormal Ω) (frontier Ω) := by
  rcases h with ⟨_, hk, _, hr₀, _, _, hdef⟩
  intro z₀ hz₀
  obtain ⟨φ, hφ, _, hgrad1, _, _, hΩ_eq, hfr_eq⟩ := hdef z₀ hz₀
  have hφ_c1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast hk)
  have hgrad_cont : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hφ_c1.continuous_fderiv one_ne_zero)
  have hgrad_z₀ : gradient φ z₀ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hgrad1)
  let U : Set (EuclideanSpace ℝ (Fin d)) := ball z₀ r₀ ∩ {z | gradient φ z ≠ 0}
  have hU_open : IsOpen U := isOpen_ball.inter (isOpen_ne.preimage hgrad_cont)
  have hz₀_U : z₀ ∈ U := ⟨mem_ball_self hr₀, hgrad_z₀⟩
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ ‖gradient φ z‖⁻¹ • gradient φ z
  have hg_cont : ContinuousAt g z₀ :=
    (hgrad_cont.continuousAt.norm.inv₀ (norm_ne_zero_iff.mpr hgrad_z₀)).smul hgrad_cont.continuousAt
  have heq_on : inwardUnitNormal Ω =ᶠ[𝓝[frontier Ω] z₀] g := by
    filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds hz₀_U), self_mem_nhdsWithin]
      with z ⟨hz_ball, hz_ne⟩ hz_fr
    have hrz_pos : 0 < r₀ - dist z z₀ := sub_pos.mpr (mem_ball.mp hz_ball)
    have hsub : ball z (r₀ - dist z z₀) ⊆ ball z₀ r₀ := ball_subset_ball' (by linarith)
    have hφz : φ z = 0 := by
      have hm : z ∈ frontier Ω ∩ ball z₀ r₀ := ⟨hz_fr, hz_ball⟩; rw [hfr_eq] at hm; exact hm.2
    exact inwardUnitNormal_eq_of_localDefining hrz_pos hφ_c1.contDiffOn hφz hz_ne
      (inter_subset_defining_eq hsub hΩ_eq) (inter_subset_defining_eq hsub hfr_eq)
  refine hg_cont.continuousWithinAt.congr_of_eventuallyEq heq_on ?_
  have hφz₀ : φ z₀ = 0 := by
    have hm : z₀ ∈ frontier Ω ∩ ball z₀ r₀ := ⟨hz₀, mem_ball_self hr₀⟩
    rw [hfr_eq] at hm; exact hm.2
  exact inwardUnitNormal_eq_of_localDefining hr₀ hφ_c1.contDiffOn hφz₀ hgrad_z₀ hΩ_eq hfr_eq

end DefiningBoundary

/-! ### 3. Graph-Chart Bridge, Linear Diffeomorphism Invariance, and Translation Equivariance -/

section ChartBridgeAndInvariance

private lemma norm_iteratedFDeriv_clm_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (m : ℕ) (w : E) :
    ‖iteratedFDeriv ℝ m L w‖ ≤ ‖L‖ * max ‖w‖ 1 := by
  cases m with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact (L.le_opNorm w).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg L))
  | succ m' =>
    cases m' with
    | zero =>
      rw [norm_iteratedFDeriv_one, L.fderiv]
      exact (mul_one ‖L‖).symm.trans_le
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg L))
    | succ m'' =>
      have h0 : iteratedFDeriv ℝ (m'' + 2) L w = 0 := by
        rw [show m'' + 2 = (m'' + 1) + 1 by omega, iteratedFDeriv_succ_eq_comp_right]
        simp only [Function.comp_apply, ContinuousLinearMap.fderiv]
        simp [iteratedFDeriv_succ_const]
      rw [h0, norm_zero]; positivity

private lemma iteratedFDeriv_clm_eq_of_pos {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {k : ℕ} (hk : 1 ≤ k) (w₁ w₂ : E) :
    iteratedFDeriv ℝ k L w₁ = iteratedFDeriv ℝ k L w₂ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
  simp only [Function.comp_apply, ContinuousLinearMap.fderiv]
  cases m with
  | zero => congr 1
  | succ m' => simp [iteratedFDeriv_succ_const]

/-- Every domain satisfying `MeasureTheory.HasCkHolderBoundary k γ r₀ M Ω` admits a uniformly
$C^{k,\gamma}$ defining-function boundary `TauCeti.PDE.HasCkHolderDefiningBoundary k γ r₀ M' Ω`
with the same radius `r₀` and a uniform positive bound `M' > 0`. -/
theorem _root_.MeasureTheory.HasCkHolderBoundary.exists_hasCkHolderDefiningBoundary
    {d k : ℕ} {γ r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (h : MeasureTheory.HasCkHolderBoundary k γ r₀ M Ω) :
    ∃ M' > 0, HasCkHolderDefiningBoundary k γ r₀ M' Ω := by
  obtain ⟨hd, hk, hγ₀, hγ₁, hr₀, hM, hopen, hcharts⟩ := hasCkHolderBoundary_iff.mp h
  let vCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := @verticalCoord d
        map_add' := verticalCoord_add
        map_smul' := fun r x ↦ by simp [verticalCoord_apply_of_pos hd, smul_eq_mul] }
      1 fun y ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, Real.norm_eq_abs,
          verticalCoord_apply_of_pos hd]
        exact PiLp.norm_apply_le y ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  let tCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d - 1)) :=
    LinearMap.mkContinuous
      { toFun := @tangentialCoord d
        map_add' := tangentialCoord_add
        map_smul' := fun r x ↦ by ext i; simp }
      1 fun y ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
        exact norm_tangentialCoord_le y
  have hv_norm : ‖vCLM‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have ht_norm : ‖tCLM‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  let M' : ℝ := max r₀ 1 + M
  have hM'_pos : 0 < M' := by positivity
  refine ⟨M', hM'_pos, hd, hk, ⟨hγ₀, hγ₁⟩, hr₀, hM'_pos, hopen, fun z hz ↦ ?_⟩
  obtain ⟨C, hcent, h0, hcd, hbd, hhold, hmatch⟩ := hcharts z hz
  let L_vert : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := vCLM.comp C.rotation.toContinuousLinearMap
  let L_tan : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d - 1)) :=
    tCLM.comp C.rotation.toContinuousLinearMap
  have hrot_le : ‖C.rotation.toContinuousLinearMap‖ ≤ 1 :=
    LinearIsometry.norm_toContinuousLinearMap_le C.rotation.toLinearIsometry
  have hLv_norm : ‖L_vert‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hv_norm hrot_le (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))
  have hLt_norm : ‖L_tan‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul ht_norm hrot_le (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))
  let ψ_tilde : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ L_vert w - C.profile (L_tan w)
  have hheight_eq : C.height = fun x ↦ ψ_tilde (x - z) := by
    funext x
    simp [BoundaryGraphChart.height_apply, BoundaryGraphChart.toCoord_apply, hcent, ψ_tilde,
      L_vert, L_tan, vCLM, tCLM]
  have hcomp_cd : ContDiff ℝ k (C.profile ∘ L_tan) := hcd.comp L_tan.contDiff
  have hφ_cd : ContDiff ℝ k C.height := by
    rw [hheight_eq]; exact (L_vert.contDiff.sub hcomp_cd).comp (contDiff_id.sub contDiff_const)
  have hφz : C.height z = 0 := by
    have hz0 : ψ_tilde (z - z) = 0 := by
      rw [sub_self]; dsimp [ψ_tilde]; rw [map_zero, map_zero, h0, sub_self]
    exact congrFun hheight_eq z |>.trans hz0
  have hgrad1 : 1 ≤ ‖gradient C.height z‖ := by
    rw [C.gradient_height_eq hd (hcd.of_le (by exact_mod_cast hk)) z]
    exact C.one_le_norm_inwardNormal hd _
  obtain ⟨hm1, hm2⟩ := BoundaryGraphChart.matchesCylinder_iff.mp hmatch
  refine ⟨C.height, hφ_cd, hφz, hgrad1, ?_, ?_, ?_, ?_⟩
  · intro m hm x hx
    rw [hheight_eq, iteratedFDeriv_comp_sub m z x]
    have hsub_it : iteratedFDeriv ℝ m ψ_tilde (x - z) =
        iteratedFDeriv ℝ m L_vert (x - z) - iteratedFDeriv ℝ m (C.profile ∘ L_tan) (x - z) :=
      iteratedFDeriv_sub_apply L_vert.contDiff.contDiffAt
        (hcomp_cd.of_le (by exact_mod_cast hm)).contDiffAt
    rw [hsub_it]
    have hw_lt : ‖x - z‖ < r₀ := by simpa [mem_ball, dist_eq_norm] using hx
    have hterm1 : ‖iteratedFDeriv ℝ m L_vert (x - z)‖ ≤ max r₀ 1 :=
      (norm_iteratedFDeriv_clm_le L_vert m (x - z)).trans
        ((mul_le_mul hLv_norm (max_le_max_right 1 hw_lt.le)
          (by positivity) zero_le_one).trans_eq (one_mul _))
    have hterm2 : ‖iteratedFDeriv ℝ m (C.profile ∘ L_tan) (x - z)‖ ≤ M := by
      rw [L_tan.iteratedFDeriv_comp_right hcd (x - z) (by exact_mod_cast hm)]
      have hprod_le : (∏ _ : Fin m, ‖L_tan‖) ≤ 1 := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_one₀ (norm_nonneg _) hLt_norm
      calc ‖(iteratedFDeriv ℝ m C.profile (L_tan (x - z))).compContinuousLinearMap fun _ ↦ L_tan‖
          ≤ ‖iteratedFDeriv ℝ m C.profile (L_tan (x - z))‖ * ∏ _ : Fin m, ‖L_tan‖ :=
            ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
        _ ≤ M * 1 := mul_le_mul (hbd m hm _) hprod_le (by positivity) hM.le
        _ = M := mul_one M
    exact (norm_sub_le _ _).trans (add_le_add hterm1 hterm2)
  · intro hγpos x _ y _
    rw [hheight_eq, iteratedFDeriv_comp_sub k z x, iteratedFDeriv_comp_sub k z y]
    have hsub_x : iteratedFDeriv ℝ k ψ_tilde (x - z) =
        iteratedFDeriv ℝ k L_vert (x - z) - iteratedFDeriv ℝ k (C.profile ∘ L_tan) (x - z) :=
      iteratedFDeriv_sub_apply L_vert.contDiff.contDiffAt hcomp_cd.contDiffAt
    have hsub_y : iteratedFDeriv ℝ k ψ_tilde (y - z) =
        iteratedFDeriv ℝ k L_vert (y - z) - iteratedFDeriv ℝ k (C.profile ∘ L_tan) (y - z) :=
      iteratedFDeriv_sub_apply L_vert.contDiff.contDiffAt hcomp_cd.contDiffAt
    rw [hsub_x, hsub_y, iteratedFDeriv_clm_eq_of_pos L_vert hk (x - z) (y - z),
      sub_sub_sub_cancel_left,
      L_tan.iteratedFDeriv_comp_right hcd (y - z) le_rfl,
      L_tan.iteratedFDeriv_comp_right hcd (x - z) le_rfl]
    let compL := ContinuousMultilinearMap.compContinuousLinearMapL (𝕜 := ℝ) (F := ℝ)
      (fun _ : Fin k ↦ L_tan)
    have hlin_sub :
        (iteratedFDeriv ℝ k C.profile (L_tan (y - z))).compContinuousLinearMap (fun _ ↦ L_tan) -
          (iteratedFDeriv ℝ k C.profile (L_tan (x - z))).compContinuousLinearMap (fun _ ↦ L_tan) =
        compL (iteratedFDeriv ℝ k C.profile (L_tan (y - z)) -
          iteratedFDeriv ℝ k C.profile (L_tan (x - z))) :=
      (map_sub compL _ _).symm
    have hcompL_norm : ‖compL‖ ≤ 1 := by
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMapL_le ℝ _).trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) hLt_norm
    have htan_diff : ‖L_tan (y - z) - L_tan (x - z)‖ ≤ ‖x - y‖ := by
      have h1 : L_tan (y - z) - L_tan (x - z) = L_tan (y - x) := by
        rw [← map_sub]; congr 1; abel
      rw [h1, norm_sub_rev x y]
      exact (L_tan.le_opNorm (y - x)).trans (by nlinarith [norm_nonneg (y - x)])
    rw [hlin_sub]
    calc ‖compL (iteratedFDeriv ℝ k C.profile (L_tan (y - z)) -
            iteratedFDeriv ℝ k C.profile (L_tan (x - z)))‖
        ≤ ‖compL‖ * ‖iteratedFDeriv ℝ k C.profile (L_tan (y - z)) -
            iteratedFDeriv ℝ k C.profile (L_tan (x - z))‖ := compL.le_opNorm _
      _ ≤ 1 * (M * ‖L_tan (y - z) - L_tan (x - z)‖ ^ γ) :=
          mul_le_mul hcompL_norm (hhold hγpos _ _) (norm_nonneg _) zero_le_one
      _ ≤ M * ‖x - y‖ ^ γ := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg _) htan_diff hγ₀) hM.le
      _ ≤ M' * ‖x - y‖ ^ γ :=
          mul_le_mul_of_nonneg_right (by dsimp [M']; linarith [le_max_right r₀ 1])
            (Real.rpow_nonneg (norm_nonneg _) _)
  · ext x
    simp only [mem_inter_iff, mem_ofPred_eq, BoundaryGraphChart.height_apply, sub_pos]
    have hcyl : ∀ w ∈ ball z r₀, C.toCoord w ∈ boundaryCylinder d r₀ M := fun w hw ↦
      C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM.le (hcent ▸ hw)
    refine ⟨fun ⟨hxΩ, hxb⟩ ↦ ⟨hxb, ?_⟩, fun ⟨hxb, hlt⟩ ↦ ⟨?_, hxb⟩⟩
    · have hm : C.toCoord x ∈ C.toCoord '' Ω ∩ boundaryCylinder d r₀ M :=
        ⟨⟨x, hxΩ, rfl⟩, hcyl x hxb⟩
      rw [hm1, mem_ofPred_eq] at hm; exact hm.2
    · have hm : C.toCoord x ∈
          {y | y ∈ boundaryCylinder d r₀ M ∧ C.profile (tangentialCoord y) < verticalCoord y} :=
        ⟨hcyl x hxb, hlt⟩
      rw [← hm1, mem_inter_iff, C.mem_image_toCoord, C.fromCoord_toCoord] at hm; exact hm.1
  · ext x
    simp only [mem_inter_iff, mem_ofPred_eq, BoundaryGraphChart.height_apply, sub_eq_zero]
    have hcyl : ∀ w ∈ ball z r₀, C.toCoord w ∈ boundaryCylinder d r₀ M := fun w hw ↦
      C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM.le (hcent ▸ hw)
    refine ⟨fun ⟨hxf, hxb⟩ ↦ ⟨hxb, ?_⟩, fun ⟨hxb, heq⟩ ↦ ⟨?_, hxb⟩⟩
    · have hm : C.toCoord x ∈ C.toCoord '' frontier Ω ∩ boundaryCylinder d r₀ M :=
        ⟨⟨x, hxf, rfl⟩, hcyl x hxb⟩
      rw [hm2, mem_ofPred_eq] at hm; exact hm.2
    · have hm : C.toCoord x ∈
          {y | y ∈ boundaryCylinder d r₀ M ∧ verticalCoord y = C.profile (tangentialCoord y)} :=
        ⟨hcyl x hxb, heq⟩
      rw [← hm2, mem_inter_iff, C.mem_image_toCoord, C.fromCoord_toCoord] at hm; exact hm.1

private lemma gradient_comp_clm {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ φ (A x)) :
    gradient (φ ∘ A) x = A.adjoint (gradient φ (A x)) := by
  have hfd : HasFDerivAt (φ ∘ A) ((fderiv ℝ φ (A x)).comp A) x :=
    hφ.hasFDerivAt.comp x A.hasFDerivAt
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, hfd.fderiv, ContinuousLinearMap.comp_apply, ← inner_gradient_left]
  exact (A.adjoint_inner_left v (gradient φ (A x))).symm

private lemma adjoint_symm_comp_apply {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) :
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).adjoint
      ((L.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).adjoint u) = u := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
  simp

private lemma linearEquiv_pullback_sets {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {z : EuclideanSpace ℝ (Fin d)} {r₀ c : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hc_pos : 0 < c)
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (hΩ_eq : Ω ∩ ball z r₀ = {x ∈ ball z r₀ | 0 < φ x})
    (hfr_eq : frontier Ω ∩ ball z r₀ = {x ∈ ball z r₀ | φ x = 0}) :
    let A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      (L.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    let r₀' := r₀ / max 1 ‖A‖
    (∀ x' ∈ ball (L z) r₀', A x' ∈ ball z r₀) ∧
      (L '' Ω) ∩ ball (L z) r₀' = {x' ∈ ball (L z) r₀' | 0 < c * φ (A x')} ∧
      frontier (L '' Ω) ∩ ball (L z) r₀' = {x' ∈ ball (L z) r₀' | c * φ (A x') = 0} := by
  intro A r₀'
  let K : ℝ := max 1 ‖A‖
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖A‖)
  have hball_map : ∀ x' ∈ ball (L z) r₀', A x' ∈ ball z r₀ := fun x' hx' ↦ by
    rw [mem_ball, dist_eq_norm] at hx' ⊢
    have hsub : A x' - z = A (x' - L z) := by rw [map_sub]; simp [A]
    rw [hsub]
    calc ‖A (x' - L z)‖ ≤ ‖A‖ * ‖x' - L z‖ := A.le_opNorm _
      _ ≤ K * ‖x' - L z‖ := mul_le_mul_of_nonneg_right (le_max_right 1 ‖A‖) (norm_nonneg _)
      _ < K * (r₀ / K) := mul_lt_mul_of_pos_left hx' hK_pos
      _ = r₀ := mul_div_cancel₀ r₀ hK_pos.ne'
  have him_iff : ∀ {S : Set (EuclideanSpace ℝ (Fin d))} {x' : EuclideanSpace ℝ (Fin d)},
      x' ∈ L '' S ↔ A x' ∈ S := fun {S x'} ↦
    ⟨fun ⟨w, hw, hLw⟩ ↦ by simpa [← hLw, A] using hw,
      fun hAx ↦ ⟨A x', hAx, L.apply_symm_apply x'⟩⟩
  have hfr_im : frontier (L '' Ω) = L '' frontier Ω := (L.toHomeomorph.image_frontier Ω).symm
  refine ⟨hball_map, ?_, ?_⟩
  · ext x'
    simp only [mem_inter_iff, mem_ofPred_eq, mul_pos_iff_of_pos_left hc_pos, him_iff]
    refine ⟨fun ⟨hAx, hxb⟩ ↦ ⟨hxb, ?_⟩, fun ⟨hxb, hpos⟩ ↦ ⟨?_, hxb⟩⟩
    · have hm : A x' ∈ Ω ∩ ball z r₀ := ⟨hAx, hball_map x' hxb⟩; rw [hΩ_eq] at hm; exact hm.2
    · have hm : A x' ∈ {w ∈ ball z r₀ | 0 < φ w} := ⟨hball_map x' hxb, hpos⟩
      rw [← hΩ_eq] at hm; exact hm.1
  · ext x'
    simp only [mem_inter_iff, mem_ofPred_eq, mul_eq_zero, hc_pos.ne', false_or, hfr_im, him_iff]
    refine ⟨fun ⟨hAx, hxb⟩ ↦ ⟨hxb, ?_⟩, fun ⟨hxb, hz0⟩ ↦ ⟨?_, hxb⟩⟩
    · have hm : A x' ∈ frontier Ω ∩ ball z r₀ := ⟨hAx, hball_map x' hxb⟩
      rw [hfr_eq] at hm; exact hm.2
    · have hm : A x' ∈ {w ∈ ball z r₀ | φ w = 0} := ⟨hball_map x' hxb, hz0⟩
      rw [← hfr_eq] at hm; exact hm.1

/-- Continuous linear equivalences `L : ℝ^d ≃L[ℝ] ℝ^d` preserve `HasCkHolderDefiningBoundary`
(with rescaled radius and jet/Hölder bound). -/
theorem HasCkHolderDefiningBoundary.exists_image_continuousLinearEquiv
    {d k : ℕ} {γ r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (h : HasCkHolderDefiningBoundary k γ r₀ M Ω)
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ∃ r₀' M' : ℝ, HasCkHolderDefiningBoundary k γ r₀' M' (L '' Ω) := by
  rcases h with ⟨hd, hk, hγ, hr₀, hM, hopen, hdef⟩
  let E := EuclideanSpace ℝ (Fin d)
  let B : E →L[ℝ] E := (L : E →L[ℝ] E)
  let A : E →L[ℝ] E := (L.symm : E →L[ℝ] E)
  let c : ℝ := max 1 ‖B‖
  let K : ℝ := max 1 ‖A‖
  have hc_one : 1 ≤ c := le_max_left 1 ‖B‖
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc_one
  have hK_one : 1 ≤ K := le_max_left 1 ‖A‖
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_one
  let r₀' : ℝ := r₀ / K
  let M' : ℝ := c * M * K ^ (k + 1)
  have hfr_im : frontier (L '' Ω) = L '' frontier Ω := (L.toHomeomorph.image_frontier Ω).symm
  refine ⟨r₀', M', hd, hk, hγ, div_pos hr₀ hK_pos, by positivity,
    L.toHomeomorph.isOpenMap Ω hopen, fun z' hz' ↦ ?_⟩
  rw [hfr_im] at hz'
  rcases hz' with ⟨z, hz, rfl⟩
  obtain ⟨φ, hφ, hφz, hgrad1, hbd, hhold, hΩ_eq, hfr_eq⟩ := hdef z hz
  obtain ⟨hball_map, hΩ'_eq, hfr'_eq⟩ := linearEquiv_pullback_sets hc_pos L hΩ_eq hfr_eq
  let φ' : E → ℝ := fun x' ↦ c * φ (A x')
  have hφA_cd : ContDiff ℝ k (φ ∘ A) := hφ.comp A.contDiff
  have hφ'_cd : ContDiff ℝ k φ' := contDiff_const.mul hφA_cd
  have hALz : A (L z) = z := L.symm_apply_apply z
  have hφ'_z : φ' (L z) = 0 := by simp [φ', hALz, hφz]
  have hgrad_φ' : gradient φ' (L z) = c • A.adjoint (gradient φ z) := by
    have hφ_diff : DifferentiableAt ℝ φ (A (L z)) :=
      ((hφ.of_le (by exact_mod_cast hk)).differentiable one_ne_zero) (A (L z))
    have hfd : HasFDerivAt φ' (c • fderiv ℝ (φ ∘ A) (L z)) (L z) :=
      ((hφ_diff.comp (L z) A.differentiableAt).hasFDerivAt).const_mul c
    have hsmul_grad : gradient φ' (L z) = c • gradient (φ ∘ A) (L z) := by
      refine ext_inner_right ℝ fun v ↦ ?_
      rw [inner_gradient_left, hfd.fderiv, smul_apply, smul_eq_mul,
        ← inner_gradient_left, real_inner_smul_left]
    rw [hsmul_grad, gradient_comp_clm A hφ_diff, hALz]
  have hgrad1' : 1 ≤ ‖gradient φ' (L z)‖ := by
    have hadj_app := adjoint_symm_comp_apply L (gradient φ z)
    have hle_norm : ‖gradient φ z‖ ≤ ‖B‖ * ‖A.adjoint (gradient φ z)‖ := by
      calc ‖gradient φ z‖ = ‖B.adjoint (A.adjoint (gradient φ z))‖ := by rw [hadj_app]
        _ ≤ ‖B.adjoint‖ * ‖A.adjoint (gradient φ z)‖ := B.adjoint.le_opNorm _
        _ = ‖B‖ * ‖A.adjoint (gradient φ z)‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
    rw [hgrad_φ', norm_smul, Real.norm_of_nonneg hc_pos.le]
    exact hgrad1.trans (hle_norm.trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 ‖B‖) (norm_nonneg _)))
  refine ⟨φ', hφ'_cd, hφ'_z, hgrad1', ?_, ?_, hΩ'_eq, hfr'_eq⟩
  · intro m hm x' hx'
    have hsmul_it : iteratedFDeriv ℝ m φ' x' = c • iteratedFDeriv ℝ m (φ ∘ A) x' :=
      iteratedFDeriv_const_smul_apply' (a := c) ((hφA_cd.of_le (by exact_mod_cast hm)).contDiffAt)
    rw [hsmul_it, norm_smul, Real.norm_of_nonneg hc_pos.le,
      A.iteratedFDeriv_comp_right hφ x' (by exact_mod_cast hm)]
    have hprod_le : (∏ _ : Fin m, ‖A‖) ≤ K ^ m := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 ‖A‖) m
    have hpow_le : K ^ m ≤ K ^ (k + 1) := pow_le_pow_right₀ hK_one (by omega)
    calc c * ‖(iteratedFDeriv ℝ m φ (A x')).compContinuousLinearMap fun _ ↦ A‖
        ≤ c * (‖iteratedFDeriv ℝ m φ (A x')‖ * ∏ _ : Fin m, ‖A‖) :=
          mul_le_mul_of_nonneg_left
            (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) hc_pos.le
      _ ≤ c * (M * K ^ m) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hbd m hm _ (hball_map x' hx')) hprod_le (by positivity) hM.le) hc_pos.le
      _ = c * M * K ^ m := by ring
      _ ≤ c * M * K ^ (k + 1) :=
          mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hc_pos.le hM.le)
  · intro hγpos x' hx' y' hy'
    have hsmul_x : iteratedFDeriv ℝ k φ' x' = c • iteratedFDeriv ℝ k (φ ∘ A) x' :=
      iteratedFDeriv_const_smul_apply' (a := c) hφA_cd.contDiffAt
    have hsmul_y : iteratedFDeriv ℝ k φ' y' = c • iteratedFDeriv ℝ k (φ ∘ A) y' :=
      iteratedFDeriv_const_smul_apply' (a := c) hφA_cd.contDiffAt
    rw [hsmul_x, hsmul_y, ← smul_sub, norm_smul, Real.norm_of_nonneg hc_pos.le,
      A.iteratedFDeriv_comp_right hφ x' le_rfl, A.iteratedFDeriv_comp_right hφ y' le_rfl]
    let compL := ContinuousMultilinearMap.compContinuousLinearMapL (𝕜 := ℝ) (F := ℝ)
      (fun _ : Fin k ↦ A)
    have hlin_sub :
        (iteratedFDeriv ℝ k φ (A x')).compContinuousLinearMap (fun _ ↦ A) -
          (iteratedFDeriv ℝ k φ (A y')).compContinuousLinearMap (fun _ ↦ A) =
        compL (iteratedFDeriv ℝ k φ (A x') - iteratedFDeriv ℝ k φ (A y')) :=
      (map_sub compL _ _).symm
    have hcompL_norm : ‖compL‖ ≤ K ^ k := by
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMapL_le ℝ _).trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 ‖A‖) k
    have hAdiff : ‖A x' - A y'‖ ^ γ ≤ K * ‖x' - y'‖ ^ γ := by
      have h1 : ‖A x' - A y'‖ ≤ K * ‖x' - y'‖ := by
        rw [← map_sub]
        exact (A.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (le_max_right 1 ‖A‖) (norm_nonneg _))
      have hK_rpow : K ^ γ ≤ K := by simpa using Real.rpow_le_rpow_of_exponent_le hK_one hγ.2
      calc ‖A x' - A y'‖ ^ γ ≤ (K * ‖x' - y'‖) ^ γ :=
            Real.rpow_le_rpow (norm_nonneg _) h1 hγ.1
        _ = K ^ γ * ‖x' - y'‖ ^ γ := Real.mul_rpow hK_pos.le (norm_nonneg _)
        _ ≤ K * ‖x' - y'‖ ^ γ :=
            mul_le_mul_of_nonneg_right hK_rpow (Real.rpow_nonneg (norm_nonneg _) _)
    rw [hlin_sub]
    calc c * ‖compL (iteratedFDeriv ℝ k φ (A x') - iteratedFDeriv ℝ k φ (A y'))‖
        ≤ c * (‖compL‖ * ‖iteratedFDeriv ℝ k φ (A x') - iteratedFDeriv ℝ k φ (A y')‖) :=
          mul_le_mul_of_nonneg_left (compL.le_opNorm _) hc_pos.le
      _ ≤ c * (K ^ k * (M * ‖A x' - A y'‖ ^ γ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hcompL_norm (hhold hγpos _ (hball_map x' hx') _ (hball_map y' hy'))
              (norm_nonneg _) (pow_nonneg hK_pos.le k)) hc_pos.le
      _ ≤ c * (K ^ k * (M * (K * ‖x' - y'‖ ^ γ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hAdiff hM.le) (pow_nonneg hK_pos.le k)) hc_pos.le
      _ = M' * ‖x' - y'‖ ^ γ := by dsimp [M']; ring

/-- Transformation law for `inwardUnitNormal` under a continuous linear equivalence `L`: on any
domain satisfying `HasCkHolderDefiningBoundary`, `inwardUnitNormal (L '' Ω) (L z)` equals the
unit normalization of `(L.symm : ℝ^d →L[ℝ] ℝ^d).adjoint (inwardUnitNormal Ω z)` at every
`z ∈ frontier Ω`. -/
theorem HasCkHolderDefiningBoundary.inwardUnitNormal_image_continuousLinearEquiv
    {d k : ℕ} {γ r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (h : HasCkHolderDefiningBoundary k γ r₀ M Ω)
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ frontier Ω) :
    inwardUnitNormal (L '' Ω) (L z) =
      ‖(L.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).adjoint
          (inwardUnitNormal Ω z)‖⁻¹ •
        (L.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).adjoint
          (inwardUnitNormal Ω z) := by
  rcases h with ⟨_, hk, _, hr₀, _, _, hdef⟩
  obtain ⟨φ, hφ, hφz, hgrad1, _, _, hΩ_eq, hfr_eq⟩ := hdef z hz
  let A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (L.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  have hφ_c1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast hk)
  have hgrad_pos : 0 < ‖gradient φ z‖ := lt_of_lt_of_le zero_lt_one hgrad1
  have hν_z : inwardUnitNormal Ω z = ‖gradient φ z‖⁻¹ • gradient φ z :=
    inwardUnitNormal_eq_of_localDefining hr₀ hφ_c1.contDiffOn hφz
      (norm_pos_iff.mp hgrad_pos) hΩ_eq hfr_eq
  obtain ⟨_, hΩ'_eq, hfr'_eq⟩ := linearEquiv_pullback_sets (c := 1) zero_lt_one L hΩ_eq hfr_eq
  have hK_pos : 0 < max 1 ‖A‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖A‖)
  have hr₀'_pos : 0 < r₀ / max 1 ‖A‖ := div_pos hr₀ hK_pos
  have hALz : A (L z) = z := L.symm_apply_apply z
  have hgrad_comp : gradient (φ ∘ A) (L z) = A.adjoint (gradient φ z) := by
    rw [gradient_comp_clm A ((hφ_c1.differentiable one_ne_zero) (A (L z))), hALz]
  have hw_ne : A.adjoint (inwardUnitNormal Ω z) ≠ 0 := by
    intro h0
    have hν0 : inwardUnitNormal Ω z = 0 := by
      have happ := adjoint_symm_comp_apply L (inwardUnitNormal Ω z)
      simpa [A, h0] using happ.symm
    have hnorm1 : ‖inwardUnitNormal Ω z‖ = 1 :=
      norm_inwardUnitNormal_of_localDefining hr₀ hφ_c1.contDiffOn hφz
        (norm_pos_iff.mp hgrad_pos) hΩ_eq hfr_eq
    simp [hν0] at hnorm1
  have hgrad_rel : gradient (φ ∘ A) (L z) =
      ‖gradient φ z‖ • A.adjoint (inwardUnitNormal Ω z) := by
    rw [hν_z, map_smul, smul_smul, mul_inv_cancel₀ hgrad_pos.ne', one_smul, hgrad_comp]
  have hgrad_comp_ne : gradient (φ ∘ A) (L z) ≠ 0 := by
    rw [hgrad_rel]; exact smul_ne_zero hgrad_pos.ne' hw_ne
  have hΩ''_eq : (L '' Ω) ∩ ball (L z) (r₀ / max 1 ‖A‖) =
      {x' ∈ ball (L z) (r₀ / max 1 ‖A‖) | 0 < (φ ∘ A) x'} := by
    simpa only [one_mul, Function.comp_apply] using hΩ'_eq
  have hfr''_eq : frontier (L '' Ω) ∩ ball (L z) (r₀ / max 1 ‖A‖) =
      {x' ∈ ball (L z) (r₀ / max 1 ‖A‖) | (φ ∘ A) x' = 0} := by
    simpa only [one_mul, Function.comp_apply] using hfr'_eq
  have hν_Lz := inwardUnitNormal_eq_of_localDefining hr₀'_pos (hφ_c1.comp A.contDiff).contDiffOn
    (by simp [hALz, hφz]) hgrad_comp_ne hΩ''_eq hfr''_eq
  rw [hν_Lz, hgrad_rel, norm_smul, Real.norm_of_nonneg hgrad_pos.le, mul_inv_rev, smul_smul,
    mul_assoc, inv_mul_cancel₀ hgrad_pos.ne', mul_one]

/-- Combined continuous linear equivalence theorem: `L '' Ω` inherits
`HasCkHolderDefiningBoundary` and its `inwardUnitNormal` at `L z` transforms by the normalized
adjoint of `L.symm`. -/
theorem HasCkHolderDefiningBoundary.image_continuousLinearEquiv
    {d k : ℕ} {γ r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (h : HasCkHolderDefiningBoundary k γ r₀ M Ω)
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    (∃ r₀' M' : ℝ, HasCkHolderDefiningBoundary k γ r₀' M' (L '' Ω)) ∧
      ∀ z ∈ frontier Ω,
        inwardUnitNormal (L '' Ω) (L z) =
          ‖(L.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).adjoint
              (inwardUnitNormal Ω z)‖⁻¹ •
            (L.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).adjoint
              (inwardUnitNormal Ω z) :=
  ⟨h.exists_image_continuousLinearEquiv L,
    fun _ hz ↦ h.inwardUnitNormal_image_continuousLinearEquiv L hz⟩

/-- Translation invariance of `HasInwardUnitNormalAt`: shifting both `Ω` and `z` by `v` preserves
`HasInwardUnitNormalAt` with the exact same normal vector `ν`. -/
@[grind =]
theorem hasInwardUnitNormalAt_image_add_right_iff {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ν z v : EuclideanSpace ℝ (Fin d)} :
    HasInwardUnitNormalAt ((· + v) '' Ω) ν (z + v) ↔ HasInwardUnitNormalAt Ω ν z := by
  have hfr_im : frontier ((· + v) '' Ω) = (· + v) '' frontier Ω :=
    ((Homeomorph.addRight v).image_frontier Ω).symm
  have hmem_add : ∀ {S : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)},
      x + v ∈ (· + v) '' S ↔ x ∈ S := fun {S x} ↦
    ⟨fun ⟨w, hw, hwv⟩ ↦ add_right_cancel hwv ▸ hw, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rw [hasInwardUnitNormalAt_iff, hasInwardUnitNormalAt_iff, hfr_im, hmem_add]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine ⟨fun ⟨ε, hε, hray⟩ ↦ ⟨ε, hε, fun r hr ↦ ?_⟩,
      fun ⟨ε, hε, hray⟩ ↦ ⟨ε, hε, fun r hr ↦ ?_⟩⟩
    · have hm := hray r hr
      rw [show z + v + r • ν = z + r • ν + v by abel, hmem_add] at hm; exact hm
    · rw [show z + v + r • ν = z + r • ν + v by abel, hmem_add]; exact hray r hr
  · refine forall_congr' fun τ ↦ imp_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨γ', hγ'0, hγ'd, hγ'fr⟩
      refine ⟨fun r ↦ γ' r - v, by simp [hγ'0], hγ'd.sub_const v, ?_⟩
      filter_upwards [hγ'fr] with r hr
      have hm : γ' r - v + v ∈ (· + v) '' frontier Ω := by rwa [sub_add_cancel]
      exact hmem_add.mp hm
    · rintro ⟨γ, hγ0, hγd, hγfr⟩
      refine ⟨fun r ↦ γ r + v, by simp [hγ0], hγd.add_const v, ?_⟩
      filter_upwards [hγfr] with r hr
      exact ⟨γ r, hr, rfl⟩

/-- Translation equivariance of `inwardUnitNormal` for any subset `Ω ⊆ ℝ^d` and vector `v`. -/
@[grind =]
theorem inwardUnitNormal_image_add_right {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (v z : EuclideanSpace ℝ (Fin d)) :
    inwardUnitNormal ((· + v) '' Ω) (z + v) = inwardUnitNormal Ω z := by
  classical
  have hpred : (fun ν ↦ HasInwardUnitNormalAt ((· + v) '' Ω) ν (z + v)) =
      fun ν ↦ HasInwardUnitNormalAt Ω ν z :=
    funext fun _ ↦ propext hasInwardUnitNormalAt_image_add_right_iff
  exact congrArg
    (fun P : EuclideanSpace ℝ (Fin d) → Prop ↦ if h : ∃ ν, P ν then Classical.choose h else 0)
    hpred

/-- Periodicity of `inwardUnitNormal`: if `(· + v) '' Ω = Ω`, then
`inwardUnitNormal Ω (z + v) = inwardUnitNormal Ω z` for every `z ∈ ℝ^d`. -/
theorem inwardUnitNormal_add_eq {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {v : EuclideanSpace ℝ (Fin d)} (hper : (· + v) '' Ω = Ω)
    (z : EuclideanSpace ℝ (Fin d)) :
    inwardUnitNormal Ω (z + v) = inwardUnitNormal Ω z := by
  conv_lhs => rw [← hper]
  exact inwardUnitNormal_image_add_right Ω v z

/-- Translation invariance of `HasCkHolderDefiningBoundary` with identical parameters `(r₀, M)`. -/
theorem HasCkHolderDefiningBoundary.vadd {d k : ℕ} {γ r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (h : HasCkHolderDefiningBoundary k γ r₀ M Ω) (v : EuclideanSpace ℝ (Fin d)) :
    HasCkHolderDefiningBoundary k γ r₀ M ((· + v) '' Ω) := by
  rcases h with ⟨hd, hk, hγ, hr₀, hM, hopen, hdef⟩
  have hfr_im : frontier ((· + v) '' Ω) = (· + v) '' frontier Ω :=
    ((Homeomorph.addRight v).image_frontier Ω).symm
  have hmem_add : ∀ {S : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)},
      x ∈ (· + v) '' S ↔ x - v ∈ S := fun {S x} ↦
    ⟨fun ⟨w, hw, hwv⟩ ↦ hwv ▸ (add_sub_cancel_right w v).symm ▸ hw,
      fun hx ↦ ⟨x - v, hx, sub_add_cancel x v⟩⟩
  refine ⟨hd, hk, hγ, hr₀, hM, (Homeomorph.addRight v).isOpenMap Ω hopen, fun z' hz' ↦ ?_⟩
  rw [hfr_im] at hz'
  rcases hz' with ⟨z, hz, rfl⟩
  obtain ⟨φ, hφ, hφz, hgrad1, hbd, hhold, hΩ_eq, hfr_eq⟩ := hdef z hz
  let φ' : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ φ (x - v)
  have hφ'_cd : ContDiff ℝ k φ' := hφ.comp (contDiff_id.sub contDiff_const)
  have hφ'_z : φ' (z + v) = 0 := by simp [φ', hφz]
  have hgrad_eq : gradient φ' (z + v) = gradient φ z := by
    have hdiff : DifferentiableAt ℝ φ z :=
      ((hφ.of_le (by exact_mod_cast hk)).differentiable one_ne_zero) z
    have hfd_φ : HasFDerivAt φ (fderiv ℝ φ z) ((z + v) - v) := by
      rw [add_sub_cancel_right]; exact hdiff.hasFDerivAt
    have hfd : HasFDerivAt φ' (fderiv ℝ φ z) (z + v) :=
      (hfd_φ.comp (z + v) ((hasFDerivAt_id (z + v)).sub_const v)).congr_fderiv
        (ContinuousLinearMap.comp_id _)
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [inner_gradient_left, hfd.fderiv, ← inner_gradient_left]
  have hball_shift : ∀ {x : EuclideanSpace ℝ (Fin d)},
      x ∈ ball (z + v) r₀ ↔ x - v ∈ ball z r₀ := fun {x} ↦ by
    rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, show x - (z + v) = x - v - z by abel]
  refine ⟨φ', hφ'_cd, hφ'_z, hgrad_eq ▸ hgrad1, ?_, ?_, ?_, ?_⟩
  · intro m hm x hx
    rw [show φ' = fun w ↦ φ (w - v) from rfl, iteratedFDeriv_comp_sub m v x]
    exact hbd m hm (x - v) (hball_shift.mp hx)
  · intro hγpos x hx y hy
    rw [show φ' = fun w ↦ φ (w - v) from rfl, iteratedFDeriv_comp_sub k v x,
      iteratedFDeriv_comp_sub k v y]
    simpa [show x - v - (y - v) = x - y by abel] using
      hhold hγpos (x - v) (hball_shift.mp hx) (y - v) (hball_shift.mp hy)
  · ext x
    simp only [mem_inter_iff, mem_ofPred_eq, hmem_add, hball_shift, φ']
    exact Set.ext_iff.mp hΩ_eq (x - v)
  · ext x
    simp only [mem_inter_iff, mem_ofPred_eq, hfr_im, hmem_add, hball_shift, φ']
    exact Set.ext_iff.mp hfr_eq (x - v)

end ChartBridgeAndInvariance

/-! ### 4. Concrete Positive and Negative Boundary Witnesses -/

section Witnesses

/-- Positive witness 1: in positive dimension `1 ≤ d`, the whole Euclidean space `Set.univ`
satisfies `HasCkHolderDefiningBoundary k γ 1 1 Set.univ` (`frontier Set.univ = ∅`). -/
theorem hasCkHolderDefiningBoundary_univ {d k : ℕ} {γ : ℝ}
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hγ : γ ∈ Set.Icc 0 1) :
    HasCkHolderDefiningBoundary k γ 1 1 (Set.univ : Set (EuclideanSpace ℝ (Fin d))) :=
  ⟨hd, hk, hγ, zero_lt_one, zero_lt_one, isOpen_univ, fun _ hz ↦ by simp [frontier_univ] at hz⟩

private lemma isOpen_slab {d : ℕ} (i : Fin d) (a b : ℝ) :
    IsOpen {z : EuclideanSpace ℝ (Fin d) | a < z i ∧ z i < b} := by
  let pi : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
  exact (isOpen_lt continuous_const pi.continuous).inter (isOpen_lt pi.continuous continuous_const)

private lemma frontier_slab_eq {d : ℕ} (i : Fin d) {a b : ℝ} (hab : a < b) :
    frontier {z : EuclideanSpace ℝ (Fin d) | a < z i ∧ z i < b} =
      {z : EuclideanSpace ℝ (Fin d) | z i = a ∨ z i = b} := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := {z | a < z i ∧ z i < b}
  let pi : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hopen : IsOpen S := isOpen_slab i a b
  have hcl : closure S = {z : EuclideanSpace ℝ (Fin d) | a ≤ z i ∧ z i ≤ b} := by
    apply Subset.antisymm
    · refine closure_minimal (fun z hz ↦ ⟨hz.1.le, hz.2.le⟩) ?_
      exact (isClosed_le continuous_const pi.continuous).inter
        (isClosed_le pi.continuous continuous_const)
    · intro z ⟨hza, hzb⟩
      rw [Metric.mem_closure_iff]
      intro ε hε
      let mid : ℝ := (a + b) / 2
      let δ : ℝ := min 1 (ε / (2 * (|mid - z i| + 1)))
      have hδ_pos : 0 < δ := by positivity
      have hδ_le1 : δ ≤ 1 := min_le_left _ _
      let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
      let y : EuclideanSpace ℝ (Fin d) := z + (δ * (mid - z i)) • e
      refine ⟨y, ?_, ?_⟩
      · have hyi : y i = (1 - δ) * z i + δ * mid := by
          have hei : e i = 1 := by simp [e, EuclideanSpace.single]
          simp only [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hei, mul_one]
          ring
        change a < y i ∧ y i < b
        rw [hyi]
        have h1 : 0 ≤ (1 - δ) * (z i - a) :=
          mul_nonneg (sub_nonneg.mpr hδ_le1) (sub_nonneg.mpr hza)
        have h2 : 0 < δ * (mid - a) := mul_pos hδ_pos (by dsimp [mid]; linarith)
        have h3 : 0 ≤ (1 - δ) * (b - z i) :=
          mul_nonneg (sub_nonneg.mpr hδ_le1) (sub_nonneg.mpr hzb)
        have h4 : 0 < δ * (b - mid) := mul_pos hδ_pos (by dsimp [mid]; linarith)
        exact ⟨by linarith, by linarith⟩
      · have hdist : dist z y = δ * |mid - z i| := by
          rw [dist_eq_norm, show z - y = -((δ * (mid - z i)) • e) by simp [y], norm_neg,
            norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hδ_pos,
            show ‖e‖ = 1 by simp [e], mul_one]
        rw [hdist]
        have hle : δ ≤ ε / (2 * (|mid - z i| + 1)) := min_le_right _ _
        have hden : 0 < 2 * (|mid - z i| + 1) := by positivity
        have hm := mul_le_mul_of_nonneg_right hle (abs_nonneg (mid - z i))
        have hfrac : ε / (2 * (|mid - z i| + 1)) * |mid - z i| < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
          nlinarith [abs_nonneg (mid - z i)]
        exact hm.trans_lt hfrac
  change frontier S = _
  rw [frontier, hcl, hopen.interior_eq]
  ext z
  simp only [S, Set.mem_sdiff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hza, hzb⟩, hnot⟩
    rcases eq_or_lt_of_le hza with heq | hlt
    · exact Or.inl heq.symm
    · rcases eq_or_lt_of_le hzb with heq | hlt'
      · exact Or.inr heq
      · exact False.elim (hnot ⟨hlt, hlt'⟩)
  · rintro (heq | heq)
    · exact ⟨⟨heq.symm.le, heq.trans_le hab.le⟩, fun h ↦ h.1.ne heq.symm⟩
    · exact ⟨⟨heq ▸ hab.le, heq.le⟩, fun h ↦ h.2.ne heq⟩

private lemma slab_localDefining_left {d : ℕ} (i : Fin d) {a b : ℝ} (hab : a < b)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z i = a) :
    let S := {w : EuclideanSpace ℝ (Fin d) | a < w i ∧ w i < b}
    let r₀ := (b - a) / 2
    let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ x i - a
    φ z = 0 ∧
      gradient φ z = EuclideanSpace.single i (1 : ℝ) ∧
      S ∩ ball z r₀ = {x ∈ ball z r₀ | 0 < φ x} ∧
      frontier S ∩ ball z r₀ = {x ∈ ball z r₀ | φ x = 0} := by
  intro S r₀ φ
  let pi : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hgrad : gradient φ z = EuclideanSpace.single i (1 : ℝ) := by
    have hfd : HasFDerivAt φ pi z := pi.hasFDerivAt.sub_const a
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradient_left, hfd.fderiv]; simp [pi, EuclideanSpace.inner_single_left]
  have hupper : ∀ x ∈ ball z r₀, x i < b := fun x hx ↦ by
    rw [mem_ball, dist_eq_norm] at hx
    have hcoord : |x i - z i| ≤ ‖x - z‖ := by simpa using PiLp.norm_apply_le (x - z) i
    rw [hz] at hcoord
    have hlt : |x i - a| < (b - a) / 2 := hcoord.trans_lt hx
    rw [abs_lt] at hlt; linarith
  refine ⟨by simp [φ, hz], hgrad, ?_, ?_⟩
  · ext x
    simp only [S, φ, mem_inter_iff, mem_ofPred_eq, sub_pos]
    exact ⟨fun ⟨⟨h1, _⟩, hb⟩ ↦ ⟨hb, h1⟩, fun ⟨hb, h1⟩ ↦ ⟨⟨h1, hupper x hb⟩, hb⟩⟩
  · rw [frontier_slab_eq i hab]; ext x
    simp only [φ, mem_inter_iff, mem_ofPred_eq, sub_eq_zero]
    exact ⟨fun ⟨h1, hb⟩ ↦ ⟨hb, h1.resolve_right (hupper x hb).ne⟩,
      fun ⟨hb, h1⟩ ↦ ⟨Or.inl h1, hb⟩⟩

private lemma slab_localDefining_right {d : ℕ} (i : Fin d) {a b : ℝ} (hab : a < b)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z i = b) :
    let S := {w : EuclideanSpace ℝ (Fin d) | a < w i ∧ w i < b}
    let r₀ := (b - a) / 2
    let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ b - x i
    φ z = 0 ∧
      gradient φ z = -EuclideanSpace.single i (1 : ℝ) ∧
      S ∩ ball z r₀ = {x ∈ ball z r₀ | 0 < φ x} ∧
      frontier S ∩ ball z r₀ = {x ∈ ball z r₀ | φ x = 0} := by
  intro S r₀ φ
  let pi : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hgrad : gradient φ z = -EuclideanSpace.single i (1 : ℝ) := by
    have hfd : HasFDerivAt φ (-pi) z := pi.hasFDerivAt.const_sub b
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradient_left, hfd.fderiv]; simp [pi, EuclideanSpace.inner_single_left]
  have hlower : ∀ x ∈ ball z r₀, a < x i := fun x hx ↦ by
    rw [mem_ball, dist_eq_norm] at hx
    have hcoord : |x i - z i| ≤ ‖x - z‖ := by simpa using PiLp.norm_apply_le (x - z) i
    rw [hz] at hcoord
    have hlt : |x i - b| < (b - a) / 2 := hcoord.trans_lt hx
    rw [abs_lt] at hlt; linarith
  refine ⟨by simp [φ, hz], hgrad, ?_, ?_⟩
  · ext x
    simp only [S, φ, mem_inter_iff, mem_ofPred_eq, sub_pos]
    exact ⟨fun ⟨⟨_, h2⟩, hb⟩ ↦ ⟨hb, h2⟩, fun ⟨hb, h2⟩ ↦ ⟨⟨hlower x hb, h2⟩, hb⟩⟩
  · rw [frontier_slab_eq i hab]; ext x
    simp only [φ, mem_inter_iff, mem_ofPred_eq, sub_eq_zero]
    exact ⟨fun ⟨h1, hb⟩ ↦ ⟨hb, (h1.resolve_left (hlower x hb).ne').symm⟩,
      fun ⟨hb, h1⟩ ↦ ⟨Or.inr h1.symm, hb⟩⟩

private lemma shifted_clm_jet_holder_le {d k : ℕ} {γ r₀ M : ℝ}
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (hk : 1 ≤ k)
    (hrM : max r₀ 1 ≤ M) (hM : 0 ≤ M) (z : EuclideanSpace ℝ (Fin d)) :
    (∀ m ≤ k, ∀ x ∈ ball z r₀, ‖iteratedFDeriv ℝ m (fun w ↦ L (w - z)) x‖ ≤ M) ∧
      (0 < γ → ∀ x ∈ ball z r₀, ∀ y ∈ ball z r₀,
        ‖iteratedFDeriv ℝ k (fun w ↦ L (w - z)) x -
          iteratedFDeriv ℝ k (fun w ↦ L (w - z)) y‖ ≤ M * ‖x - y‖ ^ γ) := by
  refine ⟨fun m _ x hx ↦ ?_, fun _ x _ y _ ↦ ?_⟩
  · rw [iteratedFDeriv_comp_sub m z x]
    have hw : ‖x - z‖ < r₀ := by simpa [mem_ball, dist_eq_norm] using hx
    exact (norm_iteratedFDeriv_clm_le L m (x - z)).trans
      (((mul_le_mul hL (max_le_max_right 1 hw.le) (by positivity) zero_le_one).trans_eq
        (one_mul _)).trans hrM)
  · rw [iteratedFDeriv_comp_sub k z x, iteratedFDeriv_comp_sub k z y,
      iteratedFDeriv_clm_eq_of_pos L hk, sub_self, norm_zero]
    exact mul_nonneg hM (Real.rpow_nonneg (norm_nonneg _) _)

/-- Explicit parameters witness: for `i : Fin d`, `a < b`, `1 ≤ k`, and `γ ∈ Set.Icc 0 1`, the open
coordinate slab `{z | a < z i ∧ z i < b}` satisfies `HasCkHolderDefiningBoundary` with radius
`(b - a) / 2` and bound `b - a + 1`. -/
theorem hasCkHolderDefiningBoundary_slab {d k : ℕ} {γ a b : ℝ}
    (i : Fin d) (hab : a < b) (hk : 1 ≤ k) (hγ : γ ∈ Set.Icc 0 1) :
    HasCkHolderDefiningBoundary k γ ((b - a) / 2) (b - a + 1)
      {z : EuclideanSpace ℝ (Fin d) | a < z i ∧ z i < b} := by
  have hd : 1 ≤ d := Nat.succ_le_of_lt i.pos
  let r₀ : ℝ := (b - a) / 2
  let M : ℝ := b - a + 1
  have hr₀ : 0 < r₀ := by dsimp [r₀]; linarith
  have hM : 0 < M := by dsimp [M]; linarith
  have hrM : max r₀ 1 ≤ M := max_le (by dsimp [r₀, M]; linarith) (by dsimp [M]; linarith)
  let pi : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hpi_norm : ‖pi‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound pi zero_le_one fun x ↦ by
    change ‖x i‖ ≤ 1 * ‖x‖; rw [one_mul]; exact PiLp.norm_apply_le x i
  refine ⟨hd, hk, hγ, hr₀, hM, isOpen_slab i a b, fun z hz ↦ ?_⟩
  rw [frontier_slab_eq i hab, mem_ofPred_eq] at hz
  rcases hz with hza | hzb
  · obtain ⟨hφz, hgrad, hS_eq, hfr_eq⟩ := slab_localDefining_left i hab hza
    obtain ⟨hbd, hhold⟩ := shifted_clm_jet_holder_le (γ := γ) pi hpi_norm hk hrM hM.le z
    have hφ_eq : (fun w : EuclideanSpace ℝ (Fin d) ↦ pi (w - z)) = fun x ↦ x i - a := by
      funext x; simp [pi, hza]
    rw [hφ_eq] at hbd hhold
    exact ⟨fun x ↦ x i - a, pi.contDiff.sub contDiff_const, hφz, by simp [hgrad],
      hbd, hhold, hS_eq, hfr_eq⟩
  · obtain ⟨hφz, hgrad, hS_eq, hfr_eq⟩ := slab_localDefining_right i hab hzb
    obtain ⟨hbd, hhold⟩ := shifted_clm_jet_holder_le (γ := γ) (-pi)
      (by simpa using hpi_norm) hk hrM hM.le z
    have hφ_eq : (fun w : EuclideanSpace ℝ (Fin d) ↦ (-pi) (w - z)) = fun x ↦ b - x i := by
      funext x; simp only [neg_apply, pi, PiLp.proj_apply, PiLp.sub_apply, hzb]; ring
    rw [hφ_eq] at hbd hhold
    exact ⟨fun x ↦ b - x i, contDiff_const.sub pi.contDiff, hφz, by simp [hgrad],
      hbd, hhold, hS_eq, hfr_eq⟩

/-- Positive witness 2: for `i : Fin d`, `a < b`, `1 ≤ k`, and `γ ∈ Set.Icc 0 1`, the open
coordinate slab `{z | a < z i ∧ z i < b}` admits uniform $C^{k,\gamma}$ defining-function boundary
parameters `(r₀, M)`. -/
theorem exists_hasCkHolderDefiningBoundary_slab {d k : ℕ} {γ a b : ℝ}
    (i : Fin d) (hab : a < b) (hk : 1 ≤ k) (hγ : γ ∈ Set.Icc 0 1) :
    ∃ r₀ M : ℝ, HasCkHolderDefiningBoundary k γ r₀ M
      {z : EuclideanSpace ℝ (Fin d) | a < z i ∧ z i < b} :=
  ⟨(b - a) / 2, b - a + 1, hasCkHolderDefiningBoundary_slab i hab hk hγ⟩

/-- Explicit inward unit normal on the lower face `{z i = a}` of the open slab
`{w | a < w i ∧ w i < b}` (`a < b`): `inwardUnitNormal` equals `EuclideanSpace.single i 1`. -/
theorem inwardUnitNormal_slab_of_eq_left {d : ℕ} (i : Fin d) {a b : ℝ} (hab : a < b)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z i = a) :
    inwardUnitNormal {w : EuclideanSpace ℝ (Fin d) | a < w i ∧ w i < b} z =
      EuclideanSpace.single i 1 := by
  obtain ⟨hφz, hgrad, hS_eq, hfr_eq⟩ := slab_localDefining_left i hab hz
  let pi : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hcd : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ x i - a)
      (ball z ((b - a) / 2)) := (pi.contDiff.sub contDiff_const).contDiffOn
  have hgrad_ne : gradient (fun x : EuclideanSpace ℝ (Fin d) ↦ x i - a) z ≠ 0 := by
    rw [hgrad]; exact norm_pos_iff.mp (by simp)
  rw [inwardUnitNormal_eq_of_localDefining (by linarith : 0 < (b - a) / 2) hcd hφz hgrad_ne
    hS_eq hfr_eq, hgrad]
  simp

/-- Explicit inward unit normal on the upper face `{z i = b}` of the open slab
`{w | a < w i ∧ w i < b}` (`a < b`): `inwardUnitNormal` equals `-EuclideanSpace.single i 1`. -/
theorem inwardUnitNormal_slab_of_eq_right {d : ℕ} (i : Fin d) {a b : ℝ} (hab : a < b)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z i = b) :
    inwardUnitNormal {w : EuclideanSpace ℝ (Fin d) | a < w i ∧ w i < b} z =
      -EuclideanSpace.single i 1 := by
  obtain ⟨hφz, hgrad, hS_eq, hfr_eq⟩ := slab_localDefining_right i hab hz
  let pi : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hcd : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ b - x i)
      (ball z ((b - a) / 2)) := (contDiff_const.sub pi.contDiff).contDiffOn
  have hgrad_ne : gradient (fun x : EuclideanSpace ℝ (Fin d) ↦ b - x i) z ≠ 0 := by
    rw [hgrad]; exact norm_pos_iff.mp (by simp)
  rw [inwardUnitNormal_eq_of_localDefining (by linarith : 0 < (b - a) / 2) hcd hφz hgrad_ne
    hS_eq hfr_eq, hgrad]
  simp

/-- Negative witness 1 (non-open domain): in positive dimension `1 ≤ d`, no closed Euclidean ball
`Metric.closedBall 0 R` (`0 < R`) satisfies `HasCkHolderDefiningBoundary`. -/
theorem not_hasCkHolderDefiningBoundary_closedBall {d k : ℕ} {γ r₀ M R : ℝ}
    (hd : 1 ≤ d) (hR : 0 < R) :
    ¬ HasCkHolderDefiningBoundary k γ r₀ M
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) := by
  intro h
  have hopen : IsOpen (closedBall (0 : EuclideanSpace ℝ (Fin d)) R) := h.isOpen
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  have hx_mem : R • e ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hR.le, he, mul_one]
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hopen (R • e) hx_mem
  let y : EuclideanSpace ℝ (Fin d) := (R + ε / 2) • e
  have hy_ball : y ∈ ball (R • e) ε := by
    rw [mem_ball, dist_eq_norm, show y - R • e = (ε / 2) • e by
      dsimp [y]; rw [← sub_smul]; ring_nf,
      norm_smul, Real.norm_of_nonneg (half_pos hε).le, he, mul_one]
    linarith
  have hy_cl : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp (hsub hy_ball)
  have hy_norm : ‖y‖ = R + ε / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ R + ε / 2), he, mul_one]
  linarith

/-- Negative witness 2 (open domain with isolated boundary puncture): in positive dimension `1 ≤ d`,
the punctured Euclidean space `Set.univ \ {0}` is open with `0 ∈ frontier (Set.univ \ {0})`, yet
never satisfies `HasCkHolderDefiningBoundary` for any parameters `(k, γ, r₀, M)`. -/
theorem not_hasCkHolderDefiningBoundary_compl_singleton {d k : ℕ} {γ r₀ M : ℝ}
    (hd : 1 ≤ d) :
    ¬ HasCkHolderDefiningBoundary k γ r₀ M
      (Set.univ \ {(0 : EuclideanSpace ℝ (Fin d))}) := by
  intro h
  rcases h with ⟨_, hk, _, hr₀, _, _, hdef⟩
  let Ω : Set (EuclideanSpace ℝ (Fin d)) := Set.univ \ {0}
  have hΩ_open : IsOpen Ω := isOpen_univ.sdiff isClosed_singleton
  have h0_fr : (0 : EuclideanSpace ℝ (Fin d)) ∈ frontier Ω := by
    rw [frontier, hΩ_open.interior_eq]
    refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, fun h0 ↦ h0.2 rfl⟩
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    have he : ‖e‖ = 1 := by simp [e]
    refine ⟨(ε / 2) • e, ⟨trivial, ?_⟩, ?_⟩
    · intro hzero
      have hzero' : (ε / 2) • e = 0 := mem_singleton_iff.mp hzero
      have hnorm : ‖(ε / 2) • e‖ = 0 := by rw [hzero', norm_zero]
      rw [norm_smul, Real.norm_of_nonneg (half_pos hε).le, he, mul_one] at hnorm
      linarith
    · rw [dist_zero_left, norm_smul, Real.norm_of_nonneg (half_pos hε).le, he, mul_one]
      linarith
  obtain ⟨φ, hφ, hφ0, hgrad1, _, _, hΩ_eq, _⟩ := hdef 0 h0_fr
  have hφ_c1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast hk)
  let g : EuclideanSpace ℝ (Fin d) := gradient φ 0
  have hg_pos : 0 < ‖g‖ := lt_of_lt_of_le zero_lt_one hgrad1
  have hray_deriv : HasDerivAt (fun r : ℝ ↦ φ (-(r • g))) (-‖g‖ ^ 2) 0 := by
    have hlin : HasDerivAt (fun r : ℝ ↦ -(r • g)) (-g) 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const g).fun_neg
    have hfd : HasFDerivAt φ (fderiv ℝ φ 0) (-((0 : ℝ) • g)) := by
      simpa using (hφ_c1.differentiable one_ne_zero 0).hasFDerivAt
    refine (hfd.comp_hasDerivAt 0 hlin).congr_deriv ?_
    rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)]
    change ⟪g, -g⟫_ℝ = -‖g‖ ^ 2
    rw [inner_neg_right, real_inner_self_eq_norm_sq]
  have hneg_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), φ (-(r • g)) < 0 := by
    have hsl : -‖g‖ ^ 2 < 0 := neg_lt_zero.mpr (sq_pos_of_pos hg_pos)
    filter_upwards [self_mem_nhdsWithin,
      hray_deriv.tendsto_slope_zero_right.eventually (gt_mem_nhds hsl)] with r hr hsr
    rw [zero_add, zero_smul, neg_zero, hφ0, sub_zero, smul_eq_mul] at hsr
    exact (mul_neg_iff.mp hsr).elim (fun h ↦ h.2)
      (fun h ↦ absurd h.1 (not_lt.mpr (inv_pos.mpr hr).le))
  have hball_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), -(r • g) ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r₀ := by
    have hcont : Continuous (fun r : ℝ ↦ -(r • g)) := (continuous_id.smul continuous_const).neg
    exact nhdsWithin_le_nhds (hcont.continuousAt.preimage_mem_nhds
      (by simpa using isOpen_ball.mem_nhds (mem_ball_self hr₀)))
  obtain ⟨r, hr_pos, hr_neg, hr_ball⟩ :=
    (eventually_mem_nhdsWithin.and (hneg_ev.and hball_ev)).exists
  have hx_ne : -(r • g) ≠ 0 := by
    intro hzero
    have hnorm : ‖-(r • g)‖ = 0 := by rw [hzero, norm_zero]
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hr_pos.le] at hnorm
    exact mul_ne_zero hr_pos.ne' hg_pos.ne' hnorm
  have hmem : -(r • g) ∈ Ω ∩ ball 0 r₀ := ⟨⟨trivial, hx_ne⟩, hr_ball⟩
  rw [hΩ_eq] at hmem
  exact lt_asymm hr_neg hmem.2

end Witnesses

end TauCeti.PDE

end
