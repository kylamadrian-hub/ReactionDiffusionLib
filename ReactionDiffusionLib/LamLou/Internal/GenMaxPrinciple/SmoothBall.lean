/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Interior balls at boundary points of smooth bounded domains

Let `Ω` be a smooth bounded domain (`TauCeti.PDE.IsSmoothBoundedDomain`: open, bounded, with a
local `C^∞` defining function `φ`, `∇φ ≠ 0`, `Ω = {φ < 0}` near every boundary point) and
`z ∈ ∂Ω`, and write `ν` for the inward unit normal `TauCeti.PDE.inwardUnitNormal Ω z`. We show:

* `‖ν‖ = 1` and `B_R(z + R ν) ⊆ Ω` for some `R > 0` (interior sphere condition);
* if `Ω' ⊆ Ω` is open, `z ∈ closure Ω'`, and `∂Ω' ∩ Ω` stays away from `z`, then
  `B_r(z + r ν) ⊆ Ω'` for some `r > 0` (near `z`, the subdomain `Ω'` fills `Ω`).

These are the geometric inputs of the Hopf boundary lemma in the proofs of Lam–Lou, Lemmas 1.3.5
and 1.3.9 and Corollary 1.3.10.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.exists_ball_subset_of_localDefining`
* `ReactionDiffusionLib.LamLou.Internal.exists_localDefining_of_isSmoothBoundedDomain`
* `ReactionDiffusionLib.LamLou.Internal.exists_ball_subset_of_isSmoothBoundedDomain`
* `ReactionDiffusionLib.LamLou.Internal.exists_ball_subset_of_subdomain`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer, 2022, §1.3.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  2nd ed., Springer, §3.2 (interior sphere condition).
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal

open Set Filter Topology Metric TauCeti.PDE
open scoped InnerProductSpace

variable {n : ℕ}

/-- **Interior ball from a local `C²` defining function.** Let `φ` be `C²` on an open set
`U ∋ z` with `Ω ∩ U = {φ > 0} ∩ U`, `∂Ω ∩ U = {φ = 0} ∩ U`, `φ(z) = 0` and `∇φ(z) ≠ 0`. Then the
inward unit normal `ν` at `z` has norm one and `B_R(z + R ν) ⊆ Ω` for some `R > 0`. -/
theorem exists_ball_subset_of_localDefining {Ω U : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {z : EuclideanSpace ℝ (Fin n)} (hU : IsOpen U)
    (hzU : z ∈ U) (hφ2 : ContDiffOn ℝ 2 φ U) (hmem : ∀ x ∈ U, x ∈ Ω ↔ 0 < φ x)
    (hfr : ∀ x ∈ U, x ∈ frontier Ω ↔ φ x = 0) (hφz : φ z = 0) (hg : gradient φ z ≠ 0) :
    inwardUnitNormal Ω z = ‖gradient φ z‖⁻¹ • gradient φ z ∧
      ‖inwardUnitNormal Ω z‖ = 1 ∧ ∃ R > 0, ball (z + R • inwardUnitNormal Ω z) R ⊆ Ω := by
  set g := gradient φ z with hgdef
  have hgpos : 0 < ‖g‖ := norm_pos_iff.2 hg
  obtain ⟨r₁, hr₁, hr₁U⟩ := Metric.isOpen_iff.1 hU z hzU
  -- the inward normal is the normalised gradient
  have hν : inwardUnitNormal Ω z = ‖g‖⁻¹ • g := by
    refine inwardUnitNormal_eq_of_localDefining hr₁ ((hφ2.of_le (by norm_num)).mono hr₁U) hφz hg
      ?_ ?_
    · ext x
      exact ⟨fun ⟨hxΩ, hxb⟩ ↦ ⟨hxb, (hmem x (hr₁U hxb)).1 hxΩ⟩,
        fun ⟨hxb, hpos⟩ ↦ ⟨(hmem x (hr₁U hxb)).2 hpos, hxb⟩⟩
    · ext x
      exact ⟨fun ⟨hxf, hxb⟩ ↦ ⟨hxb, (hfr x (hr₁U hxb)).1 hxf⟩,
        fun ⟨hxb, h0⟩ ↦ ⟨(hfr x (hr₁U hxb)).2 h0, hxb⟩⟩
  have hνnorm : ‖‖g‖⁻¹ • g‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hgpos.ne']
  refine ⟨hν, hν ▸ hνnorm, ?_⟩
  -- second-order Taylor bound on a closed ball around `z`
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
  have htaylor : ∀ x ∈ closedBall z r₂, fderiv ℝ φ z (x - z) - M * ‖x - z‖ ^ 2 ≤ φ x := by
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
    have hGe : G x - G z = φ x - fderiv ℝ φ z (x - z) := by
      simp only [G, map_sub, hφz]; ring
    rw [hGe] at hb
    have := (abs_le.1 (Real.norm_eq_abs _ ▸ hb)).1
    nlinarith
  -- the ball
  set R : ℝ := min (r₂ / 2) (‖g‖ / (2 * M)) with hRdef
  have hRpos : 0 < R := lt_min (by positivity) (by positivity)
  have hRr : R ≤ r₂ / 2 := min_le_left _ _
  have hRg : 2 * R * M ≤ ‖g‖ := by
    have := min_le_right (r₂ / 2) (‖g‖ / (2 * M))
    rw [← hRdef, le_div_iff₀ (by positivity)] at this
    linarith
  refine ⟨R, hRpos, fun x hx ↦ ?_⟩
  set ν : EuclideanSpace ℝ (Fin n) := ‖g‖⁻¹ • g with hνdef
  rw [hν, mem_ball, dist_eq_norm] at hx
  have hx' : ‖(x - z) - R • ν‖ < R := by
    rwa [show x - (z + R • ν) = (x - z) - R • ν by abel] at hx
  have hxz : ‖x - z‖ < 2 * R := by
    have := norm_sub_norm_le (x - z) (R • ν)
    rw [norm_smul, Real.norm_of_nonneg hRpos.le, hνnorm, mul_one] at this
    linarith
  have hxcb : x ∈ closedBall z r₂ := by
    rw [mem_closedBall, dist_eq_norm]; linarith
  have hsq : ‖x - z‖ ^ 2 < 2 * R * ⟪x - z, ν⟫_ℝ := by
    have h := pow_lt_pow_left₀ hx' (norm_nonneg _) two_ne_zero
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hRpos.le,
      hνnorm] at h
    nlinarith
  have hDz : fderiv ℝ φ z (x - z) = ‖g‖ * ⟪x - z, ν⟫_ℝ := by
    rw [hνdef, real_inner_smul_right, real_inner_comm, ← mul_assoc, mul_inv_cancel₀ hgpos.ne',
      one_mul, hgdef, gradient, InnerProductSpace.toDual_symm_apply]
  have hpos : 0 < φ x := by
    have ht := htaylor x hxcb
    rw [hDz] at ht
    nlinarith [mul_lt_mul_of_pos_left hsq hgpos, mul_le_mul_of_nonneg_right hRg
      (sq_nonneg ‖x - z‖)]
  exact (hmem x (hcb hxcb)).2 hpos

/-- The gradient of a real function vanishes exactly where its Fréchet derivative does. -/
theorem gradient_ne_zero_iff {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    gradient φ x ≠ 0 ↔ fderiv ℝ φ x ≠ 0 := by
  rw [gradient, ne_eq, ne_eq, LinearIsometryEquiv.map_eq_zero_iff]

/-- **Local defining function of a smooth bounded domain.** At every `z ∈ ∂Ω` there are an open
`U ∋ z` and a `C^∞` function `ψ` with `Ω ∩ U = {ψ > 0} ∩ U`, `∂Ω ∩ U = {ψ = 0} ∩ U`, and
`∇ψ ≠ 0` on `U` (`ψ = -φ` for the defining function `φ` of `IsSmoothBoundedDomain`, on the part
of its chart where `∇φ ≠ 0`). -/
theorem exists_localDefining_of_isSmoothBoundedDomain {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain Ω) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ frontier Ω) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (ψ : EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen U ∧ z ∈ U ∧ ContDiff ℝ 2 ψ ∧ (∀ x ∈ U, x ∈ Ω ↔ 0 < ψ x) ∧
        (∀ x ∈ U, x ∈ frontier Ω ↔ ψ x = 0) ∧ (∀ x ∈ U, gradient ψ x ≠ 0) := by
  obtain ⟨hΩo, -, hloc⟩ := isSmoothBoundedDomain_iff.1 hΩ
  obtain ⟨V, φ, hV, hzV, hφ, hφz, hgz, hVΩ⟩ := hloc z hz
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hcontD : Continuous (fderiv ℝ φ) := hφ2.continuous_fderiv (by norm_num)
  set ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ -φ x with hψ
  have hfdψ : ∀ x, fderiv ℝ ψ x = -fderiv ℝ φ x := fun x ↦ by
    simp only [hψ, fderiv_fun_neg]
  set U := V ∩ {x | fderiv ℝ φ x ≠ 0} with hUdef
  have hU : IsOpen U := hV.inter (isOpen_ne_fun hcontD continuous_const)
  have hmemV : ∀ x ∈ V, x ∈ Ω ↔ 0 < ψ x := fun x hx ↦ by
    have h := congrArg (x ∈ ·) hVΩ
    simp only [mem_inter_iff, eq_iff_iff, mem_ofPred_eq, hx, true_and] at h
    rw [h, hψ, neg_pos]
  have hψc : Continuous ψ := hφ2.continuous.neg
  refine ⟨U, ψ, hU, ⟨hzV, (gradient_ne_zero_iff).1 hgz⟩, hφ2.neg, fun x hx ↦ hmemV x hx.1,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hΩo.frontier_eq]
    constructor
    · rintro ⟨hcl, hnot⟩
      have hle : ψ x ≤ 0 := not_lt.1 fun h ↦ hnot ((hmemV x hx.1).2 h)
      refine le_antisymm hle (not_lt.1 fun hneg ↦ ?_)
      have hS : IsOpen (V ∩ ψ ⁻¹' Iio 0) := hV.inter (hψc.isOpen_preimage _ isOpen_Iio)
      obtain ⟨y, ⟨hyV, hyneg⟩, hyΩ⟩ := mem_closure_iff.1 hcl _ hS ⟨hx.1, hneg⟩
      have := (hmemV y hyV).1 hyΩ
      simp only [mem_preimage, mem_Iio] at hyneg
      linarith
    · intro h0
      refine ⟨?_, fun hxΩ ↦ by simpa [h0] using (hmemV x hx.1).1 hxΩ⟩
      by_contra hncl
      have hW : (closure Ω)ᶜ ∩ V ∈ 𝓝 x :=
        inter_mem (isClosed_closure.isOpen_compl.mem_nhds hncl) (hV.mem_nhds hx.1)
      have hmax : IsLocalMax ψ x := Filter.mem_of_superset hW fun y ⟨hy1, hy2⟩ ↦ by
        simp only [mem_ofPred_eq, h0]
        exact not_lt.1 fun h ↦ hy1 (subset_closure ((hmemV y hy2).2 h))
      have h1 := hmax.fderiv_eq_zero
      rw [hfdψ, neg_eq_zero] at h1
      exact hx.2 h1
  · rw [gradient_ne_zero_iff, hfdψ, neg_ne_zero]
    exact hx.2

/-- **Interior sphere condition for smooth bounded domains.** For `z ∈ ∂Ω`, the inward unit
normal `ν = inwardUnitNormal Ω z` has norm one and `B_R(z + R ν) ⊆ Ω` for some `R > 0`. -/
theorem exists_ball_subset_of_isSmoothBoundedDomain {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain Ω) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ frontier Ω) :
    ‖inwardUnitNormal Ω z‖ = 1 ∧ ∃ R > 0, ball (z + R • inwardUnitNormal Ω z) R ⊆ Ω := by
  obtain ⟨U, ψ, hU, hzU, hψ, hmem, hfr, hg⟩ := exists_localDefining_of_isSmoothBoundedDomain hΩ hz
  exact (exists_ball_subset_of_localDefining hU hzU hψ.contDiffOn hmem hfr ((hfr z hzU).1 hz)
    (hg z hzU)).2

/-- Interior balls tangent at `z` along a unit vector `ν` are nested. -/
theorem ball_add_smul_subset {z ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) {r R : ℝ}
    (hrR : r ≤ R) : ball (z + r • ν) r ⊆ ball (z + R • ν) R := fun x hx ↦ by
  rw [mem_ball, dist_eq_norm] at hx ⊢
  have : x - (z + R • ν) = (x - (z + r • ν)) - (R - r) • ν := by
    simp only [sub_smul]; abel
  rw [this]
  calc ‖(x - (z + r • ν)) - (R - r) • ν‖ ≤ ‖x - (z + r • ν)‖ + ‖(R - r) • ν‖ := norm_sub_le _ _
    _ < r + (R - r) := by
        rw [norm_smul, hν, mul_one, Real.norm_of_nonneg (by linarith)]
        linarith
    _ = R := by ring

/-- **Near a boundary point away from `∂Ω' ∩ Ω`, a subdomain contains an interior ball.** Let `Ω`
be a smooth bounded domain, `z ∈ ∂Ω`, `Ω' ⊆ Ω` open with `z ∈ closure Ω'`, and suppose some ball
`B_δ(z)` does not meet `∂Ω' ∩ Ω`. Then `B_r(z + r ν) ⊆ Ω'` for some `r > 0`, where `ν` is the
inward unit normal of `Ω` at `z`. -/
theorem exists_ball_subset_of_subdomain {Ω Ω' : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain Ω) (hΩ'o : IsOpen Ω') (hsub : Ω' ⊆ Ω)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ frontier Ω) (hzcl : z ∈ closure Ω') {δ : ℝ}
    (hδpos : 0 < δ) (hδ : ∀ x ∈ ball z δ, x ∈ Ω → x ∉ frontier Ω') :
    ‖inwardUnitNormal Ω z‖ = 1 ∧ ∃ r > 0, ball (z + r • inwardUnitNormal Ω z) r ⊆ Ω' := by
  obtain ⟨U, ψ, hU, hzU, hψ, hmem, hfr, hg⟩ := exists_localDefining_of_isSmoothBoundedDomain hΩ hz
  obtain ⟨hνeq, hν1, R, hR, hRball⟩ := exists_ball_subset_of_localDefining hU hzU hψ.contDiffOn
    hmem hfr ((hfr z hzU).1 hz) (hg z hzU)
  refine ⟨hν1, ?_⟩
  set ν := inwardUnitNormal Ω z with hνdef
  set g := gradient ψ z with hgdef
  have hgpos : 0 < ‖g‖ := norm_pos_iff.2 (hg z hzU)
  -- `x ↦ Dψ(x) ν` is positive near `z`
  have hDz : fderiv ℝ ψ z ν = ‖g‖ := by
    rw [hνeq, map_smul, smul_eq_mul, ← InnerProductSpace.toDual_symm_apply, ← gradient,
      ← hgdef, real_inner_self_eq_norm_sq]
    field_simp
  have hcontD : Continuous fun x ↦ fderiv ℝ ψ x ν :=
    (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hev : ∀ᶠ x in 𝓝 z, 0 < fderiv ℝ ψ x ν ∧ x ∈ U :=
    (hcontD.continuousAt.eventually (lt_mem_nhds (show 0 < fderiv ℝ ψ z ν by
      rw [hDz]; exact hgpos))).and (hU.mem_nhds hzU)
  obtain ⟨ρ₁, hρ₁, hρ₁sub⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set r := min R (min ρ₁ δ / 2) with hrdef
  have hr : 0 < r := lt_min hR (by positivity)
  have hrR : r ≤ R := min_le_left _ _
  have hrρ₁ : 2 * r ≤ ρ₁ := by
    have := min_le_right R (min ρ₁ δ / 2); have := min_le_left ρ₁ δ; linarith
  have hrδ : 2 * r ≤ δ := by
    have := min_le_right R (min ρ₁ δ / 2); have := min_le_right ρ₁ δ; linarith
  refine ⟨r, hr, ?_⟩
  obtain ⟨x, hxΩ', hxb⟩ := Metric.mem_closure_iff.1 hzcl r hr
  have hxz : ‖x - z‖ < r := by rwa [dist_comm, dist_eq_norm] at hxb
  -- the segment from `x` along `ν` stays in `Ω ∩ B_{2r}(z)`
  have hseg_ball : ∀ s ∈ Icc (0 : ℝ) r, x + s • ν ∈ ball z (2 * r) := fun s hs ↦ by
    rw [mem_ball, dist_eq_norm]
    calc ‖x + s • ν - z‖ = ‖(x - z) + s • ν‖ := by congr 1; abel
      _ ≤ ‖x - z‖ + ‖s • ν‖ := norm_add_le _ _
      _ < r + r := by
          rw [norm_smul, hν1, mul_one, Real.norm_of_nonneg hs.1]; linarith [hs.2]
      _ = 2 * r := by ring
  have hball_sub : ball z (2 * r) ⊆ ball z ρ₁ := ball_subset_ball hrρ₁
  set γ : ℝ → ℝ := fun s ↦ ψ (x + s • ν) with hγ
  have hγd : ∀ s, HasDerivAt γ (fderiv ℝ ψ (x + s • ν) ν) s := fun s ↦ by
    have hl : HasDerivAt (fun t : ℝ ↦ x + t • ν) ν s := by
      simpa using ((hasDerivAt_id s).smul_const ν).const_add x
    exact ((hψ.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt s hl
  have hmono : MonotoneOn γ (Icc 0 r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
      (fun s _ ↦ (hγd s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hγd s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [(hγd s).deriv]
    exact (hρ₁sub _ (hball_sub (hseg_ball s (Ioo_subset_Icc_self hs)))).1.le
  have hxΩ : x ∈ Ω := hsub hxΩ'
  have hxU : x ∈ U := (hρ₁sub _ (hball_sub (by simpa using hseg_ball 0 ⟨le_rfl, hr.le⟩))).2
  have hseg_Ω : ∀ s ∈ Icc (0 : ℝ) r, x + s • ν ∈ Ω := fun s hs ↦ by
    have hsU := (hρ₁sub _ (hball_sub (hseg_ball s hs))).2
    refine (hmem _ hsU).2 ?_
    have h0 : 0 < γ 0 := by simpa [hγ] using (hmem x hxU).1 hxΩ
    exact h0.trans_le (hmono ⟨le_rfl, hr.le⟩ hs hs.1)
  -- the small interior ball lies in `Ω ∩ B_{2r}(z)`
  have hsmall : ball (z + r • ν) r ⊆ Ω ∩ ball z (2 * r) := fun y hy ↦ by
    refine ⟨hRball (ball_add_smul_subset hν1 hrR hy), ?_⟩
    rw [mem_ball, dist_eq_norm] at hy ⊢
    calc ‖y - z‖ = ‖(y - (z + r • ν)) + r • ν‖ := by congr 1; abel
      _ ≤ ‖y - (z + r • ν)‖ + ‖r • ν‖ := norm_add_le _ _
      _ < r + r := by rw [norm_smul, hν1, mul_one, Real.norm_of_nonneg hr.le]; linarith
      _ = 2 * r := by ring
  -- the connected set `C` = segment ∪ ball avoids `∂Ω'`
  set C := (fun s : ℝ ↦ x + s • ν) '' Icc 0 r ∪ ball (z + r • ν) r with hC
  have hcont_line : Continuous fun s : ℝ ↦ x + s • ν :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hCconn : IsPreconnected C := by
    refine IsPreconnected.union (x + r • ν) ⟨r, ⟨hr.le, le_rfl⟩, rfl⟩ ?_
      (isPreconnected_Icc.image _ hcont_line.continuousOn) (convex_ball _ _).isPreconnected
    rw [mem_ball, dist_eq_norm, show x + r • ν - (z + r • ν) = x - z by abel]
    exact hxz
  have hCsub : C ⊆ Ω ∩ ball z δ := by
    rintro y (⟨s, hs, rfl⟩ | hy)
    · exact ⟨hseg_Ω s hs, ball_subset_ball hrδ (hseg_ball s hs)⟩
    · exact ⟨(hsmall hy).1, ball_subset_ball hrδ (hsmall hy).2⟩
  have hCuv : C ⊆ Ω' ∪ (closure Ω')ᶜ := fun y hy ↦ by
    by_cases hycl : y ∈ closure Ω'
    · left
      by_contra hyΩ'
      exact hδ y (hCsub hy).2 (hCsub hy).1 (by rw [hΩ'o.frontier_eq]; exact ⟨hycl, hyΩ'⟩)
    · exact Or.inr hycl
  have hCΩ' : C ⊆ Ω' := hCconn.subset_left_of_subset_union hΩ'o isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_right (compl_subset_compl.2 subset_closure)) hCuv
    ⟨x, Or.inl ⟨0, ⟨le_rfl, hr.le⟩, by simp⟩, hxΩ'⟩
  exact fun y hy ↦ hCΩ' (Or.inr hy)

end ReactionDiffusionLib.LamLou.Internal

end
