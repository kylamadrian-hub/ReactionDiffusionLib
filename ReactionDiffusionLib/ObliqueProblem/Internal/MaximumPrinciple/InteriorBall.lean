/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.BoundaryDerivative
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Interior balls at boundary points of `C^{2,α}` domains

Let `Ω` be a `C^{2,α}` domain (`TauCeti.PDE.IsC2AlphaDomain`) and `z ∈ ∂Ω`. Writing `ν` for the
inward unit normal `TauCeti.PDE.inwardUnitNormal Ω z`, we show `‖ν‖ = 1` and that the ball
`B_R(z + R ν)` lies in `Ω` for some `R > 0` (interior sphere condition at `z`, with the ball
centred on the inward normal). Consequently every direction `w` with `⟪w, ν⟫ > 0` points into
`Ω`: `z + t w ∈ Ω` for all small `t > 0`.

The proof uses the boundary-flattening chart `Φ` at `z`: `φ = Φ(·)₀` is a local defining function
of `Ω` with `∇φ(z) ≠ 0`, so `ν = ∇φ(z) / ‖∇φ(z)‖`
(`TauCeti.PDE.inwardUnitNormal_eq_of_localDefining`), and the second-order Taylor bound
`φ(x) ≥ Dφ(z)(x - z) - M ‖x - z‖²` gives the ball.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.inwardUnitNormal_eq_of_chart`.
* `ReactionDiffusionLib.ObliqueProblem.exists_ball_subset_of_isC2AlphaDomain`.
* `ReactionDiffusionLib.ObliqueProblem.exists_add_smul_mem_of_isC2AlphaDomain`.
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem

open Set Filter Topology Metric TauCeti.PDE
open scoped InnerProductSpace NNReal

variable {n : ℕ}

/-- In a boundary-flattening chart `(U, Φ)`, a point of `U` lies on `∂Ω` iff `Φ(x)₀ = 0`. -/
private lemma mem_frontier_iff_of_chart {hn : 0 < n} {Ω U V : Set (EuclideanSpace ℝ (Fin n))}
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hΩ : IsOpen Ω)
    (hU : IsOpen U) (hV : IsOpen V) (hΦUV : MapsTo Φ U V) (hΨVU : MapsTo Ψ V U)
    (hL : LeftInvOn Ψ Φ U) (hR : RightInvOn Ψ Φ V) (hΦc : ContinuousOn Φ U)
    (hΨc : ContinuousOn Ψ V) (hmem : ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, hn⟩)
    {x : EuclideanSpace ℝ (Fin n)} (hxU : x ∈ U) :
    x ∈ frontier Ω ↔ Φ x ⟨0, hn⟩ = 0 := by
  set i0 : Fin n := ⟨0, hn⟩
  let P : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := EuclideanSpace.proj i0
  have hP : ∀ y : EuclideanSpace ℝ (Fin n), P y = y i0 := fun _ ↦ rfl
  have hφc : ContinuousOn (fun y ↦ P (Φ y)) U := P.continuous.comp_continuousOn hΦc
  rw [hΩ.frontier_eq]
  constructor
  · rintro ⟨hcl, hnot⟩
    have hle : Φ x i0 ≤ 0 := not_lt.1 fun h ↦ hnot ((hmem x hxU).2 h)
    refine le_antisymm hle (not_lt.1 fun hneg ↦ ?_)
    have hS : IsOpen (U ∩ (fun y ↦ P (Φ y)) ⁻¹' Iio 0) := hφc.isOpen_inter_preimage hU isOpen_Iio
    obtain ⟨y, ⟨hyU, hyneg⟩, hyΩ⟩ :=
      mem_closure_iff.1 hcl _ hS ⟨hxU, by simpa [hP] using hneg⟩
    have := (hmem y hyU).1 hyΩ
    simp only [mem_preimage, mem_Iio, hP] at hyneg
    linarith
  · intro h0
    refine ⟨?_, fun hx ↦ by simpa [h0] using (hmem x hxU).1 hx⟩
    set e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i0 1
    have hxV : Φ x ∈ V := hΦUV hxU
    have hline : Continuous fun s : ℝ ↦ Φ x + s • e0 :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hV' : ∀ᶠ s in 𝓝 (0 : ℝ), Φ x + s • e0 ∈ V :=
      hline.continuousAt.preimage_mem_nhds (by simpa using hV.mem_nhds hxV)
    have htend : Tendsto (fun s : ℝ ↦ Ψ (Φ x + s • e0)) (𝓝[>] 0) (𝓝 x) := by
      have h1 : Tendsto (fun s : ℝ ↦ Φ x + s • e0) (𝓝 0) (𝓝 (Φ x)) := by
        simpa using hline.tendsto 0
      have h2 := ((hΨc.continuousAt (hV.mem_nhds hxV)).tendsto.comp h1).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rw [hL hxU] at h2
      exact h2
    refine mem_closure_of_tendsto htend ?_
    filter_upwards [nhdsWithin_le_nhds hV', self_mem_nhdsWithin] with s hsV hs
    have hΨU : Ψ (Φ x + s • e0) ∈ U := hΨVU hsV
    refine (hmem _ hΨU).2 ?_
    have hcoord : (Φ x + s • e0) i0 = s := by simp [e0, h0]
    rw [hR hsV, hcoord]
    exact hs

/-- In a `C¹` boundary-flattening chart, the gradient of `Φ(·)₀` does not vanish. -/
private lemma gradient_ne_zero_of_chart {hn : 0 < n} {U V : Set (EuclideanSpace ℝ (Fin n))}
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hU : IsOpen U) (hV : IsOpen V) (hΦUV : MapsTo Φ U V)
    (hL : LeftInvOn Ψ Φ U) (hR : RightInvOn Ψ Φ V) (hΦ : ContDiffOn ℝ 1 Φ U)
    (hΨ : ContDiffOn ℝ 1 Ψ V) {z : EuclideanSpace ℝ (Fin n)} (hzU : z ∈ U) :
    gradient (fun y ↦ Φ y ⟨0, hn⟩) z ≠ 0 := by
  set i0 : Fin n := ⟨0, hn⟩
  let P : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := EuclideanSpace.proj i0
  have hΦd := ((hΦ.contDiffAt (hU.mem_nhds hzU)).differentiableAt one_ne_zero).hasFDerivAt
  have hΨd := ((hΨ.contDiffAt (hV.mem_nhds (hΦUV hzU))).differentiableAt
    one_ne_zero).hasFDerivAt
  have hΦ' : HasFDerivAt Φ (fderiv ℝ Φ (Ψ (Φ z))) (Ψ (Φ z)) := by rwa [hL hzU]
  have hcomp : (fderiv ℝ Φ z).comp (fderiv ℝ Ψ (Φ z)) = ContinuousLinearMap.id ℝ _ := by
    have h := ((hΦ'.comp (Φ z) hΨd).congr_of_eventuallyEq
      (Eventually.mono (hV.mem_nhds (hΦUV hzU)) fun y hy ↦ (hR hy).symm)).unique
      (hasFDerivAt_id (Φ z))
    rwa [hL hzU] at h
  have hφd : HasFDerivAt (fun y ↦ Φ y i0) (P.comp (fderiv ℝ Φ z)) z :=
    P.hasFDerivAt.comp z hΦd
  intro hg
  set e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i0 1
  have h1 : fderiv ℝ (fun y ↦ Φ y i0) z (fderiv ℝ Ψ (Φ z) e0) = 1 := by
    rw [hφd.fderiv, ContinuousLinearMap.comp_apply]
    have hv : fderiv ℝ Φ z (fderiv ℝ Ψ (Φ z) e0) = e0 := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T ↦ T e0) hcomp
    rw [hv]
    simp [P, e0]
  have h2 : fderiv ℝ (fun y ↦ Φ y i0) z (fderiv ℝ Ψ (Φ z) e0) = 0 := by
    rw [← InnerProductSpace.toDual_symm_apply]
    change ⟪gradient (fun y ↦ Φ y i0) z, _⟫_ℝ = 0
    rw [hg, inner_zero_left]
  rw [h1] at h2
  exact one_ne_zero h2

/-- In a `C²` boundary-flattening chart `(U, Φ)` of `Ω`, at a point `x ∈ U ∩ ∂Ω` the function
`φ = Φ(·)₀` vanishes, its gradient does not, and the inward unit normal is `∇φ(x) / ‖∇φ(x)‖`. -/
theorem inwardUnitNormal_eq_of_chart {hn : 0 < n} {Ω U V : Set (EuclideanSpace ℝ (Fin n))}
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hΩ : IsOpen Ω)
    (hU : IsOpen U) (hV : IsOpen V) (hΦUV : MapsTo Φ U V) (hΨVU : MapsTo Ψ V U)
    (hL : LeftInvOn Ψ Φ U) (hR : RightInvOn Ψ Φ V) (hΦ : ContDiffOn ℝ 2 Φ U)
    (hΨ : ContDiffOn ℝ 2 Ψ V) (hmem : ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, hn⟩)
    {x : EuclideanSpace ℝ (Fin n)} (hxU : x ∈ U) (hx : x ∈ frontier Ω) :
    Φ x ⟨0, hn⟩ = 0 ∧ gradient (fun y ↦ Φ y ⟨0, hn⟩) x ≠ 0 ∧
      inwardUnitNormal Ω x = ‖gradient (fun y ↦ Φ y ⟨0, hn⟩) x‖⁻¹ •
        gradient (fun y ↦ Φ y ⟨0, hn⟩) x := by
  set i0 : Fin n := ⟨0, hn⟩
  set φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ Φ y i0 with hφdef
  let P : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := EuclideanSpace.proj i0
  have hφ2 : ContDiffOn ℝ 2 φ U := P.contDiff.comp_contDiffOn hΦ
  have hfr : ∀ y ∈ U, y ∈ frontier Ω ↔ φ y = 0 := fun y hy ↦
    mem_frontier_iff_of_chart hΩ hU hV hΦUV hΨVU hL hR hΦ.continuousOn hΨ.continuousOn hmem hy
  have hφx : φ x = 0 := (hfr x hxU).1 hx
  have hg : gradient φ x ≠ 0 :=
    gradient_ne_zero_of_chart hU hV hΦUV hL hR (hΦ.of_le (by norm_num))
      (hΨ.of_le (by norm_num)) hxU
  obtain ⟨r₁, hr₁, hr₁U⟩ := Metric.isOpen_iff.1 hU x hxU
  refine ⟨hφx, hg, inwardUnitNormal_eq_of_localDefining hr₁
    ((hφ2.of_le (by norm_num)).mono hr₁U) hφx hg ?_ ?_⟩
  · ext y
    exact ⟨fun ⟨hyΩ, hyb⟩ ↦ ⟨hyb, (hmem y (hr₁U hyb)).1 hyΩ⟩,
      fun ⟨hyb, hpos⟩ ↦ ⟨(hmem y (hr₁U hyb)).2 hpos, hyb⟩⟩
  · ext y
    exact ⟨fun ⟨hyf, hyb⟩ ↦ ⟨hyb, (hfr y (hr₁U hyb)).1 hyf⟩,
      fun ⟨hyb, h0⟩ ↦ ⟨(hfr y (hr₁U hyb)).2 h0, hyb⟩⟩

/-- **Interior ball at a boundary point of a `C^{2,α}` domain.** For `z ∈ ∂Ω`, the inward unit
normal `ν = inwardUnitNormal Ω z` has norm one and `B_R(z + R ν) ⊆ Ω` for some `R > 0`. -/
theorem exists_ball_subset_of_isC2AlphaDomain {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {α : ℝ≥0} (hΩ : IsC2AlphaDomain hn Ω α) {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ frontier Ω) :
    ‖inwardUnitNormal Ω z‖ = 1 ∧ ∃ R > 0, ball (z + R • inwardUnitNormal Ω z) R ⊆ Ω := by
  obtain ⟨U, V, Φ, Ψ, _, hU, hV, hzU, hΦUV, hΨVU, hL, hR, hΦ, hΨ, _, _, hmem⟩ :=
    ((isC2AlphaDomain_iff hn Ω α).1 hΩ).2.2.2 z hz
  set i0 : Fin n := ⟨0, hn⟩
  set φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ Φ y i0 with hφdef
  let P : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := EuclideanSpace.proj i0
  have hφP : φ = fun y ↦ P (Φ y) := rfl
  have hφ2 : ContDiffOn ℝ 2 φ U := by
    rw [hφP]; exact P.contDiff.comp_contDiffOn hΦ
  have hfr : ∀ x ∈ U, x ∈ frontier Ω ↔ φ x = 0 := fun x hx ↦
    mem_frontier_iff_of_chart hΩ.isOpen hU hV hΦUV hΨVU hL hR hΦ.continuousOn hΨ.continuousOn
      hmem hx
  have hφz : φ z = 0 := (hfr z hzU).1 hz
  have hg : gradient φ z ≠ 0 :=
    gradient_ne_zero_of_chart hU hV hΦUV hL hR (hΦ.of_le (by norm_num))
      (hΨ.of_le (by norm_num)) hzU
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
  refine ⟨hν ▸ hνnorm, ?_⟩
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
  have hx' : ‖(x - z) - R • ν‖ < R := by rwa [show x - (z + R • ν) = (x - z) - R • ν by abel] at hx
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

/-- On a `C^{2,α}` domain, every direction `w` with `⟪w, ν⟫ > 0` (`ν` the inward unit normal at
`z ∈ ∂Ω`) points into `Ω`: `z + t w ∈ Ω` for all small `t > 0`. -/
theorem exists_add_smul_mem_of_isC2AlphaDomain {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {α : ℝ≥0} (hΩ : IsC2AlphaDomain hn Ω α)
    {z w : EuclideanSpace ℝ (Fin n)} (hz : z ∈ frontier Ω)
    (hw : 0 < ⟪w, inwardUnitNormal Ω z⟫_ℝ) : ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε, z + t • w ∈ Ω := by
  obtain ⟨hν, R, hR, hball⟩ := exists_ball_subset_of_isC2AlphaDomain hΩ hz
  obtain ⟨ε, hε, h⟩ := exists_add_smul_mem_ball (y := z + R • inwardUnitNormal Ω z) (z := z)
    (w := w) (R := R) (by simp [norm_smul, hν, abs_of_pos hR])
    (by rw [add_sub_cancel_left, real_inner_smul_right]; positivity)
  exact ⟨ε, hε, fun t ht ↦ hball (h t ht)⟩

end ReactionDiffusionLib.ObliqueProblem
