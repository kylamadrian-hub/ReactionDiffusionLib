/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.ChartPullback.C1Alpha
public import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.InteriorBall
public import PaperLib.Analysis.EllipticPDE.SchauderBoundaryPullback

/-!
# Oblique boundary coefficients in a boundary-flattening chart

Let `ch : C2AlphaChart (Nat.succ_pos m) Ω α` be a standardized `C^{2,α}` boundary chart: `Φ`
maps a neighbourhood `U` of a boundary point onto `ball 0 (2ρ)`, with inverse `Ψ`, and
`x ∈ U` lies in `Ω` iff `0 < Φ(x)₀`. Thus the chart flattens `∂Ω` to the hyperplane `{y₀ = 0}`
(the zeroth coordinate, PaperLib's convention), and `Ω` corresponds to the upper half-space
`HalfSpace m = {y₀ > 0}`.

For the oblique boundary condition `β · Du + γ u = ψ` the transformed coefficients are
`β̃(y) = DΦ(Ψ y) β(Ψ y)` (`pullbackBeta`), and `γ̃ = γ ∘ Ψ`, `ψ̃ = ψ ∘ Ψ` (PaperLib's
`pullbackC`). We prove:

* `c1AlphaBoundOn_pullbackBeta`, `c1AlphaBoundOn_pullbackC`: `C^{1,α}` bounds on
  `ball 0 (2ρ) ∩ HalfSpace m` for `β̃`, `γ̃`, `ψ̃`, linear in the `C^{1,α}` bounds on `Ω` of the
  original coefficients, with factors depending only on the chart constants `M` and `K`;
* `pullbackBeta_apply_zero_eq`: at a flattened boundary point `y` (`y₀ = 0`),
  `β̃(y)₀ = |∇φ(x)| ⟪β(x), ν(x)⟫`, where `x = Ψ y`, `φ = Φ(·)₀`, and `ν` is the inward unit normal
  `TauCeti.PDE.inwardUnitNormal Ω`; moreover `M⁻¹ ≤ |∇φ(x)| ≤ M`;
* `pullbackBeta_apply_zero_le`, `le_abs_pullbackBeta_apply_zero`: obliqueness is preserved
  quantitatively: `⟪β, ν⟫ ≤ -κ` gives `β̃₀ ≤ -κ / M`, and `κ ≤ |⟪β, ν⟫|` gives `κ / M ≤ |β̃₀|`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem

open Set Metric Filter Topology TauCeti.PDE
open scoped NNReal RealInnerProductSpace

variable {m : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}

/-- The oblique vector field pulled back along a boundary chart:
`β̃(y) = DΦ(Ψ y) β(Ψ y)`. -/
@[expose] def pullbackBeta (ch : C2AlphaChart (Nat.succ_pos m) Ω α)
    (β : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (y : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin (m + 1)) :=
  fderiv ℝ ch.Φ (ch.Ψ y) (β (ch.Ψ y))

/-- The chain rule identity `DΦ(Ψ y) ∘ DΨ(y) = id` on `ball 0 (2ρ)`. -/
theorem chart_fderiv_Φ_comp_fderiv_Ψ (ch : C2AlphaChart (Nat.succ_pos m) Ω α)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ ball 0 (2 * ch.ρ)) :
    (fderiv ℝ ch.Φ (ch.Ψ y)).comp (fderiv ℝ ch.Ψ y) = ContinuousLinearMap.id ℝ _ := by
  have hev : id =ᶠ[𝓝 y] ch.Φ ∘ ch.Ψ :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun z hz ↦ (ch.hRight hz).symm
  have hΨ_at : HasFDerivAt ch.Ψ (fderiv ℝ ch.Ψ y) y :=
    ((ch.hΨ_cd.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt two_ne_zero).hasFDerivAt
  have hΦ_at : HasFDerivAt ch.Φ (fderiv ℝ ch.Φ (ch.Ψ y)) (ch.Ψ y) :=
    ((ch.hΦ_cd.contDiffAt (ch.hU.mem_nhds (ch.hΨ_maps hy))).differentiableAt
      two_ne_zero).hasFDerivAt
  exact ((hΦ_at.comp y hΨ_at).congr_of_eventuallyEq hev).unique (hasFDerivAt_id y)

/-- The chain rule identity `DΨ(y) ∘ DΦ(Ψ y) = id` on `ball 0 (2ρ)`. -/
theorem chart_fderiv_Ψ_comp_fderiv_Φ (ch : C2AlphaChart (Nat.succ_pos m) Ω α)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ ball 0 (2 * ch.ρ)) :
    (fderiv ℝ ch.Ψ y).comp (fderiv ℝ ch.Φ (ch.Ψ y)) = ContinuousLinearMap.id ℝ _ := by
  have hxU : ch.Ψ y ∈ ch.U := ch.hΨ_maps hy
  have hev : id =ᶠ[𝓝 (ch.Ψ y)] ch.Ψ ∘ ch.Φ :=
    Filter.eventually_of_mem (ch.hU.mem_nhds hxU) fun z hz ↦ (ch.hLeft hz).symm
  have hΨ_at : HasFDerivAt ch.Ψ (fderiv ℝ ch.Ψ y) (ch.Φ (ch.Ψ y)) := by
    rw [ch.hRight hy]
    exact ((ch.hΨ_cd.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt
      two_ne_zero).hasFDerivAt
  have hΦ_at : HasFDerivAt ch.Φ (fderiv ℝ ch.Φ (ch.Ψ y)) (ch.Ψ y) :=
    ((ch.hΦ_cd.contDiffAt (ch.hU.mem_nhds hxU)).differentiableAt two_ne_zero).hasFDerivAt
  exact ((hΨ_at.comp (ch.Ψ y) hΦ_at).congr_of_eventuallyEq hev).unique
    (hasFDerivAt_id (ch.Ψ y))

/-- In the chart, `Ψ y` lies on `∂Ω` exactly when `y₀ = 0`. -/
theorem chart_Ψ_mem_frontier_iff (hΩ : IsOpen Ω) (ch : C2AlphaChart (Nat.succ_pos m) Ω α)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ ball 0 (2 * ch.ρ)) :
    ch.Ψ y ∈ frontier Ω ↔ y 0 = 0 := by
  rw [hΩ.frontier_eq, Set.mem_sdiff, ch.mem_closure_iff_nonneg hy, ch.mem_Ω_iff_pos hy]
  change 0 ≤ y 0 ∧ ¬0 < y 0 ↔ y 0 = 0
  constructor
  · rintro ⟨h1, h2⟩
    exact le_antisymm (not_lt.1 h2) h1
  · intro h
    exact ⟨h.ge, h.not_gt⟩

/-! ### `C^{1,α}` bounds of the transformed coefficients -/

/-- The derivative `DΦ` of the chart has the `C^{1,α}` bound `M + K` on `U`. -/
theorem c1AlphaBoundOn_fderiv_chart (ch : C2AlphaChart (Nat.succ_pos m) Ω α) :
    C1AlphaBoundOn α (ch.M + ch.K) (fderiv ℝ ch.Φ) ch.U := by
  have hK : (0 : ℝ) ≤ ch.K := ch.K.coe_nonneg
  have hcurry : ∀ x, fderiv ℝ (fderiv ℝ ch.Φ) x =
      TauCeti.continuousMultilinearCurryFin2 ℝ (EuclideanSpace ℝ (Fin (m + 1)))
        (EuclideanSpace ℝ (Fin (m + 1))) (iteratedFDeriv ℝ 2 ch.Φ x) := fun x ↦
    (TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two (𝕜 := ℝ) ch.Φ x).symm
  refine ⟨ch.hΦ_cd.fderiv_of_isOpen ch.hU (by norm_num), fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · exact (ch.hΦ_d1 x hx).trans (le_add_of_nonneg_right hK)
  · rw [norm_fderiv_fderiv_eq_iteratedFDeriv_two]
    exact (ch.hΦ_d2 x hx).trans (le_add_of_nonneg_right hK)
  · have h : HolderOnWith ch.K α (fderiv ℝ (fderiv ℝ ch.Φ)) ch.U := fun x hx y hy ↦ by
      rw [hcurry x, hcurry y, LinearIsometryEquiv.edist_map]
      exact ch.hΦ_hol x hx y hy
    refine h.mono_const ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith [ch.hM])]
    linarith [ch.hM]

private lemma halfBall_props (ch : C2AlphaChart (Nat.succ_pos m) Ω α) :
    IsOpen (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (2 * ch.ρ) ∩ HalfSpace m) ∧
    Convex ℝ (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (2 * ch.ρ) ∩ HalfSpace m) ∧
    ContDiffOn ℝ 2 ch.Ψ (ball 0 (2 * ch.ρ) ∩ HalfSpace m) ∧
    (∀ y ∈ ball 0 (2 * ch.ρ) ∩ HalfSpace m, ‖fderiv ℝ ch.Ψ y‖ ≤ ch.M) ∧
    (∀ y ∈ ball 0 (2 * ch.ρ) ∩ HalfSpace m, ‖iteratedFDeriv ℝ 2 ch.Ψ y‖ ≤ ch.M) ∧
    MapsTo ch.Ψ (ball 0 (2 * ch.ρ) ∩ HalfSpace m) ch.U ∧
    MapsTo ch.Ψ (ball 0 (2 * ch.ρ) ∩ HalfSpace m) Ω :=
  ⟨isOpen_ball.inter (isOpen_sdHalf m), (convex_ball 0 _).inter (convex_sdHalf m),
    ch.hΨ_cd.mono inter_subset_left, fun y hy ↦ ch.hΨ_d1 y hy.1,
    fun y hy ↦ ch.hΨ_d2 y hy.1, fun y hy ↦ ch.hΨ_maps hy.1,
    fun y hy ↦ (ch.mem_Ω_iff_pos hy.1).mpr (by simpa [mem_sdHalf] using hy.2)⟩

/-- **`C^{1,α}` bound of the pulled-back scalar coefficients** `γ̃ = γ ∘ Ψ`, `ψ̃ = ψ ∘ Ψ`: if
`g` has the `C^{1,α}` bound `M₀` on `Ω`, then `pullbackC ch g` has the `C^{1,α}` bound
`4 M² M₀` on `ball 0 (2ρ) ∩ HalfSpace m`, where `M` is the chart constant. -/
theorem c1AlphaBoundOn_pullbackC (hα1 : α ≤ 1) (hΩ : IsOpen Ω)
    (ch : C2AlphaChart (Nat.succ_pos m) Ω α) {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hg : C1AlphaBoundOn α M₀ g Ω) :
    C1AlphaBoundOn α (4 * ch.M ^ 2 * M₀) (pullbackC ch g)
      (ball 0 (2 * ch.ρ) ∩ HalfSpace m) := by
  obtain ⟨hS, hSc, hΨ, hΨ1, hΨ2, -, hΨΩ⟩ := halfBall_props ch
  have h := C1AlphaBoundOn.comp hα1 hM₀ ch.hM hΩ hS hSc hg hΨ hΨΩ hΨ1 hΨ2
  have hfun : pullbackC ch g = g ∘ ch.Ψ := funext fun y ↦ pullbackC_apply ch g y
  rwa [hfun]

/-- **`C^{1,α}` bound of the pulled-back oblique vector** `β̃ = (DΦ β) ∘ Ψ`: if `β` has the
`C^{1,α}` bound `M₀` on `Ω`, then `pullbackBeta ch β` has the `C^{1,α}` bound
`128 M⁴ (M + K) M₀` on `ball 0 (2ρ) ∩ HalfSpace m`, where `M` and `K` are the chart constants
(the bound on the first and second derivatives of `Φ`, `Ψ`, and the Hölder constant of `D²Φ`). -/
theorem c1AlphaBoundOn_pullbackBeta (hα1 : α ≤ 1) (hΩ : IsOpen Ω)
    (ch : C2AlphaChart (Nat.succ_pos m) Ω α) {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    {β : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hβ : C1AlphaBoundOn α M₀ β Ω) :
    C1AlphaBoundOn α (128 * ch.M ^ 4 * (ch.M + ch.K) * M₀) (pullbackBeta ch β)
      (ball 0 (2 * ch.ρ) ∩ HalfSpace m) := by
  obtain ⟨hS, hSc, hΨ, hΨ1, hΨ2, hΨU, hΨΩ⟩ := halfBall_props ch
  have hM0 : 0 ≤ ch.M := by linarith [ch.hM]
  have hMK : 0 ≤ ch.M + ch.K := by linarith [ch.K.coe_nonneg]
  have hG := C1AlphaBoundOn.comp hα1 hMK ch.hM ch.hU hS hSc (c1AlphaBoundOn_fderiv_chart ch)
    hΨ hΨU hΨ1 hΨ2
  have hb := C1AlphaBoundOn.comp hα1 hM₀ ch.hM hΩ hS hSc hβ hΨ hΨΩ hΨ1 hΨ2
  have h := C1AlphaBoundOn.clm_apply hα1 (by positivity) (by positivity) hS hSc hG hb
  have hC : 8 * (4 * ch.M ^ 2 * (ch.M + ch.K)) * (4 * ch.M ^ 2 * M₀) =
      128 * ch.M ^ 4 * (ch.M + ch.K) * M₀ := by ring
  rw [hC] at h
  exact h

/-! ### Obliqueness in the chart -/

private lemma hasFDerivAt_chart_coord (ch : C2AlphaChart (Nat.succ_pos m) Ω α)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ ch.U) :
    HasFDerivAt (fun z ↦ ch.Φ z 0) ((coordZeroL m).comp (fderiv ℝ ch.Φ x)) x := by
  have hΦ := ((ch.hΦ_cd.contDiffAt (ch.hU.mem_nhds hx)).differentiableAt
    two_ne_zero).hasFDerivAt
  have h := (coordZeroL m).hasFDerivAt.comp x hΦ
  simpa [Function.comp_def] using h

private lemma inner_gradient_chart_coord (ch : C2AlphaChart (Nat.succ_pos m) Ω α)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ ch.U) (v : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪gradient (fun z ↦ ch.Φ z 0) x, v⟫ = fderiv ℝ ch.Φ x v 0 := by
  rw [gradient, InnerProductSpace.toDual_symm_apply, (hasFDerivAt_chart_coord ch hx).fderiv]
  simp

/-- Two-sided bound `M⁻¹ ≤ |∇φ(Ψ y)| ≤ M` for the defining function `φ = Φ(·)₀` of the
chart. -/
theorem norm_gradient_chart_coord_bounds (ch : C2AlphaChart (Nat.succ_pos m) Ω α)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ ball 0 (2 * ch.ρ)) :
    ch.M⁻¹ ≤ ‖gradient (fun z ↦ ch.Φ z 0) (ch.Ψ y)‖ ∧
      ‖gradient (fun z ↦ ch.Φ z 0) (ch.Ψ y)‖ ≤ ch.M := by
  have hxU : ch.Ψ y ∈ ch.U := ch.hΨ_maps hy
  have hMpos : 0 < ch.M := by linarith [ch.hM]
  have hnorm : ‖gradient (fun z ↦ ch.Φ z 0) (ch.Ψ y)‖ =
      ‖(coordZeroL m).comp (fderiv ℝ ch.Φ (ch.Ψ y))‖ := by
    rw [gradient, LinearIsometryEquiv.norm_map, (hasFDerivAt_chart_coord ch hxU).fderiv]
  rw [hnorm]
  set e0 : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hval : (coordZeroL m).comp (fderiv ℝ ch.Φ (ch.Ψ y)) (fderiv ℝ ch.Ψ y e0) = 1 := by
    have h := congrArg (fun T ↦ T e0) (chart_fderiv_Φ_comp_fderiv_Ψ ch hy)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
    simp [h, e0]
  constructor
  · have h1 : (1 : ℝ) ≤ ‖(coordZeroL m).comp (fderiv ℝ ch.Φ (ch.Ψ y))‖ * ch.M := by
      calc (1 : ℝ) = ‖(coordZeroL m).comp (fderiv ℝ ch.Φ (ch.Ψ y)) (fderiv ℝ ch.Ψ y e0)‖ := by
            rw [hval, norm_one]
        _ ≤ ‖(coordZeroL m).comp (fderiv ℝ ch.Φ (ch.Ψ y))‖ * ‖fderiv ℝ ch.Ψ y e0‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖(coordZeroL m).comp (fderiv ℝ ch.Φ (ch.Ψ y))‖ * ch.M := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            calc ‖fderiv ℝ ch.Ψ y e0‖ ≤ ‖fderiv ℝ ch.Ψ y‖ * ‖e0‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ ch.M := by rw [he0, mul_one]; exact ch.hΨ_d1 y hy
    rw [inv_le_iff_one_le_mul₀' hMpos, mul_comm]
    exact h1
  · calc ‖(coordZeroL m).comp (fderiv ℝ ch.Φ (ch.Ψ y))‖
        ≤ ‖coordZeroL m‖ * ‖fderiv ℝ ch.Φ (ch.Ψ y)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ch.M := mul_le_mul (norm_coordZeroL_le m) (ch.hΦ_d1 _ hxU) (norm_nonneg _)
          zero_le_one
      _ = ch.M := one_mul _

/-- **Normal component of the pulled-back oblique vector.** At a flattened boundary point `y`
(`y₀ = 0`), with `x = Ψ y ∈ ∂Ω` and `φ = Φ(·)₀`, the normal component of `β̃(y)` is
`|∇φ(x)| ⟪β(x), ν(x)⟫`, where `ν` is the inward unit normal of `Ω`. -/
theorem pullbackBeta_apply_zero_eq (hΩ : IsOpen Ω) (ch : C2AlphaChart (Nat.succ_pos m) Ω α)
    (β : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ ball 0 (2 * ch.ρ)) (hy0 : y 0 = 0) :
    pullbackBeta ch β y 0 = ‖gradient (fun z ↦ ch.Φ z 0) (ch.Ψ y)‖ *
      ⟪β (ch.Ψ y), inwardUnitNormal Ω (ch.Ψ y)⟫ := by
  have hxU : ch.Ψ y ∈ ch.U := ch.hΨ_maps hy
  have hxfr : ch.Ψ y ∈ frontier Ω := (chart_Ψ_mem_frontier_iff hΩ ch hy).2 hy0
  obtain ⟨-, hg, hν⟩ := inwardUnitNormal_eq_of_chart hΩ ch.hU isOpen_ball ch.hΦ_maps
    ch.hΨ_maps ch.hLeft ch.hRight ch.hΦ_cd ch.hΨ_cd ch.hmem hxU hxfr
  rw [show (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = 0 from rfl] at hg hν
  set g := gradient (fun z ↦ ch.Φ z 0) (ch.Ψ y) with hgdef
  have hgν : g = ‖g‖ • inwardUnitNormal Ω (ch.Ψ y) := by
    rw [hν, smul_inv_smul₀ (norm_ne_zero_iff.2 hg)]
  rw [pullbackBeta, ← inner_gradient_chart_coord ch hxU, ← hgdef]
  conv_lhs => rw [hgν]
  rw [real_inner_smul_left, real_inner_comm]

/-- **Obliqueness is preserved (signed form).** If `⟪β(x), ν(x)⟫ ≤ -κ` at `x = Ψ y ∈ ∂Ω`,
`κ ≥ 0`, then `β̃(y)₀ ≤ -κ / M`. -/
theorem pullbackBeta_apply_zero_le (hΩ : IsOpen Ω) (ch : C2AlphaChart (Nat.succ_pos m) Ω α)
    (β : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))) {κ : ℝ}
    (hκ : 0 ≤ κ) {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ ball 0 (2 * ch.ρ))
    (hy0 : y 0 = 0) (hβν : ⟪β (ch.Ψ y), inwardUnitNormal Ω (ch.Ψ y)⟫ ≤ -κ) :
    pullbackBeta ch β y 0 ≤ -(κ / ch.M) := by
  have hMpos : 0 < ch.M := by linarith [ch.hM]
  obtain ⟨hlow, -⟩ := norm_gradient_chart_coord_bounds ch hy
  rw [pullbackBeta_apply_zero_eq hΩ ch β hy hy0]
  calc ‖gradient (fun z ↦ ch.Φ z 0) (ch.Ψ y)‖ * ⟪β (ch.Ψ y), inwardUnitNormal Ω (ch.Ψ y)⟫
      ≤ ‖gradient (fun z ↦ ch.Φ z 0) (ch.Ψ y)‖ * -κ :=
        mul_le_mul_of_nonneg_left hβν (norm_nonneg _)
    _ ≤ ch.M⁻¹ * -κ := mul_le_mul_of_nonpos_right hlow (by linarith)
    _ = -(κ / ch.M) := by ring

/-- **Obliqueness is preserved (absolute form).** If `κ ≤ |⟪β(x), ν(x)⟫|` at `x = Ψ y ∈ ∂Ω`,
then `κ / M ≤ |β̃(y)₀|`. -/
theorem le_abs_pullbackBeta_apply_zero (hΩ : IsOpen Ω)
    (ch : C2AlphaChart (Nat.succ_pos m) Ω α)
    (β : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))) {κ : ℝ}
    (hκ : 0 ≤ κ) {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ ball 0 (2 * ch.ρ))
    (hy0 : y 0 = 0) (hβν : κ ≤ |⟪β (ch.Ψ y), inwardUnitNormal Ω (ch.Ψ y)⟫|) :
    κ / ch.M ≤ |pullbackBeta ch β y 0| := by
  have hMpos : 0 < ch.M := by linarith [ch.hM]
  obtain ⟨hlow, -⟩ := norm_gradient_chart_coord_bounds ch hy
  rw [pullbackBeta_apply_zero_eq hΩ ch β hy hy0, abs_mul, abs_norm, div_eq_mul_inv, mul_comm]
  exact mul_le_mul hlow hβν hκ (norm_nonneg _)

/-- **Uniform obliqueness in the chart.** If `⟪β, ν⟫ ≤ -κ` on `∂Ω ∩ U` with `κ ≥ 0`, then
`β̃₀ ≤ -κ / M` on the flattened boundary `ball 0 (2ρ) ∩ {y₀ = 0}`. -/
theorem pullbackBeta_apply_zero_le_of_forall (hΩ : IsOpen Ω)
    (ch : C2AlphaChart (Nat.succ_pos m) Ω α)
    (β : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))) {κ : ℝ}
    (hκ : 0 ≤ κ) (hβν : ∀ x ∈ frontier Ω ∩ ch.U, ⟪β x, inwardUnitNormal Ω x⟫ ≤ -κ) :
    ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (2 * ch.ρ), y 0 = 0 →
      pullbackBeta ch β y 0 ≤ -(κ / ch.M) := fun _ hy hy0 ↦
  pullbackBeta_apply_zero_le hΩ ch β hκ hy hy0
    (hβν _ ⟨(chart_Ψ_mem_frontier_iff hΩ ch hy).2 hy0, ch.hΨ_maps hy⟩)

/-- Pointwise bound `|β̃(y)| ≤ M |β(Ψ y)|` on `ball 0 (2ρ)`. -/
theorem norm_pullbackBeta_le (ch : C2AlphaChart (Nat.succ_pos m) Ω α)
    (β : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ ball 0 (2 * ch.ρ)) :
    ‖pullbackBeta ch β y‖ ≤ ch.M * ‖β (ch.Ψ y)‖ :=
  ((fderiv ℝ ch.Φ (ch.Ψ y)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (ch.hΦ_d1 _ (ch.hΨ_maps hy)) (norm_nonneg _))

end ReactionDiffusionLib.ObliqueProblem
