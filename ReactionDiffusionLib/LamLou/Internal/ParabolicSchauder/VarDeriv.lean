/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder.VarHolder
public import ReactionDiffusionLib.LamLou.Ch01.IsC21On
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Parabolic Hölder continuity of `u` and `D u` for `u ∈ C^{2,1}` (internal)

For `u ∈ C^{2,1}(V)` and a closed box `B = B̄(x₀, R) × [t₁, t₂] ⊆ V` on which `|D²u| ≤ M₂`,
`|u_t| ≤ M₁`, the spatial derivative `D u(·) v`, `‖v‖ ≤ 1`, is parabolically Lipschitz on the
half box `B̄(x₀, R/2) × [t₁, t₂]` at small distances:
`|D u(x, t) v − D u(x, s) v| ≤ (2 M₁ + 2 M₂) |t − s|^{1/2}` (second-order Taylor expansion in
`x` at scale `|t − s|^{1/2}` and the mean value theorem in `t`), hence parabolically `α`-Hölder
there; `u` itself is parabolically `α`-Hölder on `B`. These are the regularity facts needed for
the source of a localized equation.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder.abs_fderiv_apply_sub_time_le`
* `ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder.parHolderOn_fderiv_apply`
* `ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder.parHolderOn_of_isC21On`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder

open Set Metric ReactionDiffusionLib.ParabolicEmbedding

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

variable {V : Set (EuclideanSpace ℝ (Fin N) × ℝ)} {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

theorem differentiableAt_slice (hu : IsC21On V u) {X : E × ℝ} (hX : X ∈ V) :
    DifferentiableAt ℝ (fun y ↦ u (y, X.2)) X.1 :=
  ((hu.2.1.differentiableOn one_ne_zero).differentiableAt (hu.1.mem_nhds hX)).comp X.1
    (differentiableAt_id.prodMk (differentiableAt_const _))

theorem differentiableAt_time (hu : IsC21On V u) {X : E × ℝ} (hX : X ∈ V) :
    DifferentiableAt ℝ (fun s ↦ u (X.1, s)) X.2 :=
  ((hu.2.1.differentiableOn one_ne_zero).differentiableAt (hu.1.mem_nhds hX)).comp X.2
    ((differentiableAt_const _).prodMk differentiableAt_id)

/-- Mean value theorem for the spatial derivative on a convex set. -/
theorem norm_fderiv_sub_le (hu : IsC21On V u) {s : Set E} {t M₂ : ℝ} (hs : Convex ℝ s)
    (hsV : ∀ y ∈ s, (y, t) ∈ V)
    (hM₂ : ∀ y ∈ s, ‖fderiv ℝ (fderiv ℝ fun z ↦ u (z, t)) y‖ ≤ M₂) {x y : E} (hx : x ∈ s)
    (hy : y ∈ s) :
    ‖fderiv ℝ (fun z ↦ u (z, t)) x - fderiv ℝ (fun z ↦ u (z, t)) y‖ ≤ M₂ * ‖x - y‖ :=
  hs.norm_image_sub_le_of_norm_fderiv_le (fun z hz ↦ hu.2.2.1 (z, t) (hsV z hz)) hM₂ hy hx

/-- Second-order Taylor bound in space. -/
theorem abs_taylor_le (hu : IsC21On V u) {s : Set E} {t M₂ : ℝ} (hs : Convex ℝ s)
    (hsV : ∀ y ∈ s, (y, t) ∈ V)
    (hM₂ : ∀ y ∈ s, ‖fderiv ℝ (fderiv ℝ fun z ↦ u (z, t)) y‖ ≤ M₂) {x h : E} (hx : x ∈ s)
    (hxh : x + h ∈ s) :
    |u (x + h, t) - u (x, t) - fderiv ℝ (fun z ↦ u (z, t)) x h| ≤ M₂ * ‖h‖ * ‖h‖ := by
  set L := fderiv ℝ (fun z ↦ u (z, t)) x
  set s' := s ∩ closedBall x ‖h‖
  have hs' : Convex ℝ s' := hs.inter (convex_closedBall x ‖h‖)
  have hxs' : x ∈ s' := ⟨hx, mem_closedBall_self (norm_nonneg h)⟩
  have hxhs' : x + h ∈ s' := ⟨hxh, by simp [mem_closedBall, dist_eq_norm]⟩
  have hdiff : ∀ z ∈ s', DifferentiableAt ℝ (fun z ↦ u (z, t) - L z) z := fun z hz ↦
    (differentiableAt_slice hu (X := (z, t)) (hsV z hz.1)).sub L.differentiableAt
  have hM₂0 : 0 ≤ M₂ := (ContinuousLinearMap.opNorm_nonneg _).trans (hM₂ x hx)
  have hbound : ∀ z ∈ s', ‖fderiv ℝ (fun z ↦ u (z, t) - L z) z‖ ≤ M₂ * ‖h‖ := by
    intro z hz
    rw [fderiv_fun_sub (differentiableAt_slice hu (X := (z, t)) (hsV z hz.1))
      L.differentiableAt, L.fderiv]
    calc _ ≤ M₂ * ‖z - x‖ := norm_fderiv_sub_le hu hs hsV hM₂ hz.1 hx
      _ ≤ M₂ * ‖h‖ := mul_le_mul_of_nonneg_left (by
          simpa [mem_closedBall, dist_eq_norm] using hz.2) hM₂0
  have hmv := hs'.norm_image_sub_le_of_norm_fderiv_le hdiff hbound hxs' hxhs'
  rw [Real.norm_eq_abs, add_sub_cancel_left] at hmv
  calc |u (x + h, t) - u (x, t) - L h| = |u (x + h, t) - L (x + h) - (u (x, t) - L x)| := by
        rw [map_add]; ring_nf
    _ ≤ M₂ * ‖h‖ * ‖h‖ := hmv

/-- Mean value theorem in time. -/
theorem abs_time_sub_le (hu : IsC21On V u) {y : E} {t₁ t₂ M₁ : ℝ}
    (hV : ∀ r ∈ Icc t₁ t₂, (y, r) ∈ V)
    (hM₁ : ∀ r ∈ Icc t₁ t₂, |deriv (fun s ↦ u (y, s)) r| ≤ M₁) {t s : ℝ} (ht : t ∈ Icc t₁ t₂)
    (hs : s ∈ Icc t₁ t₂) : |u (y, t) - u (y, s)| ≤ M₁ * |t - s| := by
  have h := (convex_Icc t₁ t₂).norm_image_sub_le_of_norm_deriv_le
    (f := fun r ↦ u (y, r)) (C := M₁)
    (fun r hr ↦ differentiableAt_time hu (X := (y, r)) (hV r hr))
    (fun r hr ↦ by simpa using hM₁ r hr) hs ht
  simpa [Real.norm_eq_abs] using h

/-- **Time regularity of the spatial derivative.** On `B = B̄(x₀, R) × [t₁, t₂] ⊆ V` with
`|D²u| ≤ M₂` and `|u_t| ≤ M₁`, for `x ∈ B̄(x₀, R/2)`, `t, s ∈ [t₁, t₂]`,
`|t − s|^{1/2} ≤ R/2` and `‖v‖ ≤ 1`:
`|D u(x, t) v − D u(x, s) v| ≤ (2 M₁ + 2 M₂) |t − s|^{1/2}`. -/
theorem abs_fderiv_apply_sub_time_le (hu : IsC21On V u) {x₀ : E} {R t₁ t₂ M₁ M₂ : ℝ}
    (hB : closedBall x₀ R ×ˢ Icc t₁ t₂ ⊆ V)
    (hM₂ : ∀ X ∈ closedBall x₀ R ×ˢ Icc t₁ t₂,
      ‖fderiv ℝ (fderiv ℝ fun z ↦ u (z, X.2)) X.1‖ ≤ M₂)
    (hM₁ : ∀ X ∈ closedBall x₀ R ×ˢ Icc t₁ t₂, |deriv (fun s ↦ u (X.1, s)) X.2| ≤ M₁)
    {x : E} (hx : x ∈ closedBall x₀ (R / 2)) {t s : ℝ} (ht : t ∈ Icc t₁ t₂)
    (hs : s ∈ Icc t₁ t₂) (hts : Real.sqrt |t - s| ≤ R / 2) {v : E} (hv : ‖v‖ ≤ 1) :
    |fderiv ℝ (fun z ↦ u (z, t)) x v - fderiv ℝ (fun z ↦ u (z, s)) x v| ≤
      (2 * M₁ + 2 * M₂) * Real.sqrt |t - s| := by
  set ρ := Real.sqrt |t - s| with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ2 : ρ ^ 2 = |t - s| := Real.sq_sqrt (abs_nonneg _)
  have hR : 0 ≤ R := by
    have := mem_closedBall.1 hx
    linarith [dist_nonneg (x := x) (y := x₀)]
  have hball : ∀ y ∈ closedBall x₀ R, ∀ r ∈ Icc t₁ t₂, (y, r) ∈ V := fun y hy r hr ↦
    hB ⟨hy, hr⟩
  have hxR : x ∈ closedBall x₀ R :=
    closedBall_subset_closedBall (by linarith) hx
  set h := ρ • v with hh
  have hhn : ‖h‖ ≤ ρ := by
    rw [hh, norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ0]
    exact mul_le_of_le_one_right hρ0 hv
  have hxh : x + h ∈ closedBall x₀ R := by
    rw [mem_closedBall] at hx ⊢
    calc dist (x + h) x₀ ≤ dist (x + h) x + dist x x₀ := dist_triangle _ _ _
      _ = ‖h‖ + dist x x₀ := by rw [dist_eq_norm, add_sub_cancel_left]
      _ ≤ R / 2 + R / 2 := add_le_add (hhn.trans hts) hx
      _ = R := by ring
  have hM₂0 : 0 ≤ M₂ := (ContinuousLinearMap.opNorm_nonneg _).trans (hM₂ (x, t) ⟨hxR, ht⟩)
  have hM₁0 : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ (x, t) ⟨hxR, ht⟩)
  have hT : ∀ r ∈ Icc t₁ t₂,
      |u (x + h, r) - u (x, r) - fderiv ℝ (fun z ↦ u (z, r)) x h| ≤ M₂ * ρ * ρ := by
    intro r hr
    refine (abs_taylor_le hu (convex_closedBall x₀ R) (fun y hy ↦ hball y hy r hr)
      (fun y hy ↦ hM₂ (y, r) ⟨hy, hr⟩) hxR hxh).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hhn hM₂0) hhn (norm_nonneg _)
      (mul_nonneg hM₂0 hρ0)
  have hU : ∀ y ∈ closedBall x₀ R, |u (y, t) - u (y, s)| ≤ M₁ * |t - s| := fun y hy ↦
    abs_time_sub_le hu (fun r hr ↦ hball y hy r hr) (fun r hr ↦ hM₁ (y, r) ⟨hy, hr⟩) ht hs
  have hlin : ∀ r, fderiv ℝ (fun z ↦ u (z, r)) x h = ρ * fderiv ℝ (fun z ↦ u (z, r)) x v :=
    fun r ↦ by rw [hh, map_smul, smul_eq_mul]
  rcases hρ0.eq_or_lt with h0 | h0
  · have hts0 : |t - s| = 0 := by rw [← hρ2, ← h0]; ring
    have : t = s := by linarith [abs_eq_zero.1 hts0]
    subst this
    simp only [sub_self, abs_zero]
    positivity
  have h1 := hT t ht
  have h2 := hT s hs
  have h3 := hU (x + h) hxh
  have h4 := hU x hxR
  rw [hlin] at h1 h2
  rw [← hρ2] at h3 h4
  generalize u (x + h, t) = a₁ at h1 h3
  generalize u (x, t) = a₂ at h1 h4
  generalize u (x + h, s) = a₃ at h2 h3
  generalize u (x, s) = a₄ at h2 h4
  generalize fderiv ℝ (fun z ↦ u (z, t)) x v = p at h1 ⊢
  generalize fderiv ℝ (fun z ↦ u (z, s)) x v = q at h2 ⊢
  obtain ⟨h1a, h1b⟩ := abs_le.1 h1
  obtain ⟨h2a, h2b⟩ := abs_le.1 h2
  obtain ⟨h3a, h3b⟩ := abs_le.1 h3
  obtain ⟨h4a, h4b⟩ := abs_le.1 h4
  have k1 : ρ * (p - q) ≤ ρ * ((2 * M₁ + 2 * M₂) * ρ) := by nlinarith
  have k2 : ρ * (q - p) ≤ ρ * ((2 * M₁ + 2 * M₂) * ρ) := by nlinarith
  have k1' := le_of_mul_le_mul_left k1 h0
  have k2' := le_of_mul_le_mul_left k2 h0
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **`D u(·) v` is parabolically Hölder on the half box.** -/
theorem parHolderOn_fderiv_apply (hu : IsC21On V u) {x₀ : E} {R t₁ t₂ M₁ M₂ MD α : ℝ}
    (hR : 0 < R) (hα : 0 < α) (hα1 : α ≤ 1) (hB : closedBall x₀ R ×ˢ Icc t₁ t₂ ⊆ V)
    (hM₂ : ∀ X ∈ closedBall x₀ R ×ˢ Icc t₁ t₂,
      ‖fderiv ℝ (fderiv ℝ fun z ↦ u (z, X.2)) X.1‖ ≤ M₂)
    (hM₁ : ∀ X ∈ closedBall x₀ R ×ˢ Icc t₁ t₂, |deriv (fun s ↦ u (X.1, s)) X.2| ≤ M₁)
    {v : E} (hv : ‖v‖ ≤ 1)
    (hMD : ∀ X ∈ closedBall x₀ R ×ˢ Icc t₁ t₂, |fderiv ℝ (fun z ↦ u (z, X.2)) X.1 v| ≤ MD) :
    ParHolderOn α (closedBall x₀ (R / 2) ×ˢ Icc t₁ t₂)
      (fun X ↦ fderiv ℝ (fun z ↦ u (z, X.2)) X.1 v) := by
  have hsub : closedBall x₀ (R / 2) ⊆ closedBall x₀ R :=
    closedBall_subset_closedBall (by linarith)
  rcases (closedBall x₀ (R / 2) ×ˢ Icc t₁ t₂).eq_empty_or_nonempty with he | ⟨Z, hZ⟩
  · exact ⟨0, by simp [he]⟩
  have hZB : Z ∈ closedBall x₀ R ×ˢ Icc t₁ t₂ := ⟨hsub hZ.1, hZ.2⟩
  have hM₂0 : 0 ≤ M₂ := (ContinuousLinearMap.opNorm_nonneg _).trans (hM₂ Z hZB)
  have hM₁0 : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ Z hZB)
  refine parHolderOn_of_local (L := 2 * M₁ + 3 * M₂) (B := MD) (ρ := R / 2) hα hα1
    (by positivity) (by positivity) (fun X hX Y hY hXY ↦ ?_) (fun X hX ↦ hMD X ⟨hsub hX.1, hX.2⟩)
  obtain ⟨x, t⟩ := X
  obtain ⟨y, s⟩ := Y
  have hd0 := parabolicDist_nonneg (x, t) (y, s)
  have hxy : ‖x - y‖ ≤ parabolicDist (x, t) (y, s) := by
    exact norm_sub_le_parabolicDist (x, t) (y, s)
  have hts : Real.sqrt |t - s| ≤ parabolicDist (x, t) (y, s) := le_max_right _ _
  have h1 : |fderiv ℝ (fun z ↦ u (z, t)) x v - fderiv ℝ (fun z ↦ u (z, t)) y v| ≤
      M₂ * ‖x - y‖ := by
    rw [← sub_apply, ← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans ?_
    rw [mul_one]
    exact norm_fderiv_sub_le hu (convex_closedBall x₀ R) (fun z hz ↦ hB ⟨hz, hX.2⟩)
      (fun z hz ↦ hM₂ (z, t) ⟨hz, hX.2⟩) (hsub hX.1) (hsub hY.1)
  have h2 := abs_fderiv_apply_sub_time_le hu hB hM₂ hM₁ hY.1 hX.2 hY.2 (hts.trans hXY) hv
  calc |fderiv ℝ (fun z ↦ u (z, t)) x v - fderiv ℝ (fun z ↦ u (z, s)) y v|
      ≤ |fderiv ℝ (fun z ↦ u (z, t)) x v - fderiv ℝ (fun z ↦ u (z, t)) y v| +
        |fderiv ℝ (fun z ↦ u (z, t)) y v - fderiv ℝ (fun z ↦ u (z, s)) y v| :=
        abs_sub_le _ _ _
    _ ≤ M₂ * parabolicDist (x, t) (y, s) +
        (2 * M₁ + 2 * M₂) * parabolicDist (x, t) (y, s) :=
        add_le_add (h1.trans (mul_le_mul_of_nonneg_left hxy hM₂0))
          (h2.trans (mul_le_mul_of_nonneg_left hts (by positivity)))
    _ = (2 * M₁ + 3 * M₂) * parabolicDist (x, t) (y, s) := by ring

/-- **`u` is parabolically Hölder on the box.** -/
theorem parHolderOn_of_isC21On (hu : IsC21On V u) {x₀ : E} {R t₁ t₂ M₀ M₁ MD α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hB : closedBall x₀ R ×ˢ Icc t₁ t₂ ⊆ V)
    (hM₀ : ∀ X ∈ closedBall x₀ R ×ˢ Icc t₁ t₂, |u X| ≤ M₀)
    (hM₁ : ∀ X ∈ closedBall x₀ R ×ˢ Icc t₁ t₂, |deriv (fun s ↦ u (X.1, s)) X.2| ≤ M₁)
    (hMD : ∀ X ∈ closedBall x₀ R ×ˢ Icc t₁ t₂, ‖fderiv ℝ (fun z ↦ u (z, X.2)) X.1‖ ≤ MD) :
    ParHolderOn α (closedBall x₀ R ×ˢ Icc t₁ t₂) u := by
  rcases (closedBall x₀ R ×ˢ Icc t₁ t₂).eq_empty_or_nonempty with he | ⟨Z, hZ⟩
  · exact ⟨0, by simp [he]⟩
  have hM₁0 : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ Z hZ)
  have hMD0 : 0 ≤ MD := (norm_nonneg _).trans (hMD Z hZ)
  refine parHolderOn_of_lip (L := MD + M₁) hα hα1 (by positivity) (fun X hX Y hY ↦ ?_) hM₀
  obtain ⟨x, t⟩ := X
  obtain ⟨y, s⟩ := Y
  have h1 : |u (x, t) - u (y, t)| ≤ MD * ‖x - y‖ := by
    have h := (convex_closedBall x₀ R).norm_image_sub_le_of_norm_fderiv_le
      (f := fun z ↦ u (z, t)) (C := MD)
      (fun z hz ↦ differentiableAt_slice hu (X := (z, t)) (hB ⟨hz, hX.2⟩))
      (fun z hz ↦ hMD (z, t) ⟨hz, hX.2⟩) hY.1 hX.1
    simpa [Real.norm_eq_abs] using h
  have h2 : |u (y, t) - u (y, s)| ≤ M₁ * |t - s| :=
    abs_time_sub_le hu (fun r hr ↦ hB ⟨hY.1, hr⟩) (fun r hr ↦ hM₁ (y, r) ⟨hY.1, hr⟩) hX.2 hY.2
  calc |u (x, t) - u (y, s)| ≤ |u (x, t) - u (y, t)| + |u (y, t) - u (y, s)| :=
        abs_sub_le _ _ _
    _ ≤ MD * ‖x - y‖ + M₁ * |t - s| := add_le_add h1 h2
    _ ≤ (MD + M₁) * (‖(x, t).1 - (y, s).1‖ + |(x, t).2 - (y, s).2|) := by
        simp only
        nlinarith [norm_nonneg (x - y), abs_nonneg (t - s)]

/-- The time slices of a `C^{2,1}` function are `C²` at the points of `V`. -/
theorem contDiffAt_slice_two (hu : IsC21On V u) {X : E × ℝ} (hX : X ∈ V) :
    ContDiffAt ℝ 2 (fun y ↦ u (y, X.2)) X.1 := by
  have hev : ∀ᶠ y in nhds X.1, (y, X.2) ∈ V :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (hu.1.mem_nhds hX)
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
    contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fderiv ℝ fun y ↦ u (y, X.2), ⟨_, hev, fun y hy ↦
    (differentiableAt_slice hu (X := (y, X.2)) hy).hasFDerivAt⟩, ?_⟩
  rw [show ((1 : ℕ) : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
    contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fun y ↦ fderiv ℝ (fderiv ℝ fun z ↦ u (z, X.2)) y, ⟨_, hev, fun y hy ↦
    (hu.2.2.1 (y, X.2) hy).hasFDerivAt⟩, ?_⟩
  rw [Nat.cast_zero, contDiffAt_zero]
  refine ⟨_, hev, fun y hy ↦ ?_⟩
  have hf : ContinuousWithinAt (fun z : E ↦ (z, X.2)) {z | (z, X.2) ∈ V} y :=
    (continuous_id.prodMk continuous_const).continuousWithinAt
  exact ContinuousWithinAt.comp (f := fun z : E ↦ (z, X.2)) (x := y) (hu.2.2.2 (y, X.2) hy) hf
    (fun z hz ↦ hz)

end ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder

end
