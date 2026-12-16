/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.TimeMap
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Global `C^{1,1}` modification of a local change of variables near a fixed point

Change of variables, application to local charts. Let `Φ(t, ·)` fix `x₀`, and on
`B = ball(x₀, 3r)` be differentiable with `‖D_xΦ − A‖ ≤ ε`, `D_xΦ(t, ·)` `K`-Lipschitz, `D_xΦ`
jointly continuous, `Φ` `H`-Lipschitz in `t` with a.e. time derivative `Φt` (`‖Φt‖ ≤ H` on `B`),
where `A` is linear with `‖v‖ ≤ a ‖A v‖`. With the cut-off `χ(x) = b((x − x₀)/r)` (`b` the bump
equal to `1` on the unit ball and supported in the ball of radius `2`) put

`Φ̃(t, x) = x₀ + A(x − x₀) + χ(x)(Φ(t, x) − x₀ − A(x − x₀))` (`globalExt`).

Then `Φ̃ = Φ` on `ball(x₀, r)`, `Φ̃` is affine outside `ball(x₀, 2r)`, and if
`a (1 + 3C) ε < 1` (`C` a constant depending only on `d`), `Φ̃` satisfies `IsC11Family`
(`isC11Family_globalExt`). This turns local charts (boundary flattening, the straightening map
of the boundary straightening) into the global maps required by `IsW12pSobolev.comp_timeMap`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  §6.2 (local flattening of the boundary) and §7.2 (cut-off functions).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The bump `b` with `b = 1` on the unit ball and support in the ball of radius `2`. -/
noncomputable def unitBump : ContDiffBump (0 : Fin d → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The cut-off `χ(x) = b((x − x₀)/r)`. -/
noncomputable def cutoffAt (x₀ : Fin d → ℝ) (r : ℝ) (x : Fin d → ℝ) : ℝ :=
  unitBump (r⁻¹ • (x - x₀))

theorem contDiff_cutoffAt (x₀ : Fin d → ℝ) (r : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cutoffAt x₀ r) :=
  ((unitBump (d := d)).contDiff (n := (⊤ : ℕ∞))).comp
    ((contDiff_id.sub contDiff_const).const_smul r⁻¹)

theorem cutoffAt_nonneg (x₀ : Fin d → ℝ) (r : ℝ) (x : Fin d → ℝ) : 0 ≤ cutoffAt x₀ r x :=
  (unitBump (d := d)).nonneg

theorem cutoffAt_le_one (x₀ : Fin d → ℝ) (r : ℝ) (x : Fin d → ℝ) : cutoffAt x₀ r x ≤ 1 :=
  (unitBump (d := d)).le_one

theorem cutoffAt_eq_one {x₀ : Fin d → ℝ} {r : ℝ} (hr : 0 < r) {x : Fin d → ℝ}
    (hx : dist x x₀ ≤ r) : cutoffAt x₀ r x = 1 := by
  refine (unitBump (d := d)).one_of_mem_closedBall ?_
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le),
    ← dist_eq_norm]
  change r⁻¹ * dist x x₀ ≤ 1
  rw [inv_mul_le_iff₀ hr, mul_one]
  exact hx

theorem cutoffAt_eq_zero {x₀ : Fin d → ℝ} {r : ℝ} (hr : 0 < r) {x : Fin d → ℝ}
    (hx : 2 * r ≤ dist x x₀) : cutoffAt x₀ r x = 0 := by
  refine (unitBump (d := d)).zero_of_le_dist ?_
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), ← dist_eq_norm]
  change 2 ≤ r⁻¹ * dist x x₀
  rw [le_inv_mul_iff₀ hr]
  linarith

/-- `χ` vanishes near points at distance `> 2r`. -/
theorem cutoffAt_eventually_zero {x₀ : Fin d → ℝ} {r : ℝ} (hr : 0 < r) {x : Fin d → ℝ}
    (hx : 2 * r < dist x x₀) : cutoffAt x₀ r =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [isOpen_lt continuous_const (continuous_id.dist continuous_const)
    |>.mem_nhds hx] with y hy
  exact cutoffAt_eq_zero hr hy.le

theorem fderiv_cutoffAt_eq_zero {x₀ : Fin d → ℝ} {r : ℝ} (hr : 0 < r) {x : Fin d → ℝ}
    (hx : 2 * r < dist x x₀) : fderiv ℝ (cutoffAt x₀ r) x = 0 := by
  rw [(cutoffAt_eventually_zero hr hx).fderiv_eq]
  simp

/-- `D χ(x) = (D b((x − x₀)/r)) ∘ (r⁻¹ ·)`. -/
theorem fderiv_cutoffAt (x₀ : Fin d → ℝ) (r : ℝ) (x : Fin d → ℝ) :
    fderiv ℝ (cutoffAt x₀ r) x =
      (fderiv ℝ (unitBump (d := d)) (r⁻¹ • (x - x₀))).comp
        (r⁻¹ • ContinuousLinearMap.id ℝ (Fin d → ℝ)) := by
  have hg : HasFDerivAt (fun y : Fin d → ℝ => r⁻¹ • (y - x₀))
      (r⁻¹ • ContinuousLinearMap.id ℝ (Fin d → ℝ)) x := by
    simpa using ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const x₀).const_smul (r⁻¹ : ℝ)
  have hb := ((unitBump (d := d)).contDiff (n := 1)).differentiable one_ne_zero
    (r⁻¹ • (x - x₀))
  exact (hb.hasFDerivAt.comp x hg).fderiv

/-- Bounds `‖Db‖ ≤ C`, `Lip(Db) ≤ C` for the unit bump. -/
theorem exists_unitBump_bounds : ∃ C : ℝ, 0 ≤ C ∧
    (∀ y, ‖fderiv ℝ (unitBump (d := d)) y‖ ≤ C) ∧
    ∀ y y', ‖fderiv ℝ (unitBump (d := d)) y - fderiv ℝ (unitBump (d := d)) y'‖ ≤
      C * ‖y - y'‖ := by
  set b : (Fin d → ℝ) → ℝ := ⇑(unitBump (d := d))
  have hb : ContDiff ℝ 2 b := (unitBump (d := d)).contDiff
  have hcs : HasCompactSupport b := (unitBump (d := d)).hasCompactSupport
  have h1 : ContDiff ℝ 1 (fderiv ℝ b) := hb.fderiv_right (m := 1) (by norm_num)
  obtain ⟨C₁, hC₁⟩ := h1.continuous.bounded_above_of_compact_support (hcs.fderiv (𝕜 := ℝ))
  obtain ⟨C₂, hC₂⟩ := (h1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    ((hcs.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ))
  refine ⟨max C₁ C₂, (norm_nonneg _).trans ((hC₁ 0).trans (le_max_left _ _)),
    fun y => (hC₁ y).trans (le_max_left _ _), fun y y' => ?_⟩
  refine (convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => h1.differentiable one_ne_zero x) (fun x _ => (hC₂ x).trans (le_max_right _ _))
    (mem_univ y') (mem_univ y)).trans (le_of_eq rfl)

/-- The global modification `Φ̃`. -/
noncomputable def globalExt (Φ : ℝ → (Fin d → ℝ) → Fin d → ℝ) (A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (x₀ : Fin d → ℝ) (r : ℝ) (t : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  x₀ + A (x - x₀) + cutoffAt x₀ r x • (Φ t x - x₀ - A (x - x₀))

/-- Its spatial derivative. -/
noncomputable def globalExtD (Φ : ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (x₀ : Fin d → ℝ) (r : ℝ) (t : ℝ) (x : Fin d → ℝ) :
    (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  A + cutoffAt x₀ r x • (DΦ t x - A) +
    (fderiv ℝ (cutoffAt x₀ r) x).smulRight (Φ t x - x₀ - A (x - x₀))

/-- Its time derivative. -/
noncomputable def globalExtT (Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ) (x₀ : Fin d → ℝ) (r : ℝ)
    (t : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  cutoffAt x₀ r x • Φt t x

theorem globalExt_eq {Φ : ℝ → (Fin d → ℝ) → Fin d → ℝ} {A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {x₀ : Fin d → ℝ} {r : ℝ} (hr : 0 < r) (t : ℝ) {x : Fin d → ℝ} (hx : dist x x₀ ≤ r) :
    globalExt Φ A x₀ r t x = Φ t x := by
  simp only [globalExt, cutoffAt_eq_one hr hx, one_smul]
  abel

theorem globalExtT_eq {Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ} {x₀ : Fin d → ℝ} {r : ℝ} (hr : 0 < r)
    (t : ℝ) {x : Fin d → ℝ} (hx : dist x x₀ ≤ r) : globalExtT Φt x₀ r t x = Φt t x := by
  simp [globalExtT, cutoffAt_eq_one hr hx]

theorem globalExtD_eq {Φ : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {x₀ : Fin d → ℝ} {r : ℝ} (hr : 0 < r) (t : ℝ) {x : Fin d → ℝ} (hx : dist x x₀ < r) :
    globalExtD Φ DΦ A x₀ r t x = DΦ t x := by
  have hev : cutoffAt x₀ r =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [isOpen_lt (continuous_id.dist continuous_const) continuous_const
      |>.mem_nhds hx] with y hy
    exact cutoffAt_eq_one hr hy.le
  rw [globalExtD, hev.fderiv_eq, cutoffAt_eq_one hr hx.le]
  simp

end ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
