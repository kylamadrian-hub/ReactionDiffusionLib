/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.GlobalExtension

/-!
# The global modification is a `C^{1,1}` family

Change of variables, application to local charts: `isC11Family_globalExt` (see `GlobalExtension`).
With `C` the bound of the unit bump (`exists_unitBump_bounds`), `ε' = (1 + 3C)ε`:
`D_xΦ̃ = A + E`, `‖E‖ ≤ ε'`, `E` Lipschitz with constant `K + 5Cε/r + ε'/r`; `Φ̃(t, ·)` is
antilipschitz with constant `a / (1 − aε')` when `aε' < 1`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  §6.2.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

variable {d : ℕ}

section Cutoff

variable {C : ℝ} (hC0 : 0 ≤ C) (hC1 : ∀ y, ‖fderiv ℝ (unitBump (d := d)) y‖ ≤ C)
  (hC2 : ∀ y y', ‖fderiv ℝ (unitBump (d := d)) y - fderiv ℝ (unitBump (d := d)) y'‖ ≤
    C * ‖y - y'‖)
  {x₀ : Fin d → ℝ} {r : ℝ} (hr : 0 < r)
include hC0 hr

omit hC0 in
theorem norm_smul_id_le : ‖(r⁻¹ • ContinuousLinearMap.id ℝ (Fin d → ℝ))‖ ≤ r⁻¹ := by
  refine (norm_smul_le _ _).trans ?_
  rw [Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
  exact mul_le_of_le_one_right (inv_nonneg.2 hr.le) ContinuousLinearMap.norm_id_le

include hC1 in
theorem norm_fderiv_cutoffAt_le (x : Fin d → ℝ) :
    ‖fderiv ℝ (cutoffAt x₀ r) x‖ ≤ C * r⁻¹ := by
  rw [fderiv_cutoffAt]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hC1 _) (norm_smul_id_le hr) (norm_nonneg _) hC0)

include hC2 in
theorem norm_fderiv_cutoffAt_sub_le (x y : Fin d → ℝ) :
    ‖fderiv ℝ (cutoffAt x₀ r) x - fderiv ℝ (cutoffAt x₀ r) y‖ ≤ C * r⁻¹ * r⁻¹ * ‖x - y‖ := by
  rw [fderiv_cutoffAt, fderiv_cutoffAt, ← ContinuousLinearMap.sub_comp]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul (hC2 _ _) (norm_smul_id_le hr) (norm_nonneg _)
    (mul_nonneg hC0 (norm_nonneg _))).trans (le_of_eq ?_)
  rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
  ring

include hC1 in
theorem abs_cutoffAt_sub_le (x y : Fin d → ℝ) :
    |cutoffAt x₀ r x - cutoffAt x₀ r y| ≤ C * r⁻¹ * ‖x - y‖ := by
  rw [← Real.norm_eq_abs]
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => ((contDiff_cutoffAt x₀ r).differentiable (by simp)) z)
    (fun z _ => norm_fderiv_cutoffAt_le hC0 hC1 hr z) (mem_univ y) (mem_univ x)

end Cutoff

/-- **The global modification is a `C^{1,1}` family.** -/
theorem isC11Family_globalExt {C : ℝ} (hC0 : 0 ≤ C)
    (hC1 : ∀ y, ‖fderiv ℝ (unitBump (d := d)) y‖ ≤ C)
    (hC2 : ∀ y y', ‖fderiv ℝ (unitBump (d := d)) y - fderiv ℝ (unitBump (d := d)) y'‖ ≤
      C * ‖y - y'‖)
    {x₀ : Fin d → ℝ} {r : ℝ} (hr : 0 < r) {Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {a ε K H : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (hK : 0 ≤ K) (hH : 0 ≤ H) (hA : ∀ v, ‖v‖ ≤ a * ‖A v‖)
    (h1 : ∀ t, ∀ x ∈ ball x₀ (3 * r), HasFDerivAt (Φ t) (DΦ t x) x)
    (h2 : ∀ t, ∀ x ∈ ball x₀ (3 * r), ‖DΦ t x - A‖ ≤ ε)
    (h3 : ∀ t, ∀ x ∈ ball x₀ (3 * r), ∀ y ∈ ball x₀ (3 * r), ‖DΦ t x - DΦ t y‖ ≤ K * ‖x - y‖)
    (h4 : ContinuousOn (fun z : ℝ × (Fin d → ℝ) => DΦ z.1 z.2) {z | z.2 ∈ ball x₀ (3 * r)})
    (h5 : ∀ t, Φ t x₀ = x₀)
    (h6 : ∀ t t', ∀ x ∈ ball x₀ (3 * r), ‖Φ t x - Φ t' x‖ ≤ H * |t - t'|)
    (h7 : ∀ᵐ z : ℝ × (Fin d → ℝ), z.2 ∈ ball x₀ (3 * r) →
      HasDerivAt (fun s => Φ s z.2) (Φt z.1 z.2) z.1)
    (h8 : Measurable fun z : ℝ × (Fin d → ℝ) => Φt z.1 z.2)
    (h9 : ∀ t, ∀ x ∈ ball x₀ (3 * r), ‖Φt t x‖ ≤ H)
    (hsmall : a * ((1 + 3 * C) * ε) < 1) :
    IsC11Family (globalExt Φ A x₀ r) (globalExtD Φ DΦ A x₀ r) (globalExtT Φt x₀ r)
      (K + 5 * C * ε * r⁻¹ + (1 + 3 * C) * ε * r⁻¹).toNNReal
      (a / (1 - a * ((1 + 3 * C) * ε))).toNNReal (‖A‖ + (1 + 3 * C) * ε) H := by
  set B := ball x₀ (3 * r) with hB_def
  set ε' := (1 + 3 * C) * ε with hε'_def
  set χ := cutoffAt x₀ r
  have hε'0 : 0 ≤ ε' := mul_nonneg (by linarith) hε
  have hri : 0 < r⁻¹ := inv_pos.2 hr
  have hχd : Differentiable ℝ χ := (contDiff_cutoffAt x₀ r).differentiable (by simp)
  have hχc : Continuous χ := hχd.continuous
  have hDχc : Continuous (fderiv ℝ χ) := (contDiff_cutoffAt x₀ r).continuous_fderiv (by simp)
  have hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x => ⟨cutoffAt_nonneg _ _ _, cutoffAt_le_one _ _ _⟩
  have hDχ : ∀ x, ‖fderiv ℝ χ x‖ ≤ C * r⁻¹ := norm_fderiv_cutoffAt_le hC0 hC1 hr
  have hfar : ∀ x, x ∉ B → 2 * r < dist x x₀ := fun x hx => by
    rw [hB_def, mem_ball, not_lt] at hx; linarith
  have hχ0 : ∀ x, 2 * r < dist x x₀ → χ x = 0 := fun x hx => cutoffAt_eq_zero hr hx.le
  have hDχ0 : ∀ x, 2 * r < dist x x₀ → fderiv ℝ χ x = 0 := fun x hx =>
    fderiv_cutoffAt_eq_zero hr hx
  -- the remainder `R = Φ − x₀ − A(· − x₀)`
  set R : ℝ → (Fin d → ℝ) → Fin d → ℝ := fun t x => Φ t x - x₀ - A (x - x₀) with hR_def
  have hRd : ∀ t, ∀ x ∈ B, HasFDerivAt (R t) (DΦ t x - A) x := fun t x hx => by
    have hAx : HasFDerivAt (fun y => A (y - x₀)) A x := by
      simpa using (A.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀))
    exact ((h1 t x hx).sub_const x₀).sub hAx
  have hRlip : ∀ t, ∀ x ∈ B, ∀ y ∈ B, ‖R t x - R t y‖ ≤ ε * ‖x - y‖ := fun t x hx y hy =>
    (convex_ball x₀ (3 * r)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (hRd t z hz).hasFDerivWithinAt) (fun z hz => h2 t z hz) hy hx
  have hx₀B : x₀ ∈ B := mem_ball_self (by linarith)
  have hRb : ∀ t, ∀ x ∈ B, ‖R t x‖ ≤ 3 * r * ε := fun t x hx => by
    have h := hRlip t x hx x₀ hx₀B
    have hR0 : R t x₀ = 0 := by simp [hR_def, h5]
    rw [hR0, sub_zero] at h
    refine h.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by rw [← dist_eq_norm]; exact (mem_ball.1 hx).le) hε
  -- the deviation `E = D Φ̃ − A`
  have hEeq : ∀ t x, globalExtD Φ DΦ A x₀ r t x - A =
      χ x • (DΦ t x - A) + (fderiv ℝ χ x).smulRight (R t x) := fun t x => by
    simp only [globalExtD, hR_def, χ]; abel
  have hEfar : ∀ t x, 2 * r < dist x x₀ → globalExtD Φ DΦ A x₀ r t x = A := fun t x hx => by
    have := hEeq t x
    rw [hχ0 x hx, hDχ0 x hx, zero_smul, ContinuousLinearMap.zero_smulRight, add_zero,
      sub_eq_zero] at this
    exact this
  have hEb : ∀ t x, ‖globalExtD Φ DΦ A x₀ r t x - A‖ ≤ ε' := fun t x => by
    by_cases hx : x ∈ B
    · rw [hEeq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, Real.norm_of_nonneg (hχ01 x).1]
      have e1 : χ x * ‖DΦ t x - A‖ ≤ ε :=
        (mul_le_of_le_one_left (norm_nonneg _) (hχ01 x).2).trans (h2 t x hx)
      have e2 : ‖fderiv ℝ χ x‖ * ‖R t x‖ ≤ C * r⁻¹ * (3 * r * ε) :=
        mul_le_mul (hDχ x) (hRb t x hx) (norm_nonneg _) (mul_nonneg hC0 hri.le)
      have e3 : C * r⁻¹ * (3 * r * ε) = 3 * C * ε := by field_simp
      rw [hε'_def]
      nlinarith
    · rw [hEfar t x (hfar x hx), sub_self, norm_zero]; exact hε'0
  -- the derivative
  have hAff : ∀ x, HasFDerivAt (fun y => x₀ + A (y - x₀)) A x := fun x => by
    simpa using (A.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀)).const_add x₀
  have hD : ∀ t x, HasFDerivAt (globalExt Φ A x₀ r t) (globalExtD Φ DΦ A x₀ r t x) x := by
    intro t x
    by_cases hx : x ∈ B
    · have h := (hAff x).add ((hχd x).hasFDerivAt.smul (hRd t x hx))
      refine h.congr_fderiv ?_
      simp only [globalExtD, hR_def, χ]
      abel
    · have hev : globalExt Φ A x₀ r t =ᶠ[𝓝 x] fun y => x₀ + A (y - x₀) := by
        filter_upwards [cutoffAt_eventually_zero hr (hfar x hx)] with y hy
        simp [globalExt, hy]
      rw [hEfar t x (hfar x hx)]
      exact (hAff x).congr_of_eventuallyEq hev
  -- `S = Φ̃ − affine` is `ε'`-Lipschitz
  have hSlip : ∀ t x y, ‖(globalExt Φ A x₀ r t x - (x₀ + A (x - x₀))) -
      (globalExt Φ A x₀ r t y - (x₀ + A (y - x₀)))‖ ≤ ε' * ‖x - y‖ := fun t x y =>
    convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun z => globalExt Φ A x₀ r t z - (x₀ + A (z - x₀)))
      (fun z _ => ((hD t z).sub (hAff z)).hasFDerivWithinAt) (fun z _ => hEb t z)
      (mem_univ y) (mem_univ x)
  -- `E = DΦ̃ − A` is Lipschitz
  set K' := K + 5 * C * ε * r⁻¹ + ε' * r⁻¹ with hK'_def
  have hsR : ∀ (f g : (Fin d → ℝ) →L[ℝ] ℝ) (u v : Fin d → ℝ),
      f.smulRight u - g.smulRight v = (f - g).smulRight u + g.smulRight (u - v) := by
    intro f g u v
    ext1 w
    simp only [sub_apply, add_apply, ContinuousLinearMap.smulRight_apply]
    module
  have hEin : ∀ t, ∀ x ∈ B, ∀ y ∈ B, ‖(globalExtD Φ DΦ A x₀ r t x - A) -
      (globalExtD Φ DΦ A x₀ r t y - A)‖ ≤ (K + 5 * C * ε * r⁻¹) * ‖x - y‖ := by
    intro t x hx y hy
    rw [hEeq, hEeq]
    have e : χ x • (DΦ t x - A) + (fderiv ℝ χ x).smulRight (R t x) -
        (χ y • (DΦ t y - A) + (fderiv ℝ χ y).smulRight (R t y)) =
        ((χ x - χ y) • (DΦ t x - A) + χ y • (DΦ t x - DΦ t y)) +
          ((fderiv ℝ χ x - fderiv ℝ χ y).smulRight (R t x) +
            (fderiv ℝ χ y).smulRight (R t x - R t y)) := by
      rw [← hsR]; simp only [sub_smul, smul_sub]; abel
    rw [e]
    have hχl := abs_cutoffAt_sub_le hC0 hC1 hr (x₀ := x₀) x y
    have hDl := norm_fderiv_cutoffAt_sub_le hC0 hC2 hr (x₀ := x₀) x y
    have hn : 0 ≤ ‖x - y‖ := norm_nonneg _
    have t1 : ‖(χ x - χ y) • (DΦ t x - A)‖ ≤ C * r⁻¹ * ‖x - y‖ * ε := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hχl (h2 t x hx) (norm_nonneg _) (by positivity)
    have t2 : ‖χ y • (DΦ t x - DΦ t y)‖ ≤ K * ‖x - y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (hχ01 y).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ01 y).2).trans (h3 t x hx y hy)
    have t3 : ‖(fderiv ℝ χ x - fderiv ℝ χ y).smulRight (R t x)‖ ≤
        C * r⁻¹ * r⁻¹ * ‖x - y‖ * (3 * r * ε) := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul hDl (hRb t x hx) (norm_nonneg _) (by positivity)
    have t4 : ‖(fderiv ℝ χ y).smulRight (R t x - R t y)‖ ≤ C * r⁻¹ * (ε * ‖x - y‖) := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul (hDχ y) (hRlip t x hx y hy) (norm_nonneg _) (by positivity)
    have e3 : C * r⁻¹ * r⁻¹ * ‖x - y‖ * (3 * r * ε) = 3 * C * ε * r⁻¹ * ‖x - y‖ := by
      field_simp
    calc _ ≤ (‖(χ x - χ y) • (DΦ t x - A)‖ + ‖χ y • (DΦ t x - DΦ t y)‖) +
          (‖(fderiv ℝ χ x - fderiv ℝ χ y).smulRight (R t x)‖ +
            ‖(fderiv ℝ χ y).smulRight (R t x - R t y)‖) :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
      _ ≤ (C * r⁻¹ * ‖x - y‖ * ε + K * ‖x - y‖) +
          (C * r⁻¹ * r⁻¹ * ‖x - y‖ * (3 * r * ε) + C * r⁻¹ * (ε * ‖x - y‖)) :=
          add_le_add (add_le_add t1 t2) (add_le_add t3 t4)
      _ = (K + 5 * C * ε * r⁻¹) * ‖x - y‖ := by rw [e3]; ring
  have hEout : ∀ t, ∀ x ∈ B, ∀ y, y ∉ B → ‖(globalExtD Φ DΦ A x₀ r t x - A) -
      (globalExtD Φ DΦ A x₀ r t y - A)‖ ≤ ε' * r⁻¹ * ‖x - y‖ := by
    intro t x hx y hy
    rw [hEfar t y (hfar y hy), sub_self, sub_zero]
    by_cases hx2 : 2 * r < dist x x₀
    · rw [hEfar t x hx2, sub_self, norm_zero]; positivity
    · rw [not_lt] at hx2
      have hy3 : 3 * r ≤ dist y x₀ := by rw [hB_def, mem_ball, not_lt] at hy; exact hy
      have hxy : r ≤ ‖x - y‖ := by
        rw [← dist_eq_norm]
        have := dist_triangle y x x₀
        rw [dist_comm y x] at this
        linarith
      calc _ ≤ ε' := hEb t x
        _ = ε' * r⁻¹ * r := by field_simp
        _ ≤ ε' * r⁻¹ * ‖x - y‖ := mul_le_mul_of_nonneg_left hxy (by positivity)
  have hElip : ∀ t x y, ‖(globalExtD Φ DΦ A x₀ r t x - A) -
      (globalExtD Φ DΦ A x₀ r t y - A)‖ ≤ K' * ‖x - y‖ := by
    intro t x y
    have hK1 : K + 5 * C * ε * r⁻¹ ≤ K' := le_add_of_nonneg_right (by positivity)
    have hK2 : ε' * r⁻¹ ≤ K' := le_add_of_nonneg_left (by positivity)
    by_cases hx : x ∈ B <;> by_cases hy : y ∈ B
    · exact (hEin t x hx y hy).trans (mul_le_mul_of_nonneg_right hK1 (norm_nonneg _))
    · exact (hEout t x hx y hy).trans (mul_le_mul_of_nonneg_right hK2 (norm_nonneg _))
    · rw [norm_sub_rev, norm_sub_rev x y]
      exact (hEout t y hy x hx).trans (mul_le_mul_of_nonneg_right hK2 (norm_nonneg _))
    · simp only [hEfar t x (hfar x hx), hEfar t y (hfar y hy), sub_self, norm_zero]
      positivity
  have hK'0 : 0 ≤ K' := by positivity
  have hden : 0 < 1 - a * ε' := by linarith
  refine ⟨hD, fun t => ?_, fun t x => ?_, ?_, fun t => ?_, fun t t' x => ?_, ?_, ?_,
    fun t x => ?_⟩
  · -- `D Φ̃(t, ·)` is Lipschitz
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hK'0]
    have := hElip t x y
    rwa [sub_sub_sub_cancel_right] at this
  · -- `‖D Φ̃‖ ≤ ‖A‖ + ε'`
    calc ‖globalExtD Φ DΦ A x₀ r t x‖ = ‖A + (globalExtD Φ DΦ A x₀ r t x - A)‖ := by
          rw [add_sub_cancel]
      _ ≤ ‖A‖ + ε' := (norm_add_le _ _).trans (add_le_add le_rfl (hEb t x))
  · -- joint continuity of `D Φ̃`
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z.2 ∈ B
    · have hU : {w : ℝ × (Fin d → ℝ) | w.2 ∈ B} ∈ 𝓝 z :=
        (isOpen_ball.preimage continuous_snd).mem_nhds hz
      have hDc : ContinuousAt (fun w : ℝ × (Fin d → ℝ) => DΦ w.1 w.2) z := h4.continuousAt hU
      have hΦc : ContinuousAt (fun w : ℝ × (Fin d → ℝ) => Φ w.1 w.2) z := by
        rw [Metric.continuousAt_iff]
        intro η hη
        have hlipx : ∀ s, ∀ x ∈ B, ∀ y ∈ B, ‖Φ s x - Φ s y‖ ≤ (‖A‖ + ε) * ‖x - y‖ :=
          fun s x hx y hy => (convex_ball x₀ (3 * r)).norm_image_sub_le_of_norm_hasFDerivWithin_le
            (fun w hw => (h1 s w hw).hasFDerivWithinAt) (fun w hw => by
              calc ‖DΦ s w‖ = ‖A + (DΦ s w - A)‖ := by rw [add_sub_cancel]
                _ ≤ ‖A‖ + ε := (norm_add_le _ _).trans (add_le_add le_rfl (h2 s w hw))) hy hx
        obtain ⟨ρ, hρ, hρB⟩ := Metric.isOpen_iff.1 isOpen_ball z.2 hz
        set c := H + (‖A‖ + ε) + 1
        have hc : 0 < c := by positivity
        refine ⟨min ρ (η / c), lt_min hρ (div_pos hη hc), fun w hw => ?_⟩
        have hd1 : dist w.1 z.1 ≤ dist w z := by rw [Prod.dist_eq]; exact le_max_left _ _
        have hd2 : dist w.2 z.2 ≤ dist w z := by rw [Prod.dist_eq]; exact le_max_right _ _
        have hw1 : dist w z < ρ := hw.trans_le (min_le_left _ _)
        have hw2 : dist w z < η / c := hw.trans_le (min_le_right _ _)
        have hwB : w.2 ∈ B := hρB (mem_ball.2 (hd2.trans_lt hw1))
        rw [dist_eq_norm]
        have e1 : |w.1 - z.1| ≤ dist w z := by
          rw [← Real.dist_eq]; exact hd1
        have e2 : ‖w.2 - z.2‖ ≤ dist w z := by rw [← dist_eq_norm]; exact hd2
        calc ‖Φ w.1 w.2 - Φ z.1 z.2‖ ≤ ‖Φ w.1 w.2 - Φ z.1 w.2‖ + ‖Φ z.1 w.2 - Φ z.1 z.2‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ H * |w.1 - z.1| + (‖A‖ + ε) * ‖w.2 - z.2‖ :=
              add_le_add (h6 _ _ _ hwB) (hlipx _ _ hwB _ hz)
          _ ≤ H * dist w z + (‖A‖ + ε) * dist w z :=
              add_le_add (mul_le_mul_of_nonneg_left e1 hH)
                (mul_le_mul_of_nonneg_left e2 (by positivity))
          _ ≤ c * dist w z := by nlinarith [dist_nonneg (x := w) (y := z)]
          _ < c * (η / c) := mul_lt_mul_of_pos_left hw2 hc
          _ = η := by field_simp
      have hRc : ContinuousAt (fun w : ℝ × (Fin d → ℝ) => R w.1 w.2) z :=
        (hΦc.sub continuousAt_const).sub
          (A.continuous.continuousAt.comp (continuous_snd.sub continuous_const).continuousAt)
      have h : ContinuousAt (fun w : ℝ × (Fin d → ℝ) => A + χ w.2 • (DΦ w.1 w.2 - A) +
          (fderiv ℝ χ w.2).smulRight (R w.1 w.2)) z := (continuousAt_const.add
          (((hχc.comp continuous_snd).continuousAt).smul (hDc.sub continuousAt_const))).add
          ((isBoundedBilinearMap_smulRight.continuous.continuousAt).comp
            (((hDχc.comp continuous_snd).continuousAt).prodMk hRc))
      exact h
    · have hev : (fun w : ℝ × (Fin d → ℝ) => globalExtD Φ DΦ A x₀ r w.1 w.2) =ᶠ[𝓝 z]
          fun _ => A := by
        filter_upwards [(isOpen_lt continuous_const
          ((continuous_snd.dist continuous_const))).mem_nhds (hfar z.2 hz)] with w hw
        exact hEfar w.1 w.2 hw
      exact continuousAt_const.congr hev.symm
  · -- antilipschitz
    refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (div_nonneg ha hden.le)]
    have hS := hSlip t x y
    have hA' := hA (x - y)
    have e : A (x - y) = (globalExt Φ A x₀ r t x - globalExt Φ A x₀ r t y) -
        ((globalExt Φ A x₀ r t x - (x₀ + A (x - x₀))) -
          (globalExt Φ A x₀ r t y - (x₀ + A (y - x₀)))) := by
      simp only [map_sub]; abel
    have h1' : ‖A (x - y)‖ ≤ ‖globalExt Φ A x₀ r t x - globalExt Φ A x₀ r t y‖ +
        ε' * ‖x - y‖ := by
      rw [e]; exact (norm_sub_le _ _).trans (add_le_add le_rfl hS)
    have key : (1 - a * ε') * ‖x - y‖ ≤
        a * ‖globalExt Φ A x₀ r t x - globalExt Φ A x₀ r t y‖ := by
      nlinarith [mul_le_mul_of_nonneg_left h1' ha]
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]
    linarith
  · -- Lipschitz in time
    by_cases hx : x ∈ B
    · have e : globalExt Φ A x₀ r t x - globalExt Φ A x₀ r t' x = χ x • (Φ t x - Φ t' x) := by
        simp only [globalExt, χ, smul_sub]; abel
      rw [e, norm_smul, Real.norm_of_nonneg (hχ01 x).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ01 x).2).trans (h6 t t' x hx)
    · have e : globalExt Φ A x₀ r t x - globalExt Φ A x₀ r t' x = 0 := by
        simp [globalExt, cutoffAt_eq_zero hr (hfar x hx).le]
      rw [e, norm_zero]; positivity
  · -- the time derivative
    filter_upwards [h7] with z hz
    by_cases hB : z.2 ∈ B
    · have h := (((hz hB).sub_const x₀).sub_const (A (z.2 - x₀))).const_smul (χ z.2)
        |>.const_add (x₀ + A (z.2 - x₀))
      exact h
    · have hc : (fun s => globalExt Φ A x₀ r s z.2) = fun _ => x₀ + A (z.2 - x₀) := by
        funext s; simp [globalExt, cutoffAt_eq_zero hr (hfar z.2 hB).le]
      rw [hc]
      simpa [globalExtT, cutoffAt_eq_zero hr (hfar z.2 hB).le] using
        hasDerivAt_const z.1 (x₀ + A (z.2 - x₀))
  · -- measurability
    exact ((hχc.comp continuous_snd).measurable).smul h8
  · -- bound
    by_cases hx : x ∈ B
    · rw [globalExtT, norm_smul, Real.norm_of_nonneg (hχ01 x).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ01 x).2).trans (h9 t x hx)
    · simp [globalExtT, cutoffAt_eq_zero hr (hfar x hx).le, hH]

end ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
