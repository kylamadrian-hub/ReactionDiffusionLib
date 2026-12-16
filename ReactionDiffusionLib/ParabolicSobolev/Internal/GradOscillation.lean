/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicSobolev.Internal.GradLine
public import ReactionDiffusionLib.ParabolicSobolev.Internal.BoxOscillation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.LIntegral

/-!
# Double oscillation of a spatial derivative on parabolic boxes

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Lemma 4.2.2 (3) for `p = 1`, double-oscillation form, whole-space setting. For `g = D_j v`:
`∫_B ∫_B ‖g − g'‖ ≤ r^d (2 r² · r ∫_{B'} ‖D_j g‖ + r⁴ r⁻¹ · 2 ∫_{B'} ‖∂_t v‖)
  + r² · 2 r^d |B_1| r Σ_i ∫_B ‖D_i g‖`,
where `B = B(c, r) = I × P` and `B' = I × P'` with the doubled cube `P' = Π[c_i, c_i + 2r]`.

The time part integrates the pointwise bound of `GradLine.lean` (difference quotients along
`e_j`); the shift `x ↦ x + σ e_j` is handled by translation invariance of Lebesgue measure.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicSobolev

open MeasureTheory Set Metric
open scoped ENNReal

variable {d : ℕ}

/-- Translation into a larger set: `∫_P h(x + w) ≤ ∫_{P'} h` if `P + w ⊆ P'`. -/
theorem setLIntegral_comp_add_le {P P' : Set (Fin d → ℝ)} (hP : MeasurableSet P)
    (hP' : MeasurableSet P') {w : Fin d → ℝ} (hw : ∀ x ∈ P, x + w ∈ P')
    (h : (Fin d → ℝ) → ℝ≥0∞) :
    ∫⁻ x in P, h (x + w) ≤ ∫⁻ y in P', h y := by
  calc ∫⁻ x in P, h (x + w) ≤ ∫⁻ x in P, P'.indicator h (x + w) :=
        setLIntegral_mono' hP fun x hx => by rw [indicator_of_mem (hw x hx)]
    _ ≤ ∫⁻ x, P'.indicator h (x + w) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ y, P'.indicator h y := lintegral_add_right_eq_self (P'.indicator h) w
    _ = ∫⁻ y in P', h y := lintegral_indicator hP' _

theorem add_smul_single_mem_cube_two {c x : Fin d → ℝ} {r σ : ℝ} (j : Fin d)
    (hx : x ∈ cube c r) (hσ : σ ∈ Icc 0 r) :
    x + σ • Pi.single j (1 : ℝ) ∈ cube c (2 * r) := by
  intro i _
  have hxi := hx i (mem_univ _)
  have hr : 0 ≤ r := hσ.1.trans hσ.2
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mem_Icc]
  split_ifs
  · constructor <;> linarith [hxi.1, hxi.2, hσ.1, hσ.2]
  · constructor <;> linarith [hxi.1, hxi.2]

theorem lintegral_lintegral_add_add_const {s : Set ℝ} (A : ℝ → ℝ≥0∞) (hA : Measurable A)
    (C : ℝ≥0∞) :
    ∫⁻ t in s, ∫⁻ t' in s, (A t + A t' + C) =
      2 * (volume s * ∫⁻ t in s, A t) + volume s * volume s * C := by
  have h1 : ∀ t, ∫⁻ t' in s, (A t + A t' + C) =
      A t * volume s + (∫⁻ t' in s, A t') + C * volume s := by
    intro t
    rw [lintegral_add_right _ measurable_const, lintegral_add_left measurable_const,
      setLIntegral_const, setLIntegral_const]
  rw [lintegral_congr h1, lintegral_add_right _ measurable_const,
    lintegral_add_right _ measurable_const, lintegral_mul_const _ hA, setLIntegral_const,
    setLIntegral_const]
  ring

/-- The line term integrated over the box: `∫_P ∫_I ∫_0^r H(t, x + σ e_j) ≤ r ∫_{I × P'} H`. -/
theorem lintegral_cube_lintegral_line_le {H : ℝ × (Fin d → ℝ) → ℝ≥0∞} (hH : Measurable H)
    (j : Fin d) (a b : ℝ) (c : Fin d → ℝ) (r : ℝ) :
    ∫⁻ x in cube c r, ∫⁻ t in Icc a b, ∫⁻ σ in Icc 0 r, H (t, x + σ • Pi.single j (1 : ℝ)) ≤
      ENNReal.ofReal r * ∫⁻ z in Icc a b ×ˢ cube c (2 * r), H z := by
  have hK : Measurable fun q : ((Fin d → ℝ) × ℝ) × ℝ =>
      H (q.1.2, q.1.1 + q.2 • Pi.single j (1 : ℝ)) := hH.comp (by fun_prop)
  have hK' : ∀ t : ℝ, Measurable fun q : (Fin d → ℝ) × ℝ =>
      H (t, q.1 + q.2 • Pi.single j (1 : ℝ)) := fun t => hH.comp (by fun_prop)
  have hHt : Measurable fun q : ℝ × (Fin d → ℝ) => H (q.1, q.2) := hH
  calc ∫⁻ x in cube c r, ∫⁻ t in Icc a b, ∫⁻ σ in Icc 0 r, H (t, x + σ • Pi.single j (1 : ℝ))
      = ∫⁻ t in Icc a b, ∫⁻ x in cube c r, ∫⁻ σ in Icc 0 r,
          H (t, x + σ • Pi.single j (1 : ℝ)) :=
        lintegral_lintegral_swap (hK.lintegral_prod_right'.aemeasurable)
    _ = ∫⁻ t in Icc a b, ∫⁻ σ in Icc 0 r, ∫⁻ x in cube c r,
          H (t, x + σ • Pi.single j (1 : ℝ)) :=
        lintegral_congr fun t => lintegral_lintegral_swap (hK' t).aemeasurable
    _ ≤ ∫⁻ t in Icc a b, ∫⁻ σ in Icc 0 r, ∫⁻ y in cube c (2 * r), H (t, y) := by
        refine lintegral_mono fun t => setLIntegral_mono' measurableSet_Icc fun σ hσ => ?_
        exact setLIntegral_comp_add_le (measurableSet_cube c r) (measurableSet_cube c (2 * r))
          (fun x hx => add_smul_single_mem_cube_two j hx hσ) (fun y => H (t, y))
    _ = ∫⁻ t in Icc a b, ENNReal.ofReal r * ∫⁻ y in cube c (2 * r), H (t, y) := by
        refine lintegral_congr fun t => ?_
        rw [setLIntegral_const, Real.volume_Icc, sub_zero, mul_comm]
    _ = ENNReal.ofReal r * ∫⁻ z in Icc a b ×ˢ cube c (2 * r), H z := by
        rw [lintegral_const_mul _ hHt.lintegral_prod_right', Measure.volume_eq_prod,
          ← Measure.prod_restrict, lintegral_prod _ hH.aemeasurable]

/-- The time term integrated over the cube: `∫_P ∫_I H(s, x + w) ≤ ∫_{I × P'} H` if
`P + w ⊆ P'`. -/
theorem lintegral_cube_lintegral_time_le {H : ℝ × (Fin d → ℝ) → ℝ≥0∞} (hH : Measurable H)
    (a b : ℝ) {c : Fin d → ℝ} {r : ℝ} {w : Fin d → ℝ}
    (hw : ∀ x ∈ cube c r, x + w ∈ cube c (2 * r)) :
    ∫⁻ x in cube c r, ∫⁻ s in Icc a b, H (s, x + w) ≤
      ∫⁻ z in Icc a b ×ˢ cube c (2 * r), H z := by
  have hK : Measurable fun q : (Fin d → ℝ) × ℝ => H (q.2, q.1 + w) := hH.comp (by fun_prop)
  have hHt : Measurable fun q : ℝ × (Fin d → ℝ) => H (q.1, q.2) := hH
  calc ∫⁻ x in cube c r, ∫⁻ s in Icc a b, H (s, x + w)
      = ∫⁻ s in Icc a b, ∫⁻ x in cube c r, H (s, x + w) :=
        lintegral_lintegral_swap hK.aemeasurable
    _ ≤ ∫⁻ s in Icc a b, ∫⁻ y in cube c (2 * r), H (s, y) :=
        lintegral_mono fun s => setLIntegral_comp_add_le (measurableSet_cube c r)
          (measurableSet_cube c (2 * r)) hw (fun y => H (s, y))
    _ = _ := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hH.aemeasurable]

end ReactionDiffusionLib.ParabolicSobolev

end
