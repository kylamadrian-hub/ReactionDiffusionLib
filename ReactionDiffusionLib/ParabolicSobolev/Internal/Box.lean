/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.Compact

/-!
# Parabolic boxes in `ℝ × ℝ^d`

Space-time is `ℝ × ℝ^d = ℝ × (Fin d → ℝ)`, time first (Krylov, *Lectures on Elliptic and
Parabolic Equations in Sobolev Spaces*, GSM 96). The closed parabolic box with lower corner
`c = (c₀, c')` and radius `r` is `B(c, r) = [c₀, c₀ + r²] × Π_i [c'_i, c'_i + r]`. Its volume is
`r^{d+2}`. The parabolic dilation `δ_λ(t, x) = (λ² t, λ x)` centred at a point `z ∈ B(c, r)`
sends `B(c, r)` to a box of radius `λ r` that contains `z` and, for `λ ≤ 1`, lies in `B(c, r)`.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicSobolev

open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- The closed parabolic box `[c₀, c₀ + r²] × Π_i [c'_i, c'_i + r]` with lower corner `c`. -/
def pbox (c : ℝ × (Fin d → ℝ)) (r : ℝ) : Set (ℝ × (Fin d → ℝ)) :=
  Icc c.1 (c.1 + r ^ 2) ×ˢ univ.pi fun i => Icc (c.2 i) (c.2 i + r)

/-- The lower corner of the image of `B(c, r)` under the parabolic dilation by `λ` centred at
`z`: `z + δ_λ (c − z)`. -/
def pdil (z : ℝ × (Fin d → ℝ)) (l : ℝ) (c : ℝ × (Fin d → ℝ)) : ℝ × (Fin d → ℝ) :=
  (z.1 + l ^ 2 * (c.1 - z.1), fun i => z.2 i + l * (c.2 i - z.2 i))

theorem mem_pbox {c z : ℝ × (Fin d → ℝ)} {r : ℝ} :
    z ∈ pbox c r ↔ (c.1 ≤ z.1 ∧ z.1 ≤ c.1 + r ^ 2) ∧ ∀ i, c.2 i ≤ z.2 i ∧ z.2 i ≤ c.2 i + r := by
  rw [pbox, mem_prod, mem_univ_pi]
  simp only [mem_Icc]

theorem measurableSet_pbox (c : ℝ × (Fin d → ℝ)) (r : ℝ) : MeasurableSet (pbox c r) :=
  measurableSet_Icc.prod (MeasurableSet.univ_pi fun _ => measurableSet_Icc)

theorem isCompact_pbox (c : ℝ × (Fin d → ℝ)) (r : ℝ) : IsCompact (pbox c r) :=
  isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)

theorem volume_pbox (c : ℝ × (Fin d → ℝ)) {r : ℝ} (hr : 0 ≤ r) :
    volume (pbox c r) = ENNReal.ofReal (r ^ (d + 2)) := by
  rw [pbox, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, volume_pi,
    Measure.pi_pi]
  simp only [Real.volume_Icc, add_sub_cancel_left, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

theorem volume_pbox_pos (c : ℝ × (Fin d → ℝ)) {r : ℝ} (hr : 0 < r) :
    volume (pbox c r) ≠ 0 := by
  rw [volume_pbox c hr.le, ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity

theorem volume_pbox_ne_top (c : ℝ × (Fin d → ℝ)) {r : ℝ} (hr : 0 ≤ r) :
    volume (pbox c r) ≠ ∞ := by
  rw [volume_pbox c hr]; exact ENNReal.ofReal_ne_top

theorem measureReal_pbox (c : ℝ × (Fin d → ℝ)) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (pbox c r) = r ^ (d + 2) := by
  rw [measureReal_def, volume_pbox c hr, ENNReal.toReal_ofReal (by positivity)]

/-- The dilated box contains the centre of the dilation. -/
theorem mem_pbox_pdil {c z : ℝ × (Fin d → ℝ)} {r l : ℝ} (hz : z ∈ pbox c r) (hl : 0 ≤ l) :
    z ∈ pbox (pdil z l c) (l * r) := by
  rw [mem_pbox] at hz ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := hz
  refine ⟨⟨?_, ?_⟩, fun i => ⟨?_, ?_⟩⟩ <;> simp only [pdil]
  · nlinarith [sq_nonneg l]
  · nlinarith [sq_nonneg l]
  · nlinarith [h3 i]
  · nlinarith [h3 i]

/-- For `0 ≤ λ ≤ 1` the dilated box lies in the original one. -/
theorem pbox_pdil_subset {c z : ℝ × (Fin d → ℝ)} {r l : ℝ} (hz : z ∈ pbox c r) (hl : 0 ≤ l)
    (hl1 : l ≤ 1) : pbox (pdil z l c) (l * r) ⊆ pbox c r := by
  intro w hw
  rw [mem_pbox] at hz hw ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := hz
  obtain ⟨⟨k1, k2⟩, k3⟩ := hw
  simp only [pdil] at k1 k2 k3
  have hl2 : l ^ 2 ≤ 1 := by nlinarith
  refine ⟨⟨?_, ?_⟩, fun i => ⟨?_, ?_⟩⟩
  · nlinarith [sq_nonneg l]
  · nlinarith [sq_nonneg l]
  · nlinarith [h3 i, k3 i]
  · nlinarith [h3 i, k3 i]

/-- Iterating the dilation: `pdil z a (pdil z b c) = pdil z (a * b) c`. -/
theorem pdil_pdil (z c : ℝ × (Fin d → ℝ)) (a b : ℝ) :
    pdil z a (pdil z b c) = pdil z (a * b) c := by
  simp only [pdil, Prod.mk.injEq]
  constructor
  · ring
  · funext i; ring

/-- Points of `B(c, r)` are within sup-distance `max (r²) r` of each other. -/
theorem dist_le_of_mem_pbox {c z w : ℝ × (Fin d → ℝ)} {r : ℝ} (hr : 0 ≤ r)
    (hz : z ∈ pbox c r) (hw : w ∈ pbox c r) : dist z w ≤ max (r ^ 2) r := by
  rw [mem_pbox] at hz hw
  rw [Prod.dist_eq]
  refine max_le_max ?_ ?_
  · rw [Real.dist_eq, abs_le]; constructor <;> linarith [hz.1.1, hz.1.2, hw.1.1, hw.1.2]
  · refine (dist_pi_le_iff hr).2 fun i => ?_
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [(hz.2 i).1, (hz.2 i).2, (hw.2 i).1, (hw.2 i).2]

/-- Two points lie in the box whose lower corner is their coordinatewise minimum and whose
radius dominates `|t − s|^{1/2}` and `‖x − y‖_∞`. -/
theorem mem_pbox_inf {z w : ℝ × (Fin d → ℝ)} {r : ℝ}
    (ht : |z.1 - w.1| ≤ r ^ 2) (hx : ∀ i, |z.2 i - w.2 i| ≤ r) :
    z ∈ pbox (min z.1 w.1, fun i => min (z.2 i) (w.2 i)) r ∧
      w ∈ pbox (min z.1 w.1, fun i => min (z.2 i) (w.2 i)) r := by
  simp only [mem_pbox]
  rw [abs_le] at ht
  refine ⟨⟨⟨min_le_left _ _, ?_⟩, fun i => ⟨min_le_left _ _, ?_⟩⟩,
    ⟨⟨min_le_right _ _, ?_⟩, fun i => ⟨min_le_right _ _, ?_⟩⟩⟩
  · rcases min_cases z.1 w.1 with h | h <;> linarith [h.1]
  · have := abs_le.1 (hx i); rcases min_cases (z.2 i) (w.2 i) with h | h <;> linarith [h.1]
  · rcases min_cases z.1 w.1 with h | h <;> linarith [h.1]
  · have := abs_le.1 (hx i); rcases min_cases (z.2 i) (w.2 i) with h | h <;> linarith [h.1]

end ReactionDiffusionLib.ParabolicSobolev

end
