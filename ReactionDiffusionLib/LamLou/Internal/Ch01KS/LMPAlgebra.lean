/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.CutoffContact
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Auxiliary facts for the local maximum principle (internal)

Elementary steps of the proof of the parabolic local maximum principle (the analogue of
Gilbarg–Trudinger, Theorem 9.20, for Lam–Lou, Theorem 1.2.7):

* `norm_fderiv_mul_le_of_contact`: at an upper contact point of a function vanishing on the
  sphere, `‖DW(y)‖ (R − ‖y − c‖) ≤ W(y)`.
* `pow_mul_eq_rpow`: `X^j u = (X^{j+1} u)^{j/(j+1)} u^{1/(j+1)}`, which turns the cutoff error
  term into `M^θ (u⁺)^{1/(j+1)}`.
* `le_add_rpow_of_pow_le`: the absorption step: `M^{n+1} ≤ D (I_g + E M^{θ(n+1)} I_u)` implies
  `M ≤ (2 D I_g)^{1/(n+1)} + (2 D E I_u)^{1/q}`, `θ = j/(j+1)`, `q = (n+1)/(j+1)` (a case
  distinction in place of Young's inequality).

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  2nd ed., Theorem 9.20, pp. 244–246.
-/

public section

noncomputable section

open InnerProductSpace Metric Set
open scoped RealInnerProductSpace

namespace ReactionDiffusionLib.LamLou.Internal.Ch01KS

section Contact

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]

/-- **Gradient bound at a contact point.** If `W` is differentiable at `y ∈ B(c, R)`, vanishes on
the sphere `S(c, R)` and lies below the affine function with slope `q` through `(y, W y)` on
`B̄(c, R)`, then `‖DW(y)‖ (R − ‖y − c‖) ≤ W(y)`. -/
theorem norm_fderiv_mul_le_of_contact {W : E → ℝ} {c y q : E} {R : ℝ} (hy : y ∈ ball c R)
    (hWd : DifferentiableAt ℝ W y) (hW : ∀ z ∈ closedBall c R, W z ≤ W y + ⟪q, z - y⟫)
    (hsph : ∀ z ∈ sphere c R, W z = 0) :
    ‖fderiv ℝ W y‖ * (R - ‖y - c‖) ≤ W y := by
  have hmax : IsLocalMax (fun z => W z - ⟪q, z⟫) y := by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    have := hW z (ball_subset_closedBall hz)
    rw [inner_sub_right] at this
    linarith
  have h0 := hmax.fderiv_eq_zero
  have hl : HasFDerivAt (fun z => ⟪q, z⟫) (innerSL ℝ q) y := (innerSL ℝ q).hasFDerivAt
  have h1 : fderiv ℝ (fun z => W z - ⟪q, z⟫) y = fderiv ℝ W y - innerSL ℝ q :=
    (hWd.hasFDerivAt.sub hl).fderiv
  rw [h1, sub_eq_zero] at h0
  rw [h0, innerSL_apply_norm]
  exact norm_mul_le_of_le_add_inner hy (fun z hz => hW z (sphere_subset_closedBall hz))
    (fun z hz => (hsph z hz).ge)

end Contact

/-- `X^j u = (X^{j+1} u)^{j/(j+1)} u^{1/(j+1)}` for `X, u ≥ 0`. -/
theorem pow_mul_eq_rpow {X u : ℝ} (hX : 0 ≤ X) (hu : 0 ≤ u) (j : ℕ) :
    X ^ j * u = (X ^ (j + 1) * u) ^ ((j : ℝ) / (j + 1)) * u ^ ((1 : ℝ) / (j + 1)) := by
  have hj : (0 : ℝ) < j + 1 := by positivity
  rw [Real.mul_rpow (by positivity) hu, ← Real.rpow_natCast X (j + 1), ← Real.rpow_mul hX,
    mul_assoc, ← Real.rpow_add' hu (by field_simp; positivity)]
  have e1 : ((j + 1 : ℕ) : ℝ) * ((j : ℝ) / (j + 1)) = j := by push_cast; field_simp
  have e2 : (j : ℝ) / (j + 1) + 1 / (j + 1) = 1 := by field_simp
  rw [e1, e2, Real.rpow_natCast, Real.rpow_one]

/-- **Absorption.** Let `M, D, E, I_g, I_u ≥ 0`, `θ = j/(j+1)` and `q = (n+1)/(j+1)`. If
`M^{n+1} ≤ D (I_g + E M^{θ(n+1)} I_u)`, then `M ≤ (2 D I_g)^{1/(n+1)} + (2 D E I_u)^{1/q}`. -/
theorem le_add_rpow_of_pow_le {n j : ℕ} {M D E Ig Iu : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hE : 0 ≤ E) (hIg : 0 ≤ Ig) (hIu : 0 ≤ Iu)
    (h : M ^ (n + 1) ≤ D * (Ig + E * M ^ ((j : ℝ) / (j + 1) * (n + 1)) * Iu)) :
    M ≤ (2 * D * Ig) ^ ((1 : ℝ) / (n + 1)) +
      (2 * D * E * Iu) ^ ((1 : ℝ) / (((n : ℝ) + 1) / (j + 1))) := by
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hj1 : (0 : ℝ) < j + 1 := by positivity
  have hP : 0 ≤ M ^ ((j : ℝ) / (j + 1) * (n + 1)) := Real.rpow_nonneg hM _
  have hA0 : 0 ≤ (2 * D * Ig) ^ ((1 : ℝ) / (n + 1)) := Real.rpow_nonneg (by positivity) _
  have hB0 : 0 ≤ (2 * D * E * Iu) ^ ((1 : ℝ) / (((n : ℝ) + 1) / (j + 1))) :=
    Real.rpow_nonneg (by positivity) _
  -- `M = (M^(n+1))^(1/(n+1))`
  have hMeq : M = (M ^ (n + 1)) ^ ((1 : ℝ) / (n + 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM]
    push_cast
    rw [mul_one_div_cancel hn1.ne', Real.rpow_one]
  rcases le_total (E * M ^ ((j : ℝ) / (j + 1) * (n + 1)) * Iu) Ig with hc | hc
  · have h2 : M ^ (n + 1) ≤ 2 * D * Ig := by nlinarith
    have : M ≤ (2 * D * Ig) ^ ((1 : ℝ) / (n + 1)) := by
      rw [hMeq]
      exact Real.rpow_le_rpow (by positivity) h2 (by positivity)
    linarith
  · have h2 : M ^ (n + 1) ≤ 2 * D * E * Iu * M ^ ((j : ℝ) / (j + 1) * (n + 1)) := by nlinarith
    rcases hM.eq_or_lt with hM0 | hMpos
    · rw [← hM0]; positivity
    -- divide by `M^(θ(n+1))`: `M^q ≤ 2 D E I_u`
    set q : ℝ := ((n : ℝ) + 1) / (j + 1) with hq
    have hq0 : 0 < q := by positivity
    have hsplit : M ^ (n + 1) = M ^ q * M ^ ((j : ℝ) / (j + 1) * (n + 1)) := by
      rw [← Real.rpow_add hMpos, ← Real.rpow_natCast]
      congr 1
      rw [hq]; push_cast; field_simp; ring
    have hPpos : 0 < M ^ ((j : ℝ) / (j + 1) * (n + 1)) := Real.rpow_pos_of_pos hMpos _
    have h3 : M ^ q ≤ 2 * D * E * Iu := by
      rw [hsplit] at h2
      exact le_of_mul_le_mul_right h2 hPpos
    have : M ≤ (2 * D * E * Iu) ^ ((1 : ℝ) / q) := by
      have hMq : M = (M ^ q) ^ ((1 : ℝ) / q) := by
        rw [← Real.rpow_mul hM, mul_one_div_cancel hq0.ne', Real.rpow_one]
      rw [hMq]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hM _) h3 (by positivity)
    linarith

end ReactionDiffusionLib.LamLou.Internal.Ch01KS

end
