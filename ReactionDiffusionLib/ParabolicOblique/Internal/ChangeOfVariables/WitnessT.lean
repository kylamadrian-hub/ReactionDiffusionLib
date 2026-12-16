/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.TimeMap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Non-vacuity of `IsC11Family`

The genuinely time-dependent family `Φ(t, x) = x + sin t · c` (`‖c‖ ≤ 1`) satisfies
`IsC11Family` with `D_xΦ = I`, `∂_tΦ = cos t · c`, `K = 0`, `L = 1`, `M = 1`, `H = 1`
(`isC11Family_sinShift`).

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Definition 2.2.1.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables

open MeasureTheory Filter Topology
open scoped NNReal

variable {d : ℕ}

/-- `Φ(t, x) = x + sin t · c` satisfies the hypotheses of the time-dependent change of
variables. -/
theorem isC11Family_sinShift (c : Fin d → ℝ) (hc : ‖c‖ ≤ 1) :
    IsC11Family (fun t x => x + Real.sin t • c)
      (fun _ _ => ContinuousLinearMap.id ℝ (Fin d → ℝ)) (fun t _ => Real.cos t • c)
      0 1 1 1 where
  hasFDerivAt t x := by
    simpa using ((ContinuousLinearMap.id ℝ (Fin d → ℝ)).hasFDerivAt (x := x)).add_const
      (Real.sin t • c)
  lipschitz_deriv t := LipschitzWith.const _
  norm_deriv_le t x := ContinuousLinearMap.norm_id_le
  continuous_deriv := continuous_const
  antilipschitz t := AntilipschitzWith.of_le_mul_dist fun x y => by
    simp [dist_eq_norm]
  lip_time t t' x := by
    rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs, one_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hc).trans (Real.abs_sin_sub_sin_le t t')
  hasDerivAt_time := Eventually.of_forall fun z =>
    ((Real.hasDerivAt_sin z.1).smul_const c).const_add z.2
  measurable_time := (Real.continuous_cos.comp continuous_fst).measurable.smul_const c
  norm_time_le t x := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |Real.cos t| * ‖c‖ ≤ 1 * 1 :=
          mul_le_mul (Real.abs_cos_le_one t) hc (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

end ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
