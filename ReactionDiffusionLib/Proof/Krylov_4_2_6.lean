/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.ParabolicCylinder
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.TimeDeriv
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.SpaceDeriv2
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.IsCh4Coeff
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.ModelOperator
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.HessianNorm
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import ReactionDiffusionLib.Krylov.Internal.Ch04.BridgeCh04
import ReactionDiffusionLib.Krylov.Internal.Ch04.Theorem4_2_6

/-!
# Provider of Krylov, Theorem 4.2.6 (p. 103)

Registered in `frozen-manifest.json` as the provider of the theorem
`ReactionDiffusionLib.Krylov.krylov_thm_4_2_6`;
it exports `ReactionDiffusionLib.Proof.krylov_thm_4_2_6` with exactly the
type of that statement.

For `u ∈ C^∞` the coordinate-line derivatives and cylinders are the internal `fderiv` forms and
`cylQ` (`ReactionDiffusionLib.Krylov.Internal.Ch04.BridgeCh04`); the internal theorem is applied.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.Krylov
open MeasureTheory
open scoped ContDiff

/-- Krylov, Theorem 4.2.6 (p. 103) (provider). -/
theorem krylov_thm_4_2_6 (d : ℕ) {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) :
    ∃ N : ℝ, ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a → ∀ ν r : ℝ, 2 ≤ ν → 0 < r →
      ∀ u : ℝ × (Fin d → ℝ) → ℂ, ContDiff ℝ ∞ u →
        (∀ᵐ z ∂(volume.restrict (parabolicCylinder (ν * r) 0)),
          modelOp a (dXXc u) z + dTc u z = 0) →
        ⨍ z in parabolicCylinder r (0 : ℝ × (Fin d → ℝ)),
            hessNorm (fun i j z => dXXc u i j z - ⨍ w in parabolicCylinder r 0, dXXc u i j w) z ^ 2
          ≤ N * ν ^ (-2 : ℤ) * ⨍ z in parabolicCylinder (ν * r) 0, hessNorm (dXXc u) z ^ 2 :=
  by
  obtain ⟨N, hN⟩ := krylov_thm_4_2_6_cylQ d hκ
  refine ⟨N, fun a ha ν r hν hr u hu h => ?_⟩
  simp only [parabolicCylinder_zero_eq_cylQ, dXXc_eq_dXXcF hu, dTc_eq_dTcF hu] at h ⊢
  exact hN a ha ν r hν hr u hu h

end ReactionDiffusionLib.Proof

end
