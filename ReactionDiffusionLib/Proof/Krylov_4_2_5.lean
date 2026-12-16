/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.ParabolicCylinder
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.IsCh4Coeff
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.ModelOperator
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.HessianNorm
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.NormSqDmUxx
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.NormSqDmUt
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import ReactionDiffusionLib.Krylov.Internal.Ch04.BridgeCh04

/-!
# Provider of Krylov, Lemma 4.2.5 (p. 102)

Registered in `frozen-manifest.json` as the provider of the theorem
`ReactionDiffusionLib.Krylov.krylov_lemma_4_2_5`;
it exports `ReactionDiffusionLib.Proof.krylov_lemma_4_2_5` with exactly the
type of that statement.

For `u ∈ C^∞` the coordinate-line derivatives and cylinders are the internal `fderiv` forms and
`cylQ` (`ReactionDiffusionLib.Krylov.Internal.Ch04.BridgeCh04`); the internal theorem is applied.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.Krylov
open MeasureTheory
open scoped ContDiff

/-- Krylov, Lemma 4.2.5 (p. 102) (provider). -/
theorem krylov_lemma_4_2_5 (d m : ℕ) {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) :
    ∃ N : ℝ, ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a →
      ∀ u : ℝ × (Fin d → ℝ) → ℂ, ContDiff ℝ ∞ u → HasCompactSupport u →
        (∀ᵐ z ∂(volume.restrict (parabolicCylinder 2 0)), modelOp a (dXXc u) z + dTc u z = 0) →
        ∀ z ∈ parabolicCylinder 1 (0 : ℝ × (Fin d → ℝ)),
          normSqDmUxx m u z + normSqDmUt m u z ≤
            N * ∫ w in parabolicCylinder 2 0, hessNorm (dXXc u) w ^ 2 :=
  by
  obtain ⟨N, hN⟩ := krylov_lemma_4_2_5_cylQ d m hκ
  refine ⟨N, fun a ha u hu hc h z hz => ?_⟩
  simp only [parabolicCylinder_zero_eq_cylQ, dXXc_eq_dXXcF hu, dTc_eq_dTcF hu] at h hz ⊢
  rw [normSqDmUxx_eq m hu, normSqDmUt_eq m hu]
  exact hN a ha u hu hc h z hz

end ReactionDiffusionLib.Proof

end
