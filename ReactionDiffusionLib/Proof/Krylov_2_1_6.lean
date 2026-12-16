/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.TimeDeriv
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.SpaceDeriv2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import ReactionDiffusionLib.Krylov.Internal.Ch02.PartialDerivBridge
import ReactionDiffusionLib.Krylov.Internal.Ch02.Thm2_1_6p

/-!
# Provider of Krylov, Theorem 2.1.6 (p. 50)

Registered in `frozen-manifest.json` as the provider of the theorem
`ReactionDiffusionLib.Krylov.krylov_thm_2_1_6`;
it exports `ReactionDiffusionLib.Proof.krylov_thm_2_1_6` with exactly the
type of that statement.

For `φ ∈ C_0^∞` the coordinate-line derivatives are the internal `fderiv` forms
(`ReactionDiffusionLib.Krylov.Internal.Ch02.PartialDerivBridge`); the internal
`krylov_thm_2_1_6_lp` is applied.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.Krylov
open MeasureTheory
open scoped ENNReal ContDiff

/-- Krylov, Theorem 2.1.6 (p. 50) (provider). -/
theorem krylov_thm_2_1_6 (d : ℕ) {lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p < ⊤) (f : ℝ × (Fin d → ℝ) → ℂ) (hf : MemLp f p volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℝ × (Fin d → ℝ) → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      eLpNorm (fun z => dTc φ z + ∑ i, dXXc φ i i z - (lam : ℂ) * φ z - f z) p volume <
        ENNReal.ofReal ε :=
  by
  obtain ⟨φ, hφ, hc, hlt⟩ := krylov_thm_2_1_6_lp d hlam hp hp' f hf hε
  refine ⟨φ, hφ, hc, ?_⟩
  rwa [dTc_eq_dTcF hφ, dXXc_eq_dXXcF hφ]

end ReactionDiffusionLib.Proof

end
