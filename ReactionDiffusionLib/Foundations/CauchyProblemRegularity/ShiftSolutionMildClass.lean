/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.ShiftSolutionContinuity

/-!
# Shift solutions belong to the mild class

For `n_t − n_xx = n(g(x − s(t)) − n)`, `n(0) = n₀`:

* `IsMildSolBounded g s n₀ n m`: `n` is continuous on `t > 0`, `0 ≤ n ≤ m`, and satisfies the
  Duhamel formula; with `m = 1` this is the class `IsMildSolution` used by the regularity results
  (`cauchy_hasW21pDerivs`) and by the comparison arguments;
* `isMildSolBounded_of_shift`: every `IsShiftSolution` with bounded measurable `g`, measurable `s`
  and `0 ≤ n₀ ≤ m`, `g ≤ m` is in `IsMildSolBounded … m`.
-/

public section

namespace ReactionDiffusionLib.Cauchy

open Set Filter Topology MeasureTheory

/-- **Mild solution with upper bound `m`** of `n_t − n_xx = n(g(x − s(t)) − n)`, `n(0) = n₀`. -/
@[expose] def IsMildSolBounded (g s n₀ : ℝ → ℝ) (n : ℝ × ℝ → ℝ) (m : ℝ) : Prop :=
  ContinuousOn n (Ioi 0 ×ˢ univ) ∧ (∀ t x, 0 < t → 0 ≤ n (t, x) ∧ n (t, x) ≤ m) ∧
    ∀ t x, 0 < t →
      n (t, x) = (∫ z, heatKernel t (x - z) * n₀ z) +
        ∫ τ in (0 : ℝ)..t, ∫ z, heatKernel (t - τ) (x - z) * (n (τ, z) * (g (z - s τ) - n (τ, z)))

/-- **Shift solutions are mild solutions** with upper bound `m`, when `0 ≤ n₀ ≤ m` and `g ≤ m`
(continuity from `shift_continuousOn`, the bound from `shift_le_of_le`). -/
theorem isMildSolBounded_of_shift {g s n₀ : ℝ → ℝ} {n : ℝ × ℝ → ℝ} {C m : ℝ} (hg : Measurable g)
    (hgC : ∀ y, |g y| ≤ C) (hs : Measurable s) (hn₀ : Measurable n₀)
    (hn₀m : ∀ x, 0 ≤ n₀ x ∧ n₀ x ≤ m) (hgm : ∀ y, g y ≤ m) (hn : IsShiftSolution g s n₀ n) :
    IsMildSolBounded g s n₀ n m := by
  have hm0 : 0 ≤ m := (hn₀m 0).1.trans (hn₀m 0).2
  have hn₀C : ∀ x, |n₀ x| ≤ C + m := fun x => by
    rw [abs_of_nonneg (hn₀m x).1]; have := (abs_nonneg _).trans (hgC 0); linarith [(hn₀m x).2]
  have hgC' : ∀ y, |g y| ≤ C + m := fun y => (hgC y).trans (by linarith)
  refine ⟨shift_continuousOn hg hgC' hs hn₀ hn₀C hn, fun t x ht =>
    ⟨hn.2.1 t x ht, shift_le_of_le hg hgC hs hn₀ hn₀m hgm hn t x ht⟩, hn.2.2.2⟩

end ReactionDiffusionLib.Cauchy
