/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import ReactionDiffusionLib.LamLou.Ch04.IsCoeffX
public import ReactionDiffusionLib.LamLou.Ch04.IsParabolicHolderTwoPlus
public import ReactionDiffusionLib.LamLou.Ch04.IsDivNormalizedFloquetBundle
public import ReactionDiffusionLib.LamLou.Ch04.IsDivAdjointBundle
import ReactionDiffusionLib.LamLou.Internal.Ch04Harnack.Bounds
import ReactionDiffusionLib.LamLou.Internal.Ch04Harnack.PhiMain
import ReactionDiffusionLib.LamLou.Internal.Ch04Harnack.Psi

/-!
# Provider of Lam–Lou, Theorem 4.2.2(1)

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_thm_4_2_2_harnack`. Exports
`ReactionDiffusionLib.Proof.lamlou_thm_4_2_2_harnack` with exactly the type of that statement.

Proof (the route differs from the book's). Slice Harnack inequalities `φ(x, t) ≤ C φ(y, t)` and
`ψ(x, t) ≤ C ψ(y, t)` with `C` independent of `t` (`Internal.Ch04Harnack.phi_harnack`,
`Internal.Ch04Harnack.psi_harnack`, from the uniform Harnack inequality of Theorem 1.2.6 applied
on the time translates `[t − 2, t]`, to `e^{−kρ} φ` and to the time reversal of `ψ`), then
`∫_Ω φ = 1` and `∫_Ω φψ = 1` give the two-sided bounds (`Internal.Ch04Harnack.bounds_of_harnack`).

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem 4.2.2(1), (4.21), p. 81; Theorem 1.2.6, p. 12.
-/

public section

namespace ReactionDiffusionLib.Proof

open MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou

/-- **Lam–Lou, Theorem 4.2.2, assertion 1** (provider): Harnack bounds for the Floquet bundle. -/
theorem lamlou_thm_4_2_2_harnack {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {β : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hΩ : IsSmoothConnectedDomain Ω)
    (hβ : 0 < β ∧ β < 1) (hA : IsCoeffX β Ω a b c p0)
    {φ ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {H : ℝ → ℝ}
    (_hφ : IsParabolicHolderTwoPlus β Ω Set.univ φ)
    (_hψ : IsParabolicHolderTwoPlus β Ω Set.univ ψ)
    (hH : (∃ M : ℝ, ∀ t, |H t| ≤ M) ∧ ∃ L : ℝ, ∀ t s, |H t - H s| ≤ L * |t - s| ^ (β / 2))
    (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H)
    (h419 : IsDivAdjointBundle Ω a b c p0 φ H ψ) :
    ∃ C1 : ℝ, 1 < C1 ∧ ∀ X ∈ Ω ×ˢ (Set.univ : Set ℝ),
      (1 / C1 ≤ φ X ∧ φ X ≤ C1) ∧ (1 / C1 ≤ ψ X ∧ ψ X ≤ C1) := by
  obtain ⟨C₁, hC₁, h₁⟩ := Internal.Ch04Harnack.phi_harnack hΩ hβ hA hH.1 h418
  obtain ⟨C₂, hC₂, h₂⟩ := Internal.Ch04Harnack.psi_harnack hΩ hβ hA hH.1 h418.2.1 h419
  refine Internal.Ch04Harnack.bounds_of_harnack hΩ h418 h419 (C := max C₁ C₂)
    (lt_max_of_lt_left hC₁) (fun t x hx y hy => ?_) (fun t x hx y hy => ?_)
  · have hy0 : 0 < φ (y, t) := h418.2.2.2.2.1 _ ⟨subset_closure hy, Set.mem_univ t⟩
    exact (h₁ t x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hy0.le)
  · have hy0 : 0 < ψ (y, t) := h419.2.2.2.2 _ ⟨subset_closure hy, Set.mem_univ t⟩
    exact (h₂ t x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hy0.le)

end ReactionDiffusionLib.Proof

end
