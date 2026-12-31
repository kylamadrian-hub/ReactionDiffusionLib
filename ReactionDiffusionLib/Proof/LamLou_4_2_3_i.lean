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
import ReactionDiffusionLib.LamLou.Ch04.Thm4_2_2_harnack
import ReactionDiffusionLib.LamLou.Internal.Ch04ExpSep.TimeInv
import ReactionDiffusionLib.LamLou.Internal.Ch04Adj.Shift
import ReactionDiffusionLib.LamLou.Internal.Ch04Adj.Unique

/-!
# Provider of Lam–Lou, Remark 4.2.3(i)

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_rem_4_2_3_i`. Exports
`ReactionDiffusionLib.Proof.lamlou_rem_4_2_3_i` with exactly the type of that statement.

Proof: the bounds of Theorem 4.2.2(1); for time-independent coefficients
`φ(·, t + s) = φ(·, t)` on `Ω̄` and `H ≡ H(0)` (`Internal.Ch04ExpSep.phi_shift_eq`,
`Internal.Ch04ExpSep.H_eq_H_zero`, exponential separation applied to the time translates of `φ`);
then `ψ(·, · + s)` is again an adjoint bundle of `(φ, H)` (`Internal.Ch04Adj.shift_adjointBundle`)
with the same bounds, and the adjoint bundle of `(φ, H)` is unique
(`Internal.Ch04Adj.adj_unique`: relative entropy of two adjoint solutions, Poincaré–Wirtinger).

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Remark 4.2.3, p. 84; Theorem 4.2.2, p. 81; Lemma 4.3.1, p. 86.
-/

public section

namespace ReactionDiffusionLib.Proof

open MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou
open ReactionDiffusionLib.LamLou.Internal.Ch04ExpSep ReactionDiffusionLib.LamLou.Internal.Ch04Adj

/-- Provider of `ReactionDiffusionLib.LamLou.lamlou_rem_4_2_3_i` (Lam–Lou, Remark 4.2.3(i)). -/
theorem lamlou_rem_4_2_3_i {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {β : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hΩ : IsSmoothConnectedDomain Ω)
    (hβ : 0 < β ∧ β < 1) (hA : IsCoeffX β Ω a b c p0)
    (hat : ∀ x ∈ closure Ω, ∀ t : ℝ, a (x, t) = a (x, 0) ∧ b (x, t) = b (x, 0) ∧
      c (x, t) = c (x, 0)) (hp0t : ∀ x ∈ frontier Ω, ∀ t : ℝ, p0 (x, t) = p0 (x, 0))
    {φ ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {H : ℝ → ℝ}
    (hφ : IsParabolicHolderTwoPlus β Ω Set.univ φ) (hψ : IsParabolicHolderTwoPlus β Ω Set.univ ψ)
    (hH : (∃ M : ℝ, ∀ t, |H t| ≤ M) ∧ ∃ L : ℝ, ∀ t s, |H t - H s| ≤ L * |t - s| ^ (β / 2))
    (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H)
    (h419 : IsDivAdjointBundle Ω a b c p0 φ H ψ) :
    ∃ lam1 : ℝ, (∀ t : ℝ, H t = lam1) ∧ (∀ x ∈ closure Ω, ∀ t : ℝ, φ (x, t) = φ (x, 0)) ∧
      ∀ x ∈ closure Ω, ∀ t : ℝ, ψ (x, t) = ψ (x, 0) := by
  obtain ⟨C1, hC1, hbd⟩ := lamlou_thm_4_2_2_harnack hΩ hβ hA hφ hψ hH h418 h419
  have hHc := H_eq_H_zero hΩ hβ hA hat hp0t h418 h419 hH.1 hC1 hbd
  have hφt := phi_shift_eq hΩ hβ hA hat hp0t h418 h419 hH.1 hC1 hbd
  refine ⟨H 0, hHc, fun x hx t => ?_, fun x hx t => ?_⟩
  · simpa using hφt t 0 x hx
  · have hv := shift_adjointBundle hΩ hat hp0t hφt hHc h419 t
    have hvb : ∀ X ∈ Ω ×ˢ (Set.univ : Set ℝ), ψ (X.1, X.2 + t) ≤ C1 := fun X hX =>
      (hbd (X.1, X.2 + t) ⟨hX.1, Set.mem_univ _⟩).2.2
    simpa using adj_unique hΩ hA h418 h419 hv hC1 hbd hvb (x, 0) ⟨hx, Set.mem_univ _⟩

end ReactionDiffusionLib.Proof

end
