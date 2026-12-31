/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalStrictSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenStrictSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsC21On
import ReactionDiffusionLib.LamLou.Internal.Ch01Gen.Touching

/-!
# Provider of Lam–Lou, Remark 1.1.2(2)

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_rem_1_1_2_ii_v2`. Exports
`ReactionDiffusionLib.Proof.lamlou_rem_1_1_2_ii_v2` with exactly the type of that statement.

Proof: a classical (strict) subsolution touches itself
(`Internal.Ch01Gen.IsParabolicClassicalSubsolution.genSubsolution`,
`IsParabolicClassicalStrictSubsolution.genStrictSubsolution`); at a point of `∂Ω × (0, T]`, for
open `Ω`, the space derivative of a local `C^{2,1}` representative is the continuous extension
`Du` (`Internal.Ch01Gen.genBoundarySubsolution_of_classical`).

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Remark 1.1.2(2), p. 5.
-/

public section

namespace ReactionDiffusionLib.Proof

open Set ReactionDiffusionLib.LamLou ReactionDiffusionLib.LamLou.Internal.Ch01Gen

/-- **Lam–Lou, Remark 1.1.2(2)** (provider): classical ⇒ generalized, for open `Ω`. -/
theorem lamlou_rem_1_1_2_ii_v2 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {T : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} :
    (IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) a b c f u →
      IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) a b c f u) ∧
    (IsParabolicClassicalStrictSubsolution (Ω ×ˢ Ioc 0 T) a b c f u →
      IsParabolicGenStrictSubsolution (Ω ×ˢ Ioc 0 T) a b c f u) ∧
    ((∀ X₀ ∈ (frontier Ω ×ˢ Ioc 0 T), ∃ V : Set (EuclideanSpace ℝ (Fin N) × ℝ), X₀ ∈ V ∧
        ∃ θ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, IsC21On V θ ∧
          Set.EqOn θ u (V ∩ (closure Ω ×ˢ Icc 0 T))) →
      IsParabolicClassicalBoundarySubsolution Ω (Icc 0 T) (Ioc 0 T) p p0 (fun _ => 0) u →
      IsParabolicGenBoundarySubsolution (frontier Ω ×ˢ Ioc 0 T) (closure Ω ×ˢ Icc 0 T) p p0
        (fun _ => 0) u) :=
  ⟨IsParabolicClassicalSubsolution.genSubsolution,
    IsParabolicClassicalStrictSubsolution.genStrictSubsolution,
    genBoundarySubsolution_of_classical hΩ⟩

end ReactionDiffusionLib.Proof

end
