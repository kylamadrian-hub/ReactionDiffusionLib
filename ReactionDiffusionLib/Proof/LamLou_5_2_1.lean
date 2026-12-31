/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueClassicalSubequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueClassicalSuperequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSubequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSuperequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySupersolution
public import ReactionDiffusionLib.LamLou.Ch01.ParabolicOp
public import ReactionDiffusionLib.LamLou.Ch04.IsC21UpToBoundary
import ReactionDiffusionLib.LamLou.Internal.Ch05.Prop521

/-!
# Provider of Lam–Lou, Proposition 5.2.1 (existence of a positive equilibrium)

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_prop_5_2_1`.
Exports `ReactionDiffusionLib.Proof.lamlou_prop_5_2_1` with exactly the type of that statement.

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, p. 101,
Proposition 5.2.1: "Model (5.11) has a nonnegative, nontrivial equilibrium `θ` if and only if
`μ_1 < 0`." Proof: `ReactionDiffusionLib.LamLou.Internal.Ch05.lamlou_prop_5_2_1_internal`
(necessity through the principal eigenvalue comparison; existence by monotone iteration of the
shifted resolvent from the constant supersolution, then strong-to-classical regularity).

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, (5.11),
  (5.12), Proposition 5.2.1, pp. 100–101.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou Set Filter Topology MeasureTheory TauCeti.PDE
open scoped NNReal

/-- **Lam–Lou, Proposition 5.2.1** (p. 101). -/
theorem lamlou_prop_5_2_1 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsSmoothConnectedDomain
    Ω)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {m : EuclideanSpace ℝ (Fin N) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m Ω)
    {d : ℝ} (hd : 0 < d) {μ1 : ℝ} (hμ1 : IsObliquePrincipalEigenvalue Ω (fun _ => d • (1 : Matrix
        (Fin N) (Fin N) ℝ)) 0 m (fun x => -inwardUnitNormal Ω x) 0 μ1) :
    (∃ θ : EuclideanSpace ℝ (Fin N) → ℝ, (IsObliqueClassicalSubequilibrium Ω (fun _ => d • (1 :
        Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x -
            s)) θ ∧
        IsObliqueClassicalSuperequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun
            x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) θ) ∧
      (∀ x ∈ closure Ω, 0 ≤ θ x) ∧ ∃ x ∈ Ω, θ x ≠ 0) ↔ μ1 < 0 :=
  ReactionDiffusionLib.LamLou.Internal.Ch05.lamlou_prop_5_2_1_internal hΩ hα hα1 hm hd hμ1

end ReactionDiffusionLib.Proof

end
