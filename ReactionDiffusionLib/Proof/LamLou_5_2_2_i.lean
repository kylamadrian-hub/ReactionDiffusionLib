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
import ReactionDiffusionLib.LamLou.Internal.Ch05Par.Thm522

/-!
# Provider of Lam–Lou, Theorem 5.2.2, part 1

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_thm_5_2_2_i`.
Exports `ReactionDiffusionLib.Proof.lamlou_thm_5_2_2_i` with exactly the type of that statement.

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Chapter 5,
Theorem 5.2.2, part 1.
Proof: `ReactionDiffusionLib.LamLou.Internal.Ch05Par.lamlou_thm_5_2_2_i_internal`.
-/

public section

namespace ReactionDiffusionLib.Proof

open Set Filter Topology MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal

theorem lamlou_thm_5_2_2_i {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ :
    IsSmoothConnectedDomain Ω)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {m : EuclideanSpace ℝ (Fin N) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m Ω)
    {d : ℝ} (hd : 0 < d) {μ1 : ℝ} (hμ1 : IsObliquePrincipalEigenvalue Ω (fun _ => d • (1 : Matrix
        (Fin N) (Fin N) ℝ)) 0 m (fun x => -inwardUnitNormal Ω x) 0 μ1)
    (hμ1_nonneg : 0 ≤ μ1) :
    ∀ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, (ContinuousOn u (closure Ω ×ˢ Ici 0) ∧ ∀ T : ℝ, 0 < T →
          IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) (fun _ => d • (1 : Matrix (Fin N) (Fin N)
              ℝ)) 0 0 (fun X s _ => s * (m X.1 - s)) u ∧
          IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) (fun _ => d • (1 : Matrix (Fin N) (Fin N)
              ℝ)) 0 0 (fun X s _ => s * (m X.1 - s)) u ∧
          IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => -inwardUnitNormal
              Ω X.1) (fun _ => 0) (fun _ => 0) u ∧
          IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T) (fun X =>
              -inwardUnitNormal Ω X.1) (fun _ => 0) (fun _ => 0) u) →
      (∀ x ∈ closure Ω, 0 ≤ u (x, 0)) →
      TendstoUniformlyOn (fun t x => u (x, t)) (fun _ => 0) atTop Ω :=
  Internal.Ch05Par.lamlou_thm_5_2_2_i_internal hΩ hα hα1 hm hd hμ1 hμ1_nonneg

end ReactionDiffusionLib.Proof

end
