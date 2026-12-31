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
import ReactionDiffusionLib.LamLou.Internal.Ch05b.Cor526main

/-!
# Provider of Lam–Lou, Corollary 5.2.6

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_cor_5_2_6`.
Exports `ReactionDiffusionLib.Proof.lamlou_cor_5_2_6` with exactly the type of that statement.

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Chapter 5,
Corollary 5.2.6.
Proof: `ReactionDiffusionLib.LamLou.Internal.Ch05b.lamlou_cor_5_2_6_internal`.
-/

public section

namespace ReactionDiffusionLib.Proof

open Set Filter Topology MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal

theorem lamlou_cor_5_2_6 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsSmoothConnectedDomain
    Ω)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {m : EuclideanSpace ℝ (Fin N) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m Ω)
    (hm_nonneg : ∀ x ∈ Ω, 0 ≤ m x) (hm_ne : ∃ x ∈ Ω, m x ≠ 0)
    (hm_nc : ∃ x ∈ Ω, ∃ y ∈ Ω, m x ≠ m y)
    {θ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (hθ : ∀ d : ℝ, 0 < d → (IsObliqueClassicalSubequilibrium
        Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun x => -inwardUnitNormal Ω x) 0 (fun
            x s _ => s * (m x - s)) (θ d) ∧
        IsObliqueClassicalSuperequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun
            x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) (θ d)) ∧ (∃ δ : ℝ, 0 < δ ∧ ∀
                x ∈ Ω, δ ≤ θ d x)) :
    (∀ d : ℝ, 0 < d → (∫ x in Ω, m x) < ∫ x in Ω, θ d x) ∧
    Tendsto (fun d => ∫ x in Ω, θ d x) (𝓝[>] 0) (𝓝 (∫ x in Ω, m x)) ∧
    Tendsto (fun d => ∫ x in Ω, θ d x) atTop (𝓝 (∫ x in Ω, m x)) :=
  Internal.Ch05b.lamlou_cor_5_2_6_internal hΩ hα hα1 hm hm_nonneg hm_ne hm_nc hθ

end ReactionDiffusionLib.Proof

end
