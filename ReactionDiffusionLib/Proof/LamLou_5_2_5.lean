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
import ReactionDiffusionLib.LamLou.Internal.Ch05b.Thm525c

/-!
# Provider of Lam–Lou, Theorem 5.2.5

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_thm_5_2_5`.
Exports `ReactionDiffusionLib.Proof.lamlou_thm_5_2_5` with exactly the type of that statement.

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Chapter 5,
Theorem 5.2.5.
Proof: `ReactionDiffusionLib.LamLou.Internal.Ch05b.lamlou_thm_5_2_5_internal`.
-/

public section

namespace ReactionDiffusionLib.Proof

open Set Filter Topology MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal

theorem lamlou_thm_5_2_5 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsSmoothConnectedDomain
    Ω)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {m : EuclideanSpace ℝ (Fin N) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m Ω) :
    ((∃ x ∈ Ω, 0 < m x) → ∃ d₀ : ℝ, 0 < d₀ ∧
      (∀ d : ℝ, 0 < d → d < d₀ → ∃ θ : EuclideanSpace ℝ (Fin N) → ℝ,
          (IsObliqueClassicalSubequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun
              x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) θ ∧
        IsObliqueClassicalSuperequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun
            x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) θ) ∧ (∃ δ : ℝ, 0 < δ ∧ ∀ x ∈
                Ω, δ ≤ θ x)) ∧
      ∀ θ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ, (∀ d : ℝ, 0 < d → d < d₀ →
          (IsObliqueClassicalSubequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun
              x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) (θ d) ∧
        IsObliqueClassicalSuperequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun
            x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) (θ d)) ∧ (∃ δ : ℝ, 0 < δ ∧ ∀
                x ∈ Ω, δ ≤ θ d x)) →
        TendstoUniformlyOn θ (fun x => max (m x) 0) (𝓝[>] 0) Ω) ∧
    (0 < ∫ x in Ω, m x →
      (∀ d : ℝ, 0 < d → ∃ θ : EuclideanSpace ℝ (Fin N) → ℝ, (IsObliqueClassicalSubequilibrium Ω (fun
          _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun x => -inwardUnitNormal Ω x) 0 (fun x s _
              => s * (m x - s)) θ ∧
        IsObliqueClassicalSuperequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun
            x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) θ) ∧ (∃ δ : ℝ, 0 < δ ∧ ∀ x ∈
                Ω, δ ≤ θ x)) ∧
      ∀ θ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ, (∀ d : ℝ, 0 < d → (IsObliqueClassicalSubequilibrium Ω
          (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun x => -inwardUnitNormal Ω x) 0 (fun
              x s _ => s * (m x - s)) (θ d) ∧
        IsObliqueClassicalSuperequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun
            x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) (θ d)) ∧ (∃ δ : ℝ, 0 < δ ∧ ∀
                x ∈ Ω, δ ≤ θ d x)) →
        TendstoUniformlyOn θ (fun _ => ⨍ x in Ω, m x) atTop Ω) :=
  Internal.Ch05b.lamlou_thm_5_2_5_internal hΩ hα hα1 hm

end ReactionDiffusionLib.Proof

end
