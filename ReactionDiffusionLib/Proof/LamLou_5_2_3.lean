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
import ReactionDiffusionLib.LamLou.Internal.Ch05Par.Rem523b

/-!
# Provider of Lam–Lou, Remark 5.2.3

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_rem_5_2_3`.
Exports `ReactionDiffusionLib.Proof.lamlou_rem_5_2_3` with exactly the type of that statement.

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Chapter 5,
Remark 5.2.3.
Proof: `ReactionDiffusionLib.LamLou.Internal.Ch05Par.lamlou_rem_5_2_3_internal`.
-/

public section

namespace ReactionDiffusionLib.Proof

open Set Filter Topology MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal

theorem lamlou_rem_5_2_3 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (ha : ∀ i j, ∃ K : ℝ≥0, HolderOnWith K α (fun x => a x i j) Ω)
    (hb : ∃ K : ℝ≥0, HolderOnWith K α b Ω) (hc : ∃ K : ℝ≥0, HolderOnWith K α c Ω)
    (hp : ContinuousOn p (closure Ω) ∧ ContDiffOn ℝ 1 p Ω ∧
      ∃ K : ℝ≥0, (∀ x ∈ Ω, ‖fderiv ℝ p x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ p) Ω)
    (hp0 : ContinuousOn p0 (closure Ω) ∧ ContDiffOn ℝ 1 p0 Ω ∧
      ∃ K : ℝ≥0, (∀ x ∈ Ω, ‖fderiv ℝ p0 x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ p0) Ω)
    {m : EuclideanSpace ℝ (Fin N) → ℝ} (hm : ∃ K : ℝ≥0, HolderOnWith K α m Ω)
    {μ1 : ℝ} (hμ1 : IsObliquePrincipalEigenvalue Ω a b (fun x => c x + m x) p p0 μ1) :
    (0 ≤ μ1 → ∀ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, (ContinuousOn u (closure Ω ×ˢ Ici 0) ∧ ∀ T :
        ℝ, 0 < T →
          IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1) (fun X =>
              c X.1) (fun X s _ => s * (m X.1 - s)) u ∧
          IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1) (fun X
              => c X.1) (fun X s _ => s * (m X.1 - s)) u ∧
          IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1) (fun X =>
              p0 X.1) (fun _ => 0) u ∧
          IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1) (fun X =>
              p0 X.1) (fun _ => 0) u) →
        (∀ x ∈ closure Ω, 0 ≤ u (x, 0)) →
        TendstoUniformlyOn (fun t x => u (x, t)) (fun _ => 0) atTop Ω) ∧
    (μ1 < 0 → ∃ θ : EuclideanSpace ℝ (Fin N) → ℝ, (IsObliqueClassicalSubequilibrium Ω a b c p p0
        (fun x s _ => s * (m x - s)) θ ∧
        IsObliqueClassicalSuperequilibrium Ω a b c p p0 (fun x s _ => s * (m x - s)) θ) ∧ (∃ δ : ℝ,
            0 < δ ∧ ∀ x ∈ Ω, δ ≤ θ x) ∧
      (∀ θ' : EuclideanSpace ℝ (Fin N) → ℝ, (IsObliqueClassicalSubequilibrium Ω a b c p p0 (fun x s
          _ => s * (m x - s)) θ' ∧
        IsObliqueClassicalSuperequilibrium Ω a b c p p0 (fun x s _ => s * (m x - s)) θ') →
        (∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Ω, δ ≤ θ' x) → ∀ x ∈ closure Ω, θ' x = θ x) ∧
      ∀ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, (ContinuousOn u (closure Ω ×ˢ Ici 0) ∧ ∀ T : ℝ, 0 < T
          →
            IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1) (fun X
                => c X.1) (fun X s _ => s * (m X.1 - s)) u ∧
            IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1) (fun
                X => c X.1) (fun X s _ => s * (m X.1 - s)) u ∧
            IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1) (fun X =>
                p0 X.1) (fun _ => 0) u ∧
            IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1) (fun X
                => p0 X.1) (fun _ => 0) u) →
        ((∀ x ∈ closure Ω, 0 ≤ u (x, 0)) ∧ ∃ x ∈ Ω, u (x, 0) ≠ 0) →
        TendstoUniformlyOn (fun t x => u (x, t)) θ atTop Ω) :=
  Internal.Ch05Par.lamlou_rem_5_2_3_internal hset hα hα1 ha hb hc hp hp0 hm hμ1

end ReactionDiffusionLib.Proof

end
