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
import ReactionDiffusionLib.LamLou.Internal.Ch05b.Prop516

/-!
# Provider of Lam–Lou, Proposition 5.1.6, finite T

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_prop_5_1_6_i`.
Exports `ReactionDiffusionLib.Proof.lamlou_prop_5_1_6_i` with exactly the type of that statement.

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Chapter 5,
Proposition 5.1.6, finite T.
Proof: `ReactionDiffusionLib.LamLou.Internal.Ch05b.lamlou_prop_5_1_6_i_internal`.
-/

public section

namespace ReactionDiffusionLib.Proof

open Set Filter Topology MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal

theorem lamlou_prop_5_1_6_i {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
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
    {F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} {β : ℝ} (hβ : 0 < β ∧ β < 1)
    (hF : ∀ R : ℝ, ∃ C₁ : ℝ, ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, ∀ s₁ ∈ Icc 0 R, ∀ s₂ ∈ Icc 0 R,
      |F x₁ s₁ - F x₂ s₂| ≤ C₁ * (‖x₁ - x₂‖ ^ β + |s₁ - s₂|))
    {T : ℝ} (hT : 0 < T) {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : (∀ X ∈ closure Ω ×ˢ Icc 0 T, 0 ≤ u X) ∧
      ContinuousOn u (closure Ω ×ˢ Icc 0 T) ∧
      IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1) (fun X => c
          X.1) (fun X s _ => F X.1 s) u ∧
      IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1) (fun X => c
          X.1) (fun X s _ => F X.1 s) u ∧
      IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1) (fun X => p0
          X.1) (fun _ => 0) u ∧
      IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1) (fun X => p0
          X.1) (fun _ => 0) u) :
    (IsObliqueGenSuperequilibrium Ω a b c p p0 (fun x s _ => F x s) (fun x => u (x, 0)) →
      ∀ x ∈ Ω, AntitoneOn (fun t => u (x, t)) (Icc 0 T)) ∧
    (IsObliqueGenSubequilibrium Ω a b c p p0 (fun x s _ => F x s) (fun x => u (x, 0)) →
      ∀ x ∈ Ω, MonotoneOn (fun t => u (x, t)) (Icc 0 T)) :=
  Internal.Ch05b.lamlou_prop_5_1_6_i_internal hset hα hα1 ha hb hc hp hp0 hβ hF hT hu

end ReactionDiffusionLib.Proof

end
