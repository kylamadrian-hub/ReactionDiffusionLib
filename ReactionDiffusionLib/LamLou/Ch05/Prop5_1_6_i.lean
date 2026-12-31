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
import ReactionDiffusionLib.Proof.LamLou_5_1_6_i

/-!
# Monotone solutions (Lam–Lou, Proposition 5.1.6, first part)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Proposition
5.1.6, p. 97.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_prop_5_1_6_i`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Proposition
  5.1.6, p. 97.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Set Filter Topology MeasureTheory TauCeti.PDE
open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Proposition 5.1.6, first part** (p. 97). In the book: if
`u ∈ C^{2,1}(Ω_T) ∩ C^{1,0}(Ω̄ × (0, T]) ∩ C(Ω̄_T)` is a classical solution of (5.1) whose
initial value `u_0` is a superequilibrium (resp. subequilibrium) in the generalized sense, then
`u` is nonincreasing (resp. nondecreasing) in `t`.

Encoding.
* Standing setting of §5.1 (as in Theorem 5.1.2); `F` satisfies (5.4) of Theorem 5.1.2
  as printed, `0 ≤ s_i ≤ R`, and `u ≥ 0` (only nonnegative solutions
  are studied, and the hypothesis on `F` of Theorem 5.1.2 is the standing
  one in §5.1 by context).
* Finite `T > 0` (the statement is split into finite `T` and `T = ∞`); the solution class of
  Corollary 1.2.4(1) (classical sub- and supersolution
  in `Ω_T`, `ℬu = 0` classically with `u ∈ C^{1,0}(Ω̄ × (0, T])`, `u ∈ C(Ω̄_T)`); `u_0 = u(·, 0)`;
  super/subequilibrium: Definition 1.2.2 with `f(x, s, ξ) = F(x, s)`.
* Conclusion for every `x ∈ Ω`, on `[0, T]` (as Corollary 1.2.4). -/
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
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_prop_5_1_6_i hset hα hα1 ha hb hc hp hp0 hβ hF hT hu
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
