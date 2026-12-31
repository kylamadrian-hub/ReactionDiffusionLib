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
import ReactionDiffusionLib.Proof.LamLou_5_1_12

/-!
# Linear stability implies local stability (Lam–Lou, Proposition 5.1.12)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, (5.8),
Definition 5.1.11, Proposition 5.1.12, p. 99.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_prop_5_1_12`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, (5.8),
  Definition 5.1.11, Proposition 5.1.12, p. 99.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Set Filter Topology MeasureTheory TauCeti.PDE
open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Proposition 5.1.12** (p. 99). In the book: if an equilibrium `θ` of (5.1) is
linearly stable, then some `δ > 0` has the property that the solution `u(x, t)` of (5.1)
converges, `u(x, t) → θ(x)`, whenever `‖u(x, 0) − θ(x)‖ < δ`; in particular `θ` is an isolated
equilibrium.

Encoding.
* Standing setting of §5.1; `F` satisfies (5.4) of Theorem 5.1.2 as printed, `0 ≤ s_i ≤ R`
  (nonnegative solutions) and, for (5.8), `F(x, ·)` is differentiable with `F_u`
  continuous on `Ω̄ × ℝ`.
* (5.8) `ℒφ = F_u(x, θ)φ + μφ`, `ℬφ = 0` is (1.23) with `c` replaced by `c + F_u(x, θ(x))`;
  Definition 5.1.11: linearly stable iff its principal eigenvalue `μ_1 > 0`
  (`IsObliquePrincipalEigenvalue`, `μ_1` given).
* `θ` a classical equilibrium (Definition 5.1.5). `‖·‖` the sup norm over `Ω`; solutions on
  `Ω̄ × [0, ∞)` as in Proposition 5.1.6 (2) (not required to be nonnegative: the statement
  holds for all of them, `F` being `C¹` in `u`); `u(x, t) → θ(x)` for every `x ∈ Ω`.
* "Isolated": no other classical equilibrium `θ'` with `‖θ' − θ‖ < δ`. -/
theorem lamlou_prop_5_1_12 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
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
    (hF_diff : ∀ x ∈ closure Ω, Differentiable ℝ (F x))
    (hF_C1 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ => deriv (F z.1) z.2) (closure Ω ×ˢ
        univ))
    {θ : EuclideanSpace ℝ (Fin N) → ℝ} (hθ : (IsObliqueClassicalSubequilibrium Ω a b c p p0 (fun x s
        _ => F x s) θ ∧
        IsObliqueClassicalSuperequilibrium Ω a b c p p0 (fun x s _ => F x s) θ))
    {μ1 : ℝ} (hμ1 : IsObliquePrincipalEigenvalue Ω a b (fun x => c x + deriv (F x) (θ x)) p p0 μ1)
    (hstab : 0 < μ1) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, (ContinuousOn u (closure Ω ×ˢ Ici 0) ∧ ∀ T : ℝ, 0 < T
          →
          IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1) (fun X =>
              c X.1) (fun X s _ => F X.1 s) u ∧
          IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1) (fun X
              => c X.1) (fun X s _ => F X.1 s) u ∧
          IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1) (fun X =>
              p0 X.1) (fun _ => 0) u ∧
          IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1) (fun X =>
              p0 X.1) (fun _ => 0) u) →
        (∀ x ∈ Ω, |u (x, 0) - θ x| < δ) →
        ∀ x ∈ Ω, Tendsto (fun t => u (x, t)) atTop (𝓝 (θ x))) ∧
      ∀ θ' : EuclideanSpace ℝ (Fin N) → ℝ, (IsObliqueClassicalSubequilibrium Ω a b c p p0 (fun x s _
          => F x s) θ' ∧
        IsObliqueClassicalSuperequilibrium Ω a b c p p0 (fun x s _ => F x s) θ') →
        (∀ x ∈ Ω, |θ' x - θ x| < δ) → ∀ x ∈ Ω, θ' x = θ x :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_prop_5_1_12
      hset hα hα1 ha hb hc hp hp0 hβ hF hF_diff hF_C1 hθ hμ1 hstab
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
