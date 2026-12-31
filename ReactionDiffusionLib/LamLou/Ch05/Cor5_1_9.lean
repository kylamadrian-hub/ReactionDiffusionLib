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
import ReactionDiffusionLib.Proof.LamLou_5_1_9

/-!
# Bounds by sub- and superequilibria (Lam–Lou, Corollary 5.1.9)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Corollary
5.1.9, p. 98.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_cor_5_1_9`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Corollary 5.1.9,
  p. 98.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Set Filter Topology MeasureTheory TauCeti.PDE
open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Corollary 5.1.9** (p. 98). In the book: assume (5.7) has exactly one positive
equilibrium `θ`, and that `θ` is globally asymptotically stable among all nonnegative,
nontrivial solutions of (5.1), i.e. `lim_{t→∞} sup_{x∈Ω} |u(x, t) − θ(x)| = 0` for each such
solution `u`. Then 1. `θ(x) ≥ θ̲(x)` in `Ω` for every nonnegative subequilibrium `θ̲`, classical
or generalized; 2. `θ(x) ≤ θ̄(x)` in `Ω` for every positive superequilibrium `θ̄`, classical or
generalized.

Encoding.
* Standing setting of §5.1; `F` satisfies (5.4) of Theorem 5.1.2 as printed, `0 ≤ s_i ≤ R`
  (only nonnegative solutions are studied).
* Positive equilibrium: classical (Definition 5.1.5) with `inf_Ω θ > 0`; uniqueness among
  positive equilibria, as equality in `Ω`.
* "Nonnegative, nontrivial solution": nonnegative classical solution on `Ω̄ × [0, ∞)` (as in
  Proposition 5.1.6 (2)) with `u(·, 0) ≢ 0` in `Ω`. Global existence of a nonnegative
  solution for every `0 ≤ u_0 ≢ 0` in `C(Ω̄)` is part of the hypothesis (the book takes for
  granted a priori bounds that give global existence for all nonnegative initial data).
  Uniform convergence on `Ω` is the printed `sup_{x∈Ω}`.
* `θ̲, θ̄ ∈ C(Ω̄)`; "positive" `θ̄ > 0` on `Ω̄`. -/
theorem lamlou_cor_5_1_9 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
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
    {θ : EuclideanSpace ℝ (Fin N) → ℝ} (hθ : (IsObliqueClassicalSubequilibrium Ω a b c p p0 (fun x s
        _ => F x s) θ ∧
        IsObliqueClassicalSuperequilibrium Ω a b c p p0 (fun x s _ => F x s) θ))
    (hθ_pos : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Ω, δ ≤ θ x)
    (hθ_unique : ∀ θ' : EuclideanSpace ℝ (Fin N) → ℝ, (IsObliqueClassicalSubequilibrium Ω a b c p p0
        (fun x s _ => F x s) θ' ∧
        IsObliqueClassicalSuperequilibrium Ω a b c p p0 (fun x s _ => F x s) θ') →
      (∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Ω, δ ≤ θ' x) → ∀ x ∈ Ω, θ' x = θ x)
    (hθ_gas : (∀ u₀ : EuclideanSpace ℝ (Fin N) → ℝ, ContinuousOn u₀ (closure Ω) →
      (∀ x ∈ closure Ω, 0 ≤ u₀ x) → (∃ x ∈ Ω, u₀ x ≠ 0) →
      ∃ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, ((∀ X ∈ closure Ω ×ˢ Ici 0, 0 ≤ u X) ∧
          ContinuousOn u (closure Ω ×ˢ Ici 0) ∧ ∀ T : ℝ, 0 < T →
            IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1) (fun X
                => c X.1) (fun X s _ => F X.1 s) u ∧
            IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1) (fun
                X => c X.1) (fun X s _ => F X.1 s) u ∧
            IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1) (fun X =>
                p0 X.1) (fun _ => 0) u ∧
            IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1) (fun X
                => p0 X.1) (fun _ => 0) u) ∧
        ∀ x ∈ closure Ω, u (x, 0) = u₀ x) ∧
    ∀ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, ((∀ X ∈ closure Ω ×ˢ Ici 0, 0 ≤ u X) ∧
        ContinuousOn u (closure Ω ×ˢ Ici 0) ∧ ∀ T : ℝ, 0 < T →
          IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1) (fun X =>
              c X.1) (fun X s _ => F X.1 s) u ∧
          IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1) (fun X
              => c X.1) (fun X s _ => F X.1 s) u ∧
          IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1) (fun X =>
              p0 X.1) (fun _ => 0) u ∧
          IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1) (fun X =>
              p0 X.1) (fun _ => 0) u) →
      ((∀ x ∈ closure Ω, 0 ≤ u (x, 0)) ∧ ∃ x ∈ Ω, u (x, 0) ≠ 0) →
      TendstoUniformlyOn (fun t x => u (x, t)) θ atTop Ω) :
    (∀ θl : EuclideanSpace ℝ (Fin N) → ℝ, ContinuousOn θl (closure Ω) → (∀ x ∈ closure Ω, 0 ≤ θl x)
        →
      (IsObliqueClassicalSubequilibrium Ω a b c p p0 (fun x s _ => F x s) θl ∨
        IsObliqueGenSubequilibrium Ω a b c p p0 (fun x s _ => F x s) θl) →
      ∀ x ∈ Ω, θl x ≤ θ x) ∧
    (∀ θu : EuclideanSpace ℝ (Fin N) → ℝ, ContinuousOn θu (closure Ω) → (∀ x ∈ closure Ω, 0 < θu x)
        →
      (IsObliqueClassicalSuperequilibrium Ω a b c p p0 (fun x s _ => F x s) θu ∨
        IsObliqueGenSuperequilibrium Ω a b c p p0 (fun x s _ => F x s) θu) →
      ∀ x ∈ Ω, θ x ≤ θu x) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_cor_5_1_9
      hset hα hα1 ha hb hc hp hp0 hβ hF hθ hθ_pos hθ_unique hθ_gas
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
