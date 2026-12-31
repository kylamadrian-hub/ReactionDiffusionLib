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
import ReactionDiffusionLib.LamLou.Internal.Ch05b.Cor526s
import ReactionDiffusionLib.LamLou.Ch01.Prop1_3_19

/-!
# Lam–Lou, Corollary 5.2.6 (internal proof in the form of the statement)

"Suppose that `m` is nonnegative and not identically zero. Then for all `d > 0` it holds that
(5.24) `∫_Ω θ_d dx > ∫_Ω m dx = lim_{d→0+} ∫_Ω θ_d dx = lim_{d→∞} ∫_Ω θ_d dx`" (with `m`
nonconstant).

`lamlou_cor_5_2_6_internal` has the binders and the statement of
`ReactionDiffusionLib.LamLou.lamlou_cor_5_2_6` (not imported). Ingredients:
`Ch05b.integral_lt_integral_equilibrium` (Green's identity with the multiplier `1/θ_d`; `μ_1(d)
≤ −⨍ m < 0` by Proposition 1.3.19), `Ch05b.tendsto_integral_equilibrium_zero` (pointwise
small-diffusion limit, dominated convergence) and `Ch05b.tendsto_integral_equilibrium_atTop`
(Theorem 5.2.5(2)).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch05b.lamlou_cor_5_2_6_internal`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch05b

open Set Filter Topology MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal

/-- **Lam–Lou, Corollary 5.2.6** (p. 105), in the form of the statement
`lamlou_cor_5_2_6`. -/
theorem lamlou_cor_5_2_6_internal {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω)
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
    Tendsto (fun d => ∫ x in Ω, θ d x) atTop (𝓝 (∫ x in Ω, m x)) := by
  have hint := integral_pos_of_nonneg_of_ne hΩ hα hm hm_nonneg hm_ne
  have hA := setAverage_pos_of_integral_pos hΩ hint
  obtain ⟨μ1, hμ1⟩ := exists_neumann_mu1 hΩ hα hm
  have h19 := lamlou_prop_1_3_19 hΩ hα hα1 hm
  refine ⟨fun d hd => ?_, tendsto_integral_equilibrium_zero hΩ hα hm hm_nonneg hθ,
    tendsto_integral_equilibrium_atTop hΩ hα hα1 hm hm_nonneg hm_ne hθ⟩
  have hneg : μ1 d < 0 := by linarith [(h19.1 d hd _ (hμ1 d hd)).2]
  exact integral_lt_integral_equilibrium hΩ hα hα1 hm hm_nc hd (hμ1 d hd) hneg (hθ d hd).1
    (hθ d hd).2

end ReactionDiffusionLib.LamLou.Internal.Ch05b

end
