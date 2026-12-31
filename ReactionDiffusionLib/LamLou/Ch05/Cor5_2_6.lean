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
import ReactionDiffusionLib.Proof.LamLou_5_2_6

/-!
# Total biomass (Lam–Lou, Corollary 5.2.6)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Corollary
5.2.6, (5.24), p. 105.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_cor_5_2_6`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Corollary 5.2.6,
  (5.24), p. 105.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Set Filter Topology MeasureTheory TauCeti.PDE
open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Corollary 5.2.6** (p. 105). In the book: if `m` is nonnegative and not identically
zero, then for every `d > 0`, (5.24)
`∫_Ω θ_d dx > ∫_Ω m dx = lim_{d→0+} ∫_Ω θ_d dx = lim_{d→∞} ∫_Ω θ_d dx`.

Encoding.
* (5.11) on a bounded domain with smooth boundary (`IsSmoothConnectedDomain`), `d > 0`,
  `m ∈ C^α(Ω̄)` (`α`-Hölder on `Ω`, as in Lemma 1.3.14): `ℒ = −dΔ` (`a = d I`, `b = 0`,
  `c = 0`), `F(x, s) = s(m(x) − s)`, Neumann `ℬ = n · ∇` (`p = n = −inwardUnitNormal Ω`,
  `p^0 = 0`).
* `μ_1`: the principal eigenvalue of (5.12) `−dΔφ = m φ + μφ`, `n · ∇φ = 0`, i.e. (1.23) with
  `c = m` (`IsObliquePrincipalEigenvalue`, given as a hypothesis as in Lemma 1.3.14).
* Equilibria: classical (Definition 5.1.5: classical sub- and superequilibrium,
  `C²(Ω) ∩ C¹(Ω̄)`); "positive": `inf_Ω θ > 0`; "nonnegative, nontrivial": `θ ≥ 0` on `Ω̄`,
  `θ ≢ 0` in `Ω`.
* `θ_d`: any choice `d ↦ θ_d` of positive equilibria (unique, by Theorem 5.2.2; they exist since
  `μ_1 < 0`, Theorem 5.2.4, part 1).
* Added hypothesis: `m` nonconstant, `m(x) ≠ m(y)` for some `x, y ∈ Ω` (for
  `m ≡ 1`, `θ_d ≡ 1` and the strict inequality fails). `m ≥ 0` in `Ω`, `m ≢ 0` in `Ω`. -/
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
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_cor_5_2_6 hΩ hα hα1 hm hm_nonneg hm_ne hm_nc hθ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
