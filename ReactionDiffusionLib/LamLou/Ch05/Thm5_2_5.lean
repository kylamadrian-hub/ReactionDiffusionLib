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
import ReactionDiffusionLib.Proof.LamLou_5_2_5

/-!
# Small and large diffusion limits (Lam–Lou, Theorem 5.2.5)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem 5.2.5,
p. 104.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_thm_5_2_5`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem 5.2.5,
  p. 104.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Set Filter Topology MeasureTheory TauCeti.PDE
open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Theorem 5.2.5** (p. 104). In the book: let `θ_d` denote the unique positive
equilibrium of (5.11) when it exists. (1) If `m > 0` somewhere, `θ_d` exists for every
`0 < d ≪ 1` and `lim_{d→0} θ_d = m_+`. (2) If `∫_Ω m dx > 0`, `θ_d` exists for every `d > 0`
and `lim_{d→∞} θ_d = ⨍_Ω m dx`.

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
* "Exists": a positive classical equilibrium exists (it is unique by Theorem 5.2.2). The limits
  are read uniformly on `Ω`, for every choice `d ↦ θ_d` of
  positive equilibria;
  `m_+ = max(m, 0)`; `⨍_Ω m = (1/|Ω|) ∫_Ω m`; `d → 0` is `𝓝[>] 0`. -/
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
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_thm_5_2_5 hΩ hα hα1 hm
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
