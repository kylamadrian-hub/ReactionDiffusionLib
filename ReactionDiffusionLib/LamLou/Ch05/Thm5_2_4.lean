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
import ReactionDiffusionLib.Proof.LamLou_5_2_4

/-!
# Critical diffusion rate (Lam–Lou, Theorem 5.2.4)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem 5.2.4,
p. 103.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_thm_5_2_4`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem 5.2.4,
  p. 103.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Set Filter Topology MeasureTheory TauCeti.PDE
open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Theorem 5.2.4** (p. 103). In the book: for the time-dependent problem (5.11) with
a nonconstant intrinsic growth rate `m ∈ C(Ω̄)`: 1. if `∫_Ω m dx ≥ 0`, then for every `d > 0`
(5.11) has a unique positive equilibrium `θ_d`, which is "globally asymptotically stable among
all nonnegative, nontrivial solutions"; 2. if `max_Ω̄ m ≤ 0`, then `u(x, t) → 0` as `t → ∞` for
every nonnegative solution `u`; 3. if `∫_Ω m dx < 0` and `max_Ω̄ m > 0`, then for some critical
diffusion rate `d̂ ∈ (0, ∞)` the conclusion of part 1 holds for `d ∈ (0, d̂)` and that of part 2
for `d ∈ [d̂, ∞)`.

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
* Solutions of (5.11): classical solutions on `Ω̄ × [0, ∞)` (as in
  Proposition 5.1.6 (2)); "globally asymptotically stable among all nonnegative, nontrivial
  solutions" as in Corollary 5.1.9: `sup_Ω |u(·, t) − θ| → 0` (uniform convergence on `Ω`).
* `m ∈ C^α(Ω̄)` as in (5.11) (the theorem says `m ∈ C(Ω̄)`; (5.11) is the
  standing hypothesis). "Nonconstant":
  `m(x) ≠ m(y)` for some `x, y ∈ Ω`. `max_Ω̄ m ≤ 0` as `m ≤ 0` in `Ω`; `max_Ω̄ m > 0` as `m > 0`
  somewhere in `Ω` (equivalent for the continuous extension). Part 2: `u(·, 0) ≥ 0` on `Ω̄`,
  convergence uniform on `Ω`. -/
theorem lamlou_thm_5_2_4 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsSmoothConnectedDomain
    Ω)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {m : EuclideanSpace ℝ (Fin N) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m Ω)
    (hm_nc : ∃ x ∈ Ω, ∃ y ∈ Ω, m x ≠ m y) :
    (0 ≤ ∫ x in Ω, m x → ∀ d : ℝ, 0 < d →
      ∃ θ : EuclideanSpace ℝ (Fin N) → ℝ, (IsObliqueClassicalSubequilibrium Ω (fun _ => d • (1 :
          Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x -
              s)) θ ∧
        IsObliqueClassicalSuperequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun
            x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) θ) ∧ (∃ δ : ℝ, 0 < δ ∧ ∀ x ∈
                Ω, δ ≤ θ x) ∧
        (∀ θ' : EuclideanSpace ℝ (Fin N) → ℝ, (IsObliqueClassicalSubequilibrium Ω (fun _ => d • (1 :
            Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x
                - s)) θ' ∧
        IsObliqueClassicalSuperequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun
            x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) θ') →
          (∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Ω, δ ≤ θ' x) → ∀ x ∈ closure Ω, θ' x = θ x) ∧
        ∀ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, (ContinuousOn u (closure Ω ×ˢ Ici 0) ∧ ∀ T : ℝ, 0 <
            T →
              IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) (fun _ => d • (1 : Matrix (Fin N) (Fin
                  N) ℝ)) 0 0 (fun X s _ => s * (m X.1 - s)) u ∧
              IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) (fun _ => d • (1 : Matrix (Fin N)
                  (Fin N) ℝ)) 0 0 (fun X s _ => s * (m X.1 - s)) u ∧
              IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T) (fun X =>
                  -inwardUnitNormal Ω X.1) (fun _ => 0) (fun _ => 0) u ∧
              IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T) (fun X =>
                  -inwardUnitNormal Ω X.1) (fun _ => 0) (fun _ => 0) u) →
          ((∀ x ∈ closure Ω, 0 ≤ u (x, 0)) ∧ ∃ x ∈ Ω, u (x, 0) ≠ 0) →
          TendstoUniformlyOn (fun t x => u (x, t)) θ atTop Ω) ∧
    ((∀ x ∈ Ω, m x ≤ 0) → ∀ d : ℝ, 0 < d →
      ∀ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, (ContinuousOn u (closure Ω ×ˢ Ici 0) ∧ ∀ T : ℝ, 0 < T
          →
            IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) (fun _ => d • (1 : Matrix (Fin N) (Fin N)
                ℝ)) 0 0 (fun X s _ => s * (m X.1 - s)) u ∧
            IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) (fun _ => d • (1 : Matrix (Fin N) (Fin
                N) ℝ)) 0 0 (fun X s _ => s * (m X.1 - s)) u ∧
            IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T) (fun X =>
                -inwardUnitNormal Ω X.1) (fun _ => 0) (fun _ => 0) u ∧
            IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T) (fun X =>
                -inwardUnitNormal Ω X.1) (fun _ => 0) (fun _ => 0) u) →
        (∀ x ∈ closure Ω, 0 ≤ u (x, 0)) →
        TendstoUniformlyOn (fun t x => u (x, t)) (fun _ => 0) atTop Ω) ∧
    ((∫ x in Ω, m x) < 0 → (∃ x ∈ Ω, 0 < m x) → ∃ dhat : ℝ, 0 < dhat ∧
      (∀ d : ℝ, 0 < d → d < dhat →
        ∃ θ : EuclideanSpace ℝ (Fin N) → ℝ, (IsObliqueClassicalSubequilibrium Ω (fun _ => d • (1 :
            Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x
                - s)) θ ∧
        IsObliqueClassicalSuperequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun
            x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) θ) ∧ (∃ δ : ℝ, 0 < δ ∧ ∀ x ∈
                Ω, δ ≤ θ x) ∧
          (∀ θ' : EuclideanSpace ℝ (Fin N) → ℝ, (IsObliqueClassicalSubequilibrium Ω (fun _ => d • (1
              : Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s *
                  (m x - s)) θ' ∧
        IsObliqueClassicalSuperequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun
            x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) θ') →
            (∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Ω, δ ≤ θ' x) → ∀ x ∈ closure Ω, θ' x = θ x) ∧
          ∀ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, (ContinuousOn u (closure Ω ×ˢ Ici 0) ∧ ∀ T : ℝ, 0
              < T →
                IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) (fun _ => d • (1 : Matrix (Fin N)
                    (Fin N) ℝ)) 0 0 (fun X s _ => s * (m X.1 - s)) u ∧
                IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) (fun _ => d • (1 : Matrix (Fin N)
                    (Fin N) ℝ)) 0 0 (fun X s _ => s * (m X.1 - s)) u ∧
                IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T) (fun X =>
                    -inwardUnitNormal Ω X.1) (fun _ => 0) (fun _ => 0) u ∧
                IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T) (fun X =>
                    -inwardUnitNormal Ω X.1) (fun _ => 0) (fun _ => 0) u) →
            ((∀ x ∈ closure Ω, 0 ≤ u (x, 0)) ∧ ∃ x ∈ Ω, u (x, 0) ≠ 0) →
            TendstoUniformlyOn (fun t x => u (x, t)) θ atTop Ω) ∧
      ∀ d : ℝ, dhat ≤ d →
        ∀ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, (ContinuousOn u (closure Ω ×ˢ Ici 0) ∧ ∀ T : ℝ, 0 <
            T →
              IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) (fun _ => d • (1 : Matrix (Fin N) (Fin
                  N) ℝ)) 0 0 (fun X s _ => s * (m X.1 - s)) u ∧
              IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) (fun _ => d • (1 : Matrix (Fin N)
                  (Fin N) ℝ)) 0 0 (fun X s _ => s * (m X.1 - s)) u ∧
              IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T) (fun X =>
                  -inwardUnitNormal Ω X.1) (fun _ => 0) (fun _ => 0) u ∧
              IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T) (fun X =>
                  -inwardUnitNormal Ω X.1) (fun _ => 0) (fun _ => 0) u) →
          (∀ x ∈ closure Ω, 0 ≤ u (x, 0)) →
          TendstoUniformlyOn (fun t x => u (x, t)) (fun _ => 0) atTop Ω) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_thm_5_2_4 hΩ hα hα1 hm hm_nc
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
