/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch05Par.Extinction
public import ReactionDiffusionLib.LamLou.Internal.Ch05.Prop521
import ReactionDiffusionLib.LamLou.Internal.InteriorRegularity.Regularity

/-!
# Long-time behaviour of the diffusive logistic equation (Neumann, heterogeneous `g`)

For `u_t = dΔu + u (m(x) − g(x) u)` in `Ω × (0, ∞)`, `∂_n u = 0` on `∂Ω × (0, ∞)`, with `m, g`
`α`-Hölder and continuous on `Ω̄`, `g > 0` on `Ω̄`, and `μ_1` the principal eigenvalue of
`−dΔφ = mφ + μφ`, `∂_n φ = 0` (Lam–Lou, (5.12)):

* if `μ_1 < 0`, there is a positive classical equilibrium `θ` (unique by
  `Ch05.neumann_eq_of_isEquilibrium`) and every classical solution with `u(·, 0) ≥ 0`,
  `u(·, 0) ≢ 0` converges to `θ` uniformly on `Ω̄`;
* if `μ_1 ≥ 0`, every classical solution with `u(·, 0) ≥ 0` converges to `0` uniformly on `Ω̄`.

This is the form used by Lam–Li–Ni–Wang, (2.13) (`d = μ`, `m = β₀ + a`, `τ_1 = −μ_1`; the
maximal nonnegative steady state is `θ` if `τ_1 > 0` and `0` otherwise). Lam–Lou Theorem 5.2.2 is
the case `g ≡ 1`.

## Main statements

Namespace `ReactionDiffusionLib.LamLou.Internal.Ch05Par`:
* `neumann_tendstoUniformlyOn_of_principalEigenvalue_neg`
* `neumann_tendstoUniformlyOn_zero_of_principalEigenvalue_nonneg`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch05Par

open Filter Set Topology TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- **Persistence** (Neumann, heterogeneous `g`): if `μ_1 < 0`, a positive classical equilibrium
exists and attracts, uniformly on `Ω̄`, every classical solution with nonnegative nontrivial
initial data. -/
theorem neumann_tendstoUniformlyOn_of_principalEigenvalue_neg {Ω : Set E}
    (hΩ : IsSmoothConnectedDomain Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {d : ℝ} (hd : 0 < d)
    {m g : E → ℝ} (hm_c : ContinuousOn m (closure Ω)) (hm : ∃ K : ℝ≥0, HolderOnWith K α m Ω)
    (hg_c : ContinuousOn g (closure Ω)) (hg : ∃ K : ℝ≥0, HolderOnWith K α g Ω)
    (hg_pos : ∀ x ∈ closure Ω, 0 < g x) {μ1 : ℝ}
    (hμ1 : IsObliquePrincipalEigenvalue Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 m
      (fun x => -inwardUnitNormal Ω x) 0 μ1) (hneg : μ1 < 0) :
    ∃ θ : E → ℝ,
      IsObliqueClassicalSolution Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0
        (fun x => m x - g x * θ x) (fun x => -inwardUnitNormal Ω x) 0 0 θ ∧
      (∀ x ∈ closure Ω, 0 < θ x) ∧
      ∀ u : E × ℝ → ℝ, ContinuousOn u (closure Ω ×ˢ Ici 0) →
        (∀ T : ℝ, 0 < T →
          IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T)
            (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0
            (fun X s _ => s * (m X.1 - g X.1 * s)) u ∧
          IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T)
            (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0
            (fun X s _ => s * (m X.1 - g X.1 * s)) u ∧
          IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T)
            (fun X => -inwardUnitNormal Ω X.1) (fun _ => 0) (fun _ => 0) u ∧
          IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T)
            (fun X => -inwardUnitNormal Ω X.1) (fun _ => 0) (fun _ => 0) u) →
        (∀ x ∈ Ω, 0 ≤ u (x, 0)) → (∃ x ∈ Ω, u (x, 0) ≠ 0) →
        TendstoUniformlyOn (fun t x => u (x, t)) θ atTop (closure Ω) := by
  obtain ⟨θ, hθ, hpos⟩ := Ch05.neumann_exists_equilibrium hΩ hα hα1 hd hm_c hm hg_c hg hg_pos
    hμ1 hneg
  refine ⟨θ, hθ, hpos, fun u hu_c hu h0 hne => ?_⟩
  have hset := Ch05.isObliqueEllipticSetting_neumann hΩ hd (m := fun _ => 0) continuousOn_const
  exact tendstoUniformlyOn_of_equilibrium hset hm_c hg_c hg_pos hθ hpos hu_c hu h0 hne

/-- **Extinction** (Neumann, heterogeneous `g`): if `μ_1 ≥ 0`, every classical solution with
nonnegative initial data tends to `0` uniformly on `Ω̄`. -/
theorem neumann_tendstoUniformlyOn_zero_of_principalEigenvalue_nonneg {Ω : Set E}
    (hΩ : IsSmoothConnectedDomain Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {d : ℝ} (hd : 0 < d)
    {m g : E → ℝ} (hm_c : ContinuousOn m (closure Ω)) (hm : ∃ K : ℝ≥0, HolderOnWith K α m Ω)
    (hg_c : ContinuousOn g (closure Ω)) (hg_pos : ∀ x ∈ closure Ω, 0 < g x) {μ1 : ℝ}
    (hμ1 : IsObliquePrincipalEigenvalue Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 m
      (fun x => -inwardUnitNormal Ω x) 0 μ1) (hnn : 0 ≤ μ1) :
    ∀ u : E × ℝ → ℝ, ContinuousOn u (closure Ω ×ˢ Ici 0) →
      (∀ T : ℝ, 0 < T →
        IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T)
          (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0
          (fun X s _ => s * (m X.1 - g X.1 * s)) u ∧
        IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T)
          (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0
          (fun X s _ => s * (m X.1 - g X.1 * s)) u ∧
        IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T)
          (fun X => -inwardUnitNormal Ω X.1) (fun _ => 0) (fun _ => 0) u ∧
        IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T)
          (fun X => -inwardUnitNormal Ω X.1) (fun _ => 0) (fun _ => 0) u) →
      (∀ x ∈ Ω, 0 ≤ u (x, 0)) →
      TendstoUniformlyOn (fun t x => u (x, t)) (fun _ => 0) atTop (closure Ω) := by
  intro u hu_c hu h0
  have hsetm := Ch05.isObliqueEllipticSetting_neumann hΩ hd hm_c
  obtain ⟨φ, hφ, hφpos, -⟩ := hμ1
  have hφ2 := InteriorRegularity.contDiffOn_of_isObliqueStrongSolution hsetm hα hα1
    (fun i j => ⟨0, Ch05.holderOnWith_const _ _⟩) ⟨0, Ch05.holderOnWith_const _ _⟩ hm μ1 φ hφ
  have hcl := Comparison.classical_of_eq_mul hsetm hφ hφ2 hφ.1 (s := 1)
    fun x _ => (one_mul _).symm
  have hset := Ch05.isObliqueEllipticSetting_neumann hΩ hd (m := fun _ => 0) continuousOn_const
  exact tendstoUniformlyOn_zero_of_eigenfunction hset hm_c hg_c hg_pos hnn hcl hφpos hu_c
    (fun T hT => ⟨(hu T hT).2.1, (hu T hT).2.2.2, (hu T hT).1, (hu T hT).2.2.1⟩) h0

end ReactionDiffusionLib.LamLou.Internal.Ch05Par

end
