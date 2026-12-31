/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
import ReactionDiffusionLib.LamLou.Internal.ParamDependence.Drift1DDeriv

/-!
# Provider of Lam–Lou, Lemma 1.3.20

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_lem_1_3_20`. Exports
`ReactionDiffusionLib.Proof.lamlou_lem_1_3_20` with exactly the type of that statement.

Proof (Lam–Lou, p. 27, referring to Lemmas 8.3.6–8.3.7, pp. 190–191): with the weight
`W = e^{α'x/d}`, two integrations by parts give, for eigenpairs `(μ_1(α), ψ)` and
`(μ_1(α'), v)`, `(μ_1(α') − μ_1(α)) ∫ W v ψ = −(α' − α) ∫ W v ψ'`
(`Internal.ParamDependence.cross_identity`). The eigenfunction normalized at `0` depends
Lipschitz-continuously on `α` (Gronwall, `Internal.ParamDependence.exists_eigen_close`), so
`∂μ_1/∂α = −∫ e^{αx/d} ψψ' / ∫ e^{αx/d} ψ²`, which is positive since `ψ' < 0` in `(0, L)` for `c`
nonincreasing and nonconstant (Lemma 8.3.6, `Internal.ParamDependence.drift_eigen_deriv_neg`).

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Lemma 1.3.20,
  p. 27; Lemmas 8.3.6–8.3.7, pp. 190–191.
-/

public section

namespace ReactionDiffusionLib.Proof

open TauCeti.PDE ReactionDiffusionLib.LamLou

/-- **Lam–Lou, Lemma 1.3.20** (provider): for `Ω = (0, L)` and `c` nonconstant and nonincreasing,
the principal eigenvalue `μ_1(α)` of `dψ'' + αψ' + cψ + μ_1 ψ = 0`, `ψ'(0) = ψ'(L) = 0`, satisfies
`∂μ_1/∂α > 0`. -/
theorem lamlou_lem_1_3_20 {L d : ℝ} (hL : 0 < L) (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩ : Ω = {x | 0 < x 0 ∧ x 0 < L})
    {c : ℝ → ℝ} (hc_cont : ContinuousOn c (Set.Icc 0 L)) (hc_anti : AntitoneOn c (Set.Ioo 0 L))
    (hc_ne : ∃ x ∈ Set.Ioo 0 L, ∃ y ∈ Set.Ioo 0 L, c x ≠ c y)
    {μ1 : ℝ → ℝ}
    (hμ1 : ∀ α : ℝ, IsObliquePrincipalEigenvalue Ω
      (fun _ => d • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ => α • EuclideanSpace.single 0 1) (fun x => c (x 0))
      (fun x => -inwardUnitNormal Ω x) 0 (μ1 α)) :
    ∀ α : ℝ, DifferentiableAt ℝ μ1 α ∧ 0 < deriv μ1 α :=
  Internal.ParamDependence.lamlou_lem_1_3_20_internal hL hd hΩ hc_cont hc_anti hc_ne hμ1

end ReactionDiffusionLib.Proof

end
