/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.Order.Basic
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch03.IsObliqueSystemWeakPrincipalEigenvalue
public import ReactionDiffusionLib.LamLou.Ch03.IsPerronFrobeniusEigenvalue
import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.SmallDiffusionLimit

/-!
# Provider of the small-diffusion limit of the principal eigenvalue (Lam–Lou, Thm 3.2.8)

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_thm_3_2_8`. Exports
`ReactionDiffusionLib.Proof.lamlou_thm_3_2_8` with exactly the type of that statement.

Proof: `LamLou.Internal.Ch03Sys.sys_thm_3_2_8`, from the uniform lower and upper bounds
`sys_lower_bound`, `sys_upper_bound` for the principal eigenvalue.

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem 3.2.8, p. 65.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou
open Filter Topology
open scoped NNReal

/-- Provider of `ReactionDiffusionLib.LamLou.lamlou_thm_3_2_8`. -/
theorem lamlou_thm_3_2_8 {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {p : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ}
    {C : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ}
    (hset : ∀ k, IsObliqueEllipticSetting Ω (fun _ => 1) 0 (fun _ => 0) (p k) (p0 k))
    (hC : ContinuousOn C (closure Ω))
    (hp : ∀ k, ∃ L : ℝ≥0, LipschitzOnWith L (p k) (frontier Ω))
    (hp0 : ∀ k, ∃ L : ℝ≥0, LipschitzOnWith L (p0 k) (frontier Ω))
    (hcoop : ∀ k l, k ≠ l → ∀ x ∈ Ω, 0 ≤ C x k l) {lam1 : (Fin K → ℝ) → ℝ}
    (hlam1 : ∀ d : Fin K → ℝ, (∀ k, 0 < d k) →
      IsObliqueSystemWeakPrincipalEigenvalue Ω
        (fun k _ => d k • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 C p p0 (lam1 d))
    {Λ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hΛ : ∀ x ∈ closure Ω, IsPerronFrobeniusEigenvalue (C x) (Λ x)) {M : ℝ}
    (hM : IsLUB (Λ '' closure Ω) M) :
    Tendsto lam1 (𝓝[{d | ∀ k, 0 < d k}] 0) (𝓝 (-M)) :=
  LamLou.Internal.Ch03Sys.sys_thm_3_2_8 hset hC hp hp0 hcoop hlam1 hΛ hM

end ReactionDiffusionLib.Proof

end
