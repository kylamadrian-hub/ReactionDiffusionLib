/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch03.IsObliqueSystemEigenvalue
import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.Principal

/-!
# Provider of the principal eigenvalue of a cooperative elliptic system (Lam–Lou, Thm 3.2.4)

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_thm_3_2_4`. Exports
`ReactionDiffusionLib.Proof.lamlou_thm_3_2_4` with exactly the type of that statement.

Proof: `LamLou.Internal.Ch03Sys.sys_exists_weak_principal`, by the resolvent route of
Theorem 1.3.6: the coupled resolvent `(𝓛 + k)⁻¹` of the cooperative system is compact and
positive with positive spectral radius, and the weak Krein–Rutman theorem gives `λ_1`.

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem 3.2.4, p. 63.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou
open scoped NNReal

/-- Provider of `ReactionDiffusionLib.LamLou.lamlou_thm_3_2_4`. -/
theorem lamlou_thm_3_2_4 {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {a : Fin K → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ}
    {C : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ} (hK : 1 ≤ K)
    (hset : ∀ k, IsObliqueEllipticSetting Ω (a k) (b k) (fun _ => 0) (p k) (p0 k))
    (hC : ContinuousOn C (closure Ω))
    (hp : ∀ k, ∃ L : ℝ≥0, LipschitzOnWith L (p k) (frontier Ω))
    (hp0 : ∀ k, ∃ L : ℝ≥0, LipschitzOnWith L (p0 k) (frontier Ω))
    (hcoop : ∀ k l, k ≠ l → ∀ x ∈ Ω, 0 ≤ C x k l) :
    ∃ lam1 : ℝ,
      (∃ φ : Fin K → EuclideanSpace ℝ (Fin N) → ℝ,
        (∃ k, ∃ x ∈ Ω, φ k x ≠ 0) ∧ (∀ k, ∀ x ∈ closure Ω, 0 ≤ φ k x) ∧
        ∀ k, IsObliqueStrongSolution Ω (a k) (b k) (fun _ => 0) (p k) (p0 k) (φ k)
          (fun x => ∑ l, C x k l * φ l x + lam1 * φ k x)) ∧
      ∀ μ : ℂ, IsObliqueSystemEigenvalue Ω a b C p p0 μ → lam1 ≤ μ.re :=
  LamLou.Internal.Ch03Sys.sys_exists_weak_principal hK hset hC hp hp0 hcoop

end ReactionDiffusionLib.Proof

end
