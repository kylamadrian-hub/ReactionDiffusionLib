/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch03.IsObliqueSystemPrincipalEigenvalue
import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.PrincipalGap

/-!
# Provider of the strong principal eigenvalue of cooperative systems (Lam–Lou, Thm 3.2.5)

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_thm_3_2_5`. Exports
`ReactionDiffusionLib.Proof.lamlou_thm_3_2_5` with exactly the type of that statement.

Proof: `LamLou.Internal.Ch03Sys.sys_thm_3_2_5`. Items 1, 3, 4 come from the coupled resolvent
and the strong Krein–Rutman theorem; the uniform spectral gap of item 2 comes from the system
form of the argument (1.26)–(1.30) of Theorem 1.3.6 and a bound on imaginary parts of
eigenvalues in vertical strips.

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem 3.2.5, p. 64.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou
open scoped NNReal

/-- Provider of `ReactionDiffusionLib.LamLou.lamlou_thm_3_2_5`. -/
theorem lamlou_thm_3_2_5 {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {a : Fin K → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ}
    {C : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ} (hK : 1 ≤ K)
    (hset : ∀ k, IsObliqueEllipticSetting Ω (a k) (b k) (fun _ => 0) (p k) (p0 k))
    (hC : ContinuousOn C (closure Ω))
    (hp : ∀ k, ∃ L : ℝ≥0, LipschitzOnWith L (p k) (frontier Ω))
    (hp0 : ∀ k, ∃ L : ℝ≥0, LipschitzOnWith L (p0 k) (frontier Ω))
    (hcoop : ∀ k l, k ≠ l → ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Ω, ε ≤ C x k l) :
    ∃ lam1 : ℝ, IsObliqueSystemPrincipalEigenvalue Ω a b C p p0 lam1 :=
  LamLou.Internal.Ch03Sys.sys_thm_3_2_5 hK hset hC hp hp0 hcoop

end ReactionDiffusionLib.Proof

end
