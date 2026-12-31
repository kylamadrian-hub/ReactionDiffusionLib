/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSubequilibrium
public import ReactionDiffusionLib.LamLou.Ch03.IsObliqueSystemPrincipalEigenvalue
import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.SysLemmas

/-!
# Provider of the upper bound for the principal eigenvalue (Lam–Lou, Lemma 3.2.10)

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_lem_3_2_10`. Exports
`ReactionDiffusionLib.Proof.lamlou_lem_3_2_10` with exactly the type of that statement.

Proof: `LamLou.Internal.Ch03Sys.sys_lem_3_2_10`: the generalized subsolution gives local
comparison data (`isSubDatumAt_of_genSubequilibrium`), and `sys_le_of_subDatum` compares with
the principal eigenvalue.

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Lemma 3.2.10, p. 66.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou
open scoped NNReal

/-- Provider of `ReactionDiffusionLib.LamLou.lamlou_lem_3_2_10`. -/
theorem lamlou_lem_3_2_10 {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {a : Fin K → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ}
    {C : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ} (hK : 1 ≤ K)
    (hset : ∀ k, IsObliqueEllipticSetting Ω (a k) (b k) (fun _ => 0) (p k) (p0 k))
    (hC : ContinuousOn C (closure Ω))
    (hp : ∀ k, ∃ L : ℝ≥0, LipschitzOnWith L (p k) (frontier Ω))
    (hp0 : ∀ k, ∃ L : ℝ≥0, LipschitzOnWith L (p0 k) (frontier Ω))
    (hcoop : ∀ k l, k ≠ l → ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Ω, ε ≤ C x k l) {lam1 : ℝ}
    (hlam1 : IsObliqueSystemPrincipalEigenvalue Ω a b C p p0 lam1)
    {w : Fin K → EuclideanSpace ℝ (Fin N) → ℝ} {lam : ℝ}
    (hw_cont : ∀ k, ContinuousOn (w k) (closure Ω))
    (hw_nonneg : ∀ k, ∀ x ∈ closure Ω, 0 ≤ w k x) (hw_ne : ∃ k, ∃ x ∈ closure Ω, w k x ≠ 0)
    (hw : ∀ k, IsObliqueGenSubequilibrium Ω (a k) (b k) (fun _ => 0) (p k) (p0 k)
      (fun x _ _ => ∑ l, C x k l * w l x + lam * w k x) (w k)) :
    lam1 ≤ lam :=
  LamLou.Internal.Ch03Sys.sys_lem_3_2_10 hK hset hC hp hp0 hcoop hlam1 hw_cont hw_nonneg hw_ne hw

end ReactionDiffusionLib.Proof

end
