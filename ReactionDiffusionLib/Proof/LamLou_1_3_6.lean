/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.DimZero
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Assembly
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.ImagBound

/-!
# Provider of Lam–Lou, Theorem 1.3.6 (principal eigenvalue, oblique boundary condition)

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_thm_1_3_6`.
Exports `ReactionDiffusionLib.Proof.lamlou_thm_1_3_6` with exactly the type of that statement.

* `N = 0`: `ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.lamlou_thm_1_3_6_dim_zero`.
* `N ≥ 1`: `ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.exists_principal_of_hb`
  (Krein–Rutman for the resolvent `(L + k)⁻¹` on `C(Ω̄)`, and (1.26)–(1.30) for item 2), with the
  bound on imaginary parts `setting_exists_im_bound` (parabolic estimate).

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem 1.3.6 and its proof, pp. 15–18.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou ReactionDiffusionLib.LamLou.Internal.PrincipalEigen
open scoped NNReal

/-- Lam–Lou, Theorem 1.3.6 (principal eigenvalue for the oblique problem) (provider). -/
theorem lamlou_thm_1_3_6 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0)
    (hp : ∃ K : ℝ≥0, LipschitzOnWith K p (frontier Ω))
    (hp0 : ∃ K : ℝ≥0, LipschitzOnWith K p0 (frontier Ω)) :
    ∃ μ1 : ℝ, IsObliquePrincipalEigenvalue Ω a b c p p0 μ1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact lamlou_thm_1_3_6_dim_zero hset
  · exact exists_principal_of_hb hset hN hp hp0 (setting_exists_im_bound hset hN hp hp0)

end ReactionDiffusionLib.Proof

end
