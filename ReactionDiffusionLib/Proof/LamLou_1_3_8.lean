/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
import ReactionDiffusionLib.LamLou.Internal.MaxPrinciple13.Basic
import ReactionDiffusionLib.Proof.LamLou_1_3_6

/-!
# Provider of Lam–Lou, Remark 1.3.8 (the weighted eigenvalue problem (1.24))

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_rem_1_3_8`. Exports
`ReactionDiffusionLib.Proof.lamlou_rem_1_3_8` with exactly the type of that statement.

Proof: the coefficients `(β⁻¹ a, β⁻¹ b, β⁻¹ c)` satisfy the standing setting
(`LamLou.Internal.MaxPrinciple13.setting_inv_smul`: continuity on `Ω̄` since `β > 0` is
continuous there, and ellipticity with constant `λ_0 / max_{Ω̄} β`), and `p`, `p_0` are unchanged,
so Theorem 1.3.6 (`ReactionDiffusionLib.Proof.lamlou_thm_1_3_6`) applies.

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Remark 1.3.8, p. 16; Problem 1.4.3, p. 29.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou
open scoped NNReal

/-- **Lam–Lou, Remark 1.3.8** (provider): the weighted problem `L φ = μ β φ`, `B φ = 0` has a
principal eigenvalue. -/
theorem lamlou_rem_1_3_8 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0)
    (hp : ∃ K : ℝ≥0, LipschitzOnWith K p (frontier Ω))
    (hp0 : ∃ K : ℝ≥0, LipschitzOnWith K p0 (frontier Ω))
    {β : EuclideanSpace ℝ (Fin N) → ℝ} (hβ_cont : ContinuousOn β (closure Ω))
    (hβ_pos : ∀ x ∈ closure Ω, 0 < β x) :
    ∃ μ1 : ℝ, IsObliquePrincipalEigenvalue Ω (fun x => (β x)⁻¹ • a x) (fun x => (β x)⁻¹ • b x)
      (fun x => (β x)⁻¹ * c x) p p0 μ1 :=
  lamlou_thm_1_3_6 (Internal.MaxPrinciple13.setting_inv_smul hset hβ_cont hβ_pos) hp hp0

end ReactionDiffusionLib.Proof

end
