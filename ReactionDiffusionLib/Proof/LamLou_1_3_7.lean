/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
import ReactionDiffusionLib.LamLou.Ch01.Thm1_3_6

/-!
# Provider of Lam–Lou, Remark 1.3.7 (a positive eigenfunction determines the principal eigenvalue)

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_rem_1_3_7`. Exports
`ReactionDiffusionLib.Proof.lamlou_rem_1_3_7` with exactly the type of that statement.

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Remark
1.3.7: by Theorem 1.3.6, if `L w = μ_0 w` in `Ω`, `B w = 0` on `∂Ω` has a positive solution for
some `μ_0 ∈ ℝ`, then `μ_0` is the principal eigenvalue of (1.23).

Proof: Theorem 1.3.6 (`ReactionDiffusionLib.LamLou.lamlou_thm_1_3_6`) gives a principal
eigenvalue `μ_1`; by its item 4 the eigenvalue `μ_0`, which has the nonnegative nontrivial
eigenfunction `w`, equals `μ_1`.

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem
  1.3.6 and Remark 1.3.7, p. 15.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou TauCeti.PDE
open scoped NNReal

/-- **Lam–Lou, Remark 1.3.7** (p. 15): a positive strong solution of `L w = μ_0 w`, `B w = 0`
forces `μ_0` to be the principal eigenvalue. -/
theorem lamlou_rem_1_3_7 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0)
    (hp : ∃ K : ℝ≥0, LipschitzOnWith K p (frontier Ω))
    (hp0 : ∃ K : ℝ≥0, LipschitzOnWith K p0 (frontier Ω))
    {μ0 : ℝ} {w : EuclideanSpace ℝ (Fin N) → ℝ}
    (hw : IsObliqueStrongSolution Ω a b c p p0 w (fun x => μ0 * w x))
    (hw_pos : ∀ x ∈ Ω, 0 < w x) :
    IsObliquePrincipalEigenvalue Ω a b c p p0 μ0 := by
  obtain ⟨μ1, hμ1⟩ := lamlou_thm_1_3_6 hset hp hp0
  obtain ⟨x₁, hx₁⟩ := (isSmoothConnectedDomain_iff.mp hset.1).2.nonempty
  have hnonneg : ∀ x ∈ closure Ω, 0 ≤ w x := fun x hx =>
    ContinuousWithinAt.closure_le (f := fun _ => (0 : ℝ)) hx continuousWithinAt_const
      ((hw.1 x hx).mono subset_closure) fun y hy => (hw_pos y hy).le
  have heq : μ0 = μ1 :=
    hμ1.choose_spec.2.2.2.2.2 μ0 w hw hnonneg ⟨x₁, hx₁, (hw_pos x₁ hx₁).ne'⟩
  rw [heq]
  exact hμ1

end ReactionDiffusionLib.Proof

end
