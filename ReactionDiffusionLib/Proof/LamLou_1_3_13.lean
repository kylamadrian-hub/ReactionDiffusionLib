/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.MetricSpace.Holder
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueClassicalSolution
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
import ReactionDiffusionLib.LamLou.Internal.Comparison.Lemmas
import ReactionDiffusionLib.LamLou.Internal.InteriorRegularity.Regularity

/-!
# Provider of Lam–Lou, Lemma 1.3.13 (nonnegative subsolutions bound `μ_1` from above)

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_lem_1_3_13`. Exports
`ReactionDiffusionLib.Proof.lamlou_lem_1_3_13` with exactly the type of that statement.

* `μ_1 ≤ μ̄`: `ReactionDiffusionLib.LamLou.Internal.Comparison.principal_le_of_genSub`;
* `w` classical eigenfunction ⇒ `μ_1 = μ̄`:
  `ReactionDiffusionLib.LamLou.Internal.Comparison.lem_1_3_13_eq_of_classical`;
* `μ_1 = μ̄` ⇒ `w` classical eigenfunction:
  `ReactionDiffusionLib.LamLou.Internal.Comparison.lem_1_3_13_of_reg`, with the interior `C²`
  regularity of the strong eigenfunctions for `μ_1` (Gilbarg–Trudinger, Theorem 9.19; Lam–Lou,
  p. 19) from
  `ReactionDiffusionLib.LamLou.Internal.InteriorRegularity.contDiffOn_of_isObliqueStrongSolution`.

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Lemma
  1.3.13, p. 20.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou
open scoped NNReal

/-- **Lam–Lou, Lemma 1.3.13** (p. 20). -/
theorem lamlou_lem_1_3_13 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (ha : ∀ i j, ∃ K : ℝ≥0, HolderOnWith K α (fun x => a x i j) Ω)
    (hb : ∃ K : ℝ≥0, HolderOnWith K α b Ω) (hc : ∃ K : ℝ≥0, HolderOnWith K α c Ω)
    (_hp : ContinuousOn p (closure Ω) ∧ ContDiffOn ℝ 1 p Ω ∧
      ∃ K : ℝ≥0, (∀ x ∈ Ω, ‖fderiv ℝ p x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ p) Ω)
    (_hp0 : ContinuousOn p0 (closure Ω) ∧ ContDiffOn ℝ 1 p0 Ω ∧
      ∃ K : ℝ≥0, (∀ x ∈ Ω, ‖fderiv ℝ p0 x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ p0) Ω)
    {μ1 : ℝ} (hμ1 : IsObliquePrincipalEigenvalue Ω a b c p p0 μ1)
    {w : EuclideanSpace ℝ (Fin N) → ℝ} {μ : ℝ} (hw_cont : ContinuousOn w (closure Ω))
    (hw_nonneg : ∀ x ∈ closure Ω, 0 ≤ w x) (hw_ne : ∃ x ∈ closure Ω, w x ≠ 0)
    (hw : IsObliqueGenSubsolution Ω Ω a b c p p0 μ w) :
    μ1 ≤ μ ∧ (μ1 = μ ↔ IsObliqueClassicalSolution Ω a b c p p0 μ w) := by
  exact Internal.Comparison.lem_1_3_13_of_reg hset hμ1
    (Internal.InteriorRegularity.contDiffOn_of_isObliqueStrongSolution hset hα hα1 ha hb hc
      μ1) hw_cont hw_nonneg hw_ne hw

end ReactionDiffusionLib.Proof

end
