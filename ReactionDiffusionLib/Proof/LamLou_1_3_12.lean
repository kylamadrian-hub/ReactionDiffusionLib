/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.MetricSpace.Holder
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueClassicalSolution
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
import ReactionDiffusionLib.LamLou.Internal.Comparison.Lemmas
import ReactionDiffusionLib.LamLou.Internal.InteriorRegularity.Regularity

/-!
# Provider of Lam–Lou, Lemma 1.3.12 (positive supersolutions bound `μ_1` from below)

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_lem_1_3_12`. Exports
`ReactionDiffusionLib.Proof.lamlou_lem_1_3_12` with exactly the type of that statement.

* `μ̲ ≤ μ_1`: `ReactionDiffusionLib.LamLou.Internal.Comparison.le_principal_of_genSuper`;
* `w` classical eigenfunction ⇒ `μ_1 = μ̲`:
  `ReactionDiffusionLib.LamLou.Internal.Comparison.eq_of_classical`;
* `μ_1 = μ̲` ⇒ `w` classical eigenfunction:
  `ReactionDiffusionLib.LamLou.Internal.Comparison.lem_1_3_12_of_reg`, with the interior `C²`
  regularity of the strong eigenfunctions for `μ_1` (Gilbarg–Trudinger, Theorem 9.19; Lam–Lou,
  p. 19) from
  `ReactionDiffusionLib.LamLou.Internal.InteriorRegularity.contDiffOn_of_isObliqueStrongSolution`.

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Lemma
  1.3.12, pp. 19–20.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou
open scoped NNReal

/-- **Lam–Lou, Lemma 1.3.12** (p. 19). -/
theorem lamlou_lem_1_3_12 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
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
    (hw_pos : ∀ x ∈ closure Ω, 0 < w x) (hw : IsObliqueGenSupersolution Ω Ω a b c p p0 μ w) :
    μ ≤ μ1 ∧ (μ1 = μ ↔ IsObliqueClassicalSolution Ω a b c p p0 μ w) := by
  exact Internal.Comparison.lem_1_3_12_of_reg hset hμ1
    (Internal.InteriorRegularity.contDiffOn_of_isObliqueStrongSolution hset hα hα1 ha hb hc
      μ1) hw_cont hw_pos hw

end ReactionDiffusionLib.Proof

end
