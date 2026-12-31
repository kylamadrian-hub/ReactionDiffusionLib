/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Comparison.Eigenvalue
public import ReactionDiffusionLib.LamLou.Internal.Comparison.Equality
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Lam–Lou, Lemmas 1.3.12 and 1.3.13, assembled

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, pp. 19–20.

Unconditionally (in the standing setting; the Hölder assumptions of p. 19 are not used):
* Lemma 1.3.12: `μ̲ ≤ μ_1`, and `μ_1 = μ̲` if `w` is a classical eigenfunction
  (`le_principal_of_genSuper`, `eq_of_classical`);
* Lemma 1.3.13: `μ_1 ≤ μ̄`, and `μ_1 = μ̄` if `w` is a classical eigenfunction
  (`principal_le_of_genSub`, `lem_1_3_13_eq_of_classical`).

The remaining implications "`μ_1 = μ̲` ⇒ `w` is a classical solution" need the principal
eigenfunction to be of class `C²` in `Ω` (Lam–Lou, p. 19: "so that the principal eigenfunction
`φ ∈ C^{2+α}(Ω̄)` thanks to the Schauder theory"). The full statements are proved here under that
regularity as an explicit hypothesis `hreg` (`lem_1_3_12_of_reg`, `lem_1_3_13_of_reg`); `hreg`
is the interior Schauder regularity of strong solutions with Hölder coefficients
(Gilbarg–Trudinger, Theorem 9.19).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Comparison

open MeasureTheory Metric Set Filter Topology TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
open scoped ENNReal RealInnerProductSpace ContDiff NNReal

variable {n : ℕ}

/-- **Lam–Lou, Lemma 1.3.13, equality from a classical eigenfunction.** -/
theorem lem_1_3_13_eq_of_classical {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c p0 : EuclideanSpace ℝ (Fin n) → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0)
    {μ1 : ℝ} (hμ1 : IsObliquePrincipalEigenvalue Ω a b c p p0 μ1)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hw_nonneg : ∀ x ∈ closure Ω, 0 ≤ w x) (hw_ne : ∃ x ∈ closure Ω, w x ≠ 0)
    (hw : IsObliqueClassicalSolution Ω a b c p p0 μ w) : μ1 = μ :=
  eq_of_classical hset hμ1 (pos_of_classical hset hw hw_nonneg hw_ne) hw

/-- **Lam–Lou, Lemma 1.3.12, given the interior regularity `hreg` of the strong eigenfunctions
for `μ_1`** (the statement of `ReactionDiffusionLib.LamLou.lamlou_lem_1_3_12` with the extra
hypothesis `hreg`). -/
theorem lem_1_3_12_of_reg {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c p0 : EuclideanSpace ℝ (Fin n) → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0)
    {μ1 : ℝ} (hμ1 : IsObliquePrincipalEigenvalue Ω a b c p p0 μ1)
    (hreg : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
      IsObliqueStrongSolution Ω a b c p p0 ψ (fun x => μ1 * ψ x) → ContDiffOn ℝ 2 ψ Ω)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ} (hw_cont : ContinuousOn w (closure Ω))
    (hw_pos : ∀ x ∈ closure Ω, 0 < w x) (hw : IsObliqueGenSupersolution Ω Ω a b c p p0 μ w) :
    μ ≤ μ1 ∧ (μ1 = μ ↔ IsObliqueClassicalSolution Ω a b c p p0 μ w) := by
  refine ⟨le_principal_of_genSuper hset hμ1 hw_cont hw_pos hw, fun h => ?_,
    fun h => eq_of_classical hset hμ1 hw_pos h⟩
  subst h
  exact classical_of_eq_super hset hμ1 hreg hw_cont hw_pos hw

/-- **Lam–Lou, Lemma 1.3.13, given the interior regularity `hreg` of the strong eigenfunctions
for `μ_1`** (the statement of `ReactionDiffusionLib.LamLou.lamlou_lem_1_3_13` with the extra
hypothesis `hreg`). -/
theorem lem_1_3_13_of_reg {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c p0 : EuclideanSpace ℝ (Fin n) → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0)
    {μ1 : ℝ} (hμ1 : IsObliquePrincipalEigenvalue Ω a b c p p0 μ1)
    (hreg : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
      IsObliqueStrongSolution Ω a b c p p0 ψ (fun x => μ1 * ψ x) → ContDiffOn ℝ 2 ψ Ω)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ} (hw_cont : ContinuousOn w (closure Ω))
    (hw_nonneg : ∀ x ∈ closure Ω, 0 ≤ w x) (hw_ne : ∃ x ∈ closure Ω, w x ≠ 0)
    (hw : IsObliqueGenSubsolution Ω Ω a b c p p0 μ w) :
    μ1 ≤ μ ∧ (μ1 = μ ↔ IsObliqueClassicalSolution Ω a b c p p0 μ w) := by
  refine ⟨principal_le_of_genSub hset hμ1 hw_cont hw_nonneg hw_ne hw, fun h => ?_,
    fun h => lem_1_3_13_eq_of_classical hset hμ1 hw_nonneg hw_ne h⟩
  subst h
  exact classical_of_eq_sub hset hμ1 hreg hw_cont hw_nonneg hw_ne hw

end ReactionDiffusionLib.LamLou.Internal.Comparison

end
