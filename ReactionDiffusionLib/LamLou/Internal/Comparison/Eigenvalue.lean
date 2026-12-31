/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Comparison.Data
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
import ReactionDiffusionLib.LamLou.Internal.GenMaxPrinciple.Dichotomy

/-!
# Lam–Lou, Lemmas 1.3.12 and 1.3.13: the inequalities

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, pp. 19–20.
Lemma 1.3.12: a positive supersolution `w` of `L w ≥ μ̲ w`, `B w ≥ 0` (generalized sense)
gives `μ_1 ≥ μ̲`; Lemma 1.3.13: a nonnegative nontrivial subsolution of `L w ≤ μ̄ w`, `B w ≤ 0`
gives `μ_1 ≤ μ̄`. In the standing setting of Chapter 1 (no Hölder assumption is used here) these
are `le_of_isSuperDatumAt` and `le_of_isSubDatumAt` with the data of `isSuperDatumAt_of_gen`,
`isSubDatumAt_of_gen`. A positive classical solution of `L w = μ w`, `B w = 0` gives `μ = μ_1`
(`eq_of_classical`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Comparison.le_principal_of_genSuper`
* `ReactionDiffusionLib.LamLou.Internal.Comparison.principal_le_of_genSub`
* `ReactionDiffusionLib.LamLou.Internal.Comparison.eq_of_classical`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Comparison

open MeasureTheory Metric Set Filter Topology TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
open scoped ENNReal RealInnerProductSpace ContDiff NNReal

variable {n : ℕ}

/-- The standing setting in the form used by `le_of_isSuperDatumAt`. -/
theorem setting_data {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c p0 : EuclideanSpace ℝ (Fin n) → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0) :
    ∃ lam K : ℝ, 0 < lam ∧ (∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) ∧
      ∀ x ∈ Ω, (∀ i j, |a x i j| ≤ K) ∧ ‖b x‖ ≤ K ∧ |c x| ≤ K := by
  obtain ⟨hΩ, ha, hb, hc, ⟨lam, hlam, hell⟩, -, -⟩ := hset
  obtain ⟨K, hK⟩ := exists_coeff_bound (isSmoothConnectedDomain_iff.mp hΩ).1.isBounded ha hb hc
  exact ⟨lam, K, hlam, hell, fun x hx => hK x (subset_closure hx)⟩

/-- **Lam–Lou, Lemma 1.3.12, `μ_1 ≥ μ̲`.** -/
theorem le_principal_of_genSuper {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c p0 : EuclideanSpace ℝ (Fin n) → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0)
    {μ1 : ℝ} (hμ1 : IsObliquePrincipalEigenvalue Ω a b c p p0 μ1)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ} (hw_cont : ContinuousOn w (closure Ω))
    (hw_pos : ∀ x ∈ closure Ω, 0 < w x) (hw : IsObliqueGenSupersolution Ω Ω a b c p p0 μ w) :
    μ ≤ μ1 := by
  obtain ⟨lam, K, hlam, hell, hK⟩ := setting_data hset
  obtain ⟨φ, hφ, hφpos, -⟩ := hμ1
  have hΩo := (isSmoothConnectedDomain_iff.mp hset.1).1.isOpen
  exact le_of_isSuperDatumAt hset.1 hlam hell hK hset.2.2.2.2.2.1 hset.2.2.2.2.2.2 hφ hφpos
    hw_cont hw_pos fun x₀ _ =>
      isSuperDatumAt_of_gen hΩo hset.2.1 hset.2.2.1 hset.2.2.2.1 hw x₀

/-- **Lam–Lou, Lemma 1.3.13, `μ_1 ≤ μ̄`.** -/
theorem principal_le_of_genSub {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c p0 : EuclideanSpace ℝ (Fin n) → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0)
    {μ1 : ℝ} (hμ1 : IsObliquePrincipalEigenvalue Ω a b c p p0 μ1)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ} (hw_cont : ContinuousOn w (closure Ω))
    (hw_nonneg : ∀ x ∈ closure Ω, 0 ≤ w x) (hw_ne : ∃ x ∈ closure Ω, w x ≠ 0)
    (hw : IsObliqueGenSubsolution Ω Ω a b c p p0 μ w) :
    μ1 ≤ μ := by
  obtain ⟨lam, K, hlam, hell, hK⟩ := setting_data hset
  obtain ⟨φ, hφ, hφpos, -⟩ := hμ1
  have hΩo := (isSmoothConnectedDomain_iff.mp hset.1).1.isOpen
  exact le_of_isSubDatumAt hset.1 hlam hell hK hset.2.2.2.2.2.1 hset.2.2.2.2.2.2 hφ hφpos
    hw_cont hw_nonneg hw_ne fun x₀ _ =>
      isSubDatumAt_of_gen hΩo hset.2.1 hset.2.2.1 hset.2.2.2.1 hw x₀

/-- **A positive classical eigenfunction has the principal eigenvalue**: if `w > 0` on `Ω̄`
solves `L w = μ w`, `B w = 0` classically, then `μ = μ_1`. -/
theorem eq_of_classical {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c p0 : EuclideanSpace ℝ (Fin n) → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0)
    {μ1 : ℝ} (hμ1 : IsObliquePrincipalEigenvalue Ω a b c p p0 μ1)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ} (hw_pos : ∀ x ∈ closure Ω, 0 < w x)
    (hw : IsObliqueClassicalSolution Ω a b c p p0 μ w) :
    μ1 = μ := by
  obtain ⟨lam, K, hlam, hell, hK⟩ := setting_data hset
  obtain ⟨φ, hφ, hφpos, -⟩ := hμ1
  have hΩo := (isSmoothConnectedDomain_iff.mp hset.1).1.isOpen
  obtain ⟨x₁, hx₁⟩ := (isSmoothConnectedDomain_iff.mp hset.1).2.nonempty
  have h1 := le_of_isSuperDatumAt hset.1 hlam hell hK hset.2.2.2.2.2.1 hset.2.2.2.2.2.2 hφ
    hφpos hw.2.1 hw_pos fun x₀ _ => (isDatumAt_of_classical hΩo hw x₀).1
  have h2 := le_of_isSubDatumAt hset.1 hlam hell hK hset.2.2.2.2.2.1 hset.2.2.2.2.2.2 hφ
    hφpos hw.2.1 (fun x hx => (hw_pos x hx).le)
    ⟨x₁, subset_closure hx₁, (hw_pos x₁ (subset_closure hx₁)).ne'⟩
    fun x₀ _ => (isDatumAt_of_classical hΩo hw x₀).2
  linarith

end ReactionDiffusionLib.LamLou.Internal.Comparison

end
