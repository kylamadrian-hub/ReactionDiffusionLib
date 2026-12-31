/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Comparison.Data
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
public import Mathlib.Topology.MetricSpace.Holder
import ReactionDiffusionLib.LamLou.Internal.GenMaxPrinciple.SmoothBall
import ReactionDiffusionLib.LamLou.Internal.StrongMax.Lemma135

/-!
# Monotonicity of the principal eigenvalue in the growth rate (Lam–Lou, Lemma 1.3.14)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, p. 20,
Lemma 1.3.14: "If `c ≤ c'` in `Ω`, then `μ_1(c) ≥ μ_1(c')`." Proof: "This follows from Lemma
1.3.12": the principal eigenfunction `φ'` for `c'` satisfies
`-dΔφ' - cφ' = μ_1(c')φ' + (c' - c)φ' ≥ μ_1(c')φ'`, so it is a positive supersolution for the
problem with `c`, and `le_of_isSuperDatumAt` applies (`isSuperDatumAt_of_strong`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Comparison.lem_1_3_14_main`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Comparison

open MeasureTheory Metric Set Filter Topology TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
open scoped ENNReal RealInnerProductSpace ContDiff NNReal

variable {n : ℕ}

/-- A Hölder function on a bounded nonempty set is bounded there. -/
theorem exists_abs_le_of_holderOnWith {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded Ω) {f : EuclideanSpace ℝ (Fin n) → ℝ} {C α : ℝ≥0}
    (hf : HolderOnWith C α f Ω) : ∃ K : ℝ, ∀ x ∈ Ω, |f x| ≤ K := by
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨x₁, hx₁⟩
  · exact ⟨0, fun x hx => hx.elim⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball x₁).1 hΩ
  refine ⟨|f x₁| + C * |R| ^ (α : ℝ), fun x hx => ?_⟩
  have h1 := hf.dist_le hx hx₁
  have h2 : dist x x₁ ^ (α : ℝ) ≤ |R| ^ (α : ℝ) :=
    Real.rpow_le_rpow dist_nonneg ((mem_ball.1 (hR hx)).le.trans (le_abs_self R)) α.2
  have h3 : |f x| ≤ |f x₁| + dist (f x) (f x₁) := by
    rw [Real.dist_eq]
    linarith [abs_sub_abs_le_abs_sub (f x) (f x₁)]
  linarith [mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg C)]

/-- **Lam–Lou, Lemma 1.3.14** (internal form, the statement of
`ReactionDiffusionLib.LamLou.lamlou_lem_1_3_14`). -/
theorem lem_1_3_14_main {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothConnectedDomain Ω) {α : ℝ≥0} {d : ℝ} (hd : 0 < d)
    {c c' p0 : EuclideanSpace ℝ (Fin n) → ℝ} (hc : ∃ K : ℝ≥0, HolderOnWith K α c Ω)
    (hp0_nonneg : ∀ x ∈ closure Ω, 0 ≤ p0 x) {μ μ' : ℝ}
    (hμ : IsObliquePrincipalEigenvalue Ω (fun _ => d • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 c
      (fun x => -inwardUnitNormal Ω x) p0 μ)
    (hμ' : IsObliquePrincipalEigenvalue Ω (fun _ => d • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 c'
      (fun x => -inwardUnitNormal Ω x) p0 μ')
    (hcc' : ∀ x ∈ Ω, c x ≤ c' x) :
    μ' ≤ μ := by
  have hΩb := (isSmoothConnectedDomain_iff.mp hΩ).1
  obtain ⟨Kc, hKc⟩ := hc
  obtain ⟨Kc', hKc'⟩ := exists_abs_le_of_holderOnWith hΩb.isBounded hKc
  obtain ⟨φ, hφ, hφpos, -⟩ := hμ
  obtain ⟨φ', hφ', hφ'pos, -⟩ := hμ'
  have hell : ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n),
      d * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, (d • (1 : Matrix (Fin n) (Fin n) ℝ)) i j * ξ i * ξ j := by
    intro x _ ξ
    have h := StrongMax.one_mul_norm_sq_le ξ
    have e : ∑ i, ∑ j, (d • (1 : Matrix (Fin n) (Fin n) ℝ)) i j * ξ i * ξ j =
        d * ∑ i, ∑ j, (1 : Matrix (Fin n) (Fin n) ℝ) i j * ξ i * ξ j := by
      simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    nlinarith
  have hK : ∀ x ∈ Ω, (∀ i j, |(d • (1 : Matrix (Fin n) (Fin n) ℝ)) i j| ≤ max d Kc') ∧
      ‖(0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x‖ ≤ max d Kc' ∧
      |c x| ≤ max d Kc' := by
    intro x hx
    refine ⟨fun i j => ?_, ?_, (hKc' x hx).trans (le_max_right _ _)⟩
    · rw [Matrix.smul_apply, Matrix.one_apply]
      split_ifs <;> simp [abs_of_pos hd, hd.le]
    · simp only [Pi.zero_apply, norm_zero]
      exact hd.le.trans (le_max_left _ _)
  have hp : ∀ x ∈ frontier Ω, 0 < ⟪-inwardUnitNormal Ω x, -inwardUnitNormal Ω x⟫ := by
    intro x hx
    rw [real_inner_self_eq_norm_sq, norm_neg,
      (exists_ball_subset_of_isSmoothBoundedDomain hΩb hx).1]
    norm_num
  exact le_of_isSuperDatumAt hΩ hd hell hK hp
    (fun x hx => hp0_nonneg x (frontier_subset_closure hx)) hφ hφpos hφ'.1 hφ'pos
    fun x₀ _ => isSuperDatumAt_of_strong hΩb.isOpen hcc' hφ' hφ'pos x₀

end ReactionDiffusionLib.LamLou.Internal.Comparison

end
