/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.BaseProblem.Statement
import ReactionDiffusionLib.ObliqueProblem.Internal.LargeShift.SupBound
import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.InteriorBall

/-!
# Uniqueness for the base Neumann problem, and assembly of `BaseProblemOn`

For `μ` large, the Neumann problem `Δu - μu = f` in `Ω`, `Du · ν = φ` on `∂Ω` has at most one
solution in `C(Ω̄) ∩ C²(Ω)` with a continuous gradient extension to `Ω̄`: this is the large-shift
uniqueness `ReactionDiffusionLib.ObliqueProblem.LargeShift.exists_eqOn_of_abs_inner` with
`a = I`, `b = 0`, `c = 0`, `γ = 0`, `β = ν`, which needs no connectedness of `Ω`. Together with an
existence statement for every `μ > 0` this gives `BaseProblemOn Ω α`.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.BaseProblem.exists_eqOn_neumann`.
* `ReactionDiffusionLib.ObliqueProblem.BaseProblem.baseProblemOn_of_exists`.
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem.BaseProblem

open Set TauCeti.PDE
open scoped NNReal InnerProductSpace

variable {n : ℕ}

local notation "Eₙ" => EuclideanSpace ℝ (Fin n)

/-- **Uniqueness for the base Neumann problem.** On a `C^{2,α}` domain there is `μ₀` such that for
`μ ≥ μ₀` two solutions in `C(Ω̄) ∩ C²(Ω)` (with continuous gradient extensions to `Ω̄`) of
`Δu - μu = f` in `Ω`, `Du · ν = φ` on `∂Ω` agree on `Ω̄`. -/
theorem exists_eqOn_neumann {hn : 0 < n} {Ω : Set Eₙ} {α : ℝ≥0}
    (hΩ : IsC2AlphaDomain hn Ω α) :
    ∃ μ₀ : ℝ, ∀ {f φ u v : Eₙ → ℝ} {Du Dv : Eₙ → Eₙ →L[ℝ] ℝ} {μ : ℝ}, μ₀ ≤ μ →
      ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω →
      ContinuousOn Du (closure Ω) → EqOn Du (fderiv ℝ u) Ω →
      ContinuousOn v (closure Ω) → ContDiffOn ℝ 2 v Ω →
      ContinuousOn Dv (closure Ω) → EqOn Dv (fderiv ℝ v) Ω →
      (∀ x ∈ Ω, nonDivergenceOp (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ -μ) u x = f x) →
      (∀ z ∈ frontier Ω, Du z (-inwardUnitNormal Ω z) = φ z) →
      (∀ x ∈ Ω, nonDivergenceOp (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ -μ) v x = f x) →
      (∀ z ∈ frontier Ω, Dv z (-inwardUnitNormal Ω z) = φ z) →
      EqOn v u (closure Ω) := by
  obtain ⟨μ₀, hμ₀⟩ := LargeShift.exists_eqOn_of_abs_inner hΩ (M := 1) (κ := 1) zero_le_one
    one_pos
  refine ⟨μ₀, ?_⟩
  intro f φ u v Du Dv μ hμ hu hu2 hDu hDuEq hv hv2 hDv hDvEq hLu hNu hLv hNv
  refine hμ₀ (a := fun _ ↦ 1) (b := fun _ ↦ 0) (c := fun _ ↦ 0) (γ := fun _ ↦ 0)
    (β := fun z ↦ -inwardUnitNormal Ω z) (f := f) (φ := φ) hμ (fun x _ ξ ↦ ?_)
    (fun x _ i j ↦ ?_) (fun x _ ↦ by simp) (fun x _ ↦ zero_le_one) (fun z _ ↦ by simp)
    (fun z hz ↦ ?_) hu hu2 hDu hDuEq hv hv2 hDv hDvEq (fun x hx ↦ ?_) (fun z hz ↦ ?_)
    (fun x hx ↦ ?_) (fun z hz ↦ ?_)
  · simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (ξ i)
  · rw [Matrix.one_apply]
    split_ifs <;> simp
  · have h1 := (exists_ball_subset_of_isC2AlphaDomain hΩ hz).1
    rw [real_inner_self_eq_norm_sq, norm_neg, h1]
    norm_num
  · simpa only [zero_sub] using hLu x hx
  · simpa only [zero_mul, add_zero] using hNu z hz
  · simpa only [zero_sub] using hLv x hx
  · simpa only [zero_mul, add_zero] using hNv z hz

/-- **Assembly of `BaseProblemOn`.** Existence with the estimate for every `μ > 0`, together with
`exists_eqOn_neumann`, gives the base Neumann problem on `Ω`. -/
theorem baseProblemOn_of_exists {hn : 0 < n} {Ω : Set Eₙ} {α : ℝ≥0}
    (hΩ : IsC2AlphaDomain hn Ω α)
    (hex : ∀ μ : ℝ, 0 < μ → ∃ C : ℝ, 0 < C ∧
      ∀ {f φ : Eₙ → ℝ} {Mf Mφ : ℝ}, 0 ≤ Mf → 0 ≤ Mφ →
        (∀ x ∈ Ω, |f x| ≤ Mf) → HolderOnWith Mf.toNNReal α f Ω →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 1 φ Ω →
        (∀ x ∈ Ω, |φ x| ≤ Mφ ∧ ‖fderiv ℝ φ x‖ ≤ Mφ) →
        HolderOnWith Mφ.toNNReal α (fderiv ℝ φ) Ω →
        ∃ (u : Eₙ → ℝ) (Du : Eₙ → Eₙ →L[ℝ] ℝ),
          ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 2 u Ω ∧
            ContinuousOn Du (closure Ω) ∧ EqOn Du (fderiv ℝ u) Ω ∧
            (∀ x ∈ Ω, |u x| ≤ C * (Mf + Mφ) ∧ ‖fderiv ℝ u x‖ ≤ C * (Mf + Mφ) ∧
              ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (Mf + Mφ)) ∧
            HolderOnWith (C * (Mf + Mφ)).toNNReal α (iteratedFDeriv ℝ 2 u) Ω ∧
            (∀ x ∈ Ω, nonDivergenceOp (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ -μ) u x = f x) ∧
            (∀ z ∈ frontier Ω, Du z (-inwardUnitNormal Ω z) = φ z)) :
    BaseProblemOn Ω α := by
  obtain ⟨μ₁, hμ₁⟩ := exists_eqOn_neumann hΩ
  refine ⟨max μ₁ 1, lt_max_of_lt_right one_pos, fun μ hμ ↦ ?_⟩
  have hμ0 : 0 < μ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hμ)
  obtain ⟨C, hC, hsol⟩ := hex μ hμ0
  refine ⟨C, hC, fun hMf hMφ hfb hfH hφc hφ1 hφb hφH ↦ ?_⟩
  obtain ⟨u, Du, hu, hu2, hDu, hDuEq, hb, hH, hL, hN⟩ :=
    hsol hMf hMφ hfb hfH hφc hφ1 hφb hφH
  exact ⟨u, Du, ⟨hu, hu2, hDu, hDuEq, hb, hH, hL, hN⟩,
    fun v Dv hv hv2 hDv hDvEq hLv hNv ↦ hμ₁ ((le_max_left _ _).trans hμ) hu hu2 hDu hDuEq hv
      hv2 hDv hDvEq hL hN hLv hNv⟩

end ReactionDiffusionLib.ObliqueProblem.BaseProblem

end
