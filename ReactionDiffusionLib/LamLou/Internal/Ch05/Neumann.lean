/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch05.Uniqueness
import ReactionDiffusionLib.LamLou.Internal.GenMaxPrinciple.SmoothBall
import ReactionDiffusionLib.LamLou.Internal.StrongMax.Lemma135

/-!
# The diffusive logistic equation with Neumann boundary condition (Lam–Lou, §5.2)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §5.2,
p. 100: (5.11) `u_t = dΔu + u(m(x) - u)` in `Ω × (0, ∞)`, `n · ∇u = 0` on `∂Ω × (0, ∞)`, and
(5.12) `-dΔφ - m(x)φ = μφ` in `Ω`, `n · ∇φ = 0` on `∂Ω`. Here with a heterogeneous crowding
coefficient: `-dΔθ = θ(m - gθ)` in `Ω`, `n · ∇θ = 0` on `∂Ω`, `g > 0` (the book's case is
`g ≡ 1`). The operator is `a = d I`, `b = 0`, zeroth-order coefficient `m`, `p = n =
-inwardUnitNormal Ω`, `p₀ = 0`, as in Lam–Lou, Lemma 1.3.14.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch05.isObliqueEllipticSetting_neumann`
* `ReactionDiffusionLib.LamLou.Internal.Ch05.neumann_principalEigenvalue_neg_of_equilibrium`
  (Proposition 5.2.1, "only if")
* `ReactionDiffusionLib.LamLou.Internal.Ch05.neumann_eq_of_isEquilibrium`
  (Theorem 5.2.2(2), uniqueness)
* `ReactionDiffusionLib.LamLou.Internal.Ch05.neumann_le_const_of_isEquilibrium`
  (Theorem 5.2.2(2), the upper bound of (5.14))

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, (5.11),
  (5.12), Proposition 5.2.1 and Theorem 5.2.2, pp. 100–101.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch05

open Metric Set TauCeti.PDE
open scoped RealInnerProductSpace

variable {n : ℕ}

/-- The Neumann problem `-dΔu - mu`, `n · ∇u` (`d > 0`, `m ∈ C(Ω̄)`) is in the standing setting
of Lam–Lou, Chapter 1. -/
theorem isObliqueEllipticSetting_neumann {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothConnectedDomain Ω) {d : ℝ} (hd : 0 < d) {m : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : ContinuousOn m (closure Ω)) :
    IsObliqueEllipticSetting Ω (fun _ => d • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 m
      (fun x => -inwardUnitNormal Ω x) 0 := by
  have hΩb := (isSmoothConnectedDomain_iff.mp hΩ).1
  refine ⟨hΩ, continuousOn_const, continuousOn_const, hm, ⟨d, hd, fun x _ ξ => ?_⟩,
    fun x hx => ?_, fun _ _ => le_rfl⟩
  · have h := StrongMax.one_mul_norm_sq_le ξ
    have e : ∑ i, ∑ j, (d • (1 : Matrix (Fin n) (Fin n) ℝ)) i j * ξ i * ξ j =
        d * ∑ i, ∑ j, (1 : Matrix (Fin n) (Fin n) ℝ) i j * ξ i * ξ j := by
      simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    nlinarith
  · rw [real_inner_self_eq_norm_sq, norm_neg,
      (exists_ball_subset_of_isSmoothBoundedDomain hΩb hx).1]
    norm_num

/-- **Lam–Lou, Proposition 5.2.1, "only if"** (Neumann, heterogeneous `g > 0`). Let `μ_1` be the
principal eigenvalue of (5.12). If `θ ≥ 0`, `θ ≢ 0`, is a classical solution of
`-dΔθ = θ(m - gθ)` in `Ω`, `n · ∇θ = 0` on `∂Ω`, then `μ_1 < 0`. -/
theorem neumann_principalEigenvalue_neg_of_equilibrium {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothConnectedDomain Ω) {d : ℝ} (hd : 0 < d) {m g θ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : ContinuousOn m (closure Ω)) (hg : ContinuousOn g (closure Ω))
    (hg_pos : ∀ x ∈ closure Ω, 0 < g x) {μ1 : ℝ}
    (hμ1 : IsObliquePrincipalEigenvalue Ω (fun _ => d • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 m
      (fun x => -inwardUnitNormal Ω x) 0 μ1)
    (hθ : IsObliqueClassicalSolution Ω (fun _ => d • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
      (fun x => m x - g x * θ x) (fun x => -inwardUnitNormal Ω x) 0 0 θ)
    (hθ_nonneg : ∀ x ∈ closure Ω, 0 ≤ θ x) (hθ_ne : ∃ x ∈ closure Ω, θ x ≠ 0) :
    μ1 < 0 :=
  principalEigenvalue_neg_of_equilibrium (isObliqueEllipticSetting_neumann hΩ hd hm) hμ1 hg
    hg_pos hθ hθ_nonneg hθ_ne

/-- **Lam–Lou, Theorem 5.2.2(2), uniqueness of the positive equilibrium** (Neumann,
heterogeneous `g > 0`): two nonnegative nontrivial classical solutions of `-dΔθ = θ(m - gθ)` in
`Ω`, `n · ∇θ = 0` on `∂Ω` coincide on `Ω̄`. -/
theorem neumann_eq_of_isEquilibrium {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothConnectedDomain Ω) {d : ℝ} (hd : 0 < d)
    {m g θ₁ θ₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : ContinuousOn m (closure Ω)) (hg : ContinuousOn g (closure Ω))
    (hg_pos : ∀ x ∈ closure Ω, 0 < g x)
    (h₁ : IsObliqueClassicalSolution Ω (fun _ => d • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
      (fun x => m x - g x * θ₁ x) (fun x => -inwardUnitNormal Ω x) 0 0 θ₁)
    (h₂ : IsObliqueClassicalSolution Ω (fun _ => d • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
      (fun x => m x - g x * θ₂ x) (fun x => -inwardUnitNormal Ω x) 0 0 θ₂)
    (h₁_nonneg : ∀ x ∈ closure Ω, 0 ≤ θ₁ x) (h₁_ne : ∃ x ∈ closure Ω, θ₁ x ≠ 0)
    (h₂_nonneg : ∀ x ∈ closure Ω, 0 ≤ θ₂ x) (h₂_ne : ∃ x ∈ closure Ω, θ₂ x ≠ 0) :
    ∀ x ∈ closure Ω, θ₁ x = θ₂ x :=
  eq_of_isEquilibrium (isObliqueEllipticSetting_neumann hΩ hd hm) hg hg_pos h₁ h₂ h₁_nonneg
    h₁_ne h₂_nonneg h₂_ne

/-- **Lam–Lou, Theorem 5.2.2(2), (5.14)** "`0 < θ_d(x) ≤ sup_Ω m` for `x ∈ Ω̄`" (Neumann,
heterogeneous `g > 0`): a nonnegative nontrivial classical solution of `-dΔθ = θ(m - gθ)` in `Ω`,
`n · ∇θ = 0` on `∂Ω` satisfies `0 < θ ≤ M` on `Ω̄` for every `M > 0` with `m ≤ gM` in `Ω` (for
`g ≡ 1`, `M = sup_Ω m`). -/
theorem neumann_le_const_of_isEquilibrium {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothConnectedDomain Ω) {d : ℝ} (hd : 0 < d) {m g θ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : ContinuousOn m (closure Ω)) (hg : ContinuousOn g (closure Ω))
    (hg_pos : ∀ x ∈ closure Ω, 0 < g x)
    (hθ : IsObliqueClassicalSolution Ω (fun _ => d • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
      (fun x => m x - g x * θ x) (fun x => -inwardUnitNormal Ω x) 0 0 θ)
    (hθ_nonneg : ∀ x ∈ closure Ω, 0 ≤ θ x) (hθ_ne : ∃ x ∈ closure Ω, θ x ≠ 0) {M : ℝ}
    (hM : 0 < M) (hmM : ∀ x ∈ Ω, m x ≤ g x * M) :
    ∀ x ∈ closure Ω, 0 < θ x ∧ θ x ≤ M := by
  have hset := isObliqueEllipticSetting_neumann hΩ hd hm
  have hpos := Comparison.pos_of_classical (isObliqueEllipticSetting_change_c hset
    (hm.sub (hg.mul hθ.2.1))) hθ hθ_nonneg hθ_ne
  exact fun x hx => ⟨hpos x hx, le_const_of_isClassicalSub hset hg
    (fun y hy => hg_pos y (subset_closure hy)) (isClassicalSub_of_classical hθ) hM hmM x hx⟩

end ReactionDiffusionLib.LamLou.Internal.Ch05

end
