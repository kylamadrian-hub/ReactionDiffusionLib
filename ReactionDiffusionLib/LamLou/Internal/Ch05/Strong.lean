/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch05.Regularity
public import ReactionDiffusionLib.LamLou.Internal.Ch05.Uniqueness

/-!
# Logistic equilibria in the strong sense

The limits produced by Lam–Lou, Corollary 1.2.4(2) are strong solutions
of `L u = f(x, u)`, `B u = 0`. For the logistic nonlinearity, written with the zeroth-order
coefficient `m` in `L = -aⁱʲDᵢⱼ - bⁱDᵢ - m` and `f(x, s) = -g(x)s²`, such a strong solution is a
strong solution of the linear problem with zeroth-order coefficient `m - gu` and right-hand
side `0` (`strong_equilibrium_of_strong_logistic`), hence classical
(`Ch05.classical_of_strong_equilibrium`), and the results of
`ReactionDiffusionLib.LamLou.Internal.Ch05.Necessity` and
`ReactionDiffusionLib.LamLou.Internal.Ch05.Uniqueness` apply to it.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch05.strong_equilibrium_of_strong_logistic`
* `ReactionDiffusionLib.LamLou.Internal.Ch05.classical_of_strong_logistic`
* `ReactionDiffusionLib.LamLou.Internal.Ch05.principalEigenvalue_neg_of_strong_logistic`
* `ReactionDiffusionLib.LamLou.Internal.Ch05.eq_of_strong_logistic`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Corollary 1.2.4, p. 11; Proposition 5.2.1 and Theorem 5.2.2, p. 101.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch05

open MeasureTheory TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
open scoped NNReal

variable {n : ℕ}

/-- A strong solution of `-aⁱʲDᵢⱼu - bⁱDᵢu - mu = -gu²`, `Bu = 0` is a strong solution of
`-aⁱʲDᵢⱼu - bⁱDᵢu - (m - gu)u = 0 · u`, `Bu = 0`. -/
theorem strong_equilibrium_of_strong_logistic {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m p0 g u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsObliqueStrongSolution Ω a b m p p0 u (fun x => -(g x * u x ^ 2))) :
    IsObliqueStrongSolution Ω a b (fun x => m x - g x * u x) p p0 u (fun x => 0 * u x) := by
  obtain ⟨hc, Du, D2u, hW, hDc, hL, hB⟩ := hu
  refine ⟨hc, Du, D2u, hW, hDc, ?_, hB⟩
  filter_upwards [hL] with x hx
  simp only [strongOp] at hx ⊢
  linear_combination hx

/-- **Strong logistic equilibria are classical** (the form `L u = -gu²` with `L` having
zeroth-order coefficient `m`). -/
theorem classical_of_strong_logistic {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m p0 : EuclideanSpace ℝ (Fin n) → ℝ} (hset : IsObliqueEllipticSetting Ω a b m p p0)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (ha : ∀ i j, ∃ K : ℝ≥0, HolderOnWith K α (fun x => a x i j) Ω)
    (hb : ∃ K : ℝ≥0, HolderOnWith K α b Ω) (hm : ∃ K : ℝ≥0, HolderOnWith K α m Ω)
    {g u : EuclideanSpace ℝ (Fin n) → ℝ} (hg_c : ContinuousOn g (closure Ω))
    (hg : ∃ K : ℝ≥0, HolderOnWith K α g Ω)
    (hu : IsObliqueStrongSolution Ω a b m p p0 u (fun x => -(g x * u x ^ 2))) :
    IsObliqueClassicalSolution Ω a b (fun x => m x - g x * u x) p p0 0 u :=
  classical_of_strong_equilibrium hset hα hα1 ha hb hm hg_c hg
    (strong_equilibrium_of_strong_logistic hu)

/-- **Lam–Lou, Proposition 5.2.1, "only if", for strong equilibria** (general `L`, `B`,
heterogeneous `g > 0`, `α`-Hölder coefficients). -/
theorem principalEigenvalue_neg_of_strong_logistic {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m p0 : EuclideanSpace ℝ (Fin n) → ℝ} (hset : IsObliqueEllipticSetting Ω a b m p p0)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (ha : ∀ i j, ∃ K : ℝ≥0, HolderOnWith K α (fun x => a x i j) Ω)
    (hb : ∃ K : ℝ≥0, HolderOnWith K α b Ω) (hm : ∃ K : ℝ≥0, HolderOnWith K α m Ω)
    {μ1 : ℝ} (hμ1 : IsObliquePrincipalEigenvalue Ω a b m p p0 μ1)
    {g u : EuclideanSpace ℝ (Fin n) → ℝ} (hg_c : ContinuousOn g (closure Ω))
    (hg : ∃ K : ℝ≥0, HolderOnWith K α g Ω) (hg_pos : ∀ x ∈ closure Ω, 0 < g x)
    (hu : IsObliqueStrongSolution Ω a b m p p0 u (fun x => -(g x * u x ^ 2)))
    (hu_nonneg : ∀ x ∈ closure Ω, 0 ≤ u x) (hu_ne : ∃ x ∈ closure Ω, u x ≠ 0) :
    μ1 < 0 :=
  principalEigenvalue_neg_of_equilibrium hset hμ1 hg_c hg_pos
    (classical_of_strong_logistic hset hα hα1 ha hb hm hg_c hg hu) hu_nonneg hu_ne

/-- **Lam–Lou, Theorem 5.2.2(2), uniqueness, for strong equilibria** (general `L`, `B`,
heterogeneous `g > 0`, `α`-Hölder coefficients): two nonnegative nontrivial strong solutions of
`L u = -gu²`, `B u = 0` coincide on `Ω̄`. -/
theorem eq_of_strong_logistic {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m p0 : EuclideanSpace ℝ (Fin n) → ℝ} (hset : IsObliqueEllipticSetting Ω a b m p p0)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (ha : ∀ i j, ∃ K : ℝ≥0, HolderOnWith K α (fun x => a x i j) Ω)
    (hb : ∃ K : ℝ≥0, HolderOnWith K α b Ω) (hm : ∃ K : ℝ≥0, HolderOnWith K α m Ω)
    {g u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hg_c : ContinuousOn g (closure Ω))
    (hg : ∃ K : ℝ≥0, HolderOnWith K α g Ω) (hg_pos : ∀ x ∈ closure Ω, 0 < g x)
    (h₁ : IsObliqueStrongSolution Ω a b m p p0 u₁ (fun x => -(g x * u₁ x ^ 2)))
    (h₂ : IsObliqueStrongSolution Ω a b m p p0 u₂ (fun x => -(g x * u₂ x ^ 2)))
    (h₁_nonneg : ∀ x ∈ closure Ω, 0 ≤ u₁ x) (h₁_ne : ∃ x ∈ closure Ω, u₁ x ≠ 0)
    (h₂_nonneg : ∀ x ∈ closure Ω, 0 ≤ u₂ x) (h₂_ne : ∃ x ∈ closure Ω, u₂ x ≠ 0) :
    ∀ x ∈ closure Ω, u₁ x = u₂ x :=
  eq_of_isEquilibrium hset hg_c hg_pos
    (classical_of_strong_logistic hset hα hα1 ha hb hm hg_c hg h₁)
    (classical_of_strong_logistic hset hα hα1 ha hb hm hg_c hg h₂) h₁_nonneg h₁_ne h₂_nonneg h₂_ne

end ReactionDiffusionLib.LamLou.Internal.Ch05

end
