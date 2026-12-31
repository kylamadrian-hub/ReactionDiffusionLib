/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import ReactionDiffusionLib.LamLou.Ch04.IsCoeffX
public import ReactionDiffusionLib.LamLou.Ch04.IsParabolicHolderTwoPlus
public import ReactionDiffusionLib.LamLou.Ch04.IsDivNormalizedFloquetBundle
public import ReactionDiffusionLib.LamLou.Ch04.IsDivAdjointBundle
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import ReactionDiffusionLib.LamLou.Ch04.IsDivClassicalSolutionFrom
import ReactionDiffusionLib.LamLou.Internal.Ch04Entropy.Conservation
import ReactionDiffusionLib.LamLou.Internal.Ch04Decomp.Stability

/-!
# Provider of Lam–Lou, Theorem 4.2.2(2)

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_thm_4_2_2_decomposition`. Exports
`ReactionDiffusionLib.Proof.lamlou_thm_4_2_2_decomposition` with exactly the type of that statement.

Proof.
* `X²`: `∫_Ω ψ(t)u(t)` is constant on `(t₀, ∞)` (the entropy identity (4.32) with `G(s) = s`)
  and tends to `∫_Ω ψ(t₀)u₀ = 0` as `t ↓ t₀` (`L²` initial trace).
* `X¹`: if `u₀ = kφ(·, t₀)`, the relative entropy `∫_Ω ψφ(u/φ − k)²` ((4.32) with
  `G(s) = (s − k)²`) is nonincreasing, nonnegative and tends to `0` as `t ↓ t₀`, so it vanishes
  and `u(·, t) = kφ(·, t)`.
* `L²(Ω) = X¹(t) ⊕ X²(t)`: `k = ∫_Ω ψ(t) f` is the only choice, since `∫_Ω φψ = 1`.

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem 4.2.2(2), p. 82; Lemma 4.3.1, p. 85.
-/

public section

namespace ReactionDiffusionLib.Proof

open MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou

/-- **Lam–Lou, Theorem 4.2.2, assertion 2** (provider): forward invariance of `X¹(t)`, `X²(t)`
and `L²(Ω) = X¹(t) ⊕ X²(t)`. -/
theorem lamlou_thm_4_2_2_decomposition {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {β : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hΩ : IsSmoothConnectedDomain Ω)
    (_hβ : 0 < β ∧ β < 1) (hA : IsCoeffX β Ω a b c p0)
    {φ ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {H : ℝ → ℝ}
    (_hφ : IsParabolicHolderTwoPlus β Ω Set.univ φ)
    (_hψ : IsParabolicHolderTwoPlus β Ω Set.univ ψ)
    (_hH : (∃ M : ℝ, ∀ t, |H t| ≤ M) ∧ ∃ L : ℝ, ∀ t s, |H t - H s| ≤ L * |t - s| ^ (β / 2))
    (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H)
    (h419 : IsDivAdjointBundle Ω a b c p0 φ H ψ) :
    (∀ (t₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin N) → ℝ) (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
      IsDivClassicalSolutionFrom Ω a b c p0 H t₀ u₀ u →
      ((∃ k : ℝ, ∀ᵐ x ∂(volume.restrict Ω), u₀ x = k * φ (x, t₀)) →
        ∀ t, t₀ < t → ∃ k : ℝ, ∀ x ∈ Ω, u (x, t) = k * φ (x, t)) ∧
      (MemLp u₀ 2 (volume.restrict Ω) → (∫ x in Ω, ψ (x, t₀) * u₀ x) = 0 →
        ∀ t, t₀ < t → (∫ x in Ω, ψ (x, t) * u (x, t)) = 0)) ∧
    ∀ (t : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ), MemLp f 2 (volume.restrict Ω) →
      ∃! k : ℝ, (∫ x in Ω, ψ (x, t) * (f x - k * φ (x, t))) = 0 := by
  refine ⟨fun t₀ u₀ u hu => ⟨fun ⟨k, hk⟩ t ht => ⟨k, ?_⟩, fun hu₀ h0 t ht => ?_⟩,
    fun t f hf => Internal.Ch04Entropy.existsUnique_decomp hΩ h418 h419 t f hf⟩
  · exact Internal.Ch04Decomp.eq_const_mul_of_ae_eq hΩ hA h418 h419 hu hk ht
  · exact Internal.Ch04Decomp.integral_psi_mul_eq_zero hΩ hA h418 h419 hu hu₀ h0 t ht

end ReactionDiffusionLib.Proof

end
