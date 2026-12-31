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
public import Mathlib.Analysis.Convex.Function
public import ReactionDiffusionLib.LamLou.Ch04.IsDivClassicalSolutionFrom
import ReactionDiffusionLib.LamLou.Internal.Ch04Entropy.HasDeriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Provider of Lam–Lou, Lemma 4.3.1

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_lem_4_3_1`. Exports
`ReactionDiffusionLib.Proof.lamlou_lem_4_3_1` with exactly the type of that statement.

Proof: (4.32) is `Internal.Ch04Entropy.entropy_hasDerivAt` (the divergence identity
`∂_t(ψφG(u/φ)) = div F − ψφG''(u/φ) a^{ij}∂_i(u/φ)∂_j(u/φ)` with `F · n = 0` on `∂Ω`, integrated
over `Ω`). The integrand on the right is nonnegative (`G'' ≥ 0` by convexity, ellipticity
(4.17), `φ, ψ > 0`), so the entropy is antitone on `(t₀, ∞)`.

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Lemma 4.3.1, p. 85.
-/

public section

namespace ReactionDiffusionLib.Proof

open MeasureTheory Set TauCeti.PDE ReactionDiffusionLib.LamLou

/-- **Lam–Lou, Lemma 4.3.1** (provider): (4.32) for `t > t₀`, and the generalized relative
entropy `∫_Ω ψφG(u/φ) dx` is nonincreasing on `(t₀, ∞)`. -/
theorem lamlou_lem_4_3_1 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {β : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hΩ : IsSmoothConnectedDomain Ω)
    (hβ : 0 < β ∧ β < 1) (hA : IsCoeffX β Ω a b c p0)
    {φ ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {H : ℝ → ℝ}
    (_hφ : IsParabolicHolderTwoPlus β Ω Set.univ φ) (_hψ : IsParabolicHolderTwoPlus β Ω Set.univ ψ)
    (_hH : (∃ M : ℝ, ∀ t, |H t| ≤ M) ∧ ∃ L : ℝ, ∀ t s, |H t - H s| ≤ L * |t - s| ^ (β / 2))
    (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H)
    (h419 : IsDivAdjointBundle Ω a b c p0 φ H ψ)
    {G : ℝ → ℝ} (hG : ContDiff ℝ 2 G) (hGconv : ConvexOn ℝ Set.univ G) {t₀ : ℝ}
    {u₀ : EuclideanSpace ℝ (Fin N) → ℝ} {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : IsDivClassicalSolutionFrom Ω a b c p0 H t₀ u₀ u)
    (_hupos : ∀ X ∈ Ω ×ˢ Set.Ioi t₀, 0 < u X) :
    (∀ t, t₀ < t → HasDerivAt (fun s => ∫ x in Ω, ψ (x, s) * φ (x, s) * G (u (x, s) / φ (x, s)))
      (-∫ x in Ω, ψ (x, t) * φ (x, t) * deriv (deriv G) (u (x, t) / φ (x, t)) *
        ∑ i, ∑ j, a (x, t) i j *
          fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single i 1) *
          fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single j 1)) t) ∧
    AntitoneOn (fun s => ∫ x in Ω, ψ (x, s) * φ (x, s) * G (u (x, s) / φ (x, s))) (Set.Ioi t₀) := by
  have hder : ∀ t, t₀ < t → HasDerivAt
      (fun s => ∫ x in Ω, ψ (x, s) * φ (x, s) * G (u (x, s) / φ (x, s)))
      (-∫ x in Ω, ψ (x, t) * φ (x, t) * deriv (deriv G) (u (x, t) / φ (x, t)) *
        ∑ i, ∑ j, a (x, t) i j *
          fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single i 1) *
          fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single j 1)) t :=
    fun t ht => Internal.Ch04Entropy.entropy_hasDerivAt hΩ hA h418 h419 hu hG ht
  refine ⟨hder, ?_⟩
  -- `G'' ≥ 0`
  have hGd : ∀ s ∈ (univ : Set ℝ), DifferentiableAt ℝ G s := fun s _ =>
    (hG.differentiable (by norm_num)) s
  have hmono : Monotone (deriv G) := monotoneOn_univ.mp (hGconv.monotoneOn_deriv hGd)
  have hG2 : ∀ s, 0 ≤ deriv (deriv G) s := fun s => hmono.deriv_nonneg
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  obtain ⟨Λ, hΛ, hell⟩ := hA.2.2.2.2.2.2
  have hφpos := h418.2.2.2.2.1
  have hψpos := h419.2.2.2.2
  refine antitoneOn_of_deriv_nonpos (convex_Ioi t₀)
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => by
      rw [interior_Ioi] at ht
      exact (hder t ht).differentiableAt.differentiableWithinAt) fun t ht => ?_
  rw [interior_Ioi] at ht
  rw [(hder t ht).deriv, neg_nonpos]
  refine setIntegral_nonneg hΩo.measurableSet fun x hx => ?_
  set ξ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2
    (fun i => fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single i 1))
  have hξ : ∀ i, ξ i = fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single i 1) :=
    fun i => PiLp.toLp_apply _ _ _ _
  have hq := (hell (x, t) ⟨hx, mem_univ _⟩ ξ).1
  simp only [hξ] at hq
  have hΛ0 : 0 < Λ := by linarith
  have hq0 : 0 ≤ ∑ i, ∑ j, a (x, t) i j *
      fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single i 1) *
      fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single j 1) :=
    le_trans (by positivity) hq
  have h1 := hψpos (x, t) ⟨subset_closure hx, mem_univ _⟩
  have h2 := hφpos (x, t) ⟨subset_closure hx, mem_univ _⟩
  exact mul_nonneg (mul_nonneg (mul_nonneg h1.le h2.le) (hG2 _)) hq0

end ReactionDiffusionLib.Proof

end
