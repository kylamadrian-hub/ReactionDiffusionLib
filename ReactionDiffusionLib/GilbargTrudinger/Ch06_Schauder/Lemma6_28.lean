/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Holder
import ReactionDiffusionLib.Proof.Lemma6_28

/-!
# Gilbarg–Trudinger Lemma 6.28: oblique estimate for constant coefficients near a flat portion

Gilbarg–Trudinger, *Elliptic Partial Differential Equations of Second Order*, §6.7, Lemma 6.28,
p. 125. The space is `ℝⁿ = ℝ^{m+1}` with points `x = (x', xₙ)`, `xₙ = x (Fin.last m)`;
`ℝⁿ₊ = {xₙ > 0}`. A boundary portion `T` on `xₙ = 0` is an open set `T ⊆ ℝ^m` (the variable
`x'`) embedded by `ι x' = (x', 0)`, with `ι(T) ⊆ ∂Ω` (GT p. 66: "open boundary portion").
The boundary operator is (6.60) `N u ≡ a u + Σ bᵢ Dᵢ u` with constants `a`, `b`. The partially
interior norm `|u|*_{2,α;Ω∪T}` is GT (4.29) (p. 66), with `d_x = dist (x, ∂Ω - T)` and
`d_{x,y} = min (d_x, d_y)`.

## Main statements

* `ReactionDiffusionLib.GilbargTrudinger.gt_lemma_6_28`: the estimate (6.71).
-/

public section

namespace ReactionDiffusionLib.GilbargTrudinger

open Set
open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Gilbarg–Trudinger Lemma 6.28** (p. 125). "Under the same hypotheses as in Lemma 6.27 let
`u` satisfy `L₀u = f` (in place of `Δu = f`), where `L₀` is the constant coefficient operator
defined in Lemma 6.1. Then
(6.71) `|u|*_{2,α;Ω∪T} ≤ C(|u|_{0;Ω} + |φ|_{1,α;T} + |f|_{0,α;Ω})`
where `C = C(n, α, λ, Λ, bₙ/|b|, diam Ω)`."

Lemma 6.1 (p. 87–88): (6.3) `L₀u = Aⁱʲ Dᵢⱼ u = f(x)`, `Aⁱʲ = Aʲⁱ`, with `[Aⁱʲ]` a constant
matrix such that `λ|ξ|² ≤ Aⁱʲ ξᵢ ξⱼ ≤ Λ|ξ|²` for all `ξ ∈ ℝⁿ`, for positive constants `λ`, `Λ`.
The hypotheses of Lemma 6.27 (p. 125): `Ω` a bounded open set in `ℝⁿ₊` with boundary portion `T`
on `xₙ = 0`, `u ∈ C²(Ω) ∩ C¹(Ω ∪ T)`, `f ∈ C^α(Ω̄)`, (6.60) `Nu = φ` on `T` with `a ≤ 0`,
`bₙ > 0` and `φ ∈ C^{1,α}(T)`.

Encoding: as `gt_lemma_6_27`, with `λ, Λ` also chosen before `C`, and `L₀u = Σᵢⱼ Aᵢⱼ Dᵢⱼ u`.
As there, the condition is normalised as in GT (6.61), p. 121, so the `φ`-term on the right
carries the factor `1/|b|`.

Recorded deviations: `n ≥ 1` (GT: `n ≥ 2`, p. 9); `Aⁱʲ = Aʲⁱ` is not assumed; explicit gradient
extension `Du`. -/
theorem gt_lemma_6_28
    {m : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {lam Lam θ d : ℝ} (hlam : 0 < lam)
    (hLam : 0 < Lam) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {T : Set (EuclideanSpace ℝ (Fin m))}
        {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {a : ℝ} {b : EuclideanSpace ℝ (Fin (m + 1))}
        {u f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
        {Du : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
        {M₀ Mφ Mf : ℝ},
        let ι : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1)) :=
          fun x' ↦ WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x'.ofLp 0)
        let δ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
          fun x ↦ Metric.infDist x (frontier Ω \ ι '' T)
        IsOpen Ω → Bornology.IsBounded Ω → Metric.diam Ω = d →
        Ω ⊆ {x | 0 < x (Fin.last m)} →
        IsOpen T → ι '' T ⊆ frontier Ω →
        a ≤ 0 → 0 < b (Fin.last m) → b (Fin.last m) / ‖b‖ = θ →
        (∀ ξ : EuclideanSpace ℝ (Fin (m + 1)),
          lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A i j * ξ i * ξ j ∧
            ∑ i, ∑ j, A i j * ξ i * ξ j ≤ Lam * ‖ξ‖ ^ 2) →
        ContDiffOn ℝ 2 u Ω → ContinuousOn u (Ω ∪ ι '' T) →
        ContinuousOn Du (Ω ∪ ι '' T) → EqOn Du (fderiv ℝ u) Ω →
        (∀ x ∈ Ω, ∑ i, ∑ j, A i j * iteratedFDeriv ℝ 2 u x
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] = f x) →
        ContDiffOn ℝ 1 φ T →
        (∀ x' ∈ T, a * u (ι x') + Du (ι x') b = φ x') →
        0 ≤ M₀ → 0 ≤ Mφ → 0 ≤ Mf →
        (∀ x ∈ Ω, |u x| ≤ M₀) →
        (∀ x' ∈ T, |φ x'| ≤ Mφ) →
        (∀ j, (∀ x' ∈ T, |fderiv ℝ φ x' (EuclideanSpace.single j 1)| ≤ Mφ) ∧
          HolderOnWith Mφ.toNNReal α (fun x' ↦ fderiv ℝ φ x' (EuclideanSpace.single j 1)) T) →
        (∀ x ∈ Ω, |f x| ≤ Mf) → HolderOnWith Mf.toNNReal α f Ω →
        (∀ i, ∀ x ∈ Ω,
          δ x * |fderiv ℝ u x (EuclideanSpace.single i 1)| ≤ C * (M₀ + Mφ / ‖b‖ + Mf)) ∧
          ∀ i j,
            (∀ x ∈ Ω, δ x ^ 2 * |iteratedFDeriv ℝ 2 u x
                ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤
                  C * (M₀ + Mφ / ‖b‖ + Mf)) ∧
              ∀ x ∈ Ω, ∀ y ∈ Ω,
                min (δ x) (δ y) ^ (2 + (α : ℝ)) *
                    |iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
                      - iteratedFDeriv ℝ 2 u y
                        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤
                  C * (M₀ + Mφ / ‖b‖ + Mf) * dist x y ^ (α : ℝ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.gt_lemma_6_28 hα hα1 hlam hLam
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.GilbargTrudinger

end
-- FROZEN_ANCHOR_SUFFIX_END
