/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Holder
import ReactionDiffusionLib.GilbargTrudinger.Ch06_Schauder.Lemma6_27
import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma628.Conditional

/-!
# Provider of Gilbarg–Trudinger, Lemma 6.28

Registered in `frozen-manifest.json` as the provider of the theorem
`ReactionDiffusionLib.GilbargTrudinger.gt_lemma_6_28`; it exports
`ReactionDiffusionLib.Proof.gt_lemma_6_28` with exactly the type of that statement.

The proof applies `ReactionDiffusionLib.ObliqueProblem.lemma_6_28_of_lemma_6_27` (Lemma 6.28 from
Lemma 6.27 by a linear change of variables) to Lemma 6.27,
`ReactionDiffusionLib.GilbargTrudinger.gt_lemma_6_27`.
-/

public section

namespace ReactionDiffusionLib.Proof

open Set
open scoped NNReal

/-- Gilbarg–Trudinger, Lemma 6.28 (provider). -/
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
  ReactionDiffusionLib.ObliqueProblem.lemma_6_28_of_lemma_6_27
    ReactionDiffusionLib.GilbargTrudinger.gt_lemma_6_27 hα hα1 hlam hLam

end ReactionDiffusionLib.Proof
