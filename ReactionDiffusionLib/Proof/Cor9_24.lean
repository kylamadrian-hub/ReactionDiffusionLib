/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.Condition947
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.HasW2pWeakDerivs
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.StrongOp
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.Cor924

/-!
# Provider of Gilbarg–Trudinger, Corollary 9.24 (the Hölder estimate (9.62))

Registered in `frozen-manifest.json` as the provider of the theorem
`ReactionDiffusionLib.GilbargTrudinger.gt_cor_9_24`; it exports
`ReactionDiffusionLib.Proof.gt_cor_9_24` with exactly the type of that statement.

The proof (`ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.gt_cor_9_24_proof`) follows
Gilbarg–Trudinger: Theorem 9.22 applied on `B₀` to `u − m` and `M − u` (with `cu` moved to the
right-hand side), then the oscillation iteration of Theorem 8.22.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.GilbargTrudinger
open MeasureTheory Metric
open scoped ENNReal

/-- Gilbarg–Trudinger, Corollary 9.24 (the Hölder estimate (9.62)) (provider). -/
theorem gt_cor_9_24 {n : ℕ} (hn : 0 < n) (γ K : ℝ) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}
        {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c u f : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
        {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {lam ν R₀ R m M : ℝ}
        {y : EuclideanSpace ℝ (Fin n)},
        IsOpen Ω → Condition947 Ω a b c lam γ ν →
        HasW2pWeakDerivs Ω n u Du D2u →
        (∀ᵐ x ∂(volume.restrict Ω), strongOp a b c u Du D2u x = f x) →
        ball y R₀ ⊆ Ω → R ≤ R₀ → ν * R₀ ^ 2 ≤ K →
        (∀ᵐ x ∂(volume.restrict (ball y R₀)), m ≤ u x ∧ u x ≤ M) →
        ∀ᵐ x' ∂(volume.restrict (ball y R)), ∀ᵐ x ∂(volume.restrict (ball y R)),
          ENNReal.ofReal (u x - u x') ≤ ENNReal.ofReal (C * (R / R₀) ^ α) *
            (ENNReal.ofReal (M - m) + ENNReal.ofReal (R₀ / lam) *
              eLpNorm (fun z ↦ f z - c z * u z) n (volume.restrict (ball y R₀))) :=
  ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.gt_cor_9_24_proof hn γ K

end ReactionDiffusionLib.Proof

end
