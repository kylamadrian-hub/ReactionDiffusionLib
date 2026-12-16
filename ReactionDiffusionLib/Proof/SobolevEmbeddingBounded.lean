/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.TubularProjection
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.HolderNorm
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.HolderNormOnePlus
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.W21Norm
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.IsW21pSobolev
import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.EmbeddingHolder

/-!
# Provider of the parabolic Sobolev embedding on a bounded cylinder

Registered in `frozen-manifest.json` as the provider of the theorem
`ReactionDiffusionLib.ParabolicEmbedding.parabolic_sobolev_embedding`; it exports
`ReactionDiffusionLib.Proof.parabolic_sobolev_embedding` with exactly the type of that
statement.

The proof splits on the exponent: for `(n+2)/2 < p < n+2` (that is `0 < m < 1`) it is
`ReactionDiffusionLib.ParabolicEmbedding.parabolic_sobolev_embedding_holder`, for `p > n+2`
(that is `1 < m < 2`) it is
`ReactionDiffusionLib.ParabolicEmbedding.parabolic_sobolev_embedding_onePlus`; the value
`p = n+2` (`m = 1`) is excluded by the hypothesis that `m` is not an integer.

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasi-linear Equations
  of Parabolic Type*, AMS, 1968, Ch. II, Lemma 3.3, p. 80, inequality (3.16).
* Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial Differential Equations] (in Chinese),
  Peking University Press, 2003, Ch. 2, Theorem 3.4, p. 38 (the formulation followed here).
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.ParabolicEmbedding MeasureTheory Set TauCeti
open scoped ENNReal NNReal

/-- The parabolic Sobolev embedding on a bounded `C²` cylinder (provider). -/
theorem parabolic_sobolev_embedding {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : EllipticPDE.IsC2Domain hn Ω) {p : ℝ} (hp : 1 ≤ p)
    (hm0 : 0 < 2 - (n + 2 : ℝ) / p) (hmZ : ∀ k : ℤ, 2 - (n + 2 : ℝ) / p ≠ k)
    {T₀ : ℝ} (hT₀ : 0 < T₀) :
    ∃ C : ℝ≥0, ∀ T : ℝ, T₀ ≤ T →
      ∀ (u ut : EuclideanSpace ℝ (Fin n) × ℝ → ℂ)
        (ux : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ)
        (uxx : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ),
        IsW21pSobolev p (Ω ×ˢ Ioc 0 T) u ut ux uxx →
        ∃ U : EuclideanSpace ℝ (Fin n) × ℝ → ℂ,
          ContinuousOn U (closure (Ω ×ˢ Ioc 0 T)) ∧
          U =ᵐ[volume.restrict (Ω ×ˢ Ioc 0 T)] u ∧
          (2 - (n + 2 : ℝ) / p < 1 →
            holderNorm (2 - (n + 2 : ℝ) / p) (Ω ×ˢ Ioc 0 T) U ≤
              C * w21Norm (volume.restrict (Ω ×ˢ Ioc 0 T)) p u ut ux uxx) ∧
          (1 < 2 - (n + 2 : ℝ) / p →
            ∃ G : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ,
              (∀ i, ∀ X ∈ Ω ×ˢ Ioc 0 T,
                HasDerivAt (fun s : ℝ => U (X.1 + s • EuclideanSpace.single i 1, X.2))
                  (G i X) 0) ∧
              holderNormOnePlus (1 - (n + 2 : ℝ) / p) Ω (Ioc 0 T) (Icc 0 T) U G ≤
                C * w21Norm (volume.restrict (Ω ×ˢ Ioc 0 T)) p u ut ux uxx) := by
  have hp0 : 0 < p := by linarith
  rcases lt_trichotomy p ((n : ℝ) + 2) with hlt | heq | hgt
  · have hpl : ((n : ℝ) + 2) / 2 < p := by
      have h2 : (n + 2 : ℝ) / p < 2 := by linarith
      rw [div_lt_iff₀ hp0] at h2
      linarith
    exact parabolic_sobolev_embedding_holder hn hΩ hpl hlt hT₀
  · exact absurd (by rw [heq, div_self (by positivity)]; norm_num) (hmZ 1)
  · exact parabolic_sobolev_embedding_onePlus hn hΩ hgt hT₀

end ReactionDiffusionLib.Proof

end
