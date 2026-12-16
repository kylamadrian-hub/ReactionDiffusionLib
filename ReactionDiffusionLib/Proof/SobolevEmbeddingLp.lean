/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.TubularProjection
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.W21Norm
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.IsW21pSobolev
import ReactionDiffusionLib.ParabolicEmbedding.Internal.LpGradient.Assembly

/-!
# Provider of the parabolic Sobolev embedding into `L^{q₁}`

Registered in `frozen-manifest.json` as the provider of the theorem
`ReactionDiffusionLib.ParabolicEmbedding.parabolic_sobolev_embedding_lp`; it exports
`ReactionDiffusionLib.Proof.parabolic_sobolev_embedding_lp` with exactly the type of that
statement (copied verbatim from the frozen file).

The proof is `ParabolicEmbedding.LpGradient.sobolevEmbeddingLp_internal`: an extension of `u`
to a `W^{2,1}_p` function `E` on `ℝⁿ⁺¹`, and the whole-space bound
`‖E‖_{L^{q₁}(ℝⁿ⁺¹)} ≤ C ‖E‖_{W^{2,1}_p(ℝⁿ⁺¹)}`, proved for `p > 1` by the heat-kernel
representation and parabolic fractional integration, and for `p = 1` by Gagliardo–Nirenberg
inequalities on time slices integrated in time.

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasi-linear Equations
  of Parabolic Type*, AMS, 1968, Ch. II, Lemma 3.3, p. 80, inequality (3.15).
* Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial Differential
  Equations] (in Chinese), Peking University Press, 2003, Ch. 2, Theorem 2.3, p. 29,
  inequality (2.22) (the formulation followed here).
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.ParabolicEmbedding MeasureTheory Set TauCeti
open scoped ENNReal NNReal

/-- The parabolic Sobolev embedding into `L^{q₁}` on a bounded `C²` cylinder (provider). -/
theorem parabolic_sobolev_embedding_lp {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : EllipticPDE.IsC2Domain hn Ω) {p : ℝ}
    (hp : 1 ≤ p) (hpn : p < (n + 2) / 2) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    ∃ C : ℝ≥0, ∀ T : ℝ, T₀ ≤ T →
      ∀ (u ut : EuclideanSpace ℝ (Fin n) × ℝ → ℂ)
        (ux : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ)
        (uxx : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ),
        IsW21pSobolev p (Ω ×ˢ Ioc 0 T) u ut ux uxx →
        eLpNorm u (ENNReal.ofReal ((n + 2) * p / (n + 2 - 2 * p)))
            (volume.restrict (Ω ×ˢ Ioc 0 T)) ≤
          C * w21Norm (volume.restrict (Ω ×ˢ Ioc 0 T)) p u ut ux uxx :=
  LpGradient.sobolevEmbeddingLp_internal hn hΩ hp hpn hT₀

end ReactionDiffusionLib.Proof

end
