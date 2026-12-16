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
import ReactionDiffusionLib.Proof.SobolevEmbeddingBounded

/-!
# The parabolic Sobolev embedding on a bounded cylinder

The classical parabolic Sobolev embedding `W^{2,1}_p(Q_T) ↪ C^{m,m/2}(Q̄_T)` on
`Q_T = Ω × (0, T]`, `Ω` a bounded domain with `∂Ω ∈ C²`, `m = 2 − (n+2)/p` not an integer:
`|u|_{m;Q_T} ≤ C ‖u‖_{W^{2,1}_p(Q_T)}`, with `C` depending only on `n, p, ∂Ω, (diam Ω)^{-1},
T^{-1}`. The statement, its norms and the dependence of the constant are transcribed from the
formulation in Chen's book (see the references).

## Main statements

* `ReactionDiffusionLib.ParabolicEmbedding.parabolic_sobolev_embedding`

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasi-linear Equations
  of Parabolic Type*, AMS, 1968, Ch. II, Lemma 3.3, p. 80, inequality (3.16).
* Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial Differential Equations] (in Chinese),
  Peking University Press, 2003, Ch. 2, Theorem 3.4, p. 38 (the formulation followed here).
-/

@[expose] public section
noncomputable section

namespace ReactionDiffusionLib.ParabolicEmbedding

open MeasureTheory Set TauCeti
open scoped ENNReal NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Parabolic Sobolev embedding on a bounded `C²` cylinder:**
`W^{2,1}_p(Q_T) ↪ C^{m,m/2}(Q̄_T)`. In the formulation followed here (Chen, Ch. 2, Theorem 3.4,
p. 38): "Let `u ∈ W^{2,1}_p(Q_T)`, `∂Ω ∈ C²`. Then, when
`m = 2 − (n+2)/p` is not an integer, `u ∈ C^{m,m/2}(Q̄_T)` and
`|u|_{m;Q_T} ≤ C ‖u‖_{W^{2,1}_p(Q_T)}` (3.13), where `C` depends only on `n, p, ∂Ω,
(diam Ω)^{-1}, T^{-1}`."

Here `Q_T = Ω × (0, T]` (p. 15), `1 ≤ p` (Definition 1.1), `m > 0` (the range in which
`C^{m,m/2}` is defined), and the dependence on `T^{-1}` is read as: one constant for all
`T ≥ T₀`. The conclusion `u ∈ C^{m,m/2}(Q̄_T)` is: a representative `U = u` a.e. on `Q_T`,
continuous on `Q̄_T`, with finite norm (3.13). For `0 < m < 1` the norm is
`|U|_{0} + [U]_{m}`; for `1 < m < 2` it is the `k = 1`, `α = m − 1` norm (3.12), with spatial
derivatives `G i = D_i U` at every point of `Q_T`. -/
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
                C * w21Norm (volume.restrict (Ω ×ˢ Ioc 0 T)) p u ut ux uxx) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.parabolic_sobolev_embedding hn hΩ hp hm0 hmZ hT₀
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.ParabolicEmbedding

end

end
-- FROZEN_ANCHOR_SUFFIX_END
