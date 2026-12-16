/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.TubularProjection
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.W21Norm
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.IsW21pSobolev
public import Mathlib.Analysis.CStarAlgebra.Classes
import ReactionDiffusionLib.Proof.SobolevEmbeddingGradient

/-!
# The parabolic Sobolev embedding for the gradient

The classical parabolic Sobolev embedding of `W^{2,1}_p(Q_T)` for the spatial gradient on
`Q_T = Ω × (0, T]`, `Ω` a bounded domain with `∂Ω ∈ C²`: for `1 ≤ p < n + 2` and
`q = (n+2)p/(n+2−p)`, `‖D_x u‖_{L^q(Q_T)} ≤ C ‖u‖_{W^{2,1}_p(Q_T)}`, with `C` depending only on
`n, p, Ω` and a lower bound for `T`. The statement and its norms are transcribed from the
formulation in Chen's book (see the references).

## Main statements

* `ReactionDiffusionLib.ParabolicEmbedding.parabolic_sobolev_embedding_gradient`

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasi-linear Equations
  of Parabolic Type*, AMS, 1968, Ch. II, Lemma 3.3, p. 80, inequality (3.15) with r = 0, s = 1,
  l = 1.
* Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial Differential Equations] (in Chinese),
  Peking University Press, 2003, Ch. 2, Theorem 2.3, p. 29, inequality (2.21) (the formulation
  followed here).
-/

@[expose] public section
noncomputable section

namespace ReactionDiffusionLib.ParabolicEmbedding

open MeasureTheory Set TauCeti
open scoped ENNReal NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Parabolic Sobolev embedding for the gradient on a bounded `C²` cylinder.** In the
formulation followed here (Chen, Ch. 2, Theorem 2.3 (1), p. 29, translated): "Let
`u ∈ W^{2,1}_p(Q_T)`, `p ≥ 1`, `n ≥ 2`, `∂Ω ∈ C²`. Then, when `p < n + 2`, for `q = (n+2)p/(n+2−p)`,
`‖Du‖_{L^q(Q_T)} ≤ C‖u‖_{W^{2,1}_p(Q_T)}` (2.21), where `C` depends on `n, p, ∂Ω,
(diam Ω)^{-1}` and `T^{-1}`." Ladyzhenskaya–Solonnikov–Ural'tseva, Ch. II, Lemma 3.3, (3.15)
with `r = 0`, `s = 1`, `l = 1`, gives the same bound on domains with a cone condition, with a
constant depending on `δ ≤ min(d, √T)`.

Here `Q_T = Ω × (0, T]` (p. 15), `n ≥ 1` (Chen assumes `n ≥ 2`; the case `n = 1` is included, see
deviation C-D2), the dependence on `T^{-1}` is read as: one constant for all `T ≥ T₀`, and
`‖Du‖_{L^q} = (Σ_i ‖D_i u‖_{L^q}^q)^{1/q}` (p. 15). -/
theorem parabolic_sobolev_embedding_gradient {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : EllipticPDE.IsC2Domain hn Ω) {p : ℝ}
    (hp : 1 ≤ p) (hpn : p < n + 2) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    ∃ C : ℝ≥0, ∀ T : ℝ, T₀ ≤ T →
      ∀ (u ut : EuclideanSpace ℝ (Fin n) × ℝ → ℂ)
        (ux : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ)
        (uxx : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ),
        IsW21pSobolev p (Ω ×ˢ Ioc 0 T) u ut ux uxx →
        (∑ i, eLpNorm (ux i) (ENNReal.ofReal ((n + 2) * p / (n + 2 - p)))
              (volume.restrict (Ω ×ˢ Ioc 0 T)) ^ ((n + 2) * p / (n + 2 - p))) ^
            (1 / ((n + 2) * p / (n + 2 - p))) ≤
          C * w21Norm (volume.restrict (Ω ×ˢ Ioc 0 T)) p u ut ux uxx :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.parabolic_sobolev_embedding_gradient hn hΩ hp hpn hT₀
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.ParabolicEmbedding

end

end
-- FROZEN_ANCHOR_SUFFIX_END
