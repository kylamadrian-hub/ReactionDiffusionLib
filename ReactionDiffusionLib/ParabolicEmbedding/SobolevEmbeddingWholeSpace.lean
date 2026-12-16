/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsW12pSobolev
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.HolderNormOnePlus
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.W21Norm
public import Mathlib.Analysis.CStarAlgebra.Classes
import ReactionDiffusionLib.Proof.SobolevEmbeddingWholeSpace

/-!
# The parabolic Sobolev embedding on the whole space

The classical parabolic Sobolev embedding on `ℝ^{d+1}`, in our own formulation: for `p > d + 2`,
`W^{1,2}_p(ℝ^{d+1})` (Krylov's class `ReactionDiffusionLib.Krylov.IsW12pSobolev`) embeds into the
parabolic Hölder space `C^{1+α,(1+α)/2}`, `α = 1 − (d+2)/p`, with the norms (3.12) and (1.3) of
Chen's book (see the references).

## Main statements

* `ReactionDiffusionLib.ParabolicEmbedding.parabolic_sobolev_embedding_wholeSpace`

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasi-linear Equations
  of Parabolic Type*, AMS, 1968, Ch. II, Lemma 3.3, p. 80, inequality (3.16).
* Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial Differential Equations] (in Chinese),
  Peking University Press, 2003, Ch. 2, Theorem 3.4, p. 38 (the formulation followed here).
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, AMS GSM 96,
  Exercise 10.1.14.
-/

@[expose] public section
noncomputable section

namespace ReactionDiffusionLib.ParabolicEmbedding

open MeasureTheory Set TauCeti
open scoped ENNReal NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Parabolic Sobolev embedding on the whole space** (own formulation). For `p > d + 2` and
`α = 1 − (d+2)/p`, every `u ∈ W^{1,2}_p(ℝ^{d+1})` in Krylov's sense
(`ReactionDiffusionLib.Krylov.IsW12pSobolev`, time first) has a continuous representative
`U(x, t) = u(t, x)` a.e. (space first, as in Chen) with classical spatial derivatives
`G j = D_j U` everywhere and
`|U|_{1+α;ℝ^{d+1}} ≤ C(d, p) ‖u‖_{W^{2,1}_p(ℝ^{d+1})}`, the norm (3.12) over all of `ℝ^{d+1}`
with the sup-norm parabolic distance `δ̄` of Chen, Ch. 1, (3.1), p. 7, and the norm (1.3). -/
theorem parabolic_sobolev_embedding_wholeSpace {d : ℕ} {p : ℝ} (hp : (d : ℝ) + 2 < p) :
    ∃ C : ℝ≥0, ∀ (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
      (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
      Krylov.IsW12pSobolev (ENNReal.ofReal p) univ u ut ux uxx →
      ∃ (U : (Fin d → ℝ) × ℝ → ℂ) (G : Fin d → (Fin d → ℝ) × ℝ → ℂ),
        Continuous U ∧ (∀ᵐ z ∂volume, U (z.2, z.1) = u z) ∧
        (∀ j (X : (Fin d → ℝ) × ℝ),
          HasDerivAt (fun s : ℝ => U (X.1 + s • Pi.single j 1, X.2)) (G j X) 0) ∧
        holderNormOnePlus (1 - (d + 2 : ℝ) / p) univ univ univ U G ≤
          C * w21Norm volume p u ut ux uxx :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.parabolic_sobolev_embedding_wholeSpace hp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.ParabolicEmbedding

end

end
-- FROZEN_ANCHOR_SUFFIX_END
