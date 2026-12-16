/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicEmbedding.Internal.LpGradient.OneWholeSpace

/-!
# The `L^q` embeddings of `W^{2,1}_p` on bounded cylinders, `p ≥ 1` (internal)

Combining the whole-space bounds for `p > 1` (`WholeSpaceBound.lean`) and `p = 1`
(`OneWholeSpace.lean`) with the localization `Localize.lean`:

* `sobolevEmbeddingGradient_internal`: for `1 ≤ p < n + 2` and `q = (n+2)p/(n+2−p)`,
  `‖Du‖_{L^q(Q_T)} ≤ C ‖u‖_{W^{2,1}_p(Q_T)}` on `Q_T = Ω × (0, T]`, one `C` for all `T ≥ T₀`;
* `sobolevEmbeddingLp_internal`: for `1 ≤ p < (n+2)/2` and `q̃ = (n+2)p/(n+2−2p)`,
  `‖u‖_{L^q̃(Q_T)} ≤ C ‖u‖_{W^{2,1}_p(Q_T)}`.

The conclusions are written exactly as in the statements of Chen's Theorem 2.3 (Ch. 2, p. 29).

## References

* Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial Differential Equations] (in Chinese),
  Peking University Press, 2003, Ch. 2, Theorem 2.3, p. 29.
* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasi-linear Equations
  of Parabolic Type*, AMS, 1968, Ch. II, Lemma 3.3, p. 80.
-/

@[expose] public section
noncomputable section

namespace ReactionDiffusionLib.ParabolicEmbedding.LpGradient

open MeasureTheory Set
open scoped ENNReal NNReal

variable {n : ℕ}

local notation "𝕏" => EuclideanSpace ℝ (Fin n) × ℝ
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The whole-space gradient bound for `1 ≤ p < n + 2`. -/
theorem wholeSpaceGradBound_of_one_le (hn : 0 < n) {p : ℝ} (hp : 1 ≤ p) (hpn : p < n + 2) :
    WholeSpaceGradBound n p ((n + 2) * p / (n + 2 - p)) := by
  rcases hp.eq_or_lt with rfl | hp1
  · exact wholeSpaceGradBound_one hn
  · exact wholeSpaceGradBound_of_one_lt hn hp1 hpn

/-- The whole-space `L^q̃` bound for `1 ≤ p < (n + 2)/2`. -/
theorem wholeSpaceLpBound_of_one_le (hn : 0 < n) {p : ℝ} (hp : 1 ≤ p)
    (hpn : p < (n + 2) / 2) : WholeSpaceLpBound n p ((n + 2) * p / (n + 2 - 2 * p)) := by
  rcases hp.eq_or_lt with rfl | hp1
  · exact wholeSpaceLpBound_one hn
  · exact wholeSpaceLpBound_of_one_lt hn hp1 hpn

/-- **The gradient embedding on a bounded `C²` cylinder, `1 ≤ p < n + 2`.** -/
theorem sobolevEmbeddingGradient_internal {n : ℕ} (hn : 0 < n)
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
          C * w21Norm (volume.restrict (Ω ×ˢ Ioc 0 T)) p u ut ux uxx := by
  have hq : 0 < (n + 2) * p / (n + 2 - p) :=
    div_pos (by positivity) (by linarith)
  exact gradient_bound_of_wholeSpace hn hΩ hp hq (wholeSpaceGradBound_of_one_le hn hp hpn) hT₀

/-- **The `L^q̃` embedding on a bounded `C²` cylinder, `1 ≤ p < (n + 2)/2`.** -/
theorem sobolevEmbeddingLp_internal {n : ℕ} (hn : 0 < n)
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
  lp_bound_of_wholeSpace hn hΩ hp (wholeSpaceLpBound_of_one_le hn hp hpn) hT₀

end ReactionDiffusionLib.ParabolicEmbedding.LpGradient

end

end
