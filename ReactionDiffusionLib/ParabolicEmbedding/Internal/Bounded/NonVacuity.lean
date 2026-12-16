/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.TubularProjection
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.IsW21pSobolev
import PaperLib.Analysis.EllipticPDE.RegularDomains
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.Prod

/-!
# Non-vacuity of the parabolic Sobolev embedding on a bounded cylinder

The hypotheses of `ReactionDiffusionLib.ParabolicEmbedding.parabolic_sobolev_embedding` are
satisfiable by a nonzero function, in both regimes `0 < m < 1` and `1 < m < 2` of
`m = 2 − (n+2)/p`: take `n = 1`, `Ω` the unit ball of `ℝ¹`, `T₀ = 1`, and `u ≡ 1` on
`Q_T = Ω × (0, T]` (any `T`), with all derivatives zero; `p = 2` gives `m = 1/2` and `p = 4`
gives `m = 5/4`.

The same data show that the hypotheses of
`ReactionDiffusionLib.ParabolicEmbedding.parabolic_sobolev_embedding_gradient` (`n = 2`, `Ω` the
unit ball of `ℝ²`, `p = 1 < n + 2`) and of
`ReactionDiffusionLib.ParabolicEmbedding.parabolic_sobolev_embedding_lp` (`n = 1`, `p = 1 <
(n + 2)/2`) are satisfiable by a nonzero function.

## Main statements

* `ReactionDiffusionLib.ParabolicEmbedding.isW21pSobolev_const`
* `ReactionDiffusionLib.ParabolicEmbedding.parabolic_sobolev_embedding_hyps_holder`
* `ReactionDiffusionLib.ParabolicEmbedding.parabolic_sobolev_embedding_hyps_onePlus`
* `ReactionDiffusionLib.ParabolicEmbedding.parabolic_sobolev_embedding_gradient_hyps`
* `ReactionDiffusionLib.ParabolicEmbedding.parabolic_sobolev_embedding_lp_hyps`

## References

* Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial Differential Equations] (in Chinese),
  Peking University Press, 2003, Ch. 2, Theorem 2.3 and Theorem 3.4.
-/

public section

namespace ReactionDiffusionLib.ParabolicEmbedding

open MeasureTheory Set Metric TauCeti
open scoped ENNReal NNReal

/-- Lebesgue measure on `ℝⁿ × ℝ` is an additive Haar measure. -/
private instance isAddHaarMeasure_volume_euclidean_prod {n : ℕ} :
    (volume : Measure (EuclideanSpace ℝ (Fin n) × ℝ)).IsAddHaarMeasure :=
  inferInstanceAs ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod
    (volume : Measure ℝ)).IsAddHaarMeasure

/-- A constant function, with all derivatives zero, is in `W^{2,1}_p(Q)` on every bounded
`Q ⊆ ℝⁿ × ℝ`. -/
theorem isW21pSobolev_const {n : ℕ} (p : ℝ) {Q : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hQ : Bornology.IsBounded Q) (c : ℂ) :
    IsW21pSobolev p Q (fun _ => c) (fun _ => 0) (fun _ _ => 0) (fun _ _ _ => 0) := by
  have : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.2 hQ.measure_lt_top.ne
  exact ⟨memLp_const c, fun _ => memLp_const 0, fun _ _ => memLp_const 0, memLp_const 0,
    fun _ => hasWeakLineDerivOn_const c, fun _ _ => hasWeakLineDerivOn_const 0,
    hasWeakLineDerivOn_const c⟩

/-- The unit ball of `ℝ¹` is a bounded `C²` domain. -/
theorem isC2Domain_unitBall_one :
    EllipticPDE.IsC2Domain one_pos (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
  (EllipticPDE.isC2Domain_iff_isC2AlphaDomain_zero one_pos _).2
    (TauCeti.PDE.isC2AlphaDomain_ball one_pos 0 one_pos zero_le_one)

/-- **Non-vacuity, `0 < m < 1`:** with `n = 1`, `Ω` the unit ball, `p = 2` (so `m = 1/2`) and
`T₀ = 1`, all hypotheses of the bounded-cylinder embedding hold, for every `T ≥ T₀`, with the
nonzero function `u ≡ 1`. -/
theorem parabolic_sobolev_embedding_hyps_holder :
    EllipticPDE.IsC2Domain one_pos (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) ∧
      (1 : ℝ) ≤ 2 ∧ 0 < 2 - ((1 : ℕ) + 2 : ℝ) / 2 ∧
      (∀ k : ℤ, 2 - ((1 : ℕ) + 2 : ℝ) / 2 ≠ k) ∧ 2 - ((1 : ℕ) + 2 : ℝ) / 2 < 1 ∧
      (0 : ℝ) < 1 ∧
      ∀ T : ℝ, 1 ≤ T →
        IsW21pSobolev 2 (ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ×ˢ Ioc 0 T)
            (fun _ => (1 : ℂ)) (fun _ => 0) (fun _ _ => 0) (fun _ _ _ => 0) ∧
          ∃ X ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ×ˢ Ioc 0 T,
            (fun _ => (1 : ℂ)) X ≠ 0 := by
  refine ⟨isC2Domain_unitBall_one, by norm_num, by norm_num, ?_, by norm_num, one_pos,
    fun T hT => ⟨isW21pSobolev_const 2 (isBounded_ball.prod (isBounded_Ioc 0 T)) 1,
      ⟨(0, T), ⟨mem_ball_self one_pos, by linarith, le_rfl⟩, one_ne_zero⟩⟩⟩
  intro k hk
  norm_num at hk
  have h1 : (0 : ℝ) < k := by linarith
  have h2 : (k : ℝ) < 1 := by linarith
  have h1' : (0 : ℤ) < k := by exact_mod_cast h1
  have h2' : k < (1 : ℤ) := by exact_mod_cast h2
  omega

/-- **Non-vacuity, `1 < m < 2`:** with `n = 1`, `Ω` the unit ball, `p = 4` (so `m = 5/4`) and
`T₀ = 1`, all hypotheses of the bounded-cylinder embedding hold, for every `T ≥ T₀`, with the
nonzero function `u ≡ 1`. -/
theorem parabolic_sobolev_embedding_hyps_onePlus :
    EllipticPDE.IsC2Domain one_pos (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) ∧
      (1 : ℝ) ≤ 4 ∧ 0 < 2 - ((1 : ℕ) + 2 : ℝ) / 4 ∧
      (∀ k : ℤ, 2 - ((1 : ℕ) + 2 : ℝ) / 4 ≠ k) ∧ 1 < 2 - ((1 : ℕ) + 2 : ℝ) / 4 ∧
      (0 : ℝ) < 1 ∧
      ∀ T : ℝ, 1 ≤ T →
        IsW21pSobolev 4 (ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ×ˢ Ioc 0 T)
            (fun _ => (1 : ℂ)) (fun _ => 0) (fun _ _ => 0) (fun _ _ _ => 0) ∧
          ∃ X ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ×ˢ Ioc 0 T,
            (fun _ => (1 : ℂ)) X ≠ 0 := by
  refine ⟨isC2Domain_unitBall_one, by norm_num, by norm_num, ?_, by norm_num, one_pos,
    fun T hT => ⟨isW21pSobolev_const 4 (isBounded_ball.prod (isBounded_Ioc 0 T)) 1,
      ⟨(0, T), ⟨mem_ball_self one_pos, by linarith, le_rfl⟩, one_ne_zero⟩⟩⟩
  intro k hk
  norm_num at hk
  have h1 : (1 : ℝ) < k := by linarith
  have h2 : (k : ℝ) < 2 := by linarith
  have h1' : (1 : ℤ) < k := by exact_mod_cast h1
  have h2' : k < (2 : ℤ) := by exact_mod_cast h2
  omega

/-- **Non-vacuity of the gradient embedding:** with `n = 2`, `Ω` the unit ball, `p = 1`
(`1 ≤ p < n + 2`) and `T₀ = 1`, all hypotheses of `parabolic_sobolev_embedding_gradient` hold,
for every `T ≥ T₀`, with the nonzero function `u ≡ 1`. -/
theorem parabolic_sobolev_embedding_gradient_hyps :
    EllipticPDE.IsC2Domain two_pos (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      (1 : ℝ) ≤ 1 ∧ (1 : ℝ) < ((2 : ℕ) : ℝ) + 2 ∧ (0 : ℝ) < 1 ∧
      ∀ T : ℝ, 1 ≤ T →
        IsW21pSobolev 1 (ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Ioc 0 T)
            (fun _ => (1 : ℂ)) (fun _ => 0) (fun _ _ => 0) (fun _ _ _ => 0) ∧
          ∃ X ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Ioc 0 T,
            (fun _ => (1 : ℂ)) X ≠ 0 :=
  ⟨EllipticPDE.isC2Domain_ball two_pos 0 one_pos, le_rfl, by norm_num, one_pos,
    fun T hT => ⟨isW21pSobolev_const 1 (isBounded_ball.prod (isBounded_Ioc 0 T)) 1,
      ⟨(0, T), ⟨mem_ball_self one_pos, by linarith, le_rfl⟩, one_ne_zero⟩⟩⟩

/-- **Non-vacuity of the `L^{q₁}` embedding:** with `n = 1`, `Ω` the unit ball, `p = 1`
(`1 ≤ p < (n + 2)/2`) and `T₀ = 1`, all hypotheses of `parabolic_sobolev_embedding_lp` hold,
for every `T ≥ T₀`, with the nonzero function `u ≡ 1`. -/
theorem parabolic_sobolev_embedding_lp_hyps :
    EllipticPDE.IsC2Domain one_pos (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) ∧
      (1 : ℝ) ≤ 1 ∧ (1 : ℝ) < (((1 : ℕ) : ℝ) + 2) / 2 ∧ (0 : ℝ) < 1 ∧
      ∀ T : ℝ, 1 ≤ T →
        IsW21pSobolev 1 (ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ×ˢ Ioc 0 T)
            (fun _ => (1 : ℂ)) (fun _ => 0) (fun _ _ => 0) (fun _ _ _ => 0) ∧
          ∃ X ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ×ˢ Ioc 0 T,
            (fun _ => (1 : ℂ)) X ≠ 0 :=
  ⟨isC2Domain_unitBall_one, le_rfl, by norm_num, one_pos,
    fun T hT => ⟨isW21pSobolev_const 1 (isBounded_ball.prod (isBounded_Ioc 0 T)) 1,
      ⟨(0, T), ⟨mem_ball_self one_pos, by linarith, le_rfl⟩, one_ne_zero⟩⟩⟩

end ReactionDiffusionLib.ParabolicEmbedding

end
