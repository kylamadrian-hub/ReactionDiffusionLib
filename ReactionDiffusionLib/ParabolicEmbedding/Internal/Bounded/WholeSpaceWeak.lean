/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicEmbedding.Defs.HolderNormOnePlus
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.W21Norm
public import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.WeakToStrong
import ReactionDiffusionLib.ParabolicEmbedding.SobolevEmbeddingWholeSpace
import ReactionDiffusionLib.ParabolicEmbedding.Internal.SupBound

/-!
# The whole-space embedding for weak derivatives, in Chen's coordinates (internal)

The theorem `ReactionDiffusionLib.ParabolicEmbedding.parabolic_sobolev_embedding_wholeSpace` is
stated for Krylov's strong class `W^{1,2}_p(ℝ^{d+1})` (time first) with the sup-norm parabolic
distance `δ̄` (Chen, Ch. 1, (3.1)). The bounded-domain theorem
(`parabolic_sobolev_embedding`) is stated for Chen's weak class `IsW21pSobolev` on
`EuclideanSpace ℝ (Fin n) × ℝ` with the Euclidean parabolic distance `δ` (Chen, (1.1)). This file
restates the whole-space result in the latter setting:

* `IsW21pSobolev.exists_holderNormOnePlus_univ`: for `p > n + 2`, `α = 1 − (n+2)/p`, every
  `u ∈ W^{2,1}_p(ℝ^{n+1})` (weak derivatives) has a continuous representative `U` with classical
  spatial derivatives and `|U|_{1+α;ℝ^{n+1}} ≤ C(n, p) ‖u‖_{W^{2,1}_p(ℝ^{n+1})}`.

Ingredients: `IsW21pSobolev.isW12pSobolev_univ` (weak ⊂ strong on the whole space), the
measure-preserving changes of coordinates `toSpaceFirst` / `toTimeFirst`, and `δ̄ ≤ δ`
(`parabolicDist_toSupCoord_le`), so that each Hölder seminorm for `δ` is at most the one for `δ̄`.

## References

* Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial Differential Equations] (in Chinese),
  Peking University Press, 2003, Ch. 1, (1.1), (3.1); Ch. 2, Definition 1.1, (3.12), Theorem 3.4.
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, AMS GSM 96,
  Definition 2.2.1, Exercise 10.1.14.
-/

@[expose] public section
noncomputable section

namespace ReactionDiffusionLib.ParabolicEmbedding.Bounded

open MeasureTheory Filter Set TauCeti
open scoped ENNReal NNReal Topology

variable {n : ℕ}

/-- `(x, t) ↦ (x, t)` with `x` read in the sup norm: Chen's Euclidean space-first coordinates to
the space-first coordinates `(Fin n → ℝ) × ℝ` of the whole-space embedding. -/
def toSupCoord (X : EuclideanSpace ℝ (Fin n) × ℝ) : (Fin n → ℝ) × ℝ :=
  (WithLp.ofLp X.1, X.2)

theorem continuous_toSupCoord : Continuous (toSupCoord (n := n)) :=
  ((PiLp.continuous_ofLp 2 _).comp continuous_fst).prodMk continuous_snd

theorem parabolicDist_toSupCoord_le (X Y : EuclideanSpace ℝ (Fin n) × ℝ) :
    parabolicDist (toSupCoord X) (toSupCoord Y) ≤ parabolicDist X Y := by
  unfold parabolicDist toSupCoord
  refine max_le_max ?_ le_rfl
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  simpa using PiLp.norm_apply_le (X.1 - Y.1) i

theorem toSupCoord_injective : Function.Injective (toSupCoord (n := n)) := by
  rintro ⟨x, t⟩ ⟨y, s⟩ h
  simp only [toSupCoord, Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  have : x = y := by simpa using congrArg (WithLp.toLp 2) h1
  rw [this]


/-- `(x, t) ↦ (t, x)`, Chen's space-first Euclidean coordinates to Krylov's time-first ones; the
inverse of `toSpaceFirst`. -/
def toTimeFirst (X : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ × (Fin n → ℝ) :=
  (X.2, WithLp.ofLp X.1)

theorem measurePreserving_toTimeFirst :
    MeasurePreserving (toTimeFirst (n := n)) volume volume := by
  have h1 : MeasurePreserving
      (Prod.map WithLp.ofLp id : EuclideanSpace ℝ (Fin n) × ℝ → (Fin n → ℝ) × ℝ)
      volume volume :=
    (PiLp.volume_preserving_ofLp (Fin n)).prod (MeasurePreserving.id volume)
  have h2 : MeasurePreserving (Prod.swap : (Fin n → ℝ) × ℝ → ℝ × (Fin n → ℝ)) volume volume :=
    Measure.measurePreserving_swap
  exact h2.comp h1

theorem toSpaceFirst_toTimeFirst (X : EuclideanSpace ℝ (Fin n) × ℝ) :
    toSpaceFirst (toTimeFirst X) = X := by
  simp [toSpaceFirst, toTimeFirst]

section Compare

variable {F : Type*} [NormedAddCommGroup F]

theorem supNormOn_comp_toSupCoord_le (f : (Fin n → ℝ) × ℝ → F) :
    supNormOn univ (f ∘ toSupCoord) ≤ supNormOn univ f :=
  iSup₂_le fun X _ => le_iSup₂_of_le (toSupCoord X) (mem_univ _) le_rfl

theorem holderSeminormOn_comp_toSupCoord_le {α : ℝ} (hα : 0 ≤ α) (f : (Fin n → ℝ) × ℝ → F) :
    holderSeminormOn α univ (f ∘ toSupCoord) ≤ holderSeminormOn α univ f := by
  refine iSup₂_le fun X _ => iSup₂_le fun Y _ => iSup_le fun hXY => ?_
  have hne : toSupCoord X ≠ toSupCoord Y := toSupCoord_injective.ne hXY
  have hpos : 0 < parabolicDist (toSupCoord X) (toSupCoord Y) := parabolicDist_pos hne
  refine le_iSup₂_of_le (toSupCoord X) (mem_univ _)
    (le_iSup₂_of_le (toSupCoord Y) (mem_univ _) (le_iSup_of_le hne ?_))
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (norm_nonneg _)
    (Real.rpow_pos_of_pos hpos α) (Real.rpow_le_rpow hpos.le ?_ hα))
  exact parabolicDist_toSupCoord_le X Y

theorem timeHolderSeminormOn_comp_toSupCoord_le (β : ℝ) (f : (Fin n → ℝ) × ℝ → F) :
    timeHolderSeminormOn β univ univ (f ∘ toSupCoord) ≤ timeHolderSeminormOn β univ univ f :=
  iSup₂_le fun x _ => le_iSup₂_of_le (WithLp.ofLp x) (mem_univ _) le_rfl

theorem holderNormOnePlus_comp_toSupCoord_le {α : ℝ} (hα : 0 ≤ α) (f : (Fin n → ℝ) × ℝ → F)
    (G : Fin n → (Fin n → ℝ) × ℝ → F) :
    holderNormOnePlus α univ univ univ (f ∘ toSupCoord) (fun i => G i ∘ toSupCoord) ≤
      holderNormOnePlus α univ univ univ f G := by
  unfold holderNormOnePlus
  simp only [univ_prod_univ]
  gcongr with i _ i _
  · exact supNormOn_comp_toSupCoord_le f
  · exact supNormOn_comp_toSupCoord_le (G i)
  · exact holderSeminormOn_comp_toSupCoord_le hα (G i)
  · exact timeHolderSeminormOn_comp_toSupCoord_le _ f

end Compare


theorem eLpNorm_comp_toSpaceFirst {p : ℝ≥0∞} {f : EuclideanSpace ℝ (Fin n) × ℝ → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (f ∘ toSpaceFirst) p volume = eLpNorm f p volume :=
  eLpNorm_comp_measurePreserving hf measurePreserving_toSpaceFirst

theorem w21Norm_comp_toSpaceFirst {p : ℝ} {u ut : EuclideanSpace ℝ (Fin n) × ℝ → ℂ}
    {ux : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ}
    {uxx : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ}
    (h : IsW21pSobolev p univ u ut ux uxx) :
    w21Norm volume p (u ∘ toSpaceFirst) (ut ∘ toSpaceFirst) (fun i => ux i ∘ toSpaceFirst)
      (fun i j => uxx i j ∘ toSpaceFirst) = w21Norm volume p u ut ux uxx := by
  obtain ⟨hu, hux, huxx, hut, -⟩ := h
  rw [Measure.restrict_univ] at hu hut
  simp only [Measure.restrict_univ] at hux huxx
  unfold w21Norm
  rw [eLpNorm_comp_toSpaceFirst hu.aestronglyMeasurable,
    eLpNorm_comp_toSpaceFirst hut.aestronglyMeasurable]
  simp only [eLpNorm_comp_toSpaceFirst (hux _).aestronglyMeasurable,
    eLpNorm_comp_toSpaceFirst (huxx _ _).aestronglyMeasurable]

/-- **Parabolic Sobolev embedding on the whole space, weak derivatives, Chen's coordinates.**
For `p > n + 2` and `α = 1 − (n+2)/p`, every `u ∈ W^{2,1}_p(ℝ^{n+1})` in the sense of Chen,
Definition 1.1 (weak derivatives) has a continuous representative `U` with classical spatial
derivatives `G i = D_i U` everywhere and `|U|_{1+α;ℝ^{n+1}} ≤ C(n, p) ‖u‖_{W^{2,1}_p(ℝ^{n+1})}`,
the norm (3.12) with the Euclidean parabolic distance (1.1). Obtained from the theorem
`parabolic_sobolev_embedding_wholeSpace` (Krylov's class, sup-norm distance) through
`IsW21pSobolev.isW12pSobolev_univ`; the Euclidean distance dominates the sup-norm one. -/
theorem _root_.ReactionDiffusionLib.ParabolicEmbedding.IsW21pSobolev.exists_holderNormOnePlus_univ
    {p : ℝ} (hp : (n : ℝ) + 2 < p) :
    ∃ C : ℝ≥0, ∀ (u ut : EuclideanSpace ℝ (Fin n) × ℝ → ℂ)
      (ux : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ)
      (uxx : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ),
      IsW21pSobolev p univ u ut ux uxx →
      ∃ (U : EuclideanSpace ℝ (Fin n) × ℝ → ℂ) (G : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ),
        Continuous U ∧ U =ᵐ[volume] u ∧
        (∀ i (X : EuclideanSpace ℝ (Fin n) × ℝ),
          HasDerivAt (fun s : ℝ => U (X.1 + s • EuclideanSpace.single i 1, X.2)) (G i X) 0) ∧
        holderNormOnePlus (1 - (n + 2 : ℝ) / p) univ univ univ U G ≤
          C * w21Norm volume p u ut ux uxx := by
  obtain ⟨C, hC⟩ := parabolic_sobolev_embedding_wholeSpace (d := n) hp
  refine ⟨C, fun u ut ux uxx h => ?_⟩
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  obtain ⟨U', G', hU'c, hU'ae, hG', hnorm⟩ := hC _ _ _ _ (h.isW12pSobolev_univ hp1)
  refine ⟨U' ∘ toSupCoord, fun i => G' i ∘ toSupCoord, hU'c.comp continuous_toSupCoord, ?_,
    fun i X => ?_, ?_⟩
  · filter_upwards [measurePreserving_toTimeFirst.quasiMeasurePreserving.ae hU'ae] with X hX
    rw [Function.comp_apply, toSpaceFirst_toTimeFirst] at hX
    exact hX
  · change HasDerivAt _ (G' i (toSupCoord X)) 0
    convert hG' i (toSupCoord X) using 2 with s
    simp [toSupCoord]
  · have hα : 0 ≤ 1 - (n + 2 : ℝ) / p := by
      rw [sub_nonneg, div_le_one hp0]; exact hp.le
    calc holderNormOnePlus (1 - (n + 2 : ℝ) / p) univ univ univ (U' ∘ toSupCoord)
          (fun i => G' i ∘ toSupCoord)
        ≤ holderNormOnePlus (1 - (n + 2 : ℝ) / p) univ univ univ U' G' :=
          holderNormOnePlus_comp_toSupCoord_le hα U' G'
      _ ≤ _ := hnorm
      _ = C * w21Norm volume p u ut ux uxx := by rw [w21Norm_comp_toSpaceFirst h]

end ReactionDiffusionLib.ParabolicEmbedding.Bounded

end

end
