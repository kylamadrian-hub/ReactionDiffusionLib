/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicEmbedding.Internal.LpGradient.OneCutoff
public import ReactionDiffusionLib.ParabolicEmbedding.Internal.LpGradient.WholeSpaceBound
public import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.Cylinder

/-!
# The whole-space `L^q` bounds for `W^{2,1}_1(ℝⁿ⁺¹)` (internal)

For `n ≥ 1`:

* `wholeSpaceGradBound_one`: `WholeSpaceGradBound n 1 ((n+2)·1/(n+2−1))`, i.e.
  `‖D_i u‖_{L^{(n+2)/(n+1)}(ℝⁿ⁺¹)} ≤ C ‖u‖_{W^{2,1}_1(ℝⁿ⁺¹)}`;
* `wholeSpaceLpBound_one`: `WholeSpaceLpBound n 1 ((n+2)·1/(n+2−2))`, i.e.
  `‖u‖_{L^{(n+2)/n}(ℝⁿ⁺¹)} ≤ C ‖u‖_{W^{2,1}_1(ℝⁿ⁺¹)}`.

The bounds of `OneCutoff.lean` are applied to the mollifications `u_k = u ⋆ ρ_k`, whose time
derivative and spatial second derivatives are the mollifications of the weak ones
(`dirD_mollify`); mollification is an `L¹` contraction, and Fatou's lemma along an almost
everywhere convergent subsequence (`eLpNorm_le_of_mollify_le`) passes the bounds to `u`. The mixed
second derivatives `D_i D_j u`, `i > j`, are controlled through the a.e. symmetry of the weak
Hessian (`IsW21pSobolev.uxx_symm_interior`).

## References

* Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial Differential Equations] (in Chinese),
  Peking University Press, 2003, Ch. 2, Theorem 2.3, pp. 29–31.
* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasi-linear Equations
  of Parabolic Type*, AMS, 1968, Ch. II, Lemma 3.3, p. 80.
-/

@[expose] public section
noncomputable section

namespace ReactionDiffusionLib.ParabolicEmbedding.LpGradient

open MeasureTheory Set Filter TauCeti
open ReactionDiffusionLib.ParabolicEmbedding.Bounded
open scoped ENNReal NNReal Topology

variable {n : ℕ}

local notation "𝕏" => EuclideanSpace ℝ (Fin n) × ℝ
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The data of a weak `W^{2,1}_1(ℝⁿ⁺¹)` function, mollified, at `p = 1`. -/
theorem mollify_data_one {u ut : 𝕏 → ℂ} {ux : Fin n → 𝕏 → ℂ}
    {uxx : Fin n → Fin n → 𝕏 → ℂ} (h : IsW21pSobolev 1 univ u ut ux uxx) (k : ℕ) :
    ContDiff ℝ 3 (mollify volume k u) ∧ MemLp (mollify volume k u) 1 volume ∧
      (∀ j, MemLp (dirD (eX j) (mollify volume k u)) 1 volume) ∧
      (∫⁻ z, ‖dirD eT (mollify volume k u) z‖ₑ) + ∫⁻ z, hessX (mollify volume k u) z ≤
        eLpNorm ut 1 volume + ∑ i, ∑ j, eLpNorm (uxx j i) 1 volume := by
  have h' : IsW21pSobolev ((1 : ℝ≥0) : ℝ) univ u ut ux uxx := by simpa using h
  obtain ⟨hc, hm, hD, hDm, -⟩ := mollify_data le_rfl h' k
  obtain ⟨hu, hux, huxx, hut, hdu, hdux, hdt⟩ := h
  simp only [Measure.restrict_univ, ENNReal.ofReal_one] at hu hux huxx hut
  have hli : ∀ {f : 𝕏 → ℂ}, MemLp f 1 volume → LocallyIntegrable f volume :=
    fun hf => hf.locallyIntegrable le_rfl
  have hmol : ∀ {f : 𝕏 → ℂ}, MemLp f 1 volume → MemLp (mollify volume k f) 1 volume := by
    intro f hf
    have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
    exact memLp_mollify volume ENNReal.one_ne_top k hf
  have hT : dirD eT (mollify volume k u) = mollify volume k ut := dirD_mollify k (hli hu) hdt
  have hDD : ∀ i j, dirD (eX i) (dirD (eX j) (mollify volume k u)) =
      mollify volume k (uxx j i) := fun i j => by
    rw [hD j]; exact dirD_mollify k (hli (hux j)) (hdux j i)
  have hone : ∀ {f : 𝕏 → ℂ}, MemLp f 1 volume →
      ∫⁻ z, ‖mollify volume k f z‖ₑ ≤ eLpNorm f 1 volume := fun hf => by
    rw [← eLpNorm_one_eq_lintegral_eNorm (hmol hf).aestronglyMeasurable]
    exact eLpNorm_mollify_le le_rfl ENNReal.one_ne_top k hf
  have hcm : ∀ {f : 𝕏 → ℂ}, MemLp f 1 volume →
      Measurable fun z => ‖mollify volume k f z‖ₑ := fun hf =>
    (continuous_mollify volume k (hli hf)).measurable.eNorm
  refine ⟨hc, by simpa using hm, fun j => by rw [hD j]; simpa using hDm j, ?_⟩
  refine add_le_add (by rw [hT]; exact hone hut) ?_
  simp only [hessX, hDD]
  rw [lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun j _ => hcm (huxx j i)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [lintegral_finsetSum _ fun j _ => hcm (huxx j i)]
  exact Finset.sum_le_sum fun j _ => hone (huxx j i)

theorem eLpNorm_ux_le_of_isW21_one (hn : 0 < n) :
    ∃ C : ℝ≥0, ∀ (u ut : 𝕏 → ℂ) (ux : Fin n → 𝕏 → ℂ) (uxx : Fin n → Fin n → 𝕏 → ℂ),
      IsW21pSobolev 1 univ u ut ux uxx → ∀ i,
        eLpNorm (ux i) (ENNReal.ofReal ((n + 2) / (n + 1))) volume ≤
          C * (eLpNorm ut 1 volume + ∑ i, ∑ j, eLpNorm (uxx j i) 1 volume) := by
  obtain ⟨C, hC⟩ := eLpNorm_dirD_le_one_of_memLp (n := n) hn
  refine ⟨C, fun u ut ux uxx h i => ?_⟩
  have hux : MemLp (ux i) 1 volume := by
    have := h.2.1 i
    simpa only [Measure.restrict_univ, ENNReal.ofReal_one] using this
  have h' : IsW21pSobolev ((1 : ℝ≥0) : ℝ) univ u ut ux uxx := by simpa using h
  refine eLpNorm_le_of_mollify_le one_ne_zero le_rfl ENNReal.one_ne_top hux fun k => ?_
  obtain ⟨hc, hm, hDm, hSH⟩ := mollify_data_one h k
  obtain ⟨-, -, hD, -, -⟩ := mollify_data le_rfl h' k
  rw [← hD i]
  exact (hC _ hc hm hDm i).trans (mul_le_mul_right hSH _)

theorem eLpNorm_u_le_of_isW21_one (hn : 0 < n) :
    ∃ C : ℝ≥0, ∀ (u ut : 𝕏 → ℂ) (ux : Fin n → 𝕏 → ℂ) (uxx : Fin n → Fin n → 𝕏 → ℂ),
      IsW21pSobolev 1 univ u ut ux uxx →
        eLpNorm u (ENNReal.ofReal ((n + 2) / n)) volume ≤
          C * (eLpNorm ut 1 volume + ∑ i, ∑ j, eLpNorm (uxx j i) 1 volume) := by
  obtain ⟨C, hC⟩ := eLpNorm_le_one_of_memLp (n := n) hn
  refine ⟨C, fun u ut ux uxx h => ?_⟩
  have hu : MemLp u 1 volume := by
    have := h.1
    simpa only [Measure.restrict_univ, ENNReal.ofReal_one] using this
  refine eLpNorm_le_of_mollify_le one_ne_zero le_rfl ENNReal.one_ne_top hu fun k => ?_
  obtain ⟨hc, hm, hDm, hSH⟩ := mollify_data_one h k
  exact (hC _ (hc.of_le (by norm_num)) hm hDm).trans (mul_le_mul_right hSH _)

/-- `‖u_t‖₁ + Σ_{i,j} ‖D_j D_i u‖₁ ≤ (1 + n²) ‖u‖_{W^{2,1}_1}` on the whole space. -/
theorem sum_eLpNorm_le_w21Norm_one {u ut : 𝕏 → ℂ} {ux : Fin n → 𝕏 → ℂ}
    {uxx : Fin n → Fin n → 𝕏 → ℂ} (h : IsW21pSobolev 1 univ u ut ux uxx) :
    eLpNorm ut 1 volume + ∑ i, ∑ j, eLpNorm (uxx j i) 1 volume ≤
      ((1 : ℝ≥0) + (n : ℝ≥0) * n : ℝ≥0) * w21Norm volume 1 u ut ux uxx := by
  have hsymm : ∀ i j, uxx i j =ᵐ[volume] uxx j i := fun i j => by
    have := h.uxx_symm_interior i j
    rwa [interior_univ, Measure.restrict_univ] at this
  have h1 : ∀ {f : 𝕏 → ℂ}, eLpNorm f 1 volume = eLpNorm f (ENNReal.ofReal 1) volume := by
    simp
  calc eLpNorm ut 1 volume + ∑ i, ∑ j, eLpNorm (uxx j i) 1 volume
      ≤ w21Norm volume 1 u ut ux uxx +
          ∑ _i : Fin n, ∑ _j : Fin n, w21Norm volume 1 u ut ux uxx := by
        rw [h1]
        refine add_le_add (eLpNorm_ut_le_w21Norm one_pos) (Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun j _ => ?_)
        rw [h1]
        exact eLpNorm_uxx_le_w21Norm one_pos hsymm j i
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- **The whole-space gradient bound at `p = 1`.** -/
theorem wholeSpaceGradBound_one (hn : 0 < n) :
    WholeSpaceGradBound n 1 ((n + 2) * 1 / (n + 2 - 1)) := by
  obtain ⟨C, hC⟩ := eLpNorm_ux_le_of_isW21_one (n := n) hn
  refine ⟨C * (1 + n * n), fun u ut ux uxx h i => ?_⟩
  have hq : ((n : ℝ) + 2) * 1 / (n + 2 - 1) = (n + 2) / (n + 1) := by ring_nf
  rw [hq]
  refine (hC u ut ux uxx h i).trans ?_
  rw [ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul_right (sum_eLpNorm_le_w21Norm_one h) _

/-- **The whole-space `L^q` bound at `p = 1`.** -/
theorem wholeSpaceLpBound_one (hn : 0 < n) :
    WholeSpaceLpBound n 1 ((n + 2) * 1 / (n + 2 - 2 * 1)) := by
  obtain ⟨C, hC⟩ := eLpNorm_u_le_of_isW21_one (n := n) hn
  refine ⟨C * (1 + n * n), fun u ut ux uxx h => ?_⟩
  have hq : ((n : ℝ) + 2) * 1 / (n + 2 - 2 * 1) = (n + 2) / n := by ring_nf
  rw [hq]
  refine (hC u ut ux uxx h).trans ?_
  rw [ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul_right (sum_eLpNorm_le_w21Norm_one h) _

end ReactionDiffusionLib.ParabolicEmbedding.LpGradient

end

end
