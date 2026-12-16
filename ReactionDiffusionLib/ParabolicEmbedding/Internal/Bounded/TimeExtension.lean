/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.TimeCutoff
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.W21Norm
import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.Cylinder
import ReactionDiffusionLib.ParabolicEmbedding.Internal.W21NormBound
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Extension in time of `W^{2,1}_p(Ω × (0, T])` (internal)

For an open `Ω ⊆ ℝⁿ` of finite measure, `1 ≤ p < ∞` and `T₀ > 0`, every
`u ∈ W^{2,1}_p(Ω × (0, T])` (Chen, Definition 1.1, weak derivatives), `T ≥ T₀`, extends to
`v ∈ W^{2,1}_p(Ω × ℝ)` with `v = u` a.e. on `Ω × (0, T]`, `v` and its derivatives vanishing for
`t ∉ (−T, 3T)`, and every `L^p(Ω × ℝ)` norm of `v` and of
its derivatives at most `K ‖u‖_{W^{2,1}_p(Ω × (0, T])}`, where `K` depends only on `T₀`
(`IsW21pSobolev.exists_timeExtension`).

Construction: even reflection across `t = 0` (to `Ω × (−T, T)`), even reflection across `t = T`
(to `Ω × (−T, 3T)`), both from `TimeReflect.lean`, then multiplication by the cut-off
`timeCutoff T₀ T` of `TimeCutoff.lean`, equal to one on `[0, T]`, supported in
`[−T₀/2, T + T₀/2]`, with `|η'| ≤ 4B/T₀`. The constant is `K = 4 (1 + 4B/T₀)`.

## References

* Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial Differential Equations] (in Chinese),
  Peking University Press, 2003, Ch. 2, Definition 1.1 and Theorem 1.1.
* See also L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010.
-/

@[expose] public section
noncomputable section

namespace ReactionDiffusionLib.ParabolicEmbedding.Bounded

open MeasureTheory Set Filter TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology ContDiff

variable {n : ℕ}

local notation "𝕏" => EuclideanSpace ℝ (Fin n) × ℝ

theorem volume_prod_Ioo_lt_top {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩf : volume Ω < ⊤)
    (a b : ℝ) : volume (Ω ×ˢ Ioo a b) < ⊤ := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  exact ENNReal.mul_lt_top hΩf ENNReal.ofReal_lt_top

/-- The extension in time of one function: two reflections, as in `exists_timeExtension`. -/
def timeExt (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) (w : Fin 1 → ℝ) (f : 𝕏 → ℂ) :
    𝕏 → ℂ :=
  fun y => reflT (-1) w ((tHalf Ω (2 * T) (-1)).indicator
    (fun z => reflT 1 w ((tHalf Ω T 1).indicator f) (tShift T z))) (tShift (-T) y)

variable {p : ℝ}

/-- Each `L^p` norm of the extension is at most four times the norm on `tHalf Ω T 1`. -/
theorem eLpNorm_timeExt_le (hp : 1 ≤ p) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hΩf : volume Ω < ⊤) {T : ℝ} {w : Fin 1 → ℝ} (hw : ‖w 0‖ₑ = 1) {f : 𝕏 → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (tHalf Ω T 1))) (S : Set 𝕏) :
    eLpNorm (timeExt Ω T w f) (ENNReal.ofReal p) (volume.restrict S) ≤
      4 * eLpNorm f (ENNReal.ofReal p) (volume.restrict (tHalf Ω T 1)) := by
  have h1 : (1 : ℝ) * 1 = 1 := by norm_num
  have h2 : (-1 : ℝ) * -1 = 1 := by norm_num
  set g1 := reflT 1 w ((tHalf Ω T 1).indicator f) with hg1
  have hg1m : MemLp g1 (ENNReal.ofReal p) volume := by
    simpa using memLp_reflT h1 hp hw hΩ (volume_prod_Ioo_lt_top hΩf _ _) hf univ
  have hg1 : eLpNorm g1 (ENNReal.ofReal p) volume ≤
      2 * eLpNorm f (ENNReal.ofReal p) (volume.restrict (tHalf Ω T 1)) :=
    eLpNorm_reflT_le h1 hp hw hΩ (volume_prod_Ioo_lt_top hΩf _ _) hf
  set g2 : 𝕏 → ℂ := fun z => g1 (tShift T z) with hg2
  have hmp := measurePreserving_tShift (n := n) T
  have hg2e : eLpNorm g2 (ENNReal.ofReal p) volume = eLpNorm g1 (ENNReal.ofReal p) volume :=
    eLpNorm_comp_measurePreserving hg1m.aestronglyMeasurable hmp
  have hg2m : MemLp g2 (ENNReal.ofReal p) (volume.restrict (tHalf Ω (2 * T) (-1))) :=
    (hg1m.comp_measurePreserving hmp).restrict _
  set g3 := reflT (-1) w ((tHalf Ω (2 * T) (-1)).indicator g2) with hg3
  have hg3m : MemLp g3 (ENNReal.ofReal p) volume := by
    simpa using memLp_reflT h2 hp hw hΩ (volume_prod_Ioo_lt_top hΩf _ _) hg2m univ
  have hg3 : eLpNorm g3 (ENNReal.ofReal p) volume ≤
      2 * eLpNorm g2 (ENNReal.ofReal p) (volume.restrict (tHalf Ω (2 * T) (-1))) :=
    eLpNorm_reflT_le h2 hp hw hΩ (volume_prod_Ioo_lt_top hΩf _ _) hg2m
  have hg4 : eLpNorm (timeExt Ω T w f) (ENNReal.ofReal p) volume =
      eLpNorm g3 (ENNReal.ofReal p) volume :=
    eLpNorm_comp_measurePreserving hg3m.aestronglyMeasurable (measurePreserving_tShift (-T))
  calc eLpNorm (timeExt Ω T w f) (ENNReal.ofReal p) (volume.restrict S)
      ≤ eLpNorm (timeExt Ω T w f) (ENNReal.ofReal p) volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
    _ = eLpNorm g3 (ENNReal.ofReal p) volume := hg4
    _ ≤ 2 * eLpNorm g2 (ENNReal.ofReal p) volume :=
        hg3.trans (mul_le_mul_right (eLpNorm_mono_measure g2 Measure.restrict_le_self) 2)
    _ ≤ 2 * (2 * eLpNorm f (ENNReal.ofReal p) (volume.restrict (tHalf Ω T 1))) := by
        rw [hg2e]; gcongr
    _ = 4 * eLpNorm f (ENNReal.ofReal p) (volume.restrict (tHalf Ω T 1)) := by
        rw [← mul_assoc]; norm_num

/-- On `Ω × (0, T)` the extension is the function itself. -/
theorem timeExt_of_mem {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (w : Fin 1 → ℝ)
    (f : 𝕏 → ℂ) {y : 𝕏} (hy : y ∈ Ω ×ˢ Ioo 0 T) : timeExt Ω T w f y = f y := by
  obtain ⟨hx, ht0, htT⟩ := hy
  have hz : tShift (-T) y ∈ tHalf Ω (2 * T) (-1) := by
    refine ⟨by simpa [tShift] using hx, ⟨?_, ?_⟩, ?_⟩ <;>
      simp only [tShift, Prod.snd_add, mem_ofPred_eq] <;> linarith
  have hy1 : y ∈ tHalf Ω T 1 := ⟨hx, ⟨by linarith, htT⟩, by simp only [mem_ofPred_eq]; linarith⟩
  have hsh : tShift T (tShift (-T) y) = y := by
    simp only [tShift, add_assoc, Prod.mk_add_mk, add_zero, neg_add_cancel]
    exact add_zero y
  rw [timeExt, reflT_of_mem _ hz, hsh, reflT_of_mem _ hy1]

theorem tHalf_one_eq (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) :
    tHalf Ω T 1 = Ω ×ˢ Ioo 0 T := by
  ext ⟨x, t⟩
  simp only [tHalf, mem_prod, mem_inter_iff, mem_Ioo, mem_ofPred_eq, one_mul]
  constructor
  · rintro ⟨hx, ⟨-, h2⟩, h3⟩; exact ⟨hx, h3, h2⟩
  · rintro ⟨hx, h2, h3⟩; exact ⟨hx, ⟨by linarith, h3⟩, h2⟩

theorem tHalf_two_eq (Ω : Set (EuclideanSpace ℝ (Fin n))) {T : ℝ} (hT : 0 < T) :
    tHalf Ω (2 * T) (-1) = Ω ×ˢ Ioo (-T - T) (T - T) := by
  ext ⟨x, t⟩
  simp only [tHalf, mem_prod, mem_inter_iff, mem_Ioo, mem_ofPred_eq]
  constructor
  · rintro ⟨hx, ⟨h1, -⟩, h3⟩; exact ⟨hx, by linarith, by linarith⟩
  · rintro ⟨hx, h2, h3⟩; exact ⟨hx, ⟨by linarith, by linarith⟩, by linarith⟩

/-- A cut-off of the extension: `L^p(Ω × ℝ)` bound. -/
theorem eLpNorm_smul_timeExt_le (hp : 1 ≤ p) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩf : volume Ω < ⊤) {T : ℝ} {w : Fin 1 → ℝ} (hw : ‖w 0‖ₑ = 1)
    {f : 𝕏 → ℂ} (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (tHalf Ω T 1)))
    {c : ℝ → ℝ} (hc : Continuous c) (hcs : tsupport c ⊆ Ioo (-T) (3 * T)) {M : ℝ}
    (hM : ∀ t, |c t| ≤ M) :
    eLpNorm (fun y : 𝕏 => c y.2 • timeExt Ω T w f y) (ENNReal.ofReal p)
        (volume.restrict (Ω ×ˢ univ)) ≤
      ENNReal.ofReal M * (4 * eLpNorm f (ENNReal.ofReal p) (volume.restrict (tHalf Ω T 1))) := by
  have hb := eLpNorm_timeExt_le hp hΩ hΩf hw hf (Ω ×ˢ Ioo (-T) (3 * T))
  have hm : MemLp (timeExt Ω T w f) (ENNReal.ofReal p)
      (volume.restrict (Ω ×ˢ Ioo (-T) (3 * T))) :=
    lt_of_le_of_lt hb (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hf.eLpNorm_lt_top)
  exact (eLpNorm_smul_timeCutoff_le hΩ hc hcs hM hm.aestronglyMeasurable _).trans
    (mul_le_mul_right hb _)

/-- **Extension in time with a constant depending only on `T₀`.** -/
theorem _root_.ReactionDiffusionLib.ParabolicEmbedding.IsW21pSobolev.exists_timeExtension
    (hp : 1 ≤ p) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩf : volume Ω < ⊤) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ T : ℝ, T₀ ≤ T → ∀ (u ut : 𝕏 → ℂ) (ux : Fin n → 𝕏 → ℂ)
      (uxx : Fin n → Fin n → 𝕏 → ℂ), IsW21pSobolev p (Ω ×ˢ Ioc 0 T) u ut ux uxx →
      ∃ (v vt : 𝕏 → ℂ) (vx : Fin n → 𝕏 → ℂ) (vxx : Fin n → Fin n → 𝕏 → ℂ),
        IsW21pSobolev p (Ω ×ˢ univ) v vt vx vxx ∧ v =ᵐ[volume.restrict (Ω ×ˢ Ioc 0 T)] u ∧
        (∀ y : 𝕏, y.2 ∉ Ioo (-T) (3 * T) →
          v y = 0 ∧ vt y = 0 ∧ (∀ i, vx i y = 0) ∧ ∀ i j, vxx i j y = 0) ∧
        eLpNorm v (ENNReal.ofReal p) (volume.restrict (Ω ×ˢ univ)) ≤
          K * w21Norm (volume.restrict (Ω ×ˢ Ioc 0 T)) p u ut ux uxx ∧
        eLpNorm vt (ENNReal.ofReal p) (volume.restrict (Ω ×ˢ univ)) ≤
          K * w21Norm (volume.restrict (Ω ×ˢ Ioc 0 T)) p u ut ux uxx ∧
        (∀ i, eLpNorm (vx i) (ENNReal.ofReal p) (volume.restrict (Ω ×ˢ univ)) ≤
          K * w21Norm (volume.restrict (Ω ×ˢ Ioc 0 T)) p u ut ux uxx) ∧
        ∀ i j, eLpNorm (vxx i j) (ENNReal.ofReal p) (volume.restrict (Ω ×ˢ univ)) ≤
          K * w21Norm (volume.restrict (Ω ×ˢ Ioc 0 T)) p u ut ux uxx := by
  obtain ⟨B, hB⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  set K₁ : ℝ≥0∞ := ENNReal.ofReal (4 * B / T₀)
  refine ⟨4 * (1 + K₁), ENNReal.mul_ne_top (by norm_num)
    (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩),
    fun T hT u ut ux uxx h => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le hT₀ hT
  have hp0 : 0 < p := by linarith
  set W := w21Norm (volume.restrict (Ω ×ˢ Ioc 0 T)) p u ut ux uxx
  -- the chain of operations
  have hsub1 : tHalf Ω T 1 ⊆ Ω ×ˢ Ioc 0 T := by
    rw [tHalf_one_eq Ω T]; exact prod_mono le_rfl Ioo_subset_Ioc_self
  have h0 := h.of_subset hsub1 (by
    rw [(isOpen_tHalf hΩ T 1).interior_eq, tHalf_one_eq Ω T, interior_prod_Ioc hΩ])
  have h1 := (h0.reflectTime (σ := 1) (by norm_num) hp hΩ
    (volume_prod_Ioo_lt_top hΩf _ _)).translate hΩ T
  have h1' := h1.of_subset (tHalf_two_eq Ω hT0).le (by rw [tHalf_two_eq Ω hT0])
  have h2 := (h1'.reflectTime (σ := -1) (by norm_num) hp hΩ
    (volume_prod_Ioo_lt_top hΩf _ _)).translate hΩ (-T)
  have hsupp : tsupport (timeCutoff T₀ T) ⊆ Ioo (-(2 * T) - -T) (2 * T - -T) := fun t ht => by
    have h' := tsupport_timeCutoff_subset_Ioo hT₀ hT ht
    exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
  have h3 := h2.mul_timeCutoff hΩ (contDiff_timeCutoff T₀ T) hsupp (abs_timeCutoff_le T₀ T)
    (abs_deriv_timeCutoff_le hT₀ hB T)
  -- bounds
  obtain ⟨hu, hux, huxx, hut, -⟩ := h0
  have hsupp' := tsupport_timeCutoff_subset_Ioo hT₀ hT
  have hdsupp : tsupport (deriv (timeCutoff T₀ T)) ⊆ Ioo (-T) (3 * T) :=
    (tsupport_deriv_subset (𝕜 := ℝ)).trans hsupp'
  have hcont := (contDiff_timeCutoff T₀ T).continuous
  have hdcont : Continuous (deriv (timeCutoff T₀ T)) :=
    (contDiff_timeCutoff T₀ T).continuous_deriv (by simp)
  have hw1 : ‖(![(1 : ℝ)] 0)‖ₑ = 1 := by simp
  have hw2 : ‖((fun j => ![(1 : ℝ)] j * ![(-1 : ℝ)] j) 0)‖ₑ = 1 := by simp
  have hN {f : 𝕏 → ℂ} (hfW : eLpNorm f (ENNReal.ofReal p) (volume.restrict (Ω ×ˢ Ioc 0 T)) ≤ W) :
      eLpNorm f (ENNReal.ofReal p) (volume.restrict (tHalf Ω T 1)) ≤ W :=
    (eLpNorm_mono_measure _ (Measure.restrict_mono hsub1 le_rfl)).trans hfW
  have hK1 : (4 : ℝ≥0∞) ≤ 4 * (1 + K₁) := by
    calc (4 : ℝ≥0∞) = 4 * 1 := (mul_one 4).symm
      _ ≤ 4 * (1 + K₁) := by gcongr; exact le_self_add
  have hcomp {w : Fin 1 → ℝ} (hw : ‖w 0‖ₑ = 1) {f : 𝕏 → ℂ}
      (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (tHalf Ω T 1)))
      (hfW : eLpNorm f (ENNReal.ofReal p) (volume.restrict (Ω ×ˢ Ioc 0 T)) ≤ W) :
      eLpNorm (fun y : 𝕏 => timeCutoff T₀ T y.2 • timeExt Ω T w f y) (ENNReal.ofReal p)
        (volume.restrict (Ω ×ˢ univ)) ≤ 4 * (1 + K₁) * W := by
    refine (eLpNorm_smul_timeExt_le hp hΩ hΩf hw hf hcont hsupp' (abs_timeCutoff_le T₀ T)).trans
      ?_
    rw [ENNReal.ofReal_one, one_mul]
    exact (mul_le_mul_right (hN hfW) 4).trans (mul_le_mul_left hK1 W)
  refine ⟨_, _, _, _, h3, ?_, fun y hy => ?_, hcomp hw1 hu (eLpNorm_le_w21Norm hp0), ?_,
    fun i => hcomp hw1 (hux i) (eLpNorm_ux_le_w21Norm hp0 i),
    fun i j => hcomp hw1 (huxx i j) (h.eLpNorm_uxx_le_w21Norm hp0 hΩ i j)⟩
  · rw [← restrict_interior_prod_Ioc hΩ T, interior_prod_Ioc hΩ]
    filter_upwards [ae_restrict_mem (isOpen_prod_Ioo hΩ 0 T).measurableSet] with y hy
    change timeCutoff T₀ T y.2 • timeExt Ω T ![1] u y = u y
    rw [timeCutoff_eq_one hT₀ ⟨hy.2.1.le, hy.2.2.le⟩, one_smul, timeExt_of_mem _ _ hy]
  · have h0 : timeCutoff T₀ T y.2 = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm => hy (hsupp' hm)
    have h0' : deriv (timeCutoff T₀ T) y.2 = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm => hy (hdsupp hm)
    simp [h0, h0']
  · change eLpNorm ((fun y : 𝕏 => timeCutoff T₀ T y.2 • timeExt Ω T _ ut y) +
      fun y : 𝕏 => deriv (timeCutoff T₀ T) y.2 • timeExt Ω T ![1] u y) _ _ ≤ _
    refine (eLpNorm_add_le (ENNReal.one_le_ofReal.2 hp)).trans ?_
    have hA := eLpNorm_smul_timeExt_le hp hΩ hΩf
      (w := fun j => ![(1 : ℝ)] j * ![(-1 : ℝ)] j) hw2 hut hcont hsupp' (abs_timeCutoff_le T₀ T)
    have hB' := eLpNorm_smul_timeExt_le hp hΩ hΩf hw1 hu hdcont hdsupp
      (abs_deriv_timeCutoff_le hT₀ hB T)
    rw [ENNReal.ofReal_one, one_mul] at hA
    calc _ ≤ 4 * eLpNorm ut (ENNReal.ofReal p) (volume.restrict (tHalf Ω T 1)) +
          K₁ * (4 * eLpNorm u (ENNReal.ofReal p) (volume.restrict (tHalf Ω T 1))) :=
          add_le_add hA hB'
      _ ≤ 4 * W + K₁ * (4 * W) := by
          gcongr
          · exact hN (eLpNorm_ut_le_w21Norm hp0)
          · exact hN (eLpNorm_le_w21Norm hp0)
      _ = 4 * (1 + K₁) * W := by ring

end ReactionDiffusionLib.ParabolicEmbedding.Bounded

end
