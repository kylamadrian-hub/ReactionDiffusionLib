/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Refl.Reflect
public import TauCeti.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Instances.Matrix
import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.ChartFlat

/-!
# Properties of the reflected fields: bounds, continuity, integrability (internal)

For a Neumann chart `F` on `B_ρ` and `ρ₁ < ρ`:

* `Mf F z` is the Jacobian matrix `(∂_k F_i)`, with `det (Mf F z) = det DF(z)` (`det_Mf`);
  on `B̄_{ρ₁}` the entries of `Mf`, of its inverse, and the second derivatives `∂_l ∂_k F_i` are
  bounded, and `|det DF| ≥ c > 0` (`exists_chart_bounds`);
* `fold` maps `B_ρ` into the closed upper half, so `F ∘ fold` maps it into `Ω̄`
  (`mem_closure_F_fold`);
* `memLp_comp_fold`: `g ∘ (F ∘ fold)` is in `L^q(B_{ρ₁} × J)` for `g ∈ L^q(Ω × J)`, with the
  norm bound `eLpNorm_comp_fold_le` (change of variables on the upper half, the reflection on
  the lower half);
* `continuousWithinAt_sg_mul`: `s_0 g` is continuous where `g` is continuous and vanishes on
  `{z₀ = 0}`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Refl.exists_chart_bounds`
* `ReactionDiffusionLib.LamLou.Internal.Ch01Refl.eLpNorm_comp_fold_le`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Refl

open MeasureTheory Set Filter TopologicalSpace Metric Matrix
open ReactionDiffusionLib.ParabolicEmbedding.Bounded
open scoped ENNReal NNReal Topology

variable {n : ℕ}

local notation "𝕏" => EuclideanSpace ℝ (Fin n) × ℝ
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The Jacobian matrix `(∂_k F_i)_{k i}`. -/
def Mf (F : 𝔼 → 𝔼) (z : 𝔼) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k i => jac F k i z

/-- The second derivatives `∂_l ∂_k F_i`. -/
def Hf (F : 𝔼 → 𝔼) (z : 𝔼) (k l i : Fin n) : ℝ := sd (jac F k i) l z

theorem jac_eq {F : 𝔼 → 𝔼} {z : 𝔼} (hF : DifferentiableAt ℝ F z) (k i : Fin n) :
    jac F k i z = fderiv ℝ F z (EuclideanSpace.single k 1) i := by
  have h : fderiv ℝ (fun y => F y i) z =
      (EuclideanSpace.proj i : 𝔼 →L[ℝ] ℝ).comp (fderiv ℝ F z) :=
    ((EuclideanSpace.proj i : 𝔼 →L[ℝ] ℝ).hasFDerivAt.comp z hF.hasFDerivAt).fderiv
  simp [jac, sd, h]

theorem det_Mf {F : 𝔼 → 𝔼} {z : 𝔼} (hF : DifferentiableAt ℝ F z) :
    (Mf F z).det = (fderiv ℝ F z).det := by
  set b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have h : Mf F z = (LinearMap.toMatrix b b (fderiv ℝ F z : 𝔼 →ₗ[ℝ] 𝔼))ᵀ := by
    ext k i
    simp [Mf, jac_eq hF, LinearMap.toMatrix_apply, b]
  rw [h, det_transpose, LinearMap.det_toMatrix]

/-- **Bounds on a closed sub-ball.** -/
theorem exists_chart_bounds (hn : 0 < n) {Ω : Set 𝔼} {x₀ : 𝔼} {ρ ρ₁ : ℝ} {F : 𝔼 → 𝔼}
    (hF : IsNeumannChart hn Ω x₀ ρ F) (hρ₁ : ρ₁ < ρ) :
    ∃ K c : ℝ, 0 ≤ K ∧ 0 < c ∧ ∀ z ∈ closedBall (0 : 𝔼) ρ₁,
      (∀ k i, |jac F k i z| ≤ K) ∧ (∀ k l i, |Hf F z k l i| ≤ K) ∧
      (∀ i k, |(Mf F z)⁻¹ i k| ≤ K) ∧ c ≤ |(fderiv ℝ F z).det| ∧ IsUnit (Mf F z).det := by
  have hK : IsCompact (closedBall (0 : 𝔼) ρ₁) := isCompact_closedBall 0 ρ₁
  have hsub : closedBall (0 : 𝔼) ρ₁ ⊆ ball 0 ρ := closedBall_subset_ball hρ₁
  have hjac : ∀ k i, ContDiffOn ℝ 1 (jac F k i) (ball 0 ρ) := fun k i =>
    contDiffOn_sd isOpen_ball (contDiffOn_component hF.contDiffOn i) k
  have hFd : ∀ z ∈ ball (0 : 𝔼) ρ, DifferentiableAt ℝ F z := fun z hz =>
    (hF.contDiffOn.differentiableOn (by norm_num) z hz).differentiableAt (isOpen_ball.mem_nhds hz)
  have hMc : ContinuousOn (Mf F) (ball 0 ρ) :=
    continuousOn_pi.2 fun k => continuousOn_pi.2 fun i => (hjac k i).continuousOn
  have hdet : ∀ z ∈ ball (0 : 𝔼) ρ, (Mf F z).det ≠ 0 := fun z hz => by
    rw [det_Mf (hFd z hz)]; exact hF.det_ne z hz
  have hinvc : ContinuousOn (fun z => (Mf F z)⁻¹) (ball 0 ρ) := by
    intro z hz
    refine ((continuousAt_matrix_inv _ ?_).comp_continuousWithinAt (hMc z hz))
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (hdet z hz)
  have hH : ∀ k l i, ContinuousOn (fun z => Hf F z k l i) (ball 0 ρ) := fun k l i =>
    ((hjac k i).continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_apply continuousOn_const
  obtain ⟨M1, hM1⟩ := exists_bound_of_isCompact (ι := Fin n × Fin n) hK
    (a := fun p z => jac F p.1 p.2 z) fun p => ((hjac p.1 p.2).continuousOn).mono hsub
  obtain ⟨M2, hM2⟩ := exists_bound_of_isCompact (ι := Fin n × Fin n × Fin n) hK
    (a := fun p z => Hf F z p.1 p.2.1 p.2.2) fun p => (hH _ _ _).mono hsub
  obtain ⟨M3, hM3⟩ := exists_bound_of_isCompact (ι := Fin n × Fin n) hK
    (a := fun p z => (Mf F z)⁻¹ p.1 p.2) fun p =>
      ((continuous_apply_apply p.1 p.2).comp_continuousOn hinvc).mono hsub
  obtain ⟨c, -, hc, hcK, -⟩ := MeasureTheory.exists_det_bounds_of_isCompact isOpen_ball
    (hF.contDiffOn.of_le (by norm_num)) hK hsub fun z hz => hF.det_ne z (hsub hz)
  refine ⟨M1 + M2 + M3, c, by positivity, hc, fun z hz => ⟨fun k i => ?_, fun k l i => ?_,
    fun i k => ?_, hcK z hz, (hdet z (hsub hz)).isUnit⟩⟩
  · exact (hM1 (k, i) z hz).trans (by linarith [NNReal.coe_nonneg M2, NNReal.coe_nonneg M3])
  · exact (hM2 (k, l, i) z hz).trans (by linarith [NNReal.coe_nonneg M1, NNReal.coe_nonneg M3])
  · exact (hM3 (i, k) z hz).trans (by linarith [NNReal.coe_nonneg M1, NNReal.coe_nonneg M2])

/-- `F ∘ fold` maps `B_ρ` into `Ω̄`. -/
theorem mem_closure_F_fold (hn : 0 < n) {Ω : Set 𝔼} {x₀ : 𝔼} {ρ : ℝ} {F : 𝔼 → 𝔼}
    (hF : IsNeumannChart hn Ω x₀ ρ F) {z : 𝔼} (hz : z ∈ ball (0 : 𝔼) ρ) :
    F (fold hn z) ∈ closure Ω := by
  have hz' : fold hn z ∈ ball (0 : 𝔼) ρ := by
    simpa [mem_ball, dist_zero_right, norm_fold] using hz
  rcases (abs_nonneg (z ⟨0, hn⟩)).lt_or_eq with h | h
  · exact subset_closure (hF.mem_of_pos _ hz' (by rw [fold_apply_zero]; exact h))
  · exact frontier_subset_closure
      (hF.frontier_of_zero _ hz' (by rw [fold_apply_zero]; exact h.symm))

/-- `s_0 g` is continuous within `S` at points where `g` is, if `g` vanishes on `{z₀ = 0}`. -/
theorem continuousWithinAt_sg_mul (hn : 0 < n) {S : Set 𝕏} {g : 𝕏 → ℝ} {z : 𝕏}
    (hg : ContinuousWithinAt g S z) (h0 : z.1 ⟨0, hn⟩ = 0 → g z = 0) (k : Fin n) :
    ContinuousWithinAt (fun w => sg hn k w.1 * g w) S z := by
  have hc0 : Continuous fun w : 𝕏 => w.1 ⟨0, hn⟩ :=
    (EuclideanSpace.proj (⟨0, hn⟩ : Fin n)).continuous.comp continuous_fst
  rcases lt_trichotomy (z.1 ⟨0, hn⟩) 0 with h | h | h
  · have hev : (fun w : 𝕏 => sg hn k w.1 * g w) =ᶠ[𝓝[S] z] fun w => sgn0 hn k * g w := by
      filter_upwards [nhdsWithin_le_nhds (hc0.continuousAt.preimage_mem_nhds (Iio_mem_nhds h))]
        with w hw
      rw [sg_of_neg hn k hw]
    exact (hg.const_mul _).congr_of_eventuallyEq hev (by rw [sg_of_neg hn k h])
  · have hgz := h0 h
    rw [ContinuousWithinAt, hgz, mul_zero, tendsto_zero_iff_norm_tendsto_zero]
    have := hg.norm
    rw [ContinuousWithinAt, hgz, norm_zero] at this
    refine this.congr fun w => ?_
    simp only [norm_mul, Real.norm_eq_abs, abs_sg, one_mul]
  · have hev : (fun w : 𝕏 => sg hn k w.1 * g w) =ᶠ[𝓝[S] z] fun w => g w := by
      filter_upwards [nhdsWithin_le_nhds (hc0.continuousAt.preimage_mem_nhds (Ioi_mem_nhds h))]
        with w hw
      rw [sg_of_nonneg hn k (le_of_lt hw), one_mul]
    exact hg.congr_of_eventuallyEq hev (by rw [sg_of_nonneg hn k h.le, one_mul])

/-- **Measurability of `g ∘ (F ∘ fold)`.** -/
theorem aestronglyMeasurable_comp_fold (hn : 0 < n) {Ω : Set 𝔼} {x₀ : 𝔼} {ρ ρ₁ : ℝ}
    {F : 𝔼 → 𝔼} (hF : IsNeumannChart hn Ω x₀ ρ F) (hρ₁ : ρ₁ < ρ) {c : ℝ} (hc : 0 < c)
    (hcdet : ∀ z ∈ closedBall (0 : 𝔼) ρ₁, c ≤ |(fderiv ℝ F z).det|) {T : ℝ} {g : 𝕏 → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ω ×ˢ Ioc 0 T))) :
    AEStronglyMeasurable (fun Z : 𝕏 => g (F (fold hn Z.1), Z.2))
      (volume.restrict (ball 0 ρ₁ ×ˢ Ioo 0 T)) := by
  set Sp : Set 𝕏 := (ball 0 ρ₁ ∩ {x | 0 < x (⟨0, hn⟩ : Fin n)}) ×ˢ Ioo 0 T with hSp
  set Sm : Set 𝕏 := (ball 0 ρ₁ ∩ {x | x (⟨0, hn⟩ : Fin n) < 0}) ×ˢ Ioo 0 T with hSm
  have hc0 : Continuous fun x : 𝔼 => x (⟨0, hn⟩ : Fin n) :=
    (EuclideanSpace.proj (⟨0, hn⟩ : Fin n) : 𝔼 →L[ℝ] ℝ).continuous
  have hSpo : IsOpen Sp :=
    (isOpen_ball.inter (isOpen_lt continuous_const hc0)).prod isOpen_Ioo
  set G : 𝕏 → 𝕏 := spaceMap F with hG
  have hFd : ∀ z ∈ ball (0 : 𝔼) ρ, DifferentiableAt ℝ F z := fun z hz =>
    (hF.contDiffOn.differentiableOn (by norm_num) z hz).differentiableAt (isOpen_ball.mem_nhds hz)
  have hGd : DifferentiableOn ℝ G Sp := fun Z hZ =>
    (hasFDerivAt_spaceMap (hFd _ (ball_subset_ball hρ₁.le hZ.1.1))).differentiableAt
      |>.differentiableWithinAt
  have hGinj : InjOn G Sp := fun Z hZ Z' hZ' h => by
    simp only [hG, spaceMap, Prod.mk.injEq] at h
    exact Prod.ext (hF.injOn (ball_subset_ball hρ₁.le hZ.1.1) (ball_subset_ball hρ₁.le hZ'.1.1)
      h.1) h.2
  have hdet : ∀ Z ∈ Sp, c ≤ |(fderiv ℝ G Z).det| := fun Z hZ => by
    rw [hG, det_fderiv_spaceMap (hFd _ (ball_subset_ball hρ₁.le hZ.1.1))]
    exact hcdet _ (ball_subset_closedBall hZ.1.1)
  have hmaps : MapsTo G Sp (Ω ×ˢ Ioc 0 T) := fun Z hZ =>
    ⟨hF.mem_of_pos _ (ball_subset_ball hρ₁.le hZ.1.1) hZ.1.2, Ioo_subset_Ioc_self hZ.2⟩
  have hmap := MeasureTheory.map_restrict_le_smul_restrict_of_differentiableOn (μ := volume)
    hSpo hGd hGinj hmaps hc hdet
  have hup0 : AEStronglyMeasurable (g ∘ G) (volume.restrict Sp) :=
    (hg.mono_ac (Measure.absolutelyContinuous_of_le_smul hmap)).comp_aemeasurable
      (hGd.continuousOn.aemeasurable hSpo.measurableSet)
  have hup : AEStronglyMeasurable (fun Z : 𝕏 => g (F (fold hn Z.1), Z.2))
      (volume.restrict Sp) := by
    refine hup0.congr ((ae_restrict_mem hSpo.measurableSet).mono fun Z hZ => ?_)
    simp [hG, spaceMap, fold_of_nonneg hn hZ.1.2.le]
  have hmp := (measurePreserving_refl0X hn (n := n)).restrict_preimage hSpo.measurableSet
  have hpre : (fun z : 𝕏 => (refl0 hn z.1, z.2)) ⁻¹' Sp = Sm := by
    ext ⟨x, t⟩
    simp only [hSp, hSm, mem_preimage, mem_prod, mem_inter_iff, mem_ball, dist_zero_right,
      norm_refl0, mem_ofPred_eq, refl0_zero_coord, Left.neg_pos_iff]
  rw [hpre] at hmp
  have hlow : AEStronglyMeasurable (fun Z : 𝕏 => g (F (fold hn Z.1), Z.2))
      (volume.restrict Sm) := by
    have := hup.comp_measurePreserving hmp
    simpa [Function.comp_def, fold_refl0] using this
  exact (hup.add_measure hlow).mono_measure (restrict_le_add_halves hn ρ₁ (Ioo 0 T))

/-- **`L^q` norm of `g ∘ (F ∘ fold)`.** -/
theorem eLpNorm_comp_fold_le (hn : 0 < n) {Ω : Set 𝔼} {x₀ : 𝔼} {ρ ρ₁ : ℝ} {F : 𝔼 → 𝔼}
    (hF : IsNeumannChart hn Ω x₀ ρ F) (hρ₁ : ρ₁ < ρ) {c : ℝ} (hc : 0 < c)
    (hcdet : ∀ z ∈ closedBall (0 : 𝔼) ρ₁, c ≤ |(fderiv ℝ F z).det|) {T q : ℝ} (hq : 0 < q)
    {g : 𝕏 → ℝ} (hg : AEStronglyMeasurable g (volume.restrict (Ω ×ˢ Ioc 0 T))) :
    eLpNorm (fun Z : 𝕏 => g (F (fold hn Z.1), Z.2)) (ENNReal.ofReal q)
        (volume.restrict (ball 0 ρ₁ ×ˢ Ioo 0 T)) ≤
      2 ^ (1 / q) * ((ENNReal.ofReal c)⁻¹ ^ (1 / (ENNReal.ofReal q)).toReal *
        eLpNorm g (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 T))) := by
  set i0 : Fin n := ⟨0, hn⟩
  set Ap : Set 𝔼 := ball 0 ρ₁ ∩ {x | 0 < x i0} with hAp
  have hAo : IsOpen Ap :=
    isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj i0 : 𝔼 →L[ℝ] ℝ).continuous)
  refine (eLpNorm_le_of_even hn measurableSet_Ioo hq (fun Z => by simp only [fold_refl0])
    (aestronglyMeasurable_comp_fold hn hF hρ₁ hc hcdet hg)).trans ?_
  gcongr
  set G : 𝕏 → 𝕏 := spaceMap F with hG
  have hsub : Ap ×ˢ Ioo 0 T ⊆ ball 0 ρ ×ˢ (univ : Set ℝ) := fun Z hZ =>
    ⟨ball_subset_ball hρ₁.le hZ.1.1, mem_univ _⟩
  have hU : IsOpen (ball (0 : 𝔼) ρ ×ˢ (univ : Set ℝ)) := isOpen_ball.prod isOpen_univ
  have hFd : ∀ z ∈ ball (0 : 𝔼) ρ, DifferentiableAt ℝ F z := fun z hz =>
    (hF.contDiffOn.differentiableOn (by norm_num) z hz).differentiableAt (isOpen_ball.mem_nhds hz)
  have hGd : DifferentiableOn ℝ G (ball 0 ρ ×ˢ univ) := fun Z hZ =>
    (hasFDerivAt_spaceMap (hFd _ hZ.1)).differentiableAt.differentiableWithinAt
  have hGinj : InjOn G (Ap ×ˢ Ioo 0 T) := fun Z hZ Z' hZ' h => by
    simp only [hG, spaceMap, Prod.mk.injEq] at h
    exact Prod.ext (hF.injOn (ball_subset_ball hρ₁.le hZ.1.1) (ball_subset_ball hρ₁.le hZ'.1.1)
      h.1) h.2
  have hdet : ∀ Z ∈ Ap ×ˢ Ioo 0 T, c ≤ |(fderiv ℝ G Z).det| := fun Z hZ => by
    rw [hG, det_fderiv_spaceMap (hFd _ (ball_subset_ball hρ₁.le hZ.1.1))]
    exact hcdet _ (ball_subset_closedBall hZ.1.1)
  have hm : MeasurableSet (Ap ×ˢ Ioo (0 : ℝ) T) := hAo.measurableSet.prod measurableSet_Ioo
  have key := eLpNorm_comp_restrict_le (μ := volume) (p := ENNReal.ofReal q) hU hGd hGinj hsub
    hm hc hdet g
  have heq : eLpNorm (fun Z : 𝕏 => g (F (fold hn Z.1), Z.2)) (ENNReal.ofReal q)
      (volume.restrict (Ap ×ˢ Ioo 0 T)) = eLpNorm (fun Z => g (G Z)) (ENNReal.ofReal q)
      (volume.restrict (Ap ×ˢ Ioo 0 T)) := by
    refine eLpNorm_congr_ae ((ae_restrict_mem hm).mono fun Z hZ => ?_)
    simp [hG, spaceMap, fold_of_nonneg hn hZ.1.2.le]
  rw [heq]
  refine key.trans (mul_le_mul_right (eLpNorm_mono_measure _ (Measure.restrict_mono ?_ le_rfl)) _)
  rintro _ ⟨Z, hZ, rfl⟩
  exact ⟨hF.mem_of_pos _ (ball_subset_ball hρ₁.le hZ.1.1) hZ.1.2, Ioo_subset_Ioc_self hZ.2⟩

/-- **`g ∘ (F ∘ fold) ∈ L^q`.** -/
theorem memLp_comp_fold (hn : 0 < n) {Ω : Set 𝔼} {x₀ : 𝔼} {ρ ρ₁ : ℝ} {F : 𝔼 → 𝔼}
    (hF : IsNeumannChart hn Ω x₀ ρ F) (hρ₁ : ρ₁ < ρ) {c : ℝ} (hc : 0 < c)
    (hcdet : ∀ z ∈ closedBall (0 : 𝔼) ρ₁, c ≤ |(fderiv ℝ F z).det|) {T q : ℝ} (hq : 0 < q)
    {g : 𝕏 → ℝ} (hg : MemLp g (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 T))) :
    MemLp (fun Z : 𝕏 => g (F (fold hn Z.1), Z.2)) (ENNReal.ofReal q)
      (volume.restrict (ball 0 ρ₁ ×ˢ Ioo 0 T)) := by
  refine (eLpNorm_comp_fold_le hn hF hρ₁ hc hcdet hq hg.aestronglyMeasurable).trans_lt ?_
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofNat_ne_top)
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
      (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne')) hg.eLpNorm_lt_top)

end ReactionDiffusionLib.LamLou.Internal.Ch01Refl

end
