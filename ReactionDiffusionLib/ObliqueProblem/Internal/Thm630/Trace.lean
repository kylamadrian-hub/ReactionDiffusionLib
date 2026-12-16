/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.ChartPullback.C1Alpha
public import ReactionDiffusionLib.ObliqueProblem.Internal.Thm630.Transport

/-!
# The trace of a `C^{1,α}` function on a flat boundary portion

Let `S = ball 0 R ∩ {y₀ > 0}` be an open half ball of `ℝ^{m+1}` and `g` a function with the
`C^{1,α}` bound `M` on `S` (`C1AlphaBoundOn`) that is continuous up to the flat part
`ball 0 R ∩ {y₀ = 0}`. Then its trace `x' ↦ g (flatEmbed m x')` on the flat part, parametrized
by `ball 0 R ⊆ ℝ^m` through the linear isometry `flatEmbed m` (`x' ↦ P (x', 0)`, onto
`{y₀ = 0}`), has the `C^{1,α}` bound `M` on `ball 0 R` (`c1AlphaBoundOn_comp_flatEmbed`).

The derivative of the trace is the limit `G(x') ∘ flatEmbed m`, with
`G(x') = lim_{t → 0⁺} Dg(flatEmbed m x' + t e₀)`; the limit exists since `Dg` is uniformly Hölder,
and the derivative is identified through uniform convergence of derivatives
(`hasFDerivAt_of_tendstoUniformlyOnFilter`).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem.Thm630

open Set Metric Filter Topology TauCeti.PDE
open scoped NNReal

variable {m : ℕ}

local notation "Eₘ" => EuclideanSpace ℝ (Fin (m + 1))

private lemma shiftFlat_zero_apply (x' : EuclideanSpace ℝ (Fin m)) (i : Fin (m + 1)) :
    shiftFlat m 0 x' i = Fin.snoc (α := fun _ ↦ ℝ) x'.ofLp 0 (Equiv.swap 0 (Fin.last m) i) := by
  simp [shiftFlat, swapZeroLast_apply']

/-- The flat embedding `x' ↦ P (x', 0)` of `ℝ^m` onto `{y₀ = 0}` as a continuous linear map. -/
@[expose] def flatEmbed (m : ℕ) : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := shiftFlat m 0
      map_add' := fun x y ↦ by
        ext i
        simp only [shiftFlat_zero_apply, PiLp.add_apply]
        induction Equiv.swap 0 (Fin.last m) i using Fin.lastCases with
        | last => simp
        | cast k => simp
      map_smul' := fun c x ↦ by
        ext i
        simp only [shiftFlat_zero_apply, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
        induction Equiv.swap 0 (Fin.last m) i using Fin.lastCases with
        | last => simp
        | cast k => simp }

theorem flatEmbed_apply (x' : EuclideanSpace ℝ (Fin m)) : flatEmbed m x' = shiftFlat m 0 x' :=
  rfl

theorem flatEmbed_apply_zero (x' : EuclideanSpace ℝ (Fin m)) : flatEmbed m x' 0 = 0 := by
  rw [flatEmbed_apply, shiftFlat_zero_apply, Equiv.swap_apply_left, Fin.snoc_last]

theorem norm_flatEmbed (x' : EuclideanSpace ℝ (Fin m)) : ‖flatEmbed m x'‖ = ‖x'‖ := by
  rw [flatEmbed_apply, shiftFlat, add_zero, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_eq,
    EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
  simp

theorem norm_flatEmbed_le : ‖flatEmbed m‖ ≤ 1 :=
  (flatEmbed m).opNorm_le_bound zero_le_one fun x ↦ by rw [norm_flatEmbed, one_mul]

/-- **Trace of a `C^{1,α}` function on the flat boundary.** If `g` has the `C^{1,α}` bound `M`
on the half ball `ball 0 R ∩ {y₀ > 0}` and is continuous on `ball 0 R ∩ {y₀ ≥ 0}`, then
`x' ↦ g (flatEmbed m x')` has the `C^{1,α}` bound `M` on `ball 0 R ⊆ ℝ^m`. -/
theorem c1AlphaBoundOn_comp_flatEmbed {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {α : ℝ≥0} (hα : 0 < α) {R M : ℝ} (hM : 0 ≤ M) {g : Eₘ → F}
    (hg : C1AlphaBoundOn α M g (ball 0 R ∩ HalfSpace m))
    (hgc : ContinuousOn g (ball 0 R ∩ {y | 0 ≤ y 0})) :
    C1AlphaBoundOn α M (fun x' ↦ g (flatEmbed m x')) (ball 0 R) := by
  obtain ⟨hg1, hgb, hgd, hgh⟩ := hg
  set e₀ : Eₘ := EuclideanSpace.single 0 1 with he₀
  set p : ℝ → EuclideanSpace ℝ (Fin m) → Eₘ := fun t x' ↦ flatEmbed m x' + t • e₀ with hp
  have hne₀ : ‖e₀‖ = 1 := by simp [he₀]
  have hpS : ∀ x' t, 0 < t → ‖x'‖ + t < R → p t x' ∈ ball 0 R ∩ HalfSpace m := by
    intro x' t ht hR
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      calc ‖p t x'‖ ≤ ‖flatEmbed m x'‖ + ‖t • e₀‖ := norm_add_le _ _
        _ = ‖x'‖ + t := by rw [norm_flatEmbed, norm_smul, hne₀, Real.norm_of_nonneg ht.le,
            mul_one]
        _ < R := hR
    · simp [hp, mem_sdHalf, flatEmbed_apply_zero, he₀, ht]
  have hpdist : ∀ t x' y', dist (p t x') (p t y') = dist x' y' := by
    intro t x' y'
    rw [dist_eq_norm, dist_eq_norm, hp]
    simp only [add_sub_add_right_eq_sub, ← map_sub, norm_flatEmbed]
  have hpdist' : ∀ t s x', dist (p t x') (p s x') = dist t s := by
    intro t s x'
    rw [dist_eq_norm, hp]
    simp only [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hne₀, mul_one, Real.dist_eq,
      Real.norm_eq_abs]
  have hDh : ∀ x y, x ∈ ball 0 R ∩ HalfSpace m → y ∈ ball 0 R ∩ HalfSpace m →
      ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ M * dist x y ^ (α : ℝ) := fun x y hx hy ↦ by
    simpa [dist_eq_norm, Real.coe_toNNReal _ hM] using hgh.dist_le hx hy
  -- existence of the boundary limit of `Dg`
  have hlim : ∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin m)) R, ∃ L,
      Tendsto (fun t ↦ fderiv ℝ g (p t x')) (𝓝[>] 0) (𝓝 L) := by
    intro x' hx'
    have hr : 0 < R - ‖x'‖ := by rw [mem_ball_zero_iff] at hx'; linarith
    have hhol : HolderOnWith M.toNNReal α (fun t ↦ fderiv ℝ g (p t x')) (Ioo 0 (R - ‖x'‖)) := by
      refine HolderOnWith.of_dist_le fun s hs t ht ↦ ?_
      rw [Real.coe_toNNReal _ hM, dist_eq_norm, ← hpdist' s t x']
      exact hDh _ _ (hpS x' s hs.1 (by linarith [hs.2])) (hpS x' t ht.1 (by linarith [ht.2]))
    have hF : 𝓝[Ioo 0 (R - ‖x'‖)] (0 : ℝ) = 𝓝[>] 0 := nhdsWithin_Ioo_eq_nhdsGT hr
    have hc : Cauchy (map (fun t ↦ fderiv ℝ g (p t x')) (𝓝[>] (0 : ℝ))) := by
      rw [← hF]
      have : (𝓝[Ioo 0 (R - ‖x'‖)] (0 : ℝ)).NeBot := by rw [hF]; infer_instance
      exact (cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le
        (hhol.uniformContinuousOn hα) inf_le_right
    exact cauchy_map_iff_exists_tendsto.1 hc
  choose! G hG using hlim
  have hev : ∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin m)) R,
      ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ ‖x'‖ + t < R := by
    intro x' hx'
    have hr : 0 < R - ‖x'‖ := by rw [mem_ball_zero_iff] at hx'; linarith
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    exact ⟨ht.1, by linarith [ht.2]⟩
  -- the rate of convergence
  have hrate : ∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin m)) R, ∀ t, 0 < t → ‖x'‖ + t < R →
      ‖fderiv ℝ g (p t x') - G x'‖ ≤ M * t ^ (α : ℝ) := by
    intro x' hx' t ht htR
    refine le_of_tendsto ((tendsto_const_nhds.sub (hG x' hx')).norm) ?_
    filter_upwards [hev x' hx', Ioo_mem_nhdsGT ht] with s hs hst
    refine (hDh _ _ (hpS x' t ht htR) (hpS x' s hs.1 hs.2)).trans ?_
    rw [hpdist', Real.dist_eq, abs_of_pos (by linarith [hst.2])]
    gcongr <;> linarith [hst.1, hst.2]
  have hGb : ∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin m)) R, ‖G x'‖ ≤ M := fun x' hx' ↦
    le_of_tendsto (hG x' hx').norm (by
      filter_upwards [hev x' hx'] with t ht
      exact hgd _ (hpS x' t ht.1 ht.2))
  have hGh : ∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin m)) R,
      ∀ y' ∈ ball (0 : EuclideanSpace ℝ (Fin m)) R,
      ‖G x' - G y'‖ ≤ M * dist x' y' ^ (α : ℝ) := fun x' hx' y' hy' ↦
    le_of_tendsto (((hG x' hx').sub (hG y' hy')).norm) (by
      filter_upwards [hev x' hx', hev y' hy'] with t ht ht'
      rw [← hpdist t x' y']
      exact hDh _ _ (hpS x' t ht.1 ht.2) (hpS y' t ht'.1 ht'.2))
  -- boundary values
  have hval : ∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin m)) R,
      Tendsto (fun t ↦ g (p t x')) (𝓝[>] 0) (𝓝 (g (flatEmbed m x'))) := by
    intro x' hx'
    have hmem : flatEmbed m x' ∈ ball 0 R ∩ {y : Eₘ | 0 ≤ y 0} := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_flatEmbed]; exact mem_ball_zero_iff.1 hx'
      · simp [flatEmbed_apply_zero]
    refine (hgc _ hmem).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have hc : Continuous fun t : ℝ ↦ p t x' := by fun_prop
      have h0 : p 0 x' = flatEmbed m x' := by simp [hp]
      rw [← h0]
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [hev x' hx'] with t ht
      have h := hpS x' t ht.1 ht.2
      exact ⟨h.1, (mem_sdHalf.1 h.2).le⟩
  -- the derivative
  have hderiv : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin m)) R,
      HasFDerivAt (fun x' ↦ g (flatEmbed m x')) ((G x).comp (flatEmbed m)) x := by
    intro x hx
    have hxR : ‖x‖ < R := mem_ball_zero_iff.1 hx
    set r₀ := (‖x‖ + R) / 2 with hr₀
    have hnear : ∀ᶠ y in 𝓝 x, ‖y‖ < r₀ :=
      (continuous_norm.tendsto x).eventually (gt_mem_nhds (by linarith))
    have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < R - r₀ :=
      Ioo_mem_nhdsGT (by linarith)
    refine hasFDerivAt_of_tendstoUniformlyOnFilter (l := 𝓝[>] (0 : ℝ))
      (f := fun t y ↦ g (p t y)) (f' := fun t y ↦ (fderiv ℝ g (p t y)).comp (flatEmbed m))
      (g := fun x' ↦ g (flatEmbed m x')) (g' := fun y ↦ (G y).comp (flatEmbed m))
      ?_ ?_ ?_
    · rw [Metric.tendstoUniformlyOnFilter_iff]
      intro ε hε
      have hpow : Tendsto (fun t : ℝ ↦ M * t ^ (α : ℝ)) (𝓝[>] 0) (𝓝 0) := by
        have h := ((Real.continuousAt_rpow_const 0 (α : ℝ) (Or.inr α.coe_nonneg)).tendsto
          ).const_mul M
        rw [Real.zero_rpow (by exact_mod_cast hα.ne'), mul_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      filter_upwards [(hsmall.and (hpow.eventually (gt_mem_nhds hε))).prod_mk hnear] with q hq
      obtain ⟨⟨⟨ht0, htR⟩, htε⟩, hy⟩ := hq
      have hyR : q.2 ∈ ball (0 : EuclideanSpace ℝ (Fin m)) R := by
        rw [mem_ball_zero_iff]; linarith
      rw [dist_eq_norm, ← ContinuousLinearMap.sub_comp]
      calc ‖(G q.2 - fderiv ℝ g (p q.1 q.2)).comp (flatEmbed m)‖
          ≤ ‖G q.2 - fderiv ℝ g (p q.1 q.2)‖ * ‖flatEmbed m‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖G q.2 - fderiv ℝ g (p q.1 q.2)‖ * 1 :=
            mul_le_mul_of_nonneg_left norm_flatEmbed_le (norm_nonneg _)
        _ = ‖fderiv ℝ g (p q.1 q.2) - G q.2‖ := by rw [mul_one, norm_sub_rev]
        _ ≤ M * q.1 ^ (α : ℝ) := hrate _ hyR _ ht0 (by linarith)
        _ < ε := htε
    · filter_upwards [hsmall.prod_mk hnear] with q hq
      obtain ⟨⟨ht0, htR⟩, hy⟩ := hq
      have hS := hpS q.2 q.1 ht0 (by linarith)
      have hgd' : HasFDerivAt g (fderiv ℝ g (p q.1 q.2)) (p q.1 q.2) :=
        ((hg1.contDiffAt ((isOpen_ball.inter (isOpen_sdHalf m)).mem_nhds hS)).differentiableAt
          one_ne_zero).hasFDerivAt
      have hpd : HasFDerivAt (fun y ↦ p q.1 y) (flatEmbed m) q.2 :=
        (flatEmbed m).hasFDerivAt.add_const _
      exact hgd'.comp q.2 hpd
    · filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact hval y hy
  have hfd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin m)) R,
      fderiv ℝ (fun x' ↦ g (flatEmbed m x')) x = (G x).comp (flatEmbed m) :=
    fun x hx ↦ (hderiv x hx).fderiv
  have hholG : HolderOnWith M.toNNReal α (fun x ↦ (G x).comp (flatEmbed m))
      (ball (0 : EuclideanSpace ℝ (Fin m)) R) := by
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [Real.coe_toNNReal _ hM, dist_eq_norm, ← ContinuousLinearMap.sub_comp]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) norm_flatEmbed_le).trans ?_
    exact hGh x hx y hy
  refine ⟨?_, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) isOpen_ball).2
      ⟨fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact (hholG.continuousOn hα).congr hfd
  · exact le_of_tendsto (hval x hx).norm (by
      filter_upwards [hev x hx] with t ht
      exact hgb _ (hpS x t ht.1 ht.2))
  · rw [hfd x hx]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) norm_flatEmbed_le).trans (hGb x hx))
  · exact holderOnWith_congr_eqOn hholG fun x hx ↦ (hfd x hx).symm

end ReactionDiffusionLib.ObliqueProblem.Thm630
