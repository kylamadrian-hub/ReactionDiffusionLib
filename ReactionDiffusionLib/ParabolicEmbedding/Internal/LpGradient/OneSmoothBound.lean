/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicEmbedding.Internal.LpGradient.SliceGN
public import ReactionDiffusionLib.ParabolicEmbedding.Internal.LpGradient.HeatRepresentation
public import ReactionDiffusionLib.ParabolicEmbedding.Internal.LpGradient.ProductPotential

/-!
# The endpoint `p = 1` for smooth compactly supported functions (internal)

For `u ∈ C²(ℝⁿ⁺¹)` with compact support, `n ≥ 1`, write `S = ∫ |u_t|` and
`H = ∫ Σ_{i,j} |D_i D_j u|` (spatial second derivatives). Then

* `exists_lintegral_dirD_rpow_le`: `∫ |D_i u|^q ≤ K S^{1/(n+1)} H` for `q = (n+2)/(n+1)`;
* `exists_lintegral_rpow_le`: `∫ |u|^q̃ ≤ K S^{2/n} H` for `q̃ = (n+2)/n`.

This is Chen's proof of Theorem 2.3 (Ch. 2, p. 30–31, (2.26)–(2.28)) at `p = 1`: the slice
inequalities (2.24), (2.25) (`SliceGN.lean`) are integrated in time, and
`sup_t ∫ |u(·, t)| ≤ ∫ |u_t|` (`enorm_le_lintegral_dirD_eT`, the case `r = 1` of (2.28)).

## References

* Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial Differential Equations] (in Chinese),
  Peking University Press, 2003, Ch. 2, Theorem 2.3, pp. 29–31.
-/

@[expose] public section
noncomputable section

namespace ReactionDiffusionLib.ParabolicEmbedding.LpGradient

open MeasureTheory Set Filter Module TauCeti
open scoped ENNReal NNReal Topology

variable {n : ℕ}

local notation "𝕏" => EuclideanSpace ℝ (Fin n) × ℝ
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The spatial Hessian density `Σ_{i,j} |D_i D_j u|`. -/
def hessX (u : 𝕏 → ℂ) (z : 𝕏) : ℝ≥0∞ := ∑ i, ∑ j, ‖dirD (eX i) (dirD (eX j) u) z‖ₑ

/-- The operator norm of a linear map on `ℝⁿ` is at most the sum of its values on the standard
basis. -/
theorem opNorm_le_sum_single' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : 𝔼 →L[ℝ] F) : ‖L‖ ≤ ∑ i, ‖L (EuclideanSpace.single i 1)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    fun h => ?_
  have hh : h = ∑ i, h i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  calc ‖L h‖ = ‖∑ i, h i • L (EuclideanSpace.single i 1)‖ := by
        conv_lhs => rw [hh]
        simp [map_sum, map_smul]
    _ ≤ ∑ i, ‖h i • L (EuclideanSpace.single i 1)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖h‖ * ‖L (EuclideanSpace.single i 1)‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul]
        gcongr
        exact PiLp.norm_apply_le h i
    _ = (∑ i, ‖L (EuclideanSpace.single i 1)‖) * ‖h‖ := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The Hessian of a time slice is bounded by `hessX`. -/
theorem enorm_fderiv_fderiv_slice_le {u : 𝕏 → ℂ} (hu : ContDiff ℝ 2 u) (t : ℝ) (y : 𝔼) :
    ‖fderiv ℝ (fderiv ℝ fun y => u (y, t)) y‖ₑ ≤ hessX u (y, t) := by
  set L := fderiv ℝ (fderiv ℝ fun y => u (y, t)) y
  have h : ‖L‖ ≤ ∑ i, ∑ j, ‖dirD (eX i) (dirD (eX j) u) (y, t)‖ := by
    refine (opNorm_le_sum_single' L).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (opNorm_le_sum_single' (L (EuclideanSpace.single i 1))).trans_eq ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fderiv_fderiv_slice_apply hu t y]
    rfl
  rw [← ofReal_norm, hessX]
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _]
  simp_rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _, ofReal_norm]

/-- A spatial derivative is bounded by the gradient of the time slice. -/
theorem enorm_dirD_le_fderiv_slice {u : 𝕏 → ℂ} (hu : ContDiff ℝ 1 u) (i : Fin n) (t : ℝ)
    (y : 𝔼) : ‖dirD (eX i) u (y, t)‖ₑ ≤ ‖fderiv ℝ (fun y => u (y, t)) y‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := fderiv_slice_apply t ((hu.differentiable one_ne_zero) (y, t))
    (EuclideanSpace.single i 1)
  calc ‖dirD (eX i) u (y, t)‖ = ‖fderiv ℝ (fun y => u (y, t)) y (EuclideanSpace.single i 1)‖ := by
        rw [h]; rfl
    _ ≤ ‖fderiv ℝ (fun y => u (y, t)) y‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
        (fderiv ℝ (fun y => u (y, t)) y).le_opNorm _
    _ = _ := by simp

/-- **`sup_t ∫ |u(·, t)| ≤ ∫ |u_t|`, pointwise form.** For `u ∈ C¹` with compact support,
`|u(y, t)| ≤ ∫ |u_t(y, s)| ds`. -/
theorem enorm_le_lintegral_dirD_eT {u : 𝕏 → ℂ} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (y : 𝔼) (t : ℝ) :
    ‖u (y, t)‖ₑ ≤ ∫⁻ s, ‖dirD eT u (y, s)‖ₑ := by
  set g : ℝ → ℂ := fun s => u (y, s)
  have hg : ContDiff ℝ (finrank ℝ ℝ) g := by
    rw [finrank_self]; exact hu.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨R, -, hR⟩ := exists_eq_zero_of_lt_abs hc
  have hgc : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) R) fun s hs => ?_
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hs
    exact show u (y, s) = 0 from
      image_eq_zero_of_notMem_tsupport (hR _ (hs.trans_le (norm_snd_le (y, s))))
  have hder : ∀ s, HasDerivAt g (dirD eT u (y, s)) s := fun s => by
    have hp : HasDerivAt (fun s : ℝ => ((y, s) : 𝕏)) ((0 : 𝔼), (1 : ℝ)) s :=
      (hasDerivAt_const s y).prodMk (hasDerivAt_id s)
    exact ((hu.differentiable one_ne_zero) (y, s)).hasFDerivAt.comp_hasDerivAt s hp
  refine (HasCompactSupport.eNorm_le_lintegral_iteratedFDeriv hg hgc t).trans_eq ?_
  refine lintegral_congr fun s => ?_
  rw [finrank_self, ← ofReal_norm, ← ofReal_norm, norm_iteratedFDeriv_one,
    (hder s).hasFDerivAt.fderiv, ContinuousLinearMap.norm_toSpanSingleton]

/-- `‖f‖_{L^r}^r = ∫ |f|^r`. -/
theorem eLpNorm_ofReal_rpow_eq {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {f : X → F} (hf : AEStronglyMeasurable f μ) {r : ℝ} (hr : 0 < r) :
    eLpNorm f (ENNReal.ofReal r) μ ^ r = ∫⁻ x, ‖f x‖ₑ ^ r ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hr) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hr.le, rpow_one_div_rpow hr.ne']

/-- Lebesgue integrals over `ℝⁿ × ℝ` as iterated integrals, time outside. -/
theorem lintegral_eq_time_space {f : 𝕏 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z = ∫⁻ t, ∫⁻ y, f (y, t) := by
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ hf.aemeasurable]

theorem measurable_hessX {u : 𝕏 → ℂ} (hu : ContDiff ℝ 2 u) : Measurable (hessX u) := by
  unfold hessX
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  exact (contDiff_dirD (m := 0) (contDiff_dirD (m := 1) hu _) _).continuous.measurable.eNorm

/-- **The gradient at `p = 1` for smooth compactly supported functions.** For `n ≥ 1` and
`q = (n+2)/(n+1)`, `∫ |D_i u|^q ≤ K (∫ |u_t|)^{1/(n+1)} ∫ hessX u`. -/
theorem exists_lintegral_dirD_rpow_le (hn : 0 < n) :
    ∃ K : ℝ≥0, ∀ u : 𝕏 → ℂ, ContDiff ℝ 2 u → HasCompactSupport u → ∀ i : Fin n,
      ∫⁻ z, ‖dirD (eX i) u z‖ₑ ^ ((n + 2) / (n + 1) : ℝ) ≤
        K * ((∫⁻ z, ‖dirD eT u z‖ₑ) ^ (1 / (n + 1) : ℝ) * ∫⁻ z, hessX u z) := by
  obtain ⟨K, hK⟩ := exists_eLpNorm_fderiv_le_gn (n := n) hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set q : ℝ := (n + 2) / (n + 1)
  have hq : 0 < q := by positivity
  refine ⟨K ^ q, fun u hu hc i => ?_⟩
  set S := ∫⁻ z, ‖dirD eT u z‖ₑ
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hDm : Measurable fun z => ‖dirD (eX i) u z‖ₑ ^ q :=
    ((contDiff_dirD (m := 1) hu _).continuous.measurable.eNorm).pow_const _
  -- the slice estimate
  have hslice : ∀ t, ∫⁻ y, ‖dirD (eX i) u (y, t)‖ₑ ^ q ≤
      (K : ℝ≥0∞) ^ q * (S ^ (1 / (n + 1) : ℝ) * ∫⁻ y, hessX u (y, t)) := by
    intro t
    set v : 𝔼 → ℂ := fun y => u (y, t)
    have hv : ContDiff ℝ 2 v := hu.comp (contDiff_id.prodMk contDiff_const)
    have hvc : HasCompactSupport v := hasCompactSupport_slice hc t
    set A := ∫⁻ y, ‖v y‖ₑ
    set B := ∫⁻ y, ‖fderiv ℝ (fderiv ℝ v) y‖ₑ
    have hAS : A ≤ S := by
      calc A ≤ ∫⁻ y, ∫⁻ s, ‖dirD eT u (y, s)‖ₑ :=
            lintegral_mono fun y => enorm_le_lintegral_dirD_eT hu1 hc y t
        _ = S := by
            simp only [S]
            rw [Measure.volume_eq_prod, lintegral_prod _
              (contDiff_dirD (m := 1) hu _).continuous.measurable.eNorm.aemeasurable]
    have hBH : B ≤ ∫⁻ y, hessX u (y, t) :=
      lintegral_mono fun y => enorm_fderiv_fderiv_slice_le hu t y
    have hmeas : AEStronglyMeasurable (fderiv ℝ v) volume :=
      (hv.continuous_fderiv (by norm_num)).aestronglyMeasurable
    calc ∫⁻ y, ‖dirD (eX i) u (y, t)‖ₑ ^ q
        ≤ ∫⁻ y, ‖fderiv ℝ v y‖ₑ ^ q := lintegral_mono fun y => by
          gcongr; exact enorm_dirD_le_fderiv_slice hu1 i t y
      _ = eLpNorm (fderiv ℝ v) (ENNReal.ofReal q) volume ^ q :=
          (eLpNorm_ofReal_rpow_eq hmeas hq).symm
      _ ≤ ((K : ℝ≥0∞) * (A ^ (1 / (n + 2) : ℝ) * B ^ ((n + 1) / (n + 2) : ℝ))) ^ q := by
          gcongr; exact hK v hv hvc
      _ = (K : ℝ≥0∞) ^ q * (A ^ (1 / (n + 1) : ℝ) * B) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          have e1 : 1 / ((n : ℝ) + 2) * q = 1 / (n + 1) := by simp only [q]; field_simp
          have e2 : ((n : ℝ) + 1) / (n + 2) * q = 1 := by simp only [q]; field_simp
          rw [e1, e2, ENNReal.rpow_one]
      _ ≤ (K : ℝ≥0∞) ^ q * (S ^ (1 / (n + 1) : ℝ) * ∫⁻ y, hessX u (y, t)) := by
          gcongr
  calc ∫⁻ z, ‖dirD (eX i) u z‖ₑ ^ q
      = ∫⁻ t, ∫⁻ y, ‖dirD (eX i) u (y, t)‖ₑ ^ q := lintegral_eq_time_space hDm
    _ ≤ ∫⁻ t, (K : ℝ≥0∞) ^ q * (S ^ (1 / (n + 1) : ℝ) * ∫⁻ y, hessX u (y, t)) :=
        lintegral_mono hslice
    _ = (K : ℝ≥0∞) ^ q * (S ^ (1 / (n + 1) : ℝ) * ∫⁻ z, hessX u z) := by
        have hS : S ≠ ⊤ := lintegral_enorm_ne_top (contDiff_dirD (m := 1) hu eT).continuous
          (hasCompactSupport_dirD hc eT)
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.coe_ne_top),
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by positivity) hS),
          ← lintegral_eq_time_space (measurable_hessX hu)]
    _ = _ := by rw [ENNReal.coe_rpow_of_nonneg _ hq.le]

/-- `∫ |u(·, t)| ≤ ∫ |u_t|` for every time slice. -/
theorem lintegral_slice_le {u : 𝕏 → ℂ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (t : ℝ) : ∫⁻ y, ‖u (y, t)‖ₑ ≤ ∫⁻ z, ‖dirD eT u z‖ₑ := by
  calc ∫⁻ y, ‖u (y, t)‖ₑ ≤ ∫⁻ y, ∫⁻ s, ‖dirD eT u (y, s)‖ₑ :=
        lintegral_mono fun y => enorm_le_lintegral_dirD_eT hu hc y t
    _ = _ := by
        rw [Measure.volume_eq_prod, lintegral_prod _
          (contDiff_dirD (m := 0) hu _).continuous.measurable.eNorm.aemeasurable]

/-- **The function at `p = 1` for smooth compactly supported functions.** For `n ≥ 1` and
`q̃ = (n+2)/n`, `∫ |u|^q̃ ≤ K (∫ |u_t|)^{2/n} ∫ hessX u`. -/
theorem exists_lintegral_rpow_le (hn : 0 < n) :
    ∃ K : ℝ≥0, ∀ u : 𝕏 → ℂ, ContDiff ℝ 2 u → HasCompactSupport u →
      ∫⁻ z, ‖u z‖ₑ ^ ((n + 2) / n : ℝ) ≤
        K * ((∫⁻ z, ‖dirD eT u z‖ₑ) ^ (2 / n : ℝ) * ∫⁻ z, hessX u z) := by
  obtain ⟨K, hK⟩ := exists_eLpNorm_le_gn (n := n) hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set q : ℝ := (n + 2) / n
  have hq : 0 < q := by positivity
  refine ⟨K ^ q, fun u hu hc => ?_⟩
  set S := ∫⁻ z, ‖dirD eT u z‖ₑ
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hum : Measurable fun z => ‖u z‖ₑ ^ q := (hu.continuous.measurable.eNorm).pow_const _
  have hslice : ∀ t, ∫⁻ y, ‖u (y, t)‖ₑ ^ q ≤
      (K : ℝ≥0∞) ^ q * (S ^ (2 / n : ℝ) * ∫⁻ y, hessX u (y, t)) := by
    intro t
    set v : 𝔼 → ℂ := fun y => u (y, t)
    have hv : ContDiff ℝ 2 v := hu.comp (contDiff_id.prodMk contDiff_const)
    have hvc : HasCompactSupport v := hasCompactSupport_slice hc t
    set A := ∫⁻ y, ‖v y‖ₑ
    set B := ∫⁻ y, ‖fderiv ℝ (fderiv ℝ v) y‖ₑ
    have hAS : A ≤ S := lintegral_slice_le hu1 hc t
    have hBH : B ≤ ∫⁻ y, hessX u (y, t) :=
      lintegral_mono fun y => enorm_fderiv_fderiv_slice_le hu t y
    calc ∫⁻ y, ‖u (y, t)‖ₑ ^ q
        = eLpNorm v (ENNReal.ofReal q) volume ^ q :=
          (eLpNorm_ofReal_rpow_eq hv.continuous.aestronglyMeasurable hq).symm
      _ ≤ ((K : ℝ≥0∞) * (A ^ (2 / (n + 2) : ℝ) * B ^ (n / (n + 2) : ℝ))) ^ q := by
          gcongr; exact hK v hv hvc
      _ = (K : ℝ≥0∞) ^ q * (A ^ (2 / n : ℝ) * B) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          have e1 : 2 / ((n : ℝ) + 2) * q = 2 / n := by simp only [q]; field_simp
          have e2 : (n : ℝ) / (n + 2) * q = 1 := by simp only [q]; field_simp
          rw [e1, e2, ENNReal.rpow_one]
      _ ≤ (K : ℝ≥0∞) ^ q * (S ^ (2 / n : ℝ) * ∫⁻ y, hessX u (y, t)) := by
          gcongr
  have hS : S ≠ ⊤ := lintegral_enorm_ne_top (contDiff_dirD (m := 1) hu eT).continuous
    (hasCompactSupport_dirD hc eT)
  calc ∫⁻ z, ‖u z‖ₑ ^ q
      = ∫⁻ t, ∫⁻ y, ‖u (y, t)‖ₑ ^ q := lintegral_eq_time_space hum
    _ ≤ ∫⁻ t, (K : ℝ≥0∞) ^ q * (S ^ (2 / n : ℝ) * ∫⁻ y, hessX u (y, t)) :=
        lintegral_mono hslice
    _ = (K : ℝ≥0∞) ^ q * (S ^ (2 / n : ℝ) * ∫⁻ z, hessX u z) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.coe_ne_top),
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by positivity) hS),
          ← lintegral_eq_time_space (measurable_hessX hu)]
    _ = _ := by rw [ENNReal.coe_rpow_of_nonneg _ hq.le]

end ReactionDiffusionLib.ParabolicEmbedding.LpGradient

end

end
