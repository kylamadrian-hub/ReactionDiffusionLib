/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Portions copyright (c) 2026 The PaperLib contributors: `mem_domainContactSet_iff_gradient`,
`measurableSet_domainContactSet`, `cone_subset_image_domainNormalMap` and `domain_abp` follow
`mem_parabolicUpperContactSet_iff_gradient` (private), `measurableSet_parabolicUpperContactSet`,
`cyl_subset_image_parabolicNormalMap` (private) and `parabolic_abp_measure` of
`PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.ParabolicABP`.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.DomainABP
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.PDE.MaximumPrinciple.AleksandrovBakelmanPucci.Basic

/-!
# The parabolic ABP estimate on `F × (t₁, t₂]`: measure argument (internal)

The steps of `TauCeti.PDE.parabolic_abp_measure` for the contact set `domainContactSet` of a
compact set `F ⊆ B̄_R(x₀)`: measurability, the inclusion of the cone
`B(0, M/(8R)) × (M/4, 3M/4)` in the image of the contact points under the parabolic normal map
(the lateral exclusion hypothesis replaces `v ≤ 0` on `∂B_R × [t₁, t₂]`), and the area formula.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.domain_abp`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Huska

open Filter Function InnerProductSpace Matrix Metric MeasureTheory Set Topology TauCeti TauCeti.PDE
open scoped ENNReal Gradient RealInnerProductSpace

variable {n : ℕ}

theorem contDiff_slice {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hv : ContDiff ℝ 2 (uncurry v))
    (t : ℝ) : ContDiff ℝ 2 (fun y ↦ v y t) :=
  hv.comp (contDiff_id.prodMk contDiff_const)

theorem contDiff_slice_time {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hv : ContDiff ℝ 2 (uncurry v)) (x : EuclideanSpace ℝ (Fin n)) : ContDiff ℝ 2 (v x) :=
  hv.comp (contDiff_const.prodMk contDiff_id)

theorem continuous_spatialGradient {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hv : ContDiff ℝ 2 (uncurry v)) :
    Continuous (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ gradient (fun y ↦ v y w.2) w.1) :=
  continuous_iff_continuousAt.2 fun _ ↦
    (differentiableAt_spatialGradient' hv.contDiffAt).continuousAt

theorem mem_domainContactSet_iff_gradient {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {F : Set (EuclideanSpace ℝ (Fin n))} {t₁ t₂ : ℝ} {z : EuclideanSpace ℝ (Fin n) × ℝ}
    (hv : ContDiff ℝ 2 (uncurry v)) :
    z ∈ domainContactSet v F t₁ t₂ ↔ z.1 ∈ interior F ∧ z.2 ∈ Ioc t₁ t₂ ∧
      ∀ y ∈ F, ∀ s ∈ Icc t₁ z.2,
        v y s ≤ v z.1 z.2 + ⟪gradient (fun w ↦ v w z.2) z.1, y - z.1⟫ := by
  refine ⟨fun ⟨hx, ht, p, hp⟩ ↦ ⟨hx, ht, ?_⟩, fun ⟨hx, ht, h⟩ ↦ ⟨hx, ht, _, h⟩⟩
  have hp_eq : p = gradient (fun w ↦ v w z.2) z.1 :=
    eq_gradient_of_forall_le (isOpen_interior.mem_nhds hx)
      ((contDiff_slice hv z.2).differentiable (by norm_num) z.1)
      (fun y hy ↦ hp y (interior_subset hy) z.2 ⟨ht.1.le, le_rfl⟩)
  rwa [← hp_eq]

/-- The contact set of a `C²` function is measurable. -/
theorem measurableSet_domainContactSet {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {F : Set (EuclideanSpace ℝ (Fin n))} {t₁ t₂ : ℝ} (hv : ContDiff ℝ 2 (uncurry v)) :
    MeasurableSet (domainContactSet v F t₁ t₂) := by
  set Q : Set (EuclideanSpace ℝ (Fin n) × ℝ) := interior F ×ˢ Ioc t₁ t₂
  set Γ := domainContactSet v F t₁ t₂
  have hQ_meas : MeasurableSet Q := isOpen_interior.measurableSet.prod measurableSet_Ioc
  have hcl_sub : Q ∩ closure Γ ⊆ Γ := by
    rintro ⟨x, t⟩ ⟨hQ, hcl⟩
    rw [mem_domainContactSet_iff_gradient hv]
    refine ⟨hQ.1, hQ.2, fun y hy s hs ↦ ?_⟩
    have hne : (𝓝[Γ] (x, t)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have hcont : ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
        v w.1 w.2 + ⟪gradient (fun u ↦ v u w.2) w.1, y - w.1⟫) (x, t) :=
      (hv.continuous.continuousAt).add
        ((continuous_spatialGradient hv).continuousAt.inner
          (continuousAt_const.sub continuousAt_fst))
    rcases hs.2.lt_or_eq with hst | hst_eq
    · refine ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Γ))) ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((isOpen_Ioi.preimage continuous_snd).mem_nhds hst)] with w hw hsw
      exact ((mem_domainContactSet_iff_gradient hv).1 hw).2.2 y hy s ⟨hs.1, le_of_lt hsw⟩
    · rw [hst_eq]
      have ht_pos : t₁ < t := hQ.2.1
      have hcont_s : ContinuousWithinAt (fun r ↦ v y r) (Ico t₁ t) t :=
        ((contDiff_slice_time hv y).continuous.continuousAt).continuousWithinAt
      refine hcont_s.closure_le (by rw [closure_Ico ht_pos.ne]; exact ⟨ht_pos.le, le_rfl⟩)
        continuousWithinAt_const fun r hr ↦ ?_
      refine ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Γ))) ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((isOpen_Ioi.preimage continuous_snd).mem_nhds hr.2)] with w hw hsw
      exact ((mem_domainContactSet_iff_gradient hv).1 hw).2.2 y hy r ⟨hr.1, le_of_lt hsw⟩
  have heq : Γ = Q ∩ closure Γ :=
    Subset.antisymm (subset_inter (fun _ hz ↦ ⟨hz.1, hz.2.1⟩) subset_closure) hcl_sub
  rw [heq]
  exact hQ_meas.inter isClosed_closure.measurableSet

/-- **The cone lies in the image of the contact points.** -/
theorem cone_subset_image_domainNormalMap {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {F : Set (EuclideanSpace ℝ (Fin n))} {x₀ xs : EuclideanSpace ℝ (Fin n)} {R t₁ t₂ ts : ℝ}
    (hR : 0 < R) (hv : ContDiff ℝ 2 (uncurry v)) (hFc : IsCompact F)
    (hFR : F ⊆ closedBall x₀ R) (hbot : ∀ x ∈ F, v x t₁ ≤ 0)
    (hxs : xs ∈ F) (hts : ts ∈ Ioc t₁ t₂)
    (hexcl : ∀ x ∈ F, x ∉ interior F → ∀ t ∈ Ioc t₁ t₂, ∀ ξ : EuclideanSpace ℝ (Fin n),
      ‖ξ‖ < v xs ts / (8 * R) → v xs ts / 8 < v x t →
      (∀ y ∈ F, v y t ≤ v x t + ⟪ξ, y - x⟫) → False) :
    ball (0 : EuclideanSpace ℝ (Fin n)) (v xs ts / (8 * R)) ×ˢ
        Ioo (v xs ts / 4) (3 * v xs ts / 4) ⊆
      domainNormalMap v x₀ '' (domainContactSet v F t₁ t₂ ∩
        {z | v xs ts / 8 < v z.1 z.2 ∧ ‖gradient (fun y ↦ v y z.2) z.1‖ < v xs ts / (8 * R)}) := by
  set M := v xs ts
  rintro ⟨p, h⟩ ⟨hp, hh⟩
  rw [mem_ball_zero_iff] at hp
  have hh1 : M / 4 < h := hh.1
  have hh2 : h < 3 * M / 4 := hh.2
  have hM : 0 < M := by
    have h1 : 0 < M / (8 * R) := (norm_nonneg p).trans_lt hp
    have : 0 < 8 * R := by positivity
    exact (div_pos_iff_of_pos_right this).1 h1
  have hRp_lt : R * ‖p‖ < M / 8 := by
    have := (lt_div_iff₀ (by positivity : 0 < 8 * R)).1 hp
    linarith
  have hcs : ∀ x ∈ F, |⟪p, x - x₀⟫| ≤ R * ‖p‖ := fun x hx ↦ by
    have h2 := abs_real_inner_le_norm p (x - x₀)
    have h3 : ‖x - x₀‖ ≤ R := by simpa [dist_eq_norm] using mem_closedBall.1 (hFR hx)
    nlinarith [norm_nonneg p]
  let w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun z ↦ v z.1 z.2 - ⟪p, z.1 - x₀⟫
  have hw_cont : Continuous w :=
    hv.continuous.sub (continuous_const.inner (continuous_fst.sub continuous_const))
  have hprod_comp : IsCompact (F ×ˢ Icc t₁ ts) := hFc.prod isCompact_Icc
  set Kset : Set (EuclideanSpace ℝ (Fin n) × ℝ) := (F ×ˢ Icc t₁ ts) ∩ w ⁻¹' Ici h
  have hK_closed : IsClosed Kset :=
    hprod_comp.isClosed.inter (isClosed_Ici.preimage hw_cont)
  have hK_compact : IsCompact Kset := hprod_comp.of_isClosed_subset hK_closed inter_subset_left
  have hxs_mem : (xs, ts) ∈ Kset := by
    refine ⟨⟨hxs, hts.1.le, le_rfl⟩, ?_⟩
    have := (abs_le.1 (hcs xs hxs)).2
    change h ≤ v xs ts - ⟪p, xs - x₀⟫
    linarith
  set S : Set ℝ := Prod.snd '' Kset
  have hS_compact : IsCompact S := hK_compact.image continuous_snd
  have hS_ne : S.Nonempty := ⟨ts, (xs, ts), hxs_mem, rfl⟩
  set tbar : ℝ := sInf S
  have htbar_mem : tbar ∈ S := hS_compact.sInf_mem hS_ne
  rcases htbar_mem with ⟨⟨xbar, tbar'⟩, hxbar_K, htbar_eq⟩
  dsimp only at htbar_eq
  subst htbar_eq
  have hxbar_F : xbar ∈ F := hxbar_K.1.1
  have htbar_Icc : tbar ∈ Icc t₁ ts := hxbar_K.1.2
  have hw_xbar_ge : h ≤ w (xbar, tbar) := hxbar_K.2
  have hcsb := abs_le.1 (hcs xbar hxbar_F)
  have ht₁_lt_tbar : t₁ < tbar := by
    refine lt_of_le_of_ne htbar_Icc.1 fun heq ↦ ?_
    have hbot' : v xbar tbar ≤ 0 := heq ▸ hbot xbar hxbar_F
    change h ≤ v xbar tbar - ⟪p, xbar - x₀⟫ at hw_xbar_ge
    linarith
  have htbar_Ioc : tbar ∈ Ioc t₁ t₂ := ⟨ht₁_lt_tbar, htbar_Icc.2.trans hts.2⟩
  have hw_le_h : ∀ y ∈ F, ∀ s ∈ Icc t₁ tbar, w (y, s) ≤ h := by
    intro y hy s hs
    rcases hs.2.lt_or_eq with hst | hs_eq
    · by_contra hgt
      push Not at hgt
      have hsS : s ∈ S := ⟨(y, s), ⟨⟨hy, hs.1, hs.2.trans htbar_Icc.2⟩, hgt.le⟩, rfl⟩
      have hle : tbar ≤ s := csInf_le hS_compact.bddBelow hsS
      linarith
    · rw [hs_eq]
      have hcont_s : ContinuousWithinAt (fun r ↦ w (y, r)) (Ico t₁ tbar) tbar :=
        (hw_cont.comp (continuous_const.prodMk continuous_id)).continuousAt.continuousWithinAt
      refine hcont_s.closure_le (by rw [closure_Ico ht₁_lt_tbar.ne]; exact ⟨ht₁_lt_tbar.le, le_rfl⟩)
        continuousWithinAt_const fun r hr ↦ ?_
      by_contra hgt
      push Not at hgt
      have hrS : r ∈ S := ⟨(y, r), ⟨⟨hy, hr.1, hr.2.le.trans htbar_Icc.2⟩, hgt.le⟩, rfl⟩
      have hle : tbar ≤ r := csInf_le hS_compact.bddBelow hrS
      linarith [hr.2]
  have hw_xbar_eq : w (xbar, tbar) = h :=
    le_antisymm (hw_le_h xbar hxbar_F tbar ⟨ht₁_lt_tbar.le, le_rfl⟩) hw_xbar_ge
  have hsupp : ∀ y ∈ F, ∀ s ∈ Icc t₁ tbar, v y s ≤ v xbar tbar + ⟪p, y - xbar⟫ := by
    intro y hy s hs
    have h1 := hw_le_h y hy s hs
    have h2 : ⟪p, y - x₀⟫ - ⟪p, xbar - x₀⟫ = ⟪p, y - xbar⟫ := by
      rw [← inner_sub_right]; congr 1; abel
    change v y s - ⟪p, y - x₀⟫ ≤ h at h1
    change v xbar tbar - ⟪p, xbar - x₀⟫ = h at hw_xbar_eq
    linarith
  have hv_gt : M / 8 < v xbar tbar := by
    change v xbar tbar - ⟪p, xbar - x₀⟫ = h at hw_xbar_eq
    linarith [hh.1]
  have hxbar_int : xbar ∈ interior F := by
    by_contra hnot
    exact hexcl xbar hxbar_F hnot tbar htbar_Ioc p hp hv_gt
      (fun y hy ↦ hsupp y hy tbar ⟨ht₁_lt_tbar.le, le_rfl⟩)
  have hgrad_eq : gradient (fun y ↦ v y tbar) xbar = p :=
    (eq_gradient_of_forall_le (isOpen_interior.mem_nhds hxbar_int)
      ((contDiff_slice hv tbar).differentiable (by norm_num) xbar)
      (fun y hy ↦ hsupp y (interior_subset hy) tbar ⟨ht₁_lt_tbar.le, le_rfl⟩)).symm
  refine ⟨(xbar, tbar), ⟨⟨hxbar_int, htbar_Ioc, p, hsupp⟩, hv_gt, by rwa [hgrad_eq]⟩, ?_⟩
  simp only [domainNormalMap, hgrad_eq]
  exact Prod.ext rfl hw_xbar_eq

/-- **The parabolic ABP estimate on `F × (t₁, t₂]`.** Let `v` be `C²` on `ℝⁿ × ℝ`, `F ⊆ B̄_R(x₀)`
compact, `v ≤ 0` on `F × {t₁}`, `M = v(x⋆, t⋆) > 0` with `(x⋆, t⋆) ∈ F × (t₁, t₂]`, and assume
the lateral exclusion condition. If `v_t − aⁱʲ ∂ᵢ∂ⱼ v ≤ f` with `a` symmetric, `a ≥ λ` at the
points of `E = {contact points, v > M/8, ‖∇v‖ < M/(8R)}`, then
`M^{n+1} ≤ C(n, λ) Rⁿ ∫_E (f⁺)^{n+1}`. -/
theorem domain_abp {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {F : Set (EuclideanSpace ℝ (Fin n))} {x₀ xs : EuclideanSpace ℝ (Fin n)} {R t₁ t₂ ts lam : ℝ}
    (hn : 0 < n) (hR : 0 < R) (hlam : 0 < lam) (hv : ContDiff ℝ 2 (uncurry v))
    (hFc : IsCompact F) (hFR : F ⊆ closedBall x₀ R) (hbot : ∀ x ∈ F, v x t₁ ≤ 0)
    (hxs : xs ∈ F) (hts : ts ∈ Ioc t₁ t₂) (hM : 0 < v xs ts)
    (hexcl : ∀ x ∈ F, x ∉ interior F → ∀ t ∈ Ioc t₁ t₂, ∀ ξ : EuclideanSpace ℝ (Fin n),
      ‖ξ‖ < v xs ts / (8 * R) → v xs ts / 8 < v x t →
      (∀ y ∈ F, v y t ≤ v x t + ⟪ξ, y - x⟫) → False)
    (ha_symm : ∀ z ∈ domainContactSet v F t₁ t₂ ∩
      {z | v xs ts / 8 < v z.1 z.2 ∧ ‖gradient (fun y ↦ v y z.2) z.1‖ < v xs ts / (8 * R)},
      (a z.1 z.2).IsSymm)
    (ha_low : ∀ z ∈ domainContactSet v F t₁ t₂ ∩
      {z | v xs ts / 8 < v z.1 z.2 ∧ ‖gradient (fun y ↦ v y z.2) z.1‖ < v xs ts / (8 * R)},
      ∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a z.1 z.2 i j * ξ i * ξ j)
    (hpde : ∀ z ∈ domainContactSet v F t₁ t₂ ∩
      {z | v xs ts / 8 < v z.1 z.2 ∧ ‖gradient (fun y ↦ v y z.2) z.1‖ < v xs ts / (8 * R)},
      deriv (v z.1) z.2 -
        (∑ i, ∑ j, a z.1 z.2 i j * hessianMatrix (fun y ↦ v y z.2) z.1 i j) ≤ f z.1 z.2) :
    ENNReal.ofReal (v xs ts ^ (n + 1)) ≤ ENNReal.ofReal (domainAbpC n lam * R ^ n) *
      ∫⁻ z in domainContactSet v F t₁ t₂ ∩
        {z | v xs ts / 8 < v z.1 z.2 ∧ ‖gradient (fun y ↦ v y z.2) z.1‖ < v xs ts / (8 * R)},
        ENNReal.ofReal ((max (f z.1 z.2) 0) ^ (n + 1)) := by
  set M := v xs ts
  set Γ := domainContactSet v F t₁ t₂
  set E := Γ ∩ {z | M / 8 < v z.1 z.2 ∧ ‖gradient (fun y ↦ v y z.2) z.1‖ < M / (8 * R)}
  set Cyl := ball (0 : EuclideanSpace ℝ (Fin n)) (M / (8 * R)) ×ˢ Ioo (M / 4) (3 * M / 4)
  set ω := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal with hω
  set C₁ : ℝ := 1 / (((n + 1 : ℕ) : ℝ) ^ (n + 1) * lam ^ n)
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hC₁_pos : 0 < C₁ := by positivity
  have hE_meas : MeasurableSet E := by
    refine (measurableSet_domainContactSet hv).inter ?_
    have h1 : IsOpen {z : EuclideanSpace ℝ (Fin n) × ℝ | M / 8 < v z.1 z.2} :=
      isOpen_lt continuous_const hv.continuous
    have h2 : IsOpen {z : EuclideanSpace ℝ (Fin n) × ℝ |
        ‖gradient (fun y ↦ v y z.2) z.1‖ < M / (8 * R)} :=
      isOpen_lt (continuous_spatialGradient hv).norm continuous_const
    exact (h1.inter h2).measurableSet
  have hcyl_sub : Cyl ⊆ domainNormalMap v x₀ '' E :=
    cone_subset_image_domainNormalMap hR hv hFc hFR hbot hxs hts hexcl
  have hfd_det : ∀ z ∈ E,
      HasFDerivAt (domainNormalMap v x₀) (fderiv ℝ (domainNormalMap v x₀) z) z ∧
      (fderiv ℝ (domainNormalMap v x₀) z).det =
        (hessianOperator (fun y ↦ v y z.2) z.1).det * deriv (v z.1) z.2 := by
    intro z _
    obtain ⟨L, hL, hdet⟩ := hasFDerivAt_and_det_domainNormalMap (x₀ := x₀) (x := z.1) (t := z.2)
      hv.contDiffAt
    rw [hL.fderiv]
    exact ⟨hL, hdet⟩
  have hvol_le : volume Cyl ≤
      ∫⁻ z in E, ENNReal.ofReal |(fderiv ℝ (domainNormalMap v x₀) z).det| := by
    refine (measure_mono hcyl_sub).trans ?_
    rw [Measure.volume_eq_prod]
    exact addHaar_image_le_lintegral_abs_det_fderiv (volume.prod volume) hE_meas
      fun z hz ↦ (hfd_det z hz).1.hasFDerivWithinAt
  have hpt : ∀ z ∈ E, ENNReal.ofReal |(fderiv ℝ (domainNormalMap v x₀) z).det| ≤
      ENNReal.ofReal (C₁ * (max (f z.1 z.2) 0) ^ (n + 1)) := by
    intro z hz
    obtain ⟨hx, ht, p, hp⟩ := hz.1
    have hsp_cd : ContDiffOn ℝ 2 (fun y ↦ v y z.2) (interior F) :=
      (contDiff_slice hv z.2).contDiffOn
    have htm_diff : DifferentiableAt ℝ (v z.1) z.2 :=
      (contDiff_slice_time hv z.1).differentiable (by norm_num) z.2
    have hdt_nn : 0 ≤ deriv (v z.1) z.2 := by
      have hloc : IsLocalMaxOn (v z.1) (Iic z.2) z.2 := by
        refine Filter.mem_of_superset (Icc_mem_nhdsLE ht.1) fun s hs ↦ ?_
        have h := hp z.1 (interior_subset hx) s hs
        change v z.1 s ≤ v z.1 z.2
        simpa only [sub_self, inner_zero_right, add_zero] using h
      exact hloc.hasDerivWithinAt_Iic_nonneg htm_diff.hasDerivAt.hasDerivWithinAt
    obtain ⟨hPD, hdetA_ge⟩ := posDef_of_uniform_lower' hlam (ha_symm z hz) (ha_low z hz)
    have hsp_mem : z.1 ∈ upperContactSet (fun y ↦ v y z.2) (interior F) :=
      mem_upperContactSet.2
        ⟨hx, p, fun y hy ↦ hp y (interior_subset hy) z.2 ⟨ht.1.le, le_rfl⟩⟩
    have hdet_hess := abs_det_hessianOperator_mul_det_le_of_mem_upperContactSet
      isOpen_interior hsp_cd hsp_mem hPD.posSemidef
    have htr_nn : 0 ≤ -∑ i, ∑ j, a z.1 z.2 i j * hessianMatrix (fun y ↦ v y z.2) z.1 i j := by
      have hquadA : ∀ ξ : EuclideanSpace ℝ (Fin n), 0 ≤ (a z.1 z.2).toQuadraticForm' ξ :=
        fun ξ ↦ by
          rw [Matrix.toQuadraticForm'_apply]
          have h := ha_low z hz ξ
          have hsum_eq : ∑ i, ∑ j, a z.1 z.2 i j * ξ i * ξ j =
              ξ.ofLp ⬝ᵥ (a z.1 z.2 *ᵥ ξ.ofLp) := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          rw [← hsum_eq]
          exact (mul_nonneg hlam.le (sq_nonneg _)).trans h
      have hnp := sum_mul_fderiv_fderiv_nonpos_of_mem_upperContactSet
        isOpen_interior hsp_cd hsp_mem hquadA
      simp_rw [hessianMatrix_apply]
      linarith
    have hdet_hess' : |(hessianOperator (fun y ↦ v y z.2) z.1).det| * (a z.1 z.2).det ≤
        ((-∑ i, ∑ j, a z.1 z.2 i j * hessianMatrix (fun y ↦ v y z.2) z.1 i j) / n) ^ n := by
      simpa only [Fintype.card_fin, hessianMatrix_apply] using hdet_hess
    have ham := am_gm_parabolic_det' hn hdt_nn htr_nn
    have hX_Y_le : deriv (v z.1) z.2 +
        (-∑ i, ∑ j, a z.1 z.2 i j * hessianMatrix (fun y ↦ v y z.2) z.1 i j) ≤
        max (f z.1 z.2) 0 := by
      have hp' := hpde z hz
      linarith [le_max_left (f z.1 z.2) 0]
    have hdet_prod : |(fderiv ℝ (domainNormalMap v x₀) z).det| * (a z.1 z.2).det ≤
        (max (f z.1 z.2) 0 / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) := by
      rw [(hfd_det z hz).2, abs_mul, abs_of_nonneg hdt_nn]
      calc |(hessianOperator (fun y ↦ v y z.2) z.1).det| * deriv (v z.1) z.2 * (a z.1 z.2).det
          = deriv (v z.1) z.2 * (|(hessianOperator (fun y ↦ v y z.2) z.1).det| *
              (a z.1 z.2).det) := by ring
        _ ≤ deriv (v z.1) z.2 *
            ((-∑ i, ∑ j, a z.1 z.2 i j * hessianMatrix (fun y ↦ v y z.2) z.1 i j) / n) ^ n :=
          mul_le_mul_of_nonneg_left hdet_hess' hdt_nn
        _ ≤ ((deriv (v z.1) z.2 + (-∑ i, ∑ j, a z.1 z.2 i j *
              hessianMatrix (fun y ↦ v y z.2) z.1 i j)) / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) := ham
        _ ≤ (max (f z.1 z.2) 0 / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) := by
          exact pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_right hX_Y_le (by positivity)) _
    have hdet_bound : |(fderiv ℝ (domainNormalMap v x₀) z).det| ≤
        C₁ * (max (f z.1 z.2) 0) ^ (n + 1) := by
      have hlam_pow_pos : 0 < lam ^ n := pow_pos hlam n
      have hdiv := (le_div_iff₀ hlam_pow_pos).2
        ((mul_le_mul_of_nonneg_left hdetA_ge (abs_nonneg _)).trans hdet_prod)
      calc |(fderiv ℝ (domainNormalMap v x₀) z).det|
          ≤ (max (f z.1 z.2) 0 / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) / lam ^ n := hdiv
        _ = C₁ * (max (f z.1 z.2) 0) ^ (n + 1) := by
          simp only [C₁]; rw [div_pow]; field_simp
    exact ENNReal.ofReal_le_ofReal hdet_bound
  have hball_ne_top : volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ∞ :=
    measure_ball_lt_top.ne
  have hvol_Cyl : volume Cyl = ENNReal.ofReal (ω * M ^ (n + 1) / (2 * (8 : ℝ) ^ n * R ^ n)) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod,
      Measure.addHaar_ball_of_pos _ _ (by positivity : 0 < M / (8 * R)),
      finrank_euclideanSpace, Fintype.card_fin, Real.volume_Ioo,
      ← ENNReal.ofReal_toReal hball_ne_top,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [div_pow, mul_pow, pow_succ]
    field_simp
    ring
  have hint_le : volume Cyl ≤
      ENNReal.ofReal C₁ * ∫⁻ z in E, ENNReal.ofReal ((max (f z.1 z.2) 0) ^ (n + 1)) := by
    calc volume Cyl
        ≤ ∫⁻ z in E, ENNReal.ofReal |(fderiv ℝ (domainNormalMap v x₀) z).det| := hvol_le
      _ ≤ ∫⁻ z in E, ENNReal.ofReal (C₁ * (max (f z.1 z.2) 0) ^ (n + 1)) :=
          setLIntegral_mono' hE_meas hpt
      _ = ENNReal.ofReal C₁ * ∫⁻ z in E, ENNReal.ofReal ((max (f z.1 z.2) 0) ^ (n + 1)) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_congr fun _ ↦ ENNReal.ofReal_mul hC₁_pos.le
  set K : ℝ := 2 * (8 : ℝ) ^ n * R ^ n / ω
  have hK_nn : 0 ≤ K := by positivity
  have hmul : ENNReal.ofReal K * volume Cyl ≤ ENNReal.ofReal K *
      (ENNReal.ofReal C₁ * ∫⁻ z in E, ENNReal.ofReal ((max (f z.1 z.2) 0) ^ (n + 1))) :=
    mul_le_mul' le_rfl hint_le
  have hlhs_eq : ENNReal.ofReal K * volume Cyl = ENNReal.ofReal (M ^ (n + 1)) := by
    rw [hvol_Cyl, ← ENNReal.ofReal_mul hK_nn]
    congr 1
    simp only [K]
    field_simp
  have hrhs_eq : ENNReal.ofReal K * ENNReal.ofReal C₁ =
      ENNReal.ofReal (domainAbpC n lam * R ^ n) := by
    rw [← ENNReal.ofReal_mul hK_nn]
    congr 1
    simp only [K, C₁, domainAbpC]
    rw [← hω]
    field_simp
  rw [hlhs_eq, ← mul_assoc, hrhs_eq] at hmul
  exact hmul

end ReactionDiffusionLib.LamLou.Internal.Ch01Huska

end
