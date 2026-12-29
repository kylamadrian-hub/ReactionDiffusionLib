module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.PDE.MaximumPrinciple.AleksandrovBakelmanPucci.Basic

/-!
# Parabolic Aleksandrov–Bakelman–Pucci–Krylov–Tso Maximum Principle

This module proves the parabolic Aleksandrov–Bakelman–Pucci–Krylov–Tso maximum principle with small
drift on a parabolic cylinder `B(x₀, R) × (t₁, t₂] ⊂ ℝⁿ × ℝ`.

## Main declarations

* `TauCeti.PDE.parabolicUpperContactSet`: parabolic upper contact set `Γ⁺(v)` of `v` on
  `B(x₀, R) × (t₁, t₂]`, consisting of points `(x, t)` where a time-independent affine plane
  touches `v` from above on `closedBall x₀ R × [t₁, t]`.
* `TauCeti.PDE.measurableSet_parabolicUpperContactSet`: measurability of `Γ⁺(v)` for `C²`
  functions on a neighborhood of `closedBall x₀ R × [t₁, t₂]`.
* `TauCeti.PDE.parabolic_abp_measure`: parabolic ABP–Krylov–Tso maximum principle with small drift,
  bounding `M^(n+1)` by `C(n, λ₀) * R^n * ∫⁻_{Γ⁺ ∩ {v > 0}} (f⁺)^(n+1)`.
* `TauCeti.PDE.zero_mem_parabolicUpperContactSet_fin2`,
  `TauCeti.PDE.zero_notMem_parabolicUpperContactSet_norm_sq_fin2`: positive and negative
  non-vacuity witnesses for `parabolicUpperContactSet` on `EuclideanSpace ℝ (Fin 2)`.
-/

public section
noncomputable section

namespace TauCeti.PDE

open Filter Function InnerProductSpace Matrix Metric MeasureTheory Set Topology
open scoped ENNReal Gradient RealInnerProductSpace

variable {n : ℕ}

/-- The parabolic upper contact set of `v` on `B(x₀, R) × (t₁, t₂]`: points `(x, t)` in the open
spatial ball and half-open time interval where a spatial affine function touches `v` from above on
all earlier times `closedBall x₀ R × [t₁, t]`. -/
def parabolicUpperContactSet (v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (R t₁ t₂ : ℝ) : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
  {z | z.1 ∈ ball x₀ R ∧ z.2 ∈ Ioc t₁ t₂ ∧
    ∃ p : EuclideanSpace ℝ (Fin n), ∀ y ∈ closedBall x₀ R, ∀ s ∈ Icc t₁ z.2,
      v y s ≤ v z.1 z.2 + ⟪p, y - z.1⟫}

/-- Membership characterization for the parabolic upper contact set `parabolicUpperContactSet`. -/
@[simp]
theorem mem_parabolicUpperContactSet {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {R t₁ t₂ : ℝ} {z : EuclideanSpace ℝ (Fin n) × ℝ} :
    z ∈ parabolicUpperContactSet v x₀ R t₁ t₂ ↔
      z.1 ∈ ball x₀ R ∧ z.2 ∈ Ioc t₁ t₂ ∧
      ∃ p : EuclideanSpace ℝ (Fin n), ∀ y ∈ closedBall x₀ R, ∀ s ∈ Icc t₁ z.2,
        v y s ≤ v z.1 z.2 + ⟪p, y - z.1⟫ :=
  Iff.rfl

private def parabolicNormalMap (v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    EuclideanSpace ℝ (Fin n) × ℝ :=
  (gradient (fun y ↦ v y z.2) z.1, v z.1 z.2 - ⟪gradient (fun y ↦ v y z.2) z.1, z.1 - x₀⟫)

/-! ### Contact-set properties and cone image containment -/

private lemma mem_parabolicUpperContactSet_iff_gradient {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {R t₁ t₂ : ℝ} {z : EuclideanSpace ℝ (Fin n) × ℝ}
    (hdiff : ∀ x ∈ ball x₀ R, ∀ t ∈ Ioc t₁ t₂, DifferentiableAt ℝ (fun y ↦ v y t) x) :
    z ∈ parabolicUpperContactSet v x₀ R t₁ t₂ ↔
      z.1 ∈ ball x₀ R ∧ z.2 ∈ Ioc t₁ t₂ ∧
      ∀ y ∈ closedBall x₀ R, ∀ s ∈ Icc t₁ z.2,
        v y s ≤ v z.1 z.2 + ⟪gradient (fun w ↦ v w z.2) z.1, y - z.1⟫ := by
  refine ⟨fun ⟨hx, ht, p, hp⟩ ↦ ⟨hx, ht, ?_⟩, fun ⟨hx, ht, h⟩ ↦ ⟨hx, ht, _, h⟩⟩
  have hp_eq : p = gradient (fun w ↦ v w z.2) z.1 :=
    eq_gradient_of_forall_le (isOpen_ball.mem_nhds hx) (hdiff z.1 hx z.2 ht)
      (fun y hy ↦ hp y (ball_subset_closedBall hy) z.2 ⟨ht.1.le, le_rfl⟩)
  rwa [← hp_eq]

private lemma deriv_time_nonneg_of_mem_parabolicUpperContactSet
    {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {R t₁ t₂ : ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ} (hz : z ∈ parabolicUpperContactSet v x₀ R t₁ t₂)
    (hdiff : DifferentiableAt ℝ (v z.1) z.2) :
    0 ≤ deriv (v z.1) z.2 := by
  rcases hz with ⟨hx, ht, p, hp⟩
  have hloc : IsLocalMaxOn (v z.1) (Iic z.2) z.2 := by
    refine Filter.mem_of_superset (Icc_mem_nhdsLE ht.1) fun s hs ↦ ?_
    have h := hp z.1 (ball_subset_closedBall hx) s hs
    change v z.1 s ≤ v z.1 z.2
    simpa only [sub_self, inner_zero_right, add_zero] using h
  exact hloc.hasDerivWithinAt_Iic_nonneg hdiff.hasDerivAt.hasDerivWithinAt

private lemma mem_spatial_upperContactSet_of_mem_parabolicUpperContactSet
    {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {R t₁ t₂ : ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ} (hz : z ∈ parabolicUpperContactSet v x₀ R t₁ t₂) :
    z.1 ∈ upperContactSet (fun y ↦ v y z.2) (ball x₀ R) := by
  rcases hz with ⟨hx, ht, p, hp⟩
  exact mem_upperContactSet.2
    ⟨hx, p, fun y hy ↦ hp y (ball_subset_closedBall hy) z.2 ⟨ht.1.le, le_rfl⟩⟩

private lemma hasFDerivAt_inl_const (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y, t))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) x := by
  have heq : ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ =
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod 0 := by
    ext <;> simp
  rw [heq]
  exact (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)

private lemma spatialGradient_eventuallyEq_comp_fderiv {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ} (hv : ContDiffAt ℝ 2 (uncurry v) z) :
    (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ gradient (fun y ↦ v y w.2) w.1) =ᶠ[𝓝 z]
      fun w ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        ((fderiv ℝ (uncurry v) w).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) := by
  filter_upwards [(hv.of_le (by simp : (1 : WithTop ℕ∞) ≤ 2)).eventually (by decide)] with w hw
  have hfd : fderiv ℝ (fun y ↦ v y w.2) w.1 =
      (fderiv ℝ (uncurry v) w).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) := by
    have hcomp : HasFDerivAt (fun y ↦ uncurry v (y, w.2))
        ((fderiv ℝ (uncurry v) w).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ))
        w.1 :=
      HasFDerivAt.comp (g := uncurry v) w.1 (hw.differentiableAt one_ne_zero).hasFDerivAt
        (hasFDerivAt_inl_const w.1 w.2)
    exact hcomp.fderiv
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
  simp [toDual_gradient, hfd]

private lemma differentiableAt_spatialGradient {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ} (hv : ContDiffAt ℝ 2 (uncurry v) z) :
    DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ gradient (fun y ↦ v y w.2) w.1)
      z := by
  let e := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
  let toDualSymm := e.toLinearIsometry.toContinuousLinearMap
  let L : (EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    toDualSymm.comp ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n) × ℝ) ℝ).flip
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ))
  have hdiff_rhs : DifferentiableAt ℝ (fun w ↦ L (fderiv ℝ (uncurry v) w)) z :=
    L.differentiableAt.comp z ((hv.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)
  exact hdiff_rhs.congr_of_eventuallyEq (spatialGradient_eventuallyEq_comp_fderiv hv)

/-- The parabolic upper contact set of a function that is `C²` on a neighborhood of
`closedBall x₀ R × [t₁, t₂]` is measurable. -/
theorem measurableSet_parabolicUpperContactSet {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {R t₁ t₂ : ℝ}
    (hv : ∀ z ∈ closedBall x₀ R ×ˢ Icc t₁ t₂, ContDiffAt ℝ 2 (uncurry v) z) :
    MeasurableSet (parabolicUpperContactSet v x₀ R t₁ t₂) := by
  set Q : Set (EuclideanSpace ℝ (Fin n) × ℝ) := ball x₀ R ×ˢ Ioc t₁ t₂
  set Γ := parabolicUpperContactSet v x₀ R t₁ t₂
  have hQ_sub : Q ⊆ closedBall x₀ R ×ˢ Icc t₁ t₂ :=
    prod_mono ball_subset_closedBall Ioc_subset_Icc_self
  have hQ_meas : MeasurableSet Q := isOpen_ball.measurableSet.prod measurableSet_Ioc
  have hdiff_sp : ∀ x ∈ ball x₀ R, ∀ t ∈ Ioc t₁ t₂, DifferentiableAt ℝ (fun y ↦ v y t) x :=
    fun x hx t ht ↦ ((hv (x, t) (hQ_sub ⟨hx, ht⟩)).comp x
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have hcl_sub : Q ∩ closure Γ ⊆ Γ := by
    rintro ⟨x, t⟩ ⟨hQ, hcl⟩
    rw [mem_parabolicUpperContactSet_iff_gradient hdiff_sp]
    refine ⟨hQ.1, hQ.2, fun y hy s hs ↦ ?_⟩
    have hne : (𝓝[Γ] (x, t)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have hcont : ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
        v w.1 w.2 + ⟪gradient (fun u ↦ v u w.2) w.1, y - w.1⟫) (x, t) :=
      ((hv (x, t) (hQ_sub hQ)).continuousAt).add
        (((differentiableAt_spatialGradient (hv (x, t) (hQ_sub hQ))).continuousAt).inner
          (continuousAt_const.sub continuousAt_fst))
    rcases hs.2.lt_or_eq with hst | hst_eq
    · refine ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Γ))) ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((isOpen_Ioi.preimage continuous_snd).mem_nhds hst)] with w hw hsw
      exact ((mem_parabolicUpperContactSet_iff_gradient hdiff_sp).1 hw).2.2 y hy s
        ⟨hs.1, le_of_lt hsw⟩
    · rw [hst_eq]
      have ht_pos : t₁ < t := hQ.2.1
      have hcont_s : ContinuousWithinAt (fun r ↦ v y r) (Ico t₁ t) t :=
        ((hv (y, t) ⟨hy, hQ.2.1.le, hQ.2.2⟩).continuousAt.comp
          (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
      refine hcont_s.closure_le (by rw [closure_Ico ht_pos.ne]; exact ⟨ht_pos.le, le_rfl⟩)
        continuousWithinAt_const fun r hr ↦ ?_
      refine ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Γ))) ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((isOpen_Ioi.preimage continuous_snd).mem_nhds hr.2)] with w hw hsw
      exact ((mem_parabolicUpperContactSet_iff_gradient hdiff_sp).1 hw).2.2 y hy r
        ⟨hr.1, le_of_lt hsw⟩
  have heq : Γ = Q ∩ closure Γ :=
    Subset.antisymm (subset_inter (fun _ hz ↦ ⟨hz.1, hz.2.1⟩) subset_closure) hcl_sub
  rw [heq]
  exact hQ_meas.inter isClosed_closure.measurableSet

private lemma cyl_subset_image_parabolicNormalMap {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x₀ x_star : EuclideanSpace ℝ (Fin n)} {R t₁ t₂ t_star : ℝ}
    (hR : 0 < R)
    (hv : ∀ z ∈ closedBall x₀ R ×ˢ Icc t₁ t₂, ContDiffAt ℝ 2 (uncurry v) z)
    (hbot : ∀ x ∈ closedBall x₀ R, v x t₁ ≤ 0)
    (hlat : ∀ x ∈ sphere x₀ R, ∀ t ∈ Icc t₁ t₂, v x t ≤ 0)
    (hx_star : x_star ∈ ball x₀ R) (ht_star : t_star ∈ Ioc t₁ t₂) :
    ball (0 : EuclideanSpace ℝ (Fin n)) (v x_star t_star / (4 * R)) ×ˢ
        Ioo (v x_star t_star / 4) (3 * v x_star t_star / 4) ⊆
      parabolicNormalMap v x₀ ''
        (parabolicUpperContactSet v x₀ R t₁ t₂ ∩
          {z | 0 < v z.1 z.2 ∧ ‖gradient (fun y ↦ v y z.2) z.1‖ < v x_star t_star / (4 * R)}) := by
  set M := v x_star t_star
  rintro ⟨p, h⟩ ⟨hp, hh⟩
  rw [mem_ball_zero_iff] at hp
  have hRp_lt : R * ‖p‖ < M / 4 := by
    have := (lt_div_iff₀ (by positivity : 0 < 4 * R)).1 hp
    linarith
  have hRp_lt_h : R * ‖p‖ < h := lt_trans hRp_lt hh.1
  have hh_lt_M : h < M - R * ‖p‖ := by linarith [hh.2, hRp_lt]
  let w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun z ↦ v z.1 z.2 - ⟪p, z.1 - x₀⟫
  have hw_cont : ContinuousOn w (closedBall x₀ R ×ˢ Icc t₁ t_star) := by
    refine ContinuousOn.sub ?_ (continuousOn_const.inner (continuousOn_fst.sub continuousOn_const))
    intro z hz
    exact (hv z ⟨hz.1, hz.2.1, hz.2.2.trans ht_star.2⟩).continuousAt.continuousWithinAt
  have hprod_comp : IsCompact (closedBall x₀ R ×ˢ Icc t₁ t_star) :=
    (isCompact_closedBall x₀ R).prod isCompact_Icc
  set Kset : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    (closedBall x₀ R ×ˢ Icc t₁ t_star) ∩ w ⁻¹' Ici h
  have hK_closed : IsClosed Kset :=
    hw_cont.preimage_isClosed_of_isClosed hprod_comp.isClosed isClosed_Ici
  have hK_compact : IsCompact Kset := hprod_comp.of_isClosed_subset hK_closed inter_subset_left
  have hx_star_mem : (x_star, t_star) ∈ Kset := by
    refine ⟨⟨ball_subset_closedBall hx_star, ht_star.1.le, le_rfl⟩, ?_⟩
    have hcs : ⟪p, x_star - x₀⟫ ≤ R * ‖p‖ := by
      have h1 := real_inner_le_norm p (x_star - x₀)
      have h2 : ‖x_star - x₀‖ ≤ R := by simpa [dist_eq_norm] using (mem_ball.1 hx_star).le
      nlinarith [norm_nonneg p]
    change h ≤ v x_star t_star - ⟪p, x_star - x₀⟫
    linarith
  set S : Set ℝ := Prod.snd '' Kset
  have hS_compact : IsCompact S := hK_compact.image continuous_snd
  have hS_ne : S.Nonempty := ⟨t_star, (x_star, t_star), hx_star_mem, rfl⟩
  set tbar : ℝ := sInf S
  have htbar_mem : tbar ∈ S := hS_compact.sInf_mem hS_ne
  rcases htbar_mem with ⟨⟨xbar, tbar'⟩, hxbar_K, htbar_eq⟩
  dsimp only at htbar_eq
  subst htbar_eq
  have hxbar_cb : xbar ∈ closedBall x₀ R := hxbar_K.1.1
  have htbar_Icc : tbar ∈ Icc t₁ t_star := hxbar_K.1.2
  have hw_xbar_ge : h ≤ w (xbar, tbar) := hxbar_K.2
  have ht₁_lt_tbar : t₁ < tbar := by
    refine lt_of_le_of_ne htbar_Icc.1 fun heq ↦ ?_
    have hcs : -⟪p, xbar - x₀⟫ ≤ R * ‖p‖ := by
      have h1 := neg_le_abs ⟪p, xbar - x₀⟫
      have h2 := abs_real_inner_le_norm p (xbar - x₀)
      have h3 : ‖xbar - x₀‖ ≤ R := by simpa [dist_eq_norm] using mem_closedBall.1 hxbar_cb
      nlinarith [norm_nonneg p]
    have hbot' : v xbar tbar ≤ 0 := heq ▸ hbot xbar hxbar_cb
    change h ≤ v xbar tbar - ⟪p, xbar - x₀⟫ at hw_xbar_ge
    linarith
  have htbar_Ioc : tbar ∈ Ioc t₁ t₂ := ⟨ht₁_lt_tbar, htbar_Icc.2.trans ht_star.2⟩
  have hxbar_ball : xbar ∈ ball x₀ R := by
    rw [mem_ball]
    refine lt_of_le_of_ne (mem_closedBall.1 hxbar_cb) fun heq ↦ ?_
    have hlat' : v xbar tbar ≤ 0 :=
      hlat xbar (mem_sphere.2 heq) tbar ⟨ht₁_lt_tbar.le, htbar_Ioc.2⟩
    have hcs : -⟪p, xbar - x₀⟫ ≤ R * ‖p‖ := by
      have h1 := neg_le_abs ⟪p, xbar - x₀⟫
      have h2 := abs_real_inner_le_norm p (xbar - x₀)
      have h3 : ‖xbar - x₀‖ ≤ R := by simpa [dist_eq_norm] using mem_closedBall.1 hxbar_cb
      nlinarith [norm_nonneg p]
    change h ≤ v xbar tbar - ⟪p, xbar - x₀⟫ at hw_xbar_ge
    linarith
  have hw_le_h : ∀ y ∈ closedBall x₀ R, ∀ s ∈ Icc t₁ tbar, w (y, s) ≤ h := by
    intro y hy s hs
    rcases hs.2.lt_or_eq with hst | hs_eq
    · by_contra hgt
      push Not at hgt
      have hsS : s ∈ S := ⟨(y, s), ⟨⟨hy, hs.1, hs.2.trans htbar_Icc.2⟩, hgt.le⟩, rfl⟩
      have hle : tbar ≤ s := csInf_le hS_compact.bddBelow hsS
      linarith
    · rw [hs_eq]
      have hcont_s : ContinuousWithinAt (fun r ↦ w (y, r)) (Ico t₁ tbar) tbar := by
        have hc : ContinuousAt (fun r ↦ w (y, r)) tbar :=
          ((hv (y, tbar) ⟨hy, ht₁_lt_tbar.le, htbar_Ioc.2⟩).continuousAt.comp
            (continuousAt_const.prodMk continuousAt_id)).sub continuousAt_const
        exact hc.continuousWithinAt
      refine hcont_s.closure_le (by rw [closure_Ico ht₁_lt_tbar.ne]; exact ⟨ht₁_lt_tbar.le, le_rfl⟩)
        continuousWithinAt_const fun r hr ↦ ?_
      by_contra hgt
      push Not at hgt
      have hrS : r ∈ S := ⟨(y, r), ⟨⟨hy, hr.1, hr.2.le.trans htbar_Icc.2⟩, hgt.le⟩, rfl⟩
      have hle : tbar ≤ r := csInf_le hS_compact.bddBelow hrS
      linarith [hr.2]
  have hw_xbar_eq : w (xbar, tbar) = h :=
    le_antisymm (hw_le_h xbar hxbar_cb tbar ⟨ht₁_lt_tbar.le, le_rfl⟩) hw_xbar_ge
  have hsupp : ∀ y ∈ closedBall x₀ R, ∀ s ∈ Icc t₁ tbar, v y s ≤ v xbar tbar + ⟪p, y - xbar⟫ := by
    intro y hy s hs
    have h1 := hw_le_h y hy s hs
    have h2 : ⟪p, y - x₀⟫ - ⟪p, xbar - x₀⟫ = ⟪p, y - xbar⟫ := by
      rw [← inner_sub_right]; congr 1; abel
    change v y s - ⟪p, y - x₀⟫ ≤ h at h1
    change v xbar tbar - ⟪p, xbar - x₀⟫ = h at hw_xbar_eq
    linarith
  have hdiff_xbar : DifferentiableAt ℝ (fun y ↦ v y tbar) xbar :=
    ((hv (xbar, tbar) ⟨hxbar_cb, ht₁_lt_tbar.le, htbar_Ioc.2⟩).comp xbar
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have hgrad_eq : gradient (fun y ↦ v y tbar) xbar = p :=
    (eq_gradient_of_forall_le (isOpen_ball.mem_nhds hxbar_ball) hdiff_xbar
      (fun y hy ↦ hsupp y (ball_subset_closedBall hy) tbar ⟨ht₁_lt_tbar.le, le_rfl⟩)).symm
  have hv_pos : 0 < v xbar tbar := by
    have hcs : -⟪p, xbar - x₀⟫ ≤ R * ‖p‖ := by
      have h1 := neg_le_abs ⟪p, xbar - x₀⟫
      have h2 := abs_real_inner_le_norm p (xbar - x₀)
      have h3 : ‖xbar - x₀‖ ≤ R := by simpa [dist_eq_norm] using mem_closedBall.1 hxbar_cb
      nlinarith [norm_nonneg p]
    change v xbar tbar - ⟪p, xbar - x₀⟫ = h at hw_xbar_eq
    linarith
  refine ⟨(xbar, tbar), ⟨⟨hxbar_ball, htbar_Ioc, p, hsupp⟩, hv_pos, by rwa [hgrad_eq]⟩, ?_⟩
  simp only [parabolicNormalMap, hgrad_eq]
  exact Prod.ext rfl hw_xbar_eq

/-! ### Exact Jacobian determinant of `parabolicNormalMap` -/

private lemma hasFDerivAt_and_det_parabolicNormalMap {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x₀ x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hv : ContDiffAt ℝ 2 (uncurry v) (x, t)) :
    ∃ L : (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ),
      HasFDerivAt (parabolicNormalMap v x₀) L (x, t) ∧
      L.det = (hessianOperator (fun y ↦ v y t) x).det * deriv (v x) t := by
  let g : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ gradient (fun y ↦ v y z.2) z.1
  have hg_diff : DifferentiableAt ℝ g (x, t) := differentiableAt_spatialGradient hv
  let Lg : (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) := fderiv ℝ g (x, t)
  have hg_deriv : HasFDerivAt g Lg (x, t) := hg_diff.hasFDerivAt
  have hv_diff : DifferentiableAt ℝ (uncurry v) (x, t) := hv.differentiableAt (by simp)
  have hinner_deriv : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ ⟪g z, z.1 - x₀⟫)
      ((innerSL ℝ (x - x₀)).comp Lg + (innerSL ℝ (g (x, t))).comp (ContinuousLinearMap.fst ℝ _ _))
      (x, t) := by
    have h := hg_deriv.inner ℝ
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := (x, t))).sub (hasFDerivAt_const x₀ (x, t)))
    convert h using 1
    ext <;> simp [real_inner_comm, inner_sub_left, add_comm]
  let Lh : (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ :=
    fderiv ℝ (uncurry v) (x, t) -
      ((innerSL ℝ (x - x₀)).comp Lg + (innerSL ℝ (g (x, t))).comp (ContinuousLinearMap.fst ℝ _ _))
  have hh_deriv : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ v z.1 z.2 - ⟪g z, z.1 - x₀⟫)
      Lh (x, t) := hv_diff.hasFDerivAt.sub hinner_deriv
  let L : (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ) := Lg.prod Lh
  have hL_deriv : HasFDerivAt (parabolicNormalMap v x₀) L (x, t) := hg_deriv.prodMk hh_deriv
  -- Simplify `Lh (ξ, τ) = τ * deriv (v x) t - ⟪Lg (ξ, τ), x - x₀⟫`.
  have hv_sp : ∀ ξ : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (uncurry v) (x, t) (ξ, 0) = ⟪g (x, t), ξ⟫ := fun ξ ↦ by
    have hcomp : HasFDerivAt (fun y ↦ v y t)
        ((fderiv ℝ (uncurry v) (x, t)).comp (ContinuousLinearMap.inl ℝ _ ℝ)) x :=
      HasFDerivAt.comp (g := uncurry v) x hv_diff.hasFDerivAt (hasFDerivAt_inl_const x t)
    have hfd : fderiv ℝ (fun y ↦ v y t) x =
        (fderiv ℝ (uncurry v) (x, t)).comp (ContinuousLinearMap.inl ℝ _ ℝ) := hcomp.fderiv
    have hdual := congr_arg (fun T ↦ T ξ) (toDual_gradient (𝕜 := ℝ) (f := fun y ↦ v y t) (x := x))
    rw [InnerProductSpace.toDual_apply_apply, hfd] at hdual
    exact hdual.symm
  have hv_tm : fderiv ℝ (uncurry v) (x, t) (0, 1) = deriv (v x) t := by
    have hcomp : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    exact (hv_diff.hasFDerivAt.comp_hasDerivAt t hcomp).deriv.symm
  have hLh_apply : ∀ ξ τ, Lh (ξ, τ) = τ * deriv (v x) t - ⟪Lg (ξ, τ), x - x₀⟫ := fun ξ τ ↦ by
    have hsplit : (ξ, τ) = (ξ, (0 : ℝ)) + τ • ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) := by
      ext <;> simp
    have hfv : fderiv ℝ (uncurry v) (x, t) (ξ, τ) = ⟪g (x, t), ξ⟫ + τ * deriv (v x) t := by
      conv_lhs => rw [hsplit]
      rw [map_add, map_smul, smul_eq_mul, hv_sp, hv_tm]
    simp only [Lh, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', innerSL_apply_apply, hfv, real_inner_comm (x - x₀)]
    ring
  -- Spatial block of `Lg` equals `hessianOperator (fun y ↦ v y t) x`.
  have hLg_sp : ∀ ξ : EuclideanSpace ℝ (Fin n),
      Lg (ξ, 0) = hessianOperator (fun y ↦ v y t) x ξ := fun ξ ↦ by
    have hcomp : HasFDerivAt (fun y ↦ gradient (fun w ↦ v w t) y)
        (Lg.comp (ContinuousLinearMap.inl ℝ _ ℝ)) x :=
      HasFDerivAt.comp (g := g) x hg_deriv (hasFDerivAt_inl_const x t)
    have hcd_sp : ContDiffAt ℝ 2 (fun y ↦ v y t) x :=
      ContDiffAt.comp (g := uncurry v) x hv (contDiffAt_id.prodMk contDiffAt_const)
    have hhess : HasFDerivAt (fun y ↦ gradient (fun w ↦ v w t) y)
        (hessianOperator (fun y ↦ v y t) x) x :=
      hcd_sp.hasFDerivAt_gradient
    exact congr_arg (fun T ↦ T ξ) (hcomp.unique hhess)
  -- Shear `S (p, r) = (p, r + ⟪p, x - x₀⟫)` has `det S = 1` and turns `L` block upper-triangular.
  let S : (EuclideanSpace ℝ (Fin n) × ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ) :=
    { toFun := fun q ↦ (q.1, q.2 + ⟪q.1, x - x₀⟫)
      map_add' := fun a b ↦ Prod.ext rfl (by simp [inner_add_left]; ring)
      map_smul' := fun c a ↦ Prod.ext rfl (by simp [real_inner_smul_left]; ring) }
  let T : (EuclideanSpace ℝ (Fin n) × ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ) :=
    S.comp L.toLinearMap
  have hT_apply : ∀ ξ τ, T (ξ, τ) = (Lg (ξ, τ), τ * deriv (v x) t) := fun ξ τ ↦ by
    simp only [T, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, L,
      ContinuousLinearMap.prod_apply, S, LinearMap.coe_mk, AddHom.coe_mk, hLh_apply]
    exact Prod.ext rfl (by ring)
  let bE : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let bR : Module.Basis Unit ℝ ℝ := Module.Basis.singleton Unit ℝ
  let b := bE.prod bR
  have hS_mat : LinearMap.toMatrix b b S =
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0
        (Matrix.of fun (_ : Unit) (j : Fin n) ↦ ⟪bE j, x - x₀⟫) (1 : Matrix Unit Unit ℝ) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp [b, bE, bR, LinearMap.toMatrix_apply, S, Matrix.one_apply]
      | inr j =>
        simp [b, bE, bR, LinearMap.toMatrix_apply, S]
    | inr i =>
      cases j with
      | inl j =>
        simp [b, bE, bR, LinearMap.toMatrix_apply, S]
      | inr j =>
        simp [b, bE, bR, LinearMap.toMatrix_apply, S]
  have hdet_S : LinearMap.det S = 1 := by
    rw [← LinearMap.det_toMatrix b, hS_mat, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
      Matrix.det_one, mul_one]
  let MH : Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toMatrix bE bE (hessianOperator (fun y ↦ v y t) x).toLinearMap
  have hT_mat : LinearMap.toMatrix b b T =
      Matrix.fromBlocks MH
        (Matrix.of fun (i : Fin n) (_ : Unit) ↦ bE.repr (Lg (0, 1)) i)
        0 (Matrix.of fun (_ : Unit) (_ : Unit) ↦ deriv (v x) t) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp [b, bE, bR, LinearMap.toMatrix_apply, hT_apply, hLg_sp, MH]
      | inr j =>
        simp [b, bE, bR, LinearMap.toMatrix_apply, hT_apply]
    | inr i =>
      cases j with
      | inl j =>
        simp [b, bE, bR, LinearMap.toMatrix_apply, hT_apply]
      | inr j =>
        simp [b, bE, bR, LinearMap.toMatrix_apply, hT_apply]
  have hdet_T : LinearMap.det T =
      (hessianOperator (fun y ↦ v y t) x).det * deriv (v x) t := by
    rw [← LinearMap.det_toMatrix b, hT_mat, Matrix.det_fromBlocks_zero₂₁,
      LinearMap.det_toMatrix bE, Matrix.det_unique]
    rfl
  have hdet_L : L.det = (hessianOperator (fun y ↦ v y t) x).det * deriv (v x) t := by
    have hmul : LinearMap.det T = LinearMap.det S * LinearMap.det L.toLinearMap :=
      LinearMap.det_comp S L.toLinearMap
    rw [hdet_S, one_mul] at hmul
    exact hmul.symm.trans hdet_T
  exact ⟨L, hL_deriv, hdet_L⟩

/-! ### Pointwise determinant-trace-drift inequality -/

private lemma posDef_of_uniform_lower {A : Matrix (Fin n) (Fin n) ℝ} {lam₀ : ℝ}
    (hlam : 0 < lam₀) (hsymm : A.IsSymm)
    (hlow : ∀ ξ : EuclideanSpace ℝ (Fin n), lam₀ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A i j * ξ i * ξ j) :
    A.PosDef ∧ lam₀ ^ n ≤ A.det := by
  have hHerm : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hsymm.eq
  have hquad : ∀ v : Fin n → ℝ, lam₀ * ‖WithLp.toLp 2 v‖ ^ 2 ≤ star v ⬝ᵥ (A *ᵥ v) := fun v ↦ by
    have h := hlow (WithLp.toLp 2 v)
    convert h using 1
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hPD : A.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
    have hpos : 0 < ‖WithLp.toLp 2 v‖ := norm_pos_iff.2 fun h0 ↦ hv (by
      simpa using congr_arg WithLp.ofLp h0)
    have h1 := hquad v
    have h2 : 0 < lam₀ * ‖WithLp.toLp 2 v‖ ^ 2 := by positivity
    linarith
  have hsub_herm : (A - lam₀ • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
    refine hHerm.sub ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
  have hsub_psd : (A - lam₀ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsub_herm fun v ↦ ?_
    have h1 := hquad v
    have h2 : star v ⬝ᵥ ((lam₀ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v) =
        lam₀ * ‖WithLp.toLp 2 v‖ ^ 2 := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
        EuclideanSpace.norm_sq_eq]
      congr 1; simp [dotProduct, sq]
    rw [Matrix.sub_mulVec, dotProduct_sub, h2]
    linarith
  have hlam_psd : (lam₀ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    (Matrix.PosSemidef.one).smul hlam.le
  have hdet_le : (lam₀ • (1 : Matrix (Fin n) (Fin n) ℝ)).det ≤ A.det := by
    have h := hlam_psd.det_le_det_add hsub_psd
    simpa only [add_sub_cancel] using h
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hdet_le
  exact ⟨hPD, hdet_le⟩

private lemma am_gm_parabolic_det {X Y : ℝ} (hn : 0 < n) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    X * (Y / n) ^ n ≤ ((X + Y) / (n + 1 : ℕ)) ^ (n + 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hw1 : (0 : ℝ) ≤ 1 / (n + 1 : ℕ) := by positivity
  have hw2 : (0 : ℝ) ≤ (n : ℝ) / (n + 1 : ℕ) := by positivity
  have hsum : (1 : ℝ) / (n + 1 : ℕ) + (n : ℝ) / (n + 1 : ℕ) = 1 := by
    push_cast; field_simp; ring
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 hX (div_nonneg hY hn_pos.le) hsum
  have hrhs : (1 : ℝ) / (n + 1 : ℕ) * X + (n : ℝ) / (n + 1 : ℕ) * (Y / n) =
      (X + Y) / (n + 1 : ℕ) := by
    field_simp [hn_pos.ne', hn1_pos.ne']
  rw [hrhs] at hamgm
  have hpow := pow_le_pow_left₀ (by positivity) hamgm (n + 1)
  have hlhs : (X ^ ((1 : ℝ) / (n + 1 : ℕ)) * (Y / n) ^ ((n : ℝ) / (n + 1 : ℕ))) ^ (n + 1) =
      X * (Y / n) ^ n := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hX, ← Real.rpow_natCast,
      ← Real.rpow_mul (div_nonneg hY hn_pos.le)]
    rw [div_mul_cancel₀ 1 hn1_pos.ne', Real.rpow_one, div_mul_cancel₀ (n : ℝ) hn1_pos.ne',
      Real.rpow_natCast]
  rwa [hlhs] at hpow

private lemma add_pow_le_two_pow_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ (k + 1) ≤ (2 : ℝ) ^ k * (a ^ (k + 1) + b ^ (k + 1)) := by
  have hconv : ((a + b) / 2) ^ (k + 1) ≤ (a ^ (k + 1) + b ^ (k + 1)) / 2 := by
    have hc := (convexOn_pow (k + 1)).2 (mem_Ici.2 ha) (mem_Ici.2 hb)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 : ℝ) / 2 + 1 / 2 = 1)
    simp only [smul_eq_mul] at hc
    rw [show (a + b) / 2 = 1 / 2 * a + 1 / 2 * b by ring]
    linarith
  rw [div_pow] at hconv
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hconv h2pos.le
  rw [mul_div_cancel₀ _ h2pos.ne'] at hmul
  calc (a + b) ^ (k + 1) ≤ (2 : ℝ) ^ (k + 1) * ((a ^ (k + 1) + b ^ (k + 1)) / 2) := hmul
    _ = (2 : ℝ) ^ k * (a ^ (k + 1) + b ^ (k + 1)) := by rw [pow_succ]; ring

/-! ### Parabolic ABP–Krylov–Tso maximum principle with small drift -/

/-- **Parabolic Aleksandrov–Bakelman–Pucci–Krylov–Tso maximum principle with small drift.**
If `v` is `C²` on a neighborhood of `closedBall x₀ R × [t₁, t₂]`, nonpositive on the parabolic
boundary, positive at `(x_star, t_star) ∈ B(x₀, R) × (t₁, t₂]`, and on `Γ⁺(v) ∩ {v > 0}` satisfies
`∂_t v - tr(A D² v) - ⟪b, ∇ v⟫ ≤ f` with symmetric `A ≥ lam₀ I`, `‖b‖ ≤ B`, and small drift
`2^n / ((n+1)^(n+1) * lam₀^n) * B^(n+1) * R^(n-1) * (t₂ - t₁) ≤ 1`, then
`v(x_star, t_star)^(n+1) ≤ C(n, lam₀) * R^n * ∫⁻_{Γ⁺ ∩ {v > 0}} (f⁺)^(n+1)`. -/
theorem parabolic_abp_measure {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x₀ x_star : EuclideanSpace ℝ (Fin n)} {R t₁ t₂ t_star lam₀ B : ℝ}
    (hn : 0 < n) (hR : 0 < R) (ht : t₁ < t₂) (hlam : 0 < lam₀) (hB : 0 ≤ B)
    (hv : ∀ z ∈ closedBall x₀ R ×ˢ Icc t₁ t₂, ContDiffAt ℝ 2 (uncurry v) z)
    (hbot : ∀ x ∈ closedBall x₀ R, v x t₁ ≤ 0)
    (hlat : ∀ x ∈ sphere x₀ R, ∀ t ∈ Icc t₁ t₂, v x t ≤ 0)
    (hx_star : x_star ∈ ball x₀ R) (ht_star : t_star ∈ Ioc t₁ t₂)
    (hM_pos : 0 < v x_star t_star)
    (ha_symm : ∀ z ∈ parabolicUpperContactSet v x₀ R t₁ t₂ ∩ {z | 0 < v z.1 z.2},
      (a z.1 z.2).IsSymm)
    (ha_low : ∀ z ∈ parabolicUpperContactSet v x₀ R t₁ t₂ ∩ {z | 0 < v z.1 z.2},
      ∀ ξ : EuclideanSpace ℝ (Fin n),
        lam₀ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a z.1 z.2 i j * ξ i * ξ j)
    (hb_bd : ∀ z ∈ parabolicUpperContactSet v x₀ R t₁ t₂ ∩ {z | 0 < v z.1 z.2},
      ‖b z.1 z.2‖ ≤ B)
    (hpde : ∀ z ∈ parabolicUpperContactSet v x₀ R t₁ t₂ ∩ {z | 0 < v z.1 z.2},
      deriv (v z.1) z.2 -
        (∑ i, ∑ j, a z.1 z.2 i j * hessianMatrix (fun y ↦ v y z.2) z.1 i j) -
        ⟪b z.1 z.2, gradient (fun y ↦ v y z.2) z.1⟫ ≤ f z.1 z.2)
    (hdrift : (2 : ℝ) ^ n / (((n + 1 : ℕ) : ℝ) ^ (n + 1) * lam₀ ^ n) *
      B ^ (n + 1) * R ^ (n - 1) * (t₂ - t₁) ≤ 1) :
    ENNReal.ofReal (v x_star t_star ^ (n + 1)) ≤
      ENNReal.ofReal ((4 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n /
          ((volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal *
            ((n + 1 : ℕ) : ℝ) ^ (n + 1) * lam₀ ^ n) * R ^ n) *
        ∫⁻ z in parabolicUpperContactSet v x₀ R t₁ t₂ ∩ {z | 0 < v z.1 z.2},
          ENNReal.ofReal ((max (f z.1 z.2) 0) ^ (n + 1)) := by
  set M := v x_star t_star
  set Γ := parabolicUpperContactSet v x₀ R t₁ t₂
  set Γ₀ := Γ ∩ {z | 0 < v z.1 z.2}
  set E := Γ ∩ {z | 0 < v z.1 z.2 ∧ ‖gradient (fun y ↦ v y z.2) z.1‖ < M / (4 * R)}
  set Cyl := ball (0 : EuclideanSpace ℝ (Fin n)) (M / (4 * R)) ×ˢ Ioo (M / 4) (3 * M / 4)
  set ω := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  set C₁ : ℝ := (2 : ℝ) ^ n / (((n + 1 : ℕ) : ℝ) ^ (n + 1) * lam₀ ^ n)
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hC₁_pos : 0 < C₁ := by positivity
  have hΓ_meas : MeasurableSet Γ := measurableSet_parabolicUpperContactSet hv
  have hQ_sub : ball x₀ R ×ˢ Ioc t₁ t₂ ⊆ closedBall x₀ R ×ˢ Icc t₁ t₂ :=
    prod_mono ball_subset_closedBall Ioc_subset_Icc_self
  have hΓ_sub : Γ ⊆ ball x₀ R ×ˢ Ioc t₁ t₂ := fun _ hz ↦ ⟨hz.1, hz.2.1⟩
  -- Measurability of `E`.
  have hE_meas : MeasurableSet E := by
    set Q : Set (EuclideanSpace ℝ (Fin n) × ℝ) := ball x₀ R ×ˢ Ioc t₁ t₂
    have hcont_v : ContinuousOn (uncurry v) Q :=
      fun z hz ↦ (hv z (hQ_sub hz)).continuousAt.continuousWithinAt
    have hcont_g : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
        ‖gradient (fun y ↦ v y z.2) z.1‖) Q := fun z hz ↦
      ((differentiableAt_spatialGradient (hv z (hQ_sub hz))).continuousAt.norm).continuousWithinAt
    have hmeas_Q : MeasurableSet Q := isOpen_ball.measurableSet.prod measurableSet_Ioc
    have hm1 : MeasurableSet (Q ∩ {z | 0 < v z.1 z.2}) := by
      have hsub : MeasurableSet (Q.domRestrict (uncurry v) ⁻¹' Ioi 0) :=
        (continuousOn_iff_continuous_domRestrict.1 hcont_v).measurable isOpen_Ioi.measurableSet
      have himg := (MeasurableEmbedding.subtype_coe hmeas_Q).measurableSet_image.2 hsub
      convert himg using 1
      ext z
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨z, h1⟩, h2, rfl⟩, fun ⟨⟨_, h1⟩, h2, rfl⟩ ↦ ⟨h1, h2⟩⟩
    have hm2 : MeasurableSet (Q ∩ {z | ‖gradient (fun y ↦ v y z.2) z.1‖ < M / (4 * R)}) := by
      have hsub : MeasurableSet
          (Q.domRestrict
              (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ ‖gradient (fun y ↦ v y z.2) z.1‖) ⁻¹'
            Iio (M / (4 * R))) :=
        (continuousOn_iff_continuous_domRestrict.1 hcont_g).measurable isOpen_Iio.measurableSet
      have himg := (MeasurableEmbedding.subtype_coe hmeas_Q).measurableSet_image.2 hsub
      convert himg using 1
      ext z
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨z, h1⟩, h2, rfl⟩, fun ⟨⟨_, h1⟩, h2, rfl⟩ ↦ ⟨h1, h2⟩⟩
    have hE_eq : E = Γ ∩ (Q ∩ {z | 0 < v z.1 z.2}) ∩
        (Q ∩ {z | ‖gradient (fun y ↦ v y z.2) z.1‖ < M / (4 * R)}) := by
      ext z; simp only [E, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, hΓ_sub h1, h2⟩, hΓ_sub h1, h3⟩,
        fun ⟨⟨h1, _, h2⟩, _, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
    rw [hE_eq]
    exact (hΓ_meas.inter hm1).inter hm2
  -- Step 1: Volume of `Cyl` bounded by Jacobian integral over `E`.
  have hcyl_sub : Cyl ⊆ parabolicNormalMap v x₀ '' E :=
    cyl_subset_image_parabolicNormalMap hR hv hbot hlat hx_star ht_star
  have hfd_det : ∀ z ∈ E,
      HasFDerivAt (parabolicNormalMap v x₀) (fderiv ℝ (parabolicNormalMap v x₀) z) z ∧
      (fderiv ℝ (parabolicNormalMap v x₀) z).det =
        (hessianOperator (fun y ↦ v y z.2) z.1).det * deriv (v z.1) z.2 := by
    intro z hz
    obtain ⟨L, hL, hdet⟩ := hasFDerivAt_and_det_parabolicNormalMap (hv z (hQ_sub (hΓ_sub hz.1)))
    rw [hL.fderiv]
    exact ⟨hL, hdet⟩
  have hvol_le : volume Cyl ≤
      ∫⁻ z in E, ENNReal.ofReal |(fderiv ℝ (parabolicNormalMap v x₀) z).det| := by
    refine (measure_mono hcyl_sub).trans ?_
    rw [Measure.volume_eq_prod]
    exact addHaar_image_le_lintegral_abs_det_fderiv (volume.prod volume) hE_meas
      fun z hz ↦ (hfd_det z hz).1.hasFDerivWithinAt
  -- Step 2: Pointwise Jacobian bound on `E`.
  have hpt : ∀ z ∈ E, ENNReal.ofReal |(fderiv ℝ (parabolicNormalMap v x₀) z).det| ≤
      ENNReal.ofReal (C₁ * (max (f z.1 z.2) 0) ^ (n + 1)) +
      ENNReal.ofReal (C₁ * (B * (M / (4 * R))) ^ (n + 1)) := by
    intro z hz
    have hzΓ₀ : z ∈ Γ₀ := ⟨hz.1, hz.2.1⟩
    have hvz : ContDiffAt ℝ 2 (uncurry v) z := hv z (hQ_sub (hΓ_sub hz.1))
    have hsp_cd : ContDiffOn ℝ 2 (fun y ↦ v y z.2) (ball x₀ R) := fun y hy ↦
      ((hv (y, z.2) ⟨ball_subset_closedBall hy, hz.1.2.1.1.le, hz.1.2.1.2⟩).comp y
        (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt
    have htm_diff : DifferentiableAt ℝ (v z.1) z.2 :=
      (hvz.comp z.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have hdt_nn : 0 ≤ deriv (v z.1) z.2 :=
      deriv_time_nonneg_of_mem_parabolicUpperContactSet hz.1 htm_diff
    obtain ⟨hPD, hdetA_ge⟩ := posDef_of_uniform_lower hlam (ha_symm z hzΓ₀) (ha_low z hzΓ₀)
    have hsp_mem : z.1 ∈ upperContactSet (fun y ↦ v y z.2) (ball x₀ R) :=
      mem_spatial_upperContactSet_of_mem_parabolicUpperContactSet hz.1
    have hdet_hess := abs_det_hessianOperator_mul_det_le_of_mem_upperContactSet
      isOpen_ball hsp_cd hsp_mem hPD.posSemidef
    have htr_nn : 0 ≤ -∑ i, ∑ j, a z.1 z.2 i j * hessianMatrix (fun y ↦ v y z.2) z.1 i j := by
      have hquadA : ∀ ξ : EuclideanSpace ℝ (Fin n), 0 ≤ (a z.1 z.2).toQuadraticForm' ξ := fun ξ ↦ by
        rw [Matrix.toQuadraticForm'_apply]
        have h := ha_low z hzΓ₀ ξ
        have hsum_eq : ∑ i, ∑ j, a z.1 z.2 i j * ξ i * ξ j = ξ.ofLp ⬝ᵥ (a z.1 z.2 *ᵥ ξ.ofLp) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [← hsum_eq]
        exact (mul_nonneg hlam.le (sq_nonneg _)).trans h
      have hnp := sum_mul_fderiv_fderiv_nonpos_of_mem_upperContactSet
        isOpen_ball hsp_cd hsp_mem hquadA
      simp_rw [hessianMatrix_apply]
      linarith
    have hdet_hess' : |(hessianOperator (fun y ↦ v y z.2) z.1).det| * (a z.1 z.2).det ≤
        ((-∑ i, ∑ j, a z.1 z.2 i j * hessianMatrix (fun y ↦ v y z.2) z.1 i j) / n) ^ n := by
      simpa only [Fintype.card_fin, hessianMatrix_apply] using hdet_hess
    have ham := am_gm_parabolic_det hn hdt_nn htr_nn
    have hX_Y_le : deriv (v z.1) z.2 +
        (-∑ i, ∑ j, a z.1 z.2 i j * hessianMatrix (fun y ↦ v y z.2) z.1 i j) ≤
        max (f z.1 z.2) 0 + B * (M / (4 * R)) := by
      have hp := hpde z hzΓ₀
      have hb_inner : ⟪b z.1 z.2, gradient (fun y ↦ v y z.2) z.1⟫ ≤ B * (M / (4 * R)) := by
        have h1 := real_inner_le_norm (b z.1 z.2) (gradient (fun y ↦ v y z.2) z.1)
        have h2 := hb_bd z hzΓ₀
        have h3 := hz.2.2.le
        exact h1.trans (mul_le_mul h2 h3 (norm_nonneg _) hB)
      linarith [le_max_left (f z.1 z.2) 0]
    have hdet_prod : |(fderiv ℝ (parabolicNormalMap v x₀) z).det| * (a z.1 z.2).det ≤
        ((max (f z.1 z.2) 0 + B * (M / (4 * R))) / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) := by
      rw [(hfd_det z hz).2, abs_mul, abs_of_nonneg hdt_nn]
      calc |(hessianOperator (fun y ↦ v y z.2) z.1).det| * deriv (v z.1) z.2 * (a z.1 z.2).det
          = deriv (v z.1) z.2 * (|(hessianOperator (fun y ↦ v y z.2) z.1).det| *
              (a z.1 z.2).det) := by ring
        _ ≤ deriv (v z.1) z.2 *
            ((-∑ i, ∑ j, a z.1 z.2 i j * hessianMatrix (fun y ↦ v y z.2) z.1 i j) / n) ^ n :=
          mul_le_mul_of_nonneg_left hdet_hess' hdt_nn
        _ ≤ ((deriv (v z.1) z.2 + (-∑ i, ∑ j, a z.1 z.2 i j *
              hessianMatrix (fun y ↦ v y z.2) z.1 i j)) / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) := ham
        _ ≤ ((max (f z.1 z.2) 0 + B * (M / (4 * R))) / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) := by
          exact pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_right hX_Y_le (by positivity)) _
    have hdet_bound : |(fderiv ℝ (parabolicNormalMap v x₀) z).det| ≤
        C₁ * (max (f z.1 z.2) 0) ^ (n + 1) + C₁ * (B * (M / (4 * R))) ^ (n + 1) := by
      have hlam_pow_pos : 0 < lam₀ ^ n := pow_pos hlam n
      have hdiv := (le_div_iff₀ hlam_pow_pos).2
        ((mul_le_mul_of_nonneg_left hdetA_ge (abs_nonneg _)).trans hdet_prod)
      have hadd := add_pow_le_two_pow_mul (le_max_right (f z.1 z.2) 0)
        (by positivity : 0 ≤ B * (M / (4 * R))) n
      calc |(fderiv ℝ (parabolicNormalMap v x₀) z).det|
          ≤ ((max (f z.1 z.2) 0 + B * (M / (4 * R))) / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) / lam₀ ^ n :=
            hdiv
        _ = (max (f z.1 z.2) 0 + B * (M / (4 * R))) ^ (n + 1) /
              (((n + 1 : ℕ) : ℝ) ^ (n + 1) * lam₀ ^ n) := by rw [div_pow, div_div]
        _ ≤ ((2 : ℝ) ^ n * ((max (f z.1 z.2) 0) ^ (n + 1) + (B * (M / (4 * R))) ^ (n + 1))) /
              (((n + 1 : ℕ) : ℝ) ^ (n + 1) * lam₀ ^ n) :=
            div_le_div_of_nonneg_right hadd (by positivity)
        _ = C₁ * (max (f z.1 z.2) 0) ^ (n + 1) + C₁ * (B * (M / (4 * R))) ^ (n + 1) := by
            simp only [C₁]; ring
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal hdet_bound
  -- Step 3: Integrate the pointwise bound over `E` and absorb the small drift term.
  have hball_ne_top : volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ∞ :=
    measure_ball_lt_top.ne
  have hvol_Cyl : volume Cyl = ENNReal.ofReal (ω * M ^ (n + 1) / (2 * (4 : ℝ) ^ n * R ^ n)) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod,
      Measure.addHaar_ball_of_pos _ _ (by positivity : 0 < M / (4 * R)),
      finrank_euclideanSpace, Fintype.card_fin, Real.volume_Ioo,
      ← ENNReal.ofReal_toReal hball_ne_top,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [div_pow, mul_pow, pow_succ]
    field_simp
    ring
  have hvol_E : volume E ≤ ENNReal.ofReal (ω * R ^ n * (t₂ - t₁)) := by
    have hE_Q : E ⊆ ball x₀ R ×ˢ Ioc t₁ t₂ := fun z hz ↦ hΓ_sub hz.1
    refine (measure_mono hE_Q).trans ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.addHaar_ball_of_pos _ _ hR,
      finrank_euclideanSpace, Fintype.card_fin, Real.volume_Ioc,
      ← ENNReal.ofReal_toReal hball_ne_top,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact le_of_eq (by congr 1; simp only [ω]; ring)
  have hint_le : volume Cyl ≤
      ENNReal.ofReal C₁ * (∫⁻ z in Γ₀, ENNReal.ofReal ((max (f z.1 z.2) 0) ^ (n + 1))) +
      ENNReal.ofReal (C₁ * (B * (M / (4 * R))) ^ (n + 1) * (ω * R ^ n * (t₂ - t₁))) := by
    calc volume Cyl
        ≤ ∫⁻ z in E, ENNReal.ofReal |(fderiv ℝ (parabolicNormalMap v x₀) z).det| := hvol_le
      _ ≤ ∫⁻ z in E, (ENNReal.ofReal (C₁ * (max (f z.1 z.2) 0) ^ (n + 1)) +
            ENNReal.ofReal (C₁ * (B * (M / (4 * R))) ^ (n + 1))) :=
          setLIntegral_mono' hE_meas hpt
      _ = (∫⁻ z in E, ENNReal.ofReal (C₁ * (max (f z.1 z.2) 0) ^ (n + 1))) +
            (∫⁻ _ in E, ENNReal.ofReal (C₁ * (B * (M / (4 * R))) ^ (n + 1))) :=
          lintegral_add_right _ measurable_const
      _ ≤ (∫⁻ z in Γ₀, ENNReal.ofReal (C₁ * (max (f z.1 z.2) 0) ^ (n + 1))) +
            ENNReal.ofReal (C₁ * (B * (M / (4 * R))) ^ (n + 1)) * volume E := by
          rw [setLIntegral_const]
          exact add_le_add (lintegral_mono_set fun _ hz ↦ ⟨hz.1, hz.2.1⟩) le_rfl
      _ ≤ ENNReal.ofReal C₁ * (∫⁻ z in Γ₀, ENNReal.ofReal ((max (f z.1 z.2) 0) ^ (n + 1))) +
            ENNReal.ofReal (C₁ * (B * (M / (4 * R))) ^ (n + 1) * (ω * R ^ n * (t₂ - t₁))) := by
          have hpull : (∫⁻ z in Γ₀, ENNReal.ofReal (C₁ * (max (f z.1 z.2) 0) ^ (n + 1))) =
              ENNReal.ofReal C₁ * (∫⁻ z in Γ₀, ENNReal.ofReal ((max (f z.1 z.2) 0) ^ (n + 1))) := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact lintegral_congr fun _ ↦ ENNReal.ofReal_mul hC₁_pos.le
          rw [hpull]
          refine add_le_add le_rfl ?_
          calc ENNReal.ofReal (C₁ * (B * (M / (4 * R))) ^ (n + 1)) * volume E
              ≤ ENNReal.ofReal (C₁ * (B * (M / (4 * R))) ^ (n + 1)) *
                  ENNReal.ofReal (ω * R ^ n * (t₂ - t₁)) :=
                mul_le_mul' le_rfl hvol_E
            _ = ENNReal.ofReal (C₁ * (B * (M / (4 * R))) ^ (n + 1) * (ω * R ^ n * (t₂ - t₁))) :=
                (ENNReal.ofReal_mul (by positivity)).symm
  -- Drift absorption: second RHS term ≤ (1/2) * LHS.
  have hdrift_half : C₁ * (B * (M / (4 * R))) ^ (n + 1) * (ω * R ^ n * (t₂ - t₁)) ≤
      (1 / 2) * (ω * M ^ (n + 1) / (2 * (4 : ℝ) ^ n * R ^ n)) := by
    have hRn : R ^ (n - 1) * R = R ^ n := by
      conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    have hrew : C₁ * (B * (M / (4 * R))) ^ (n + 1) * (ω * R ^ n * (t₂ - t₁)) =
        (C₁ * B ^ (n + 1) * R ^ (n - 1) * (t₂ - t₁)) *
          ((1 / 2) * (ω * M ^ (n + 1) / (2 * (4 : ℝ) ^ n * R ^ n))) := by
      rw [mul_pow, div_pow, mul_pow, pow_succ (4 : ℝ) n, pow_succ R n]
      have hRne : R ≠ 0 := hR.ne'
      have hRne_n : R ^ n ≠ 0 := pow_ne_zero n hRne
      field_simp
      rw [← hRn]
      ring
    rw [hrew]
    exact mul_le_of_le_one_left (by positivity) hdrift
  -- Subtract the absorbed half from both sides in `ℝ≥0∞`.
  have hhalf_le : ENNReal.ofReal ((1 / 2) * (ω * M ^ (n + 1) / (2 * (4 : ℝ) ^ n * R ^ n))) ≤
      ENNReal.ofReal C₁ * (∫⁻ z in Γ₀, ENNReal.ofReal ((max (f z.1 z.2) 0) ^ (n + 1))) := by
    set L := ω * M ^ (n + 1) / (2 * (4 : ℝ) ^ n * R ^ n)
    set D := C₁ * (B * (M / (4 * R))) ^ (n + 1) * (ω * R ^ n * (t₂ - t₁))
    set I := ENNReal.ofReal C₁ * (∫⁻ z in Γ₀, ENNReal.ofReal ((max (f z.1 z.2) 0) ^ (n + 1)))
    rw [hvol_Cyl] at hint_le
    have hL_split : ENNReal.ofReal L =
        ENNReal.ofReal ((1 / 2) * L) + ENNReal.ofReal ((1 / 2) * L) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    have hstep : ENNReal.ofReal ((1 / 2) * L) + ENNReal.ofReal ((1 / 2) * L) ≤
        I + ENNReal.ofReal ((1 / 2) * L) := by
      calc ENNReal.ofReal ((1 / 2) * L) + ENNReal.ofReal ((1 / 2) * L)
          = ENNReal.ofReal L := hL_split.symm
        _ ≤ I + ENNReal.ofReal D := hint_le
        _ ≤ I + ENNReal.ofReal ((1 / 2) * L) :=
            add_le_add le_rfl (ENNReal.ofReal_le_ofReal hdrift_half)
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 hstep
  -- Multiply both sides by `4^(n+1) * R^n / ω`.
  set K : ℝ := (4 : ℝ) ^ (n + 1) * R ^ n / ω
  have hK_nn : 0 ≤ K := by positivity
  have hmul : ENNReal.ofReal K *
      ENNReal.ofReal ((1 / 2) * (ω * M ^ (n + 1) / (2 * (4 : ℝ) ^ n * R ^ n))) ≤
      ENNReal.ofReal K *
        (ENNReal.ofReal C₁ * (∫⁻ z in Γ₀, ENNReal.ofReal ((max (f z.1 z.2) 0) ^ (n + 1)))) :=
    mul_le_mul' le_rfl hhalf_le
  have hlhs_eq : ENNReal.ofReal K *
      ENNReal.ofReal ((1 / 2) * (ω * M ^ (n + 1) / (2 * (4 : ℝ) ^ n * R ^ n))) =
      ENNReal.ofReal (M ^ (n + 1)) := by
    rw [← ENNReal.ofReal_mul hK_nn]
    congr 1
    simp only [K, pow_succ]
    field_simp [hω_pos.ne', hR.ne']
    ring
  have hrhs_eq : ENNReal.ofReal K * ENNReal.ofReal C₁ =
      ENNReal.ofReal ((4 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n /
        (ω * ((n + 1 : ℕ) : ℝ) ^ (n + 1) * lam₀ ^ n) * R ^ n) := by
    rw [← ENNReal.ofReal_mul hK_nn]
    congr 1
    simp only [K, C₁]
    field_simp [hω_pos.ne', hlam.ne']
  rw [hlhs_eq, ← mul_assoc, hrhs_eq] at hmul
  exact hmul

/-! ### Non-vacuity witnesses -/

/-- Positive non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: for the zero function on
`ball 0 1 × (0, 1]`, the interior point `(0, 1)` lies in `parabolicUpperContactSet`. -/
theorem zero_mem_parabolicUpperContactSet_fin2 :
    ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) ∈
      parabolicUpperContactSet (fun (_ : EuclideanSpace ℝ (Fin 2)) (_ : ℝ) ↦ (0 : ℝ))
        0 1 0 1 := by
  refine mem_parabolicUpperContactSet.2 ⟨mem_ball_self zero_lt_one, ⟨zero_lt_one, le_rfl⟩,
    0, fun _ _ _ _ ↦ ?_⟩
  simp

/-- Negative non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: for the strictly convex function
`(x, t) ↦ ‖x‖ ^ 2` on `ball 0 1 × (0, 1]`, the interior point `(0, 1)` does not lie in
`parabolicUpperContactSet`. -/
theorem zero_notMem_parabolicUpperContactSet_norm_sq_fin2 :
    ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) ∉
      parabolicUpperContactSet (fun (x : EuclideanSpace ℝ (Fin 2)) (_ : ℝ) ↦ ‖x‖ ^ 2)
        0 1 0 1 := by
  intro hmem
  rcases (mem_parabolicUpperContactSet.1 hmem).2.2 with ⟨p, hp⟩
  set e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 2 : ℝ)
  have he_norm : ‖e‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [e, EuclideanSpace.single]
  have hpos_mem : e ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_closedBall_zero_iff, he_norm]
    norm_num
  have hneg_mem : -e ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_closedBall_zero_iff, norm_neg, he_norm]
    norm_num
  have h1 := hp e hpos_mem 1 ⟨zero_le_one, le_rfl⟩
  have h2 := hp (-e) hneg_mem 1 ⟨zero_le_one, le_rfl⟩
  simp only [norm_zero, zero_pow two_ne_zero, zero_add, sub_zero, norm_neg, he_norm,
    inner_neg_right] at h1 h2
  linarith

end TauCeti.PDE
end
