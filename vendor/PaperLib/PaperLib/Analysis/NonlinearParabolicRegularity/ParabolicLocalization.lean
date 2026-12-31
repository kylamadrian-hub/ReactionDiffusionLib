-- Modified for ReactionDiffusionLib (2026-12-31): the constants `timeCutoff*` of this module are
-- renamed `timeCutoffNP*` (see vendor/PaperLib/README.md, Local modifications).
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicCutoffs
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import TauCeti.Analysis.PDE.Parabolic.Holder.Trace
public import TauCeti.Analysis.PDE.Parabolic.Holder.Two

import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicInterpolation
import PaperLib.Analysis.NonlinearParabolicRegularity.QuasilinearBarrier
import TauCeti.Analysis.PDE.Parabolic.Holder.Smooth

/-!
# Parabolic Cutoff Localization and Commutator Algebra Helpers

Reusable localization and interpolation infrastructure shared by both interior and boundary linear
parabolic Schauder estimates:

1. `exists_localizeInteriorToSlab` and derivative/support formulas
   (`localizeInterior_derivs_of_ball`, `localizeInterior_eq_zero_of_out`,
   `localizeInterior_derivs_eq_u`).
2. `cutoff_holder_bounds`: parabolic `α`-Hölder bounds for `spatialCutoff`, `timeCutoffNP`, and
   their derivatives up to order two.
3. `interp_cylinder_step`: single-step interpolation on `(closedBall 0 r_b ∩ K) × [-r_b², 0]` inside
   `(closedBall 0 R ∩ K) × [-R², 0]` for any convex cone `K` (balls or half-balls).
4. `commutator_algebra_collapse`: collapses the commutator sup and `α`-Hölder bounds into
   `C_ε * ε * φ_R + C_rem * (M₀ + M_f + H_f) / (ε² δ^{2+α})`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Set Metric Function Filter Topology TauCeti ParabolicSpaceTime
open scoped NNReal ContDiff RealInnerProductSpace

section LocalizationHelpers

variable {n : ℕ}

private local instance : NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := inferInstance
private local instance : NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := inferInstance
private local instance :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  inferInstance
private local instance :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  inferInstance

/-- Parabolic metric distance on a closed slab equals `parabolicDist`. -/
lemma dist_slab_eq_parabolicDist {a b : ℝ}
    (p q : slab (E := EuclideanSpace ℝ (Fin n)) a b) :
    dist p q = parabolicDist (p.1.space, p.1.time) (q.1.space, q.1.time) := by
  rw [Subtype.dist_eq, ParabolicSpaceTime.dist_eq, parabolicDist_def, dist_eq_norm]

/-- Expands `A.toQuadraticForm' ξ` as the double sum `∑ i, ∑ j, A i j * ξ i * ξ j`. -/
lemma toQuadraticForm'_eq_doubleSum (A : Matrix (Fin n) (Fin n) ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    A.toQuadraticForm' ξ = ∑ i, ∑ j, A i j * ξ i * ξ j := by
  simp only [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Extracts the pointwise `α`-Hölder difference bound from a `HolderSpace` element. -/
lemma holderSpace_norm_sub_le {α : ℝ≥0} {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : HolderSpace α X Y) (p q : X) :
    ‖f p - f q‖ ≤ ‖f‖ * dist p q ^ (α : ℝ) := by
  have h := f.holderWith_nnnorm p q
  rw [edist_dist, edist_dist, dist_eq_norm] at h
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg α),
    ← ENNReal.ofReal_mul (norm_nonneg f)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

/-! ### Section 1: Smooth interior localization to `ParabolicC2HolderSpace` -/

/-- Smoothly localizes a `C³` function `u` on `ball 0 1 × [-1, 0]` via `parabolicCutoff r R`
(`0 < r < R < 1`) into a global element `w` of `ParabolicC2HolderSpace` on `ℝⁿ × [-1, 0]` with
vanishing initial trace at `t = -1`. -/
theorem exists_localizeInteriorToSlab {α : ℝ≥0} (hα1 : α ≤ 1) {r R : ℝ}
    (hr : 0 < r) (hlt : r < R) (hR : R < 1)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_cd : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc (-1 : ℝ) 0,
      ContDiffAt ℝ 3 (uncurry u) z) :
    ∃ w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ (by norm_num : (-1 : ℝ) < 0),
      (∀ p, w p = if ‖p.1.space‖ < R
        then parabolicCutoff r R p.1.space p.1.time * u p.1.space p.1.time else 0) ∧
      w.spatialTrace ⟨-1, left_mem_Icc.2 (by norm_num)⟩ = 0 := by
  let ρ : ℝ := (r + R) / 2
  have hρ_lt_R : ρ < R := by dsimp only [ρ]; linarith
  have hρ_lt_1 : ρ < 1 := hρ_lt_R.trans hR
  let W : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun z ↦
    if ‖z.1‖ < R then parabolicCutoff r R z.1 z.2 * u z.1 z.2 else 0
  have hW_zero_out : ∀ z : EuclideanSpace ℝ (Fin n) × ℝ, ρ < ‖z.1‖ →
      W =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := fun z hz ↦ by
    have hopen : IsOpen ({q : EuclideanSpace ℝ (Fin n) × ℝ | ρ < ‖q.1‖}) :=
      isOpen_lt continuous_const (continuous_norm.comp continuous_fst)
    exact Filter.eventually_of_mem (hopen.mem_nhds hz) fun q hq ↦ by
      dsimp only [W]
      split_ifs
      · rw [parabolicCutoff_eq_zero_of_space hr hlt q.2 (le_of_lt hq), zero_mul]
      · rfl
  let U : Set (EuclideanSpace ℝ (Fin n) × ℝ) := {z | ContDiffAt ℝ 3 W z}
  have hU_open : IsOpen U := isOpen_iff_mem_nhds.mpr fun z hz ↦ hz.eventually (by decide)
  let K_c : Set (EuclideanSpace ℝ (Fin n) × ℝ) := closedBall 0 R ×ˢ Icc (-1 : ℝ) 0
  have hKc : IsCompact K_c := (isCompact_closedBall _ _).prod isCompact_Icc
  have hKc_sub : K_c ⊆ U := fun z hz ↦ by
    change ContDiffAt ℝ 3 W z
    by_cases hx : ‖z.1‖ < R
    · have hmem1 : z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc (-1 : ℝ) 0 :=
        ⟨by simpa [mem_ball, dist_zero_right] using hx.trans hR, hz.2⟩
      have hopen : IsOpen ({q : EuclideanSpace ℝ (Fin n) × ℝ | ‖q.1‖ < R}) :=
        isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
      have hev : W =ᶠ[𝓝 z] fun q ↦ parabolicCutoff r R q.1 q.2 * u q.1 q.2 :=
        Filter.eventually_of_mem (hopen.mem_nhds hx) fun q hq ↦ by
          change ‖q.1‖ < R at hq
          dsimp only [W]; simp only [hq, ↓reduceIte]
      have hcd : ContDiffAt ℝ 3 (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
          parabolicCutoff r R q.1 q.2 * u q.1 q.2) z :=
        (((contDiff_parabolicCutoff r R).of_le (by simp : (3 : WithTop ℕ∞) ≤ ∞)).contDiffAt).mul
          (hu_cd z hmem1)
      exact hcd.congr_of_eventuallyEq hev
    · exact contDiffAt_const.congr_of_eventuallyEq
        (hW_zero_out z (hρ_lt_R.trans_le (le_of_not_gt hx)))
  obtain ⟨δ_t, hδ_t, hthick⟩ := hKc.exists_thickening_subset_open hU_open hKc_sub
  let η_t : ℝ → ℝ := fun t ↦
    Real.smoothTransition ((t + 1 + δ_t / 2) / (δ_t / 2)) *
      Real.smoothTransition ((δ_t / 2 - t) / (δ_t / 2))
  have hη_cd : ContDiff ℝ 3 η_t := by
    have hT : ContDiff ℝ 3 Real.smoothTransition := Real.smoothTransition.contDiff
    have h1 : ContDiff ℝ 3 (fun t : ℝ ↦ (t + 1 + δ_t / 2) / (δ_t / 2)) :=
      ((contDiff_id.add contDiff_const).add contDiff_const).div_const _
    have h2 : ContDiff ℝ 3 (fun t : ℝ ↦ (δ_t / 2 - t) / (δ_t / 2)) :=
      (contDiff_const.sub contDiff_id).div_const _
    exact (hT.comp h1).mul (hT.comp h2)
  have hη_one : ∀ t ∈ Icc (-1 : ℝ) 0, η_t t = 1 := fun t ht ↦ by
    dsimp only [η_t]
    have h1 : 1 ≤ (t + 1 + δ_t / 2) / (δ_t / 2) := by
      rw [one_le_div (by positivity)]; linarith [ht.1]
    have h2 : 1 ≤ (δ_t / 2 - t) / (δ_t / 2) := by
      rw [one_le_div (by positivity)]; linarith [ht.2]
    rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, mul_one]
  have hη_zero : ∀ t, t ≤ -1 - δ_t / 2 ∨ δ_t / 2 ≤ t → η_t t = 0 := fun t ht ↦ by
    dsimp only [η_t]
    rcases ht with hle | hge
    · have h1 : (t + 1 + δ_t / 2) / (δ_t / 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      rw [Real.smoothTransition.zero_of_nonpos h1, zero_mul]
    · have h2 : (δ_t / 2 - t) / (δ_t / 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      rw [Real.smoothTransition.zero_of_nonpos h2, mul_zero]
  let W_glob : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun z ↦
    if -1 - δ_t < z.2 ∧ z.2 < δ_t then η_t z.2 * W z else 0
  have hW_glob_cd : ContDiff ℝ 3 W_glob := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases ht : -1 - δ_t < z.2 ∧ z.2 < δ_t
    · have hW_at : ContDiffAt ℝ 3 W z := by
        by_cases hx : ‖z.1‖ ≤ R
        · apply hthick
          rw [Metric.mem_thickening_iff]
          let tc : ℝ := max (-1) (min z.2 0)
          refine ⟨(z.1, tc), ⟨mem_closedBall_zero_iff.mpr hx, le_max_left _ _,
            max_le (by norm_num) (min_le_right _ _)⟩, ?_⟩
          rw [Prod.dist_eq, dist_self, max_lt_iff]
          refine ⟨hδ_t, ?_⟩
          rw [Real.dist_eq]
          rcases le_total z.2 0 with h0 | h0
          · rcases le_total (-1) z.2 with h1 | h1
            · rw [show tc = z.2 by dsimp only [tc]; rw [min_eq_left h0, max_eq_right h1],
                sub_self, abs_zero]
              exact hδ_t
            · rw [show tc = -1 by dsimp only [tc]; rw [min_eq_left h0, max_eq_left h1],
                abs_of_nonpos (by linarith)]
              linarith [ht.1]
          · rw [show tc = 0 by dsimp only [tc]; rw [min_eq_right h0, max_eq_right (by norm_num)],
              sub_zero, abs_of_nonneg h0]
            exact ht.2
        · exact contDiffAt_const.congr_of_eventuallyEq
            (hW_zero_out z (hρ_lt_R.trans (lt_of_not_ge hx)))
      have hopen : IsOpen ({q : EuclideanSpace ℝ (Fin n) × ℝ | -1 - δ_t < q.2 ∧ q.2 < δ_t}) :=
        (isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt continuous_snd continuous_const)
      have hev : W_glob =ᶠ[𝓝 z] fun q ↦ η_t q.2 * W q :=
        Filter.eventually_of_mem (hopen.mem_nhds ht) fun q hq ↦ by
          change -1 - δ_t < q.2 ∧ q.2 < δ_t at hq
          dsimp only [W_glob]; simp only [hq, and_self, ↓reduceIte]
      exact ((hη_cd.comp contDiff_snd).contDiffAt.mul hW_at).congr_of_eventuallyEq hev
    · have hout : z.2 < -1 - δ_t / 2 ∨ δ_t / 2 < z.2 := by
        rcases not_and_or.mp ht with h1 | h2
        · exact Or.inl (by linarith [le_of_not_gt h1])
        · exact Or.inr (by linarith [le_of_not_gt h2])
      have hopen : IsOpen ({q : EuclideanSpace ℝ (Fin n) × ℝ |
          q.2 < -1 - δ_t / 2 ∨ δ_t / 2 < q.2}) :=
        (isOpen_lt continuous_snd continuous_const).union
          (isOpen_lt continuous_const continuous_snd)
      have hev : W_glob =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (hopen.mem_nhds hout) fun q hq ↦ by
          dsimp only [W_glob]
          split_ifs
          · rw [hη_zero q.2 (hq.imp le_of_lt le_of_lt), zero_mul]
          · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hW_glob_supp : HasCompactSupport W_glob := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).prod
        (isCompact_Icc (a := -1 - δ_t) (b := δ_t))) fun z hz ↦ ?_
    rw [mem_support] at hz
    dsimp only [W_glob] at hz
    by_cases ht : -1 - δ_t < z.2 ∧ z.2 < δ_t
    · simp only [ht, and_self, ↓reduceIte] at hz
      have hWz : W z ≠ 0 := right_ne_zero_of_mul hz
      dsimp only [W] at hWz
      by_cases hx : ‖z.1‖ < R
      · exact ⟨mem_closedBall_zero_iff.mpr hx.le, ⟨ht.1.le, ht.2.le⟩⟩
      · simp only [hx, ↓reduceIte] at hWz
        exact absurd rfl hWz
    · simp only [ht, ↓reduceIte] at hz
      exact absurd rfl hz
  obtain ⟨_, _, hcomp⟩ :=
    ParabolicC2HolderSpace.exists_norm_le_comp_coords (E := EuclideanSpace ℝ (Fin n)) (F := ℝ)
      hα1 hW_glob_cd hW_glob_supp
  obtain ⟨w, hw_eq, _⟩ := hcomp (0, 0) (-1) 0 (by norm_num : (-1 : ℝ) < 0)
  have hw_formula : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0,
      w p = if ‖p.1.space‖ < R
        then parabolicCutoff r R p.1.space p.1.time * u p.1.space p.1.time else 0 := fun p ↦ by
    have hp := hw_eq p
    simp only [sub_zero] at hp
    rw [hp]
    have ht_mem : p.1.time ∈ Icc (-1 : ℝ) 0 := mem_slab.mp p.2
    have ht_ioo : -1 - δ_t < p.1.time ∧ p.1.time < δ_t :=
      ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
    dsimp only [W_glob]
    simp only [ht_ioo, and_self, ↓reduceIte]
    rw [hη_one p.1.time ht_mem, one_mul]
  refine ⟨w, hw_formula, ?_⟩
  apply CkHolderSpace.ext
  intro x
  rw [ParabolicC2HolderSpace.spatialTrace_apply, CkHolderSpace.coe_zero, Pi.zero_apply, hw_formula]
  simp only [space_slabMk, time_slabMk]
  split_ifs
  · have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith
    have htime : (-1 : ℝ) ≤ -ρ ^ 2 := by nlinarith [hρ_pos, hρ_lt_1]
    rw [parabolicCutoff_eq_zero_of_time hr hlt x htime, zero_mul]
  · rfl

/-- Exact product-rule formulas for the spatial gradient, Hessian, and time derivative of the
localized function `w` at any slab point with `‖p.1.space‖ < R`. -/
lemma localizeInterior_derivs_of_ball {α : ℝ≥0} {r R : ℝ}
    (hR : R < 1) {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_cd : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc (-1 : ℝ) 0,
      ContDiffAt ℝ 3 (uncurry u) z)
    {w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ (by norm_num : (-1 : ℝ) < 0)}
    (hw : ∀ p, w p = if ‖p.1.space‖ < R
      then parabolicCutoff r R p.1.space p.1.time * u p.1.space p.1.time else 0)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0)
    (hxR : ‖p.1.space‖ < R) :
    (∀ v, ParabolicC2HolderSpace.spatialFDerivL w p v =
      timeCutoffNP r R p.1.time *
        (fderiv ℝ (spatialCutoff r R) p.1.space v * u p.1.space p.1.time +
          spatialCutoff r R p.1.space * fderiv ℝ (fun y ↦ u y p.1.time) p.1.space v)) ∧
    (∀ v₁ v₂, ParabolicC2HolderSpace.spatialSecondFDerivL w p v₁ v₂ =
      timeCutoffNP r R p.1.time *
        (fderiv ℝ (fderiv ℝ (spatialCutoff r R)) p.1.space v₁ v₂ * u p.1.space p.1.time +
          fderiv ℝ (spatialCutoff r R) p.1.space v₂ *
            fderiv ℝ (fun y ↦ u y p.1.time) p.1.space v₁ +
          fderiv ℝ (spatialCutoff r R) p.1.space v₁ *
            fderiv ℝ (fun y ↦ u y p.1.time) p.1.space v₂ +
          spatialCutoff r R p.1.space *
            fderiv ℝ (fderiv ℝ (fun y ↦ u y p.1.time)) p.1.space v₁ v₂)) ∧
    ParabolicC2HolderSpace.timeDerivL w p =
      spatialCutoff r R p.1.space * deriv (timeCutoffNP r R) p.1.time * u p.1.space p.1.time +
        spatialCutoff r R p.1.space * timeCutoffNP r R p.1.time * deriv (u p.1.space) p.1.time := by
  let x := p.1.space
  let t := p.1.time
  have ht_mem : t ∈ Icc (-1 : ℝ) 0 := mem_slab.mp p.2
  have hx_ball1 : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_ball_zero_iff]; exact hxR.trans hR
  have hp_eq : slabMk x (slabTime p) = p := slabMk_space_slabTime p
  have hu_sp_cd : ContDiffAt ℝ 3 (fun y ↦ u y t) x :=
    contDiffAt_space_of_uncurry (hu_cd (x, t) ⟨hx_ball1, ht_mem⟩)
  have hu_tm_cd : ContDiffAt ℝ 3 (u x) t :=
    contDiffAt_time_of_uncurry (hu_cd (x, t) ⟨hx_ball1, ht_mem⟩)
  have hφ_cd : ContDiff ℝ 3 (spatialCutoff (n := n) r R) :=
    (contDiff_spatialCutoff r R).of_le (by simp)
  have hψ_cd : ContDiff ℝ 3 (timeCutoffNP r R) := (contDiff_timeCutoffNP r R).of_le (by simp)
  have hfd1_prod : ∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ < R →
      fderiv ℝ (fun z ↦ w (slabMk z (slabTime p))) y =
      timeCutoffNP r R t • (u y t • fderiv ℝ (spatialCutoff r R) y +
        spatialCutoff r R y • fderiv ℝ (fun z ↦ u z t) y) := fun y hy ↦ by
    have hy_cd : ContDiffAt ℝ 3 (fun z ↦ u z t) y :=
      contDiffAt_space_of_uncurry
        (hu_cd (y, t) ⟨by rw [mem_ball_zero_iff]; exact hy.trans hR, ht_mem⟩)
    have hopen : IsOpen ({z : EuclideanSpace ℝ (Fin n) | ‖z‖ < R}) :=
      isOpen_lt continuous_norm continuous_const
    have hev_y : (fun z ↦ w (slabMk z (slabTime p))) =ᶠ[𝓝 y]
        fun z ↦ timeCutoffNP r R t * (spatialCutoff r R z * u z t) :=
      Filter.eventually_of_mem (hopen.mem_nhds hy) fun z hz ↦ by
        change ‖z‖ < R at hz
        dsimp only
        rw [ParabolicC2HolderSpace.valueL_apply, hw (slabMk z (slabTime p))]
        simp only [space_slabMk, time_slabMk, coe_slabTime, hz, ↓reduceIte,
          parabolicCutoff_apply, t]
        ring
    have hfd_φ : HasFDerivAt (spatialCutoff r R) (fderiv ℝ (spatialCutoff r R) y) y :=
      (hφ_cd.differentiable (by decide) y).hasFDerivAt
    have hfd_u : HasFDerivAt (fun z ↦ u z t) (fderiv ℝ (fun z ↦ u z t) y) y :=
      (hy_cd.differentiableAt (by decide)).hasFDerivAt
    have hprod : HasFDerivAt (fun z ↦ timeCutoffNP r R t * (spatialCutoff r R z * u z t))
        (timeCutoffNP r R t • (spatialCutoff r R y • fderiv ℝ (fun z ↦ u z t) y +
          u y t • fderiv ℝ (spatialCutoff r R) y)) y :=
      (hfd_φ.mul hfd_u).const_mul (timeCutoffNP r R t)
    rw [hev_y.fderiv_eq, hprod.fderiv]
    ext v
    simp only [_root_.smul_apply, _root_.add_apply, smul_eq_mul]
    ring
  have h1 : ∀ v, ParabolicC2HolderSpace.spatialFDerivL w p v =
      timeCutoffNP r R t * (fderiv ℝ (spatialCutoff r R) x v * u x t +
        spatialCutoff r R x * fderiv ℝ (fun y ↦ u y t) x v) := fun v ↦ by
    rw [← hp_eq, ← w.fderiv_eq (slabTime p) x, hfd1_prod x hxR]
    simp only [_root_.smul_apply, _root_.add_apply, smul_eq_mul]
    ring
  have h2 : ∀ v₁ v₂, ParabolicC2HolderSpace.spatialSecondFDerivL w p v₁ v₂ =
      timeCutoffNP r R t * (fderiv ℝ (fderiv ℝ (spatialCutoff r R)) x v₁ v₂ * u x t +
        fderiv ℝ (spatialCutoff r R) x v₂ * fderiv ℝ (fun y ↦ u y t) x v₁ +
        fderiv ℝ (spatialCutoff r R) x v₁ * fderiv ℝ (fun y ↦ u y t) x v₂ +
        spatialCutoff r R x * fderiv ℝ (fderiv ℝ (fun y ↦ u y t)) x v₁ v₂) := fun v₁ v₂ ↦ by
    rw [← hp_eq, ← w.fderiv_fderiv_eq (slabTime p) x]
    have hopen : IsOpen ({z : EuclideanSpace ℝ (Fin n) | ‖z‖ < R}) :=
      isOpen_lt continuous_norm continuous_const
    have hev_fd : fderiv ℝ (fun z ↦ w (slabMk z (slabTime p))) =ᶠ[𝓝 x]
        fun y ↦ timeCutoffNP r R t • (u y t • fderiv ℝ (spatialCutoff r R) y +
          spatialCutoff r R y • fderiv ℝ (fun z ↦ u z t) y) :=
      Filter.eventually_of_mem (hopen.mem_nhds hxR) hfd1_prod
    have hfd_φ : HasFDerivAt (spatialCutoff r R) (fderiv ℝ (spatialCutoff r R) x) x :=
      (hφ_cd.differentiable (by decide) x).hasFDerivAt
    have hfd2_φ : HasFDerivAt (fderiv ℝ (spatialCutoff r R))
        (fderiv ℝ (fderiv ℝ (spatialCutoff r R)) x) x :=
      ((hφ_cd.fderiv_right (m := 2) (by decide)).differentiable (by decide) x).hasFDerivAt
    have hfd_u : HasFDerivAt (fun y ↦ u y t) (fderiv ℝ (fun y ↦ u y t) x) x :=
      (hu_sp_cd.differentiableAt (by decide)).hasFDerivAt
    have hfd2_u : HasFDerivAt (fderiv ℝ (fun y ↦ u y t))
        (fderiv ℝ (fderiv ℝ (fun y ↦ u y t)) x) x :=
      ((hu_sp_cd.fderiv_right (m := 2) (by decide)).differentiableAt (by decide)).hasFDerivAt
    have htot := ((hfd_u.smul hfd2_φ).add (hfd_φ.smul hfd2_u)).const_smul (timeCutoffNP r R t)
    change HasFDerivAt (fun y ↦ timeCutoffNP r R t • (u y t • fderiv ℝ (spatialCutoff r R) y +
      spatialCutoff r R y • fderiv ℝ (fun z ↦ u z t) y)) _ x at htot
    rw [hev_fd.fderiv_eq, htot.fderiv]
    simp only [_root_.smul_apply, _root_.add_apply, ContinuousLinearMap.smulRight_apply,
      smul_eq_mul]
    ring
  have h3 : ParabolicC2HolderSpace.timeDerivL w p =
      spatialCutoff r R x * deriv (timeCutoffNP r R) t * u x t +
        spatialCutoff r R x * timeCutoffNP r R t * deriv (u x) t := by
    rw [← hp_eq, ← w.derivWithin_eq x (slabTime p)]
    have hψ_d : HasDerivAt (timeCutoffNP r R) (deriv (timeCutoffNP r R) t) t :=
      (hψ_cd.differentiable (by decide) t).hasDerivAt
    have hu_d : HasDerivAt (u x) (deriv (u x) t) t :=
      (hu_tm_cd.differentiableAt (by decide)).hasDerivAt
    have hprod : HasDerivAt (fun s ↦ spatialCutoff r R x * (timeCutoffNP r R s * u x s))
        (spatialCutoff r R x * (deriv (timeCutoffNP r R) t * u x t +
          timeCutoffNP r R t * deriv (u x) t)) t :=
      (hψ_d.mul hu_d).const_mul (spatialCutoff r R x)
    have hdw : HasDerivWithinAt
        (ParabolicC2HolderSpace.timeExtension (by norm_num : (-1 : ℝ) ≤ 0) w x)
        (spatialCutoff r R x * (deriv (timeCutoffNP r R) t * u x t +
          timeCutoffNP r R t * deriv (u x) t)) (Icc (-1 : ℝ) 0) t := by
      refine hprod.hasDerivWithinAt.congr_of_mem (fun s hs ↦ ?_) ht_mem
      rw [ParabolicC2HolderSpace.timeExtension_of_mem (by norm_num : (-1 : ℝ) ≤ 0) w x ⟨s, hs⟩,
        ParabolicC2HolderSpace.valueL_apply, hw (slabMk x ⟨s, hs⟩)]
      simp only [space_slabMk, time_slabMk, x, hxR, ↓reduceIte, parabolicCutoff_apply]
      ring
    have hval := hdw.derivWithin (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 0) t ht_mem)
    rw [coe_slabTime]
    change derivWithin (ParabolicC2HolderSpace.timeExtension (by norm_num : (-1 : ℝ) ≤ 0) w x)
      (Icc (-1 : ℝ) 0) t = _
    rw [hval]
    ring
  exact ⟨h1, h2, h3⟩

/-- All derivative fields of `w` vanish strictly outside `Q_{(r+R)/2}`. -/
lemma localizeInterior_eq_zero_of_out {α : ℝ≥0} {r R : ℝ}
    (hr : 0 < r) (hlt : r < R)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ (by norm_num : (-1 : ℝ) < 0)}
    (hw : ∀ p, w p = if ‖p.1.space‖ < R
      then parabolicCutoff r R p.1.space p.1.time * u p.1.space p.1.time else 0)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0)
    (hout : (r + R) / 2 < ‖p.1.space‖ ∨ p.1.time < -((r + R) / 2) ^ 2) :
    w p = 0 ∧ ParabolicC2HolderSpace.spatialFDerivL w p = 0 ∧
      ParabolicC2HolderSpace.spatialSecondFDerivL w p = 0 ∧
      ParabolicC2HolderSpace.timeDerivL w p = 0 := by
  let U : Set (slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0) :=
    {q | (r + R) / 2 < ‖q.1.space‖ ∨ q.1.time < -((r + R) / 2) ^ 2}
  have hU_open : IsOpen U := by
    have h1 : Continuous fun q : slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0 ↦ q.1.space :=
      ParabolicSpaceTime.continuous_space.comp continuous_subtype_val
    have h2 : Continuous fun q : slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0 ↦ q.1.time :=
      ParabolicSpaceTime.continuous_time.comp continuous_subtype_val
    exact (isOpen_lt continuous_const (continuous_norm.comp h1)).union
      (isOpen_lt h2 continuous_const)
  have heq : EqOn w (0 : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ
      (by norm_num : (-1 : ℝ) < 0)) U := fun q hq ↦ by
    rw [hw q, ParabolicC2HolderSpace.zero_apply]
    split_ifs
    · rcases hq with hx | ht
      · rw [parabolicCutoff_eq_zero_of_space hr hlt q.1.time hx.le, zero_mul]
      · rw [parabolicCutoff_eq_zero_of_time hr hlt q.1.space ht.le, zero_mul]
    · rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [ParabolicC2HolderSpace.zero_apply] using heq hout
  · have h := ParabolicC2HolderSpace.eqOn_spatialFDerivL_of_eqOn hU_open heq hout
    simpa only [map_zero, _root_.zero_apply, FunLike.coe_zero, Pi.zero_apply] using h
  · have h := ParabolicC2HolderSpace.eqOn_spatialSecondFDerivL_of_eqOn hU_open heq hout
    simpa only [map_zero, HolderSpace.zero_apply] using h
  · have h := ParabolicC2HolderSpace.eqOn_timeDerivL_of_eqOn hU_open heq hout
    simpa only [map_zero, HolderSpace.zero_apply] using h

/-- Inside the open inner cylinder `‖x‖ < r` and `-r² < t`, the Hessian and time derivative of `w`
agree with those of `u`. -/
lemma localizeInterior_derivs_eq_u {α : ℝ≥0} {r R : ℝ}
    (hr : 0 < r) (hlt : r < R) (hR : R < 1)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_cd : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc (-1 : ℝ) 0,
      ContDiffAt ℝ 3 (uncurry u) z)
    {w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ (by norm_num : (-1 : ℝ) < 0)}
    (hw : ∀ p, w p = if ‖p.1.space‖ < R
      then parabolicCutoff r R p.1.space p.1.time * u p.1.space p.1.time else 0)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0)
    (hx : ‖p.1.space‖ < r) (ht : -r ^ 2 < p.1.time) :
    ParabolicC2HolderSpace.spatialSecondFDerivL w p =
      fderiv ℝ (fderiv ℝ (fun y ↦ u y p.1.time)) p.1.space ∧
    ParabolicC2HolderSpace.timeDerivL w p = deriv (u p.1.space) p.1.time := by
  obtain ⟨_, h2, h3⟩ := localizeInterior_derivs_of_ball hR hu_cd hw p (hx.trans hlt)
  have hopen : IsOpen ({y : EuclideanSpace ℝ (Fin n) | ‖y‖ < r}) :=
    isOpen_lt continuous_norm continuous_const
  have hφ_ev : spatialCutoff (n := n) r R =ᶠ[𝓝 p.1.space] fun _ ↦ (1 : ℝ) :=
    Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy ↦ spatialCutoff_eq_one hr hlt hy.le
  have hφ1 : spatialCutoff r R p.1.space = 1 := hφ_ev.eq_of_nhds
  have hDφ0 : fderiv ℝ (spatialCutoff r R) p.1.space = 0 := by
    rw [hφ_ev.fderiv_eq, fderiv_const_apply]
  have hD2φ0 : fderiv ℝ (fderiv ℝ (spatialCutoff r R)) p.1.space = 0 := by
    have hev1 : fderiv ℝ (spatialCutoff (n := n) r R) =ᶠ[𝓝 p.1.space] fun _ ↦ 0 :=
      hφ_ev.fderiv.mono fun y hy ↦ by rw [hy, fderiv_const_apply]
    rw [hev1.fderiv_eq, fderiv_const_apply]
  have hψ_ev : timeCutoffNP r R =ᶠ[𝓝 p.1.time] fun _ ↦ (1 : ℝ) :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ timeCutoffNP_eq_one hr hlt (le_of_lt hs)
  have hψ1 : timeCutoffNP r R p.1.time = 1 := hψ_ev.eq_of_nhds
  have hDψ0 : deriv (timeCutoffNP r R) p.1.time = 0 := by rw [hψ_ev.deriv_eq, deriv_const]
  refine ⟨?_, ?_⟩
  · ext v₁ v₂
    rw [h2 v₁ v₂, hφ1, hDφ0, hD2φ0, hψ1]
    simp
  · rw [h3, hφ1, hψ1, hDψ0]
    ring

/-! ### Section 2: Cutoff Hölder bounds -/

/-- Converts a sup bound and spatial Lipschitz bound into a parabolic `α`-Hölder bound at scale
`δ > 0`. -/
lemma holder_of_bound_and_lip {α δ M L : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hδ : 0 < δ) (hM : 0 ≤ M) (hL : 0 ≤ L)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hbd : ∀ x, |g x| ≤ M) (hlip : ∀ x y, |g x - g y| ≤ L * ‖x - y‖)
    (z₁ z₂ : EuclideanSpace ℝ (Fin n) × ℝ) :
    |g z₁.1 - g z₂.1| ≤ (2 * M / δ ^ α + L * δ ^ (1 - α)) * parabolicDist z₁ z₂ ^ α := by
  let d := parabolicDist z₁ z₂
  have hd_nn : 0 ≤ d := parabolicDist_nonneg z₁ z₂
  by_cases hge : δ ≤ d
  · have h1 : |g z₁.1 - g z₂.1| ≤ 2 * M :=
      (abs_sub _ _).trans (by linarith [hbd z₁.1, hbd z₂.1])
    have hpow : δ ^ α ≤ d ^ α := Real.rpow_le_rpow hδ.le hge hα₀
    have h2 : 2 * M ≤ 2 * M / δ ^ α * d ^ α := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos hδ α)]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right
      (by linarith [mul_nonneg hL (Real.rpow_nonneg hδ.le (1 - α))])
      (Real.rpow_nonneg hd_nn α)))
  · have hlt : d < δ := lt_of_not_ge hge
    have hx_le : ‖z₁.1 - z₂.1‖ ≤ d := by
      dsimp only [d]; rw [parabolicDist_def]; linarith [Real.sqrt_nonneg |z₁.2 - z₂.2|]
    have hd1 : d ≤ δ ^ (1 - α) * d ^ α := by
      by_cases hd0 : d = 0
      · rw [hd0]; positivity
      · have hd_pos : 0 < d := lt_of_le_of_ne hd_nn (Ne.symm hd0)
        calc d = d ^ (1 - α) * d ^ α := by
              rw [← Real.rpow_add hd_pos, sub_add_cancel, Real.rpow_one]
          _ ≤ δ ^ (1 - α) * d ^ α :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd_nn hlt.le (by linarith))
                (Real.rpow_nonneg hd_nn α)
    calc |g z₁.1 - g z₂.1| ≤ L * ‖z₁.1 - z₂.1‖ := hlip z₁.1 z₂.1
      _ ≤ L * d := mul_le_mul_of_nonneg_left hx_le hL
      _ ≤ L * (δ ^ (1 - α) * d ^ α) := mul_le_mul_of_nonneg_left hd1 hL
      _ ≤ (2 * M / δ ^ α + L * δ ^ (1 - α)) * d ^ α := by
          have hnn : 0 ≤ 2 * M / δ ^ α * d ^ α := by positivity
          linarith

/-- Converts a sup bound and temporal Lipschitz bound into a parabolic `α`-Hölder bound at scale
`δ > 0`. -/
lemma holder_of_bound_and_lip_time {α δ M L : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hδ : 0 < δ) (hM : 0 ≤ M) (hL : 0 ≤ L)
    {g : ℝ → ℝ} (hbd : ∀ t, |g t| ≤ M) (hlip : ∀ t s, |g t - g s| ≤ L * |t - s|)
    (z₁ z₂ : EuclideanSpace ℝ (Fin n) × ℝ) :
    |g z₁.2 - g z₂.2| ≤ (2 * M / δ ^ α + L * δ ^ (2 - α)) * parabolicDist z₁ z₂ ^ α := by
  let d := parabolicDist z₁ z₂
  have hd_nn : 0 ≤ d := parabolicDist_nonneg z₁ z₂
  by_cases hge : δ ≤ d
  · have h1 : |g z₁.2 - g z₂.2| ≤ 2 * M :=
      (abs_sub _ _).trans (by linarith [hbd z₁.2, hbd z₂.2])
    have hpow : δ ^ α ≤ d ^ α := Real.rpow_le_rpow hδ.le hge hα₀
    have h2 : 2 * M ≤ 2 * M / δ ^ α * d ^ α := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos hδ α)]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right
      (by linarith [mul_nonneg hL (Real.rpow_nonneg hδ.le (2 - α))])
      (Real.rpow_nonneg hd_nn α)))
  · have hlt : d < δ := lt_of_not_ge hge
    have ht_le : |z₁.2 - z₂.2| ≤ d ^ 2 := by
      have h1 : Real.sqrt |z₁.2 - z₂.2| ≤ d := by
        dsimp only [d]; rw [parabolicDist_def]; linarith [norm_nonneg (z₁.1 - z₂.1)]
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (abs_nonneg _)] at h2
    have hd2 : d ^ 2 ≤ δ ^ (2 - α) * d ^ α := by
      by_cases hd0 : d = 0
      · rw [hd0, zero_pow two_ne_zero]; positivity
      · have hd_pos : 0 < d := lt_of_le_of_ne hd_nn (Ne.symm hd0)
        calc d ^ 2 = d ^ (2 - α) * d ^ α := by
              rw [← Real.rpow_add hd_pos, sub_add_cancel,
                show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          _ ≤ δ ^ (2 - α) * d ^ α :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd_nn hlt.le (by linarith))
                (Real.rpow_nonneg hd_nn α)
    calc |g z₁.2 - g z₂.2| ≤ L * |z₁.2 - z₂.2| := hlip z₁.2 z₂.2
      _ ≤ L * d ^ 2 := mul_le_mul_of_nonneg_left ht_le hL
      _ ≤ L * (δ ^ (2 - α) * d ^ α) := mul_le_mul_of_nonneg_left hd2 hL
      _ ≤ (2 * M / δ ^ α + L * δ ^ (2 - α)) * d ^ α := by
          have hnn : 0 ≤ 2 * M / δ ^ α * d ^ α := by positivity
          linarith

/-- Parabolic `α`-Hölder and sup bounds on `spatialCutoff r R`, `timeCutoffNP r R`, and their
derivatives up to order two, for `1 / 2 ≤ r < R ≤ 1`. -/
theorem cutoff_holder_bounds {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    ∃ K_h > 0, ∀ {r R : ℝ}, 1 / 2 ≤ r → r < R → R ≤ 1 →
      (∀ z₁ z₂ : EuclideanSpace ℝ (Fin n) × ℝ,
        |spatialCutoff r R z₁.1 - spatialCutoff r R z₂.1| ≤
          K_h / (R - r) ^ α * parabolicDist z₁ z₂ ^ α) ∧
      (∀ z₁ z₂ : EuclideanSpace ℝ (Fin n) × ℝ,
        |timeCutoffNP r R z₁.2 - timeCutoffNP r R z₂.2| ≤
          K_h / (R - r) ^ α * parabolicDist z₁ z₂ ^ α) ∧
      (∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin n)),
        |fderiv ℝ (spatialCutoff r R) x (EuclideanSpace.single i 1)| ≤ K_h / (R - r)) ∧
      (∀ (i : Fin n) (z₁ z₂ : EuclideanSpace ℝ (Fin n) × ℝ),
        |fderiv ℝ (spatialCutoff r R) z₁.1 (EuclideanSpace.single i 1) -
          fderiv ℝ (spatialCutoff r R) z₂.1 (EuclideanSpace.single i 1)| ≤
          K_h / (R - r) ^ (1 + α) * parabolicDist z₁ z₂ ^ α) ∧
      (∀ (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)),
        |fderiv ℝ (fderiv ℝ (spatialCutoff r R)) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)| ≤ K_h / (R - r) ^ 2) ∧
      (∀ (i j : Fin n) (z₁ z₂ : EuclideanSpace ℝ (Fin n) × ℝ),
        |fderiv ℝ (fderiv ℝ (spatialCutoff r R)) z₁.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) -
          fderiv ℝ (fderiv ℝ (spatialCutoff r R)) z₂.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)| ≤
          K_h / (R - r) ^ (2 + α) * parabolicDist z₁ z₂ ^ α) ∧
      (∀ t, |deriv (timeCutoffNP r R) t| ≤ K_h / (R - r)) ∧
      (∀ z₁ z₂ : EuclideanSpace ℝ (Fin n) × ℝ,
        |deriv (timeCutoffNP r R) z₁.2 - deriv (timeCutoffNP r R) z₂.2| ≤
          K_h / (R - r) ^ (1 + α) * parabolicDist z₁ z₂ ^ α) := by
  obtain ⟨K, hK_pos, hcut⟩ := cutoff_deriv_bounds (n := n)
  let K_h : ℝ := 3 * K + 3
  refine ⟨K_h, by positivity, fun {r R} hr hlt hR ↦ ?_⟩
  let d := R - r
  let φ := spatialCutoff (n := n) r R
  let ψ := timeCutoffNP r R
  have hd_pos : 0 < d := sub_pos.mpr hlt
  have hd_le1 : d ≤ 1 := by dsimp only [d]; linarith
  obtain ⟨hD1, hD2, hD2_lip, hdt1, hdt1_lip⟩ := hcut hr hlt hR
  have hφ_bd : ∀ x, |φ x| ≤ 1 := fun x ↦ by
    rw [abs_of_nonneg (spatialCutoff_mem_Icc r R x).1]; exact (spatialCutoff_mem_Icc r R x).2
  have hψ_bd : ∀ t, |ψ t| ≤ 1 := fun t ↦ by
    rw [abs_of_nonneg (timeCutoffNP_mem_Icc r R t).1]; exact (timeCutoffNP_mem_Icc r R t).2
  have hφ_lip : ∀ x y, |φ x - φ y| ≤ K / d * ‖x - y‖ := fun x y ↦ by
    have hdiff : Differentiable ℝ φ :=
      ((contDiff_spatialCutoff r R).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiable
        one_ne_zero
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ)
      (fun z _ ↦ hdiff z) (fun z _ ↦ hD1 z) convex_univ (mem_univ y) (mem_univ x)
  have hψ_lip : ∀ t s, |ψ t - ψ s| ≤ K / d * |t - s| := fun t s ↦ by
    have hdiff : Differentiable ℝ ψ :=
      ((contDiff_timeCutoffNP r R).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiable
        one_ne_zero
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (s := univ)
      (fun z _ ↦ hdiff z) (fun z _ ↦ by simpa only [Real.norm_eq_abs] using hdt1 z)
      convex_univ (mem_univ s) (mem_univ t)
  have hD1_lip : ∀ i x y, |fderiv ℝ φ x (EuclideanSpace.single i 1) -
      fderiv ℝ φ y (EuclideanSpace.single i 1)| ≤ K / d ^ 2 * ‖x - y‖ := fun i x y ↦ by
    have hdiff : Differentiable ℝ (fderiv ℝ φ) :=
      (((contDiff_spatialCutoff r R).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).fderiv_right
        (m := 1) (by decide)).differentiable one_ne_zero
    have hconv := Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ)
      (fun z _ ↦ hdiff z) (fun z _ ↦ hD2 z) convex_univ (mem_univ y) (mem_univ x)
    have hev := (fderiv ℝ φ x - fderiv ℝ φ y).le_opNorm (EuclideanSpace.single i (1 : ℝ))
    rw [sub_apply, Real.norm_eq_abs, norm_euclideanSingle, mul_one] at hev
    exact hev.trans hconv
  have hD1_pt : ∀ i x, |fderiv ℝ φ x (EuclideanSpace.single i 1)| ≤ K / d := fun i x ↦ by
    have h1 := (fderiv ℝ φ x).le_opNorm (EuclideanSpace.single i (1 : ℝ))
    rw [Real.norm_eq_abs, norm_euclideanSingle, mul_one] at h1
    exact h1.trans (hD1 x)
  have hD2_pt : ∀ i j x, |fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)| ≤ K / d ^ 2 := fun i j x ↦ by
    have h1 := (fderiv ℝ (fderiv ℝ φ) x).le_opNorm₂
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
    rw [Real.norm_eq_abs, norm_euclideanSingle, norm_euclideanSingle, mul_one, mul_one] at h1
    exact h1.trans (hD2 x)
  have hD2_lip_pt : ∀ i j x y, |fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) - fderiv ℝ (fderiv ℝ φ) y (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)| ≤ K / d ^ 3 * ‖x - y‖ := fun i j x y ↦ by
    have h1 := (fderiv ℝ (fderiv ℝ φ) x - fderiv ℝ (fderiv ℝ φ) y).le_opNorm₂
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
    simp only [sub_apply, Real.norm_eq_abs, norm_euclideanSingle, mul_one] at h1
    exact h1.trans (hD2_lip x y)
  have hpow1 : d ^ (1 : ℝ) * d ^ α = d ^ (1 + α) := (Real.rpow_add hd_pos 1 α).symm
  have hpow2 : d ^ (2 : ℝ) * d ^ α = d ^ (2 + α) := (Real.rpow_add hd_pos 2 α).symm
  have hφ_h : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin n) × ℝ,
      |φ z₁.1 - φ z₂.1| ≤ K_h / d ^ α * parabolicDist z₁ z₂ ^ α := fun z₁ z₂ ↦ by
    refine (holder_of_bound_and_lip hα₀ hα₁ hd_pos zero_le_one (by positivity)
      hφ_bd hφ_lip z₁ z₂).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (parabolicDist_nonneg _ _) α)
    have hterm : K / d * d ^ (1 - α) = K / d ^ α := by
      rw [div_mul_eq_mul_div, Real.rpow_sub hd_pos, Real.rpow_one]
      field_simp [hd_pos.ne', (Real.rpow_pos_of_pos hd_pos α).ne']
    rw [hterm]
    calc 2 * 1 / d ^ α + K / d ^ α = (2 + K) / d ^ α := by ring
      _ ≤ K_h / d ^ α := div_le_div_of_nonneg_right (by dsimp only [K_h]; linarith)
          (Real.rpow_nonneg hd_pos.le α)
  have hψ_h : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin n) × ℝ,
      |ψ z₁.2 - ψ z₂.2| ≤ K_h / d ^ α * parabolicDist z₁ z₂ ^ α := fun z₁ z₂ ↦ by
    refine (holder_of_bound_and_lip_time hα₀ hα₁ hd_pos zero_le_one (by positivity)
      hψ_bd hψ_lip z₁ z₂).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (parabolicDist_nonneg _ _) α)
    have hterm : K / d * d ^ (2 - α) ≤ K / d ^ α := by
      have h2m : d ^ (2 - α) = d ^ (2 : ℝ) / d ^ α := Real.rpow_sub hd_pos 2 α
      rw [h2m, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have heq : K / d * (d ^ 2 / d ^ α) = K * d / d ^ α := by
        field_simp [hd_pos.ne', (Real.rpow_pos_of_pos hd_pos α).ne']
      rw [heq]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hK_pos.le hd_le1)
        (Real.rpow_nonneg hd_pos.le α)
    have hle : 2 * 1 / d ^ α + K / d ^ α ≤ K_h / d ^ α := by
      rw [show 2 * 1 / d ^ α + K / d ^ α = (2 + K) / d ^ α by ring]
      exact div_le_div_of_nonneg_right (by dsimp only [K_h]; linarith)
        (Real.rpow_nonneg hd_pos.le α)
    linarith
  have hD1_h : ∀ (i : Fin n) (z₁ z₂ : EuclideanSpace ℝ (Fin n) × ℝ),
      |fderiv ℝ φ z₁.1 (EuclideanSpace.single i 1) -
        fderiv ℝ φ z₂.1 (EuclideanSpace.single i 1)| ≤
      K_h / d ^ (1 + α) * parabolicDist z₁ z₂ ^ α := fun i z₁ z₂ ↦ by
    refine (holder_of_bound_and_lip hα₀ hα₁ hd_pos (by positivity) (by positivity)
      (hD1_pt i) (hD1_lip i) z₁ z₂).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (parabolicDist_nonneg _ _) α)
    have h1 : 2 * (K / d) / d ^ α = 2 * K / d ^ (1 + α) := by
      rw [← hpow1, Real.rpow_one]; field_simp [hd_pos.ne', (Real.rpow_pos_of_pos hd_pos α).ne']
    have h2 : K / d ^ 2 * d ^ (1 - α) = K / d ^ (1 + α) := by
      rw [Real.rpow_sub hd_pos, Real.rpow_one, ← hpow1, Real.rpow_one]
      field_simp [hd_pos.ne', (Real.rpow_pos_of_pos hd_pos α).ne']
    rw [h1, h2]
    calc 2 * K / d ^ (1 + α) + K / d ^ (1 + α) = 3 * K / d ^ (1 + α) := by ring
      _ ≤ K_h / d ^ (1 + α) := div_le_div_of_nonneg_right (by dsimp only [K_h]; linarith)
          (Real.rpow_nonneg hd_pos.le _)
  have hD2_h : ∀ (i j : Fin n) (z₁ z₂ : EuclideanSpace ℝ (Fin n) × ℝ),
      |fderiv ℝ (fderiv ℝ φ) z₁.1 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
        fderiv ℝ (fderiv ℝ φ) z₂.1 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
      K_h / d ^ (2 + α) * parabolicDist z₁ z₂ ^ α := fun i j z₁ z₂ ↦ by
    refine (holder_of_bound_and_lip hα₀ hα₁ hd_pos (by positivity) (by positivity)
      (hD2_pt i j) (hD2_lip_pt i j) z₁ z₂).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (parabolicDist_nonneg _ _) α)
    have h1 : 2 * (K / d ^ 2) / d ^ α = 2 * K / d ^ (2 + α) := by
      rw [← hpow2, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [hd_pos.ne', (Real.rpow_pos_of_pos hd_pos α).ne']
    have h2 : K / d ^ 3 * d ^ (1 - α) = K / d ^ (2 + α) := by
      rw [Real.rpow_sub hd_pos, Real.rpow_one, ← hpow2,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [hd_pos.ne', (Real.rpow_pos_of_pos hd_pos α).ne']
    rw [h1, h2]
    calc 2 * K / d ^ (2 + α) + K / d ^ (2 + α) = 3 * K / d ^ (2 + α) := by ring
      _ ≤ K_h / d ^ (2 + α) := div_le_div_of_nonneg_right (by dsimp only [K_h]; linarith)
          (Real.rpow_nonneg hd_pos.le _)
  have hdt1_h : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin n) × ℝ,
      |deriv ψ z₁.2 - deriv ψ z₂.2| ≤ K_h / d ^ (1 + α) * parabolicDist z₁ z₂ ^ α := fun z₁ z₂ ↦ by
    refine (holder_of_bound_and_lip_time hα₀ hα₁ hd_pos (by positivity) (by positivity)
      hdt1 hdt1_lip z₁ z₂).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (parabolicDist_nonneg _ _) α)
    have h1 : 2 * (K / d) / d ^ α = 2 * K / d ^ (1 + α) := by
      rw [← hpow1, Real.rpow_one]; field_simp [hd_pos.ne', (Real.rpow_pos_of_pos hd_pos α).ne']
    have h2 : K / d ^ 2 * d ^ (2 - α) ≤ K / d ^ (1 + α) := by
      have h2m : d ^ (2 - α) = d ^ (2 : ℝ) / d ^ α := Real.rpow_sub hd_pos 2 α
      rw [h2m, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← hpow1, Real.rpow_one]
      have heq : K / d ^ 2 * (d ^ 2 / d ^ α) = K / d ^ α := by
        field_simp [hd_pos.ne', (Real.rpow_pos_of_pos hd_pos α).ne']
      rw [heq, div_le_div_iff₀ (Real.rpow_pos_of_pos hd_pos α) (by positivity)]
      calc K * (d * d ^ α) = K * d ^ α * d := by ring
        _ ≤ K * d ^ α * 1 := mul_le_mul_of_nonneg_left hd_le1 (by positivity)
        _ = K * d ^ α := mul_one _
    rw [h1]
    have h3 : 2 * K / d ^ (1 + α) + K / d ^ (1 + α) ≤ K_h / d ^ (1 + α) := by
      rw [show 2 * K / d ^ (1 + α) + K / d ^ (1 + α) = 3 * K / d ^ (1 + α) by ring]
      exact div_le_div_of_nonneg_right (by dsimp only [K_h]; linarith)
        (Real.rpow_nonneg hd_pos.le _)
    linarith
  exact ⟨hφ_h, hψ_h,
    fun i x ↦ (hD1_pt i x).trans
      (div_le_div_of_nonneg_right (by dsimp only [K_h]; linarith) hd_pos.le),
    hD1_h,
    fun i j x ↦ (hD2_pt i j x).trans
      (div_le_div_of_nonneg_right (by dsimp only [K_h]; linarith) (sq_nonneg d)),
    hD2_h,
    fun t ↦ (hdt1 t).trans (div_le_div_of_nonneg_right (by dsimp only [K_h]; linarith) hd_pos.le),
    hdt1_h⟩

/-! ### Section 3: Reusable interpolation step and commutator algebra collapse -/

/-- Bundles interpolated `Du`, `[u]_α`, and `[Du]_α` bounds on `(closedBall 0 r_b ∩ K) × [-r_b², 0]`
from `M₀`, `H₂_R`, and `H_t_R` on `(closedBall 0 R ∩ K) × [-R², 0]` for any convex cone `K`. -/
theorem interp_cylinder_step {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_conv : Convex ℝ K)
    (hK_cone : ∀ x ∈ K, ∀ v ∈ K, ∀ s ≥ (0 : ℝ), x + s • v ∈ K)
    (hK_half : ∀ v : EuclideanSpace ℝ (Fin n), v ∈ K ∨ -v ∈ K)
    {r R ε α M₀ H₂_R H_t_R : ℝ}
    (hr : 1 / 2 ≤ r) (hlt : r < R) (hR : R ≤ 3 / 4)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 16)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hM₀ : 0 ≤ M₀) (hH2R : 0 ≤ H₂_R) (hHtR : 0 ≤ H_t_R)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_cd : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩ K, ∀ t ∈ Icc (-R ^ 2) 0,
      ContDiffAt ℝ 3 (uncurry u) (x, t))
    (hu_bd : ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩ K) ×ˢ Icc (-R ^ 2) 0,
      |u z.1 z.2| ≤ M₀)
    (hH2_bd : ∀ z₁ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩ K) ×ˢ Icc (-R ^ 2) 0,
      ∀ z₂ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩ K) ×ˢ Icc (-R ^ 2) 0,
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z₁.2)) z₁.1 -
        fderiv ℝ (fderiv ℝ (fun y ↦ u y z₂.2)) z₂.1‖ ≤ H₂_R * parabolicDist z₁ z₂ ^ α)
    (hHt_bd : ∀ z₁ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩ K) ×ˢ Icc (-R ^ 2) 0,
      ∀ z₂ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩ K) ×ˢ Icc (-R ^ 2) 0,
      |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2| ≤ H_t_R * parabolicDist z₁ z₂ ^ α) :
    let δ := R - r
    let r_b := r + δ / 2
    let h := ε * δ
    let φ_R := H₂_R + H_t_R
    let M₁ := 6 * M₀ / h + 2 * h ^ (1 + α) * φ_R
    let H₀ := 10 * M₀ / h ^ α + 3 * h ^ 2 * φ_R
    let H₁ := 28 * M₀ / h ^ (1 + α) + 12 * h * φ_R
    (∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) r_b ∩ K) ×ˢ Icc (-r_b ^ 2) 0,
      ‖fderiv ℝ (fun y ↦ u y z.2) z.1‖ ≤ M₁) ∧
    (∀ z₁ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) r_b ∩ K) ×ˢ Icc (-r_b ^ 2) 0,
      ∀ z₂ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) r_b ∩ K) ×ˢ Icc (-r_b ^ 2) 0,
      |u z₁.1 z₁.2 - u z₂.1 z₂.2| ≤ H₀ * parabolicDist z₁ z₂ ^ α) ∧
    (∀ z₁ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) r_b ∩ K) ×ˢ Icc (-r_b ^ 2) 0,
      ∀ z₂ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) r_b ∩ K) ×ˢ Icc (-r_b ^ 2) 0,
      ‖fderiv ℝ (fun y ↦ u y z₁.2) z₁.1 - fderiv ℝ (fun y ↦ u y z₂.2) z₂.1‖ ≤
        H₁ * parabolicDist z₁ z₂ ^ α) := by
  intro δ r_b h φ_R M₁ H₀ H₁
  let r_c : ℝ := r + 3 * δ / 4
  have hδ_pos : 0 < δ := sub_pos.mpr hlt
  have hh_pos : 0 < h := mul_pos hε_pos hδ_pos
  have hrb_lt_rc : r_b < r_c := by dsimp only [r_b, r_c]; linarith
  have hrc_lt_R : r_c < R := by dsimp only [r_c, δ]; linarith
  have hh_le_c : 2 * h ≤ R - r_c := by dsimp only [h, r_c, δ]; nlinarith
  have hh_le_b : h ≤ r_c - r_b := by dsimp only [h, r_b, r_c, δ]; nlinarith
  have hDu_ray : ∀ {ρ₁ ρ₂ L : ℝ}, 0 < ρ₁ → ρ₁ + L ≤ R →
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ₁ ∩ K,
      ∀ v ∈ K, ‖v‖ ≤ 1 → ∀ t ∈ Icc (-ρ₂ ^ 2) 0, 0 ≤ ρ₂ → ρ₂ ≤ R →
      ∀ s ∈ Icc (0 : ℝ) L,
        HasDerivWithinAt (fun τ ↦ u (x + τ • v) t)
          (fderiv ℝ (fun y ↦ u y t) (x + s • v) v) (Icc 0 L) s := by
    intro ρ₁ ρ₂ L _ hsum x hx v hvK hv t ht hρ₂0 hρ₂ s hs
    have hpt : x + s • v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩ K := by
      refine ⟨?_, hK_cone x hx.2 v hvK s hs.1⟩
      rw [mem_closedBall_zero_iff]
      calc ‖x + s • v‖ ≤ ‖x‖ + ‖s • v‖ := norm_add_le _ _
        _ = ‖x‖ + s * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hs.1]
        _ ≤ ρ₁ + L * 1 := add_le_add (mem_closedBall_zero_iff.mp hx.1)
            (mul_le_mul hs.2 hv (norm_nonneg v) (by linarith [hs.1, hs.2]))
        _ ≤ R := by linarith
    have htR : t ∈ Icc (-R ^ 2) 0 := ⟨by nlinarith [ht.1, hρ₂0, hρ₂], ht.2⟩
    have hfd : HasFDerivAt (fun y ↦ u y t) (fderiv ℝ (fun y ↦ u y t) (x + s • v)) (x + s • v) :=
      ((contDiffAt_space_of_uncurry (hu_cd _ hpt t htR)).differentiableAt (by decide)).hasFDerivAt
    have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • v) v s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_add x
    exact (hfd.comp_hasDerivAt s hline).hasDerivWithinAt
  have hD2u_ray : ∀ {ρ₁ ρ₂ L : ℝ}, 0 < ρ₁ → ρ₁ + L ≤ R →
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ₁ ∩ K,
      ∀ v wv : EuclideanSpace ℝ (Fin n), wv ∈ K → ‖wv‖ ≤ 1 →
      ∀ t ∈ Icc (-ρ₂ ^ 2) 0, 0 ≤ ρ₂ → ρ₂ ≤ R →
      ∀ s ∈ Icc (0 : ℝ) L,
        HasDerivWithinAt (fun τ ↦ fderiv ℝ (fun y ↦ u y t) (x + τ • wv) v)
          (fderiv ℝ (fderiv ℝ (fun y ↦ u y t)) (x + s • wv) wv v) (Icc 0 L) s := by
    intro ρ₁ ρ₂ L _ hsum x hx v wv hwvK hwv t ht hρ₂0 hρ₂ s hs
    have hpt : x + s • wv ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩ K := by
      refine ⟨?_, hK_cone x hx.2 wv hwvK s hs.1⟩
      rw [mem_closedBall_zero_iff]
      calc ‖x + s • wv‖ ≤ ‖x‖ + ‖s • wv‖ := norm_add_le _ _
        _ = ‖x‖ + s * ‖wv‖ := by rw [norm_smul, Real.norm_of_nonneg hs.1]
        _ ≤ ρ₁ + L * 1 := add_le_add (mem_closedBall_zero_iff.mp hx.1)
            (mul_le_mul hs.2 hwv (norm_nonneg wv) (by linarith [hs.1, hs.2]))
        _ ≤ R := by linarith
    have htR : t ∈ Icc (-R ^ 2) 0 := ⟨by nlinarith [ht.1, hρ₂0, hρ₂], ht.2⟩
    have hfd2 : HasFDerivAt (fderiv ℝ (fun y ↦ u y t))
        (fderiv ℝ (fderiv ℝ (fun y ↦ u y t)) (x + s • wv)) (x + s • wv) :=
      (((contDiffAt_space_of_uncurry (hu_cd _ hpt t htR)).fderiv_right (m := 2)
        (by decide)).differentiableAt (by decide)).hasFDerivAt
    have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • wv) wv s := by
      simpa using ((hasDerivAt_id s).smul_const wv).const_add x
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (x + s • wv) hfd2
    exact (hcomp.comp_hasDerivAt s hline).hasDerivWithinAt
  have hut_R : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩ K, ∀ s ∈ Icc (-R ^ 2) 0,
      HasDerivWithinAt (u x) (deriv (u x) s) (Icc (-R ^ 2) 0) s := fun x hx s hs ↦
    ((contDiffAt_time_of_uncurry (hu_cd x hx s hs)).differentiableAt
      (by decide)).hasDerivAt.hasDerivWithinAt
  have hrc_pos : 0 < r_c := by dsimp only [r_c]; linarith
  have hrb_pos : 0 < r_b := by dsimp only [r_b]; linarith
  let M₂ : ℝ := 4 * M₀ / h ^ 2 + 2 * h ^ α * φ_R
  have hM₂_nn : 0 ≤ M₂ := by positivity
  have hD2_rc : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_c ∩ K, ∀ t ∈ Icc (-r_c ^ 2) 0,
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y t)) x‖ ≤ M₂ := fun x hx t ht ↦ by
    have h1 := interp_hess_sup hK_cone hK_half (r := r_c) (R := R) (h := h) (α := α)
      (M₀ := M₀) (H₂ := H₂_R)
      (u := u) (Du := fun y s ↦ fderiv ℝ (fun z ↦ u z s) y)
      (D2u := fun y s ↦ fderiv ℝ (fderiv ℝ (fun z ↦ u z s)) y)
      hrc_pos hrc_lt_R hh_pos hh_le_c hα₀ hM₀ hH2R
      (fun y hy v hvK hv s hs τ hτ ↦ hDu_ray (by linarith) (by linarith)
        y hy v hvK hv s hs hrc_pos.le hrc_lt_R.le τ hτ)
      (fun y hy v _ _ wv hwvK hwv s hs τ hτ ↦ hD2u_ray (by linarith) (by linarith)
        y hy v wv hwvK hwv s hs hrc_pos.le hrc_lt_R.le τ hτ)
      (fun y hy s hs ↦ hu_bd (y, s) ⟨hy, hs⟩) hH2_bd hx ht
    have h2pow : (2 * h) ^ α ≤ 2 * h ^ α := by
      rw [Real.mul_rpow zero_le_two hh_pos.le]
      have h2le : (2 : ℝ) ^ α ≤ 2 := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two hα₁
      exact mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg hh_pos.le _)
    have h3 : H₂_R * (2 * h) ^ α ≤ 2 * h ^ α * φ_R := by
      calc H₂_R * (2 * h) ^ α ≤ H₂_R * (2 * h ^ α) := mul_le_mul_of_nonneg_left h2pow hH2R
        _ = 2 * h ^ α * H₂_R := by ring
        _ ≤ 2 * h ^ α * φ_R :=
            mul_le_mul_of_nonneg_left (by dsimp only [φ_R]; linarith) (by positivity)
    dsimp only [M₂]; linarith
  let M_t : ℝ := 2 * M₀ / h ^ 2 + h ^ α * φ_R
  have hMt_nn : 0 ≤ M_t := by positivity
  have hut_rc : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_c ∩ K, ∀ t ∈ Icc (-r_c ^ 2) 0,
      |deriv (u x) t| ≤ M_t := fun x hx t ht ↦ by
    have h1 := interp_time_sup (K := K) (r := r_c) (R := R) (h := h) (α := α)
      (M₀ := M₀) (H_t := H_t_R) (u := u) (ut := fun y s ↦ deriv (u y) s)
      hrc_pos hrc_lt_R hh_pos (by linarith) hα₀ hHtR
      (fun y hy s hs ↦ hut_R y ⟨closedBall_subset_closedBall hrc_lt_R.le hy.1, hy.2⟩ s hs)
      (fun y hy s hs ↦ hu_bd (y, s) ⟨hy, hs⟩) hHt_bd hx ht
    have h2 : H_t_R * h ^ α ≤ h ^ α * φ_R := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by dsimp only [φ_R]; linarith) (Real.rpow_nonneg hh_pos.le _)
    dsimp only [M_t]; linarith
  have hM₁_nn : 0 ≤ M₁ := by positivity
  have hDu_rb : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_b ∩ K, ∀ t ∈ Icc (-r_b ^ 2) 0,
      ‖fderiv ℝ (fun y ↦ u y t) x‖ ≤ M₁ := fun x hx t ht ↦ by
    have h1 := interp_grad_sup hK_cone hK_half (r := r_b) (R := r_c) (h := h) (M₀ := M₀) (M₂ := M₂)
      (u := u) (Du := fun y s ↦ fderiv ℝ (fun z ↦ u z s) y)
      (D2u := fun y s ↦ fderiv ℝ (fderiv ℝ (fun z ↦ u z s)) y)
      hrb_pos hrb_lt_rc hh_pos hh_le_b hM₀ hM₂_nn
      (fun y hy v hvK hv s hs τ hτ ↦ hDu_ray hrb_pos (by linarith)
        y hy v hvK hv s hs hrb_pos.le (hrb_lt_rc.trans hrc_lt_R).le τ hτ)
      (fun y hy v hvK hv s hs τ hτ ↦ hD2u_ray hrb_pos (by linarith)
        y hy v v hvK hv s hs hrb_pos.le (hrb_lt_rc.trans hrc_lt_R).le τ hτ)
      (fun y hy s hs ↦ hu_bd (y, s) ⟨⟨closedBall_subset_closedBall hrc_lt_R.le hy.1, hy.2⟩,
        ⟨by nlinarith [hs.1], hs.2⟩⟩)
      hD2_rc hx ht
    have hsimp : 2 * M₀ / h + M₂ * h = M₁ := by
      dsimp only [M₂, M₁]
      have hpow : h ^ α * h = h ^ (1 + α) := by rw [Real.rpow_add hh_pos, Real.rpow_one, mul_comm]
      have hsq : 4 * M₀ / h ^ 2 * h = 4 * M₀ / h := by field_simp [hh_pos.ne']
      calc 2 * M₀ / h + (4 * M₀ / h ^ 2 + 2 * h ^ α * φ_R) * h
          = 2 * M₀ / h + 4 * M₀ / h ^ 2 * h + 2 * (h ^ α * h) * φ_R := by ring
        _ = 2 * M₀ / h + 4 * M₀ / h + 2 * h ^ (1 + α) * φ_R := by rw [hsq, hpow]
        _ = 6 * M₀ / h + 2 * h ^ (1 + α) * φ_R := by ring
    exact h1.trans_eq hsimp
  have hu_h_rb : ∀ z₁ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) r_b ∩ K) ×ˢ Icc (-r_b ^ 2) 0,
      ∀ z₂ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) r_b ∩ K) ×ˢ Icc (-r_b ^ 2) 0,
      |u z₁.1 z₁.2 - u z₂.1 z₂.2| ≤ H₀ * parabolicDist z₁ z₂ ^ α := fun z₁ hz₁ z₂ hz₂ ↦ by
    have h1 := interp_val_holder hK_conv (r := r_b) (h := h) (α := α)
      (M₀ := M₀) (M₁ := M₁) (M_t := M_t)
      (u := u) (Du := fun y s ↦ fderiv ℝ (fun z ↦ u z s) y) (ut := fun y s ↦ deriv (u y) s)
      hh_pos hα₀ hα₁ hM₀ hM₁_nn hMt_nn
      (fun x hx y hy t ht θ hθ ↦ by
        have hconv : x + θ • (y - x) ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩ K := by
          have heq : x + θ • (y - x) = (1 - θ) • x + θ • y := by
            rw [smul_sub, sub_smul, one_smul]; abel
          rw [heq]
          have hmem : (1 - θ) • x + θ • y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_b ∩ K :=
            ((convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) r_b).inter hK_conv)
              hx hy (by linarith [hθ.2]) hθ.1 (by ring)
          exact ⟨closedBall_subset_closedBall (hrb_lt_rc.trans hrc_lt_R).le hmem.1, hmem.2⟩
        have hfd : HasFDerivAt (fun z ↦ u z t) (fderiv ℝ (fun z ↦ u z t) (x + θ • (y - x)))
            (x + θ • (y - x)) :=
          ((contDiffAt_space_of_uncurry
            (hu_cd _ hconv t ⟨by nlinarith [ht.1], ht.2⟩)).differentiableAt (by decide)).hasFDerivAt
        have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) θ := by
          simpa using ((hasDerivAt_id θ).smul_const (y - x)).const_add x
        exact (hfd.comp_hasDerivAt θ hline).hasDerivWithinAt)
      (fun x hx s hs ↦ (hut_R x ⟨closedBall_subset_closedBall (hrb_lt_rc.trans hrc_lt_R).le hx.1,
        hx.2⟩ s ⟨by nlinarith [hs.1], hs.2⟩).mono (Icc_subset_Icc (by nlinarith) le_rfl))
      (fun x hx t ht ↦ hu_bd (x, t) ⟨⟨closedBall_subset_closedBall (hrb_lt_rc.trans hrc_lt_R).le
        hx.1, hx.2⟩, ⟨by nlinarith [ht.1], ht.2⟩⟩)
      hDu_rb
      (fun x hx t ht ↦ hut_rc x ⟨closedBall_subset_closedBall hrb_lt_rc.le hx.1, hx.2⟩ t
        ⟨by nlinarith [ht.1], ht.2⟩)
      hz₁ hz₂
    have hcoeff : 2 * M₀ / h ^ α + M₁ * h ^ (1 - α) + M_t * h ^ (2 - α) = H₀ := by
      dsimp only [M₁, M_t, H₀]
      have h1a : h ^ (1 - α) = h / h ^ α := by rw [Real.rpow_sub hh_pos, Real.rpow_one]
      have h2a : h ^ (2 - α) = h ^ 2 / h ^ α := by
        rw [Real.rpow_sub hh_pos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h1pa : h ^ (1 + α) * h ^ (1 - α) = h ^ 2 := by
        rw [← Real.rpow_add hh_pos, show 1 + α + (1 - α) = ((2 : ℕ) : ℝ) by ring, Real.rpow_natCast]
      have ha2a : h ^ α * h ^ (2 - α) = h ^ 2 := by
        rw [← Real.rpow_add hh_pos, show α + (2 - α) = ((2 : ℕ) : ℝ) by ring, Real.rpow_natCast]
      calc 2 * M₀ / h ^ α + (6 * M₀ / h + 2 * h ^ (1 + α) * φ_R) * h ^ (1 - α) +
            (2 * M₀ / h ^ 2 + h ^ α * φ_R) * h ^ (2 - α)
          = 2 * M₀ / h ^ α + 6 * M₀ / h * h ^ (1 - α) +
            2 * (h ^ (1 + α) * h ^ (1 - α)) * φ_R +
            2 * M₀ / h ^ 2 * h ^ (2 - α) + (h ^ α * h ^ (2 - α)) * φ_R := by ring
        _ = 2 * M₀ / h ^ α + 6 * M₀ / h * (h / h ^ α) + 2 * h ^ 2 * φ_R +
            2 * M₀ / h ^ 2 * (h ^ 2 / h ^ α) + h ^ 2 * φ_R := by rw [h1pa, ha2a, h1a, h2a]
        _ = 10 * M₀ / h ^ α + 3 * h ^ 2 * φ_R := by
            field_simp [hh_pos.ne', (Real.rpow_pos_of_pos hh_pos α).ne']; ring
    rwa [hcoeff] at h1
  have hDu_h_rb : ∀ z₁ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) r_b ∩ K) ×ˢ Icc (-r_b ^ 2) 0,
      ∀ z₂ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) r_b ∩ K) ×ˢ Icc (-r_b ^ 2) 0,
      ‖fderiv ℝ (fun y ↦ u y z₁.2) z₁.1 - fderiv ℝ (fun y ↦ u y z₂.2) z₂.1‖ ≤
        H₁ * parabolicDist z₁ z₂ ^ α := fun z₁ hz₁ z₂ hz₂ ↦ by
    have h1 := interp_grad_holder hK_conv hK_cone hK_half (r := r_b) (R := r_c) (h := h) (α := α)
      (M₁ := M₁) (M₂ := M₂) (M_t := M_t)
      (u := u) (Du := fun y s ↦ fderiv ℝ (fun z ↦ u z s) y)
      (D2u := fun y s ↦ fderiv ℝ (fderiv ℝ (fun z ↦ u z s)) y) (ut := fun y s ↦ deriv (u y) s)
      hrb_pos hrb_lt_rc hh_pos hh_le_b hα₀ hα₁ hM₁_nn hM₂_nn hMt_nn
      (fun x hx v hvK hv t ht L hL s hs ↦ hDu_ray hrb_pos (by linarith [hL.2])
        x hx v hvK hv t ht hrb_pos.le (hrb_lt_rc.trans hrc_lt_R).le s hs)
      (fun x hx v hvK hv t ht L hL s hs ↦ hD2u_ray hrb_pos (by linarith [hL.2])
        x hx v v hvK hv t ht hrb_pos.le (hrb_lt_rc.trans hrc_lt_R).le s hs)
      (fun x hx y hy t ht wv θ hθ ↦ by
        have hconv : x + θ • (y - x) ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩ K := by
          have heq : x + θ • (y - x) = (1 - θ) • x + θ • y := by
            rw [smul_sub, sub_smul, one_smul]; abel
          rw [heq]
          have hmem : (1 - θ) • x + θ • y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_b ∩ K :=
            ((convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) r_b).inter hK_conv)
              hx hy (by linarith [hθ.2]) hθ.1 (by ring)
          exact ⟨closedBall_subset_closedBall (hrb_lt_rc.trans hrc_lt_R).le hmem.1, hmem.2⟩
        have hfd2 : HasFDerivAt (fderiv ℝ (fun z ↦ u z t))
            (fderiv ℝ (fderiv ℝ (fun z ↦ u z t)) (x + θ • (y - x))) (x + θ • (y - x)) :=
          (((contDiffAt_space_of_uncurry
            (hu_cd _ hconv t ⟨by nlinarith [ht.1], ht.2⟩)).fderiv_right (m := 2)
            (by decide)).differentiableAt (by decide)).hasFDerivAt
        have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) θ := by
          simpa using ((hasDerivAt_id θ).smul_const (y - x)).const_add x
        have hcomp := (ContinuousLinearMap.apply ℝ ℝ wv).hasFDerivAt.comp (x + θ • (y - x)) hfd2
        exact (hcomp.comp_hasDerivAt θ hline).hasDerivWithinAt)
      (fun x hx s hs ↦ (hut_R x ⟨closedBall_subset_closedBall hrc_lt_R.le hx.1, hx.2⟩
        s ⟨by nlinarith [hs.1], hs.2⟩).mono (Icc_subset_Icc (by nlinarith) le_rfl))
      hDu_rb hD2_rc hut_rc hz₁ hz₂
    have hcoeff : 2 * M₁ / h ^ α + (3 * M₂ + 2 * M_t) * h ^ (1 - α) = H₁ := by
      dsimp only [M₁, M₂, M_t, H₁]
      have h1a : h ^ (1 - α) = h / h ^ α := by rw [Real.rpow_sub hh_pos, Real.rpow_one]
      have hpow1 : h * h ^ α = h ^ (1 + α) := by rw [Real.rpow_add hh_pos, Real.rpow_one]
      have ha1a : h ^ α * h ^ (1 - α) = h := by
        rw [← Real.rpow_add hh_pos, add_sub_cancel, Real.rpow_one]
      have h1pa_div : h ^ (1 + α) / h ^ α = h := by
        rw [← hpow1]; field_simp [(Real.rpow_pos_of_pos hh_pos α).ne']
      calc 2 * (6 * M₀ / h + 2 * h ^ (1 + α) * φ_R) / h ^ α +
            (3 * (4 * M₀ / h ^ 2 + 2 * h ^ α * φ_R) +
              2 * (2 * M₀ / h ^ 2 + h ^ α * φ_R)) * h ^ (1 - α)
          = 12 * M₀ / (h * h ^ α) + 4 * (h ^ (1 + α) / h ^ α) * φ_R +
            16 * M₀ / h ^ 2 * h ^ (1 - α) + 8 * (h ^ α * h ^ (1 - α)) * φ_R := by
              simp only [add_div, mul_div_assoc, div_div]; ring
        _ = 12 * M₀ / h ^ (1 + α) + 4 * h * φ_R +
            16 * M₀ / h ^ 2 * (h / h ^ α) + 8 * h * φ_R := by rw [ha1a, hpow1, h1pa_div, h1a]
        _ = 28 * M₀ / h ^ (1 + α) + 12 * h * φ_R := by
            rw [← hpow1]; field_simp [hh_pos.ne', (Real.rpow_pos_of_pos hh_pos α).ne']; ring
    rwa [hcoeff] at h1
  exact ⟨fun z hz ↦ hDu_rb z.1 hz.1 z.2 hz.2, hu_h_rb, hDu_h_rb⟩

/-- Pure real-number commutator collapse: combines the `Q_{r_b}` sup bound `M_P`, Hölder bound
`H_P`, and slab-extension term `M_P * (16 / δ)^α` into `C_ε * ε * φ_R + C_rem * S / (ε² δ^{2+α})`.
-/
theorem commutator_algebra_collapse {α δ ε N M_c K M₀ M_f H_f φ_R : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1) (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1)
    (hN_nn : 0 ≤ N) (hM_c : 0 ≤ M_c) (hK_ge1 : 1 ≤ K)
    (hM₀ : 0 ≤ M₀) (hMf : 0 ≤ M_f) (hHf : 0 ≤ H_f) (hφR : 0 ≤ φ_R) :
    let h := ε * δ
    let M₁ := 6 * M₀ / h + 2 * h ^ (1 + α) * φ_R
    let H₀ := 10 * M₀ / h ^ α + 3 * h ^ 2 * φ_R
    let H₁ := 28 * M₀ / h ^ (1 + α) + 12 * h * φ_R
    let M_P := M_f + K * M₀ / δ +
      N ^ 2 * M_c * (K * M₀ / δ ^ 2 + 2 * K / δ * M₁) + N * M_c * (K * M₀ / δ)
    let H_P := (H_f + 2 * K / δ ^ α * M_f) +
      (K / δ * H₀ + 2 * K ^ 2 / δ ^ (1 + α) * M₀) +
      N ^ 2 * (M_c * (K / δ ^ 2 * H₀ + 4 * K / δ ^ (2 + α) * M₀ +
          2 * (K / δ * H₁ + K / δ ^ (1 + α) * M₁)) +
        (M_c * (1 + K / δ ^ α)) * (K * M₀ / δ ^ 2 + 2 * K / δ * M₁)) +
      N * (M_c * (K / δ * H₀ + K / δ ^ (1 + α) * M₀) +
        (M_c * (1 + K / δ ^ α)) * (K * M₀ / δ))
    M_P + (H_P + M_P * (16 / δ) ^ α) ≤
      (4000 * (N ^ 2 + N + 1) * (M_c + 1) * K ^ 2) * ε * φ_R +
      (80000 * (N ^ 2 + N + 1) * (M_c + 1) * K ^ 2) * (M₀ + M_f + H_f) /
        (ε ^ 2 * δ ^ (2 + α)) := by
  intro h M₁ H₀ H₁ M_P H_P
  let D : ℝ := ε ^ 2 * δ ^ (2 + α)
  let S : ℝ := M₀ + M_f + H_f
  have hD_pos : 0 < D := by positivity
  have hS_nn : 0 ≤ S := by positivity
  have hK_le_K2 : K ≤ K ^ 2 := by nlinarith
  have hMP_nn : 0 ≤ M_P := by positivity
  have hdiv_pow_le : ∀ {x p q : ℝ}, 0 < x → x ≤ 1 → p ≤ q → 1 / x ^ p ≤ 1 / x ^ q := by
    intro x p q hx hx1 hpq
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hx q)
      (Real.rpow_le_rpow_of_exponent_ge hx hx1 hpq)
  have h1_div_D : ∀ {p q : ℝ}, 0 ≤ p → p ≤ 2 → 0 ≤ q → q ≤ 2 + α →
      1 / (ε ^ p * δ ^ q) ≤ 1 / D := by
    intro p q _ hp2 _ hq2
    dsimp only [D]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hε2 : ε ^ 2 ≤ ε ^ p := by
      have h1 := Real.rpow_le_rpow_of_exponent_ge hε_pos hε_le1 hp2
      rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
    exact mul_le_mul hε2 (Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le1 hq2)
      (by positivity) (by positivity)
  have hδ_div : ∀ {p : ℝ}, 0 ≤ p → p ≤ 2 + α → 1 / δ ^ p ≤ 1 / D := by
    intro p hp0 hp2
    simpa [Real.rpow_zero] using h1_div_D (p := 0) (q := p) le_rfl (by norm_num) hp0 hp2
  have hS_d : ∀ {p : ℝ}, 0 ≤ p → p ≤ 2 + α → S / δ ^ p ≤ S / D := by
    intro p hp0 hp2
    rw [div_eq_mul_one_div S, div_eq_mul_one_div S]
    exact mul_le_mul_of_nonneg_left (hδ_div hp0 hp2) hS_nn
  have hM0_d : ∀ {p : ℝ}, 0 ≤ p → p ≤ 2 + α → M₀ / δ ^ p ≤ S / D := by
    intro p hp0 hp2
    exact (div_le_div_of_nonneg_right (by dsimp only [S]; linarith)
      (Real.rpow_nonneg hδ_pos.le p)).trans (hS_d hp0 hp2)
  have hMf_d : ∀ {p : ℝ}, 0 ≤ p → p ≤ 2 + α → M_f / δ ^ p ≤ S / D := by
    intro p hp0 hp2
    exact (div_le_div_of_nonneg_right (by dsimp only [S]; linarith)
      (Real.rpow_nonneg hδ_pos.le p)).trans (hS_d hp0 hp2)
  have hHf_D : H_f ≤ S / D := by
    have h1 : 1 ≤ 1 / D := by simpa [Real.rpow_zero] using hδ_div (p := 0) le_rfl (by positivity)
    calc H_f ≤ S := by dsimp only [S]; linarith
      _ ≤ S * (1 / D) := le_mul_of_one_le_right hS_nn h1
      _ = S / D := by ring
  have hpow1a : δ * δ ^ α = δ ^ (1 + α) := by rw [Real.rpow_add hδ_pos, Real.rpow_one]
  have hpow2a : δ ^ 2 * δ ^ α = δ ^ (2 + α) := by
    rw [Real.rpow_add hδ_pos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hM1_over_d1a : M₁ / δ ^ (1 + α) ≤ 6 * (S / D) + 2 * (ε * φ_R) := by
    dsimp only [M₁, h]
    rw [add_div, Real.mul_rpow hε_pos.le hδ_pos.le]
    have ht1 : 6 * M₀ / (ε * δ) / δ ^ (1 + α) ≤ 6 * (S / D) := by
      have heq : 6 * M₀ / (ε * δ) / δ ^ (1 + α) = 6 * M₀ * (1 / (ε ^ (1 : ℝ) * δ ^ (2 + α))) := by
        rw [Real.rpow_one, ← hpow1a, ← hpow2a]
        field_simp [hε_pos.ne', hδ_pos.ne', (Real.rpow_pos_of_pos hδ_pos α).ne']
      rw [heq]
      calc 6 * M₀ * (1 / (ε ^ (1 : ℝ) * δ ^ (2 + α))) ≤ 6 * S * (1 / D) :=
            mul_le_mul (by dsimp only [S]; linarith)
              (h1_div_D (by norm_num) (by norm_num) (by positivity) le_rfl)
              (by positivity) (by positivity)
        _ = 6 * (S / D) := by ring
    have ht2 : 2 * (ε ^ (1 + α) * δ ^ (1 + α)) * φ_R / δ ^ (1 + α) ≤ 2 * (ε * φ_R) := by
      have heq : 2 * (ε ^ (1 + α) * δ ^ (1 + α)) * φ_R / δ ^ (1 + α) = 2 * ε ^ (1 + α) * φ_R := by
        field_simp [(Real.rpow_pos_of_pos hδ_pos (1 + α)).ne']
      rw [heq]
      have hεp : ε ^ (1 + α) ≤ ε := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge hε_pos hε_le1 (show (1 : ℝ) ≤ 1 + α by linarith)
      calc 2 * ε ^ (1 + α) * φ_R ≤ 2 * ε * φ_R :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεp zero_le_two) hφR
        _ = 2 * (ε * φ_R) := by ring
    exact add_le_add ht1 ht2
  have hH0_over_d2 : H₀ / δ ^ 2 ≤ 10 * (S / D) + 3 * (ε * φ_R) := by
    dsimp only [H₀, h]
    rw [add_div, Real.mul_rpow hε_pos.le hδ_pos.le]
    have ht1 : 10 * M₀ / (ε ^ α * δ ^ α) / δ ^ 2 ≤ 10 * (S / D) := by
      have heq : 10 * M₀ / (ε ^ α * δ ^ α) / δ ^ 2 = 10 * M₀ * (1 / (ε ^ α * δ ^ (2 + α))) := by
        rw [← hpow2a]; field_simp [hδ_pos.ne', (Real.rpow_pos_of_pos hε_pos α).ne',
          (Real.rpow_pos_of_pos hδ_pos α).ne']
      rw [heq]
      calc 10 * M₀ * (1 / (ε ^ α * δ ^ (2 + α))) ≤ 10 * S * (1 / D) :=
            mul_le_mul (by dsimp only [S]; linarith)
              (h1_div_D hα₀ (by linarith) (by positivity) le_rfl) (by positivity) (by positivity)
        _ = 10 * (S / D) := by ring
    have ht2 : 3 * (ε * δ) ^ 2 * φ_R / δ ^ 2 ≤ 3 * (ε * φ_R) := by
      have heq : 3 * (ε * δ) ^ 2 * φ_R / δ ^ 2 = 3 * (ε * ε) * φ_R := by
        field_simp [hδ_pos.ne']
      have hε2 : ε * ε ≤ ε := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hε_le1 hε_pos.le
      rw [heq]
      calc 3 * (ε * ε) * φ_R ≤ 3 * ε * φ_R :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε2 (by norm_num)) hφR
        _ = 3 * (ε * φ_R) := by ring
    exact add_le_add ht1 ht2
  have hH0_over_d1 : H₀ / δ ≤ 10 * (S / D) + 3 * (ε * φ_R) := by
    refine (?_ : H₀ / δ ≤ H₀ / δ ^ 2).trans hH0_over_d2
    rw [div_le_div_iff₀ hδ_pos (sq_pos_of_pos hδ_pos)]
    have hδ2 : δ ^ 2 ≤ δ := by
      rw [sq]; simpa only [mul_one] using mul_le_mul_of_nonneg_left hδ_le1 hδ_pos.le
    exact mul_le_mul_of_nonneg_left hδ2 (by positivity)
  have hH1_over_d1 : H₁ / δ ≤ 28 * (S / D) + 12 * (ε * φ_R) := by
    dsimp only [H₁, h]
    rw [add_div, Real.mul_rpow hε_pos.le hδ_pos.le]
    have ht1 : 28 * M₀ / (ε ^ (1 + α) * δ ^ (1 + α)) / δ ≤ 28 * (S / D) := by
      have heq : 28 * M₀ / (ε ^ (1 + α) * δ ^ (1 + α)) / δ =
          28 * M₀ * (1 / (ε ^ (1 + α) * δ ^ (2 + α))) := by
        rw [← hpow1a, ← hpow2a]
        field_simp [hδ_pos.ne', (Real.rpow_pos_of_pos hε_pos (1 + α)).ne',
          (Real.rpow_pos_of_pos hδ_pos α).ne']
      rw [heq]
      calc 28 * M₀ * (1 / (ε ^ (1 + α) * δ ^ (2 + α))) ≤ 28 * S * (1 / D) :=
            mul_le_mul (by dsimp only [S]; linarith)
              (h1_div_D (by positivity) (by linarith) (by positivity) le_rfl)
              (by positivity) (by positivity)
        _ = 28 * (S / D) := by ring
    have ht2 : 12 * (ε * δ) * φ_R / δ = 12 * (ε * φ_R) := by field_simp [hδ_pos.ne']
    rw [ht2]
    exact add_le_add ht1 le_rfl
  have h16α : (16 / δ) ^ α ≤ 16 / δ ^ α := by
    rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 16) hδ_pos.le]
    exact div_le_div_of_nonneg_right
      (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num) hα₁)
      (Real.rpow_nonneg hδ_pos.le _)
  have h1_le_16 : (1 : ℝ) ≤ 16 / δ ^ α := by
    rw [one_le_div (Real.rpow_pos_of_pos hδ_pos _)]
    calc δ ^ α ≤ 1 ^ α := Real.rpow_le_rpow hδ_pos.le hδ_le1 hα₀
      _ = 1 := Real.one_rpow _
      _ ≤ 16 := by norm_num
  have hMP_comb : M_P + M_P * (16 / δ) ^ α ≤ 32 * (M_P / δ ^ α) := by
    calc M_P + M_P * (16 / δ) ^ α ≤ M_P * (16 / δ ^ α) + M_P * (16 / δ ^ α) :=
          add_le_add (le_mul_of_one_le_right hMP_nn h1_le_16)
            (mul_le_mul_of_nonneg_left h16α hMP_nn)
      _ = 32 * (M_P / δ ^ α) := by ring
  let W : ℝ := (N ^ 2 + N + 1) * (M_c + 1) * K ^ 2
  have hW_nn : 0 ≤ W := by positivity
  have hE_nn : 0 ≤ ε * φ_R := by positivity
  have hSD_nn : 0 ≤ S / D := by positivity
  have h1_le_N : 1 ≤ N ^ 2 + N + 1 := by linarith [sq_nonneg N]
  have h1_le_NM : 1 ≤ (N ^ 2 + N + 1) * (M_c + 1) := by
    simpa only [one_mul] using mul_le_mul h1_le_N (by linarith) zero_le_one (by positivity)
  have h1_le_K2 : 1 ≤ K ^ 2 := hK_ge1.trans hK_le_K2
  have h1_W : 1 ≤ W := by
    dsimp only [W]
    simpa only [one_mul] using mul_le_mul h1_le_NM h1_le_K2 zero_le_one (by positivity)
  have hK2_W : K ^ 2 ≤ W := by
    dsimp only [W]
    exact le_mul_of_one_le_left (sq_nonneg K) h1_le_NM
  have hK_W : K ≤ W := hK_le_K2.trans hK2_W
  have hN2McK2_W : N ^ 2 * M_c * K ^ 2 ≤ W := by
    dsimp only [W]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith) (by linarith) hM_c (by positivity)) (sq_nonneg K)
  have hNMcK2_W : N * M_c * K ^ 2 ≤ W := by
    dsimp only [W]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith [sq_nonneg N]) (by linarith) hM_c (by positivity)) (sq_nonneg K)
  have hN2McK_W : N ^ 2 * M_c * K ≤ W :=
    (mul_le_mul_of_nonneg_left hK_le_K2 (by positivity)).trans hN2McK2_W
  have hNMcK_W : N * M_c * K ≤ W :=
    (mul_le_mul_of_nonneg_left hK_le_K2 (by positivity)).trans hNMcK2_W
  have hMP_over_da : M_P / δ ^ α ≤ 4 * W * (ε * φ_R) + 16 * W * (S / D) := by
    have h1 : M_f / δ ^ α ≤ S / D := hMf_d hα₀ (by linarith)
    have h2 : K * M₀ / δ / δ ^ α ≤ K * (S / D) := by
      rw [div_div, hpow1a, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hM0_d (by positivity) (by linarith)) (by positivity)
    have h3 : K * M₀ / δ ^ 2 / δ ^ α ≤ K * (S / D) := by
      rw [div_div, hpow2a, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hM0_d (by positivity) le_rfl) (by positivity)
    have h4 : 2 * K / δ * M₁ / δ ^ α ≤ 2 * K * (6 * (S / D) + 2 * (ε * φ_R)) := by
      have heq : 2 * K / δ * M₁ / δ ^ α = 2 * K * (M₁ / δ ^ (1 + α)) := by
        rw [← hpow1a]; field_simp [hδ_pos.ne', (Real.rpow_pos_of_pos hδ_pos α).ne']
      rw [heq]; exact mul_le_mul_of_nonneg_left hM1_over_d1a (by positivity)
    dsimp only [M_P]; rw [add_div, add_div, add_div]
    have hN2 : N ^ 2 * M_c * (K * M₀ / δ ^ 2 + 2 * K / δ * M₁) / δ ^ α ≤
        W * (13 * (S / D) + 4 * (ε * φ_R)) := by
      rw [mul_div_assoc, add_div]
      have h1' : K * M₀ / δ ^ 2 / δ ^ α + 2 * K / δ * M₁ / δ ^ α ≤
          K * (13 * (S / D) + 4 * (ε * φ_R)) :=
        (add_le_add h3 h4).trans_eq (by ring)
      calc N ^ 2 * M_c * (K * M₀ / δ ^ 2 / δ ^ α + 2 * K / δ * M₁ / δ ^ α)
          ≤ N ^ 2 * M_c * (K * (13 * (S / D) + 4 * (ε * φ_R))) :=
            mul_le_mul_of_nonneg_left h1' (by positivity)
        _ = (N ^ 2 * M_c * K) * (13 * (S / D) + 4 * (ε * φ_R)) := by ring
        _ ≤ W * (13 * (S / D) + 4 * (ε * φ_R)) :=
            mul_le_mul_of_nonneg_right hN2McK_W (by positivity)
    have hN1 : N * M_c * (K * M₀ / δ) / δ ^ α ≤ W * (S / D) := by
      rw [mul_div_assoc]
      calc N * M_c * (K * M₀ / δ / δ ^ α) ≤ N * M_c * (K * (S / D)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (N * M_c * K) * (S / D) := by ring
        _ ≤ W * (S / D) := mul_le_mul_of_nonneg_right hNMcK_W hSD_nn
    have h1W : M_f / δ ^ α ≤ W * (S / D) := h1.trans (le_mul_of_one_le_left hSD_nn h1_W)
    have h2W : K * M₀ / δ / δ ^ α ≤ W * (S / D) := h2.trans (mul_le_mul_of_nonneg_right hK_W hSD_nn)
    calc M_f / δ ^ α + K * M₀ / δ / δ ^ α +
          N ^ 2 * M_c * (K * M₀ / δ ^ 2 + 2 * K / δ * M₁) / δ ^ α +
          N * M_c * (K * M₀ / δ) / δ ^ α
        ≤ W * (S / D) + W * (S / D) + W * (13 * (S / D) + 4 * (ε * φ_R)) + W * (S / D) :=
          add_le_add (add_le_add (add_le_add h1W h2W) hN2) hN1
      _ = 4 * W * (ε * φ_R) + 16 * W * (S / D) := by ring
  have hHP_le : H_P ≤ 64 * W * (ε * φ_R) + 256 * W * (S / D) := by
    have h1K : 1 + K / δ ^ α ≤ 2 * K / δ ^ α := by
      have h1a : (1 : ℝ) ≤ 1 / δ ^ α := by
        rw [one_le_div (Real.rpow_pos_of_pos hδ_pos _)]
        simpa only [Real.one_rpow] using Real.rpow_le_rpow hδ_pos.le hδ_le1 hα₀
      have h1b : (1 : ℝ) ≤ K / δ ^ α :=
        h1a.trans (div_le_div_of_nonneg_right hK_ge1 (Real.rpow_nonneg hδ_pos.le _))
      have h2K : 2 * K / δ ^ α = K / δ ^ α + K / δ ^ α := by ring
      linarith
    have hA1 : H_f + 2 * K / δ ^ α * M_f ≤ 3 * K ^ 2 * (S / D) := by
      have h1 : 2 * K / δ ^ α * M_f = 2 * K * (M_f / δ ^ α) := by ring
      rw [h1]
      have b1 := mul_le_mul_of_nonneg_left (hMf_d hα₀ (by linarith)) (by positivity : 0 ≤ 2 * K)
      have b2 : H_f ≤ K ^ 2 * (S / D) := hHf_D.trans (le_mul_of_one_le_left hSD_nn h1_le_K2)
      have b3 : 2 * K * (S / D) ≤ 2 * K ^ 2 * (S / D) :=
        mul_le_mul_of_nonneg_right (by linarith) hSD_nn
      linarith
    have hA2 : K / δ * H₀ + 2 * K ^ 2 / δ ^ (1 + α) * M₀ ≤
        12 * K ^ 2 * (S / D) + 3 * K ^ 2 * (ε * φ_R) := by
      have h1 : K / δ * H₀ = K * (H₀ / δ) := by ring
      have h2 : 2 * K ^ 2 / δ ^ (1 + α) * M₀ = 2 * K ^ 2 * (M₀ / δ ^ (1 + α)) := by ring
      rw [h1, h2]
      have b1 := (mul_le_mul_of_nonneg_left hH0_over_d1 (by positivity : 0 ≤ K)).trans
        (mul_le_mul_of_nonneg_right hK_le_K2 (by positivity))
      have b2 := mul_le_mul_of_nonneg_left (hM0_d (p := 1 + α) (by positivity) (by linarith))
        (by positivity : 0 ≤ 2 * K ^ 2)
      exact (add_le_add b1 b2).trans_eq (by ring)
    have hA3_1 : K / δ ^ 2 * H₀ + 4 * K / δ ^ (2 + α) * M₀ +
        2 * (K / δ * H₁ + K / δ ^ (1 + α) * M₁) ≤
        82 * K ^ 2 * (S / D) + 31 * K ^ 2 * (ε * φ_R) := by
      have h1 : K / δ ^ 2 * H₀ = K * (H₀ / δ ^ 2) := by ring
      have h2 : 4 * K / δ ^ (2 + α) * M₀ = 4 * K * (M₀ / δ ^ (2 + α)) := by ring
      have h3 : K / δ * H₁ = K * (H₁ / δ) := by ring
      have h4 : K / δ ^ (1 + α) * M₁ = K * (M₁ / δ ^ (1 + α)) := by ring
      rw [h1, h2, h3, h4]
      have b1 := mul_le_mul_of_nonneg_left hH0_over_d2 (by positivity : 0 ≤ K)
      have b2 := mul_le_mul_of_nonneg_left (hM0_d (p := 2 + α) (by positivity) le_rfl)
        (by positivity : 0 ≤ 4 * K)
      have b3 := mul_le_mul_of_nonneg_left hH1_over_d1 (by positivity : 0 ≤ K)
      have b4 := mul_le_mul_of_nonneg_left hM1_over_d1a (by positivity : 0 ≤ K)
      have hsum : K * (H₀ / δ ^ 2) + 4 * K * (M₀ / δ ^ (2 + α)) +
          2 * (K * (H₁ / δ) + K * (M₁ / δ ^ (1 + α))) ≤
          K * (82 * (S / D) + 31 * (ε * φ_R)) := by
        have h34 := mul_le_mul_of_nonneg_left (add_le_add b3 b4) zero_le_two
        exact (add_le_add (add_le_add b1 b2) h34).trans_eq (by ring)
      exact hsum.trans ((mul_le_mul_of_nonneg_right hK_le_K2 (by positivity)).trans_eq (by ring))
    have hA3_2 : (1 + K / δ ^ α) * (K * M₀ / δ ^ 2 + 2 * K / δ * M₁) ≤
        26 * K ^ 2 * (S / D) + 8 * K ^ 2 * (ε * φ_R) := by
      refine (mul_le_mul_of_nonneg_right h1K (by positivity)).trans ?_
      have heq : 2 * K / δ ^ α * (K * M₀ / δ ^ 2 + 2 * K / δ * M₁) =
          2 * K ^ 2 * (M₀ / δ ^ (2 + α)) + 4 * K ^ 2 * (M₁ / δ ^ (1 + α)) := by
        rw [← hpow2a, ← hpow1a]
        field_simp [hδ_pos.ne', (Real.rpow_pos_of_pos hδ_pos α).ne']; ring
      rw [heq]
      have b1 := mul_le_mul_of_nonneg_left (hM0_d (p := 2 + α) (by positivity) le_rfl)
        (by positivity : 0 ≤ 2 * K ^ 2)
      have b2 := mul_le_mul_of_nonneg_left hM1_over_d1a (by positivity : 0 ≤ 4 * K ^ 2)
      exact (add_le_add b1 b2).trans_eq (by ring)
    have hA4_1 : K / δ * H₀ + K / δ ^ (1 + α) * M₀ ≤
        11 * K ^ 2 * (S / D) + 3 * K ^ 2 * (ε * φ_R) := by
      have h1 : K / δ * H₀ = K * (H₀ / δ) := by ring
      have h2 : K / δ ^ (1 + α) * M₀ = K * (M₀ / δ ^ (1 + α)) := by ring
      rw [h1, h2]
      have b1 := mul_le_mul_of_nonneg_left hH0_over_d1 (by positivity : 0 ≤ K)
      have b2 := mul_le_mul_of_nonneg_left (hM0_d (p := 1 + α) (by positivity) (by linarith))
        (by positivity : 0 ≤ K)
      have hsum : K * (H₀ / δ) + K * (M₀ / δ ^ (1 + α)) ≤ K * (11 * (S / D) + 3 * (ε * φ_R)) :=
        (add_le_add b1 b2).trans_eq (by ring)
      exact hsum.trans ((mul_le_mul_of_nonneg_right hK_le_K2 (by positivity)).trans_eq (by ring))
    have hA4_2 : (1 + K / δ ^ α) * (K * M₀ / δ) ≤ 2 * K ^ 2 * (S / D) := by
      refine (mul_le_mul_of_nonneg_right h1K (by positivity)).trans ?_
      have heq : 2 * K / δ ^ α * (K * M₀ / δ) = 2 * K ^ 2 * (M₀ / δ ^ (1 + α)) := by
        rw [← hpow1a]; field_simp [hδ_pos.ne', (Real.rpow_pos_of_pos hδ_pos α).ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_left (hM0_d (p := 1 + α) (by positivity) (by linarith))
        (by positivity : 0 ≤ 2 * K ^ 2)
    have hT3 : N ^ 2 * (M_c * (K / δ ^ 2 * H₀ + 4 * K / δ ^ (2 + α) * M₀ +
            2 * (K / δ * H₁ + K / δ ^ (1 + α) * M₁)) +
          (M_c * (1 + K / δ ^ α)) * (K * M₀ / δ ^ 2 + 2 * K / δ * M₁)) ≤
        W * (108 * (S / D) + 39 * (ε * φ_R)) := by
      rw [mul_assoc M_c (1 + K / δ ^ α), ← mul_add M_c]
      calc N ^ 2 * (M_c * _)
          ≤ N ^ 2 * (M_c * ((82 * K ^ 2 * (S / D) + 31 * K ^ 2 * (ε * φ_R)) +
              (26 * K ^ 2 * (S / D) + 8 * K ^ 2 * (ε * φ_R)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hA3_1 hA3_2) hM_c)
              (sq_nonneg N)
        _ = (N ^ 2 * M_c * K ^ 2) * (108 * (S / D) + 39 * (ε * φ_R)) := by ring
        _ ≤ W * (108 * (S / D) + 39 * (ε * φ_R)) :=
            mul_le_mul_of_nonneg_right hN2McK2_W (by positivity)
    have hT4 : N * (M_c * (K / δ * H₀ + K / δ ^ (1 + α) * M₀) +
          (M_c * (1 + K / δ ^ α)) * (K * M₀ / δ)) ≤
        W * (13 * (S / D) + 3 * (ε * φ_R)) := by
      rw [mul_assoc M_c (1 + K / δ ^ α), ← mul_add M_c]
      calc N * (M_c * _)
          ≤ N * (M_c * ((11 * K ^ 2 * (S / D) + 3 * K ^ 2 * (ε * φ_R)) + 2 * K ^ 2 * (S / D))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (add_le_add hA4_1 hA4_2) hM_c) hN_nn
        _ = (N * M_c * K ^ 2) * (13 * (S / D) + 3 * (ε * φ_R)) := by ring
        _ ≤ W * (13 * (S / D) + 3 * (ε * φ_R)) :=
            mul_le_mul_of_nonneg_right hNMcK2_W (by positivity)
    have hT12 : (H_f + 2 * K / δ ^ α * M_f) + (K / δ * H₀ + 2 * K ^ 2 / δ ^ (1 + α) * M₀) ≤
        W * (15 * (S / D) + 3 * (ε * φ_R)) := by
      calc _ ≤ 3 * K ^ 2 * (S / D) + (12 * K ^ 2 * (S / D) + 3 * K ^ 2 * (ε * φ_R)) :=
            add_le_add hA1 hA2
        _ = K ^ 2 * (15 * (S / D) + 3 * (ε * φ_R)) := by ring
        _ ≤ W * (15 * (S / D) + 3 * (ε * φ_R)) := mul_le_mul_of_nonneg_right hK2_W (by positivity)
    dsimp only [H_P]
    calc _ ≤ W * (15 * (S / D) + 3 * (ε * φ_R)) + W * (108 * (S / D) + 39 * (ε * φ_R)) +
            W * (13 * (S / D) + 3 * (ε * φ_R)) := add_le_add (add_le_add hT12 hT3) hT4
      _ = 45 * (W * (ε * φ_R)) + 136 * (W * (S / D)) := by ring
      _ ≤ 64 * (W * (ε * φ_R)) + 256 * (W * (S / D)) :=
          add_le_add (mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hW_nn hE_nn))
            (mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hW_nn hSD_nn))
      _ = 64 * W * (ε * φ_R) + 256 * W * (S / D) := by ring
  have h1 : M_P + (H_P + M_P * (16 / δ) ^ α) = (M_P + M_P * (16 / δ) ^ α) + H_P := by ring
  rw [h1]
  calc (M_P + M_P * (16 / δ) ^ α) + H_P
      ≤ 32 * (M_P / δ ^ α) + H_P := add_le_add hMP_comb le_rfl
    _ ≤ 32 * (4 * W * (ε * φ_R) + 16 * W * (S / D)) + (64 * W * (ε * φ_R) + 256 * W * (S / D)) :=
        add_le_add (mul_le_mul_of_nonneg_left hMP_over_da (by norm_num)) hHP_le
    _ = 192 * (W * (ε * φ_R)) + 768 * (W * (S / D)) := by ring
    _ ≤ 4000 * (W * (ε * φ_R)) + 80000 * (W * (S / D)) :=
        add_le_add (mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hW_nn hE_nn))
          (mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hW_nn hSD_nn))
    _ = (4000 * (N ^ 2 + N + 1) * (M_c + 1) * K ^ 2) * ε * φ_R +
        (80000 * (N ^ 2 + N + 1) * (M_c + 1) * K ^ 2) * (M₀ + M_f + H_f) /
          (ε ^ 2 * δ ^ (2 + α)) := by dsimp only [W, S, D]; ring

end LocalizationHelpers

end TauCeti.PDE
