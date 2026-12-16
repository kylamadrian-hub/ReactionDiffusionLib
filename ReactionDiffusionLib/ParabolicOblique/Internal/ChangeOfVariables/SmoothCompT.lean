/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.TimeMap
public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.SmoothComp

/-!
# Chain rule for `φ ∘ Ψ`, `Ψ(t, x) = (t, Φ(t, x))` time-dependent

Time-dependent change of variables. For a family `Φ` with `IsC11Family Φ DΦ Φt K L M H` and a real
`C²` function `φ` vanishing outside a ball, `g = φ ∘ Ψ ∈ W^{1,2}_p(Ω)` for every `Ω`
(`isW12pSobolev_comp_timeMap_of_contDiff`), with

* `∂_t g = Dφ(Ψ)(1, ∂_tΦ)` (`compDTT`, the drift term; defined almost everywhere),
* `D_i g = Dφ(Ψ)(0, D_xΦ e_i)` (`compDXT`),
* `D_j D_i g = D²φ(Ψ)((0, D_xΦ e_j), (0, D_xΦ e_i)) + Dφ(Ψ)(0, D_x²Φ(e_j, e_i))` (`compDXXT`).

`g` is only Lipschitz in `t`, which is all `isW12pSobolev_of_lineLip` needs.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Definition 2.2.1.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables

open MeasureTheory Filter Topology Set Function ContinuousLinearMap Metric
  ReactionDiffusionLib.Krylov ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open scoped ENNReal NNReal

variable {d : ℕ}

/-- `∂_t (φ ∘ Ψ) = Dφ(Ψ)(1, ∂_tΦ)`. -/
noncomputable def compDTT (φ : ℝ × (Fin d → ℝ) → ℝ) (Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (z : ℝ × (Fin d → ℝ)) : ℝ :=
  fderiv ℝ φ (timeMap Φ z) ((1 : ℝ), Φt z.1 z.2)

/-- `D_i (φ ∘ Ψ) = Dφ(Ψ)(0, D_xΦ e_i)`. -/
noncomputable def compDXT (φ : ℝ × (Fin d → ℝ) → ℝ) (Φ : ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (i : Fin d)
    (z : ℝ × (Fin d → ℝ)) : ℝ :=
  fderiv ℝ φ (timeMap Φ z) ((0 : ℝ), DΦ z.1 z.2 (Pi.single i 1))

/-- `D_j D_i (φ ∘ Ψ)`. -/
noncomputable def compDXXT (φ : ℝ × (Fin d → ℝ) → ℝ) (Φ : ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (i j : Fin d)
    (z : ℝ × (Fin d → ℝ)) : ℝ :=
  fderiv ℝ (fderiv ℝ φ) (timeMap Φ z) ((0 : ℝ), DΦ z.1 z.2 (Pi.single j 1))
      ((0 : ℝ), DΦ z.1 z.2 (Pi.single i 1)) +
    fderiv ℝ φ (timeMap Φ z)
      ((0 : ℝ), fderiv ℝ (DΦ z.1) z.2 (Pi.single j 1) (Pi.single i 1))

theorem timeMap_add_dirT (Φ : ℝ → (Fin d → ℝ) → Fin d → ℝ) (z : ℝ × (Fin d → ℝ)) (h : ℝ) :
    timeMap Φ (z + h • dirT) = (z.1 + h, Φ (z.1 + h) z.2) := by
  simp [timeMap, dirT]

theorem timeMap_add_dirX (Φ : ℝ → (Fin d → ℝ) → Fin d → ℝ) (z : ℝ × (Fin d → ℝ)) (j : Fin d)
    (h : ℝ) : timeMap Φ (z + h • dirX j) = (z.1, Φ z.1 (z.2 + h • Pi.single j 1)) := by
  simp [timeMap, dirX]

theorem fst_add_dirX (z : ℝ × (Fin d → ℝ)) (j : Fin d) (h : ℝ) :
    (z + h • dirX j).1 = z.1 := by
  simp [dirX]

/-- **Chain rule for `φ ∘ Ψ`, time-dependent `Ψ`.** -/
theorem isW12pSobolev_comp_timeMap_of_contDiff {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    (Ω : Set (ℝ × (Fin d → ℝ))) {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ) {R₀ : ℝ}
    (hφR : ∀ y, R₀ < ‖y‖ → φ y = 0) {Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M H : ℝ}
    (hfam : IsC11Family Φ DΦ Φt K L M H) :
    IsW12pSobolev p Ω (fun z => (φ (timeMap Φ z) : ℂ)) (fun z => (compDTT φ Φ Φt z : ℂ))
      (fun i z => (compDXT φ Φ DΦ i z : ℂ)) (fun i j z => (compDXXT φ Φ DΦ i j z : ℂ)) := by
  have hΦ := hfam.hasFDerivAt
  have hDΦ := hfam.lipschitz_deriv
  have hM := hfam.norm_deriv_le
  have := isAddHaarMeasure_volume_prod (d := d)
  -- regularity and bounds for `φ`
  have hφd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφ1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (m := 1) (by norm_num)
  have hφ1d : Differentiable ℝ (fderiv ℝ φ) := hφ1.differentiable one_ne_zero
  have hφ2c : Continuous (fderiv ℝ (fderiv ℝ φ)) := hφ1.continuous_fderiv one_ne_zero
  have hcs : HasCompactSupport φ := HasCompactSupport.intro (isCompact_closedBall 0 R₀)
    fun z hz => hφR z (by rw [mem_closedBall, dist_zero_right, not_le] at hz; exact hz)
  obtain ⟨M₀, hM₀⟩ := hφd.continuous.bounded_above_of_compact_support hcs
  obtain ⟨M₁, hM₁⟩ := hφ1.continuous.bounded_above_of_compact_support (hcs.fderiv (𝕜 := ℝ))
  obtain ⟨M₂, hM₂⟩ := hφ2c.bounded_above_of_compact_support
    ((hcs.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ))
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0)
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0)
  have hM0 : 0 ≤ M := hfam.M_nonneg
  have hH0 : 0 ≤ H := hfam.H_nonneg
  have hφlip : ∀ a b, |φ a - φ b| ≤ M₁ * ‖a - b‖ := fun a b => by
    rw [← Real.norm_eq_abs]
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hφd x)
      (fun x _ => hM₁ x) (mem_univ _) (mem_univ _)
  have hφ1lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M₂ * ‖a - b‖ := fun a b =>
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hφ1d x)
      (fun x _ => hM₂ x) (mem_univ _) (mem_univ _)
  have hΦlip : ∀ t a b, ‖Φ t a - Φ t b‖ ≤ M * ‖a - b‖ := hfam.norm_sub_le
  have hDΦc : Continuous fun z : ℝ × (Fin d → ℝ) => DΦ z.1 z.2 := hfam.continuous_deriv
  have hΨc : Continuous (timeMap Φ) := hfam.continuous_timeMap
  have hD2b : ∀ t x, ‖fderiv ℝ (DΦ t) x‖ ≤ K := fun t x =>
    norm_fderiv_le_of_lipschitz ℝ (hDΦ t)
  -- vectors
  have hV : ∀ t x i, ‖(((0 : ℝ), DΦ t x (Pi.single i 1)) : ℝ × (Fin d → ℝ))‖ ≤ M :=
    fun t x i => by
      rw [norm_zero_prod]
      exact ((DΦ t x).le_opNorm _).trans ((mul_le_mul (hM t x) (norm_single_le i)
        (norm_nonneg _) hM0).trans (le_of_eq (mul_one M)))
  have hW : ∀ t x i j, ‖(((0 : ℝ), fderiv ℝ (DΦ t) x (Pi.single j 1) (Pi.single i 1)) :
      ℝ × (Fin d → ℝ))‖ ≤ K := fun t x i j => by
    rw [norm_zero_prod]
    refine ((fderiv ℝ (DΦ t) x (Pi.single j 1)).le_opNorm _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) (norm_single_le i)).trans ?_
    exact ((fderiv ℝ (DΦ t) x).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (norm_single_le j)).trans (hD2b t x))
  have hTv : ∀ z : ℝ × (Fin d → ℝ),
      ‖(((1 : ℝ), Φt z.1 z.2) : ℝ × (Fin d → ℝ))‖ ≤ max 1 H := fun z => by
    rw [Prod.norm_def, norm_one]
    exact max_le_max le_rfl (hfam.norm_time_le _ _)
  -- the support
  obtain ⟨R, hfar⟩ := hfam.exists_far R₀
  have hd1far : ∀ y, R₀ < ‖y‖ → fderiv ℝ φ y = 0 := fun y hy => fderiv_eq_zero_of_far' hφR hy
  have hd2far : ∀ y, R₀ < ‖y‖ → fderiv ℝ (fderiv ℝ φ) y = 0 := fun y hy =>
    fderiv_eq_zero_of_far' hd1far hy
  -- the a.e. differentiability of `DΦ` (Rademacher)
  have hrad' : ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
      DifferentiableAt ℝ (DΦ z.1) z.2 := by
    have hmeas : MeasurableSet {q : ℝ × (Fin d → ℝ) | DifferentiableAt ℝ (DΦ q.1) q.2} :=
      measurableSet_of_differentiableAt_with_param ℝ (f := DΦ) hDΦc
    rw [Measure.volume_eq_prod]
    exact (Measure.ae_prod_mem_iff_ae_ae_mem hmeas).2
      (Eventually.of_forall fun t => (hDΦ t).ae_differentiableAt)
  -- the common bound
  set B : ℝ := max (max (max M₀ (M₁ * M)) (M₁ * max 1 H)) (M₂ * M * M + M₁ * K) with hB_def
  have hB1 : M₀ ≤ B := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hB2 : M₁ * M ≤ B := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hB3 : M₁ * max 1 H ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hB4 : M₂ * M * M + M₁ * K ≤ B := le_max_right _ _
  have hB0 : 0 ≤ B := (mul_nonneg hM₁0 hM0).trans hB2
  have happ : ∀ (A : ℝ × (Fin d → ℝ) →L[ℝ] ℝ) (v : ℝ × (Fin d → ℝ)) (c₁ c₂ : ℝ),
      ‖A‖ ≤ c₁ → ‖v‖ ≤ c₂ → 0 ≤ c₁ → |A v| ≤ c₁ * c₂ := fun A v c₁ c₂ hA hv hc₁ => by
    rw [← Real.norm_eq_abs]
    exact (A.le_opNorm v).trans (mul_le_mul hA hv (norm_nonneg _) hc₁)
  refine isW12pSobolev_of_lineLip hp1 hp Ω (B := B) (R := R) hB0
    (hφd.continuous.comp hΨc) (fun i => ?_) ?_ (fun i j => ?_) (fun z => ?_) (fun z => ?_)
    (fun i z => ?_) (fun i j z => ?_) (fun z hz => hφR _ (hfar z hz))
    (fun z hz => by simp [compDTT, hd1far _ (hfar z hz)])
    (fun i z hz => by simp [compDXT, hd1far _ (hfar z hz)])
    (fun i j z hz => by
      simp [compDXXT, hd1far _ (hfar z hz), hd2far _ (hfar z hz)])
    (fun z h h' => ?_) ?_ (fun i z h h' => ?_)
    (fun i => Eventually.of_forall fun z => ?_) (fun i j z h h' => ?_) (fun i j => ?_)
  · -- continuity of `D_i g`
    exact (isBoundedBilinearMap_apply.continuous.comp
      ((hφ1.continuous.comp hΨc).prodMk (continuous_const.prodMk
        (hDΦc.clm_apply continuous_const))) :)
  · -- measurability of `∂_t g`
    exact (isBoundedBilinearMap_apply.continuous.measurable).comp
      ((hφ1.continuous.comp hΨc).measurable.prodMk
        (measurable_const.prodMk hfam.measurable_time))
  · -- measurability of `D_j D_i g`
    have h1 : Measurable fun z : ℝ × (Fin d → ℝ) =>
        fderiv ℝ (fderiv ℝ φ) (timeMap Φ z) ((0 : ℝ), DΦ z.1 z.2 (Pi.single j 1))
          ((0 : ℝ), DΦ z.1 z.2 (Pi.single i 1)) :=
      (((hφ2c.comp hΨc).clm_apply (continuous_const.prodMk
        (hDΦc.clm_apply continuous_const))).clm_apply
        (continuous_const.prodMk
          (hDΦc.clm_apply continuous_const))).measurable
    have hm2 : Measurable fun z : ℝ × (Fin d → ℝ) =>
        fderiv ℝ (DΦ z.1) z.2 (Pi.single j 1) (Pi.single i 1) := by
      have hA : Measurable fun z : ℝ × (Fin d → ℝ) => fderiv ℝ (DΦ z.1) z.2 :=
        measurable_fderiv_with_param ℝ (f := DΦ) hDΦc
      have e1 : Measurable fun A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) =>
          A (Pi.single j 1) (Pi.single i 1) :=
        ((continuous_id.clm_apply continuous_const).clm_apply continuous_const).measurable
      exact e1.comp hA
    have h2 : Measurable fun z : ℝ × (Fin d → ℝ) => fderiv ℝ φ (timeMap Φ z)
        ((0 : ℝ), fderiv ℝ (DΦ z.1) z.2 (Pi.single j 1) (Pi.single i 1)) :=
      (isBoundedBilinearMap_apply.continuous.measurable).comp
        ((hφ1.continuous.comp hΨc).measurable.prodMk (measurable_const.prodMk hm2))
    exact h1.add h2
  · -- bound on `g`
    simpa [Real.norm_eq_abs] using (hM₀ (timeMap Φ z)).trans hB1
  · -- bound on `∂_t g`
    exact (happ _ _ M₁ (max 1 H) (hM₁ _) (hTv z) hM₁0).trans hB3
  · -- bound on `D_i g`
    exact (happ _ _ M₁ M (hM₁ _) (hV z.1 z.2 i) hM₁0).trans hB2
  · -- bound on `D_j D_i g`
    refine (abs_add_le _ _).trans ((add_le_add ?_ (happ _ _ M₁ K (hM₁ _) (hW z.1 z.2 i j) hM₁0)
      ).trans hB4)
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ (fderiv ℝ φ) (timeMap Φ z) _).le_opNorm _).trans ?_
    refine mul_le_mul ?_ (hV z.1 z.2 i) (norm_nonneg _) (mul_nonneg hM₂0 hM0)
    exact ((fderiv ℝ (fderiv ℝ φ) (timeMap Φ z)).le_opNorm _).trans
      (mul_le_mul (hM₂ _) (hV z.1 z.2 j) (norm_nonneg _) hM₂0)
  · -- `g` Lipschitz along `t`
    rw [timeMap_add_dirT, timeMap_add_dirT]
    refine (hφlip _ _).trans ?_
    have hn : ‖(((z.1 + h, Φ (z.1 + h) z.2)) : ℝ × (Fin d → ℝ)) -
        (z.1 + h', Φ (z.1 + h') z.2)‖ ≤ max 1 H * |h - h'| := by
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · simp only [Prod.fst_sub, add_sub_add_left_eq_sub, Real.norm_eq_abs]
        exact le_mul_of_one_le_left (abs_nonneg _) (le_max_left _ _)
      · simp only [Prod.snd_sub]
        refine (hfam.lip_time _ _ _).trans ?_
        rw [add_sub_add_left_eq_sub]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
    refine (mul_le_mul_of_nonneg_left hn hM₁0).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hB3 (abs_nonneg _)
  · -- `∂_t g`, wherever `∂_tΦ` exists
    filter_upwards [hfam.hasDerivAt_time] with z hz
    have hz' : HasDerivAt (fun s => Φ s z.2) (Φt z.1 z.2) (z.1 + 0) := by simpa using hz
    have hc : HasDerivAt (fun h : ℝ => (((z.1 + h, Φ (z.1 + h) z.2)) : ℝ × (Fin d → ℝ)))
        ((1 : ℝ), Φt z.1 z.2) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add z.1).prodMk (hz'.comp_const_add z.1 0)
    have h := (hφd (z.1 + 0, Φ (z.1 + 0) z.2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
    simp only [add_zero] at h
    refine (h.congr_deriv rfl).congr_of_eventuallyEq (Eventually.of_forall fun h => ?_)
    simp only [Function.comp_apply, timeMap_add_dirT]
  · -- `g` Lipschitz along `e_i`
    rw [timeMap_add_dirX, timeMap_add_dirX]
    refine (hφlip _ _).trans ?_
    have e : (((z.1, Φ z.1 (z.2 + h • Pi.single i 1)) : ℝ × (Fin d → ℝ)) -
        (z.1, Φ z.1 (z.2 + h' • Pi.single i 1))) =
        ((0 : ℝ), Φ z.1 (z.2 + h • Pi.single i 1) - Φ z.1 (z.2 + h' • Pi.single i 1)) := by
      simp
    rw [e, norm_zero_prod]
    refine (mul_le_mul_of_nonneg_left (hΦlip z.1 _ _) hM₁0).trans ?_
    rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _)
      (norm_single_le i)) (mul_nonneg hM₁0 hM0)).trans ?_
    exact mul_le_mul_of_nonneg_right hB2 (abs_nonneg _)
  · -- `D_i g`
    have hc : HasDerivAt (fun h : ℝ => timeMap Φ (z + h • dirX i))
        ((0 : ℝ), DΦ z.1 z.2 (Pi.single i 1)) 0 := by
      simp only [timeMap_add_dirX]
      exact (hasDerivAt_const _ _).prodMk (hasDerivAt_line_Phi (hΦ z.1) z.2 _)
    have h := (hφd (timeMap Φ (z + (0 : ℝ) • dirX i))).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hc
    rw [zero_smul, add_zero] at h
    exact h
  · -- `D_i g` Lipschitz along `e_j`
    simp only [compDXT, timeMap_add_dirX, snd_add_dirX, fst_add_dirX]
    set a := (((z.1, Φ z.1 (z.2 + h • Pi.single j 1))) : ℝ × (Fin d → ℝ))
    set a' := (((z.1, Φ z.1 (z.2 + h' • Pi.single j 1))) : ℝ × (Fin d → ℝ))
    set v := (((0 : ℝ), DΦ z.1 (z.2 + h • Pi.single j 1) (Pi.single i 1)) : ℝ × (Fin d → ℝ))
    set v' := (((0 : ℝ), DΦ z.1 (z.2 + h' • Pi.single j 1) (Pi.single i 1)) :
      ℝ × (Fin d → ℝ))
    have hsplit : fderiv ℝ φ a v - fderiv ℝ φ a' v' =
        (fderiv ℝ φ a - fderiv ℝ φ a') v + fderiv ℝ φ a' (v - v') := by
      simp only [sub_apply, map_sub]; ring
    have hhh : ‖(h - h') • (Pi.single j 1 : Fin d → ℝ)‖ ≤ |h - h'| := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (norm_single_le j)
    have haa : ‖a - a'‖ ≤ M * |h - h'| := by
      have e : a - a' = ((0 : ℝ), Φ z.1 (z.2 + h • Pi.single j 1) -
          Φ z.1 (z.2 + h' • Pi.single j 1)) := by simp [a, a']
      rw [e, norm_zero_prod]
      refine (hΦlip z.1 _ _).trans (mul_le_mul_of_nonneg_left ?_ hM0)
      rw [add_sub_add_left_eq_sub, ← sub_smul]
      exact hhh
    have hvv : ‖v - v'‖ ≤ K * |h - h'| := by
      have e : v - v' = ((0 : ℝ), (DΦ z.1 (z.2 + h • Pi.single j 1) -
          DΦ z.1 (z.2 + h' • Pi.single j 1)) (Pi.single i 1)) := by simp [v, v']
      rw [e, norm_zero_prod]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      refine (mul_le_of_le_one_right (norm_nonneg _) (norm_single_le i)).trans ?_
      refine ((hDΦ z.1).norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
      rw [add_sub_add_left_eq_sub, ← sub_smul]
      exact hhh
    rw [hsplit, ← Real.norm_eq_abs]
    refine (norm_add_le _ _).trans ?_
    have t1 : ‖(fderiv ℝ φ a - fderiv ℝ φ a') v‖ ≤ M₂ * M * M * |h - h'| := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      refine (mul_le_mul ((hφ1lip a a').trans (mul_le_mul_of_nonneg_left haa hM₂0))
        (hV _ _ i) (norm_nonneg _) (mul_nonneg hM₂0 (mul_nonneg hM0 (abs_nonneg _)))).trans ?_
      exact le_of_eq (by ring)
    have t2 : ‖fderiv ℝ φ a' (v - v')‖ ≤ M₁ * K * |h - h'| := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      refine (mul_le_mul (hM₁ a') hvv (norm_nonneg _) hM₁0).trans (le_of_eq (by ring))
    refine (add_le_add t1 t2).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hB4 (abs_nonneg _)
  · -- `D_j D_i g`, wherever `DΦ` is differentiable
    filter_upwards [hrad'] with z hz
    simp only [compDXT, timeMap_add_dirX, snd_add_dirX, fst_add_dirX]
    have hc : HasDerivAt (fun h : ℝ => (((z.1, Φ z.1 (z.2 + h • Pi.single j 1))) :
        ℝ × (Fin d → ℝ))) ((0 : ℝ), DΦ z.1 z.2 (Pi.single j 1)) 0 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_line_Phi (hΦ z.1) z.2 _)
    have hA := (hφ1d (z.1, Φ z.1 (z.2 + (0 : ℝ) • Pi.single j 1))).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hc
    have hline : HasDerivAt (fun h : ℝ => z.2 + h • (Pi.single j 1 : Fin d → ℝ))
        (Pi.single j 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j 1 : Fin d → ℝ)).const_add
        z.2
    have hD : HasDerivAt (fun h : ℝ => DΦ z.1 (z.2 + h • Pi.single j 1))
        (fderiv ℝ (DΦ z.1) z.2 (Pi.single j 1)) 0 :=
      (hz.hasFDerivAt).comp_hasDerivAt_of_eq 0 hline (by simp)
    have hv : HasDerivAt (fun h : ℝ => (((0 : ℝ), DΦ z.1 (z.2 + h • Pi.single j 1)
        (Pi.single i 1)) : ℝ × (Fin d → ℝ)))
        ((0 : ℝ), fderiv ℝ (DΦ z.1) z.2 (Pi.single j 1) (Pi.single i 1)) 0 := by
      refine (hasDerivAt_const _ _).prodMk ?_
      simpa using hD.clm_apply (hasDerivAt_const (0 : ℝ) (Pi.single i 1 : Fin d → ℝ))
    have h := hA.clm_apply hv
    simp only [zero_smul, add_zero] at h
    refine h.congr_deriv ?_
    simp only [Function.comp_apply, zero_smul, add_zero]
    rfl

end ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
