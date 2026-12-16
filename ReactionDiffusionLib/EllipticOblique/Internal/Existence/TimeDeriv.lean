/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.EllipticOblique.Internal.Existence.Shift

/-!
# The time derivative of a shift-invariant solution

If `w ∈ W^{1,2}_p(Q₀)`, `Q₀ = (0, ∞) × Ω`, satisfies `e^{s}w(t + s, x) = w(t, x)` a.e. in `Q₀` for
every `s ≥ 0`, then `w_t = −w` a.e. in `Q₀` (`ut_ae_eq_neg_of_shift`). Proof: for a test function
`φ` with compact support in `Q₀`, `J(s) = ∫ w(z) φ(z − (s, 0)) dz` equals `e^{−s}J(0)` for
`s ≥ 0`, and `J′(0) = −∫ w ∂_tφ` (differentiation under the integral sign); hence
`∫ w ∂_tφ = ∫ wφ`, and `∫ w_t φ = −∫ w ∂_tφ = −∫ wφ`.

## Main statements

* `ut_ae_eq_neg_of_shift`

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Definition 2.2.1 (Sobolev derivatives), Exercise 5.2.3.
-/

@[expose] public section

namespace ReactionDiffusionLib.EllipticOblique.Existence

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique
open scoped ENNReal

variable {d : ℕ}

attribute [local instance] volume_isAddRightInvariant_prod

theorem isOpen_Q0 {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) :
    IsOpen (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ)) :=
  (isOpen_halfSpace d _).inter (hΩ.preimage ((PiLp.continuous_toLp 2 _).comp continuous_snd))

theorem mem_Q0 {Ω : Set (EuclideanSpace ℝ (Fin d))} {z : ℝ × (Fin d → ℝ)} :
    z ∈ parabolicCyl Ω ((0 : ℝ) : WithBot ℝ) ↔ 0 < z.1 ∧ WithLp.toLp 2 z.2 ∈ Ω := by
  simp [parabolicCyl, halfSpace]

/-- `z ∉ Q₀`, `s ≥ 0` ⟹ `z − (s, 0) ∉ Q₀`. -/
theorem sub_tshift_notMem_Q0 {Ω : Set (EuclideanSpace ℝ (Fin d))} {z : ℝ × (Fin d → ℝ)}
    (hz : z ∉ parabolicCyl Ω ((0 : ℝ) : WithBot ℝ)) {s : ℝ} (hs : 0 ≤ s) :
    z - tshift s ∉ parabolicCyl Ω ((0 : ℝ) : WithBot ℝ) := by
  rw [mem_Q0] at hz ⊢
  simp only [tshift, Prod.fst_sub, Prod.snd_sub, sub_zero]
  rintro ⟨h1, h2⟩
  exact hz ⟨by linarith, h2⟩

theorem sub_tshift_zero (z : ℝ × (Fin d → ℝ)) : z - tshift 0 = z := by
  ext <;> simp [tshift]

/-- A function in `L_p(μ)`, `p ≥ 1`, times a bounded function vanishing off a compact set, is
integrable. -/
theorem integrable_mul_of_bdd_compact {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {μ : Measure (ℝ × (Fin d → ℝ))} (hμ : μ ≤ volume) {w : ℝ × (Fin d → ℝ) → ℂ}
    (hw : MemLp w p μ) {K : Set (ℝ × (Fin d → ℝ))} (hK : IsCompact K)
    {ψ : ℝ × (Fin d → ℝ) → ℂ} (hψm : AEStronglyMeasurable ψ μ) {C : ℝ}
    (hψC : ∀ z, ‖ψ z‖ ≤ C) (hψK : ∀ z, z ∉ K → ψ z = 0) :
    Integrable (fun z => w z * ψ z) μ := by
  have hKm : MeasurableSet K := hK.measurableSet
  have : IsFiniteMeasure (μ.restrict K) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (hμ K) hK.measure_lt_top
  have hwK : Integrable w (μ.restrict K) := (hw.restrict K).integrable hp1
  have hb : Integrable (K.indicator fun z => C * ‖w z‖) μ :=
    (integrable_indicator_iff hKm).2 (hwK.norm.const_mul C)
  refine hb.mono' (hw.aestronglyMeasurable.mul hψm) (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ K
  · rw [indicator_of_mem hz, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hψC z) (norm_nonneg _)
  · rw [indicator_of_notMem hz, hψK z hz, mul_zero, norm_zero]

/-- **Shift invariance gives `w_t = −w`.** -/
theorem ut_ae_eq_neg_of_shift {p : ℝ≥0∞} (hp1 : 1 ≤ p) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) {w wt : ℝ × (Fin d → ℝ) → ℂ} {wx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {wxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hw : IsW12pSobolev p (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ)) w wt wx wxx)
    (hshift : ∀ s : ℝ, 0 ≤ s → (fun z => (Real.exp s : ℂ) * w (z + tshift s)) =ᵐ[volume.restrict
      (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ))] w) :
    wt =ᵐ[volume.restrict (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ))] -w := by
  set Q := parabolicCyl Ω ((0 : ℝ) : WithBot ℝ) with hQdef
  have hQ : IsOpen Q := isOpen_Q0 hΩ
  set μ := volume.restrict Q
  refine ae_eq_restrict_of_integral_mul_eq volume hQ hp1 hw.2.1 hw.1.neg
    fun φ hφ hφs hφQ => ?_
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  rw [hw.integral_ut_mul hp1 hQ hφ1 hφs hφQ]
  set e : ℝ × (Fin d → ℝ) := ((1 : ℝ), (0 : Fin d → ℝ))
  set φt : ℝ × (Fin d → ℝ) → ℝ := fun z => fderiv ℝ φ z e
  have hφtc : Continuous φt := (hφ1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  obtain ⟨C0, hC0⟩ := hφ1.continuous.bounded_above_of_compact_support hφs
  obtain ⟨C1, hC1⟩ := hφtc.bounded_above_of_compact_support
    ((hφs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℝ × (Fin d → ℝ) →L[ℝ] ℝ => L e) (by simp))
  -- the compact set `K = tsupport φ + [−1, 1] × {0}`
  set K : Set (ℝ × (Fin d → ℝ)) :=
    (fun q : (ℝ × (Fin d → ℝ)) × ℝ => q.1 + tshift q.2) '' (tsupport φ ×ˢ Icc (-1) 1)
  have hK : IsCompact K := (hφs.isCompact.prod isCompact_Icc).image
    (continuous_fst.add (continuous_snd.prodMk continuous_const))
  have hmemK : ∀ z s, s ∈ Icc (-1 : ℝ) 1 → z - tshift s ∈ tsupport φ → z ∈ K := fun z s hs h =>
    ⟨(z - tshift s, s), ⟨h, hs⟩, by simp⟩
  have hμle : μ ≤ volume := Measure.restrict_le_self
  -- `J(s) = ∫ w(z) φ(z − (s, 0))`
  set J : ℝ → ℂ := fun s => ∫ z, w z * (φ (z - tshift s) : ℂ) ∂μ
  -- (a) `J(s) = e^{−s} J(0)` for `s ≥ 0`
  have hJ : ∀ s : ℝ, 0 ≤ s → J s = (Real.exp (-s) : ℂ) * J 0 := by
    intro s hs
    have h0 : ∀ y, y ∉ Q → (φ y : ℂ) = 0 := fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hy (hφQ h), Complex.ofReal_zero]
    have e1 : J s = ∫ z, w z * (φ (z - tshift s) : ℂ) := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
      rw [h0 _ (sub_tshift_notMem_Q0 hz hs), mul_zero]
    have e2 : (∫ z, w z * (φ (z - tshift s) : ℂ)) =
        ∫ y, w (y + tshift s) * (φ y : ℂ) := by
      rw [← integral_add_right_eq_self _ (tshift s)]
      simp only [add_sub_cancel_right]
    have e3 : (∫ y, w (y + tshift s) * (φ y : ℂ)) = ∫ y, w (y + tshift s) * (φ y : ℂ) ∂μ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
        rw [h0 y hy, mul_zero]).symm
    have e4 : (∫ y, w (y + tshift s) * (φ y : ℂ) ∂μ) =
        ∫ y, (Real.exp (-s) : ℂ) * (w y * (φ y : ℂ)) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hshift s hs] with y hy
      rw [← hy, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, Complex.ofReal_one, one_mul]
    rw [e1, e2, e3, e4, integral_const_mul]
    simp only [J, sub_tshift_zero]
  -- (b) `J′(0) = −∫ w ∂_tφ`
  have hderφ : ∀ z s, HasDerivAt (fun s => (φ (z - tshift s) : ℂ))
      (-(φt (z - tshift s) : ℂ)) s := by
    intro z s
    have h1 : HasDerivAt (fun s : ℝ => z - tshift s) (-e) s := by
      have := ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : Fin d → ℝ))).const_sub z
      simpa [tshift, e] using this
    have h2 := ((hφ1.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s h1).ofReal_comp
    simpa [φt, Function.comp_def] using h2
  have hJd : HasDerivAt J (∫ z, w z * (-(φt z : ℂ)) ∂μ) 0 := by
    have hmeas : ∀ s, AEStronglyMeasurable (fun z => w z * (φ (z - tshift s) : ℂ)) μ :=
      fun s => hw.1.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp
        (hφ1.continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := (0 : ℝ))
      (F := fun s z => w z * (φ (z - tshift s) : ℂ))
      (F' := fun s z => w z * (-(φt (z - tshift s) : ℂ)))
      (bound := K.indicator fun z => C1 * ‖w z‖) (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
        (by norm_num : (0 : ℝ) < 1))
      (Eventually.of_forall hmeas) ?_ ?_ ?_ ?_ ?_
    · exact key.2.congr_deriv (by simp only [sub_tshift_zero])
    · refine integrable_mul_of_bdd_compact hp1 hμle hw.1 hK
        (Complex.continuous_ofReal.comp (hφ1.continuous.comp
          (continuous_id.sub continuous_const))).aestronglyMeasurable (C := C0)
        (fun z => by simpa using hC0 _) fun z hz => ?_
      rw [image_eq_zero_of_notMem_tsupport fun h => hz (hmemK z 0 (by norm_num) h),
        Complex.ofReal_zero]
    · exact hw.1.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp (hφtc.comp
        (continuous_id.sub continuous_const))).neg.aestronglyMeasurable
    · refine Eventually.of_forall fun z s hs => ?_
      have hs' : s ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hs
      by_cases hz : z ∈ K
      · rw [indicator_of_mem hz, norm_mul, norm_neg, Complex.norm_real, mul_comm]
        exact mul_le_mul_of_nonneg_right (hC1 _) (norm_nonneg _)
      · have h0 : φt (z - tshift s) = 0 := by
          have : z - tshift s ∉ tsupport (fderiv ℝ φ) := fun h =>
            hz (hmemK z s hs' (tsupport_fderiv_subset ℝ h))
          simp [φt, image_eq_zero_of_notMem_tsupport this]
        rw [indicator_of_notMem hz, h0]
        simp
    · have : IsFiniteMeasure (μ.restrict K) := by
        refine ⟨?_⟩
        rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (hμle K) hK.measure_lt_top
      exact (integrable_indicator_iff hK.measurableSet).2
        (((hw.1.restrict K).integrable hp1).norm.const_mul C1)
    · exact Eventually.of_forall fun z s _ => (hderφ z s).const_mul (w z)
  -- (c) compare with the right derivative of `e^{−s} J(0)`
  have hexp : HasDerivAt (fun s : ℝ => (Real.exp (-s) : ℂ) * J 0) (-J 0) 0 := by
    have h := (((Real.hasDerivAt_exp (-0)).comp 0 (hasDerivAt_neg 0)).ofReal_comp).mul_const
      (J 0)
    simpa using h
  have hw1 : HasDerivWithinAt J (-J 0) (Ici 0) 0 :=
    hexp.hasDerivWithinAt.congr (fun s hs => hJ s hs) (hJ 0 le_rfl)
  have hD := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hJd.hasDerivWithinAt hw1
  have hJ0 : J 0 = ∫ z in Q, w z * (φ z : ℂ) := by
    simp only [J, sub_tshift_zero]
    rfl
  calc -∫ z in Q, w z * (fderiv ℝ φ z ((1 : ℝ), (0 : Fin d → ℝ)) : ℂ)
      = ∫ z, w z * (-(φt z : ℂ)) ∂μ := by
        rw [← integral_neg]
        simp only [mul_neg, φt, e]
        rfl
    _ = -J 0 := hD
    _ = ∫ z in Q, (-w) z * (φ z : ℂ) := by
        rw [hJ0, ← integral_neg]
        simp only [Pi.neg_apply, neg_mul]

end ReactionDiffusionLib.EllipticOblique.Existence

end
