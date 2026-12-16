/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.LemmaCW

/-!
# `W̊^{0,1}_p(Q)` is stable under `C¹` multipliers

Boundary-straightening argument (Lemma R and the localisation): if `h ∈ W̊^{0,1}_p(Q)` and `f` is
real, `C¹`, with compact support, then `f h ∈ W̊^{0,1}_p(Q)` (`IsW01pZero.mul_C1`, `1 ≤ p < ∞`),
with spatial derivatives `D_i f · h + f · D_i h`. Approximants: `(ρ_j ⋆ f) φ_n` (smooth, supported
in `supp φ_n ⊆ Q`), with `j` chosen first by dominated convergence.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory Filter Topology Set Function ContinuousLinearMap Metric
  ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal Convolution

variable {d : ℕ}

/-- `D_i (ρ_j ⋆ f) = ρ_j ⋆ D_i f` for `f` `C¹` with compact support. -/
theorem dX_lipApprox_of_C1 {f : ℝ × (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) {R : ℝ}
    (hfR : ∀ z, R < ‖z‖ → f z = 0) (j : ℕ) (i : Fin d) :
    dX (lipApprox f j) i = lipApprox (dX f i) j := by
  obtain ⟨B, Lg, hB, hLg, -, hlip⟩ := exists_bound_lip_of_contDiff hf (hasCompactSupport_of_far hfR)
  obtain ⟨M, hM⟩ := (hf.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    ((hasCompactSupport_of_far hfR).fderiv (𝕜 := ℝ))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hflip : LipschitzWith (Real.toNNReal M) f := by
    refine lipschitzWith_of_nnNorm_fderiv_le (hf.differentiable one_ne_zero) fun z => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hM0]
    exact hM z
  funext z
  rw [dX, fderiv_lipApprox_dir hf.continuous
    (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).measurable) (dirX i) hM0
    (fun z h h' => by
      have := hflip.dist_le_mul (z + h • dirX i) (z + h' • dirX i)
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hM0, add_sub_add_left_eq_sub,
        ← sub_smul, norm_smul, Real.norm_eq_abs] at this
      exact this.trans (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (abs_nonneg _) (norm_dirX_le i)) hM0))
    (Eventually.of_forall fun q =>
      hasDerivAt_line_of_differentiableAt ((hf.differentiable one_ne_zero) q) (dirX i)) j z]
  rfl

/-- **`C¹` multipliers on `W̊^{0,1}_p(Q)`.** -/
theorem IsW01pZero.mul_C1 {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {Q : Set (ℝ × (Fin d → ℝ))}
    {h : ℝ × (Fin d → ℝ) → ℂ} (h0 : IsW01pZero p Q h) {f : ℝ × (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) {R : ℝ} (hfR : ∀ z, R < ‖z‖ → f z = 0) :
    IsW01pZero p Q fun z => (f z : ℂ) * h z := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  obtain ⟨hh, hx, φ, hxL, hφ, hc, hcx⟩ := h0
  set μ := volume.restrict Q
  obtain ⟨B, -, hB0, -, hfB, -⟩ := exists_bound_lip_of_contDiff hf (hasCompactSupport_of_far hfR)
  have hdXc : ∀ i, Continuous (dX f i) := fun i =>
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdXR : ∀ i z, R < ‖z‖ → dX f i z = 0 := fun i z hz =>
    dX_eq_zero_of_open (isOpen_lt continuous_const continuous_norm) (fun y hy => hfR y hy) i hz
  choose BD hBD using fun i => (hdXc i).bounded_above_of_compact_support
    (hasCompactSupport_of_far (hdXR i))
  set C : ℝ := B + ∑ i, max (BD i) 0
  have hC0 : 0 ≤ C := add_nonneg hB0 (Finset.sum_nonneg fun i _ => le_max_right _ _)
  have hfC : ∀ z, |f z| ≤ C := fun z => (hfB z).trans (by
    have := Finset.sum_nonneg (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
      le_max_right (BD i) 0
    linarith)
  have hDC : ∀ i z, |dX f i z| ≤ C := fun i z => by
    have h1 : |dX f i z| ≤ max (BD i) 0 :=
      ((by simpa [Real.norm_eq_abs] using hBD i z : |dX f i z| ≤ BD i)).trans (le_max_left _ _)
    have h2 : max (BD i) 0 ≤ ∑ i, max (BD i) 0 :=
      Finset.single_le_sum (f := fun i => max (BD i) 0) (fun i _ => le_max_right _ _)
        (Finset.mem_univ i)
    linarith
  have hfj : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (lipApprox f j) := contDiff_lipApprox hf.continuous
  have hfjB : ∀ j z, |lipApprox f j z| ≤ C := fun j z => abs_lipApprox_le hfC j z
  have hDjB : ∀ j i z, |dX (lipApprox f j) i z| ≤ C := fun j i z => by
    rw [dX_lipApprox_of_C1 hf hfR]; exact abs_lipApprox_le (hDC i) j z
  -- the new derivatives
  set hx' : Fin d → ℝ × (Fin d → ℝ) → ℂ := fun i z => (dX f i z : ℂ) * h z + (f z : ℂ) * hx i z
  have hfm : AEStronglyMeasurable f μ := hf.continuous.aestronglyMeasurable
  have hhx' : ∀ i, MemLp (hx' i) p μ := fun i =>
    (memLp_ofReal_mul (hdXc i).aestronglyMeasurable (Eventually.of_forall (hDC i)) hh).add
      (memLp_ofReal_mul hfm (Eventually.of_forall hfC) (hxL i))
  have hfh : MemLp (fun z => (f z : ℂ) * h z) p μ :=
    memLp_ofReal_mul hfm (Eventually.of_forall hfC) hh
  -- dominated convergence in `j`
  have T : ∀ {g : ℝ × (Fin d → ℝ) → ℂ}, MemLp g p μ → ∀ {c : ℕ → ℝ × (Fin d → ℝ) → ℝ}
      {c₀ : ℝ × (Fin d → ℝ) → ℝ}, (∀ j, Continuous (c j)) → Continuous c₀ →
      (∀ j z, |c j z| ≤ C) → (∀ z, |c₀ z| ≤ C) → (∀ z, Tendsto (fun j => c j z) atTop (𝓝 (c₀ z)))
      → Tendsto (fun j => eLpNorm (fun z => ((c j z - c₀ z : ℝ) : ℂ) * g z) p μ) atTop (𝓝 0) :=
    fun hg c c₀ hc hc₀ hcB hc₀B hlim =>
      tendsto_eLpNorm_mul_of_tendsto_zero_ae hp0 hp hg (B := C + C)
        (fun j => ((hc j).sub hc₀).aestronglyMeasurable)
        (fun j => Eventually.of_forall fun z => (abs_sub _ _).trans (add_le_add (hcB j z) (hc₀B z)))
        (Eventually.of_forall fun z => by simpa using (hlim z).sub_const (c₀ z))
  have hA := T hh (c := lipApprox f) (hfj · |>.continuous) hf.continuous hfjB hfC
    (tendsto_lipApprox hf.continuous)
  have hBx := fun i => T (hxL i) (c := lipApprox f) (hfj · |>.continuous) hf.continuous hfjB hfC
    (tendsto_lipApprox hf.continuous)
  have hDx := fun i => T hh (c := fun j => dX (lipApprox f j) i)
    (fun j => by rw [dX_lipApprox_of_C1 hf hfR]; exact contDiff_lipApprox (hdXc i) j |>.continuous)
    (hdXc i) (hDjB · i) (hDC i)
    (fun z => by simp_rw [dX_lipApprox_of_C1 hf hfR]; exact tendsto_lipApprox (hdXc i) z)
  refine isW01pZero_of_approx_four hfh hhx' fun N => ?_
  set q : ℝ≥0∞ := (N : ℝ≥0∞)⁻¹
  have hq : 0 < q := ENNReal.inv_pos.2 (ENNReal.natCast_ne_top N)
  obtain ⟨j, hjA, hjB, hjD⟩ := ((ENNReal.tendsto_nhds_zero.1 hA q hq).and
    ((eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (hBx i) q hq).and
      (eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (hDx i) q hq))).exists
  have hcC : ENNReal.ofReal C ≠ ⊤ := ENNReal.ofReal_ne_top
  have hφ1 : Tendsto (fun n => ENNReal.ofReal C * eLpNorm (φ n - h) p μ) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul hc (Or.inr hcC); rwa [mul_zero] at this
  have hφ2 : ∀ i, Tendsto (fun n => ENNReal.ofReal C * eLpNorm (fun z =>
      fderiv ℝ (φ n) z (0, Pi.single i 1) - hx i z) p μ) atTop (𝓝 0) := fun i => by
    have := ENNReal.Tendsto.const_mul (hcx i) (Or.inr hcC); rwa [mul_zero] at this
  obtain ⟨n, hn1, hn2⟩ := ((ENNReal.tendsto_nhds_zero.1 hφ1 q hq).and
    (eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (hφ2 i) q hq)).exists
  have hφd : Differentiable ℝ (φ n) := (hφ n).1.differentiable (by simp)
  have hfjd : Differentiable ℝ (lipApprox f j) := (hfj j).differentiable (by simp)
  refine ⟨fun z => (lipApprox f j z : ℂ) * φ n z,
    (Complex.ofRealCLM.contDiff.comp (hfj j)).mul (hφ n).1, (hφ n).2.1.mul_left,
    (tsupport_mul_subset_right).trans (hφ n).2.2, ?_, fun i => ?_⟩
  · have hsplit : (fun z => (lipApprox f j z : ℂ) * φ n z) - (fun z => (f z : ℂ) * h z) =
        (fun z => (lipApprox f j z : ℂ) * (φ n - h) z) +
          fun z => ((lipApprox f j z - f z : ℝ) : ℂ) * h z := by
      funext z; simp only [Pi.sub_apply, Pi.add_apply]; push_cast; ring
    rw [hsplit]
    refine (eLpNorm_add_le hp1).trans ?_
    have e1 := (eLpNorm_ofReal_mul_le (f := φ n - h) hC0
      ((Complex.continuous_ofReal.comp (hfj j).continuous).aestronglyMeasurable.mul
        (((hφ n).1.continuous.aestronglyMeasurable).sub hh.aestronglyMeasurable))
      (Eventually.of_forall (hfjB j))).trans hn1
    calc _ ≤ q + q := add_le_add e1 hjA
      _ ≤ 4 * q := by
          rw [← two_mul]; exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  · have hfd : ∀ z, fderiv ℝ (fun z => (lipApprox f j z : ℂ) * φ n z) z (0, Pi.single i 1) =
        (lipApprox f j z : ℂ) * fderiv ℝ (φ n) z (0, Pi.single i 1) +
          φ n z * (dX (lipApprox f j) i z : ℂ) := fun z =>
      fderiv_ofReal_mul_apply hfjd hφd z _
    have hsplit : (fun z => fderiv ℝ (fun z => (lipApprox f j z : ℂ) * φ n z) z
        (0, Pi.single i 1) - hx' i z) =
        (fun z => (lipApprox f j z : ℂ) * (fderiv ℝ (φ n) z (0, Pi.single i 1) - hx i z)) +
          (fun z => ((lipApprox f j z - f z : ℝ) : ℂ) * hx i z) +
          (fun z => (dX (lipApprox f j) i z : ℂ) * (φ n - h) z) +
          fun z => ((dX (lipApprox f j) i z - dX f i z : ℝ) : ℂ) * h z := by
      funext z; simp only [Pi.add_apply, Pi.sub_apply, hfd, hx']; push_cast; ring
    rw [hsplit]
    have e1 := (eLpNorm_ofReal_mul_le
      (f := fun z => fderiv ℝ (φ n) z (0, Pi.single i 1) - hx i z) hC0
      ((Complex.continuous_ofReal.comp (hfj j).continuous).aestronglyMeasurable.mul
        ((((hφ n).1.continuous_fderiv (by simp)).clm_apply
          continuous_const).aestronglyMeasurable.sub (hxL i).aestronglyMeasurable))
      (Eventually.of_forall (hfjB j))).trans (hn2 i)
    have hdXjc : Continuous (dX (lipApprox f j) i) := by
      rw [dX_lipApprox_of_C1 hf hfR]; exact (contDiff_lipApprox (hdXc i) j).continuous
    have e3 := (eLpNorm_ofReal_mul_le (f := φ n - h) hC0
      ((Complex.continuous_ofReal.comp hdXjc).aestronglyMeasurable.mul
        (((hφ n).1.continuous.aestronglyMeasurable).sub hh.aestronglyMeasurable))
      (Eventually.of_forall (hDjB j i))).trans hn1
    calc _ ≤ eLpNorm ((fun z => (lipApprox f j z : ℂ) *
            (fderiv ℝ (φ n) z (0, Pi.single i 1) - hx i z)) +
            (fun z => ((lipApprox f j z - f z : ℝ) : ℂ) * hx i z) +
            fun z => (dX (lipApprox f j) i z : ℂ) * (φ n - h) z) p μ +
          eLpNorm (fun z => ((dX (lipApprox f j) i z - dX f i z : ℝ) : ℂ) * h z) p μ :=
          eLpNorm_add_le hp1
      _ ≤ q + q + q + q := by
          gcongr
          · refine (eLpNorm_add_le hp1).trans (add_le_add ?_ e3)
            exact (eLpNorm_add_le hp1).trans (add_le_add e1 (hjB i))
          · exact hjD i
      _ = 4 * q := by ring

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
