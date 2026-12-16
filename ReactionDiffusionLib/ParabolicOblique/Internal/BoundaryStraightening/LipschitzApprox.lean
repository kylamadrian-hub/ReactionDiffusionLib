/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.VanishingProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Lemma W, part W2b: smooth approximation of factors Lipschitz in `x`

Boundary-straightening argument, Lemma W. Let `m` be continuous on `ℝ × ℝ^d`, `|m| ≤ K`, and
`L`-Lipschitz in `x` uniformly in `t`. With bump kernels `ρ_j` (support radius `→ 0`) put
`m_j = ρ_j ⋆ m`. Then `m_j` is smooth, `|m_j| ≤ K`, `m_j → m` everywhere, and for every `i`
`D_i m_j = ρ_j ⋆ Mx i → Mx i` almost everywhere, where `Mx i (t, x) = D_x m(t, x) e_i` is the
derivative of the time slice `m(t, ·)` (`|Mx i| ≤ L`). The identity `D_i m_j = ρ_j ⋆ Mx i` is
obtained by differentiating under the integral along the line `h ↦ z + h e_i`; it uses
that a.e. point is a differentiability point of its time slice (Rademacher's theorem on each
slice, `LipschitzWith.ae_differentiableAt`, and Fubini). The a.e.
convergence is Lebesgue's differentiation theorem
(`ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable`).

* `contDiff_lipApprox`, `abs_lipApprox_le`, `tendsto_lipApprox`, `fderiv_lipApprox_apply`,
  `abs_fderiv_lipApprox_le`, `ae_tendsto_fderiv_lipApprox`: the family `m_j` with these
  properties;
* `isW01pZero_lipschitz_mul` (**Lemma W**): if moreover `m = 0` on `{x_k = 0}`, then
  `m h ∈ W̊^{0,1}_p({x_k > 0})` for every `h` with smooth compactly supported
  `L_p`-approximants (with derivatives), `1 ≤ p < ∞`.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory Filter Topology Set Function ContinuousLinearMap
open scoped ENNReal Convolution

variable {d : ℕ}

/-- The bump kernels `ρ_j` with radii `1/(j + 1)` and `2/(j + 1)`. -/
noncomputable def approxBump (j : ℕ) : ContDiffBump (0 : ℝ × (Fin d → ℝ)) :=
  ⟨1 / ((j : ℝ) + 1), 2 / ((j : ℝ) + 1), by positivity, by
    apply div_lt_div_of_pos_right (by norm_num) (by positivity)⟩

theorem tendsto_approxBump_rOut :
    Tendsto (fun j : ℕ => (approxBump (d := d) j).rOut) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun j => ?_)
  simp only [approxBump]
  field_simp

theorem approxBump_rOut_le (j : ℕ) :
    (approxBump (d := d) j).rOut ≤ 2 * (approxBump (d := d) j).rIn := by
  simp only [approxBump]
  rw [mul_one_div]

theorem isAddHaarMeasure_volume_prod :
    (volume : Measure (ℝ × (Fin d → ℝ))).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

/-- Slice derivatives `Mx i (t, x) = D_x m(t, x) e_i`. -/
noncomputable def sliceDeriv (m : ℝ × (Fin d → ℝ) → ℝ) (i : Fin d) (z : ℝ × (Fin d → ℝ)) :
    ℝ :=
  fderiv ℝ (fun x => m (z.1, x)) z.2 (Pi.single i 1)

/-- Almost every point is a differentiability point of its time slice. -/
theorem ae_differentiableAt_slice {m : ℝ × (Fin d → ℝ) → ℝ} (hm : Continuous m) {L : ℝ}
    (hL : ∀ t (x y : Fin d → ℝ), |m (t, x) - m (t, y)| ≤ L * ‖x - y‖) :
    ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
      DifferentiableAt ℝ (fun x => m (z.1, x)) z.2 := by
  have hmeas : MeasurableSet {p : ℝ × (Fin d → ℝ) |
      DifferentiableAt ℝ ((fun t x => m (t, x)) p.1) p.2} :=
    measurableSet_of_differentiableAt_with_param ℝ (f := fun t x => m (t, x)) hm
  rw [Measure.volume_eq_prod]
  refine (Measure.ae_prod_mem_iff_ae_ae_mem hmeas).2 (Eventually.of_forall fun t => ?_)
  have hlip : LipschitzWith (Real.toNNReal L) fun x => m (t, x) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, dist_eq_norm]
    exact (hL t x y).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) (norm_nonneg _))
  exact hlip.ae_differentiableAt

theorem abs_sliceDeriv_le {m : ℝ × (Fin d → ℝ) → ℝ} {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ t (x y : Fin d → ℝ), |m (t, x) - m (t, y)| ≤ L * ‖x - y‖) (i : Fin d)
    (z : ℝ × (Fin d → ℝ)) : |sliceDeriv m i z| ≤ L := by
  have hlip : LipschitzWith (Real.toNNReal L) fun x => m (z.1, x) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, dist_eq_norm]
    exact (hL z.1 x y).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) (norm_nonneg _))
  have h1 := norm_fderiv_le_of_lipschitz ℝ (x₀ := z.2) hlip
  rw [Real.coe_toNNReal L hL0] at h1
  have h2 := (fderiv ℝ (fun x => m (z.1, x)) z.2).le_opNorm (Pi.single i 1)
  rw [← Real.norm_eq_abs, sliceDeriv]
  refine h2.trans ((mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans ?_)
  have : ‖(Pi.single i (1 : ℝ) : Fin d → ℝ)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  exact (mul_le_mul_of_nonneg_left this hL0).trans (le_of_eq (mul_one L))

/-- The mollified factor `m_j = ρ_j ⋆ m`. -/
noncomputable def lipApprox (m : ℝ × (Fin d → ℝ) → ℝ) (j : ℕ) : ℝ × (Fin d → ℝ) → ℝ :=
  (approxBump j).normed volume ⋆[lsmul ℝ ℝ, volume] m

theorem lipApprox_apply (m : ℝ × (Fin d → ℝ) → ℝ) (j : ℕ) (z : ℝ × (Fin d → ℝ)) :
    lipApprox m j z = ∫ t, (approxBump j).normed volume t * m (z - t) := by
  simp [lipApprox, convolution_def, lsmul_apply, smul_eq_mul]

theorem contDiff_lipApprox {m : ℝ × (Fin d → ℝ) → ℝ} (hm : Continuous m) (j : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (lipApprox m j) := by
  have := isAddHaarMeasure_volume_prod (d := d)
  exact (approxBump j).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
    (approxBump j).contDiff_normed hm.locallyIntegrable

theorem abs_lipApprox_le {m : ℝ × (Fin d → ℝ) → ℝ} {K : ℝ}
    (hK : ∀ z, |m z| ≤ K) (j : ℕ) (z : ℝ × (Fin d → ℝ)) : |lipApprox m j z| ≤ K := by
  have := isAddHaarMeasure_volume_prod (d := d)
  set ρ := (approxBump (d := d) j).normed volume
  have hρi : Integrable ρ := (approxBump j).integrable_normed
  rw [lipApprox_apply, ← Real.norm_eq_abs]
  calc ‖∫ t, ρ t * m (z - t)‖ ≤ ∫ t, ρ t * K := norm_integral_le_of_norm_le
        (hρi.mul_const K) (Eventually.of_forall fun t => by
          rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg ((approxBump j).nonneg_normed t)]
          exact mul_le_mul_of_nonneg_left (hK _) ((approxBump j).nonneg_normed t))
    _ = K := by rw [integral_mul_const, (approxBump j).integral_normed, one_mul]

theorem tendsto_lipApprox {m : ℝ × (Fin d → ℝ) → ℝ} (hm : Continuous m)
    (z : ℝ × (Fin d → ℝ)) : Tendsto (fun j => lipApprox m j z) atTop (𝓝 (m z)) := by
  have := isAddHaarMeasure_volume_prod (d := d)
  exact ContDiffBump.convolution_tendsto_right_of_continuous tendsto_approxBump_rOut hm z

/-- Differentiating `m_j` along the line `h ↦ z + h (0, e_i)` under the integral:
the derivative is `(ρ_j ⋆ Mx i)(z)`. -/
theorem hasDerivAt_lipApprox_line {m : ℝ × (Fin d → ℝ) → ℝ} (hm : Continuous m) {L : ℝ}
    (hL0 : 0 ≤ L)
    (hL : ∀ t (x y : Fin d → ℝ), |m (t, x) - m (t, y)| ≤ L * ‖x - y‖) (j : ℕ) (i : Fin d)
    (z : ℝ × (Fin d → ℝ)) :
    HasDerivAt (fun h : ℝ => lipApprox m j (z + h • ((0 : ℝ), (Pi.single i 1 : Fin d → ℝ))))
      (∫ t, (approxBump j).normed volume t * sliceDeriv m i (z - t)) 0 := by
  have := isAddHaarMeasure_volume_prod (d := d)
  set ρ := (approxBump (d := d) j).normed volume with hρ_def
  have hρc : Continuous ρ := (approxBump j).continuous_normed
  have hρs : HasCompactSupport ρ := (approxBump j).hasCompactSupport_normed
  have hρ0 : ∀ t, 0 ≤ ρ t := (approxBump j).nonneg_normed
  set e : Fin d → ℝ := Pi.single i 1 with he
  have he1 : ‖e‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun l => ?_
    by_cases hl : l = i
    · subst hl; simp [he]
    · simp [he, hl]
  have hshift : ∀ (h : ℝ) (t : ℝ × (Fin d → ℝ)),
      z + h • ((0 : ℝ), e) - t = (z.1 - t.1, (z.2 - t.2) + h • e) := by
    intro h t
    ext <;> simp; abel
  simp_rw [lipApprox_apply]
  have hmeas' : Measurable (sliceDeriv m i) :=
    measurable_fderiv_apply_const_with_param ℝ (f := fun t x => m (t, x)) hm (Pi.single i 1)
  refine (hasDerivAt_integral_of_dominated_loc_of_lip (bound := fun t => ρ t * L)
    (s := univ) univ_mem ?_ ?_ ?_ ?_ ((approxBump j).integrable_normed.mul_const L) ?_).2
  · exact Eventually.of_forall fun h =>
      (hρc.mul (hm.comp (by fun_prop))).aestronglyMeasurable
  · exact (hρc.mul (hm.comp (by fun_prop))).integrable_of_hasCompactSupport hρs.mul_right
  · exact hρc.aestronglyMeasurable.mul
      (hmeas'.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  · refine Eventually.of_forall fun t => LipschitzOnWith.of_dist_le_mul fun a _ b _ => ?_
    rw [Real.dist_eq, hshift, hshift, ← mul_sub, abs_mul, abs_of_nonneg (hρ0 t),
      Real.coe_nnabs, abs_of_nonneg (mul_nonneg (hρ0 t) hL0), mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hL _ _ _).trans ?_) (hρ0 t)
    rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.dist_eq, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) he1) hL0
  · have hae := (Measure.measurePreserving_sub_left volume z).quasiMeasurePreserving.ae
      (ae_differentiableAt_slice hm hL)
    filter_upwards [hae] with t ht
    have hline : HasDerivAt (fun h : ℝ => (z.2 - t.2) + h • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add (z.2 - t.2)
    have hd : DifferentiableAt ℝ (fun x => m (z.1 - t.1, x)) ((z.2 - t.2) + (0 : ℝ) • e) := by
      simpa using ht
    have h2 := (hd.hasFDerivAt.comp_hasDerivAt 0 hline).const_mul (ρ t)
    have h3 : (fun h : ℝ => ρ t * m (z + h • ((0 : ℝ), e) - t)) =
        fun h => ρ t * ((fun x => m (z.1 - t.1, x)) ∘ fun h : ℝ => (z.2 - t.2) + h • e) h := by
      funext h; rw [hshift]; rfl
    rw [h3]
    convert h2 using 2
    simp [sliceDeriv, he]

/-- `D_i m_j = ρ_j ⋆ Mx i`. -/
theorem fderiv_lipApprox_apply {m : ℝ × (Fin d → ℝ) → ℝ} (hm : Continuous m) {L : ℝ}
    (hL0 : 0 ≤ L)
    (hL : ∀ t (x y : Fin d → ℝ), |m (t, x) - m (t, y)| ≤ L * ‖x - y‖) (j : ℕ) (i : Fin d)
    (z : ℝ × (Fin d → ℝ)) :
    fderiv ℝ (lipApprox m j) z ((0 : ℝ), Pi.single i 1) =
      ((approxBump j).normed volume ⋆[lsmul ℝ ℝ, volume] sliceDeriv m i) z := by
  have h1 := hasDerivAt_lipApprox_line hm hL0 hL j i z
  have hline : HasDerivAt (fun h : ℝ => z + h • ((0 : ℝ), (Pi.single i 1 : Fin d → ℝ)))
      ((0 : ℝ), (Pi.single i 1 : Fin d → ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      ((0 : ℝ), (Pi.single i 1 : Fin d → ℝ))).const_add z
  have hd : DifferentiableAt ℝ (lipApprox m j) (z + (0 : ℝ) • ((0 : ℝ), Pi.single i 1)) := by
    simpa using (contDiff_lipApprox hm j).differentiable (by simp) z
  have h2 := hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  have := h2.unique h1
  simp only [zero_smul, add_zero] at this
  rw [this]
  simp [convolution_def, lsmul_apply, smul_eq_mul]

theorem abs_fderiv_lipApprox_le {m : ℝ × (Fin d → ℝ) → ℝ} (hm : Continuous m) {L : ℝ}
    (hL0 : 0 ≤ L) (hL : ∀ t (x y : Fin d → ℝ), |m (t, x) - m (t, y)| ≤ L * ‖x - y‖) (j : ℕ)
    (z : ℝ × (Fin d → ℝ)) (i : Fin d) :
    |fderiv ℝ (lipApprox m j) z ((0 : ℝ), Pi.single i 1)| ≤ L := by
  have := isAddHaarMeasure_volume_prod (d := d)
  rw [fderiv_lipApprox_apply hm hL0 hL, convolution_def, ← Real.norm_eq_abs]
  set ρ := (approxBump (d := d) j).normed volume
  calc ‖∫ t, (lsmul ℝ ℝ) (ρ t) (sliceDeriv m i (z - t))‖ ≤ ∫ t, ρ t * L :=
        norm_integral_le_of_norm_le ((approxBump j).integrable_normed.mul_const L)
          (Eventually.of_forall fun t => by
            rw [lsmul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg ((approxBump j).nonneg_normed t)]
            exact mul_le_mul_of_nonneg_left (abs_sliceDeriv_le hL0 hL i _)
              ((approxBump j).nonneg_normed t))
    _ = L := by rw [integral_mul_const, (approxBump j).integral_normed, one_mul]

/-- `D_i m_j → Mx i` almost everywhere (Lebesgue differentiation). -/
theorem ae_tendsto_fderiv_lipApprox {m : ℝ × (Fin d → ℝ) → ℝ} (hm : Continuous m) {L : ℝ}
    (hL0 : 0 ≤ L) (hL : ∀ t (x y : Fin d → ℝ), |m (t, x) - m (t, y)| ≤ L * ‖x - y‖)
    (i : Fin d) :
    ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
      Tendsto (fun j => fderiv ℝ (lipApprox m j) z ((0 : ℝ), Pi.single i 1)) atTop
        (𝓝 (sliceDeriv m i z)) := by
  have := isAddHaarMeasure_volume_prod (d := d)
  have hmeas : Measurable (sliceDeriv m i) :=
    measurable_fderiv_apply_const_with_param ℝ (f := fun t x => m (t, x)) hm (Pi.single i 1)
  have hloc : LocallyIntegrable (sliceDeriv m i) volume :=
    (memLp_top_of_bound hmeas.aestronglyMeasurable L (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact abs_sliceDeriv_le hL0 hL i z)).locallyIntegrable le_top
  have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2)
    tendsto_approxBump_rOut (Eventually.of_forall approxBump_rOut_le) hloc
  filter_upwards [h] with z hz
  simp_rw [fderiv_lipApprox_apply hm hL0 hL]
  exact hz

/-- **Lemma W.** Let `m` be continuous on `ℝ × ℝ^d`, `|m| ≤ K`, `L`-Lipschitz in `x` uniformly
in `t`, and `m = 0` on `{x_k = 0}`. If `h` is the `L_p({x_k > 0})`-limit of smooth compactly
supported `φ_n` whose spatial derivatives converge to `hx i`, then
`m h ∈ W̊^{0,1}_p({x_k > 0})` (`1 ≤ p < ∞`). -/
theorem isW01pZero_lipschitz_mul (k : Fin d) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {h : ℝ × (Fin d → ℝ) → ℂ} {hx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hh : MemLp h p (volume.restrict (halfCyl k)))
    (hhx : ∀ i, MemLp (hx i) p (volume.restrict (halfCyl k)))
    {φ : ℕ → ℝ × (Fin d → ℝ) → ℂ} (hφs : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n))
    (hφc : ∀ n, HasCompactSupport (φ n))
    (hφh : Tendsto (fun n => eLpNorm (φ n - h) p (volume.restrict (halfCyl k))) atTop (𝓝 0))
    (hφhx : ∀ i, Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (φ n) z (0, Pi.single i 1) -
      hx i z) p (volume.restrict (halfCyl k))) atTop (𝓝 0))
    {m : ℝ × (Fin d → ℝ) → ℝ} (hm : Continuous m) {K L : ℝ} (hK : ∀ z, |m z| ≤ K)
    (hL0 : 0 ≤ L) (hL : ∀ t (x y : Fin d → ℝ), |m (t, x) - m (t, y)| ≤ L * ‖x - y‖)
    (hzero : ∀ t (x : Fin d → ℝ), x k = 0 → m (t, x) = 0) :
    IsW01pZero p (halfCyl k) fun z => (m z : ℂ) * h z := by
  have hvan : ∀ᵐ z ∂(volume.restrict (halfCyl k)), |m z| ≤ L * z.2 k := by
    filter_upwards [ae_restrict_mem (isOpen_halfCyl k).measurableSet] with z hz
    have hz' : 0 < z.2 k := hz
    have h0 := hzero z.1 (Function.update z.2 k 0) (by simp)
    have h1 := hL z.1 z.2 (Function.update z.2 k 0)
    rw [h0, sub_zero] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hL0)
    refine (pi_norm_le_iff_of_nonneg hz'.le).2 fun l => ?_
    by_cases hl : l = k
    · subst hl; simp [abs_of_pos hz']
    · simp [hl, hz'.le]
  exact isW01pZero_ofReal_mul k hp1 hp hh hhx hφs hφc hφh hφhx hL0
    (mj := lipApprox m) (Mx := sliceDeriv m) (K := K) (L' := L)
    (contDiff_lipApprox hm) (abs_lipApprox_le hK)
    (fun j z i => abs_fderiv_lipApprox_le hm hL0 hL j z i)
    (ae_restrict_of_ae (Eventually.of_forall (tendsto_lipApprox hm)))
    (fun i => ae_restrict_of_ae (ae_tendsto_fderiv_lipApprox hm hL0 hL i)) hvan

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
