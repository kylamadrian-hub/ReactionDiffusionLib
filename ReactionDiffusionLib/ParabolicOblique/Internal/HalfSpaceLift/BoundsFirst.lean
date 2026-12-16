/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceLift.KernelFamily

/-!
# The half-space lift: `L_p` bound of the first spatial derivatives

On `Q = {t > T, x_k > 0}`, with `s = √λ`, `λ ≥ 1`, the kernel constant `K`
(`HalfSpaceLift.exists_liftKernels_bound`) and the cut-off constant `B`
(`HalfSpaceLift.exists_liftCut_bound`), the first spatial derivatives of the lift satisfy
(`eLpNorm_liftWx_le`)
`‖D_j w‖ ≤ 2B K ‖g‖ + s⁻¹ K ‖∂_j g‖ + 2 s⁻² K ‖∂_t g‖ + s⁻¹ Σ_l K ‖∂_l g‖`,
so `s ‖D_j w‖ ≤ (2B + 4) K (Σ_l ‖∂_l g‖ + s ‖g‖ + s⁻¹ ‖∂_t g‖)`. The proof writes `D_j w` as a sum
of terms `a(z) P_φ h(z)` with explicit real multipliers `a` (`liftWx_eq`) and bounds each by
`sup_Q |a| · K ‖h‖` (`eLpNorm_mul_le_of_abs_le`, `HalfSpaceLift.eLpNorm_liftMollify_le_K`).

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008 (Sobolev spaces `W^{1,2}_p`, Chapter 2).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceLift

open MeasureTheory Filter Topology Set ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal

variable {d : ℕ}

/-- A real multiplier bounded by `c` on `Q` costs `c` in `L_p(Q)`. -/
theorem eLpNorm_mul_le_of_abs_le {p : ℝ≥0∞} {Q : Set (ℝ × (Fin d → ℝ))} (hQ : MeasurableSet Q)
    {a : ℝ × (Fin d → ℝ) → ℝ} (ha : Continuous a) {F : ℝ × (Fin d → ℝ) → ℂ}
    (hF : AEStronglyMeasurable F (volume.restrict Q)) {c : ℝ} (hc : ∀ z ∈ Q, |a z| ≤ c) :
    eLpNorm (fun z => (a z : ℂ) * F z) p (volume.restrict Q) ≤
      ENNReal.ofReal c * eLpNorm F p (volume.restrict Q) := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    ((Complex.continuous_ofReal.comp ha).aestronglyMeasurable.mul hF) ?_ _
  filter_upwards [ae_restrict_mem hQ] with z hz
  change ‖(a z : ℂ) * F z‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hc z hz) (norm_nonneg _)

theorem abs_kr_le (j k : Fin d) : |kr j k| ≤ 1 := abs_single_apply_le j k

theorem continuous_liftMult1 (k : Fin d) (lam : ℝ) : Continuous (liftMult1 k lam) := by
  have hx : Continuous fun z : ℝ × (Fin d → ℝ) => Real.sqrt lam * z.2 k :=
    continuous_const.mul ((continuous_apply k).comp continuous_snd)
  exact (contDiff_liftCut.continuous.comp hx).add (hx.mul (contDiff_liftCut1.continuous.comp hx))

theorem continuous_liftMult2 (k : Fin d) (lam : ℝ) : Continuous (liftMult2 k lam) := by
  have hx : Continuous fun z : ℝ × (Fin d → ℝ) => Real.sqrt lam * z.2 k :=
    continuous_const.mul ((continuous_apply k).comp continuous_snd)
  have h2 : Continuous liftCut2 := contDiff_liftCut1.continuous_deriv (by simp)
  unfold liftMult2
  exact (continuous_const.mul (contDiff_liftCut1.continuous.comp hx)).add
    ((continuous_const.mul ((continuous_apply k).comp continuous_snd)).mul (h2.comp hx))

theorem continuous_liftCut_comp (k : Fin d) (lam : ℝ) :
    Continuous fun z : ℝ × (Fin d → ℝ) => liftCut (Real.sqrt lam * z.2 k) :=
  contDiff_liftCut.continuous.comp (continuous_const.mul ((continuous_apply k).comp
    continuous_snd))

theorem continuous_coord (k : Fin d) : Continuous fun z : ℝ × (Fin d → ℝ) => z.2 k :=
  (continuous_apply k).comp continuous_snd

/-- `D_j w` as a sum of multiplier terms. -/
theorem liftWx_eq (k : Fin d) (ψ : ℝ × (Fin d → ℝ) → ℝ) (lam : ℝ) (g : ℝ × (Fin d → ℝ) → ℂ)
    (j : Fin d) :
    liftWx k ψ lam g j = fun z =>
      ((kr j k * liftMult1 k lam z : ℝ) : ℂ) * liftMollify k ψ g z +
      ((liftMult k lam z : ℝ) : ℂ) * liftMollify k ψ (dXc g j) z +
      ((-2 * kr j k * (z.2 k * liftMult k lam z) : ℝ) : ℂ) * liftMollify k (sKer ψ) (dTc g) z +
      ((-kr j k * liftMult k lam z : ℝ) : ℂ) * ∑ l, liftMollify k (zKer ψ l) (dXc g l) z := by
  funext z
  simp only [liftWx, liftDP]
  push_cast
  ring

theorem measurable_liftMollify (k : Fin d) {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : Measurable φ)
    {h : ℝ × (Fin d → ℝ) → ℂ} (hh : Measurable h) : Measurable (liftMollify k φ h) :=
  (stronglyMeasurable_liftMollify k hφ hh).measurable

theorem measurable_dTc {h : ℝ × (Fin d → ℝ) → ℂ} (hh : ContDiff ℝ 1 h) : Measurable (dTc h) :=
  (continuous_dTc hh le_rfl).measurable

theorem measurable_dXc {h : ℝ × (Fin d → ℝ) → ℂ} (hh : ContDiff ℝ 1 h) (l : Fin d) :
    Measurable (dXc h l) :=
  (continuous_dXc hh le_rfl l).measurable

/-- `L_p` bound of a sum `Σ_l P_{φ_l} h_l`. -/
theorem eLpNorm_sum_liftMollify_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (k : Fin d)
    {μ : Measure (ℝ × (Fin d → ℝ))} {φ : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {h : Fin d → ℝ × (Fin d → ℝ) → ℂ} :
    eLpNorm (fun z => ∑ l, liftMollify k (φ l) (h l) z) p μ ≤
      ∑ l, eLpNorm (liftMollify k (φ l) (h l)) p μ := by
  have : (fun z => ∑ l, liftMollify k (φ l) (h l) z) = ∑ l, liftMollify k (φ l) (h l) := by
    ext z; simp [Finset.sum_apply]
  rw [this]
  exact eLpNorm_sum_le hp1

theorem measurable_sum_liftMollify (k : Fin d) {φ : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    (hφ : ∀ l, Measurable (φ l)) {h : Fin d → ℝ × (Fin d → ℝ) → ℂ} (hh : ∀ l, Measurable (h l)) :
    Measurable fun z => ∑ l, liftMollify k (φ l) (h l) z :=
  Finset.measurable_fun_sum _ fun l _ => measurable_liftMollify k (hφ l) (hh l)

section Bounds

variable {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ∞) {k : Fin d} (T : WithBot ℝ)
  {ψ : ℝ × (Fin d → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψk : IsLiftKernel k ψ)
  {K : ℝ≥0∞} (hK : ∀ φ ∈ liftKernels ψ, 2 * ∫⁻ q, ‖φ q‖ₑ ≤ K)
  {B : ℝ} (hB1 : 1 ≤ B) (hB : ∀ r, |liftCut1 r| ≤ B ∧ |liftCut2 r| ≤ B)
  {lam : ℝ} (hlam : 1 ≤ lam) {g : ℝ × (Fin d → ℝ) → ℂ} (hg : ContDiff ℝ 1 g)
include hp1 hpt hψ hψk hK hB1 hB hlam hg

/-- **First derivatives of the lift.**
`‖D_j w‖ ≤ 2B K ‖g‖ + s⁻¹ K ‖∂_j g‖ + 2 s⁻² K ‖∂_t g‖ + s⁻¹ Σ_l K ‖∂_l g‖` on `Q`. -/
theorem eLpNorm_liftWx_le (j : Fin d) :
    eLpNorm (liftWx k ψ lam g j) p (volume.restrict (neumannCyl k T)) ≤
      ENNReal.ofReal (2 * B) * (K * eLpNorm g p (volume.restrict (neumannCyl k T))) +
      ENNReal.ofReal (Real.sqrt lam)⁻¹ *
        (K * eLpNorm (dXc g j) p (volume.restrict (neumannCyl k T))) +
      ENNReal.ofReal (2 * ((Real.sqrt lam)⁻¹ * (Real.sqrt lam)⁻¹)) *
        (K * eLpNorm (dTc g) p (volume.restrict (neumannCyl k T))) +
      ENNReal.ofReal (Real.sqrt lam)⁻¹ *
        ∑ l, K * eLpNorm (dXc g l) p (volume.restrict (neumannCyl k T)) := by
  set μ := volume.restrict (neumannCyl k T)
  have hQ := measurableSet_neumannCyl k T
  have hlam0 : 0 < lam := by linarith
  have hs0 : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam0
  have hψm := hψk.measurable
  have hsm : Measurable (sKer ψ) := (continuous_fst.mul hψk.continuous).measurable
  have hzm : ∀ l, Measurable (zKer ψ l) := fun l =>
    (((continuous_apply l).comp continuous_snd).mul hψk.continuous).measurable
  have hPψ := fun {h} (hh : Measurable h) => eLpNorm_liftMollify_le_K hp1 hpt T hψ hψk hK
    (mem_liftKernels_of_mem_liftBase (self_mem_liftBase ψ)) (h := h) hh
  have hPs := eLpNorm_liftMollify_le_K hp1 hpt T hψ hψk hK
    (mem_liftKernels_of_mem_liftBase (sKer_mem_liftBase ψ)) (measurable_dTc hg)
  have hPz := fun l => eLpNorm_liftMollify_le_K hp1 hpt T hψ hψk hK
    (mem_liftKernels_of_mem_liftBase (zKer_mem_liftBase ψ l)) (measurable_dXc hg l)
  rw [liftWx_eq]
  refine (eLpNorm_add_le hp1).trans (add_le_add ((eLpNorm_add_le hp1).trans (add_le_add
    ((eLpNorm_add_le hp1).trans (add_le_add ?_ ?_)) ?_)) ?_)
  · refine (eLpNorm_mul_le_of_abs_le hQ ((continuous_const.mul (continuous_liftMult1 k lam)))
      (measurable_liftMollify k hψm hg.continuous.measurable).aestronglyMeasurable
      fun z hz => ?_).trans (mul_le_mul_right (hPψ hg.continuous.measurable) _)
    simp only [Pi.mul_apply]
    rw [abs_mul]
    nlinarith [abs_kr_le j k, abs_nonneg (kr j k), abs_nonneg (liftMult1 k lam z),
      abs_liftMult1_le hB1 hB hlam k hz.2.le]
  · exact (eLpNorm_mul_le_of_abs_le hQ (continuous_liftMult k lam)
      (measurable_liftMollify k hψm (measurable_dXc hg j)).aestronglyMeasurable
      fun z hz => abs_liftMult_le k hlam0 hz.2.le).trans
      (mul_le_mul_right (hPψ (measurable_dXc hg j)) _)
  · refine (eLpNorm_mul_le_of_abs_le hQ
      ((continuous_const.mul ((continuous_coord k).mul (continuous_liftMult k lam))))
      (measurable_liftMollify k hsm (measurable_dTc hg)).aestronglyMeasurable
      fun z hz => ?_).trans (mul_le_mul_right hPs _)
    simp only [Pi.mul_apply]
    rw [abs_mul, abs_mul, abs_neg, abs_two]
    have := abs_mul_liftMult_le hlam k hz.2.le
    nlinarith [abs_kr_le j k, abs_nonneg (kr j k), abs_nonneg (z.2 k * liftMult k lam z)]
  · refine (eLpNorm_mul_le_of_abs_le hQ (continuous_const.mul (continuous_liftMult k lam))
      (measurable_sum_liftMollify k hzm fun l => measurable_dXc hg l).aestronglyMeasurable
      fun z hz => ?_).trans (mul_le_mul_right ((eLpNorm_sum_liftMollify_le hp1 k).trans
        (Finset.sum_le_sum fun l _ => hPz l)) _)
    simp only [Pi.mul_apply]
    rw [abs_mul, abs_neg]
    have := abs_liftMult_le k hlam0 hz.2.le
    nlinarith [abs_kr_le j k, abs_nonneg (kr j k), abs_nonneg (liftMult k lam z)]

end Bounds

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceLift

end
