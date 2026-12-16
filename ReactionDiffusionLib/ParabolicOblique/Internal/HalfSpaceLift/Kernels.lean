/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceLift.Lift

/-!
# Kernels of the half-space lift and linearity of the variable-scale mollifier

`IsLiftKernel k φ`: `φ` is continuous with compact support and vanishes outside the closed set
`{(s, z) : s ≤ 0, z_k ≤ 1/2}`. Such kernels read only values in `{t > T, x_k > 0}`
(`HalfSpaceLift.eLpNorm_liftMollify_neumannCyl_le`). The class is stable under
* multiplication by a continuous function (`IsLiftKernel.mul_left`), e.g. `s φ`, `z_l φ`;
* the derivative kernels `BoundaryStraightening.spaceKernel φ e` (`IsLiftKernel.spaceKernel`) and
  the dilation derivative `BoundaryStraightening.scaleKernel φ` (`IsLiftKernel.scaleKernel`), for
  `φ` of class
  `C¹`.

Further: `liftMollify_eq_zero_of_far` (compact support of `P_φ h` on `|x_k| ≤ 1`) and linearity of
`P_φ h` in `h` and in `φ` for continuous data (`liftMollify_add`, `liftMollify_sub`,
`liftMollify_smul`, `liftMollify_sum`, `liftMollify_add_kernel`).

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008 (Sobolev spaces `W^{1,2}_p`, Chapter 2).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceLift

open MeasureTheory Filter Topology Set ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open scoped ENNReal

variable {d : ℕ}

/-- The support set `{(s, z) : s ≤ 0, z_k ≤ 1/2}` of lift kernels. -/
def liftKernelSet (k : Fin d) : Set (ℝ × (Fin d → ℝ)) := {q | q.1 ≤ 0 ∧ q.2 k ≤ 1 / 2}

theorem isClosed_liftKernelSet (k : Fin d) : IsClosed (liftKernelSet k) :=
  (isClosed_le continuous_fst continuous_const).inter
    (isClosed_le ((continuous_apply k).comp continuous_snd) continuous_const)

/-- A lift kernel: continuous, compact support, vanishing outside `{s ≤ 0, z_k ≤ 1/2}`. -/
structure IsLiftKernel (k : Fin d) (φ : ℝ × (Fin d → ℝ) → ℝ) : Prop where
  continuous : Continuous φ
  hasCompactSupport : HasCompactSupport φ
  supp : ∀ q, φ q ≠ 0 → q.1 ≤ 0 ∧ q.2 k ≤ 1 / 2

namespace IsLiftKernel

variable {k : Fin d} {φ : ℝ × (Fin d → ℝ) → ℝ}

theorem measurable (hφ : IsLiftKernel k φ) : Measurable φ := hφ.continuous.measurable

theorem integrable (hφ : IsLiftKernel k φ) : Integrable φ :=
  hφ.continuous.integrable_of_hasCompactSupport hφ.hasCompactSupport

theorem lintegral_ne_top (hφ : IsLiftKernel k φ) : ∫⁻ q, ‖φ q‖ₑ ≠ ∞ :=
  hφ.integrable.2.ne

theorem tsupport_subset (hφ : IsLiftKernel k φ) : tsupport φ ⊆ liftKernelSet k :=
  closure_minimal (fun q hq => hφ.supp q hq) (isClosed_liftKernelSet k)

theorem mul_left (hφ : IsLiftKernel k φ) {c : ℝ × (Fin d → ℝ) → ℝ} (hc : Continuous c) :
    IsLiftKernel k fun q => c q * φ q :=
  ⟨hc.mul hφ.continuous, hφ.hasCompactSupport.mul_left,
    fun q hq => hφ.supp q (right_ne_zero_of_mul hq)⟩

theorem add {ψ : ℝ × (Fin d → ℝ) → ℝ} (hφ : IsLiftKernel k φ) (hψ : IsLiftKernel k ψ) :
    IsLiftKernel k (φ + ψ) :=
  ⟨hφ.continuous.add hψ.continuous, hφ.hasCompactSupport.add hψ.hasCompactSupport,
    fun q hq => by
      by_cases h : φ q = 0
      · exact hψ.supp q (by simpa [h] using hq)
      · exact hφ.supp q h⟩

theorem spaceKernel (hφ : IsLiftKernel k φ) (hφ1 : ContDiff ℝ 1 φ) (e : Fin d → ℝ) :
    IsLiftKernel k (BoundaryStraightening.spaceKernel φ e) :=
  ⟨(hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const,
    hasCompactSupport_spaceKernel hφ.hasCompactSupport e, fun q hq => by
      have h1 : q ∈ Function.support (fderiv ℝ φ) := fun h => hq (by
        simp [BoundaryStraightening.spaceKernel, show fderiv ℝ φ q = 0 from h])
      exact hφ.tsupport_subset (support_fderiv_subset ℝ h1)⟩

theorem scaleKernel (hφ : IsLiftKernel k φ) (hφ1 : ContDiff ℝ 1 φ) :
    IsLiftKernel k (BoundaryStraightening.scaleKernel φ) := by
  refine ⟨continuous_scaleKernel hφ1, hasCompactSupport_scaleKernel hφ1 hφ.hasCompactSupport,
    fun q hq => ?_⟩
  by_contra hS
  have hq' : q ∉ tsupport φ := fun h => hS (hφ.tsupport_subset h)
  rw [notMem_tsupport_iff_eventuallyEq] at hq'
  have hcont : Tendsto (fun l : ℝ => (((l ^ 2)⁻¹ * q.1, l⁻¹ • q.2) : ℝ × (Fin d → ℝ)))
      (𝓝 1) (𝓝 q) := by
    have h1 : ContinuousAt (fun l : ℝ => (((l ^ 2)⁻¹ * q.1, l⁻¹ • q.2) : ℝ × (Fin d → ℝ)))
        1 := by fun_prop (disch := norm_num)
    simpa using h1.tendsto
  have hev : (fun l => dilateKernel φ l q) =ᶠ[𝓝 1] fun _ => 0 := by
    filter_upwards [hcont.eventually hq'] with l hl
    simp [dilateKernel, hl]
  have hd := hasDerivAt_dilateKernel hφ1 one_ne_zero q
  have h0 : HasDerivAt (fun l => dilateKernel φ l q) 0 1 :=
    (hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
  exact hq (hd.unique h0)

end IsLiftKernel

/-- `P_φ h(t, x) = 0` if `|x_k| ≤ 1`, `φ` vanishes outside the ball of radius `Rφ`, `h` outside
the ball of radius `Rh`, and `‖(t, x)‖ > Rh + Rφ`. -/
theorem liftMollify_eq_zero_of_far (k : Fin d) {φ : ℝ × (Fin d → ℝ) → ℝ} {Rφ : ℝ}
    (hφR : ∀ q, Rφ < ‖q‖ → φ q = 0) {h : ℝ × (Fin d → ℝ) → ℂ} {Rh : ℝ}
    (hhR : ∀ p, Rh < ‖p‖ → h p = 0) {z : ℝ × (Fin d → ℝ)} (hz1 : |z.2 k| ≤ 1)
    (hz : Rh + Rφ < ‖z‖) : liftMollify k φ h z = 0 := by
  rw [liftMollify]
  refine integral_eq_zero_of_ae (ae_of_all _ fun q => ?_)
  by_cases hq : Rφ < ‖q‖
  · simp [hφR q hq]
  push Not at hq
  have hdist : ‖liftPt k q z - z‖ ≤ Rφ := by
    have h1 : |z.2 k ^ 2 * q.1| ≤ ‖q‖ := by
      rw [abs_mul, abs_pow]
      have : |q.1| ≤ ‖q‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le q
      have hz2 : |z.2 k| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (z.2 k)]
      nlinarith [abs_nonneg q.1]
    have h2 : ‖z.2 k • q.2‖ ≤ ‖q‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      nlinarith [norm_snd_le q, norm_nonneg q.2, abs_nonneg (z.2 k)]
    refine le_trans ?_ hq
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · change ‖(z.1 - z.2 k ^ 2 * q.1) - z.1‖ ≤ ‖q‖
      rw [sub_sub_cancel_left, norm_neg, Real.norm_eq_abs]; exact h1
    · change ‖(z.2 - z.2 k • q.2) - z.2‖ ≤ ‖q‖
      rw [sub_sub_cancel_left, norm_neg]; exact h2
  have : Rh < ‖liftPt k q z‖ := by
    have := norm_sub_norm_le z (z - liftPt k q z)
    rw [sub_sub_cancel] at this
    have h3 : ‖z - liftPt k q z‖ = ‖liftPt k q z - z‖ := norm_sub_rev _ _
    linarith
  simp [hhR _ this]

section Linear

variable (k : Fin d) {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : Continuous φ)
  (hφc : HasCompactSupport φ)
include hφ hφc

theorem liftMollify_add {h₁ h₂ : ℝ × (Fin d → ℝ) → ℂ} (h₁c : Continuous h₁)
    (h₂c : Continuous h₂) (z : ℝ × (Fin d → ℝ)) :
    liftMollify k φ (h₁ + h₂) z = liftMollify k φ h₁ z + liftMollify k φ h₂ z := by
  simp only [liftMollify, Pi.add_apply, add_mul]
  exact integral_add (integrable_liftMollify_integrand k hφ hφc h₁c z)
    (integrable_liftMollify_integrand k hφ hφc h₂c z)

theorem liftMollify_sub {h₁ h₂ : ℝ × (Fin d → ℝ) → ℂ} (h₁c : Continuous h₁)
    (h₂c : Continuous h₂) (z : ℝ × (Fin d → ℝ)) :
    liftMollify k φ (h₁ - h₂) z = liftMollify k φ h₁ z - liftMollify k φ h₂ z := by
  simp only [liftMollify, Pi.sub_apply, sub_mul]
  exact integral_sub (integrable_liftMollify_integrand k hφ hφc h₁c z)
    (integrable_liftMollify_integrand k hφ hφc h₂c z)

omit hφ hφc in
theorem liftMollify_smul (c : ℂ) (h : ℝ × (Fin d → ℝ) → ℂ) (z : ℝ × (Fin d → ℝ)) :
    liftMollify k φ (c • h) z = c * liftMollify k φ h z := by
  simp only [liftMollify, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

theorem liftMollify_sum {ι : Type*} (s : Finset ι) {h : ι → ℝ × (Fin d → ℝ) → ℂ}
    (hc : ∀ i, Continuous (h i)) (z : ℝ × (Fin d → ℝ)) :
    liftMollify k φ (∑ i ∈ s, h i) z = ∑ i ∈ s, liftMollify k φ (h i) z := by
  simp only [liftMollify, Finset.sum_apply, Finset.sum_mul]
  exact integral_finsetSum s fun i _ => integrable_liftMollify_integrand k hφ hφc (hc i) z

omit hφ hφc in
theorem liftMollify_add_kernel {ψ : ℝ × (Fin d → ℝ) → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    {h : ℝ × (Fin d → ℝ) → ℂ} (hh : Continuous h) (z : ℝ × (Fin d → ℝ)) :
    liftMollify k (φ + ψ) h z = liftMollify k φ h z + liftMollify k ψ h z := by
  simp only [liftMollify, Pi.add_apply, Complex.ofReal_add, mul_add]
  exact integral_add (integrable_liftMollify_integrand k hφ hφc hh z)
    (integrable_liftMollify_integrand k hψ hψc hh z)

end Linear

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceLift

end
