/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceLift.LpBound
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.ScaleMollifierC1
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The variable-scale mollifier of the half-space lift: smooth data

For `h : ℝ × ℝ^d → ℂ` of class `C¹` with compact support and a `C¹` kernel `φ` with compact
support, the mollifier `P_φ h(t, x) = ∫ h(t − x_k² s, x − x_k z) φ(s, z)` (`liftMollify`) is
expressed through the boundary-scale mollifier `E_φ m(t, ρ, y)`
(`BoundaryStraightening.scaleMollify`) at
`ρ = x_k`, `y = x`, applied to the real and imaginary parts of `h` (`liftMollify_eq`). This gives:

* `continuous_liftMollify`: `P_φ h` is continuous on `ℝ^{d+1}`, including `x_k = 0`;
* `norm_liftMollify_le`: `‖P_φ h‖ ≤ K ∫ |φ|` if `‖h‖ ≤ K`;
* `liftMollify_of_eq_zero`: `P_φ h(t, x) = h(t, x) ∫ φ` on `{x_k = 0}`;
* `hasDerivAt_liftMollify_kernel`: for `x_k > 0`, the derivative along `e_j` falls on the kernel,
  `D_j P_φ h = x_k⁻¹ (P_{∂_jφ} h + δ_{jk} P_{κ_φ} h)`, with
  `∂_jφ = BoundaryStraightening.spaceKernel φ e_j` and
  `κ_φ = BoundaryStraightening.scaleKernel φ` (the derivative of the parabolic dilation of `φ`);
* `hasDerivAt_liftMollify_time`: the time derivative falls on `h`, `∂_t P_φ h = P_φ (∂_t h)`.

`exists_isBoundaryCoeff`: a real `C¹` function with compact support lies in the class
`M_1(K, L, H)` (`BoundaryStraightening.IsBoundaryCoeff`).

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008 (Sobolev spaces `W^{1,2}_p`, Chapter 2).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceLift

open MeasureTheory Filter Topology Set
open ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

variable {d : ℕ}

theorem continuous_liftPt_left (k : Fin d) (z : ℝ × (Fin d → ℝ)) :
    Continuous fun q : ℝ × (Fin d → ℝ) => liftPt k q z := by
  unfold liftPt; fun_prop

/-- A real `C¹` function with compact support is in `M_1(K, L, H)` for some `K`, `L`, `H`. -/
theorem exists_isBoundaryCoeff {m : ℝ × (Fin d → ℝ) → ℝ} (hm : ContDiff ℝ 1 m)
    (hmc : HasCompactSupport m) : ∃ K L H : ℝ, IsBoundaryCoeff 1 K L H m := by
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hmc hm one_ne_zero
  obtain ⟨K, hK⟩ := hm.continuous.bounded_above_of_compact_support hmc
  refine ⟨K, C, C, ⟨fun q => by simpa [Real.norm_eq_abs] using hK q, fun t y y' => ?_,
    fun t t' y => ?_⟩⟩
  · have h := hC.dist_le_mul (t, y) (t, y')
    rwa [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm] at h
  · have h := hC.dist_le_mul (t, y) (t', y)
    rwa [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
      ← Real.rpow_one |t - t'|] at h

theorem integrable_liftMollify_integrand (k : Fin d) {φ : ℝ × (Fin d → ℝ) → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) {h : ℝ × (Fin d → ℝ) → ℂ}
    (hh : Continuous h) (z : ℝ × (Fin d → ℝ)) :
    Integrable fun q => h (liftPt k q z) * (φ q : ℂ) :=
  ((hh.comp (continuous_liftPt_left k z)).mul
    (Complex.continuous_ofReal.comp hφ)).integrable_of_hasCompactSupport
    (hφc.comp_left Complex.ofReal_zero).mul_left

/-- The real part of `P_φ h` is `BoundaryStraightening.scaleMollify` of `Re h` at `ρ = x_k`,
`y = x`. -/
theorem re_liftMollify (k : Fin d) {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) {h : ℝ × (Fin d → ℝ) → ℂ} (hh : Continuous h)
    (z : ℝ × (Fin d → ℝ)) :
    (liftMollify k φ h z).re = scaleMollify φ (fun q => (h q).re) z.1 (z.2 k) z.2 := by
  rw [liftMollify, ← RCLike.re_to_complex,
    ← integral_re (integrable_liftMollify_integrand k hφ hφc hh z)]
  simp [scaleMollify, liftPt]

/-- The imaginary part of `P_φ h` is `BoundaryStraightening.scaleMollify` of `Im h`. -/
theorem im_liftMollify (k : Fin d) {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) {h : ℝ × (Fin d → ℝ) → ℂ} (hh : Continuous h)
    (z : ℝ × (Fin d → ℝ)) :
    (liftMollify k φ h z).im = scaleMollify φ (fun q => (h q).im) z.1 (z.2 k) z.2 := by
  rw [liftMollify, ← RCLike.im_to_complex,
    ← integral_im (integrable_liftMollify_integrand k hφ hφc hh z)]
  simp [scaleMollify, liftPt]

theorem liftMollify_eq (k : Fin d) {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) {h : ℝ × (Fin d → ℝ) → ℂ} (hh : Continuous h)
    (z : ℝ × (Fin d → ℝ)) :
    liftMollify k φ h z = (scaleMollify φ (fun q => (h q).re) z.1 (z.2 k) z.2 : ℂ) +
      (scaleMollify φ (fun q => (h q).im) z.1 (z.2 k) z.2 : ℂ) * Complex.I := by
  rw [← re_liftMollify k hφ hφc hh, ← im_liftMollify k hφ hφc hh, Complex.re_add_im]

theorem contDiff_re_comp {n : WithTop ℕ∞} {h : ℝ × (Fin d → ℝ) → ℂ} (hh : ContDiff ℝ n h) :
    ContDiff ℝ n fun q => (h q).re :=
  Complex.reCLM.contDiff.comp hh

theorem contDiff_im_comp {n : WithTop ℕ∞} {h : ℝ × (Fin d → ℝ) → ℂ} (hh : ContDiff ℝ n h) :
    ContDiff ℝ n fun q => (h q).im :=
  Complex.imCLM.contDiff.comp hh

/-- `P_φ h` is continuous on `ℝ^{d+1}` (including the boundary `x_k = 0`). -/
theorem continuous_liftMollify (k : Fin d) {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) {h : ℝ × (Fin d → ℝ) → ℂ} (hh : ContDiff ℝ 1 h)
    (hhc : HasCompactSupport h) : Continuous (liftMollify k φ h) := by
  obtain ⟨K₁, L₁, H₁, h₁⟩ := exists_isBoundaryCoeff (contDiff_re_comp hh)
    (hhc.comp_left Complex.zero_re)
  obtain ⟨K₂, L₂, H₂, h₂⟩ := exists_isBoundaryCoeff (contDiff_im_comp hh)
    (hhc.comp_left Complex.zero_im)
  have hz : Continuous fun z : ℝ × (Fin d → ℝ) => (z.1, z.2 k, z.2) := by fun_prop
  have c₁ := (continuous_scaleMollify h₁ one_pos hφ hφc).comp hz
  have c₂ := (continuous_scaleMollify h₂ one_pos hφ hφc).comp hz
  have : liftMollify k φ h = fun z =>
      (scaleMollify φ (fun q => (h q).re) z.1 (z.2 k) z.2 : ℂ) +
        (scaleMollify φ (fun q => (h q).im) z.1 (z.2 k) z.2 : ℂ) * Complex.I :=
    funext (liftMollify_eq k hφ hφc hh.continuous)
  rw [this]
  exact (Complex.continuous_ofReal.comp c₁).add
    ((Complex.continuous_ofReal.comp c₂).mul continuous_const)

/-- `‖P_φ h‖ ≤ K ∫ |φ|` if `‖h‖ ≤ K`. -/
theorem norm_liftMollify_le (k : Fin d) {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) {h : ℝ × (Fin d → ℝ) → ℂ} {K : ℝ} (hK : ∀ q, ‖h q‖ ≤ K)
    (z : ℝ × (Fin d → ℝ)) : ‖liftMollify k φ h z‖ ≤ K * ∫ q, |φ q| := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((hφ.abs.integrable_of_hasCompactSupport (hφc.comp_left abs_zero)).const_mul K)
    (ae_of_all _ fun q => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hK _) (abs_nonneg _)

/-- On the boundary `x_k = 0`: `P_φ h(t, x) = h(t, x) ∫ φ`. -/
theorem liftMollify_of_eq_zero (k : Fin d) (φ : ℝ × (Fin d → ℝ) → ℝ)
    (h : ℝ × (Fin d → ℝ) → ℂ) {z : ℝ × (Fin d → ℝ)} (hz : z.2 k = 0) :
    liftMollify k φ h z = h z * ((∫ q, φ q : ℝ) : ℂ) := by
  simp [liftMollify, liftPt, hz, integral_const_mul, integral_complex_ofReal]

/-- The derivative of `E_φ m(t, x_k, x)` along `e_j` for `x_k > 0` (kernel form). -/
theorem hasDerivAt_scaleMollify_line {θ K L H : ℝ} {m : ℝ × (Fin d → ℝ) → ℝ}
    (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ) (k j : Fin d) {φ : ℝ × (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (t : ℝ) {x : Fin d → ℝ} (hx : 0 < x k) :
    HasDerivAt (fun s => scaleMollify φ m t (Function.update x j s k) (Function.update x j s))
      ((x k)⁻¹ * (scaleMollify (spaceKernel φ (Pi.single j 1)) m t (x k) x +
        (Pi.single j (1 : ℝ) : Fin d → ℝ) k * scaleMollify (scaleKernel φ) m t (x k) x)) (x j) := by
  have hS := hasStrictFDerivAt_scaleMollify_spatial hm hθ hφ hφc t (u := (x k, x)) hx
  have h1 := hasDerivAt_update x j (x j)
  have hin : HasDerivAt (fun s => (Function.update x j s k, Function.update x j s))
      ((Pi.single j (1 : ℝ) : Fin d → ℝ) k, Pi.single j 1) (x j) :=
    (hasDerivAt_pi.1 h1 k).prodMk h1
  have h2 := hS.hasFDerivAt.comp_hasDerivAt_of_eq (x j) hin (by simp)
  refine h2.congr_deriv ?_
  simp only [ContinuousLinearMap.coprod_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]
  rw [scaleMollifySpaceDeriv_apply hm hθ hφ hφc]
  ring

/-- For `x_k > 0` the derivative of `P_φ h` along `e_j` falls on the kernel:
`D_j P_φ h = x_k⁻¹ (P_{∂_jφ} h + δ_{jk} P_{κ_φ} h)`. -/
theorem hasDerivAt_liftMollify_kernel (k j : Fin d) {φ : ℝ × (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) {h : ℝ × (Fin d → ℝ) → ℂ}
    (hh : ContDiff ℝ 1 h) (hhc : HasCompactSupport h) (t : ℝ) {x : Fin d → ℝ} (hx : 0 < x k) :
    HasDerivAt (fun s => liftMollify k φ h (t, Function.update x j s))
      ((x k : ℂ)⁻¹ * (liftMollify k (spaceKernel φ (Pi.single j 1)) h (t, x) +
        ((Pi.single j (1 : ℝ) : Fin d → ℝ) k : ℂ) * liftMollify k (scaleKernel φ) h (t, x)))
      (x j) := by
  obtain ⟨K₁, L₁, H₁, h₁⟩ := exists_isBoundaryCoeff (contDiff_re_comp hh)
    (hhc.comp_left Complex.zero_re)
  obtain ⟨K₂, L₂, H₂, h₂⟩ := exists_isBoundaryCoeff (contDiff_im_comp hh)
    (hhc.comp_left Complex.zero_im)
  have hsk : Continuous (spaceKernel φ (Pi.single j 1)) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hskc : HasCompactSupport (spaceKernel φ (Pi.single j 1)) :=
    hasCompactSupport_spaceKernel hφc _
  have hck : Continuous (scaleKernel φ) := continuous_scaleKernel hφ
  have hckc : HasCompactSupport (scaleKernel φ) := hasCompactSupport_scaleKernel hφ hφc
  have d₁ := (hasDerivAt_scaleMollify_line h₁ one_pos k j hφ hφc t hx).ofReal_comp
  have d₂ := (hasDerivAt_scaleMollify_line h₂ one_pos k j hφ hφc t hx).ofReal_comp
  have heq : (fun s => liftMollify k φ h (t, Function.update x j s)) = fun s =>
      ((scaleMollify φ (fun q => (h q).re) t (Function.update x j s k)
        (Function.update x j s) : ℝ) : ℂ) +
      ((scaleMollify φ (fun q => (h q).im) t (Function.update x j s k)
        (Function.update x j s) : ℝ) : ℂ) * Complex.I :=
    funext fun s => liftMollify_eq k hφ.continuous hφc hh.continuous _
  rw [heq]
  refine (d₁.add (d₂.mul_const Complex.I)).congr_deriv ?_
  rw [liftMollify_eq k hsk hskc hh.continuous, liftMollify_eq k hck hckc hh.continuous]
  push_cast
  ring

/-- The time derivative of `P_φ h` falls on `h`: `∂_t P_φ h = P_φ (∂_t h)`. -/
theorem hasDerivAt_liftMollify_time (k : Fin d) {φ : ℝ × (Fin d → ℝ) → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) {h : ℝ × (Fin d → ℝ) → ℂ}
    (hh : ContDiff ℝ 1 h) (hhc : HasCompactSupport h) (t : ℝ) (x : Fin d → ℝ) :
    HasDerivAt (fun τ => liftMollify k φ h (τ, x))
      (liftMollify k φ (fun z => fderiv ℝ h z (1, 0)) (t, x)) t := by
  have hd : Continuous (fun z => fderiv ℝ h z (1, 0)) :=
    (hh.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨M, hM⟩ := (hh.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hhc.fderiv (𝕜 := ℝ))
  have hφi : Integrable fun q => |φ q| :=
    hφ.abs.integrable_of_hasCompactSupport (hφc.comp_left abs_zero)
  have hpt : ∀ (τ : ℝ) (q : ℝ × (Fin d → ℝ)),
      HasDerivAt (fun τ' => liftPt k q (τ', x)) ((1 : ℝ), (0 : Fin d → ℝ)) τ := fun τ q => by
    change HasDerivAt (fun τ' => (τ' - x k ^ 2 * q.1, x - x k • q.2)) _ τ
    exact HasDerivAt.prodMk ((hasDerivAt_id' τ).sub_const _) (hasDerivAt_const τ (x - x k • q.2))
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := t) (μ := volume)
    (F := fun τ q => h (liftPt k q (τ, x)) * (φ q : ℂ))
    (F' := fun τ q => fderiv ℝ h (liftPt k q (τ, x)) (1, 0) * (φ q : ℂ))
    (bound := fun q => M * |φ q|) (s := univ) univ_mem
    (Eventually.of_forall fun τ =>
      (integrable_liftMollify_integrand k hφ hφc hh.continuous (τ, x)).aestronglyMeasurable)
    (integrable_liftMollify_integrand k hφ hφc hh.continuous (t, x))
    (integrable_liftMollify_integrand k hφ hφc hd (t, x)).aestronglyMeasurable
    (ae_of_all _ fun q τ _ => ?_) (hφi.const_mul M)
    (ae_of_all _ fun q τ _ => ?_)
  · exact key.2
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have : ‖((1 : ℝ), (0 : Fin d → ℝ))‖ = 1 := by simp
    rw [this, mul_one]
    exact hM _
  · have hdh := (hh.differentiable one_ne_zero (liftPt k q (τ, x))).hasFDerivAt
    exact (hdh.comp_hasDerivAt τ (hpt τ q)).mul_const _

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceLift

end
