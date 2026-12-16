/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceLift.FirstOrder

/-!
# The half-space lift: second spatial derivatives

For `g` of class `C²` with compact support and a `C¹` kernel `ψ` with compact support, on
`{x_k > 0}` the derivative of `liftDP k ψ g j = D_j P_ψ g` along `e_i` falls on the kernels
(`HalfSpaceLift.hasDerivAt_liftMollify_kernel`):
`x_k D_i D_j P_ψ g = liftD2P k ψ g j i`, with
`liftD2P = KP_i[ψ](∂_j g) − δ_{jk} (2 x_k (δ_{ik} P_{sψ}(∂_t g) + KP_i[sψ](∂_t g)) +
  Σ_l KP_i[z_l ψ](∂_l g))`
and `KP_i[φ] h = P_{∂_iφ} h + δ_{ik} P_{κ_φ} h` (`liftKP`;
`∂_iφ = BoundaryStraightening.spaceKernel φ e_i`,
`κ_φ = BoundaryStraightening.scaleKernel φ`) (`hasDerivAt_liftDP_line`). No division by `x_k`
appears in
`liftD2P`, so it is a globally continuous function.

Hence the second derivatives of the lift `w = x_k χ(√λ x_k) P_ψ g` are, on `{x_k > 0}`
(`hasDerivAt_liftWx_line`),
`D_i D_j w = δ_{jk} δ_{ik} m₂ P_ψ g + δ_{jk} m₁ D_i P_ψ g + δ_{ik} m₁ D_j P_ψ g +
  χ(√λ x_k) liftD2P k ψ g j i` (`liftWxx`).

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008 (Sobolev spaces `W^{1,2}_p`, Chapter 2).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceLift

open MeasureTheory Filter Topology Set ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open scoped ENNReal

variable {d : ℕ}

/-- `KP_i[φ] h = P_{∂_iφ} h + δ_{ik} P_{κ_φ} h`, so that `D_i P_φ h = x_k⁻¹ KP_i[φ] h` on
`{x_k > 0}`. -/
noncomputable def liftKP (k i : Fin d) (φ : ℝ × (Fin d → ℝ) → ℝ) (h : ℝ × (Fin d → ℝ) → ℂ)
    (z : ℝ × (Fin d → ℝ)) : ℂ :=
  liftMollify k (spaceKernel φ (Pi.single i 1)) h z + (kr i k : ℂ) *
    liftMollify k (scaleKernel φ) h z

/-- `x_k D_i D_j P_ψ g` on `{x_k > 0}`. -/
noncomputable def liftD2P (k : Fin d) (ψ : ℝ × (Fin d → ℝ) → ℝ) (g : ℝ × (Fin d → ℝ) → ℂ)
    (j i : Fin d) (z : ℝ × (Fin d → ℝ)) : ℂ :=
  liftKP k i ψ (dXc g j) z - (kr j k : ℂ) * (2 * (z.2 k : ℂ) *
    ((kr i k : ℂ) * liftMollify k (sKer ψ) (dTc g) z + liftKP k i (sKer ψ) (dTc g) z) +
    ∑ l, liftKP k i (zKer ψ l) (dXc g l) z)

/-- The second spatial derivatives of the lift (`D_i` of `liftWx k ψ λ g j`). -/
noncomputable def liftWxx (k : Fin d) (ψ : ℝ × (Fin d → ℝ) → ℝ) (lam : ℝ)
    (g : ℝ × (Fin d → ℝ) → ℂ) (j i : Fin d) (z : ℝ × (Fin d → ℝ)) : ℂ :=
  (kr j k : ℂ) * (kr i k : ℂ) * (liftMult2 k lam z : ℂ) * liftMollify k ψ g z +
    (kr j k : ℂ) * (liftMult1 k lam z : ℂ) * liftDP k ψ g i z +
    (kr i k : ℂ) * (liftMult1 k lam z : ℂ) * liftDP k ψ g j z +
    (liftCut (Real.sqrt lam * z.2 k) : ℂ) * liftD2P k ψ g j i z

theorem contDiff_dTc {h : ℝ × (Fin d → ℝ) → ℂ} (hh : ContDiff ℝ 2 h) : ContDiff ℝ 1 (dTc h) :=
  (hh.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem contDiff_dXc {h : ℝ × (Fin d → ℝ) → ℂ} (hh : ContDiff ℝ 2 h) (l : Fin d) :
    ContDiff ℝ 1 (dXc h l) :=
  (hh.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem hasCompactSupport_dTc {h : ℝ × (Fin d → ℝ) → ℂ} (hh : HasCompactSupport h) :
    HasCompactSupport (dTc h) :=
  (hh.fderiv (𝕜 := ℝ)).comp_left (g := fun A : ℝ × (Fin d → ℝ) →L[ℝ] ℂ => A (1, 0)) (by simp)

theorem hasCompactSupport_dXc {h : ℝ × (Fin d → ℝ) → ℂ} (hh : HasCompactSupport h)
    (l : Fin d) : HasCompactSupport (dXc h l) :=
  (hh.fderiv (𝕜 := ℝ)).comp_left
    (g := fun A : ℝ × (Fin d → ℝ) →L[ℝ] ℂ => A (0, Pi.single l 1)) (by simp)

theorem contDiff_sKer {ψ : ℝ × (Fin d → ℝ) → ℝ} {n : WithTop ℕ∞} (hψ : ContDiff ℝ n ψ) :
    ContDiff ℝ n (sKer ψ) :=
  contDiff_fst.mul hψ

theorem contDiff_zKer {ψ : ℝ × (Fin d → ℝ) → ℝ} {n : WithTop ℕ∞} (hψ : ContDiff ℝ n ψ)
    (l : Fin d) : ContDiff ℝ n (zKer ψ l) :=
  (by fun_prop : ContDiff ℝ n fun q : ℝ × (Fin d → ℝ) => q.2 l).mul hψ

/-- The kernel derivative of `P_φ h` along `e_i` through `z`, for `x_k > 0`. -/
theorem hasDerivAt_liftMollify_kernel_line (k i : Fin d) {φ : ℝ × (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) {h : ℝ × (Fin d → ℝ) → ℂ}
    (hh : ContDiff ℝ 1 h) (hhc : HasCompactSupport h) {z : ℝ × (Fin d → ℝ)} (hz : 0 < z.2 k) :
    HasDerivAt (fun s => liftMollify k φ h (z.1, Function.update z.2 i s))
      ((z.2 k : ℂ)⁻¹ * liftKP k i φ h z) (z.2 i) :=
  hasDerivAt_liftMollify_kernel k i hφ hφc hh hhc z.1 hz

/-- On `{x_k > 0}`: `D_i liftDP k ψ g j = x_k⁻¹ liftD2P k ψ g j i`. -/
theorem hasDerivAt_liftDP_line (k j i : Fin d) {ψ : ℝ × (Fin d → ℝ) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) {g : ℝ × (Fin d → ℝ) → ℂ}
    (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) {z : ℝ × (Fin d → ℝ)} (hz : 0 < z.2 k) :
    HasDerivAt (fun s => liftDP k ψ g j (z.1, Function.update z.2 i s))
      ((z.2 k : ℂ)⁻¹ * liftD2P k ψ g j i z) (z.2 i) := by
  have hs := contDiff_sKer hψ
  have hsc : HasCompactSupport (sKer ψ) := hψc.mul_left
  have hzc : ∀ l, HasCompactSupport (zKer ψ l) := fun l => hψc.mul_left
  have d1 := hasDerivAt_liftMollify_kernel_line k i hψ hψc (contDiff_dXc hg j)
    (hasCompactSupport_dXc hgc j) hz
  have d2 := hasDerivAt_liftMollify_kernel_line k i hs hsc (contDiff_dTc hg)
    (hasCompactSupport_dTc hgc) hz
  have d3 : ∀ l, HasDerivAt (fun s => liftMollify k (zKer ψ l) (dXc g l)
      (z.1, Function.update z.2 i s)) ((z.2 k : ℂ)⁻¹ * liftKP k i (zKer ψ l) (dXc g l) z)
      (z.2 i) := fun l =>
    hasDerivAt_liftMollify_kernel_line k i (contDiff_zKer hψ l) (hzc l) (contDiff_dXc hg l)
      (hasCompactSupport_dXc hgc l) hz
  have dc := (hasDerivAt_coord_line k i z.2 (z.2 i)).ofReal_comp
  have dsum := HasDerivAt.fun_sum (u := Finset.univ) fun l _ => d3 l
  have h := d1.sub (((((dc.const_mul (2 : ℂ)).mul d2)).add dsum).const_mul (kr j k : ℂ))
  refine h.congr_deriv ?_
  have hz0 : (z.2 k : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  simp only [liftD2P, Function.update_eq_self, ← Finset.mul_sum]
  field_simp

/-- On `{x_k > 0}`: `D_i liftWx k ψ λ g j = liftWxx k ψ λ g j i`. -/
theorem hasDerivAt_liftWx_line (k j i : Fin d) (lam : ℝ) {ψ : ℝ × (Fin d → ℝ) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) {g : ℝ × (Fin d → ℝ) → ℂ}
    (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) {z : ℝ × (Fin d → ℝ)} (hz : 0 < z.2 k) :
    HasDerivAt (fun s => liftWx k ψ lam g j (z.1, Function.update z.2 i s))
      (liftWxx k ψ lam g j i z) (z.2 i) := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have m1 := (hasDerivAt_liftMult1_line k i lam z).ofReal_comp
  have m0 := (hasDerivAt_liftMult_line k i lam z).ofReal_comp
  have P := hasDerivAt_liftMollify_line k i hψ.continuous hψc hg1 hgc z
  have DP := hasDerivAt_liftDP_line k j i hψ hψc hg hgc hz
  have h := ((m1.const_mul (kr j k : ℂ)).mul P).add (m0.mul DP)
  refine h.congr_deriv ?_
  have hz0 : (z.2 k : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  simp only [liftWxx, liftMult, Function.update_eq_self]
  push_cast
  field_simp
  ring

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceLift

end
