/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.SmoothComp

/-!
# Chain rule for `φ ∘ Ψ` in coordinates, complex-valued `φ`

The coordinate form of the chain rule of `SmoothComp`: with `D_iΦ^k = (DΦ e_i)_k`
(`dPhi`) and `D_jD_iΦ^k = (D²Φ(e_j, e_i))_k` (`d2Phi`, defined almost everywhere),

* `∂_t(u ∘ Ψ) = (∂_t u) ∘ Ψ` (`chainDT`),
* `D_i(u ∘ Ψ) = Σ_k (D_k u ∘ Ψ) D_iΦ^k` (`chainDX`),
* `D_jD_i(u ∘ Ψ) = Σ_{k,l} (D_lD_k u ∘ Ψ) D_iΦ^k D_jΦ^l + Σ_k (D_k u ∘ Ψ) D_jD_iΦ^k`
  (`chainDXX`).

For complex `φ ∈ C_c²(ℝ^{d+1})`, `φ ∘ Ψ ∈ W^{1,2}_p(Ω)` for every `Ω` with these derivatives
(`isW12pSobolev_comp_spaceMap_complex`), by applying `isW12pSobolev_comp_spaceMap_of_contDiff`
to the real and imaginary parts.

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

/-- `D_iΦ^k(x) = (DΦ(x) e_i)_k`. -/
noncomputable def dPhi (DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (i k : Fin d)
    (x : Fin d → ℝ) : ℝ :=
  DΦ x (Pi.single i 1) k

/-- `D_jD_iΦ^k(x) = (D²Φ(x)(e_j, e_i))_k`, `D²Φ = fderiv DΦ` (meaningful where `DΦ` is
differentiable, i.e. almost everywhere when `DΦ` is Lipschitz). -/
noncomputable def d2Phi (DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (i j k : Fin d)
    (x : Fin d → ℝ) : ℝ :=
  fderiv ℝ DΦ x (Pi.single j 1) (Pi.single i 1) k

/-- `∂_t(u ∘ Ψ) = (∂_t u) ∘ Ψ`. -/
def chainDT (ut : ℝ × (Fin d → ℝ) → ℂ) (Φ : (Fin d → ℝ) → Fin d → ℝ)
    (z : ℝ × (Fin d → ℝ)) : ℂ :=
  ut (spaceMap Φ z)

/-- `D_i(u ∘ Ψ) = Σ_k (D_k u ∘ Ψ) D_iΦ^k`. -/
noncomputable def chainDX (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) (Φ : (Fin d → ℝ) → Fin d → ℝ)
    (DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (i : Fin d)
    (z : ℝ × (Fin d → ℝ)) : ℂ :=
  ∑ k, ux k (spaceMap Φ z) * dPhi DΦ i k z.2

/-- `D_jD_i(u ∘ Ψ) = Σ_{k,l} (D_lD_k u ∘ Ψ) D_iΦ^k D_jΦ^l + Σ_k (D_k u ∘ Ψ) D_jD_iΦ^k`
(`uxx k l = D_l D_k u`). -/
noncomputable def chainDXX (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) (Φ : (Fin d → ℝ) → Fin d → ℝ)
    (DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (i j : Fin d)
    (z : ℝ × (Fin d → ℝ)) : ℂ :=
  (∑ k, ∑ l, uxx k l (spaceMap Φ z) * (dPhi DΦ i k z.2 * dPhi DΦ j l z.2 : ℝ)) +
    ∑ k, ux k (spaceMap Φ z) * d2Phi DΦ i j k z.2

/-- Complex derivatives of a function on `ℝ^{d+1}`: `∂_t φ`. -/
noncomputable def cDT (φ : ℝ × (Fin d → ℝ) → ℂ) (y : ℝ × (Fin d → ℝ)) : ℂ :=
  fderiv ℝ φ y dirT

/-- `D_k φ`. -/
noncomputable def cDX (φ : ℝ × (Fin d → ℝ) → ℂ) (k : Fin d) (y : ℝ × (Fin d → ℝ)) : ℂ :=
  fderiv ℝ φ y (dirX k)

/-- `D_l D_k φ`. -/
noncomputable def cDXX (φ : ℝ × (Fin d → ℝ) → ℂ) (k l : Fin d) (y : ℝ × (Fin d → ℝ)) : ℂ :=
  fderiv ℝ (cDX φ k) y (dirX l)

theorem zero_prod_eq_sum (v : Fin d → ℝ) :
    (((0 : ℝ), v) : ℝ × (Fin d → ℝ)) = ∑ k, v k • dirX k := by
  ext m
  · simp [dirX, Prod.fst_sum]
  · simp [dirX, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

theorem clm_zero_prod {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : ℝ × (Fin d → ℝ) →L[ℝ] F) (v : Fin d → ℝ) :
    A ((0 : ℝ), v) = ∑ k, v k • A (dirX k) := by
  rw [zero_prod_eq_sum, map_sum]
  simp [map_smul]

/-- For real `C²` `ψ`: `D_l D_k ψ = D²ψ(e_l, e_k)`. -/
theorem dXX_eq_fderiv_fderiv {ψ : ℝ × (Fin d → ℝ) → ℝ} (hψ : ContDiff ℝ 2 ψ) (k l : Fin d)
    (y : ℝ × (Fin d → ℝ)) :
    dXX ψ k l y = fderiv ℝ (fderiv ℝ ψ) y (dirX l) (dirX k) := by
  have h1 : Differentiable ℝ (fderiv ℝ ψ) :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have h := (h1 y).hasFDerivAt.clm_apply (hasFDerivAt_const (dirX k : ℝ × (Fin d → ℝ)) y)
  rw [dXX]
  have e : dX ψ k = fun y => fderiv ℝ ψ y (dirX k) := rfl
  rw [e, h.fderiv]
  simp

/-- Coordinate form of `compDX`. -/
theorem compDX_eq_sum {ψ : ℝ × (Fin d → ℝ) → ℝ} (Φ : (Fin d → ℝ) → Fin d → ℝ)
    (DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (i : Fin d) (z : ℝ × (Fin d → ℝ)) :
    compDX ψ Φ DΦ i z = ∑ k, dX ψ k (spaceMap Φ z) * dPhi DΦ i k z.2 := by
  rw [compDX, clm_zero_prod]
  simp [dX, dPhi, smul_eq_mul, mul_comm]

/-- Coordinate form of `compDXX`. -/
theorem compDXX_eq_sum {ψ : ℝ × (Fin d → ℝ) → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (Φ : (Fin d → ℝ) → Fin d → ℝ) (DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (i j : Fin d) (z : ℝ × (Fin d → ℝ)) :
    compDXX ψ Φ DΦ i j z = (∑ k, ∑ l, dXX ψ k l (spaceMap Φ z) *
      (dPhi DΦ i k z.2 * dPhi DΦ j l z.2)) +
        ∑ k, dX ψ k (spaceMap Φ z) * d2Phi DΦ i j k z.2 := by
  rw [compDXX, clm_zero_prod (fderiv ℝ (fderiv ℝ ψ) (spaceMap Φ z)), sum_apply,
    clm_zero_prod (fderiv ℝ ψ (spaceMap Φ z))]
  congr 1
  · conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_apply, clm_zero_prod, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dXX_eq_fderiv_fderiv hψ, smul_eq_mul]
    simp only [dPhi]
    ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [dX, d2Phi, smul_eq_mul]
    ring

/-- `D(L ∘ g)(y) w = L(Dg(y) w)` for a continuous linear `L : ℂ → ℝ`. -/
theorem fderiv_clm_comp_apply (L : ℂ →L[ℝ] ℝ) {g : ℝ × (Fin d → ℝ) → ℂ}
    {y : ℝ × (Fin d → ℝ)} (hg : DifferentiableAt ℝ g y) (w : ℝ × (Fin d → ℝ)) :
    fderiv ℝ (fun y => L (g y)) y w = L (fderiv ℝ g y w) := by
  rw [show (fun y => L (g y)) = L ∘ g from rfl, (L.hasFDerivAt.comp y hg.hasFDerivAt).fderiv]
  rfl

theorem contDiff_cDX {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : ContDiff ℝ 2 φ) (k : Fin d) :
    ContDiff ℝ 1 (cDX φ k) :=
  (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem differentiable_cDX {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : ContDiff ℝ 2 φ) (k : Fin d) :
    Differentiable ℝ (cDX φ k) :=
  (contDiff_cDX hφ k).differentiable one_ne_zero

theorem dX_clm_comp (L : ℂ →L[ℝ] ℝ) {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : Differentiable ℝ φ)
    (k : Fin d) : dX (fun y => L (φ y)) k = fun y => L (cDX φ k y) :=
  funext fun y => fderiv_clm_comp_apply L (hφ y) _

theorem dXX_clm_comp (L : ℂ →L[ℝ] ℝ) {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : ContDiff ℝ 2 φ)
    (k l : Fin d) (y : ℝ × (Fin d → ℝ)) :
    dXX (fun y => L (φ y)) k l y = L (cDXX φ k l y) := by
  rw [dXX, dX_clm_comp L (hφ.differentiable (by norm_num)) k]
  exact fderiv_clm_comp_apply L (differentiable_cDX hφ k y) _

theorem compDT_clm_comp (L : ℂ →L[ℝ] ℝ) {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : Differentiable ℝ φ)
    (Φ : (Fin d → ℝ) → Fin d → ℝ) (z : ℝ × (Fin d → ℝ)) :
    compDT (fun y => L (φ y)) Φ z = L (cDT φ (spaceMap Φ z)) :=
  fderiv_clm_comp_apply L (hφ _) _

/-- **Chain rule for `φ ∘ Ψ`, complex `φ ∈ C_c²`, coordinate form.** -/
theorem isW12pSobolev_comp_spaceMap_complex {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    (Ω : Set (ℝ × (Fin d → ℝ))) {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : ContDiff ℝ 2 φ) {R₀ : ℝ}
    (hφR : ∀ y, R₀ < ‖y‖ → φ y = 0) {Φ : (Fin d → ℝ) → Fin d → ℝ}
    {DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M : ℝ}
    (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x) (hDΦ : LipschitzWith K DΦ) (hM : ∀ x, ‖DΦ x‖ ≤ M)
    (hanti : AntilipschitzWith L Φ) :
    IsW12pSobolev p Ω (fun z => φ (spaceMap Φ z)) (chainDT (cDT φ) Φ)
      (chainDX (cDX φ) Φ DΦ) (chainDXX (cDX φ) (cDXX φ) Φ DΦ) := by
  have hφd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hr := isW12pSobolev_comp_spaceMap_of_contDiff hp1 hp Ω
    (Complex.reCLM.contDiff.comp hφ) (R₀ := R₀)
    (fun y hy => by simp [hφR y hy]) hΦ hDΦ hM hanti
  have hi := isW12pSobolev_comp_spaceMap_of_contDiff hp1 hp Ω
    (Complex.imCLM.contDiff.comp hφ) (R₀ := R₀)
    (fun y hy => by simp [hφR y hy]) hΦ hDΦ hM hanti
  have H := hr.add (hi.const_smul Complex.I)
  have hψr : ContDiff ℝ 2 fun y => Complex.reCLM (φ y) := Complex.reCLM.contDiff.comp hφ
  have hψi : ContDiff ℝ 2 fun y => Complex.imCLM (φ y) := Complex.imCLM.contDiff.comp hφ
  convert H using 1
  · funext z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm]
    exact (Complex.re_add_im _).symm
  · funext z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, chainDT]
    have e1 := compDT_clm_comp Complex.reCLM hφd Φ z
    have e2 := compDT_clm_comp Complex.imCLM hφd Φ z
    simp only [Function.comp_def] at e1 e2 ⊢
    rw [e1, e2, Complex.reCLM_apply, Complex.imCLM_apply, mul_comm]
    exact (Complex.re_add_im _).symm
  · funext i z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, chainDX, Function.comp_def]
    rw [compDX_eq_sum, compDX_eq_sum]
    simp only [dX_clm_comp Complex.reCLM hφd, dX_clm_comp Complex.imCLM hφd]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Complex.reCLM_apply, Complex.imCLM_apply]
    conv_lhs => rw [← Complex.re_add_im (cDX φ k (spaceMap Φ z))]
    ring
  · funext i j z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, chainDXX, Function.comp_def]
    rw [compDXX_eq_sum hψr, compDXX_eq_sum hψi]
    simp only [dX_clm_comp Complex.reCLM hφd, dX_clm_comp Complex.imCLM hφd]
    simp only [dXX_clm_comp Complex.reCLM hφ, dXX_clm_comp Complex.imCLM hφ]
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im, Complex.re_sum, Complex.im_sum]

end ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
