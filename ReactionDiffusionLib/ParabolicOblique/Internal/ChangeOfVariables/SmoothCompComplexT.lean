/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.SmoothCompT
public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.SmoothCompComplex

/-!
# Chain rule for `φ ∘ Ψ` in coordinates, time-dependent `Ψ`, complex `φ`

Time-dependent change of variables. With `D_iΦ^k(t, x) = (D_xΦ(t, x) e_i)_k` (`dPhiT`) and
`D_jD_iΦ^k = (D_x²Φ(t, x)(e_j, e_i))_k` (`d2PhiT`):

* `∂_t(u ∘ Ψ) = (∂_t u) ∘ Ψ + Σ_k (D_k u ∘ Ψ) ∂_tΦ^k` (`chainDTT`, the drift term),
* `D_i(u ∘ Ψ) = Σ_k (D_k u ∘ Ψ) D_iΦ^k` (`chainDXT`),
* `D_jD_i(u ∘ Ψ) = Σ_{k,l} (D_lD_k u ∘ Ψ) D_iΦ^k D_jΦ^l + Σ_k (D_k u ∘ Ψ) D_jD_iΦ^k`
  (`chainDXXT`).

For complex `φ ∈ C_c²`, `φ ∘ Ψ ∈ W^{1,2}_p(Ω)` with these derivatives
(`isW12pSobolev_comp_timeMap_complex`).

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

/-- `D_iΦ^k(t, x)`, as a function of `z = (t, x)`. -/
noncomputable def dPhiT (DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (i k : Fin d)
    (z : ℝ × (Fin d → ℝ)) : ℝ :=
  DΦ z.1 z.2 (Pi.single i 1) k

/-- `D_jD_iΦ^k(t, x) = (D_x²Φ(t, x)(e_j, e_i))_k`. -/
noncomputable def d2PhiT (DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (i j k : Fin d) (z : ℝ × (Fin d → ℝ)) : ℝ :=
  fderiv ℝ (DΦ z.1) z.2 (Pi.single j 1) (Pi.single i 1) k

/-- `∂_t(u ∘ Ψ) = (∂_t u) ∘ Ψ + Σ_k (D_k u ∘ Ψ) ∂_tΦ^k`. -/
noncomputable def chainDTT (ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ) (z : ℝ × (Fin d → ℝ)) : ℂ :=
  ut (timeMap Φ z) + ∑ k, ux k (timeMap Φ z) * Φt z.1 z.2 k

/-- `D_i(u ∘ Ψ) = Σ_k (D_k u ∘ Ψ) D_iΦ^k`. -/
noncomputable def chainDXT (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (Φ : ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (i : Fin d)
    (z : ℝ × (Fin d → ℝ)) : ℂ :=
  ∑ k, ux k (timeMap Φ z) * dPhiT DΦ i k z

/-- `D_jD_i(u ∘ Ψ)`. -/
noncomputable def chainDXXT (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) (Φ : ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (i j : Fin d)
    (z : ℝ × (Fin d → ℝ)) : ℂ :=
  (∑ k, ∑ l, uxx k l (timeMap Φ z) * (dPhiT DΦ i k z * dPhiT DΦ j l z : ℝ)) +
    ∑ k, ux k (timeMap Φ z) * d2PhiT DΦ i j k z

theorem one_prod_eq (v : Fin d → ℝ) :
    (((1 : ℝ), v) : ℝ × (Fin d → ℝ)) = dirT + ((0 : ℝ), v) := by
  ext <;> simp [dirT]

/-- Coordinate form of `compDTT`. -/
theorem compDTT_eq_sum (ψ : ℝ × (Fin d → ℝ) → ℝ) (Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (z : ℝ × (Fin d → ℝ)) :
    compDTT ψ Φ Φt z = dT ψ (timeMap Φ z) + ∑ k, dX ψ k (timeMap Φ z) * Φt z.1 z.2 k := by
  rw [compDTT, one_prod_eq, map_add, clm_zero_prod]
  simp [dT, dX, smul_eq_mul, mul_comm]

theorem compDXT_eq_sum (ψ : ℝ × (Fin d → ℝ) → ℝ) (Φ : ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (i : Fin d) (z : ℝ × (Fin d → ℝ)) :
    compDXT ψ Φ DΦ i z = ∑ k, dX ψ k (timeMap Φ z) * dPhiT DΦ i k z :=
  compDX_eq_sum (ψ := ψ) (Φ z.1) (DΦ z.1) i z

theorem compDXXT_eq_sum {ψ : ℝ × (Fin d → ℝ) → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (Φ : ℝ → (Fin d → ℝ) → Fin d → ℝ) (DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (i j : Fin d) (z : ℝ × (Fin d → ℝ)) :
    compDXXT ψ Φ DΦ i j z = (∑ k, ∑ l, dXX ψ k l (timeMap Φ z) *
      (dPhiT DΦ i k z * dPhiT DΦ j l z)) +
        ∑ k, dX ψ k (timeMap Φ z) * d2PhiT DΦ i j k z :=
  compDXX_eq_sum hψ (Φ z.1) (DΦ z.1) i j z

/-- **Chain rule for `φ ∘ Ψ`, time-dependent `Ψ`, complex `φ ∈ C_c²`, coordinate form.** -/
theorem isW12pSobolev_comp_timeMap_complex {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    (Ω : Set (ℝ × (Fin d → ℝ))) {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : ContDiff ℝ 2 φ) {R₀ : ℝ}
    (hφR : ∀ y, R₀ < ‖y‖ → φ y = 0) {Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M H : ℝ}
    (hfam : IsC11Family Φ DΦ Φt K L M H) :
    IsW12pSobolev p Ω (fun z => φ (timeMap Φ z)) (chainDTT (cDT φ) (cDX φ) Φ Φt)
      (chainDXT (cDX φ) Φ DΦ) (chainDXXT (cDX φ) (cDXX φ) Φ DΦ) := by
  have hφd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hψr : ContDiff ℝ 2 fun y => Complex.reCLM (φ y) := Complex.reCLM.contDiff.comp hφ
  have hψi : ContDiff ℝ 2 fun y => Complex.imCLM (φ y) := Complex.imCLM.contDiff.comp hφ
  have hr := isW12pSobolev_comp_timeMap_of_contDiff hp1 hp Ω hψr (R₀ := R₀)
    (fun y hy => by simp [hφR y hy]) hfam
  have hi := isW12pSobolev_comp_timeMap_of_contDiff hp1 hp Ω hψi (R₀ := R₀)
    (fun y hy => by simp [hφR y hy]) hfam
  have H := hr.add (hi.const_smul Complex.I)
  have hdT : ∀ (Lc : ℂ →L[ℝ] ℝ) y, dT (fun y => Lc (φ y)) y = Lc (cDT φ y) := fun Lc y =>
    fderiv_clm_comp_apply Lc (hφd y) _
  convert H using 1
  · funext z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm]
    exact (Complex.re_add_im _).symm
  · funext z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, chainDTT]
    rw [compDTT_eq_sum, compDTT_eq_sum]
    simp only [dX_clm_comp Complex.reCLM hφd, dX_clm_comp Complex.imCLM hφd, hdT]
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im, Complex.re_sum, Complex.im_sum]
  · funext i z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, chainDXT]
    rw [compDXT_eq_sum, compDXT_eq_sum]
    simp only [dX_clm_comp Complex.reCLM hφd, dX_clm_comp Complex.imCLM hφd]
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im, Complex.re_sum, Complex.im_sum]
  · funext i j z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, chainDXXT]
    rw [compDXXT_eq_sum hψr, compDXXT_eq_sum hψi]
    simp only [dX_clm_comp Complex.reCLM hφd, dX_clm_comp Complex.imCLM hφd]
    simp only [dXX_clm_comp Complex.reCLM hφ, dXX_clm_comp Complex.imCLM hφ]
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im, Complex.re_sum, Complex.im_sum]

end ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
