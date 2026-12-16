/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceLift.Boundary

/-!
# The half-space lift is linear in smooth data

For `g₁`, `g₂` of class `C²`, the lift and its derivative functions are
additive in the data: `liftW k ψ λ (g₁ − g₂) = liftW k ψ λ g₁ − liftW k ψ λ g₂`
(`liftW_sub`), and likewise for `liftW k ψ λ (∂_t ·)` (`liftW_dTc_sub`), `liftWx` (`liftWx_sub`),
`liftWxx` (`liftWxx_sub`). The weighted data norm `liftGNorm` is computed with
`∂_t (g₁ − g₂) = ∂_t g₁ − ∂_t g₂` (`dTc_sub`) and `∂_l (g₁ − g₂) = ∂_l g₁ − ∂_l g₂`
(`dXc_sub`).

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008 (Sobolev spaces `W^{1,2}_p`, Chapter 2).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceLift

open MeasureTheory Filter Topology Set ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open scoped ENNReal

variable {d : ℕ}

theorem dTc_sub {g₁ g₂ : ℝ × (Fin d → ℝ) → ℂ} (h₁ : Differentiable ℝ g₁)
    (h₂ : Differentiable ℝ g₂) : dTc (g₁ - g₂) = dTc g₁ - dTc g₂ := by
  funext z
  simp [dTc, fderiv_sub (h₁ z) (h₂ z)]

theorem dXc_sub {g₁ g₂ : ℝ × (Fin d → ℝ) → ℂ} (h₁ : Differentiable ℝ g₁)
    (h₂ : Differentiable ℝ g₂) (l : Fin d) : dXc (g₁ - g₂) l = dXc g₁ l - dXc g₂ l := by
  funext z
  simp [dXc, fderiv_sub (h₁ z) (h₂ z)]

theorem liftMollify_sub_fun {k : Fin d} {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : IsLiftKernel k φ)
    {h₁ h₂ : ℝ × (Fin d → ℝ) → ℂ} (c₁ : Continuous h₁) (c₂ : Continuous h₂) :
    liftMollify k φ (h₁ - h₂) = liftMollify k φ h₁ - liftMollify k φ h₂ :=
  funext fun z => liftMollify_sub k hφ.continuous hφ.hasCompactSupport c₁ c₂ z

section Linear

variable {k : Fin d} {ψ : ℝ × (Fin d → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
  (hψk : IsLiftKernel k ψ) (lam : ℝ) {g₁ g₂ : ℝ × (Fin d → ℝ) → ℂ} (hg₁ : ContDiff ℝ 2 g₁)
  (hg₂ : ContDiff ℝ 2 g₂)
include hψ hψk hg₁ hg₂

omit hψ in
theorem liftW_sub : liftW k ψ lam (g₁ - g₂) = liftW k ψ lam g₁ - liftW k ψ lam g₂ := by
  funext z
  simp only [liftW, liftMollify_sub_fun hψk hg₁.continuous hg₂.continuous, Pi.sub_apply]
  ring

omit hψ in
theorem liftW_dTc_sub :
    liftW k ψ lam (dTc (g₁ - g₂)) = liftW k ψ lam (dTc g₁) - liftW k ψ lam (dTc g₂) := by
  have d₁ := hg₁.differentiable (by norm_num)
  have d₂ := hg₂.differentiable (by norm_num)
  funext z
  simp only [liftW, dTc_sub d₁ d₂, liftMollify_sub_fun hψk (continuous_dTc hg₁ (by norm_num))
    (continuous_dTc hg₂ (by norm_num)), Pi.sub_apply]
  ring

theorem liftWx_sub (j : Fin d) :
    liftWx k ψ lam (g₁ - g₂) j = liftWx k ψ lam g₁ j - liftWx k ψ lam g₂ j := by
  have d₁ := hg₁.differentiable (by norm_num)
  have d₂ := hg₂.differentiable (by norm_num)
  have K := fun {φ} (hφ : φ ∈ liftKernels ψ) => isLiftKernel_of_mem_liftKernels hψ hψk hφ
  have hb := K (mem_liftKernels_of_mem_liftBase (self_mem_liftBase ψ))
  have hs := K (mem_liftKernels_of_mem_liftBase (sKer_mem_liftBase ψ))
  have hz := fun l => K (mem_liftKernels_of_mem_liftBase (zKer_mem_liftBase ψ l))
  have cT₁ := continuous_dTc hg₁ (by norm_num)
  have cT₂ := continuous_dTc hg₂ (by norm_num)
  have cX₁ := continuous_dXc hg₁ (by norm_num)
  have cX₂ := continuous_dXc hg₂ (by norm_num)
  funext z
  simp only [liftWx, liftDP, dTc_sub d₁ d₂, dXc_sub d₁ d₂,
    liftMollify_sub_fun hb hg₁.continuous hg₂.continuous, liftMollify_sub_fun hb (cX₁ j) (cX₂ j),
    liftMollify_sub_fun hs cT₁ cT₂, fun l => liftMollify_sub_fun (hz l) (cX₁ l) (cX₂ l),
    Pi.sub_apply, Finset.sum_sub_distrib]
  ring

theorem liftWxx_sub (j i : Fin d) :
    liftWxx k ψ lam (g₁ - g₂) j i = liftWxx k ψ lam g₁ j i - liftWxx k ψ lam g₂ j i := by
  have d₁ := hg₁.differentiable (by norm_num)
  have d₂ := hg₂.differentiable (by norm_num)
  have K := fun {φ} (hφ : φ ∈ liftKernels ψ) => isLiftKernel_of_mem_liftKernels hψ hψk hφ
  have hψb := self_mem_liftBase ψ
  have hsb := sKer_mem_liftBase ψ
  have hzb := zKer_mem_liftBase ψ
  have hb := K (mem_liftKernels_of_mem_liftBase hψb)
  have hs := K (mem_liftKernels_of_mem_liftBase hsb)
  have hz := fun l => K (mem_liftKernels_of_mem_liftBase (hzb l))
  have cT₁ := continuous_dTc hg₁ (by norm_num)
  have cT₂ := continuous_dTc hg₂ (by norm_num)
  have cX₁ := continuous_dXc hg₁ (by norm_num)
  have cX₂ := continuous_dXc hg₂ (by norm_num)
  funext z
  simp only [liftWxx, liftDP, liftD2P, liftKP, dTc_sub d₁ d₂, dXc_sub d₁ d₂,
    liftMollify_sub_fun hb hg₁.continuous hg₂.continuous,
    fun l => liftMollify_sub_fun hb (cX₁ l) (cX₂ l),
    liftMollify_sub_fun hs cT₁ cT₂, fun l => liftMollify_sub_fun (hz l) (cX₁ l) (cX₂ l),
    fun l => liftMollify_sub_fun (K (spaceKernel_mem_liftKernels hψb i)) (cX₁ l) (cX₂ l),
    fun l => liftMollify_sub_fun (K (scaleKernel_mem_liftKernels hψb)) (cX₁ l) (cX₂ l),
    liftMollify_sub_fun (K (spaceKernel_mem_liftKernels hsb i)) cT₁ cT₂,
    liftMollify_sub_fun (K (scaleKernel_mem_liftKernels hsb)) cT₁ cT₂,
    fun l => liftMollify_sub_fun (K (spaceKernel_mem_liftKernels (hzb l) i)) (cX₁ l) (cX₂ l),
    fun l => liftMollify_sub_fun (K (scaleKernel_mem_liftKernels (hzb l))) (cX₁ l) (cX₂ l),
    Pi.sub_apply, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

end Linear

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceLift

end
