/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Mollification in `x` of functions on `ℝ^{d+1}`

Infrastructure for Krylov, GSM 96, proof of Theorem 4.3.1 (p. 105), where the `L`-caloric part
of `u` must be infinitely differentiable. Since the coefficients `a(t)` do not depend on `x`, a
mollification in `x` alone commutes with `L + ∂_t`.

For `ψ ∈ C_0^∞(ℝ^d)` (`IsTestX`) and `F : ℝ^{d+1} → ℂ` the `x`-convolution is
`xconv ψ F (t, x) = ∫ ψ(y) F(t, x − y) dy`. For `F ∈ C_0^∞(ℝ^{d+1})`:
* every derivative falls on `F` (`dd_xconv`), the spatial ones also on `ψ` (`dd_dirX_xconv`);
* `xconv ψ F` is linear in `F`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

variable {d : ℕ}

/-- `ψ ∈ C_0^∞(ℝ^d)`, real-valued. -/
def IsTestX (ψ : (Fin d → ℝ) → ℝ) : Prop := ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ

/-- `D_i ψ` for a function on `ℝ^d`. -/
noncomputable def pdX (i : Fin d) (ψ : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) : ℝ :=
  fderiv ℝ ψ y (Pi.single i 1)

theorem IsTestX.pdX {ψ : (Fin d → ℝ) → ℝ} (hψ : IsTestX ψ) (i : Fin d) :
    IsTestX (pdX i ψ) :=
  ⟨(hψ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
    hψ.2.fderiv_apply (𝕜 := ℝ) _⟩

theorem IsTestX.continuous {ψ : (Fin d → ℝ) → ℝ} (hψ : IsTestX ψ) : Continuous ψ :=
  hψ.1.continuous

theorem IsTestX.integrable {ψ : (Fin d → ℝ) → ℝ} (hψ : IsTestX ψ) : Integrable ψ :=
  hψ.continuous.integrable_of_hasCompactSupport hψ.2

theorem IsTestC.continuous {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : IsTestC φ) : Continuous φ :=
  hφ.1.continuous

theorem IsTestC.sub {φ ψ : ℝ × (Fin d → ℝ) → ℂ} (hφ : IsTestC φ) (hψ : IsTestC ψ) :
    IsTestC (φ - ψ) :=
  ⟨hφ.1.sub hψ.1, hφ.2.sub hψ.2⟩

/-- The `x`-convolution `(ψ *_x F)(t, x) = ∫ ψ(y) F(t, x − y) dy`. -/
noncomputable def xconv (ψ : (Fin d → ℝ) → ℝ) (F : ℝ × (Fin d → ℝ) → ℂ)
    (z : ℝ × (Fin d → ℝ)) : ℂ :=
  ∫ y, ψ y • F (z - ((0 : ℝ), y))

theorem sub_zero_prod (z : ℝ × (Fin d → ℝ)) (y : Fin d → ℝ) :
    z - ((0 : ℝ), y) = (z.1, z.2 - y) := by
  ext <;> simp

/-- A bounded continuous function times `ψ(y)` is integrable in `y`. -/
theorem integrable_smul_of_bdd {ψ : (Fin d → ℝ) → ℝ} (hψ : IsTestX ψ) {g : (Fin d → ℝ) → ℂ}
    (hg : Continuous g) {C : ℝ} (hC : ∀ y, ‖g y‖ ≤ C) : Integrable fun y => ψ y • g y := by
  refine Integrable.mono' (hψ.integrable.norm.mul_const C)
    (hψ.continuous.smul hg).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _)

/-- The time slices of a `C_0^∞` function have compact support. -/
theorem IsTestC.slice {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : IsTestC φ) (t : ℝ) :
    HasCompactSupport fun y : Fin d → ℝ => φ (t, y) := by
  have hK := hφ.2.isCompact.image continuous_snd
  refine HasCompactSupport.intro' hK hK.isClosed fun y hy => ?_
  exact image_eq_zero_of_notMem_tsupport fun h => hy ⟨(t, y), h, rfl⟩

theorem IsTestC.exists_bound {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : IsTestC φ) :
    ∃ C, ∀ z, ‖φ z‖ ≤ C :=
  hφ.continuous.bounded_above_of_compact_support hφ.2

/-- Integrability of the integrand of `xconv`. -/
theorem integrable_xconv {ψ : (Fin d → ℝ) → ℝ} (hψ : IsTestX ψ) {F : ℝ × (Fin d → ℝ) → ℂ}
    (hF : IsTestC F) (z : ℝ × (Fin d → ℝ)) :
    Integrable fun y => ψ y • F (z - ((0 : ℝ), y)) := by
  obtain ⟨C, hC⟩ := hF.exists_bound
  exact integrable_smul_of_bdd hψ (hF.continuous.comp (by fun_prop)) fun y => hC _

/-- The derivative of `xconv ψ F` falls on `F`. -/
theorem hasFDerivAt_xconv {ψ : (Fin d → ℝ) → ℝ} (hψ : IsTestX ψ) {F : ℝ × (Fin d → ℝ) → ℂ}
    (hF : IsTestC F) (z : ℝ × (Fin d → ℝ)) :
    HasFDerivAt (xconv ψ F) (∫ y, ψ y • fderiv ℝ F (z - ((0 : ℝ), y))) z := by
  have hdF : Continuous (fderiv ℝ F) := hF.1.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := hdF.bounded_above_of_compact_support (hF.2.fderiv (𝕜 := ℝ))
  have hFd : Differentiable ℝ F := hF.differentiable
  change HasFDerivAt (fun x => ∫ y, ψ y • F (x - ((0 : ℝ), y))) _ z
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun y => ‖ψ y‖ * C)
    (F' := fun x y => ψ y • fderiv ℝ F (x - ((0 : ℝ), y)))
    (𝕜 := ℝ) (s := univ) Filter.univ_mem
    (Eventually.of_forall fun x => (integrable_xconv hψ hF x).1)
    (integrable_xconv hψ hF z) ?_ (Eventually.of_forall fun y x _ => ?_)
    (hψ.integrable.norm.mul_const C) (Eventually.of_forall fun y x _ => ?_)
  · exact (hψ.continuous.smul (hdF.comp (by fun_prop))).aestronglyMeasurable
  · rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  · have h1 : HasFDerivAt (fun x : ℝ × (Fin d → ℝ) => x - ((0 : ℝ), y))
        (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const _
    have h2 := (hFd (x - ((0 : ℝ), y))).hasFDerivAt.comp x h1
    rw [ContinuousLinearMap.comp_id] at h2
    exact h2.const_smul (ψ y)

theorem differentiable_xconv {ψ : (Fin d → ℝ) → ℝ} (hψ : IsTestX ψ)
    {F : ℝ × (Fin d → ℝ) → ℂ} (hF : IsTestC F) : Differentiable ℝ (xconv ψ F) :=
  fun z => (hasFDerivAt_xconv hψ hF z).differentiableAt

theorem continuous_xconv {ψ : (Fin d → ℝ) → ℝ} (hψ : IsTestX ψ)
    {F : ℝ × (Fin d → ℝ) → ℂ} (hF : IsTestC F) : Continuous (xconv ψ F) :=
  (differentiable_xconv hψ hF).continuous

/-- `∂_e (ψ *_x F) = ψ *_x ∂_e F`. -/
theorem dd_xconv {ψ : (Fin d → ℝ) → ℝ} (hψ : IsTestX ψ) {F : ℝ × (Fin d → ℝ) → ℂ}
    (hF : IsTestC F) (e : ℝ × (Fin d → ℝ)) : dd e (xconv ψ F) = xconv ψ (dd e F) := by
  funext z
  have hdF : Continuous (fderiv ℝ F) := hF.1.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := hdF.bounded_above_of_compact_support (hF.2.fderiv (𝕜 := ℝ))
  have hint : Integrable fun y => ψ y • fderiv ℝ F (z - ((0 : ℝ), y)) := by
    refine Integrable.mono' (hψ.integrable.norm.mul_const C)
      (hψ.continuous.smul (hdF.comp (by fun_prop))).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  simp only [dd, (hasFDerivAt_xconv hψ hF z).fderiv, xconv]
  rw [ContinuousLinearMap.integral_apply hint]
  rfl

/-- The change of variables `y ↦ x − y`. -/
theorem xconv_eq_swap (ψ : (Fin d → ℝ) → ℝ) (F : ℝ × (Fin d → ℝ) → ℂ)
    (z : ℝ × (Fin d → ℝ)) : xconv ψ F z = ∫ y, ψ (z.2 - y) • F (z.1, y) := by
  rw [xconv, ← integral_sub_left_eq_self (fun y => ψ y • F (z - ((0 : ℝ), y))) volume z.2]
  congr 1
  funext y
  rw [sub_zero_prod, sub_sub_cancel]

/-- `D_i (ψ *_x F) = (D_i ψ) *_x F`. -/
theorem dd_dirX_xconv {ψ : (Fin d → ℝ) → ℝ} (hψ : IsTestX ψ) {F : ℝ × (Fin d → ℝ) → ℂ}
    (hF : IsTestC F) (i : Fin d) : dd (dirX i) (xconv ψ F) = xconv (pdX i ψ) F := by
  funext z
  have hd1 := hasDerivAt_dd (differentiable_xconv hψ hF) z (dirX i) 0
  simp only [zero_smul, add_zero] at hd1
  refine hd1.unique ?_
  have hψ' := hψ.pdX i
  obtain ⟨C, hC⟩ := hψ'.continuous.bounded_above_of_compact_support hψ'.2
  obtain ⟨D, hD⟩ := hF.exists_bound
  have hFc : Continuous fun y : Fin d → ℝ => F (z.1, y) := hF.continuous.comp (by fun_prop)
  have hFi : Integrable fun y : Fin d → ℝ => F (z.1, y) :=
    hFc.integrable_of_hasCompactSupport (hF.slice z.1)
  have hline : ∀ s : ℝ, (z + s • dirX i).2 = z.2 + s • (Pi.single i 1 : Fin d → ℝ) := by
    intro s; simp [dirX]
  have hline1 : ∀ s : ℝ, (z + s • dirX i).1 = z.1 := by intro s; simp [dirX]
  have key : HasDerivAt (fun s : ℝ => ∫ y, ψ (z.2 + s • (Pi.single i 1 : Fin d → ℝ) - y) •
      F (z.1, y)) (∫ y, pdX i ψ (z.2 - y) • F (z.1, y)) 0 := by
    have hψd : Differentiable ℝ ψ := hψ.1.differentiable (by simp)
    have hderiv : ∀ y s, HasDerivAt (fun s : ℝ => ψ (z.2 + s • (Pi.single i 1 : Fin d → ℝ) - y) •
        F (z.1, y)) (pdX i ψ (z.2 + s • (Pi.single i 1 : Fin d → ℝ) - y) • F (z.1, y)) s := by
      intro y s
      have h1 : HasDerivAt (fun s : ℝ => z.2 + s • (Pi.single i 1 : Fin d → ℝ) - y)
          (Pi.single i 1) s := by
        simpa using (((hasDerivAt_id s).smul_const (Pi.single i 1 : Fin d → ℝ)).const_add
          z.2).sub_const y
      exact ((hψd _).hasFDerivAt.comp_hasDerivAt s h1).smul_const (F (z.1, y))
    have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := (0 : ℝ))
      (bound := fun y => C * ‖F (z.1, y)‖) (s := univ) Filter.univ_mem
      (Eventually.of_forall fun s => ((hψ.continuous.comp (by fun_prop)).smul
        hFc).aestronglyMeasurable) ?_ ((hψ'.continuous.comp (by fun_prop)).smul
        hFc).aestronglyMeasurable (Eventually.of_forall fun y s _ => ?_) (hFi.norm.const_mul C)
      (Eventually.of_forall fun y s _ => hderiv y s)
    · simpa using this.2
    · simp only [zero_smul, add_zero]
      obtain ⟨E, hE⟩ := hψ.continuous.bounded_above_of_compact_support hψ.2
      refine Integrable.mono' (hFi.norm.const_mul E)
        ((hψ.continuous.comp (by fun_prop)).smul hFc).aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      change ‖ψ (z.2 - y) • F (z.1, y)‖ ≤ _
      rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hE _) (norm_nonneg _)
    · rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  have heq : (fun s : ℝ => xconv ψ F (z + s • dirX i)) = fun s : ℝ =>
      ∫ y, ψ (z.2 + s • (Pi.single i 1 : Fin d → ℝ) - y) • F (z.1, y) := by
    funext s; rw [xconv_eq_swap, hline, hline1]
  rw [heq, xconv_eq_swap]
  exact key

end ReactionDiffusionLib.Krylov

end
