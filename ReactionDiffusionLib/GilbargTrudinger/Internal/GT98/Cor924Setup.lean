/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.Condition947
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.HasW2pWeakDerivs
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.StrongOp
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Gilbarg–Trudinger Corollary 9.24: restriction, constants, and `c = 0`

Auxiliary results for the proof of Corollary 9.24 (p. 250): restriction of `HasW2pWeakDerivs`
and of (9.47) to a subdomain (`HasW2pWeakDerivs.mono'`, `Condition947.mono`), addition of a
constant on a set of finite measure (`HasW2pWeakDerivs.add_const`), and (9.47) with the
coefficient `c` replaced by `0` (`Condition947.zero_c`).
-/

public section

namespace ReactionDiffusionLib.GilbargTrudinger.Internal.GT98

open MeasureTheory Metric Set
open scoped ENNReal

variable {n : ℕ}

/-- The integral of a derivative of a compactly supported `C¹` function vanishes. -/
theorem integral_fderiv_apply_eq_zero {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) (v : EuclideanSpace ℝ (Fin n)) :
    ∫ x, fderiv ℝ ψ x v = 0 := by
  have hcont : Continuous fun x ↦ fderiv ℝ ψ x v :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ ↦ (1 : ℝ)) (g := ψ) (v := v) (by simp)
    (by simpa using hcont.integrable_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) v))
    (by simpa using hψ.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ ↦ differentiableAt_const _) (fun x _ ↦ hψ.differentiable (by simp) x)
  simpa using h

/-- `∫_Ω (u + t) ∂ψ = ∫_Ω u ∂ψ` for a compactly supported `C¹` function `ψ` with support in `Ω`. -/
theorem setIntegral_add_const_mul_fderiv {Ω : Set (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure (volume.restrict Ω)] {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : Integrable u (volume.restrict Ω)) {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ω) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ∫ x in Ω, (u x + t) * fderiv ℝ ψ x v = ∫ x in Ω, u x * fderiv ℝ ψ x v := by
  have hcont : Continuous fun x ↦ fderiv ℝ ψ x v :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support (hc.fderiv_apply (𝕜 := ℝ) v)
  have h1 : Integrable (fun x ↦ u x * fderiv ℝ ψ x v) (volume.restrict Ω) :=
    hu.mul_bdd hcont.aestronglyMeasurable (Filter.Eventually.of_forall hC)
  have h2 : Integrable (fun x ↦ t * fderiv ℝ ψ x v) (volume.restrict Ω) :=
    ((hcont.integrable_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) v)).integrableOn).const_mul t
  have h0 : ∫ x in Ω, fderiv ℝ ψ x v = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [fderiv_of_notMem_tsupport ℝ fun h ↦ hx (hs h)]; rfl]
    exact integral_fderiv_apply_eq_zero hψ hc v
  simp only [add_mul]
  rw [integral_add h1 h2, integral_const_mul, h0, mul_zero, add_zero]

/-- `u + t ∈ W^{2,p}(Ω)` with the same weak derivatives, if `|Ω| < ∞`. -/
theorem HasW2pWeakDerivs.add_const {Ω : Set (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} (h : HasW2pWeakDerivs Ω p u Du D2u)
    (hΩ : volume Ω ≠ ∞) (t : ℝ) :
    HasW2pWeakDerivs Ω p (fun x ↦ u x + t) Du D2u := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩ
  obtain ⟨hp, hu, hDu, hD2u, h1, h2⟩ := h
  have hu1 : Integrable u (volume.restrict Ω) := hu.integrable hp
  refine ⟨hp, hu.add (memLp_const t), hDu, hD2u, fun φ hφ hc hs i ↦ ?_,
    fun φ hφ hc hs i j ↦ ?_⟩
  · rw [setIntegral_add_const_mul_fderiv hu1 hφ hc hs t, h1 φ hφ hc hs i]
  · set ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ fderiv ℝ φ y (EuclideanSpace.single j 1)
    have hψ : ContDiff ℝ 1 ψ := (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hψc : HasCompactSupport ψ := hc.fderiv_apply (𝕜 := ℝ) _
    have hψs : tsupport ψ ⊆ Ω := (tsupport_fderiv_apply_subset ℝ _).trans hs
    have key : ∀ x, iteratedFDeriv ℝ 2 φ x
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] =
          fderiv ℝ ψ x (EuclideanSpace.single i 1) := by
      intro x
      have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
        ((hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
      rw [iteratedFDeriv_two_apply, fderiv_clm_apply hd (differentiableAt_const _)]
      simp
    have := h2 φ hφ hc hs i j
    simp only [key] at this ⊢
    rw [setIntegral_add_const_mul_fderiv hu1 hψ hψc hψs t, this]

/-- Restriction of `HasW2pWeakDerivs` to a subset. -/
theorem HasW2pWeakDerivs.mono' {Ω Ω' : Set (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} (h : HasW2pWeakDerivs Ω p u Du D2u)
    (hΩ : Ω' ⊆ Ω) : HasW2pWeakDerivs Ω' p u Du D2u := by
  obtain ⟨hp, hu, hDu, hD2u, h1, h2⟩ := h
  have hμ : volume.restrict Ω' ≤ volume.restrict Ω := Measure.restrict_mono hΩ le_rfl
  refine ⟨hp, hu.mono_measure hμ, fun i ↦ (hDu i).mono_measure hμ,
    fun i j ↦ (hD2u i j).mono_measure hμ, fun φ hφ hc hs i ↦ ?_, fun φ hφ hc hs i j ↦ ?_⟩
  · have h0 : ∀ x, x ∉ tsupport φ → φ x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
    have h0' : ∀ x, x ∉ tsupport φ → fderiv ℝ φ x = 0 := fun x hx ↦ fderiv_of_notMem_tsupport ℝ hx
    have := h1 φ hφ hc (hs.trans hΩ) i
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun x hx ↦ by
        rw [h0 x fun h ↦ hx (hΩ (hs h)), zero_mul],
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun x hx ↦ by
        rw [h0' x fun h ↦ hx (hΩ (hs h))]; simp] at this
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [h0 x fun h ↦ hx (hs h), zero_mul],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [h0' x fun h ↦ hx (hs h)]; simp]
    exact this
  · have h0 : ∀ x, x ∉ tsupport φ → φ x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
    have h0' : ∀ x, x ∉ tsupport φ → iteratedFDeriv ℝ 2 φ x = 0 := fun x hx ↦
      Function.notMem_support.1 fun h ↦ hx (support_iteratedFDeriv_subset 2 h)
    have := h2 φ hφ hc (hs.trans hΩ) i j
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun x hx ↦ by
        rw [h0 x fun h ↦ hx (hΩ (hs h)), zero_mul],
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun x hx ↦ by
        rw [h0' x fun h ↦ hx (hΩ (hs h))]; simp] at this
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [h0 x fun h ↦ hx (hs h), zero_mul],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [h0' x fun h ↦ hx (hs h)]; simp]
    exact this

/-- Restriction of (9.47) to a subset. -/
theorem Condition947.mono {Ω Ω' : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {lam γ ν : ℝ} (h : Condition947 Ω a b c lam γ ν)
    (hΩ : Ω' ⊆ Ω) : Condition947 Ω' a b c lam γ ν := by
  obtain ⟨h1, h2, ⟨K, hK⟩, h4⟩ := h
  exact ⟨h1, fun x hx ↦ h2 x (hΩ hx), ⟨K, fun x hx ↦ hK x (hΩ hx)⟩, fun x hx ↦ h4 x (hΩ hx)⟩

/-- (9.47) with the zeroth-order coefficient replaced by `0`. -/
theorem Condition947.zero_c {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {lam γ ν : ℝ} (h : Condition947 Ω a b c lam γ ν) :
    Condition947 Ω a b (fun _ ↦ 0) lam γ ν := by
  obtain ⟨h1, h2, ⟨K, hK⟩, h4⟩ := h
  refine ⟨h1, h2, ⟨K, fun x hx ↦ ⟨(hK x hx).1, (hK x hx).2.1, ?_⟩⟩, fun x hx ↦ ?_⟩
  · simpa using (abs_nonneg _).trans (hK x hx).2.2
  · obtain ⟨l, L, hl, hQ, hLl, hb, -⟩ := h4 x hx
    exact ⟨l, L, hl, hQ, hLl, hb, by simpa using (sq_nonneg _).trans hb⟩

end ReactionDiffusionLib.GilbargTrudinger.Internal.GT98

end
