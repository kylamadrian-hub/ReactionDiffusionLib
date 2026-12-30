/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# `C²` approximation of `C¹` test functions

Tool for the rate-function layer of Q. Liu, S. Liu, K.-Y. Lam I–III: the
viscosity tests of `IsSpeedVISolution` use `C¹` functions, the comparison arguments need `C²`
ones. For a `C¹` function `φ` and `h > 0`, the average `avgFn φ h s = h⁻¹ ∫_s^{s+h} φ` is `C²`
with `avgFn' = (φ(s+h) − φ(s))/h`, `avgFn'' = (φ'(s+h) − φ'(s))/h`, and by the mean value theorem
`avgFn φ h s = φ(c)`, `avgFn' φ h s = φ'(c')` for some `c, c' ∈ (s, s + h)`.
-/

public section

namespace LiuLiuLam.Internal.Rate

open Set Filter Topology Real

/-- The primitive `∫₀ˢ φ`. -/
noncomputable def prim (φ : ℝ → ℝ) (s : ℝ) : ℝ := ∫ v in (0 : ℝ)..s, φ v

/-- The average `h⁻¹ ∫_s^{s+h} φ`. -/
noncomputable def avgFn (φ : ℝ → ℝ) (h s : ℝ) : ℝ := (prim φ (s + h) - prim φ s) / h

/-- Its derivative `(φ(s+h) − φ(s))/h`. -/
noncomputable def avgFn' (φ : ℝ → ℝ) (h s : ℝ) : ℝ := (φ (s + h) - φ s) / h

/-- Its second derivative `(φ'(s+h) − φ'(s))/h`. -/
noncomputable def avgFn'' (φ : ℝ → ℝ) (h s : ℝ) : ℝ := (deriv φ (s + h) - deriv φ s) / h

variable {φ : ℝ → ℝ} {h : ℝ}

theorem hasDerivAt_prim (hφ : Continuous φ) (s : ℝ) : HasDerivAt (prim φ) (φ s) s :=
  (hφ.integral_hasStrictDerivAt 0 s).hasDerivAt

theorem hasDerivAt_avgFn (hφ : Continuous φ) (s : ℝ) :
    HasDerivAt (avgFn φ h) (avgFn' φ h s) s := by
  have h1 := (hasDerivAt_prim hφ (s + h)).comp s ((hasDerivAt_id s).add_const h)
  have h2 := (h1.sub (hasDerivAt_prim hφ s)).div_const h
  refine h2.congr_deriv ?_
  simp [avgFn']

theorem hasDerivAt_avgFn' (hφ : ContDiff ℝ 1 φ) (s : ℝ) :
    HasDerivAt (avgFn' φ h) (avgFn'' φ h s) s := by
  have hd : ∀ y, HasDerivAt φ (deriv φ y) y := fun y =>
    ((hφ.differentiable one_ne_zero) y).hasDerivAt
  have h1 := (hd (s + h)).comp s ((hasDerivAt_id s).add_const h)
  have h2 := (h1.sub (hd s)).div_const h
  refine h2.congr_deriv ?_
  simp [avgFn'']

theorem continuous_avgFn'' (hφ : ContDiff ℝ 1 φ) : Continuous (avgFn'' φ h) := by
  have hc : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  unfold avgFn''
  fun_prop

theorem continuous_avgFn' (hφ : Continuous φ) : Continuous (avgFn' φ h) := by
  unfold avgFn'
  fun_prop

theorem continuous_avgFn (hφ : Continuous φ) : Continuous (avgFn φ h) :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_avgFn (h := h) hφ s).continuousAt

/-- Mean value form of the average. -/
theorem exists_avgFn_eq (hφ : Continuous φ) (hh : 0 < h) (s : ℝ) :
    ∃ c ∈ Ioo s (s + h), avgFn φ h s = φ c := by
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (prim φ) φ (by linarith : s < s + h)
    (continuous_iff_continuousAt.2 fun y => (hasDerivAt_prim hφ y).continuousAt).continuousOn
    (fun y _ => hasDerivAt_prim hφ y)
  refine ⟨c, hc, ?_⟩
  rw [he, avgFn]
  congr 1; ring

/-- Mean value form of the derivative of the average. -/
theorem exists_avgFn'_eq (hφ : ContDiff ℝ 1 φ) (hh : 0 < h) (s : ℝ) :
    ∃ c ∈ Ioo s (s + h), avgFn' φ h s = deriv φ c := by
  have hd : ∀ y, HasDerivAt φ (deriv φ y) y := fun y =>
    ((hφ.differentiable one_ne_zero) y).hasDerivAt
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) (by linarith : s < s + h)
    hφ.continuous.continuousOn (fun y _ => hd y)
  refine ⟨c, hc, ?_⟩
  rw [he, avgFn']
  congr 1; ring

end LiuLiuLam.Internal.Rate

end
