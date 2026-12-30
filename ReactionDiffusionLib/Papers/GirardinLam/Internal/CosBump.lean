/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Cosine bumps: principal Dirichlet eigenfunctions as sub-solutions

For `D > 0` and a drift `c`, the function `w(x) = ε e^{−cx/(2D)} cos(ωx)` satisfies
`D w'' + c w' + (Dω² + c²/(4D)) w = 0`; on `|x| ≤ π/(2ω)` it is nonnegative and vanishes at the
end points. If `Dω² + c²/(4D) + sup w ≤ μ`, it is a sub-solution of the stationary logistic
equation in the moving frame: `−D w'' − c w' ≤ w(μ − w)`. Such `ω`, `ε` exist as soon as
`c² < 4Dμ`. With `c = 0` this is the stationary bump `ε cos(ω(x − y))`.

These are the compactly supported sub-solutions of the hair-trigger arguments (L. Girardin,
K.-Y. Lam, arXiv:1803.00454v5, proof of Proposition 3.1, Step 2).

## Main definitions

* `GirardinLam.Internal.cosBump`

## Main statements

* `cosBump_ode`, `cosBump_sub`, `exists_cosBump_params`.
-/

@[expose] public section

namespace GirardinLam.Internal

open Real

/-- The bump `ε e^{−cx/(2D)} cos(ωx)`. -/
noncomputable def cosBump (D c ε ω x : ℝ) : ℝ :=
  ε * Real.exp (-(c / (2 * D) * x)) * Real.cos (ω * x)

/-- The derivative of `cosBump`. -/
noncomputable def cosBumpDeriv (D c ε ω x : ℝ) : ℝ :=
  ε * Real.exp (-(c / (2 * D) * x)) *
    (-(c / (2 * D)) * Real.cos (ω * x) - ω * Real.sin (ω * x))

/-- The second derivative of `cosBump`. -/
noncomputable def cosBumpDeriv2 (D c ε ω x : ℝ) : ℝ :=
  ε * Real.exp (-(c / (2 * D) * x)) *
    (((c / (2 * D)) ^ 2 - ω ^ 2) * Real.cos (ω * x) + 2 * (c / (2 * D)) * ω * Real.sin (ω * x))

variable {D c ε ω μ : ℝ}

theorem cosBump_zero_speed (x : ℝ) : cosBump D 0 ε ω x = ε * Real.cos (ω * x) := by
  simp [cosBump]

theorem hasDerivAt_cosBump (x : ℝ) :
    HasDerivAt (cosBump D c ε ω) (cosBumpDeriv D c ε ω x) x := by
  have he : HasDerivAt (fun x : ℝ => Real.exp (-(c / (2 * D) * x)))
      (Real.exp (-(c / (2 * D) * x)) * -(c / (2 * D) * 1)) x :=
    (((hasDerivAt_id x).const_mul (c / (2 * D))).neg).exp
  have hc : HasDerivAt (fun x : ℝ => Real.cos (ω * x)) (-Real.sin (ω * x) * (ω * 1)) x :=
    ((hasDerivAt_id x).const_mul ω).cos
  exact ((he.const_mul ε).mul hc).congr_deriv (by unfold cosBumpDeriv; ring)

theorem hasDerivAt_cosBumpDeriv (x : ℝ) :
    HasDerivAt (cosBumpDeriv D c ε ω) (cosBumpDeriv2 D c ε ω x) x := by
  have he : HasDerivAt (fun x : ℝ => Real.exp (-(c / (2 * D) * x)))
      (Real.exp (-(c / (2 * D) * x)) * -(c / (2 * D) * 1)) x :=
    (((hasDerivAt_id x).const_mul (c / (2 * D))).neg).exp
  have hc : HasDerivAt (fun x : ℝ => Real.cos (ω * x)) (-Real.sin (ω * x) * (ω * 1)) x :=
    ((hasDerivAt_id x).const_mul ω).cos
  have hs : HasDerivAt (fun x : ℝ => Real.sin (ω * x)) (Real.cos (ω * x) * (ω * 1)) x :=
    ((hasDerivAt_id x).const_mul ω).sin
  have hin : HasDerivAt
      (fun x : ℝ => -(c / (2 * D)) * Real.cos (ω * x) - ω * Real.sin (ω * x))
      (-(c / (2 * D)) * (-Real.sin (ω * x) * (ω * 1)) - ω * (Real.cos (ω * x) * (ω * 1))) x :=
    (hc.const_mul (-(c / (2 * D)))).sub (hs.const_mul ω)
  exact ((he.const_mul ε).mul hin).congr_deriv (by unfold cosBumpDeriv2; ring)

/-- `D w'' + c w' + (Dω² + c²/(4D)) w = 0`. -/
theorem cosBump_ode (hD : D ≠ 0) (x : ℝ) :
    D * cosBumpDeriv2 D c ε ω x + c * cosBumpDeriv D c ε ω x +
      (D * ω ^ 2 + c ^ 2 / (4 * D)) * cosBump D c ε ω x = 0 := by
  unfold cosBumpDeriv2 cosBumpDeriv cosBump
  field_simp
  ring

/-- In the moving frame: `t ↦ w(x − ct − y)` has derivative `−c w'(x − ct − y)`. -/
theorem hasDerivAt_cosBump_moving (x y t : ℝ) :
    HasDerivAt (fun t => cosBump D c ε ω (x - c * t - y))
      (-(c * cosBumpDeriv D c ε ω (x - c * t - y))) t := by
  have h1 : HasDerivAt (fun t : ℝ => x - c * t - y) (-(c * 1)) t :=
    (((hasDerivAt_id t).const_mul c).const_sub x).sub_const y
  have h := (hasDerivAt_cosBump (D := D) (c := c) (ε := ε) (ω := ω) (x - c * t - y)).comp t h1
  exact h.congr_deriv (by ring)

theorem cosBump_nonneg (hε : 0 ≤ ε) {x : ℝ} (hx : |ω * x| ≤ π / 2) :
    0 ≤ cosBump D c ε ω x := by
  have := Real.cos_nonneg_of_mem_Icc (x := ω * x) (abs_le.mp hx)
  unfold cosBump
  positivity

theorem cosBump_pos (hε : 0 < ε) {x : ℝ} (hx : |ω * x| < π / 2) :
    0 < cosBump D c ε ω x := by
  have := Real.cos_pos_of_mem_Ioo (x := ω * x) (abs_lt.mp hx)
  unfold cosBump
  positivity

theorem cosBump_eq_zero {x : ℝ} (hx : |ω * x| = π / 2) : cosBump D c ε ω x = 0 := by
  have : Real.cos (ω * x) = 0 := by
    rw [← Real.cos_abs, hx, Real.cos_pi_div_two]
  simp [cosBump, this]

/-- Slope at the right end point: `w'(x) = −εω e^{−cx/(2D)}` when `ωx = π/2`. -/
theorem cosBumpDeriv_right {x : ℝ} (hx : ω * x = π / 2) :
    cosBumpDeriv D c ε ω x = -(ε * ω * Real.exp (-(c / (2 * D) * x))) := by
  unfold cosBumpDeriv
  rw [hx, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

/-- Slope at the left end point: `w'(x) = εω e^{−cx/(2D)}` when `ωx = −π/2`. -/
theorem cosBumpDeriv_left {x : ℝ} (hx : ω * x = -(π / 2)) :
    cosBumpDeriv D c ε ω x = ε * ω * Real.exp (-(c / (2 * D) * x)) := by
  unfold cosBumpDeriv
  rw [hx, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

/-- `w ≤ ε e^{|c| R/(2D)}` on `|x| ≤ R`. -/
theorem cosBump_le (hD : 0 < D) (hε : 0 ≤ ε) {R x : ℝ} (hx : |x| ≤ R) :
    cosBump D c ε ω x ≤ ε * Real.exp (|c| / (2 * D) * R) := by
  have h1 : Real.exp (-(c / (2 * D) * x)) ≤ Real.exp (|c| / (2 * D) * R) := by
    refine Real.exp_le_exp.mpr ?_
    have h2 : -(c / (2 * D) * x) ≤ |c / (2 * D) * x| := neg_le_abs _
    have h3 : |c / (2 * D) * x| = |c| / (2 * D) * |x| := by
      rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * D)]
    have h4 : |c| / (2 * D) * |x| ≤ |c| / (2 * D) * R :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    linarith
  have h5 : Real.cos (ω * x) ≤ 1 := Real.cos_le_one _
  have h6 : 0 < Real.exp (-(c / (2 * D) * x)) := Real.exp_pos _
  unfold cosBump
  calc ε * Real.exp (-(c / (2 * D) * x)) * Real.cos (ω * x)
      ≤ ε * Real.exp (-(c / (2 * D) * x)) * 1 :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
    _ ≤ ε * Real.exp (|c| / (2 * D) * R) := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_left h1 hε

/-- **Sub-solution property**: if `Dω² + c²/(4D) + ε e^{|c|R/(2D)} ≤ μ`, then on the part of
`|x| ≤ R` where `cos(ωx) ≥ 0`, `−D w'' − c w' ≤ w(μ − w)`. -/
theorem cosBump_sub (hD : 0 < D) (hε : 0 ≤ ε) {R : ℝ}
    (hμ : D * ω ^ 2 + c ^ 2 / (4 * D) + ε * Real.exp (|c| / (2 * D) * R) ≤ μ) {x : ℝ}
    (hxR : |x| ≤ R) (hx : |ω * x| ≤ π / 2) :
    -(D * cosBumpDeriv2 D c ε ω x) - c * cosBumpDeriv D c ε ω x ≤
      cosBump D c ε ω x * (μ - cosBump D c ε ω x) := by
  have h0 := cosBump_nonneg (D := D) (c := c) hε hx
  have h1 := cosBump_le (c := c) (ω := ω) hD hε hxR
  have h2 := cosBump_ode (c := c) (ε := ε) (ω := ω) hD.ne' x
  have h3 : -(D * cosBumpDeriv2 D c ε ω x) - c * cosBumpDeriv D c ε ω x =
      (D * ω ^ 2 + c ^ 2 / (4 * D)) * cosBump D c ε ω x := by linarith
  rw [h3]
  nlinarith

/-- **Existence of bump parameters**: for `c² < 4Dμ` there are `ω > 0` and `ε₀ > 0` such that
for all `ε ∈ (0, ε₀]` the bump `ε e^{−cx/(2D)} cos(ωx)` on `|x| ≤ π/(2ω)` satisfies the
hypothesis of `cosBump_sub` with `R = π/(2ω)`. -/
theorem exists_cosBump_params (hD : 0 < D) (hc : c ^ 2 < 4 * D * μ) :
    ∃ ω > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      D * ω ^ 2 + c ^ 2 / (4 * D) + ε * Real.exp (|c| / (2 * D) * (π / (2 * ω))) ≤ μ := by
  have hgap : 0 < μ - c ^ 2 / (4 * D) := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    linarith
  set g := μ - c ^ 2 / (4 * D) with hg
  refine ⟨Real.sqrt (g / (2 * D)), Real.sqrt_pos.mpr (by positivity), ?_⟩
  set ω := Real.sqrt (g / (2 * D)) with hω
  have hω2 : D * ω ^ 2 = g / 2 := by
    rw [hω, Real.sq_sqrt (by positivity)]
    field_simp
  set E := Real.exp (|c| / (2 * D) * (π / (2 * ω))) with hE
  have hEpos : 0 < E := Real.exp_pos _
  refine ⟨g / 2 / E, by positivity, fun ε _ hε => ?_⟩
  have h1 : ε * E ≤ g / 2 := by
    rwa [le_div_iff₀ hEpos] at hε
  linarith

end GirardinLam.Internal

end
