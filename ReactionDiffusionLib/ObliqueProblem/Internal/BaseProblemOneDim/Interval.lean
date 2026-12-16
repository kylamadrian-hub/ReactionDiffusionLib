/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Neumann problem for `u'' - k² u = F` on an interval

For `k > 0`, `a < b` and `F` continuous on `[a, b]`, variation of constants gives the solution
`u = P + A cosh(k(x - a)) + B sinh(k(x - a))` of `u'' - k² u = F` on `(a, b)` with
`u'(a) = -g_a`, `u'(b) = g_b`, where
`P(x) = (sinh(kx) ∫_a^x cosh(kt) F(t) dt - cosh(kx) ∫_a^x sinh(kt) F(t) dt) / k`
is the particular solution with `P(a) = P'(a) = 0`, `B = -g_a / k` and
`A = (g_b - P'(b) + g_a cosh(k(b - a))) / (k sinh(k(b - a)))`.

If `[a, b] ⊆ [-R₀, R₀]`, `b - a ≥ δ > 0`, `|F| ≤ M_f` and `|g_a|, |g_b| ≤ M_φ`, then
`|u|, |u'| ≤ C (M_f + M_φ)` on `[a, b]` with `C` depending only on `k`, `R₀`, `δ`
(`abs_sol_le`, `abs_solDeriv_le`).

## Main definitions

* `ReactionDiffusionLib.ObliqueProblem.BaseProblemOneDim.sol`,
  `ReactionDiffusionLib.ObliqueProblem.BaseProblemOneDim.solDeriv`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem.BaseProblemOneDim

open Set Filter Topology MeasureTheory Real

/-- `∫_a^x cosh(kt) F(t) dt`. -/
@[expose] def intCosh (k : ℝ) (F : ℝ → ℝ) (a x : ℝ) : ℝ := ∫ t in a..x, cosh (k * t) * F t

/-- `∫_a^x sinh(kt) F(t) dt`. -/
@[expose] def intSinh (k : ℝ) (F : ℝ → ℝ) (a x : ℝ) : ℝ := ∫ t in a..x, sinh (k * t) * F t

/-- The particular solution `P` of `P'' - k² P = F` with `P(a) = P'(a) = 0`. -/
@[expose] def partSol (k : ℝ) (F : ℝ → ℝ) (a x : ℝ) : ℝ :=
  (sinh (k * x) * intCosh k F a x - cosh (k * x) * intSinh k F a x) / k

/-- The derivative of `partSol`. -/
@[expose] def partSolDeriv (k : ℝ) (F : ℝ → ℝ) (a x : ℝ) : ℝ :=
  cosh (k * x) * intCosh k F a x - sinh (k * x) * intSinh k F a x

/-- The coefficient of `sinh(k(x - a))`. -/
@[expose] def coefB (k ga : ℝ) : ℝ := -ga / k

/-- The coefficient of `cosh(k(x - a))`. -/
@[expose] def coefA (k : ℝ) (F : ℝ → ℝ) (a b ga gb : ℝ) : ℝ :=
  (gb - partSolDeriv k F a b + ga * cosh (k * (b - a))) / (k * sinh (k * (b - a)))

/-- The solution of `u'' - k² u = F` on `(a, b)`, `u'(a) = -g_a`, `u'(b) = g_b`. -/
@[expose] def sol (k : ℝ) (F : ℝ → ℝ) (a b ga gb x : ℝ) : ℝ :=
  partSol k F a x + coefA k F a b ga gb * cosh (k * (x - a)) + coefB k ga * sinh (k * (x - a))

/-- The derivative of `sol`. -/
@[expose] def solDeriv (k : ℝ) (F : ℝ → ℝ) (a b ga gb x : ℝ) : ℝ :=
  partSolDeriv k F a x +
    k * (coefA k F a b ga gb * sinh (k * (x - a)) + coefB k ga * cosh (k * (x - a)))

variable {k : ℝ} {F : ℝ → ℝ} {a b : ℝ}

theorem hasDerivAt_intCosh (hF : ContinuousOn F (Icc a b)) {x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt (intCosh k F a) (cosh (k * x) * F x) x := by
  have hg : ContinuousOn (fun t ↦ cosh (k * t) * F t) (Icc a b) :=
    ((continuous_cosh.comp (continuous_const.mul continuous_id)).continuousOn).mul hF
  refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ (hg.continuousAt (Icc_mem_nhds hx.1 hx.2))
  · refine (hg.mono ?_).intervalIntegrable
    rw [uIcc_of_le hx.1.le]
    exact Icc_subset_Icc le_rfl hx.2.le
  · exact (hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx

theorem hasDerivAt_intSinh (hF : ContinuousOn F (Icc a b)) {x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt (intSinh k F a) (sinh (k * x) * F x) x := by
  have hg : ContinuousOn (fun t ↦ sinh (k * t) * F t) (Icc a b) :=
    ((continuous_sinh.comp (continuous_const.mul continuous_id)).continuousOn).mul hF
  refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ (hg.continuousAt (Icc_mem_nhds hx.1 hx.2))
  · refine (hg.mono ?_).intervalIntegrable
    rw [uIcc_of_le hx.1.le]
    exact Icc_subset_Icc le_rfl hx.2.le
  · exact (hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx

theorem continuousOn_intCosh (hab : a ≤ b) (hF : ContinuousOn F (Icc a b)) :
    ContinuousOn (intCosh k F a) (Icc a b) := by
  have hg : ContinuousOn (fun t ↦ cosh (k * t) * F t) (Icc a b) :=
    ((continuous_cosh.comp (continuous_const.mul continuous_id)).continuousOn).mul hF
  have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := a) (b := b)
    (f := fun t ↦ cosh (k * t) * F t) (by rw [uIcc_of_le hab]; exact hg.integrableOn_Icc)
  rwa [uIcc_of_le hab] at h

theorem continuousOn_intSinh (hab : a ≤ b) (hF : ContinuousOn F (Icc a b)) :
    ContinuousOn (intSinh k F a) (Icc a b) := by
  have hg : ContinuousOn (fun t ↦ sinh (k * t) * F t) (Icc a b) :=
    ((continuous_sinh.comp (continuous_const.mul continuous_id)).continuousOn).mul hF
  have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := a) (b := b)
    (f := fun t ↦ sinh (k * t) * F t) (by rw [uIcc_of_le hab]; exact hg.integrableOn_Icc)
  rwa [uIcc_of_le hab] at h

theorem hasDerivAt_kmul (x : ℝ) : HasDerivAt (fun t ↦ k * t) k x := by
  simpa using (hasDerivAt_id x).const_mul k

theorem hasDerivAt_kmul_sub (x : ℝ) : HasDerivAt (fun t ↦ k * (t - a)) k x := by
  simpa using ((hasDerivAt_id x).sub_const a).const_mul k

theorem hasDerivAt_partSol (hk : k ≠ 0) (hF : ContinuousOn F (Icc a b)) {x : ℝ}
    (hx : x ∈ Ioo a b) : HasDerivAt (partSol k F a) (partSolDeriv k F a x) x := by
  have h := ((((hasDerivAt_kmul (k := k) x).sinh).mul (hasDerivAt_intCosh (k := k) hF hx)).sub
    (((hasDerivAt_kmul (k := k) x).cosh).mul (hasDerivAt_intSinh (k := k) hF hx))).div_const k
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ rfl)).congr_deriv ?_
  simp only [partSolDeriv]
  field_simp
  ring

theorem hasDerivAt_partSolDeriv (hF : ContinuousOn F (Icc a b)) {x : ℝ}
    (hx : x ∈ Ioo a b) :
    HasDerivAt (partSolDeriv k F a) (k ^ 2 * partSol k F a x + F x) x := by
  have h := (((hasDerivAt_kmul (k := k) x).cosh).mul (hasDerivAt_intCosh (k := k) hF hx)).sub
    (((hasDerivAt_kmul (k := k) x).sinh).mul (hasDerivAt_intSinh (k := k) hF hx))
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ rfl)).congr_deriv ?_
  simp only [partSol]
  field_simp
  have := cosh_sq (k * x)
  linear_combination (F x) * this

theorem hasDerivAt_sol (hk : k ≠ 0) (hF : ContinuousOn F (Icc a b)) (ga gb : ℝ) {x : ℝ}
    (hx : x ∈ Ioo a b) : HasDerivAt (sol k F a b ga gb) (solDeriv k F a b ga gb x) x := by
  have h := ((hasDerivAt_partSol hk hF hx).add
    (((hasDerivAt_kmul_sub (k := k) (a := a) x).cosh).const_mul (coefA k F a b ga gb))).add
    (((hasDerivAt_kmul_sub (k := k) (a := a) x).sinh).const_mul (coefB k ga))
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ rfl)).congr_deriv ?_
  simp only [solDeriv]
  ring

theorem hasDerivAt_solDeriv (hF : ContinuousOn F (Icc a b)) (ga gb : ℝ) {x : ℝ}
    (hx : x ∈ Ioo a b) :
    HasDerivAt (solDeriv k F a b ga gb) (k ^ 2 * sol k F a b ga gb x + F x) x := by
  have h := (hasDerivAt_partSolDeriv (k := k) hF hx).add
    (((((hasDerivAt_kmul_sub (k := k) (a := a) x).sinh).const_mul (coefA k F a b ga gb)).add
    (((hasDerivAt_kmul_sub (k := k) (a := a) x).cosh).const_mul (coefB k ga))).const_mul k)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ rfl)).congr_deriv ?_
  simp only [sol]
  ring

theorem continuousOn_sol (hab : a ≤ b) (hF : ContinuousOn F (Icc a b)) (ga gb : ℝ) :
    ContinuousOn (sol k F a b ga gb) (Icc a b) := by
  have hc : Continuous fun x : ℝ ↦ k * x := continuous_const.mul continuous_id
  have hc' : Continuous fun x : ℝ ↦ k * (x - a) :=
    continuous_const.mul (continuous_id.sub continuous_const)
  have h1 := continuousOn_intCosh (k := k) hab hF
  have h2 := continuousOn_intSinh (k := k) hab hF
  have h3 := (continuous_sinh.comp hc).continuousOn (s := Icc a b)
  have h4 := (continuous_cosh.comp hc).continuousOn (s := Icc a b)
  have h5 := (continuous_sinh.comp hc').continuousOn (s := Icc a b)
  have h6 := (continuous_cosh.comp hc').continuousOn (s := Icc a b)
  exact ((((h3.mul h1).sub (h4.mul h2)).div_const k).add
    (continuousOn_const.mul h6)).add (continuousOn_const.mul h5)

theorem continuousOn_solDeriv (hab : a ≤ b) (hF : ContinuousOn F (Icc a b)) (ga gb : ℝ) :
    ContinuousOn (solDeriv k F a b ga gb) (Icc a b) := by
  have hc : Continuous fun x : ℝ ↦ k * x := continuous_const.mul continuous_id
  have hc' : Continuous fun x : ℝ ↦ k * (x - a) :=
    continuous_const.mul (continuous_id.sub continuous_const)
  have h1 := continuousOn_intCosh (k := k) hab hF
  have h2 := continuousOn_intSinh (k := k) hab hF
  have h3 := (continuous_sinh.comp hc).continuousOn (s := Icc a b)
  have h4 := (continuous_cosh.comp hc).continuousOn (s := Icc a b)
  have h5 := (continuous_sinh.comp hc').continuousOn (s := Icc a b)
  have h6 := (continuous_cosh.comp hc').continuousOn (s := Icc a b)
  exact ((h4.mul h1).sub (h3.mul h2)).add
    (continuousOn_const.mul ((continuousOn_const.mul h5).add (continuousOn_const.mul h6)))

/-- The boundary condition at `a`: `u'(a) = -g_a`. -/
theorem solDeriv_left (hk : k ≠ 0) (ga gb : ℝ) : solDeriv k F a b ga gb a = -ga := by
  simp only [solDeriv, partSolDeriv, intCosh, intSinh, intervalIntegral.integral_same, sub_self,
    mul_zero, sinh_zero, cosh_zero, coefB]
  field_simp
  ring

/-- The boundary condition at `b`: `u'(b) = g_b`. -/
theorem solDeriv_right (hk : k ≠ 0) (hab : a < b) (hkpos : 0 < k) (ga gb : ℝ) :
    solDeriv k F a b ga gb b = gb := by
  have hs : sinh (k * (b - a)) ≠ 0 := (sinh_pos_iff.2 (by nlinarith)).ne'
  simp only [solDeriv, coefA, coefB]
  field_simp
  ring

/-! ### Bounds -/

theorem abs_sinh_le_cosh (x : ℝ) : |sinh x| ≤ cosh x := by
  rw [abs_sinh, ← cosh_abs]
  exact (sinh_lt_cosh _).le

theorem cosh_le_of_abs_le {x y : ℝ} (h : |x| ≤ y) : cosh x ≤ cosh y := by
  rw [cosh_le_cosh]
  exact h.trans (le_abs_self y)

section Bounds

variable {R₀ δ Mf Mφ : ℝ}

/-- `Λ = cosh(2 k R₀)`, a bound for all hyperbolic factors. -/
@[expose] def lam (k R₀ : ℝ) : ℝ := cosh (2 * k * R₀)

theorem one_le_lam (k R₀ : ℝ) : 1 ≤ lam k R₀ := one_le_cosh _

/-- `|cosh(k t)|, |sinh(k t)| ≤ Λ` for `|t| ≤ 2 R₀`. -/
theorem hyp_le_lam (hk : 0 < k) {t : ℝ} (ht : |t| ≤ 2 * R₀) :
    |cosh (k * t)| ≤ lam k R₀ ∧ |sinh (k * t)| ≤ lam k R₀ := by
  have h1 : cosh (k * t) ≤ lam k R₀ := by
    refine cosh_le_of_abs_le ?_
    rw [abs_mul, abs_of_pos hk]
    nlinarith
  rw [abs_of_pos (cosh_pos _)]
  exact ⟨h1, (abs_sinh_le_cosh _).trans h1⟩

theorem abs_sub_le_of_mem {x y : ℝ} (hx : x ∈ Icc (-R₀) R₀) (hy : y ∈ Icc (-R₀) R₀) :
    |x - y| ≤ 2 * R₀ := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  rw [abs_le]; constructor <;> linarith

theorem abs_le_of_mem {x : ℝ} (hx : x ∈ Icc (-R₀) R₀) : |x| ≤ 2 * R₀ := by
  obtain ⟨h1, h2⟩ := hx
  rw [abs_le]; constructor <;> linarith

variable (hk : 0 < k) (hab : a ≤ b) (hR : Icc a b ⊆ Icc (-R₀) R₀)
  (hF : ∀ t ∈ Icc a b, |F t| ≤ Mf)
include hk hab hR hF

theorem abs_intCosh_le {x : ℝ} (hx : x ∈ Icc a b) :
    |intCosh k F a x| ≤ lam k R₀ * Mf * (2 * R₀) := by
  have hxa : |x - a| ≤ 2 * R₀ := abs_sub_le_of_mem (hR hx) (hR ⟨le_rfl, hab⟩)
  rw [intCosh, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := lam k R₀ * Mf)
    fun t ht ↦ ?_).trans ?_
  · rw [uIoc_of_le hx.1] at ht
    have htI : t ∈ Icc a b := ⟨ht.1.le, ht.2.trans hx.2⟩
    have htR := hR htI
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (hyp_le_lam hk (abs_le_of_mem htR)).1
      (hF t htI) (abs_nonneg _) (by linarith [one_le_lam k R₀])
  · have h0 : 0 ≤ lam k R₀ * Mf := by
      have := (abs_nonneg (F a)).trans (hF a ⟨le_rfl, hab⟩)
      nlinarith [one_le_lam k R₀]
    exact mul_le_mul_of_nonneg_left hxa h0

theorem abs_intSinh_le {x : ℝ} (hx : x ∈ Icc a b) :
    |intSinh k F a x| ≤ lam k R₀ * Mf * (2 * R₀) := by
  have hxa : |x - a| ≤ 2 * R₀ := abs_sub_le_of_mem (hR hx) (hR ⟨le_rfl, hab⟩)
  rw [intSinh, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := lam k R₀ * Mf)
    fun t ht ↦ ?_).trans ?_
  · rw [uIoc_of_le hx.1] at ht
    have htI : t ∈ Icc a b := ⟨ht.1.le, ht.2.trans hx.2⟩
    have htR := hR htI
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (hyp_le_lam hk (abs_le_of_mem htR)).2
      (hF t htI) (abs_nonneg _) (by linarith [one_le_lam k R₀])
  · have h0 : 0 ≤ lam k R₀ * Mf := by
      have := (abs_nonneg (F a)).trans (hF a ⟨le_rfl, hab⟩)
      nlinarith [one_le_lam k R₀]
    exact mul_le_mul_of_nonneg_left hxa h0

theorem abs_partSolDeriv_le {x : ℝ} (hx : x ∈ Icc a b) :
    |partSolDeriv k F a x| ≤ 2 * (lam k R₀ * (lam k R₀ * Mf * (2 * R₀))) := by
  have hxR : |x| ≤ 2 * R₀ := abs_le_of_mem (hR hx)
  have hc := (hyp_le_lam hk (t := x) hxR)
  have h1 := abs_intCosh_le hk hab hR hF hx
  have h2 := abs_intSinh_le hk hab hR hF hx
  calc |partSolDeriv k F a x| ≤ |cosh (k * x)| * |intCosh k F a x| +
        |sinh (k * x)| * |intSinh k F a x| := by
        rw [partSolDeriv, ← abs_mul, ← abs_mul]; exact abs_sub _ _
    _ ≤ lam k R₀ * (lam k R₀ * Mf * (2 * R₀)) + lam k R₀ * (lam k R₀ * Mf * (2 * R₀)) :=
        add_le_add (mul_le_mul hc.1 h1 (abs_nonneg _) (by linarith [one_le_lam k R₀]))
          (mul_le_mul hc.2 h2 (abs_nonneg _) (by linarith [one_le_lam k R₀]))
    _ = _ := by ring

theorem abs_partSol_le {x : ℝ} (hx : x ∈ Icc a b) :
    |partSol k F a x| ≤ 2 * (lam k R₀ * (lam k R₀ * Mf * (2 * R₀))) / k := by
  have hxR : |x| ≤ 2 * R₀ := abs_le_of_mem (hR hx)
  have hc := (hyp_le_lam hk (t := x) hxR)
  have h1 := abs_intCosh_le hk hab hR hF hx
  have h2 := abs_intSinh_le hk hab hR hF hx
  rw [partSol, abs_div, abs_of_pos hk]
  refine div_le_div_of_nonneg_right ?_ hk.le
  calc |sinh (k * x) * intCosh k F a x - cosh (k * x) * intSinh k F a x|
      ≤ |sinh (k * x)| * |intCosh k F a x| + |cosh (k * x)| * |intSinh k F a x| := by
        rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
    _ ≤ lam k R₀ * (lam k R₀ * Mf * (2 * R₀)) + lam k R₀ * (lam k R₀ * Mf * (2 * R₀)) :=
        add_le_add (mul_le_mul hc.2 h1 (abs_nonneg _) (by linarith [one_le_lam k R₀]))
          (mul_le_mul hc.1 h2 (abs_nonneg _) (by linarith [one_le_lam k R₀]))
    _ = _ := by ring

end Bounds

/-- The constant of the interval estimates. -/
@[expose] def bnd (k R₀ δ : ℝ) : ℝ :=
  (4 * R₀ * lam k R₀ ^ 2 + lam k R₀ + 2) * (1 + k⁻¹) * (1 + (sinh (k * δ))⁻¹) *
    (1 + 2 * lam k R₀) * (1 + k)

section Final

variable {R₀ δ Mf Mφ ga gb : ℝ} (hk : 0 < k) (hab : a ≤ b) (hR : Icc a b ⊆ Icc (-R₀) R₀)
  (hδ : 0 < δ) (hδab : δ ≤ b - a) (hF : ∀ t ∈ Icc a b, |F t| ≤ Mf) (hMφ : 0 ≤ Mφ)
  (hga : |ga| ≤ Mφ) (hgb : |gb| ≤ Mφ)
include hk hab hR hδ hδab hF hMφ hga hgb

/-- Bounds for the coefficients and the particular solution in terms of `S = M_f + M_φ`. -/
theorem coef_bounds {x : ℝ} (hx : x ∈ Icc a b) :
    let W := 4 * R₀ * lam k R₀ ^ 2 + lam k R₀ + 2
    let T := W * (1 + k⁻¹) * (1 + (sinh (k * δ))⁻¹)
    |partSol k F a x| ≤ T * (Mf + Mφ) ∧ |partSolDeriv k F a x| ≤ T * (Mf + Mφ) ∧
      |coefA k F a b ga gb| ≤ T * (Mf + Mφ) ∧ |coefB k ga| ≤ T * (Mf + Mφ) := by
  intro W T
  have hMf : 0 ≤ Mf := (abs_nonneg _).trans (hF a ⟨le_rfl, hab⟩)
  have hΛ := one_le_lam k R₀
  have hR0 : 0 ≤ R₀ := by obtain ⟨h1, h2⟩ := hR ⟨le_rfl, hab⟩; linarith
  have hs : 0 < sinh (k * δ) := sinh_pos_iff.2 (by positivity)
  have hS : 0 ≤ Mf + Mφ := by positivity
  have hk1 : 0 < k⁻¹ := inv_pos.2 hk
  have hs1 : 0 < (sinh (k * δ))⁻¹ := inv_pos.2 hs
  have hW : 0 ≤ W := by positivity
  have hJ : 2 * (lam k R₀ * (lam k R₀ * Mf * (2 * R₀))) ≤ W * (Mf + Mφ) := by
    have : 2 * (lam k R₀ * (lam k R₀ * Mf * (2 * R₀))) = 4 * R₀ * lam k R₀ ^ 2 * Mf := by ring
    rw [this]
    nlinarith [mul_nonneg (mul_nonneg hR0 (sq_nonneg (lam k R₀))) hMφ]
  have hWT : W ≤ T := by
    have : 1 ≤ (1 + k⁻¹) * (1 + (sinh (k * δ))⁻¹) := by nlinarith
    calc W = W * 1 := (mul_one W).symm
      _ ≤ W * ((1 + k⁻¹) * (1 + (sinh (k * δ))⁻¹)) := mul_le_mul_of_nonneg_left this hW
      _ = T := by ring
  have hWS : W * (Mf + Mφ) ≤ T * (Mf + Mφ) := mul_le_mul_of_nonneg_right hWT hS
  have hP' := abs_partSolDeriv_le hk hab hR hF hx
  have hPb := abs_partSolDeriv_le hk hab hR hF ⟨hab, le_rfl⟩
  refine ⟨?_, hP'.trans (hJ.trans hWS), ?_, ?_⟩
  · refine (abs_partSol_le hk hab hR hF hx).trans ?_
    rw [div_le_iff₀ hk]
    have : W * (Mf + Mφ) * (1 + k⁻¹) ≤ T * (Mf + Mφ) := by
      have : W * (1 + k⁻¹) ≤ T := by
        have := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hs1.le : (1 : ℝ) ≤ _)
          (mul_nonneg hW (by positivity : (0 : ℝ) ≤ 1 + k⁻¹))
        simpa [T, mul_assoc] using this
      nlinarith
    have h2 : W * (Mf + Mφ) ≤ W * (Mf + Mφ) * (1 + k⁻¹) * k := by
      have : (1 + k⁻¹) * k = k + 1 := by field_simp
      rw [mul_assoc, this]
      nlinarith [mul_nonneg hW hS]
    nlinarith
  · -- `|A| ≤ (M_φ + |P'(b)| + M_φ Λ) / (k sinh(kδ))`
    have hℓ : sinh (k * δ) ≤ sinh (k * (b - a)) := sinh_le_sinh.2 (by nlinarith)
    have hc : cosh (k * (b - a)) ≤ lam k R₀ := by
      have h1 := hR ⟨le_rfl, hab⟩; have h2 := hR ⟨hab, le_rfl⟩
      refine cosh_le_of_abs_le ?_
      rw [abs_mul, abs_of_pos hk, abs_of_nonneg (by linarith)]
      nlinarith [h1.1, h1.2, h2.1, h2.2]
    have hnum : |gb - partSolDeriv k F a b + ga * cosh (k * (b - a))| ≤ W * (Mf + Mφ) := by
      have h3 : |ga * cosh (k * (b - a))| ≤ Mφ * lam k R₀ := by
        rw [abs_mul, abs_of_pos (cosh_pos _)]
        exact mul_le_mul hga hc (cosh_pos _).le hMφ
      calc _ ≤ |gb - partSolDeriv k F a b| + |ga * cosh (k * (b - a))| := abs_add_le _ _
        _ ≤ |gb| + |partSolDeriv k F a b| + |ga * cosh (k * (b - a))| := by
            gcongr; exact abs_sub _ _
        _ ≤ Mφ + 4 * R₀ * lam k R₀ ^ 2 * Mf + Mφ * lam k R₀ := by
            gcongr
            have : 2 * (lam k R₀ * (lam k R₀ * Mf * (2 * R₀))) = 4 * R₀ * lam k R₀ ^ 2 * Mf := by
              ring
            linarith [hPb]
        _ ≤ W * (Mf + Mφ) := by
            have h1 : Mφ * lam k R₀ ≤ lam k R₀ * (Mf + Mφ) := by nlinarith
            have h2 : 4 * R₀ * lam k R₀ ^ 2 * Mf ≤ 4 * R₀ * lam k R₀ ^ 2 * (Mf + Mφ) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            have h4 : W * (Mf + Mφ) = 4 * R₀ * lam k R₀ ^ 2 * (Mf + Mφ) +
                lam k R₀ * (Mf + Mφ) + 2 * (Mf + Mφ) := by simp only [W]; ring
            linarith
    have hden : k * sinh (k * δ) ≤ k * sinh (k * (b - a)) := mul_le_mul_of_nonneg_left hℓ hk.le
    have hkd : 0 < k * sinh (k * δ) := mul_pos hk hs
    rw [coefA, abs_div, abs_of_pos (hkd.trans_le hden)]
    calc _ ≤ W * (Mf + Mφ) / (k * sinh (k * (b - a))) := div_le_div_of_nonneg_right hnum
          (hkd.trans_le hden).le
      _ ≤ W * (Mf + Mφ) / (k * sinh (k * δ)) := div_le_div_of_nonneg_left (by positivity) hkd hden
      _ = W * (Mf + Mφ) * (k⁻¹ * (sinh (k * δ))⁻¹) := by field_simp
      _ ≤ W * (Mf + Mφ) * ((1 + k⁻¹) * (1 + (sinh (k * δ))⁻¹)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith
      _ = T * (Mf + Mφ) := by ring
  · rw [coefB, abs_div, abs_neg, abs_of_pos hk, div_eq_mul_inv]
    calc |ga| * k⁻¹ ≤ (Mf + Mφ) * k⁻¹ := mul_le_mul_of_nonneg_right (by linarith) hk1.le
      _ ≤ (Mf + Mφ) * T := by
          refine mul_le_mul_of_nonneg_left ?_ hS
          have hW2 : 2 ≤ W := by
            have : 0 ≤ 4 * R₀ * lam k R₀ ^ 2 := by positivity
            simp only [W]; linarith
          have : 2 * k⁻¹ ≤ W * (1 + k⁻¹) := by nlinarith
          have h1 : 1 ≤ 1 + (sinh (k * δ))⁻¹ := by linarith
          nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ W * (1 + k⁻¹))]
      _ = T * (Mf + Mφ) := by ring

/-- `|u| ≤ C (M_f + M_φ)` on `[a, b]`. -/
theorem abs_sol_le {x : ℝ} (hx : x ∈ Icc a b) :
    |sol k F a b ga gb x| ≤ bnd k R₀ δ * (Mf + Mφ) := by
  obtain ⟨hP, -, hA, hB⟩ := coef_bounds hk hab hR hδ hδab hF hMφ hga hgb hx
  set T := (4 * R₀ * lam k R₀ ^ 2 + lam k R₀ + 2) * (1 + k⁻¹) * (1 + (sinh (k * δ))⁻¹)
  have hxa : |x - a| ≤ 2 * R₀ := abs_sub_le_of_mem (hR hx) (hR ⟨le_rfl, hab⟩)
  have hh := hyp_le_lam hk hxa
  have hTS : 0 ≤ T * (Mf + Mφ) := (abs_nonneg _).trans hB
  have hΛ := one_le_lam k R₀
  calc |sol k F a b ga gb x| ≤ |partSol k F a x| + |coefA k F a b ga gb| * |cosh (k * (x - a))| +
        |coefB k ga| * |sinh (k * (x - a))| := by
        rw [sol, ← abs_mul, ← abs_mul]
        exact (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ T * (Mf + Mφ) + T * (Mf + Mφ) * lam k R₀ + T * (Mf + Mφ) * lam k R₀ := by
        gcongr
        · exact hh.1
        · exact hh.2
    _ = T * (Mf + Mφ) * (1 + 2 * lam k R₀) * 1 := by ring
    _ ≤ T * (Mf + Mφ) * (1 + 2 * lam k R₀) * (1 + k) := by
        gcongr; linarith
    _ = bnd k R₀ δ * (Mf + Mφ) := by simp only [bnd, T]; ring

/-- `|u'| ≤ C (M_f + M_φ)` on `[a, b]`. -/
theorem abs_solDeriv_le {x : ℝ} (hx : x ∈ Icc a b) :
    |solDeriv k F a b ga gb x| ≤ bnd k R₀ δ * (Mf + Mφ) := by
  obtain ⟨-, hP', hA, hB⟩ := coef_bounds hk hab hR hδ hδab hF hMφ hga hgb hx
  set T := (4 * R₀ * lam k R₀ ^ 2 + lam k R₀ + 2) * (1 + k⁻¹) * (1 + (sinh (k * δ))⁻¹)
  have hxa : |x - a| ≤ 2 * R₀ := abs_sub_le_of_mem (hR hx) (hR ⟨le_rfl, hab⟩)
  have hh := hyp_le_lam hk hxa
  have hTS : 0 ≤ T * (Mf + Mφ) := (abs_nonneg _).trans hB
  have hΛ := one_le_lam k R₀
  calc |solDeriv k F a b ga gb x| ≤ |partSolDeriv k F a x| +
        k * (|coefA k F a b ga gb| * |sinh (k * (x - a))| +
          |coefB k ga| * |cosh (k * (x - a))|) := by
        rw [solDeriv]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_pos hk, ← abs_mul, ← abs_mul]
        gcongr
        exact abs_add_le _ _
    _ ≤ T * (Mf + Mφ) + k * (T * (Mf + Mφ) * lam k R₀ + T * (Mf + Mφ) * lam k R₀) := by
        gcongr
        · exact hh.2
        · exact hh.1
    _ ≤ T * (Mf + Mφ) * (1 + 2 * lam k R₀) * (1 + k) := by
        nlinarith [mul_nonneg (mul_nonneg hTS hk.le) (by linarith : (0 : ℝ) ≤ lam k R₀)]
    _ = bnd k R₀ δ * (Mf + Mφ) := by simp only [bnd, T]; ring

end Final

theorem bnd_pos {k R₀ δ : ℝ} (hk : 0 < k) (hR₀ : 0 ≤ R₀) (hδ : 0 < δ) : 0 < bnd k R₀ δ := by
  have hs : 0 < sinh (k * δ) := sinh_pos_iff.2 (by positivity)
  have := one_le_lam k R₀
  unfold bnd
  positivity

end ReactionDiffusionLib.ObliqueProblem.BaseProblemOneDim
