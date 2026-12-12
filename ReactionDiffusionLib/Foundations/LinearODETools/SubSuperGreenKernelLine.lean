/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.LinearODETools.SubSuperIntegralKernel

/-!
# Green's kernels of second-order operators with constant coefficients in one dimension

For `α, β > 0` consider the operator
`A w = −(d/dx − α)(d/dx + β) w = −w'' − (β − α) w' + αβ w`.
Every operator `−w'' − b w' + K w` with `b ∈ ℝ` and `K > 0` has this form: `α` and `−β` are the
roots of `r² + b r − K = 0`, `b = β − α`, `K = αβ`. (So the general constant `b` is covered,
parametrised by the two roots; no square root appears.)

* `resL γ f x = ∫_{−∞}^x e^{−γ(x−z)} f(z) dz` and `resR γ f x = ∫_x^{∞} e^{γ(x−z)} f(z) dz`:
  the bounded solutions of `w' + γ w = f` and `−w' + γ w = f`, with their derivatives at
  continuity points of `f` (`resL_hasDerivAt`, `resR_hasDerivAt`).
* `greenLine α β`: the Green's kernel of `A` on the line; it is nonnegative, measurable,
  integrable in `z`, with `∫ G(x, z) dz = 1/(αβ)`, and
  `∫ G(x, z) f(z) dz = lineSol α β f x = (resL β f x + resR α f x)/(α + β)`
  (`integral_greenLine_mul`).
* `lineSol_hasDerivAt`, `lineSolDeriv_hasDerivAt`: for bounded measurable `f`, `w = lineSol α β f`
  is continuous, and at every continuity point of `f` it is twice differentiable with
  `−w'' − (β − α) w' + αβ w = f`.
* `greenHalf α β`: the Green's kernel of `A` on the half-line `(−∞, 0]` with the Dirichlet
  condition at `0`; `θ e^{αx} + ∫ G_D(x, z) f(z) dz = halfSol α β θ f x` for `x ≤ 0`, the bounded
  solution of `A w = f` on `(−∞, 0)` with `w(0) = θ`.
* `kernelData_greenLine`, `kernelData_greenHalf`: the hypotheses `KernelData` of the
  sub/supersolution theorem `SubSuper.exists_minimal_maximal_of_kernel` for these kernels.
* `greenLine_fixedPoint`, `greenHalf_fixedPoint`: regularity of fixed points.
-/

public section
namespace ReactionDiffusionLib.ODE.SubSuper

open Filter Topology Set MeasureTheory

/-! ## Primitives over half-lines -/

section Primitive

variable {φ : ℝ → ℝ}

theorem intervalIntegrable_of_Iic (hφ : ∀ c, IntegrableOn φ (Iic c)) (a b : ℝ) :
    IntervalIntegrable φ volume a b := by
  rcases le_total a b with h | h
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h).2
      ((hφ b).mono_set Ioc_subset_Iic_self)
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le h).2
      ((hφ a).mono_set Ioc_subset_Iic_self)).symm

theorem intervalIntegrable_of_Ioi (hφ : ∀ c, IntegrableOn φ (Ioi c)) (a b : ℝ) :
    IntervalIntegrable φ volume a b := by
  rcases le_total a b with h | h
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h).2
      ((hφ a).mono_set Ioc_subset_Ioi_self)
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le h).2
      ((hφ b).mono_set Ioc_subset_Ioi_self)).symm

theorem integral_Iic_eq (hφ : ∀ c, IntegrableOn φ (Iic c)) (c u : ℝ) :
    ∫ z in Iic u, φ z = (∫ z in Iic c, φ z) + ∫ z in c..u, φ z := by
  rw [← intervalIntegral.integral_Iic_sub_Iic (hφ c) (hφ u)]; ring

theorem integral_Ioi_eq (hφ : ∀ c, IntegrableOn φ (Ioi c)) (c u : ℝ) :
    ∫ z in Ioi u, φ z = (∫ z in Ioi c, φ z) - ∫ z in c..u, φ z := by
  rw [← intervalIntegral.integral_Ioi_sub_Ioi' (hφ c) (hφ u)]; ring

/-- `x ↦ ∫_{−∞}^x φ` is continuous. -/
theorem continuous_integral_Iic (hφ : ∀ c, IntegrableOn φ (Iic c)) :
    Continuous (fun u => ∫ z in Iic u, φ z) := by
  have e : (fun u => ∫ z in Iic u, φ z) =
      fun u => (∫ z in Iic 0, φ z) + ∫ z in (0 : ℝ)..u, φ z := funext (integral_Iic_eq hφ 0)
  rw [e]
  exact continuous_const.add
    (intervalIntegral.continuous_primitive (intervalIntegrable_of_Iic hφ) 0)

/-- `x ↦ ∫_x^∞ φ` is continuous. -/
theorem continuous_integral_Ioi (hφ : ∀ c, IntegrableOn φ (Ioi c)) :
    Continuous (fun u => ∫ z in Ioi u, φ z) := by
  have e : (fun u => ∫ z in Ioi u, φ z) =
      fun u => (∫ z in Ioi 0, φ z) - ∫ z in (0 : ℝ)..u, φ z := funext (integral_Ioi_eq hφ 0)
  rw [e]
  exact continuous_const.sub
    (intervalIntegral.continuous_primitive (intervalIntegrable_of_Ioi hφ) 0)

/-- `x ↦ ∫_{−∞}^x φ` has derivative `φ x` at a continuity point `x` of `φ`. -/
theorem hasDerivAt_integral_Iic (hφ : ∀ c, IntegrableOn φ (Iic c)) (hm : Measurable φ) {x : ℝ}
    (hc : ContinuousAt φ x) : HasDerivAt (fun u => ∫ z in Iic u, φ z) (φ x) x := by
  have e : (fun u => ∫ z in Iic u, φ z) =
      fun u => (∫ z in Iic (x - 1), φ z) + ∫ z in (x - 1)..u, φ z :=
    funext (integral_Iic_eq hφ (x - 1))
  rw [e]
  exact (intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_of_Iic hφ _ _)
    hm.stronglyMeasurable.stronglyMeasurableAtFilter hc).const_add _

/-- `x ↦ ∫_x^∞ φ` has derivative `−φ x` at a continuity point `x` of `φ`. -/
theorem hasDerivAt_integral_Ioi (hφ : ∀ c, IntegrableOn φ (Ioi c)) (hm : Measurable φ) {x : ℝ}
    (hc : ContinuousAt φ x) : HasDerivAt (fun u => ∫ z in Ioi u, φ z) (-φ x) x := by
  have e : (fun u => ∫ z in Ioi u, φ z) =
      fun u => (∫ z in Ioi (x - 1), φ z) - ∫ z in (x - 1)..u, φ z :=
    funext (integral_Ioi_eq hφ (x - 1))
  rw [e]
  exact (intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_of_Ioi hφ _ _)
    hm.stronglyMeasurable.stronglyMeasurableAtFilter hc).const_sub _

end Primitive

/-! ## The first-order resolvents -/

/-- `resL γ f x = ∫_{−∞}^x e^{−γ(x−z)} f(z) dz`; for `γ > 0` and bounded `f`, the bounded
solution of `w' + γ w = f`. -/
@[expose] noncomputable def resL (γ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-γ * x) * ∫ z in Iic x, Real.exp (γ * z) * f z

/-- `resR γ f x = ∫_x^∞ e^{γ(x−z)} f(z) dz`; for `γ > 0` and bounded `f`, the bounded solution
of `−w' + γ w = f`. -/
@[expose] noncomputable def resR (γ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (γ * x) * ∫ z in Ioi x, Real.exp (-γ * z) * f z

section Resolvent

variable {γ M : ℝ} {f : ℝ → ℝ}

theorem measurable_exp_mul (c : ℝ) : Measurable fun z : ℝ => Real.exp (c * z) :=
  Real.measurable_exp.comp (measurable_const.mul measurable_id)

theorem continuous_exp_mul (c : ℝ) : Continuous fun z : ℝ => Real.exp (c * z) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_id)

theorem hasDerivAt_exp_mul (c x : ℝ) :
    HasDerivAt (fun z : ℝ => Real.exp (c * z)) (c * Real.exp (c * x)) x := by
  have := ((hasDerivAt_id x).const_mul c).exp
  simp only [id_eq, mul_one] at this
  convert this using 1
  ring

theorem exp_neg_mul_exp (c x : ℝ) : Real.exp (-c * x) * Real.exp (c * x) = 1 := by
  rw [← Real.exp_add, show -c * x + c * x = 0 by ring, Real.exp_zero]

theorem integrableOn_exp_mul_bdd_Iic (hγ : 0 < γ) (hf : Measurable f) (hb : ∀ z, |f z| ≤ M)
    (c : ℝ) : IntegrableOn (fun z => Real.exp (γ * z) * f z) (Iic c) := by
  refine Integrable.mono' (Integrable.mul_const (integrableOn_exp_mul_Iic hγ c) M)
    ((measurable_exp_mul γ).mul hf).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hb z) (Real.exp_pos _).le

theorem integrableOn_exp_mul_bdd_Ioi (hγ : 0 < γ) (hf : Measurable f) (hb : ∀ z, |f z| ≤ M)
    (c : ℝ) : IntegrableOn (fun z => Real.exp (-γ * z) * f z) (Ioi c) := by
  refine Integrable.mono' (Integrable.mul_const (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hγ) c) M)
    ((measurable_exp_mul (-γ)).mul hf).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hb z) (Real.exp_pos _).le

theorem resL_continuous (hγ : 0 < γ) (hf : Measurable f) (hb : ∀ z, |f z| ≤ M) :
    Continuous (resL γ f) :=
  (continuous_exp_mul (-γ)).mul (continuous_integral_Iic (integrableOn_exp_mul_bdd_Iic hγ hf hb))

theorem resR_continuous (hγ : 0 < γ) (hf : Measurable f) (hb : ∀ z, |f z| ≤ M) :
    Continuous (resR γ f) :=
  (continuous_exp_mul γ).mul (continuous_integral_Ioi (integrableOn_exp_mul_bdd_Ioi hγ hf hb))

/-- `(resL γ f)' = f − γ resL γ f` at continuity points of `f`. -/
theorem resL_hasDerivAt (hγ : 0 < γ) (hf : Measurable f) (hb : ∀ z, |f z| ≤ M) {x : ℝ}
    (hc : ContinuousAt f x) : HasDerivAt (resL γ f) (f x - γ * resL γ f x) x := by
  have h1 : HasDerivAt (fun u => ∫ z in Iic u, Real.exp (γ * z) * f z)
      (Real.exp (γ * x) * f x) x :=
    hasDerivAt_integral_Iic (integrableOn_exp_mul_bdd_Iic hγ hf hb)
      ((measurable_exp_mul γ).mul hf) ((continuous_exp_mul γ).continuousAt.mul hc)
  have h : HasDerivAt (resL γ f)
      (-γ * Real.exp (-γ * x) * (∫ z in Iic x, Real.exp (γ * z) * f z) +
        Real.exp (-γ * x) * (Real.exp (γ * x) * f x)) x := (hasDerivAt_exp_mul (-γ) x).mul h1
  convert h using 1
  have he := exp_neg_mul_exp γ x
  unfold resL
  linear_combination (-(f x)) * he

/-- `(resR γ f)' = γ resR γ f − f` at continuity points of `f`. -/
theorem resR_hasDerivAt (hγ : 0 < γ) (hf : Measurable f) (hb : ∀ z, |f z| ≤ M) {x : ℝ}
    (hc : ContinuousAt f x) : HasDerivAt (resR γ f) (γ * resR γ f x - f x) x := by
  have h1 : HasDerivAt (fun u => ∫ z in Ioi u, Real.exp (-γ * z) * f z)
      (-(Real.exp (-γ * x) * f x)) x :=
    hasDerivAt_integral_Ioi (integrableOn_exp_mul_bdd_Ioi hγ hf hb)
      ((measurable_exp_mul (-γ)).mul hf) ((continuous_exp_mul (-γ)).continuousAt.mul hc)
  have h : HasDerivAt (resR γ f)
      (γ * Real.exp (γ * x) * (∫ z in Ioi x, Real.exp (-γ * z) * f z) +
        Real.exp (γ * x) * (-(Real.exp (-γ * x) * f x))) x := (hasDerivAt_exp_mul γ x).mul h1
  convert h using 1
  have he := exp_neg_mul_exp γ x
  unfold resR
  linear_combination (f x) * he

theorem resL_const (hγ : 0 < γ) (c x : ℝ) : resL γ (fun _ => c) x = c / γ := by
  unfold resL
  rw [integral_mul_const, integral_exp_mul_Iic hγ]
  have he := exp_neg_mul_exp γ x
  rw [show Real.exp (-γ * x) * (Real.exp (γ * x) / γ * c) =
    Real.exp (-γ * x) * Real.exp (γ * x) * (c / γ) by ring, he, one_mul]

theorem resR_const (hγ : 0 < γ) (c x : ℝ) : resR γ (fun _ => c) x = c / γ := by
  unfold resR
  rw [integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.2 hγ)]
  have he := exp_neg_mul_exp γ x
  rw [show Real.exp (γ * x) * (-Real.exp (-γ * x) / -γ * c) =
    Real.exp (-γ * x) * Real.exp (γ * x) * (c / γ) by ring, he, one_mul]

end Resolvent

/-! ## The kernel on the line -/

/-- The Green's kernel of `−(d/dx − α)(d/dx + β) = −d²/dx² − (β − α) d/dx + αβ` on the line:
`G(x, z) = e^{−β(x−z)}/(α+β)` for `z ≤ x` and `e^{α(x−z)}/(α+β)` for `z > x`. -/
@[expose] noncomputable def greenLine (α β x z : ℝ) : ℝ :=
  if z ≤ x then Real.exp (-β * (x - z)) / (α + β) else Real.exp (α * (x - z)) / (α + β)

/-- `lineSol α β f x = ∫ G(x, z) f(z) dz` in closed form (see `integral_greenLine_mul`). -/
@[expose] noncomputable def lineSol (α β : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (resL β f x + resR α f x) / (α + β)

/-- The derivative of `lineSol α β f`. -/
@[expose] noncomputable def lineSolDeriv (α β : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (α * resR α f x - β * resL β f x) / (α + β)

section Line

variable {α β M : ℝ} {f : ℝ → ℝ}

theorem measurable_greenLine (α β : ℝ) : Measurable (Function.uncurry (greenLine α β)) := by
  have e : Function.uncurry (greenLine α β) = fun p : ℝ × ℝ =>
      if p.2 ≤ p.1 then Real.exp (-β * (p.1 - p.2)) / (α + β)
      else Real.exp (α * (p.1 - p.2)) / (α + β) := by
    funext p; rfl
  rw [e]
  refine Measurable.ite (measurableSet_le measurable_snd measurable_fst) ?_ ?_
  · exact (Real.measurable_exp.comp
      (measurable_const.mul (measurable_fst.sub measurable_snd))).div_const _
  · exact (Real.measurable_exp.comp
      (measurable_const.mul (measurable_fst.sub measurable_snd))).div_const _

theorem greenLine_nonneg (hα : 0 < α) (hβ : 0 < β) (x z : ℝ) : 0 ≤ greenLine α β x z := by
  unfold greenLine
  split_ifs
  · exact div_nonneg (Real.exp_pos _).le (add_pos hα hβ).le
  · exact div_nonneg (Real.exp_pos _).le (add_pos hα hβ).le

theorem greenLine_of_le {x z : ℝ} (h : z ≤ x) :
    greenLine α β x z = Real.exp (-β * x) / (α + β) * Real.exp (β * z) := by
  unfold greenLine
  rw [ite_eq_left h, show -β * (x - z) = -β * x + β * z by ring, Real.exp_add]
  ring

theorem greenLine_of_lt {x z : ℝ} (h : x < z) :
    greenLine α β x z = Real.exp (α * x) / (α + β) * Real.exp (-α * z) := by
  unfold greenLine
  rw [ite_eq_right (not_le.2 h), show α * (x - z) = α * x + -α * z by ring, Real.exp_add]
  ring

/-- Translation invariance: `G(x − s, z) = G(x, z + s)`. -/
theorem greenLine_sub (α β x s z : ℝ) : greenLine α β (x - s) z = greenLine α β x (z + s) := by
  unfold greenLine
  by_cases h : z ≤ x - s
  · rw [ite_eq_left h, ite_eq_left (by linarith), show x - s - z = x - (z + s) by ring]
  · rw [ite_eq_right h, ite_eq_right (by intro h'; exact h (by linarith)),
      show x - s - z = x - (z + s) by ring]

theorem integrable_greenLine (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    Integrable (greenLine α β x) := by
  have h1 : IntegrableOn (greenLine α β x) (Iic x) :=
    IntegrableOn.congr_fun
      (Integrable.const_mul (integrableOn_exp_mul_Iic hβ x) (Real.exp (-β * x) / (α + β)))
      (fun z hz => (greenLine_of_le hz).symm) measurableSet_Iic
  have h2 : IntegrableOn (greenLine α β x) (Ioi x) :=
    IntegrableOn.congr_fun
      (Integrable.const_mul (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hα) x)
        (Real.exp (α * x) / (α + β)))
      (fun z hz => (greenLine_of_lt hz).symm) measurableSet_Ioi
  have := integrableOn_union.2 ⟨h1, h2⟩
  rwa [Iic_union_Ioi, integrableOn_univ] at this

theorem integrable_greenLine_mul (hα : 0 < α) (hβ : 0 < β) (hf : Measurable f)
    (hb : ∀ z, |f z| ≤ M) (x : ℝ) : Integrable (fun z => greenLine α β x z * f z) := by
  have hm : Measurable (greenLine α β x) :=
    (measurable_greenLine α β).comp (measurable_const.prodMk measurable_id)
  refine Integrable.mono' ((integrable_greenLine hα hβ x).mul_const M)
    (hm.mul hf).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (greenLine_nonneg hα hβ x z)]
  exact mul_le_mul_of_nonneg_left (hb z) (greenLine_nonneg hα hβ x z)

/-- **The kernel operator in closed form.** -/
theorem integral_greenLine_mul (hα : 0 < α) (hβ : 0 < β) (hf : Measurable f)
    (hb : ∀ z, |f z| ≤ M) (x : ℝ) : ∫ z, greenLine α β x z * f z = lineSol α β f x := by
  rw [← integral_add_compl (measurableSet_Iic (a := x))
    (integrable_greenLine_mul hα hβ hf hb x), compl_Iic]
  have h1 : ∫ z in Iic x, greenLine α β x z * f z = resL β f x / (α + β) := by
    have e : EqOn (fun z => greenLine α β x z * f z)
        (fun z => Real.exp (-β * x) / (α + β) * (Real.exp (β * z) * f z)) (Iic x) := by
      intro z hz
      change greenLine α β x z * f z = Real.exp (-β * x) / (α + β) * (Real.exp (β * z) * f z)
      rw [greenLine_of_le hz]; ring
    rw [setIntegral_congr_fun measurableSet_Iic e, integral_const_mul]
    unfold resL; ring
  have h2 : ∫ z in Ioi x, greenLine α β x z * f z = resR α f x / (α + β) := by
    have e : EqOn (fun z => greenLine α β x z * f z)
        (fun z => Real.exp (α * x) / (α + β) * (Real.exp (-α * z) * f z)) (Ioi x) := by
      intro z hz
      change greenLine α β x z * f z = Real.exp (α * x) / (α + β) * (Real.exp (-α * z) * f z)
      rw [greenLine_of_lt hz]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul]
    unfold resR; ring
  rw [h1, h2]; unfold lineSol; ring

theorem lineSol_const (hα : 0 < α) (hβ : 0 < β) (c x : ℝ) :
    lineSol α β (fun _ => c) x = c / (α * β) := by
  unfold lineSol
  rw [resL_const hβ, resR_const hα]
  have h1 := hα.ne'
  have h2 := hβ.ne'
  have h3 := (add_pos hα hβ).ne'
  field_simp

/-- `∫ G(x, z) c dz = c/(αβ)`. -/
theorem integral_greenLine_mul_const (hα : 0 < α) (hβ : 0 < β) (c x : ℝ) :
    ∫ z, greenLine α β x z * c = c / (α * β) := by
  rw [integral_greenLine_mul hα hβ (f := fun _ => c) measurable_const (M := |c|)
    (fun _ => le_rfl) x, lineSol_const hα hβ]

theorem lineSol_continuous (hα : 0 < α) (hβ : 0 < β) (hf : Measurable f)
    (hb : ∀ z, |f z| ≤ M) : Continuous (lineSol α β f) :=
  ((resL_continuous hβ hf hb).add (resR_continuous hα hf hb)).div_const _

theorem lineSolDeriv_continuous (hα : 0 < α) (hβ : 0 < β) (hf : Measurable f)
    (hb : ∀ z, |f z| ≤ M) : Continuous (lineSolDeriv α β f) :=
  ((continuous_const.mul (resR_continuous hα hf hb)).sub
    (continuous_const.mul (resL_continuous hβ hf hb))).div_const _

/-- `(lineSol α β f)' = lineSolDeriv α β f` at continuity points of `f`. -/
theorem lineSol_hasDerivAt (hα : 0 < α) (hβ : 0 < β) (hf : Measurable f)
    (hb : ∀ z, |f z| ≤ M) {x : ℝ} (hc : ContinuousAt f x) :
    HasDerivAt (lineSol α β f) (lineSolDeriv α β f x) x := by
  have h : HasDerivAt (lineSol α β f)
      ((f x - β * resL β f x + (α * resR α f x - f x)) / (α + β)) x :=
    ((resL_hasDerivAt hβ hf hb hc).add (resR_hasDerivAt hα hf hb hc)).div_const (α + β)
  convert h using 1
  unfold lineSolDeriv
  ring

/-- `−w'' − (β − α) w' + αβ w = f` for `w = lineSol α β f`, at continuity points of `f`. -/
theorem lineSolDeriv_hasDerivAt (hα : 0 < α) (hβ : 0 < β) (hf : Measurable f)
    (hb : ∀ z, |f z| ≤ M) {x : ℝ} (hc : ContinuousAt f x) :
    HasDerivAt (lineSolDeriv α β f)
      (α * β * lineSol α β f x - (β - α) * lineSolDeriv α β f x - f x) x := by
  have h : HasDerivAt (lineSolDeriv α β f)
      ((α * (α * resR α f x - f x) - β * (f x - β * resL β f x)) / (α + β)) x :=
    (((resR_hasDerivAt hα hf hb hc).const_mul α).sub
      ((resL_hasDerivAt hβ hf hb hc).const_mul β)).div_const (α + β)
  convert h using 1
  unfold lineSol lineSolDeriv
  have := (add_pos hα hβ).ne'
  field_simp
  ring

/-- The hypotheses `KernelData` for the kernel on the line. -/
theorem kernelData_greenLine (hα : 0 < α) (hβ : 0 < β) {h : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {lo hi : ℝ → ℝ} (hh : Measurable h) (hF : Measurable (Function.uncurry F))
    (hmono : ∀ z a b, lo z ≤ a → a ≤ b → b ≤ hi z → F z a ≤ F z b)
    (hcont : ∀ z, ContinuousOn (F z) (Icc (lo z) (hi z)))
    (hbound : ∃ M : ℝ, ∀ z a, lo z ≤ a → a ≤ hi z → |F z a| ≤ M)
    (hlo : Measurable lo) (hhi : Measurable hi) (hle : lo ≤ hi) :
    KernelData volume (greenLine α β) h F lo hi where
  measurable_G := measurable_greenLine α β
  nonneg_G := greenLine_nonneg hα hβ
  integrable_G := integrable_greenLine hα hβ
  measurable_h := hh
  measurable_F := hF
  mono_F := hmono
  continuousOn_F := hcont
  bound_F := hbound
  measurable_lo := hlo
  measurable_hi := hhi
  le := hle

/-- **Regularity of fixed points, line.** A function `u` with `u = ∫ G(·, z) F(z, u(z)) dz`,
`F(·, u(·))` bounded and measurable, and `F(·, u(·))` continuous as soon as `u` is: then `u` is
`C²` and `−u'' − (β − α) u' + αβ u = F(·, u)`. -/
theorem greenLine_fixedPoint (hα : 0 < α) (hβ : 0 < β) {F : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hF : Measurable fun z => F z (u z)) (hb : ∀ z, |F z (u z)| ≤ M)
    (hfix : kernelOp volume (greenLine α β) (fun _ => 0) F u = u)
    (hcont : Continuous u → Continuous fun z => F z (u z)) :
    Continuous u ∧ (∀ x, HasDerivAt u (lineSolDeriv α β (fun z => F z (u z)) x) x) ∧
      ∀ x, HasDerivAt (lineSolDeriv α β (fun z => F z (u z)))
        (α * β * u x - (β - α) * lineSolDeriv α β (fun z => F z (u z)) x - F x (u x)) x := by
  have hu : ∀ x, u x = lineSol α β (fun z => F z (u z)) x := by
    intro x
    have h1 : (0 : ℝ) + ∫ z, greenLine α β x z * F z (u z) = u x := congrFun hfix x
    rw [integral_greenLine_mul hα hβ hF hb x, zero_add] at h1
    exact h1.symm
  have hc : Continuous u := by
    have e : u = lineSol α β (fun z => F z (u z)) := funext hu
    rw [e]; exact lineSol_continuous hα hβ hF hb
  have hfc := hcont hc
  refine ⟨hc, fun x => ?_, fun x => ?_⟩
  · have h1 := lineSol_hasDerivAt hα hβ hF hb hfc.continuousAt (x := x)
    exact h1.congr_of_eventuallyEq (Eventually.of_forall hu)
  · have h1 := lineSolDeriv_hasDerivAt hα hβ hF hb hfc.continuousAt (x := x)
    rw [← hu x] at h1
    exact h1

end Line

/-! ## The half-line `(−∞, 0]` with the Dirichlet condition at `0` -/

/-- The Green's kernel of `−(d/dx − α)(d/dx + β)` on `(−∞, 0]` with the Dirichlet condition at
`0`: `G_D(x, z) = G(x, z) − e^{αx} G(0, z)` for `x ≤ 0` (it vanishes for `z > 0`), and `0` for
`x > 0`. -/
@[expose] noncomputable def greenHalf (α β x z : ℝ) : ℝ :=
  if x ≤ 0 then greenLine α β x z - Real.exp (α * x) * greenLine α β 0 z else 0

/-- The bounded solution of `−w'' − (β − α) w' + αβ w = f` on `(−∞, 0)` with `w(0) = θ`. -/
@[expose] noncomputable def halfSol (α β θ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (θ - lineSol α β f 0) * Real.exp (α * x) + lineSol α β f x

/-- The derivative of `halfSol α β θ f`. -/
@[expose] noncomputable def halfSolDeriv (α β θ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (θ - lineSol α β f 0) * (α * Real.exp (α * x)) + lineSolDeriv α β f x

section Half

variable {α β M θ : ℝ} {f : ℝ → ℝ}

theorem measurable_greenHalf (α β : ℝ) : Measurable (Function.uncurry (greenHalf α β)) := by
  have e : Function.uncurry (greenHalf α β) = fun p : ℝ × ℝ =>
      if p.1 ≤ 0 then Function.uncurry (greenLine α β) p -
        Real.exp (α * p.1) * Function.uncurry (greenLine α β) ((0 : ℝ), p.2) else 0 := by
    funext p; rfl
  rw [e]
  refine Measurable.ite (measurableSet_le measurable_fst measurable_const) ?_ measurable_const
  exact (measurable_greenLine α β).sub
    ((Real.measurable_exp.comp (measurable_const.mul measurable_fst)).mul
      ((measurable_greenLine α β).comp (measurable_const.prodMk measurable_snd)))

theorem greenHalf_nonneg (hα : 0 < α) (hβ : 0 < β) (x z : ℝ) : 0 ≤ greenHalf α β x z := by
  unfold greenHalf
  split_ifs with hx
  swap
  · exact le_rfl
  have hs := add_pos hα hβ
  have hαx : α * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα.le hx
  have hβx : β * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ.le hx
  have main : ∀ A B : ℝ, α * x + B ≤ A →
      0 ≤ Real.exp A / (α + β) - Real.exp (α * x) * (Real.exp B / (α + β)) := by
    intro A B hAB
    have h1 : Real.exp (α * x) * Real.exp B ≤ Real.exp A := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 hAB
    have h2 : Real.exp A / (α + β) - Real.exp (α * x) * (Real.exp B / (α + β)) =
        (Real.exp A - Real.exp (α * x) * Real.exp B) / (α + β) := by ring
    rw [h2]
    exact div_nonneg (by linarith) hs.le
  unfold greenLine
  by_cases h1 : z ≤ x
  · have h2 : z ≤ 0 := h1.trans hx
    rw [ite_eq_left h1, ite_eq_left h2]
    exact main _ _ (by nlinarith)
  · by_cases h2 : z ≤ 0
    · have hαz : α * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα.le h2
      have hβz : β * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ.le h2
      rw [ite_eq_right h1, ite_eq_left h2]
      exact main _ _ (by nlinarith)
    · rw [ite_eq_right h1, ite_eq_right h2]
      exact main _ _ (by nlinarith)

theorem integrable_greenHalf (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    Integrable (greenHalf α β x) := by
  by_cases hx : x ≤ 0
  · have e : greenHalf α β x =
        fun z => greenLine α β x z - Real.exp (α * x) * greenLine α β 0 z := by
      funext z; unfold greenHalf; rw [ite_eq_left hx]
    rw [e]
    exact (integrable_greenLine hα hβ x).sub ((integrable_greenLine hα hβ 0).const_mul _)
  · have e : greenHalf α β x = fun _ => 0 := by
      funext z; unfold greenHalf; rw [ite_eq_right hx]
    rw [e]
    exact integrable_zero _ _ _

theorem halfSol_zero (α β θ : ℝ) (f : ℝ → ℝ) : halfSol α β θ f 0 = θ := by
  unfold halfSol
  rw [mul_zero, Real.exp_zero]; ring

/-- **The half-line operator in closed form**: for `x ≤ 0`,
`θ e^{αx} + ∫ G_D(x, z) f(z) dz = halfSol α β θ f x`. -/
theorem integral_greenHalf_mul (hα : 0 < α) (hβ : 0 < β) (hf : Measurable f)
    (hb : ∀ z, |f z| ≤ M) {x : ℝ} (hx : x ≤ 0) (θ : ℝ) :
    θ * Real.exp (α * x) + ∫ z, greenHalf α β x z * f z = halfSol α β θ f x := by
  have e : (fun z => greenHalf α β x z * f z) = fun z =>
      greenLine α β x z * f z - Real.exp (α * x) * (greenLine α β 0 z * f z) := by
    funext z; unfold greenHalf; rw [ite_eq_left hx]; ring
  rw [e, integral_sub (integrable_greenLine_mul hα hβ hf hb x)
    ((integrable_greenLine_mul hα hβ hf hb 0).const_mul _), integral_const_mul,
    integral_greenLine_mul hα hβ hf hb, integral_greenLine_mul hα hβ hf hb]
  unfold halfSol; ring

theorem halfSol_continuous (hα : 0 < α) (hβ : 0 < β) (hf : Measurable f)
    (hb : ∀ z, |f z| ≤ M) : Continuous (halfSol α β θ f) :=
  (continuous_const.mul (continuous_exp_mul α)).add (lineSol_continuous hα hβ hf hb)

theorem halfSolDeriv_continuous (hα : 0 < α) (hβ : 0 < β) (hf : Measurable f)
    (hb : ∀ z, |f z| ≤ M) : Continuous (halfSolDeriv α β θ f) :=
  (continuous_const.mul (continuous_const.mul (continuous_exp_mul α))).add
    (lineSolDeriv_continuous hα hβ hf hb)

/-- `(halfSol α β θ f)' = halfSolDeriv α β θ f` at continuity points of `f`. -/
theorem halfSol_hasDerivAt (hα : 0 < α) (hβ : 0 < β) (hf : Measurable f)
    (hb : ∀ z, |f z| ≤ M) {x : ℝ} (hc : ContinuousAt f x) :
    HasDerivAt (halfSol α β θ f) (halfSolDeriv α β θ f x) x :=
  ((hasDerivAt_exp_mul α x).const_mul (θ - lineSol α β f 0)).add
    (lineSol_hasDerivAt hα hβ hf hb hc)

/-- `−w'' − (β − α) w' + αβ w = f` for `w = halfSol α β θ f`, at continuity points of `f`. -/
theorem halfSolDeriv_hasDerivAt (hα : 0 < α) (hβ : 0 < β) (hf : Measurable f)
    (hb : ∀ z, |f z| ≤ M) {x : ℝ} (hc : ContinuousAt f x) :
    HasDerivAt (halfSolDeriv α β θ f)
      (α * β * halfSol α β θ f x - (β - α) * halfSolDeriv α β θ f x - f x) x := by
  have h : HasDerivAt (halfSolDeriv α β θ f)
      ((θ - lineSol α β f 0) * (α * (α * Real.exp (α * x))) +
        (α * β * lineSol α β f x - (β - α) * lineSolDeriv α β f x - f x)) x :=
    (((hasDerivAt_exp_mul α x).const_mul α).const_mul (θ - lineSol α β f 0)).add
      (lineSolDeriv_hasDerivAt hα hβ hf hb hc)
  convert h using 1
  unfold halfSol halfSolDeriv
  ring

/-- The hypotheses `KernelData` for the Dirichlet kernel on the half-line. -/
theorem kernelData_greenHalf (hα : 0 < α) (hβ : 0 < β) {h : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {lo hi : ℝ → ℝ} (hh : Measurable h) (hF : Measurable (Function.uncurry F))
    (hmono : ∀ z a b, lo z ≤ a → a ≤ b → b ≤ hi z → F z a ≤ F z b)
    (hcont : ∀ z, ContinuousOn (F z) (Icc (lo z) (hi z)))
    (hbound : ∃ M : ℝ, ∀ z a, lo z ≤ a → a ≤ hi z → |F z a| ≤ M)
    (hlo : Measurable lo) (hhi : Measurable hi) (hle : lo ≤ hi) :
    KernelData volume (greenHalf α β) h F lo hi where
  measurable_G := measurable_greenHalf α β
  nonneg_G := greenHalf_nonneg hα hβ
  integrable_G := integrable_greenHalf hα hβ
  measurable_h := hh
  measurable_F := hF
  mono_F := hmono
  continuousOn_F := hcont
  bound_F := hbound
  measurable_lo := hlo
  measurable_hi := hhi
  le := hle

/-- **Regularity of fixed points, half-line.** If
`u(x) = θ e^{αx} + ∫ G_D(x, z) F(z, u(z)) dz` for `x ≤ 0`, with `f = F(·, u(·))` bounded and
measurable, then on `(−∞, 0]` `u` coincides with the continuous function `w = halfSol α β θ f`,
`w(0) = θ`, and at every continuity point of `f` (for instance at every `x < 0` near which `f`
is a continuous function of `x` and `u`), `w` is twice differentiable with
`−w'' − (β − α) w' + αβ w = f`. -/
theorem greenHalf_fixedPoint (hα : 0 < α) (hβ : 0 < β) {F : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hF : Measurable fun z => F z (u z)) (hb : ∀ z, |F z (u z)| ≤ M)
    (hfix : ∀ x, x ≤ 0 → u x = θ * Real.exp (α * x) + ∫ z, greenHalf α β x z * F z (u z)) :
    (∀ x, x ≤ 0 → u x = halfSol α β θ (fun z => F z (u z)) x) ∧
      Continuous (halfSol α β θ (fun z => F z (u z))) ∧
      halfSol α β θ (fun z => F z (u z)) 0 = θ ∧
      ∀ x, ContinuousAt (fun z => F z (u z)) x →
        HasDerivAt (halfSol α β θ (fun z => F z (u z)))
          (halfSolDeriv α β θ (fun z => F z (u z)) x) x ∧
        HasDerivAt (halfSolDeriv α β θ (fun z => F z (u z)))
          (α * β * halfSol α β θ (fun z => F z (u z)) x -
            (β - α) * halfSolDeriv α β θ (fun z => F z (u z)) x - F x (u x)) x :=
  ⟨fun x hx => by rw [hfix x hx, integral_greenHalf_mul hα hβ hF hb hx],
    halfSol_continuous hα hβ hF hb, halfSol_zero _ _ _ _,
    fun _ hc => ⟨halfSol_hasDerivAt hα hβ hF hb hc, halfSolDeriv_hasDerivAt hα hβ hF hb hc⟩⟩

end Half

end ReactionDiffusionLib.ODE.SubSuper
