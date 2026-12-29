/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The linear problem on a half-line

For `d, K > 0` and a bounded continuous `f`, the problem `d y'' + c y' − K y + f = 0` on
`(−∞, β]`, `y β = y_β`, has a bounded solution, given by two first-order problems: with `λ > 0`,
`−μ < 0` the roots of `d X² + c X − K`, put `z(x) = −(1/d) ∫_{−∞}^x e^{−μ(x−t)} f(t) dt`
(so `z' = −μ z − f/d`) and `y(x) = y_β e^{λ(x−β)} − ∫_x^β e^{λ(x−t)} z(t) dt` (so `y' = λ y + z`).
The function `y` is defined, and solves the equation, on all of `ℝ`; it is bounded on `(−∞, β]`.

## Main definitions

* `ReactionDiffusionLib.Competition.Internal.Wave.halfLineSol`,
  `ReactionDiffusionLib.Competition.Internal.Wave.halfLineSolDeriv`: the solution and its
  derivative.

## Main statements

* `hasDerivAt_halfLineSol`, `hasDerivAt_halfLineSolDeriv`: the equation.
* `abs_halfLineSol_le`, `abs_halfLineSolDeriv_le`: bounds on `(−∞, β]`.
* `tendsto_halfLineSol`: dominated convergence in the source term.
-/

public section

namespace ReactionDiffusionLib.Competition.Internal.Wave

open Set Filter Topology MeasureTheory

/-! ### The roots -/

/-- The positive root `λ` of `d X² + c X − K = 0`. -/
noncomputable def rootPos (d c K : ℝ) : ℝ := (-c + √(c ^ 2 + 4 * d * K)) / (2 * d)

/-- Minus the negative root of `d X² + c X − K = 0`: the positive root `μ` of
`d X² − c X − K = 0`. -/
noncomputable def rootNeg (d c K : ℝ) : ℝ := (c + √(c ^ 2 + 4 * d * K)) / (2 * d)

private theorem abs_lt_sqrt_disc {d c K : ℝ} (hd : 0 < d) (hK : 0 < K) :
    |c| < √(c ^ 2 + 4 * d * K) := by
  rw [← Real.sqrt_sq (abs_nonneg c), sq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg c) (by nlinarith [mul_pos hd hK])

theorem rootPos_pos {d c K : ℝ} (hd : 0 < d) (hK : 0 < K) : 0 < rootPos d c K := by
  have := abs_lt_sqrt_disc (c := c) hd hK
  exact div_pos (by linarith [le_abs_self c]) (by positivity)

theorem rootNeg_pos {d c K : ℝ} (hd : 0 < d) (hK : 0 < K) : 0 < rootNeg d c K := by
  have := abs_lt_sqrt_disc (c := c) hd hK
  exact div_pos (by linarith [neg_abs_le c]) (by positivity)

theorem rootPos_sub_rootNeg {d c K : ℝ} (hd : 0 < d) :
    d * (rootPos d c K - rootNeg d c K) = -c := by
  simp only [rootPos, rootNeg]
  field_simp
  ring

theorem rootPos_mul_rootNeg {d c K : ℝ} (hd : 0 < d) (hK : 0 < K) :
    d * (rootPos d c K * rootNeg d c K) = K := by
  have hs : √(c ^ 2 + 4 * d * K) ^ 2 = c ^ 2 + 4 * d * K :=
    Real.sq_sqrt (by nlinarith [mul_pos hd hK, sq_nonneg c])
  simp only [rootPos, rootNeg]
  generalize √(c ^ 2 + 4 * d * K) = s at hs ⊢
  field_simp
  linear_combination hs

/-! ### The first-order problem `z' = −μ z + g`, bounded at `−∞` -/

/-- The bounded solution `z(x) = ∫_{−∞}^x e^{−μ(x−t)} g(t) dt` of `z' = −μ z + g`. -/
noncomputable def backInt (μ : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-(μ * x)) * ∫ t in Iic x, Real.exp (μ * t) * g t

private theorem integrableOn_exp_mul_bdd {μ M : ℝ} (hμ : 0 < μ) {g : ℝ → ℝ} (hg : Measurable g)
    (hM : ∀ t, |g t| ≤ M) (x : ℝ) :
    IntegrableOn (fun t => Real.exp (μ * t) * g t) (Iic x) := by
  refine Integrable.mono' ((integrableOn_exp_mul_Iic hμ x).mul_const M)
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
      hg).aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hM t) (Real.exp_pos _).le

theorem abs_backInt_le {μ M : ℝ} (hμ : 0 < μ) {g : ℝ → ℝ} (hM : ∀ t, |g t| ≤ M) (x : ℝ) :
    |backInt μ g x| ≤ M / μ := by
  have h1 : ‖∫ t in Iic x, Real.exp (μ * t) * g t‖ ≤ ∫ t in Iic x, Real.exp (μ * t) * M := by
    refine norm_integral_le_of_norm_le ((integrableOn_exp_mul_Iic hμ x).mul_const M)
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hM t) (Real.exp_pos _).le
  rw [integral_mul_const, integral_exp_mul_Iic hμ, Real.norm_eq_abs] at h1
  rw [backInt, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-(μ * x)) * |∫ t in Iic x, Real.exp (μ * t) * g t|
      ≤ Real.exp (-(μ * x)) * (Real.exp (μ * x) / μ * M) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = M / μ := by
        have hE : Real.exp (-(μ * x)) * Real.exp (μ * x) = 1 := by rw [← Real.exp_add]; simp
        rw [show Real.exp (-(μ * x)) * (Real.exp (μ * x) / μ * M) =
          Real.exp (-(μ * x)) * Real.exp (μ * x) * M / μ by ring, hE, one_mul]

private theorem backInt_eq {μ M : ℝ} (hμ : 0 < μ) {g : ℝ → ℝ} (hg : Measurable g)
    (hM : ∀ t, |g t| ≤ M) (x : ℝ) :
    backInt μ g x = Real.exp (-(μ * x)) * ((∫ t in Iic (0 : ℝ), Real.exp (μ * t) * g t) +
      ∫ t in (0 : ℝ)..x, Real.exp (μ * t) * g t) := by
  rw [backInt, ← intervalIntegral.integral_Iic_sub_Iic (integrableOn_exp_mul_bdd hμ hg hM 0)
    (integrableOn_exp_mul_bdd hμ hg hM x)]
  ring

private theorem intervalIntegrable_exp_mul_bdd {μ M : ℝ} (hμ : 0 < μ) {g : ℝ → ℝ}
    (hg : Measurable g) (hM : ∀ t, |g t| ≤ M) (a b : ℝ) :
    IntervalIntegrable (fun t => Real.exp (μ * t) * g t) volume a b := by
  rw [intervalIntegrable_iff]
  refine (integrableOn_exp_mul_bdd hμ hg hM (max a b)).mono_set fun t ht => ?_
  exact ht.2

theorem continuous_backInt {μ M : ℝ} (hμ : 0 < μ) {g : ℝ → ℝ} (hg : Measurable g)
    (hM : ∀ t, |g t| ≤ M) : Continuous (backInt μ g) := by
  have : backInt μ g = fun x => Real.exp (-(μ * x)) *
      ((∫ t in Iic (0 : ℝ), Real.exp (μ * t) * g t) +
        ∫ t in (0 : ℝ)..x, Real.exp (μ * t) * g t) := funext (backInt_eq hμ hg hM)
  rw [this]
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
    (continuous_const.add
      (intervalIntegral.continuous_primitive (intervalIntegrable_exp_mul_bdd hμ hg hM) 0))

theorem hasDerivAt_backInt {μ M : ℝ} (hμ : 0 < μ) {g : ℝ → ℝ} (hg : Continuous g)
    (hM : ∀ t, |g t| ≤ M) (x : ℝ) :
    HasDerivAt (backInt μ g) (g x - μ * backInt μ g x) x := by
  have hfun : backInt μ g = fun x => Real.exp (-(μ * x)) *
      ((∫ t in Iic (0 : ℝ), Real.exp (μ * t) * g t) +
        ∫ t in (0 : ℝ)..x, Real.exp (μ * t) * g t) := funext (backInt_eq hμ hg.measurable hM)
  have hcont : Continuous fun t => Real.exp (μ * t) * g t :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hg
  have h1 : HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, Real.exp (μ * t) * g t)
      (Real.exp (μ * x) * g x) x := (hcont.integral_hasStrictDerivAt 0 x).hasDerivAt
  have h2 : HasDerivAt (fun x => Real.exp (-(μ * x))) (Real.exp (-(μ * x)) * -(μ * 1)) x :=
    ((hasDerivAt_id' x).const_mul μ).neg.exp
  have h3 := h2.mul (h1.const_add (∫ t in Iic (0 : ℝ), Real.exp (μ * t) * g t))
  rw [hfun]
  convert h3 using 1
  have : Real.exp (-(μ * x)) * (Real.exp (μ * x) * g x) = g x := by
    rw [← mul_assoc, ← Real.exp_add]; simp
  rw [this]; ring

theorem tendsto_backInt {μ M : ℝ} (hμ : 0 < μ) {g : ℕ → ℝ → ℝ} {g' : ℝ → ℝ}
    (hg : ∀ n, Measurable (g n)) (hM : ∀ n t, |g n t| ≤ M)
    (hlim : ∀ t, Tendsto (fun n => g n t) atTop (𝓝 (g' t))) (x : ℝ) :
    Tendsto (fun n => backInt μ (g n) x) atTop (𝓝 (backInt μ g' x)) := by
  refine Tendsto.const_mul _ ?_
  refine tendsto_integral_of_dominated_convergence (fun t => Real.exp (μ * t) * M)
    (fun n => ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
      (hg n)).aestronglyMeasurable) ((integrableOn_exp_mul_Iic hμ x).mul_const M)
    (fun n => Eventually.of_forall fun t => ?_)
    (Eventually.of_forall fun t => (hlim t).const_mul _)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hM n t) (Real.exp_pos _).le

/-! ### The first-order problem `y' = λ y + z`, `y β = y_β` -/

/-- The solution `y(x) = y_β e^{λ(x−β)} + ∫_β^x e^{λ(x−t)} z(t) dt` of `y' = λ y + z`,
`y β = y_β`. -/
noncomputable def fwdSol (lam β yβ : ℝ) (z : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (lam * x) * (yβ * Real.exp (-(lam * β)) + ∫ t in β..x, Real.exp (-(lam * t)) * z t)

theorem fwdSol_self (lam β yβ : ℝ) (z : ℝ → ℝ) : fwdSol lam β yβ z β = yβ := by
  rw [fwdSol, intervalIntegral.integral_same, add_zero, mul_comm, mul_assoc, ← Real.exp_add]
  simp

private theorem continuous_exp_neg_mul {lam : ℝ} {z : ℝ → ℝ} (hz : Continuous z) :
    Continuous fun t => Real.exp (-(lam * t)) * z t :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul hz

theorem hasDerivAt_fwdSol (lam β yβ : ℝ) {z : ℝ → ℝ} (hz : Continuous z) (x : ℝ) :
    HasDerivAt (fwdSol lam β yβ z) (lam * fwdSol lam β yβ z x + z x) x := by
  have h1 : HasDerivAt (fun x => ∫ t in β..x, Real.exp (-(lam * t)) * z t)
      (Real.exp (-(lam * x)) * z x) x :=
    ((continuous_exp_neg_mul hz).integral_hasStrictDerivAt β x).hasDerivAt
  have h2 : HasDerivAt (fun x => Real.exp (lam * x)) (Real.exp (lam * x) * (lam * 1)) x :=
    ((hasDerivAt_id' x).const_mul lam).exp
  have h3 := h2.mul (h1.const_add (yβ * Real.exp (-(lam * β))))
  have hfun : fwdSol lam β yβ z = fun x => Real.exp (lam * x) *
      (yβ * Real.exp (-(lam * β)) + ∫ t in β..x, Real.exp (-(lam * t)) * z t) := rfl
  rw [hfun]
  convert h3 using 1
  have : Real.exp (lam * x) * (Real.exp (-(lam * x)) * z x) = z x := by
    rw [← mul_assoc, ← Real.exp_add]; simp
  rw [this]; ring

theorem continuous_fwdSol (lam β yβ : ℝ) {z : ℝ → ℝ} (hz : Continuous z) :
    Continuous (fwdSol lam β yβ z) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_fwdSol lam β yβ hz x).continuousAt

theorem abs_fwdSol_le {lam β yβ Z : ℝ} (hlam : 0 < lam) {z : ℝ → ℝ}
    (hZ : ∀ t, |z t| ≤ Z) {x : ℝ} (hx : x ≤ β) : |fwdSol lam β yβ z x| ≤ |yβ| + Z / lam := by
  have hZ0 : 0 ≤ Z := (abs_nonneg _).trans (hZ 0)
  -- the integral of the weight
  have hprim : ∀ t ∈ uIcc x β, HasDerivAt (fun t => -(Real.exp (-(lam * t)) / lam))
      (Real.exp (-(lam * t))) t := by
    intro t _
    have : HasDerivAt (fun t => Real.exp (-(lam * t))) (Real.exp (-(lam * t)) * -(lam * 1)) t :=
      ((hasDerivAt_id' t).const_mul lam).neg.exp
    convert (this.div_const lam).neg using 1
    field_simp
  have hcexp : Continuous fun t : ℝ => Real.exp (-(lam * t)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id).neg
  have hint : ∫ t in x..β, Real.exp (-(lam * t)) =
      Real.exp (-(lam * x)) / lam - Real.exp (-(lam * β)) / lam := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hcexp.intervalIntegrable _ _)]
    ring
  have h1 : |∫ t in β..x, Real.exp (-(lam * t)) * z t| ≤
      Z * (Real.exp (-(lam * x)) / lam - Real.exp (-(lam * β)) / lam) := by
    rw [intervalIntegral.integral_symm, abs_neg, ← hint, ← intervalIntegral.integral_const_mul]
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hx (Eventually.of_forall fun t _ => ?_)
      ((hcexp.const_mul Z).intervalIntegrable _ _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hZ t) (Real.exp_pos _).le
  have hE : Real.exp (lam * x) * Real.exp (-(lam * x)) = 1 := by rw [← Real.exp_add]; simp
  have hle : Real.exp (lam * x) * Real.exp (-(lam * β)) ≤ 1 := by
    rw [← Real.exp_add]
    exact Real.exp_le_one_iff.2 (by nlinarith)
  have hpos : 0 < Real.exp (lam * x) * Real.exp (-(lam * β)) := by positivity
  rw [fwdSol, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (lam * x) * |yβ * Real.exp (-(lam * β)) +
        ∫ t in β..x, Real.exp (-(lam * t)) * z t|
      ≤ Real.exp (lam * x) * (|yβ| * Real.exp (-(lam * β)) +
          Z * (Real.exp (-(lam * x)) / lam - Real.exp (-(lam * β)) / lam)) := by
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ h1))
          (Real.exp_pos _).le
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    _ = |yβ| * (Real.exp (lam * x) * Real.exp (-(lam * β))) +
          Z / lam * (Real.exp (lam * x) * Real.exp (-(lam * x)) -
            Real.exp (lam * x) * Real.exp (-(lam * β))) := by ring
    _ ≤ |yβ| + Z / lam := by
        rw [hE]
        have h2 : 0 ≤ Z / lam := div_nonneg hZ0 hlam.le
        nlinarith [abs_nonneg yβ]

theorem tendsto_fwdSol (lam β yβ : ℝ) {Z : ℝ} {z : ℕ → ℝ → ℝ} {z' : ℝ → ℝ}
    (hz : ∀ n, Continuous (z n)) (hZ : ∀ n t, |z n t| ≤ Z)
    (hlim : ∀ t, Tendsto (fun n => z n t) atTop (𝓝 (z' t))) (x : ℝ) :
    Tendsto (fun n => fwdSol lam β yβ (z n) x) atTop (𝓝 (fwdSol lam β yβ z' x)) := by
  refine Tendsto.const_mul _ (Tendsto.const_add _ ?_)
  have hcexp : Continuous fun t : ℝ => Real.exp (-(lam * t)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id).neg
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun t => Real.exp (-(lam * t)) * Z)
    (Eventually.of_forall fun n => (continuous_exp_neg_mul (hz n)).aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun t _ => ?_)
    ((hcexp.mul continuous_const).intervalIntegrable _ _)
    (Eventually.of_forall fun t _ => (hlim t).const_mul _)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hZ n t) (Real.exp_pos _).le

/-! ### The second-order problem -/

/-- The auxiliary function `z = y' − λ y = −(1/d) ∫_{−∞}^x e^{−μ(x−t)} f(t) dt`. -/
noncomputable def halfLineAux (d c K : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(backInt (rootNeg d c K) f x / d)

/-- The solution of `d y'' + c y' − K y + f = 0`, `y β = y_β`, bounded on `(−∞, β]`. -/
noncomputable def halfLineSol (d c K β yβ : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fwdSol (rootPos d c K) β yβ (halfLineAux d c K f)

/-- The derivative of `halfLineSol`. -/
noncomputable def halfLineSolDeriv (d c K β yβ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  rootPos d c K * halfLineSol d c K β yβ f x + halfLineAux d c K f x

section

variable {d c K M : ℝ} {f : ℝ → ℝ}

private theorem continuous_halfLineAux (hd : 0 < d) (hK : 0 < K) (hf : Measurable f)
    (hM : ∀ t, |f t| ≤ M) : Continuous (halfLineAux d c K f) :=
  ((continuous_backInt (rootNeg_pos hd hK) hf hM).div_const d).neg

private theorem abs_halfLineAux_le (hd : 0 < d) (hK : 0 < K) (hM : ∀ t, |f t| ≤ M) (x : ℝ) :
    |halfLineAux d c K f x| ≤ M / (d * rootNeg d c K) := by
  rw [halfLineAux, abs_neg, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  refine (abs_backInt_le (rootNeg_pos hd hK) hM x).trans (le_of_eq ?_)
  have := (rootNeg_pos (c := c) hd hK).ne'
  field_simp

theorem halfLineSol_self (d c K β yβ : ℝ) (f : ℝ → ℝ) : halfLineSol d c K β yβ f β = yβ :=
  fwdSol_self _ _ _ _

theorem continuous_halfLineSol (hd : 0 < d) (hK : 0 < K) (hf : Measurable f)
    (hM : ∀ t, |f t| ≤ M) (β yβ : ℝ) : Continuous (halfLineSol d c K β yβ f) :=
  continuous_fwdSol _ _ _ (continuous_halfLineAux hd hK hf hM)

theorem hasDerivAt_halfLineSol (hd : 0 < d) (hK : 0 < K) (hf : Measurable f)
    (hM : ∀ t, |f t| ≤ M) (β yβ x : ℝ) :
    HasDerivAt (halfLineSol d c K β yβ f) (halfLineSolDeriv d c K β yβ f x) x :=
  hasDerivAt_fwdSol _ _ _ (continuous_halfLineAux hd hK hf hM) x

/-- The equation `d y'' + c y' − K y + f = 0`, solved for `y''`. -/
theorem hasDerivAt_halfLineSolDeriv (hd : 0 < d) (hK : 0 < K) (hf : Continuous f)
    (hM : ∀ t, |f t| ≤ M) (β yβ x : ℝ) :
    HasDerivAt (halfLineSolDeriv d c K β yβ f)
      ((K * halfLineSol d c K β yβ f x - c * halfLineSolDeriv d c K β yβ f x - f x) / d) x := by
  have h1 := (hasDerivAt_halfLineSol (c := c) hd hK hf.measurable hM β yβ x).const_mul
    (rootPos d c K)
  have h2 : HasDerivAt (halfLineAux d c K f)
      (-((f x - rootNeg d c K * backInt (rootNeg d c K) f x) / d)) x :=
    ((hasDerivAt_backInt (rootNeg_pos hd hK) hf hM x).div_const d).neg
  have h3 := h1.add h2
  have hfun : halfLineSolDeriv d c K β yβ f = fun x =>
      rootPos d c K * halfLineSol d c K β yβ f x + halfLineAux d c K f x := rfl
  rw [hfun]
  convert h3 using 1
  have e1 := rootPos_sub_rootNeg (c := c) (K := K) hd
  have e2 := rootPos_mul_rootNeg (c := c) hd hK
  simp only [halfLineSolDeriv, halfLineAux]
  field_simp
  generalize rootPos d c K = lam at *
  generalize rootNeg d c K = μ at *
  generalize backInt μ f x = J
  generalize halfLineSol d c K β yβ f x = y
  have e3 : K = d * (lam * μ) := e2.symm
  have e4 : c = -(d * (lam - μ)) := by linarith
  rw [e3, e4]
  ring

theorem abs_halfLineSol_le (hd : 0 < d) (hK : 0 < K) (hM : ∀ t, |f t| ≤ M)
    {β x : ℝ} (yβ : ℝ) (hx : x ≤ β) : |halfLineSol d c K β yβ f x| ≤ |yβ| + M / K := by
  refine (abs_fwdSol_le (rootPos_pos hd hK) (abs_halfLineAux_le hd hK hM) hx).trans
    (le_of_eq ?_)
  have e2 := rootPos_mul_rootNeg (c := c) hd hK
  have h1 := (rootPos_pos (c := c) hd hK).ne'
  have h2 := (rootNeg_pos (c := c) hd hK).ne'
  rw [div_div, mul_assoc, mul_comm (rootNeg d c K), e2]

theorem abs_halfLineSolDeriv_le (hd : 0 < d) (hK : 0 < K)
    (hM : ∀ t, |f t| ≤ M) {β x : ℝ} (yβ : ℝ) (hx : x ≤ β) :
    |halfLineSolDeriv d c K β yβ f x| ≤
      rootPos d c K * (|yβ| + M / K) + M / (d * rootNeg d c K) := by
  rw [halfLineSolDeriv]
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_halfLineAux_le hd hK hM x))
  rw [abs_mul, abs_of_pos (rootPos_pos hd hK)]
  exact mul_le_mul_of_nonneg_left (abs_halfLineSol_le hd hK hM yβ hx) (rootPos_pos hd hK).le

/-- Dominated convergence in the source term. -/
theorem tendsto_halfLineSol (hd : 0 < d) (hK : 0 < K) {g : ℕ → ℝ → ℝ} (hg : ∀ n, Measurable (g n))
    (hM : ∀ n t, |g n t| ≤ M) (hlim : ∀ t, Tendsto (fun n => g n t) atTop (𝓝 (f t)))
    (β yβ x : ℝ) :
    Tendsto (fun n => halfLineSol d c K β yβ (g n) x) atTop (𝓝 (halfLineSol d c K β yβ f x)) :=
  tendsto_fwdSol _ _ _ (fun n => continuous_halfLineAux hd hK (hg n) (hM n))
    (fun n => abs_halfLineAux_le hd hK (hM n))
    (fun t => ((tendsto_backInt (rootNeg_pos hd hK) hg hM hlim t).div_const d).neg) x

end

end ReactionDiffusionLib.Competition.Internal.Wave

end
