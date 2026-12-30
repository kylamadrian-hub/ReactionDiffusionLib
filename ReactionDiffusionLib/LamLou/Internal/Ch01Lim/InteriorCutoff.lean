/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Radial cut-offs with explicit derivative bounds, and an iteration lemma

Tools for interior parabolic estimates by cut-offs:

* `radCutoff y₀ ρ R`: a smooth function on a real inner product space, equal to `1` near the
  open ball `B_ρ(y₀)` and to `0` near `{‖y − y₀‖ ≥ R}`, with
  `‖Dκ‖ ≤ C/(R − ρ)` and `‖D²κ‖ ≤ C/(R − ρ)²` for a universal constant `C`
  (`exists_radCutoff_bound`);
* `le_of_iter`: if `f(ρ) ≤ f(R)/2 + A/(R − ρ) + B` for all `r₀ ≤ ρ < R ≤ R₀` and `f` is bounded
  on `[r₀, R₀]`, then `f(r₀) ≤ 12A/(R₀ − r₀) + 2B` (an iteration lemma of the type used to
  absorb lower-order terms in interior estimates, cf. Giaquinta, *Multiple integrals in the
  calculus of variations and nonlinear elliptic systems*, Ch. V, Lemma 3.1).

## References

* M. Giaquinta, *Multiple integrals in the calculus of variations and nonlinear elliptic
  systems*, Annals of Mathematics Studies 105, Princeton University Press, 1983, Ch. V,
  Lemma 3.1.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Lim

open Filter Set Topology Metric
open scoped ContDiff

section Transition

theorem smoothTransition_eventuallyEq_const {x : ℝ} (hx : x ∉ Icc (0 : ℝ) 1) :
    ∃ c : ℝ, Real.smoothTransition =ᶠ[𝓝 x] fun _ => c := by
  rcases not_and_or.1 hx with h | h
  · refine ⟨0, ?_⟩
    filter_upwards [Iio_mem_nhds (not_le.1 h)] with y hy
    exact Real.smoothTransition.zero_of_nonpos hy.le
  · refine ⟨1, ?_⟩
    filter_upwards [Ioi_mem_nhds (not_le.1 h)] with y hy
    exact Real.smoothTransition.one_of_one_le hy.le

theorem deriv_smoothTransition_eq_zero {x : ℝ} (hx : x ∉ Icc (0 : ℝ) 1) :
    deriv Real.smoothTransition x = 0 := by
  obtain ⟨c, hc⟩ := smoothTransition_eventuallyEq_const hx
  rw [hc.deriv_eq, deriv_const]

theorem deriv_deriv_smoothTransition_eq_zero {x : ℝ} (hx : x ∉ Icc (0 : ℝ) 1) :
    deriv (deriv Real.smoothTransition) x = 0 := by
  obtain ⟨c, hc⟩ := smoothTransition_eventuallyEq_const hx
  have h1 : deriv Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [hc.deriv] with y hy
    rw [hy, deriv_const]
  rw [h1.deriv_eq, deriv_const]

theorem exists_bound_of_eq_zero_off {g : ℝ → ℝ} (hg : Continuous g)
    (h0 : ∀ x, x ∉ Icc (0 : ℝ) 1 → g x = 0) : ∃ H, 0 ≤ H ∧ ∀ x, |g x| ≤ H := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuousOn (s := Icc (0 : ℝ) 1))
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (Real.norm_eq_abs _ ▸ hC x hx).trans (le_max_left _ _)
  · rw [h0 x hx, abs_zero]
    exact le_max_right _ _

/-- The first two derivatives of the smooth transition are bounded. -/
theorem exists_deriv_smoothTransition_le : ∃ H, 0 ≤ H ∧ ∀ x,
    |deriv Real.smoothTransition x| ≤ H ∧ |deriv (deriv Real.smoothTransition) x| ≤ H := by
  have hc : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have h1 : Continuous (deriv Real.smoothTransition) := (hc.iterate_deriv 1).continuous
  have h2 : Continuous (deriv (deriv Real.smoothTransition)) := (hc.iterate_deriv 2).continuous
  obtain ⟨H1, hH1, hb1⟩ := exists_bound_of_eq_zero_off h1 fun x hx =>
    deriv_smoothTransition_eq_zero hx
  obtain ⟨H2, hH2, hb2⟩ := exists_bound_of_eq_zero_off h2 fun x hx =>
    deriv_deriv_smoothTransition_eq_zero hx
  exact ⟨max H1 H2, le_max_of_le_left hH1, fun x =>
    ⟨(hb1 x).trans (le_max_left _ _), (hb2 x).trans (le_max_right _ _)⟩⟩

end Transition

section Radial

variable {F : Type*} [NormedAddCommGroup F]

/-- The argument of the smooth transition in `radCutoff`. -/
@[expose] noncomputable def radArg (y₀ : F) (ρ R : ℝ) (y : F) : ℝ :=
  (((ρ + R) / 2) ^ 2 - ρ ^ 2)⁻¹ * (((ρ + R) / 2) ^ 2 - ‖y - y₀‖ ^ 2)

/-- A radial cut-off: `1` near `B_ρ(y₀)`, `0` near `{‖y − y₀‖ ≥ R}` (for `0 ≤ ρ < R`). -/
@[expose] noncomputable def radCutoff (y₀ : F) (ρ R : ℝ) (y : F) : ℝ :=
  Real.smoothTransition (radArg y₀ ρ R y)

variable {y₀ : F} {ρ R : ℝ}

theorem contDiff_radCutoff [InnerProductSpace ℝ F] {n : ℕ∞} :
    ContDiff ℝ n (radCutoff y₀ ρ R) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul
    (contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)))

theorem radCutoff_nonneg (y : F) : 0 ≤ radCutoff y₀ ρ R y := Real.smoothTransition.nonneg _

theorem radCutoff_le_one (y : F) : radCutoff y₀ ρ R y ≤ 1 := Real.smoothTransition.le_one _

theorem radArg_den_pos (hρ : 0 ≤ ρ) (hρR : ρ < R) : 0 < ((ρ + R) / 2) ^ 2 - ρ ^ 2 := by
  nlinarith

theorem radCutoff_eventuallyEq_one (hρ : 0 ≤ ρ) (hρR : ρ < R) {y : F} (hy : y ∈ ball y₀ ρ) :
    radCutoff y₀ ρ R =ᶠ[𝓝 y] fun _ => 1 := by
  have hD := radArg_den_pos hρ hρR
  filter_upwards [isOpen_ball.mem_nhds hy] with z hz
  refine Real.smoothTransition.one_of_one_le ?_
  rw [mem_ball, dist_eq_norm] at hz
  have h2 : ‖z - y₀‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz.le 2
  rw [radArg, ← div_eq_inv_mul, le_div_iff₀ hD]
  linarith

theorem radCutoff_eventuallyEq_zero (hρ : 0 ≤ ρ) (hρR : ρ < R) {y : F}
    (hy : R ≤ ‖y - y₀‖) : radCutoff y₀ ρ R =ᶠ[𝓝 y] fun _ => 0 := by
  have hD := radArg_den_pos hρ hρR
  have hO : IsOpen {z : F | (ρ + R) / 2 < ‖z - y₀‖} :=
    isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
  filter_upwards [hO.mem_nhds (show (ρ + R) / 2 < ‖y - y₀‖ by linarith)] with z hz
  refine Real.smoothTransition.zero_of_nonpos ?_
  have hz' : (ρ + R) / 2 < ‖z - y₀‖ := hz
  have h2 : ((ρ + R) / 2) ^ 2 ≤ ‖z - y₀‖ ^ 2 :=
    pow_le_pow_left₀ (by linarith) hz'.le 2
  rw [radArg]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hD.le) (by linarith)

theorem tsupport_radCutoff_subset (hρ : 0 ≤ ρ) (hρR : ρ < R) :
    tsupport (radCutoff y₀ ρ R) ⊆ ball y₀ R := by
  intro y hy
  by_contra h
  rw [mem_ball, dist_eq_norm, not_lt] at h
  exact (notMem_tsupport_iff_eventuallyEq.2 (radCutoff_eventuallyEq_zero hρ hρR h)) hy

theorem hasFDerivAt_radArg [InnerProductSpace ℝ F] (y₀ : F) (ρ R : ℝ) (y : F) :
    HasFDerivAt (radArg y₀ ρ R)
      ((((ρ + R) / 2) ^ 2 - ρ ^ 2)⁻¹ • -((2 : ℝ) • innerSL ℝ (y - y₀))) y := by
  have h1 : HasFDerivAt (fun z : F => ‖z - y₀‖ ^ 2) ((2 : ℝ) • innerSL ℝ (y - y₀)) y := by
    have h0 := ((hasFDerivAt_id y).sub_const y₀).norm_sq
    convert h0 using 1
    · rfl
    · rw [ContinuousLinearMap.comp_id, id, ofNat_smul_eq_nsmul]
  exact (h1.const_sub _).const_mul _

theorem hasFDerivAt_innerSL_sub [InnerProductSpace ℝ F] (y₀ y : F) :
    HasFDerivAt (fun z : F => innerSL ℝ (z - y₀))
      ((innerSL ℝ (E := F)).comp (ContinuousLinearMap.id ℝ F)) y :=
  (innerSL ℝ (E := F)).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const y₀)

/-- **Derivative bounds** of the radial cut-off, uniform in `y₀`, `ρ`, `R`. -/
theorem exists_radCutoff_bound [InnerProductSpace ℝ F] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y₀ : F) (ρ R : ℝ), 0 ≤ ρ → ρ < R →
    ∀ y : F, ‖fderiv ℝ (radCutoff y₀ ρ R) y‖ ≤ C / (R - ρ) ∧
      ‖fderiv ℝ (fderiv ℝ (radCutoff y₀ ρ R)) y‖ ≤ C / (R - ρ) ^ 2 := by
  obtain ⟨H, hH, hHb⟩ := exists_deriv_smoothTransition_le
  refine ⟨24 * H, by positivity, fun y₀ ρ R hρ hρR y => ?_⟩
  set D := ((ρ + R) / 2) ^ 2 - ρ ^ 2 with hDdef
  have hD : 0 < D := radArg_den_pos hρ hρR
  set δ := R - ρ with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set L : F → F →L[ℝ] ℝ := fun z => D⁻¹ • -((2 : ℝ) • innerSL ℝ (z - y₀)) with hL
  have hst : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hd1 : ∀ x, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x :=
    fun x => (hst.differentiable (by simp) x).hasDerivAt
  have hd2 : ∀ x, HasDerivAt (deriv Real.smoothTransition)
      (deriv (deriv Real.smoothTransition) x) x := fun x =>
    (((hst.iterate_deriv 1).differentiable (by simp)) x).hasDerivAt
  -- first derivative
  have hF1 : ∀ z, HasFDerivAt (radCutoff y₀ ρ R)
      (deriv Real.smoothTransition (radArg y₀ ρ R z) • L z) z := fun z =>
    (hd1 _).comp_hasFDerivAt z (hasFDerivAt_radArg y₀ ρ R z)
  have hf1 : fderiv ℝ (radCutoff y₀ ρ R) =
      fun z => deriv Real.smoothTransition (radArg y₀ ρ R z) • L z :=
    funext fun z => (hF1 z).fderiv
  -- second derivative
  set L' : F →L[ℝ] F →L[ℝ] ℝ :=
    D⁻¹ • -((2 : ℝ) • ((innerSL ℝ (E := F)).comp (ContinuousLinearMap.id ℝ F))) with hL'def
  have hL' : HasFDerivAt L L' y :=
    (((hasFDerivAt_innerSL_sub y₀ y).const_smul (2 : ℝ)).neg).const_smul D⁻¹
  have hc : HasFDerivAt (fun z => deriv Real.smoothTransition (radArg y₀ ρ R z))
      (deriv (deriv Real.smoothTransition) (radArg y₀ ρ R y) • L y) y :=
    (hd2 _).comp_hasFDerivAt y (hasFDerivAt_radArg y₀ ρ R y)
  have hF2 := hc.fun_smul hL'
  rw [hf1, hF2.fderiv]
  beta_reduce
  -- norms
  have hLnorm : ‖L y‖ = 2 * D⁻¹ * ‖y - y₀‖ := by
    simp only [hL, norm_smul, norm_neg, innerSL_apply_norm, Real.norm_eq_abs, abs_inv,
      abs_of_pos hD, abs_two]
    ring
  have hL'norm : ‖L'‖ ≤ 2 * D⁻¹ := by
    have hD' : 0 ≤ D⁻¹ := inv_nonneg.2 hD.le
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have e : L' v = D⁻¹ • -((2 : ℝ) • innerSL ℝ v) := rfl
    rw [e, norm_smul, norm_neg, norm_smul, innerSL_apply_norm, Real.norm_two,
      Real.norm_of_nonneg hD']
    exact le_of_eq (by ring)
  have hDeq : D = δ / 2 * ((ρ + R) / 2 + ρ) := by rw [hDdef, hδ]; ring
  have hDi : 2 * D⁻¹ ≤ 8 / δ ^ 2 := by
    rw [show 2 * D⁻¹ = 2 / D by ring, div_le_div_iff₀ hD (by positivity), hDeq]
    nlinarith
  obtain ⟨h1, h2⟩ := hHb (radArg y₀ ρ R y)
  have hn0 : 0 ≤ ‖L y‖ := norm_nonneg _
  -- where the derivatives of the transition do not vanish, `‖L y‖ ≤ 4/δ`
  have hcase : ‖L y‖ ≤ 4 / δ ∨ (deriv Real.smoothTransition (radArg y₀ ρ R y) = 0 ∧
      deriv (deriv Real.smoothTransition) (radArg y₀ ρ R y) = 0) := by
    by_cases hy : ‖y - y₀‖ ≤ (ρ + R) / 2
    · left
      rw [hLnorm, show 2 * D⁻¹ * ‖y - y₀‖ = 2 * ‖y - y₀‖ / D by ring,
        div_le_div_iff₀ hD hδ0, hDeq]
      nlinarith [mul_le_mul_of_nonneg_right hy hδ0.le]
    · right
      have hneg : radArg y₀ ρ R y ∉ Icc (0 : ℝ) 1 := by
        intro hm
        have h2 : ((ρ + R) / 2) ^ 2 < ‖y - y₀‖ ^ 2 :=
          pow_lt_pow_left₀ (not_le.1 hy) (by linarith) (by norm_num)
        have : radArg y₀ ρ R y < 0 :=
          mul_neg_of_pos_of_neg (inv_pos.2 hD) (by linarith)
        linarith [hm.1]
      exact ⟨deriv_smoothTransition_eq_zero hneg, deriv_deriv_smoothTransition_eq_zero hneg⟩
  have k1 : |deriv Real.smoothTransition (radArg y₀ ρ R y)| * ‖L y‖ ≤ H * (4 / δ) := by
    rcases hcase with hc | ⟨hc, -⟩
    · exact mul_le_mul h1 hc hn0 hH
    · rw [hc, abs_zero, zero_mul]; positivity
  have k2 : |deriv (deriv Real.smoothTransition) (radArg y₀ ρ R y)| * ‖L y‖ * ‖L y‖ ≤
      H * (4 / δ) * (4 / δ) := by
    rcases hcase with hc | ⟨-, hc⟩
    · exact mul_le_mul (mul_le_mul h2 hc hn0 hH) hc hn0 (by positivity)
    · rw [hc, abs_zero, zero_mul, zero_mul]; positivity
  have k3 : |deriv Real.smoothTransition (radArg y₀ ρ R y)| * ‖L'‖ ≤ H * (8 / δ ^ 2) :=
    mul_le_mul h1 (hL'norm.trans hDi) (norm_nonneg L') hH
  constructor
  · calc ‖deriv Real.smoothTransition (radArg y₀ ρ R y) • L y‖
        ≤ |deriv Real.smoothTransition (radArg y₀ ρ R y)| * ‖L y‖ := by
          rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.opNorm_smul_le _ _
      _ ≤ H * (4 / δ) := k1
      _ ≤ 24 * H / δ := by
          rw [mul_div_assoc', div_le_div_iff_of_pos_right hδ0]; nlinarith
  · set A : F →L[ℝ] F →L[ℝ] ℝ := deriv Real.smoothTransition (radArg y₀ ρ R y) • L' with hAdef
    set B : F →L[ℝ] F →L[ℝ] ℝ :=
      (deriv (deriv Real.smoothTransition) (radArg y₀ ρ R y) • L y).smulRight (L y) with hBdef
    have hA : ‖A‖ ≤ |deriv Real.smoothTransition (radArg y₀ ρ R y)| * ‖L'‖ := by
      rw [hAdef, ← Real.norm_eq_abs]; exact ContinuousLinearMap.opNorm_smul_le _ _
    have hB : ‖B‖ ≤ |deriv (deriv Real.smoothTransition) (radArg y₀ ρ R y)| * ‖L y‖ *
        ‖L y‖ := by
      rw [hBdef, ContinuousLinearMap.norm_smulRight_apply]
      gcongr
      rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.opNorm_smul_le _ _
    have e3 : H * (8 / δ ^ 2) + H * (4 / δ) * (4 / δ) = 24 * H / δ ^ 2 := by
      field_simp; ring
    exact (norm_add_le A B).trans (by linarith [hA, hB])

end Radial

section Iteration

/-- **Iteration lemma.** If `f(ρ) ≤ f(R)/2 + A/(R − ρ) + B` whenever `r₀ ≤ ρ < R ≤ R₀`, and
`f ≤ F` on `[r₀, R₀]`, then `f(r₀) ≤ 12A/(R₀ − r₀) + 2B`. -/
theorem le_of_iter {f : ℝ → ℝ} {r₀ R₀ A B F : ℝ} (hr : r₀ < R₀) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfF : ∀ r ∈ Icc r₀ R₀, f r ≤ F)
    (hstep : ∀ ρ R, r₀ ≤ ρ → ρ < R → R ≤ R₀ → f ρ ≤ f R / 2 + A / (R - ρ) + B) :
    f r₀ ≤ 12 * A / (R₀ - r₀) + 2 * B := by
  set L := R₀ - r₀ with hL
  have hL0 : 0 < L := by rw [hL]; linarith
  set ρk : ℕ → ℝ := fun k => R₀ - (3 / 4 : ℝ) ^ k * L with hρk
  have hc0 : ∀ k : ℕ, 0 < (3 / 4 : ℝ) ^ k := fun k => by positivity
  have hc1 : ∀ k : ℕ, (3 / 4 : ℝ) ^ k ≤ 1 := fun k => pow_le_one₀ (by norm_num) (by norm_num)
  have hmem : ∀ k, ρk k ∈ Icc r₀ R₀ := fun k => by
    simp only [hρk, mem_Icc]
    constructor
    · nlinarith [hc1 k]
    · nlinarith [hc0 k]
  have hclaim : ∀ k : ℕ, f r₀ ≤ (1 / 2 : ℝ) ^ k * f (ρk k) +
      12 * A / L * (1 - (2 / 3 : ℝ) ^ k) + 2 * B * (1 - (1 / 2 : ℝ) ^ k) := by
    intro k
    induction k with
    | zero => simp [hρk, hL]
    | succ k ih =>
      have hstepk := hstep (ρk k) (ρk (k + 1)) (hmem k).1
        (by simp only [hρk, pow_succ]; nlinarith [hc0 k]) (hmem (k + 1)).2
      have hdiff : ρk (k + 1) - ρk k = (3 / 4 : ℝ) ^ k * L / 4 := by
        simp only [hρk, pow_succ]; ring
      rw [hdiff] at hstepk
      have ha : (1 / 2 : ℝ) ^ k = (2 / 3 : ℝ) ^ k * (3 / 4 : ℝ) ^ k := by
        rw [← mul_pow]; norm_num
      have hq0 : 0 ≤ (2 / 3 : ℝ) ^ k := by positivity
      have key : (1 / 2 : ℝ) ^ k * (A / ((3 / 4 : ℝ) ^ k * L / 4)) =
          4 * A / L * (2 / 3 : ℝ) ^ k := by
        rw [ha]
        field_simp
      have h1 : (1 / 2 : ℝ) ^ k * f (ρk k) ≤ (1 / 2 : ℝ) ^ k *
          (f (ρk (k + 1)) / 2 + A / ((3 / 4 : ℝ) ^ k * L / 4) + B) :=
        mul_le_mul_of_nonneg_left hstepk (by positivity)
      rw [mul_add, mul_add, key] at h1
      calc f r₀ ≤ _ := ih
        _ ≤ _ := by
          rw [pow_succ, pow_succ]
          linear_combination h1
  have hlim : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k * F + (12 * A / L + 2 * B)) atTop
      (𝓝 (0 * F + (12 * A / L + 2 * B))) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const F).add_const _
  rw [zero_mul, zero_add] at hlim
  refine ge_of_tendsto' hlim fun k => ?_
  have hA' : 0 ≤ 12 * A / L := by positivity
  have h1 := hclaim k
  have h2 : (1 / 2 : ℝ) ^ k * f (ρk k) ≤ (1 / 2 : ℝ) ^ k * F :=
    mul_le_mul_of_nonneg_left (hfF _ (hmem k)) (by positivity)
  have h5 : 0 ≤ 12 * A / L * (2 / 3 : ℝ) ^ k := by positivity
  have h6 : 0 ≤ 2 * B * (1 / 2 : ℝ) ^ k := by positivity
  linear_combination h1 + h2 + h5 + h6

end Iteration

end ReactionDiffusionLib.LamLou.Internal.Ch01Lim

end
