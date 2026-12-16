/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Cut-off functions for cylinders `(0, S) × B_R`

Infrastructure for Krylov, GSM 96, Chapter 4, §2 (interior estimates of `L`-caloric functions).

* `cut a b`: a smooth function of one variable, equal to `1` on `(-∞, a]` and to `0` on
  `[b, ∞)`, with values in `[0, 1]` and bounded derivative.
* `radCut r R x = cut (r²) (R²) |x|²`: a smooth function on `ℝ^d` equal to `1` on `B̄_r` and to `0`
  outside `B_R`, with compact support.
* `exists_cylCutoff`: for `T < S` and `r < R`, a smooth `φ(t, x)` with `|φ| ≤ 1` and bounded
  first derivatives, `φ = 1` on `(0, T) × B_r`, `φ(t, x) = 0` for `t ≥ S`, and `φ(t, x) ≠ 0` only
  for `x ∈ B_R`. Note that `φ` is not cut off for small `t`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d : ℕ}

/-! ### One variable -/

/-- `cut a b s = 1` for `s ≤ a` and `= 0` for `s ≥ b` (for `a < b`). -/
noncomputable def cut (a b s : ℝ) : ℝ := Real.smoothTransition ((b - s) / (b - a))

theorem contDiff_cut (a b : ℝ) : ContDiff ℝ ∞ (cut a b) :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp (by fun_prop)

theorem cut_nonneg (a b s : ℝ) : 0 ≤ cut a b s := Real.smoothTransition.nonneg _

theorem cut_le_one (a b s : ℝ) : cut a b s ≤ 1 := Real.smoothTransition.le_one _

theorem cut_eq_one {a b s : ℝ} (hab : a < b) (hs : s ≤ a) : cut a b s = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)

theorem cut_eq_zero {a b s : ℝ} (hab : a < b) (hs : b ≤ s) : cut a b s = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by linarith))

theorem exists_deriv_cut_le {a b : ℝ} (hab : a < b) :
    ∃ C, 0 ≤ C ∧ ∀ s, |deriv (cut a b) s| ≤ C := by
  have hc : Continuous (deriv (cut a b)) := (contDiff_cut a b).continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.continuousOn (s := Icc a b))
  refine ⟨max C 0, le_max_right _ _, fun s => ?_⟩
  by_cases hs : s ∈ Icc a b
  · exact (Real.norm_eq_abs _ ▸ hC s hs).trans (le_max_left _ _)
  · have h0 : deriv (cut a b) s = 0 := by
      rcases not_and_or.1 hs with h | h
      · have : cut a b =ᶠ[𝓝 s] fun _ => 1 := by
          filter_upwards [Iio_mem_nhds (not_le.1 h)] with y hy
          exact cut_eq_one hab (le_of_lt hy)
        rw [this.deriv_eq]; simp
      · have : cut a b =ᶠ[𝓝 s] fun _ => 0 := by
          filter_upwards [Ioi_mem_nhds (not_le.1 h)] with y hy
          exact cut_eq_zero hab (le_of_lt hy)
        rw [this.deriv_eq]; simp
    rw [h0, abs_zero]; exact le_max_right _ _

/-! ### Radial cut-off in `x` -/

theorem norm_le_sqrt_sum_sq (x : Fin d → ℝ) : ‖x‖ ≤ Real.sqrt (∑ i, x i ^ 2) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  have h1 : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
    Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h1

/-- `radCut r R x = cut (r²) (R²) |x|²`. -/
noncomputable def radCut (r R : ℝ) (x : Fin d → ℝ) : ℝ := cut (r ^ 2) (R ^ 2) (∑ i, x i ^ 2)

theorem contDiff_radCut (r R : ℝ) : ContDiff ℝ ∞ (radCut (d := d) r R) :=
  (contDiff_cut _ _).comp (by fun_prop)

theorem radCut_eq_zero {r R : ℝ} (hrR : r ^ 2 < R ^ 2) {x : Fin d → ℝ} (hx : R ^ 2 ≤ ∑ i, x i ^ 2) :
    radCut r R x = 0 :=
  cut_eq_zero hrR hx

theorem radCut_eq_one {r R : ℝ} (hrR : r ^ 2 < R ^ 2) {x : Fin d → ℝ} (hx : ∑ i, x i ^ 2 ≤ r ^ 2) :
    radCut r R x = 1 :=
  cut_eq_one hrR hx

theorem hasCompactSupport_radCut {r R : ℝ} (hrR : r ^ 2 < R ^ 2) (hR : 0 ≤ R) :
    HasCompactSupport (radCut (d := d) r R) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Fin d → ℝ) R) fun x hx => ?_
  apply radCut_eq_zero hrR
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  have h1 : R < Real.sqrt (∑ i, x i ^ 2) := hx.trans_le (norm_le_sqrt_sum_sq x)
  have h2 := (Real.lt_sqrt hR).1 h1
  exact h2.le

theorem exists_fderiv_radCut_le {r R : ℝ} (hrR : r ^ 2 < R ^ 2) (hR : 0 ≤ R) :
    ∃ C, 0 ≤ C ∧ ∀ x : Fin d → ℝ, ‖fderiv ℝ (radCut r R) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((contDiff_radCut (d := d) r R).continuous_fderiv
    (by simp)).bounded_above_of_compact_support
    (HasCompactSupport.fderiv (𝕜 := ℝ) (hasCompactSupport_radCut hrR hR))
  exact ⟨max C 0, le_max_right _ _, fun x => (hC x).trans (le_max_left _ _)⟩

/-! ### Cut-offs for cylinders -/

/-- The conditions on a cut-off `φ` used in the energy estimate in `(0, S) × B_R`, with the bound
`C` of its first derivatives. -/
structure IsCylCutoff (S R C : ℝ) (φ : ℝ × (Fin d → ℝ) → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  abs_le_one : ∀ z, |φ z| ≤ 1
  abs_dT_le : ∀ z, |dd dirT φ z| ≤ C
  abs_dX_le : ∀ z j, |dd (dirX j) φ z| ≤ C
  eq_zero_of_le : ∀ z : ℝ × (Fin d → ℝ), S ≤ z.1 → φ z = 0
  mem_of_ne_zero : ∀ z : ℝ × (Fin d → ℝ), φ z ≠ 0 → z.2 ∈ eBall d R

/-- For `0 < T < S` and `0 < r < R` there is a cut-off for `(0, S) × B_R` equal to `1` on
`(0, T) × B_r`. -/
theorem exists_cylCutoff {T S r R : ℝ} (hTS : T < S) (hr : 0 < r) (hrR : r < R) :
    ∃ φ : ℝ × (Fin d → ℝ) → ℝ, ∃ C, 0 ≤ C ∧ IsCylCutoff S R C φ ∧
      ∀ z ∈ cyl d T r, φ z = 1 := by
  set R' := (r + R) / 2
  have hrR' : r ^ 2 < R' ^ 2 := by
    apply pow_lt_pow_left₀ (by simp only [R']; linarith) hr.le (by norm_num)
  have hR'R : R' < R := by simp only [R']; linarith
  have hR' : 0 ≤ R' := by simp only [R']; linarith
  obtain ⟨C1, hC1, hC1b⟩ := exists_deriv_cut_le hTS
  obtain ⟨C2, hC2, hC2b⟩ := exists_fderiv_radCut_le (d := d) hrR' hR'
  set φ : ℝ × (Fin d → ℝ) → ℝ := fun z => cut T S z.1 * radCut r R' z.2 with hφ
  have hs : ContDiff ℝ ∞ φ :=
    ((contDiff_cut T S).comp contDiff_fst).mul ((contDiff_radCut r R').comp contDiff_snd)
  have hdiff := differentiable_of_smooth hs
  have hcutd : Differentiable ℝ (cut T S) := (contDiff_cut T S).differentiable (by simp)
  have hradd : Differentiable ℝ (radCut (d := d) r R') :=
    (contDiff_radCut r R').differentiable (by simp)
  have hdT : ∀ z, dd dirT φ z = deriv (cut T S) z.1 * radCut r R' z.2 := by
    intro z
    have h1 := hasDerivAt_dd hdiff z dirT 0
    simp only [zero_smul, add_zero] at h1
    have h2 : HasDerivAt (fun s : ℝ => φ (z + s • dirT))
        (deriv (cut T S) z.1 * radCut r R' z.2) 0 := by
      have h3 : HasDerivAt (fun s : ℝ => cut T S (z.1 + s)) (deriv (cut T S) z.1) 0 := by
        have := HasDerivAt.comp_const_add z.1 0 (by rw [add_zero]; exact (hcutd z.1).hasDerivAt)
        simpa using this
      simpa [hφ, dirT] using h3.mul_const (radCut r R' z.2)
    exact h1.unique h2
  have hdX : ∀ z j, dd (dirX j) φ z =
      cut T S z.1 * fderiv ℝ (radCut r R') z.2 (Pi.single j 1) := by
    intro z j
    have h1 := hasDerivAt_dd hdiff z (dirX j) 0
    simp only [zero_smul, add_zero] at h1
    have h2 : HasDerivAt (fun s : ℝ => φ (z + s • dirX j))
        (cut T S z.1 * fderiv ℝ (radCut r R') z.2 (Pi.single j 1)) 0 := by
      have h3 : HasDerivAt (fun s : ℝ => z.2 + s • (Pi.single j 1 : Fin d → ℝ))
          (Pi.single j 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j 1 : Fin d → ℝ)).const_add z.2
      have h4 := (hradd _).hasFDerivAt.comp_hasDerivAt 0 h3
      simp only [zero_smul, add_zero] at h4
      simpa [hφ, dirX] using h4.const_mul (cut T S z.1)
    exact h1.unique h2
  refine ⟨φ, max (C1 * 1) (1 * C2), le_max_of_le_right (by positivity), ⟨hs, ?_, ?_, ?_, ?_, ?_⟩,
    ?_⟩
  · intro z
    rw [abs_le]
    have h1 := cut_nonneg T S z.1
    have h2 := cut_le_one T S z.1
    have h3 := cut_nonneg (r ^ 2) (R' ^ 2) (∑ i, z.2 i ^ 2)
    have h4 := cut_le_one (r ^ 2) (R' ^ 2) (∑ i, z.2 i ^ 2)
    simp only [hφ, radCut]
    constructor <;> nlinarith
  · intro z
    rw [hdT, abs_mul]
    refine le_max_of_le_left (mul_le_mul (hC1b _) ?_ (abs_nonneg _) hC1)
    simp only [radCut]
    rw [abs_of_nonneg (cut_nonneg _ _ _)]; exact cut_le_one _ _ _
  · intro z j
    rw [hdX, abs_mul]
    refine le_max_of_le_right (mul_le_mul ?_ ?_ (abs_nonneg _) zero_le_one)
    · rw [abs_of_nonneg (cut_nonneg _ _ _)]; exact cut_le_one _ _ _
    · rw [← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [Pi.norm_single, norm_one, mul_one]
      exact hC2b _
  · intro z hz
    simp [hφ, cut_eq_zero hTS hz]
  · intro z hz
    rw [mem_eBall_iff (hr.le.trans hrR.le)]
    by_contra h
    apply hz
    have : R' ^ 2 ≤ ∑ i, z.2 i ^ 2 := by
      have : R' ^ 2 < R ^ 2 := pow_lt_pow_left₀ hR'R hR' (by norm_num)
      linarith [not_lt.1 h]
    simp [hφ, radCut_eq_zero hrR' this]
  · intro z hz
    obtain ⟨⟨_, hzT⟩, hzx⟩ := hz
    rw [mem_eBall_iff hr.le] at hzx
    simp [hφ, cut_eq_one hTS hzT.le, radCut_eq_one hrR' hzx.le]

end ReactionDiffusionLib.Krylov

end
