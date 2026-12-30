/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.GirardinLam.Internal.ParamCompactness
public import ReactionDiffusionLib.Competition.Internal.Wave.MonotoneProfileWave
import ReactionDiffusionLib.Papers.GirardinLam.Internal.WaveFacts
import ReactionDiffusionLib.Competition.Internal.Wave.NonnegWave
import ReactionDiffusionLib.Competition.Internal.Wave.DerivBounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Lower semicontinuity of the minimal wave speed in the parameters

If every nonnegative traveling wave of the Lotka–Volterra system
with parameters `(d, r, a, b)` has speed `> c`, the same holds, for speeds `≤ c`, for all
parameters `(r', a', b')` close to `(r, a, b)`. Stated for every `b > 0` (`v⋆` is continuous in
the parameters).

Proof by compactness: otherwise there are nonnegative waves (strictly monotone by the
minimal-speed theorem) for parameters converging to `(r, a, b)` with speeds `cₙ ≤ c`,
`cₙ ≥ 2√(1 − aₙ)`; normalised by `Vₙ(0) = (1 + v⋆ₙ)/2`, a subsequence converges
(`exists_lvLimit_params`) to a monotone profile of `(r, a, b)` with `V(0) = (1 + v⋆)/2`, which is
a nonnegative wave of speed `lim cₙ ≤ c` (`IsLVMonotoneProfile.isLVTravelingWave`).

## Main statements

* `lvUStar_eq_min`, `lvVStar_eq_min`, `tendsto_lvUStar`, `tendsto_lvVStar`
* `isLVTravelingWave_comp_add_const`, `abs_deriv_lvWave_le`
* `not_nn_of_params_near`
-/

public section

namespace GirardinLam.Internal

open Set Filter Topology ReactionDiffusionLib ReactionDiffusionLib.Competition.Internal.Wave

/-- `u⋆ = (1 − a)/(1 − a·min(b, 1))` for `a < 1`. -/
theorem lvUStar_eq_min {a b : ℝ} (ha₁ : a < 1) :
    lvUStar a b = (1 - a) / (1 - a * min b 1) := by
  unfold lvUStar
  split_ifs with hb
  · rw [min_eq_right hb, mul_one, div_self (by linarith)]
  · rw [min_eq_left (not_le.1 hb).le]

/-- `v⋆ = (1 − min(b, 1))/(1 − a·min(b, 1))`. -/
theorem lvVStar_eq_min {a b : ℝ} :
    lvVStar a b = (1 - min b 1) / (1 - a * min b 1) := by
  unfold lvVStar
  split_ifs with hb
  · rw [min_eq_right hb, sub_self, zero_div]
  · rw [min_eq_left (not_le.1 hb).le]

theorem tendsto_lvStar {a b : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) {as bs : ℕ → ℝ}
    (has : Tendsto as atTop (𝓝 a)) (hbs : Tendsto bs atTop (𝓝 b))
    (has1 : ∀ n, as n < 1) :
    Tendsto (fun n => lvUStar (as n) (bs n)) atTop (𝓝 (lvUStar a b)) ∧
      Tendsto (fun n => lvVStar (as n) (bs n)) atTop (𝓝 (lvVStar a b)) := by
  have hmin : Tendsto (fun n => min (bs n) 1) atTop (𝓝 (min b 1)) :=
    hbs.min tendsto_const_nhds
  have hden : Tendsto (fun n => 1 - as n * min (bs n) 1) atTop (𝓝 (1 - a * min b 1)) :=
    tendsto_const_nhds.sub (has.mul hmin)
  have hden0 : 1 - a * min b 1 ≠ 0 := by
    have : a * min b 1 ≤ a := by
      have := min_le_right b 1
      nlinarith
    linarith
  constructor
  · simp only [lvUStar_eq_min ha₁, lvUStar_eq_min (has1 _)]
    exact (tendsto_const_nhds.sub has).div hden hden0
  · simp only [lvVStar_eq_min]
    exact (tendsto_const_nhds.sub hmin).div hden hden0

variable {d r a b c : ℝ}

/-- Waves are invariant under translation. -/
theorem isLVTravelingWave_comp_add_const {U V : ℝ → ℝ} (h : IsLVTravelingWave d r a b c U V)
    (τ : ℝ) : IsLVTravelingWave d r a b c (fun x => U (x + τ)) fun x => V (x + τ) := by
  obtain ⟨hU2, hV2, hUeq, hVeq, h1, h2, h3, h4⟩ := h
  have e1 : deriv (fun x => U (x + τ)) = fun x => deriv U (x + τ) :=
    funext fun x => deriv_comp_add_const U τ x
  have e2 : deriv (fun x => deriv U (x + τ)) = fun x => deriv (deriv U) (x + τ) :=
    funext fun x => deriv_comp_add_const (deriv U) τ x
  have e3 : deriv (fun x => V (x + τ)) = fun x => deriv V (x + τ) :=
    funext fun x => deriv_comp_add_const V τ x
  have e4 : deriv (fun x => deriv V (x + τ)) = fun x => deriv (deriv V) (x + τ) :=
    funext fun x => deriv_comp_add_const (deriv V) τ x
  have hτb : Tendsto (fun x : ℝ => x + τ) atBot atBot := tendsto_atBot_add_const_right _ τ
    tendsto_id
  have hτt : Tendsto (fun x : ℝ => x + τ) atTop atTop := tendsto_atTop_add_const_right _ τ
    tendsto_id
  refine ⟨hU2.comp (contDiff_id.add contDiff_const), hV2.comp (contDiff_id.add contDiff_const),
    fun x => ?_, fun x => ?_, h1.comp hτb, h2.comp hτb, h3.comp hτt, h4.comp hτt⟩
  · rw [e1, e2]; exact hUeq (x + τ)
  · rw [e3, e4]; exact hVeq (x + τ)

/-- **Uniform derivative bounds for waves** with values in `[0, 1]²`, speed `c ≥ c₁ > 0`, and
`r(1 + b) ≤ R`. -/
theorem abs_deriv_lvWave_le (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b)
    {c₁ R : ℝ} (hc₁ : 0 < c₁) (hc : c₁ ≤ c) (hR : r * (1 + b) ≤ R) {U V : ℝ → ℝ}
    (hw : IsLVTravelingWave d r a b c U V) (hU : ∀ x, 0 ≤ U x ∧ U x ≤ 1)
    (hV : ∀ x, 0 ≤ V x ∧ V x ≤ 1) (x : ℝ) :
    |deriv U x| ≤ 2 + 1 / c₁ + R / c₁ + 2 * R / d ∧
      |deriv (deriv U) x| ≤ 2 + 1 / c₁ + R / c₁ + 2 * R / d ∧
      |deriv V x| ≤ 2 + 1 / c₁ + R / c₁ + 2 * R / d ∧
      |deriv (deriv V) x| ≤ 2 + 1 / c₁ + R / c₁ + 2 * R / d := by
  obtain ⟨hU2, hV2, hUeq, hVeq, -⟩ := hw
  have hc0 : 0 < c := hc₁.trans_le hc
  have hU1 : Differentiable ℝ U := hU2.differentiable (by norm_num)
  have hU1' : Differentiable ℝ (deriv U) := hU2.differentiable_deriv_two
  have hV1 : Differentiable ℝ V := hV2.differentiable (by norm_num)
  have hV1' : Differentiable ℝ (deriv V) := hV2.differentiable_deriv_two
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hk₁ : ∀ y, |U y * (1 - U y - a * V y)| ≤ 1 := by
    intro y
    obtain ⟨u0, u1⟩ := hU y
    obtain ⟨v0, v1⟩ := hV y
    have hav1 : a * V y ≤ 1 := by nlinarith
    have h1 : |1 - U y - a * V y| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith
    rw [abs_mul, abs_of_nonneg u0]
    exact (mul_le_mul u1 h1 (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hk₂ : ∀ y, |r * V y * (1 - V y - b * U y)| ≤ R := by
    intro y
    obtain ⟨u0, u1⟩ := hU y
    obtain ⟨v0, v1⟩ := hV y
    have h1 : |1 - V y - b * U y| ≤ 1 + b := by
      rw [abs_le]; constructor <;> nlinarith
    rw [abs_mul, abs_mul, abs_of_pos hr, abs_of_nonneg v0, mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hr.le) hR
    calc V y * |1 - V y - b * U y| ≤ 1 * (1 + b) := mul_le_mul v1 h1 (abs_nonneg _) zero_le_one
      _ = 1 + b := one_mul _
  have hU' : |deriv U x| ≤ 1 / c := by
    refine abs_le_div_of_bounded_Iic (y2 := deriv (deriv U)) (M := 1) (β := x) hc0
      (fun y _ => (hU1 y).hasDerivAt) (fun y _ => (hU1' y).hasDerivAt) (fun y _ => ?_)
      (fun y _ => ?_) x le_rfl
    · rw [show deriv (deriv U) y + c * deriv U y = -(U y * (1 - U y - a * V y)) by
        linarith [hUeq y], abs_neg]
      exact hk₁ y
    · rw [abs_of_nonneg (hU y).1]
      exact (hU y).2
  have hV' : |deriv V x| ≤ R / c := by
    have h := abs_le_div_of_bounded_Iic (y := V) (y1 := deriv V) (y2 := deriv (deriv V))
      (M := 1) (F := R / d) (β := x) (div_pos hc0 hd) (fun y _ => (hV1 y).hasDerivAt)
      (fun y _ => (hV1' y).hasDerivAt) (fun y _ => ?_) (fun y _ => ?_) x le_rfl
    · rwa [show R / d / (c / d) = R / c by field_simp] at h
    · have e : deriv (deriv V) y + c / d * deriv V y =
          -(r * V y * (1 - V y - b * U y)) / d := by
        field_simp
        linear_combination hVeq y
      rw [e, abs_div, abs_neg, abs_of_pos hd]
      exact div_le_div_of_nonneg_right (hk₂ y) hd.le
    · rw [abs_of_nonneg (hV y).1]
      exact (hV y).2
  have e1 : 1 / c ≤ 1 / c₁ := one_div_le_one_div_of_le hc₁ hc
  have e2 : R / c ≤ R / c₁ := div_le_div_of_nonneg_left hR0.le hc₁ hc
  have e3 : 0 ≤ 1 / c₁ := by positivity
  have e4 : 0 ≤ R / c₁ := by positivity
  have e5 : 0 ≤ 2 * R / d := by positivity
  have hU'' : |deriv (deriv U) x| ≤ 2 := by
    rw [show deriv (deriv U) x = -(c * deriv U x) - U x * (1 - U x - a * V x) by
      linarith [hUeq x]]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_pos hc0]
    have h1 : c * |deriv U x| ≤ c * (1 / c) := mul_le_mul_of_nonneg_left hU' hc0.le
    rw [mul_one_div_cancel hc0.ne'] at h1
    linarith [hk₁ x]
  have hV'' : |deriv (deriv V) x| ≤ 2 * R / d := by
    have e : deriv (deriv V) x = (-(c * deriv V x) - r * V x * (1 - V x - b * U x)) / d := by
      field_simp
      linear_combination hVeq x
    rw [e, abs_div, abs_of_pos hd, mul_div_assoc]
    rw [div_le_iff₀ hd]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_pos hc0]
    have h1 : c * |deriv V x| ≤ c * (R / c) := mul_le_mul_of_nonneg_left hV' hc0.le
    rw [mul_div_cancel₀ _ hc0.ne'] at h1
    have : 2 * (R / d) * d = 2 * R := by field_simp
    linarith [hk₂ x]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- A function with a continuous second derivative is `C²`. -/
theorem contDiff_two_of_hasDerivAt' {f f' f'' : ℝ → ℝ} (h1 : ∀ x, HasDerivAt f (f' x) x)
    (h2 : ∀ x, HasDerivAt f' (f'' x) x) (h3 : Continuous f'') : ContDiff ℝ 2 f := by
  have e1 : deriv f = f' := funext fun x => (h1 x).deriv
  have e2 : deriv f' = f'' := funext fun x => (h2 x).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x => (h1 x).differentiableAt, by simp, ?_⟩
  rw [e1, contDiff_one_iff_deriv, e2]
  exact ⟨fun x => (h2 x).differentiableAt, h3⟩

theorem tendsto_of_abs_sub_lt {x : ℕ → ℝ} {x₀ : ℝ} {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ n, |x n - x₀| < ε n) : Tendsto x atTop (𝓝 x₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => (h n).le) hε

/-- **Lower semicontinuity of the least wave speed.** If every nonnegative wave of
`(d, r, a, b)` has speed `> c`, then for `(r', a', b')` close to `(r, a, b)` there is no
nonnegative wave of speed `≤ c`. -/
theorem not_nn_of_params_near (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hb₀ : 0 < b)
    (hlt : ∀ (c' : ℝ) (U V : ℝ → ℝ), IsLVTravelingWave d r a b c' U V →
      (∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) → c < c') :
    ∃ ρ > (0 : ℝ), ∀ r' a' b' : ℝ, |r' - r| < ρ → |a' - a| < ρ → |b' - b| < ρ →
      ∀ c' ≤ c, ¬ ∃ U V : ℝ → ℝ, IsLVTravelingWave d r' a' b' c' U V ∧
        ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ := by
  by_contra H
  push Not at H
  set ρ0 := min (min r a) (min (1 - a) b) / 2 with hρ0
  have hρ00 : 0 < ρ0 := by
    have : 0 < min (min r a) (min (1 - a) b) :=
      lt_min (lt_min hr ha₀) (lt_min (by linarith) hb₀)
    positivity
  have hm1 := min_le_left (min r a) (min (1 - a) b)
  have hm2 := min_le_right (min r a) (min (1 - a) b)
  have hρr : ρ0 ≤ r / 2 := by have := min_le_left r a; rw [hρ0]; linarith
  have hρa : ρ0 ≤ a / 2 := by have := min_le_right r a; rw [hρ0]; linarith
  have hρa' : ρ0 ≤ (1 - a) / 2 := by have := min_le_left (1 - a) b; rw [hρ0]; linarith
  have hρb : ρ0 ≤ b / 2 := by have := min_le_right (1 - a) b; rw [hρ0]; linarith
  set ε : ℕ → ℝ := fun n => ρ0 / ((n : ℝ) + 1) with hε
  have hε0 : ∀ n, 0 < ε n := fun n => by positivity
  have hερ : ∀ n, ε n ≤ ρ0 := fun n =>
    div_le_self hρ00.le (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith)
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have h2 := h1.inv_tendsto_atTop.const_mul ρ0
    rw [mul_zero] at h2
    exact h2.congr fun n => by simp only [hε, div_eq_mul_inv, Pi.inv_apply]
  choose rs as bs hrs has hbs cs hcs U₀ V₀ hw₀ hnn₀ using fun n => H (ε n) (hε0 n)
  -- admissible parameters
  have hrs0 : ∀ n, r / 2 < rs n ∧ rs n < 3 * r / 2 := fun n => by
    have := abs_lt.1 (hrs n); have := hερ n; constructor <;> linarith
  have has0 : ∀ n, a / 2 < as n ∧ as n < (1 + a) / 2 := fun n => by
    have := abs_lt.1 (has n); have := hερ n; constructor <;> linarith
  have hbs0 : ∀ n, b / 2 < bs n ∧ bs n < 3 * b / 2 := fun n => by
    have := abs_lt.1 (hbs n); have := hερ n; constructor <;> linarith
  have hrp : ∀ n, 0 < rs n := fun n => by linarith [(hrs0 n).1]
  have hap : ∀ n, 0 < as n := fun n => by linarith [(has0 n).1]
  have ha1 : ∀ n, as n < 1 := fun n => by linarith [(has0 n).2]
  have hbp : ∀ n, 0 < bs n := fun n => by linarith [(hbs0 n).1]
  have hrlim := tendsto_of_abs_sub_lt hεlim hrs
  have halim := tendsto_of_abs_sub_lt hεlim has
  have hblim := tendsto_of_abs_sub_lt hεlim hbs
  -- strictly monotone waves at the speeds `cs n`
  have hex : ∀ n, ∃ U V : ℝ → ℝ, IsLVTravelingWave d (rs n) (as n) (bs n) (cs n) U V ∧
      (∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) ∧ ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ := fun n =>
    exists_strictMono_lvWave_of_nn hd (hrp n) (hap n) (ha1 n) (hbp n)
      ⟨U₀ n, V₀ n, hw₀ n, hnn₀ n⟩ le_rfl
  choose W Z hw hnn hmono using hex
  -- speed bounds
  set c₁ := 2 * Real.sqrt ((1 - a) / 2) with hc₁
  have hc₁0 : 0 < c₁ := by have := Real.sqrt_pos.2 (show 0 < (1 - a) / 2 by linarith); linarith
  have hcs1 : ∀ n, c₁ ≤ cs n := fun n => by
    have h1 := lvWave_two_mul_sqrt_le (hap n) (ha1 n) (hbp n) (hw n) (hnn n)
    have h2 : Real.sqrt ((1 - a) / 2) ≤ Real.sqrt (1 - as n) :=
      Real.sqrt_le_sqrt (by linarith [(has0 n).2])
    linarith
  obtain ⟨cL, hcL, ψ, hψ, hcψ⟩ := (isCompact_Icc (a := c₁) (b := c)).tendsto_subseq
    (x := cs) fun n => ⟨hcs1 n, hcs n⟩
  -- normalisation `V(0) = (1 + v⋆)/2`
  have hbnds : ∀ n, (∀ ξ, 0 ≤ W n ξ ∧ W n ξ ≤ lvUStar (as n) (bs n)) ∧
      (∀ ξ, lvVStar (as n) (bs n) ≤ Z n ξ ∧ Z n ξ ≤ 1) := by
    intro n
    obtain ⟨-, -, -, -, tUm, tVm, -, tVp⟩ := hw n
    have hWa : StrictAnti (W n) := strictAnti_of_deriv_neg fun ξ => (hmono n ξ).1
    have hZm : StrictMono (Z n) := strictMono_of_deriv_pos fun ξ => (hmono n ξ).2
    refine ⟨fun ξ => ⟨(hnn n ξ).1, ?_⟩, fun ξ => ⟨?_, ?_⟩⟩
    · exact ge_of_tendsto tUm ((eventually_le_atBot ξ).mono fun y hy => hWa.antitone hy)
    · exact le_of_tendsto tVm ((eventually_le_atBot ξ).mono fun y hy => hZm.monotone hy)
    · exact ge_of_tendsto tVp ((eventually_ge_atTop ξ).mono fun y hy => hZm.monotone hy)
  have hx : ∀ n, ∃ x, Z n x = (1 + lvVStar (as n) (bs n)) / 2 := by
    intro n
    obtain ⟨hv0, hv1⟩ := (lvStar_bounds (hap n) (ha1 n) (hbp n)).2.2.imp id fun h => h.1
    obtain ⟨-, hZ2, -, -, -, tVm, -, tVp⟩ := hw n
    set θ := (1 + lvVStar (as n) (bs n)) / 2
    obtain ⟨y₁, hy₁⟩ := (tVm.eventually (gt_mem_nhds (show lvVStar (as n) (bs n) < θ by
      simp only [θ]; linarith))).exists
    obtain ⟨y₂, hy₂⟩ := (tVp.eventually (lt_mem_nhds (show θ < 1 by
      simp only [θ]; linarith))).exists
    have hle : y₁ ≤ y₂ := by
      by_contra hc
      have := (strictMono_of_deriv_pos fun ξ => (hmono n ξ).2) (not_le.1 hc)
      linarith
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc hle hZ2.continuous.continuousOn
      ⟨hy₁.le, hy₂.le⟩
    exact ⟨x, hx⟩
  choose x hxV using hx
  -- the normalised, re-indexed sequence
  set Ut : ℕ → ℝ → ℝ := fun n y => W (ψ n) (y + x (ψ n)) with hUt
  set Vt : ℕ → ℝ → ℝ := fun n y => Z (ψ n) (y + x (ψ n)) with hVt
  have hwt : ∀ n, IsLVTravelingWave d (rs (ψ n)) (as (ψ n)) (bs (ψ n)) (cs (ψ n)) (Ut n) (Vt n) :=
    fun n => isLVTravelingWave_comp_add_const (hw (ψ n)) (x (ψ n))
  set R := 3 * r / 2 * (1 + 3 * b / 2) with hR
  set B := 2 + 1 / c₁ + R / c₁ + 2 * R / d with hB
  have hRn : ∀ n, rs n * (1 + bs n) ≤ R := fun n => by
    have h1 := hrs0 n; have h2 := hbs0 n
    rw [hR]
    exact mul_le_mul h1.2.le (by linarith) (by linarith) (by linarith)
  have hU01 : ∀ n y, 0 ≤ Ut n y ∧ Ut n y ≤ 1 := fun n y =>
    ⟨((hbnds (ψ n)).1 _).1, ((hbnds (ψ n)).1 _).2.trans
      (lvStar_bounds (hap _) (ha1 _) (hbp _)).2.1⟩
  have hV01 : ∀ n y, 0 ≤ Vt n y ∧ Vt n y ≤ 1 := fun n y =>
    ⟨(lvStar_bounds (hap _) (ha1 _) (hbp _)).2.2.1.trans ((hbnds (ψ n)).2 _).1,
      ((hbnds (ψ n)).2 _).2⟩
  have hder : ∀ n y, |deriv (Ut n) y| ≤ B ∧ |deriv (deriv (Ut n)) y| ≤ B ∧
      |deriv (Vt n) y| ≤ B ∧ |deriv (deriv (Vt n)) y| ≤ B := fun n y =>
    abs_deriv_lvWave_le hd (hrp _) (hap _) (ha1 _) (hbp _) hc₁0 (hcs1 _) (hRn _) (hwt n)
      (hU01 n) (hV01 n) y
  have hB1 : 0 ≤ B := (abs_nonneg _).trans (hder 0 0).1
  obtain ⟨φ, hφ, UL, P, VL, Q, hULc, hPc, hVLc, hQc, hlim⟩ :=
    exists_lvLimit_params (C := max 1 B) (L := fun n => (n : ℝ)) hd hcψ
      (hrlim.comp hψ.tendsto_atTop) (halim.comp hψ.tendsto_atTop)
      (hblim.comp hψ.tendsto_atTop) Ut Vt
      (fun n => (hwt n).1.differentiable (by norm_num))
      (fun n => (hwt n).1.differentiable_deriv_two)
      (fun n => (hwt n).2.1.differentiable (by norm_num))
      (fun n => (hwt n).2.1.differentiable_deriv_two)
      (fun n y _ => by
        obtain ⟨h1, h2, h3, h4⟩ := hder n y
        have hm := le_max_right 1 B
        have hm1 := le_max_left 1 B
        refine ⟨?_, ?_, h1.trans hm, h2.trans hm, h3.trans hm, h4.trans hm⟩
        · rw [abs_of_nonneg (hU01 n y).1]; exact (hU01 n y).2.trans hm1
        · rw [abs_of_nonneg (hV01 n y).1]; exact (hV01 n y).2.trans hm1)
      (fun n y _ => (hwt n).2.2.1 y) (fun n y _ => (hwt n).2.2.2.1 y)
  have hM : ∀ M : ℝ, ∀ᶠ n in atTop, M ≤ (fun n : ℕ => (n : ℝ)) (φ n) := fun M =>
    (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).eventually_ge_atTop M
  have hODE : ∀ y, HasDerivAt UL (P y) y ∧
      HasDerivAt P (-(cL * P y) - UL y * (1 - UL y - a * VL y)) y ∧ HasDerivAt VL (Q y) y ∧
      HasDerivAt Q ((-(cL * Q y) - r * VL y * (1 - VL y - b * UL y)) / d) y := fun y =>
    (hlim (y + 1) (hM _)).2 y (by rw [mem_Iio]; linarith)
  have hconv : ∀ y, Tendsto (fun n => Ut (φ n) y) atTop (𝓝 (UL y)) ∧
      Tendsto (fun n => Vt (φ n) y) atTop (𝓝 (VL y)) := fun y =>
    ⟨((hlim y (hM _)).1 y le_rfl).1, ((hlim y (hM _)).1 y le_rfl).2.2.1⟩
  have e1 : deriv UL = P := funext fun y => (hODE y).1.deriv
  have e2 : deriv VL = Q := funext fun y => (hODE y).2.2.1.deriv
  have hψφ : Tendsto (fun n => ψ (φ n)) atTop atTop :=
    hψ.tendsto_atTop.comp hφ.tendsto_atTop
  obtain ⟨huLim, hvLim⟩ := tendsto_lvStar ha₀ ha₁ (halim.comp hψφ) (hblim.comp hψφ)
    (fun n => ha1 _)
  have hprof : IsLVMonotoneProfile d r a b cL UL VL := by
    refine ⟨?_, ?_, fun y => ?_, fun y => ?_, fun y z hyz => ?_, fun y z hyz => ?_,
      fun y => ⟨?_, ?_⟩, fun y => ⟨?_, ?_⟩⟩
    · exact contDiff_two_of_hasDerivAt' (fun y => (hODE y).1) (fun y => (hODE y).2.1)
        (by fun_prop)
    · exact contDiff_two_of_hasDerivAt' (fun y => (hODE y).2.2.1) (fun y => (hODE y).2.2.2)
        (by fun_prop)
    · rw [e1, (hODE y).2.1.deriv]; ring
    · rw [e2, (hODE y).2.2.2.deriv]; field_simp; ring
    · exact le_of_tendsto_of_tendsto (hconv z).1 (hconv y).1 (Eventually.of_forall fun n =>
        (strictAnti_of_deriv_neg fun ξ => (hmono _ ξ).1).antitone (by linarith))
    · exact le_of_tendsto_of_tendsto (hconv y).2 (hconv z).2 (Eventually.of_forall fun n =>
        (strictMono_of_deriv_pos fun ξ => (hmono _ ξ).2).monotone (by linarith))
    · exact ge_of_tendsto' (hconv y).1 fun n => (hU01 _ y).1
    · exact le_of_tendsto_of_tendsto (hconv y).1 huLim (Eventually.of_forall fun n =>
        ((hbnds _).1 _).2)
    · exact le_of_tendsto_of_tendsto hvLim (hconv y).2 (Eventually.of_forall fun n =>
        ((hbnds _).2 _).1)
    · exact le_of_tendsto' (hconv y).2 fun n => (hV01 _ y).2
  have hV0 : VL 0 = (1 + lvVStar a b) / 2 := by
    refine tendsto_nhds_unique (hconv 0).2 ?_
    have : Tendsto (fun n => (1 + lvVStar (as (ψ (φ n))) (bs (ψ (φ n)))) / 2) atTop
        (𝓝 ((1 + lvVStar a b) / 2)) := (tendsto_const_nhds.add hvLim).div_const 2
    refine this.congr fun n => ?_
    simp only [hVt, zero_add]
    exact (hxV _).symm
  have hcL0 : 0 < cL := hc₁0.trans_le hcL.1
  obtain ⟨hwave, -⟩ := hprof.isLVTravelingWave hd hr ha₀ ha₁ hb₀ hcL0 hV0
  have := hlt cL UL VL hwave fun ξ => ⟨(hprof.2.2.2.2.2.2.1 ξ).1,
    (lvStar_bounds ha₀ ha₁ hb₀).2.2.1.trans (hprof.2.2.2.2.2.2.2 ξ).1⟩
  linarith [hcL.2]

end GirardinLam.Internal

end
