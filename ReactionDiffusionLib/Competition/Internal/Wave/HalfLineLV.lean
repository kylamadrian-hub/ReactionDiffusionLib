/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.Internal.Wave.HalfLineIteration
public import ReactionDiffusionLib.LVTravelingWaves.LvUStar
public import ReactionDiffusionLib.LVTravelingWaves.LvVStar
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# The half-line problem for the Lotka–Volterra wave system

For `U'' + c U' + U(1 − U − aV) = 0`, `d V'' + c V' + r V(1 − V − bU) = 0` on `(−∞, β]` with the
boundary values `(U, V)(β) = (s, 1 − sb)`, `s > 0` small: there is a solution with `U`
nonincreasing and `V` nondecreasing, between the constant `(s, 1 − sb)` and a given upper
function (in the variables `(U, W)`, `W = 1 − V`, in which the system is monotone), with bounds
for `U'`, `U''`, `V'`, `V''` which do not depend on `β`, `s` and the upper function.

## Main statements

* `exists_lvHalfLine`: a general upper function `(Ū, W̄)`, possibly with concave kinks.
* `exists_lvHalfLine_const`: the constant upper function `(u⋆, 1 − v⋆)`.
-/

public section

namespace ReactionDiffusionLib.Competition.Internal.Wave

open Set Filter Topology

/-- The constant `K = 2 + r(1 + b)`: the Lotka–Volterra kinetics in the variables `(U, 1 − V)`,
plus `K` times the identity, are nondecreasing on `[0, 1]²`. -/
private noncomputable def lvK (r b : ℝ) : ℝ := 2 + r * (1 + b)

/-- First component of the kinetics in the variables `(U, W)`, `W = 1 − V`, plus `K U`. -/
private noncomputable def lvG₁ (r a b : ℝ) (u w : ℝ) : ℝ := u * (1 - a - u + a * w) + lvK r b * u

/-- Second component of the kinetics in the variables `(U, W)`, `W = 1 − V`, plus `K W`. -/
private noncomputable def lvG₂ (r b : ℝ) (u w : ℝ) : ℝ := r * (1 - w) * (b * u - w) + lvK r b * w

section

variable {r a b s : ℝ}

private theorem lvK_pos (hr : 0 < r) (hb₀ : 0 < b) : 0 < lvK r b := by
  have := mul_pos hr (by linarith : 0 < 1 + b)
  rw [lvK]; linarith

private theorem continuous_lvG₁ : Continuous (Function.uncurry (lvG₁ r a b)) := by
  simp only [Function.uncurry_def, lvG₁]
  fun_prop

private theorem continuous_lvG₂ : Continuous (Function.uncurry (lvG₂ r b)) := by
  simp only [Function.uncurry_def, lvG₂]
  fun_prop

private theorem monoOnBox_lvG₁ (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b)
    (hs : 0 < s) : MonoOnBox (lvG₁ r a b) s 1 (s * b) 1 := by
  intro u u' w w' hu huu hu' hw hww hw'
  have hu0 : 0 ≤ u := hs.le.trans hu
  have hrb : 0 < r * (1 + b) := mul_pos hr (by linarith)
  have h1 : 0 ≤ (u' - u) * (1 - a - u - u' + a * w' + lvK r b) := by
    refine mul_nonneg (by linarith) ?_
    have : 0 ≤ a * w' := mul_nonneg ha₀.le ((mul_pos hs hb₀).le.trans (hw.trans hww))
    rw [lvK]; linarith
  have h2 : 0 ≤ a * u * (w' - w) := mul_nonneg (mul_nonneg ha₀.le hu0) (by linarith)
  have : lvG₁ r a b u' w' - lvG₁ r a b u w =
      (u' - u) * (1 - a - u - u' + a * w' + lvK r b) + a * u * (w' - w) := by
    simp only [lvG₁]; ring
  linarith

private theorem monoOnBox_lvG₂ (hr : 0 < r) (hb₀ : 0 < b) (hs : 0 < s) :
    MonoOnBox (lvG₂ r b) s 1 (s * b) 1 := by
  intro u u' w w' hu huu hu' hw hww hw'
  have hw0 : 0 ≤ w := (mul_pos hs hb₀).le.trans hw
  have h1 : 0 ≤ r * (1 - w') * b * (u' - u) :=
    mul_nonneg (mul_nonneg (mul_nonneg hr.le (by linarith)) hb₀.le) (by linarith)
  have h2 : 0 ≤ (w' - w) * (lvK r b - r * (b * u + 1 - w - w')) := by
    refine mul_nonneg (by linarith) ?_
    have h3 : r * (b * u + 1 - w - w') ≤ r * (b + 1) := by
      refine mul_le_mul_of_nonneg_left ?_ hr.le
      nlinarith
    rw [lvK]; linarith
  have : lvG₂ r b u' w' - lvG₂ r b u w =
      r * (1 - w') * b * (u' - u) + (w' - w) * (lvK r b - r * (b * u + 1 - w - w')) := by
    simp only [lvG₂]; ring
  linarith

private theorem abs_kinetics₁_le (ha₀ : 0 < a) (ha₁ : a < 1) {u w : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : |u * (1 - a - u + a * w)| ≤ 1 := by
  have h1 : |1 - a - u + a * w| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  rw [abs_mul, abs_of_nonneg hu0]
  exact (mul_le_mul hu1 h1 (abs_nonneg _) zero_le_one).trans (by norm_num)

private theorem abs_kinetics₂_le (hr : 0 < r) (hb₀ : 0 < b) {u w : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : |r * (1 - w) * (b * u - w)| ≤ r * (1 + b) := by
  have h1 : |b * u - w| ≤ 1 + b := by
    rw [abs_le]
    constructor <;> nlinarith
  have h2 : |1 - w| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  rw [abs_mul, abs_mul, abs_of_pos hr, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hr.le
  calc |1 - w| * |b * u - w| ≤ 1 * (1 + b) := mul_le_mul h2 h1 (abs_nonneg _) zero_le_one
    _ = 1 + b := one_mul _

private theorem abs_lvG₁_le (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b) {u w : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    |lvG₁ r a b u w| ≤ 1 + lvK r b := by
  have hK := lvK_pos hr hb₀
  rw [lvG₁]
  refine (abs_add_le _ _).trans (add_le_add (abs_kinetics₁_le ha₀ ha₁ hu0 hu1 hw0 hw1) ?_)
  rw [abs_mul, abs_of_pos hK, abs_of_nonneg hu0]
  exact mul_le_of_le_one_right hK.le hu1

private theorem abs_lvG₂_le (hr : 0 < r) (hb₀ : 0 < b) {u w : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    |lvG₂ r b u w| ≤ r * (1 + b) + lvK r b := by
  have hK := lvK_pos hr hb₀
  rw [lvG₂]
  refine (abs_add_le _ _).trans (add_le_add (abs_kinetics₂_le hr hb₀ hu0 hu1 hw0 hw1) ?_)
  rw [abs_mul, abs_of_pos hK, abs_of_nonneg hw0]
  exact mul_le_of_le_one_right hK.le hw1

end

/-- **The half-line problem for the Lotka–Volterra wave system.** Let `d, r > 0`, `0 < a < 1`,
`b > 0`. There is a constant `C` such that for every `β`, every `s > 0` with `s ≤ 1 − a` and
`sb ≤ 1`, and every upper function `(Ū, W̄)` on `(−∞, β]` (with `s ≤ Ū ≤ 1`, `sb ≤ W̄ ≤ 1`,
`Ū'' + cŪ' + Ū(1 − a − Ū + aW̄) ≤ 0` and `dW̄'' + cW̄' + r(1 − W̄)(bŪ − W̄) ≤ 0` in the sense of
`IsKinkSuperAt`), the wave system has a solution `(U, V)` on `(−∞, β]` with
`(U, V)(β) = (s, 1 − sb)`, `s ≤ U ≤ Ū`, `1 − W̄ ≤ V ≤ 1 − sb`, `U` nonincreasing, `V`
nondecreasing, and `|U'|, |U''|, |V'|, |V''| ≤ C`. -/
theorem exists_lvHalfLine {d r a b : ℝ} (c : ℝ) (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a)
    (ha₁ : a < 1) (hb₀ : 0 < b) :
    ∃ C : ℝ, ∀ (β s : ℝ) (Ub Wb : ℝ → ℝ), 0 < s → s ≤ 1 - a → s * b ≤ 1 →
      ContinuousOn Ub (Iic β) → ContinuousOn Wb (Iic β) →
      (∀ x ≤ β, s ≤ Ub x ∧ Ub x ≤ 1) → (∀ x ≤ β, s * b ≤ Wb x ∧ Wb x ≤ 1) →
      (∀ x < β, IsKinkSuperAt 1 c Ub (Ub x * (1 - a - Ub x + a * Wb x)) x) →
      (∀ x < β, IsKinkSuperAt d c Wb (r * (1 - Wb x) * (b * Ub x - Wb x)) x) →
      ∃ U V : ℝ → ℝ, Differentiable ℝ U ∧ Differentiable ℝ (deriv U) ∧ Differentiable ℝ V ∧
        Differentiable ℝ (deriv V) ∧ U β = s ∧ V β = 1 - s * b ∧
        (∀ x ≤ β, s ≤ U x ∧ U x ≤ Ub x) ∧ (∀ x ≤ β, 1 - Wb x ≤ V x ∧ V x ≤ 1 - s * b) ∧
        AntitoneOn U (Iic β) ∧ MonotoneOn V (Iic β) ∧
        (∀ x ≤ β, deriv (deriv U) x + c * deriv U x + U x * (1 - U x - a * V x) = 0) ∧
        (∀ x ≤ β, d * deriv (deriv V) x + c * deriv V x + r * V x * (1 - V x - b * U x) = 0) ∧
        ∀ x ≤ β, |deriv U x| ≤ C ∧ |deriv (deriv U) x| ≤ C ∧ |deriv V x| ≤ C ∧
          |deriv (deriv V) x| ≤ C := by
  have hK := lvK_pos hr hb₀
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = rootPos 1 c (lvK r b) * (1 + (1 + lvK r b) / lvK r b) +
      (1 + lvK r b) / (1 * rootNeg 1 c (lvK r b)) := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, C₂ = rootPos d c (lvK r b) *
      (1 + (r * (1 + b) + lvK r b) / lvK r b) +
      (r * (1 + b) + lvK r b) / (d * rootNeg d c (lvK r b)) := ⟨_, rfl⟩
  have hrb : 0 < r * (1 + b) := mul_pos hr (by linarith)
  have hC₁0 : 0 ≤ C₁ := by
    have h1 := rootPos_pos (c := c) one_pos hK
    have h2 := rootNeg_pos (c := c) one_pos hK
    rw [hC₁]; positivity
  have hC₂0 : 0 ≤ C₂ := by
    have h1 := rootPos_pos (c := c) hd hK
    have h2 := rootNeg_pos (c := c) hd hK
    rw [hC₂]; positivity
  refine ⟨C₁ + C₂ + (|c| * C₁ + 1) + (|c| * C₂ + r * (1 + b)) / d, ?_⟩
  intro β s Ub Wb hs hsa hsb hUc hWc hUb hWb hUs hWs
  have hs1 : s ≤ 1 := by linarith
  have hsb0 : 0 < s * b := mul_pos hs hb₀
  -- the lower function
  have hp₁ : lvK r b * s ≤ lvG₁ r a b s (s * b) := by
    have h1 : 0 ≤ s * (1 - a - s + a * (s * b)) := by
      refine mul_nonneg hs.le ?_
      nlinarith [mul_nonneg ha₀.le hsb0.le]
    rw [lvG₁]; linarith
  have hp₂ : lvK r b * (s * b) ≤ lvG₂ r b s (s * b) := by
    rw [lvG₂]; nlinarith
  obtain ⟨U, W, hU1, hU2, hW1, hW2, hUβ, hWβ, hUbd, hWbd, hUa, hWa, hUeq, hWeq, hU', hW'⟩ :=
    exists_halfLine_solution (c := c) (β := β) one_pos hd hK (continuous_lvG₁ (r := r) (a := a))
      continuous_lvG₂ (monoOnBox_lvG₁ hr ha₀ ha₁ hb₀ hs) (monoOnBox_lvG₂ hr hb₀ hs)
      (fun u w h1 h2 h3 h4 => abs_lvG₁_le hr ha₀ ha₁ hb₀ (hs.le.trans h1) h2 (hsb0.le.trans h3) h4)
      (fun u w h1 h2 h3 h4 => abs_lvG₂_le hr hb₀ (hs.le.trans h1) h2 (hsb0.le.trans h3) h4)
      hp₁ hp₂ hUc hWc hUb hWb
      (fun x hx => (hUs x hx).mono (le_of_eq (by simp only [lvG₁]; ring)))
      (fun x hx => (hWs x hx).mono (le_of_eq (by simp only [lvG₂]; ring)))
  -- back to the variable `V = 1 − W`
  have hV1 : deriv (fun x => 1 - W x) = fun x => -deriv W x := funext fun x => deriv_const_sub 1
  have hV2 : ∀ x, deriv (fun x => -deriv W x) x = -deriv (deriv W) x := fun x => deriv.neg
  have hU01 : ∀ x ≤ β, 0 ≤ U x ∧ U x ≤ 1 := fun x hx =>
    ⟨hs.le.trans (hUbd x hx).1, (hUbd x hx).2.trans (hUb x hx).2⟩
  have hW01 : ∀ x ≤ β, 0 ≤ W x ∧ W x ≤ 1 := fun x hx =>
    ⟨hsb0.le.trans (hWbd x hx).1, (hWbd x hx).2.trans (hWb x hx).2⟩
  have hUode : ∀ x ≤ β, deriv (deriv U) x + c * deriv U x +
      U x * (1 - a - U x + a * W x) = 0 := by
    intro x hx
    have := hUeq x hx
    simp only [lvG₁] at this
    linarith
  have hWode : ∀ x ≤ β, d * deriv (deriv W) x + c * deriv W x +
      r * (1 - W x) * (b * U x - W x) = 0 := by
    intro x hx
    have := hWeq x hx
    simp only [lvG₂] at this
    linarith
  refine ⟨U, fun x => 1 - W x, hU1, hU2, hW1.const_sub 1, ?_, hUβ, by simp only [hWβ], hUbd,
    fun x hx => ⟨by linarith [(hWbd x hx).2], by linarith [(hWbd x hx).1]⟩, hUa,
    fun x hx y hy hxy => by linarith [hWa hx hy hxy], ?_, ?_, ?_⟩
  · rw [hV1]; exact hW2.neg
  · intro x hx
    have := hUode x hx
    linear_combination this
  · intro x hx
    have := hWode x hx
    rw [hV1]
    simp only [hV2]
    linear_combination -this
  · intro x hx
    have hu' : |deriv U x| ≤ C₁ := by
      refine (hU' x hx).trans ?_
      have h1 := rootPos_pos (c := c) one_pos hK
      rw [hC₁, abs_of_pos hs]
      gcongr
    have hw' : |deriv W x| ≤ C₂ := by
      refine (hW' x hx).trans ?_
      have h1 := rootPos_pos (c := c) hd hK
      rw [hC₂, abs_of_pos hsb0]
      gcongr
    have hu'' : |deriv (deriv U) x| ≤ |c| * C₁ + 1 := by
      have h1 : deriv (deriv U) x =
          -(c * deriv U x) - U x * (1 - a - U x + a * W x) := by linarith [hUode x hx]
      rw [h1]
      refine (abs_sub _ _).trans (add_le_add ?_ (abs_kinetics₁_le ha₀ ha₁ (hU01 x hx).1
        (hU01 x hx).2 (hW01 x hx).1 (hW01 x hx).2))
      rw [abs_neg, abs_mul]
      exact mul_le_mul_of_nonneg_left hu' (abs_nonneg c)
    have hw'' : |deriv (deriv W) x| ≤ (|c| * C₂ + r * (1 + b)) / d := by
      have h1 : deriv (deriv W) x =
          (-(c * deriv W x) - r * (1 - W x) * (b * U x - W x)) / d := by
        rw [eq_div_iff hd.ne']
        linarith [hWode x hx]
      rw [h1, abs_div, abs_of_pos hd]
      refine div_le_div_of_nonneg_right ?_ hd.le
      refine (abs_sub _ _).trans (add_le_add ?_ (abs_kinetics₂_le hr hb₀ (hU01 x hx).1
        (hU01 x hx).2 (hW01 x hx).1 (hW01 x hx).2))
      rw [abs_neg, abs_mul]
      exact mul_le_mul_of_nonneg_left hw' (abs_nonneg c)
    have e1 : 0 ≤ |c| * C₁ + 1 := by positivity
    have e2 : 0 ≤ (|c| * C₂ + r * (1 + b)) / d := by positivity
    rw [hV1]
    simp only [hV2, abs_neg]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **The half-line problem for the Lotka–Volterra wave system, constant upper function.** Let
`d, r > 0`, `0 < a < 1`, `b > 0`. There is a constant `C` such that for every `β` and every
`s > 0` with `s ≤ 1 − a` and `sb ≤ 1` the wave system has a solution `(U, V)` on `(−∞, β]` with
`(U, V)(β) = (s, 1 − sb)`, `s ≤ U ≤ u⋆`, `v⋆ ≤ V ≤ 1 − sb`, `U` nonincreasing, `V` nondecreasing,
and `|U'|, |U''|, |V'|, |V''| ≤ C`. -/
theorem exists_lvHalfLine_const {d r a b : ℝ} (c : ℝ) (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a)
    (ha₁ : a < 1) (hb₀ : 0 < b) :
    ∃ C : ℝ, ∀ β s : ℝ, 0 < s → s ≤ 1 - a → s * b ≤ 1 →
      ∃ U V : ℝ → ℝ, Differentiable ℝ U ∧ Differentiable ℝ (deriv U) ∧ Differentiable ℝ V ∧
        Differentiable ℝ (deriv V) ∧ U β = s ∧ V β = 1 - s * b ∧
        (∀ x ≤ β, s ≤ U x ∧ U x ≤ lvUStar a b) ∧
        (∀ x ≤ β, lvVStar a b ≤ V x ∧ V x ≤ 1 - s * b) ∧
        AntitoneOn U (Iic β) ∧ MonotoneOn V (Iic β) ∧
        (∀ x ≤ β, deriv (deriv U) x + c * deriv U x + U x * (1 - U x - a * V x) = 0) ∧
        (∀ x ≤ β, d * deriv (deriv V) x + c * deriv V x + r * V x * (1 - V x - b * U x) = 0) ∧
        ∀ x ≤ β, |deriv U x| ≤ C ∧ |deriv (deriv U) x| ≤ C ∧ |deriv V x| ≤ C ∧
          |deriv (deriv V) x| ≤ C := by
  obtain ⟨C, hC⟩ := exists_lvHalfLine c hd hr ha₀ ha₁ hb₀
  refine ⟨C, fun β s hs hsa hsb => ?_⟩
  -- the state `(u⋆, v⋆)`
  obtain ⟨us, vs, hus, hvs, h1, h2, h3, h4, h5, h6⟩ : ∃ us vs : ℝ, us = lvUStar a b ∧
      vs = lvVStar a b ∧ s ≤ us ∧ us ≤ 1 ∧ 0 ≤ vs ∧ s * b ≤ 1 - vs ∧
      us * (1 - us - a * vs) = 0 ∧ vs * (b * us - 1 + vs) = 0 := by
    by_cases hb : 1 ≤ b
    · exact ⟨1, 0, by simp [lvUStar, hb], by simp [lvVStar, hb], by linarith, le_rfl, le_rfl,
        by linarith, by ring, by ring⟩
    · have hb' : b < 1 := not_le.1 hb
      obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 1 - a * b := ⟨_, rfl⟩
      have hD0 : 0 < D := by rw [hD]; nlinarith
      have hDne : D ≠ 0 := hD0.ne'
      have hsu : s ≤ (1 - a) / D := by
        rw [le_div_iff₀ hD0, hD]
        nlinarith [mul_pos hs (mul_pos ha₀ hb₀)]
      refine ⟨(1 - a) / D, (1 - b) / D, by simp [lvUStar, hb, hD], by simp [lvVStar, hb, hD],
        hsu, ?_, div_nonneg (by linarith) hD0.le, ?_, ?_, ?_⟩
      · rw [div_le_one hD0, hD]
        nlinarith
      · have : 1 - (1 - b) / D = (1 - a) / D * b := by
          field_simp
          rw [hD]; ring
        rw [this]
        exact mul_le_mul_of_nonneg_right hsu hb₀.le
      · field_simp
        rw [hD]; ring
      · field_simp
        rw [hD]; ring
  subst hus hvs
  obtain ⟨U, V, hU1, hU2, hV1, hV2, hUβ, hVβ, hUbd, hVbd, hUa, hVa, hUeq, hVeq, hbd⟩ :=
    hC β s (fun _ => lvUStar a b) (fun _ => 1 - lvVStar a b) hs hsa hsb continuousOn_const
      continuousOn_const (fun x _ => ⟨h1, h2⟩) (fun x _ => ⟨h4, by linarith⟩)
      (fun x _ => isKinkSuperAt_of_hasDerivAt (φ1 := fun _ => 0) (φ2 := 0)
        (Eventually.of_forall fun y => hasDerivAt_const y _) (hasDerivAt_const x 0)
        (le_of_eq (by linear_combination h5)))
      (fun x _ => isKinkSuperAt_of_hasDerivAt (φ1 := fun _ => 0) (φ2 := 0)
        (Eventually.of_forall fun y => hasDerivAt_const y _) (hasDerivAt_const x 0)
        (le_of_eq (by linear_combination r * h6)))
  exact ⟨U, V, hU1, hU2, hV1, hV2, hUβ, hVβ, hUbd,
    fun x hx => ⟨by linarith [(hVbd x hx).1], (hVbd x hx).2⟩, hUa, hVa, hUeq, hVeq, hbd⟩

end ReactionDiffusionLib.Competition.Internal.Wave

end
