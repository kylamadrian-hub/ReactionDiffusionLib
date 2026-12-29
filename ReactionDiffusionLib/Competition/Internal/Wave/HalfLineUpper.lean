/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.Internal.Wave.HalfLineLimit
import ReactionDiffusionLib.Competition.Internal.Wave.DerivBounds
import ReactionDiffusionLib.Competition.Internal.LVStarIdent
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.Compact

/-!
# The half-line problem below an upper pair

An *upper pair* for the speed `c` is a pair `(Ū, V̄)` on the line with `0 < Ū ≤ 1`, `0 ≤ V̄ < 1`,
`Ū'' + cŪ' + Ū(1 − Ū − aV̄) ≤ 0`, `dV̄'' + cV̄' + rV̄(1 − V̄ − bŪ) ≥ 0`, with the limits
`(u⋆, v⋆)` at `−∞` and `V̄ → 1` at `+∞`. In the variables `(U, 1 − V)`, in which the
Lotka–Volterra system is monotone, it is an upper function in the sense of
A. I. Volpert, V. A. Volpert, V. A. Volpert, *Traveling wave solutions of parabolic systems*,
Chapter 3, §4.2; it is not assumed to be monotone.

If an upper pair exists, the half-line problems on `(−∞, β]` have solutions `(U, V)` with
`U ≤ Ū`, `V ≥ V̄`; the point where `V = (1 + v⋆)/2` is then as far from `β` as we wish. The
derivatives are bounded by a constant which depends on the speed only through a positive lower
bound.

## Main definitions

* `IsLVUpperPair`, `lvDerivBound`.

## Main statements

* `exists_isLVHalfLineSol_le_upper`: the half-line solution below an upper pair.
* `exists_isLVHalfLineSol_far`: half-line solutions with the layer far from the end point.
-/

public section

namespace ReactionDiffusionLib.Competition.Internal.Wave

open Set Filter Topology

/-- An upper pair for the speed `c`: `0 < Ū ≤ 1`, `0 ≤ V̄ < 1`,
`Ū'' + cŪ' + Ū(1 − Ū − aV̄) ≤ 0`, `dV̄'' + cV̄' + rV̄(1 − V̄ − bŪ) ≥ 0`, `(Ū, V̄) → (u⋆, v⋆)` at
`−∞` and `V̄ → 1` at `+∞`. -/
@[expose] def IsLVUpperPair (d r a b c : ℝ) (Ub Vb : ℝ → ℝ) : Prop :=
  Differentiable ℝ Ub ∧ Differentiable ℝ (deriv Ub) ∧ Differentiable ℝ Vb ∧
    Differentiable ℝ (deriv Vb) ∧ (∀ x, 0 < Ub x ∧ Ub x ≤ 1) ∧ (∀ x, 0 ≤ Vb x ∧ Vb x < 1) ∧
    (∀ x, deriv (deriv Ub) x + c * deriv Ub x + Ub x * (1 - Ub x - a * Vb x) ≤ 0) ∧
    (∀ x, 0 ≤ d * deriv (deriv Vb) x + c * deriv Vb x + r * Vb x * (1 - Vb x - b * Ub x)) ∧
    Tendsto Ub atBot (𝓝 (lvUStar a b)) ∧ Tendsto Vb atBot (𝓝 (lvVStar a b)) ∧
    Tendsto Vb atTop (𝓝 1)

/-- A bound for `|U'|, |U''|, |V'|, |V''|` for solutions of the wave system with values in
`[0, 1]²` on a left half-line and speed `c ≥ c₁ > 0`. -/
noncomputable def lvDerivBound (d r b c₁ : ℝ) : ℝ :=
  1 / c₁ + 2 + r * (1 + b) / c₁ + 2 * (r * (1 + b)) / d

variable {d r a b c c₁ : ℝ}

private theorem abs_kin₁_le (ha₀ : 0 < a) (ha₁ : a < 1) {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) : |u * (1 - u - a * v)| ≤ 1 := by
  have hav0 : 0 ≤ a * v := mul_nonneg ha₀.le hv0
  have hav1 : a * v ≤ 1 := by nlinarith
  have h1 : |1 - u - a * v| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  rw [abs_mul, abs_of_nonneg hu0]
  exact (mul_le_mul hu1 h1 (abs_nonneg _) zero_le_one).trans (by norm_num)

private theorem abs_kin₂_le (hr : 0 < r) (hb₀ : 0 < b) {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) : |r * v * (1 - v - b * u)| ≤ r * (1 + b) := by
  have hbu0 : 0 ≤ b * u := mul_nonneg hb₀.le hu0
  have hbu1 : b * u ≤ b := by nlinarith
  have h1 : |1 - v - b * u| ≤ 1 + b := by
    rw [abs_le]
    constructor <;> linarith
  rw [abs_mul, abs_mul, abs_of_pos hr, abs_of_nonneg hv0, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hr.le
  calc v * |1 - v - b * u| ≤ 1 * (1 + b) := mul_le_mul hv1 h1 (abs_nonneg _) zero_le_one
    _ = 1 + b := one_mul _

/-- **A priori bounds for the derivatives.** A solution of the wave system on `(−∞, β]` with
values in `[0, 1]²` and speed `c ≥ c₁ > 0` has `|U'|, |U''|, |V'|, |V''| ≤ lvDerivBound d r b c₁`
there. -/
theorem abs_deriv_le_lvDerivBound (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hb₀ : 0 < b) (hc₁ : 0 < c₁) (hc : c₁ ≤ c) {β : ℝ} {U V : ℝ → ℝ} (hU1 : Differentiable ℝ U)
    (hU2 : Differentiable ℝ (deriv U)) (hV1 : Differentiable ℝ V)
    (hV2 : Differentiable ℝ (deriv V)) (hUb : ∀ x ≤ β, 0 ≤ U x ∧ U x ≤ 1)
    (hVb : ∀ x ≤ β, 0 ≤ V x ∧ V x ≤ 1)
    (hUeq : ∀ x ≤ β, deriv (deriv U) x + c * deriv U x + U x * (1 - U x - a * V x) = 0)
    (hVeq : ∀ x ≤ β, d * deriv (deriv V) x + c * deriv V x +
      r * V x * (1 - V x - b * U x) = 0) :
    ∀ x ≤ β, |deriv U x| ≤ lvDerivBound d r b c₁ ∧
      |deriv (deriv U) x| ≤ lvDerivBound d r b c₁ ∧ |deriv V x| ≤ lvDerivBound d r b c₁ ∧
      |deriv (deriv V) x| ≤ lvDerivBound d r b c₁ := by
  have hc0 : 0 < c := hc₁.trans_le hc
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = r * (1 + b) := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; positivity
  have hk₁ : ∀ x ≤ β, |U x * (1 - U x - a * V x)| ≤ 1 := fun x hx =>
    abs_kin₁_le ha₀ ha₁ (hUb x hx).1 (hUb x hx).2 (hVb x hx).1 (hVb x hx).2
  have hk₂ : ∀ x ≤ β, |r * V x * (1 - V x - b * U x)| ≤ R := fun x hx =>
    hR ▸ abs_kin₂_le hr hb₀ (hUb x hx).1 (hUb x hx).2 (hVb x hx).1 (hVb x hx).2
  have hU' : ∀ x ≤ β, |deriv U x| ≤ 1 / c := by
    refine abs_le_div_of_bounded_Iic (y2 := deriv (deriv U)) (M := 1) hc0
      (fun x _ => (hU1 x).hasDerivAt) (fun x _ => (hU2 x).hasDerivAt) (fun x hx => ?_)
      fun x hx => ?_
    · rw [show deriv (deriv U) x + c * deriv U x = -(U x * (1 - U x - a * V x)) by
        linarith [hUeq x hx], abs_neg]
      exact hk₁ x hx
    · rw [abs_of_nonneg (hUb x hx).1]
      exact (hUb x hx).2
  have hV' : ∀ x ≤ β, |deriv V x| ≤ R / c := by
    have h := abs_le_div_of_bounded_Iic (y := V) (y1 := deriv V) (y2 := deriv (deriv V))
      (M := 1) (F := R / d) (β := β) (div_pos hc0 hd) (fun x _ => (hV1 x).hasDerivAt)
      (fun x _ => (hV2 x).hasDerivAt) (fun x (hx : x ≤ β) => ?_) fun x (hx : x ≤ β) => ?_
    · intro x hx
      have := h x hx
      rwa [show R / d / (c / d) = R / c by field_simp] at this
    · have e : deriv (deriv V) x + c / d * deriv V x =
          -(r * V x * (1 - V x - b * U x)) / d := by
        field_simp
        linear_combination hVeq x hx
      rw [e, abs_div, abs_neg, abs_of_pos hd]
      exact div_le_div_of_nonneg_right (hk₂ x hx) hd.le
    · rw [abs_of_nonneg (hVb x hx).1]
      exact (hVb x hx).2
  intro x hx
  have e1 : 1 / c ≤ 1 / c₁ := one_div_le_one_div_of_le hc₁ hc
  have e2 : R / c ≤ R / c₁ := div_le_div_of_nonneg_left hR0.le hc₁ hc
  have e3 : 0 ≤ 1 / c₁ := by positivity
  have e4 : 0 ≤ R / c₁ := by positivity
  have e5 : 0 ≤ 2 * R / d := by positivity
  have hU'' : |deriv (deriv U) x| ≤ 2 := by
    rw [show deriv (deriv U) x = -(c * deriv U x) - U x * (1 - U x - a * V x) by
      linarith [hUeq x hx]]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_pos hc0]
    have h1 : c * |deriv U x| ≤ c * (1 / c) := mul_le_mul_of_nonneg_left (hU' x hx) hc0.le
    rw [mul_one_div_cancel hc0.ne'] at h1
    linarith [hk₁ x hx]
  have hV'' : |deriv (deriv V) x| ≤ 2 * R / d := by
    have e : deriv (deriv V) x = (-(c * deriv V x) - r * V x * (1 - V x - b * U x)) / d := by
      field_simp
      linear_combination hVeq x hx
    rw [e, abs_div, abs_of_pos hd]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) hd.le
    rw [abs_neg, abs_mul, abs_of_pos hc0]
    have h1 : c * |deriv V x| ≤ c * (R / c) := mul_le_mul_of_nonneg_left (hV' x hx) hc0.le
    rw [mul_div_cancel₀ _ hc0.ne'] at h1
    linarith [hk₂ x hx]
  rw [lvDerivBound, ← hR]
  exact ⟨by linarith [hU' x hx], by linarith, by linarith [hV' x hx], by linarith⟩

/-- **The half-line solution below an upper pair.** Let `(Ū, V̄)` be an upper pair for the speed
`c ≥ c₁ > 0`, and let `s > 0` be so small that `s ≤ Ū` and `V̄ ≤ 1 − sb` on `(−∞, β]`. Then the
half-line problem on `(−∞, β]` with the boundary values `(s, 1 − sb)` has a solution with
`U ≤ Ū` and `V̄ ≤ V`. -/
theorem exists_isLVHalfLineSol_le_upper (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hb₀ : 0 < b) (hc₁ : 0 < c₁) (hc : c₁ ≤ c) {Ub Vb : ℝ → ℝ}
    (hB : IsLVUpperPair d r a b c Ub Vb) {β s : ℝ} (hs : 0 < s) (hsa : s ≤ 1 - a)
    (hsU : ∀ x ≤ β, s ≤ Ub x) (hsV : ∀ x ≤ β, Vb x ≤ 1 - s * b) :
    ∃ U V : ℝ → ℝ, IsLVHalfLineSol d r a b c (lvDerivBound d r b c₁) β s U V ∧
      ∀ x ≤ β, U x ≤ Ub x ∧ Vb x ≤ V x := by
  obtain ⟨hB1, hB2, hB3, hB4, hBU, hBV, hBsU, hBsV, -, hBVlim, -⟩ := hB
  obtain ⟨hu0, hu1, hv0, hv1, hvpos⟩ := lvStar_bounds ha₀ ha₁ hb₀
  have hsb0 : 0 < s * b := mul_pos hs hb₀
  have hsb1 : s * b ≤ 1 := by linarith [hsV β le_rfl, (hBV β).1]
  obtain ⟨C, hC⟩ := exists_lvHalfLine (d := d) (r := r) c hd hr ha₀ ha₁ hb₀
  obtain ⟨U, V, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, -⟩ :=
    hC β s Ub (fun x => 1 - Vb x) hs hsa hsb1 hB1.continuous.continuousOn
      (continuous_const.sub hB3.continuous).continuousOn
      (fun x hx => ⟨hsU x hx, (hBU x).2⟩)
      (fun x hx => ⟨by linarith [hsV x hx], by linarith [(hBV x).1]⟩)
      (fun x _ => isKinkSuperAt_of_hasDerivAt (φ1 := deriv Ub) (φ2 := deriv (deriv Ub) x)
        (Eventually.of_forall fun y => (hB1 y).hasDerivAt) (hB2 x).hasDerivAt
        ((show _ = _ by ring).trans_le (hBsU x)))
      (fun x _ => isKinkSuperAt_of_hasDerivAt (φ1 := fun y => -deriv Vb y)
        (φ2 := -deriv (deriv Vb) x)
        (Eventually.of_forall fun y => (hB3 y).hasDerivAt.const_sub 1) (hB4 x).hasDerivAt.neg
        ((show _ = _ by ring).trans_le (neg_nonpos.2 (hBsV x))))
  have hle : ∀ x ≤ β, U x ≤ Ub x ∧ Vb x ≤ V x := fun x hx =>
    ⟨(h7 x hx).2, by linarith [(h8 x hx).1]⟩
  have hU01 : ∀ x ≤ β, 0 ≤ U x ∧ U x ≤ 1 := fun x hx =>
    ⟨hs.le.trans (h7 x hx).1, (h7 x hx).2.trans (hBU x).2⟩
  have hV01 : ∀ x ≤ β, 0 ≤ V x ∧ V x ≤ 1 := fun x hx =>
    ⟨(hBV x).1.trans (hle x hx).2, by linarith [(h8 x hx).2]⟩
  have hbd := abs_deriv_le_lvDerivBound hd hr ha₀ ha₁ hb₀ hc₁ hc h1 h2 h3 h4 hU01 hV01 h11 h12
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = lvDerivBound d r b c₁ := ⟨_, rfl⟩
  rw [← hD] at hbd ⊢
  have hc0 : 0 < c := hc₁.trans_le hc
  -- the limits at `−∞` exist
  have hmin : ∀ᶠ x in atBot, min x β = x := (eventually_le_atBot β).mono fun x hx =>
    min_eq_left hx
  have hev : ∀ᶠ x in atBot, x ≤ β := eventually_le_atBot β
  obtain ⟨ub, hub⟩ : ∃ ub, Tendsto U atBot (𝓝 ub) := by
    have hanti : Antitone fun x => U (min x β) := fun x y hxy =>
      h9 (min_le_right _ _) (min_le_right _ _) (min_le_min_right β hxy)
    have hbdd : BddAbove (range fun x => U (min x β)) :=
      ⟨1, by rintro _ ⟨x, rfl⟩; exact (hU01 _ (min_le_right _ _)).2⟩
    exact ⟨_, (tendsto_atBot_ciSup hanti hbdd).congr' (hmin.mono fun x hx => by simp [hx])⟩
  obtain ⟨vb, hvb⟩ : ∃ vb, Tendsto V atBot (𝓝 vb) := by
    have hmono : Monotone fun x => V (min x β) := fun x y hxy =>
      h10 (min_le_right _ _) (min_le_right _ _) (min_le_min_right β hxy)
    have hbdd : BddBelow (range fun x => V (min x β)) :=
      ⟨0, by rintro _ ⟨x, rfl⟩; exact (hV01 _ (min_le_right _ _)).1⟩
    exact ⟨_, (tendsto_atBot_ciInf hmono hbdd).congr' (hmin.mono fun x hx => by simp [hx])⟩
  have hub_s : s ≤ ub := ge_of_tendsto hub (hev.mono fun x hx => (h7 x hx).1)
  have hvb_lo : lvVStar a b ≤ vb :=
    le_of_tendsto_of_tendsto hBVlim hvb (hev.mono fun x hx => (hle x hx).2)
  -- the kinetics vanish at the limit
  have hF₁ : ub * (1 - ub - a * vb) = 0 := by
    have hlim : Tendsto (fun x => deriv (deriv U) x + c * deriv U x) atBot
        (𝓝 (-(ub * (1 - ub - a * vb)))) :=
      ((hub.mul ((tendsto_const_nhds.sub hub).sub (hvb.const_mul a))).neg).congr'
        (hev.mono fun x hx => by linarith [h11 x hx])
    have := eq_zero_of_tendsto_deriv_of_bounded_Iic (g := fun x => deriv U x + c * U x)
      (β := β) (M := D + c * 1)
      (fun x _ => (h2 x).hasDerivAt.add (HasDerivAt.const_mul c (h1 x).hasDerivAt)) hlim
      (fun x hx => by
        refine (abs_add_le _ _).trans (add_le_add (hbd x hx).1 ?_)
        rw [abs_mul, abs_of_pos hc0, abs_of_nonneg (hU01 x hx).1]
        exact mul_le_mul_of_nonneg_left (hU01 x hx).2 hc0.le)
    linarith
  have hF₂ : r * vb * (1 - vb - b * ub) = 0 := by
    have hlim : Tendsto (fun x => d * deriv (deriv V) x + c * deriv V x) atBot
        (𝓝 (-(r * vb * (1 - vb - b * ub)))) :=
      (((hvb.const_mul r).mul ((tendsto_const_nhds.sub hvb).sub (hub.const_mul b))).neg).congr'
        (hev.mono fun x hx => by linarith [h12 x hx])
    have := eq_zero_of_tendsto_deriv_of_bounded_Iic (g := fun x => d * deriv V x + c * V x)
      (β := β) (M := d * D + c * 1)
      (fun x _ => (HasDerivAt.const_mul d (h4 x).hasDerivAt).add
        (HasDerivAt.const_mul c (h3 x).hasDerivAt)) hlim
      (fun x hx => by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_pos hd]
          exact mul_le_mul_of_nonneg_left (hbd x hx).2.2.1 hd.le
        · rw [abs_mul, abs_of_pos hc0, abs_of_nonneg (hV01 x hx).1]
          exact mul_le_mul_of_nonneg_left (hV01 x hx).2 hc0.le)
    linarith
  -- identification of the zero
  obtain ⟨e1, e2⟩ := Internal.eq_lvStar_of_reaction_eq_zero (β := b) (L₁ := ub)
    (L₂ := 1 - vb) ha₀ ha₁ hr (hs.trans_le hub_s) (by linarith)
    (by rw [Internal.lvF₁]; linear_combination hF₁)
    (by rw [Internal.lvF₂]; linear_combination -hF₂)
    (fun hb => by linarith [hvpos hb])
  have e2' : vb = lvVStar a b := by linarith
  rw [e1] at hub
  rw [e2'] at hvb
  refine ⟨U, V, ⟨h1, h2, h3, h4, h5, h6, fun x hx => ⟨(h7 x hx).1, ?_⟩,
    fun x hx => ⟨?_, (h8 x hx).2⟩, h9, h10, h11, h12, hbd⟩, hle⟩
  · exact ge_of_tendsto hub ((eventually_le_atBot x).mono fun y hy =>
      h9 (mem_Iic.2 (hy.trans hx)) (mem_Iic.2 hx) hy)
  · exact le_of_tendsto hvb ((eventually_le_atBot x).mono fun y hy =>
      h10 (mem_Iic.2 (hy.trans hx)) (mem_Iic.2 hx) hy)

/-- A positive continuous function with a positive limit at `−∞` is bounded below by a positive
constant on every left half-line. -/
private theorem exists_pos_le_Iic {f : ℝ → ℝ} {L : ℝ} (hf : Continuous f) (hpos : ∀ x, 0 < f x)
    (hlim : Tendsto f atBot (𝓝 L)) (hL : 0 < L) (β : ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∀ x ≤ β, δ ≤ f x := by
  obtain ⟨x₁, hx₁⟩ := eventually_atBot.1 (hlim.eventually (eventually_ge_nhds (half_lt_self hL)))
  rcases le_or_gt β x₁ with h | h
  · exact ⟨L / 2, by positivity, fun x hx => hx₁ x (hx.trans h)⟩
  · obtain ⟨z, -, hz⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 h.le) hf.continuousOn
    refine ⟨min (L / 2) (f z), lt_min (by positivity) (hpos z), fun x hx => ?_⟩
    rcases le_or_gt x x₁ with hxx | hxx
    · exact (min_le_left _ _).trans (hx₁ x hxx)
    · exact (min_le_right _ _).trans (hz ⟨hxx.le, hx⟩)

/-- **Half-line solutions with the layer far from the end point.** If there is an upper pair for
the speed `c ≥ c₁ > 0`, then for every `M` some half-line problem has a solution `(U, V)` on
`(−∞, β]` with `V x = (1 + v⋆)/2` at a point `x ≤ β − M`. -/
theorem exists_isLVHalfLineSol_far (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hb₀ : 0 < b) (hc₁ : 0 < c₁) (hc : c₁ ≤ c) {Ub Vb : ℝ → ℝ}
    (hB : IsLVUpperPair d r a b c Ub Vb) (M : ℝ) :
    ∃ (β s x : ℝ) (U V : ℝ → ℝ), 0 < s ∧
      IsLVHalfLineSol d r a b c (lvDerivBound d r b c₁) β s U V ∧ x ≤ β ∧
      V x = (1 + lvVStar a b) / 2 ∧ M ≤ β - x := by
  obtain ⟨hu0, hu1, hv0, hv1, -⟩ := lvStar_bounds ha₀ ha₁ hb₀
  have hB' := hB
  obtain ⟨hB1, -, hB3, -, hBU, hBV, -, -, hBUlim, hBVlim, hBVtop⟩ := hB'
  obtain ⟨m, hm⟩ := eventually_atTop.1 (hBVtop.eventually
    (lt_mem_nhds (by linarith : (1 + lvVStar a b) / 2 < 1)))
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = m + max M 0 := ⟨_, rfl⟩
  have hmβ : m ≤ β := by rw [hβ]; linarith [le_max_right M 0]
  obtain ⟨δ₁, hδ₁, hδ₁U⟩ := exists_pos_le_Iic hB1.continuous (fun x => (hBU x).1) hBUlim hu0 β
  obtain ⟨δ₂, hδ₂, hδ₂V⟩ := exists_pos_le_Iic (f := fun x => 1 - Vb x)
    (continuous_const.sub hB3.continuous) (fun x => by linarith [(hBV x).2])
    (tendsto_const_nhds.sub hBVlim) (by linarith) β
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = min (1 - a) (min δ₁ (δ₂ / b)) := ⟨_, rfl⟩
  have hs0 : 0 < s := by
    rw [hs]
    exact lt_min (by linarith) (lt_min hδ₁ (div_pos hδ₂ hb₀))
  have hsa : s ≤ 1 - a := hs ▸ min_le_left _ _
  have hs1 : s ≤ δ₁ := hs ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hs2 : s * b ≤ δ₂ := by
    have h1 : s ≤ δ₂ / b := hs ▸ (min_le_right _ _).trans (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_right h1 hb₀.le
    rwa [div_mul_cancel₀ _ hb₀.ne'] at h2
  obtain ⟨U, V, hsol, hle⟩ := exists_isLVHalfLineSol_le_upper hd hr ha₀ ha₁ hb₀ hc₁ hc hB hs0
    hsa (β := β) (fun x hx => hs1.trans (hδ₁U x hx)) (fun x hx => by linarith [hδ₂V x hx])
  -- the point where `V = (1 + v⋆)/2`
  have hlim := (hsol.tendsto_atBot hd hr ha₀ ha₁ hb₀ hs0).2
  obtain ⟨y, hy, hyβ⟩ := ((hlim.eventually (gt_mem_nhds
    (by linarith : lvVStar a b < (1 + lvVStar a b) / 2))).and (eventually_le_atBot β)).exists
  have hcont : ContinuousOn V (Icc y β) := hsol.2.2.1.continuous.continuousOn
  obtain ⟨x, hx, hxV⟩ := intermediate_value_Icc hyβ hcont
    (show (1 + lvVStar a b) / 2 ∈ Icc (V y) (V β) from
      ⟨hy.le, (hm β hmβ).le.trans (hle β le_rfl).2⟩)
  refine ⟨β, s, x, U, V, hs0, hsol, hx.2, hxV, ?_⟩
  have hxm : x < m := by
    by_contra hcon
    have := hm x (not_lt.1 hcon)
    linarith [(hle x hx.2).2]
  rw [hβ]
  linarith [le_max_left M 0]

end ReactionDiffusionLib.Competition.Internal.Wave

end
