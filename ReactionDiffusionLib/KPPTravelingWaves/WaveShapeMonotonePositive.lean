/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.KPPTravelingWaves.TravelingWaveDefs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Compact
import ReactionDiffusionLib.Foundations.LinearODETools.ExpC2SecondDerivTest

/-!
# Shape of an arbitrary KPP travelling wave

Let `Φ` be any wave in the sense of `IsKPPTravelingWave ν c` (a `C²` solution of
`cΦ' + Φ'' + Φ(ν − Φ) = 0` with `Φ(−∞) = ν`, `Φ(+∞) = 0`; no sign or monotonicity is assumed),
with `ν > 0` and `c ≥ 2√ν`. Then (`wave_shape`)

* `0 < Φ < ν` and `Φ' < 0` on `ℝ`;
* `Φ' → 0` at `−∞`.

Proof. `G = e^{cξ}Φ'` satisfies `G' = −e^{cξ}Φ(ν − Φ)`; a one-sided bound on `G'` on a left
half-line and the boundedness of `Φ` bound `Φ'` there (`deriv_le_of_left`), which gives
`Φ' → 0` at `−∞`. `Φ ≤ ν` by the second-derivative test at a maximum. Positivity: with
`μ = c/2`, the quantity `h = Φ' + μΦ` satisfies `h' = −μh + Φ(μ² − ν + Φ)`, hence it cannot
reach `0` while `Φ > 0` (since `μ² ≥ ν`), and `(e^{μξ}Φ)' = e^{μξ}h` keeps `Φ > 0`
(the classical trapping triangle of the phase plane). Then `Φ' ≤ 0` (monotonicity of `G`),
`Φ'² − ν(ν − Φ)²` is nonincreasing with limit `0` at `−∞`, so `(ν − Φ)' ≤ √ν (ν − Φ)`, which
excludes `Φ = ν` at a point; finally `G` is strictly decreasing and `Φ' < 0`.
-/

public section

namespace ReactionDiffusionLib.KPP

open Set Filter Topology Real

/-- A continuous function with finite limits at `±∞` is bounded. -/
theorem abs_le_of_tendsto {f : ℝ → ℝ} (hf : Continuous f) {l₁ l₂ : ℝ}
    (h₁ : Tendsto f atBot (𝓝 l₁)) (h₂ : Tendsto f atTop (𝓝 l₂)) : ∃ M, ∀ x, |f x| ≤ M := by
  obtain ⟨a, ha⟩ := eventually_atBot.1 (h₁.eventually (Metric.ball_mem_nhds l₁ one_pos))
  obtain ⟨b, hb⟩ := eventually_atTop.1 (h₂.eventually (Metric.ball_mem_nhds l₂ one_pos))
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max K (max (|l₁| + 1) (|l₂| + 1)), fun x => ?_⟩
  rcases lt_or_ge x a with hxa | hxa
  · have := ha x hxa.le
    rw [Real.dist_eq] at this
    have := abs_sub_abs_le_abs_sub (f x) l₁
    exact le_max_of_le_right (le_max_of_le_left (by linarith))
  rcases le_or_gt x b with hxb | hxb
  · have := hK x ⟨hxa, hxb⟩
    rw [Real.norm_eq_abs] at this
    exact le_max_of_le_left this
  · have := hb x hxb.le
    rw [Real.dist_eq] at this
    have := abs_sub_abs_le_abs_sub (f x) l₂
    exact le_max_of_le_right (le_max_of_le_right (by linarith))

/-- **Derivative bound on a left half-line.** If `y` is bounded on `(−∞, b]` and
`c y' + y'' ≤ C` there, with `c > 0`, `C ≥ 0`, then `y' ≤ C / c` on `(−∞, b]`. (Otherwise
`e^{cξ}(y' − C/c)` is nonincreasing and positive somewhere, so `y'` is bounded below by a positive
constant to the left of that point, and `y` is unbounded.) -/
theorem deriv_le_of_left {y y' y'' : ℝ → ℝ} {c b C M : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hy : ∀ x, HasDerivAt y (y' x) x) (hy' : ∀ x, HasDerivAt y' (y'' x) x)
    (hM : ∀ x ≤ b, |y x| ≤ M) (hE : ∀ x ≤ b, c * y' x + y'' x ≤ C) :
    ∀ x ≤ b, y' x ≤ C / c := by
  intro x₀ hx₀
  by_contra hcon
  push Not at hcon
  set H : ℝ → ℝ := fun x => exp (c * x) * (y' x - C / c) with hHdef
  have hH : ∀ x, HasDerivAt H (exp (c * x) * (c * y' x + y'' x - C)) x := by
    intro x
    have h1 : HasDerivAt (fun x => exp (c * x)) (exp (c * x) * c) x := by
      simpa using ((hasDerivAt_id x).const_mul c).exp
    have h2 := h1.mul ((hy' x).sub_const (C / c))
    convert h2 using 1
    field_simp
    ring
  have hanti : AntitoneOn H (Iic b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Iic b)
    · exact fun x _ => (hH x).continuousAt.continuousWithinAt
    · exact fun x _ => (hH x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Iic] at hx
      rw [(hH x).deriv]
      have := hE x (le_of_lt hx)
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith)
  set δ := H x₀ with hδdef
  have hδ : 0 < δ := mul_pos (exp_pos _) (by linarith)
  set m := δ * exp (-(c * x₀)) with hmdef
  have hm : 0 < m := mul_pos hδ (exp_pos _)
  have hCc : 0 ≤ C / c := div_nonneg hC hc.le
  have hlow : ∀ x ≤ x₀, m ≤ y' x := by
    intro x hx
    have hHx : δ ≤ H x := hanti (show x ∈ Iic b from hx.trans hx₀)
      (show x₀ ∈ Iic b from hx₀) hx
    have h1 : δ * exp (-(c * x)) ≤ y' x - C / c := by
      have hex : exp (c * x) * exp (-(c * x)) = 1 := by rw [← exp_add]; simp
      have h3 := mul_le_mul_of_nonneg_right hHx (exp_pos (-(c * x))).le
      have e : H x * exp (-(c * x)) = y' x - C / c := by
        simp only [hHdef]; rw [mul_comm (exp (c * x)), mul_assoc, hex, mul_one]
      linarith
    have h2 : exp (-(c * x₀)) ≤ exp (-(c * x)) := exp_le_exp.2 (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left h2 hδ.le]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x₀ hx₀)
  set x₁ := x₀ - (2 * M + 1) / m with hx₁def
  have hpos : 0 < (2 * M + 1) / m := div_pos (by linarith) hm
  have hx₁ : x₁ < x₀ := by linarith
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope y y' hx₁
    (fun x _ => (hy x).continuousAt.continuousWithinAt) (fun x _ => hy x)
  have hmξ : m ≤ y' ξ := hlow ξ hξ.2.le
  rw [hξeq, le_div_iff₀ (by linarith)] at hmξ
  have hx₀x₁ : m * (x₀ - x₁) = 2 * M + 1 := by
    simp only [hx₁def]; field_simp; ring
  have h1 := abs_le.1 (hM x₀ hx₀)
  have h2 := abs_le.1 (hM x₁ (by linarith))
  linarith

/-- Two-sided version of `deriv_le_of_left`: `|c y' + y''| ≤ C` on `(−∞, b]` gives
`|y'| ≤ C / c` there. -/
theorem abs_deriv_le_of_left {y y' y'' : ℝ → ℝ} {c b C M : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hy : ∀ x, HasDerivAt y (y' x) x) (hy' : ∀ x, HasDerivAt y' (y'' x) x)
    (hM : ∀ x ≤ b, |y x| ≤ M) (hE : ∀ x ≤ b, |c * y' x + y'' x| ≤ C) :
    ∀ x ≤ b, |y' x| ≤ C / c := by
  intro x hx
  rw [abs_le]
  constructor
  · have := deriv_le_of_left (y := fun x => -y x) (y' := fun x => -y' x)
      (y'' := fun x => -y'' x) hc hC (fun x => (hy x).neg) (fun x => (hy' x).neg)
      (fun x hx => by simpa only [abs_neg] using hM x hx)
      (fun x hx => by have := (abs_le.1 (hE x hx)).1; linarith) x hx
    linarith
  · exact deriv_le_of_left hc hC hy hy' hM (fun x hx => (abs_le.1 (hE x hx)).2) x hx

/-- At a point where `f` has a positive derivative, `f` takes smaller values just to the left. -/
theorem exists_left_lt_of_hasDerivAt_pos {f : ℝ → ℝ} {d x : ℝ} (hf : HasDerivAt f d x)
    (hd : 0 < d) : ∃ y < x, f y < f x := by
  have hev := (hf.tendsto_slope_zero_left.eventually (lt_mem_nhds hd)).and
    (self_mem_nhdsWithin : Iio (0 : ℝ) ∈ 𝓝[<] 0)
  obtain ⟨t, ht, ht0⟩ := hev.exists
  refine ⟨x + t, by linarith, ?_⟩
  rw [smul_eq_mul] at ht
  by_contra hcon
  push Not at hcon
  have : t⁻¹ * (f (x + t) - f x) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 ht0.le) (by linarith)
  linarith

variable {ν c : ℝ} {Φ : ℝ → ℝ}

/-- A wave is bounded. -/
theorem wave_bdd (hΦ : IsKPPTravelingWave ν c Φ) : ∃ M, ∀ x, |Φ x| ≤ M :=
  abs_le_of_tendsto hΦ.1.continuous hΦ.2.2.1 hΦ.2.2.2

/-- For `c > 0`, the derivative of a wave tends to `0` at `−∞`. -/
theorem wave_deriv_tendsto_atBot (hc : 0 < c) (hΦ : IsKPPTravelingWave ν c Φ) :
    Tendsto (deriv Φ) atBot (𝓝 0) := by
  obtain ⟨M, hM⟩ := wave_bdd hΦ
  obtain ⟨hC2, hode, hbot, -⟩ := hΦ
  obtain ⟨hd1, hd2⟩ := ODE.hasDerivAt_of_contDiff_two hC2
  have hf : Tendsto (fun x => Φ x * (ν - Φ x)) atBot (𝓝 0) := by
    have := hbot.mul ((tendsto_const_nhds : Tendsto (fun _ : ℝ => ν) atBot (𝓝 ν)).sub hbot)
    simpa using this
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨b, hb⟩ := eventually_atBot.1
    (hf.eventually (Metric.ball_mem_nhds 0 (show 0 < c * ε / 2 by positivity)))
  rw [eventually_atBot]
  refine ⟨b, fun x hx => ?_⟩
  have := abs_deriv_le_of_left (C := c * ε / 2) hc (by positivity) hd1 hd2
    (fun x _ => hM x) (fun x hx => ?_) x hx
  · rw [Real.dist_eq, sub_zero]
    have h2 : c * ε / 2 / c = ε / 2 := by field_simp
    rw [h2] at this
    linarith
  · have h := hb x hx
    rw [Real.dist_eq, sub_zero] at h
    have h3 : c * deriv Φ x + deriv (deriv Φ) x = -(Φ x * (ν - Φ x)) := by
      linarith [hode x]
    rw [h3, abs_neg]
    exact h.le

/-- A wave lies below `ν` (second-derivative test at a maximum). -/
theorem wave_le (hν : 0 < ν) (hΦ : IsKPPTravelingWave ν c Φ) : ∀ x, Φ x ≤ ν := by
  obtain ⟨hC2, hode, hbot, htop⟩ := hΦ
  obtain ⟨hd1, hd2⟩ := ODE.hasDerivAt_of_contDiff_two hC2
  intro x₁
  by_contra hcon
  push Not at hcon
  obtain ⟨xm, hxm⟩ := hC2.continuous.exists_forall_ge' x₁ (by
    rw [cocompact_eq_atBot_atTop, eventually_sup]
    exact ⟨(hbot.eventually (gt_mem_nhds hcon)).mono fun x hx => hx.le,
      (htop.eventually (gt_mem_nhds (hν.trans hcon))).mono fun x hx => hx.le⟩)
  have hmax : IsLocalMax Φ xm := Filter.Eventually.of_forall hxm
  have h0 : deriv Φ xm = 0 := hmax.hasDerivAt_eq_zero (hd1 xm)
  have h2 := ODE.deriv2_nonneg_of_isLocalMin (y := fun x => -Φ x)
    (y' := fun x => -deriv Φ x) (fun x => (hd1 x).neg) (hd2 xm).neg hmax.neg
  have hode' := hode xm
  rw [h0] at hode'
  have h3 : ν < Φ xm := hcon.trans_le (hxm x₁)
  have h4 : 0 < Φ xm * (Φ xm - ν) := mul_pos (by linarith) (by linarith)
  linarith

/-- A wave with `c ≥ 2√ν` is positive: `h = Φ' + (c/2)Φ` stays positive while `Φ > 0`, and
`(e^{cξ/2}Φ)' = e^{cξ/2}h`. -/
theorem wave_pos (hν : 0 < ν) (hc : 2 * Real.sqrt ν ≤ c) (hΦ : IsKPPTravelingWave ν c Φ) :
    ∀ x, 0 < Φ x := by
  have hs := Real.sqrt_pos.2 hν
  have hsq := Real.sq_sqrt hν.le
  have hc0 : 0 < c := by linarith
  have hdb := wave_deriv_tendsto_atBot hc0 hΦ
  obtain ⟨hC2, hode, hbot, -⟩ := hΦ
  obtain ⟨hd1, hd2⟩ := ODE.hasDerivAt_of_contDiff_two hC2
  have hc1 : Continuous (deriv Φ) := (show ContDiff ℝ 1 (deriv Φ) from hC2.deriv').continuous
  have hcont := hC2.continuous
  set μ := c / 2 with hμdef
  have hμ : 0 < μ := by positivity
  have hμν : ν ≤ μ ^ 2 := by nlinarith
  set h : ℝ → ℝ := fun x => deriv Φ x + μ * Φ x with hhdef
  have hh : ∀ x, HasDerivAt h (-μ * h x + Φ x * (μ ^ 2 - ν + Φ x)) x := by
    intro x
    have := (hd2 x).add ((hd1 x).const_mul μ)
    convert this using 1
    simp only [hhdef, hμdef]
    linear_combination (-1 : ℝ) * hode x
  have hhcont : Continuous h := hc1.add (continuous_const.mul hcont)
  by_contra hcon
  push Not at hcon
  obtain ⟨x₁, hx₁⟩ := hcon
  set T := {x | Φ x ≤ 0 ∨ h x ≤ 0} with hTdef
  have hlim : Tendsto h atBot (𝓝 (0 + μ * ν)) := hdb.add (hbot.const_mul μ)
  have hμν0 : 0 < 0 + μ * ν := by positivity
  obtain ⟨B, hB⟩ := eventually_atBot.1
    ((hbot.eventually (lt_mem_nhds hν)).and (hlim.eventually (lt_mem_nhds hμν0)))
  have hTbdd : BddBelow T := ⟨B, fun t ht => by
    by_contra hlt
    push Not at hlt
    obtain ⟨h1, h2⟩ := hB t hlt.le
    rcases ht with ht | ht <;> linarith⟩
  have hTne : T.Nonempty := ⟨x₁, Or.inl hx₁⟩
  have hTclosed : IsClosed T :=
    (isClosed_le hcont continuous_const).union (isClosed_le hhcont continuous_const)
  set ξ := sInf T with hξdef
  have hξT : ξ ∈ T := hTclosed.csInf_mem hTne hTbdd
  have hleft : ∀ x < ξ, 0 < Φ x ∧ 0 < h x := fun x hx => by
    have hxT : x ∉ T := fun hxT => (csInf_le hTbdd hxT).not_gt hx
    simp only [hTdef, mem_ofPred_eq, not_or, not_le] at hxT
    exact hxT
  -- `e^{μξ}Φ` is nondecreasing on `(−∞, ξ]`
  set K : ℝ → ℝ := fun x => exp (μ * x) * Φ x with hKdef
  have hK : ∀ x, HasDerivAt K (exp (μ * x) * h x) x := by
    intro x
    have h1 : HasDerivAt (fun x => exp (μ * x)) (exp (μ * x) * μ) x := by
      simpa using ((hasDerivAt_id x).const_mul μ).exp
    convert h1.mul (hd1 x) using 1
    simp only [hhdef]
    ring
  have hKmono : MonotoneOn K (Iic ξ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic ξ)
    · exact fun x _ => (hK x).continuousAt.continuousWithinAt
    · exact fun x _ => (hK x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Iic] at hx
      rw [(hK x).deriv]
      exact mul_nonneg (exp_pos _).le (hleft x hx).2.le
  have hΦξ : 0 < Φ ξ := by
    have h1 := hKmono (show ξ - 1 ∈ Iic ξ by simp) (show ξ ∈ Iic ξ from le_rfl) (by linarith)
    have h2 : 0 < K (ξ - 1) := mul_pos (exp_pos _) (hleft (ξ - 1) (by linarith)).1
    have h3 : 0 < K ξ := h2.trans_le h1
    simp only [hKdef] at h3
    exact pos_of_mul_pos_right h3 (exp_pos _).le
  have hhξ : h ξ ≤ 0 := by
    rcases hξT with h1 | h1
    · linarith
    · exact h1
  have hd : 0 < -μ * h ξ + Φ ξ * (μ ^ 2 - ν + Φ ξ) := by
    have h1 : 0 ≤ -μ * h ξ := by nlinarith
    have h2 : 0 < Φ ξ * (μ ^ 2 - ν + Φ ξ) := mul_pos hΦξ (by linarith)
    linarith
  obtain ⟨y, hy, hyl⟩ := exists_left_lt_of_hasDerivAt_pos (hh ξ) hd
  have := (hleft y hy).2
  linarith

/-- A wave with `c > 0` and `0 < Φ ≤ ν` is nonincreasing. -/
theorem wave_deriv_nonpos (hc : 0 < c) (hΦ : IsKPPTravelingWave ν c Φ) (hpos : ∀ x, 0 < Φ x)
    (hle : ∀ x, Φ x ≤ ν) : ∀ x, deriv Φ x ≤ 0 := by
  obtain ⟨M, hM⟩ := wave_bdd hΦ
  obtain ⟨hC2, hode, -, -⟩ := hΦ
  obtain ⟨hd1, hd2⟩ := ODE.hasDerivAt_of_contDiff_two hC2
  intro x
  have := deriv_le_of_left (C := 0) (b := x) hc le_rfl hd1 hd2 (fun y _ => hM y) (fun y _ => by
    have h1 := hode y
    have h2 : 0 ≤ Φ y * (ν - Φ y) := mul_nonneg (hpos y).le (by linarith [hle y])
    linarith) x le_rfl
  simpa using this

/-- A wave with `c > 0`, `0 < Φ ≤ ν` and `Φ' ≤ 0` lies strictly below `ν`:
`Φ'² − ν(ν − Φ)²` is nonincreasing with limit `0` at `−∞`. -/
theorem wave_lt (hν : 0 < ν) (hc : 0 < c) (hΦ : IsKPPTravelingWave ν c Φ)
    (hle : ∀ x, Φ x ≤ ν) (hmono : ∀ x, deriv Φ x ≤ 0) : ∀ x, Φ x < ν := by
  have hdb := wave_deriv_tendsto_atBot hc hΦ
  obtain ⟨hC2, hode, hbot, htop⟩ := hΦ
  obtain ⟨hd1, hd2⟩ := ODE.hasDerivAt_of_contDiff_two hC2
  set s := Real.sqrt ν with hsdef
  have hs := Real.sqrt_pos.2 hν
  have hsq : s ^ 2 = ν := Real.sq_sqrt hν.le
  set E : ℝ → ℝ := fun x => deriv Φ x ^ 2 - ν * (ν - Φ x) ^ 2 with hEdef
  have hE : ∀ x, HasDerivAt E
      (2 * deriv Φ x * deriv (deriv Φ) x + 2 * ν * (ν - Φ x) * deriv Φ x) x := by
    intro x
    have h1 := (hd2 x).pow 2
    have h2 := (((hasDerivAt_const x ν).sub (hd1 x)).pow 2).const_mul ν
    convert h1.sub h2 using 1
    simp
    ring
  have hEanti : Antitone E := by
    apply antitone_of_deriv_nonpos (fun x => (hE x).differentiableAt)
    intro x
    rw [(hE x).deriv]
    have h1 := hode x
    have h2 := hmono x
    have h3 : deriv (deriv Φ) x = -c * deriv Φ x - Φ x * (ν - Φ x) := by linarith
    rw [h3]
    have h4 : 0 ≤ deriv Φ x ^ 2 := sq_nonneg _
    have h5 : deriv Φ x * (ν - Φ x) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h2 (sq_nonneg _)
    nlinarith
  have hElim : Tendsto E atBot (𝓝 0) := by
    have hb0 := (tendsto_const_nhds : Tendsto (fun _ : ℝ => ν) atBot (𝓝 ν)).sub hbot
    have := (hdb.pow 2).sub ((hb0.pow 2).const_mul ν)
    simpa using this
  have hEle : ∀ x, E x ≤ 0 := fun x =>
    ge_of_tendsto hElim (eventually_atBot.2 ⟨x, fun a ha => hEanti ha⟩)
  have hw : ∀ x, -deriv Φ x ≤ s * (ν - Φ x) := by
    intro x
    by_contra hcon
    push Not at hcon
    have h1 := hEle x
    simp only [hEdef] at h1
    have h2 : 0 ≤ s * (ν - Φ x) := mul_nonneg hs.le (by linarith [hle x])
    have h3 : (s * (ν - Φ x)) ^ 2 < (-deriv Φ x) ^ 2 := by
      exact pow_lt_pow_left₀ hcon h2 (by norm_num)
    nlinarith
  set K : ℝ → ℝ := fun x => exp (-(s * x)) * (ν - Φ x) with hKdef
  have hK : ∀ x, HasDerivAt K (exp (-(s * x)) * (-deriv Φ x - s * (ν - Φ x))) x := by
    intro x
    have h1 : HasDerivAt (fun x => exp (-(s * x))) (exp (-(s * x)) * (-s)) x := by
      simpa using ((hasDerivAt_id x).const_mul s).neg.exp
    convert h1.mul ((hd1 x).const_sub ν) using 1
    ring
  have hKanti : Antitone K := by
    apply antitone_of_deriv_nonpos (fun x => (hK x).differentiableAt)
    intro x
    rw [(hK x).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith [hw x])
  intro x₀
  by_contra hcon
  push Not at hcon
  have hx₀ : Φ x₀ = ν := le_antisymm (hle x₀) hcon
  obtain ⟨x, hx1, hx2⟩ :=
    ((htop.eventually (gt_mem_nhds hν)).and (eventually_ge_atTop x₀)).exists
  have h1 := hKanti hx2
  simp only [hKdef, hx₀, sub_self, mul_zero] at h1
  have h2 : 0 < exp (-(s * x)) * (ν - Φ x) := mul_pos (exp_pos _) (by linarith)
  linarith

/-- **Shape of a KPP wave.** For `ν > 0` and `c ≥ 2√ν`, every wave in the sense of
`IsKPPTravelingWave ν c` satisfies `0 < Φ < ν`, `Φ' < 0`, and `Φ' → 0` at `−∞`. -/
theorem wave_shape (hν : 0 < ν) (hc : 2 * Real.sqrt ν ≤ c) (hΦ : IsKPPTravelingWave ν c Φ) :
    (∀ x, 0 < Φ x ∧ Φ x < ν) ∧ (∀ x, deriv Φ x < 0) ∧ Tendsto (deriv Φ) atBot (𝓝 0) := by
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have hpos := wave_pos hν hc hΦ
  have hle := wave_le hν hΦ
  have hmono := wave_deriv_nonpos hc0 hΦ hpos hle
  have hlt := wave_lt hν hc0 hΦ hle hmono
  refine ⟨fun x => ⟨hpos x, hlt x⟩, ?_, wave_deriv_tendsto_atBot hc0 hΦ⟩
  obtain ⟨hC2, hode, -, -⟩ := hΦ
  obtain ⟨hd1, hd2⟩ := ODE.hasDerivAt_of_contDiff_two hC2
  set G : ℝ → ℝ := fun x => exp (c * x) * deriv Φ x with hGdef
  have hG : ∀ x, HasDerivAt G (-(exp (c * x) * (Φ x * (ν - Φ x)))) x := by
    intro x
    have h1 : HasDerivAt (fun x => exp (c * x)) (exp (c * x) * c) x := by
      simpa using ((hasDerivAt_id x).const_mul c).exp
    convert h1.mul (hd2 x) using 1
    linear_combination (-exp (c * x)) * hode x
  have hGanti : StrictAnti G := by
    apply strictAnti_of_deriv_neg
    intro x
    rw [(hG x).deriv]
    have := mul_pos (exp_pos (c * x)) (mul_pos (hpos x) (sub_pos.2 (hlt x)))
    linarith
  intro x
  by_contra hcon
  push Not at hcon
  have h1 := hGanti (show x - 1 < x by linarith)
  have h2 : 0 ≤ G x := mul_nonneg (exp_pos _).le hcon
  have h3 : 0 < G (x - 1) := h2.trans_lt h1
  have h4 := hmono (x - 1)
  have h5 : G (x - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le h4
  linarith

end ReactionDiffusionLib.KPP
