/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.LinearODETools.LogisticODESolution
public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.MildComPrinPositivity
public import ReactionDiffusionLib.Foundations.HeatKernelDuhamel.GaussianExpMoments

/-!
# Upper heat bound, decay at `+∞` and the far-left lower bound

Bounds for a solution `IsCauchySol g s n₀ n` of
`n_t − n_xx = n(g(x − s(t)) − n)`, `n(0) = n₀`, with `0 ≤ g ≤ 1`, `0 ≤ n₀ ≤ 1`.

* `cauchy_le_exp_heatConv`: `n(t, x) ≤ e^{t} ∫ G(t, x − z) n₀(z) dz` for `t > 0`
  (from `duhamel_exp_shift` with `L = −1`: `n(g − n) − n ≤ 0`).
* `cauchy_le_exp_linear`, `cauchy_le_gaussian`: if moreover `n₀ = 0` on `[x₀, ∞)`, then
  `n(t, x) ≤ exp((1 + λ²) t − λ (x − x₀))` for every `λ ≥ 0`, hence the Gaussian bound
  `n(t, x) ≤ exp(t − (x − x₀)²/(4t))` for `x ≥ x₀`.
* `cauchy_tendsto_zero_atTop`: `n(t, x) → 0` as `x → +∞`, for each `t > 0`.
* `cauchy_levelSet_bddAbove`: `{x | κ ≤ n(t, x)}` is bounded above (by `x₀ + 2t − ln κ`) for
  `κ > 0`.
* `cauchy_ge_logistic_farLeft`, `cauchy_levelSet_nonempty`: a logistic subsolution
  `ρ(t) G_t ∗ 1_{(−∞, X]}` gives `n(t, x) ≥ ρ(t)(1 − e^{t + x − X})` when `g ≥ κ' > 0` and `n₀ ≥ c`
  on `(−∞, X]`, where `ρ' = ρ(κ' − ρ)`, `ρ(0) = c`; hence `{x | κ ≤ n(t, x)}` is nonempty for
  `κ < κ'`, `t` large.

Only the fields `duhamel`, `nonneg`, `le_one` of `IsCauchySol` are used, and `strong`
(through `cauchy_continuousOn`) for the measurability of `n` on `t > 0`.
-/

public section

namespace ReactionDiffusionLib.Cauchy

open Set Filter Topology MeasureTheory ReactionDiffusionLib.Heat ReactionDiffusionLib.ODE

/-- The heat kernel `heatKernel` is the kernel `heatKernel` (same formula). -/
private lemma dec_hk_eq (t w : ℝ) : heatKernel t w = heatKernel t w := rfl

/-- The truncation `1_{t > 0} n` of a solution takes values in `[0, 1]`. -/
private lemma dec_indicator_mem {g s n₀ : ℝ → ℝ} {n : ℝ × ℝ → ℝ} (hn : IsCauchySol g s n₀ n)
    (q : ℝ × ℝ) :
    0 ≤ (Ioi 0 ×ˢ univ).indicator n q ∧ (Ioi 0 ×ˢ univ).indicator n q ≤ 1 := by
  by_cases hq : q ∈ (Ioi (0 : ℝ) ×ˢ univ)
  · rw [Set.indicator_of_mem hq]
    have hq' : 0 < q.1 := by simpa using hq
    exact ⟨hn.nonneg q.1 q.2 hq', hn.le_one q.1 q.2 hq'⟩
  · rw [Set.indicator_of_notMem hq]; exact ⟨le_rfl, zero_le_one⟩

/-- On `t > 0` the truncation `1_{t > 0} n` is `n`. -/
private lemma dec_indicator_pos {n : ℝ × ℝ → ℝ} {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (Ioi 0 ×ˢ univ).indicator n (t, x) = n (t, x) :=
  Set.indicator_of_mem (by simpa using ht) _

/-! ## The upper heat bound -/

/-- **Upper heat bound** `n(t, x) ≤ e^{t} ∫ G(t, x − z) n₀(z) dz` for `t > 0`, when
`0 ≤ g ≤ 1` and `0 ≤ n₀ ≤ 1` (from `duhamel_exp_shift` with `L = −1`: `n(g − n) − n ≤ 0`). -/
theorem cauchy_le_exp_heatConv {g s n₀ : ℝ → ℝ} {n : ℝ × ℝ → ℝ}
    (hg : Measurable g) (hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1) (hs : ContinuousOn s (Ioi 0))
    (hn₀ : Measurable n₀) (hn₀01 : ∀ x, 0 ≤ n₀ x ∧ n₀ x ≤ 1) (hn : IsCauchySol g s n₀ n)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    n (t, x) ≤ Real.exp t * heatConv t n₀ x := by
  have hgC : ∀ y, |g y| ≤ 1 := fun y => by
    rw [abs_of_nonneg (hg01 y).1]; exact (hg01 y).2
  have hn₀C : ∀ x, |n₀ x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (hn₀01 x).1]; exact (hn₀01 x).2
  obtain ⟨hmm, hFm, hmM, hFM, hn₀M, hD⟩ := cauchy_indicator_duhamel hg hgC hs hn₀ hn₀C hn
  set Q : Set (ℝ × ℝ) := Ioi 0 ×ˢ univ with hQ
  have h := duhamel_exp_shift (-1) hmm hmM hn₀ hn₀M hFm hFM hD ht x
  rw [dec_indicator_pos ht] at h
  rw [h]
  have hint : ∫ τ in (0 : ℝ)..t, Real.exp (-(-1 * (t - τ))) *
      ∫ z, heatKernel (t - τ) (x - z) *
        (Q.indicator n (τ, z) * (g (z - (Ioi (0 : ℝ)).indicator s τ) - Q.indicator n (τ, z)) +
          -1 * Q.indicator n (τ, z)) ≤ 0 := by
    have h0 : 0 ≤ ∫ τ in (0 : ℝ)..t, -(Real.exp (-(-1 * (t - τ))) *
        ∫ z, heatKernel (t - τ) (x - z) *
          (Q.indicator n (τ, z) * (g (z - (Ioi (0 : ℝ)).indicator s τ) - Q.indicator n (τ, z)) +
            -1 * Q.indicator n (τ, z))) := by
      refine intervalIntegral.integral_nonneg ht.le fun τ _ => ?_
      rw [neg_nonneg]
      refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (integral_nonpos fun z => ?_)
      refine mul_nonpos_of_nonneg_of_nonpos (Heat.heatKernel_nonneg _ _) ?_
      have h1 := dec_indicator_mem hn (τ, z)
      have h2 := hg01 (z - (Ioi (0 : ℝ)).indicator s τ)
      nlinarith [h1.1, h1.2, h2.2]
    rw [intervalIntegral.integral_neg] at h0
    linarith
  have he : Real.exp (-(-1 * t)) = Real.exp t := by ring_nf
  rw [he]
  linarith

/-! ## Exponential and Gaussian bounds at fixed times -/

/-- `∫ G(t, x − z) e^{λ(x₀ − z)} dz = e^{λ²t + λ(x₀ − x)}` (completing the square). -/
lemma dec_conv_exp {t : ℝ} (ht : 0 < t) (lam x x₀ : ℝ) :
    ∫ z, heatKernel t (x - z) * Real.exp (lam * (x₀ - z)) =
      Real.exp (lam ^ 2 * t + lam * (x₀ - x)) := by
  have h := integral_heatKernel_sub_mul_exp ht x (-lam)
  have hpt : ∀ z, heatKernel t (x - z) * Real.exp (lam * (x₀ - z)) =
      Real.exp (lam * (x₀ - x)) * (heatKernel t (z - x) * Real.exp (-lam * (z - x))) := by
    intro z
    rw [← Heat.heatKernel_neg, neg_sub, dec_hk_eq, mul_left_comm, ← Real.exp_add]
    congr 2; ring
  simp_rw [hpt]
  rw [integral_const_mul, h, ← Real.exp_add, neg_sq]
  congr 1; ring

/-- `z ↦ G(t, x − z) e^{λ(x₀ − z)}` is integrable. -/
lemma dec_integrable_exp {t : ℝ} (ht : 0 < t) (lam x x₀ : ℝ) :
    Integrable (fun z => heatKernel t (x - z) * Real.exp (lam * (x₀ - z))) := by
  have h := (integrable_heatKernel_sub_mul_exp ht x (-lam)).const_mul (Real.exp (lam * (x₀ - x)))
  refine h.congr (Eventually.of_forall fun z => ?_)
  simp only
  rw [← Heat.heatKernel_neg, neg_sub, dec_hk_eq, mul_left_comm, ← Real.exp_add]
  congr 2; ring

/-- **Exponential bound at fixed times** if `0 ≤ g ≤ 1`, `0 ≤ n₀ ≤ 1` and `n₀ = 0` on
`[x₀, ∞)`, then `n(t, x) ≤ exp((1 + λ²)t − λ(x − x₀))` for every `λ ≥ 0` and `t > 0`. -/
theorem cauchy_le_exp_linear {g s n₀ : ℝ → ℝ} {n : ℝ × ℝ → ℝ} {x₀ : ℝ}
    (hg : Measurable g) (hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1) (hs : ContinuousOn s (Ioi 0))
    (hn₀ : Measurable n₀) (hn₀01 : ∀ x, 0 ≤ n₀ x ∧ n₀ x ≤ 1)
    (hzero : ∀ x, x₀ ≤ x → n₀ x = 0) (hn : IsCauchySol g s n₀ n)
    {lam : ℝ} (hlam : 0 ≤ lam) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    n (t, x) ≤ Real.exp ((1 + lam ^ 2) * t - lam * (x - x₀)) := by
  have hn₀C : ∀ x, |n₀ x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (hn₀01 x).1]; exact (hn₀01 x).2
  refine (cauchy_le_exp_heatConv hg hg01 hs hn₀ hn₀01 hn ht x).trans ?_
  unfold heatConv
  have hle : ∫ z, heatKernel t (x - z) * n₀ z ≤
      ∫ z, heatKernel t (x - z) * Real.exp (lam * (x₀ - z)) := by
    refine integral_mono (integrable_heatKernel_mul t x hn₀.aestronglyMeasurable hn₀C)
      (dec_integrable_exp ht lam x x₀) fun z => ?_
    refine mul_le_mul_of_nonneg_left ?_ (Heat.heatKernel_nonneg _ _)
    rcases le_or_gt x₀ z with hz | hz
    · rw [hzero z hz]; exact (Real.exp_pos _).le
    · exact (hn₀01 z).2.trans (Real.one_le_exp (mul_nonneg hlam (by linarith)))
  rw [dec_conv_exp ht] at hle
  calc Real.exp t * ∫ z, heatKernel t (x - z) * n₀ z
      ≤ Real.exp t * Real.exp (lam ^ 2 * t + lam * (x₀ - x)) :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = Real.exp ((1 + lam ^ 2) * t - lam * (x - x₀)) := by
        rw [← Real.exp_add]; congr 1; ring

/-- **Gaussian bound at fixed times** ("the Gaussian upper bound obtained from
`n_t − n_xx ≤ n`"): under the hypotheses of `cauchy_le_exp_linear`,
`n(t, x) ≤ exp(t − (x − x₀)²/(4t))` for `x ≥ x₀`, `t > 0`. -/
theorem cauchy_le_gaussian {g s n₀ : ℝ → ℝ} {n : ℝ × ℝ → ℝ} {x₀ : ℝ}
    (hg : Measurable g) (hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1) (hs : ContinuousOn s (Ioi 0))
    (hn₀ : Measurable n₀) (hn₀01 : ∀ x, 0 ≤ n₀ x ∧ n₀ x ≤ 1)
    (hzero : ∀ x, x₀ ≤ x → n₀ x = 0) (hn : IsCauchySol g s n₀ n)
    {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : x₀ ≤ x) :
    n (t, x) ≤ Real.exp (t - (x - x₀) ^ 2 / (4 * t)) := by
  have h := cauchy_le_exp_linear hg hg01 hs hn₀ hn₀01 hzero hn
    (lam := (x - x₀) / (2 * t)) (div_nonneg (by linarith) (by positivity)) ht x
  convert h using 2
  field_simp
  ring

/-- **Decay at `+∞`** under the hypotheses of `cauchy_le_exp_linear`, `n(t, x) → 0` as
`x → +∞`, for each `t > 0`. -/
theorem cauchy_tendsto_zero_atTop {g s n₀ : ℝ → ℝ} {n : ℝ × ℝ → ℝ} {x₀ : ℝ}
    (hg : Measurable g) (hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1) (hs : ContinuousOn s (Ioi 0))
    (hn₀ : Measurable n₀) (hn₀01 : ∀ x, 0 ≤ n₀ x ∧ n₀ x ≤ 1)
    (hzero : ∀ x, x₀ ≤ x → n₀ x = 0) (hn : IsCauchySol g s n₀ n)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun x => n (t, x)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun x => Real.exp ((1 + 1 ^ 2) * t - 1 * (x - x₀))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have h1 : Tendsto (fun x : ℝ => ((1 + 1 ^ 2) * t + x₀) + -x) atTop atBot :=
      tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot
    exact h1.congr fun x => by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun x => hn.nonneg t x ht) (fun x => ?_)
  exact cauchy_le_exp_linear hg hg01 hs hn₀ hn₀01 hzero hn zero_le_one ht x

/-- Points of `{x | κ ≤ n(t, x)}` satisfy `x ≤ x₀ + 2t − ln κ` (`κ > 0`, `t > 0`). -/
private theorem dec_le_of_mem {g s n₀ : ℝ → ℝ} {n : ℝ × ℝ → ℝ} {x₀ κ : ℝ}
    (hg : Measurable g) (hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1) (hs : ContinuousOn s (Ioi 0))
    (hn₀ : Measurable n₀) (hn₀01 : ∀ x, 0 ≤ n₀ x ∧ n₀ x ≤ 1)
    (hzero : ∀ x, x₀ ≤ x → n₀ x = 0) (hn : IsCauchySol g s n₀ n) (hκ : 0 < κ)
    {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : κ ≤ n (t, x)) :
    x ≤ x₀ + 2 * t - Real.log κ := by
  have h := hx.trans (cauchy_le_exp_linear hg hg01 hs hn₀ hn₀01 hzero hn zero_le_one ht x)
  have := (Real.log_le_iff_le_exp hκ).2 h
  linarith

/-- `n(t, x) < κ` for `x > x₀ + 2t − ln κ` (`κ > 0`, `t > 0`). -/
theorem cauchy_lt_of_gt {g s n₀ : ℝ → ℝ} {n : ℝ × ℝ → ℝ} {x₀ κ : ℝ}
    (hg : Measurable g) (hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1) (hs : ContinuousOn s (Ioi 0))
    (hn₀ : Measurable n₀) (hn₀01 : ∀ x, 0 ≤ n₀ x ∧ n₀ x ≤ 1)
    (hzero : ∀ x, x₀ ≤ x → n₀ x = 0) (hn : IsCauchySol g s n₀ n) (hκ : 0 < κ)
    {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : x₀ + 2 * t - Real.log κ < x) :
    n (t, x) < κ := by
  by_contra h
  have := dec_le_of_mem hg hg01 hs hn₀ hn₀01 hzero hn hκ ht (not_lt.1 h)
  linarith

/-- **The level set is bounded above** `{x | κ ≤ n(t, x)}` is bounded above for `κ > 0`,
`t > 0`. -/
theorem cauchy_levelSet_bddAbove {g s n₀ : ℝ → ℝ} {n : ℝ × ℝ → ℝ} {x₀ κ : ℝ}
    (hg : Measurable g) (hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1) (hs : ContinuousOn s (Ioi 0))
    (hn₀ : Measurable n₀) (hn₀01 : ∀ x, 0 ≤ n₀ x ∧ n₀ x ≤ 1)
    (hzero : ∀ x, x₀ ≤ x → n₀ x = 0) (hn : IsCauchySol g s n₀ n) (hκ : 0 < κ)
    {t : ℝ} (ht : 0 < t) :
    BddAbove {x | κ ≤ n (t, x)} :=
  ⟨x₀ + 2 * t - Real.log κ, fun _ hx => dec_le_of_mem hg hg01 hs hn₀ hn₀01 hzero hn hκ ht hx⟩

/-! ## A logistic subsolution: the far-left lower bound -/

/-- The heat convolution `P(t, x) = ∫ G(t, x − z) 1_{z ≤ X} dz` satisfies `0 ≤ P ≤ 1`. -/
private lemma dec_P_mem (t x X : ℝ) :
    0 ≤ heatConv t ((Iic X).indicator fun _ => (1 : ℝ)) x ∧
      heatConv t ((Iic X).indicator fun _ => (1 : ℝ)) x ≤ 1 := by
  have hb : ∀ z, |(Iic X).indicator (fun _ => (1 : ℝ)) z| ≤ 1 := fun z => by
    by_cases hz : z ∈ Iic X <;> simp [Set.indicator, hz]
  refine ⟨integral_nonneg fun z => mul_nonneg (Heat.heatKernel_nonneg _ _) ?_,
    (abs_le.1 (dh_conv_abs_le t x hb)).2⟩
  by_cases hz : z ∈ Iic X <;> simp [Set.indicator, hz]

/-- `P(t, x) ≥ 1 − e^{t + x − X}` for `t > 0`. -/
private lemma dec_P_ge {t : ℝ} (ht : 0 < t) (x X : ℝ) :
    1 - Real.exp (t + x - X) ≤ heatConv t ((Iic X).indicator fun _ => (1 : ℝ)) x := by
  have hb : ∀ z, |(Iic X).indicator (fun _ => (1 : ℝ)) z| ≤ 1 := fun z => by
    by_cases hz : z ∈ Iic X <;> simp [Set.indicator, hz]
  have hm : Measurable ((Iic X).indicator fun _ => (1 : ℝ)) :=
    measurable_const.indicator measurableSet_Iic
  have i1 := Heat.integrable_heatKernel_sub ht x
  have i2 := dec_integrable_exp ht (-1) x X
  have hval : ∫ z, (heatKernel t (x - z) - heatKernel t (x - z) * Real.exp (-1 * (X - z))) =
      1 - Real.exp (t + x - X) := by
    rw [integral_sub i1 i2, Heat.integral_heatKernel_sub ht, dec_conv_exp ht]
    congr 2; ring
  rw [← hval]
  refine integral_mono (i1.sub i2) (integrable_heatKernel_mul t x hm.aestronglyMeasurable hb)
    fun z => ?_
  simp only
  rw [← mul_one_sub]
  refine mul_le_mul_of_nonneg_left ?_ (Heat.heatKernel_nonneg _ _)
  by_cases hz : z ≤ X
  · simp [Set.indicator, hz, (Real.exp_pos _).le]
  · have : 1 ≤ Real.exp (-1 * (X - z)) := Real.one_le_exp (by linarith [not_le.1 hz])
    simp [Set.indicator, hz]
    linarith

/-- The convolution `(t, x) ↦ G_t ∗ 1_{(−∞, X]}(x)` is measurable on the plane. -/
private lemma dec_P_measurable (X : ℝ) :
    Measurable (fun q : ℝ × ℝ => heatConv q.1 ((Iic X).indicator fun _ => (1 : ℝ)) q.2) := by
  have hφm : Measurable ((Iic X).indicator fun _ => (1 : ℝ)) :=
    measurable_const.indicator measurableSet_Iic
  have h : Measurable (fun p : (ℝ × ℝ) × ℝ =>
      heatKernel p.1.1 (p.1.2 - p.2) * (Iic X).indicator (fun _ => (1 : ℝ)) p.2) := by
    fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

/-- The Duhamel formula of `u = ρ(t) G_t ∗ 1_{(−∞, X]}` with source
`ρ(κ' − ρ) G_t ∗ 1_{(−∞, X]}` and datum `c 1_{(−∞, X]}`. -/
private lemma dec_rhoP_duhamel {k c X : ℝ} (hc : 0 < c) (hck : c ≤ k) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    logisticSol k c t * heatConv t ((Iic X).indicator fun _ => (1 : ℝ)) x =
      heatConv t (fun z => c * (Iic X).indicator (fun _ => (1 : ℝ)) z) x +
        duhamelTerm (fun q => logisticSol k c q.1 * (k - logisticSol k c q.1) *
          heatConv q.1 ((Iic X).indicator fun _ => (1 : ℝ)) q.2) t x := by
  set φ : ℝ → ℝ := (Iic X).indicator fun _ => (1 : ℝ) with hφ
  have hφm : Measurable φ := measurable_const.indicator measurableSet_Iic
  have hφb : ∀ z, |φ z| ≤ 1 := fun z => by
    by_cases hz : z ∈ Iic X <;> simp [hφ, hz]
  set ρ := logisticSol k c with hρ
  have hρc : Continuous ρ := continuous_logisticSol hc hck
  have h1 : heatConv t (fun z => c * φ z) x = c * heatConv t φ x := by
    unfold heatConv
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only; ring
  have h2 : duhamelTerm (fun q => ρ q.1 * (k - ρ q.1) * heatConv q.1 φ q.2) t x =
      ∫ τ in (0 : ℝ)..t, ρ τ * (k - ρ τ) * heatConv t φ x := by
    unfold duhamelTerm
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(MeasureTheory.Measure.ae_ne MeasureTheory.volume) t] with τ hτt hτ
    rw [uIoc_of_le ht.le] at hτ
    have hτ' : τ < t := lt_of_le_of_ne hτ.2 hτt
    have := heatConv_heatConv (sub_pos.2 hτ') hτ.1 x hφm hφb
    rw [sub_add_cancel] at this
    rw [← this, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only; ring
  have h3 : ∫ τ in (0 : ℝ)..t, ρ τ * (k - ρ τ) * heatConv t φ x =
      (ρ t - ρ 0) * heatConv t φ x := by
    rw [intervalIntegral.integral_mul_const]
    congr 1
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ => hasDerivAt_logisticSol hc hck τ) ?_
    exact (hρc.mul (continuous_const.sub hρc)).intervalIntegrable _ _
  rw [h1, h2, h3, hρ, logisticSol_zero hc hck]
  ring

/-- **Logistic subsolution** (far-left lower bound): if `κ' ≤ g ≤ 1` with `κ' > 0`, and
`n₀ ≥ c > 0` on `(−∞, X]` with `c ≤ κ'`, then `ρ(t) G_t ∗ 1_{(−∞, X]} ≤ n(t, ·)` for `t > 0`,
where `ρ = logisticSol κ' c` solves `ρ' = ρ(κ' − ρ)`, `ρ(0) = c`. The function
`ρ(t) G_t ∗ 1_{(−∞, X]}` satisfies the Duhamel formula with source
`ρ(κ' − ρ) G_t ∗ 1_{(−∞,X]}`, which is at most `u(κ' − u)` for `u = ρ G_t ∗ 1_{(−∞,X]}`;
`mild_comparison_from_zero` with `L = 2`, `K = 3` concludes. -/
private theorem dec_hair_lower_P {g s n₀ : ℝ → ℝ} {n : ℝ × ℝ → ℝ} {k c X : ℝ}
    (hg : Measurable g) (hgk : ∀ y, k ≤ g y) (hg1 : ∀ y, g y ≤ 1)
    (hs : ContinuousOn s (Ioi 0)) (hn₀ : Measurable n₀) (hn₀01 : ∀ x, 0 ≤ n₀ x ∧ n₀ x ≤ 1)
    (hc : 0 < c) (hck : c ≤ k) (hX : ∀ z, z ≤ X → c ≤ n₀ z) (hn : IsCauchySol g s n₀ n)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    logisticSol k c t * heatConv t ((Iic X).indicator fun _ => (1 : ℝ)) x ≤ n (t, x) := by
  have hk : 0 < k := hc.trans_le hck
  have hk1 : k ≤ 1 := (hgk 0).trans (hg1 0)
  have hgC : ∀ y, |g y| ≤ 1 := fun y => by
    rw [abs_of_nonneg (hk.le.trans (hgk y))]; exact hg1 y
  have hn₀C : ∀ x, |n₀ x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (hn₀01 x).1]; exact (hn₀01 x).2
  obtain ⟨hmm, hFm, hmM, hFM, hn₀M, hD⟩ := cauchy_indicator_duhamel hg hgC hs hn₀ hn₀C hn
  set Q : Set (ℝ × ℝ) := Ioi 0 ×ˢ univ with hQ
  set φ : ℝ → ℝ := (Iic X).indicator fun _ => (1 : ℝ) with hφ
  have hφm : Measurable φ := measurable_const.indicator measurableSet_Iic
  have hφb : ∀ z, |φ z| ≤ 1 := fun z => by
    by_cases hz : z ∈ Iic X <;> simp [hφ, hz]
  set ρ := logisticSol k c with hρ
  have hρc : Continuous ρ := continuous_logisticSol hc hck
  have hρ0 : ∀ τ, 0 < ρ τ := logisticSol_pos hc hck
  have hρk : ∀ τ, ρ τ ≤ k := logisticSol_le hc hck
  set P : ℝ × ℝ → ℝ := fun q => heatConv q.1 φ q.2 with hP
  have hPm : Measurable P := dec_P_measurable X
  have hPb : ∀ q, 0 ≤ P q ∧ P q ≤ 1 := fun q => dec_P_mem q.1 q.2 X
  set u₁ : ℝ × ℝ → ℝ := fun q => ρ q.1 * P q with hu₁
  set F₁ : ℝ × ℝ → ℝ := fun q => ρ q.1 * (k - ρ q.1) * P q with hF₁
  set u₀₁ : ℝ → ℝ := fun z => c * φ z with hu₀₁
  have hu₁m : Measurable u₁ := (hρc.measurable.comp measurable_fst).mul hPm
  have hF₁m : Measurable F₁ :=
    ((hρc.measurable.comp measurable_fst).mul
      (measurable_const.sub (hρc.measurable.comp measurable_fst))).mul hPm
  have hu₀₁m : Measurable u₀₁ := measurable_const.mul hφm
  have hu₁b : ∀ q, |u₁ q| ≤ 1 + 2 := fun q => by
    have h1 := hPb q; have h2 := hρ0 q.1; have h3 := hρk q.1
    rw [abs_le]; constructor <;> nlinarith
  have hF₁b : ∀ q, |F₁ q| ≤ 1 + 2 := fun q => by
    have h1 := hPb q; have h2 := hρ0 q.1; have h3 := hρk q.1
    have h4 : 0 ≤ ρ q.1 * (k - ρ q.1) := mul_nonneg h2.le (by linarith)
    have h5 : ρ q.1 * (k - ρ q.1) ≤ 1 := by nlinarith
    rw [abs_le]; constructor <;> nlinarith
  have hu₀₁b : ∀ z, |u₀₁ z| ≤ 1 + 2 := fun z => by
    simp only [hu₀₁, abs_mul, abs_of_pos hc]
    nlinarith [hφb z, abs_nonneg (φ z)]
  have hD₁ : ∀ t x, 0 < t → u₁ (t, x) = heatConv t u₀₁ x + duhamelTerm F₁ t x :=
    fun t x ht => dec_rhoP_duhamel hc hck ht x
  have h₀ : ∀ z, u₀₁ z ≤ n₀ z := fun z => by
    simp only [hu₀₁, hφ]
    by_cases hz : z ≤ X
    · simp [Set.indicator, hz, hX z hz]
    · simp [Set.indicator, hz, (hn₀01 z).1]
  have hcmp := mild_comparison_from_zero (u₁ := u₁) (u₂ := Q.indicator n) (F₁ := F₁)
    (u₀₁ := u₀₁) (u₀₂ := n₀) (M := 1 + 2) (L := 2) (K := 3) hu₁m hu₁b hmm hmM hu₀₁m hu₀₁b
    hn₀ hn₀M hF₁m hF₁b hFm hFM hD₁ hD h₀ (by norm_num) (by norm_num) (by
      intro τ z hτ
      simp only [hF₁, hu₁]
      rw [dec_indicator_pos hτ, Set.indicator_of_mem (show τ ∈ Ioi 0 from hτ)]
      have a1 := hn.nonneg τ z hτ
      have a2 := hn.le_one τ z hτ
      have b1 := hρ0 τ
      have b2 := hρk τ
      have c1 := hPb (τ, z)
      have d1 := hgk (z - s τ)
      set m := n (τ, z)
      set r := ρ τ
      set p := P (τ, z)
      set G' := g (z - s τ)
      have e1 : r * (k - r) * p ≤ r * p * (k - r * p) := by
        have : r * (k - r) * p - r * p * (k - r * p) = r * r * p * (p - 1) := by ring
        nlinarith [mul_nonneg (mul_nonneg b1.le b1.le) c1.1]
      have e2 : m * (k - m) ≤ m * (G' - m) := mul_le_mul_of_nonneg_left (by linarith) a1
      have hu1 : r * p ≤ 1 := by nlinarith
      have hu0 : 0 ≤ r * p := mul_nonneg b1.le c1.1
      rcases le_total m (r * p) with h | h
      · rw [max_eq_left (by linarith)]
        nlinarith
      · rw [max_eq_right (by linarith)]
        nlinarith)
  have := hcmp t x ht
  rwa [dec_indicator_pos ht] at this

/-- **Far-left lower bound**: under the hypotheses of `dec_hair_lower_P`,
`n(t, x) ≥ ρ(t)(1 − e^{t + x − X})` for `t > 0`. -/
theorem cauchy_ge_logistic_farLeft {g s n₀ : ℝ → ℝ} {n : ℝ × ℝ → ℝ} {k c X : ℝ}
    (hg : Measurable g) (hgk : ∀ y, k ≤ g y) (hg1 : ∀ y, g y ≤ 1)
    (hs : ContinuousOn s (Ioi 0)) (hn₀ : Measurable n₀) (hn₀01 : ∀ x, 0 ≤ n₀ x ∧ n₀ x ≤ 1)
    (hc : 0 < c) (hck : c ≤ k) (hX : ∀ z, z ≤ X → c ≤ n₀ z) (hn : IsCauchySol g s n₀ n)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    logisticSol k c t * (1 - Real.exp (t + x - X)) ≤ n (t, x) :=
  (mul_le_mul_of_nonneg_left (dec_P_ge ht x X) (logisticSol_pos hc hck t).le).trans
    (dec_hair_lower_P hg hgk hg1 hs hn₀ hn₀01 hc hck hX hn ht x)

/-- **The level sets are nonempty for large times**: under the hypotheses of
`dec_hair_lower_P`, for every `κ < κ'`, eventually in `t` there is `x` with `κ ≤ n(t, x)`. -/
theorem cauchy_levelSet_nonempty {g s n₀ : ℝ → ℝ} {n : ℝ × ℝ → ℝ} {k c X κ : ℝ}
    (hg : Measurable g) (hgk : ∀ y, k ≤ g y) (hg1 : ∀ y, g y ≤ 1)
    (hs : ContinuousOn s (Ioi 0)) (hn₀ : Measurable n₀) (hn₀01 : ∀ x, 0 ≤ n₀ x ∧ n₀ x ≤ 1)
    (hc : 0 < c) (hck : c ≤ k) (hX : ∀ z, z ≤ X → c ≤ n₀ z) (hn : IsCauchySol g s n₀ n)
    (hκ : κ < k) :
    ∀ᶠ t in atTop, ∃ x, κ ≤ n (t, x) := by
  filter_upwards [(tendsto_logisticSol hc hck).eventually (lt_mem_nhds hκ), eventually_gt_atTop 0]
    with t hρt ht
  have hρ0 := logisticSol_pos hc hck t
  set q := 1 - κ / logisticSol k c t with hq
  have hq0 : 0 < q := by
    rw [hq, sub_pos, div_lt_one hρ0]; exact hρt
  refine ⟨X - t + Real.log q,
      le_trans (le_of_eq ?_) (cauchy_ge_logistic_farLeft hg hgk hg1 hs hn₀ hn₀01 hc
    hck hX hn ht _)⟩
  rw [show t + (X - t + Real.log q) - X = Real.log q by ring, Real.exp_log hq0, hq]
  field_simp
  ring

end ReactionDiffusionLib.Cauchy
