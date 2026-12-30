/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.RateDefs
public import ReactionDiffusionLib.Spreading.UpperSpeedSet
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Uniform decay from a positive lower rate on a compact range of speeds

Internal lemmas for Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a
competition–diffusion model with three species* (arXiv:1910.04217v2), proof of
Proposition 3.14: if the lower rate function `w_{3,*}(1, ·)` of `u₃` exceeds a positive continuous
function on a compact interval `[a, b]` of speeds, then `u₃ → 0` uniformly on `at ≤ x ≤ bt`
(lower semicontinuity and compactness).

* `eventually_forall_Icc_of_lt_lowerRate`: `m < lowerRate w` on `[a, b]` gives
  `m < −log w(t, st)/t` for all `s ∈ [a, b]` and all large `t`;
* `uniform_decay_of_lt_lowerRate`: then `sup_{at ≤ x ≤ bt} w(t, x) → 0` (`m > 0`);
* `uniform_decay_of_le_lowerRate`: the same from `ρ ≤ lowerRate w` with `ρ > 0` continuous;
* `mem_upperSpeedSet_of_decay`: gluing with the decay for `x > bt`;
* `le_lowerRate_of_exp_bound`: `w ≤ C e^{−μ(x − s₀t)}` gives `lowerRate w s ≥ μ(s − s₀)`
  (Lemma 3.3 (i); growth condition for comparisons on half-lines).
-/

public section

namespace LiuLiuLam.Internal.Rate

open Set Filter Topology Real ReactionDiffusionLib.Spreading

variable {w : ℝ → ℝ → ℝ}

/-- A lower bound of the lower rate on a compact interval holds uniformly for large times. -/
theorem eventually_forall_Icc_of_lt_lowerRate (hpos : ∀ t, 0 < t → ∀ x, 0 < w t x)
    (h1 : ∀ t, 0 < t → ∀ x, w t x ≤ 1) {a b m : ℝ}
    (h : ∀ s ∈ Icc a b, m < lowerRate w s) :
    ∀ᶠ t in atTop, ∀ s ∈ Icc a b, m < rateFn w (t, s) := by
  have hmem : {p : ℝ × ℝ | m < rateFn w p} ∈ (atTop : Filter ℝ) ×ˢ 𝓝ˢ (Icc a b) :=
    isCompact_Icc.mem_prod_nhdsSet_of_forall fun s hs =>
      eventually_gt_of_lt_lowerRate hpos h1 (h s hs)
  obtain ⟨T, hT, U, hU, hTU⟩ := mem_prod_iff.1 hmem
  filter_upwards [hT] with t ht s hs
  exact hTU ⟨ht, subset_of_mem_nhdsSet hU hs⟩

/-- **Uniform decay**: `m > 0` below the lower rate on `[a, b]` gives
`sup_{at ≤ x ≤ bt} w(t, x) → 0`. -/
theorem uniform_decay_of_lt_lowerRate (hpos : ∀ t, 0 < t → ∀ x, 0 < w t x)
    (h1 : ∀ t, 0 < t → ∀ x, w t x ≤ 1) {a b m : ℝ} (hm : 0 < m)
    (h : ∀ s ∈ Icc a b, m < lowerRate w s) :
    ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, a * t ≤ x → x ≤ b * t → w t x ≤ η := by
  intro η hη
  have hexp : Tendsto (fun t : ℝ => exp (-(t * m))) atTop (𝓝 0) := by
    have : Tendsto (fun t : ℝ => -(t * m)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hm)
    exact tendsto_exp_atBot.comp this
  filter_upwards [eventually_forall_Icc_of_lt_lowerRate hpos h1 h, eventually_gt_atTop 0,
    (hexp.eventually (gt_mem_nhds hη))] with t ht ht0 hte x hax hxb
  have hs : x / t ∈ Icc a b :=
    ⟨by rw [le_div_iff₀ ht0]; linarith, by rw [div_le_iff₀ ht0]; linarith⟩
  have hr := ht _ hs
  unfold rateFn at hr
  simp only at hr
  rw [div_mul_cancel₀ x ht0.ne', lt_div_iff₀ ht0] at hr
  have hw0 := hpos t ht0 x
  calc w t x = exp (Real.log (w t x)) := (exp_log hw0).symm
    _ ≤ exp (-(t * m)) := exp_le_exp.2 (by linarith)
    _ ≤ η := hte.le

/-- **Uniform decay from a continuous positive minorant** of the lower rate on `[a, b]`. -/
theorem uniform_decay_of_le_lowerRate (hpos : ∀ t, 0 < t → ∀ x, 0 < w t x)
    (h1 : ∀ t, 0 < t → ∀ x, w t x ≤ 1) {a b : ℝ} {ρ : ℝ → ℝ} (hab : a ≤ b)
    (hρc : ContinuousOn ρ (Icc a b)) (hρ0 : ∀ s ∈ Icc a b, 0 < ρ s)
    (h : ∀ s ∈ Icc a b, ρ s ≤ lowerRate w s) :
    ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, a * t ≤ x → x ≤ b * t → w t x ≤ η := by
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) hρc
  have hm : 0 < ρ s₀ / 2 := by linarith [hρ0 s₀ hs₀]
  refine uniform_decay_of_lt_lowerRate hpos h1 hm fun s hs => ?_
  have : ρ s₀ ≤ ρ s := hmin hs
  linarith [h s hs, hρ0 s₀ hs₀]

/-- **Lower bound of the lower rate from an exponential bound** (Lemma 3.3 (i) of the paper):
`w ≤ C e^{−μ(x − s₀t)}` gives `lowerRate w s ≥ μ(s − s₀)`. -/
theorem le_lowerRate_of_exp_bound (hpos : ∀ t, 0 < t → ∀ x, 0 < w t x) {s : ℝ}
    (hfin : ∃ Q : ℝ, ∀ᶠ p in atTop ×ˢ 𝓝 s, rateFn w p ≤ Q) {C μ s₀ : ℝ} (hC : 0 < C)
    (h : ∀ t, 0 < t → ∀ x, w t x ≤ C * exp (-(μ * (x - s₀ * t)))) :
    μ * (s - s₀) ≤ lowerRate w s := by
  obtain ⟨Q, hQ⟩ := hfin
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hlog : Tendsto (fun t : ℝ => |Real.log C| / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h1 : ∀ᶠ t in atTop, |Real.log C| / t < ε / 2 := hlog.eventually (gt_mem_nhds (by linarith))
  have hcont : Continuous fun s' : ℝ => μ * (s' - s₀) := by fun_prop
  have h2 : ∀ᶠ s' in 𝓝 s, μ * (s - s₀) - ε / 2 < μ * (s' - s₀) :=
    (hcont.tendsto s).eventually (lt_mem_nhds (by linarith))
  have hev : ∀ᶠ p in atTop ×ˢ 𝓝 s, μ * (s - s₀) - ε ≤ rateFn w p := by
    filter_upwards [prod_mem_prod (h1.and (eventually_gt_atTop 0)) h2] with p hp
    obtain ⟨⟨hp1, hp0⟩, hp2⟩ := hp
    have hw0 := hpos p.1 hp0 (p.2 * p.1)
    have hb := h p.1 hp0 (p.2 * p.1)
    have hlogw : Real.log (w p.1 (p.2 * p.1)) ≤
        Real.log C - μ * (p.2 * p.1 - s₀ * p.1) := by
      have := Real.log_le_log hw0 hb
      rwa [Real.log_mul hC.ne' (exp_pos _).ne', Real.log_exp, ← sub_eq_add_neg] at this
    unfold rateFn
    rw [le_div_iff₀ hp0]
    have habs : Real.log C ≤ ε / 2 * p.1 := by
      have := (div_lt_iff₀ hp0).1 hp1
      linarith [le_abs_self (Real.log C)]
    have e : μ * (p.2 * p.1 - s₀ * p.1) = μ * (p.2 - s₀) * p.1 := by ring
    rw [e] at hlogw
    have := mul_le_mul_of_nonneg_right hp2.le hp0.le
    nlinarith
  have := le_lowerRate_of_eventually hQ hev
  linarith

/-- **Membership in the upper speed set**: uniform decay on `at ≤ x ≤ bt` and on `x > bt`
gives `a ∈ upperSpeedSet w` (`a > 0`). -/
theorem mem_upperSpeedSet_of_decay {a b : ℝ} (ha : 0 < a)
    (hmid : ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, a * t ≤ x → x ≤ b * t → w t x ≤ η)
    (hright : ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, b * t < x → w t x ≤ η) :
    a ∈ upperSpeedSet w := by
  refine ⟨ha, fun η hη => ?_⟩
  filter_upwards [hmid η hη, hright η hη] with t h₁ h₂ x hx
  rcases le_or_gt x (b * t) with hxb | hxb
  · exact h₁ x hx.le hxb
  · exact h₂ x hxb

end LiuLiuLam.Internal.Rate

end
