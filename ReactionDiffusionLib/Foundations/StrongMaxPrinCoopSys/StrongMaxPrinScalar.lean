/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.StrongMaxPrinCoopSys.GaussianBarrierGenSub
public import ReactionDiffusionLib.Foundations.ComPrinSuperSub.ComPrinLineStripHalfLine
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The strong maximum principle on `ℝ²`

**Part (a)** (`smp_scalar`). Let `w ≥ 0` be `C^{2,1}` on `ℝ²` with
`w_t − d w_yy − c w_y − b(t,y) w ≥ 0`, `d > 0`, `b` bounded. If `w(t₀, y₀) = 0`, then `w ≡ 0`
on `(−∞, t₀] × ℝ`.

*Proof.* With `x = y/√d` the operator becomes `W_t − W_xx − (c/√d) W_x + K W` (`K` a bound for
`|b|`), and `w ≥ 0` gives `W_t − W_xx − β W_x + K W ≥ 0`. If `w(t₁, y₁) > 0` for some `t₁ < t₀`,
then `W(t₁, ·) ≥ ε` on `[x₁ − r, x₁ + r]`. The Gaussian barrier `max(gaussBarrier, 0)`, with a
narrow initial support inside that interval and `gaussBarrier(t₀, x₀) > 0`, is a generalized
subsolution below `W` at `t = t₁`, so by the comparison principle
`W(t₀, x₀) ≥ gaussBarrier(t₀, x₀) > 0`.
-/

public section

namespace ReactionDiffusionLib.MaxPrin

open Set Real Filter Topology Comparison

/-- Rescaling of space `y = s x` preserves `C^{2,1}`. -/
theorem hasC21_rescale {w wt wy wyy : ℝ × ℝ → ℝ} (s : ℝ) (hw : HasC21 w wt wy wyy univ) :
    HasC21 (fun p => w (p.1, s * p.2)) (fun p => wt (p.1, s * p.2))
      (fun p => s * wy (p.1, s * p.2)) (fun p => s * (s * wyy (p.1, s * p.2))) univ := by
  have hφ : Continuous fun p : ℝ × ℝ => (p.1, s * p.2) := by fun_prop
  have hlin : ∀ x : ℝ, HasDerivAt (fun x => s * x) s x := fun x => by
    simpa using (hasDerivAt_id x).const_mul s
  refine ⟨fun p _ => hw.hasDerivAt_t (p.1, s * p.2) trivial, fun p _ => ?_, fun p _ => ?_,
    ?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun y => w (p.1, y)) (wy (p.1, s * p.2)) (s * p.2) :=
      hw.hasDerivAt_x (p.1, s * p.2) trivial
    exact (h1.comp p.2 (hlin p.2)).congr_deriv (mul_comm _ _)
  · have h1 : HasDerivAt (fun y => wy (p.1, y)) (wyy (p.1, s * p.2)) (s * p.2) :=
      hw.hasDerivAt_xx (p.1, s * p.2) trivial
    exact ((h1.comp p.2 (hlin p.2)).const_mul s).congr_deriv (by ring)
  · exact ((continuousOn_univ.1 hw.continuousOn_t).comp hφ).continuousOn
  · exact (continuous_const.mul ((continuousOn_univ.1 hw.continuousOn_x).comp hφ)).continuousOn
  · exact (continuous_const.mul (continuous_const.mul
      ((continuousOn_univ.1 hw.continuousOn_xx).comp hφ))).continuousOn

/-- A small `s₀` for the barrier: `0 < s₀ ≤ 1` and `4 s₀ (−log(A/2)) − 2 s₀ log s₀ < r²`. -/
theorem exists_gaussBarrier_scale {A r : ℝ} (hr : 0 < r) :
    ∃ s₀, 0 < s₀ ∧ s₀ ≤ 1 ∧ 4 * s₀ * -log (A / 2) - 2 * (s₀ * log s₀) < r ^ 2 := by
  have hc : Continuous fun s : ℝ => 4 * s * -log (A / 2) - 2 * (s * log s) :=
    (by fun_prop : Continuous fun s : ℝ => 4 * s * -log (A / 2)).sub
      (continuous_const.mul continuous_mul_log)
  have h0 : (fun s : ℝ => 4 * s * -log (A / 2) - 2 * (s * log s)) 0 = 0 := by simp
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), 4 * s * -log (A / 2) - 2 * (s * log s) < r ^ 2 := by
    have := hc.continuousAt (x := 0)
    have h0' : (4 * 0 * -log (A / 2) - 2 * (0 * log 0) : ℝ) = 0 := by simp
    rw [ContinuousAt, h0'] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  have hev' := (hev.filter_mono nhdsWithin_le_nhds).and
    (Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))
  obtain ⟨s, h1, h2⟩ := hev'.exists
  exact ⟨s, h2.1, h2.2, h1⟩

/-- **Positivity propagates forward in time.** -/
private theorem pos_propagates {d c K t₁ t₀ y₁ y₀ : ℝ} {w wt wy wyy : ℝ × ℝ → ℝ} (hd : 0 < d)
    (hK : 0 ≤ K) (hw : HasC21 w wt wy wyy univ) (hnn : ∀ p, 0 ≤ w p)
    (hsup : ∀ p, 0 ≤ wt p - d * wyy p - c * wy p + K * w p)
    (ht : t₁ < t₀) (hpos : 0 < w (t₁, y₁)) : 0 < w (t₀, y₀) := by
  set sd := Real.sqrt d with hsd
  have hsd0 : 0 < sd := Real.sqrt_pos.2 hd
  have hsd2 : sd * sd = d := Real.mul_self_sqrt hd.le
  set W : ℝ × ℝ → ℝ := fun p => w (p.1, sd * p.2)
  have hW := hasC21_rescale sd hw
  set β := c / sd
  set x₁ := y₁ / sd
  set x₀ := y₀ / sd
  have hx₁ : sd * x₁ = y₁ := by simp only [x₁]; field_simp
  have hx₀ : sd * x₀ = y₀ := by simp only [x₀]; field_simp
  set m := W (t₁, x₁)
  have hm : 0 < m := by simp only [m, W, hx₁]; exact hpos
  -- a neighbourhood where `W(t₁, ·) ≥ m/2`
  have hcont : ContinuousAt (fun x => W (t₁, x)) x₁ :=
    (hW.hasDerivAt_x (t₁, x₁) trivial).continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont (m / 2) (by positivity)
  set r := δ / 2 with hrdef
  have hr : 0 < r := by positivity
  have hnear : ∀ x, |x - x₁| ≤ r → m / 2 ≤ W (t₁, x) := by
    intro x hx
    have h1 : dist x x₁ < δ := by rw [Real.dist_eq]; linarith [hrdef]
    have h2 := hball h1
    rw [Real.dist_eq, abs_lt] at h2
    linarith [h2.1]
  -- the barrier parameters
  set τ₀ := t₀ - t₁
  have hτ₀ : 0 < τ₀ := by simp only [τ₀]; linarith
  set ξ₀ := x₀ - x₁ + β * τ₀
  set A := exp (-(ξ₀ ^ 2 / (4 * τ₀)) - log (τ₀ + 1) / 2)
  have hA : 0 < A := exp_pos _
  obtain ⟨s₀, hs₀, hs₁, hsr⟩ := exists_gaussBarrier_scale (A := A) hr
  set κ := A / 2 * exp (log s₀ / 2)
  have hκ : 0 < κ := by positivity
  have hlogκ : log κ = log (A / 2) + log s₀ / 2 := by
    simp only [κ]; rw [log_mul (by positivity) (exp_pos _).ne', log_exp]
  set ε := m / 2
  have hε : 0 < ε := by positivity
  set u : ℝ × ℝ → ℝ := fun p => max (gaussBarrier s₀ ε κ K β t₁ x₁ p) 0
  -- comparison on `[t₁, t₀] × ℝ`
  have hcoeff : CoeffHyp (fun _ => β) (fun _ z => -(K * z)) (Ioi t₁ ×ˢ univ) :=
    ⟨continuousOn_const, fun _ => ⟨|β|, fun _ _ _ => le_rfl⟩, fun _ _ => ⟨|K|,
      fun _ _ z z' _ _ => by
        rw [show -(K * z) - -(K * z') = -(K * (z - z')) by ring, abs_neg, abs_mul]⟩⟩
  have hv : ContinuousOn W (Icc t₁ t₀ ×ˢ univ) :=
    (hW.continuousOn isOpen_univ).mono (subset_univ _)
  have hubdd : BddAbove (u '' (Icc t₁ t₀ ×ˢ univ)) := by
    refine ⟨ε, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact max_le (gaussBarrier_le hs₀ hε.le hK hκ.le hp.1.1) hε.le
  have hvbdd : BddBelow (W '' (Icc t₁ t₀ ×ˢ univ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, -, rfl⟩
    exact hnn _
  have hsuper : IsGenSuper (fun _ => β) (fun _ z => -(K * z)) W (Ioi t₁ ×ˢ univ) := by
    refine isGenSuper_of_isClassicalSuper (isOpen_Ioi.prod isOpen_univ)
      ⟨_, _, _, ⟨fun p _ => hW.hasDerivAt_t p trivial, fun p _ => hW.hasDerivAt_x p trivial,
        fun p _ => hW.hasDerivAt_xx p trivial, hW.continuousOn_t.mono (subset_univ _),
        hW.continuousOn_x.mono (subset_univ _), hW.continuousOn_xx.mono (subset_univ _)⟩,
        fun p _ => ?_⟩
    have h := hsup (p.1, sd * p.2)
    unfold parabolicOp
    have e : wt (p.1, sd * p.2) - sd * (sd * wyy (p.1, sd * p.2)) -
        β * (sd * wy (p.1, sd * p.2)) - -(K * W p) =
        wt (p.1, sd * p.2) - d * wyy (p.1, sd * p.2) - c * wy (p.1, sd * p.2) +
          K * w (p.1, sd * p.2) := by
      simp only [β, W]; rw [← hsd2]; field_simp; ring
    rw [e]; exact h
  have hinit : ∀ x : ℝ, u (t₁, x) ≤ W (t₁, x) := by
    intro x
    rcases le_or_gt |x - x₁| r with h | h
    · exact max_le ((gaussBarrier_le hs₀ hε.le hK hκ.le le_rfl).trans (hnear x h)) (hnn _)
    · have hsq : r ^ 2 < (x - x₁) ^ 2 := by
        have := sq_lt_sq' (by linarith [abs_nonneg (x - x₁)]) h
        simpa [sq_abs] using this
      have hle : -(4 * s₀ * log κ) ≤ (x - x₁) ^ 2 := by
        rw [hlogκ]; nlinarith
      exact max_le ((gaussBarrier_init_nonpos (K := K) (β := β) (t₁ := t₁) hs₀ hε.le hκ hle).trans
        (hnn _)) (hnn _)
  have hcmp := comparison_wholeLine hcoeff
      (continuousOn_max_gaussBarrier_zero hs₀ t₀) hv hubdd hvbdd
    (isGenSub_max_gaussBarrier_zero hs₀) hsuper hinit t₀ ⟨ht.le, le_rfl⟩ x₀
  -- the barrier is positive at `(t₀, x₀)`
  have hφ : log A + log s₀ / 2 ≤ gaussExponent s₀ β t₁ x₁ (t₀, x₀) := by
    have h1 : ξ₀ ^ 2 / (4 * (τ₀ + s₀)) ≤ ξ₀ ^ 2 / (4 * τ₀) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have h2 : log (τ₀ + s₀) ≤ log (τ₀ + 1) := log_le_log (by positivity) (by linarith)
    have hA' : log A = -(ξ₀ ^ 2 / (4 * τ₀)) - log (τ₀ + 1) / 2 := log_exp _
    unfold gaussExponent
    simp only
    rw [hA']
    linarith
  have hE : 2 * κ ≤ exp (gaussExponent s₀ β t₁ x₁ (t₀, x₀)) := by
    calc 2 * κ = exp (log A + log s₀ / 2) := by
          simp only [κ]; rw [exp_add, exp_log hA]; ring
      _ ≤ _ := exp_le_exp.2 hφ
  have hgb : 0 < gaussBarrier s₀ ε κ K β t₁ x₁ (t₀, x₀) := by
    unfold gaussBarrier
    exact mul_pos (mul_pos hε (exp_pos _)) (by linarith)
  have : W (t₀, x₀) = w (t₀, y₀) := by simp only [W, hx₀]
  rw [← this]
  exact lt_of_lt_of_le (lt_of_lt_of_le hgb (le_max_left _ _)) hcmp

/-- **Strong maximum principle**, part (a): if `w ≥ 0` is a supersolution,
`w_t − d w_yy − c w_y − b(t,y) w ≥ 0` with bounded `b`, then
`w(t₀,y₀) = 0 ⇒ w ≡ 0` on `(−∞,t₀]×ℝ`. -/
theorem smp_scalar {d c B t₀ y₀ : ℝ} {w wt wy wyy b : ℝ × ℝ → ℝ} (hd : 0 < d)
    (hw : HasC21 w wt wy wyy univ) (hnn : ∀ p, 0 ≤ w p) (hb : ∀ p, |b p| ≤ B)
    (hsup : ∀ p, 0 ≤ wt p - d * wyy p - c * wy p - b p * w p) (h0 : w (t₀, y₀) = 0) :
    ∀ t y, t ≤ t₀ → w (t, y) = 0 := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb (0, 0))
  have hsup' : ∀ p, 0 ≤ wt p - d * wyy p - c * wy p + B * w p := by
    intro p
    have h1 := hsup p
    have h2 : -B ≤ b p := (abs_le.1 (hb p)).1
    nlinarith [hnn p]
  have hlt : ∀ t y, t < t₀ → w (t, y) = 0 := by
    intro t y ht
    by_contra hne
    have hpos : 0 < w (t, y) := lt_of_le_of_ne (hnn _) (Ne.symm hne)
    have := pos_propagates (y₀ := y₀) hd hB hw hnn hsup' ht hpos
    linarith
  intro t y ht
  rcases ht.lt_or_eq with ht | rfl
  · exact hlt t y ht
  · by_contra hne
    have hpos : 0 < w (t, y) := lt_of_le_of_ne (hnn _) (Ne.symm hne)
    have hc : ContinuousAt (fun s => w (s, y)) t := (hw.hasDerivAt_t (t, y) trivial).continuousAt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hc (w (t, y)) hpos
    have h1 : dist (t - δ / 2) t < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have h2 := hball h1
    rw [hlt (t - δ / 2) y (by linarith), Real.dist_eq, zero_sub, abs_neg,
      abs_of_pos hpos] at h2
    exact lt_irrefl _ h2

end ReactionDiffusionLib.MaxPrin
