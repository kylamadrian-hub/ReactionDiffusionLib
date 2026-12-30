/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmCRight
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Viscosity solutions glued from differentiable pieces

Internal lemmas for Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a
competition–diffusion model with three species* (arXiv:1910.04217v2), Definition 2.1, p. 12, used
to verify that the explicit functions of Appendix C (pp. 42–45) are viscosity solutions.

* `SupData`, `SubData`: one-sided differentiable functions above (resp. below) `ρ` at `s₀`,
  touching there, whose slopes bracket every admissible test slope, with the inequality of
  Definition 2.1 on the bracket;
* `isSpeedVISolution_of_pieces`: a continuous nonnegative function with such data at every point
  is a viscosity solution;
* `supData_of_eventuallyEq`, `subData_of_eventuallyEq`: smooth points;
* `hasDerivAt_ite_le`, `hasDerivAt_rightPart`, `rightPart_residual`: the envelope-then-line
  function `rightPart` is differentiable, a classical solution for constant `R`;
* `supData_maxZero`, `subData_maxZero`: the function `max 0 (rightPart d R₀ μ)` at every point.
-/

@[expose] public section

namespace LiuLiuLam.Internal

open Filter Topology Set

variable {d : ℝ} {R : ℝ → ℝ} {ρ : ℝ → ℝ} {s₀ : ℝ}

/-- Data for the super-solution test at `s₀`. -/
def SupData (d : ℝ) (R : ℝ → ℝ) (ρ : ℝ → ℝ) (s₀ : ℝ) : Prop :=
  ∃ U₁ U₂ : ℝ → ℝ, ∃ u₁ u₂ : ℝ, HasDerivAt U₁ u₁ s₀ ∧ HasDerivAt U₂ u₂ s₀ ∧
    U₁ s₀ = ρ s₀ ∧ U₂ s₀ = ρ s₀ ∧ (∀ᶠ s in 𝓝[<] s₀, ρ s ≤ U₁ s) ∧
    (∀ᶠ s in 𝓝[>] s₀, ρ s ≤ U₂ s) ∧
    ∀ q, u₁ ≤ q → q ≤ u₂ → 0 ≤ ρ s₀ - s₀ * q + d * q ^ 2 + limsup R (𝓝 s₀)

/-- Data for the sub-solution test at `s₀`. -/
def SubData (d : ℝ) (R : ℝ → ℝ) (ρ : ℝ → ℝ) (s₀ : ℝ) : Prop :=
  ∃ L₁ L₂ : ℝ → ℝ, ∃ l₁ l₂ : ℝ, HasDerivAt L₁ l₁ s₀ ∧ HasDerivAt L₂ l₂ s₀ ∧
    L₁ s₀ = ρ s₀ ∧ L₂ s₀ = ρ s₀ ∧ (∀ᶠ s in 𝓝[<] s₀, L₁ s ≤ ρ s) ∧
    (∀ᶠ s in 𝓝[>] s₀, L₂ s ≤ ρ s) ∧
    ∀ q, l₂ ≤ q → q ≤ l₁ → ρ s₀ - s₀ * q + d * q ^ 2 + liminf R (𝓝 s₀) ≤ 0

theorem eventually_of_strict {Ω : Set ℝ} (hΩ : IsOpen Ω) {f : ℝ → ℝ} (hs₀ : s₀ ∈ Ω)
    (h : ∃ δ > (0 : ℝ), ∀ s ∈ Ω, |s - s₀| < δ → s ≠ s₀ → f s < f s₀) :
    ∀ᶠ s in 𝓝 s₀, f s ≤ f s₀ := by
  obtain ⟨δ, hδ, hδ'⟩ := h
  filter_upwards [hΩ.mem_nhds hs₀, Metric.ball_mem_nhds s₀ hδ] with s hsΩ hsb
  rcases eq_or_ne s s₀ with rfl | hne
  · exact le_rfl
  · rw [Metric.mem_ball, Real.dist_eq] at hsb
    exact (hδ' s hsΩ hsb hne).le

/-- **Gluing**: a continuous nonnegative function with test data at every point of the open
set `Ω` is a viscosity solution there. -/
theorem isSpeedVISolution_of_pieces {Ω : Set ℝ} (hΩ : IsOpen Ω) (hR : LocBdd R Ω)
    (hc : ContinuousOn ρ Ω) (hnn : ∀ s ∈ Ω, 0 ≤ ρ s) (hsup : ∀ s₀ ∈ Ω, SupData d R ρ s₀)
    (hsub : ∀ s₀ ∈ Ω, 0 < ρ s₀ → SubData d R ρ s₀) :
    ReactionDiffusionLib.Viscosity.IsSpeedVISolution d R Ω ρ := by
  refine isSpeedVISolution_iff.2 ⟨hR, ⟨hc.lowerSemicontinuousOn, hnn, ?_⟩,
    ⟨hc.upperSemicontinuousOn, ?_⟩⟩
  · intro φ hφ s₀ hs₀ hstrict
    have hmin : ∀ᶠ s in 𝓝 s₀, ρ s₀ - φ s₀ ≤ ρ s - φ s := by
      have := eventually_of_strict (f := fun s => -(ρ s - φ s)) hΩ hs₀ (by
        obtain ⟨δ, hδ, hδ'⟩ := hstrict
        exact ⟨δ, hδ, fun s hs h1 h2 => by have := hδ' s hs h1 h2; linarith⟩)
      exact this.mono fun s hs => by linarith
    have hq : HasDerivAt φ (deriv φ s₀) s₀ := ((hφ.differentiable one_ne_zero) s₀).hasDerivAt
    obtain ⟨U₁, U₂, u₁, u₂, h1, h2, h3, h4, h5, h6, h7⟩ := hsup s₀ hs₀
    exact h7 _ (deriv_le_of_isLocalMin_of_le_left hq h1 hmin h5 h3)
      (le_deriv_of_isLocalMin_of_le_right hq h2 hmin h6 h4)
  · intro φ hφ s₀ hs₀ hstrict hpos
    have hmax : ∀ᶠ s in 𝓝 s₀, ρ s - φ s ≤ ρ s₀ - φ s₀ :=
      eventually_of_strict (f := fun s => ρ s - φ s) hΩ hs₀ hstrict
    have hq : HasDerivAt φ (deriv φ s₀) s₀ := ((hφ.differentiable one_ne_zero) s₀).hasDerivAt
    obtain ⟨L₁, L₂, l₁, l₂, h1, h2, h3, h4, h5, h6, h7⟩ := hsub s₀ hs₀ hpos
    exact h7 _ (deriv_le_of_isLocalMax_of_ge_right hq h2 hmax h6 h4)
      (le_deriv_of_isLocalMax_of_ge_left hq h1 hmax h5 h3)

/-- Super data at a point where `ρ` agrees near `s₀` with a differentiable `P`. -/
theorem supData_of_eventuallyEq {P : ℝ → ℝ} {p : ℝ} (hP : HasDerivAt P p s₀)
    (heq : ∀ᶠ s in 𝓝 s₀, ρ s = P s)
    (hH : 0 ≤ ρ s₀ - s₀ * p + d * p ^ 2 + limsup R (𝓝 s₀)) : SupData d R ρ s₀ := by
  have h0 : P s₀ = ρ s₀ := heq.self_of_nhds.symm
  have hl : ∀ᶠ s in 𝓝[<] s₀, ρ s = P s := nhdsWithin_le_nhds heq
  have hr : ∀ᶠ s in 𝓝[>] s₀, ρ s = P s := nhdsWithin_le_nhds heq
  refine ⟨P, P, p, p, hP, hP, h0, h0, ?_, ?_, fun q h1 h2 => ?_⟩
  · exact hl.mono fun s hs => hs.le
  · exact hr.mono fun s hs => hs.le
  · rw [le_antisymm h2 h1]; exact hH

/-- Sub data at a point where `ρ` agrees near `s₀` with a differentiable `P`. -/
theorem subData_of_eventuallyEq {P : ℝ → ℝ} {p : ℝ} (hP : HasDerivAt P p s₀)
    (heq : ∀ᶠ s in 𝓝 s₀, ρ s = P s)
    (hH : ρ s₀ - s₀ * p + d * p ^ 2 + liminf R (𝓝 s₀) ≤ 0) : SubData d R ρ s₀ := by
  have h0 : P s₀ = ρ s₀ := heq.self_of_nhds.symm
  have hl : ∀ᶠ s in 𝓝[<] s₀, ρ s = P s := nhdsWithin_le_nhds heq
  have hr : ∀ᶠ s in 𝓝[>] s₀, ρ s = P s := nhdsWithin_le_nhds heq
  refine ⟨P, P, p, p, hP, hP, h0, h0, ?_, ?_, fun q h1 h2 => ?_⟩
  · exact hl.mono fun s hs => hs.ge
  · exact hr.mono fun s hs => hs.ge
  · rw [le_antisymm h2 h1]; exact hH

/-- Derivative of a function defined by cases at `a`, the two branches agreeing at `a`. -/
theorem hasDerivAt_ite_le {g h : ℝ → ℝ} {a x g' h' : ℝ} (hga : g a = h a)
    (hg : HasDerivAt g g' x) (hh : HasDerivAt h h' x) (heq : x = a → g' = h') :
    HasDerivAt (fun s => if s ≤ a then g s else h s) (if x ≤ a then g' else h') x := by
  rcases lt_trichotomy x a with hxa | rfl | hxa
  · rw [ite_eq_left hxa.le]
    exact hg.congr_of_eventuallyEq ((eventually_lt_nhds hxa).mono fun s hs => ite_eq_left hs.le)
  · rw [ite_eq_left le_rfl]
    have hgh := heq rfl
    rw [hasDerivAt_iff_tendsto_slope_left_right]
    constructor
    · refine (hasDerivAt_iff_tendsto_slope_left_right.1 hg).1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [slope_def_field, ite_eq_left (le_of_lt (mem_Iio.1 hs)), le_refl, ite_true]
    · rw [hgh]
      refine (hasDerivAt_iff_tendsto_slope_left_right.1 hh).2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [slope_def_field, ite_eq_right (not_le.2 (mem_Ioi.1 hs)), le_refl, ite_true, hga]
  · rw [ite_eq_right (not_le.2 hxa)]
    exact hh.congr_of_eventuallyEq ((eventually_gt_nhds hxa).mono fun s hs => ite_eq_right
      (not_le.2 hs))

/-- Slope of `rightPart d R₀ l` at `s`: `s/(2d)` up to `2dl`, then `l`. -/
noncomputable def rpDeriv (d l : ℝ) (s : ℝ) : ℝ := if s ≤ 2 * d * l then s / (2 * d) else l

theorem hasDerivAt_rightPart {R₀ l : ℝ} (hd : 0 < d) (s : ℝ) :
    HasDerivAt (rightPart d R₀ l) (rpDeriv d l s) s := by
  have hga : envelope d R₀ (2 * d * l) = clairautLine d R₀ l (2 * d * l) := by
    unfold envelope clairautLine; field_simp; ring
  have := hasDerivAt_ite_le hga (hasDerivAt_envelope d R₀ s hd.ne')
    (hasDerivAt_clairautLine d R₀ l s) (fun hx => by rw [hx]; field_simp)
  exact this

theorem rightPart_residual {R₀ l : ℝ} (hd : 0 < d) (s : ℝ) :
    rightPart d R₀ l s - s * rpDeriv d l s + d * rpDeriv d l s ^ 2 + R₀ = 0 := by
  unfold rightPart rpDeriv
  split_ifs
  · rw [envelope_residual _ _ _ _ hd.ne']; ring
  · rw [clairautLine_residual]; ring

theorem rpDeriv_le_half {l s : ℝ} (hd : 0 < d) : 2 * d * rpDeriv d l s ≤ s := by
  unfold rpDeriv
  split_ifs with h
  · field_simp; linarith
  · push Not at h; linarith

theorem rpDeriv_pos {l s : ℝ} (hd : 0 < d) (hl : 0 < l) (hs : 0 < s) : 0 < rpDeriv d l s := by
  unfold rpDeriv; split_ifs <;> positivity

theorem rpDeriv_of_le {l s : ℝ} (hd : 0 < d) (h : 2 * d * l ≤ s) : rpDeriv d l s = l := by
  unfold rpDeriv
  split_ifs with h'
  · have : s = 2 * d * l := le_antisymm h' h
    rw [this]; field_simp
  · rfl

/-- The residual `v − s q + d q² + R₀` at a slope `q ≤ p`, where `p` is a root with
`2dp ≤ s`, is nonnegative. -/
theorem residual_nonneg_of_le {v s q p R₀ : ℝ} (hd : 0 < d)
    (hroot : v - s * p + d * p ^ 2 + R₀ = 0) (hp : 2 * d * p ≤ s) (hq : q ≤ p) :
    0 ≤ v - s * q + d * q ^ 2 + R₀ := by
  have : v - s * q + d * q ^ 2 + R₀ = (q - p) * (d * (q + p) - s) := by
    have : v = s * p - d * p ^ 2 - R₀ := by linarith
    rw [this]; ring
  rw [this]
  exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by nlinarith)

/-- The residual at a slope `q` with `p ≤ q` and `d (q + p) ≤ s`, `p` a root, is
nonpositive. -/
theorem residual_nonpos_of_ge {v s q p R₀ : ℝ}
    (hroot : v - s * p + d * p ^ 2 + R₀ = 0) (hq : p ≤ q) (hqs : d * (q + p) ≤ s) :
    v - s * q + d * q ^ 2 + R₀ ≤ 0 := by
  have : v - s * q + d * q ^ 2 + R₀ = (q - p) * (d * (q + p) - s) := by
    have : v = s * p - d * p ^ 2 - R₀ := by linarith
    rw [this]; ring
  rw [this]
  exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

/-- Sign of a function with positive derivative at a zero. -/
theorem eventually_neg_left_pos_right {f : ℝ → ℝ} {p x : ℝ} (hf : HasDerivAt f p x)
    (hp : 0 < p) (h0 : f x = 0) :
    (∀ᶠ s in 𝓝[<] x, f s < 0) ∧ ∀ᶠ s in 𝓝[>] x, 0 < f s := by
  have ht := hasDerivAt_iff_tendsto_slope_left_right.1 hf
  constructor
  · filter_upwards [ht.1.eventually (eventually_gt_nhds hp), self_mem_nhdsWithin] with s hs hs'
    rw [slope_def_field, h0, sub_zero] at hs
    have : s - x < 0 := by linarith [mem_Iio.1 hs']
    exact (div_pos_iff.1 hs).resolve_left (fun h => by linarith [h.2]) |>.1
  · filter_upwards [ht.2.eventually (eventually_gt_nhds hp), self_mem_nhdsWithin] with s hs hs'
    rw [slope_def_field, h0, sub_zero] at hs
    have : 0 < s - x := by linarith [mem_Ioi.1 hs']
    exact (div_pos_iff_of_pos_right this).1 hs

variable {R₀ μ : ℝ}

/-- **Super data for `max 0 (rightPart d R₀ μ)`** at `s₀ > 0`, when `R₀ ≤ R*`. -/
theorem supData_maxZero (hd : 0 < d) (hR₀ : 0 < R₀) (hμ : 0 < μ) (hs₀ : 0 < s₀)
    (heq : ∀ᶠ s in 𝓝 s₀, ρ s = max 0 (rightPart d R₀ μ s))
    (hR : R₀ ≤ limsup R (𝓝 s₀)) : SupData d R ρ s₀ := by
  have hP := hasDerivAt_rightPart (R₀ := R₀) (l := μ) hd s₀
  have hres := rightPart_residual (R₀ := R₀) (l := μ) hd s₀
  have hp0 := rpDeriv_pos hd hμ hs₀ (l := μ)
  have hps := rpDeriv_le_half (l := μ) (s := s₀) hd
  have hρ₀ : ρ s₀ = max 0 (rightPart d R₀ μ s₀) := heq.self_of_nhds
  rcases lt_trichotomy (rightPart d R₀ μ s₀) 0 with hneg | hzero | hpos
  · have heq' : ∀ᶠ s in 𝓝 s₀, ρ s = 0 := by
      filter_upwards [heq, continuous_rightPart.continuousAt.eventually
        (eventually_lt_nhds hneg)] with s h1 h2
      rw [h1, max_eq_left h2.le]
    refine supData_of_eventuallyEq (hasDerivAt_const s₀ (0 : ℝ)) heq' ?_
    rw [heq'.self_of_nhds]; linarith
  · obtain ⟨hl, hr⟩ := eventually_neg_left_pos_right hP hp0 hzero
    refine ⟨fun _ => 0, rightPart d R₀ μ, 0, rpDeriv d μ s₀, hasDerivAt_const _ _, hP, ?_, ?_,
      ?_, ?_, fun q hq1 hq2 => ?_⟩
    · rw [hρ₀, hzero, max_self]
    · rw [hρ₀, hzero, max_self]
    · filter_upwards [nhdsWithin_le_nhds heq, hl] with s h1 h2
      rw [h1, max_eq_left h2.le]
    · filter_upwards [nhdsWithin_le_nhds heq, hr] with s h1 h2
      rw [h1, max_eq_right h2.le]
    · rw [hρ₀, hzero, max_self]
      rw [hzero] at hres
      have := residual_nonneg_of_le hd (v := 0) hres hps hq2
      linarith
  · have heq' : ∀ᶠ s in 𝓝 s₀, ρ s = rightPart d R₀ μ s := by
      filter_upwards [heq, continuous_rightPart.continuousAt.eventually
        (eventually_gt_nhds hpos)] with s h1 h2
      rw [h1, max_eq_right h2.le]
    refine supData_of_eventuallyEq hP heq' ?_
    rw [heq'.self_of_nhds]; linarith

/-- **Sub data for `max 0 (rightPart d R₀ μ)`** at `s₀ > 0` with `ρ s₀ > 0`, when
`R_* ≤ R₀`. -/
theorem subData_maxZero (hd : 0 < d) (heq : ∀ᶠ s in 𝓝 s₀, ρ s = max 0 (rightPart d R₀ μ s))
    (hR : liminf R (𝓝 s₀) ≤ R₀) (hpos : 0 < ρ s₀) : SubData d R ρ s₀ := by
  have hP := hasDerivAt_rightPart (R₀ := R₀) (l := μ) hd s₀
  have hres := rightPart_residual (R₀ := R₀) (l := μ) hd s₀
  have hρ₀ : ρ s₀ = max 0 (rightPart d R₀ μ s₀) := heq.self_of_nhds
  have hrp : 0 < rightPart d R₀ μ s₀ := by
    rcases le_or_gt (rightPart d R₀ μ s₀) 0 with h | h
    · rw [hρ₀, max_eq_left h] at hpos; exact absurd hpos (lt_irrefl _)
    · exact h
  have heq' : ∀ᶠ s in 𝓝 s₀, ρ s = rightPart d R₀ μ s := by
    filter_upwards [heq, continuous_rightPart.continuousAt.eventually
      (eventually_gt_nhds hrp)] with s h1 h2
    rw [h1, max_eq_right h2.le]
  refine subData_of_eventuallyEq hP heq' ?_
  rw [heq'.self_of_nhds]; linarith

/-- Super/sub data for `rightPart d R₀ l` at a smooth point. -/
theorem supData_rightPart {l : ℝ} (hd : 0 < d) (heq : ∀ᶠ s in 𝓝 s₀, ρ s = rightPart d R₀ l s)
    (hR : R₀ ≤ limsup R (𝓝 s₀)) : SupData d R ρ s₀ := by
  have hres := rightPart_residual (R₀ := R₀) (l := l) hd s₀
  refine supData_of_eventuallyEq (hasDerivAt_rightPart hd s₀) heq ?_
  rw [heq.self_of_nhds]; linarith

theorem subData_rightPart {l : ℝ} (hd : 0 < d) (heq : ∀ᶠ s in 𝓝 s₀, ρ s = rightPart d R₀ l s)
    (hR : liminf R (𝓝 s₀) ≤ R₀) : SubData d R ρ s₀ := by
  have hres := rightPart_residual (R₀ := R₀) (l := l) hd s₀
  refine subData_of_eventuallyEq (hasDerivAt_rightPart hd s₀) heq ?_
  rw [heq.self_of_nhds]; linarith

end LiuLiuLam.Internal
