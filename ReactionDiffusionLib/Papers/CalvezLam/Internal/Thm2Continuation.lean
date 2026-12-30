/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.Internal.ConstrainedDPP
public import ReactionDiffusionLib.Papers.CalvezLam.Internal.TimeShift
public import ReactionDiffusionLib.Papers.CalvezLam.Internal.LagrangianVariation
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Theorem 2, supersolution side: continuation of a local backward step

Calvez–Lam (arXiv:1809.05317v1), Theorem 2 (comparison part, `u ≥ V`). Abstract
continuation argument: a function `w ≥ 0`, continuous in space and Lipschitz from below in time
on balls, that admits a local backward step
`w(τ − h, y − h v) + ∫_{τ−h}^τ L(I(s), y − (τ − s) v, v) ds ≤ w(τ, y) + η h`
at every `(τ, y)` with `|y| ≤ K` (velocities `|v| ≤ R₁`), admits a Lipschitz curve `γ` ending at
`x₀` at time `t₀` with `w(0, γ(0)) + ∫₀^{t₀} L(I, γ, γ̇) ≤ w(t₀, x₀) + η t₀`.

* `exists_lipschitzWith_minimizer_shift`: minimisers on `[τ, t₀]` of
  `w(τ, γ(τ)) + ∫_τ^{t₀} L(I, γ, γ̇)` among `R`-Lipschitz curves ending at `x₀` (time shift of
  `exists_lipschitzWith_minimizer`);
* `norm_sub_sub_le_action`: confinement from the lower bound `L(i, y, v) ≥ |v| − C`;
* `exists_radius_continuation`: the continuation argument (the set of good times `τ` is closed
  under infima, by minimisation, and open to the left, by the backward step).
-/

public section

namespace CalvezLam.Internal

open MeasureTheory Set Filter InnerProductSpace
open scoped NNReal RealInnerProductSpace

variable {d : ℕ}

/-- The space `ℝᵈ`, for the section variable `d`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `d)))

variable {L : ℝ → 𝔼 → 𝔼 → ℝ} {I : ℝ → ℝ} {g : 𝔼 → ℝ} {T a s t : ℝ} {R : ℝ≥0}

/-- The action integrand of a Lipschitz curve is integrable on `[a, b] ⊆ [0, T)`. -/
theorem intervalIntegrable_action_of_le
    (hL : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ L z.1 z.2.1 z.2.2))
    (hI : BoundedVariationOn I (Ioo 0 T)) {b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T)
    {γ : ℝ → 𝔼} (hγ : LipschitzWith R γ) :
    IntervalIntegrable (fun s ↦ L (I s) (γ s) (deriv γ s)) volume a b := by
  refine (intervalIntegrable_action_of_lipschitzWith hL hI ⟨ha.trans hab, hb⟩ hγ).mono_set ?_
  rw [uIcc_of_le hab, uIcc_of_le (ha.trans hab)]
  exact Icc_subset_Icc ha le_rfl

/-- The action integral on `[a, t]` of a curve glued at `s ∈ [a, t]`. -/
theorem integral_glue_of_le {η γ : ℝ → 𝔼} (has : a ≤ s) (hst : s ≤ t)
    (hηint : IntervalIntegrable (fun r ↦ L (I r) (η r) (deriv η r)) volume a s)
    (hγint : IntervalIntegrable (fun r ↦ L (I r) (γ r) (deriv γ r)) volume s t) :
    (∫ r in a..t, L (I r) (glue s η γ r) (deriv (glue s η γ) r)) =
      (∫ r in a..s, L (I r) (η r) (deriv η r)) + ∫ r in s..t, L (I r) (γ r) (deriv γ r) := by
  have e1 : EqOn (fun r ↦ L (I r) (η r) (deriv η r))
      (fun r ↦ L (I r) (glue s η γ r) (deriv (glue s η γ) r)) (uIoo a s) := fun r hr ↦ by
    rw [uIoo_of_le has] at hr
    simp only [glue_of_le hr.2.le, deriv_glue_of_lt hr.2]
  have e2 : EqOn (fun r ↦ L (I r) (γ r) (deriv γ r))
      (fun r ↦ L (I r) (glue s η γ r) (deriv (glue s η γ) r)) (uIoo s t) := fun r hr ↦ by
    rw [uIoo_of_le hst] at hr
    simp only [glue_of_lt hr.1, deriv_glue_of_gt hr.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hηint.congr_uIoo e1)
    (hγint.congr_uIoo e2), intervalIntegral.integral_congr_uIoo e1,
    intervalIntegral.integral_congr_uIoo e2]

/-- The glued curve keeps the right endpoint value. -/
theorem glue_eq_of_le {η γ : ℝ → 𝔼} (hst : s ≤ t) (hjoin : η s = γ s) :
    glue s η γ t = γ t := by
  rcases hst.eq_or_lt with rfl | h
  · rw [glue_of_le le_rfl, hjoin]
  · exact glue_of_lt h

/-- The action on `[τ, t₀]` as a shifted action on `[0, t₀ − τ]`. -/
theorem integral_action_shift (τ t₀ : ℝ) (γ : ℝ → 𝔼) :
    (∫ s in τ..t₀, L (I s) (γ s) (deriv γ s)) =
      ∫ r in (0 : ℝ)..(t₀ - τ), L (I (τ + r)) (γ (τ + r)) (deriv (fun r ↦ γ (τ + r)) r) := by
  have h := intervalIntegral.integral_comp_add_left (a := 0) (b := t₀ - τ)
    (fun s ↦ L (I s) (γ s) (deriv γ s)) τ
  simp only [add_zero, add_sub_cancel] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  simp only [deriv_comp_const_add]

/-- A time shift of an `R`-Lipschitz curve is `R`-Lipschitz. -/
theorem lipschitzWith_comp_const_add {γ : ℝ → 𝔼} (hγ : LipschitzWith R γ) (τ : ℝ) :
    LipschitzWith R (fun r ↦ γ (τ + r)) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [dist_add_left] using hγ.dist_le_mul (τ + x) (τ + y)

/-- **Minimisers on `[τ, t₀]`.** Among the `R`-Lipschitz curves ending at `x` at time `t₀`, the
functional `g(γ(τ)) + ∫_τ^{t₀} L(I(s), γ(s), γ̇(s)) ds` attains its minimum. -/
theorem exists_lipschitzWith_minimizer_shift
    (hL : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ L z.1 z.2.1 z.2.2)) {p : ℝ → 𝔼 → 𝔼 → 𝔼}
    (hp : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ p z.1 z.2.1 z.2.2))
    (hsub : ∀ i y v v', L i y v + ⟪p i y v, v' - v⟫_ℝ ≤ L i y v') (hg : Continuous g)
    (hI : BoundedVariationOn I (Ioo 0 T)) {τ t₀ : ℝ} (hτ : 0 ≤ τ) (hτt : τ ≤ t₀) (ht₀ : t₀ < T)
    (R : ℝ≥0) (x : 𝔼) :
    ∃ γ : ℝ → 𝔼, LipschitzWith R γ ∧ γ t₀ = x ∧ ∀ ζ : ℝ → 𝔼, LipschitzWith R ζ → ζ t₀ = x →
      g (γ τ) + ∫ s in τ..t₀, L (I s) (γ s) (deriv γ s) ≤
        g (ζ τ) + ∫ s in τ..t₀, L (I s) (ζ s) (deriv ζ s) := by
  obtain ⟨η, hη, hηx, hmin⟩ := exists_lipschitzWith_minimizer (I := fun r ↦ I (τ + r))
    (T := T - τ) (t := t₀ - τ) hL hp hsub hg (boundedVariationOn_shift hI hτ)
    ⟨sub_nonneg.mpr hτt, by linarith⟩ R x
  have hγη : (fun r ↦ (fun s ↦ η (s - τ)) (τ + r)) = η := funext fun r ↦ by simp
  have hγ : LipschitzWith R (fun s ↦ η (s - τ)) := by
    simpa only [sub_eq_add_neg, add_comm _ (-τ)] using lipschitzWith_comp_const_add hη (-τ)
  refine ⟨fun s ↦ η (s - τ), hγ, by simpa using hηx, fun ζ hζ hζx ↦ ?_⟩
  have h := hmin (fun r ↦ ζ (τ + r)) (lipschitzWith_comp_const_add hζ τ)
    (by simpa using hζx)
  rw [integral_action_shift τ t₀ ζ, integral_action_shift τ t₀ (fun s ↦ η (s - τ)), hγη]
  simp only [sub_self, add_zero, add_sub_cancel_left] at h ⊢
  linarith

/-- **Confinement.** Under `L(i, y, v) ≥ |v| − C` for `i ∈ (−J, J)`, a Lipschitz curve moves at
most `∫_τ^t L + C (t − τ)` on `[τ, t] ⊆ [0, T)`. -/
theorem norm_sub_sub_le_action {J C : ℝ} (hLb : ∀ i ∈ Ioo (-J) J, ∀ y v : 𝔼, ‖v‖ - C ≤ L i y v)
    (hIJ : ∀ s ∈ Ioo 0 T, I s ∈ Ioo (-J) J) {τ : ℝ} (hτ : 0 ≤ τ) (hτt : τ ≤ t) (ht : t < T)
    {γ : ℝ → 𝔼} (hγ : LipschitzWith R γ)
    (hint : IntervalIntegrable (fun s ↦ L (I s) (γ s) (deriv γ s)) volume τ t) :
    ‖γ t - γ τ‖ - C * (t - τ) ≤ ∫ s in τ..t, L (I s) (γ s) (deriv γ s) := by
  have hac := hγ.lipschitzOnWith (s := uIcc τ t) |>.absolutelyContinuousOnInterval
  have h1 : ‖γ t - γ τ‖ ≤ ∫ s in τ..t, ‖deriv γ s‖ := by
    rw [← hac.integral_deriv_eq_sub_of_finiteDimensional]
    exact intervalIntegral.norm_integral_le_integral_norm hτt
  have hd : IntervalIntegrable (fun s ↦ ‖deriv γ s‖) volume τ t :=
    hac.intervalIntegrable_deriv_of_finiteDimensional.norm
  have h2 : ∫ s in τ..t, (‖deriv γ s‖ - C) ≤ ∫ s in τ..t, L (I s) (γ s) (deriv γ s) :=
    intervalIntegral.integral_mono_on_of_le_Ioo hτt (hd.sub intervalIntegrable_const) hint
      fun s hs ↦ hLb (I s) (hIJ s ⟨hτ.trans_lt hs.1, hs.2.trans ht⟩) (γ s) (deriv γ s)
  rw [intervalIntegral.integral_sub hd intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul] at h2
  linarith

/-- A segment with velocity `|v| ≤ R` is `R`-Lipschitz. -/
theorem lipschitzWith_segment {v : 𝔼} (hv : ‖v‖ ≤ R) (y : 𝔼) (τ : ℝ) :
    LipschitzWith R (fun s : ℝ ↦ y - (τ - s) • v) :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    have e : y - (τ - a) • v - (y - (τ - b) • v) = (a - b) • v := by
      rw [sub_sub_sub_cancel_left, ← sub_smul]
      congr 1
      ring
    rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, Real.dist_eq, mul_comm]
    exact mul_le_mul_of_nonneg_right hv (abs_nonneg _)

/-- The velocity of the segment `s ↦ y − (τ − s) v` is `v`. -/
theorem deriv_segment (y v : 𝔼) (τ s : ℝ) : deriv (fun s : ℝ ↦ y - (τ - s) • v) s = v := by
  have h := (((hasDerivAt_id s).const_sub τ).smul_const v).const_sub y
  simpa using h.deriv

variable {H : ℝ → 𝔼 → 𝔼 → ℝ}

/-- **Continuation of a local backward step** (supersolution side of Theorem 2). The radius `K`
depends only on `H, I, T, t₀, x₀, M₀`. -/
theorem exists_radius_continuation {T : ℝ} {I : ℝ → ℝ}
    (hH : ContDiff ℝ 2 (fun z : ℝ × 𝔼 × 𝔼 ↦ H z.1 z.2.1 z.2.2)) (hH1 : SatisfiesH1 H)
    (hL3 : SatisfiesL3 (lagrangian H)) (hI : BoundedVariationOn I (Set.Ioo 0 T))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 T) (x₀ : 𝔼) (M₀ : ℝ) :
    ∃ K : ℝ, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ w : ℝ → 𝔼 → ℝ,
      (∀ t ∈ Set.Icc 0 t₀, ∀ y, 0 ≤ w t y) →
      (∀ t ∈ Set.Icc 0 t₀, Continuous (w t)) →
      (∀ K' : ℝ, ∃ C : ℝ, ∀ s ∈ Set.Icc 0 t₀, ∀ t ∈ Set.Icc s t₀, ∀ y : 𝔼, ‖y‖ ≤ K' →
        w s y ≤ w t y + C * (t - s)) →
      w t₀ x₀ ≤ M₀ →
      (∃ R₁ : ℝ≥0, ∀ τ ∈ Set.Ioc 0 t₀, ∀ y : 𝔼, ‖y‖ ≤ K →
        ∃ v : 𝔼, ‖v‖ ≤ R₁ ∧ ∃ h : ℝ, 0 < h ∧ h ≤ τ ∧
          w (τ - h) (y - h • v) + ∫ s in (τ - h)..τ, lagrangian H (I s) (y - (τ - s) • v) v ≤
            w τ y + η * h) →
      ∃ γ : ℝ → 𝔼, (∃ R : ℝ≥0, LipschitzWith R γ) ∧ γ t₀ = x₀ ∧ ‖γ 0‖ ≤ K ∧
        w 0 (γ 0) + ∫ s in (0 : ℝ)..t₀, lagrangian H (I s) (γ s) (deriv γ s) ≤
          w t₀ x₀ + η * t₀ := by
  obtain ⟨J, hJ, hIJ⟩ := exists_mem_Ioo_of_boundedVariationOn hI
  obtain ⟨CΘ, hCΘ, Θ, hΘ, hΘs, hLb⟩ := hL3 J hJ
  obtain ⟨C₁, hC₁, hC⟩ := exists_mul_sub_le_of_superlinear hΘ hΘs 1
  have hLb' : ∀ i ∈ Ioo (-J) J, ∀ y v : 𝔼, ‖v‖ - (C₁ + CΘ) ≤ lagrangian H i y v :=
    fun i hi y v ↦ by
      have h1 := hLb i hi y v
      have h2 := hC ‖v‖ (norm_nonneg v)
      linarith
  refine ⟨‖x₀‖ + M₀ + t₀ + (C₁ + CΘ) * t₀, fun η hη w hw0 hwc hwlip hM ⟨R₁, hstep⟩ ↦ ?_⟩
  set K := ‖x₀‖ + M₀ + t₀ + (C₁ + CΘ) * t₀ with hK
  have hL := continuous_lagrangian hH hH1
  have hp := continuous_momentum hH hH1
  have hsub := fun i y v v' ↦ lagrangian_add_inner_momentum_le hH hH1 i y v v'
  have ht₀0 : 0 ≤ t₀ := ht₀.1.le
  have ht₀T : t₀ < T := ht₀.2
  have hint : ∀ {a b : ℝ} {γ : ℝ → 𝔼}, 0 ≤ a → a ≤ b → b ≤ t₀ → LipschitzWith R₁ γ →
      IntervalIntegrable (fun s ↦ lagrangian H (I s) (γ s) (deriv γ s)) volume a b :=
    fun ha hab hb hγ ↦ intervalIntegrable_action_of_le hL hI ha hab (hb.trans_lt ht₀T) hγ
  -- confinement of curves with action at most `M₀ + t₀`
  have hconf : ∀ τ ∈ Icc 0 t₀, ∀ γ : ℝ → 𝔼, LipschitzWith R₁ γ → γ t₀ = x₀ →
      w τ (γ τ) + ∫ s in τ..t₀, lagrangian H (I s) (γ s) (deriv γ s) ≤
        w t₀ x₀ + η * (t₀ - τ) → ‖γ τ‖ ≤ K := by
    intro τ hτ γ hγ hγx hle
    have h1 := norm_sub_sub_le_action hLb' hIJ hτ.1 hτ.2 ht₀T hγ (hint hτ.1 hτ.2 le_rfl hγ)
    rw [hγx] at h1
    have h2 := hw0 τ hτ (γ τ)
    have h3 : η * (t₀ - τ) ≤ t₀ := by
      have := mul_le_of_le_one_left (sub_nonneg.mpr hτ.2) hη.2
      linarith [hτ.1]
    have h4 : (C₁ + CΘ) * (t₀ - τ) ≤ (C₁ + CΘ) * t₀ :=
      mul_le_mul_of_nonneg_left (by linarith [hτ.1]) (by linarith)
    have h5 := norm_sub_le x₀ (x₀ - γ τ)
    rw [sub_sub_cancel] at h5
    linarith
  -- the set of good times
  set S : Set ℝ := {τ | τ ∈ Icc 0 t₀ ∧ ∃ γ : ℝ → 𝔼, LipschitzWith R₁ γ ∧ γ t₀ = x₀ ∧
    w τ (γ τ) + ∫ s in τ..t₀, lagrangian H (I s) (γ s) (deriv γ s) ≤
      w t₀ x₀ + η * (t₀ - τ)} with hS
  have hcst : LipschitzWith R₁ (fun _ : ℝ ↦ x₀) := (LipschitzWith.const x₀).weaken bot_le
  have ht₀S : t₀ ∈ S := ⟨⟨ht₀0, le_rfl⟩, fun _ ↦ x₀, hcst, rfl, by simp⟩
  have hbdd : BddBelow S := ⟨0, fun τ hτ ↦ hτ.1.1⟩
  set τs := sInf S with hτs
  have hτs0 : 0 ≤ τs := le_csInf ⟨t₀, ht₀S⟩ fun τ hτ ↦ hτ.1.1
  have hτst : τs ≤ t₀ := csInf_le hbdd ht₀S
  obtain ⟨γs, hγs, hγsx, hmin⟩ := exists_lipschitzWith_minimizer_shift hL hp hsub
    (hwc τs ⟨hτs0, hτst⟩) hI hτs0 hτst ht₀T R₁ x₀
  obtain ⟨Cw, hCw⟩ := hwlip K
  obtain ⟨CL, hCL⟩ := exists_norm_le_of_continuous hL J K 0
  -- closure: the infimum is a good time
  have hτsS : τs ∈ S := by
    refine ⟨⟨hτs0, hτst⟩, γs, hγs, hγsx, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
    have hD : 0 < |Cw| + |CL| + 1 := by positivity
    obtain ⟨τ, hτS, hτlt⟩ := exists_lt_of_csInf_lt ⟨t₀, ht₀S⟩
      (show sInf S < τs + ε / (|Cw| + |CL| + 1) by linarith [div_pos hε hD])
    have hττ : τs ≤ τ := csInf_le hbdd hτS
    obtain ⟨⟨hτ0, hτt⟩, γ, hγ, hγx, hle⟩ := hτS
    have hyK := hconf τ ⟨hτ0, hτt⟩ γ hγ hγx hle
    have hcy : LipschitzWith R₁ (fun _ : ℝ ↦ γ τ) := (LipschitzWith.const _).weaken bot_le
    have h1 := hmin (glue τ (fun _ ↦ γ τ) γ) (lipschitzWith_glue hcy hγ rfl)
      ((glue_eq_of_le (η := fun _ ↦ γ τ) hτt rfl).trans hγx)
    rw [integral_glue_of_le hττ hτt (hint hτs0 hττ hτt hcy) (hint hτ0 hτt le_rfl hγ),
      glue_of_le hττ] at h1
    simp only [deriv_const'] at h1
    have h2 : ‖∫ s in τs..τ, lagrangian H (I s) (γ τ) 0‖ ≤ |CL| * |τ - τs| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
        rw [uIoc_of_le hττ] at hs
        exact (hCL (I s) (hIJ s ⟨hτs0.trans_lt hs.1, hs.2.trans_lt (hτt.trans_lt ht₀T)⟩)
          (γ τ) 0 hyK (by simp)).trans (le_abs_self _)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hττ)] at h2
    have h3 := hCw τs ⟨hτs0, hτst⟩ τ ⟨hττ, hτt⟩ (γ τ) hyK
    have h4 : Cw * (τ - τs) ≤ |Cw| * (τ - τs) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (sub_nonneg.mpr hττ)
    have h5 : η * (t₀ - τ) ≤ η * (t₀ - τs) := mul_le_mul_of_nonneg_left (by linarith) hη.1.le
    have h6 : (|Cw| + |CL| + 1) * (τ - τs) ≤ ε := by
      have := (lt_div_iff₀' hD).mp (show τ - τs < ε / (|Cw| + |CL| + 1) by linarith)
      linarith
    have h7 : 0 ≤ τ - τs := sub_nonneg.mpr hττ
    nlinarith [le_abs_self (∫ s in τs..τ, lagrangian H (I s) (γ τ) 0)]
  -- step back: the infimum is `0`
  obtain ⟨-, γ, hγ, hγx, hle⟩ := hτsS
  have hτs_zero : τs = 0 := by
    by_contra hne
    have hpos : 0 < τs := lt_of_le_of_ne hτs0 (Ne.symm hne)
    have hyK := hconf τs ⟨hτs0, hτst⟩ γ hγ hγx hle
    obtain ⟨v, hv, h, hh0, hhτ, hineq⟩ := hstep τs ⟨hpos, hτst⟩ (γ τs) hyK
    have hσ := lipschitzWith_segment hv (γ τs) τs
    have hjoin : (fun s : ℝ ↦ γ τs - (τs - s) • v) τs = γ τs := by simp
    have hmem : τs - h ∈ S := by
      refine ⟨⟨by linarith, by linarith⟩, glue τs (fun s : ℝ ↦ γ τs - (τs - s) • v) γ,
        lipschitzWith_glue hσ hγ hjoin, (glue_eq_of_le hτst hjoin).trans hγx, ?_⟩
      rw [integral_glue_of_le (by linarith) hτst (hint (by linarith) (by linarith) hτst hσ)
        (hint hτs0 hτst le_rfl hγ), glue_of_le (by linarith)]
      simp only [deriv_segment]
      have e : τs - (τs - h) = h := by ring
      rw [e]
      linarith
    have := csInf_le hbdd hmem
    linarith
  rw [hτs_zero] at hle
  refine ⟨γ, ⟨R₁, hγ⟩, hγx, hconf 0 ⟨le_rfl, ht₀0⟩ γ hγ hγx hle, ?_⟩
  rwa [sub_zero] at hle

end CalvezLam.Internal
