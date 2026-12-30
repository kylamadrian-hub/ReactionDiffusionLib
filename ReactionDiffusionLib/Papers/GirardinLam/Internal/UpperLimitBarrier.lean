/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.GirardinLam.Internal.LVComparison
public import ReactionDiffusionLib.Papers.GirardinLam.Internal.SlowTailDeltaWave
public import ReactionDiffusionLib.LVTravelingWaves.IsLVTravelingWave
public import ReactionDiffusionLib.Papers.GirardinLam.Internal.LambdaU
import ReactionDiffusionLib.Papers.GirardinLam.Internal.SecondLimit
import ReactionDiffusionLib.Papers.GirardinLam.Internal.WaveSuperPair
import ReactionDiffusionLib.Competition.Internal.Wave.NonnegWave

/-!
# The upper bound behind the `u`-front from a KPP barrier

The argument of `secondLimit` (the `F_δ` wave as a super-pair on a moving left half-line,
`WaveSuperPair`) with an abstract barrier `u ≤ e^{Λx₀}e^{−Λ(x − (Λ + 1/Λ)t)}` for one fixed
`Λ` and an abstract invasion region `(ν + ε)t < x < (S − ε)t` of `v`. Used for Theorem 1.3
(`Λ = Λ(c₂, c₁)`, `S = c₁`), where the condition of the paper's Proposition 1.6 is
`λ(c)(c₁ − c) < λ(c₂)(c₁ − c₂) = Λ(c₁ − (Λ² + 1)/Λ)` for `c > c₂` (§4.3, conditions (3)–(6)).

## Main statements

* `GirardinLam.Internal.upperLimit_core`
* `GirardinLam.Internal.upperLimit_of_barrier`
-/

public section

namespace GirardinLam.Internal

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition

variable {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- The core of `upperLimit_of_barrier`, after the choice of `δ`, the wave and `σ`. -/
theorem upperLimit_core (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (hb : 1 < b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {Λ x₀ ν S c c₀ σ δ η ε lm : ℝ}
    (hΛ0 : 0 < Λ)
    (hx₀ : ∀ t, 0 ≤ t → ∀ x, u t x ≤ exp (Λ * x₀) * exp (-(Λ * (x - (Λ + 1 / Λ) * t))))
    (hvinv : ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (ν + ε) * t < x →
      x < (S - ε) * t → |u t x| + |v t x - 1| ≤ η)
    (hσΛν : Λ + 1 / Λ ≤ ν) (hνσ : ν < σ) (hσS : σ < S) (hcc₀ : c < c₀)
    (hε : 0 < ε) (hη : 0 < η) (hδ0 : 0 < δ) (hδ2 : δ < 1 / 2) (hδη : 8 * δ ≤ η)
    (hlm0 : 0 < lm) (hlmΛ : lm < Λ)
    (hbr : 0 < Λ * σ - Λ ^ 2 - 1 - lm * (σ - c))
    {φ ψ : ℝ → ℝ} (hW : IsLVDeltaWave d r a b δ c φ ψ) (hmono : ∀ ξ, deriv φ ξ < 0 ∧ 0 < deriv ψ ξ)
    (hbds : ∀ ξ, 0 < φ ξ ∧ φ ξ < 1 + δ ∧ 0 < ψ ξ ∧ ψ ξ < 1 - 2 * δ) {κ ξs : ℝ} (hκ : 0 < κ)
    (htail : ∀ ξ, ξs ≤ ξ → κ * Real.exp (-(lm * ξ)) ≤ φ ξ) :
    ∀ᶠ t in atTop, ∀ x, c₀ * t < x → x < (S - ε) * t → |u t x| + |v t x - 1| ≤ η := by
  have hb0 : 0 < b := by linarith
  have hmem := lvClassical_mem_Icc hd hr ha₀.le hb0.le hu₀I hv₀I hsol
  set σΛ := Λ + 1 / Λ with hσΛ
  have hΛσΛ : Λ * σΛ = Λ ^ 2 + 1 := by rw [hσΛ]; field_simp
  set c₂ := (ν + σ) / 2 with hc₂
  have hc₂2 : ν < c₂ := by rw [hc₂]; linarith
  have hc₂Λ : σΛ < c₂ := by rw [hc₂]; linarith
  have hc₂σ : c₂ < σ := by rw [hc₂]; linarith
  set ε₂ := min (min ((c₂ - ν) / 2) ((S - σ) / 2)) ε with hε₂
  have hε₂0 : 0 < ε₂ := lt_min (lt_min (by linarith) (by linarith)) hε
  have hε₂a : ε₂ ≤ (c₂ - ν) / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hε₂b : ε₂ ≤ (S - σ) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε₂c : ε₂ ≤ ε := min_le_right _ _
  clear_value c₂ ε₂
  -- facts on the wave
  have hbδ : 1 ≤ deltaB b δ := (one_lt_deltaB hb hδ0.le hδ2).le
  obtain ⟨hφbot, hψbot⟩ := hW.tendsto_atBot hbδ
  have hφtop := hW.2.2.2.2.2.2.1
  have hψtop := hW.2.2.2.2.2.2.2
  have hφanti : StrictAnti φ := strictAnti_of_deriv_neg fun x => (hmono x).1
  have hψmono : StrictMono ψ := strictMono_of_deriv_pos fun x => (hmono x).2
  obtain ⟨ξst, hξst⟩ : ∃ ξst, ∀ ξ, ξ ≤ ξst → 1 ≤ φ ξ := by
    have := hφbot.eventually (lt_mem_nhds (show (1 : ℝ) < 1 + δ by linarith))
    obtain ⟨z, hz⟩ := eventually_atBot.1 this
    exact ⟨z, fun ξ hξ => (hz ξ hξ).le⟩
  set ε₁ := min (min (δ / a) (2 * δ * ψ ξst)) (η / 4) with hε₁
  have hε₁0 : 0 < ε₁ :=
    lt_min (lt_min (by positivity) (by have := (hbds ξst).2.2.1; positivity)) (by positivity)
  have haε₁ : a * ε₁ ≤ δ := by
    have : ε₁ ≤ δ / a := (min_le_left _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ ha₀] at this; linarith
  have hε₁η : ε₁ ≤ η / 4 := min_le_right _ _
  have hεψ : ∀ ξ, φ ξ < 1 → ε₁ ≤ 2 * δ * ψ ξ := by
    intro ξ hξ
    have h1 : ξst < ξ := by
      by_contra hcon; push Not at hcon; linarith [hξst ξ hcon]
    have h2 := hψmono h1
    have : ε₁ ≤ 2 * δ * ψ ξst := (min_le_left _ _).trans (min_le_right _ _)
    exact this.trans (mul_le_mul_of_nonneg_left h2.le (by positivity))
  obtain ⟨ξε, hξε⟩ : ∃ ξε, ∀ ξ, ξ ≤ ξε → ψ ξ ≤ ε₁ := by
    have := hψbot.eventually (gt_mem_nhds hε₁0)
    obtain ⟨z, hz⟩ := eventually_atBot.1 this
    exact ⟨z, fun ξ hξ => (hz ξ hξ).le⟩
  obtain ⟨k, hk0, hk⟩ := exists_exp_lower_of_antitone hφanti.antitone hκ hlm0.le
    (fun ξ hξ => htail ξ hξ) ξst
  obtain ⟨Ξ, hΞ⟩ : ∃ Ξ, ∀ ξ, Ξ ≤ ξ → φ ξ ≤ η / 4 ∧ 1 - 2 * δ - η / 4 ≤ ψ ξ := by
    have h1 := hφtop.eventually (gt_mem_nhds (show (0 : ℝ) < η / 4 by positivity))
    have h2 := hψtop.eventually (lt_mem_nhds (show 1 - 2 * δ - η / 4 < 1 - 2 * δ by linarith))
    obtain ⟨z, hz⟩ := eventually_atTop.1 (h1.and h2)
    exact ⟨z, fun ξ hξ => ⟨(hz ξ hξ).1.le, (hz ξ hξ).2.le⟩⟩
  -- the barriers
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hvinv ε₂ hε₂0 (2 * δ) (by positivity))
  set Ta := (Λ * x₀ - Real.log k + (Λ - lm) * |ξst|) / (Λ * (c₂ - σΛ)) with hTa
  set Tb := (|ξε| + 1) / (c₂ - ν - ε₂) with hTb
  set T := max (max T₁ 1) (max Ta Tb) with hT
  have hT1 : 1 ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hTT₁ : T₁ ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hTa' : Λ * x₀ - Real.log k + (Λ - lm) * |ξst| ≤ Λ * (c₂ - σΛ) * T := by
    have hpos : 0 < Λ * (c₂ - σΛ) := mul_pos hΛ0 (by linarith)
    have : Ta ≤ T := (le_max_left _ _).trans (le_max_right _ _)
    rw [hTa, div_le_iff₀ hpos] at this
    linarith
  have hTb' : |ξε| + 1 ≤ (c₂ - ν - ε₂) * T := by
    have hpos : 0 < c₂ - ν - ε₂ := by linarith
    have : Tb ≤ T := (le_max_right _ _).trans (le_max_right _ _)
    rw [hTb, div_le_iff₀ hpos] at this
    linarith
  clear_value T
  have hT0 : 0 < T := by linarith
  -- the comparison
  set Y := (c₂ - c) * T with hY
  set X : ℝ → ℝ := fun t => c₂ * T + σ * (t - T) with hX
  have hXc : Continuous X := by fun_prop
  have hlogk : ∀ z : ℝ, k * exp (-(lm * z)) = exp (Real.log k - lm * z) := by
    intro z; rw [exp_sub, exp_log hk0, exp_neg]; field_simp
  have hbar : ∀ t, 0 ≤ t → ∀ x, u t x ≤ exp (Λ * x₀ - Λ * (x - σΛ * t)) := by
    intro t ht x
    have := hx₀ t ht x
    rw [← exp_add] at this
    convert this using 2
  have hc₂S : 0 < S - ε₂ - c₂ := by linarith
  have hXlow : ∀ t, T ≤ t → (ν + ε₂) * t < X t := by
    intro t ht
    have h1 := mul_pos (show 0 < c₂ - ν - ε₂ by linarith) hT0
    have h2 := mul_nonneg (show 0 ≤ σ - ν - ε₂ by linarith) (show 0 ≤ t - T by linarith)
    simp only [hX]
    linarith
  have hXup : ∀ t, T ≤ t → X t < (S - ε₂) * t := by
    intro t ht
    have h1 := mul_pos hc₂S hT0
    have h2 := mul_nonneg (show 0 ≤ S - ε₂ - σ by linarith) (show 0 ≤ t - T by linarith)
    simp only [hX]
    linarith
  have hΛlm : 0 ≤ Λ - lm := by linarith
  have hcomp := lvClassical_le_deltaWave hd hr ha₀.le hb.le hu₀I hv₀I hsol (δ := δ) (c := c)
    (Y := Y) (ε := ε₁) (T := T) hT0.le hXc hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1
    (fun ξ => (hbds ξ).1.le) (fun ξ => (hbds ξ).2.2.1.le)
    (fun ξ => by linarith [(hbds ξ).2.2.2]) hε₁0.le haε₁ hεψ
    (fun x hx => by
      have hξ : x - c * T - Y = x - c₂ * T := by rw [hY]; ring
      rw [hξ]
      have hx' : x ≤ c₂ * T := by simpa [hX] using hx
      refine ⟨le_min (hmem T hT0.le x).1.2 ?_, max_le (hmem T hT0.le x).2.1 ?_⟩
      · by_cases h1 : x - c₂ * T ≤ ξst
        · exact (hmem T hT0.le x).1.2.trans (hξst _ h1)
        · push Not at h1
          refine (hbar T hT0.le x).trans (le_trans ?_ (hk _ h1.le))
          rw [hlogk]
          apply exp_le_exp.2
          have hξa : -(x - c₂ * T) ≤ |ξst| := by linarith [neg_abs_le ξst]
          have h3 : (Λ - lm) * (-(x - c₂ * T)) ≤ (Λ - lm) * |ξst| :=
            mul_le_mul_of_nonneg_left hξa hΛlm
          linarith
      · by_cases h1 : x - c₂ * T ≤ ξε
        · linarith [hξε _ h1, (hmem T hT0.le x).2.1]
        · push Not at h1
          have hl : (ν + ε₂) * T < x := by
            have := neg_abs_le ξε
            linarith
          have hr' : x < (S - ε₂) * T := by
            have := mul_pos hc₂S hT0
            linarith
          have hv := hT₁ T hTT₁ x hl hr'
          have := abs_nonneg (u T x)
          have : 1 - 2 * δ ≤ v T x := by
            have := neg_abs_le (v T x - 1); linarith
          linarith [(hbds (x - c₂ * T)).2.2.2])
    (fun t ht => by
      have hs : 0 ≤ t - T := by linarith
      have ht0 : 0 ≤ t := by linarith
      have hξ : X t - c * t - Y = (σ - c) * (t - T) := by rw [hX, hY]; ring
      rw [hξ]
      refine ⟨le_min (hmem t ht0 (X t)).1.2 ?_, max_le (hmem t ht0 (X t)).2.1 ?_⟩
      · by_cases h1 : (σ - c) * (t - T) ≤ ξst
        · exact (hmem t ht0 _).1.2.trans (hξst _ h1)
        · push Not at h1
          refine (hbar t ht0 (X t)).trans (le_trans ?_ (hk _ h1.le))
          rw [hlogk]
          apply exp_le_exp.2
          have hXt : X t - σΛ * t = (c₂ - σΛ) * T + (σ - σΛ) * (t - T) := by rw [hX]; ring
          rw [hXt]
          have h2 := mul_nonneg hs hbr.le
          have h3 : 0 ≤ (Λ - lm) * |ξst| := mul_nonneg hΛlm (abs_nonneg _)
          have e : Λ * ((σ - σΛ) * (t - T)) =
              (t - T) * (Λ * σ - Λ ^ 2 - 1 - lm * (σ - c)) + lm * ((σ - c) * (t - T)) := by
            linear_combination (T - t) * hΛσΛ
          have e2 : Λ * ((c₂ - σΛ) * T + (σ - σΛ) * (t - T)) =
              Λ * (c₂ - σΛ) * T + Λ * ((σ - σΛ) * (t - T)) := by ring
          rw [e2, e]
          linarith
      · have hv := hT₁ t (hTT₁.trans ht) (X t) (hXlow t ht) (hXup t ht)
        have := abs_nonneg (u t (X t))
        have : 1 - 2 * δ ≤ v t (X t) := by
          have := neg_abs_le (v t (X t) - 1); linarith
        linarith [(hbds ((σ - c) * (t - T))).2.2.2])
  -- conclusion
  filter_upwards [eventually_ge_atTop T,
    eventually_ge_atTop ((Ξ + (c₂ - c) * T) / (c₀ - c))] with t ht htΞ x hx1 hx2
  have ht0 : 0 ≤ t := by linarith
  obtain ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩ := hmem t ht0 x
  rw [abs_of_nonneg hu0, abs_of_nonpos (by linarith)]
  by_cases hxX : x ≤ X t
  · obtain ⟨h1, h2⟩ := hcomp t ht x hxX
    have hξ : Ξ ≤ x - c * t - Y := by
      rw [div_le_iff₀ (by linarith)] at htΞ
      have := mul_lt_mul_of_pos_right hx1 (show (0 : ℝ) < 1 by norm_num)
      rw [hY]
      linarith
    obtain ⟨hφΞ, hψΞ⟩ := hΞ _ hξ
    have hu' : u t x ≤ η / 4 := h1.trans ((min_le_right _ _).trans hφΞ)
    have hv' : ψ (x - c * t - Y) - ε₁ ≤ v t x := (le_max_right _ _).trans h2
    linarith
  · push Not at hxX
    have hl : (ν + ε₂) * t < x := (hXlow t ht).trans hxX
    have hr' : x < (S - ε₂) * t := by
      have : (S - ε) * t ≤ (S - ε₂) * t := mul_le_mul_of_nonneg_right (by linarith) ht0
      linarith
    have hv := hT₁ t (hTT₁.trans ht) x hl hr'
    rw [abs_of_nonneg hu0, abs_of_nonpos (by linarith)] at hv
    linarith

/-- Choice of `δ` and of the slow-tail `F_δ` wave for `upperLimit_of_barrier`. -/
theorem exists_upper_delta (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 1 < b)
    {c' c Λ S η : ℝ} (hc'c : c' < c) (hc0 : 0 < c)
    (hnn : ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c' U V ∧ ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ)
    (hlΛ : lambdaU a c < Λ) (hlS : lambdaU a c * (S - c) < Λ * (S - (Λ + 1 / Λ)))
    (hη : 0 < η) :
    ∃ δ, 0 < δ ∧ δ < 1 / 2 ∧ 8 * δ ≤ η ∧ 0 < deltaLam a δ c ∧ deltaLam a δ c < Λ ∧
      deltaLam a δ c * (S - c) < Λ * (S - (Λ + 1 / Λ)) ∧
      ∃ φ ψ : ℝ → ℝ, IsLVDeltaWave d r a b δ c φ ψ ∧
        (∀ ξ, deriv φ ξ < 0 ∧ 0 < deriv ψ ξ) ∧
        (∀ ξ, 0 < φ ξ ∧ φ ξ < 1 + δ ∧ 0 < ψ ξ ∧ ψ ξ < 1 - 2 * δ) ∧
        ∃ κ ξs : ℝ, 0 < κ ∧ ∀ ξ, ξs ≤ ξ → κ * Real.exp (-(deltaLam a δ c * ξ)) ≤ φ ξ := by
  have h1 := exists_slowTail_lvDeltaWave hd hr ha₀ ha₁ hb hc'c hnn
  have hg := continuous_deltaLam a c
  have hg0 : deltaLam a 0 c = lambdaU a c := by
    simp only [deltaLam, lambdaU, mul_zero, sub_zero, add_zero, one_mul]
  have h2 : ∀ᶠ δ in 𝓝 (0 : ℝ), deltaLam a δ c < Λ :=
    hg.continuousAt.eventually (gt_mem_nhds (by change deltaLam a 0 c < Λ; rw [hg0]; exact hlΛ))
  have hg' : Continuous fun δ => deltaLam a δ c * (S - c) := hg.mul continuous_const
  have h3 : ∀ᶠ δ in 𝓝 (0 : ℝ), deltaLam a δ c * (S - c) < Λ * (S - (Λ + 1 / Λ)) :=
    hg'.continuousAt.eventually (gt_mem_nhds (by
      change deltaLam a 0 c * (S - c) < _; rw [hg0]; exact hlS))
  have h5 : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < η / 8 := gt_mem_nhds (by positivity)
  have h6 : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < 1 / 2 := gt_mem_nhds (by norm_num)
  have h7 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), deltaLam a δ c < Λ ∧
      deltaLam a δ c * (S - c) < Λ * (S - (Λ + 1 / Λ)) ∧ δ < η / 8 ∧ δ < 1 / 2 :=
    nhdsWithin_le_nhds (h2.and (h3.and (h5.and h6)))
  have h8 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, ⟨φ, ψ, hW, hm, hbd, κ, C, ξs, hκ, ht⟩, ⟨hΛδ, hSδ, hηδ, hδ2⟩, hδ0⟩ :=
    (h1.and (h7.and h8)).exists
  have hpos : 0 < deltaLam a δ c :=
    deltaLam_pos (by have := mul_pos hδ0 ha₀; linarith) hc0
  exact ⟨δ, hδ0, hδ2, by linarith, hpos, hΛδ, hSδ, φ, ψ, hW, hm, hbd, κ, ξs, hκ,
    fun ξ hξ => (ht ξ hξ).1⟩

/-- **Upper bound behind the `u`-front from a KPP barrier**: under the barrier
`u ≤ e^{Λx₀}e^{−Λ(x − (Λ + 1/Λ)t)}`, the invasion of `v` on `(ν + ε)t < x < (S − ε)t`
(`Λ + 1/Λ ≤ ν < S`) and a speed `c < c₀` above a nonnegative wave speed with `λ(c) < Λ` and
`λ(c)(S − c) < Λ(S − (Λ + 1/Λ))`, `(u, v) → (0, 1)` on `c₀t < x < (S − ε)t`. -/
theorem upperLimit_of_barrier (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hb : 1 < b) (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {Λ x₀ ν S c₀ : ℝ} (hΛ0 : 0 < Λ)
    (hx₀ : ∀ t, 0 ≤ t → ∀ x, u t x ≤ exp (Λ * x₀) * exp (-(Λ * (x - (Λ + 1 / Λ) * t))))
    (hvinv : ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (ν + ε) * t < x →
      x < (S - ε) * t → |u t x| + |v t x - 1| ≤ η)
    (hσΛν : Λ + 1 / Λ ≤ ν) (hνS : ν < S)
    (hc : ∃ c c', c' < c ∧ c < c₀ ∧ (∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c' U V ∧
      ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) ∧ lambdaU a c < Λ ∧
      lambdaU a c * (S - c) < Λ * (S - (Λ + 1 / Λ))) :
    ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, c₀ * t < x →
      x < (S - ε) * t → |u t x| + |v t x - 1| ≤ η := by
  intro ε hε η hη
  by_cases hc₀ν : ν < c₀
  · filter_upwards [hvinv (min ε (c₀ - ν)) (lt_min hε (by linarith)) η hη,
      eventually_ge_atTop 0] with t h ht x hx1 hx2
    apply h x
    · have : (ν + min ε (c₀ - ν)) * t ≤ c₀ * t :=
        mul_le_mul_of_nonneg_right (by linarith [min_le_right ε (c₀ - ν)]) ht
      linarith
    · have : (S - ε) * t ≤ (S - min ε (c₀ - ν)) * t :=
        mul_le_mul_of_nonneg_right (by linarith [min_le_left ε (c₀ - ν)]) ht
      linarith
  push Not at hc₀ν
  obtain ⟨c, c', hc'c, hcc₀, hnn, hlΛ, hlS⟩ := hc
  have hb0 : 0 < b := by linarith
  have hc'a : 2 * Real.sqrt (1 - a) ≤ c' := by
    obtain ⟨U, V, hW, hn⟩ := hnn
    exact Competition.Internal.Wave.lvWave_two_mul_sqrt_le ha₀ ha₁ hb0 hW hn
  have hc0 : 0 < c := lt_of_le_of_lt (by positivity) (hc'a.trans_lt hc'c)
  obtain ⟨δ, hδ0, hδ2, hδη, hlm0, hlmΛ, hlmS, φ, ψ, hW, hmono, hbds, κ, ξs, hκ, htail⟩ :=
    exists_upper_delta hd hr ha₀ ha₁ hb hc'c hc0 hnn hlΛ hlS hη
  set lm := deltaLam a δ c with hlm
  set σs := (Λ * (Λ + 1 / Λ) - lm * c) / (Λ - lm) with hσs
  have hΛlm : 0 < Λ - lm := by linarith
  have hσsS : σs < S := by
    rw [hσs, div_lt_iff₀ hΛlm]
    nlinarith
  set σ := (max ν σs + S) / 2 with hσ
  have hνσ : ν < σ := by rw [hσ]; linarith [le_max_left ν σs, max_lt hνS hσsS]
  have hσsσ : σs < σ := by rw [hσ]; linarith [le_max_right ν σs, max_lt hνS hσsS]
  have hσS : σ < S := by rw [hσ]; linarith [max_lt hνS hσsS]
  have hΛσΛ : Λ * (Λ + 1 / Λ) = Λ ^ 2 + 1 := by field_simp
  have hbr : 0 < Λ * σ - Λ ^ 2 - 1 - lm * (σ - c) := by
    have h1 : (Λ - lm) * σs = Λ * (Λ + 1 / Λ) - lm * c := by
      rw [hσs]; field_simp
    have h2 : (Λ - lm) * σs < (Λ - lm) * σ := mul_lt_mul_of_pos_left hσsσ hΛlm
    nlinarith
  exact upperLimit_core hd hr ha₀ hb hu₀I hv₀I hsol hΛ0 hx₀ hvinv hσΛν hνσ hσS hcc₀ hε hη
    hδ0 hδ2 hδη hlm0 hlmΛ hbr hW hmono hbds hκ htail

end GirardinLam.Internal

end
