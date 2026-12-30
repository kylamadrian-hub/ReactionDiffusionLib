/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.IsLVClassicalSolution
public import ReactionDiffusionLib.Papers.LiuLiuLam.I.SatisfiesHInfty
public import ReactionDiffusionLib.Papers.LiuLiuLam.I.CNlp
public import ReactionDiffusionLib.Papers.LiuLiuLam.I.LlwSpeeds
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IMidCompare
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IMidCone
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IMidWave
import ReactionDiffusionLib.Papers.GirardinLam.Internal.SecondLimit
import ReactionDiffusionLib.Papers.GirardinLam.Internal.VInvasion

/-!
# The zone where `(u, v) → (0, 1)` in Theorem 1.3 (weak competition, `dr > 1`)

Q. Liu, S. Liu, K.-Y. Lam I, Theorem 1.3, second limit of (b):
`lim_{t→∞} sup_{(c₂+η)t<x<(c₁−η)t} (|u| + |v − 1|) = 0`, `c₁ = 2√(dr)`,
`c₂ = max{c_LLW, c_nlp}`.

Proof. Fix `c₀ > c₂` with `c₀ ≤ 2` (for `c₀ > 2` this is the invasion of `v` alone). Take a
strictly monotone wave `(U, V)` of speed `c < c₀` with `U ≥ κe^{−λξ}` at `+∞`, `λ = λ₋(c)`,
`f(c) = 2λ + 2√a < 2√(dr)`, and the enlarged pair `(Ū, V̲) = (min(U + q₀, (1 + θ)U), V − p)`
at a speed `c' ∈ (c, c₀)`. With `Λ = λ + √a` and `σ ∈ (max(2, 2λ + 2√a), 2√(dr))`, compare
`(u, v)` with `(Ū, V̲)(x − c't − Y)` on the moving strip
`{t ≥ T, (c'/2)t ≤ x ≤ c_F T + σ(t − T)}`, `c_F ∈ (max(2, Λ + 1/Λ), σ)`:
* at `t = T` and on the left curve: `u ≤ k₁ + e`, `v ≥ k₂ − e` on cones inside
  `(c'/4, 2√(dr))` (`goodLower_v_wide`, `coexist_bounds_v`), and the KPP barrier
  `u ≤ e^{Λx₀}e^{−Λ(x − (Λ + 1/Λ)t)}` where `Ū` is small;
* on the right curve (inside the invasion zone of `v`): `u ≈ 0`, `v ≈ 1`, and the barrier,
  with `Λσ − Λ² − 1 − λ(σ − c) = √a(σ − 2λ − 2√a) > 0`.

## Main statements

* `LiuLiuLam.Internal.PartI.midWave_limits`
* `LiuLiuLam.Internal.PartI.middle_zone`
-/

public section

namespace LiuLiuLam.Internal.PartI

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  LiuLiuLam.Internal LiuLiuLam.Internal.ThmB GirardinLam.Internal

variable {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- Cut-offs for the enlarged pair: `Ū ≥ k₁ + g` and `V ≤ k₂ + p/2` far left, `U ≤ η/4` and
`V ≥ 1 − η/4` far right. -/
theorem midWave_limits {U V : ℝ → ℝ} {k₁ k₂ q₀ θ p η : ℝ} (hUbot : Tendsto U atBot (𝓝 k₁))
    (hVbot : Tendsto V atBot (𝓝 k₂)) (hUtop : Tendsto U atTop (𝓝 0))
    (hVtop : Tendsto V atTop (𝓝 1)) (hk₁ : 0 < k₁) (hq₀ : 0 < q₀) (hθ : 0 < θ) (hp : 0 < p)
    (hη : 0 < η) :
    ∃ g ξ₁ ξ₂ Ξ : ℝ, 0 < g ∧ (∀ ξ, ξ ≤ ξ₁ → k₁ + g ≤ min (U ξ + q₀) ((1 + θ) * U ξ)) ∧
      (∀ ξ, ξ ≤ ξ₂ → V ξ ≤ k₂ + p / 2) ∧ ∀ ξ, Ξ ≤ ξ → U ξ ≤ η / 4 ∧ 1 - η / 4 ≤ V ξ := by
  have hmUk : k₁ < min (k₁ + q₀) ((1 + θ) * k₁) := lt_min (by linarith) (by nlinarith)
  obtain ⟨ξ₁, hξ₁⟩ : ∃ ξ₁, ∀ ξ, ξ ≤ ξ₁ →
      k₁ + (min (k₁ + q₀) ((1 + θ) * k₁) - k₁) / 2 ≤ min (U ξ + q₀) ((1 + θ) * U ξ) := by
    have hlim : Tendsto (fun ξ => min (U ξ + q₀) ((1 + θ) * U ξ)) atBot
        (𝓝 (min (k₁ + q₀) ((1 + θ) * k₁))) :=
      (hUbot.add_const q₀).min (hUbot.const_mul (1 + θ))
    have := hlim.eventually (lt_mem_nhds
      (show k₁ + (min (k₁ + q₀) ((1 + θ) * k₁) - k₁) / 2 < min (k₁ + q₀) ((1 + θ) * k₁) by
        linarith))
    obtain ⟨z, hz⟩ := eventually_atBot.1 this
    exact ⟨z, fun ξ hξ => (hz ξ hξ).le⟩
  obtain ⟨ξ₂, hξ₂⟩ : ∃ ξ₂, ∀ ξ, ξ ≤ ξ₂ → V ξ ≤ k₂ + p / 2 := by
    have := hVbot.eventually (gt_mem_nhds (show k₂ < k₂ + p / 2 by linarith))
    obtain ⟨z, hz⟩ := eventually_atBot.1 this
    exact ⟨z, fun ξ hξ => (hz ξ hξ).le⟩
  obtain ⟨Ξ, hΞ⟩ : ∃ Ξ, ∀ ξ, Ξ ≤ ξ → U ξ ≤ η / 4 ∧ 1 - η / 4 ≤ V ξ := by
    have h1 := hUtop.eventually (gt_mem_nhds (show (0 : ℝ) < η / 4 by positivity))
    have h2 := hVtop.eventually (lt_mem_nhds (show 1 - η / 4 < 1 by linarith))
    obtain ⟨z, hz⟩ := eventually_atTop.1 (h1.and h2)
    exact ⟨z, fun ξ hξ => ⟨(hz ξ hξ).1.le, (hz ξ hξ).2.le⟩⟩
  exact ⟨_, ξ₁, ξ₂, Ξ, by linarith, hξ₁, hξ₂, hΞ⟩

/-- **Theorem 1.3, the zone `(c₂ + η)t < x < (2√(dr) − η)t`**: `(u, v) → (0, 1)` uniformly on
`c₀t < x < (2√(dr) − ε)t` for every `c₀ > c₂ = max{c_LLW, c_nlp}`. -/
theorem middle_zone (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b)
    (hb₁ : b < 1) (hdr : 1 < d * r) (hH : LiuLiuLam.I.SatisfiesHInfty u₀ v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) :
    ∀ c₀ : ℝ, LiuLiuLam.I.cNlp d r a < c₀ → (∃ c' ∈ LiuLiuLam.I.llwSpeeds d r a b, c' < c₀) →
      ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, c₀ * t < x →
        x < (2 * Real.sqrt (d * r) - ε) * t → |u t x| + |v t x - 1| ≤ η := by
  intro c₀ hN hw ε hε η hη
  obtain ⟨S, hS⟩ : ∃ S, S = 2 * Real.sqrt (d * r) := ⟨_, rfl⟩
  rw [← hS]
  have hmem := lvClassical_mem_Icc hd hr ha₀.le hb₀.le hH.2.1 hH.2.2.2.1 hsol
  have hsupp := tsupport_subset_of_hInfty hH
  have hvinv := v_invasion hd hr ha₀.le hb₀ hH.2.1 hH.2.2.2.1 hsol hsupp hH.2.2.2.2.2.1
  rw [mul_comm r d, ← hS] at hvinv
  have hS2 : 2 < S := by
    have : 1 < Real.sqrt (d * r) := by rw [Real.lt_sqrt zero_le_one]; simpa using hdr
    rw [hS]; linarith
  by_cases hc₀2 : 2 < c₀
  · filter_upwards [hvinv (min ε (c₀ - 2)) (lt_min hε (by linarith)) η hη,
      eventually_ge_atTop 0] with t h ht x hx1 hx2
    apply h x
    · have : (2 + min ε (c₀ - 2)) * t ≤ c₀ * t :=
        mul_le_mul_of_nonneg_right (by linarith [min_le_right ε (c₀ - 2)]) ht
      linarith
    · have : (S - ε) * t ≤ (S - min ε (c₀ - 2)) * t :=
        mul_le_mul_of_nonneg_right (by linarith [min_le_left ε (c₀ - 2)]) ht
      linarith
  push Not at hc₀2
  obtain ⟨c, cp, lm, hc0, hccp, hcpc₀, hlm0, hchar, hf, U, V, hW, hUa, hVm,
    ⟨κ, ξs, hκ, htail⟩, p, q₀, θ, hp, hpη, hq₀, hq₀η, hθ, hUb, hVb, hA₁, hA₂, hB⟩ :=
    exists_midWave hd hr ha₀ ha₁ hb₀ hb₁ hdr hN hw (show 0 < η / 4 by positivity)
  rw [← hS] at hf
  obtain ⟨Λ, σ, σΛ, cF, hΛ0, hΛlm, hΛσΛ, hσ2, hσS, hcF2, hcFΛ, hcFσ, hbr⟩ :=
    exists_midExponents ha₀ hlm0 hchar hf hS2 hccp.le (by linarith)
  obtain ⟨ε₂, hε₂⟩ : ∃ ε₂, ε₂ = min (min ((cF - 2) / 2) ((S - σ) / 2)) ε := ⟨_, rfl⟩
  have hε₂0 : 0 < ε₂ := by rw [hε₂]; exact lt_min (lt_min (by linarith) (by linarith)) hε
  have hε₂a : ε₂ ≤ (cF - 2) / 2 := by rw [hε₂]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hε₂b : ε₂ ≤ (S - σ) / 2 := by
    rw [hε₂]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hε₂c : ε₂ ≤ ε := by rw [hε₂]; exact min_le_right _ _
  -- facts on the wave
  have hab : 0 < 1 - a * b := by nlinarith
  have hk₁ : lvUStar a b = (1 - a) / (1 - a * b) := by
    rw [lvUStar, ite_eq_right (not_le.2 hb₁)]
  have hk₂ : lvVStar a b = (1 - b) / (1 - a * b) := by
    rw [lvVStar, ite_eq_right (not_le.2 hb₁)]
  have hk₁0 : 0 < (1 - a) / (1 - a * b) := div_pos (by linarith) hab
  have hUbot := hW.2.2.2.2.1
  have hVbot := hW.2.2.2.2.2.1
  rw [hk₁] at hUbot
  rw [hk₂] at hVbot
  obtain ⟨g, ξ₁, ξ₂, Ξ, hg0, hξ₁, hξ₂, hΞ⟩ := midWave_limits hUbot hVbot hW.2.2.2.2.2.2.1
    hW.2.2.2.2.2.2.2 hk₁0 hq₀ hθ hp hη
  obtain ⟨k, hk0, hk⟩ := exists_exp_lower_of_antitone hUa hκ hlm0.le htail (min ξ₁ ξ₂)
  -- the cone bounds
  obtain ⟨e, he⟩ : ∃ e, e = min g (p / 2) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; exact lt_min hg0 (by linarith)
  have heg : e ≤ g := by rw [he]; exact min_le_left _ _
  have hep : e ≤ p / 2 := by rw [he]; exact min_le_right _ _
  have hcp0 : 0 < cp := by linarith
  obtain ⟨κv, hκv, hgv⟩ := goodLower_v_wide hd hr ha₀ hb₀ hb₁ hdr.le hH hsol (cp / 4)
    (by positivity) (by linarith)
  rw [← hS] at hgv
  obtain ⟨hlv, huu⟩ := coexist_bounds_v hd hr ha₀ ha₁ hb₀ hb₁ hH.2.1 hH.2.2.2.1 hsol hκv hgv e he0
  obtain ⟨T₂, hT₂⟩ := hlv (cp / 2) cF (by linarith) (by linarith)
  obtain ⟨T₃, hT₃⟩ := huu (cp / 2) cF (by linarith) (by linarith)
  -- the barriers
  obtain ⟨x₀, hx₀⟩ := u_le_exp_rate hd hr ha₀.le hb₀.le hH.2.1 hH.2.2.2.1 hsol hsupp
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hvinv ε₂ hε₂0 e he0)
  have h1Λ : 1 / Λ = σΛ - Λ := by
    rw [div_eq_iff hΛ0.ne']; linear_combination (-1 : ℝ) * hΛσΛ
  have hbar : ∀ t, 0 ≤ t → ∀ x, u t x ≤ exp (Λ * x₀ - Λ * (x - σΛ * t)) := by
    intro t ht x
    have := hx₀ Λ hΛ0 t ht x
    rw [← exp_add, h1Λ] at this
    convert this using 2
    ring
  -- the time `T`
  obtain ⟨T, hT⟩ : ∃ T, T = max (max (max T₁ 1) (max T₂ T₃))
      (max ((Λ * x₀ - Real.log k + (Λ - lm) * |min ξ₁ ξ₂|) / (Λ * (cF - σΛ)))
        (max ((|min ξ₁ ξ₂| + 1) / (cF - 2 - ε₂)) ((|min ξ₁ ξ₂| + 1) / (cF - cp / 2)))) :=
    ⟨_, rfl⟩
  have hT1 : 1 ≤ T := by
    rw [hT]; exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hTT₁ : T₁ ≤ T := by
    rw [hT]; exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hTT₂ : T₂ ≤ T := by
    rw [hT]; exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hTT₃ : T₃ ≤ T := by
    rw [hT]; exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hTa : Λ * x₀ - Real.log k + (Λ - lm) * |min ξ₁ ξ₂| ≤ Λ * (cF - σΛ) * T := by
    have hpos : 0 < Λ * (cF - σΛ) := mul_pos hΛ0 (by linarith)
    have h : (Λ * x₀ - Real.log k + (Λ - lm) * |min ξ₁ ξ₂|) / (Λ * (cF - σΛ)) ≤ T := by
      rw [hT]; exact (le_max_left _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ hpos] at h
    linarith
  have hTb : |min ξ₁ ξ₂| + 1 ≤ (cF - 2 - ε₂) * T := by
    have hpos : 0 < cF - 2 - ε₂ := by linarith
    have h : (|min ξ₁ ξ₂| + 1) / (cF - 2 - ε₂) ≤ T := by
      rw [hT]
      exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    rw [div_le_iff₀ hpos] at h
    linarith
  have hTc : |min ξ₁ ξ₂| + 1 ≤ (cF - cp / 2) * T := by
    have hpos : 0 < cF - cp / 2 := by linarith
    have h : (|min ξ₁ ξ₂| + 1) / (cF - cp / 2) ≤ T := by
      rw [hT]
      exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    rw [div_le_iff₀ hpos] at h
    linarith
  have hT0 : 0 < T := by linarith
  -- the comparison
  have hcomp := midZone_compare hd hr ha₀.le hb₀.le hH.2.1 hH.2.2.2.1 hsol hW.1 hW.2.1
    hq₀.le hθ.le hUb hVb hA₁ hA₂ hB (S := S) (cL := cp / 2) (k₁ := (1 - a) / (1 - a * b))
    (k₂ := (1 - b) / (1 - a * b)) hT0 (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) hΛlm hΛσΛ hbr hTa hTb hTc hbar hk0 hk (min_le_left _ _)
    (min_le_right _ _) hξ₁ hξ₂ heg hep hp.le hk₁0.le
    (fun t ht x hx1 hx2 => ⟨hT₃ t (hTT₃.trans ht) x hx1 hx2, hT₂ t (hTT₂.trans ht) x hx1 hx2⟩)
    (fun t ht x hx1 hx2 => hT₁ t (hTT₁.trans ht) x hx1 hx2)
  -- conclusion
  filter_upwards [eventually_ge_atTop T,
    eventually_ge_atTop ((Ξ + (cF - cp) * T) / (c₀ - cp))] with t ht htΞ x hx1 hx2
  have ht0 : 0 ≤ t := by linarith
  obtain ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩ := hmem t ht0 x
  rw [abs_of_nonneg hu0, abs_of_nonpos (by linarith)]
  by_cases hxX : x ≤ cF * T + σ * (t - T)
  · have hxX₁ : cp / 2 * t ≤ x := by
      have : cp / 2 * t ≤ c₀ * t := mul_le_mul_of_nonneg_right (by linarith) ht0
      linarith
    obtain ⟨h1, h2⟩ := hcomp t ht x hxX₁ hxX
    have hξ : Ξ ≤ x - cp * t - (cF - cp) * T := by
      rw [div_le_iff₀ (by linarith)] at htΞ
      linarith
    obtain ⟨hUΞ, hVΞ⟩ := hΞ _ hξ
    have hu' : u t x ≤ η / 4 + η / 4 := h1.trans ((min_le_left _ _).trans (by linarith))
    linarith
  · push Not at hxX
    have hl : (2 + ε₂) * t < x := by
      have h2 := mul_nonneg (show 0 ≤ σ - 2 - ε₂ by linarith) (show 0 ≤ t - T by linarith)
      have : 0 ≤ |min ξ₁ ξ₂| := abs_nonneg _
      linarith
    have hr' : x < (S - ε₂) * t := by
      have : (S - ε) * t ≤ (S - ε₂) * t := mul_le_mul_of_nonneg_right (by linarith) ht0
      linarith
    have hv := hT₁ t (hTT₁.trans ht) x hl hr'
    rw [abs_of_nonneg hu0, abs_of_nonpos (by linarith)] at hv
    linarith

end LiuLiuLam.Internal.PartI

end
