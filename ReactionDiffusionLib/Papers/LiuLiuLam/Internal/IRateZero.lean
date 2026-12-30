/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.Thm12Rate

/-!
# Zero sets of sub-solutions of the speed variational inequality

Tool for Q. Liu, S. Liu, K.-Y. Lam I (the rate-function argument for the zones of Theorems 1.3
and 1.4). Let `ρ` be a viscosity sub-solution on `(c₀, ∞)`, `0 ≤ c₀`, of
`min{ρ − sρ′ + D|ρ′|² + R, ρ} = 0` with `R` locally bounded.

* `le_zero_of_isSpeedSub_right`: if `R ≥ R₀` near every point of `(c₂, ∞)`, then `ρ ≤ 0` at every
  `s > c₂` with `s² ≤ 4DR₀` (the envelope bound `ρ ≤ s²/(4D) − R₀` where `ρ > 0`).
* `le_zero_of_isSpeedSub_at`: if moreover `c₂² ≤ 4DR₀`, then `ρ(c₂) ≤ 0` (the cone bound below a
  positive sub-solution).
* `le_zero_of_isSpeedSub_left`: if `ρ(c₂) ≤ 0` and `R ≥ m > 0` near every point of `(c₀, c₂)`,
  then `ρ ≤ 0` on `(c₀, c₂)`: comparison with the smoothed zero kink `max(0, μ(s − ŝ))`,
  `ŝ = Dμ + m/μ ≥ c₂`, an outflow barrier for small `μ > 0`.
* `le_zero_of_isSpeedSub_zone`: the combination, `ρ ≤ 0` on `(c₀, c₂]` and at every `s > c₂`
  with `s² ≤ 4DR₀`.
-/

public section

namespace LiuLiuLam.Internal.PartI

open Set Filter Topology Real LiuLiuLam.Internal

variable {D : ℝ} {R ρ : ℝ → ℝ}

/-- **Zero to the right**: `ρ ≤ 0` where the envelope `s²/(4D) − R₀` is nonpositive. -/
theorem le_zero_of_isSpeedSub_right {c₀ c₂ R₀ : ℝ} (hD : 0 < D) (hR : LocBdd R (Ioi c₀))
    (hsub : IsSpeedSub D R (Ioi c₀) ρ) (hc : c₀ ≤ c₂)
    (hR₀ : ∀ s, c₂ < s → ∀ᶠ t in 𝓝[≠] s, R₀ ≤ R t) :
    ∀ s, c₂ < s → s ^ 2 ≤ 4 * D * R₀ → ρ s ≤ 0 := by
  intro s hs hs2
  by_contra hpos
  push Not at hpos
  have h1 := hsub.le_sq_div_sub hD isOpen_Ioi hR (lt_of_le_of_lt hc hs) hpos (hR₀ s hs)
  have h2 : s ^ 2 / (4 * D) ≤ R₀ := by
    rw [div_le_iff₀ (by positivity)]; linarith
  linarith

/-- **The value at `c₂`**: `ρ(c₂) ≤ 0` when the envelope vanishes at or beyond `c₂`. -/
theorem le_zero_of_isSpeedSub_at {c₀ c₂ R₀ : ℝ} (hD : 0 < D) (hR : LocBdd R (Ioi c₀))
    (hsub : IsSpeedSub D R (Ioi c₀) ρ) (hc : c₀ < c₂)
    (hR₀ : ∀ s, c₂ < s → ∀ᶠ t in 𝓝[≠] s, R₀ ≤ R t) (hc₂ : c₂ ^ 2 ≤ 4 * D * R₀) :
    ρ c₂ ≤ 0 := by
  by_contra hpos
  push Not at hpos
  -- for `t > c₂`: `ρ t ≤ max 0 (t²/(4D) − R₀)`
  have hright : ∀ t, c₂ < t → ρ t ≤ max 0 (t ^ 2 / (4 * D) - R₀) := by
    intro t ht
    by_cases hp : 0 < ρ t
    · exact (hsub.le_sq_div_sub hD isOpen_Ioi hR (hc.trans ht) hp (hR₀ t ht)).trans
        (le_max_right _ _)
    · push Not at hp
      exact hp.trans (le_max_left _ _)
  obtain ⟨K, hK⟩ := hsub.eventually_ge hD isOpen_Ioi hR (mem_Ioi.2 hc) hpos
  have hcont : Continuous fun t : ℝ => max 0 (t ^ 2 / (4 * D) - R₀) + K * |t - c₂| := by
    fun_prop
  have ht := (hcont.tendsto c₂).mono_left (nhdsWithin_le_nhds (s := Ioi c₂))
  simp only [sub_self, abs_zero, mul_zero, add_zero] at ht
  have hval : max 0 (c₂ ^ 2 / (4 * D) - R₀) = 0 := by
    refine max_eq_left ?_
    have : c₂ ^ 2 / (4 * D) ≤ R₀ := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  rw [hval] at ht
  have : ρ c₂ ≤ 0 := by
    refine ge_of_tendsto ht ?_
    filter_upwards [nhdsWithin_le_nhds hK, self_mem_nhdsWithin] with t h1 h2
    have := hright t h2
    linarith
  linarith

/-- **Zero propagates to the left**: if `ρ(c₂) ≤ 0` and `R ≥ m > 0` near every point of
`(c₀, c₂)`, then `ρ ≤ 0` on `(c₀, c₂)`. -/
theorem le_zero_of_isSpeedSub_left {c₀ c₂ m : ℝ} (hD : 0 < D) (hc₀ : 0 ≤ c₀) (hm : 0 < m)
    (hR : LocBdd R (Ioi c₀)) (hsub : IsSpeedSub D R (Ioi c₀) ρ)
    (hRm : ∀ s ∈ Ioo c₀ c₂, ∀ᶠ t in 𝓝[≠] s, m ≤ R t) (hc₂ : ρ c₂ ≤ 0) :
    ∀ s, c₀ < s → s < c₂ → ρ s ≤ 0 := by
  intro s hs hsc
  have hc₀c₂ : c₀ < c₂ := hs.trans hsc
  have hc₂0 : 0 < c₂ := lt_of_le_of_lt hc₀ hc₀c₂
  set a' := (c₀ + s) / 2 with ha'
  have ha'0 : 0 < a' := by rw [ha']; linarith
  have ha's : a' < s := by rw [ha']; linarith
  set μ := min (a' / (2 * D)) (m / c₂) with hμ
  have hμ0 : 0 < μ := lt_min (by positivity) (by positivity)
  have hμa : 2 * D * μ ≤ a' := by
    have : μ ≤ a' / (2 * D) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hμm : μ * c₂ ≤ m := by
    have : μ ≤ m / c₂ := min_le_right _ _
    rwa [le_div_iff₀ hc₂0] at this
  have hμ2 : D * μ ^ 2 ≤ m := by
    have h1 : 2 * D * μ ≤ c₂ := by linarith
    have h2 : 2 * (D * μ ^ 2) ≤ μ * c₂ := by nlinarith
    linarith
  set ŝ := D * μ + m / μ with hŝ
  have hŝc : c₂ ≤ ŝ := by
    have : c₂ ≤ m / μ := by rw [le_div_iff₀ hμ0]; linarith
    have : 0 ≤ D * μ := by positivity
    linarith
  have hsubset : Ioo a' c₂ ⊆ Ioi c₀ := fun t ht => by
    rw [mem_Ioi]; linarith [ht.1]
  have hcmp : ∀ ε > (0 : ℝ), ∀ t ∈ Ioo a' c₂, ρ t ≤ zeroKink μ ŝ ε t := by
    intro ε hε
    refine le_of_isSpeedSub_of_isOutflowBarrier (S := ρ a' + 1) hD (hR.mono hsubset)
      (hsub.mono isOpen_Ioo hsubset) ⟨(contDiff_zeroKink μ ŝ hε).continuous.continuousOn,
        fun t _ => (le_max_left _ _).trans (zeroKink_ge μ ŝ ε t hμ0.le),
        fun t₀ ht₀ => ⟨zeroKink μ ŝ ε, contDiff_zeroKink μ ŝ hε, rfl,
          Eventually.of_forall fun _ => le_rfl, ?_, ?_, ?_⟩⟩ ha'0.le ?_ ?_
    · rw [(hasDerivAt_zeroKink μ ŝ hε t₀).deriv]
      exact (ThmB.zeroKink_slope hμ0.le hε).1
    · rw [(hasDerivAt_zeroKink μ ŝ hε t₀).deriv]
      have h1 := (ThmB.zeroKink_slope (s := t₀) (sStar := ŝ) hμ0.le hε).2
      have h2 : 2 * D * (μ * (1 + (t₀ - ŝ) / Real.sqrt ((t₀ - ŝ) ^ 2 + ε ^ 2)) / 2) ≤
          2 * D * μ := mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith [ht₀.1]
    · rw [(hasDerivAt_zeroKink μ ŝ hε t₀).deriv]
      have h1 := zeroKink_residual (d := D) (R₀ := m) (s := t₀) hD hμ0 hε hμ2
      obtain ⟨M, hM⟩ := hR t₀ (hsubset ht₀)
      have h2 : m ≤ liminf R (𝓝[≠] t₀) :=
        le_liminf_of_abs_le (nhdsWithin_le_nhds hM) (hRm t₀ ⟨by linarith [ht₀.1], ht₀.2⟩)
      rw [← hŝ] at h1
      linarith
    · have ha'Ω : a' ∈ Ioi c₀ := show c₀ < a' by rw [ha']; linarith
      have h1 := hsub.1 a' ha'Ω (ρ a' + 1) (by linarith)
      rw [nhdsWithin_eq_nhds.2 (Ioi_mem_nhds ha'Ω)] at h1
      exact nhdsWithin_le_nhds (h1.mono fun t ht => ht.le)
    · intro ε' hε'
      have h1 := hsub.1 c₂ hc₀c₂ (ρ c₂ + ε') (by linarith)
      rw [nhdsWithin_eq_nhds.2 (Ioi_mem_nhds hc₀c₂)] at h1
      filter_upwards [nhdsWithin_le_nhds h1] with t ht
      have := (le_max_left _ _).trans (zeroKink_ge μ ŝ ε t hμ0.le)
      linarith
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have h1 := hcmp (δ / μ) (by positivity) s ⟨ha's, hsc⟩
  have h2 := zeroKink_le μ ŝ (δ / μ) s hμ0.le (by positivity)
  have h3 : max 0 (μ * (s - ŝ)) = 0 :=
    max_eq_left (mul_nonpos_of_nonneg_of_nonpos hμ0.le (by linarith))
  have h4 : μ * (δ / μ) / 2 ≤ δ := by
    rw [mul_div_cancel₀ _ hμ0.ne']; linarith
  linarith

/-- **The zero zone**: with `R ≥ m > 0` near points of `(c₀, c₂)`, `R ≥ R₀` near points of
`(c₂, ∞)` and `c₂² ≤ 4DR₀`, `ρ ≤ 0` on `(c₀, c₂]` and at every `s > c₂` with `s² ≤ 4DR₀`. -/
theorem le_zero_of_isSpeedSub_zone {c₀ c₂ m R₀ : ℝ} (hD : 0 < D) (hc₀ : 0 ≤ c₀) (hm : 0 < m)
    (hR : LocBdd R (Ioi c₀)) (hsub : IsSpeedSub D R (Ioi c₀) ρ)
    (hRm : ∀ s ∈ Ioo c₀ c₂, ∀ᶠ t in 𝓝[≠] s, m ≤ R t)
    (hR₀ : ∀ s, c₂ < s → ∀ᶠ t in 𝓝[≠] s, R₀ ≤ R t) (hc : c₀ < c₂)
    (hc₂ : c₂ ^ 2 ≤ 4 * D * R₀) :
    ∀ s, c₀ < s → (s ≤ c₂ ∨ s ^ 2 ≤ 4 * D * R₀) → ρ s ≤ 0 := by
  have hat := le_zero_of_isSpeedSub_at hD hR hsub hc hR₀ hc₂
  intro s hs hs'
  rcases lt_trichotomy s c₂ with h | h | h
  · exact le_zero_of_isSpeedSub_left hD hc₀ hm hR hsub hRm hat s hs h
  · exact h ▸ hat
  · rcases hs' with h' | h'
    · exact absurd h' (not_le.2 h)
    · exact le_zero_of_isSpeedSub_right hD hR hsub hc.le hR₀ s h h'

end LiuLiuLam.Internal.PartI

end
