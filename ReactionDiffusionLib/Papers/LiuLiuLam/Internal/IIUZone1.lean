/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.II.CHatNlp
public import ReactionDiffusionLib.Papers.LiuLiuLam.II.Sigma2
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.Thm12Rate
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.SpeedVIBarrier
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IIAheadLeft

/-!
# Part II: the zero set of the upper rate of `u` when `σ₂ < σ₁`

Tool for Q. Liu, S. Liu, K.-Y. Lam, *Asymptotic spreading of interacting species with multiple
fronts II: exponentially decaying initial data* (arXiv:1908.05026v3), the speed `ĉ_nlp` of (1.6).
One-dimensional part: let `ρ` be a viscosity sub-solution on `(0, ∞)` of
`min{ρ − sρ′ + |ρ′|² + R, ρ} = 0`, `R = 1 − a χ_{s ≤ σ₁}`, `0 < a < 1`, `σ₂ < σ₁`, with
`ρ(s) ≤ λ_u s + K` for large `s`. Then `ρ ≤ 0` on `(0, ĉ_nlp)`
(`le_zero_of_isSpeedSub_cHatNlp`).

* The value at `σ₁`: `ρ(σ₁) ≤ σ₁²/4 − 1` (envelope bound beyond `σ₁` and cone bound,
  `le_at_of_envelope`); if `2λ_u ≤ σ₁`, also `ρ(σ₁) ≤ λ_u σ₁ − λ_u² − 1` (the Clairaut line is an
  outflow barrier beyond `σ₁`, `le_at_of_clairaut`).
* To the left of `σ₁`: if `0 < λ ≤ √(1 − a)` and `ρ(σ₁) ≤ λσ₁ − λ² − (1 − a)`, then `ρ ≤ 0`
  on `(0, λ + (1 − a)/λ)` (comparison with the smoothed zero kink `max(0, λ(s − ŝ))`,
  `le_zero_of_isSpeedSub_line`). The three branches of (1.6) use `λ = σ₁/2 − √a`,
  `λ = λ̃_nlp` (a root of `λσ₁ − λ² − (1 − a) = λ_u σ₁ − λ_u² − 1`), and the envelope bound
  below `2√(1 − a)`.
-/

public section

namespace LiuLiuLam.Internal.PartII

open Set Filter Topology Real LiuLiuLam.II LiuLiuLam.Internal LiuLiuLam.Internal.ThmB

variable {ρ : ℝ → ℝ}

/-- The envelope bound below `2√(1 − a)`. -/
theorem le_zero_of_isSpeedSub_low {a c₁ c₀ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hc₀ : 0 ≤ c₀)
    (hsub : IsSpeedSub 1 (hatR a c₁) (Ioi c₀) ρ) :
    ∀ s, c₀ < s → s < 2 * Real.sqrt (1 - a) → ρ s ≤ 0 := by
  intro s hs hs2
  have hR := locBdd_hatR (c₁ := c₁) ha0 ha1 (Ioi c₀)
  have hsb2 : Real.sqrt (1 - a) ^ 2 = 1 - a := Real.sq_sqrt (by linarith)
  have hsb0 : 0 ≤ Real.sqrt (1 - a) := Real.sqrt_nonneg _
  by_contra hpos
  push Not at hpos
  have h1 := hsub.le_sq_div_sub one_pos isOpen_Ioi hR hs hpos
    (Eventually.of_forall (hatR_ge (c₁ := c₁) ha0))
  have h2 : s ^ 2 < 4 * (1 - a) := by
    have h0 : 0 < s := lt_of_le_of_lt hc₀ hs
    nlinarith
  have : s ^ 2 / (4 * 1) - (1 - a) < 0 := by linarith
  linarith

/-- **Zero to the left of a line through the value at `c₁`**: if `0 < λ ≤ √(1 − a)` and
`0 < λc₁ − λ² − (1 − a)` with `ρ(c₁) ≤ λc₁ − λ² − (1 − a)`, then `ρ ≤ 0` on
`(c₀, λ + (1 − a)/λ)`. -/
theorem le_zero_of_isSpeedSub_line {a c₁ c₀ lam : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hc₀ : 0 < c₀) (hsub : IsSpeedSub 1 (hatR a c₁) (Ioi c₀) ρ) (hlam0 : 0 < lam)
    (hlamb : lam ≤ Real.sqrt (1 - a)) (hB : 0 < lam * c₁ - lam ^ 2 - (1 - a))
    (hc₁v : ρ c₁ ≤ lam * c₁ - lam ^ 2 - (1 - a)) :
    ∀ s, c₀ < s → s < lam + (1 - a) / lam → ρ s ≤ 0 := by
  have hR := locBdd_hatR (c₁ := c₁) ha0.le ha1.le (Ioi c₀)
  have hsb2 : Real.sqrt (1 - a) ^ 2 = 1 - a := Real.sq_sqrt (by linarith)
  have hsb0 : 0 < Real.sqrt (1 - a) := Real.sqrt_pos.2 (by linarith)
  have hlam2 : 1 * lam ^ 2 ≤ 1 - a := by
    have := pow_le_pow_left₀ hlam0.le hlamb 2; linarith
  set ŝ := lam + (1 - a) / lam with hŝdef
  have hŝv : ŝ = 1 * lam + (1 - a) / lam := by rw [hŝdef, one_mul]
  have hlinec₁ : lam * (c₁ - ŝ) = lam * c₁ - lam ^ 2 - (1 - a) := by
    rw [hŝdef]; field_simp; ring
  have hŝ : ŝ < c₁ := by
    have : 0 < lam * (c₁ - ŝ) := by rw [hlinec₁]; exact hB
    have := (pos_iff_pos_of_mul_pos this).1 hlam0
    linarith
  intro s hs hsŝ
  by_cases hs2 : s < 2 * Real.sqrt (1 - a)
  · exact le_zero_of_isSpeedSub_low ha0.le ha1.le hc₀.le hsub s hs hs2
  push Not at hs2
  have hs2l : 2 * lam < s := by
    rcases lt_or_eq_of_le (show 2 * lam ≤ s by nlinarith) with h | h
    · exact h
    · exfalso
      have hl : lam = Real.sqrt (1 - a) := by nlinarith
      have : ŝ = 2 * lam := by
        rw [hŝdef, ← hsb2, hl]; field_simp; ring
      linarith
  have hc₀c₁ : c₀ < c₁ := hs.trans (hsŝ.trans hŝ)
  set a' := max ((c₀ + s) / 2) (2 * lam) with ha'
  have ha's : a' < s := max_lt (by linarith) hs2l
  have ha'0 : 0 ≤ a' := le_max_of_le_right (by positivity)
  have hcmp : ∀ ε > (0 : ℝ), ∀ t ∈ Ioo a' c₁, ρ t ≤ zeroKink lam ŝ ε t := by
    intro ε hε
    have hsubset : Ioo a' c₁ ⊆ Ioi c₀ := fun t ht =>
      lt_of_lt_of_le (by linarith : c₀ < (c₀ + s) / 2) ((le_max_left _ _).trans ht.1.le)
    refine le_of_isSpeedSub_of_isOutflowBarrier (S := ρ a' + 1) one_pos (hR.mono hsubset)
      (hsub.mono isOpen_Ioo hsubset) ⟨(contDiff_zeroKink lam ŝ hε).continuous.continuousOn,
        fun t _ => (le_max_left _ _).trans (zeroKink_ge lam ŝ ε t hlam0.le),
        fun t₀ ht₀ => ⟨zeroKink lam ŝ ε, contDiff_zeroKink lam ŝ hε, rfl,
          Eventually.of_forall fun _ => le_rfl, ?_, ?_, ?_⟩⟩ ha'0 ?_ ?_
    · rw [(hasDerivAt_zeroKink lam ŝ hε t₀).deriv]
      exact (zeroKink_slope hlam0.le hε).1
    · rw [(hasDerivAt_zeroKink lam ŝ hε t₀).deriv]
      have h1 := (zeroKink_slope (s := t₀) (sStar := ŝ) hlam0.le hε).2
      have h2 : 2 * lam ≤ a' := le_max_right _ _
      linarith [ht₀.1]
    · rw [(hasDerivAt_zeroKink lam ŝ hε t₀).deriv]
      have h1 := zeroKink_residual (d := 1) (R₀ := 1 - a) (s := t₀) one_pos hlam0 hε hlam2
      have h2 := liminf_hatR_lt (c₁ := c₁) (s₀ := t₀) ha0.le ha1.le
      rw [← hŝv] at h1
      linarith
    · have ha'Ω : a' ∈ Ioi c₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have h1 := hsub.1 a' ha'Ω (ρ a' + 1) (by linarith)
      rw [nhdsWithin_eq_nhds.2 (Ioi_mem_nhds ha'Ω)] at h1
      exact nhdsWithin_le_nhds (h1.mono fun t ht => ht.le)
    · intro ε' hε'
      have h1 := hsub.1 c₁ hc₀c₁ (ρ c₁ + ε' / 2) (by linarith)
      rw [nhdsWithin_eq_nhds.2 (Ioi_mem_nhds hc₀c₁)] at h1
      have h2 : ∀ᶠ t in 𝓝 c₁, zeroKink lam ŝ ε c₁ - ε' / 2 < zeroKink lam ŝ ε t :=
        (contDiff_zeroKink lam ŝ hε).continuous.continuousAt.eventually
          (eventually_gt_nhds (by linarith))
      have h3 : ρ c₁ ≤ zeroKink lam ŝ ε c₁ := by
        have := zeroKink_ge lam ŝ ε c₁ hlam0.le
        have := le_max_right 0 (lam * (c₁ - ŝ))
        linarith
      filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2] with t hs1 hs2
      linarith
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hsI : s ∈ Ioo a' c₁ := ⟨ha's, hsŝ.trans hŝ⟩
  have h1 := hcmp (δ / lam) (by positivity) s hsI
  have h2 := zeroKink_le lam ŝ (δ / lam) s hlam0.le (by positivity)
  have h3 : max 0 (lam * (s - ŝ)) = 0 :=
    max_eq_left (mul_nonpos_of_nonneg_of_nonpos hlam0.le (by linarith))
  have h4 : lam * (δ / lam) / 2 ≤ δ := by
    rw [mul_div_cancel₀ _ hlam0.ne']; linarith
  linarith

/-- **The value at `c₁` from the envelope**: `ρ(c₁) ≤ c₁²/4 − 1` if `c₁ ≥ 2`. -/
theorem le_at_of_envelope {a c₁ c₀ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hc₁ : 2 ≤ c₁)
    (hc₀c₁ : c₀ < c₁) (hsub : IsSpeedSub 1 (hatR a c₁) (Ioi c₀) ρ) :
    ρ c₁ ≤ c₁ ^ 2 / 4 - 1 := by
  have hR := locBdd_hatR (c₁ := c₁) ha0 ha1 (Ioi c₀)
  have hright : ∀ t, c₁ < t → ρ t ≤ t ^ 2 / 4 - 1 := by
    intro t ht
    by_cases hpos : 0 < ρ t
    · have := hsub.le_sq_div_sub one_pos isOpen_Ioi hR (mem_Ioi.2 (hc₀c₁.trans ht)) hpos
        (m := 1) (nhdsWithin_le_nhds
          ((eventually_gt_nhds ht).mono fun t' ht' => by simp [hatR, not_le.2 ht']))
      simpa using this
    · push Not at hpos
      have : 1 ≤ t ^ 2 / 4 := by nlinarith
      linarith
  by_contra hcon
  push Not at hcon
  obtain ⟨K, hK⟩ := hsub.eventually_ge one_pos isOpen_Ioi hR (mem_Ioi.2 hc₀c₁)
    (by nlinarith)
  have ht : Tendsto (fun t => t ^ 2 / 4 - 1 + K * |t - c₁|) (𝓝[>] c₁)
      (𝓝 (c₁ ^ 2 / 4 - 1 + K * |c₁ - c₁|)) :=
    ((by fun_prop : Continuous fun t : ℝ => t ^ 2 / 4 - 1 + K * |t - c₁|).tendsto
      c₁).mono_left nhdsWithin_le_nhds
  simp only [sub_self, abs_zero, mul_zero, add_zero] at ht
  have : ρ c₁ ≤ c₁ ^ 2 / 4 - 1 := by
    refine ge_of_tendsto ht ?_
    filter_upwards [nhdsWithin_le_nhds hK, self_mem_nhdsWithin] with t h1 h2
    have := hright t h2
    linarith
  linarith

/-- **The value at `c₁` from the Clairaut line**: if `2l ≤ c₁`, `lc₁ − l² − 1 > 0` and
`ρ(s) ≤ ls + K` for large `s`, then `ρ(c₁) ≤ lc₁ − l² − 1`. -/
theorem le_at_of_clairaut {a c₁ c₀ l K S₀ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hc₀ : 0 ≤ c₀)
    (hc₀c₁ : c₀ < c₁) (hsub : IsSpeedSub 1 (hatR a c₁) (Ioi c₀) ρ) (hl : 0 < l)
    (h2l : 2 * l ≤ c₁) (hB : 0 < l * c₁ - l ^ 2 - 1)
    (hgrowth : ∀ s, S₀ < s → ρ s ≤ l * s + K) :
    ρ c₁ ≤ l * c₁ - l ^ 2 - 1 := by
  have hR := locBdd_hatR (c₁ := c₁) ha0 ha1 (Ioi c₀)
  have hc₁0 : 0 ≤ c₁ := hc₀.trans hc₀c₁.le
  have hsubI : Ioi c₁ ⊆ Ioi c₀ := fun s hs => hc₀c₁.trans hs
  have hP : ∀ s, clairautLine 1 1 l s = l * s - l ^ 2 - 1 := by
    intro s; unfold clairautLine; ring
  have hle : ∀ s ∈ Ioi c₁, ρ s ≤ clairautLine 1 1 l s := by
    refine le_of_isSpeedSub_of_isOutflowBarrier_Ioi (S := ρ c₁ + 1) one_pos
      (hR.mono hsubI) (hsub.mono isOpen_Ioi hsubI)
      (isOutflowBarrier_clairautLine hl.le (by linarith)
        (fun s hs => by
          rw [hP]
          have : l * c₁ ≤ l * s := mul_le_mul_of_nonneg_left (mem_Ioi.1 hs).le hl.le
          linarith)
        fun s hs => liminf_hatR_gt ha0 ha1 hs)
      hc₁0 ?_ ?_
    · have := hsub.1 c₁ hc₀c₁ (ρ c₁ + 1) (by linarith)
      have h2 : ∀ᶠ s in 𝓝[>] c₁, ρ s < ρ c₁ + 1 := nhdsWithin_mono c₁ hsubI this
      exact h2.mono fun s hs => hs.le
    · intro ε hε
      filter_upwards [eventually_gt_atTop S₀,
        eventually_ge_atTop ((|K| + l ^ 2 + 1) / ε)] with s hs hsε
      have h3 := hgrowth s hs
      rw [div_le_iff₀ hε] at hsε
      rw [hP]
      nlinarith [le_abs_self K]
  by_contra hcon
  push Not at hcon
  obtain ⟨K', hK'⟩ := hsub.eventually_ge one_pos isOpen_Ioi hR (mem_Ioi.2 hc₀c₁)
    (by linarith)
  have ht : Tendsto (fun s => clairautLine 1 1 l s + K' * |s - c₁|) (𝓝[>] c₁)
      (𝓝 (clairautLine 1 1 l c₁ + K' * |c₁ - c₁|)) :=
    (((contDiff_clairautLine 1 1 l).continuous.add
      (by fun_prop : Continuous fun s => K' * |s - c₁|)).tendsto c₁).mono_left
      nhdsWithin_le_nhds
  rw [hP c₁] at ht
  simp only [sub_self, abs_zero, mul_zero, add_zero] at ht
  have : ρ c₁ ≤ l * c₁ - l ^ 2 - 1 := by
    refine ge_of_tendsto ht ?_
    filter_upwards [nhdsWithin_le_nhds hK', self_mem_nhdsWithin] with s h1 h2
    have := hle s h2
    linarith
  linarith

/-! ### Algebra of `ĉ_nlp` -/

theorem two_le_sigma2_of_pos {lu : ℝ} (hlu : 0 < lu) : 2 ≤ sigma2 lu := by
  unfold sigma2
  have hm : 0 < min lu 1 := lt_min hlu one_pos
  rw [← sub_nonneg]
  have : min lu 1 + 1 / min lu 1 - 2 = (min lu 1 - 1) ^ 2 / min lu 1 := by
    field_simp; ring
  rw [this]; positivity

/-- `λ_u σ₁ − λ_u² − 1 > 0` if `σ₂ < σ₁` and `2λ_u ≤ σ₁`. -/
theorem clairaut_value_pos {lu σ₁ : ℝ} (hlu : 0 < lu) (hσ : sigma2 lu < σ₁)
    (h2 : 2 * lu ≤ σ₁) : 0 < lu * σ₁ - lu ^ 2 - 1 := by
  unfold sigma2 at hσ
  rcases le_or_gt lu 1 with h1 | h1
  · rw [min_eq_left h1] at hσ
    have : lu * (lu + 1 / lu) < lu * σ₁ := mul_lt_mul_of_pos_left hσ hlu
    have e : lu * (lu + 1 / lu) = lu ^ 2 + 1 := by field_simp
    linarith
  · nlinarith

/-- `λ̃_nlp > 0` and `λ̃σ₁ − λ̃² − (1 − a) = λ_u σ₁ − λ_u² − 1` if the right side is positive. -/
theorem lambdaTildeNlp_facts {a σ₁ lu : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hB : 0 < lu * σ₁ - lu ^ 2 - 1) (hσ₁ : 0 < σ₁) :
    0 < lambdaTildeNlp a σ₁ lu ∧
      lambdaTildeNlp a σ₁ lu * σ₁ - lambdaTildeNlp a σ₁ lu ^ 2 - (1 - a) =
        lu * σ₁ - lu ^ 2 - 1 := by
  unfold lambdaTildeNlp
  set S := Real.sqrt ((σ₁ - 2 * lu) ^ 2 + 4 * a) with hS
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hS2 : S ^ 2 = (σ₁ - 2 * lu) ^ 2 + 4 * a := Real.sq_sqrt (by positivity)
  refine ⟨?_, by nlinarith⟩
  have : S < σ₁ := by nlinarith
  linarith

/-- Branch facts: `λ + (1 − a)/λ` is positive and `< c₁` if `0 < λ` and
`0 < λc₁ − λ² − (1 − a)`. -/
theorem line_zero_facts {a c₁ lam : ℝ} (ha1 : a < 1) (hlam0 : 0 < lam)
    (hB : 0 < lam * c₁ - lam ^ 2 - (1 - a)) :
    0 < lam + (1 - a) / lam ∧ lam + (1 - a) / lam < c₁ := by
  refine ⟨by have : 0 < 1 - a := by linarith
             positivity, ?_⟩
  have e : lam * (c₁ - (lam + (1 - a) / lam)) = lam * c₁ - lam ^ 2 - (1 - a) := by
    field_simp; ring
  have : 0 < lam * (c₁ - (lam + (1 - a) / lam)) := by rw [e]; exact hB
  have := (pos_iff_pos_of_mul_pos this).1 hlam0
  linarith

/-- The first branch: `λ = σ₁/2 − √a` satisfies `0 < λ` and
`λσ₁ − λ² − (1 − a) = σ₁²/4 − 1`. -/
theorem branch1_facts {a σ₁ : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hσ₁ : 2 ≤ σ₁) :
    0 < σ₁ / 2 - Real.sqrt a ∧
      (σ₁ / 2 - Real.sqrt a) * σ₁ - (σ₁ / 2 - Real.sqrt a) ^ 2 - (1 - a) = σ₁ ^ 2 / 4 - 1 := by
  have hsa : Real.sqrt a < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using ha1
  have hsa2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha0
  exact ⟨by linarith, by nlinarith⟩

/-- **`0 < ĉ_nlp < σ₁`** when `σ₂ < σ₁`, `0 < a < 1`. -/
theorem cHatNlp_pos_lt {a σ₁ lu : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hlu : 0 < lu)
    (hσ : sigma2 lu < σ₁) : 0 < cHatNlp a σ₁ lu ∧ cHatNlp a σ₁ lu < σ₁ := by
  have hσ₁ : 2 < σ₁ := lt_of_le_of_lt (two_le_sigma2_of_pos hlu) hσ
  unfold cHatNlp
  split_ifs with h1 h2
  · obtain ⟨hl0, hle⟩ := branch1_facts ha0.le ha1 hσ₁.le
    exact line_zero_facts ha1 hl0 (by rw [hle]; nlinarith)
  · have hB := clairaut_value_pos hlu hσ h2.1
    obtain ⟨hl0, hle⟩ := lambdaTildeNlp_facts ha0.le ha1 hB (by linarith)
    exact line_zero_facts ha1 hl0 (by rw [hle]; exact hB)
  · have hsb : Real.sqrt (1 - a) < 1 := by
      rw [Real.sqrt_lt' one_pos]; linarith
    have hsb0 : 0 < Real.sqrt (1 - a) := Real.sqrt_pos.2 (by linarith)
    constructor <;> linarith

theorem cHatNlp_pos {a σ₁ lu : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hlu : 0 < lu)
    (hσ : sigma2 lu < σ₁) : 0 < cHatNlp a σ₁ lu :=
  (cHatNlp_pos_lt ha0 ha1 hlu hσ).1

theorem cHatNlp_lt {a σ₁ lu : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hlu : 0 < lu)
    (hσ : sigma2 lu < σ₁) : cHatNlp a σ₁ lu < σ₁ :=
  (cHatNlp_pos_lt ha0 ha1 hlu hσ).2

/-- **The upper rate of `u` vanishes behind `ĉ_nlp`** (`σ₂ < σ₁`). -/
theorem le_zero_of_isSpeedSub_cHatNlp {a σ₁ lu c₀ K S₀ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hlu : 0 < lu) (hσ : sigma2 lu < σ₁) (hc₀ : 0 ≤ c₀)
    (hsub : IsSpeedSub 1 (hatR a σ₁) (Ioi 0) ρ)
    (hgrowth : ∀ s, S₀ < s → ρ s ≤ lu * s + K) :
    ∀ s, c₀ < s → s < cHatNlp a σ₁ lu → ρ s ≤ 0 := by
  have hσ₁ : 2 < σ₁ := lt_of_le_of_lt (two_le_sigma2_of_pos hlu) hσ
  intro s hs hsc
  have hs0 : 0 < s := lt_of_le_of_lt hc₀ hs
  have hsub' : IsSpeedSub 1 (hatR a σ₁) (Ioi (s / 2)) ρ :=
    hsub.mono isOpen_Ioi fun t ht => lt_trans (by positivity) (mem_Ioi.1 ht)
  have hs2 : s / 2 < s := by linarith
  unfold cHatNlp at hsc
  split_ifs at hsc with h1 h2
  · obtain ⟨hl0, hle⟩ := branch1_facts ha0.le ha1 hσ₁.le
    have hv := le_at_of_envelope ha0.le ha1.le hσ₁.le (by linarith) hsub
    exact le_zero_of_isSpeedSub_line ha0 ha1 (by positivity) hsub' hl0 (by linarith [h1.2])
      (by rw [hle]; nlinarith) (by rw [hle]; exact hv) s hs2 hsc
  · have hB := clairaut_value_pos hlu hσ h2.1
    obtain ⟨hl0, hle⟩ := lambdaTildeNlp_facts ha0.le ha1 hB (by linarith)
    have hv := le_at_of_clairaut ha0.le ha1.le le_rfl (by linarith) hsub hlu h2.1 hB hgrowth
    exact le_zero_of_isSpeedSub_line ha0 ha1 (by positivity) hsub' hl0 h2.2
      (by rw [hle]; exact hB) (by rw [hle]; exact hv) s hs2 hsc
  · exact le_zero_of_isSpeedSub_low ha0.le ha1.le (by positivity) hsub' s hs2 hsc

end LiuLiuLam.Internal.PartII

end
