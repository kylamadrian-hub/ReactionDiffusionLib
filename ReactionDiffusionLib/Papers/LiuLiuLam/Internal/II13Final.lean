/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.II15Final
public import ReactionDiffusionLib.Papers.LiuLiuLam.II.CHatNlp
public import ReactionDiffusionLib.Papers.LiuLiuLam.I.LlwSpeeds
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IHalfLine
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.I13Final
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ISwap
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IIAhead
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IIAheadLeft
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IIRate
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IIUZone
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IIMidZone
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IILeftZone
import ReactionDiffusionLib.Papers.GirardinLam.Internal.LS3RightLowerLeOne
import ReactionDiffusionLib.Competition.ExistsMinimalLVWaveSpeed

/-!
# Theorem 1.3 of part II (`σ₁ > σ₂`)

Q. Liu, S. Liu, K.-Y. Lam II, Theorem 1.3: under `(H_λ)` with `σ₁ > σ₂`, the four zones: ahead
of `σ₁` (`ii_ahead`), the middle zone `(0, 1)` (`ii_middle_zone`), the coexistence zone (lower
bounds of `u` up to `max{c_LLW, ĉ_nlp}` and of `v` down to `−max{c̃_LLW, σ₃}`, then
`tendsto_coexist_of_good`) and the left zone (`ii_left_zone`).

## Main statements

* `LiuLiuLam.Internal.PartII.thm1_3_internal`
-/

public section

namespace LiuLiuLam.Internal.PartII

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  GirardinLam.Internal LiuLiuLam.Internal.ThmB LiuLiuLam.Internal.PartI

variable {d r a b lu lvp lvm : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- **Coexistence at the origin** under `(H_λ)`. -/
theorem ii_coexist_at_zero (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hb₀ : 0 < b) (hb₁ : b < 1) (hH : LiuLiuLam.II.SatisfiesHLambda lu lvp lvm u₀ v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) :
    ∀ ε > (0 : ℝ), ∃ T : ℝ, ∀ t, T ≤ t →
      |u t 0 - (1 - a) / (1 - a * b)| + |v t 0 - (1 - b) / (1 - a * b)| ≤ ε := by
  intro ε hε
  obtain ⟨-, hu₀I, -, hv₀I, hpos, -, -, -, ⟨θ₀, hθ₀, hθ⟩, -, -, -⟩ := id hH
  have hv₀ne : v₀ ≠ 0 := fun h => (hpos 0).2.ne' (by rw [h]; rfl)
  set c₃ := Real.sqrt (d * r * (1 - b)) with hc₃
  have hc₃0 : 0 < c₃ := Real.sqrt_pos.2 (by have := mul_pos hd hr; nlinarith)
  set β := Real.sqrt (1 - a) with hβ
  have hβ0 : 0 < β := Real.sqrt_pos.2 (by linarith)
  obtain ⟨κu, hκu, Tu, hTu⟩ := half_line_lower hd hr ha₀ ha₁ hb₀.le hu₀I hv₀I hsol hθ₀ hθ
    (β := β) (by linarith)
  obtain ⟨κv, hκv, Tv, xs, hTv⟩ := exists_v_cone_lower_bound hd hr ha₀ hb₀ hb₁ hu₀I hv₀I hsol
    hv₀ne (c := c₃) (by linarith)
  set e := min β c₃ with he
  have he0 : 0 < e := lt_min hβ0 hc₃0
  set m := min κu κv with hm
  have hm0 : 0 < m := lt_min hκu hκv
  have hgu₀ : GoodLower u m (-e) e :=
    GoodLower.mono (GoodLower.anti (goodLower_of_half hTu (-e)) le_rfl (min_le_left _ _))
      (min_le_left _ _)
  have hgv₀ : GoodLower v m (-e) e :=
    GoodLower.mono (GoodLower.anti (goodLower_of_cone hTv) (by linarith [min_le_right β c₃])
      (min_le_right _ _)) (min_le_right _ _)
  obtain ⟨T, hT⟩ := tendsto_coexist_of_good hd hr ha₀ ha₁ hb₀ hb₁ hu₀I hv₀I hsol hm0 hgu₀
    hgv₀ 0 0 (by linarith) he0 ε hε
  exact ⟨T, fun t ht => hT t ht 0 (by simp) (by simp)⟩

/-- **`v` on the left** under `(H_λ)`: below `max{c̃_LLW, σ₃}`. -/
theorem ii_v_left (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b)
    (hb₁ : b < 1) (hH : LiuLiuLam.II.SatisfiesHLambda lu lvp lvm u₀ v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {cm : ℝ}
    (hcm : -cm < LiuLiuLam.II.sigma3 d r b lvm ∨
      ∃ c₁ > -cm, ∀ c' ∈ LiuLiuLam.I.llwTildeSpeeds d r a b, c₁ ≤ c') :
    ∃ c κl : ℝ, -c < cm ∧ 0 < κl ∧
      GoodLower v κl (-c) (-(Real.sqrt (d * r * (1 - b)) / 2)) := by
  obtain ⟨-, hu₀I, -, hv₀I, -, -, -, -, -, -, -, -⟩ := id hH
  set c₃ := Real.sqrt (d * r * (1 - b)) with hc₃
  have hc₃0 : 0 < c₃ := Real.sqrt_pos.2 (by have := mul_pos hd hr; nlinarith)
  rcases hcm with h | ⟨c₁, hc₁, hlow⟩
  · have hσ₃ : 0 < LiuLiuLam.II.sigma3 d r b lvm := by
      unfold LiuLiuLam.II.sigma3
      have hm : 0 < min lvm (Real.sqrt (r * (1 - b) / d)) := lt_min (hH.2.2.2.2.2.2.2.1)
        (Real.sqrt_pos.2 (by apply div_pos (by nlinarith) hd))
      have : 0 < r * (1 - b) := by nlinarith
      positivity
    set c := max 0 (-cm) / 2 + LiuLiuLam.II.sigma3 d r b lvm / 2 with hc
    have hmx : max 0 (-cm) < LiuLiuLam.II.sigma3 d r b lvm := max_lt hσ₃ h
    obtain ⟨T, hT⟩ := ii_left_lower hd hr ha₀.le hb₀.le hb₁ hH hsol (c := c) (c' := c₃ / 2)
      (by positivity) (by linarith)
    refine ⟨c, (1 - b) / 2, ?_, by linarith, fun α β' hα hβ' => ⟨max T 0,
      fun t ht x hx1 hx2 => hT t ((le_max_left _ _).trans ht) x ?_ ?_⟩⟩
    · have := le_max_right 0 (-cm); linarith
    · have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
      nlinarith
    · have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
      nlinarith
  · set c₁' := max c₁ (2 * c₃) with hc₁'
    have hc₁'0 : 0 < c₁' := lt_max_of_lt_right (by linarith)
    have hlow' : ∃ c₂ > max 0 (-cm) / 2 + c₁' / 2,
        ∀ c' ∈ LiuLiuLam.I.llwTildeSpeeds d r a b, c₂ ≤ c' := by
      refine ⟨c₁', ?_, fun c' hc' => max_le (hlow c' hc')
        (le_of_mem_llwTildeSpeeds hd hr ha₀ ha₁ hb₀ hb₁ hc')⟩
      have : max 0 (-cm) < c₁' := max_lt hc₁'0 (lt_max_of_lt_left hc₁)
      linarith
    set c := max 0 (-cm) / 2 + c₁' / 2 with hc
    have hc0 : 0 < c := by have := le_max_left 0 (-cm); positivity
    have h0 := ii_coexist_at_zero hd hr ha₀ ha₁ hb₀ hb₁ hH hsol
    have hX : ∀ ε > (0 : ℝ), ∀ᶠ t in atTop, (1 - b) / (1 - a * b) - ε ≤ v t 0 ∧
        u t 0 ≤ (1 - a) / (1 - a * b) + ε := by
      intro ε' hε'
      obtain ⟨T, hT⟩ := h0 ε' hε'
      refine eventually_atTop.2 ⟨T, fun t ht => ?_⟩
      have h := hT t ht
      have h1 := abs_nonneg (u t 0 - (1 - a) / (1 - a * b))
      have h2 := abs_nonneg (v t 0 - (1 - b) / (1 - a * b))
      have h3 := neg_abs_le (v t 0 - (1 - b) / (1 - a * b))
      have h4 := le_abs_self (u t 0 - (1 - a) / (1 - a * b))
      constructor <;> linarith
    obtain ⟨κl, hκl, Tl, K, hTl⟩ := exists_v_left_lower_bound hd hr ha₀ ha₁ hb₀ hb₁ hu₀I
      hv₀I hsol (X₀ := 0) hX hc0 hlow'
    refine ⟨c, κl, ?_, hκl, GoodLower.anti (goodLower_of_left hTl) le_rfl (by linarith)⟩
    have h1 : -cm ≤ max 0 (-cm) := le_max_right _ _
    have h2 : -cm < c₁' := lt_max_of_lt_left hc₁
    linarith

/-- **The coexistence zone of Theorem 1.3 of part II** (`σ₁ > σ₂`). -/
theorem ii_coexist_zone_gt (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b)
    (hb₁ : b < 1) (hσ : LiuLiuLam.II.sigma2 lu < LiuLiuLam.II.sigma1 d r lvp)
    (hH : LiuLiuLam.II.SatisfiesHLambda lu lvp lvm u₀ v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) :
    ∀ cm cp : ℝ,
      (-cm < LiuLiuLam.II.sigma3 d r b lvm ∨
        ∃ c₁ > -cm, ∀ c' ∈ LiuLiuLam.I.llwTildeSpeeds d r a b, c₁ ≤ c') →
      (cp < LiuLiuLam.II.cHatNlp a (LiuLiuLam.II.sigma1 d r lvp) lu ∨
        ∃ c₁ > cp, ∀ c' ∈ LiuLiuLam.I.llwSpeeds d r a b, c₁ ≤ c') →
      ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, cm * t < x → x < cp * t →
        |u t x - (1 - a) / (1 - a * b)| + |v t x - (1 - b) / (1 - a * b)| ≤ η := by
  intro cm cp hcm hcp η hη
  obtain ⟨-, hu₀I, -, hv₀I, hpos, hlu, -, -, ⟨θ₀, hθ₀, hθ⟩, -, -, -⟩ := id hH
  have hv₀ne : v₀ ≠ 0 := fun h => (hpos 0).2.ne' (by rw [h]; rfl)
  set σ₁ := LiuLiuLam.II.sigma1 d r lvp with hσ₁
  obtain ⟨cS, hcS1, hcS2, hcSw, hcSmin⟩ := exists_minimal_lvWave_speed hd hr ha₀ ha₁ hb₀
  have h2σ : 2 < σ₁ := lt_of_le_of_lt (two_le_sigma2_of_pos hlu) hσ
  have hĉ := cHatNlp_pos_lt ha₀ ha₁ hlu hσ
  have hcpσ : cp < σ₁ := by
    rcases hcp with h | ⟨c₂, hc₂, hc₂l⟩
    · exact h.trans hĉ.2
    · obtain ⟨U, V, hw, hnn, -⟩ := hcSw cS le_rfl
      have := hc₂l cS ⟨U, V, hw, hnn⟩
      linarith
  set c₃ := Real.sqrt (d * r * (1 - b)) with hc₃
  have hc₃0 : 0 < c₃ := Real.sqrt_pos.2 (by have := mul_pos hd hr; nlinarith)
  set β := Real.sqrt (1 - a) with hβ
  have hβ0 : 0 < β := Real.sqrt_pos.2 (by linarith)
  obtain ⟨κu, hκu, Tu, hTu⟩ := half_line_lower hd hr ha₀ ha₁ hb₀.le hu₀I hv₀I hsol hθ₀ hθ
    (β := β) (by linarith)
  obtain ⟨κv, hκv, Tv, xs, hTv⟩ := exists_v_cone_lower_bound hd hr ha₀ hb₀ hb₁ hu₀I hv₀I hsol
    hv₀ne (c := c₃) (by linarith)
  have hgv₀ := goodLower_of_cone hTv
  obtain ⟨c, κl, hcm', hκl, hgvl⟩ := ii_v_left hd hr ha₀ ha₁ hb₀ hb₁ hH hsol hcm
  obtain ⟨κ₁, hκ₁, hgv₂⟩ := ii_v_goodLower hd hr ha₀.le hb₀.le hb₁ hH hsol hσ.le (c₃ / 2)
    (by positivity)
  have h0 := ii_coexist_at_zero hd hr ha₀ ha₁ hb₀ hb₁ hH hsol
  -- `u`: up to some `β₀ > cp`
  obtain ⟨β₀, κ₂, hcpβ, hκ₂, hβ₀, hgu₂⟩ : ∃ β₀ κ₂ : ℝ, cp < β₀ ∧ 0 < κ₂ ∧ 0 < β₀ ∧
      GoodLower u κ₂ (β / 2) β₀ := by
    rcases hcp with h | ⟨c₂, hc₂, hc₂l⟩
    · obtain ⟨κ₂, hκ₂, hg⟩ := ii_u_goodLower_gt hd hr ha₀ ha₁ hb₀.le hH hsol hσ (β / 2)
        (by positivity)
      by_cases hβc : β / 2 < LiuLiuLam.II.cHatNlp a σ₁ lu
      · exact ⟨_, κ₂, h, hκ₂, by linarith, hg⟩
      · refine ⟨β, κu, ?_, hκu, hβ0, GoodLower.anti (goodLower_of_half hTu (β / 2)) le_rfl
          le_rfl⟩
        push Not at hβc
        linarith
    · set c₂' := max c₂ (2 * β) with hc₂'
      have hc₂'l : ∀ (c' : ℝ) (U V : ℝ → ℝ), IsLVTravelingWave d r a b c' U V →
          (∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) → c₂' ≤ c' := fun c' U V hw hnn =>
        max_le (hc₂l c' ⟨U, V, hw, hnn⟩) (hcS1.trans (hcSmin c' U V hw hnn))
      set cu := max 0 cp / 2 + c₂' / 2 with hcu
      have hc₂'0 : 0 < c₂' := lt_max_of_lt_right (by linarith)
      have hmx : max 0 cp < c₂' := max_lt hc₂'0 (lt_max_of_lt_left hc₂)
      have hcu0 : 0 < cu := by have := le_max_left 0 cp; positivity
      have hXu : ∀ ε > (0 : ℝ), ∀ᶠ t in atTop, (1 - a) / (1 - a * b) - ε ≤ u t 0 ∧
          v t 0 ≤ (1 - b) / (1 - a * b) + ε := by
        intro ε' hε'
        obtain ⟨T, hT⟩ := h0 ε' hε'
        refine eventually_atTop.2 ⟨T, fun t ht => ?_⟩
        have h := hT t ht
        have h3 := neg_abs_le (u t 0 - (1 - a) / (1 - a * b))
        have h4 := le_abs_self (v t 0 - (1 - b) / (1 - a * b))
        have h1 := abs_nonneg (u t 0 - (1 - a) / (1 - a * b))
        have h2 := abs_nonneg (v t 0 - (1 - b) / (1 - a * b))
        constructor <;> linarith
      obtain ⟨κ₂, hκ₂, T₂, K₂, -, hT₂⟩ := exists_right_lower_bound_le_one hd hr ha₀ ha₁ hb₀
        hb₁.le hu₀I hv₀I hsol hcu0 (fun c' U V hw hnn => by
          have := hc₂'l c' U V hw hnn; linarith) (X₀ := 0) hXu
      refine ⟨cu, min κ₂ κu, by have := le_max_right 0 cp; linarith, lt_min hκ₂ hκu, hcu0, ?_⟩
      exact goodLower_union
        (GoodLower.mono (GoodLower.anti (goodLower_of_half hTu (β / 2)) le_rfl le_rfl)
          (min_le_right _ _))
        (GoodLower.mono (goodLower_of_right hT₂) (min_le_left _ _)) (by linarith)
  set M := min (min κu κv) (min κl (min κ₁ κ₂)) with hM
  have hM0 : 0 < M := lt_min (lt_min hκu hκv) (lt_min hκl (lt_min hκ₁ hκ₂))
  have hMu : M ≤ κu := (min_le_left _ _).trans (min_le_left _ _)
  have hMv : M ≤ κv := (min_le_left _ _).trans (min_le_right _ _)
  have hMl : M ≤ κl := (min_le_right _ _).trans (min_le_left _ _)
  have hM1 : M ≤ κ₁ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hM2 : M ≤ κ₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hGu : GoodLower u M (-c) β₀ :=
    goodLower_union (GoodLower.mono (goodLower_of_half hTu (-c)) hMu)
      (GoodLower.mono hgu₂ hM2) (by linarith)
  have hGv : GoodLower v M (-c) σ₁ :=
    goodLower_union (goodLower_union (GoodLower.mono hgvl hMl) (GoodLower.mono hgv₀ hMv)
      (by linarith)) (GoodLower.mono hgv₂ hM1) (by linarith)
  obtain ⟨T, hT⟩ := tendsto_coexist_of_good hd hr ha₀ ha₁ hb₀ hb₁ hu₀I hv₀I hsol hM0
    (GoodLower.anti hGu le_rfl (min_le_left β₀ σ₁))
    (GoodLower.anti hGv le_rfl (min_le_right β₀ σ₁)) cm cp hcm' (lt_min hcpβ hcpσ) η hη
  exact eventually_atTop.2 ⟨T, fun t ht x hx1 hx2 => hT t ht x hx1.le hx2.le⟩

/-- **Liu–Liu–Lam II, Theorem 1.3** (internal form, exactly the statement). -/
theorem thm1_3_internal {d r a b lu lvp lvm : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b) (hb₁ : b < 1)
    (hσ : LiuLiuLam.II.sigma2 lu < LiuLiuLam.II.sigma1 d r lvp)
    (hH : LiuLiuLam.II.SatisfiesHLambda lu lvp lvm u₀ v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) :
    ((LiuLiuLam.I.llwTildeSpeeds d r a b).Nonempty ∧
      (0 < LiuLiuLam.II.sigma3 d r b lvm ∨
        ∃ c₁ > (0 : ℝ), ∀ c' ∈ LiuLiuLam.I.llwTildeSpeeds d r a b, c₁ ≤ c') ∧
      (0 < LiuLiuLam.II.cHatNlp a (LiuLiuLam.II.sigma1 d r lvp) lu ∨
        ∃ c₁ > (0 : ℝ), ∀ c' ∈ LiuLiuLam.I.llwSpeeds d r a b, c₁ ≤ c') ∧
      (LiuLiuLam.II.cHatNlp a (LiuLiuLam.II.sigma1 d r lvp) lu < LiuLiuLam.II.sigma1 d r lvp ∧
        ∃ c' ∈ LiuLiuLam.I.llwSpeeds d r a b, c' < LiuLiuLam.II.sigma1 d r lvp)) ∧
    (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x,
        (LiuLiuLam.II.sigma1 d r lvp + ε) * t < x → |u t x| + |v t x| ≤ η) ∧
    (∀ c₀ : ℝ, LiuLiuLam.II.cHatNlp a (LiuLiuLam.II.sigma1 d r lvp) lu < c₀ →
      (∃ c' ∈ LiuLiuLam.I.llwSpeeds d r a b, c' < c₀) →
      ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, c₀ * t < x →
        x < (LiuLiuLam.II.sigma1 d r lvp - ε) * t → |u t x| + |v t x - 1| ≤ η) ∧
    (∀ cm cp : ℝ,
      (-cm < LiuLiuLam.II.sigma3 d r b lvm ∨
        ∃ c₁ > -cm, ∀ c' ∈ LiuLiuLam.I.llwTildeSpeeds d r a b, c₁ ≤ c') →
      (cp < LiuLiuLam.II.cHatNlp a (LiuLiuLam.II.sigma1 d r lvp) lu ∨
        ∃ c₁ > cp, ∀ c' ∈ LiuLiuLam.I.llwSpeeds d r a b, c₁ ≤ c') →
      ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, cm * t < x → x < cp * t →
        |u t x - (1 - a) / (1 - a * b)| + |v t x - (1 - b) / (1 - a * b)| ≤ η) ∧
    (∀ cm : ℝ, LiuLiuLam.II.sigma3 d r b lvm < -cm →
      (∃ c' ∈ LiuLiuLam.I.llwTildeSpeeds d r a b, c' < -cm) →
      ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, x < cm * t → |u t x - 1| + |v t x| ≤ η) := by
  obtain ⟨-, hu₀I, -, hv₀I, -, hlu, -, hlvm, ⟨θ₀, hθ₀, hθ⟩, -, -, -⟩ := id hH
  obtain ⟨cS, hcS1, hcS2, hcSw, hcSmin⟩ := exists_minimal_lvWave_speed hd hr ha₀ ha₁ hb₀
  have h2σ : 2 < LiuLiuLam.II.sigma1 d r lvp := lt_of_le_of_lt (two_le_sigma2_of_pos hlu) hσ
  have hĉ := cHatNlp_pos_lt ha₀ ha₁ hlu hσ
  have hσ₃ : 0 < LiuLiuLam.II.sigma3 d r b lvm := by
    unfold LiuLiuLam.II.sigma3
    have hm : 0 < min lvm (Real.sqrt (r * (1 - b) / d)) := lt_min hlvm
      (Real.sqrt_pos.2 (by apply div_pos (by nlinarith) hd))
    have : 0 < r * (1 - b) := by nlinarith
    positivity
  obtain ⟨U, V, hw, hnn, -⟩ := hcSw cS le_rfl
  exact ⟨⟨llwTildeSpeeds_nonempty hd hr ha₀ ha₁ hb₀ hb₁, Or.inl hσ₃, Or.inl hĉ.1,
      hĉ.2, cS, ⟨U, V, hw, hnn⟩, by linarith⟩,
    ii_ahead hd hr ha₀.le hb₀.le hH hsol hσ.le,
    ii_middle_zone hd hr ha₀ ha₁ hb₀ hb₁ hσ hH hsol,
    ii_coexist_zone_gt hd hr ha₀ ha₁ hb₀ hb₁ hσ hH hsol,
    ii_left_zone hd hr ha₀ ha₁ hb₀ hb₁ hH hsol
      (cone_coexist_bounds_gen hd hr ha₀ ha₁ hb₀ hb₁ hu₀I hv₀I hθ₀ hθ hsol)⟩

end LiuLiuLam.Internal.PartII

end
