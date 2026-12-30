/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.I14Final
public import ReactionDiffusionLib.Papers.LiuLiuLam.I.CNlp
public import ReactionDiffusionLib.Papers.LiuLiuLam.I.LlwSpeeds
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IHalfLine
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IRateZone
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ISwap
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ILeftZone
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IMidZone
import ReactionDiffusionLib.Papers.GirardinLam.Internal.Prop31
import ReactionDiffusionLib.Papers.GirardinLam.Internal.LS3RightLowerLeOne
import ReactionDiffusionLib.Competition.ExistsMinimalLVWaveSpeed

/-!
# Theorem 1.3 of part I (`dr > 1`)

Q. Liu, S. Liu, K.-Y. Lam I, Theorem 1.3. The zones: ahead of `2√(dr)` (Girardin–Lam's
extinction ahead of the fronts), the middle zone `(0, 1)` (`middle_zone`), the coexistence zone
(lower bounds of `u` up to `max{c_LLW, c_nlp}` and of `v` down to `−c̃_LLW`, then
`tendsto_coexist_of_good`) and the left zone (`left_zone`); the inequalities between the speeds
follow from the minimal wave speeds and the formula for `c_nlp`.

## Main statements

* `LiuLiuLam.Internal.PartI.thm1_3_internal`
-/

public section

namespace LiuLiuLam.Internal.PartI

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  GirardinLam.Internal LiuLiuLam.Internal.ThmB

variable {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- `c_nlp ≤ 2` when `dr ≥ 1 > a`. -/
theorem cNlp_le_two (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hdr : 1 ≤ d * r) :
    LiuLiuLam.I.cNlp d r a ≤ 2 := by
  have h1 : 1 ≤ Real.sqrt (d * r) := by
    rw [Real.le_sqrt zero_le_one (by positivity)]; simpa using hdr
  have hsa : Real.sqrt a < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using ha₁
  have hsa2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha₀.le
  have hsb2 : Real.sqrt (1 - a) ^ 2 = 1 - a := Real.sq_sqrt (by linarith)
  have hsb : Real.sqrt (1 - a) ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith
  unfold LiuLiuLam.I.cNlp
  split_ifs with h
  · set s := Real.sqrt (d * r) - Real.sqrt a with hs
    have hs0 : 0 < s := by rw [hs]; linarith
    have hs1 : s ≤ 1 := by rw [hs]; linarith
    have hlo : 0 ≤ s - 1 + Real.sqrt a := by rw [hs]; linarith
    have hhi : 0 ≤ Real.sqrt a - (s - 1) := by linarith [Real.sqrt_nonneg a]
    have key : 1 - a ≤ (2 - s) * s := by nlinarith [mul_nonneg hlo hhi]
    have : (1 - a) / s ≤ 2 - s := by rw [div_le_iff₀ hs0]; linarith
    linarith
  · have := Real.sqrt_nonneg (1 - a)
    nlinarith

/-- **Coexistence at the origin** under `(H_∞)`. -/
theorem coexist_at_zero (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b)
    (hb₁ : b < 1) (hH : LiuLiuLam.I.SatisfiesHInfty u₀ v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) :
    ∀ ε > (0 : ℝ), ∃ T : ℝ, ∀ t, T ≤ t →
      |u t 0 - (1 - a) / (1 - a * b)| + |v t 0 - (1 - b) / (1 - a * b)| ≤ ε := by
  intro ε hε
  have hu₀I := hH.2.1
  have hv₀I := hH.2.2.2.1
  obtain ⟨θ₀, hθ₀, x₀, -, hθ, -⟩ := hH.2.2.2.2.1
  set c₃ := Real.sqrt (d * r * (1 - b)) with hc₃
  have hc₃0 : 0 < c₃ := Real.sqrt_pos.2 (by have := mul_pos hd hr; nlinarith)
  set β := Real.sqrt (1 - a) with hβ
  have hβ0 : 0 < β := Real.sqrt_pos.2 (by linarith)
  obtain ⟨κu, hκu, Tu, hTu⟩ := half_line_lower hd hr ha₀ ha₁ hb₀.le hu₀I hv₀I hsol hθ₀
    (fun x hx => (hθ x hx).1) (β := β) (by linarith)
  obtain ⟨κv, hκv, Tv, xs, hTv⟩ := exists_v_cone_lower_bound hd hr ha₀ hb₀ hb₁ hu₀I hv₀I hsol
    hH.2.2.2.2.2.1 (c := c₃) (by linarith)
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

/-- A lower bound on `0 ≤ x ≤ ct − K` gives `GoodLower` on `(0, c)`. -/
theorem goodLower_of_right {w : ℝ → ℝ → ℝ} {κ c T K : ℝ}
    (h : ∀ t, T ≤ t → ∀ x, 0 ≤ x → x ≤ c * t - K → κ ≤ w t x) : GoodLower w κ 0 c := by
  intro α β hα hβ
  have hac : 0 < c - β := by linarith
  refine ⟨max T (max 0 (K / (c - β))), fun t ht x hx1 hx2 => h t
    ((le_max_left _ _).trans ht) x ?_ ?_⟩
  · have ht0 : 0 ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
    nlinarith
  · have ht1 : K / (c - β) ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
    have : K ≤ (c - β) * t := by rwa [div_le_iff₀ hac, mul_comm] at ht1
    nlinarith

/-- **The coexistence zone of Theorem 1.3** (`dr > 1`). -/
theorem coexist_zone_gt (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b)
    (hb₁ : b < 1) (hdr : 1 < d * r) (hH : LiuLiuLam.I.SatisfiesHInfty u₀ v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) :
    ∀ cm cp : ℝ, (∃ c₁ > -cm, ∀ c' ∈ LiuLiuLam.I.llwTildeSpeeds d r a b, c₁ ≤ c') →
      (cp < LiuLiuLam.I.cNlp d r a ∨ ∃ c₁ > cp, ∀ c' ∈ LiuLiuLam.I.llwSpeeds d r a b, c₁ ≤ c') →
      ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, cm * t < x → x < cp * t →
        |u t x - (1 - a) / (1 - a * b)| + |v t x - (1 - b) / (1 - a * b)| ≤ η := by
  intro cm cp ⟨c₁, hc₁, hlow⟩ hcp η hη
  have hu₀I := hH.2.1
  have hv₀I := hH.2.2.2.1
  obtain ⟨θ₀, hθ₀, x₀, -, hθ, -⟩ := hH.2.2.2.2.1
  obtain ⟨cS, hcS1, hcS2, hcSw, hcSmin⟩ := exists_minimal_lvWave_speed hd hr ha₀ ha₁ hb₀
  -- `cp < 2`
  have hcp2 : cp < 2 := by
    rcases hcp with h | ⟨c₂, hc₂, hc₂l⟩
    · exact h.trans_le (cNlp_le_two hd hr ha₀ ha₁ hdr.le)
    · obtain ⟨U, V, hw, hnn, -⟩ := hcSw cS le_rfl
      have := hc₂l cS ⟨U, V, hw, hnn⟩
      linarith
  set c₃ := Real.sqrt (d * r * (1 - b)) with hc₃
  have hc₃0 : 0 < c₃ := Real.sqrt_pos.2 (by have := mul_pos hd hr; nlinarith)
  set c₁' := max c₁ (2 * c₃) with hc₁'
  have hc₁'0 : 0 < c₁' := lt_max_of_lt_right (by linarith)
  have hlow' : ∃ c₂ > max 0 (-cm) / 2 + c₁' / 2, ∀ c' ∈ LiuLiuLam.I.llwTildeSpeeds d r a b,
      c₂ ≤ c' := by
    refine ⟨c₁', ?_, fun c' hc' => max_le (hlow c' hc')
      (le_of_mem_llwTildeSpeeds hd hr ha₀ ha₁ hb₀ hb₁ hc')⟩
    have : max 0 (-cm) < c₁' := max_lt hc₁'0 (lt_max_of_lt_left hc₁)
    linarith
  set c := max 0 (-cm) / 2 + c₁' / 2 with hc
  have hc0 : 0 < c := by have := le_max_left 0 (-cm); positivity
  have hcm : -c < cm := by
    have h1 : -cm ≤ max 0 (-cm) := le_max_right _ _
    have h2 : -cm < c₁' := lt_max_of_lt_left hc₁
    linarith
  set β := Real.sqrt (1 - a) with hβ
  have hβ0 : 0 < β := Real.sqrt_pos.2 (by linarith)
  obtain ⟨κu, hκu, Tu, hTu⟩ := half_line_lower hd hr ha₀ ha₁ hb₀.le hu₀I hv₀I hsol hθ₀
    (fun x hx => (hθ x hx).1) (β := β) (by linarith)
  obtain ⟨κv, hκv, Tv, xs, hTv⟩ := exists_v_cone_lower_bound hd hr ha₀ hb₀ hb₁ hu₀I hv₀I hsol
    hH.2.2.2.2.2.1 (c := c₃) (by linarith)
  have hgv₀ := goodLower_of_cone hTv
  have h0 := coexist_at_zero hd hr ha₀ ha₁ hb₀ hb₁ hH hsol
  have hXv : ∀ ε > (0 : ℝ), ∀ᶠ t in atTop, (1 - b) / (1 - a * b) - ε ≤ v t 0 ∧
      u t 0 ≤ (1 - a) / (1 - a * b) + ε := by
    intro ε' hε'
    obtain ⟨T, hT⟩ := h0 ε' hε'
    refine eventually_atTop.2 ⟨T, fun t ht => ?_⟩
    have h := hT t ht
    have h3 := neg_abs_le (v t 0 - (1 - b) / (1 - a * b))
    have h4 := le_abs_self (u t 0 - (1 - a) / (1 - a * b))
    have h1 := abs_nonneg (u t 0 - (1 - a) / (1 - a * b))
    have h2 := abs_nonneg (v t 0 - (1 - b) / (1 - a * b))
    constructor <;> linarith
  -- `v`
  obtain ⟨κl, hκl, Tl, K, hTl⟩ := exists_v_left_lower_bound hd hr ha₀ ha₁ hb₀ hb₁ hu₀I hv₀I
    hsol (X₀ := 0) hXv hc0 hlow'
  have hgvl := goodLower_of_left hTl
  obtain ⟨κ₁, hκ₁, hgv₂⟩ := goodLower_v hd hr ha₀ ha₁ hb₀ hb₁ hdr.le hH hsol (c₃ / 2)
    (by positivity)
  -- `u`: up to some `β₀ > cp`
  obtain ⟨β₀, κ₂, hcpβ, hκ₂, hβ₀, hgu₂⟩ : ∃ β₀ κ₂ : ℝ, cp < β₀ ∧ 0 < κ₂ ∧ 0 < β₀ ∧
      GoodLower u κ₂ (β / 2) β₀ := by
    rcases hcp with h | ⟨c₂, hc₂, hc₂l⟩
    · obtain ⟨κ₂, hκ₂, hg⟩ := goodLower_u_gt hd hr ha₀ ha₁ hb₀ hb₁ hdr hH hsol (β / 2)
        (by positivity)
      by_cases hβc : β / 2 < LiuLiuLam.I.cNlp d r a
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
  have hGv : GoodLower v M (-c) 2 :=
    goodLower_union (goodLower_union (GoodLower.mono hgvl hMl) (GoodLower.mono hgv₀ hMv)
      (by linarith)) (GoodLower.mono hgv₂ hM1) (by linarith)
  set β₁ := min β₀ 2 with hβ₁
  obtain ⟨T, hT⟩ := tendsto_coexist_of_good hd hr ha₀ ha₁ hb₀ hb₁ hu₀I hv₀I hsol hM0
    (GoodLower.anti hGu le_rfl (min_le_left _ _)) (GoodLower.anti hGv le_rfl (min_le_right _ _))
    cm cp hcm (lt_min hcpβ hcp2) η hη
  exact eventually_atTop.2 ⟨T, fun t ht x hx1 hx2 => hT t ht x hx1.le hx2.le⟩

/-- **Liu–Liu–Lam I, Theorem 1.3** (internal form, exactly the statement). -/
theorem thm1_3_internal {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b) (hb₁ : b < 1)
    (hdr : 1 < d * r) (hH : LiuLiuLam.I.SatisfiesHInfty u₀ v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) :
    ((LiuLiuLam.I.llwTildeSpeeds d r a b).Nonempty ∧
      (∀ c' ∈ LiuLiuLam.I.llwTildeSpeeds d r a b, 2 * Real.sqrt (d * r * (1 - b)) ≤ c') ∧
      -(2 * Real.sqrt (d * r * (1 - b))) < 0 ∧ 0 < 2 * Real.sqrt (1 - a) ∧
      (2 * Real.sqrt (1 - a) ≤ LiuLiuLam.I.cNlp d r a ∨
        ∀ c' ∈ LiuLiuLam.I.llwSpeeds d r a b, 2 * Real.sqrt (1 - a) ≤ c') ∧
      (LiuLiuLam.I.cNlp d r a ≤ 2 ∧ ∀ c > (2 : ℝ), ∃ c' ∈ LiuLiuLam.I.llwSpeeds d r a b, c' < c) ∧
      2 < 2 * Real.sqrt (d * r)) ∧
    (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x,
        (2 * Real.sqrt (d * r) + ε) * t < x → |u t x| + |v t x| ≤ η) ∧
    (∀ c₀ : ℝ, LiuLiuLam.I.cNlp d r a < c₀ → (∃ c' ∈ LiuLiuLam.I.llwSpeeds d r a b, c' < c₀) →
      ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, c₀ * t < x →
        x < (2 * Real.sqrt (d * r) - ε) * t → |u t x| + |v t x - 1| ≤ η) ∧
    (∀ cm cp : ℝ, (∃ c₁ > -cm, ∀ c' ∈ LiuLiuLam.I.llwTildeSpeeds d r a b, c₁ ≤ c') →
      (cp < LiuLiuLam.I.cNlp d r a ∨ ∃ c₁ > cp, ∀ c' ∈ LiuLiuLam.I.llwSpeeds d r a b, c₁ ≤ c') →
      ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, cm * t < x → x < cp * t →
        |u t x - (1 - a) / (1 - a * b)| + |v t x - (1 - b) / (1 - a * b)| ≤ η) ∧
    (∀ cm : ℝ, (∃ c' ∈ LiuLiuLam.I.llwTildeSpeeds d r a b, c' < -cm) →
      ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, x < cm * t → |u t x - 1| + |v t x| ≤ η) := by
  obtain ⟨cS, hcS1, hcS2, hcSw, hcSmin⟩ := exists_minimal_lvWave_speed hd hr ha₀ ha₁ hb₀
  have h1 : 1 < Real.sqrt (d * r) := by rw [Real.lt_sqrt zero_le_one]; simpa using hdr
  have hc₃0 : 0 < Real.sqrt (d * r * (1 - b)) :=
    Real.sqrt_pos.2 (by have := mul_pos hd hr; nlinarith)
  refine ⟨⟨llwTildeSpeeds_nonempty hd hr ha₀ ha₁ hb₀ hb₁,
    fun c' hc' => le_of_mem_llwTildeSpeeds hd hr ha₀ ha₁ hb₀ hb₁ hc', by linarith,
    by have := Real.sqrt_pos.2 (show (0 : ℝ) < 1 - a by linarith); linarith,
    Or.inr fun c' ⟨U, V, hw, hnn⟩ => hcS1.trans (hcSmin c' U V hw hnn),
    ⟨cNlp_le_two hd hr ha₀ ha₁ hdr.le, fun c hc => by
      obtain ⟨U, V, hw, hnn, -⟩ := hcSw cS le_rfl
      exact ⟨cS, ⟨U, V, hw, hnn⟩, by linarith⟩⟩, by linarith⟩, ?_,
    middle_zone hd hr ha₀ ha₁ hb₀ hb₁ hdr hH hsol,
    coexist_zone_gt hd hr ha₀ ha₁ hb₀ hb₁ hdr hH hsol,
    left_zone hd hr ha₀ ha₁ hb₀ hb₁ hH hsol (cone_coexist_bounds hd hr ha₀ ha₁ hb₀ hb₁ hH hsol)⟩
  have hrd : Real.sqrt (r * d) = Real.sqrt (d * r) := by rw [mul_comm]
  have h := extinction_ahead hd hr ha₀.le hb₀.le hH.2.1 hH.2.2.2.1 hsol
    (tsupport_subset_of_hInfty hH) hH.2.2.2.2.2.2 (by rw [hrd]; linarith)
  simpa only [hrd] using h

end LiuLiuLam.Internal.PartI

end
