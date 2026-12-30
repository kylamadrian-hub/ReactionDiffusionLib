/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.I14Final
public import ReactionDiffusionLib.Papers.LiuLiuLam.II.SatisfiesHLambda
public import ReactionDiffusionLib.Papers.LiuLiuLam.II.Sigma1
public import ReactionDiffusionLib.Papers.LiuLiuLam.II.Sigma2
public import ReactionDiffusionLib.Papers.LiuLiuLam.II.Sigma3
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IHalfLine
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ISwap
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IIAhead
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IIAheadLeft
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IIRate
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IILeftZone

/-!
# Theorem 1.5 of part II (`σ₁ = σ₂`)

Q. Liu, S. Liu, K.-Y. Lam II, Theorem 1.5: under `(H_λ)` with `σ₁ = σ₂`,
* `(u, v) → (0, 0)` beyond `(σ₁ + ε)t` (KPP barriers, `ii_ahead`);
* `(u, v) → (k₁, k₂)` on `c₋t < x < (σ₁ − ε)t` when `c₋ > −max{c̃_LLW, σ₃}`: lower bounds for `u`
  (half line behind its front, rate function up to `σ₁`) and for `v` (left spreading at speeds
  below `c̃_LLW` or below `σ₃`, a hair-trigger cone at the origin, rate function up to `σ₁`), then
  `tendsto_coexist_of_good`;
* `(u, v) → (1, 0)` on `x < c₋t` when `c₋ < −max{c̃_LLW, σ₃}` (`ii_left_zone`).

## Main statements

* `LiuLiuLam.Internal.PartII.thm1_5_internal`
-/

public section

namespace LiuLiuLam.Internal.PartII

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  GirardinLam.Internal LiuLiuLam.Internal.ThmB LiuLiuLam.Internal.PartI

variable {d r a b lu lvp lvm : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- `(u, v)` near `(k₁, k₂)` on the cones `−σt ≤ x ≤ 0`, for data in `[0, 1]` with
`u₀ ≥ θ₀ > 0` on `x ≤ 0`. -/
theorem cone_coexist_bounds_gen (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hb₀ : 0 < b) (hb₁ : b < 1) (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1)
    (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (hθ : ∀ x ≤ 0, θ₀ ≤ u₀ x)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) :
    ∀ σ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ T : ℝ, ∀ t, T ≤ t → ∀ x, -(σ * t) ≤ x → x ≤ 0 →
      v t x ≤ (1 - b) / (1 - a * b) + ε ∧ (1 - a) / (1 - a * b) - ε ≤ u t x := by
  intro σ hσ ε hε
  have hs : 0 < Real.sqrt (1 - a) := Real.sqrt_pos.2 (by linarith)
  obtain ⟨κ, hκ, T, hT⟩ := half_line_lower hd hr ha₀ ha₁ hb₀.le hu₀I hv₀I hsol hθ₀ hθ
    (β := Real.sqrt (1 - a)) (by linarith)
  have hg : GoodLower u κ (-(σ + 1)) (Real.sqrt (1 - a)) := goodLower_of_half hT _
  obtain ⟨hlu, huv⟩ := coexist_bounds hd hr ha₀ ha₁ hb₀ hb₁ hu₀I hv₀I hsol hκ hg ε hε
  obtain ⟨T₁, hT₁⟩ := hlu (-σ) 0 (by linarith) hs
  obtain ⟨T₂, hT₂⟩ := huv (-σ) 0 (by linarith) hs
  refine ⟨max T₁ T₂, fun t ht x hx1 hx2 => ⟨?_, ?_⟩⟩
  · exact hT₂ t ((le_max_right _ _).trans ht) x (by linarith) (by linarith)
  · exact hT₁ t ((le_max_left _ _).trans ht) x (by linarith) (by linarith)

/-- **The coexistence zone of Theorem 1.5** (`σ₁ = σ₂`). -/
theorem ii_coexist_zone_eq (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b)
    (hb₁ : b < 1) (hσ : LiuLiuLam.II.sigma1 d r lvp = LiuLiuLam.II.sigma2 lu)
    (hH : LiuLiuLam.II.SatisfiesHLambda lu lvp lvm u₀ v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) :
    ∀ cm : ℝ,
      (-cm < LiuLiuLam.II.sigma3 d r b lvm ∨
        ∃ c₁ > -cm, ∀ c' ∈ LiuLiuLam.I.llwTildeSpeeds d r a b, c₁ ≤ c') →
      ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, cm * t < x →
        x < (LiuLiuLam.II.sigma1 d r lvp - ε) * t →
        |u t x - (1 - a) / (1 - a * b)| + |v t x - (1 - b) / (1 - a * b)| ≤ η := by
  intro cm hcm ε hε η hη
  obtain ⟨-, hu₀I, -, hv₀I, hpos, -, -, -, ⟨θ₀, hθ₀, hθ⟩, -, -, -⟩ := id hH
  have hv₀ne : v₀ ≠ 0 := fun h => (hpos 0).2.ne' (by rw [h]; rfl)
  set σ₁ := LiuLiuLam.II.sigma1 d r lvp with hσ₁
  set c₃ := Real.sqrt (d * r * (1 - b)) with hc₃
  have hc₃0 : 0 < c₃ := Real.sqrt_pos.2 (by have := mul_pos hd hr; nlinarith)
  set β := Real.sqrt (1 - a) with hβ
  have hβ0 : 0 < β := Real.sqrt_pos.2 (by linarith)
  obtain ⟨κu, hκu, Tu, hTu⟩ := half_line_lower hd hr ha₀ ha₁ hb₀.le hu₀I hv₀I hsol hθ₀ hθ
    (β := β) (by linarith)
  obtain ⟨κv, hκv, Tv, xs, hTv⟩ := exists_v_cone_lower_bound hd hr ha₀ hb₀ hb₁ hu₀I hv₀I hsol
    hv₀ne (c := c₃) (by linarith)
  have hgv₀ := goodLower_of_cone hTv
  -- `v` on the left, on `(−c, −c₃/2)` with `c > max(0, −cm)`
  obtain ⟨c, κl, hcm', hκl, hgvl⟩ : ∃ c κl : ℝ, -c < cm ∧ 0 < κl ∧
      GoodLower v κl (-c) (-(c₃ / 2)) := by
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
      -- coexistence at the origin
      set e := min β c₃ with he
      have he0 : 0 < e := lt_min hβ0 hc₃0
      set m := min κu κv with hm
      have hm0 : 0 < m := lt_min hκu hκv
      have hgu₀ : GoodLower u m (-e) e :=
        GoodLower.mono (GoodLower.anti (goodLower_of_half hTu (-e)) le_rfl (min_le_left _ _))
          (min_le_left _ _)
      have hgv₀' : GoodLower v m (-e) e :=
        GoodLower.mono (GoodLower.anti hgv₀ (by linarith [min_le_right β c₃])
          (min_le_right _ _)) (min_le_right _ _)
      have hX : ∀ ε > (0 : ℝ), ∀ᶠ t in atTop, (1 - b) / (1 - a * b) - ε ≤ v t 0 ∧
          u t 0 ≤ (1 - a) / (1 - a * b) + ε := by
        intro ε' hε'
        obtain ⟨T, hT⟩ := tendsto_coexist_of_good hd hr ha₀ ha₁ hb₀ hb₁ hu₀I hv₀I hsol hm0
          hgu₀ hgv₀' 0 0 (by linarith) he0 ε' hε'
        refine eventually_atTop.2 ⟨T, fun t ht => ?_⟩
        have h := hT t ht 0 (by simp) (by simp)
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
  -- rate functions up to `σ₁`
  obtain ⟨κ₁, hκ₁, hgv₂⟩ := ii_v_goodLower hd hr ha₀.le hb₀.le hb₁ hH hsol hσ.ge (c₃ / 2)
    (by positivity)
  obtain ⟨κ₂, hκ₂, hgu₂⟩ := ii_u_goodLower hd hr ha₀.le ha₁ hb₀.le hH hsol hσ (β / 2)
    (by positivity)
  set M := min (min κu κv) (min κl (min κ₁ κ₂)) with hM
  have hM0 : 0 < M := lt_min (lt_min hκu hκv) (lt_min hκl (lt_min hκ₁ hκ₂))
  have hMu : M ≤ κu := (min_le_left _ _).trans (min_le_left _ _)
  have hMv : M ≤ κv := (min_le_left _ _).trans (min_le_right _ _)
  have hMl : M ≤ κl := (min_le_right _ _).trans (min_le_left _ _)
  have hM1 : M ≤ κ₁ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hM2 : M ≤ κ₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hGu : GoodLower u M (-c) σ₁ :=
    goodLower_union (GoodLower.mono (goodLower_of_half hTu (-c)) hMu) (GoodLower.mono hgu₂ hM2)
      (by linarith)
  have hGv : GoodLower v M (-c) σ₁ :=
    goodLower_union (goodLower_union (GoodLower.mono hgvl hMl) (GoodLower.mono hgv₀ hMv)
      (by linarith)) (GoodLower.mono hgv₂ hM1) (by linarith)
  obtain ⟨T, hT⟩ := tendsto_coexist_of_good hd hr ha₀ ha₁ hb₀ hb₁ hu₀I hv₀I hsol hM0 hGu hGv
    cm (σ₁ - ε) hcm' (by linarith) η hη
  exact eventually_atTop.2 ⟨T, fun t ht x hx1 hx2 => hT t ht x hx1.le hx2.le⟩

/-- **Liu–Liu–Lam II, Theorem 1.5** (internal form, exactly the statement). -/
theorem thm1_5_internal {d r a b lu lvp lvm : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b) (hb₁ : b < 1)
    (hσ : LiuLiuLam.II.sigma1 d r lvp = LiuLiuLam.II.sigma2 lu)
    (hH : LiuLiuLam.II.SatisfiesHLambda lu lvp lvm u₀ v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) :
    (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x,
        (LiuLiuLam.II.sigma1 d r lvp + ε) * t < x → |u t x| + |v t x| ≤ η) ∧
    (∀ cm : ℝ,
      (-cm < LiuLiuLam.II.sigma3 d r b lvm ∨
        ∃ c₁ > -cm, ∀ c' ∈ LiuLiuLam.I.llwTildeSpeeds d r a b, c₁ ≤ c') →
      ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, cm * t < x →
        x < (LiuLiuLam.II.sigma1 d r lvp - ε) * t →
        |u t x - (1 - a) / (1 - a * b)| + |v t x - (1 - b) / (1 - a * b)| ≤ η) ∧
    (∀ cm : ℝ, LiuLiuLam.II.sigma3 d r b lvm < -cm →
      (∃ c' ∈ LiuLiuLam.I.llwTildeSpeeds d r a b, c' < -cm) →
      ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, x < cm * t → |u t x - 1| + |v t x| ≤ η) := by
  obtain ⟨-, hu₀I, -, hv₀I, -, -, -, -, ⟨θ₀, hθ₀, hθ⟩, -, -, -⟩ := id hH
  exact ⟨ii_ahead hd hr ha₀.le hb₀.le hH hsol hσ.ge,
    ii_coexist_zone_eq hd hr ha₀ ha₁ hb₀ hb₁ hσ hH hsol,
    ii_left_zone hd hr ha₀ ha₁ hb₀ hb₁ hH hsol
      (cone_coexist_bounds_gen hd hr ha₀ ha₁ hb₀ hb₁ hu₀I hv₀I hθ₀ hθ hsol)⟩

end LiuLiuLam.Internal.PartII

end
