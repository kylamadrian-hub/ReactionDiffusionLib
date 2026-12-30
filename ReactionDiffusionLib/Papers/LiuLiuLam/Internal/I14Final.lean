/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ICoexist
public import ReactionDiffusionLib.Papers.LiuLiuLam.I.LlwTildeSpeeds
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IHalfLine
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IRateZone
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ISwap
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ILeftZone
import ReactionDiffusionLib.Papers.GirardinLam.Internal.Prop31

/-!
# Theorem 1.4 of part I (`dr = 1`)

Q. Liu, S. Liu, K.-Y. Lam I, Theorem 1.4: for `dr = 1`,
* `(u, v) → (0, 0)` beyond `(2 + ε)t` (Girardin–Lam's extinction ahead of the fronts);
* `(u, v) → (k₁, k₂)` on `c₋t < x < (2 − ε)t` when `c₋ > −c̃_LLW`: lower bounds for `u` (half
  line behind its front, rate function up to `2`) and for `v` (left spreading at speeds below
  `c̃_LLW`, a hair-trigger cone around the origin, rate function up to `2`), then
  `tendsto_coexist_of_good`;
* `(u, v) → (1, 0)` on `x < c₋t` when `c₋ < −c̃_LLW` (`left_zone`).

## Main statements

* `LiuLiuLam.Internal.PartI.coexist_zone_eq`
* `LiuLiuLam.Internal.PartI.thm1_4_internal`
-/

public section

namespace LiuLiuLam.Internal.PartI

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  GirardinLam.Internal LiuLiuLam.Internal.ThmB

variable {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- A lower bound on the cones `|x − xs| ≤ ct` gives `GoodLower` on `(−c, c)`. -/
theorem goodLower_of_cone {w : ℝ → ℝ → ℝ} {κ c T xs : ℝ}
    (h : ∀ t, T ≤ t → ∀ x, |x - xs| ≤ c * t → κ ≤ w t x) : GoodLower w κ (-c) c := by
  intro α β hα hβ
  set ℓ := max (-α) β with hℓ
  have hℓc : ℓ < c := max_lt (by linarith) hβ
  refine ⟨max T (max 0 (|xs| / (c - ℓ))), fun t ht x hx1 hx2 => h t
    ((le_max_left _ _).trans ht) x ?_⟩
  have ht0 : 0 ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have ht1 : |xs| / (c - ℓ) ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  have hcl : 0 < c - ℓ := by linarith
  have h1 : |xs| ≤ (c - ℓ) * t := by rwa [div_le_iff₀ hcl, mul_comm] at ht1
  have hxa : |x| ≤ ℓ * t := by
    rw [abs_le]
    constructor
    · have : -α * t ≤ ℓ * t := mul_le_mul_of_nonneg_right (le_max_left _ _) ht0
      linarith
    · have : β * t ≤ ℓ * t := mul_le_mul_of_nonneg_right (le_max_right _ _) ht0
      linarith
  calc |x - xs| ≤ |x| + |xs| := abs_sub _ _
    _ ≤ c * t := by nlinarith

/-- A lower bound on a half-line `x ≤ βt` gives `GoodLower` on `(α₀, β)` for every `α₀`. -/
theorem goodLower_of_half {w : ℝ → ℝ → ℝ} {κ β T : ℝ}
    (h : ∀ t, T ≤ t → ∀ x, x ≤ β * t → κ ≤ w t x) (α₀ : ℝ) : GoodLower w κ α₀ β :=
  fun _ _ _ hβ' => ⟨max T 0, fun t ht x _ hx2 => h t ((le_max_left _ _).trans ht) x
    (hx2.trans (mul_le_mul_of_nonneg_right hβ'.le ((le_max_right _ _).trans ht)))⟩

/-- A lower bound on `−ct + K ≤ x ≤ 0` gives `GoodLower` on `(−c, 0)`. -/
theorem goodLower_of_left {w : ℝ → ℝ → ℝ} {κ c T K : ℝ}
    (h : ∀ t, T ≤ t → ∀ x, -(c * t) + K ≤ x → x ≤ 0 → κ ≤ w t x) : GoodLower w κ (-c) 0 := by
  intro α β hα hβ
  have hac : 0 < α + c := by linarith
  refine ⟨max T (max 0 (K / (α + c))), fun t ht x hx1 hx2 => h t
    ((le_max_left _ _).trans ht) x ?_ ?_⟩
  · have ht1 : K / (α + c) ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
    have : K ≤ (α + c) * t := by rwa [div_le_iff₀ hac, mul_comm] at ht1
    nlinarith
  · have ht0 : 0 ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
    nlinarith

/-- **The coexistence zone of Theorem 1.4** (`dr = 1`). -/
theorem coexist_zone_eq (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b)
    (hb₁ : b < 1) (hdr : d * r = 1) (hH : LiuLiuLam.I.SatisfiesHInfty u₀ v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) :
    ∀ cm : ℝ, (∃ c₁ > -cm, ∀ c' ∈ LiuLiuLam.I.llwTildeSpeeds d r a b, c₁ ≤ c') →
      ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, cm * t < x → x < (2 - ε) * t →
        |u t x - (1 - a) / (1 - a * b)| + |v t x - (1 - b) / (1 - a * b)| ≤ η := by
  intro cm ⟨c₁, hc₁, hlow⟩ ε hε η hη
  have hu₀I := hH.2.1
  have hv₀I := hH.2.2.2.1
  obtain ⟨θ₀, hθ₀, x₀, -, hθ, -⟩ := hH.2.2.2.2.1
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
  -- `u` behind its front
  set β := Real.sqrt (1 - a) with hβ
  have hβ0 : 0 < β := Real.sqrt_pos.2 (by linarith)
  obtain ⟨κu, hκu, Tu, hTu⟩ := half_line_lower hd hr ha₀ ha₁ hb₀.le hu₀I hv₀I hsol hθ₀
    (fun x hx => (hθ x hx).1) (β := β) (by linarith)
  -- `v` near the origin
  obtain ⟨κv, hκv, Tv, xs, hTv⟩ := exists_v_cone_lower_bound hd hr ha₀ hb₀ hb₁ hu₀I hv₀I hsol
    hH.2.2.2.2.2.1 (c := c₃) (by linarith)
  have hgv₀ := goodLower_of_cone hTv
  set e := min β c₃ with he
  have he0 : 0 < e := lt_min hβ0 hc₃0
  set m := min κu κv with hm
  have hm0 : 0 < m := lt_min hκu hκv
  have hgu₀ : GoodLower u m (-e) e :=
    GoodLower.mono (GoodLower.anti (goodLower_of_half hTu (-e)) le_rfl (min_le_left _ _))
      (min_le_left _ _)
  have hgv₀' : GoodLower v m (-e) e :=
    GoodLower.mono (GoodLower.anti hgv₀ (by linarith [min_le_right β c₃]) (min_le_right _ _))
      (min_le_right _ _)
  -- coexistence at the origin
  have hX : ∀ ε > (0 : ℝ), ∀ᶠ t in atTop, (1 - b) / (1 - a * b) - ε ≤ v t 0 ∧
      u t 0 ≤ (1 - a) / (1 - a * b) + ε := by
    intro ε' hε'
    obtain ⟨T, hT⟩ := tendsto_coexist_of_good hd hr ha₀ ha₁ hb₀ hb₁ hu₀I hv₀I hsol hm0 hgu₀
      hgv₀' 0 0 (by linarith) he0 ε' hε'
    refine eventually_atTop.2 ⟨T, fun t ht => ?_⟩
    have h := hT t ht 0 (by simp) (by simp)
    have h1 := abs_nonneg (u t 0 - (1 - a) / (1 - a * b))
    have h2 := abs_nonneg (v t 0 - (1 - b) / (1 - a * b))
    have h3 := neg_abs_le (v t 0 - (1 - b) / (1 - a * b))
    have h4 := le_abs_self (u t 0 - (1 - a) / (1 - a * b))
    constructor <;> linarith
  -- `v` on the left
  obtain ⟨κl, hκl, Tl, K, hTl⟩ := exists_v_left_lower_bound hd hr ha₀ ha₁ hb₀ hb₁ hu₀I hv₀I
    hsol (X₀ := 0) hX hc0 hlow'
  have hgvl := goodLower_of_left hTl
  -- rate functions up to `2`
  obtain ⟨κ₁, hκ₁, hgv₂⟩ := goodLower_v hd hr ha₀ ha₁ hb₀ hb₁ hdr.ge hH hsol (c₃ / 2)
    (by positivity)
  obtain ⟨κ₂, hκ₂, hgu₂⟩ := goodLower_u_eq hd hr ha₀ ha₁ hb₀ hb₁ hdr hH hsol (β / 2)
    (by positivity)
  set M := min (min κu κv) (min κl (min κ₁ κ₂)) with hM
  have hM0 : 0 < M := lt_min (lt_min hκu hκv) (lt_min hκl (lt_min hκ₁ hκ₂))
  have hMu : M ≤ κu := (min_le_left _ _).trans (min_le_left _ _)
  have hMv : M ≤ κv := (min_le_left _ _).trans (min_le_right _ _)
  have hMl : M ≤ κl := (min_le_right _ _).trans (min_le_left _ _)
  have hM1 : M ≤ κ₁ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hM2 : M ≤ κ₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hGu : GoodLower u M (-c) 2 :=
    goodLower_union ((goodLower_of_half hTu (-c)).mono hMu) (hgu₂.mono hM2) (by linarith)
  have hGv : GoodLower v M (-c) 2 :=
    goodLower_union (goodLower_union (hgvl.mono hMl) (hgv₀.mono hMv) (by linarith))
      (hgv₂.mono hM1) (by linarith)
  obtain ⟨T, hT⟩ := tendsto_coexist_of_good hd hr ha₀ ha₁ hb₀ hb₁ hu₀I hv₀I hsol hM0 hGu hGv
    cm (2 - ε) hcm (by linarith) η hη
  exact eventually_atTop.2 ⟨T, fun t ht x hx1 hx2 => hT t ht x hx1.le hx2.le⟩

/-- **Liu–Liu–Lam I, Theorem 1.4** (internal form, exactly the statement). -/
theorem thm1_4_internal {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b) (hb₁ : b < 1)
    (hdr : d * r = 1) (hH : LiuLiuLam.I.SatisfiesHInfty u₀ v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) :
    (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x,
        (2 + ε) * t < x → |u t x| + |v t x| ≤ η) ∧
    (∀ cm : ℝ, (∃ c₁ > -cm, ∀ c' ∈ LiuLiuLam.I.llwTildeSpeeds d r a b, c₁ ≤ c') →
      ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, cm * t < x → x < (2 - ε) * t →
        |u t x - (1 - a) / (1 - a * b)| + |v t x - (1 - b) / (1 - a * b)| ≤ η) ∧
    (∀ cm : ℝ, (∃ c' ∈ LiuLiuLam.I.llwTildeSpeeds d r a b, c' < -cm) →
      ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, x < cm * t → |u t x - 1| + |v t x| ≤ η) := by
  have hrd : Real.sqrt (r * d) = 1 := by rw [mul_comm, hdr, Real.sqrt_one]
  refine ⟨?_, coexist_zone_eq hd hr ha₀ ha₁ hb₀ hb₁ hdr hH hsol,
    left_zone hd hr ha₀ ha₁ hb₀ hb₁ hH hsol (cone_coexist_bounds hd hr ha₀ ha₁ hb₀ hb₁ hH hsol)⟩
  have h := extinction_ahead hd hr ha₀.le hb₀.le hH.2.1 hH.2.2.2.1 hsol
    (tsupport_subset_of_hInfty hH) hH.2.2.2.2.2.2 (by rw [hrd]; norm_num)
  simpa only [hrd, mul_one] using h

end LiuLiuLam.Internal.PartI

end
