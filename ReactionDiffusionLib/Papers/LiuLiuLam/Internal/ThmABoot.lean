/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmASuperCalR
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmAKPPRate
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmCInternal2

/-!
# Proposition 3.16 of part III: the bootstrap (case `a₂₃ < 1 − a₂₁`)

Internal lemma for Q. Liu, S. Liu, K.-Y. Lam III (arXiv:1910.04217v2), Proposition 3.16 and
conjunct (A) of Theorem A in the case `a₂₃ < 1 − a₂₁`.

The family of the paper (`ρ^μ_nlp`, `a₃₁ ↦ μa₃₁`) is replaced by the left parts through
`(c₂, W)`, `W = w_{3,*}(1, c₂)`, of slope `m = muOf d₃ (r₃(1 − a₃₂)) c₂ W` and zero point `z`.
If `W` is below `ρ_nlp(c₂) = midE(c₂)` and `z` is above a wave speed `c_W`, then
`c̄₃ ≤ z` (Proposition 3.14), so `w_{3,*}(1, ·)` is a super-solution with `𝓡` on `(z, ∞)`
(`u3_isSpeedSuper_calR`), and the lower barrier `ρ_nlp − ρ_nlp(z)` of Theorem C
(`isSlopedLowerBarrier_rhoE`) lies below it there; at `c₂` this gives
`W ≥ ρ_nlp(c₂) − ρ_nlp(z) > m(c₂ − z) = W` (`boot_contra`), a contradiction. No continuity in
`μ` and no closedness of `𝓔` are needed.

* `IsSlopedLowerBarrier.sub_const`, `P0_pos`, `rightPart_sub_ge`, `rightPart_nonneg_at`;
* `boot_contra`: the contradiction;
* `exists_upper_lt_of_rightPart_gen`, `first_gen`: Proposition 3.14 and conjunct (A) of
  Theorem A for every `ρ` solving (1.9), with Lemma 3.12 as a hypothesis (any `a₂₃`);
* `first_weak`, `thmA_weak`: conjunct (A) and the whole conclusion of Theorem A in the case
  `a₂₃ < 1 − a₂₁` (Lemma 3.12 from `h312_of_left` and `hleft_weak`).
-/

public section

namespace LiuLiuLam.Internal.ThmAMu

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Spreading
  ReactionDiffusionLib.Competition LiuLiuLam.III LiuLiuLam.Internal LiuLiuLam.Internal.Rate
  LiuLiuLam.Internal.ThmB LiuLiuLam.Internal.ThmAC LiuLiuLam.Internal.ThmAA2
open scoped ENNReal

variable {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ c₁ c₂ : ℝ} {lam : ℝ≥0∞}
  {u₀ : Fin 3 → ℝ → ℝ} {u : Fin 3 → ℝ → ℝ → ℝ}

/-- A lower barrier minus a nonnegative constant is a lower barrier. -/
theorem IsSlopedLowerBarrier.sub_const {d : ℝ} {R : ℝ → ℝ} {Ω : Set ℝ} {P : ℝ → ℝ} {m κ : ℝ}
    (h : IsSlopedLowerBarrier d R Ω P m) (hκ : 0 ≤ κ) :
    IsSlopedLowerBarrier d R Ω (fun s => P s - κ) m := by
  refine ⟨h.1.sub continuousOn_const, fun s₀ hs₀ hpos => ?_⟩
  have hP : 0 < P s₀ := by simp only at hpos; linarith
  obtain ⟨φ, hφ, hφ0, hφle, hm, hineq⟩ := h.2 s₀ hs₀ hP
  have hd : deriv (fun s => φ s - κ) s₀ = deriv φ s₀ := deriv_sub_const κ
  refine ⟨fun s => φ s - κ, hφ.sub contDiff_const, by simp only [hφ0], ?_, by rw [hd]; exact hm,
    ?_⟩
  · filter_upwards [hφle] with s hs
    linarith
  · rw [hd]
    simp only
    linarith

/-- `P₀(c) > 0` beyond `σ₃`. -/
theorem P0_pos (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (hlam : 0 < lam) {c : ℝ}
    (hσ : sigma3 d₃ r₃ lam < c) : 0 < P0 d₃ r₃ lam c := by
  have h2 : 2 * Real.sqrt (d₃ * r₃) < c := (two_sqrt_le_sigma3 hd₃ hr₃ hlam).trans_lt hσ
  have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ d₃ * r₃)
  have hs0 := Real.sqrt_nonneg (d₃ * r₃)
  have henv : 0 < envelope d₃ r₃ c := by
    unfold envelope
    have : 4 * (d₃ * r₃) < c ^ 2 := by nlinarith
    rw [sub_pos, lt_div_iff₀ (by positivity)]
    linarith
  unfold P0
  split_ifs with htop
  · exact henv
  · have hL : 0 < lam.toReal := ENNReal.toReal_pos hlam.ne' htop
    unfold rightPart
    split_ifs with h
    · exact henv
    · push Not at h
      unfold clairautLine
      unfold sigma3 at hσ
      split_ifs at hσ with hlt
      · have e : (d₃ * lam.toReal + r₃ / lam.toReal) * lam.toReal =
            d₃ * lam.toReal ^ 2 + r₃ := by field_simp
        have := mul_lt_mul_of_pos_right hσ hL
        rw [e] at this
        linarith
      · push Not at hlt
        have hle : Real.sqrt (r₃ / d₃) ≤ lam.toReal := (ENNReal.ofReal_le_iff_le_toReal htop).1 hlt
        have hr : r₃ ≤ d₃ * lam.toReal ^ 2 := by
          have h1 := Real.sq_sqrt (div_nonneg hr₃.le hd₃.le)
          have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
          rw [h1, div_le_iff₀ hd₃] at h3
          linarith
        have := mul_lt_mul_of_pos_left h hL
        nlinarith

/-- Increase of a left part between `z` and `c`. -/
theorem rightPart_sub_ge {d R l c z : ℝ} (hd : 0 < d) (hl2 : 2 * d * l ≤ c) (hz : z ≤ c) :
    min (z / (2 * d)) l * (c - z) ≤ rightPart d R l c - rightPart d R l z := by
  rw [rightPart_eq_of_le hl2]
  have hcz : 0 ≤ c - z := by linarith
  unfold rightPart
  split_ifs with h
  · have h1 := mul_le_mul_of_nonneg_right (min_le_left (z / (2 * d)) l) hcz
    set p := z / (2 * d) with hp
    have hpz : z = 2 * d * p := by rw [hp]; field_simp
    have hpl : p ≤ l := by rw [hp, div_le_iff₀ (by positivity)]; linarith
    have e : envelope d R z = d * p ^ 2 - R := by
      unfold envelope; rw [hpz]; field_simp; ring
    rw [e]
    unfold clairautLine
    have h4 : 0 ≤ (l - p) * (c - d * (l + p)) :=
      mul_nonneg (by linarith) (by nlinarith)
    have e2 : p * (c - z) = p * c - 2 * d * p ^ 2 := by rw [hpz]; ring
    nlinarith
  · have h1 := mul_le_mul_of_nonneg_right (min_le_right (z / (2 * d)) l) hcz
    unfold clairautLine
    have e : l * c - d * l ^ 2 - R - (l * z - d * l ^ 2 - R) = l * (c - z) := by ring
    linarith

/-- A left part of larger slope is nonnegative at the zero point `z = dm + R/m` of a smaller
slope `m`, when `z² > 4dR`. -/
theorem rightPart_nonneg_at {d R m μ z : ℝ} (hd : 0 < d) (hm : 0 < m) (hmμ : m < μ)
    (hz : z = d * m + R / m) (hz2 : 4 * d * R < z ^ 2) : 0 ≤ rightPart d R μ z := by
  unfold rightPart
  split_ifs with h
  · unfold envelope
    rw [sub_nonneg, le_div_iff₀ (by positivity)]
    linarith
  · push Not at h
    have hRm : R / m = z - d * m := by rw [hz]; ring
    have h1 : d * μ ≤ R / m := by rw [hRm]; nlinarith
    have e : clairautLine d R μ z = (μ - m) * (R / m - d * μ) := by
      unfold clairautLine
      rw [hz]
      field_simp
      ring
    rw [e]
    exact mul_nonneg (by linarith) (by linarith)

/-- **The contradiction of the bootstrap.** -/
theorem boot_contra (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃)
    (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃) (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (ha₂₁₁ : a₂₁ < 1) (ha₁₂₁ : 1 < a₁₂) (ha₃ : a₃₁ + a₃₂ < 1)
    (ha₃₁₂ : a₃₁ * a₁₂ ≤ a₃₂) (hc₂ : 0 < c₂) (hlam : 0 < lam)
    (hsol : IsSolution 1 d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u) {z m : ℝ} (hz0 : 0 < z) (hzc : z < c₂)
    (hup : ∀ c > z, ∃ c' ∈ upperSpeedSet (u 2), c' < c) (hm : 0 < m)
    (hz : z = d₃ * m + r₃ * (1 - a₃₂) / m) (hz2 : 4 * d₃ * (r₃ * (1 - a₃₂)) < z ^ 2)
    (hmz : m < z / (2 * d₃)) (hmμ : m < muE d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam)
    (hW : lowerRate (u 2) c₂ = m * (c₂ - z)) : False := by
  obtain ⟨hmem, hpos⟩ := u3_basic one_pos hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hsol hH
  have h1 : ∀ t, 0 < t → ∀ x, u 2 t x ≤ 1 := fun t ht x => (hmem 2 t ht.le x).2
  have hfin := rateFin_of_linear (D := d₃) (K := r₃ * (a₃₁ + a₃₂ + 1)) hd₃ (by positivity)
    (lvn_hasC21 hsol 2) (hsol 2).1 hpos h1 (u3_linear hr₃ ha₃₁ ha₃₂ hmem hsol) (Ioi 0)
  have hσ := hH.1.2
  have hc := hH.1.1
  have ha : a₃₁ ≤ a₃₂ := by
    have := mul_le_mul_of_nonneg_left ha₁₂₁.le ha₃₁.le
    linarith
  have hcfg : midE d₃ r₃ a₃₁ c₁ lam c₂ ≤ envelope d₃ (r₃ * (1 - a₃₂)) c₂ := by
    refine (rightPart_le_envelope hd₃).trans ?_
    unfold envelope; nlinarith
  obtain ⟨-, h2μ, hμ0⟩ := muE_facts hd₃ hr₃ ha₃₁ ha₃ ha₃₂ hc₂ hc hlam hσ hcfg
  obtain ⟨mB, hmB, hB⟩ := isSlopedLowerBarrier_rhoE hd₃ hr₃ ha₃₁ ha₃₂ ha₃ hc₂ hc hlam hσ hcfg ha
  set μ₁ := muE d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam with hμ₁
  set B := rhoE d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam with hBdef
  set R₂ := r₃ * (1 - a₃₂) with hR₂
  have hBle : ∀ s, s ≤ c₂ → B s = max 0 (rightPart d₃ R₂ μ₁ s) := by
    intro s hs
    simp only [hBdef, rhoE, hs, ite_true]
    rfl
  have hrpz := rightPart_nonneg_at hd₃ hm hmμ hz hz2
  have hdiff := rightPart_sub_ge (R := R₂) hd₃ h2μ hzc.le
  have hlt : m * (c₂ - z) < min (z / (2 * d₃)) μ₁ * (c₂ - z) :=
    mul_lt_mul_of_pos_right (lt_min hmz hmμ) (sub_pos.2 hzc)
  have hBz : B z = rightPart d₃ R₂ μ₁ z := by rw [hBle z hzc.le, max_eq_right hrpz]
  have hBc : rightPart d₃ R₂ μ₁ c₂ ≤ B c₂ := by rw [hBle c₂ le_rfl]; exact le_max_right _ _
  set κ := B z with hκ
  have hκ0 : 0 ≤ κ := le_of_le_of_eq hrpz hBz.symm
  -- the comparison on `(z, ∞)`
  have hP := IsSlopedLowerBarrier.sub_const (hB.mono (Ioi_subset_Ioi hz0.le)) hκ0
  have hsup := u3_isSpeedSuper_calR hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ ha₂₁₁ ha₁₂₁ ha₃₁₂
    hc₂ hlam hsol hH hup
  have hBcont : ContinuousAt B z := (hB.1 z hz0).continuousAt (Ioi_mem_nhds hz0)
  have key := le_of_isSlopedLowerBarrier_of_isSpeedSuper_Ioi hd₃ hmB hP hsup hz0.le
    (fun ε hε => by
      have hev : ∀ᶠ s in 𝓝 z, B s - κ < ε := by
        have hc' : ContinuousAt (fun s => B s - κ) z := hBcont.sub continuousAt_const
        have h0 : B z - κ = 0 := sub_self _
        exact hc'.eventually (eventually_lt_nhds (by simp only [h0]; exact hε))
      filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with s hs hs'
      have := lowerRate_nonneg hpos h1 hfin (hz0.trans hs')
      linarith)
    (fun ε hε => by
      filter_upwards [eventually_gt_atTop (max c₁ 0)] with s hs
      have hs0 : 0 < s := lt_of_le_of_lt (le_max_right _ _) hs
      have hsc : c₁ < s := lt_of_le_of_lt (le_max_left _ _) hs
      have hBs : B s = P0 d₃ r₃ lam s := by
        simp only [hBdef, rhoE, not_le.2 (hc.trans hsc), not_le.2 hsc, ite_false]
      have := P0_le_lowerRate one_pos hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hlam hsol hH hs0
      have : 0 ≤ ε * s := by positivity
      linarith)
    c₂ hzc
  rw [hW] at key
  linarith

/-- The zero point of a slow left part above a wave speed. -/
theorem boot_zero_facts {d R m z cW : ℝ} (hd : 0 < d) (hR : 0 < R) (hm : 0 < m)
    (hz : z = zeroPt d R m) (hcW0 : 0 < cW) (hcWsq : 4 * d * R ≤ cW ^ 2) (hzc : cW < z) :
    4 * d * R < z ^ 2 ∧ z = d * m + R / m ∧ m < z / (2 * d) := by
  have hz2 : 4 * d * R < z ^ 2 := by nlinarith
  have hdm : d * m ^ 2 ≤ R := by
    by_contra hcon
    have e : z = 2 * Real.sqrt (d * R) := by simp only [hz, zeroPt, hcon, ite_false]
    have := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ d * R)
    have : z ^ 2 = 4 * d * R := by rw [e]; nlinarith
    linarith
  have hzeq : z = d * m + R / m := by simp only [hz, zeroPt, hdm, ite_true]
  refine ⟨hz2, hzeq, ?_⟩
  by_contra hcon
  push Not at hcon
  rw [div_le_iff₀ (by positivity)] at hcon
  have hRm : R / m * m = R := div_mul_cancel₀ _ hm.ne'
  have h0 : R / m ≤ d * m := by rw [hzeq] at hcon; nlinarith
  have h1 : R ≤ d * m ^ 2 := by
    have := mul_le_mul_of_nonneg_right h0 hm.le
    nlinarith
  have h3 : R / m = d * m := by
    rw [div_eq_iff hm.ne']; nlinarith
  have : z ^ 2 = 4 * d * R := by rw [hzeq, h3]; nlinarith
  linarith

/-- **Proposition 3.14 for an explicit left part**, with Lemma 3.12 as the hypothesis `h312`
(any `a₂₃`). -/
theorem exists_upper_lt_of_rightPart_gen (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁)
    (hr₃ : 0 < r₃) (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃) (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃)
    (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂) (ha₃ : a₃₁ + a₃₂ < 1) (ha₂₁₁ : a₂₁ < 1) (hlam : 0 < lam)
    (hc₂0 : 0 < c₂) (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u) {cW : ℝ}
    (hcW : cW ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂)
    (h312 : ∀ b, (∃ c' ∈ upperSpeedSet (u 2), c' < b) → b < c₂ → ∀ μ, 0 < μ →
      μ < lowerRate (u 2) b → ∀ c, cW < c → c < b →
        lamM d₃ (r₃ * (1 - a₃₂ * (1 - a₂₁))) c * (b - c) < μ →
        ∀ c₄ > c, ∃ c' ∈ upperSpeedSet (u 2), c' < c₄)
    {m : ℝ} (hm : 0 < m) (hE : rightPart d₃ (r₃ * (1 - a₃₂)) m c₂ ≤ lowerRate (u 2) c₂) :
    ∀ c > max cW (zeroPt d₃ (r₃ * (1 - a₃₂)) m), ∃ c' ∈ upperSpeedSet (u 2), c' < c := by
  intro c hc
  set z := zeroPt d₃ (r₃ * (1 - a₃₂)) m with hz
  have hR₂ : 0 < r₃ * (1 - a₃₂) := mul_pos hr₃ (by linarith)
  rcases le_or_gt c c₂ with hcc₂ | hcc₂
  · set b₁ := (max cW z + c) / 2 with hb₁
    have hmx1 := le_max_left cW z
    have hmx2 := le_max_right cW z
    have hcWb : cW < b₁ := by rw [hb₁]; linarith
    have hb₁c : b₁ < c := by rw [hb₁]; linarith
    have key := exists_upper_lt_of_mem_E hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ ha₃
      ha₂₁₁ hlam hsol hH hcW hcWb (hb₁c.trans_le hcc₂)
      (f := rightPart d₃ (r₃ * (1 - a₃₂)) m) (contDiff_rightPart hd₃)
      (fun s _ => by
        rw [(hasDerivAt_rightPart hd₃ s).deriv]; exact (rightPart_residual hd₃ s).le)
      (fun s hs => rightPart_pos_of_gt hd₃ hR₂ hm (by rw [← hz]; linarith [hs.1]))
      hE h312
    exact key c hb₁c
  · exact ⟨c₂, mem_upperSpeedSet_of_sigma3_lt hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂
      hlam hsol hH hc₂0 hH.1.2, hcc₂⟩

/-- **Conjunct (A) of Theorem A from Lemma 3.12** (`h312`, for every wave speed `c_W`;
`d₁ = 1`, `a₃₁a₁₂ ≤ a₃₂`). -/
theorem first_gen (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃)
    (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃) (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (hdr₃ : d₃ * r₃ < 1) (ha₂₁₁ : a₂₁ < 1) (ha₁₂₁ : 1 < a₁₂)
    (ha₃ : a₃₁ + a₃₂ < 1) (ha₃₁₂ : a₃₁ * a₁₂ ≤ a₃₂) (hc₂ : 0 < c₂) (hlam : 0 < lam)
    (h312 : ∀ cW ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂, ∀ b, (∃ c' ∈ upperSpeedSet (u 2), c' < b) →
      b < c₂ → ∀ μ, 0 < μ → μ < lowerRate (u 2) b → ∀ c, cW < c → c < b →
        lamM d₃ (r₃ * (1 - a₃₂ * (1 - a₂₁))) c * (b - c) < μ →
        ∀ c₄ > c, ∃ c' ∈ upperSpeedSet (u 2), c' < c₄)
    (hsol : IsSolution 1 d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u) :
    ∀ ρ : ℝ → ℝ, IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ →
      ∀ c > sSup {s | 0 ≤ s ∧ ρ s = 0}, (∃ c' ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂, c' < c) →
        ∃ c' ∈ upperSpeedSet (u 2), c' < c := by
  rintro ρ hρ c hcρ ⟨cW, hcW, hcWc⟩
  have hσ := hH.1.2
  have hc := hH.1.1
  have ha : a₃₁ ≤ a₃₂ := by
    have := mul_le_mul_of_nonneg_left ha₁₂₁.le ha₃₁.le
    linarith
  set R₂ := r₃ * (1 - a₃₂) with hR₂
  have hR₂0 : 0 < R₂ := mul_pos hr₃ (by linarith)
  have hcfg : midE d₃ r₃ a₃₁ c₁ lam c₂ ≤ envelope d₃ R₂ c₂ := by
    refine (rightPart_le_envelope hd₃).trans ?_
    unfold envelope; nlinarith
  have hS := (thmC_internal hd₃ hr₃ ha₃₁ ha₃₂ hdr₃ ha₃ hc₂ hc hlam hσ).2 ρ hρ
  have hz₁ := zeroPt_le_sNlpFormula hd₃ hr₃ ha₃₁ ha₃₂ ha₃ hc₂ hc hlam hσ hcfg ha
  obtain ⟨hline, h2μ, hμ0⟩ := muE_facts hd₃ hr₃ ha₃₁ ha₃ ha₃₂ hc₂ hc hlam hσ hcfg
  set μ₁ := muE d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam with hμ₁
  have hV₁ : rightPart d₃ R₂ μ₁ c₂ = midE d₃ r₃ a₃₁ c₁ lam c₂ := by
    rw [rightPart_eq_of_le h2μ, hline]
  set W := lowerRate (u 2) c₂ with hWdef
  by_cases hWV : midE d₃ r₃ a₃₁ c₁ lam c₂ ≤ W
  · exact exists_upper_lt_of_rightPart_gen one_pos hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂
      ha₃ ha₂₁₁ hlam hc₂ hsol hH hcW (h312 cW hcW) hμ0 (by rw [hV₁]; exact hWV) c
      (max_lt hcWc (lt_of_le_of_lt (hz₁.trans hS.ge) hcρ))
  push Not at hWV
  have hW0 : 0 < W := (P0_pos hd₃ hr₃ hlam hσ).trans_le
    (P0_le_lowerRate one_pos hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hlam hsol hH hc₂)
  have hWenv : W ≤ envelope d₃ R₂ c₂ := hWV.le.trans hcfg
  obtain ⟨hclW, hleW⟩ := muOf_spec hd₃ hWenv
  set m := muOf d₃ R₂ c₂ W with hm
  have hD : 0 ≤ c₂ ^ 2 - 4 * d₃ * (midE d₃ r₃ a₃₁ c₁ lam c₂ + R₂) := by
    unfold envelope at hcfg
    have : midE d₃ r₃ a₃₁ c₁ lam c₂ + R₂ ≤ c₂ ^ 2 / (4 * d₃) := by linarith
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hm0 : 0 < m := by
    rw [hm, muOf]
    have h0 : 0 < d₃ * (W + R₂) := by positivity
    have hlt : Real.sqrt (c₂ ^ 2 - 4 * d₃ * (W + R₂)) < c₂ :=
      (Real.sqrt_lt' hc₂).2 (by linarith)
    exact div_pos (by linarith) (by positivity)
  have hmμ : m < μ₁ := by
    have e : μ₁ = muOf d₃ R₂ c₂ (midE d₃ r₃ a₃₁ c₁ lam c₂) := rfl
    rw [e, hm, muOf, muOf]
    have : Real.sqrt (c₂ ^ 2 - 4 * d₃ * (midE d₃ r₃ a₃₁ c₁ lam c₂ + R₂)) <
        Real.sqrt (c₂ ^ 2 - 4 * d₃ * (W + R₂)) :=
      Real.sqrt_lt_sqrt hD (by have := mul_lt_mul_of_pos_left hWV hd₃; linarith)
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  have hEW : rightPart d₃ R₂ m c₂ ≤ W := by rw [rightPart_eq_of_le hleW, hclW]
  have hup0 := exists_upper_lt_of_rightPart_gen one_pos hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁
    ha₃₂ ha₃ ha₂₁₁ hlam hc₂ hsol hH hcW (h312 cW hcW) hm0 hEW
  set z := zeroPt d₃ R₂ m with hzdef
  by_cases hz : z ≤ cW
  · exact hup0 c (lt_of_le_of_lt (max_le le_rfl hz) hcWc)
  push Not at hz
  exfalso
  have ha₁ : a₃₂ * (1 - a₂₁) < 1 := by
    have : a₃₂ * (1 - a₂₁) ≤ a₃₂ := mul_le_of_le_one_right ha₃₂.le (by linarith)
    linarith
  obtain ⟨hcW0, hcWsq⟩ := llwSpeeds3_sq_ge hd₃ hr₃ ha₂₁₁ ha₂₃ ha₃₂ ha₁ hcW
  have hR : R₂ ≤ r₃ * (1 - a₃₂ * (1 - a₂₁)) := by
    have h1 : a₃₂ * (1 - a₂₁) ≤ a₃₂ := mul_le_of_le_one_right ha₃₂.le (by linarith)
    have := mul_le_mul_of_nonneg_left h1 hr₃.le
    rw [hR₂]
    linarith
  have hR' : 4 * d₃ * R₂ ≤ cW ^ 2 := by
    have := mul_le_mul_of_nonneg_left hR (by positivity : (0 : ℝ) ≤ 4 * d₃)
    linarith
  obtain ⟨hz2, hzeq, hmz⟩ := boot_zero_facts hd₃ hR₂0 hm0 hzdef hcW0 hR' hz
  have hWz : W = m * (c₂ - z) := by
    rw [← hclW, clairautLine_eq_mul _ _ _ _ hm0.ne', ← hzeq]
  have hzc : z < c₂ := by
    by_contra hcon
    push Not at hcon
    have : m * (c₂ - z) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm0.le (by linarith)
    linarith
  exact boot_contra hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ ha₂₁₁ ha₁₂₁ ha₃ ha₃₁₂ hc₂ hlam hsol
    hH (hcW0.trans hz) hzc (fun c' hc' => hup0 c' (max_lt (hz.trans hc') hc')) hm0 hzeq hz2 hmz
    hmμ hWz

/-- **Conjunct (A) of Theorem A, case `a₂₃ < 1 − a₂₁`** (`d₁ = 1`, `a₃₁a₁₂ ≤ a₃₂`). -/
theorem first_weak (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃)
    (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃) (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (hdr₃ : d₃ * r₃ < 1) (ha₂₁₁ : a₂₁ < 1) (ha₁₂₁ : 1 < a₁₂)
    (ha₃ : a₃₁ + a₃₂ < 1) (ha₃₁₂ : a₃₁ * a₁₂ ≤ a₃₂) (hc₂ : 0 < c₂) (hlam : 0 < lam)
    (hb₂₃ : a₂₃ < 1 - a₂₁) (hsol : IsSolution 1 d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u) :
    ∀ ρ : ℝ → ℝ, IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ →
      ∀ c > sSup {s | 0 ≤ s ∧ ρ s = 0}, (∃ c' ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂, c' < c) →
        ∃ c' ∈ upperSpeedSet (u 2), c' < c :=
  first_gen hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hdr₃ ha₂₁₁ ha₁₂₁ ha₃ ha₃₁₂ hc₂ hlam
    (fun cW hcW => h312_of_left one_pos hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ ha₃ hb₂₃ hsol hH
      hcW (hleft_weak one_pos hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ ha₃ hb₂₃ hlam hsol hH cW
        hcW)) hsol hH

/-- **Theorem A in the case `a₂₃ < 1 − a₂₁`**: the whole conclusion. -/
theorem thmA_weak {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℝ} {c₁ c₂ : ℝ}
    {lam : ℝ≥0∞} {u₀ : Fin 3 → ℝ → ℝ} {u : Fin 3 → ℝ → ℝ → ℝ}
    (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃) (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃)
    (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂)
    (hdr₃ : d₃ * r₃ < 1) (ha₂₁₁ : a₂₁ < 1) (ha₁₂₁ : 1 < a₁₂)
    (ha₃ : a₃₁ + a₃₂ < 1) (hd₁₁ : d₁ = 1) (ha₃₁₂ : a₃₁ * a₁₂ ≤ a₃₂) (hc₂ : 0 < c₂)
    (hlam : 0 < lam) (hb₂₃ : a₂₃ < 1 - a₂₁)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u) :
    ((∀ c < 2 * Real.sqrt (d₃ * r₃ * (1 - a₃₁ - a₃₂)), ∃ c' ∈ lowerSpeedSet (u 2), c < c') ∧
      (∀ c ∈ lowerSpeedSet (u 2), ∀ c' ∈ upperSpeedSet (u 2), c ≤ c') ∧
      (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (c₁ + ε) * t < x →
        |u 0 t x| + |u 1 t x| + |u 2 t x| ≤ η) ∧
      (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (c₂ + ε) * t < x →
        x < (c₁ - ε) * t → |u 0 t x - 1| + |u 1 t x| + |u 2 t x| ≤ η) ∧
      (∀ c₀ : ℝ, (∃ c' ∈ upperSpeedSet (u 2), c' < c₀) → ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ),
        ∀ᶠ t in atTop, ∀ x, c₀ * t < x → x < (c₂ - ε) * t →
          |u 0 t x| + |u 1 t x - 1| + |u 2 t x| ≤ η) ∧
      (∀ c₀ : ℝ, (∃ c' ∈ lowerSpeedSet (u 2), c₀ < c') →
        ∃ δ > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 0 ≤ x → x < c₀ * t → δ ≤ u 2 t x)) ∧
    ∀ ρ : ℝ → ℝ, IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ →
      (∀ c > sSup {s | 0 ≤ s ∧ ρ s = 0}, (∃ c' ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂, c' < c) →
        ∃ c' ∈ upperSpeedSet (u 2), c' < c) ∧
      (sSup {s | 0 ≤ s ∧ ρ s = 0} < c₂ ∧ ∃ c' ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂, c' < c₂) ∧
      ((∀ c > sSup {s | 0 ≤ s ∧ ρ s = 0}, ∃ c' ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂, c' < c) →
        IsLUB (lowerSpeedSet (u 2)) (sSup {s | 0 ≤ s ∧ ρ s = 0}) ∧
          IsGLB (upperSpeedSet (u 2)) (sSup {s | 0 ≤ s ∧ ρ s = 0})) := by
  subst hd₁₁
  exact thmA_of_first hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hdr₃ ha₂₁₁ ha₃ hc₂ hlam hsol
    hH (first_weak hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hdr₃ ha₂₁₁ ha₁₂₁ ha₃ ha₃₁₂ hc₂ hlam
      hb₂₃ hsol hH)

end LiuLiuLam.Internal.ThmAMu

end
