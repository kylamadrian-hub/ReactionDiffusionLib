/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmCLeft
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.Thm12Partial

/-!
# Theorem 1.2 of part III: the zero set of the upper rate of `u₂`

Q. Liu, S. Liu, K.-Y. Lam III (arXiv:1910.04217v2), Theorem 1.2, back zone; the computation of
`ŝ_nlp` (II Lemma 3.7 type, cited through II Thm 7.1). One-dimensional part: a viscosity
sub-solution `ρ` on `(c₀′, ∞)` of `min{ρ − sρ′ + |ρ′|² + R, ρ} = 0`,
`R = 1 − a χ_{s ≤ c₁}`, `0 < a < 1 < c₁/2`, vanishes on `(c₀′, ŝ_nlp(c₁))`
(`le_zero_of_isSpeedSub_hatR`): on `(0, 2√(1 − a))` and on `(c₁, ∞)` by the envelope bound
`IsSpeedSub.le_sq_div_sub`; at `c₁` by the cone bound; on `(max(c₀′, 2λ), c₁)`,
`λ = c₁/2 − √a`, by comparison with the smoothed zero kink `max(0, λ(s − ŝ_nlp))`, an outflow
barrier (no condition at the left end point).
-/

public section

namespace LiuLiuLam.Internal.ThmB

open Set Filter Topology Real LiuLiuLam.Internal LiuLiuLam.III

/-- The coefficient `R = 1 − a χ_{s ≤ c₁}` of the `u₂`-rate. -/
@[expose] noncomputable def hatR (a c₁ : ℝ) (s : ℝ) : ℝ := if s ≤ c₁ then 1 - a else 1

theorem hatR_ge {a c₁ : ℝ} (ha : 0 ≤ a) (s : ℝ) : 1 - a ≤ hatR a c₁ s := by
  unfold hatR; split_ifs <;> linarith

theorem abs_hatR_le {a c₁ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (s : ℝ) : |hatR a c₁ s| ≤ 1 := by
  unfold hatR; split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem locBdd_hatR {a c₁ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (Ω : Set ℝ) : LocBdd (hatR a c₁) Ω :=
  fun _ _ => ⟨1, Eventually.of_forall (abs_hatR_le ha0 ha1)⟩

theorem liminf_hatR_lt {a c₁ s₀ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    1 - a ≤ liminf (hatR a c₁) (𝓝[≠] s₀) :=
  le_liminf_of_abs_le (Eventually.of_forall (abs_hatR_le ha0 ha1))
    (Eventually.of_forall (hatR_ge ha0))

theorem liminf_hatR_gt {a c₁ s₀ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hs : c₁ < s₀) :
    1 ≤ liminf (hatR a c₁) (𝓝[≠] s₀) :=
  le_liminf_of_abs_le (Eventually.of_forall (abs_hatR_le ha0 ha1))
    (nhdsWithin_le_nhds ((eventually_gt_nhds hs).mono fun s hs' => by
      simp [hatR, not_le.2 hs']))

theorem zeroKink_slope {μ sStar ε s : ℝ} (hμ : 0 ≤ μ) (hε : 0 < ε) :
    0 ≤ μ * (1 + (s - sStar) / Real.sqrt ((s - sStar) ^ 2 + ε ^ 2)) / 2 ∧
      μ * (1 + (s - sStar) / Real.sqrt ((s - sStar) ^ 2 + ε ^ 2)) / 2 ≤ μ := by
  have hS : 0 < Real.sqrt ((s - sStar) ^ 2 + ε ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h1 : |s - sStar| ≤ Real.sqrt ((s - sStar) ^ 2 + ε ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])
  have h2 : |(s - sStar) / Real.sqrt ((s - sStar) ^ 2 + ε ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos hS, div_le_one hS]; exact h1
  have h3 := abs_le.1 h2
  constructor
  · have : 0 ≤ 1 + (s - sStar) / Real.sqrt ((s - sStar) ^ 2 + ε ^ 2) := by linarith
    positivity
  · have : 1 + (s - sStar) / Real.sqrt ((s - sStar) ^ 2 + ε ^ 2) ≤ 2 := by linarith
    nlinarith

variable {ρ : ℝ → ℝ}

/-- **The upper rate of `u₂` vanishes behind `ŝ_nlp`.** -/
theorem le_zero_of_isSpeedSub_hatR {a c₁ c₀ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hc₁ : 2 < c₁)
    (hc₀ : 0 < c₀) (hsub : IsSpeedSub 1 (hatR a c₁) (Ioi c₀) ρ) :
    ∀ s, c₀ < s → s < sHatNlp a c₁ → ρ s ≤ 0 := by
  have hR := locBdd_hatR (c₁ := c₁) ha0.le ha1.le (Ioi c₀)
  have hsa : Real.sqrt a < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using ha1
  have hsa2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha0.le
  have hsa0 : 0 < Real.sqrt a := Real.sqrt_pos.2 ha0
  have hsb2 : Real.sqrt (1 - a) ^ 2 = 1 - a := Real.sq_sqrt (by linarith)
  have hsb0 : 0 < Real.sqrt (1 - a) := Real.sqrt_pos.2 (by linarith)
  have hŝ : sHatNlp a c₁ < c₁ := sHatNlp_lt ha0 ha1 hc₁
  -- the envelope bound: `ρ(s) > 0` forces `ρ(s) ≤ s²/4 − R_*`
  have henv : ∀ s, c₀ < s → 0 < ρ s → ∀ m, (∀ᶠ t in 𝓝[≠] s, m ≤ hatR a c₁ t) →
      ρ s ≤ s ^ 2 / 4 - m := fun s hs hpos m hm => by
    have := hsub.le_sq_div_sub one_pos isOpen_Ioi hR hs hpos hm
    simpa using this
  -- zero below `2√(1 − a)`
  have hlow : ∀ s, c₀ < s → s < 2 * Real.sqrt (1 - a) → ρ s ≤ 0 := by
    intro s hs hs2
    by_contra hpos
    push Not at hpos
    have h1 := henv s hs hpos (1 - a) (Eventually.of_forall (hatR_ge ha0.le))
    have h2 : s ^ 2 < 4 * (1 - a) := by
      have h0 : 0 < s := hc₀.trans hs
      nlinarith
    linarith
  intro s hs hsŝ
  by_cases hs2 : s < 2 * Real.sqrt (1 - a)
  · exact hlow s hs hs2
  push Not at hs2
  -- now the first branch of `ŝ_nlp`
  have hbr : c₁ ≤ 2 * (Real.sqrt a + Real.sqrt (1 - a)) := by
    by_contra hbr
    have : sHatNlp a c₁ = 2 * Real.sqrt (1 - a) := by simp [sHatNlp, hbr]
    linarith
  set lam := c₁ / 2 - Real.sqrt a with hlam
  have hlam0 : 0 < lam := by rw [hlam]; linarith
  have hlamb : lam ≤ Real.sqrt (1 - a) := by rw [hlam]; linarith
  have hlam2 : 1 * lam ^ 2 ≤ 1 - a := by
    have := pow_le_pow_left₀ hlam0.le hlamb 2; linarith
  have hŝv : sHatNlp a c₁ = 1 * lam + (1 - a) / lam := by
    simp only [sHatNlp, ite_eq_left hbr, hlam]; ring
  set ŝ := sHatNlp a c₁ with hŝdef
  have hs2l : 2 * lam < s := by
    rcases lt_or_eq_of_le (show 2 * lam ≤ s by nlinarith) with h | h
    · exact h
    · exfalso
      have hl : lam = Real.sqrt (1 - a) := by nlinarith
      have : ŝ = 2 * lam := by rw [hŝv, hl]; field_simp; nlinarith
      linarith
  -- the value at `c₁`
  have hc₀c₁ : c₀ < c₁ := hs.trans (hsŝ.trans hŝ)
  have hright : ∀ t, c₁ < t → ρ t ≤ t ^ 2 / 4 - 1 := by
    intro t ht
    by_cases hpos : 0 < ρ t
    · exact henv t (hc₀c₁.trans ht) hpos 1 (nhdsWithin_le_nhds
        ((eventually_gt_nhds ht).mono fun t' ht' => by simp [hatR, not_le.2 ht']))
    · push Not at hpos
      have : 1 ≤ t ^ 2 / 4 := by nlinarith
      linarith
  have hc₁v : ρ c₁ ≤ c₁ ^ 2 / 4 - 1 := by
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
  -- the line through `(c₁, c₁²/4 − 1)`
  have hline : ∀ t, lam * (t - ŝ) = clairautLine 1 (1 - a) lam t := by
    intro t; unfold clairautLine; rw [hŝv]; field_simp; ring
  have hlinec₁ : lam * (c₁ - ŝ) = c₁ ^ 2 / 4 - 1 := by
    rw [hline]; unfold clairautLine; rw [hlam]; nlinarith
  -- comparison on `(a', c₁)` for every `ε`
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

end LiuLiuLam.Internal.ThmB

end
