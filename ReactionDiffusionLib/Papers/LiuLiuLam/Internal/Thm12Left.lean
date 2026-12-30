/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.Thm12Mid
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.Thm12Pair
public import ReactionDiffusionLib.Papers.GirardinLam.Internal.SecondLimit
public import ReactionDiffusionLib.Papers.GirardinLam.Internal.FSpeedFacts
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.HatLlwSpeeds
import ReactionDiffusionLib.Competition.Internal.Wave.NonnegWave

/-!
# Theorem 1.2 of part III: the whole middle zone, and the theorem

Q. Liu, S. Liu, K.-Y. Lam III (arXiv:1910.04217v2), Theorem 1.2, second line of (1.8):
`(u₁, u₂) → (1, 0)` on `(ŝ_nlp + ε)t < x < (c₁ − ε)t` (`thm1_2_mid`). Route: the proof of
Girardin–Lam Proposition 1.5 in `GirardinLam.Internal.secondLimit` (a route deviation from the
paper), transposed to the pair `(u₂, u₁)` with the forcing
`u₃`: a slow-tail wave of the `F_δ` system at a speed `c ∈ (ĉ_LLW, ŝ_nlp + ε)` with
`f(c) < c₁` (from `hlin`), a super-pair on a moving left half-line (`sol_le_deltaWave`; the
forcing is absorbed by the `δ`-slack where the lower component is positive, which lies beyond
`c̄₃`), the KPP barrier for `u₂` with every rate, and the right part `thm1_2_mid_right`.
`thm1_2_internal`: Theorem 1.2 with exactly the type of the statement.
-/

public section

namespace LiuLiuLam.Internal.ThmB

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  ReactionDiffusionLib.Comparison ReactionDiffusionLib.Spreading LiuLiuLam.III
  GirardinLam.Internal
open scoped ENNReal

/-- `λ₋(ŝ_nlp) = c₁/2 − √a` in the first branch of (1.6), and `f(c) < c₁` for `c > ŝ_nlp`. -/
theorem fSpeed_lt_of_sHat {a c₁ c : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (hc1 : 2 < c₁)
    (hc : sHatNlp a c₁ < c) : GirardinLam.fSpeed a c < c₁ := by
  have hsa : Real.sqrt a < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using ha₁
  have hsa2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha₀.le
  have hsa0 : 0 < Real.sqrt a := Real.sqrt_pos.2 ha₀
  have hsb2 : Real.sqrt (1 - a) ^ 2 = 1 - a := Real.sq_sqrt (by linarith)
  have hsb0 : 0 < Real.sqrt (1 - a) := Real.sqrt_pos.2 (by linarith)
  have hŝ2 : 2 * Real.sqrt (1 - a) ≤ sHatNlp a c₁ := by
    unfold sHatNlp
    split_ifs with h
    · set y := c₁ / 2 - Real.sqrt a with hy
      have hy0 : 0 < y := by rw [hy]; linarith
      rw [← sub_nonneg]
      have : y + (1 - a) / y - 2 * Real.sqrt (1 - a) = (y - Real.sqrt (1 - a)) ^ 2 / y := by
        field_simp; linear_combination (-1 : ℝ) * hsb2
      rw [this]; positivity
    · exact le_rfl
  have hc2 : 2 * Real.sqrt (1 - a) < c := lt_of_le_of_lt hŝ2 hc
  have hanti := GirardinLam.Internal.fSpeed_strictAntiOn ha₁
  by_cases hbr : c₁ ≤ 2 * (Real.sqrt a + Real.sqrt (1 - a))
  · -- `f(ŝ) = c₁`
    set lam := c₁ / 2 - Real.sqrt a with hlam
    have hlam0 : 0 < lam := by rw [hlam]; linarith
    have hlamb : lam ≤ Real.sqrt (1 - a) := by rw [hlam]; linarith
    have hŝv : sHatNlp a c₁ = lam + (1 - a) / lam := by simp [sHatNlp, hbr, hlam]
    have hfŝ : GirardinLam.fSpeed a (sHatNlp a c₁) = c₁ := by
      rw [hŝv]
      unfold GirardinLam.fSpeed
      have e : (lam + (1 - a) / lam) ^ 2 - 4 * (1 - a) = ((1 - a) / lam - lam) ^ 2 := by
        field_simp; ring
      have h2 : 0 ≤ (1 - a) / lam - lam := by
        rw [sub_nonneg, le_div_iff₀ hlam0]
        nlinarith
      rw [e, Real.sqrt_sq h2, hlam]
      ring
    have := hanti (Set.mem_Ici.2 hŝ2) (Set.mem_Ici.2 hc2.le) hc
    linarith
  · push Not at hbr
    have hfc := GirardinLam.Internal.fSpeed_critical ha₁.le
    have := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hc2.le) hc2
    linarith

variable {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℝ} {lam : ℝ≥0∞} {u₀ : Fin 3 → ℝ → ℝ}
  {u : Fin 3 → ℝ → ℝ → ℝ}

/-- **KPP barrier for `u₂` with any rate.** -/
theorem u2_le_exp_rate (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (hH : SatisfiesH lam u₀)
    (hmem : ∀ i, ∀ t, 0 ≤ t → ∀ x, 0 ≤ u i t x ∧ u i t x ≤ 1)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u) :
    ∃ x₀ : ℝ, ∀ Λ > (0 : ℝ), ∀ t, 0 ≤ t → ∀ x,
      u 1 t x ≤ exp (Λ * x₀) * exp (-(Λ * (x - (Λ + 1 / Λ) * t))) := by
  obtain ⟨R₁, hR₁⟩ := exists_eq_zero_of_hasCompactSupport (hH.2.1 1 (by decide)).2
  refine ⟨R₁, fun Λ hΛ t ht x => ?_⟩
  have hb1 := exp_ahead (w := u 1) (D := 1) (ρ := 1) (μ := Λ) one_pos one_pos hΛ
    (exp_pos (Λ * R₁)).le (by simpa using lvn_hasC21 hsol 1) (hsol 1).1 (hmem 1)
    (fun p hp => by
      have e := sol_eq₁ hsol p hp
      have h0 := hmem 0 p.1 (le_of_lt hp.1) p.2
      have h1 := hmem 1 p.1 (le_of_lt hp.1) p.2
      have h2 := hmem 2 p.1 (le_of_lt hp.1) p.2
      have := mul_nonneg ha₂₁.le h0.1
      have := mul_nonneg ha₂₃.le h2.1
      have h3 : 1 * u 1 p.1 p.2 * (1 - a₂₁ * u 0 p.1 p.2 - u 1 p.1 p.2 - a₂₃ * u 2 p.1 p.2) ≤
          1 * u 1 p.1 p.2 * (1 - u 1 p.1 p.2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith [h1.1])
      linarith)
    (fun x => by
      rw [(hsol 1).2.2.2.1 x]
      exact init_le_of_support hΛ (fun x => ((hH.1 1).2 x).2) (fun x hx => hR₁ x hx) x)
    t ht x
  have e : (1 : ℝ) * Λ + 1 / Λ = Λ + 1 / Λ := by ring
  rw [e] at hb1
  exact hb1

/-- **Theorem 1.2 of part III, the middle zone** (second line of (1.8)). -/
theorem thm1_2_mid (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃)
    (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃) (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (hdr₁ : 1 < d₁ * r₁) (ha₂₁₁ : a₂₁ < 1) (ha₁₂₁ : 1 < a₁₂)
    (hlin : ∀ c > 2 * Real.sqrt (1 - a₂₁), ∃ c' ∈ hatLlwSpeeds d₁ r₁ a₁₂ a₂₁, c' < c)
    (hlam : 0 < lam) (hH : SatisfiesH lam u₀)
    (hσ : sigma3 d₃ r₃ lam < sHatNlp a₂₁ (2 * Real.sqrt (d₁ * r₁)))
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u) :
    ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x,
      (sHatNlp a₂₁ (2 * Real.sqrt (d₁ * r₁)) + ε) * t < x →
      x < (2 * Real.sqrt (d₁ * r₁) - ε) * t → |u 0 t x - 1| + |u 1 t x| ≤ η := by
  intro ε hε η hη
  set S := 2 * Real.sqrt (d₁ * r₁) with hS
  set c₀ := sHatNlp a₂₁ S + ε with hc₀def
  have hrd : 2 < S := by
    have : 1 < Real.sqrt (d₁ * r₁) := by rw [Real.lt_sqrt zero_le_one]; simpa using hdr₁
    linarith
  obtain ⟨hmem, -⟩ := sol_mem hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hH.1 hsol
  have hvinv := thm1_2_mid_right hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hdr₁ ha₂₁₁ hlam
    hH hσ hsol
  obtain ⟨h1', -, -, -⟩ := thm1_2_partial hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hdr₁
    ha₂₁₁ hlam hH hσ hsol
  suffices key : ∀ᶠ t in atTop, ∀ x, c₀ * t < x → x < (S - ε) * t →
      |u 0 t x - 1| + |u 1 t x| ≤ η from key
  have ha₀ := ha₂₁
  have hb0 : 0 < a₁₂ := ha₁₂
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
  have hsa0 : 0 < Real.sqrt (1 - a₂₁) := Real.sqrt_pos.2 (by linarith)
  have hŝ2 : 2 * Real.sqrt (1 - a₂₁) ≤ sHatNlp a₂₁ S := by
    have hsb2 : Real.sqrt (1 - a₂₁) ^ 2 = 1 - a₂₁ := Real.sq_sqrt (by linarith)
    have hsa : Real.sqrt a₂₁ < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using ha₂₁₁
    unfold sHatNlp
    split_ifs with h
    · set y := S / 2 - Real.sqrt a₂₁ with hy
      have hy0 : 0 < y := by rw [hy]; linarith
      rw [← sub_nonneg]
      have : y + (1 - a₂₁) / y - 2 * Real.sqrt (1 - a₂₁) =
          (y - Real.sqrt (1 - a₂₁)) ^ 2 / y := by
        field_simp; linear_combination (-1 : ℝ) * hsb2
      rw [this]; positivity
    · exact le_rfl
  obtain ⟨c', hc'mem, hc'c₀⟩ := hlin c₀ (by rw [hc₀def]; linarith)
  have hnn' := hc'mem
  obtain ⟨U₀, V₀, hW₀, hn₀⟩ := hc'mem
  have hc'a : 2 * Real.sqrt (1 - a₂₁) ≤ c' :=
    Competition.Internal.Wave.lvWave_two_mul_sqrt_le ha₀ ha₂₁₁ hb0 hW₀ hn₀
  set c := (max c' (sHatNlp a₂₁ S) + c₀) / 2 with hcdef
  have hc'c : c' < c := by
    have := max_lt hc'c₀ (show sHatNlp a₂₁ S < c₀ by rw [hc₀def]; linarith)
    rw [hcdef]; linarith [le_max_left c' (sHatNlp a₂₁ S)]
  have hcc₀ : c < c₀ := by
    have := max_lt hc'c₀ (show sHatNlp a₂₁ S < c₀ by rw [hc₀def]; linarith)
    rw [hcdef]; linarith
  have hcŝ : sHatNlp a₂₁ S < c := by
    have := max_lt hc'c₀ (show sHatNlp a₂₁ S < c₀ by rw [hc₀def]; linarith)
    rw [hcdef]; linarith [le_max_right c' (sHatNlp a₂₁ S)]
  have hfc : GirardinLam.fSpeed a₂₁ c < S := fSpeed_lt_of_sHat ha₀ ha₂₁₁ hrd hcŝ
  have hc0 : 0 < c := by linarith
  obtain ⟨δ, hδ0, hδ2, hδη, hA, hgδ, hK, φ, ψ, hW, hmono, hbds, κ, C, ξs, hκ, htail⟩ :=
    exists_good_delta hd₁ hr₁ ha₀ ha₂₁₁ ha₁₂₁ hc'c hc'a hnn' hfc hη
  -- `u₃` beyond `c''t`, `c'' < c`
  obtain ⟨c'', hc''mem, hc''c⟩ := h1' c (hσ.trans hcŝ)
  -- the exponents
  set lm := deltaLam a₂₁ δ c with hlm
  set A := (1 - 2 * δ) * a₂₁ - δ with hAdef
  have hchar := deltaLam_char hK
  rw [← hlm] at hchar
  have hlm0 : 0 < lm := deltaLam_pos (by have := mul_pos hδ0 ha₀; linarith) hc0
  set sA := Real.sqrt A with hsAdef
  have hsA : sA ^ 2 = A := Real.sq_sqrt hA.le
  have hsA0 : 0 < sA := Real.sqrt_pos.2 hA
  set Λ := lm + sA with hΛ
  have hΛ0 : 0 < Λ := by positivity
  set σ := (max 2 (2 * lm + 2 * sA) + S) / 2 with hσdef
  have hσ2 : 2 < σ := by rw [hσdef]; linarith [le_max_left 2 (2 * lm + 2 * sA), max_lt hrd hgδ]
  have hσl : 2 * lm + 2 * sA < σ := by
    rw [hσdef]; linarith [le_max_right 2 (2 * lm + 2 * sA), max_lt hrd hgδ]
  have hσS : σ < S := by rw [hσdef]; linarith [max_lt hrd hgδ]
  have hbr : 0 < Λ * σ - Λ ^ 2 - 1 - lm * (σ - c) := by
    have e : Λ * σ - Λ ^ 2 - 1 - lm * (σ - c) = sA * (σ - 2 * lm - 2 * sA) := by
      rw [hΛ]; linear_combination (-1 : ℝ) * hchar + hsA
    rw [e]
    exact mul_pos hsA0 (by linarith)
  set σΛ := Λ + 1 / Λ with hσΛ
  have hΛσΛ : Λ * σΛ = Λ ^ 2 + 1 := by rw [hσΛ]; field_simp
  have hσΛσ : σΛ < σ := by
    have h1 : 0 < lm * (σ - c) := mul_pos hlm0 (by linarith)
    by_contra hcon
    push Not at hcon
    have := mul_le_mul_of_nonneg_left hcon hΛ0.le
    linarith
  set c₂ := (max 2 σΛ + σ) / 2 with hc₂
  have hc₂2 : 2 < c₂ := by rw [hc₂]; linarith [le_max_left 2 σΛ, max_lt hσ2 hσΛσ]
  have hc₂Λ : σΛ < c₂ := by rw [hc₂]; linarith [le_max_right 2 σΛ, max_lt hσ2 hσΛσ]
  have hc₂σ : c₂ < σ := by rw [hc₂]; linarith [max_lt hσ2 hσΛσ]
  set ε₂ := min (min ((c₂ - 2) / 2) ((S - σ) / 2)) ε with hε₂
  have hε₂0 : 0 < ε₂ := lt_min (lt_min (by linarith) (by linarith)) hε
  have hε₂a : ε₂ ≤ (c₂ - 2) / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hε₂b : ε₂ ≤ (S - σ) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε₂c : ε₂ ≤ ε := min_le_right _ _
  clear_value lm A sA Λ σ σΛ c₂ ε₂
  -- facts on the wave
  have hbδ : 1 ≤ deltaB a₁₂ δ := (one_lt_deltaB ha₁₂₁ hδ0.le hδ2).le
  obtain ⟨hφbot, hψbot⟩ := hW.tendsto_atBot hbδ
  have hφtop := hW.2.2.2.2.2.2.1
  have hψtop := hW.2.2.2.2.2.2.2
  have hφanti : StrictAnti φ := strictAnti_of_deriv_neg fun x => (hmono x).1
  have hψmono : StrictMono ψ := strictMono_of_deriv_pos fun x => (hmono x).2
  obtain ⟨ξst, hξst⟩ : ∃ ξst, ∀ ξ, ξ ≤ ξst → 1 ≤ φ ξ := by
    have := hφbot.eventually (lt_mem_nhds (show (1 : ℝ) < 1 + δ by linarith))
    obtain ⟨z, hz⟩ := eventually_atBot.1 this
    exact ⟨z, fun ξ hξ => (hz ξ hξ).le⟩
  set ε₁ := min (min (δ / a₂₁) (δ * ψ ξst)) (η / 4) with hε₁
  have hε₁0 : 0 < ε₁ :=
    lt_min (lt_min (by positivity) (by have := (hbds ξst).2.2.1; positivity)) (by positivity)
  have haε₁ : a₂₁ * ε₁ ≤ δ := by
    have : ε₁ ≤ δ / a₂₁ := (min_le_left _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ ha₀] at this; linarith
  have hε₁η : ε₁ ≤ η / 4 := min_le_right _ _
  have hεψ : ∀ ξ, φ ξ < 1 → ε₁ ≤ δ * ψ ξ := by
    intro ξ hξ
    have h1 : ξst < ξ := by
      by_contra hcon; push Not at hcon; linarith [hξst ξ hcon]
    have h2 := hψmono h1
    have : ε₁ ≤ δ * ψ ξst := (min_le_left _ _).trans (min_le_right _ _)
    exact this.trans (mul_le_mul_of_nonneg_left h2.le hδ0.le)
  obtain ⟨ξε, hξε⟩ : ∃ ξε, ∀ ξ, ξ ≤ ξε → ψ ξ < ε₁ := by
    have := hψbot.eventually (gt_mem_nhds hε₁0)
    obtain ⟨z, hz⟩ := eventually_atBot.1 this
    exact ⟨z, fun ξ hξ => hz ξ hξ⟩
  obtain ⟨k, hk0, hk⟩ := exists_exp_lower_of_antitone hφanti.antitone hκ hlm0.le
    (fun ξ hξ => (htail ξ hξ).1) ξst
  obtain ⟨Ξ, hΞ⟩ : ∃ Ξ, ∀ ξ, Ξ ≤ ξ → φ ξ ≤ η / 4 ∧ 1 - 2 * δ - η / 4 ≤ ψ ξ := by
    have h1 := hφtop.eventually (gt_mem_nhds (show (0 : ℝ) < η / 4 by positivity))
    have h2 := hψtop.eventually (lt_mem_nhds (show 1 - 2 * δ - η / 4 < 1 - 2 * δ by linarith))
    obtain ⟨z, hz⟩ := eventually_atTop.1 (h1.and h2)
    exact ⟨z, fun ξ hξ => ⟨(hz ξ hξ).1.le, (hz ξ hξ).2.le⟩⟩
  -- the barriers
  obtain ⟨x₀, hx₀⟩ := u2_le_exp_rate ha₂₁ ha₂₃ hH hmem hsol
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hvinv ε₂ hε₂0 (2 * δ) (by positivity))
  obtain ⟨T₃, hT₃⟩ := eventually_atTop.1 (hc''mem.2 (δ / a₁₃) (by positivity))
  set Ta := (Λ * x₀ - Real.log k + (Λ - lm) * |ξst|) / (Λ * (c₂ - σΛ)) with hTa
  set Tb := (|ξε| + 1) / (c₂ - 2 - ε₂) with hTb
  set Tc := (|ξε| + 1) / (c₂ - c'') with hTc
  set T := max (max (max T₁ T₃) 1) (max (max Ta Tb) Tc) with hT
  have hT1 : 1 ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hTT₁ : T₁ ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hTT₃ : T₃ ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hTa' : Λ * x₀ - Real.log k + (Λ - lm) * |ξst| ≤ Λ * (c₂ - σΛ) * T := by
    have hpos : 0 < Λ * (c₂ - σΛ) := mul_pos hΛ0 (by linarith)
    have : Ta ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
    rw [hTa, div_le_iff₀ hpos] at this
    linarith
  have hTb' : |ξε| + 1 ≤ (c₂ - 2 - ε₂) * T := by
    have hpos : 0 < c₂ - 2 - ε₂ := by linarith
    have : Tb ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
    rw [hTb, div_le_iff₀ hpos] at this
    linarith
  have hTc' : |ξε| + 1 ≤ (c₂ - c'') * T := by
    have hpos : 0 < c₂ - c'' := by linarith
    have : Tc ≤ T := (le_max_right _ _).trans (le_max_right _ _)
    rw [hTc, div_le_iff₀ hpos] at this
    linarith
  clear_value T
  have hT0 : 0 < T := by linarith
  -- the comparison
  set Y := (c₂ - c) * T with hY
  set X : ℝ → ℝ := fun t => c₂ * T + σ * (t - T) with hX
  have hXc : Continuous X := by fun_prop
  have hlogk : ∀ z : ℝ, k * exp (-(lm * z)) = exp (Real.log k - lm * z) := by
    intro z; rw [exp_sub, exp_log hk0, exp_neg]; field_simp
  have hbar : ∀ t, 0 ≤ t → ∀ x, u 1 t x ≤ exp (Λ * x₀ - Λ * (x - σΛ * t)) := by
    intro t ht x
    have := hx₀ Λ hΛ0 t ht x
    rw [← exp_add] at this
    convert this using 2
    rw [hσΛ]; ring
  have hc₂S : 0 < S - ε₂ - c₂ := by linarith
  have hXlow : ∀ t, T ≤ t → (2 + ε₂) * t < X t := by
    intro t ht
    have h1 := mul_pos (show 0 < c₂ - 2 - ε₂ by linarith) hT0
    have h2 := mul_nonneg (show 0 ≤ σ - 2 - ε₂ by linarith) (show 0 ≤ t - T by linarith)
    simp only [hX]
    linarith
  have hXup : ∀ t, T ≤ t → X t < (S - ε₂) * t := by
    intro t ht
    have h1 := mul_pos hc₂S hT0
    have h2 := mul_nonneg (show 0 ≤ S - ε₂ - σ by linarith) (show 0 ≤ t - T by linarith)
    simp only [hX]
    linarith
  have hΛlm : 0 ≤ Λ - lm := by rw [hΛ]; linarith
  have hcomp := sol_le_deltaWave (ha₁₂₁.le) ha₂₁.le ha₁₃.le ha₂₃.le hd₁ hr₁ hmem hsol
    (δ := δ) (c := c) (Y := Y) (ε := ε₁) (T := T) hT0.le hXc hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1
    (fun ξ => (hbds ξ).1.le) (fun ξ => (hbds ξ).2.2.1.le)
    (fun ξ => by linarith [(hbds ξ).2.2.2]) hε₁0.le haε₁ hεψ
    (fun t ht x _ hψx => by
      have hξ : ξε < x - c * t - Y := by
        by_contra hcon; push Not at hcon; linarith [hξε _ hcon]
      have hxc : c'' * t < x := by
        have h1 : (c - c'') * T ≤ (c - c'') * t := mul_le_mul_of_nonneg_left ht.le (by linarith)
        have h2 := neg_abs_le ξε
        rw [hY] at hξ
        have e1 : c'' * t = c * t - (c - c'') * t := by ring
        have e2 : (c₂ - c'') * T = (c₂ - c) * T + (c - c'') * T := by ring
        linarith
      have hu3 := hT₃ t (hTT₃.trans ht.le) x hxc
      have := mul_le_mul_of_nonneg_left hu3 ha₁₃.le
      rwa [mul_div_cancel₀ _ ha₁₃.ne'] at this)
    (fun x hx => by
      have hξ : x - c * T - Y = x - c₂ * T := by rw [hY]; ring
      rw [hξ]
      have hx' : x ≤ c₂ * T := by simpa [hX] using hx
      refine ⟨le_min (hmem 1 T hT0.le x).2 ?_, max_le (hmem 0 T hT0.le x).1 ?_⟩
      · by_cases h1 : x - c₂ * T ≤ ξst
        · exact (hmem 1 T hT0.le x).2.trans (hξst _ h1)
        · push Not at h1
          refine (hbar T hT0.le x).trans (le_trans ?_ (hk _ h1.le))
          rw [hlogk]
          apply exp_le_exp.2
          have hξa : -(x - c₂ * T) ≤ |ξst| := by linarith [neg_abs_le ξst]
          have h3 : (Λ - lm) * (-(x - c₂ * T)) ≤ (Λ - lm) * |ξst| :=
            mul_le_mul_of_nonneg_left hξa hΛlm
          linarith
      · by_cases h1 : x - c₂ * T ≤ ξε
        · linarith [hξε _ h1, (hmem 0 T hT0.le x).1]
        · push Not at h1
          have hl : (2 + ε₂) * T < x := by
            have := neg_abs_le ξε
            linarith
          have hr' : x < (S - ε₂) * T := by
            have := mul_pos hc₂S hT0
            linarith
          have hv := hT₁ T hTT₁ x hl hr'
          have := abs_nonneg (u 1 T x)
          have : 1 - 2 * δ ≤ u 0 T x := by
            have := neg_abs_le (u 0 T x - 1); linarith
          linarith [(hbds (x - c₂ * T)).2.2.2])
    (fun t ht => by
      have hs : 0 ≤ t - T := by linarith
      have ht0 : 0 ≤ t := by linarith
      have hξ : X t - c * t - Y = (σ - c) * (t - T) := by rw [hX, hY]; ring
      rw [hξ]
      refine ⟨le_min (hmem 1 t ht0 (X t)).2 ?_, max_le (hmem 0 t ht0 (X t)).1 ?_⟩
      · by_cases h1 : (σ - c) * (t - T) ≤ ξst
        · exact (hmem 1 t ht0 _).2.trans (hξst _ h1)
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
        have := abs_nonneg (u 1 t (X t))
        have : 1 - 2 * δ ≤ u 0 t (X t) := by
          have := neg_abs_le (u 0 t (X t) - 1); linarith
        linarith [(hbds ((σ - c) * (t - T))).2.2.2])
  -- conclusion
  filter_upwards [eventually_ge_atTop T,
    eventually_ge_atTop ((Ξ + (c₂ - c) * T) / (c₀ - c))] with t ht htΞ x hx1 hx2
  have ht0 : 0 ≤ t := by linarith
  obtain ⟨hu0, hu1⟩ := hmem 1 t ht0 x
  obtain ⟨hv0, hv1⟩ := hmem 0 t ht0 x
  rw [abs_of_nonneg hu0, abs_of_nonpos (by linarith)]
  by_cases hxX : x ≤ X t
  · obtain ⟨h1, h2⟩ := hcomp t ht x hxX
    have hξ : Ξ ≤ x - c * t - Y := by
      rw [div_le_iff₀ (by linarith)] at htΞ
      have := mul_lt_mul_of_pos_right hx1 (show (0 : ℝ) < 1 by norm_num)
      rw [hY]
      linarith
    obtain ⟨hφΞ, hψΞ⟩ := hΞ _ hξ
    have hu' : u 1 t x ≤ η / 4 := h1.trans ((min_le_right _ _).trans hφΞ)
    have hv' : ψ (x - c * t - Y) - ε₁ ≤ u 0 t x := (le_max_right _ _).trans h2
    linarith
  · push Not at hxX
    have hl : (2 + ε₂) * t < x := (hXlow t ht).trans hxX
    have hr' : x < (S - ε₂) * t := by
      have : (S - ε) * t ≤ (S - ε₂) * t := mul_le_mul_of_nonneg_right (by linarith) ht0
      linarith
    have hv := hT₁ t (hTT₁.trans ht) x hl hr'
    rw [abs_of_nonpos (by linarith), abs_of_nonneg hu0] at hv
    linarith

/-- **Liu–Liu–Lam III, Theorem 1.2** (internal form, exact type of the statement). -/
theorem thm1_2_internal {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℝ} {lam : ℝ≥0∞}
    {u₀ : Fin 3 → ℝ → ℝ} {u : Fin 3 → ℝ → ℝ → ℝ}
    (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃) (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃)
    (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂)
    (_hdr₃ : d₃ * r₃ < 1) (hdr₁ : 1 < d₁ * r₁) (ha₂₁₁ : a₂₁ < 1) (ha₁₂₁ : 1 < a₁₂)
    (_ha₃ : a₃₁ + a₃₂ < 1)
    (hlin : ∀ c > 2 * Real.sqrt (1 - a₂₁), ∃ c' ∈ hatLlwSpeeds d₁ r₁ a₁₂ a₂₁, c' < c)
    (hlam : 0 < lam) (hH : SatisfiesH lam u₀)
    (hσ : sigma3 d₃ r₃ lam < sHatNlp a₂₁ (2 * Real.sqrt (d₁ * r₁)))
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u) :
    (∀ c > sigma3 d₃ r₃ lam, ∃ c' ∈ upperSpeedSet (u 2), c' < c) ∧
      SatisfiesHc1c2 d₃ r₃ (2 * Real.sqrt (d₁ * r₁)) (sHatNlp a₂₁ (2 * Real.sqrt (d₁ * r₁))) lam
        u₀ u :=
  thm1_2_of_mid hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hdr₁ ha₂₁₁ ha₁₂₁ hlam hH hσ hsol
    (thm1_2_mid hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hdr₁ ha₂₁₁ ha₁₂₁ hlin hlam hH hσ
      hsol)

end LiuLiuLam.Internal.ThmB

end
