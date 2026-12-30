/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmAA2Core
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.LlwSpeeds3
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmABMax
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ISwap
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IPair
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IILeft
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Lemma A.2 of part III: decay of `u₃` ahead of a slow wave of (1.11)

Q. Liu, S. Liu, K.-Y. Lam III (arXiv:1910.04217v2), Lemma A.2 (used in Lemma 3.12), for the
pair `(u₂, u₃)` of a solution of (1.1), with `u₁ ∈ [0, 1]` as forcing, in the case
`a₂₃ < 1 − a₂₁` (`(u*, v*)` the coexistence state of (1.11)).

Let `c₁ ∈ llwSpeeds3` (a speed of a nonnegative wave of (1.11)), `M < c₀ < c`, `c₁ < c₀`,
`c_L < c₀`, `c_L ≤ ĉ`, and let `λ_M > 0` be the smaller root of
`d₃λ² − Mλ + r₃(1 − a₃₂(1 − a₂₁))` (`2d₃λ_M ≤ M`), with `λ_M(ĉ − c₀) < μ`, `μ > 0`. There
are `ε > 0` and `T₀ ≥ 0` such that, for `T ≥ T₀`: if `u₃ ≤ v* + ε`, `u₂ ≥ u* − ε` at `t = T`
on `[c_L T, ĉT]` and on `x = c_L t`, and `u₃(t, ĉt) ≤ e^{−μt}`, `u₂(t, ĉt) ≥ 1 − a₂₁ − ε`
for `t ≥ T`, then `u₃ → 0` uniformly on `[ct, ĉt]` (`tendsto_u₃_zero_aa2`).

Route: the nonnegative wave of (1.11) gives a standard wave (`std_wave_of_llwSpeeds3`); a
strictly monotone slow-tail wave of speed `c_w ∈ (M, c₀)` (in standard units) with
`U ≥ κe^{−λξ}` far ahead, `λ ≤ λ_M` (`lam_le_of_roots`), is enlarged at speed `c₀`
(`PartI.exists_enlargedPair`) and compared on the strip `c_L t ≤ x ≤ ĉt` (`aa2_core`).

## Main statements

* `LiuLiuLam.Internal.ThmAA2.std_wave_of_llwSpeeds3`
* `LiuLiuLam.Internal.ThmAA2.lam_le_of_roots`
* `LiuLiuLam.Internal.ThmAA2.tendsto_u₃_zero_aa2`
-/

public section

namespace LiuLiuLam.Internal.ThmAA2

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  LiuLiuLam.III

/-- **From a wave of (1.11) to a standard wave.** A nonnegative wave of (1.11) of speed `c₁`
gives a nonnegative standard wave with parameters `(1/d₃, (1 − a₂₁)/r₃, a₃₂(1 − a₂₁),
a₂₃/(1 − a₂₁))` and speed `c₁/(d₃α)`, `d₃α² = r₃` (exchange of the species, `ũ₂ = u₂/(1 − a₂₁)`,
`x ↦ x/α`). -/
theorem std_wave_of_llwSpeeds3 {d₃ r₃ a₂₁ a₂₃ a₃₂ : ℝ} (hd₃ : 0 < d₃) (hκ : 0 < 1 - a₂₁)
    {α : ℝ} (hα : 0 < α) (hαd : d₃ * α ^ 2 = r₃) {c₁ : ℝ}
    (hc₁ : c₁ ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂) :
    ∃ U V : ℝ → ℝ, IsLVTravelingWave (1 / d₃) ((1 - a₂₁) / r₃) (a₃₂ * (1 - a₂₁))
      (a₂₃ / (1 - a₂₁)) (c₁ / (d₃ * α)) U V ∧ ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ := by
  obtain ⟨φ, ψ, hw, hn⟩ := hc₁
  have hr₃ : 0 < r₃ := by rw [← hαd]; positivity
  have h1 := PartI.waveConnecting_rescale hw (inv_pos.2 hα) (m := 1 / r₃) (D₁ := 1 / d₃)
    (D₂ := 1) (R₁ := 1 / r₃) (R₂ := 1) (C := c₁ / (d₃ * α))
    (by rw [← hαd]; field_simp) (by rw [← hαd]; field_simp) (by ring) (by field_simp)
    (by rw [← hαd]; field_simp)
  have h2 := ThmAB.waveConnecting_scale_fst h1 (k := 1 / (1 - a₂₁)) (R₁ := (1 - a₂₁) / r₃)
    (K₁ := 1) (A₁ := a₂₃ / (1 - a₂₁)) (A₂ := a₃₂ * (1 - a₂₁))
    (Fm := (lvVStar (a₃₂ * (1 - a₂₁)) (a₂₃ / (1 - a₂₁)),
      lvUStar (a₃₂ * (1 - a₂₁)) (a₂₃ / (1 - a₂₁)))) (Fp := (1, 0))
    (by field_simp) (by field_simp) (by ring) (by field_simp)
    (by rw [ThmAB.auxStar_eq hκ]; simp only; field_simp) (by simp only; field_simp)
  have h3 := PartI.waveConnecting_swap h2
  exact ⟨_, _, PartI.isLVTravelingWave_iff.2 h3, fun ξ =>
    ⟨(hn _).2, mul_nonneg (by positivity) (hn _).1⟩⟩

/-- **Comparison of the smaller roots.** If `λ` is the smaller root of `λ² − cλ + k`
(`2λ < c`), `l ≥ 0` the smaller root of `l² − ml + k` (`2l ≤ m`) and `m < c`, then `λ ≤ l`. -/
theorem lam_le_of_roots {k lam c l m : ℝ} (hlam : 0 < lam) (h1 : lam ^ 2 - c * lam + k = 0)
    (h2 : 2 * lam < c) (hl : 0 ≤ l) (h3 : l ^ 2 - m * l + k = 0) (h4 : 2 * l ≤ m)
    (hmc : m < c) : lam ≤ l := by
  by_contra h
  push Not at h
  rcases le_or_gt (2 * lam) m with h5 | h5
  · have e1 : 0 < (lam - l) * (m - lam - l) := mul_pos (by linarith) (by linarith)
    have e2 : 0 < lam * (c - m) := mul_pos hlam (by linarith)
    nlinarith
  · have e1 : 0 < lam * (c - 2 * lam) := mul_pos hlam (by linarith)
    have e2 : 0 < (2 * lam - m) * (2 * lam + m) := mul_pos (by linarith) (by linarith)
    nlinarith [sq_nonneg (m - 2 * l)]

variable {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℝ} {u₀ : Fin 3 → ℝ → ℝ}
  {u : Fin 3 → ℝ → ℝ → ℝ}

/-- **Lemma A.2 of part III** (case `a₂₃ < 1 − a₂₁`), for the pair `(u₂, u₃)` of a solution
of (1.1) with values in `[0, 1]`. Speeds: `c₁ ∈ llwSpeeds3`, `c₁ < c₀`, `M < c₀ < c`,
`c_L < c₀`, `c_L ≤ ĉ`; `λ_M > 0` with `d₃λ_M² − Mλ_M + r₃(1 − a₃₂(1 − a₂₁)) = 0`,
`2d₃λ_M ≤ M`, `λ_M(ĉ − c₀) < μ`, `0 < μ`. Then for some `ε > 0`, `T₀ ≥ 0` and every `T ≥ T₀`:
the order `u₃ ≤ v* + ε`, `u* − ε ≤ u₂` at `t = T` on `[c_L T, ĉT]` and on `x = c_L t`
(`t ≥ T`), together with `u₃(t, ĉt) ≤ e^{−μt}` and `1 − a₂₁ − ε ≤ u₂(t, ĉt)` (`t ≥ T`),
implies `sup_{ct ≤ x ≤ ĉt} u₃(t, x) → 0`. -/
theorem tendsto_u₃_zero_aa2 (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₂₁ : 0 ≤ a₂₁)
    (ha₂₃ : 0 < a₂₃) (hb₁ : a₂₃ < 1 - a₂₁) (ha₃₁ : 0 ≤ a₃₁) (ha₃₂ : 0 < a₃₂) (ha₃₂₁ : a₃₂ < 1)
    (hmem : ∀ i, ∀ t, 0 ≤ t → ∀ x, 0 ≤ u i t x ∧ u i t x ≤ 1)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    {c₁ M c₀ c cL ĉ μ lM : ℝ} (hc₁ : c₁ ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂) (hc₁₀ : c₁ < c₀)
    (hM : M < c₀) (hc₀c : c₀ < c) (hcL : cL < c₀) (hcLĉ : cL ≤ ĉ)
    (hlM0 : 0 < lM) (hlM : d₃ * lM ^ 2 - M * lM + r₃ * (1 - a₃₂ * (1 - a₂₁)) = 0)
    (hlM2 : 2 * d₃ * lM ≤ M) (hμ0 : 0 < μ) (hμ : lM * (ĉ - c₀) < μ) :
    ∃ ε > 0, ∃ T₀ ≥ 0, ∀ T ≥ T₀,
      (∀ x, cL * T ≤ x → x ≤ ĉ * T →
        u 2 T x ≤ (auxStar a₂₁ a₂₃ a₃₂).2 + ε ∧ (auxStar a₂₁ a₂₃ a₃₂).1 - ε ≤ u 1 T x) →
      (∀ t ≥ T, u 2 t (cL * t) ≤ (auxStar a₂₁ a₂₃ a₃₂).2 + ε ∧
        (auxStar a₂₁ a₂₃ a₃₂).1 - ε ≤ u 1 t (cL * t)) →
      (∀ t ≥ T, u 2 t (ĉ * t) ≤ exp (-(μ * t)) ∧ 1 - a₂₁ - ε ≤ u 1 t (ĉ * t)) →
      ∀ ε' > 0, ∃ T' : ℝ, ∀ t ≥ T', ∀ x, c * t ≤ x → x ≤ ĉ * t → u 2 t x ≤ ε' := by
  have hκ : 0 < 1 - a₂₁ := by linarith
  obtain ⟨α, hα, hαd⟩ : ∃ α : ℝ, 0 < α ∧ d₃ * α ^ 2 = r₃ :=
    ⟨Real.sqrt (r₃ / d₃), Real.sqrt_pos.2 (div_pos hr₃ hd₃), by
      rw [Real.sq_sqrt (div_pos hr₃ hd₃).le]; field_simp⟩
  have hσ : 0 < d₃ * α := mul_pos hd₃ hα
  have ha₀ : 0 < a₃₂ * (1 - a₂₁) := mul_pos ha₃₂ hκ
  have ha₁ : a₃₂ * (1 - a₂₁) < 1 := by
    have : a₃₂ * (1 - a₂₁) ≤ a₃₂ := mul_le_of_le_one_right ha₃₂.le (by linarith)
    linarith
  have hb₀ : 0 < a₂₃ / (1 - a₂₁) := div_pos ha₂₃ hκ
  have hb₁' : a₂₃ / (1 - a₂₁) < 1 := by rw [div_lt_one hκ]; exact hb₁
  have hdstd : 0 < 1 / d₃ := by positivity
  have hrstd : 0 < (1 - a₂₁) / r₃ := div_pos hκ hr₃
  obtain ⟨U₁, V₁, hW₁, hn₁⟩ := std_wave_of_llwSpeeds3 hd₃ hκ hα hαd hc₁
  obtain ⟨cw, lam, hMcw, hcw, hcw0, hlam, hchar, h2lam, U, V, hW, hmono, hUa, κw, ξs, hκw,
      htail⟩ := PartII.exists_slowWave (c₀ := c₀ / (d₃ * α)) (M := M / (d₃ * α)) hdstd hrstd
    ha₀ ha₁ hb₀ hb₁' (div_lt_div_of_pos_right hM hσ)
    ⟨c₁ / (d₃ * α), U₁, V₁, hW₁, hn₁, div_lt_div_of_pos_right hc₁₀ hσ⟩
  obtain ⟨p, q₀, θ, hp, -, hq₀, -, hθ, -, -, hUb, hVb, hA₁, hA₂, hB⟩ :=
    PartI.exists_enlargedPair hrstd ha₀ ha₁ hb₀ hb₁' hW hmono hcw0 hcw one_pos
  -- `αλ ≤ λ_M`
  have hlamM : α * lam ≤ lM := by
    have hr : lam ≤ lM / α := by
      refine lam_le_of_roots (k := 1 - a₃₂ * (1 - a₂₁)) hlam hchar h2lam (by positivity) ?_ ?_
        hMcw
      · have e : (lM / α) ^ 2 - M / (d₃ * α) * (lM / α) + (1 - a₃₂ * (1 - a₂₁)) =
            (d₃ * lM ^ 2 - M * lM + r₃ * (1 - a₃₂ * (1 - a₂₁))) / (d₃ * α ^ 2) := by
          rw [hαd]; field_simp; rw [← hαd]; ring
        rw [e, hlM, zero_div]
      · rw [mul_div_assoc', div_le_div_iff₀ hα hσ]
        nlinarith [mul_le_mul_of_nonneg_right hlM2 hα.le]
    rwa [le_div_iff₀ hα, mul_comm] at hr
  have hlamμ : α * lam * (ĉ - c₀) ≤ μ := by
    rcases le_or_gt c₀ ĉ with h | h
    · have := mul_le_mul_of_nonneg_right hlamM (sub_nonneg.2 h)
      linarith
    · have := mul_nonpos_of_nonneg_of_nonpos (mul_pos hα hlam).le (show ĉ - c₀ ≤ 0 by linarith)
      linarith
  have hk₁0 : 0 < lvUStar (a₃₂ * (1 - a₂₁)) (a₂₃ / (1 - a₂₁)) := by
    have hab : a₃₂ * (1 - a₂₁) * (a₂₃ / (1 - a₂₁)) < 1 :=
      (mul_lt_mul'' ha₁ hb₁' ha₀.le hb₀.le).trans_eq (one_mul 1)
    have e : lvUStar (a₃₂ * (1 - a₂₁)) (a₂₃ / (1 - a₂₁)) =
        (1 - a₃₂ * (1 - a₂₁)) / (1 - a₃₂ * (1 - a₂₁) * (a₂₃ / (1 - a₂₁))) := by
      simp [lvUStar, not_le.2 hb₁']
    rw [e]
    exact div_pos (by linarith) (by linarith)
  exact aa2_core hd₃ hr₃ ha₂₁ (by linarith) ha₂₃.le ha₃₁ ha₃₂.le hmem hsol
    (d := 1 / d₃) (r := (1 - a₂₁) / r₃) (a := a₃₂ * (1 - a₂₁)) (b := a₂₃ / (1 - a₂₁))
    (by field_simp) (by field_simp) rfl (by field_simp) hW.1 hW.2.1 hp hq₀ hθ
    (fun ξ => (hUb ξ).1) hVb hA₁ hA₂ hB hUa hk₁0 hW.2.2.2.2.1 hW.2.2.2.2.2.1
    hW.2.2.2.2.2.2.1 (ThmAB.auxStar_eq hκ) hlam hκw htail hα hαd (c₀ := c₀)
    (by rw [← hαd]; field_simp) hc₀c hcL hcLĉ hμ0 hlamμ

end LiuLiuLam.Internal.ThmAA2

end
