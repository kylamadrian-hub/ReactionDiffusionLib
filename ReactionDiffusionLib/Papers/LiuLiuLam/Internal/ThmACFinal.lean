/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmACLub
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmACLower
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.IsRhoNlp
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmACChain
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmCInternal2
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IIAheadGrowth
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IIRate
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmABMax

/-!
# Theorem A of part III: `c̲₃ ≥ s_nlp` when `c̄₃ ≤ s_nlp`, and `c̲₃ = c̄₃ = s_nlp`

Q. Liu, S. Liu, K.-Y. Lam III (arXiv:1910.04217v2), Theorem A, p. 5, Lemma 3.20,
Proposition 3.18 and Remark 3.19. Under the hypotheses of Theorem A, for every solution `ρ` of
(1.9) with `s_nlp = sSup {s ≥ 0 | ρ(s) = 0}`:

* `rate_zero_at_sNlp`: if `c̄₃ ≤ s_nlp`, the upper rate of `u₃` vanishes at `s_nlp` (it is a
  sub-solution with coefficient `R̃ = 𝓡` on `(s_nlp, ∞)` away from `c₂, c₁`, with growth `λ` at
  infinity from the data; `sub_le_zero_sNlpFormula`, and `s_nlp` is the formula (1.17) by
  Theorem C);
* `lower_of_upper_le_sNlp`: if `c̄₃ ≤ s_nlp`, then `c̲₃ ≥ s_nlp`;
* `thmA_third_of_first`: the third conjunct of the second block of Theorem A
  (`s_nlp ≥ c_LLW ⟹ c̲₃ = c̄₃ = s_nlp`) from the first one (`c̄₃ ≤ max{s_nlp, c_LLW}`).
-/

public section

namespace LiuLiuLam.Internal.ThmAC

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Spreading LiuLiuLam.III
  LiuLiuLam.Internal LiuLiuLam.Internal.Rate LiuLiuLam.Internal.ThmB
open scoped ENNReal

variable {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ c₁ c₂ : ℝ} {lam : ℝ≥0∞}
  {u₀ : Fin 3 → ℝ → ℝ} {u : Fin 3 → ℝ → ℝ → ℝ}

/-- **The upper rate of `u₃` vanishes at `s_nlp`** when `c̄₃ ≤ s_nlp`. -/
theorem rate_zero_at_sNlp (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃)
    (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃) (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (hdr₃ : d₃ * r₃ < 1) (ha₃ : a₃₁ + a₃₂ < 1) (hc₂ : 0 < c₂)
    (hlam : 0 < lam) (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u) {ρ : ℝ → ℝ}
    (hρ : IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ)
    (hup : ∀ c > sSup {s | 0 ≤ s ∧ ρ s = 0}, ∃ c' ∈ upperSpeedSet (u 2), c' < c) :
    upperRate (u 2) (sSup {s | 0 ≤ s ∧ ρ s = 0}) ≤ 0 := by
  have hHc := hH
  obtain ⟨⟨hc, hσ⟩, hHl, -⟩ := hHc
  have hS := (thmC_internal hd₃ hr₃ ha₃₁ ha₃₂ hdr₃ ha₃ hc₂ hc hlam hσ).2 ρ hρ
  set S := sSup {s | 0 ≤ s ∧ ρ s = 0} with hSdef
  have hSc₂ : S < c₂ := ThmAB.sSup_zeroSet_lt_c₂ hd₃ hr₃ ha₃₁ ha₃₂ hdr₃ ha₃ hc₂ hc hlam hσ hρ
  obtain ⟨hmem, hpos⟩ := u3_basic hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hsol hH
  have hsub := u3_isSpeedSub hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ ha₃ hsol hH hup
  have hR := locBdd_rtil (c₁ := c₁) (c₂ := c₂) (S := S) hr₃ ha₃₁ ha₃₂ ha₃ (Ioi 0)
  rw [hS]
  rw [hS] at hsub hR hSc₂
  set F := sNlpFormula d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam with hF
  refine sub_le_zero_sNlpFormula hd₃ hr₃ ha₃₁ ha₃₂ ha₃ hc₂ hc hlam hσ hR hsub ?_ ?_ ?_ ?_
  · intro s hs
    filter_upwards [eventually_gt_nhds hs] with t ht
    have h1 : ¬ (F < t ∧ t < c₂) := fun h => by linarith [h.2]
    have h2 : ¬ (c₂ < t ∧ t < c₁) := fun h => by linarith [h.2]
    simp [rtil, h1, h2, ht]
  · intro s hs
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    have h1 : ¬ (F < t ∧ t < c₂) := fun h => by linarith [h.2, ht.1]
    simp [rtil, h1, ht.1, ht.2]
  · intro s hs1 hs2
    filter_upwards [Ioo_mem_nhds hs1 hs2] with t ht
    have h1 : F < t ∧ t < c₂ := ⟨ht.1, ht.2⟩
    unfold rtil
    simp only [h1, and_self, ↓reduceIte]
  · intro hfin
    set l := lam.toReal with hl
    have hl0 : 0 < l := ENNReal.toReal_pos hlam.ne' hfin
    have hinit := hHl.2.2
    simp only [hfin, ↓reduceIte] at hinit
    obtain ⟨m, X, hm, hX⟩ := PartII.init_ge_of_simExp hinit.2
    have hC : HasC21d (u 2) (Ioi 0 ×ˢ univ) := lvn_hasC21 hsol 2
    have hcont : ContinuousOn (Function.uncurry (u 2)) (Ici 0 ×ˢ univ) := (hsol 2).1
    have hb := PartII.upperRate_le_of_init (D := d₃) (K := r₃ * (a₃₁ + a₃₂ + 1)) hd₃ hl0 hm hC
      hcont hpos (hmem 2) (u3_linear hr₃ ha₃₁ ha₃₂ hmem hsol) (X := X)
      (fun x hx => by rw [(hsol 2).2.2.2.1 x]; exact hX x hx)
    exact ⟨r₃ * (a₃₁ + a₃₂ + 1), (eventually_gt_atTop (3 * d₃ * l + 1)).mono hb⟩

/-- **`c̲₃ ≥ s_nlp`** when `c̄₃ ≤ s_nlp`. -/
theorem lower_of_upper_le_sNlp (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃)
    (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃) (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (hdr₃ : d₃ * r₃ < 1) (ha₃ : a₃₁ + a₃₂ < 1) (hc₂ : 0 < c₂)
    (hlam : 0 < lam) (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u) {ρ : ℝ → ℝ}
    (hρ : IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ)
    (hup : ∀ c > sSup {s | 0 ≤ s ∧ ρ s = 0}, ∃ c' ∈ upperSpeedSet (u 2), c' < c) :
    ∀ c < sSup {s | 0 ≤ s ∧ ρ s = 0}, ∃ c' ∈ lowerSpeedSet (u 2), c < c' := by
  have hσ := hH.1.2
  have hc₂' := sqrt_lt_c₂_of_sigma3_lt hd₃ hr₃ ha₃₂ hlam hσ
  have hS0 : 0 < sSup {s | 0 ≤ s ∧ ρ s = 0} := by
    have h1 := IsRhoNlp.le_sSup_zeroSet hd₃ hr₃ ha₃₁ ha₃₂ hlam hc₂' hρ
    have h2 : 0 < 2 * Real.sqrt (d₃ * r₃ * (1 - a₃₂)) := by
      have : 0 < d₃ * r₃ * (1 - a₃₂) := by
        have : 0 < 1 - a₃₂ := by linarith
        positivity
      have := Real.sqrt_pos.2 this
      positivity
    linarith
  exact lower_of_rate_zero_at hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ ha₃ hsol hH hS0 hup
    (rate_zero_at_sNlp hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hdr₃ ha₃ hc₂ hlam hsol hH hρ
      hup)

/-- **The third conjunct of the second block of Theorem A** (`s_nlp ≥ c_LLW ⟹
c̲₃ = c̄₃ = s_nlp`), from the first conjunct (`c̄₃ ≤ max{s_nlp, c_LLW}`). -/
theorem thmA_third_of_first (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃)
    (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃) (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (hdr₃ : d₃ * r₃ < 1) (ha₃ : a₃₁ + a₃₂ < 1) (hc₂ : 0 < c₂)
    (hlam : 0 < lam) (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u) {ρ : ℝ → ℝ}
    (hρ : IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ)
    (hA : ∀ c > sSup {s | 0 ≤ s ∧ ρ s = 0}, (∃ c' ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂, c' < c) →
      ∃ c' ∈ upperSpeedSet (u 2), c' < c) :
    (∀ c > sSup {s | 0 ≤ s ∧ ρ s = 0}, ∃ c' ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂, c' < c) →
      IsLUB (lowerSpeedSet (u 2)) (sSup {s | 0 ≤ s ∧ ρ s = 0}) ∧
        IsGLB (upperSpeedSet (u 2)) (sSup {s | 0 ≤ s ∧ ρ s = 0}) := fun hW => by
  have hup : ∀ c > sSup {s | 0 ≤ s ∧ ρ s = 0}, ∃ c' ∈ upperSpeedSet (u 2), c' < c :=
    fun c hc => hA c hc (hW c hc)
  exact isLUB_isGLB_of_bounds hup (lower_of_upper_le_sNlp hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃
    ha₃₁ ha₃₂ hdr₃ ha₃ hc₂ hlam hsol hH hρ hup)

/-- **The second block of Theorem A from its first conjunct** (`c̄₃ ≤ max{s_nlp, c_LLW}`):
with `max{s_nlp, c_LLW} < c₂` (`ThmAB`) and `thmA_third_of_first`. -/
theorem thmA_block2_of_first (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃)
    (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃) (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (hdr₃ : d₃ * r₃ < 1) (ha₂₁₁ : a₂₁ < 1) (ha₃ : a₃₁ + a₃₂ < 1)
    (hc₂ : 0 < c₂) (hlam : 0 < lam)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u)
    (hA : ∀ ρ : ℝ → ℝ, IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ →
      ∀ c > sSup {s | 0 ≤ s ∧ ρ s = 0}, (∃ c' ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂, c' < c) →
        ∃ c' ∈ upperSpeedSet (u 2), c' < c) :
    ∀ ρ : ℝ → ℝ, IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ →
      (∀ c > sSup {s | 0 ≤ s ∧ ρ s = 0}, (∃ c' ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂, c' < c) →
        ∃ c' ∈ upperSpeedSet (u 2), c' < c) ∧
      (sSup {s | 0 ≤ s ∧ ρ s = 0} < c₂ ∧ ∃ c' ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂, c' < c₂) ∧
      ((∀ c > sSup {s | 0 ≤ s ∧ ρ s = 0}, ∃ c' ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂, c' < c) →
        IsLUB (lowerSpeedSet (u 2)) (sSup {s | 0 ≤ s ∧ ρ s = 0}) ∧
          IsGLB (upperSpeedSet (u 2)) (sSup {s | 0 ≤ s ∧ ρ s = 0})) := fun ρ hρ =>
  ⟨hA ρ hρ, ThmAB.sSup_zeroSet_lt_and_exists_llwSpeeds3_lt hd₃ hr₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hdr₃
      ha₂₁₁ ha₃ hc₂ hH.1.1 hlam hH.1.2 hρ,
    thmA_third_of_first hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hdr₃ ha₃ hc₂ hlam hsol hH hρ
      (hA ρ hρ)⟩

end LiuLiuLam.Internal.ThmAC

end
