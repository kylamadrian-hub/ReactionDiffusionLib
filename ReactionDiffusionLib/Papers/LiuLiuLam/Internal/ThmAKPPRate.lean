/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmAFamily
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmCExist

/-!
# Theorem A of part III: the lower rate of `u₃` is at least the KPP rate

Internal lemmas for Q. Liu, S. Liu, K.-Y. Lam III (arXiv:1910.04217v2), Lemma 3.3 (i) and the
starting point of the continuity argument in `μ` (Lemma 3.15): for every admissible exponent
`μ > 0` (`μ ≤ λ` if `λ < ∞`), `u₃ ≤ C e^{−μ(x − (d₃μ + r₃/μ)t)}` (`u3_exp_bound`), hence
`w_{3,*}(1, s) ≥ μs − d₃μ² − r₃` (`clairautLine_le_lowerRate`); optimising in `μ`,
`w_{3,*}(1, s) ≥ P₀(s)` for `s > 0`, where `P₀` is the solution of the KPP problem (`λ`-line after
the envelope `s²/(4d₃) − r₃`; `P0_le_lowerRate`). No comparison principle is used: only
exponential super-solutions of the `u₃` equation.

With `exists_upper_lt_of_rightPart` this gives the first step of the continuity argument in `μ`:
`c̄₃ ≤ max{s, c_W}` with `s` the zero point of the left part through `(c₂, max(0, P₀(c₂)))`
(`exists_upper_lt_beta0`; case `a₂₃ < 1 − a₂₁`, left-edge order of Lemma A.2 as a hypothesis).
-/

public section

namespace LiuLiuLam.Internal.ThmAMu

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Spreading LiuLiuLam.III
  LiuLiuLam.Internal LiuLiuLam.Internal.Rate LiuLiuLam.Internal.ThmB LiuLiuLam.Internal.ThmAC
open scoped ENNReal

variable {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ c₁ c₂ : ℝ} {lam : ℝ≥0∞}
  {u₀ : Fin 3 → ℝ → ℝ} {u : Fin 3 → ℝ → ℝ → ℝ}

/-- **Exponential bound of `u₃`** for every admissible exponent. -/
theorem u3_exp_bound (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃)
    (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃) (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u) {μ : ℝ} (hμ : 0 < μ)
    (hμl : lam = ∞ ∨ μ ≤ lam.toReal) :
    ∃ C > (0 : ℝ), ∀ t, 0 < t → ∀ x,
      u 2 t x ≤ C * exp (-(μ * (x - (d₃ * μ + r₃ / μ) * t))) := by
  obtain ⟨hmem, -⟩ := u3_basic hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hsol hH
  have hHl := hH.2.1
  have hg1 : ∀ x, u₀ 2 x ≤ 1 := fun x => (hHl.1 2).2 x |>.2
  have hinit : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, u₀ 2 x ≤ C * exp (-(μ * x)) := by
    have h := hHl.2.2
    by_cases htop : lam = ∞
    · rw [ite_eq_left htop] at h
      obtain ⟨R, hR⟩ := exists_eq_zero_of_hasCompactSupport h.2
      exact ⟨exp (μ * R), (exp_pos _).le, init_le_of_support hμ hg1 hR⟩
    · rw [ite_eq_right htop] at h
      exact init_le_of_simExp hμ (hμl.resolve_left htop) hg1 h.2
  obtain ⟨C, hC, hgC⟩ := hinit
  have hb := exp_ahead (w := u 2) hd₃ hr₃ hμ hC (lvn_hasC21 hsol 2) (hsol 2).1 (hmem 2)
    (fun p hp => by
      rw [sol_eq₂ hsol p hp]
      have h0 := hmem 0 p.1 (le_of_lt hp.1) p.2
      have h1 := hmem 1 p.1 (le_of_lt hp.1) p.2
      have h2 := hmem 2 p.1 (le_of_lt hp.1) p.2
      have := mul_nonneg ha₃₁.le h0.1
      have := mul_nonneg ha₃₂.le h1.1
      exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hr₃.le h2.1))
    (fun x => by rw [(hsol 2).2.2.2.1 x]; exact hgC x)
  refine ⟨C + 1, by linarith, fun t ht x => (hb t ht.le x).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le

/-- **Clairaut lines below the lower rate** (Lemma 3.3 (i)). -/
theorem clairautLine_le_lowerRate (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃)
    (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃) (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u) {μ : ℝ} (hμ : 0 < μ)
    (hμl : lam = ∞ ∨ μ ≤ lam.toReal) (s : ℝ) :
    clairautLine d₃ r₃ μ s ≤ lowerRate (u 2) s := by
  obtain ⟨hmem, hpos⟩ := u3_basic hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hsol hH
  have h1 : ∀ t, 0 < t → ∀ x, u 2 t x ≤ 1 := fun t ht x => (hmem 2 t ht.le x).2
  have hfin := rateFin_of_linear (D := d₃) (K := r₃ * (a₃₁ + a₃₂ + 1)) hd₃ (by positivity)
    (lvn_hasC21 hsol 2) (hsol 2).1 hpos h1 (u3_linear hr₃ ha₃₁ ha₃₂ hmem hsol) {s}
  obtain ⟨C, hC, hb⟩ := u3_exp_bound hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hsol hH hμ hμl
  have := le_lowerRate_of_exp_bound hpos (hfin s (Set.mem_singleton s)) hC hb
  have e : μ * (s - (d₃ * μ + r₃ / μ)) = clairautLine d₃ r₃ μ s := by
    unfold clairautLine; field_simp; ring
  rwa [e] at this

/-- **The KPP rate below the lower rate**: `P₀(s) ≤ w_{3,*}(1, s)` for `s > 0`. -/
theorem P0_le_lowerRate (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃)
    (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃) (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (hlam : 0 < lam)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u) {s : ℝ} (hs : 0 < s) :
    P0 d₃ r₃ lam s ≤ lowerRate (u 2) s := by
  have henv : ∀ μ, 0 < μ → (lam = ∞ ∨ μ ≤ lam.toReal) → μ = s / (2 * d₃) →
      envelope d₃ r₃ s ≤ lowerRate (u 2) s := by
    intro μ hμ hμl hμs
    have h := clairautLine_le_lowerRate hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hsol hH
      hμ hμl s
    have e : clairautLine d₃ r₃ μ s = envelope d₃ r₃ s := by
      rw [hμs]; unfold clairautLine envelope; field_simp; ring
    rwa [e] at h
  have hμ0 : 0 < s / (2 * d₃) := by positivity
  unfold P0
  split_ifs with htop
  · exact henv _ hμ0 (Or.inl htop) rfl
  · have hℓ : 0 < lam.toReal := ENNReal.toReal_pos hlam.ne' htop
    unfold rightPart
    split_ifs with hs2
    · refine henv _ hμ0 (Or.inr ?_) rfl
      rw [div_le_iff₀ (by positivity)]; linarith
    · exact clairautLine_le_lowerRate hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hsol hH hℓ
        (Or.inr le_rfl) s

/-- **The bound `c̄₃ ≤ β⁰₃`** (Lemma 3.15 and Proposition 3.14 at `μ = 0`; case
`a₂₃ < 1 − a₂₁`, left-edge order of Lemma A.2 as the hypothesis `hleft`): with
`V = max(0, P₀(c₂))` and the slope `m = muOf d₃ (r₃(1 − a₃₂)) c₂ V` of the line through
`(c₂, V)` tangent to the envelope, every `c > max{c_W, zeroPt d₃ (r₃(1 − a₃₂)) m}` is above an
element of the upper speed set of `u₃`. -/
theorem exists_upper_lt_beta0 (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃)
    (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃) (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (ha₃ : a₃₁ + a₃₂ < 1) (hb₂₃ : a₂₃ < 1 - a₂₁) (hlam : 0 < lam)
    (hc₂0 : 0 < c₂) (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u) {cW : ℝ}
    (hcW : cW ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂)
    (hleft : ∀ b c, cW < c → c < b → b < c₂ → ∃ cL, cL < c ∧ ∀ ε > (0 : ℝ), ∀ᶠ T in atTop,
      (∀ x, cL * T ≤ x → x ≤ b * T →
        u 2 T x ≤ (auxStar a₂₁ a₂₃ a₃₂).2 + ε ∧ (auxStar a₂₁ a₂₃ a₃₂).1 - ε ≤ u 1 T x) ∧
      (∀ t ≥ T, u 2 t (cL * t) ≤ (auxStar a₂₁ a₂₃ a₃₂).2 + ε ∧
        (auxStar a₂₁ a₂₃ a₃₂).1 - ε ≤ u 1 t (cL * t))) :
    ∀ c > max cW (zeroPt d₃ (r₃ * (1 - a₃₂))
      (muOf d₃ (r₃ * (1 - a₃₂)) c₂ (max 0 (P0 d₃ r₃ lam c₂)))),
      ∃ c' ∈ upperSpeedSet (u 2), c' < c := by
  obtain ⟨hmem, hpos⟩ := u3_basic hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hsol hH
  have h1 : ∀ t, 0 < t → ∀ x, u 2 t x ≤ 1 := fun t ht x => (hmem 2 t ht.le x).2
  have hfin := rateFin_of_linear (D := d₃) (K := r₃ * (a₃₁ + a₃₂ + 1)) hd₃ (by positivity)
    (lvn_hasC21 hsol 2) (hsol 2).1 hpos h1 (u3_linear hr₃ ha₃₁ ha₃₂ hmem hsol) (Ioi 0)
  set R₂ := r₃ * (1 - a₃₂) with hR₂
  have hR₂0 : 0 < R₂ := mul_pos hr₃ (by linarith)
  set V := max 0 (P0 d₃ r₃ lam c₂) with hV
  have hV0 : 0 ≤ V := le_max_left _ _
  -- `V ≤ w_{3,*}(1, c₂)`
  have hVw : V ≤ lowerRate (u 2) c₂ := max_le (lowerRate_nonneg hpos h1 hfin hc₂0)
    (P0_le_lowerRate hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hlam hsol hH hc₂0)
  -- `V` lies below the envelope with `R₂`
  have hσ := hH.1.2
  have h2 : 2 * Real.sqrt (d₃ * r₃) < c₂ := (two_sqrt_le_sigma3 hd₃ hr₃ hlam).trans_lt hσ
  have hsq : 4 * d₃ * r₃ < c₂ ^ 2 := by
    have hs := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ d₃ * r₃)
    have := Real.sqrt_nonneg (d₃ * r₃)
    nlinarith
  have hVenv : V ≤ envelope d₃ R₂ c₂ := by
    refine max_le ?_ ?_
    · unfold envelope
      rw [sub_nonneg, le_div_iff₀ (by positivity)]
      have : R₂ ≤ r₃ := by rw [hR₂]; nlinarith
      nlinarith
    · have hP : P0 d₃ r₃ lam c₂ ≤ envelope d₃ r₃ c₂ := by
        unfold P0
        split_ifs
        · exact le_rfl
        · exact rightPart_le_envelope hd₃
      have : envelope d₃ r₃ c₂ ≤ envelope d₃ R₂ c₂ := by
        unfold envelope; rw [hR₂]; nlinarith
      linarith
  obtain ⟨hcl, hle⟩ := muOf_spec hd₃ hVenv
  set m := muOf d₃ R₂ c₂ V with hm
  have hm0 : 0 < m := by
    rw [hm, muOf]
    have hlt : Real.sqrt (c₂ ^ 2 - 4 * d₃ * (V + R₂)) < c₂ :=
      (Real.sqrt_lt' hc₂0).2 (by nlinarith)
    exact div_pos (by linarith) (by positivity)
  have hE : rightPart d₃ R₂ m c₂ ≤ lowerRate (u 2) c₂ := by
    rw [rightPart_eq_of_le hle, hcl]; exact hVw
  exact exists_upper_lt_of_rightPart hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ ha₃ hb₂₃ hlam
    hc₂0 hsol hH hcW hleft hm0 hE

end LiuLiuLam.Internal.ThmAMu

end
