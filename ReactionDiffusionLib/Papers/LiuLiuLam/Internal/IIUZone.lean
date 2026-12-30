/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.IsLVClassicalSolution
public import ReactionDiffusionLib.Papers.LiuLiuLam.II.SatisfiesHLambda
public import ReactionDiffusionLib.Papers.LiuLiuLam.II.Sigma1
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IIUZone1
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmBIter
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IIRate
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IIAhead
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IIAheadGrowth
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IRateZone
import ReactionDiffusionLib.Papers.GirardinLam.Internal.LVComparison
import ReactionDiffusionLib.Papers.GirardinLam.Internal.LVPositivity

/-!
# Part II: `u` is bounded below up to `ĉ_nlp` when `σ₂ < σ₁`

Tool for Q. Liu, S. Liu, K.-Y. Lam, *Asymptotic spreading of interacting species with multiple
fronts II: exponentially decaying initial data* (arXiv:1908.05026v3), the speed `ĉ_nlp` of (1.6).
Under `(H_λ)`, `0 < a < 1`, `σ₂ < σ₁`: the upper rate of `u` is a viscosity sub-solution with
`R = 1 − a` on `s ≤ σ₁` and `R = 1` beyond (`v → 0` beyond `(σ₁ + ε)t`), and
`ρ(s) ≤ λ_u s + 1` for large `s` (data `≳ e^{−λ_u x}`); hence `ρ ≤ 0` on `(0, ĉ_nlp)`, and
`u ≥ (1 − a)/2` eventually on every cone strictly inside `c₀t ≤ x ≤ ĉ_nlp t` (`ii_u_goodLower_gt`).
-/

public section

namespace LiuLiuLam.Internal.PartII

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  GirardinLam.Internal LiuLiuLam.II LiuLiuLam.Internal LiuLiuLam.Internal.Rate
  LiuLiuLam.Internal.ThmB LiuLiuLam.Internal.PartI

variable {d r a b lu lvp lvm : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- **`u` is bounded below up to `ĉ_nlp`** when `σ₂ < σ₁`: for every `c₀ > 0`, `u ≥ κ > 0`
eventually on every cone strictly inside `c₀t ≤ x ≤ ĉ_nlp t`. -/
theorem ii_u_goodLower_gt (hd : 0 < d) (hr : 0 < r) (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 ≤ b)
    (hH : SatisfiesHLambda lu lvp lvm u₀ v₀) (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v)
    (hσ : sigma2 lu < sigma1 d r lvp) (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ κ > (0 : ℝ), GoodLower u κ c₀ (cHatNlp a (sigma1 d r lvp) lu) := by
  have hext := ii_ahead hd hr ha0.le hb hH hsol hσ.le
  obtain ⟨-, hu₀I, -, hv₀I, hpos₀, hlu, -, -, -, hsu, -, -⟩ := hH
  have hmem := lvClassical_mem_Icc hd hr ha0.le hb hu₀I hv₀I hsol
  obtain ⟨hU, -, hUeq, -⟩ := lvClassical_hasC21 hsol
  have hupos := lvClassical_u_pos hd hr ha0.le hb hu₀I hv₀I hsol
    (fun h => by have := (hpos₀ 0).1; rw [h] at this; exact lt_irrefl _ this)
  have h1 : ∀ t, 0 < t → ∀ x, u t x ≤ 1 := fun t ht x => (hmem t ht.le x).1.2
  have hnear : ∀ t, 0 < t → ∀ x, 1 * u t x * ((1 - a) - u t x) ≤
      deriv (fun s => u s x) t - 1 * deriv (deriv (u t)) x := by
    intro t ht x
    rw [hUeq (t, x) ⟨ht, trivial⟩]
    have g0 := hmem t ht.le x
    have := mul_le_mul_of_nonneg_left g0.2.2 ha0.le
    rw [one_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) g0.1.1
  have hfar : ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (sigma1 d r lvp + ε) * t < x →
      u t x * (1 - η - 1 * u t x) ≤ deriv (fun s => u s x) t - 1 * deriv (deriv (u t)) x := by
    intro ε hε η hη
    filter_upwards [hext ε hε η hη, eventually_gt_atTop 0] with t ht ht0 x hx
    rw [hUeq (t, x) ⟨ht0, trivial⟩]
    have g0 := hmem t ht0.le x
    have hv := ht x hx
    rw [abs_of_nonneg g0.1.1, abs_of_nonneg g0.2.1] at hv
    have h2 : a * v t x ≤ η := by
      have := mul_le_mul_of_nonneg_right ha1.le g0.2.1
      linarith [g0.1.1]
    have h4 : 1 - η - 1 * u t x ≤ 1 - u t x - a * v t x := by linarith
    exact mul_le_mul_of_nonneg_left h4 g0.1.1
  have hsub := isSpeedSub_upperRate_step (m := 1 - a) (R₀ := 1) (c₂ := sigma1 d r lvp)
    (Ω := Ioi 0) one_pos one_pos (by linarith) (by linarith) isOpen_Ioi hU hsol.1 hupos h1
    hnear hfar
  rw [stepR_eq_hatR] at hsub
  have hlin : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), -(1 * u p.1 p.2) ≤
      deriv (fun s => u s p.2) p.1 - 1 * deriv (deriv (u p.1)) p.2 := by
    intro p hp
    have h := hnear p.1 hp.1 p.2
    have h0 := (hupos p.1 hp.1 p.2).le
    have h1' := h1 p.1 hp.1 p.2
    nlinarith
  obtain ⟨m, X, hm, hinit⟩ := init_ge_of_simExp hsu
  have hgrowth := upperRate_le_of_init (D := 1) (K := 1) one_pos hlu hm hU hsol.1 hupos
    (fun t ht x => ⟨(hmem t ht x).1.1, (hmem t ht x).1.2⟩) hlin
    (fun x hx => by rw [(hsol.2.2.2.2.2.1 x).1]; exact hinit x hx)
  refine ⟨(1 - a) / 2, by linarith, goodLower_of_rate_zero (D := 1) (g := 1) (k := 1 - a)
    one_pos one_pos (by linarith) hU hsol.1 hupos h1 hnear ?_⟩
  exact le_zero_of_isSpeedSub_cHatNlp ha0 ha1 hlu hσ hc₀.le hsub hgrowth

end LiuLiuLam.Internal.PartII

end
