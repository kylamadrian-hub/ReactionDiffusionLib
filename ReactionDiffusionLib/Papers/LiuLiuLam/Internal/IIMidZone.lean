/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.IsLVClassicalSolution
public import ReactionDiffusionLib.Papers.LiuLiuLam.I.LlwSpeeds
public import ReactionDiffusionLib.Papers.LiuLiuLam.II.SatisfiesHLambda
public import ReactionDiffusionLib.Papers.LiuLiuLam.II.Sigma1
public import ReactionDiffusionLib.Papers.LiuLiuLam.II.Sigma2
public import ReactionDiffusionLib.Papers.LiuLiuLam.II.CHatNlp
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IIMidAlg
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IIMidWave
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IIMidCompare
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IIRate
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IMidZone
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IMidCone
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.KPPAhead
import ReactionDiffusionLib.Papers.GirardinLam.Internal.SecondLimit
import ReactionDiffusionLib.Papers.GirardinLam.Internal.VInvasion

/-!
# The zone where `(u, v) → (0, 1)` in Theorem 1.3 of part II

Q. Liu, S. Liu, K.-Y. Lam II, Theorem 1.3, second limit of (1.4):
`lim_{t→∞} sup_{(c₂+η)t<x<(c₁−η)t} (|u| + |v − 1|) = 0`, `c₁ = σ₁`,
`c₂ = max{c_LLW, ĉ_nlp}`.

Proof. Beyond `(σ₂ + ε)t` the species `u` vanishes (KPP barrier with rate `λ_u ∧ 1`), and `v`
is bounded below on cones inside `(σ₂, σ₁)`, so `(u, v) → (0, 1)` on
`(σ₂ + ε)t < x < (σ₁ − ε)t` (`ii_v_invasion`). Fix `c₀ > c₂` with `c₀ ≤ σ₂`. Take a strictly
monotone wave `(U, V)` of speed `c ∈ (ĉ_nlp, c₀)` with `U ≥ κe^{−λξ}` at `+∞`, `λ = λ₋(c)`,
and the enlarged pair at a speed `c' ∈ (c, c₀)`. Some `Λ ∈ [λ, λ_u]` has
`(Λ − λ)(σ₁ − Λ − λ) > a` (`exists_midRate`), so for `σ < σ₁` close to `σ₁`,
`Λσ − Λ² − 1 − λ(σ − c') > 0`; the KPP barrier `u ≤ Ce^{−Λ(x − (Λ + 1/Λ)t)}` holds since
`Λ ≤ λ_u`. Compare `(u, v)` with the enlarged pair on the moving strip
`{t ≥ T, (c'/2)t ≤ x ≤ c_F T + σ(t − T)}`, `c_F ∈ (max(σ₂, Λ + 1/Λ), σ)`.

## Main statements

* `LiuLiuLam.Internal.PartII.ii_v_invasion`
* `LiuLiuLam.Internal.PartII.ii_u_le_exp`
* `LiuLiuLam.Internal.PartII.ii_middle_zone`
-/

public section

namespace LiuLiuLam.Internal.PartII

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  LiuLiuLam.II LiuLiuLam.Internal LiuLiuLam.Internal.ThmB GirardinLam.Internal

variable {d r a b lu lvp lvm : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- **Invasion of `v` between `σ₂` and `σ₁`.** -/
theorem ii_v_invasion (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (hb₀ : 0 < b) (hb₁ : b < 1)
    (hσ : sigma2 lu ≤ sigma1 d r lvp) (hH : SatisfiesHLambda lu lvp lvm u₀ v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) :
    ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (sigma2 lu + ε) * t < x →
      x < (sigma1 d r lvp - ε) * t → |u t x| + |v t x - 1| ≤ η := by
  intro ε hε η hη
  have hs2 : 0 < sigma2 lu := lt_of_lt_of_le two_pos (two_le_sigma2 hH.2.2.2.2.2.1)
  obtain ⟨κ, hκ, hgood⟩ := ii_v_goodLower hd hr ha₀.le hb₀.le hb₁ hH hsol hσ _ hs2
  obtain ⟨T, hT⟩ := hgood (sigma2 lu + ε / 4) (sigma1 d r lvp - ε / 4) (by linarith)
    (by linarith)
  have hsmall := ii_u_small_ahead hd hr ha₀.le hb₀.le hH hsol
  have key := tendsto_zero_one_of_cone hd hr ha₀.le hb₀.le hH.2.1 hH.2.2.2.1 hsol hκ
    (x₁ := 0) (T := T) (fun t ht x h1 h2 => hT t ht x (by simpa using h1) (by simpa using h2))
    (fun η' hη' => by
      filter_upwards [hsmall (ε / 8) (by positivity) η' hη', eventually_gt_atTop 0]
        with t h ht x h1 _
      refine h x ?_
      have : (sigma2 lu + ε / 8) * t < (sigma2 lu + ε / 4) * t :=
        mul_lt_mul_of_pos_right (by linarith) ht
      linarith)
    (ε / 4) (by positivity) η hη
  filter_upwards [key, eventually_ge_atTop 0] with t h ht x h1 h2
  refine h x ?_ ?_
  · have : (sigma2 lu + ε / 4 + ε / 4) * t ≤ (sigma2 lu + ε) * t :=
      mul_le_mul_of_nonneg_right (by linarith) ht
    linarith
  · have : (sigma1 d r lvp - ε) * t ≤ (sigma1 d r lvp - ε / 4 - ε / 4) * t :=
      mul_le_mul_of_nonneg_right (by linarith) ht
    linarith

/-- **KPP barrier for `u`** at every rate `Λ ∈ (0, λ_u]`:
`u ≤ e^{Λx₀ − Λ(x − (Λ + 1/Λ)t)}`. -/
theorem ii_u_le_exp (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hH : SatisfiesHLambda lu lvp lvm u₀ v₀) (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v)
    {Λ : ℝ} (hΛ : 0 < Λ) (hΛlu : Λ ≤ lu) :
    ∃ x₀ : ℝ, ∀ t, 0 ≤ t → ∀ x, u t x ≤ exp (Λ * x₀ - Λ * (x - (Λ + 1 / Λ) * t)) := by
  obtain ⟨-, hu₀I, -, hv₀I, -, -, -, -, -, hsu, -, -⟩ := hH
  have hmem := lvClassical_mem_Icc hd hr ha hb hu₀I hv₀I hsol
  obtain ⟨hU, -, hUeq, -⟩ := lvClassical_hasC21 hsol
  have hinit := hsol.2.2.2.2.2.1
  obtain ⟨C, hC, hgC⟩ := init_le_of_simExp hΛ hΛlu (fun x => (hu₀I x).2) hsu
  have hbu := exp_ahead (w := u) (D := 1) (ρ := 1) one_pos one_pos hΛ
    hC hU hsol.1 (fun t ht x => ⟨(hmem t ht x).1.1, (hmem t ht x).1.2⟩)
    (fun p hp => by
      have e := hUeq p hp
      have h0 := hmem p.1 (le_of_lt hp.1) p.2
      have h1 : 0 ≤ u p.1 p.2 * (a * v p.1 p.2) := by
        have := h0.1.1; have := h0.2.1; positivity
      nlinarith)
    (fun y => by rw [(hinit y).1]; exact hgC y)
  refine ⟨Real.log (C + 1) / Λ, fun t ht x => ?_⟩
  have e : Λ * (Real.log (C + 1) / Λ) = Real.log (C + 1) := by field_simp
  rw [e, exp_sub, exp_log (by linarith), div_eq_mul_inv, ← exp_neg]
  refine (hbu t ht x).trans ?_
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le

/-- **Theorem 1.3 of part II, the zone `(c₂ + η)t < x < (σ₁ − η)t`**: `(u, v) → (0, 1)`
uniformly on `c₀t < x < (σ₁ − ε)t` for every `c₀ > c₂ = max{c_LLW, ĉ_nlp}`. -/
theorem ii_middle_zone (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b)
    (hb₁ : b < 1) (hσ : sigma2 lu < sigma1 d r lvp) (hH : SatisfiesHLambda lu lvp lvm u₀ v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) :
    ∀ c₀ : ℝ, cHatNlp a (sigma1 d r lvp) lu < c₀ →
      (∃ c' ∈ LiuLiuLam.I.llwSpeeds d r a b, c' < c₀) →
      ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, c₀ * t < x →
        x < (sigma1 d r lvp - ε) * t → |u t x| + |v t x - 1| ≤ η := by
  intro c₀ hN hw ε hε η hη
  have hlu : 0 < lu := hH.2.2.2.2.2.1
  have hmem := lvClassical_mem_Icc hd hr ha₀.le hb₀.le hH.2.1 hH.2.2.2.1 hsol
  have hvinv := ii_v_invasion hd hr ha₀ hb₀ hb₁ hσ.le hH hsol
  have hN2 := lt_of_le_of_lt (two_sqrt_le_cHatNlp ha₀ ha₁ hlu hσ) hN
  have hgvall := fun (c₁ : ℝ) (hc₁ : 0 < c₁) =>
    ii_v_goodLower hd hr ha₀.le hb₀.le hb₁ hH hsol hσ.le c₁ hc₁
  have hbarr := fun (Λ : ℝ) (hΛ : 0 < Λ) (hΛlu : Λ ≤ lu) =>
    ii_u_le_exp hd hr ha₀.le hb₀.le hH hsol hΛ hΛlu
  have hs22 := two_le_sigma2 hlu
  obtain ⟨S, hS⟩ : ∃ S, S = sigma1 d r lvp := ⟨_, rfl⟩
  obtain ⟨s₂, hs₂⟩ : ∃ s₂, s₂ = sigma2 lu := ⟨_, rfl⟩
  rw [← hS] at hvinv hN hσ hgvall ⊢
  rw [← hs₂] at hvinv hs22
  by_cases hc₀s : s₂ < c₀
  · filter_upwards [hvinv (min ε (c₀ - s₂)) (lt_min hε (by linarith)) η hη,
      eventually_ge_atTop 0] with t h ht x hx1 hx2
    apply h x
    · have : (s₂ + min ε (c₀ - s₂)) * t ≤ c₀ * t :=
        mul_le_mul_of_nonneg_right (by linarith [min_le_right ε (c₀ - s₂)]) ht
      linarith
    · have : (S - ε) * t ≤ (S - min ε (c₀ - s₂)) * t :=
        mul_le_mul_of_nonneg_right (by linarith [min_le_left ε (c₀ - s₂)]) ht
      linarith
  push Not at hc₀s
  obtain ⟨c, cp, lm, hc0, hccp, hcpc₀, hcH, hlm0, hlmc, hchar, U, V, hW, hUa, hVm,
    ⟨κ, ξs, hκ, htail⟩, p, q₀, θ, hp, hpη, hq₀, hq₀η, hθ, hUb, hVb, hA₁, hA₂, hB⟩ :=
    exists_midWave hd hr ha₀ ha₁ hb₀ hb₁ hN hN2 hw (show 0 < η / 4 by positivity)
  obtain ⟨Λ, hΛ0, hΛlm, hΛlu, hkey⟩ :=
    exists_midRate ha₀ ha₁ hlu (hs₂ ▸ hσ) hlm0 hlmc hchar hcH
  obtain ⟨σ, σΛ, cF, hΛσΛ, hσs, hσS, hcFs, hcFΛ, hcFσ, hbr⟩ :=
    exists_midExponents ha₀ hlm0 hchar hccp.le (show cp < s₂ by linarith)
      (show s₂ < S by rw [hs₂]; exact hσ) hΛ0 hΛlm hkey
  obtain ⟨ε₂, hε₂⟩ : ∃ ε₂, ε₂ = min (min ((cF - s₂) / 2) ((S - σ) / 2)) ε := ⟨_, rfl⟩
  have hε₂0 : 0 < ε₂ := by rw [hε₂]; exact lt_min (lt_min (by linarith) (by linarith)) hε
  have hε₂a : ε₂ ≤ (cF - s₂) / 2 := by
    rw [hε₂]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hε₂b : ε₂ ≤ (S - σ) / 2 := by
    rw [hε₂]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hε₂c : ε₂ ≤ ε := by rw [hε₂]; exact min_le_right _ _
  -- facts on the wave
  have hab : 0 < 1 - a * b := by nlinarith
  have hk₁ : lvUStar a b = (1 - a) / (1 - a * b) := by
    rw [lvUStar, ite_eq_right (not_le.2 hb₁)]
  have hk₂ : lvVStar a b = (1 - b) / (1 - a * b) := by
    rw [lvVStar, ite_eq_right (not_le.2 hb₁)]
  have hk₁0 : 0 < (1 - a) / (1 - a * b) := div_pos (by linarith) hab
  have hUbot := hW.2.2.2.2.1
  have hVbot := hW.2.2.2.2.2.1
  rw [hk₁] at hUbot
  rw [hk₂] at hVbot
  obtain ⟨g, ξ₁, ξ₂, Ξ, hg0, hξ₁, hξ₂, hΞ⟩ := PartI.midWave_limits hUbot hVbot
    hW.2.2.2.2.2.2.1 hW.2.2.2.2.2.2.2 hk₁0 hq₀ hθ hp hη
  obtain ⟨k, hk0, hk⟩ := exists_exp_lower_of_antitone hUa hκ hlm0.le htail (min ξ₁ ξ₂)
  -- the cone bounds
  obtain ⟨e, he⟩ : ∃ e, e = min g (p / 2) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; exact lt_min hg0 (by linarith)
  have heg : e ≤ g := by rw [he]; exact min_le_left _ _
  have hep : e ≤ p / 2 := by rw [he]; exact min_le_right _ _
  have hcp0 : 0 < cp := by linarith
  obtain ⟨κv, hκv, hgv⟩ := hgvall (cp / 4) (by positivity)
  obtain ⟨hlv, huu⟩ := PartI.coexist_bounds_v hd hr ha₀ ha₁ hb₀ hb₁ hH.2.1 hH.2.2.2.1 hsol
    hκv hgv e he0
  obtain ⟨T₂, hT₂⟩ := hlv (cp / 2) cF (by linarith) (by linarith)
  obtain ⟨T₃, hT₃⟩ := huu (cp / 2) cF (by linarith) (by linarith)
  -- the barriers
  obtain ⟨x₀, hx₀⟩ := hbarr Λ hΛ0 hΛlu
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hvinv ε₂ hε₂0 e he0)
  have h1Λ : Λ + 1 / Λ = σΛ := by
    have : 1 / Λ = σΛ - Λ := by
      rw [div_eq_iff hΛ0.ne']; linear_combination (-1 : ℝ) * hΛσΛ
    linarith
  have hbar : ∀ t, 0 ≤ t → ∀ x, u t x ≤ exp (Λ * x₀ - Λ * (x - σΛ * t)) := by
    intro t ht x
    have := hx₀ t ht x
    rwa [h1Λ] at this
  -- the time `T`
  obtain ⟨T, hT⟩ : ∃ T, T = max (max (max T₁ 1) (max T₂ T₃))
      (max ((Λ * x₀ - Real.log k + (Λ - lm) * |min ξ₁ ξ₂|) / (Λ * (cF - σΛ)))
        (max ((|min ξ₁ ξ₂| + 1) / (cF - s₂ - ε₂)) ((|min ξ₁ ξ₂| + 1) / (cF - cp / 2)))) :=
    ⟨_, rfl⟩
  have hT1 : 1 ≤ T := by
    rw [hT]; exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hTT₁ : T₁ ≤ T := by
    rw [hT]; exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hTT₂ : T₂ ≤ T := by
    rw [hT]; exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hTT₃ : T₃ ≤ T := by
    rw [hT]; exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hTa : Λ * x₀ - Real.log k + (Λ - lm) * |min ξ₁ ξ₂| ≤ Λ * (cF - σΛ) * T := by
    have hpos : 0 < Λ * (cF - σΛ) := mul_pos hΛ0 (by linarith)
    have h : (Λ * x₀ - Real.log k + (Λ - lm) * |min ξ₁ ξ₂|) / (Λ * (cF - σΛ)) ≤ T := by
      rw [hT]; exact (le_max_left _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ hpos] at h
    linarith
  have hTb : |min ξ₁ ξ₂| + 1 ≤ (cF - s₂ - ε₂) * T := by
    have hpos : 0 < cF - s₂ - ε₂ := by linarith
    have h : (|min ξ₁ ξ₂| + 1) / (cF - s₂ - ε₂) ≤ T := by
      rw [hT]
      exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    rw [div_le_iff₀ hpos] at h
    linarith
  have hTc : |min ξ₁ ξ₂| + 1 ≤ (cF - cp / 2) * T := by
    have hpos : 0 < cF - cp / 2 := by linarith
    have h : (|min ξ₁ ξ₂| + 1) / (cF - cp / 2) ≤ T := by
      rw [hT]
      exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    rw [div_le_iff₀ hpos] at h
    linarith
  have hT0 : 0 < T := by linarith
  -- the comparison
  have hcomp := midZone_compare hd hr ha₀.le hb₀.le hH.2.1 hH.2.2.2.1 hsol hW.1 hW.2.1
    hq₀.le hθ.le hUb hVb hA₁ hA₂ hB (s := s₂) (S := S) (cL := cp / 2)
    (k₁ := (1 - a) / (1 - a * b)) (k₂ := (1 - b) / (1 - a * b)) hT0 (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hΛσΛ hbr hTa hTb
    hTc hbar hk0 hk (min_le_left _ _) (min_le_right _ _) hξ₁ hξ₂ heg hep hp.le hk₁0.le
    (fun t ht x hx1 hx2 => ⟨hT₃ t (hTT₃.trans ht) x hx1 hx2, hT₂ t (hTT₂.trans ht) x hx1 hx2⟩)
    (fun t ht x hx1 hx2 => hT₁ t (hTT₁.trans ht) x hx1 hx2)
  -- conclusion
  filter_upwards [eventually_ge_atTop T,
    eventually_ge_atTop ((Ξ + (cF - cp) * T) / (c₀ - cp))] with t ht htΞ x hx1 hx2
  have ht0 : 0 ≤ t := by linarith
  obtain ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩ := hmem t ht0 x
  rw [abs_of_nonneg hu0, abs_of_nonpos (by linarith)]
  by_cases hxX : x ≤ cF * T + σ * (t - T)
  · have hxX₁ : cp / 2 * t ≤ x := by
      have : cp / 2 * t ≤ c₀ * t := mul_le_mul_of_nonneg_right (by linarith) ht0
      linarith
    obtain ⟨h1, h2⟩ := hcomp t ht x hxX₁ hxX
    have hξ : Ξ ≤ x - cp * t - (cF - cp) * T := by
      rw [div_le_iff₀ (by linarith)] at htΞ
      linarith
    obtain ⟨hUΞ, hVΞ⟩ := hΞ _ hξ
    have hu' : u t x ≤ η / 4 + η / 4 := h1.trans ((min_le_left _ _).trans (by linarith))
    linarith
  · push Not at hxX
    have hl : (s₂ + ε₂) * t < x := by
      have h2 := mul_nonneg (show 0 ≤ σ - s₂ - ε₂ by linarith) (show 0 ≤ t - T by linarith)
      have : 0 ≤ |min ξ₁ ξ₂| := abs_nonneg _
      linarith
    have hr' : x < (S - ε₂) * t := by
      have : (S - ε) * t ≤ (S - ε₂) * t := mul_le_mul_of_nonneg_right (by linarith) ht0
      linarith
    have hv := hT₁ t (hTT₁.trans ht) x hl hr'
    rw [abs_of_nonneg hu0, abs_of_nonpos (by linarith)] at hv
    linarith

end LiuLiuLam.Internal.PartII

end
