/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.I.LlwSpeeds
public import ReactionDiffusionLib.LVTravelingWaves.IsLVTravelingWave
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IPair
import ReactionDiffusionLib.LVTravelingWaves.FasterWaveExistence
import ReactionDiffusionLib.LVTravelingWaves.StrictMonoOfMonotoneWave
import ReactionDiffusionLib.Competition.ExistsMinimalLVWaveSpeed

/-!
# A slow-tail wave and its enlarged pair above a given speed (weak competition)

Tool for Q. Liu, S. Liu, K.-Y. Lam II, Theorem 1.3 (the zone where `(u, v) → (0, 1)`). Let
`0 < a, b < 1`, and let `c₀ > max(ĉ, 2√(1 − a))` be larger than some speed of a nonnegative wave
`(k₁, k₂) → (0, 1)`. Then there are speeds `0 < c < c' < c₀` with `c > ĉ` and a strictly
monotone wave `(U, V)` of speed `c` whose `U`-component decays at the slow rate `λ = λ₋(c)`,
the smaller root of `λ² − cλ + 1 − a = 0`, together with the constants `p, q₀, θ` of the
enlarged pair `(min(U + q₀, (1 + θ)U), V − p)` at speed `c'`.

## Main statements

* `LiuLiuLam.Internal.PartII.exists_midWave`
-/

public section

namespace LiuLiuLam.Internal.PartII

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.LV
  LiuLiuLam.Internal.PartI

/-- **Wave data for the middle zone** (any threshold `ĉ` below `c₀`). -/
theorem exists_midWave {d r a b c₀ cH η : ℝ} (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a)
    (ha₁ : a < 1) (hb₀ : 0 < b) (hb₁ : b < 1) (hN : cH < c₀)
    (hN2 : 2 * Real.sqrt (1 - a) < c₀)
    (hw : ∃ c' ∈ LiuLiuLam.I.llwSpeeds d r a b, c' < c₀) (hη : 0 < η) :
    ∃ c c' lam : ℝ, 0 < c ∧ c < c' ∧ c' < c₀ ∧ cH < c ∧ 0 < lam ∧ 2 * lam < c ∧
      lam ^ 2 - c * lam + (1 - a) = 0 ∧
      ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c U V ∧ Antitone U ∧ Monotone V ∧
        (∃ κ ξs : ℝ, 0 < κ ∧ ∀ ξ, ξs ≤ ξ → κ * exp (-(lam * ξ)) ≤ U ξ) ∧
        ∃ p q₀ θ : ℝ, 0 < p ∧ p ≤ η ∧ 0 < q₀ ∧ q₀ ≤ η ∧ 0 < θ ∧
          (∀ ξ, 0 < U ξ ∧ U ξ + q₀ ≤ 1) ∧ (∀ ξ, p < V ξ ∧ V ξ ≤ 1) ∧
          (∀ ξ, q₀ ≤ θ * U ξ → deriv (deriv U) ξ + c' * deriv U ξ +
              (U ξ + q₀) * (1 - (U ξ + q₀) - a * (V ξ - p)) ≤ 0) ∧
          (∀ ξ, θ * U ξ ≤ q₀ → (1 + θ) * deriv (deriv U) ξ + c' * ((1 + θ) * deriv U ξ) +
              (1 + θ) * U ξ * (1 - (1 + θ) * U ξ - a * (V ξ - p)) ≤ 0) ∧
          (∀ ξ, 0 ≤ d * deriv (deriv V) ξ + c' * deriv V ξ +
              r * (V ξ - p) * (1 - (V ξ - p) - b * min (U ξ + q₀) ((1 + θ) * U ξ))) := by
  obtain ⟨c₁, ⟨U₁, V₁, hW₁, hn₁⟩, hc₁c₀⟩ := hw
  obtain ⟨cS, hcS1, -, hex, hmin⟩ :=
    ReactionDiffusionLib.Competition.exists_minimal_lvWave_speed hd hr ha₀ ha₁ hb₀
  have hcSc₁ := hmin c₁ U₁ V₁ hW₁ hn₁
  obtain ⟨U₀, V₀, hW₀, -, hmono₀⟩ := hex cS le_rfl
  have hsa0 : 0 < Real.sqrt (1 - a) := Real.sqrt_pos.2 (by linarith)
  have hsa2 : Real.sqrt (1 - a) ^ 2 = 1 - a := Real.sq_sqrt (by linarith)
  set M := max cS (max cH (2 * Real.sqrt (1 - a))) with hM
  have hMc₀ : M < c₀ := max_lt (by linarith) (max_lt hN hN2)
  set c := (M + c₀) / 2 with hc
  have hcS : cS < c := by rw [hc]; linarith [le_max_left cS (max cH (2 * Real.sqrt (1 - a)))]
  have hMl : max cH (2 * Real.sqrt (1 - a)) ≤ M := le_max_right _ _
  have hcN : cH < c := by rw [hc]; linarith [le_max_left cH (2 * Real.sqrt (1 - a))]
  have hc2 : 2 * Real.sqrt (1 - a) < c := by
    rw [hc]; linarith [le_max_right cH (2 * Real.sqrt (1 - a))]
  have hcc₀ : c < c₀ := by rw [hc]; linarith
  have hc0 : 0 < c := by linarith
  have hdisc : 0 < c ^ 2 - 4 * (1 - a) := by
    have h2 := pow_lt_pow_left₀ hc2 (by positivity) (two_ne_zero)
    have e : (2 * Real.sqrt (1 - a)) ^ 2 = 4 * (1 - a) := by rw [mul_pow, hsa2]; ring
    linarith
  set q := Real.sqrt (c ^ 2 - 4 * (1 - a)) with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 hdisc
  have hq2 : q ^ 2 = c ^ 2 - 4 * (1 - a) := Real.sq_sqrt hdisc.le
  have hqc : q < c := by
    have h1 : q ^ 2 < c ^ 2 := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 hc0.le h1
  set lam := (c - q) / 2 with hlam
  set Lam := (c + q) / 2 with hLam
  have hlam0 : 0 < lam := by rw [hlam]; linarith
  have hsum : lam + Lam = c := by rw [hlam, hLam]; ring
  have hprod : lam * Lam = 1 - a := by rw [hlam, hLam]; linear_combination (-1 / 4 : ℝ) * hq2
  have hlL : lam < Lam := by rw [hlam, hLam]; linarith
  have hchar : lam ^ 2 - c * lam + (1 - a) = 0 := by
    rw [← hprod, ← hsum]; ring
  obtain ⟨β₀, hbβ, -, hall⟩ :=
    exists_fasterWave_of_lt_one hd hr ha₀ ha₁ hb₀ hb₁ hcS hsum hprod hlam0 hlL hW₀ hmono₀
  obtain ⟨U, V, hW, hUa, hVm, -, κ, C, ξs, hκ, htail⟩ := hall b le_rfl hbβ.le
  have hmono := lvWave_deriv_strict_of_monotone hd hr ha₀.le ha₁ hb₀ hW hUa hVm
  set c' := (c + c₀) / 2 with hc'
  obtain ⟨p, q₀, θ, hp, hpη, hq₀, hq₀η, hθ, -, -, hUb, hVb, hA₁, hA₂, hB⟩ :=
    exists_enlargedPair (c' := c') hr ha₀ ha₁ hb₀ hb₁ hW hmono hc0 (by rw [hc']; linarith) hη
  exact ⟨c, c', lam, hc0, by rw [hc']; linarith, by rw [hc']; linarith, hcN, hlam0,
    by rw [hlam]; linarith, hchar, U, V, hW, hUa, hVm,
    ⟨κ, ξs, hκ, fun ξ hξ => (htail ξ hξ).1⟩,
    p, q₀, θ, hp, hpη, hq₀, hq₀η, hθ, hUb, hVb, hA₁, hA₂, hB⟩

end LiuLiuLam.Internal.PartII

end
