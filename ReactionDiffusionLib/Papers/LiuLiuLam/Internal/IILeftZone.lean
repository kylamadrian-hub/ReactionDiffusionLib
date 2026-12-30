/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.IsLVClassicalSolution
public import ReactionDiffusionLib.Papers.LiuLiuLam.I.LlwTildeSpeeds
public import ReactionDiffusionLib.Papers.LiuLiuLam.II.SatisfiesHLambda
public import ReactionDiffusionLib.Papers.LiuLiuLam.II.Sigma3
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IILeft
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ILeft
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ISwap
import ReactionDiffusionLib.Papers.GirardinLam.Internal.LVComparison

/-!
# The left zone of Theorems 1.3 and 1.5 of part II

Q. Liu, S. Liu, K.-Y. Lam II, Theorems 1.3 and 1.5, last assertion: if `c₋ < c₃`, i.e.
`σ₃ < −c₋` and some nonnegative wave `(k₁, k₂) → (1, 0)` has speed `c' < −c₋`, then
`(u, v) → (1, 0)` uniformly on `x < c₋t`, provided `(u, v) → (k₁, k₂)` uniformly on the cones
`−σt ≤ x ≤ 0`.

Route: exchange the species (`lvClassical_swap`). In the exchanged variables a strictly monotone
wave of a speed `c ∈ (σ₃/√(dr), −c₋/√(dr))` decays at the rate `λ`, the smaller root of
`λ² − cλ + 1 − b = 0`, and `c > σ₃/√(dr)` makes `λ/√(d/r) < min(λ_v⁻, √(r(1 − b)/d))`, so the
exchanged data lie below the wave far ahead (`v_le_exp_left_of_simExp`). The enlarged pair
of this wave (`slowPair_decay`) gives `v → 0` on `x ≤ γt` for some `γ > c₋`; then `u → 1` there
(`u_ge_of_v_small`).
-/

public section

namespace LiuLiuLam.Internal.PartII

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  GirardinLam.Internal LiuLiuLam.Internal.PartI

variable {d r a b lu lvp lvm : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- **The left zone** (Theorems 1.3 and 1.5 of part II, last assertion). If `(u, v) → (k₁, k₂)`
uniformly on every cone `−σt ≤ x ≤ 0`, `σ₃ < −c₋` and some nonnegative wave
`(k₁, k₂) → (1, 0)` has speed `c' < −c₋`, then `|u − 1| + |v| → 0` uniformly on `x < c₋t`. -/
theorem ii_left_zone (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b)
    (hb₁ : b < 1) (hH : LiuLiuLam.II.SatisfiesHLambda lu lvp lvm u₀ v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v)
    (hcone : ∀ σ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ T : ℝ, ∀ t, T ≤ t → ∀ x, -(σ * t) ≤ x → x ≤ 0 →
      v t x ≤ (1 - b) / (1 - a * b) + ε ∧ (1 - a) / (1 - a * b) - ε ≤ u t x) :
    ∀ cm : ℝ, LiuLiuLam.II.sigma3 d r b lvm < -cm →
      (∃ c' ∈ LiuLiuLam.I.llwTildeSpeeds d r a b, c' < -cm) →
      ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, x < cm * t → |u t x - 1| + |v t x| ≤ η := by
  obtain ⟨-, hu₀I, -, hv₀I, -, -, -, hlvm, ⟨θ₀, hθ₀, hθ⟩, -, hbot, -⟩ := hH
  intro cm hσ ⟨c', hc'W, hc'lt⟩ η hη
  have hsol' := lvClassical_swap hd hr hsol
  have hs0 : 0 < Real.sqrt (d / r) := Real.sqrt_pos.2 (div_pos hd hr)
  set q := Real.sqrt (d * r) with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 (mul_pos hd hr)
  have hsr : Real.sqrt (d / r) * r = q := sqrt_div_mul hd hr
  have hss : Real.sqrt (d / r) ^ 2 = d / r := Real.sq_sqrt (div_pos hd hr).le
  generalize Real.sqrt (d / r) = s at hsol' hs0 hsr hss
  have hs2r : s ^ 2 * r = d := by rw [hss]; field_simp
  -- the exchanged data lie in `[0, 1]`
  have hu₀I' : ∀ y, v₀ (-(s * y)) ∈ Icc (0 : ℝ) 1 := fun y => hv₀I _
  have hv₀I' : ∀ y, u₀ (-(s * y)) ∈ Icc (0 : ℝ) 1 := fun y => hu₀I _
  -- a slow-tail wave of the exchanged system at a speed `c ∈ (σ₃/q, −c₋/q)`
  obtain ⟨U₁, V₁, hw₁, hn₁⟩ := exists_wave_of_mem_llwTildeSpeeds hd hr ha₁ hc'W
  have hc'q : c' / q < -cm / q := div_lt_div_of_pos_right hc'lt hq0
  have hσq : LiuLiuLam.II.sigma3 d r b lvm / q < -cm / q := div_lt_div_of_pos_right hσ hq0
  obtain ⟨c, lam, hcM, hcc₀, hc0, hlam0, hchar, h2lam, U, V, hw, hmono, -, htail⟩ :=
    exists_slowWave (d := 1 / d) (r := 1 / r) (a := b) (b := a) (by positivity)
      (by positivity) hb₀ hb₁ ha₀ ha₁ hσq ⟨_, U₁, V₁, hw₁, hn₁, hc'q⟩
  -- the tail rate is below the data rate: `λ < s·min(λ_v⁻, √(r(1 − b)/d))`
  set m := min lvm (Real.sqrt (r * (1 - b) / d)) with hm
  have hm0 : 0 < m := lt_min hlvm (Real.sqrt_pos.2 (div_pos (mul_pos hr (by linarith)) hd))
  have hσ3 : LiuLiuLam.II.sigma3 d r b lvm = d * m + r * (1 - b) / m := rfl
  have hqc : LiuLiuLam.II.sigma3 d r b lvm < c * q := (div_lt_iff₀ hq0).1 hcM
  have hP : (s * m) ^ 2 - c * (s * m) + (1 - b) < 0 := by
    have e0 : m * (d * m + r * (1 - b) / m) = d * m ^ 2 + r * (1 - b) := by
      field_simp
    have e1 : r * ((s * m) ^ 2 - c * (s * m) + (1 - b)) =
        d * m ^ 2 + r * (1 - b) - (s * r) * c * m := by
      linear_combination m ^ 2 * hs2r
    rw [hsr] at e1
    have h1 : r * ((s * m) ^ 2 - c * (s * m) + (1 - b)) < 0 := by
      rw [e1, ← e0, ← hσ3]
      nlinarith [mul_pos hm0 (sub_pos.2 hqc)]
    refine lt_of_not_ge fun h => ?_
    linarith [mul_nonneg hr.le h]
  have hlt : lam < s * m := by
    refine lt_of_not_ge fun h => ?_
    nlinarith [mul_nonneg (sub_nonneg.2 h) (by linarith : (0 : ℝ) ≤ c - s * m - lam)]
  have hμ : lam / s ≤ lvm :=
    ((div_lt_iff₀ hs0).2 (by linarith [mul_comm m s])).le.trans (min_le_left _ _)
  set g := -cm / q - c with hgdef
  have hg : 0 < g := by linarith
  -- hypotheses of `slowPair_decay` for the exchanged solution
  have hcone' : ∀ σ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ T : ℝ, ∀ τ, T ≤ τ → ∀ y, 0 ≤ y →
      y ≤ σ * τ → v (τ / r) (-(s * y)) ≤ lvUStar b a + ε ∧
        lvVStar b a - ε ≤ u (τ / r) (-(s * y)) := by
    intro σ hσ ε hε
    obtain ⟨T, hT⟩ := hcone (q * σ) (by positivity) ε hε
    refine ⟨r * T, fun τ hτ y hy0 hyσ => ?_⟩
    rw [lvUStar_swap ha₁, lvVStar_swap ha₁]
    have hτr : T ≤ τ / r := by rw [le_div_iff₀ hr]; linarith [mul_comm r T]
    refine hT (τ / r) hτr _ ?_ ?_
    · have h1 : s * y ≤ s * (σ * τ) := mul_le_mul_of_nonneg_left hyσ hs0.le
      have h2 : s * (σ * τ) = q * σ * (τ / r) := by rw [← hsr]; field_simp
      linarith
    · have := mul_nonneg hs0.le hy0
      linarith
  have hexp' : ∃ C S : ℝ, 0 ≤ C ∧ ∀ τ, 0 ≤ τ → ∀ y,
      v (τ / r) (-(s * y)) ≤ C * exp (-(lam * (y - S * τ))) := by
    obtain ⟨C, hC, hR⟩ := v_le_exp_left_of_simExp hd hr ha₀.le hb₀.le hu₀I hv₀I hsol hbot
      (div_pos hlam0 hs0) hμ
    refine ⟨C, (d * (lam / s) + r / (lam / s)) / (r * s), hC, fun τ hτ y => ?_⟩
    refine (hR (τ / r) (div_nonneg hτ hr.le) (-(s * y))).trans_eq ?_
    congr 2
    field_simp
    ring
  obtain ⟨γ, hγ, hv0⟩ := v_small_far_left_of_simExp hd hr ha₀.le hb₀.le hu₀I hv₀I hsol hlvm hbot
  have hfar' : ∀ p > (0 : ℝ), ∃ σ₀ T₀ : ℝ, ∀ τ, T₀ ≤ τ → ∀ y, σ₀ * τ ≤ y →
      1 - p ≤ u (τ / r) (-(s * y)) := by
    intro p hp
    obtain ⟨T, hT⟩ := u_ge_of_v_small hd hr ha₀ ha₁ hb₀.le hu₀I hv₀I hsol hθ₀ hθ hγ hv0 p hp
      1 one_pos
    refine ⟨(1 - γ) / (r * s), r * T, fun τ hτ y hy => hT (τ / r) ?_ _ ?_⟩
    · rw [le_div_iff₀ hr]; linarith [mul_comm r T]
    · have h1 : s * ((1 - γ) / (r * s) * τ) ≤ s * y := mul_le_mul_of_nonneg_left hy hs0.le
      have h2 : s * ((1 - γ) / (r * s) * τ) = (1 - γ) * (τ / r) := by field_simp
      have h3 : (γ - 1) * (τ / r) = -((1 - γ) * (τ / r)) := by ring
      linarith
  have hdec := slowPair_decay (by positivity : (0 : ℝ) < 1 / d)
    (by positivity : (0 : ℝ) < 1 / r) hb₀ hb₁ ha₀ ha₁ hu₀I' hv₀I' hsol' hw hmono hc0
    (show c < c + g / 3 by linarith) hlam0 htail hcone' hexp' hfar' (g / 3) (by positivity)
  -- back to the original variables: `v → 0` on `x ≤ γ₁t`
  set γ₁ := -(q * (c + g / 3 + g / 3)) with hγ₁
  have hγ₁0 : γ₁ ≤ 0 := by
    have := mul_pos hq0 (show 0 < c + g / 3 + g / 3 by linarith)
    linarith
  have hγcm : γ₁ - cm = q * g / 3 := by
    rw [hγ₁, hgdef]
    field_simp
    ring
  have hv : ∀ δ > (0 : ℝ), ∃ T : ℝ, ∀ t, T ≤ t → ∀ x, x ≤ γ₁ * t → v t x ≤ δ := by
    intro δ hδ
    obtain ⟨T, hT⟩ := hdec δ hδ
    refine ⟨T / r, fun t ht x hx => ?_⟩
    have h1 := hT (r * t) (by rwa [div_le_iff₀ hr, mul_comm] at ht) (-x / s) ?_
    · have e1 : r * t / r = t := by field_simp
      have e2 : -(s * (-x / s)) = x := by field_simp
      rwa [e1, e2] at h1
    · rw [le_div_iff₀ hs0]
      have e3 : (c + g / 3 + g / 3) * (r * t) * s = -(γ₁ * t) := by
        rw [hγ₁, ← hsr]; ring
      linarith
  obtain ⟨T₂, hT₂⟩ := u_ge_of_v_small hd hr ha₀ ha₁ hb₀.le hu₀I hv₀I hsol hθ₀ hθ hγ₁0 hv
    (η / 2) (half_pos hη) (γ₁ - cm) (by rw [hγcm]; positivity)
  obtain ⟨T₃, hT₃⟩ := hv (η / 2) (half_pos hη)
  filter_upwards [eventually_ge_atTop (max (max T₂ T₃) 0)] with t ht x hx
  have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
  have hcmγ : cm * t ≤ γ₁ * t := mul_le_mul_of_nonneg_right
    (by have := mul_pos hq0 hg; linarith [hγcm]) ht0
  have h1 := hT₂ t ((le_max_left _ _).trans ((le_max_left _ _).trans ht)) x
    (by rw [sub_sub_cancel]; linarith)
  have h2 := hT₃ t ((le_max_right _ _).trans ((le_max_left _ _).trans ht)) x (by linarith)
  have hm' := lvClassical_mem_Icc hd hr ha₀.le hb₀.le hu₀I hv₀I hsol t ht0 x
  rw [abs_of_nonpos (by linarith [hm'.1.2]), abs_of_nonneg hm'.2.1]
  linarith

end LiuLiuLam.Internal.PartII

end
