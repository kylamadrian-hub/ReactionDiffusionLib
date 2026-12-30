/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.IsLVClassicalSolution
public import ReactionDiffusionLib.Papers.LiuLiuLam.I.LlwTildeSpeeds
public import ReactionDiffusionLib.Papers.LiuLiuLam.I.SatisfiesHInfty
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ILeft
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ISwap
import ReactionDiffusionLib.Competition.ExistsMinimalLVWaveSpeed
import ReactionDiffusionLib.Papers.GirardinLam.Internal.LVComparison

/-!
# The left zone of Theorems 1.3 and 1.4

Q. Liu, S. Liu, K.-Y. Lam I, Theorems 1.3 and 1.4, last assertion: if `c₋ < c₃`, i.e. some
nonnegative wave `(k₁, k₂) → (1, 0)` has speed `c' < −c₋`, then `(u, v) → (1, 0)` uniformly on
`x < c₋t`, provided `(u, v) → (k₁, k₂)` uniformly on the cones `−σt ≤ x ≤ 0`.

Route: exchange the species (`lvClassical_swap`); in the exchanged variables the strictly
monotone wave of the minimal speed `c⋆ ≤ c'/√(dr)` gives an enlarged pair travelling at a speed
`c̃ ∈ (c⋆, −c₋/√(dr))`, and `enlargedPair_decay` shows `v → 0` on `x ≤ γt` for some `γ > c₋`;
then `u → 1` there (`u_ge_of_v_small`).
-/

public section

namespace LiuLiuLam.Internal.PartI

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  GirardinLam.Internal

variable {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- **The left zone** (Theorems 1.3 and 1.4 of part I, last assertion). If `(u, v) → (k₁, k₂)`
uniformly on every cone `−σt ≤ x ≤ 0` and some nonnegative wave `(k₁, k₂) → (1, 0)` has speed
`c' < −c₋`, then `|u − 1| + |v| → 0` uniformly on `x < c₋t`. -/
theorem left_zone (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b)
    (hb₁ : b < 1) (hH : LiuLiuLam.I.SatisfiesHInfty u₀ v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v)
    (hcone : ∀ σ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ T : ℝ, ∀ t, T ≤ t → ∀ x, -(σ * t) ≤ x → x ≤ 0 →
      v t x ≤ (1 - b) / (1 - a * b) + ε ∧ (1 - a) / (1 - a * b) - ε ≤ u t x) :
    ∀ cm : ℝ, (∃ c' ∈ LiuLiuLam.I.llwTildeSpeeds d r a b, c' < -cm) →
      ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, x < cm * t → |u t x - 1| + |v t x| ≤ η := by
  obtain ⟨-, hu₀I, -, hv₀I, ⟨θ₀, hθ₀, -, -, hθ, -⟩, -, hsupp⟩ := hH
  intro cm ⟨c', hc'W, hc'lt⟩ η hη
  have hsol' := lvClassical_swap hd hr hsol
  have hs0 : 0 < Real.sqrt (d / r) := Real.sqrt_pos.2 (div_pos hd hr)
  set q := Real.sqrt (d * r) with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 (mul_pos hd hr)
  have hsr : Real.sqrt (d / r) * r = q := sqrt_div_mul hd hr
  generalize Real.sqrt (d / r) = s at hsol' hs0 hsr
  -- the exchanged data lie in `[0, 1]`
  have hu₀I' : ∀ y, v₀ (-(s * y)) ∈ Icc (0 : ℝ) 1 := fun y => hv₀I _
  have hv₀I' : ∀ y, u₀ (-(s * y)) ∈ Icc (0 : ℝ) 1 := fun y => hu₀I _
  -- a strictly monotone wave of the exchanged system
  obtain ⟨cS, hcS, -, hex, hmin⟩ := exists_minimal_lvWave_speed (d := 1 / d) (r := 1 / r)
    (a := b) (b := a) (by positivity) (by positivity) hb₀ hb₁ ha₀
  obtain ⟨U₁, V₁, hw₁, hn₁⟩ := exists_wave_of_mem_llwTildeSpeeds hd hr ha₁ hc'W
  have hcSc : cS ≤ c' / q := hmin _ U₁ V₁ hw₁ hn₁
  obtain ⟨U, V, hw, -, hmono⟩ := hex cS le_rfl
  have hcS0 : 0 < cS := lt_of_lt_of_le (by
    have := Real.sqrt_pos.2 (sub_pos.2 hb₁); linarith) hcS
  set g := -cm / q - cS with hgdef
  have hg : 0 < g := by
    have : c' / q < -cm / q := div_lt_div_of_pos_right hc'lt hq0
    linarith
  -- hypotheses of `enlargedPair_decay` for the exchanged solution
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
  obtain ⟨R, hR⟩ := v_le_exp_left hd hr ha₀.le hb₀.le hu₀I hv₀I hsol hsupp
  have hexp' : ∀ Λ > (0 : ℝ), ∃ C S : ℝ, 0 ≤ C ∧ ∀ τ, 0 ≤ τ → ∀ y,
      v (τ / r) (-(s * y)) ≤ C * exp (-(Λ * (y - S * τ))) := by
    intro Λ hΛ
    have hμ : 0 < Λ / s := div_pos hΛ hs0
    refine ⟨exp (Λ / s * R), (d * (Λ / s) + r / (Λ / s)) / (r * s), (exp_pos _).le,
      fun τ hτ y => ?_⟩
    refine (hR (Λ / s) hμ (τ / r) (div_nonneg hτ hr.le) (-(s * y))).trans_eq ?_
    congr 2
    field_simp
    ring
  have hfar' : ∀ p > (0 : ℝ), ∃ σ₀ T₀ : ℝ, ∀ τ, T₀ ≤ τ → ∀ y, σ₀ * τ ≤ y →
      1 - p ≤ u (τ / r) (-(s * y)) := by
    intro p hp
    obtain ⟨T, hT⟩ := u_far_left hd hr ha₀ ha₁ hb₀.le hu₀I hv₀I hsol hsupp hθ₀
      (fun x hx => (hθ x hx).1) p hp
    refine ⟨(d + r + 2) / (r * s), r * T, fun τ hτ y hy => hT (τ / r) ?_ _ ?_⟩
    · rw [le_div_iff₀ hr]; linarith [mul_comm r T]
    · have h1 : s * ((d + r + 2) / (r * s) * τ) ≤ s * y := mul_le_mul_of_nonneg_left hy hs0.le
      have h2 : s * ((d + r + 2) / (r * s) * τ) = (d + r + 2) * (τ / r) := by field_simp
      linarith
  have hdec := enlargedPair_decay (by positivity : (0 : ℝ) < 1 / d)
    (by positivity : (0 : ℝ) < 1 / r) hb₀ hb₁ ha₀ ha₁ hu₀I' hv₀I' hsol' hw hmono hcS0
    (show cS < cS + g / 3 by linarith) hcone' hexp' hfar' (g / 3) (by positivity)
  -- back to the original variables: `v → 0` on `x ≤ γ₁t`
  set γ₁ := -(q * (cS + g / 3 + g / 3)) with hγ₁
  have hγ₁0 : γ₁ ≤ 0 := by
    have := mul_pos hq0 (show 0 < cS + g / 3 + g / 3 by linarith)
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
      have e3 : (cS + g / 3 + g / 3) * (r * t) * s = -(γ₁ * t) := by
        rw [hγ₁, ← hsr]; ring
      linarith
  obtain ⟨T₂, hT₂⟩ := u_ge_of_v_small hd hr ha₀ ha₁ hb₀.le hu₀I hv₀I hsol hθ₀
    (fun x hx => (hθ x hx).1) hγ₁0 hv (η / 2) (half_pos hη) (γ₁ - cm)
    (by rw [hγcm]; positivity)
  obtain ⟨T₃, hT₃⟩ := hv (η / 2) (half_pos hη)
  filter_upwards [eventually_ge_atTop (max (max T₂ T₃) 0)] with t ht x hx
  have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
  have hcmγ : cm * t ≤ γ₁ * t := mul_le_mul_of_nonneg_right
    (by have := mul_pos hq0 hg; linarith [hγcm]) ht0
  have h1 := hT₂ t ((le_max_left _ _).trans ((le_max_left _ _).trans ht)) x
    (by rw [sub_sub_cancel]; linarith)
  have h2 := hT₃ t ((le_max_right _ _).trans ((le_max_left _ _).trans ht)) x (by linarith)
  have hm := lvClassical_mem_Icc hd hr ha₀.le hb₀.le hu₀I hv₀I hsol t ht0 x
  rw [abs_of_nonpos (by linarith [hm.1.2]), abs_of_nonneg hm.2.1]
  linarith

end LiuLiuLam.Internal.PartI

end
