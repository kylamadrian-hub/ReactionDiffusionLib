/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.BerestyckiFangForcedWaves.ProfileUniquenessFamily

/-!
# Calculus for forced profiles of a continuous environment

For a continuous environment `g`, a forced profile `U` (`IsForcedProfile`) and `V = e^y U`:
* `IsForcedSol.hasDerivAt_deriv`: `U'` is differentiable, `U'' = −2U' − U(g − U)`;
* `hasDerivAt_exp_mul`, `hasDerivAt_exp_mul_add_deriv`: `V' = e^y (U + U')` and
  `V'' = e^y U (1 − g + U)`;
* `IsForcedProfile.bounds`: `0 < U ≤ C` and `|U'| ≤ K`;
* `tendsto_exp_mul_add_deriv_atBot`: `V' → 0` at `−∞`, hence `V' > 0`
  (`IsForcedProfile.exp_mul_add_deriv_pos`), and `(e^y (U₂ − U₁))' > 0` for strictly ordered
  profiles (`exp_mul_sub_deriv_pos_of_lt`).
-/

public section
namespace ReactionDiffusionLib.ForcedWave

open Set Filter Topology MeasureTheory

variable {a : ℝ} {g U U' : ℝ → ℝ}

/-! ## Calculus for profiles of a continuous environment -/

theorem IsForcedSol.hasDerivAt_deriv (hgc : Continuous g) (h : IsForcedSol g U U') (y : ℝ) :
    HasDerivAt U' (-(2 * U' y) - U y * (g y - U y)) y := by
  have hfc : Continuous (fun y => -(2 * U' y) - U y * (g y - U y)) :=
    (continuous_const.mul h.continuous_deriv).neg.sub (h.continuous.mul (hgc.sub h.continuous))
  have h1 := ((hfc.integral_hasStrictDerivAt 0 y).hasDerivAt).const_add (U' 0)
  have e : (fun u => U' 0 + ∫ x in (0 : ℝ)..u, (-(2 * U' x) - U x * (g x - U x))) = U' := by
    funext u; rw [← h.deriv_eq_integral 0 u]; ring
  rw [e] at h1; exact h1

theorem hasDerivAt_exp_mul (h : IsForcedSol g U U') (y : ℝ) :
    HasDerivAt (fun z => Real.exp z * U z) (Real.exp y * (U y + U' y)) y := by
  have := (Real.hasDerivAt_exp y).mul (h.hasDerivAt y)
  convert this using 1; ring

theorem hasDerivAt_exp_mul_add_deriv (hgc : Continuous g) (h : IsForcedSol g U U') (y : ℝ) :
    HasDerivAt (fun z => Real.exp z * (U z + U' z)) (Real.exp y * U y * (1 - g y + U y)) y := by
  have := (Real.hasDerivAt_exp y).mul ((h.hasDerivAt y).add (h.hasDerivAt_deriv hgc y))
  convert this using 1; simp only [Pi.add_apply]; ring

private theorem fw_pos_of_deriv_pos {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, 0 < f' x) (hl : Tendsto f atBot (𝓝 0)) (x : ℝ) : 0 < f x := by
  have hsm : StrictMono f := strictMono_of_deriv_pos (fun x => by rw [(hf x).deriv]; exact hf' x)
  have h1 := hsm.monotone.le_of_tendsto hl (x - 1)
  have h2 := hsm (show x - 1 < x by linarith)
  linarith

theorem tendsto_exp_mul_atBot {f : ℝ → ℝ} {K : ℝ} (hf : ∀ y, |f y| ≤ K) :
    Tendsto (fun y => Real.exp y * f y) atBot (𝓝 0) := by
  have h1 : Tendsto (fun y => Real.exp y * K) atBot (𝓝 0) := by
    simpa using Real.tendsto_exp_atBot.mul_const K
  refine squeeze_zero_norm (fun y => ?_) h1
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos y)]
  exact mul_le_mul_of_nonneg_left (hf y) (Real.exp_pos y).le

/-- Bounds on a profile and its derivative. -/
theorem IsForcedProfile.bounds (hg : IsEnvironment a g) (h : IsForcedProfile a g U U') :
    ∃ C K, 0 ≤ C ∧ 0 ≤ K ∧ (∀ y, 0 < U y ∧ U y ≤ C) ∧ ∀ y, |U' y| ≤ K := by
  obtain ⟨C, hC⟩ := h.bddAbove
  have hC0 : 0 ≤ C := (h.pos 0).le.trans (hC 0)
  exact ⟨C, 3 * C + C * (1 + C), hC0, by positivity, fun y => ⟨h.pos y, hC y⟩,
    (IsForcedProfile.isForcedSol h).deriv_bound hg (fun y => (h.pos y).le) hC⟩

theorem tendsto_exp_mul_add_deriv_atBot (hg : IsEnvironment a g) (h : IsForcedProfile a g U U') :
    Tendsto (fun y => Real.exp y * (U y + U' y)) atBot (𝓝 0) := by
  obtain ⟨C, K, -, -, hC, hK⟩ := IsForcedProfile.bounds hg h
  refine tendsto_exp_mul_atBot (K := C + K) (fun y => ?_)
  have := hK y
  rw [abs_le] at this ⊢
  constructor <;> linarith [(hC y).1, (hC y).2]

/-- `(e^y U)' > 0`. -/
theorem IsForcedProfile.exp_mul_add_deriv_pos (hg : IsEnvironment a g) (hgc : Continuous g)
    (h : IsForcedProfile a g U U') (y : ℝ) : 0 < Real.exp y * (U y + U' y) := by
  refine fw_pos_of_deriv_pos (fun x => hasDerivAt_exp_mul_add_deriv hgc
      (IsForcedProfile.isForcedSol h) x)
    (fun x => ?_) (tendsto_exp_mul_add_deriv_atBot hg h) y
  have := h.pos x
  have := IsEnvironment.le_one hg x
  exact mul_pos (mul_pos (Real.exp_pos x) (h.pos x)) (by linarith)

/-- `(e^y (U₂ − U₁))' > 0` for strictly ordered profiles. -/
theorem exp_mul_sub_deriv_pos_of_lt (hg : IsEnvironment a g) (hgc : Continuous g)
    {U₁ U₁' U₂ U₂' : ℝ → ℝ}
    (h₁ : IsForcedProfile a g U₁ U₁') (h₂ : IsForcedProfile a g U₂ U₂')
    (hlt : ∀ y, U₁ y < U₂ y) (y : ℝ) :
    0 < Real.exp y * (U₂ y + U₂' y) - Real.exp y * (U₁ y + U₁' y) := by
  refine fw_pos_of_deriv_pos (f := fun z => Real.exp z * (U₂ z + U₂' z) -
      Real.exp z * (U₁ z + U₁' z))
    (fun x => (hasDerivAt_exp_mul_add_deriv hgc (IsForcedProfile.isForcedSol h₂) x).sub
      (hasDerivAt_exp_mul_add_deriv hgc (IsForcedProfile.isForcedSol h₁) x)) (fun x => ?_)
    (by simpa using (tendsto_exp_mul_add_deriv_atBot hg
        h₂).sub (tendsto_exp_mul_add_deriv_atBot hg h₁)) y
  have e : Real.exp x * U₂ x * (1 - g x + U₂ x) - Real.exp x * U₁ x * (1 - g x + U₁ x) =
      Real.exp x * ((U₂ x - U₁ x) * (1 - g x + U₁ x + U₂ x)) := by ring
  rw [e]
  have := h₁.pos x
  have := h₂.pos x
  have := hlt x
  have := IsEnvironment.le_one hg x
  exact mul_pos (Real.exp_pos x) (mul_pos (by linarith) (by linarith))

end ReactionDiffusionLib.ForcedWave
