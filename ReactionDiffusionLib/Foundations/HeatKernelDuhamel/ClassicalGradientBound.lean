/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.HeatKernelDuhamel.ClassicalC12SystemEstimates

/-!
# Bootstrap, step 1: a uniform bound on `w_y`

* `classical_wx_bound`: a bounded classical solution with `|w| ≤ M`, `|g| ≤ F` has
  `|w_x| ≤ (M + 2F)/√(πD)` everywhere (the derivative of an `L`-Lipschitz function is bounded by
  `L`, with `L` from `classical_lipschitz`);
* `system_wy_bound`: the same, componentwise, for bounded classical solutions of systems.
-/

public section

namespace ReactionDiffusionLib.Heat

open Set MeasureTheory Real Filter Topology Function

theorem classical_wx_bound {D c M F : ℝ} (hD : 0 < D) {w wt wx wxx g : ℝ → ℝ → ℝ}
    (cw : Continuous (uncurry w)) (cwt : Continuous (uncurry wt))
    (cwx : Continuous (uncurry wx)) (cwxx : Continuous (uncurry wxx))
    (cg : Continuous (uncurry g))
    (hwt : ∀ τ x, HasDerivAt (fun τ => w τ x) (wt τ x) τ)
    (hwx : ∀ τ x, HasDerivAt (w τ) (wx τ x) x) (hwxx : ∀ τ x, HasDerivAt (wx τ) (wxx τ x) x)
    (hM : ∀ τ x, |w τ x| ≤ M) (hF : ∀ τ x, |g τ x| ≤ F)
    (heq : ∀ τ x, wt τ x = D * wxx τ x + c * wx τ x + g τ x) (τ x : ℝ) :
    |wx τ x| ≤ (M + 2 * F) / √(π * D) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0)
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF 0 0)
  have hL : 0 ≤ (M + 2 * F) / √(π * D) := by positivity
  have h := (hwx τ x).le_of_lip' hL (Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact classical_lipschitz hD cw cwt cwx cwxx cg hwt hwx hwxx hM hF heq τ y x)
  rwa [Real.norm_eq_abs] at h

/-- **Uniform gradient bound**, componentwise, for bounded classical solutions of systems. -/
theorem system_wy_bound {ι : Type*} [Finite ι] {c : ℝ} {d : ι → ℝ}
    {H : (ι → ℝ) → (ι → ℝ)} {w : ℝ × ℝ → ι → ℝ} (hd : ∀ i, 0 < d i) (hH : Continuous H)
    (hcl : ∀ i, IsClassicalC12 (fun p => w p i))
    (heq : ∀ t y i, deriv (fun s => w (s, y) i) t =
      d i * deriv (deriv (fun z => w (t, z) i)) y + c * deriv (fun z => w (t, z) i) y +
        H (w (t, y)) i)
    (hbdd : ∃ M : ℝ, ∀ p i, |w p i| ≤ M) :
    ∃ M F : ℝ, 0 ≤ M ∧ 0 ≤ F ∧ ∀ i t y,
      |deriv (fun z => w (t, z) i) y| ≤ (M + 2 * F) / √(π * d i) := by
  obtain ⟨M, F, hM0, hF0, hall⟩ := system_component_estimates hd hH hcl heq hbdd
  refine ⟨M, F, hM0, hF0, fun i t y => ?_⟩
  obtain ⟨-, -, -, hlip, -⟩ := hall i
  have hdiff := ((hcl i).2.2.1 t y).hasDerivAt
  have hL : 0 ≤ (M + 2 * F) / √(π * d i) := by have := hd i; positivity
  have h := hdiff.le_of_lip' hL (Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact hlip t z y)
  rwa [Real.norm_eq_abs] at h

end ReactionDiffusionLib.Heat
