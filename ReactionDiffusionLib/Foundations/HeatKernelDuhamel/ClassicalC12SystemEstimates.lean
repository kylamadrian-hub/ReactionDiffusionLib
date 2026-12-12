/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.HeatKernelDuhamel.ClassicalTimeModulus
public import ReactionDiffusionLib.Foundations.SharedDefs.IsClassicalC12

/-!
# `IsClassicalC12` solutions and componentwise estimates for systems

* `IsClassicalC12.continuous_curried`: an `IsClassicalC12` function `W` on `ℝ × ℝ` gives the curried
  data `w τ x = W (τ, x)`, `wt = ∂_τ W`, `wx = ∂_x W`, `wxx = ∂_x² W` (all as `deriv`), continuous,
  with the `HasDerivAt` relations used by `mild_of_classical`;
* `system_component_estimates`: for a bounded classical solution of
  `w_t = d_i w_yy + c w_y + H(w)_i` in classical form (componentwise `IsClassicalC12`, the
  equation written with `deriv`, continuous `H`), each component satisfies the Duhamel
  formula, the uniform Lipschitz bound and the uniform time modulus, with constants depending
  only on `d_i`, `c`, `M = sup |w|` and `F = sup_{|v| ≤ M} |H(v)|`.
-/

public section

namespace ReactionDiffusionLib.Heat

open Set MeasureTheory Real Filter Topology Function

theorem IsClassicalC12.continuous_curried {W : ℝ × ℝ → ℝ} (h : IsClassicalC12 W) :
    Continuous (uncurry fun τ x => W (τ, x)) ∧
    Continuous (uncurry fun τ x => deriv (fun s => W (s, x)) τ) ∧
    Continuous (uncurry fun τ x => deriv (fun z => W (τ, z)) x) ∧
    Continuous (uncurry fun τ x => deriv (deriv fun z => W (τ, z)) x) ∧
    (∀ τ x, HasDerivAt (fun τ => W (τ, x)) (deriv (fun s => W (s, x)) τ) τ) ∧
    (∀ τ x, HasDerivAt (fun z => W (τ, z)) (deriv (fun z => W (τ, z)) x) x) ∧
    (∀ τ x, HasDerivAt (deriv fun z => W (τ, z)) (deriv (deriv fun z => W (τ, z)) x) x) := by
  obtain ⟨c0, dt, dx, dxx, ct, cx, cxx⟩ := h
  exact ⟨c0, ct, cx, cxx, fun τ x => (dt τ x).hasDerivAt, fun τ x => (dx τ x).hasDerivAt,
    fun τ x => (dxx τ x).hasDerivAt⟩

/-- **Componentwise estimates** for bounded classical solutions of the system. -/
theorem system_component_estimates {ι : Type*} [Finite ι] {c : ℝ} {d : ι → ℝ}
    {H : (ι → ℝ) → (ι → ℝ)} {w : ℝ × ℝ → ι → ℝ} (hd : ∀ i, 0 < d i) (hH : Continuous H)
    (hcl : ∀ i, IsClassicalC12 (fun p => w p i))
    (heq : ∀ t y i, deriv (fun s => w (s, y) i) t =
      d i * deriv (deriv (fun z => w (t, z) i)) y + c * deriv (fun z => w (t, z) i) y +
        H (w (t, y)) i)
    (hbdd : ∃ M : ℝ, ∀ p i, |w p i| ≤ M) :
    ∃ M F : ℝ, 0 ≤ M ∧ 0 ≤ F ∧ ∀ i, (∀ p, |w p i| ≤ M) ∧ (∀ p, |H (w p) i| ≤ F) ∧
      (∀ s t z, s < t → w (t, z) i =
        (∫ x, heatKernel (d i * (t - s)) (z + c * (t - s) - x) * w (s, x) i) +
          ∫ τ in s..t, ∫ x, heatKernel (d i * (t - τ)) (z + c * (t - τ) - x) *
            H (w (τ, x)) i) ∧
      (∀ t z₁ z₂, |w (t, z₁) i - w (t, z₂) i| ≤ (M + 2 * F) / √(π * d i) * |z₁ - z₂|) ∧
      (∀ t₁ t₂ z, t₁ < t₂ → |w (t₂, z) i - w (t₁, z) i| ≤
        (M + 2 * F) / √(π * d i) * (|c| * (t₂ - t₁) +
          2 * (d i * (t₂ - t₁)) / √(π * (d i * (t₂ - t₁)))) + F * (t₂ - t₁)) := by
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨M₀, hM₀⟩ := hbdd
  set M := max M₀ 0
  have hM : ∀ p i, |w p i| ≤ M := fun p i => (hM₀ p i).trans (le_max_left _ _)
  have hM0 : 0 ≤ M := le_max_right _ _
  -- `H` is bounded on the box `‖v‖ ≤ M`
  obtain ⟨F₀, hF₀⟩ := (isCompact_closedBall (0 : ι → ℝ) M).exists_bound_of_continuousOn
    hH.continuousOn
  set F := max F₀ 0
  have hwc : Continuous w := continuous_pi fun i => (hcl i).1
  have hF : ∀ p i, |H (w p) i| ≤ F := by
    intro p i
    have hmem : w p ∈ Metric.closedBall (0 : ι → ℝ) M := by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hM0]
      intro j; rw [Real.norm_eq_abs]; exact hM p j
    have h1 := hF₀ (w p) hmem
    have h2 : ‖H (w p) i‖ ≤ ‖H (w p)‖ := norm_le_pi_norm (H (w p)) i
    rw [Real.norm_eq_abs] at h2
    exact (h2.trans h1).trans (le_max_left _ _)
  refine ⟨M, F, hM0, le_max_right _ _, fun i => ?_⟩
  obtain ⟨c0, ct, cx, cxx, ht, hx, hxx⟩ := IsClassicalC12.continuous_curried (hcl i)
  have cg : Continuous (uncurry fun τ x => H (w (τ, x)) i) :=
    (continuous_apply i).comp (hH.comp hwc)
  have hMi : ∀ τ x, |(fun τ x => w (τ, x) i) τ x| ≤ M := fun τ x => hM _ i
  have hFi : ∀ τ x, |(fun τ x => H (w (τ, x)) i) τ x| ≤ F := fun τ x => hF _ i
  have heqi : ∀ τ x, deriv (fun s => w (s, x) i) τ =
      d i * deriv (deriv fun z => w (τ, z) i) x + c * deriv (fun z => w (τ, z) i) x +
        H (w (τ, x)) i := fun τ x => heq τ x i
  refine ⟨fun p => hM p i, fun p => hF p i, fun s t z hst => ?_, fun t z₁ z₂ => ?_,
    fun t₁ t₂ z h12 => ?_⟩
  · exact mild_of_classical (hd i) hst c0 ct cx cxx cg ht hx hxx hMi hFi heqi z
  · exact classical_lipschitz (hd i) c0 ct cx cxx cg ht hx hxx hMi hFi heqi t z₁ z₂
  · exact classical_time_modulus (hd i) c0 ct cx cxx cg ht hx hxx hMi hFi heqi h12 z

end ReactionDiffusionLib.Heat
