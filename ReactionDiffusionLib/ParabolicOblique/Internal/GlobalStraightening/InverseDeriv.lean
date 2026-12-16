/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.TimeMap
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# The spatial derivative of a `C^{1,1}` family is uniformly invertible

A first step towards the inverse of a time-dependent `C^{1,1}` family. If `Φ(t, ·)` is
`L`-antilipschitz with derivative `DΦ(t, x)`, then `‖v‖ ≤ L ‖DΦ(t, x) v‖` for every `v`
(`IsC11Family.norm_le_deriv`, i.e. the inverse of `DΦ(t, x)` has norm at most `L`, uniformly in
`(t, x)`); in particular `DΦ(t, x)` is injective and surjective (`IsC11Family.injective_deriv`,
`IsC11Family.surjective_deriv`). This is the bound that makes `D(Φ⁻¹) = (DΦ ∘ Φ⁻¹)⁻¹` bounded
and Lipschitz.

## References

* See also L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*,
  revised ed., CRC Press, 2015.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables

open Filter Topology Set
open scoped NNReal

variable {d : ℕ} {Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
  {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M H : ℝ}

namespace IsC11Family

/-- The derivative inherits the antilipschitz bound: `‖v‖ ≤ L ‖DΦ(t, x) v‖`. -/
theorem norm_le_deriv (h : IsC11Family Φ DΦ Φt K L M H) (t : ℝ) (x v : Fin d → ℝ) :
    ‖v‖ ≤ L * ‖DΦ t x v‖ := by
  have hd : HasDerivAt (fun s : ℝ => Φ t (x + s • v)) (DΦ t x v) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have h0 : HasFDerivAt (Φ t) (DΦ t x) (x + (0 : ℝ) • v) := by
      simpa using h.hasFDerivAt t x
    exact h0.comp_hasDerivAt (0 : ℝ) h1
  have hlim := hd.tendsto_slope_zero_right
  have hn : Tendsto (fun s : ℝ => (L : ℝ) * ‖s⁻¹ • (Φ t (x + (0 + s) • v) - Φ t (x + (0 : ℝ) • v))‖)
      (𝓝[>] 0) (𝓝 ((L : ℝ) * ‖DΦ t x v‖)) :=
    (hlim.norm).const_mul _
  refine ge_of_tendsto hn ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have ha := (h.antilipschitz t).le_mul_dist (x + s • v) x
  rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos hs] at ha
  rw [zero_add, zero_smul, add_zero, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs]
  have hs' : 0 < s⁻¹ := inv_pos.2 hs
  calc ‖v‖ = s⁻¹ * (s * ‖v‖) := by field_simp
    _ ≤ s⁻¹ * ((L : ℝ) * ‖Φ t (x + s • v) - Φ t x‖) := mul_le_mul_of_nonneg_left ha hs'.le
    _ = _ := by ring

/-- `DΦ(t, x)` is injective. -/
theorem injective_deriv (h : IsC11Family Φ DΦ Φt K L M H) (t : ℝ) (x : Fin d → ℝ) :
    Function.Injective (DΦ t x) := by
  intro v w hvw
  have := h.norm_le_deriv t x (v - w)
  rw [map_sub, hvw, sub_self, norm_zero, mul_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- `DΦ(t, x)` is surjective (finite dimension). -/
theorem surjective_deriv (h : IsC11Family Φ DΦ Φt K L M H) (t : ℝ) (x : Fin d → ℝ) :
    Function.Surjective (DΦ t x) :=
  LinearMap.injective_iff_surjective.1 (h.injective_deriv t x)

end IsC11Family

end ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
