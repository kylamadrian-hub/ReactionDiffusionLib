/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Topology.MetricSpace.Holder

/-!
# The temporal average `ĉ(x) = ∫_0^1 c(x, t) dt` of a Hölder coefficient (internal)

Lam–Lou, §2.2 (p. 36): for `c` `α`-Hölder on `Ω̄ × ℝ` (product metric), each time slice
`t ↦ c(x, t)` (`x ∈ Ω̄`) is continuous, and the temporal average `ĉ` is `α`-Hölder on `Ω̄` with
the same constant.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Qual.continuous_slice`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Qual.holderOnWith_timeAvg`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Qual

open Set MeasureTheory
open scoped NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- The time slice of a Hölder coefficient through a point of `Ω̄` is continuous. -/
theorem continuous_slice {Ω : Set E} {c : E × ℝ → ℝ} {K α : ℝ≥0} (hα : 0 < α)
    (hc : HolderOnWith K α c (closure Ω ×ˢ univ)) {x : E} (hx : x ∈ closure Ω) :
    Continuous fun t => c (x, t) := by
  rw [← continuousOn_univ]
  exact (hc.continuousOn hα).comp (continuous_const.prodMk continuous_id).continuousOn
    fun t _ => ⟨hx, mem_univ t⟩

/-- The temporal average of an `α`-Hölder coefficient is `α`-Hölder on `Ω̄`, same constant. -/
theorem holderOnWith_timeAvg {Ω : Set E} {c : E × ℝ → ℝ} {K α : ℝ≥0} (hα : 0 < α)
    (hc : HolderOnWith K α c (closure Ω ×ˢ univ)) :
    HolderOnWith K α (fun x => ∫ t in (0 : ℝ)..1, c (x, t)) (closure Ω) := by
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  have hix := (continuous_slice hα hc hx).intervalIntegrable (μ := volume) 0 1
  have hiy := (continuous_slice hα hc hy).intervalIntegrable (μ := volume) 0 1
  rw [dist_eq_norm, ← intervalIntegral.integral_sub hix hiy]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun t => c (x, t) - c (y, t)) (C := (K : ℝ) * dist x y ^ (α : ℝ)) fun t _ => by
      rw [← dist_eq_norm]
      have := hc.dist_le (x := (x, t)) (y := (y, t)) ⟨hx, mem_univ t⟩ ⟨hy, mem_univ t⟩
      simpa [Prod.dist_eq] using this
  simpa using h

end ReactionDiffusionLib.LamLou.Internal.Ch02Qual

end
