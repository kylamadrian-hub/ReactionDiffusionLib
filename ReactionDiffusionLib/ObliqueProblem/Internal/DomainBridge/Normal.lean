/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry
public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.InteriorBall

/-!
# The outward normal of a `C^{2,α}` domain

On a `C^{2,α}` domain `Ω` (`TauCeti.PDE.IsC2AlphaDomain`), PaperLib's chart-defined outward unit
normal `TauCeti.PDE.c1OutwardNormal` is the negative of the intrinsic inward unit normal
`TauCeti.PDE.inwardUnitNormal`, everywhere on `ℝⁿ` (both vanish off `∂Ω`).

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.c1OutwardNormal_eq_neg_inwardUnitNormal`.
* `ReactionDiffusionLib.ObliqueProblem.c1OutwardNormal_eq_neg_inwardUnitNormal_fun`.
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem

open Set TauCeti.PDE
open scoped NNReal

variable {n : ℕ}

/-- On a `C^{2,α}` domain, `c1OutwardNormal hn Ω x = -inwardUnitNormal Ω x` for every `x`. -/
theorem c1OutwardNormal_eq_neg_inwardUnitNormal {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {α : ℝ≥0} (hΩ : IsC2AlphaDomain hn Ω α)
    (x : EuclideanSpace ℝ (Fin n)) :
    c1OutwardNormal hn Ω x = -inwardUnitNormal Ω x := by
  by_cases hx : x ∈ frontier Ω
  · obtain ⟨U, V, Φ, Ψ, K, hU, hV, hxU, hΦUV, hΨVU, hL, hR, hΦ, hΨ, -, -, hmem⟩ :=
      ((isC2AlphaDomain_iff hn Ω α).1 hΩ).2.2.2 x hx
    rw [c1OutwardNormal_eq_of_chart hΩ.isOpen hU hV hΦUV hΨVU hL hR
      (hΦ.of_le (by norm_num)) (hΨ.of_le (by norm_num)) hmem hxU hx,
      (inwardUnitNormal_eq_of_chart hΩ.isOpen hU hV hΦUV hΨVU hL hR hΦ hΨ hmem hxU hx).2.2]
  · rw [c1OutwardNormal_of_notMem_frontier hn Ω hx, inwardUnitNormal_of_not_mem_frontier hx,
      neg_zero]

/-- Function form of `c1OutwardNormal_eq_neg_inwardUnitNormal`. -/
theorem c1OutwardNormal_eq_neg_inwardUnitNormal_fun {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {α : ℝ≥0} (hΩ : IsC2AlphaDomain hn Ω α) :
    c1OutwardNormal hn Ω = fun x ↦ -inwardUnitNormal Ω x :=
  funext (c1OutwardNormal_eq_neg_inwardUnitNormal hΩ)

end ReactionDiffusionLib.ObliqueProblem
