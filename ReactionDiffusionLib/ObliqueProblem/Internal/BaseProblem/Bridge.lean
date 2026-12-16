/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry
public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary

/-!
# The domain bridge between `IsC2AlphaDomain` and PaperLib's bounded `C^{2,θ}` domains

PaperLib's screened Neumann existence theorem
(`TauCeti.PDE.screenedElliptic_neumann_existsUnique`) is stated for the Gauss–Green bundle of a
bounded `C^{2,θ}` domain in the sense of `TauCeti.PDE.IsBoundedCkHolderDomain` (uniform graph
charts, `n ≥ 2`), whose outward normal is `TauCeti.PDE.c1OutwardNormal`. The domains of the
oblique derivative problem are `TauCeti.PDE.IsC2AlphaDomain` (local flattening diffeomorphisms),
with outward normal `-TauCeti.PDE.inwardUnitNormal Ω`. `DomainBridgeStatement` records that, for
`n ≥ 2`, the first notion implies the second and the two normals agree on `∂Ω`.

## Main definitions

* `ReactionDiffusionLib.ObliqueProblem.BaseProblem.DomainBridgeStatement`.
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem.BaseProblem

open Set TauCeti.PDE
open scoped NNReal

/-- **Domain bridge.** For `n ≥ 2` and `0 < α < 1`, a `C^{2,α}` domain `Ω ⊆ ℝⁿ` (local
`C^{2,α}` flattening diffeomorphisms) is a bounded `C^{2,α}` domain in PaperLib's graph-chart
sense, and on `∂Ω` its `C¹` outward unit normal `c1OutwardNormal` is `-inwardUnitNormal Ω`. -/
@[expose] def DomainBridgeStatement : Prop :=
  ∀ {n : ℕ} (hn : 0 < n) {α : ℝ≥0}, 2 ≤ n → 0 < α → α < 1 →
    ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}, IsC2AlphaDomain hn Ω α →
      IsBoundedCkHolderDomain 2 (α : ℝ) Ω ∧
        ∀ z ∈ frontier Ω, c1OutwardNormal hn Ω z = -inwardUnitNormal Ω z

end ReactionDiffusionLib.ObliqueProblem.BaseProblem

end
