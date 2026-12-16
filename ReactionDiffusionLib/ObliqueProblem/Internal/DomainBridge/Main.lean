/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.PDE.SchauderLayerFoundation.ParabolicDomainBridge
public import ReactionDiffusionLib.ObliqueProblem.Internal.BaseProblem.Bridge
import ReactionDiffusionLib.ObliqueProblem.Internal.DomainBridge.DefiningFunction
import ReactionDiffusionLib.ObliqueProblem.Internal.DomainBridge.GraphCharts
import ReactionDiffusionLib.ObliqueProblem.Internal.DomainBridge.Normal

/-!
# From flattening charts to graph charts

A `C^{2,α}` domain `Ω ⊆ ℝⁿ` (`TauCeti.PDE.IsC2AlphaDomain`: local `C^{2,α}` boundary-flattening
diffeomorphisms), with `n ≥ 2` and `0 < α < 1`, is a bounded `C^{2,α}` domain in PaperLib's
graph-chart sense (`TauCeti.PDE.IsBoundedCkHolderDomain 2 α Ω`). The proof passes through uniform
`C^{2,α}` defining functions (`exists_hasCkHolderDefiningBoundary_of_isC2AlphaDomain`) and the
graph charts they generate (`exists_hasCkHolderBoundary_two_of_definingBoundary`). Together with
the identification of the outward normals (`c1OutwardNormal_eq_neg_inwardUnitNormal`), this
proves `BaseProblem.DomainBridgeStatement`, and PaperLib's smooth Neumann domain structure
applies.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.isBoundedCkHolderDomain_of_isC2AlphaDomain`.
* `ReactionDiffusionLib.ObliqueProblem.isSmoothNeumannDomain_of_isC2AlphaDomain`.
* `ReactionDiffusionLib.ObliqueProblem.domainBridgeStatement`.
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem

open Set TauCeti.PDE
open scoped NNReal

variable {n : ℕ}

/-- **Domain bridge.** For `n ≥ 2` and `0 < α < 1`, a `C^{2,α}` domain is a bounded `C^{2,α}`
domain in the graph-chart sense. -/
theorem isBoundedCkHolderDomain_of_isC2AlphaDomain {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {α : ℝ≥0} (hn2 : 2 ≤ n) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) : IsBoundedCkHolderDomain 2 (α : ℝ) Ω := by
  obtain ⟨r₀, M, hdef⟩ := exists_hasCkHolderDefiningBoundary_of_isC2AlphaDomain hΩ hα₁.le
  obtain ⟨r₀', M', hck⟩ := exists_hasCkHolderBoundary_two_of_definingBoundary hdef
    (by exact_mod_cast hα₀) (by exact_mod_cast hα₁.le)
  exact isBoundedCkHolderDomain_iff.2 ⟨hn2, hΩ.isBounded, hΩ.nonempty, r₀', M', hck⟩

/-- PaperLib's smooth Neumann domain structure on a `C^{2,α}` domain (`n ≥ 2`, `0 < α < 1`). -/
theorem isSmoothNeumannDomain_of_isC2AlphaDomain {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {α : ℝ≥0} (hn2 : 2 ≤ n) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) :
    IsSmoothNeumannDomain (α : ℝ)
      (PaperLib.Analysis.PDE.SchauderLayerFoundation.ckHolderGaussGreenBundle
        (isBoundedCkHolderDomain_of_isC2AlphaDomain hn2 hα₀ hα₁ hΩ)) :=
  PaperLib.Analysis.PDE.SchauderLayerFoundation.isSmoothNeumannDomain_ckHolderGaussGreenBundle
    (by exact_mod_cast hα₀) (by exact_mod_cast hα₁) _

/-- The domain bridge of the base problem. -/
theorem domainBridgeStatement : BaseProblem.DomainBridgeStatement :=
  fun _ _ hn2 hα₀ hα₁ _ hΩ ↦ ⟨isBoundedCkHolderDomain_of_isC2AlphaDomain hn2 hα₀ hα₁ hΩ,
    fun z _ ↦ c1OutwardNormal_eq_neg_inwardUnitNormal hΩ z⟩

end ReactionDiffusionLib.ObliqueProblem
