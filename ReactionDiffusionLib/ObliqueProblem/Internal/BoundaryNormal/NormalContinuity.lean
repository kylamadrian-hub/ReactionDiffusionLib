/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.InteriorBall

/-!
# Regularity of the inward unit normal along the boundary of a `C^{2,α}` domain

Let `Ω` be a `C^{2,α}` domain (`TauCeti.PDE.IsC2AlphaDomain`). Near every boundary point `z`, the
inward unit normal `TauCeti.PDE.inwardUnitNormal Ω` agrees on `∂Ω` with the `C¹` map
`y ↦ ∇φ(y) / ‖∇φ(y)‖`, where `φ = Φ(·)₀` is the first component of the boundary-flattening chart
at `z` (`ReactionDiffusionLib.ObliqueProblem.inwardUnitNormal_eq_of_chart`). In particular the
inward unit normal is continuous on `∂Ω`, and `∂Ω` is compact.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.exists_contDiffOn_eqOn_inwardUnitNormal`.
* `ReactionDiffusionLib.ObliqueProblem.continuousOn_inwardUnitNormal`.
* `ReactionDiffusionLib.ObliqueProblem.isCompact_frontier_of_isC2AlphaDomain`.
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem

open Set Filter Topology Metric TauCeti.PDE
open scoped InnerProductSpace NNReal

variable {n : ℕ}

/-- **Local `C¹` representative of the inward unit normal.** Every boundary point `z` of a
`C^{2,α}` domain has an open neighbourhood `W` and a map `N`, `C¹` on `W`, that agrees with
`inwardUnitNormal Ω` on `W ∩ ∂Ω`. -/
theorem exists_contDiffOn_eqOn_inwardUnitNormal {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {α : ℝ≥0} (hΩ : IsC2AlphaDomain hn Ω α)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ frontier Ω) :
    ∃ (W : Set (EuclideanSpace ℝ (Fin n)))
      (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      IsOpen W ∧ z ∈ W ∧ ContDiffOn ℝ 1 N W ∧ EqOn (inwardUnitNormal Ω) N (W ∩ frontier Ω) := by
  obtain ⟨U, V, Φ, Ψ, K, hU, hV, hzU, hΦUV, hΨVU, hL, hR, hΦ, hΨ, -, -, hmem⟩ :=
    ((isC2AlphaDomain_iff hn Ω α).1 hΩ).2.2.2 z hz
  set φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ Φ y ⟨0, hn⟩
  let P : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := EuclideanSpace.proj ⟨0, hn⟩
  have hφ : ContDiffOn ℝ 2 φ U := P.contDiff.comp_contDiffOn hΦ
  have hD : ContDiffOn ℝ 1 (fderiv ℝ φ) U := hφ.fderiv_of_isOpen hU (by norm_num)
  have hG : ContDiffOn ℝ 1 (gradient φ) U :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearEquiv
      |>.contDiff.comp_contDiffOn hD).congr fun _ _ ↦ rfl
  have hchart := fun {x} (hxU : x ∈ U) (hx : x ∈ frontier Ω) ↦
    inwardUnitNormal_eq_of_chart hΩ.isOpen hU hV hΦUV hΨVU hL hR hΦ hΨ hmem hxU hx
  set W : Set (EuclideanSpace ℝ (Fin n)) := U ∩ gradient φ ⁻¹' {0}ᶜ
  have hW : IsOpen W := hG.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
  have hGW : ContDiffOn ℝ 1 (gradient φ) W := hG.mono inter_subset_left
  have hG0 : ∀ y ∈ W, gradient φ y ≠ 0 := fun _ hy ↦ hy.2
  refine ⟨W, fun y ↦ ‖gradient φ y‖⁻¹ • gradient φ y, hW, ⟨hzU, (hchart hzU hz).2.1⟩,
    ((hGW.norm ℝ hG0).inv fun y hy ↦ norm_ne_zero_iff.2 (hG0 y hy)).smul hGW, ?_⟩
  rintro y ⟨⟨hyU, -⟩, hyf⟩
  exact (hchart hyU hyf).2.2

/-- **Continuity of the inward unit normal.** On a `C^{2,α}` domain, `inwardUnitNormal Ω` is
continuous on `∂Ω`. -/
theorem continuousOn_inwardUnitNormal {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {α : ℝ≥0} (hΩ : IsC2AlphaDomain hn Ω α) :
    ContinuousOn (inwardUnitNormal Ω) (frontier Ω) := by
  intro z hz
  obtain ⟨W, N, hW, hzW, hN, hEq⟩ := exists_contDiffOn_eqOn_inwardUnitNormal hΩ hz
  refine ((hN.continuousOn.continuousAt (hW.mem_nhds hzW)).continuousWithinAt).congr_of_eventuallyEq
    ?_ (hEq ⟨hzW, hz⟩)
  filter_upwards [inter_mem_nhdsWithin (frontier Ω) (hW.mem_nhds hzW)] with y hy
  exact hEq ⟨hy.2, hy.1⟩

/-- The boundary of a `C^{2,α}` domain is compact. -/
theorem isCompact_frontier_of_isC2AlphaDomain {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {α : ℝ≥0} (hΩ : IsC2AlphaDomain hn Ω α) :
    IsCompact (frontier Ω) :=
  hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure

end ReactionDiffusionLib.ObliqueProblem
