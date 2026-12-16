/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.Thm631.Operator
public import TauCeti.Analysis.Holder.Inclusion
import PaperLib.Analysis.EllipticPDE.DomainGeometry

/-!
# The compact embedding `C^{2,α}(Ω̄) → C^α(Ω̄)`

On a bounded `C^{2,α}` domain `Ω`, a function `u` of the oblique space is Lipschitz on `Ω` with
constant `C ‖u‖` (PaperLib's `TauCeti.PDE.exists_lipschitzOnWith_of_contDiffOn_one`), hence on
`Ω̄`. The map `u ↦ u` into `C^α(Ω̄)` therefore factors as

`C^{2,α}(Ω̄) → C^{0,1}(Ω̄) → C^{0,α}(Ω̄) → C^{0,α}(Ω)`,

where the middle arrow is compact for `α < 1` since `Ω̄` is compact (Arzelà–Ascoli and the
interpolation inequality, TauCeti's `TauCeti.HolderSpace.isCompactOperator_inclusionL`) and the
last arrow is restriction. This is the compactness used in Gilbarg–Trudinger's proof of
Theorem 6.15 (p. 107, via Lemma 6.36), in the setting of the remark after Theorem 6.31 (p. 130).

We also record that an element of the oblique space vanishing on `Ω̄` is zero.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.Remark631.valueCompactL` and
  `ReactionDiffusionLib.ObliqueProblem.Remark631.isCompactOperator_valueCompactL`.
* `ReactionDiffusionLib.ObliqueProblem.Remark631.eq_zero_of_eqOn_zero`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem.Remark631

open Set Filter Topology TauCeti TauCeti.PDE Thm631
open scoped NNReal

variable {n : ℕ} {hn : 0 < n} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {γ : EuclideanSpace ℝ (Fin n) → ℝ} {β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

local notation "Eₙ" => EuclideanSpace ℝ (Fin n)

/-- The closure of a `C^{2,α}` domain is compact. -/
theorem compactSpace_closure (hΩ : IsC2AlphaDomain hn Ω α) : CompactSpace (closure Ω) :=
  isCompact_iff_compactSpace.1 hΩ.isBounded.isCompact_closure

/-- The embedding `u ↦ u` into `C^{0,1}(Ω̄)`. -/
def valueLipL (hΩ : IsC2AlphaDomain hn Ω α) :
    ObliqueC2AlphaSpace α hΩ.isOpen γ β →L[ℝ] HolderSpace 1 (closure Ω) ℝ :=
  let hEx := exists_lipschitzOnWith_of_contDiffOn_one hΩ
  have hC := hEx.choose_spec
  LinearMap.mkContinuous
    { toFun := fun u ↦
        holderSpaceOfHolderOnWith one_pos u.toFun (M := ‖u‖)
          (K := (hEx.choose * ‖u‖).toNNReal)
          (fun x hx ↦ by rw [Real.norm_eq_abs]; exact u.abs_le_norm hx)
          (holderOnWith_one.2 ((hC.2 (norm_nonneg u) (u.contDiffOn_two.of_le (by norm_num))
            (fun x hx ↦ by rw [Real.norm_eq_abs]; exact u.abs_le_norm (subset_closure hx))
            (fun x hx ↦ u.norm_fderiv_le_norm hx)).closure u.continuousOn_toFun))
      map_add' := fun u v ↦ HolderSpace.ext fun x ↦ by
        simp [holderSpaceOfHolderOnWith_apply, ObliqueC2AlphaSpace.toFun_add]
      map_smul' := fun c u ↦ HolderSpace.ext fun x ↦ by
        simp [holderSpaceOfHolderOnWith_apply, ObliqueC2AlphaSpace.toFun_smul] }
    (1 + hEx.choose) fun u ↦ by
      refine (norm_holderSpaceOfHolderOnWith_le one_pos _ (norm_nonneg u) _ _).trans ?_
      rw [Real.coe_toNNReal _ (mul_nonneg hC.1.le (norm_nonneg u))]
      linarith

theorem valueLipL_apply (hΩ : IsC2AlphaDomain hn Ω α) (u : ObliqueC2AlphaSpace α hΩ.isOpen γ β)
    (x : closure Ω) : valueLipL hΩ u x = u.toFun x.1 :=
  holderSpaceOfHolderOnWith_apply one_pos _ _ _ x

theorem lipschitzWith_inclusion_closure :
    LipschitzWith 1 (Set.inclusion (subset_closure : Ω ⊆ closure Ω)) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by simp [Subtype.dist_eq]

/-- The compact embedding `u ↦ u` of the oblique space into `C^α(Ω̄)`. -/
def valueCompactL (hα1 : α < 1) (hΩ : IsC2AlphaDomain hn Ω α) :
    ObliqueC2AlphaSpace α hΩ.isOpen γ β →L[ℝ] HolderSpace α Ω ℝ :=
  haveI := compactSpace_closure hΩ
  (HolderSpace.compLipschitzL _ lipschitzWith_inclusion_closure).comp
    ((HolderSpace.inclusionL (X := closure Ω) (Y := ℝ) (α := 1) hα1.le).comp (valueLipL hΩ))

theorem valueCompactL_apply (hα1 : α < 1) (hΩ : IsC2AlphaDomain hn Ω α)
    (u : ObliqueC2AlphaSpace α hΩ.isOpen γ β) (x : Ω) :
    valueCompactL hα1 hΩ u x = u.toFun x.1 := by
  simp [valueCompactL, HolderSpace.compLipschitzL_apply, valueLipL_apply]

theorem isCompactOperator_valueCompactL (hα1 : α < 1) (hΩ : IsC2AlphaDomain hn Ω α) :
    IsCompactOperator (valueCompactL (γ := γ) (β := β) hα1 hΩ) := by
  have := compactSpace_closure hΩ
  exact ((HolderSpace.isCompactOperator_inclusionL (X := closure Ω) (Y := ℝ) hα1).comp_clm
    (valueLipL hΩ)).clm_comp (HolderSpace.compLipschitzL _ lipschitzWith_inclusion_closure)

/-- An element of the oblique space that vanishes on `Ω̄` is zero. -/
theorem eq_zero_of_eqOn_zero {hU : IsOpen Ω} (u : ObliqueC2AlphaSpace α hU γ β)
    (h : EqOn u.toFun 0 (closure Ω)) : u = 0 := by
  have hloc : ∀ x ∈ Ω, u.toFun =ᶠ[𝓝 x] fun _ ↦ 0 := fun x hx ↦
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ h (subset_closure hy)
  have hgradΩ : ∀ x ∈ Ω, u.gradExt x = 0 := fun x hx ↦ by
    rw [← u.fderiv_eq hx, (hloc x hx).fderiv_eq, fderiv_const_apply]
  have hgrad : EqOn u.gradExt 0 (closure Ω) :=
    EqOn.of_subset_closure hgradΩ u.continuousOn_gradExt continuousOn_const subset_closure
      subset_rfl
  have hhess : ∀ x (hx : x ∈ Ω), u.hess ⟨x, hx⟩ = 0 := fun x hx ↦ by
    have hev : fderiv ℝ u.toFun =ᶠ[𝓝 x] fun _ ↦ 0 :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ by
        rw [u.fderiv_eq hy]; exact hgradΩ y hy
    rw [← u.fderiv_fderiv_eq hx, hev.fderiv_eq, fderiv_const_apply]
  have hv : u.value = 0 := by
    ext x
    have := h x.2
    rw [ObliqueC2AlphaSpace.toFun_apply _ x.2] at this
    exact this
  have hg : u.grad = 0 := by
    ext x : 1
    have := hgrad x.2
    rw [ObliqueC2AlphaSpace.gradExt_apply _ x.2] at this
    exact this
  have hh : u.hess = 0 := HolderSpace.ext fun x ↦ hhess x.1 x.2
  rw [← norm_eq_zero, ObliqueC2AlphaSpace.norm_eq_max, hv, hg, hh]
  simp

end ReactionDiffusionLib.ObliqueProblem.Remark631
