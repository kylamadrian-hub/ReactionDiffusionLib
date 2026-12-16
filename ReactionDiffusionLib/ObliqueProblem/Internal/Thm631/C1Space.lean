/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.Thm631.Space

/-!
# The space `C^{1,α}(Ω̄)` and boundary data `C^{1,α}(∂Ω)` as a quotient

`C1AlphaSpace α U` is the space of functions continuous and bounded on `Ū` that are
differentiable in `U` with bounded `α`-Hölder derivative, with the norm
`max (sup |φ|) ‖Dφ‖_{0,α}`. Boundary data `φ ∈ C^{1,α}(∂U)` are encoded, as in Gilbarg–Trudinger
p. 94 and in the statement of Theorem 6.31, by an extension in `C^{1,α}(Ū)`: the space of
boundary data is the quotient `C1AlphaSpace α U ⧸ boundaryZero α U` by the closed subspace of
functions vanishing on `∂U`, whose quotient norm is the infimum over extensions (GT p. 94). This
is the second factor of the space `𝔅₂` of GT's proof of Theorem 6.31 (p. 129).

## Main definitions

* `ReactionDiffusionLib.ObliqueProblem.Thm631.C1AlphaSpace`, with `toFun`, `deriv`, `mk'`.
* `ReactionDiffusionLib.ObliqueProblem.Thm631.boundaryZero`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem.Thm631

open Set Filter Topology TauCeti TauCeti.PDE
open scoped NNReal BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The jets `(φ, Dφ)` of `C^{1,α}(Ū)` functions. -/
@[expose] def c1Submodule (α : ℝ≥0) (U : Set E) :
    Submodule ℝ ((closure U →ᵇ ℝ) × HolderSpace α U (E →L[ℝ] ℝ)) where
  carrier := {J | ∀ x : U, HasFDerivAt (extendZero (closure U) J.1) (J.2 x) x.1}
  zero_mem' := fun x ↦ by
    have h0 : extendZero (closure U) ⇑(0 : closure U →ᵇ ℝ) = fun _ ↦ 0 := extendZero_zero _
    change HasFDerivAt (extendZero (closure U) ⇑(0 : closure U →ᵇ ℝ)) 0 x.1
    rw [h0]
    exact hasFDerivAt_const 0 x.1
  add_mem' := fun {f g} hf hg x ↦ by
    have h : extendZero (closure U) ⇑(f.1 + g.1) =
        extendZero (closure U) f.1 + extendZero (closure U) g.1 := extendZero_add _ f.1 g.1
    change HasFDerivAt (extendZero (closure U) ⇑(f.1 + g.1)) (f.2 x + g.2 x) x.1
    rw [h]
    exact (hf x).add (hg x)
  smul_mem' := fun c {f} hf x ↦ by
    have h : extendZero (closure U) ⇑(c • f.1) = c • extendZero (closure U) f.1 :=
      extendZero_smul _ c f.1
    change HasFDerivAt (extendZero (closure U) ⇑(c • f.1)) (c • f.2 x) x.1
    rw [h]
    exact (hf x).const_smul c

/-- The normed space `C^{1,α}(Ū)`. -/
@[expose] def C1AlphaSpace (α : ℝ≥0) (U : Set E) : Type _ := c1Submodule α U

namespace C1AlphaSpace

variable {α : ℝ≥0} {U : Set E}

instance instNormedAddCommGroup : NormedAddCommGroup (C1AlphaSpace α U) := by
  unfold C1AlphaSpace
  infer_instance

instance instNormedSpace : NormedSpace ℝ (C1AlphaSpace α U) := by
  unfold C1AlphaSpace
  infer_instance

/-- The function `φ` (zero outside `Ū`). -/
def toFun (φ : C1AlphaSpace α U) : E → ℝ := extendZero (closure U) φ.1.1

/-- The derivative field on `U`. -/
def deriv (φ : C1AlphaSpace α U) : HolderSpace α U (E →L[ℝ] ℝ) := φ.1.2

theorem deriv_def (φ : C1AlphaSpace α U) : φ.deriv = φ.1.2 := by
  rfl

theorem norm_eq_max (φ : C1AlphaSpace α U) : ‖φ‖ = max ‖φ.1.1‖ ‖φ.deriv‖ := by
  change ‖(φ.1 : (closure U →ᵇ ℝ) × HolderSpace α U (E →L[ℝ] ℝ))‖ = _
  rw [Prod.norm_def]
  rfl

theorem toFun_apply (φ : C1AlphaSpace α U) {x : E} (hx : x ∈ closure U) :
    φ.toFun x = φ.1.1 ⟨x, hx⟩ :=
  extendZero_of_mem _ hx

theorem toFun_add (φ ψ : C1AlphaSpace α U) : (φ + ψ).toFun = φ.toFun + ψ.toFun := by
  funext x
  by_cases hx : x ∈ closure U
  · rw [Pi.add_apply, toFun_apply _ hx, toFun_apply _ hx, toFun_apply _ hx]; rfl
  · simp [toFun, extendZero_of_notMem _ hx]

theorem toFun_smul (c : ℝ) (φ : C1AlphaSpace α U) : (c • φ).toFun = c • φ.toFun := by
  funext x
  by_cases hx : x ∈ closure U
  · rw [Pi.smul_apply, toFun_apply _ hx, toFun_apply _ hx]; rfl
  · simp [toFun, extendZero_of_notMem _ hx]

theorem toFun_sub (φ ψ : C1AlphaSpace α U) : (φ - ψ).toFun = φ.toFun - ψ.toFun := by
  funext x
  by_cases hx : x ∈ closure U
  · rw [Pi.sub_apply, toFun_apply _ hx, toFun_apply _ hx, toFun_apply _ hx]; rfl
  · simp [toFun, extendZero_of_notMem _ hx]

theorem hasFDerivAt (φ : C1AlphaSpace α U) {x : E} (hx : x ∈ U) :
    HasFDerivAt φ.toFun (φ.deriv ⟨x, hx⟩) x :=
  φ.2 ⟨x, hx⟩

theorem fderiv_eq (φ : C1AlphaSpace α U) {x : E} (hx : x ∈ U) :
    fderiv ℝ φ.toFun x = φ.deriv ⟨x, hx⟩ :=
  (φ.hasFDerivAt hx).fderiv

theorem continuousOn_toFun (φ : C1AlphaSpace α U) : ContinuousOn φ.toFun (closure U) := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert φ.1.1.continuous using 1
  funext x
  exact φ.toFun_apply x.2

theorem contDiffOn_one (φ : C1AlphaSpace α U) (hU : IsOpen U) : ContDiffOn ℝ 1 φ.toFun U := by
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun x hx ↦ (φ.hasFDerivAt hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [Nat.cast_zero, contDiffOn_zero, continuousOn_iff_continuous_domRestrict]
  convert φ.deriv.continuous using 1
  funext x
  exact φ.fderiv_eq x.2

theorem abs_le_norm (φ : C1AlphaSpace α U) {x : E} (hx : x ∈ closure U) :
    |φ.toFun x| ≤ ‖φ‖ := by
  rw [φ.toFun_apply hx, ← Real.norm_eq_abs, norm_eq_max]
  exact (φ.1.1.norm_coe_le_norm ⟨x, hx⟩).trans (le_max_left _ _)

theorem norm_deriv_le (φ : C1AlphaSpace α U) : ‖φ.deriv‖ ≤ ‖φ‖ := by
  rw [norm_eq_max]; exact le_max_right _ _

theorem norm_fderiv_le_norm (φ : C1AlphaSpace α U) {x : E} (hx : x ∈ U) :
    ‖fderiv ℝ φ.toFun x‖ ≤ ‖φ‖ := by
  rw [φ.fderiv_eq hx]
  exact (φ.deriv.norm_apply_le _).trans φ.norm_deriv_le

theorem holderOnWith_fderiv (φ : C1AlphaSpace α U) :
    HolderOnWith ‖φ‖₊ α (fderiv ℝ φ.toFun) U := by
  intro x hx y hy
  rw [φ.fderiv_eq hx, φ.fderiv_eq hy]
  refine (φ.deriv.holderWith_nnnorm ⟨x, hx⟩ ⟨y, hy⟩).trans ?_
  gcongr
  · exact φ.norm_deriv_le
  · exact le_of_eq rfl

/-- An element of `C1AlphaSpace` from classical data: `φ ∈ C(Ū) ∩ C¹(U)` with `|φ| ≤ M₀` on `Ū`,
`‖Dφ‖ ≤ M₁` and `Dφ` `(K, α)`-Hölder in `U`. -/
def mk' (hα : 0 < α) (hU : IsOpen U) {φ : E → ℝ} (hc : ContinuousOn φ (closure U))
    (hd : ContDiffOn ℝ 1 φ U) {M₀ M₁ : ℝ} {K : ℝ≥0} (hb0 : ∀ x ∈ closure U, |φ x| ≤ M₀)
    (hb1 : ∀ x ∈ U, ‖fderiv ℝ φ x‖ ≤ M₁) (hH : HolderOnWith K α (fderiv ℝ φ) U) :
    C1AlphaSpace α U :=
  let val : closure U →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x : closure U ↦ φ x.1)
      (continuousOn_iff_continuous_domRestrict.mp hc) M₀
      (fun x ↦ by rw [Real.norm_eq_abs]; exact hb0 x.1 x.2)
  have hval : ∀ x ∈ closure U, extendZero (closure U) val x = φ x := fun x hx ↦ by
    rw [extendZero_of_mem _ hx]; rfl
  ⟨(val, holderSpaceOfHolderOnWith hα (fderiv ℝ φ) hb1 hH), fun x ↦ by
    have hev : φ =ᶠ[𝓝 x.1] extendZero (closure U) val :=
      Filter.eventually_of_mem (hU.mem_nhds x.2) fun y hy ↦ (hval y (subset_closure hy)).symm
    rw [holderSpaceOfHolderOnWith_apply]
    exact ((hd.contDiffAt (hU.mem_nhds x.2)).differentiableAt
      one_ne_zero).hasFDerivAt.congr_of_eventuallyEq hev.symm⟩

theorem mk'_toFun (hα : 0 < α) (hU : IsOpen U) {φ : E → ℝ} (hc : ContinuousOn φ (closure U))
    (hd : ContDiffOn ℝ 1 φ U) {M₀ M₁ : ℝ} {K : ℝ≥0} (hb0 : ∀ x ∈ closure U, |φ x| ≤ M₀)
    (hb1 : ∀ x ∈ U, ‖fderiv ℝ φ x‖ ≤ M₁) (hH : HolderOnWith K α (fderiv ℝ φ) U) {x : E}
    (hx : x ∈ closure U) : (mk' hα hU hc hd hb0 hb1 hH).toFun x = φ x := by
  rw [toFun_apply _ hx]; rfl

end C1AlphaSpace

/-- The closed subspace of `C^{1,α}(Ū)` functions vanishing on `∂U`. -/
@[expose] def boundaryZero (α : ℝ≥0) (U : Set E) : Submodule ℝ (C1AlphaSpace α U) where
  carrier := {φ | ∀ z ∈ frontier U, φ.toFun z = 0}
  zero_mem' := fun z hz ↦ by
    rw [C1AlphaSpace.toFun_apply _ (frontier_subset_closure hz)]; rfl
  add_mem' := fun {φ ψ} hφ hψ z hz ↦ by
    rw [C1AlphaSpace.toFun_add, Pi.add_apply, hφ z hz, hψ z hz, add_zero]
  smul_mem' := fun c {φ} hφ z hz ↦ by
    rw [C1AlphaSpace.toFun_smul, Pi.smul_apply, hφ z hz, smul_zero]

theorem mem_boundaryZero {α : ℝ≥0} {U : Set E} {φ : C1AlphaSpace α U} :
    φ ∈ boundaryZero α U ↔ ∀ z ∈ frontier U, φ.toFun z = 0 :=
  Iff.rfl

instance isClosed_boundaryZero {α : ℝ≥0} {U : Set E} :
    IsClosed (boundaryZero α U : Set (C1AlphaSpace α U)) := by
  have heq : (boundaryZero α U : Set (C1AlphaSpace α U)) =
      ⋂ z, ⋂ hz : z ∈ frontier U, {φ : C1AlphaSpace α U |
        φ.1.1 ⟨z, frontier_subset_closure hz⟩ = 0} := by
    ext φ
    simp only [SetLike.mem_coe, mem_boundaryZero, mem_iInter, mem_ofPred_eq]
    exact forall₂_congr fun z hz ↦ by rw [C1AlphaSpace.toFun_apply]
  rw [heq]
  refine isClosed_iInter fun z ↦ isClosed_iInter fun hz ↦ isClosed_eq ?_ continuous_const
  exact (BoundedContinuousFunction.evalCLM ℝ (⟨z, frontier_subset_closure hz⟩ :
    closure U)).continuous.comp (continuous_fst.comp continuous_subtype_val)

/-- Two extensions with the same boundary values define the same boundary datum. -/
theorem mk_eq_mk_iff {α : ℝ≥0} {U : Set E} {φ ψ : C1AlphaSpace α U} :
    (Submodule.Quotient.mk φ : C1AlphaSpace α U ⧸ boundaryZero α U) =
        Submodule.Quotient.mk ψ ↔ ∀ z ∈ frontier U, φ.toFun z = ψ.toFun z := by
  rw [Submodule.Quotient.eq, mem_boundaryZero]
  refine forall₂_congr fun z _ ↦ ?_
  rw [C1AlphaSpace.toFun_sub, Pi.sub_apply, sub_eq_zero]

end ReactionDiffusionLib.ObliqueProblem.Thm631
