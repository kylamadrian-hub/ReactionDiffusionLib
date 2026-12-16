/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.Thm631.C1Space
public import ReactionDiffusionLib.ObliqueProblem.Internal.Thm631.Operator
import PaperLib.Analysis.EllipticPDE.DomainGeometry

/-!
# The boundary operator `N u = γ u + β · Du` as a bounded map into `C^{1,α}(Ω̄)`

For `γ, β ∈ C^{1,α}(Ω̄)` (global functions, `C¹` in `Ω` with bounded `α`-Hölder derivative and
continuous on `Ω̄`) and `u ∈ C^{2,α}(Ω̄)`, the function `γ u + Du(β)` lies in `C^{1,α}(Ω̄)`, with
derivative `u Dγ + γ Du + D²u(·, β) + Du ∘ Dβ` in `Ω`; each term is a pointwise bilinear
combination of `α`-Hölder fields. This gives the boundary component of the map `𝔏_t` of
Gilbarg–Trudinger's proof of Theorem 6.31 (p. 129).

## Main definitions

* `ReactionDiffusionLib.ObliqueProblem.Thm631.boundaryOpL`, with `boundaryOpL_toFun`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem.Thm631

open Set Filter Topology TauCeti TauCeti.PDE
open scoped NNReal BoundedContinuousFunction

variable {n : ℕ} {hn : 0 < n} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {γX : EuclideanSpace ℝ (Fin n) → ℝ} {βX : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

local notation "Eₙ" => EuclideanSpace ℝ (Fin n)

/-- A bound in `Ω` passes to `Ω̄` for a function continuous on `Ω̄`. -/
theorem norm_le_on_closure {F : Type*} [NormedAddCommGroup F] {g : Eₙ → F} {M : ℝ}
    (hg : ContinuousOn g (closure Ω)) (hM : ∀ x ∈ Ω, ‖g x‖ ≤ M) :
    ∀ x ∈ closure Ω, ‖g x‖ ≤ M :=
  fun _ hx ↦ le_on_closure hM (continuous_norm.comp_continuousOn hg) continuousOn_const hx

/-- The second derivative field as a bounded linear map. -/
def hessL {hU : IsOpen Ω} :
    ObliqueC2AlphaSpace α hU γX βX →L[ℝ] HolderSpace α Ω (Eₙ →L[ℝ] Eₙ →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := ObliqueC2AlphaSpace.hess
      map_add' := ObliqueC2AlphaSpace.hess_add
      map_smul' := ObliqueC2AlphaSpace.hess_smul }
    1 fun u ↦ by rw [one_mul]; exact u.norm_hess_le

theorem hessL_apply {hU : IsOpen Ω} (u : ObliqueC2AlphaSpace α hU γX βX) :
    hessL u = u.hess := by
  rfl

/-- The derivative `u Dγ + γ Du + D²u(·, β) + Du ∘ Dβ` of `γ u + Du(β)`, as a bounded linear map
into `C^α(Ω̄)`. -/
def boundaryDerivL (hα : 0 < α) (hα1 : α < 1) (hΩ : IsC2AlphaDomain hn Ω α)
    {γ : Eₙ → ℝ} {β : Eₙ → Eₙ} {M : ℝ} (hM : 0 ≤ M)
    (hγ1 : ContDiffOn ℝ 1 γ Ω) (hγb : ∀ x ∈ Ω, |γ x| ≤ M ∧ ‖fderiv ℝ γ x‖ ≤ M)
    (hγh : HolderOnWith M.toNNReal α (fderiv ℝ γ) Ω)
    (hβ1 : ContDiffOn ℝ 1 β Ω) (hβb : ∀ x ∈ Ω, ‖β x‖ ≤ M ∧ ‖fderiv ℝ β x‖ ≤ M)
    (hβh : HolderOnWith M.toNNReal α (fderiv ℝ β) Ω) :
    ObliqueC2AlphaSpace α hΩ.isOpen γX βX →L[ℝ] HolderSpace α Ω (Eₙ →L[ℝ] ℝ) :=
  let hEx := exists_holderOnWith_of_contDiffOn_one hα1.le hΩ
  have hC := hEx.choose_spec
  let γ_hol : HolderSpace α Ω ℝ := holderSpaceOfHolderOnWith hα γ
    (fun x hx ↦ by rw [Real.norm_eq_abs]; exact (hγb x hx).1)
    (hC.2 hM hγ1 (fun x hx ↦ by rw [Real.norm_eq_abs]; exact (hγb x hx).1)
      (fun x hx ↦ (hγb x hx).2))
  let Dγ_hol : HolderSpace α Ω (Eₙ →L[ℝ] ℝ) :=
    holderSpaceOfHolderOnWith hα (fderiv ℝ γ) (fun x hx ↦ (hγb x hx).2) hγh
  let β_hol : HolderSpace α Ω Eₙ := holderSpaceOfHolderOnWith hα β
    (fun x hx ↦ (hβb x hx).1)
    (hC.2 hM hβ1 (fun x hx ↦ (hβb x hx).1) (fun x hx ↦ (hβb x hx).2))
  let Dβ_hol : HolderSpace α Ω (Eₙ →L[ℝ] Eₙ) :=
    holderSpaceOfHolderOnWith hα (fderiv ℝ β) (fun x hx ↦ (hβb x hx).2) hβh
  let B1 : ℝ →L[ℝ] (Eₙ →L[ℝ] ℝ) →L[ℝ] (Eₙ →L[ℝ] ℝ) := ContinuousLinearMap.lsmul ℝ ℝ
  let B2 : (Eₙ →L[ℝ] Eₙ →L[ℝ] ℝ) →L[ℝ] Eₙ →L[ℝ] (Eₙ →L[ℝ] ℝ) :=
    ((ContinuousLinearMap.flipₗᵢ ℝ Eₙ Eₙ ℝ).toContinuousLinearEquiv :
      (Eₙ →L[ℝ] Eₙ →L[ℝ] ℝ) →L[ℝ] Eₙ →L[ℝ] Eₙ →L[ℝ] ℝ)
  let B3 : (Eₙ →L[ℝ] ℝ) →L[ℝ] (Eₙ →L[ℝ] Eₙ) →L[ℝ] (Eₙ →L[ℝ] ℝ) :=
    ContinuousLinearMap.compL ℝ Eₙ Eₙ ℝ
  (B1.compHolder₂.flip Dγ_hol).comp (valueHolderL hα hα1 hΩ) +
    (B1.compHolder₂ γ_hol).comp (gradHolderL hα hα1 hΩ) +
    (B2.compHolder₂.flip β_hol).comp hessL +
    (B3.compHolder₂.flip Dβ_hol).comp (gradHolderL hα hα1 hΩ)

theorem boundaryDerivL_apply (hα : 0 < α) (hα1 : α < 1) (hΩ : IsC2AlphaDomain hn Ω α)
    {γ : Eₙ → ℝ} {β : Eₙ → Eₙ} {M : ℝ} (hM : 0 ≤ M)
    (hγ1 : ContDiffOn ℝ 1 γ Ω) (hγb : ∀ x ∈ Ω, |γ x| ≤ M ∧ ‖fderiv ℝ γ x‖ ≤ M)
    (hγh : HolderOnWith M.toNNReal α (fderiv ℝ γ) Ω)
    (hβ1 : ContDiffOn ℝ 1 β Ω) (hβb : ∀ x ∈ Ω, ‖β x‖ ≤ M ∧ ‖fderiv ℝ β x‖ ≤ M)
    (hβh : HolderOnWith M.toNNReal α (fderiv ℝ β) Ω)
    (u : ObliqueC2AlphaSpace α hΩ.isOpen γX βX) (x : Ω) :
    boundaryDerivL hα hα1 hΩ hM hγ1 hγb hγh hβ1 hβb hβh u x =
      u.toFun x.1 • fderiv ℝ γ x.1 + γ x.1 • fderiv ℝ u.toFun x.1 +
        (u.hess x).flip (β x.1) + (fderiv ℝ u.toFun x.1).comp (fderiv ℝ β x.1) := by
  simp only [boundaryDerivL, _root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, HolderSpace.add_apply,
    ContinuousLinearMap.compHolder₂_apply, holderSpaceOfHolderOnWith_apply,
    gradHolderL_apply, valueHolderL_apply, hessL_apply, ContinuousLinearMap.lsmul_apply,
    ContinuousLinearMap.compL_apply]
  rfl

/-- The boundary operator `u ↦ γ u + Du(β)` as a bounded linear map into `C^{1,α}(Ω̄)`. -/
def boundaryOpL (hα : 0 < α) (hα1 : α < 1) (hΩ : IsC2AlphaDomain hn Ω α)
    {γ : Eₙ → ℝ} {β : Eₙ → Eₙ} {M : ℝ} (hM : 0 ≤ M)
    (hγc : ContinuousOn γ (closure Ω)) (hγ1 : ContDiffOn ℝ 1 γ Ω)
    (hγb : ∀ x ∈ Ω, |γ x| ≤ M ∧ ‖fderiv ℝ γ x‖ ≤ M)
    (hγh : HolderOnWith M.toNNReal α (fderiv ℝ γ) Ω)
    (hβc : ContinuousOn β (closure Ω)) (hβ1 : ContDiffOn ℝ 1 β Ω)
    (hβb : ∀ x ∈ Ω, ‖β x‖ ≤ M ∧ ‖fderiv ℝ β x‖ ≤ M)
    (hβh : HolderOnWith M.toNNReal α (fderiv ℝ β) Ω) :
    ObliqueC2AlphaSpace α hΩ.isOpen γX βX →L[ℝ] C1AlphaSpace α Ω :=
  let D := boundaryDerivL hα hα1 hΩ hM hγ1 hγb hγh hβ1 hβb hβh
  have hγcl := norm_le_on_closure hγc (fun x hx ↦ by rw [Real.norm_eq_abs]; exact (hγb x hx).1)
  have hβcl := norm_le_on_closure hβc (fun x hx ↦ (hβb x hx).1)
  have hval : ∀ (u : ObliqueC2AlphaSpace α hΩ.isOpen γX βX), ∀ x ∈ closure Ω,
      ‖γ x * u.toFun x + u.gradExt x (β x)‖ ≤ 2 * M * ‖u‖ := fun u x hx ↦ by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Real.norm_eq_abs (u.toFun x)]
    have h1 := mul_le_mul (hγcl x hx) (u.abs_le_norm hx) (abs_nonneg _) hM
    have h2 := ((u.gradExt x).le_opNorm (β x)).trans
      (mul_le_mul (u.norm_gradExt_le_norm hx) (hβcl x hx) (norm_nonneg _) (norm_nonneg _))
    linarith
  let toFun : ObliqueC2AlphaSpace α hΩ.isOpen γX βX → C1AlphaSpace α Ω := fun u ↦
    ⟨(BoundedContinuousFunction.ofNormedAddCommGroup
        (fun x : closure Ω ↦ γ x.1 * u.toFun x.1 + u.gradExt x.1 (β x.1))
        (continuousOn_iff_continuous_domRestrict.mp
          ((hγc.mul u.continuousOn_toFun).add (u.continuousOn_gradExt.clm_apply hβc)))
        (2 * M * ‖u‖) (fun x ↦ hval u x.1 x.2), D u), fun x ↦ by
      have hx := x.2
      have hev : (fun y ↦ γ y * u.toFun y + u.gradExt y (β y)) =ᶠ[𝓝 x.1]
          extendZero (closure Ω) (BoundedContinuousFunction.ofNormedAddCommGroup
            (fun x : closure Ω ↦ γ x.1 * u.toFun x.1 + u.gradExt x.1 (β x.1))
            (continuousOn_iff_continuous_domRestrict.mp
              ((hγc.mul u.continuousOn_toFun).add (u.continuousOn_gradExt.clm_apply hβc)))
            (2 * M * ‖u‖) (fun x ↦ hval u x.1 x.2)) :=
        Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx) fun y hy ↦ by
          rw [extendZero_of_mem _ (subset_closure hy)]; rfl
      have hγd : HasFDerivAt γ (fderiv ℝ γ x.1) x.1 :=
        ((hγ1.contDiffAt (hΩ.isOpen.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
      have hβd : HasFDerivAt β (fderiv ℝ β x.1) x.1 :=
        ((hβ1.contDiffAt (hΩ.isOpen.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
      have hF := (hγd.mul (u.hasFDerivAt hx)).add ((u.hasFDerivAt_gradExt hx).clm_apply hβd)
      refine (hF.congr_of_eventuallyEq hev.symm).congr_fderiv ?_
      change _ = D u x
      rw [boundaryDerivL_apply, ← u.fderiv_eq hx]
      abel⟩
  LinearMap.mkContinuous
    { toFun := toFun
      map_add' := fun u v ↦ by
        refine Subtype.ext (Prod.ext ?_ (map_add D u v))
        ext x
        change γ x.1 * (u + v).toFun x.1 + (u + v).gradExt x.1 (β x.1) =
          (γ x.1 * u.toFun x.1 + u.gradExt x.1 (β x.1)) +
            (γ x.1 * v.toFun x.1 + v.gradExt x.1 (β x.1))
        rw [ObliqueC2AlphaSpace.toFun_add, ObliqueC2AlphaSpace.gradExt_add, Pi.add_apply,
          Pi.add_apply, _root_.add_apply]
        ring
      map_smul' := fun c u ↦ by
        refine Subtype.ext (Prod.ext ?_ (map_smul D c u))
        ext x
        change γ x.1 * (c • u).toFun x.1 + (c • u).gradExt x.1 (β x.1) =
          c * (γ x.1 * u.toFun x.1 + u.gradExt x.1 (β x.1))
        rw [ObliqueC2AlphaSpace.toFun_smul, ObliqueC2AlphaSpace.gradExt_smul, Pi.smul_apply,
          Pi.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
    (2 * M + ‖D‖) fun u ↦ by
      change ‖toFun u‖ ≤ _
      rw [C1AlphaSpace.norm_eq_max]
      refine max_le ?_ ?_
      · refine ((BoundedContinuousFunction.norm_le (by positivity)).2
          fun x ↦ hval u x.1 x.2).trans ?_
        nlinarith [norm_nonneg D, norm_nonneg u]
      · rw [C1AlphaSpace.deriv_def]
        change ‖D u‖ ≤ _
        nlinarith [D.le_opNorm u, norm_nonneg u]

theorem boundaryOpL_toFun (hα : 0 < α) (hα1 : α < 1) (hΩ : IsC2AlphaDomain hn Ω α)
    {γ : Eₙ → ℝ} {β : Eₙ → Eₙ} {M : ℝ} (hM : 0 ≤ M)
    (hγc : ContinuousOn γ (closure Ω)) (hγ1 : ContDiffOn ℝ 1 γ Ω)
    (hγb : ∀ x ∈ Ω, |γ x| ≤ M ∧ ‖fderiv ℝ γ x‖ ≤ M)
    (hγh : HolderOnWith M.toNNReal α (fderiv ℝ γ) Ω)
    (hβc : ContinuousOn β (closure Ω)) (hβ1 : ContDiffOn ℝ 1 β Ω)
    (hβb : ∀ x ∈ Ω, ‖β x‖ ≤ M ∧ ‖fderiv ℝ β x‖ ≤ M)
    (hβh : HolderOnWith M.toNNReal α (fderiv ℝ β) Ω)
    (u : ObliqueC2AlphaSpace α hΩ.isOpen γX βX) {x : Eₙ} (hx : x ∈ closure Ω) :
    (boundaryOpL hα hα1 hΩ hM hγc hγ1 hγb hγh hβc hβ1 hβb hβh u).toFun x =
      γ x * u.toFun x + u.gradExt x (β x) := by
  rw [C1AlphaSpace.toFun_apply _ hx]
  rfl

end ReactionDiffusionLib.ObliqueProblem.Thm631
