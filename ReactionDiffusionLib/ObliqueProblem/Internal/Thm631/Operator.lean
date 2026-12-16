/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Portions copyright (c) 2026 The PaperLib contributors
(PaperLib/Analysis/EllipticPDE/SchauderDirichletExistence.lean).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.Thm631.Space
public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import TauCeti.Analysis.Holder.Bilinear
import PaperLib.Analysis.EllipticPDE.DomainGeometry

/-!
# The operator `L` as a bounded map `C^{2,α}(Ω̄) → C^α(Ω̄)` on the oblique space

On a `C^{2,α}` domain `Ω`, a function with bounded value and derivative in `Ω` is `α`-Hölder
there (PaperLib's `TauCeti.PDE.exists_holderOnWith_of_contDiffOn_one`). Hence `u ↦ u`,
`u ↦ Du` and `u ↦ Dᵢⱼ u` are bounded linear maps from `ObliqueC2AlphaSpace` into Hölder spaces
on `Ω`, and so is `u ↦ L u = aⁱʲ Dᵢⱼ u + bⁱ Dᵢ u + c u` for coefficients in `C^α(Ω̄)`. This is the
map `𝔏` of Gilbarg–Trudinger's proof of Theorem 6.31 (p. 129), on the kernel of the boundary
operator. The construction follows the private maps of PaperLib's
`SchauderDirichletExistence`.

## Main definitions

* `ReactionDiffusionLib.ObliqueProblem.Thm631.valueHolderL`,
  `ReactionDiffusionLib.ObliqueProblem.Thm631.nonDivergenceOpL`, with their `apply` lemmas.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem.Thm631

open Set TauCeti TauCeti.PDE
open scoped NNReal

variable {n : ℕ} {hn : 0 < n} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {γ : EuclideanSpace ℝ (Fin n) → ℝ} {β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

local notation "Eₙ" => EuclideanSpace ℝ (Fin n)

namespace ObliqueC2AlphaSpace

variable {hU : IsOpen Ω}

theorem fderiv_add (u v : ObliqueC2AlphaSpace α hU γ β) {x : Eₙ} (hx : x ∈ Ω) :
    fderiv ℝ (u + v).toFun x = fderiv ℝ u.toFun x + fderiv ℝ v.toFun x := by
  rw [toFun_add]
  exact _root_.fderiv_add (u.hasFDerivAt hx).differentiableAt (v.hasFDerivAt hx).differentiableAt

theorem fderiv_smul (c : ℝ) (u : ObliqueC2AlphaSpace α hU γ β) {x : Eₙ} (hx : x ∈ Ω) :
    fderiv ℝ (c • u).toFun x = c • fderiv ℝ u.toFun x := by
  rw [toFun_smul]
  exact _root_.fderiv_const_smul (u.hasFDerivAt hx).differentiableAt c

theorem norm_fderiv_fderiv_le_norm (u : ObliqueC2AlphaSpace α hU γ β) {x : Eₙ} (hx : x ∈ Ω) :
    ‖fderiv ℝ (fderiv ℝ u.toFun) x‖ ≤ ‖u‖ := by
  rw [← continuousMultilinearCurryFin2_iteratedFDeriv_two, LinearIsometryEquiv.norm_map]
  exact u.norm_iteratedFDeriv_two_le_norm hx

end ObliqueC2AlphaSpace

/-- The embedding `u ↦ u` into `C^α(Ω̄)`. -/
def valueHolderL (hα : 0 < α) (hα1 : α < 1) (hΩ : IsC2AlphaDomain hn Ω α) :
    ObliqueC2AlphaSpace α hΩ.isOpen γ β →L[ℝ] HolderSpace α Ω ℝ :=
  let hEx := exists_holderOnWith_of_contDiffOn_one hα1.le hΩ
  have hC := hEx.choose_spec
  LinearMap.mkContinuous
    { toFun := fun u ↦
        holderSpaceOfHolderOnWith hα u.toFun (M := ‖u‖) (K := (hEx.choose * ‖u‖).toNNReal)
          (fun x hx ↦ by rw [Real.norm_eq_abs]; exact u.abs_le_norm (subset_closure hx))
          (hC.2 (norm_nonneg u) (u.contDiffOn_two.of_le (by norm_num))
            (fun x hx ↦ by rw [Real.norm_eq_abs]; exact u.abs_le_norm (subset_closure hx))
            (fun x hx ↦ u.norm_fderiv_le_norm hx))
      map_add' := fun u v ↦ HolderSpace.ext fun x ↦ by
        simp [holderSpaceOfHolderOnWith_apply, ObliqueC2AlphaSpace.toFun_add]
      map_smul' := fun c u ↦ HolderSpace.ext fun x ↦ by
        simp [holderSpaceOfHolderOnWith_apply, ObliqueC2AlphaSpace.toFun_smul] }
    (1 + hEx.choose) fun u ↦ by
      refine (norm_holderSpaceOfHolderOnWith_le hα _ (norm_nonneg u) _ _).trans ?_
      rw [Real.coe_toNNReal _ (mul_nonneg hC.1.le (norm_nonneg u))]
      linarith

theorem valueHolderL_apply (hα : 0 < α) (hα1 : α < 1) (hΩ : IsC2AlphaDomain hn Ω α)
    (u : ObliqueC2AlphaSpace α hΩ.isOpen γ β) (x : Ω) :
    valueHolderL hα hα1 hΩ u x = u.toFun x.1 :=
  holderSpaceOfHolderOnWith_apply hα _ _ _ x

/-- The gradient `u ↦ Du` into `C^α(Ω̄)`. -/
def gradHolderL (hα : 0 < α) (hα1 : α < 1) (hΩ : IsC2AlphaDomain hn Ω α) :
    ObliqueC2AlphaSpace α hΩ.isOpen γ β →L[ℝ] HolderSpace α Ω (Eₙ →L[ℝ] ℝ) :=
  let hEx := exists_holderOnWith_of_contDiffOn_one hα1.le hΩ
  have hC := hEx.choose_spec
  LinearMap.mkContinuous
    { toFun := fun u ↦
        holderSpaceOfHolderOnWith hα (fderiv ℝ u.toFun) (M := ‖u‖)
          (K := (hEx.choose * ‖u‖).toNNReal) (fun x hx ↦ u.norm_fderiv_le_norm hx)
          (hC.2 (norm_nonneg u) (u.contDiffOn_two.fderiv_of_isOpen hΩ.isOpen (m := 1) le_rfl)
            (fun x hx ↦ u.norm_fderiv_le_norm hx)
            (fun x hx ↦ u.norm_fderiv_fderiv_le_norm hx))
      map_add' := fun u v ↦ HolderSpace.ext fun x ↦ by
        rw [holderSpaceOfHolderOnWith_apply, HolderSpace.add_apply,
          holderSpaceOfHolderOnWith_apply, holderSpaceOfHolderOnWith_apply,
          ObliqueC2AlphaSpace.fderiv_add _ _ x.2]
      map_smul' := fun c u ↦ HolderSpace.ext fun x ↦ by
        rw [holderSpaceOfHolderOnWith_apply, HolderSpace.smul_apply,
          holderSpaceOfHolderOnWith_apply, ObliqueC2AlphaSpace.fderiv_smul _ _ x.2]
        rfl }
    (1 + hEx.choose) fun u ↦ by
      refine (norm_holderSpaceOfHolderOnWith_le hα _ (norm_nonneg u) _ _).trans ?_
      rw [Real.coe_toNNReal _ (mul_nonneg hC.1.le (norm_nonneg u))]
      linarith

theorem gradHolderL_apply (hα : 0 < α) (hα1 : α < 1) (hΩ : IsC2AlphaDomain hn Ω α)
    (u : ObliqueC2AlphaSpace α hΩ.isOpen γ β) (x : Ω) :
    gradHolderL hα hα1 hΩ u x = fderiv ℝ u.toFun x.1 :=
  holderSpaceOfHolderOnWith_apply hα _ _ _ x

/-- The second partial derivative `u ↦ Dᵢⱼ u` into `C^α(Ω̄)`. -/
def secondPartialHolderL {hU : IsOpen Ω} (i j : Fin n) :
    ObliqueC2AlphaSpace α hU γ β →L[ℝ] HolderSpace α Ω ℝ :=
  let evalB : (Eₙ →L[ℝ] Eₙ →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
      (ContinuousLinearMap.apply ℝ (Eₙ →L[ℝ] ℝ) (EuclideanSpace.single i (1 : ℝ)))
  let hessCLM : ObliqueC2AlphaSpace α hU γ β →L[ℝ] HolderSpace α Ω (Eₙ →L[ℝ] Eₙ →L[ℝ] ℝ) :=
    LinearMap.mkContinuous
      { toFun := ObliqueC2AlphaSpace.hess
        map_add' := ObliqueC2AlphaSpace.hess_add
        map_smul' := ObliqueC2AlphaSpace.hess_smul }
      1 fun u ↦ by rw [one_mul]; exact u.norm_hess_le
  (HolderSpace.compLeftL (α := α) (X := Ω) evalB).comp hessCLM

theorem secondPartialHolderL_apply {hU : IsOpen Ω} (i j : Fin n)
    (u : ObliqueC2AlphaSpace α hU γ β) (x : Ω) :
    secondPartialHolderL i j u x =
      fderiv ℝ (fderiv ℝ u.toFun) x.1 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  dsimp only [secondPartialHolderL, ContinuousLinearMap.comp_apply]
  rw [HolderSpace.compLeftL_apply, LinearMap.mkContinuous_apply]
  change u.hess x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = _
  rw [u.fderiv_fderiv_eq x.2]

/-- The operator `u ↦ L u = aⁱʲ Dᵢⱼ u + bⁱ Dᵢ u + c u` into `C^α(Ω̄)`. -/
def nonDivergenceOpL (hα : 0 < α) (hα1 : α < 1) (hΩ : IsC2AlphaDomain hn Ω α)
    {a : Eₙ → Matrix (Fin n) (Fin n) ℝ} {b : Eₙ → Eₙ} {c : Eₙ → ℝ} {M : ℝ}
    (ha : ∀ i j, (∀ x ∈ Ω, |a x i j| ≤ M) ∧ HolderOnWith M.toNNReal α (fun x ↦ a x i j) Ω)
    (hb : (∀ x ∈ Ω, ‖b x‖ ≤ M) ∧ HolderOnWith M.toNNReal α b Ω)
    (hc : (∀ x ∈ Ω, |c x| ≤ M) ∧ HolderOnWith M.toNNReal α c Ω) :
    ObliqueC2AlphaSpace α hΩ.isOpen γ β →L[ℝ] HolderSpace α Ω ℝ :=
  let a_hol : Fin n → Fin n → HolderSpace α Ω ℝ := fun i j ↦
    holderSpaceOfHolderOnWith hα (fun x ↦ a x i j)
      (fun x hx ↦ by rw [Real.norm_eq_abs]; exact (ha i j).1 x hx) (ha i j).2
  let b_hol : HolderSpace α Ω Eₙ := holderSpaceOfHolderOnWith hα b hb.1 hb.2
  let c_hol : HolderSpace α Ω ℝ :=
    holderSpaceOfHolderOnWith hα c (fun x hx ↦ by rw [Real.norm_eq_abs]; exact hc.1 x hx) hc.2
  let mulB : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  let evalB : (Eₙ →L[ℝ] ℝ) →L[ℝ] Eₙ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ (Eₙ →L[ℝ] ℝ)
  (∑ i : Fin n, ∑ j : Fin n,
      (mulB.compHolder₂ (a_hol i j)).comp (secondPartialHolderL i j)) +
    (evalB.compHolder₂.flip b_hol).comp (gradHolderL hα hα1 hΩ) +
    (mulB.compHolder₂ c_hol).comp (valueHolderL hα hα1 hΩ)

theorem nonDivergenceOpL_apply (hα : 0 < α) (hα1 : α < 1) (hΩ : IsC2AlphaDomain hn Ω α)
    {a : Eₙ → Matrix (Fin n) (Fin n) ℝ} {b : Eₙ → Eₙ} {c : Eₙ → ℝ} {M : ℝ}
    (ha : ∀ i j, (∀ x ∈ Ω, |a x i j| ≤ M) ∧ HolderOnWith M.toNNReal α (fun x ↦ a x i j) Ω)
    (hb : (∀ x ∈ Ω, ‖b x‖ ≤ M) ∧ HolderOnWith M.toNNReal α b Ω)
    (hc : (∀ x ∈ Ω, |c x| ≤ M) ∧ HolderOnWith M.toNNReal α c Ω)
    (u : ObliqueC2AlphaSpace α hΩ.isOpen γ β) (x : Ω) :
    nonDivergenceOpL hα hα1 hΩ ha hb hc u x = nonDivergenceOp a b c u.toFun x.1 := by
  simp only [nonDivergenceOpL, nonDivergenceOp_apply, _root_.add_apply,
    _root_.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, HolderSpace.add_apply, HolderSpace.sum_apply,
    ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.id_apply, holderSpaceOfHolderOnWith_apply, secondPartialHolderL_apply,
    gradHolderL_apply, valueHolderL_apply]

end ReactionDiffusionLib.ObliqueProblem.Thm631
