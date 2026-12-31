/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReactionDiffusionLib.LamLou.Ch01.IsC21On
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Calculus helpers for the generalized relative entropy (Lam–Lou, Lemma 4.3.1)

* `fderiv_flux_apply`: the product rule for the flux component
  `F_i = ψG(w)P + ψG'(w)(U − wP) − φG(w)S`.
* slice regularity: a `C^{2,1}` function has `C¹` time slices with `C¹` spatial derivative.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch04Entropy

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- **Product rule for the entropy flux component.** -/
theorem fderiv_flux_apply {ψ φ w P U S : E → ℝ} {G : ℝ → ℝ} {x : E}
    (hψ : DifferentiableAt ℝ ψ x) (hφ : DifferentiableAt ℝ φ x) (hw : DifferentiableAt ℝ w x)
    (hP : DifferentiableAt ℝ P x) (hU : DifferentiableAt ℝ U x) (hS : DifferentiableAt ℝ S x)
    (hG : HasDerivAt G (deriv G (w x)) (w x))
    (hG' : HasDerivAt (deriv G) (deriv (deriv G) (w x)) (w x)) (v : E) :
    fderiv ℝ (fun y => ψ y * G (w y) * P y + ψ y * deriv G (w y) * (U y - w y * P y) -
        φ y * G (w y) * S y) x v =
      G (w x) * (fderiv ℝ ψ x v * P x) + ψ x * deriv G (w x) * (fderiv ℝ w x v * P x) +
        ψ x * G (w x) * fderiv ℝ P x v +
        deriv G (w x) * (fderiv ℝ ψ x v * (U x - w x * P x)) +
        ψ x * deriv (deriv G) (w x) * (fderiv ℝ w x v * (U x - w x * P x)) +
        ψ x * deriv G (w x) * fderiv ℝ U x v - ψ x * deriv G (w x) * (fderiv ℝ w x v * P x) -
        ψ x * deriv G (w x) * w x * fderiv ℝ P x v -
        G (w x) * (fderiv ℝ φ x v * S x) - φ x * deriv G (w x) * (fderiv ℝ w x v * S x) -
        φ x * G (w x) * fderiv ℝ S x v := by
  have hGw : HasFDerivAt (fun y => G (w y)) (deriv G (w x) • fderiv ℝ w x) x :=
    hG.comp_hasFDerivAt x hw.hasFDerivAt
  have hG'w : HasFDerivAt (fun y => deriv G (w y)) (deriv (deriv G) (w x) • fderiv ℝ w x) x :=
    hG'.comp_hasFDerivAt x hw.hasFDerivAt
  have h1 := (hψ.hasFDerivAt.mul hGw).mul hP.hasFDerivAt
  have h2 := (hψ.hasFDerivAt.mul hG'w).mul (hU.hasFDerivAt.sub (hw.hasFDerivAt.mul hP.hasFDerivAt))
  have h3 := (hφ.hasFDerivAt.mul hGw).mul hS.hasFDerivAt
  have h : HasFDerivAt (fun y => ψ y * G (w y) * P y + ψ y * deriv G (w y) * (U y - w y * P y) -
      φ y * G (w y) * S y) _ x := (h1.add h2).sub h3
  rw [h.fderiv]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, Pi.mul_apply, Pi.sub_apply]
  ring

/-- Time slices of a `C^{2,1}` function are `C¹` on the spatial slice of the open set. -/
theorem IsC21On.contDiffOn_slice {Ω : Set E} {J : Set ℝ} {θ : E × ℝ → ℝ}
    (h : IsC21On (Ω ×ˢ J) θ) {t : ℝ} (ht : t ∈ J) :
    ContDiffOn ℝ 1 (fun y => θ (y, t)) Ω := by
  have hmaps : Set.MapsTo (fun y : E => (y, t)) Ω (Ω ×ˢ J) := fun y hy => ⟨hy, ht⟩
  exact h.2.1.comp (contDiff_id.prodMk contDiff_const).contDiffOn hmaps

/-- The spatial slice of `Ω × J` at a time of `J` is open when `Ω × J` is open and `J ∋ t`. -/
theorem isOpen_of_isOpen_prod {Ω : Set E} {J : Set ℝ} (h : IsOpen (Ω ×ˢ J)) {t : ℝ}
    (ht : t ∈ J) : IsOpen Ω := by
  have : Ω = (fun y : E => (y, t)) ⁻¹' (Ω ×ˢ J) := by
    ext y; simp [ht]
  rw [this]
  exact h.preimage (continuous_id.prodMk continuous_const)

/-- The spatial derivative of a time slice of a `C^{2,1}` function is `C¹`. -/
theorem IsC21On.contDiffOn_fderiv_slice {Ω : Set E} {J : Set ℝ} {θ : E × ℝ → ℝ}
    (h : IsC21On (Ω ×ˢ J) θ) {t : ℝ} (ht : t ∈ J) :
    ContDiffOn ℝ 1 (fderiv ℝ (fun y => θ (y, t))) Ω := by
  have hΩ := isOpen_of_isOpen_prod h.1 ht
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
  refine ⟨fun y hy => (h.2.2.1 (y, t) ⟨hy, ht⟩).differentiableWithinAt, by simp, ?_⟩
  have hmaps : Set.MapsTo (fun y : E => (y, t)) Ω (Ω ×ˢ J) := fun y hy => ⟨hy, ht⟩
  exact (h.2.2.2.comp (continuous_id.prodMk continuous_const).continuousOn hmaps)
    |> contDiffOn_zero.mpr

end ReactionDiffusionLib.LamLou.Internal.Ch04Entropy

end
