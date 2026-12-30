/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Dynamics.AubryMather.Legendre
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Legendre transform depending on a parameter

Let `P` be a complete normed space, `E` a finite-dimensional inner product space and
`G : P × E → ℝ` of class `C²` such that every fibre `p ↦ G (a, p)` is locally uniformly convex
and superlinear (`Dynamics.IsLocallyUniformlyConvex`, `Dynamics.IsSuperlinear`). Then the
fibrewise Legendre transform `(a, v) ↦ sup_p (⟪p, v⟫ − G (a, p))` is of class `C²` jointly in
`(a, v)`, the maximiser is of class `C¹`, and the derivative is given by the envelope identity.

This is the argument of `Dynamics.contDiff_fenchelLagrangian` (where the parameter space is the
fibre itself) for a general parameter space; the single-fibre results are used as they are.
It is used for Calvez–Lam (1.5) with the parameter `(I, x) ∈ ℝ × ℝᵈ`.

## Main results

* `CalvezLam.Internal.contDiff_paramMomentum`
* `CalvezLam.Internal.hasFDerivAt_paramDual`
* `CalvezLam.Internal.contDiff_paramDual`
-/

@[expose] public section

namespace CalvezLam.Internal

open ContinuousLinearMap InnerProductSpace Dynamics
open scoped RealInnerProductSpace

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The maximiser `p` of `⟪p, v⟫ − G (a, p)`, as a function of `(a, v)`. -/
noncomputable def paramMomentum (G : P × E → ℝ) (z : P × E) : E :=
  legendreInv (fun p ↦ G (z.1, p)) z.2

/-- The fibrewise Legendre transform `(a, v) ↦ sup_p (⟪p, v⟫ − G (a, p))`. -/
noncomputable def paramDual (G : P × E → ℝ) (z : P × E) : ℝ :=
  fenchelDual (fun p ↦ G (z.1, p)) z.2

omit [FiniteDimensional ℝ E] in
/-- The derivative of a fibre is the restriction of the full derivative. -/
theorem fderiv_fiber {G : P × E → ℝ} (hG : ContDiff ℝ 2 G) (a : P) (p : E) :
    fderiv ℝ (fun q ↦ G (a, q)) p = (fderiv ℝ G (a, p)).comp (inr ℝ P E) :=
  ((hG.differentiable (by norm_num) (a, p)).hasFDerivAt.comp p
    (hasFDerivAt_prodMk_right a p)).fderiv

/-- The fibre gradient `(a, p) ↦ ∇ₚG(a, p)` is of class `C¹`. -/
theorem contDiff_fiberGradient {G : P × E → ℝ} (hG : ContDiff ℝ 2 G) :
    ContDiff ℝ 1 (fun w : P × E ↦ gradient (fun q ↦ G (w.1, q)) w.2) := by
  have heq : (fun w : P × E ↦ gradient (fun q ↦ G (w.1, q)) w.2) =
      fun w ↦ (toDual ℝ E).symm ((fderiv ℝ G w).comp (inr ℝ P E)) := by
    funext ⟨a, p⟩
    change (toDual ℝ E).symm (fderiv ℝ (fun q ↦ G (a, q)) p) = _
    rw [fderiv_fiber hG]
  rw [heq]
  have h1 : ContDiff ℝ 1 (fun w : P × E ↦ (fderiv ℝ G w).comp (inr ℝ P E)) :=
    (hG.fderiv_right (m := 1) (by norm_num)).clm_comp contDiff_const
  exact (toDual ℝ E).symm.contDiff.comp h1

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The value of the fibrewise Legendre transform at its maximiser. -/
theorem paramDual_eq {G : P × E → ℝ}
    (hfib : ∀ a : P,
      IsLocallyUniformlyConvex (fun p ↦ G (a, p)) ∧ IsSuperlinear (fun p ↦ G (a, p)))
    (z : P × E) :
    paramDual G z = ⟪paramMomentum G z, z.2⟫_ℝ - G (z.1, paramMomentum G z) :=
  fenchelDual_eq_inner_sub (hfib z.1).1 (hfib z.1).2 z.2

variable [CompleteSpace P]

/-- The maximiser `(a, v) ↦ (∇ₚG(a, ·))⁻¹(v)` is of class `C¹` (inverse function theorem for
`(a, p) ↦ (a, ∇ₚG(a, p))`). -/
theorem contDiff_paramMomentum {G : P × E → ℝ} (hG : ContDiff ℝ 2 G)
    (hfib : ∀ a : P,
      IsLocallyUniformlyConvex (fun p ↦ G (a, p)) ∧ IsSuperlinear (fun p ↦ G (a, p))) :
    ContDiff ℝ 1 (paramMomentum G) := by
  let u : P × E → E := fun w ↦ gradient (fun q ↦ G (w.1, q)) w.2
  let Φ : P × E → P × E := fun w ↦ (w.1, u w)
  let Ψ : P × E → P × E := fun z ↦ (z.1, paramMomentum G z)
  have hu_cd : ContDiff ℝ 1 u := contDiff_fiberGradient hG
  have hΦ_cd : ContDiff ℝ 1 Φ := contDiff_fst.prodMk hu_cd
  have hΨΦ : ∀ w, Ψ (Φ w) = w := fun ⟨a, p⟩ ↦
    Prod.ext rfl (legendreInv_gradient (hfib a).1 p)
  have hΦΨ : ∀ z, Φ (Ψ z) = z := fun ⟨a, v⟩ ↦
    Prod.ext rfl (gradient_legendreInv (hfib a).1 (hfib a).2 v)
  have hΨ_cd : ContDiff ℝ 1 Ψ := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨a, v⟩
    let p : E := paramMomentum G (a, v)
    have hu_diff : DifferentiableAt ℝ u (a, p) := hu_cd.differentiable one_ne_zero (a, p)
    let D : P × E →L[ℝ] E := fderiv ℝ u (a, p)
    let B : E ≃L[ℝ] E := fderivGradientEquiv (hfib a).1 p
    let e : (P × E) ≃L[ℝ] (P × E) :=
      (ContinuousLinearEquiv.refl ℝ P).skewProd B (D.comp (inl ℝ P E))
    have hB : ∀ δ : E, B δ = D (0, δ) := by
      intro δ
      have h : fderiv ℝ (gradient fun q ↦ G (a, q)) p = D.comp (inr ℝ P E) :=
        (hu_diff.hasFDerivAt.comp p (hasFDerivAt_prodMk_right a p)).fderiv
      change fderiv ℝ (gradient fun q ↦ G (a, q)) p δ = _
      rw [h]; rfl
    have hΦ_fd : HasFDerivAt Φ (e : (P × E) →L[ℝ] (P × E)) (a, p) :=
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := (a, p))).prodMk hu_diff.hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun δ ↦ Prod.ext rfl <| by
          have hδ : D δ = D (0, δ.2) + D (δ.1, 0) := by
            rw [← map_add]; simp
          change D δ = B δ.2 + D (δ.1, 0)
          rw [hB, hδ])
    have hΦ_strict := hΦ_cd.contDiffAt.hasStrictFDerivAt hΦ_fd one_ne_zero
    have heq := hΦ_strict.localInverse_unique (Filter.Eventually.of_forall hΨΦ)
    rw [← hΦΨ (a, v)]
    exact (hΦ_cd.contDiffAt.to_localInverse hΦ_fd one_ne_zero).congr_of_eventuallyEq heq
  exact contDiff_snd.comp hΨ_cd

/-- The fibrewise Legendre transform is of class `C¹` jointly in the parameter and `v`. -/
theorem contDiff_one_paramDual {G : P × E → ℝ} (hG : ContDiff ℝ 2 G)
    (hfib : ∀ a : P,
      IsLocallyUniformlyConvex (fun p ↦ G (a, p)) ∧ IsSuperlinear (fun p ↦ G (a, p))) :
    ContDiff ℝ 1 (paramDual G) := by
  rw [funext (paramDual_eq hfib)]
  exact ((contDiff_paramMomentum hG hfib).inner ℝ contDiff_snd).sub
    ((hG.of_le one_le_two).comp (contDiff_fst.prodMk (contDiff_paramMomentum hG hfib)))

/-- **Envelope identity.** At `z = (a, v)` with maximiser `p₀`, the derivative of the fibrewise
Legendre transform is the derivative of `(b, w) ↦ ⟪p₀, w⟫ − G (b, p₀)`. -/
theorem hasFDerivAt_paramDual {G : P × E → ℝ} (hG : ContDiff ℝ 2 G)
    (hfib : ∀ a : P,
      IsLocallyUniformlyConvex (fun p ↦ G (a, p)) ∧ IsSuperlinear (fun p ↦ G (a, p)))
    (z : P × E) :
    HasFDerivAt (paramDual G)
      ((toDual ℝ E (paramMomentum G z) : E →L[ℝ] ℝ).comp (snd ℝ P E) -
        (fderiv ℝ G (z.1, paramMomentum G z)).comp ((fst ℝ P E).prod 0)) z := by
  set p₀ := paramMomentum G z with hp₀
  let ψ : P × E → ℝ := fun w ↦ ⟪p₀, w.2⟫_ℝ - G (w.1, p₀)
  have hψ : HasFDerivAt ψ ((toDual ℝ E p₀ : E →L[ℝ] ℝ).comp (snd ℝ P E) -
      (fderiv ℝ G (z.1, p₀)).comp ((fst ℝ P E).prod 0)) z := by
    have h1 : HasFDerivAt (fun w : P × E ↦ ⟪p₀, w.2⟫_ℝ)
        ((toDual ℝ E p₀ : E →L[ℝ] ℝ).comp (snd ℝ P E)) z :=
      ((toDual ℝ E p₀ : E →L[ℝ] ℝ).hasFDerivAt).comp z hasFDerivAt_snd
    have h2 : HasFDerivAt (fun w : P × E ↦ G (w.1, p₀))
        ((fderiv ℝ G (z.1, p₀)).comp ((fst ℝ P E).prod 0)) z :=
      (hG.differentiable (by norm_num) (z.1, p₀)).hasFDerivAt.comp z
        (hasFDerivAt_fst.prodMk (hasFDerivAt_const p₀ z))
    exact h1.sub h2
  have hL : DifferentiableAt ℝ (paramDual G) z :=
    (contDiff_one_paramDual hG hfib).differentiable one_ne_zero z
  have hmin : IsLocalMin (fun w ↦ paramDual G w - ψ w) z :=
    Filter.Eventually.of_forall fun w ↦ by
      have h0 : paramDual G z - ψ z = 0 := by
        simp only [ψ, paramDual_eq hfib z, ← hp₀, sub_self]
      have hw := inner_le_add_fenchelDual (hfib w.1).1 (hfib w.1).2 p₀ w.2
      change paramDual G z - ψ z ≤ paramDual G w - ψ w
      rw [h0]
      simp only [ψ, paramDual]
      linarith
  have hd := hmin.fderiv_eq_zero
  rw [(hL.hasFDerivAt.fun_sub hψ).fderiv, sub_eq_zero] at hd
  rw [← hd]
  exact hL.hasFDerivAt

/-- **`C²` regularity of the fibrewise Legendre transform**, jointly in the parameter and `v`. -/
theorem contDiff_paramDual {G : P × E → ℝ} (hG : ContDiff ℝ 2 G)
    (hfib : ∀ a : P,
      IsLocallyUniformlyConvex (fun p ↦ G (a, p)) ∧ IsSuperlinear (fun p ↦ G (a, p))) :
    ContDiff ℝ 2 (paramDual G) := by
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_fderiv]
  refine ⟨fun z ↦ (hasFDerivAt_paramDual hG hfib z).differentiableAt, fun h ↦ by simp at h, ?_⟩
  have hm := contDiff_paramMomentum hG hfib
  have hfd : fderiv ℝ (paramDual G) = fun z ↦
      (toDual ℝ E (paramMomentum G z) : E →L[ℝ] ℝ).comp (snd ℝ P E) -
        (fderiv ℝ G (z.1, paramMomentum G z)).comp ((fst ℝ P E).prod 0) :=
    funext fun z ↦ (hasFDerivAt_paramDual hG hfib z).fderiv
  rw [hfd]
  have h1 : ContDiff ℝ 1 (fun z : P × E ↦ (toDual ℝ E (paramMomentum G z) : E →L[ℝ] ℝ)) :=
    (toDual ℝ E).contDiff.comp hm
  have h2 : ContDiff ℝ 1 (fun z : P × E ↦ fderiv ℝ G (z.1, paramMomentum G z)) :=
    (hG.fderiv_right (m := 1) (by norm_num)).comp (contDiff_fst.prodMk hm)
  exact (h1.clm_comp contDiff_const).sub (h2.clm_comp contDiff_const)

end CalvezLam.Internal
