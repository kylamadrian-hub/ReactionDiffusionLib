/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import PaperLib.Analysis.EllipticPDE.NonDivergence
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv

/-!
# Transport through a linear isometry

Let `l : E ≃ₗᵢ[ℝ] E'` be a linear isometry equivalence and `f : E' → F`. This file records how
derivatives, Hölder bounds and an oblique boundary condition transform under `f ↦ f ∘ l`:

* `fderiv_comp`, `iteratedFDeriv_comp`: `D(f ∘ l)(x) = Df(l x) ∘ l` and
  `Dⁱ(f ∘ l)(x) = Dⁱf(l x) ∘ (l, …, l)`, with equal norms (`norm_fderiv_comp`,
  `norm_iteratedFDeriv_comp`); no differentiability of `f` is needed;
* `holderOnWith_comp`, `holderOnWith_fderiv_comp`, `holderOnWith_iteratedFDeriv_comp`:
  Hölder bounds of `f`, `Df`, `Dⁱf` on `t` give the same bounds, with the same constants, for
  `f ∘ l`, `D(f ∘ l)`, `Dⁱ(f ∘ l)` on any `s` with `l '' s ⊆ t`;
* `contDiffOn_comp_iff`: `f ∘ l` is `Cⁿ` on `l ⁻¹' s` iff `f` is `Cⁿ` on `s`;
* `oblique_comp`, `oblique_fderiv_comp`: the boundary condition `Du(x) β(x) + γ(x) u(x) = φ(x)`
  on `T` becomes `Dv(y) β̃(y) + γ(l y) v(y) = φ(l y)` on `l ⁻¹' T`, with `v = u ∘ l`,
  `Dv(y) = Du(l y) ∘ l` and `β̃(y) = l⁻¹ β(l y)`;
* `nonDivergenceOp_comp_piLpCongrLeft`: for the coordinate permutation `P` of `ℝⁿ` induced by
  `σ`, `ℒ_{a,b,c}(u ∘ P)(x) = ℒ_{ã,b̃,c̃} u (P x)` with `ã(y)ᵢⱼ = a(P⁻¹ y)_{σ⁻¹ i, σ⁻¹ j}`
  (that is, `ã(P x) = M a(x) Mᵀ` for the permutation matrix `M` of `P`), `b̃(y) = P b(P⁻¹ y)` and
  `c̃(y) = c(P⁻¹ y)`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem.CoordinateSwap

open Set
open scoped NNReal

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Derivatives -/

/-- `D(f ∘ l)(x) = Df(l x) ∘ l`. -/
theorem fderiv_comp (l : E ≃ₗᵢ[ℝ] E') (f : E' → F) (x : E) :
    fderiv ℝ (f ∘ l) x = (fderiv ℝ f (l x)).comp (l : E →L[ℝ] E') :=
  l.toContinuousLinearEquiv.comp_right_fderiv

theorem norm_fderiv_comp (l : E ≃ₗᵢ[ℝ] E') (f : E' → F) (x : E) :
    ‖fderiv ℝ (f ∘ l) x‖ = ‖fderiv ℝ f (l x)‖ := by
  rw [fderiv_comp, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

/-- `Dⁱ(f ∘ l)(x) = Dⁱf(l x) ∘ (l, …, l)`. -/
theorem iteratedFDeriv_comp (l : E ≃ₗᵢ[ℝ] E') (f : E' → F) (x : E) (i : ℕ) :
    iteratedFDeriv ℝ i (f ∘ l) x =
      (iteratedFDeriv ℝ i f (l x)).compContinuousLinearMap fun _ ↦ (l : E →L[ℝ] E') :=
  l.toContinuousLinearEquiv.iteratedFDeriv_comp_right f x i

theorem norm_iteratedFDeriv_comp (l : E ≃ₗᵢ[ℝ] E') (f : E' → F) (x : E) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (f ∘ l) x‖ = ‖iteratedFDeriv ℝ i f (l x)‖ :=
  l.norm_iteratedFDeriv_comp_right f x i

/-- `D²(f ∘ l)(x)(v, w) = D²f(l x)(l v, l w)`. -/
theorem fderiv_fderiv_comp_apply (l : E ≃ₗᵢ[ℝ] E') (f : E' → F) (x v w : E) :
    fderiv ℝ (fderiv ℝ (f ∘ l)) x v w = fderiv ℝ (fderiv ℝ f) (l x) (l v) (l w) :=
  l.toContinuousLinearEquiv.fderiv_fderiv_comp_right_apply_apply f x v w

theorem contDiffOn_comp_iff (l : E ≃ₗᵢ[ℝ] E') {f : E' → F} {s : Set E'} {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (f ∘ l) (l ⁻¹' s) ↔ ContDiffOn ℝ n f s :=
  l.toContinuousLinearEquiv.contDiffOn_comp_iff

/-! ### Hölder bounds -/

variable {s : Set E} {t : Set E'} {C r : ℝ≥0}

theorem holderOnWith_comp (l : E ≃ₗᵢ[ℝ] E') {X : Type*} [PseudoEMetricSpace X] {g : E' → X}
    (hst : MapsTo l s t) (h : HolderOnWith C r g t) : HolderOnWith C r (g ∘ l) s :=
  fun x hx y hy ↦ by simpa only [Function.comp_apply, l.edist_map] using h _ (hst hx) _ (hst hy)

theorem holderOnWith_fderiv_comp (l : E ≃ₗᵢ[ℝ] E') {f : E' → F} (hst : MapsTo l s t)
    (h : HolderOnWith C r (fderiv ℝ f) t) : HolderOnWith C r (fderiv ℝ (f ∘ l)) s := by
  intro x hx y hy
  rw [fderiv_comp, fderiv_comp, edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
    ← ContinuousLinearMap.sub_comp, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv,
    ← dist_eq_norm, ← dist_eq_norm, ← l.dist_map x y, ← edist_dist, ← edist_dist]
  exact h _ (hst hx) _ (hst hy)

theorem holderOnWith_iteratedFDeriv_comp (l : E ≃ₗᵢ[ℝ] E') {f : E' → F} {i : ℕ}
    (hst : MapsTo l s t) (h : HolderOnWith C r (iteratedFDeriv ℝ i f) t) :
    HolderOnWith C r (iteratedFDeriv ℝ i (f ∘ l)) s := by
  intro x hx y hy
  set L := ContinuousMultilinearMap.compContinuousLinearMapL (F := F)
    fun _ : Fin i ↦ (l : E →L[ℝ] E')
  have hL : ∀ g, L g = g.compContinuousLinearMap fun _ ↦ (l : E →L[ℝ] E') := fun _ ↦ rfl
  rw [iteratedFDeriv_comp, iteratedFDeriv_comp, edist_dist, edist_dist, dist_eq_norm,
    dist_eq_norm, ← hL, ← hL, ← map_sub, hL,
    ContinuousMultilinearMap.norm_compContinuous_linearIsometryEquiv _ fun _ ↦ l,
    ← dist_eq_norm, ← dist_eq_norm, ← l.dist_map x y, ← edist_dist, ← edist_dist]
  exact h _ (hst hx) _ (hst hy)

/-! ### Oblique boundary condition -/

/-- The oblique condition `Du(x) β(x) + γ(x) u(x) = φ(x)` on `T` transfers to `v = u ∘ l` on
`l ⁻¹' T`, with derivative field `Du(l y) ∘ l` and direction `l⁻¹ β(l y)`. -/
theorem oblique_comp (l : E ≃ₗᵢ[ℝ] E') {u γ φ : E' → ℝ} {Du : E' → E' →L[ℝ] ℝ}
    {β : E' → E'} {T : Set E'} (h : ∀ x ∈ T, Du x (β x) + γ x * u x = φ x) :
    ∀ y ∈ l ⁻¹' T, (Du (l y)).comp (l : E →L[ℝ] E') (l.symm (β (l y))) +
      γ (l y) * (u ∘ l) y = φ (l y) := fun y hy ↦ by
  simpa using h (l y) hy

/-- The oblique condition with the Fréchet derivative: `Du(x) β(x) + γ(x) u(x) = φ(x)` on `T`
gives `D(u ∘ l)(y) (l⁻¹ β(l y)) + γ(l y) (u ∘ l)(y) = φ(l y)` on `l ⁻¹' T`. -/
theorem oblique_fderiv_comp (l : E ≃ₗᵢ[ℝ] E') {u γ φ : E' → ℝ} {β : E' → E'} {T : Set E'}
    (h : ∀ x ∈ T, fderiv ℝ u x (β x) + γ x * u x = φ x) :
    ∀ y ∈ l ⁻¹' T, fderiv ℝ (u ∘ l) y (l.symm (β (l y))) + γ (l y) * (u ∘ l) y = φ (l y) := by
  intro y hy
  rw [fderiv_comp]
  exact oblique_comp l h y hy

/-! ### Non-divergence operators under a coordinate permutation -/

open TauCeti.PDE in
/-- **Non-divergence operator under a coordinate permutation.** For `P = piLpCongrLeft σ`
(`(P v)ᵢ = v_{σ⁻¹ i}`), `ℒ_{a,b,c}(u ∘ P)(x) = ℒ_{ã,b̃,c̃} u (P x)` with
`ã(y) = a(P⁻¹ y)` reindexed by `σ⁻¹` in both indices, `b̃(y) = P b(P⁻¹ y)`, `c̃(y) = c(P⁻¹ y)`. -/
theorem nonDivergenceOp_comp_piLpCongrLeft {n : ℕ} (σ : Equiv.Perm (Fin n))
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    nonDivergenceOp a b c (u ∘ LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ) x =
      nonDivergenceOp
        (fun y ↦ (a ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).symm y)).submatrix σ.symm σ.symm)
        (fun y ↦ LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ
          (b ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).symm y)))
        (fun y ↦ c ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).symm y)) u
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ x) := by
  set P := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ
  simp only [nonDivergenceOp_apply, LinearIsometryEquiv.symm_apply_apply, fderiv_comp,
    fderiv_fderiv_comp_apply, Function.comp_apply, ContinuousLinearMap.comp_apply]
  congr 2
  exact Fintype.sum_equiv σ _ _ fun i ↦ Fintype.sum_equiv σ _ _ fun j ↦ by simp [P]

end ReactionDiffusionLib.ObliqueProblem.CoordinateSwap
