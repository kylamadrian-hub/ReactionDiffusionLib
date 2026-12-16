/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.HalfSpaceGeometry
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import ReactionDiffusionLib.ObliqueProblem.Internal.DirichletRemoval.Core
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv

/-!
# Removing the right-hand side near the flat part of a half-ball

Let `0 < α < 1` and `n = m + 1`, with normal coordinate `xₙ = x (Fin.last m)`. For `f` bounded by
`M` and `α`-Hölder with constant `M` on the unit half-ball `B₁⁺ = B₁(0) ∩ {xₙ > 0}`, there is `w`
with `Δ w = f` in `B₁⁺`, `w = 0` on the flat part `B̄₁ ∩ {xₙ = 0}`, `w` continuous on
`B̄₁ ∩ {xₙ ≥ 0}`, `C²` in `B₁⁺`, and `|w|, ‖Dw‖, ‖D²w‖ ≤ C M` on `B₁⁺` with `D²w` `α`-Hölder with
constant `C M` there, where `C` depends only on `n` and `α`.

The derivatives are Fréchet derivatives with operator norms; the Hölder condition is
`HolderOnWith` of `iteratedFDeriv ℝ 2 w` on `B₁⁺`.

The construction is carried out in `ReactionDiffusionLib.ObliqueProblem.DirichletRemoval` with
normal coordinate `x 0`; this file transports it by the isometry exchanging the coordinates `0`
and `Fin.last m`.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.exists_dirichletRemoval`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem

open Set Metric TauCeti.PDE DirichletRemoval
open scoped NNReal ENNReal Laplacian

namespace DirichletRemoval

/-- The linear isometry of `ℝ^{m+1}` exchanging the coordinates `0` and `Fin.last m`. -/
@[expose] def swapLast (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toFun x := WithLp.toLp 2 (fun i ↦ x (Equiv.swap 0 (Fin.last m) i))
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp
  invFun x := WithLp.toLp 2 (fun i ↦ x (Equiv.swap 0 (Fin.last m) i))
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Fintype.sum_equiv (Equiv.swap 0 (Fin.last m)) _ _ fun i ↦ by simp

@[simp]
theorem swapLast_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin (m + 1)) :
    swapLast m x i = x (Equiv.swap 0 (Fin.last m) i) := rfl

@[simp]
theorem swapLast_symm_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin (m + 1)) :
    (swapLast m).symm x i = x (Equiv.swap 0 (Fin.last m) i) := rfl

theorem swapLast_apply_zero (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    swapLast m x 0 = x (Fin.last m) := by simp

theorem swapLast_symm_apply_last (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (swapLast m).symm x (Fin.last m) = x 0 := by simp

/-- Hölder continuity of the second derivative is preserved by composition with a linear
isometry. -/
theorem holderOnWith_iteratedFDeriv_two_comp {m : ℕ}
    (σ : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {s t : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {K α : ℝ≥0} (hst : MapsTo σ s t) (hu : HolderOnWith K α (iteratedFDeriv ℝ 2 u) t) :
    HolderOnWith K α (iteratedFDeriv ℝ 2 (u ∘ σ)) s := by
  set e := σ.symm.toContinuousLinearEquiv
  have hfe : (u ∘ σ) ∘ e = u := by funext z; simp [e]
  have hsub : e ⁻¹' s ⊆ t := fun y hy ↦ by
    have := hst hy
    simpa [e] using this
  have h := ContinuousLinearEquiv.holderOnWith_iteratedFDeriv_of_comp_right e (f := u ∘ σ)
    (s := s) (i := 2) (by rw [hfe]; exact hu.mono hsub)
  refine h.mono_const ?_
  have hn : ‖(e.symm : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))‖₊
      ≤ 1 := by
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    simp [e]
  calc K * _ ^ 2 * _ ^ (α : ℝ) ≤ K * 1 ^ 2 * 1 ^ (α : ℝ) := by gcongr
    _ = K := by simp

end DirichletRemoval

/-- **Removing the right-hand side near the flat part of a half-ball** (normal coordinate
`xₙ = x (Fin.last m)`, `n = m + 1`, `0 < α < 1`). There is `C > 0`, depending only on `n` and
`α`, such that for every `f` with `|f| ≤ M` and `[f]_α ≤ M` on `B₁⁺ = B₁(0) ∩ {xₙ > 0}` there is
`w` with `Δ w = f` in `B₁⁺`, `w` continuous on `B̄₁ ∩ {xₙ ≥ 0}` and `C²` in `B₁⁺`, `w = 0` on
`B̄₁ ∩ {xₙ = 0}`, `|w|, ‖Dw‖, ‖D²w‖ ≤ C M` on `B₁⁺`, and `D²w` `α`-Hölder with constant `C M`
on `B₁⁺` (operator norms). -/
theorem exists_dirichletRemoval {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {M : ℝ}, 0 ≤ M →
      (∀ x ∈ ball 0 1 ∩ {x | 0 < x (Fin.last m)}, |f x| ≤ M) →
      HolderOnWith M.toNNReal α f (ball 0 1 ∩ {x | 0 < x (Fin.last m)}) →
      ∃ w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
        ContinuousOn w (closedBall 0 1 ∩ {x | 0 ≤ x (Fin.last m)}) ∧
        ContDiffOn ℝ 2 w (ball 0 1 ∩ {x | 0 < x (Fin.last m)}) ∧
        (∀ x ∈ ball 0 1 ∩ {x | 0 < x (Fin.last m)}, Δ w x = f x) ∧
        (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, x (Fin.last m) = 0 →
          w x = 0) ∧
        (∀ x ∈ ball 0 1 ∩ {x | 0 < x (Fin.last m)}, |w x| ≤ C * M ∧
          ‖fderiv ℝ w x‖ ≤ C * M ∧ ‖iteratedFDeriv ℝ 2 w x‖ ≤ C * M) ∧
        HolderOnWith (C * M).toNNReal α (iteratedFDeriv ℝ 2 w)
          (ball 0 1 ∩ {x | 0 < x (Fin.last m)}) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_dirichletRemoval_zero hα hα1 m
  refine ⟨C, hC_pos, fun {f M} hM hf_bdd hf_hol ↦ ?_⟩
  set σ := swapLast m
  set Up : Set (EuclideanSpace ℝ (Fin (m + 1))) := ball 0 1 ∩ {x | 0 < x (Fin.last m)}
  have hmapsU : MapsTo σ Up (halfBallZero m) := fun x hx ↦
    mem_halfBallZero.mpr ⟨by simpa [σ] using hx.1, by rw [swapLast_apply_zero]; exact hx.2⟩
  have hmapsU' : MapsTo σ.symm (halfBallZero m) Up := fun y hy ↦
    ⟨by simpa [σ] using (halfBallZero_subset_ball m hy),
      by rw [mem_ofPred_eq, swapLast_symm_apply_last]; exact (mem_halfBallZero.mp hy).2⟩
  obtain ⟨w₀, hw_cont, hw_cd, hw_lap, hw_zero, hw_est, hw_hol⟩ :=
    hC (f := f ∘ σ.symm) hM (fun y hy ↦ hf_bdd _ (hmapsU' hy))
      (fun x hx y hy ↦ by
        simpa only [Function.comp_apply, LinearIsometryEquiv.edist_map] using
          hf_hol _ (hmapsU' hx) _ (hmapsU' hy))
  have hfeq : ∀ x, f (σ.symm (σ x)) = f x := fun x ↦ by simp
  refine ⟨w₀ ∘ σ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine hw_cont.comp σ.continuous.continuousOn fun x hx ↦ ⟨?_, ?_⟩
    · simpa [σ] using hx.1
    · rw [mem_ofPred_eq, swapLast_apply_zero]; exact hx.2
  · exact hw_cd.comp σ.contDiff.contDiffOn hmapsU
  · intro x hx
    rw [TauCeti.laplacian_comp_linearIsometryEquiv_right, Function.comp_apply,
      hw_lap _ (hmapsU hx), Function.comp_apply, hfeq]
  · intro x hx hx0
    exact hw_zero _ (by simpa [σ] using hx) (by rw [swapLast_apply_zero]; exact hx0)
  · intro x hx
    obtain ⟨h0, h1, h2⟩ := hw_est _ (hmapsU hx)
    refine ⟨h0, ?_, ?_⟩
    · rw [← norm_iteratedFDeriv_one, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right,
        norm_iteratedFDeriv_one]
      exact h1
    · rw [LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
      exact h2
  · exact holderOnWith_iteratedFDeriv_two_comp σ hmapsU hw_hol

end ReactionDiffusionLib.ObliqueProblem
