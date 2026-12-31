/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem228Core
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth approximation and the derivatives of `exp Θ` (internal)

Tools for Lam–Lou, Lemma 2.2.8 (lower half):

* `exists_smooth_approx`: a function continuous on a compact `K ⊆ ℝᴺ × ℝ` is uniformly
  approximated on `K` by smooth functions on `ℝᴺ × ℝ` (Stone–Weierstrass for the subalgebra of
  restrictions of smooth functions, which separates points through continuous linear
  functionals);
* `tder_exp`, `xder_exp`, `xxder_exp`, `fderiv_exp_apply`: the classical derivatives of
  `V = exp Θ` for smooth `Θ`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Reg

open Set Filter Topology
open scoped ContDiff

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- The subalgebra of `C(K, ℝ)` of restrictions of smooth functions on `ℝᴺ × ℝ`. -/
@[expose] def smoothRestr (K : Set (E × ℝ)) : Subalgebra ℝ C(K, ℝ) where
  carrier := {F | ∃ G : E × ℝ → ℝ, ContDiff ℝ ∞ G ∧ ∀ x : K, F x = G x}
  mul_mem' := by
    rintro F₁ F₂ ⟨G₁, h₁, e₁⟩ ⟨G₂, h₂, e₂⟩
    exact ⟨fun x => G₁ x * G₂ x, h₁.mul h₂, fun x => by simp [e₁ x, e₂ x]⟩
  add_mem' := by
    rintro F₁ F₂ ⟨G₁, h₁, e₁⟩ ⟨G₂, h₂, e₂⟩
    exact ⟨fun x => G₁ x + G₂ x, h₁.add h₂, fun x => by simp [e₁ x, e₂ x]⟩
  algebraMap_mem' := fun r => ⟨fun _ => r, contDiff_const, fun x => by simp⟩

/-- **Smooth approximation on a compact set.** -/
theorem exists_smooth_approx {K : Set (E × ℝ)} (hK : IsCompact K) {f : E × ℝ → ℝ}
    (hf : ContinuousOn f K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : E × ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ X ∈ K, |f X - g X| < δ := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hsep : (smoothRestr K).SeparatesPoints := by
    intro x y hxy
    have hne : (x : E × ℝ) ≠ y := fun h => hxy (Subtype.ext h)
    obtain ⟨L, hL⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) hne
    refine ⟨fun z => L z, ⟨⟨fun z : K => L z, L.continuous.comp continuous_subtype_val⟩,
      ⟨L, L.contDiff, fun z => rfl⟩, rfl⟩, ?_⟩
    exact hL
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (smoothRestr K) hsep (fun x : K => f x) hf.domRestrict δ hδ
  obtain ⟨G, hG, e⟩ := g.2
  refine ⟨G, hG, fun X hX => ?_⟩
  have h1 := hg ⟨X, hX⟩
  rw [Real.norm_eq_abs, abs_sub_comm] at h1
  rwa [← e ⟨X, hX⟩]

/-- The derivative of `exp Θ`. -/
theorem fderiv_exp_apply {Θ : E × ℝ → ℝ} (hΘ : ContDiff ℝ ∞ Θ) (X v : E × ℝ) :
    fderiv ℝ (fun Y => Real.exp (Θ Y)) X v = Real.exp (Θ X) * fderiv ℝ Θ X v := by
  have h := ((hΘ.differentiable (by simp)) X).hasFDerivAt.exp
  rw [h.fderiv]
  rfl

theorem tder_exp {Θ : E × ℝ → ℝ} (hΘ : ContDiff ℝ ∞ Θ) (X : E × ℝ) :
    tder (fun Y => Real.exp (Θ Y)) X = Real.exp (Θ X) * tder Θ X :=
  fderiv_exp_apply hΘ X _

theorem xder_exp {Θ : E × ℝ → ℝ} (hΘ : ContDiff ℝ ∞ Θ) (i : Fin N) :
    xder (fun Y => Real.exp (Θ Y)) i = fun X => Real.exp (Θ X) * xder Θ i X :=
  funext fun X => fderiv_exp_apply hΘ X _

theorem xxder_exp {Θ : E × ℝ → ℝ} (hΘ : ContDiff ℝ ∞ Θ) (i l : Fin N) (X : E × ℝ) :
    xxder (fun Y => Real.exp (Θ Y)) i l X =
      Real.exp (Θ X) * (xxder Θ i l X + xder Θ l X * xder Θ i X) := by
  have he : ContDiff ℝ ∞ (fun Y => Real.exp (Θ Y)) := Real.contDiff_exp.comp hΘ
  have h1 : HasFDerivAt (fun Y => Real.exp (Θ Y) * xder Θ i Y) _ X :=
    ((he.differentiable (by simp)) X).hasFDerivAt.mul
      (((contDiff_xder hΘ i).differentiable (by simp)) X).hasFDerivAt
  simp only [xxder, xder_exp hΘ i]
  rw [h1.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [fderiv_exp_apply hΘ X]
  simp only [xder]
  ring

end ReactionDiffusionLib.LamLou.Internal.Ch02Reg

end
