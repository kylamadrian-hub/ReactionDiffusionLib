/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Refl.SpaceChangeJ
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.IsW21pSobolev
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The classical gradient as the weak spatial derivative (internal)

In Lam–Lou, Corollary 1.2.8, the Neumann condition is classical: `u ∈ C^{1,0}(Ω̄_T)` with a
gradient `Du` continuous on `Ω̄ × [0, T]`. On `Ω × (0, T)` this classical gradient is a weak
derivative of `u`, so the weak derivatives `D_i u` of the strong solution may be replaced by the
continuous representatives `Du(·)(e_i)` (`isW21Weak_classical`), which is what the reflection
across the boundary needs.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Refl.isW21Weak_classical`
* `ReactionDiffusionLib.LamLou.Internal.Ch01Refl.IsW21Weak.congr_on`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Definition 1.1.1(2), Corollary 1.2.8.
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Refl

open MeasureTheory Set Filter TopologicalSpace TauCeti
open ReactionDiffusionLib.ParabolicEmbedding ReactionDiffusionLib.ParabolicEmbedding.Bounded
open scoped ENNReal NNReal Topology ContDiff

variable {n : ℕ}

local notation "𝕏" => EuclideanSpace ℝ (Fin n) × ℝ
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- Pointwise agreement on `O` transfers `IsW21Weak`. -/
theorem IsW21Weak.congr_on {O : Opens 𝕏} {u ut u' ut' : 𝕏 → ℂ} {ux ux' : Fin n → 𝕏 → ℂ}
    {uxx uxx' : Fin n → Fin n → 𝕏 → ℂ} (h : IsW21Weak O u ut ux uxx)
    (hu : ∀ z ∈ (O : Set 𝕏), u z = u' z) (hut : ∀ z ∈ (O : Set 𝕏), ut z = ut' z)
    (hux : ∀ i, ∀ z ∈ (O : Set 𝕏), ux i z = ux' i z)
    (huxx : ∀ i j, ∀ z ∈ (O : Set 𝕏), uxx i j z = uxx' i j z) : IsW21Weak O u' ut' ux' uxx' := by
  have hae : ∀ {a b : 𝕏 → ℂ}, (∀ z ∈ (O : Set 𝕏), a z = b z) →
      a =ᵐ[volume.restrict (O : Set 𝕏)] b := fun hab =>
    (ae_restrict_mem O.isOpen.measurableSet).mono fun z hz => hab z hz
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨fun i => ((h1 i).congr_ae (hae hu)).congr_ae_deriv (hae (hux i)),
    fun i j => ((h2 i j).congr_ae (hae (hux i))).congr_ae_deriv (hae (huxx i j)),
    (h3.congr_ae (hae hu)).congr_ae_deriv (hae hut)⟩

/-- **The classical gradient is the weak gradient.** -/
theorem isW21Weak_classical {q : ℝ} {Ω : Set 𝔼} (hΩ : IsOpen Ω) {T : ℝ}
    {u ut : 𝕏 → ℝ} {ux : Fin n → 𝕏 → ℝ} {uxx : Fin n → Fin n → 𝕏 → ℝ}
    (hW : IsW21pSobolev q (Ω ×ˢ Ioc 0 T) (fun X => (u X : ℂ)) (fun X => (ut X : ℂ))
      (fun i X => (ux i X : ℂ)) (fun i j X => (uxx i j X : ℂ)))
    (huc : ContinuousOn u (closure Ω ×ˢ Icc 0 T)) {Du : 𝕏 → 𝔼 →L[ℝ] ℝ}
    (hDc : ContinuousOn Du (closure Ω ×ˢ Icc 0 T))
    (hDu : ∀ X ∈ Ω ×ˢ Icc 0 T, HasFDerivAt (fun y => u (y, X.2)) (Du X) X.1) :
    IsW21Weak ⟨Ω ×ˢ Ioo 0 T, hΩ.prod isOpen_Ioo⟩ (fun X => (u X : ℂ)) (fun X => (ut X : ℂ))
        (fun i X => (Du X (EuclideanSpace.single i 1) : ℂ)) (fun i j X => (uxx i j X : ℂ)) ∧
      ∀ i, (fun X => ux i X) =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 T)]
        fun X => Du X (EuclideanSpace.single i 1) := by
  have hint : interior (Ω ×ˢ Ioc 0 T) = Ω ×ˢ Ioo 0 T := by
    rw [interior_prod_eq, hΩ.interior_eq, interior_Ioc]
  set O : Opens 𝕏 := ⟨Ω ×ˢ Ioo 0 T, hΩ.prod isOpen_Ioo⟩ with hO
  have hOi : (⟨interior (Ω ×ˢ Ioc 0 T), isOpen_interior⟩ : Opens 𝕏) = O := by
    ext1; exact hint
  obtain ⟨-, -, -, -, h5, h6, h7⟩ := hW
  rw [hOi] at h5 h6 h7
  have hOsub : (O : Set 𝕏) ⊆ closure Ω ×ˢ Icc 0 T :=
    prod_mono subset_closure Ioo_subset_Icc_self
  have hli : ∀ {g : 𝕏 → ℝ}, ContinuousOn g (closure Ω ×ˢ Icc 0 T) →
      LocallyIntegrableOn (fun X => (g X : ℂ)) O volume := fun hg =>
    ((Complex.continuous_ofReal.comp_continuousOn hg).mono hOsub).locallyIntegrableOn
      O.isOpen.measurableSet
  have hcl : ∀ i, HasWeakLineDerivOn volume O (fun X => (u X : ℂ))
      (fun X => (Du X (EuclideanSpace.single i 1) : ℂ)) (EuclideanSpace.single i 1, 0) := by
    intro i
    refine hasWeakLineDerivOn_of_hasLineDerivAt (hli huc)
      (hli (hDc.clm_apply continuousOn_const)) ?_
    · intro X hX
      have h1 := hDu X ⟨hX.1, Ioo_subset_Icc_self hX.2⟩
      have h2 : HasDerivAt (fun s : ℝ => X.1 + s • EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single i (1 : ℝ))).const_add X.1
      have h3 := h1.comp_hasDerivAt_of_eq (x := (0 : ℝ)) h2 (by simp)
      have h4 := h3.ofReal_comp
      unfold HasLineDerivAt
      convert h4 using 2
      congr 1
      ext <;> simp
  have hae : ∀ i, (fun X => (ux i X : ℂ)) =ᵐ[volume.restrict (O : Set 𝕏)]
      fun X => (Du X (EuclideanSpace.single i 1) : ℂ) := fun i => (h5 i).ae_eq (hcl i)
  refine ⟨⟨hcl, fun i j => (h6 i j).congr_ae (hae i), h7⟩, fun i => ?_⟩
  filter_upwards [hae i] with X hX
  exact_mod_cast hX

end ReactionDiffusionLib.LamLou.Internal.Ch01Refl

end
