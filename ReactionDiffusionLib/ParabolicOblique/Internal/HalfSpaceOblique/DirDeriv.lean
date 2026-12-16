/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.WeakEq

/-!
# Equal first-order combinations have equal derivatives

Our own lemma (Step 2 of the oblique model, last step). If `u, w ∈ W^{1,2}_p(Ω)`, `Ω` open,
`p ≥ 1`, and `c^j D_j u = e^j D_j w` a.e. in `Ω`, then `c^j D_i D_j u = e^j D_i D_j w` a.e. in
`Ω` for every `i` (`ae_eq_dir_uxx`), by uniqueness of weak derivatives.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal ContDiff

variable {n : ℕ}

theorem integral_sum_mul_test {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set (ℝ × (Fin n → ℝ))}
    (c : Fin n → ℂ) {F : Fin n → ℝ × (Fin n → ℝ) → ℂ}
    (hF : ∀ j, MemLp (F j) p (volume.restrict Ω)) {ψ : ℝ × (Fin n → ℝ) → ℝ}
    (hψ : Continuous ψ) (hψs : HasCompactSupport ψ) :
    ∫ z in Ω, (∑ j, c j * F j z) * (ψ z : ℂ) = ∑ j, c j * ∫ z in Ω, F j z * (ψ z : ℂ) := by
  have hi := fun j => integrable_mul_test hp (hF j) hψ hψs
  have e : ∀ z, (∑ j, c j * F j z) * (ψ z : ℂ) = ∑ j, c j * (F j z * (ψ z : ℂ)) :=
    fun z => by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun j _ => (hi j).const_mul (c j)]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

/-- **Equal first-order combinations have equal derivatives.** -/
theorem ae_eq_dir_uxx {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set (ℝ × (Fin n → ℝ))} (hΩ : IsOpen Ω)
    {u ut w wt : ℝ × (Fin n → ℝ) → ℂ} {ux wx : Fin n → ℝ × (Fin n → ℝ) → ℂ}
    {uxx wxx : Fin n → Fin n → ℝ × (Fin n → ℝ) → ℂ}
    (hu : IsW12pSobolev p Ω u ut ux uxx) (hw : IsW12pSobolev p Ω w wt wx wxx)
    (c e : Fin n → ℂ)
    (h : (fun z => ∑ j, c j * ux j z) =ᵐ[volume.restrict Ω] fun z => ∑ j, e j * wx j z)
    (i : Fin n) :
    (fun z => ∑ j, c j * uxx j i z) =ᵐ[volume.restrict Ω] fun z => ∑ j, e j * wxx j i z := by
  refine ae_eq_restrict_of_integral_mul_eq volume hΩ hp
    (memLp_finsetSum _ fun j _ => (hu.2.2.2.1 j i).const_mul _)
    (memLp_finsetSum _ fun j _ => (hw.2.2.2.1 j i).const_mul _) fun φ hφ hφs hφΩ => ?_
  have h1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  set ψ : ℝ × (Fin n → ℝ) → ℝ := fun z =>
    fderiv ℝ φ z ((0 : ℝ), (Pi.single i 1 : Fin n → ℝ))
  have hψ : IsTestR ψ := IsTestR.fderiv_apply ⟨hφ, hφs⟩ _
  have key : ∀ {v vt : ℝ × (Fin n → ℝ) → ℂ} {vx : Fin n → ℝ × (Fin n → ℝ) → ℂ}
      {vxx : Fin n → Fin n → ℝ × (Fin n → ℝ) → ℂ}, IsW12pSobolev p Ω v vt vx vxx →
      ∀ c : Fin n → ℂ, ∫ z in Ω, (∑ j, c j * vxx j i z) * (φ z : ℂ) =
        -∫ z in Ω, (∑ j, c j * vx j z) * (ψ z : ℂ) := fun {v vt vx vxx} hv c => by
    rw [integral_sum_mul_test hp c (fun j => hv.2.2.2.1 j i) hφ.continuous hφs,
      integral_sum_mul_test hp c (fun j => hv.2.2.1 j) hψ.continuous hψ.2, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hv.integral_uxx_mul hp hΩ j i h1 hφs hφΩ, mul_neg]
  rw [key hu c, key hw e]
  congr 1
  refine integral_congr_ae (h.mono fun z hz => ?_)
  simp only at hz
  simp only [hz]

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
