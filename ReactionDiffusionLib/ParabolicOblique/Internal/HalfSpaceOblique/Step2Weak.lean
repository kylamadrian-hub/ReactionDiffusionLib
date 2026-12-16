/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.DirDeriv

/-!
# Step 2 of the oblique model: weak identities for first-order combinations

Our own lemmas.
* `integral_dir_mul_adjOp`: for `w ∈ W^{1,2}_p(ℝ × ℝ^n)` with `Lw = f` a.e. in a measurable set
  `Q` and a test function `ψ` supported in `Q`,
  `∫ (c^i D_i w) L*ψ = −c^i ∫ f D_i ψ`.
* `ae_eq_dir_uxx₃`: if `c^j D_j u = e^j D_j w + m^j D_j w′` a.e. in an open `Ω`, then the same
  holds for `D_i` of these combinations, for every `i`.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal ContDiff

variable {n : ℕ}

/-- **Weak identity for a first-order combination.** -/
theorem integral_dir_mul_adjOp {p : ℝ≥0∞} (hp : 1 ≤ p) {w wt : ℝ × (Fin n → ℝ) → ℂ}
    {wx : Fin n → ℝ × (Fin n → ℝ) → ℂ} {wxx : Fin n → Fin n → ℝ × (Fin n → ℝ) → ℂ}
    (hw : IsW12pSobolev p univ w wt wx wxx) (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    {Q : Set (ℝ × (Fin n → ℝ))} (hQm : MeasurableSet Q) {f : ℝ × (Fin n → ℝ) → ℂ}
    (hres : ∀ᵐ x ∂volume.restrict Q,
      modelOp (fun _ => A) wxx x + wt x - (lam : ℂ) * w x = f x)
    (c : Fin n → ℂ) {ψ : ℝ × (Fin n → ℝ) → ℝ} (hψ : IsTestR ψ) (hψQ : tsupport ψ ⊆ Q) :
    ∫ x, (∑ i, c i * wx i x) * (adjOp A lam ψ x : ℂ) =
      -∑ i, c i * ∫ x, f x * (dX ψ i x : ℂ) := by
  have hA := IsTestR.adjOp hψ A lam
  have h := integral_sum_mul_test hp (Ω := univ) c (F := wx) (fun j => hw.2.2.1 j)
    hA.continuous hA.2
  simp only [Measure.restrict_univ] at h
  rw [h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := IsW12pSobolev.integral_ux_mul_adjOp hp isOpen_univ hw A lam hψ (subset_univ _) i
  simp only [Measure.restrict_univ] at e
  rw [e, mul_neg]
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' hQm).1 hres] with x hx
  by_cases hxQ : x ∈ Q
  · rw [hx hxQ]
  · have hx' : x ∉ tsupport (dX ψ i) := fun h' =>
      hxQ (hψQ (tsupport_fderiv_apply_subset (𝕜 := ℝ) _ h'))
    simp [image_eq_zero_of_notMem_tsupport hx']

/-- **Equal first-order combinations have equal derivatives** (three functions). -/
theorem ae_eq_dir_uxx₃ {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set (ℝ × (Fin n → ℝ))} (hΩ : IsOpen Ω)
    {u ut w wt w' wt' : ℝ × (Fin n → ℝ) → ℂ} {ux wx wx' : Fin n → ℝ × (Fin n → ℝ) → ℂ}
    {uxx wxx wxx' : Fin n → Fin n → ℝ × (Fin n → ℝ) → ℂ}
    (hu : IsW12pSobolev p Ω u ut ux uxx) (hw : IsW12pSobolev p Ω w wt wx wxx)
    (hw' : IsW12pSobolev p Ω w' wt' wx' wxx') (c e m : Fin n → ℂ)
    (h : (fun z => ∑ j, c j * ux j z) =ᵐ[volume.restrict Ω]
      fun z => ∑ j, e j * wx j z + ∑ j, m j * wx' j z)
    (i : Fin n) :
    (fun z => ∑ j, c j * uxx j i z) =ᵐ[volume.restrict Ω]
      fun z => ∑ j, e j * wxx j i z + ∑ j, m j * wxx' j i z := by
  refine ae_eq_restrict_of_integral_mul_eq volume hΩ hp
    (memLp_finsetSum _ fun j _ => (hu.2.2.2.1 j i).const_mul _)
    ((memLp_finsetSum _ fun j _ => (hw.2.2.2.1 j i).const_mul _).add
      (memLp_finsetSum _ fun j _ => (hw'.2.2.2.1 j i).const_mul _)) fun φ hφ hφs hφΩ => ?_
  have h1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  set ψ : ℝ × (Fin n → ℝ) → ℝ := fun z =>
    fderiv ℝ φ z ((0 : ℝ), (Pi.single i 1 : Fin n → ℝ))
  have hψ : IsTestR ψ := IsTestR.fderiv_apply ⟨hφ, hφs⟩ _
  have key : ∀ {v vt : ℝ × (Fin n → ℝ) → ℂ} {vx : Fin n → ℝ × (Fin n → ℝ) → ℂ}
      {vxx : Fin n → Fin n → ℝ × (Fin n → ℝ) → ℂ}, IsW12pSobolev p Ω v vt vx vxx →
      ∀ c : Fin n → ℂ, ∫ z in Ω, (∑ j, c j * vxx j i z) * (φ z : ℂ) =
        -∫ z in Ω, (∑ j, c j * vx j z) * (ψ z : ℂ) := fun {v vt vx vxx} hv c => by
    rw [integral_sum_mul_test hp c (fun j => hv.2.2.2.1 j i) hφ.continuous hφs,
      integral_sum_mul_test hp c (fun j => hv.2.2.1 j) hψ.continuous hψ.2,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hv.integral_uxx_mul hp hΩ j i h1 hφs hφΩ, mul_neg]
  have hint : ∀ {vx : Fin n → ℝ × (Fin n → ℝ) → ℂ}, (∀ j, MemLp (vx j) p (volume.restrict Ω)) →
      ∀ (c : Fin n → ℂ) {g : ℝ × (Fin n → ℝ) → ℝ}, IsTestR g →
      Integrable (fun z => (∑ j, c j * vx j z) * (g z : ℂ)) (volume.restrict Ω) :=
    fun hv c g hg => integrable_mul_test hp (memLp_finsetSum _ fun j _ => (hv j).const_mul _)
      hg.continuous hg.2
  have hφt : IsTestR φ := ⟨hφ, hφs⟩
  have split : ∀ {F G : ℝ × (Fin n → ℝ) → ℂ} {g : ℝ × (Fin n → ℝ) → ℝ},
      Integrable (fun z => F z * (g z : ℂ)) (volume.restrict Ω) →
      Integrable (fun z => G z * (g z : ℂ)) (volume.restrict Ω) →
      ∫ z in Ω, (F z + G z) * (g z : ℂ) =
        (∫ z in Ω, F z * (g z : ℂ)) + ∫ z in Ω, G z * (g z : ℂ) := fun hF hG => by
    rw [← integral_add hF hG]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only; ring)
  rw [key hu c, split (hint (fun j => hw.2.2.2.1 j i) e hφt)
    (hint (fun j => hw'.2.2.2.1 j i) m hφt), key hw e, key hw' m]
  have h2 : ∫ z in Ω, (∑ j, c j * ux j z) * (ψ z : ℂ) =
      ∫ z in Ω, (∑ j, e j * wx j z + ∑ j, m j * wx' j z) * (ψ z : ℂ) := by
    refine integral_congr_ae (h.mono fun z hz => ?_)
    simp only at hz
    simp only [hz]
  rw [h2, split (hint (fun j => hw.2.2.1 j) e hψ) (hint (fun j => hw'.2.2.1 j) m hψ)]
  ring

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
