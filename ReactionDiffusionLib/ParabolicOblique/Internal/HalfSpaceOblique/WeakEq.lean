/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.DistUniq
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.HessSymm
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.ModelOperator

/-!
# Weak form of the equation for `u` and for its first derivatives

Our own lemmas (Step 2 (a) of the oblique model). For `u ∈ W^{1,2}_p(Ω)`, `Ω` open, `p ≥ 1`,
a constant matrix `A`, `λ ∈ ℝ` and a real test function `ψ` with support in `Ω`:
* `IsW12pSobolev.integral_mul_adjOp`: `∫_Ω u L*ψ = ∫_Ω (Lu) ψ`, where
  `Lu = u_t + A^{ij} D_{ij} u − λu` and `L*ψ = −ψ_t + A^{ij} D_{ij} ψ − λψ` (`adjOp`);
* `IsW12pSobolev.integral_ux_mul_adjOp`: `∫_Ω (D_i u) L*ψ = −∫_Ω (Lu) D_i ψ`, i.e. `D_i u`
  solves `L(D_i u) = D_i(Lu)` in the sense of distributions on `Ω`.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal ContDiff

variable {n : ℕ}

attribute [local instance] volume_isAddHaarMeasure_prod

/-- `f g` is integrable on `Ω` for `f ∈ L_p(Ω)`, `p ≥ 1`, and a continuous real `g` with
compact support. -/
theorem integrable_mul_test {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set (ℝ × (Fin n → ℝ))}
    {f : ℝ × (Fin n → ℝ) → ℂ} (hf : MemLp f p (volume.restrict Ω))
    {g : ℝ × (Fin n → ℝ) → ℝ} (hg : Continuous g) (hgs : HasCompactSupport g) :
    Integrable (fun z => f z * (g z : ℂ)) (volume.restrict Ω) := by
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgs
  refine integrable_mul_of_memLp volume hgs hp hf (Complex.continuous_ofReal.comp hg)
    (C := C) (fun z => by simpa using hC z) fun z hz => ?_
  simp [image_eq_zero_of_notMem_tsupport hz]

/-- `D_j D_i ψ = D_i D_j ψ` for smooth `ψ`. -/
theorem dXX_comm {ψ : ℝ × (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (i j : Fin n) :
    dXX ψ i j = dXX ψ j i :=
  funext fun z => fderiv_fderiv_apply_comm hψ z (dirX i) (dirX j)

/-- `∑ᵢⱼ cᵢⱼ ∫ gᵢⱼ = ∫ ∑ᵢⱼ cᵢⱼ gᵢⱼ`. -/
theorem integral_double_sum {Ω : Set (ℝ × (Fin n → ℝ))} (c : Fin n → Fin n → ℂ)
    {g : Fin n → Fin n → ℝ × (Fin n → ℝ) → ℂ}
    (hg : ∀ i j, Integrable (g i j) (volume.restrict Ω)) :
    ∑ i, ∑ j, c i j * ∫ z in Ω, g i j z = ∫ z in Ω, ∑ i, ∑ j, c i j * g i j z := by
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hg i j).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hg i j).const_mul _]
  exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm

/-- **Weak form of the equation**: `∫_Ω u L*ψ = ∫_Ω (u_t + A^{ij} D_{ij} u − λu) ψ`. -/
theorem IsW12pSobolev.integral_mul_adjOp {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set (ℝ × (Fin n → ℝ))}
    (hΩ : IsOpen Ω) {u ut : ℝ × (Fin n → ℝ) → ℂ} {ux : Fin n → ℝ × (Fin n → ℝ) → ℂ}
    {uxx : Fin n → Fin n → ℝ × (Fin n → ℝ) → ℂ} (hu : IsW12pSobolev p Ω u ut ux uxx)
    (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) {ψ : ℝ × (Fin n → ℝ) → ℝ} (hψ : IsTestR ψ)
    (hψΩ : tsupport ψ ⊆ Ω) :
    ∫ z in Ω, u z * (adjOp A lam ψ z : ℂ) =
      ∫ z in Ω, (modelOp (fun _ => A) uxx z + ut z - (lam : ℂ) * u z) * (ψ z : ℂ) := by
  have h1 : ContDiff ℝ 1 ψ := hψ.1.of_le (by exact_mod_cast le_top)
  have hT : ∫ z in Ω, ut z * (ψ z : ℂ) = -∫ z in Ω, u z * (dT ψ z : ℂ) :=
    hu.integral_ut_mul hp hΩ h1 hψ.2 hψΩ
  have hX : ∀ i j, ∫ z in Ω, uxx i j z * (ψ z : ℂ) = ∫ z in Ω, u z * (dXX ψ i j z : ℂ) :=
    fun i j => by
      rw [IsW12pSobolev.integral_uxx_mul_eq hp hΩ hu i j hψ.1 hψ.2 hψΩ, dXX_comm hψ.1 i j]
      rfl
  have iu : ∀ {g : ℝ × (Fin n → ℝ) → ℝ}, IsTestR g →
      Integrable (fun z => u z * (g z : ℂ)) (volume.restrict Ω) := fun hg =>
    integrable_mul_test hp hu.1 hg.continuous hg.2
  have iT := iu hψ.dT
  have iX := fun i j => iu (hψ.dXX i j)
  have i0 := iu hψ
  have iUT : Integrable (fun z => ut z * (ψ z : ℂ)) (volume.restrict Ω) :=
    integrable_mul_test hp hu.2.1 hψ.continuous hψ.2
  have iUX : ∀ i j, Integrable (fun z => uxx i j z * (ψ z : ℂ)) (volume.restrict Ω) :=
    fun i j => integrable_mul_test hp (hu.2.2.2.1 i j) hψ.continuous hψ.2
  have iS : Integrable (fun z => ∑ i, ∑ j, (A i j : ℂ) * (u z * (dXX ψ i j z : ℂ)))
      (volume.restrict Ω) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (iX i j).const_mul _
  have iS' : Integrable (fun z => ∑ i, ∑ j, (A i j : ℂ) * (uxx i j z * (ψ z : ℂ)))
      (volume.restrict Ω) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (iUX i j).const_mul _
  have eL : ∫ z in Ω, u z * (adjOp A lam ψ z : ℂ) =
      (∫ z in Ω, -(u z * (dT ψ z : ℂ))) +
        (∫ z in Ω, ∑ i, ∑ j, (A i j : ℂ) * (u z * (dXX ψ i j z : ℂ))) -
        (lam : ℂ) * ∫ z in Ω, u z * (ψ z : ℂ) := by
    have iA : Integrable (fun z => -(u z * (dT ψ z : ℂ)) +
        ∑ i, ∑ j, (A i j : ℂ) * (u z * (dXX ψ i j z : ℂ))) (volume.restrict Ω) := iT.neg.add iS
    have iTn : Integrable (fun z => -(u z * (dT ψ z : ℂ))) (volume.restrict Ω) := iT.neg
    rw [← integral_add iTn iS, ← integral_const_mul,
      ← integral_sub iA (i0.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have hs : u z * ∑ i, ∑ j, (A i j : ℂ) * (dXX ψ i j z : ℂ) =
        ∑ i, ∑ j, (A i j : ℂ) * (u z * (dXX ψ i j z : ℂ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [adjOp]
    push_cast
    rw [mul_sub, mul_add, hs]
    ring
  have eR : ∫ z in Ω, (modelOp (fun _ => A) uxx z + ut z - (lam : ℂ) * u z) * (ψ z : ℂ) =
      (∫ z in Ω, ∑ i, ∑ j, (A i j : ℂ) * (uxx i j z * (ψ z : ℂ))) +
        (∫ z in Ω, ut z * (ψ z : ℂ)) - (lam : ℂ) * ∫ z in Ω, u z * (ψ z : ℂ) := by
    have iB : Integrable (fun z => ∑ i, ∑ j, (A i j : ℂ) * (uxx i j z * (ψ z : ℂ)) +
        ut z * (ψ z : ℂ)) (volume.restrict Ω) := iS'.add iUT
    rw [← integral_add iS' iUT, ← integral_const_mul, ← integral_sub iB (i0.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have hs : (∑ i, ∑ j, (A i j : ℂ) * uxx i j z) * (ψ z : ℂ) =
        ∑ i, ∑ j, (A i j : ℂ) * (uxx i j z * (ψ z : ℂ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [modelOp]
    rw [sub_mul, add_mul, hs]
    ring
  rw [eL, eR, hT, integral_neg, ← integral_double_sum _ iX, ← integral_double_sum _ iUX]
  simp only [hX]
  ring

/-- `adjOp A λ ψ` vanishes outside `tsupport ψ`. -/
theorem support_adjOp_subset (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (ψ : ℝ × (Fin n → ℝ) → ℝ) : Function.support (adjOp A lam ψ) ⊆ tsupport ψ := by
  intro z hz
  by_contra h
  apply hz
  have h0 : fderiv ℝ ψ z = 0 := by
    by_contra h'
    exact h (support_fderiv_subset (𝕜 := ℝ) h')
  have h1 : ∀ a b, dXX ψ a b z = 0 := fun a b => by
    have h2 : z ∉ tsupport (dX ψ a) := fun h3 => h (tsupport_fderiv_apply_subset (𝕜 := ℝ) _ h3)
    have h4 : fderiv ℝ (dX ψ a) z = 0 := by
      by_contra h'
      exact h2 (support_fderiv_subset (𝕜 := ℝ) h')
    simp [dXX, h4]
  have h5 : ψ z = 0 := image_eq_zero_of_notMem_tsupport h
  simp [adjOp, dT, h0, h1, h5]

theorem tsupport_adjOp_subset (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (ψ : ℝ × (Fin n → ℝ) → ℝ) : tsupport (adjOp A lam ψ) ⊆ tsupport ψ :=
  closure_minimal (support_adjOp_subset A lam ψ) (isClosed_tsupport ψ)

theorem IsTestR.adjOp {ψ : ℝ × (Fin n → ℝ) → ℝ} (hψ : IsTestR ψ)
    (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) : IsTestR (adjOp A lam ψ) := by
  refine ⟨?_, hψ.2.mono' (support_adjOp_subset A lam ψ)⟩
  exact ((hψ.dT.1.neg).add (ContDiff.sum fun a _ => ContDiff.sum fun b _ =>
    contDiff_const.mul (hψ.dXX a b).1)).sub (contDiff_const.mul hψ.1)

/-- `D_i (L*ψ) = L*(D_i ψ)` for smooth `ψ` with compact support. -/
theorem dX_adjOp {ψ : ℝ × (Fin n → ℝ) → ℝ} (hψ : IsTestR ψ) (A : Matrix (Fin n) (Fin n) ℝ)
    (lam : ℝ) (i : Fin n) : dX (adjOp A lam ψ) i = adjOp A lam (dX ψ i) := by
  funext z
  have hd : ∀ {g : ℝ × (Fin n → ℝ) → ℝ}, IsTestR g → HasFDerivAt g (fderiv ℝ g z) z :=
    fun hg => (hg.1.differentiable (by simp) z).hasFDerivAt
  have hs : HasFDerivAt (fun w => ∑ a, ∑ b, A a b * dXX ψ a b w)
      (∑ a, ∑ b, A a b • fderiv ℝ (dXX ψ a b) z) z :=
    HasFDerivAt.fun_sum fun a _ => HasFDerivAt.fun_sum fun b _ =>
      (hd (hψ.dXX a b)).const_mul (A a b)
  have h : HasFDerivAt (fun w => -dT ψ w + ∑ a, ∑ b, A a b * dXX ψ a b w - lam * ψ w)
      (-fderiv ℝ (dT ψ) z + ∑ a, ∑ b, A a b • fderiv ℝ (dXX ψ a b) z - lam • fderiv ℝ ψ z) z :=
    ((hd hψ.dT).fun_neg.add hs).sub ((hd hψ).const_mul lam)
  have e1 : fderiv ℝ (dT ψ) z (dirX i) = dT (dX ψ i) z :=
    fderiv_fderiv_apply_comm hψ.1 z dirT (dirX i)
  have e2 : ∀ a b, fderiv ℝ (dXX ψ a b) z (dirX i) = dXX (dX ψ i) a b z := fun a b => by
    have h3 : fderiv ℝ (dXX ψ a b) z (dirX i) = fderiv ℝ (dX (dX ψ a) i) z (dirX b) :=
      fderiv_fderiv_apply_comm (hψ.dX a).1 z (dirX b) (dirX i)
    rw [h3]
    have h4 : dX (dX ψ a) i = dX (dX ψ i) a := dXX_comm hψ.1 a i
    rw [h4]
    rfl
  change fderiv ℝ (fun w => -dT ψ w + ∑ a, ∑ b, A a b * dXX ψ a b w - lam * ψ w) z (dirX i) = _
  rw [h.fderiv]
  simp only [sub_apply, add_apply,
    neg_apply, sum_apply,
    smul_apply, smul_eq_mul, e1, e2]
  rfl

/-- **Weak equation for a first derivative**: `∫_Ω (D_i u) L*ψ = −∫_Ω (Lu) D_i ψ`. -/
theorem IsW12pSobolev.integral_ux_mul_adjOp {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω : Set (ℝ × (Fin n → ℝ))} (hΩ : IsOpen Ω) {u ut : ℝ × (Fin n → ℝ) → ℂ}
    {ux : Fin n → ℝ × (Fin n → ℝ) → ℂ} {uxx : Fin n → Fin n → ℝ × (Fin n → ℝ) → ℂ}
    (hu : IsW12pSobolev p Ω u ut ux uxx) (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    {ψ : ℝ × (Fin n → ℝ) → ℝ} (hψ : IsTestR ψ) (hψΩ : tsupport ψ ⊆ Ω) (i : Fin n) :
    ∫ z in Ω, ux i z * (adjOp A lam ψ z : ℂ) =
      -∫ z in Ω, (modelOp (fun _ => A) uxx z + ut z - (lam : ℂ) * u z) * (dX ψ i z : ℂ) := by
  have hA := IsTestR.adjOp hψ A lam
  have h := hu.integral_ux_mul hp hΩ i (hA.1.of_le (by exact_mod_cast le_top)) hA.2
    ((tsupport_adjOp_subset A lam ψ).trans hψΩ)
  have e : ∀ z, fderiv ℝ (adjOp A lam ψ) z ((0 : ℝ), (Pi.single i 1 : Fin n → ℝ)) =
      adjOp A lam (dX ψ i) z := fun z => by
    rw [← dX_adjOp hψ A lam i]
    rfl
  rw [h]
  simp only [e]
  rw [IsW12pSobolev.integral_mul_adjOp hp hΩ hu A lam (hψ.dX i)
    ((tsupport_fderiv_apply_subset (𝕜 := ℝ) _).trans hψΩ)]

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
