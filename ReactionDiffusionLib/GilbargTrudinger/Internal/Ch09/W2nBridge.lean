/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.HasW2pWeakDerivs
public import TauCeti.Analysis.Sobolev.Wkp.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# From `HasW2pWeakDerivs` to Tau Ceti's Sobolev space `Wkp`

A function `u ∈ W^{2,p}(Ω)` given with explicit weak derivatives `Du`, `D2u`
(`ReactionDiffusionLib.GilbargTrudinger.HasW2pWeakDerivs`) is represented by an element of Tau
Ceti's `W^{2,p}(Ω)` whose value, weak gradient and weak Hessian agree almost everywhere with `u`,
`Du` and `D2u`. The weak Hessian `D2u` is symmetric almost everywhere.

## Main statements

* `ReactionDiffusionLib.GilbargTrudinger.exists_wkp_of_hasW2pWeakDerivs`
* `ReactionDiffusionLib.GilbargTrudinger.ae_D2u_symm_of_hasW2pWeakDerivs`
-/

public section

namespace ReactionDiffusionLib.GilbargTrudinger

open MeasureTheory TauCeti TopologicalSpace
open scoped ENNReal

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
  {u : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
  {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ}

/-- An `Lᵖ(Ω)` function, `p ≥ 1`, is locally integrable on `Ω`. -/
theorem locallyIntegrableOn_of_memLp_restrict {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : 1 ≤ p) (hf : MemLp f p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    LocallyIntegrableOn f Ω volume :=
  (Lp.locallyIntegrableOn (hf.toLp f) hp).congr hf.coeFn_toLp

/-- The second derivative of a smooth function along `eᵢ`, `eⱼ`, as the derivative of `∂ⱼφ`. -/
private theorem fderiv_fderiv_apply_single (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single i 1) =
      iteratedFDeriv ℝ 2 φ x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    ((hφ.fderiv_right (m := 1) (by simp)).differentiable (by simp)) x
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply hd (differentiableAt_const _)]
  simp

/-- The test function `∂ⱼφ` of a test function `φ`. -/
private theorem contDiff_fderiv_apply (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (v : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 1 (fun y ↦ fderiv ℝ φ y v) :=
  ((hφ.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const)

/-- Symmetry of the second derivatives of a smooth function. -/
private theorem iteratedFDeriv_two_swap (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x : EuclideanSpace ℝ (Fin n)) (v w : EuclideanSpace ℝ (Fin n)) :
    iteratedFDeriv ℝ 2 φ x ![v, w] = iteratedFDeriv ℝ 2 φ x ![w, v] := by
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  exact ContDiffAt.isSymmSndFDerivAt (hφ.contDiffAt (x := x)) (by simp) v w

/-- The first weak derivatives of `HasW2pWeakDerivs` in Tau Ceti's form. -/
theorem hasWeakLineDerivOn_Du
    (h : HasW2pWeakDerivs (Ω : Set (EuclideanSpace ℝ (Fin n))) p u Du D2u) (i : Fin n) :
    HasWeakLineDerivOn volume Ω u (Du i) (EuclideanSpace.single i 1) := by
  obtain ⟨hp, hu, hDu, -, h1, -⟩ := h
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
    locallyIntegrableOn_of_memLp_restrict hp hu,
    locallyIntegrableOn_of_memLp_restrict hp (hDu i), fun φ ↦ ?_⟩
  have key := h1 φ (φ.contDiff.of_le (by simp)) φ.hasCompactSupport φ.tsupport_subset i
  rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul, ← setIntegral_smul_eq_integral_smul]
  have hld (x : EuclideanSpace ℝ (Fin n)) : lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x
      (EuclideanSpace.single i 1) = fderiv ℝ φ x (EuclideanSpace.single i 1) :=
    ((φ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv
  simp only [smul_eq_mul, hld]
  rw [key, neg_neg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)

/-- The identity `∫ ∂ⱼφ Dᵢu = -∫ φ D2u k l` whenever `D2u k l` is weakly `∂ᵢ∂ⱼu` or `∂ⱼ∂ᵢu`. -/
private theorem hasWeakLineDerivOn_Du_aux
    (h : HasW2pWeakDerivs (Ω : Set (EuclideanSpace ℝ (Fin n))) p u Du D2u) (i j k l : Fin n)
    (hkl : (k = i ∧ l = j) ∨ (k = j ∧ l = i)) :
    HasWeakLineDerivOn volume Ω (Du i) (D2u k l) (EuclideanSpace.single j 1) := by
  obtain ⟨hp, -, hDu, hD2u, h1, h2⟩ := h
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
    locallyIntegrableOn_of_memLp_restrict hp (hDu i),
    locallyIntegrableOn_of_memLp_restrict hp (hD2u k l), fun φ ↦ ?_⟩
  have hφ := φ.contDiff
  set ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ fderiv ℝ φ y (EuclideanSpace.single j 1)
  have hψc : HasCompactSupport ψ := φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) _
  have hψs : tsupport ψ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    (tsupport_fderiv_apply_subset ℝ _).trans φ.tsupport_subset
  have key1 := h1 ψ (contDiff_fderiv_apply _ hφ _) hψc hψs i
  have key2 := h2 φ (hφ.of_le (by simp)) φ.hasCompactSupport φ.tsupport_subset k l
  have hsw : ∀ x, iteratedFDeriv ℝ 2 (φ : EuclideanSpace ℝ (Fin n) → ℝ) x
      ![EuclideanSpace.single k 1, EuclideanSpace.single l 1] =
      fderiv ℝ ψ x (EuclideanSpace.single i 1) := by
    intro x
    rw [fderiv_fderiv_apply_single _ hφ]
    rcases hkl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact iteratedFDeriv_two_swap _ hφ x _ _
  simp_rw [hsw] at key2
  rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul, ← setIntegral_smul_eq_integral_smul]
  have hld (x : EuclideanSpace ℝ (Fin n)) : lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x
      (EuclideanSpace.single j 1) = ψ x :=
    ((hφ.differentiable (by simp)) x).lineDeriv_eq_fderiv
  simp only [smul_eq_mul, hld]
  rw [key1, key2]

/-- `Dᵢu` has weak derivative `D2u i j` in the direction `eⱼ`. -/
theorem hasWeakLineDerivOn_D2u
    (h : HasW2pWeakDerivs (Ω : Set (EuclideanSpace ℝ (Fin n))) p u Du D2u) (i j : Fin n) :
    HasWeakLineDerivOn volume Ω (Du i) (D2u i j) (EuclideanSpace.single j 1) :=
  hasWeakLineDerivOn_Du_aux h i j i j (Or.inl ⟨rfl, rfl⟩)

/-- The weak Hessian of `HasW2pWeakDerivs` is symmetric almost everywhere. -/
theorem ae_D2u_symm_of_hasW2pWeakDerivs
    (h : HasW2pWeakDerivs (Ω : Set (EuclideanSpace ℝ (Fin n))) p u Du D2u) (i j : Fin n) :
    D2u i j =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] D2u j i :=
  (hasWeakLineDerivOn_D2u h i j).ae_eq (hasWeakLineDerivOn_Du_aux h i j j i (Or.inr ⟨rfl, rfl⟩))

/-- `Dᵢu` has weak derivative `∑ⱼ wⱼ D2u i j` in every direction `w`. -/
private theorem hasWeakLineDerivOn_Du_dir
    (h : HasW2pWeakDerivs (Ω : Set (EuclideanSpace ℝ (Fin n))) p u Du D2u) (i : Fin n)
    (w : EuclideanSpace ℝ (Fin n)) :
    HasWeakLineDerivOn volume Ω (Du i) (fun x ↦ ∑ j, w j * D2u i j x) w := by
  have hsum := HasWeakLineDerivOn.sum_direction (μ := volume) (Ω := Ω) (u := Du i)
    (u' := fun j ↦ w j • D2u i j) (w := fun j ↦ w j • EuclideanSpace.single j (1 : ℝ))
    Finset.univ (hasWeakLineDerivOn_Du h i).locallyIntegrableOn_deriv
    fun j _ ↦ (hasWeakLineDerivOn_D2u h i j).smul_direction (w j)
  have hw : ∑ j, w j • EuclideanSpace.single j (1 : ℝ) = w := by
    ext k
    simp [Pi.single_apply]
  rw [hw] at hsum
  simpa only [Pi.smul_apply, smul_eq_mul] using hsum

/-- **The bridge to Tau Ceti's `W^{2,p}`.** A function with weak derivatives `Du`, `D2u` in
`W^{2,p}(Ω)` is represented by an element `W` of Tau Ceti's `W^{2,p}(Ω)` with value `u`, weak
gradient components `Du i` and weak Hessian entries `⟪D²W eⱼ, eᵢ⟫ = D2u i j`, almost
everywhere on `Ω`. -/
theorem exists_wkp_of_hasW2pWeakDerivs [Fact (1 ≤ p)]
    (h : HasW2pWeakDerivs (Ω : Set (EuclideanSpace ℝ (Fin n))) p u Du D2u) :
    ∃ W : Wkp volume Ω p 2,
      (Wkp.value 2 W : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] u ∧
      (∀ i, (fun x ↦ Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 W) x i) =ᵐ[volume.restrict Ω]
        Du i) ∧
      ∀ i j, (fun x ↦ Wkp.iteratedGradient 1 W x (EuclideanSpace.single j 1) i)
        =ᵐ[volume.restrict Ω] D2u i j := by
  have hh := h
  obtain ⟨hp, hu, hDu, hD2u, -, -⟩ := hh
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  have hb (i : Fin n) : b i = EuclideanSpace.single i 1 := EuclideanSpace.basisFun_apply _ _ _
  -- First order: each `Du i` is the value of an element of `W^{1,p}`.
  have hd1 (i : Fin n) : ∃ d : Wkp volume Ω p 1, Wkp.value 1 d = (hDu i).toLp (Du i) := by
    refine Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn b ((hDu i).toLp (Du i)) 0
      fun j ↦ ⟨(hD2u i j).toLp (D2u i j), ?_⟩
    rw [Wkp.value_zero, hb]
    exact ((hasWeakLineDerivOn_D2u h i j).congr_ae (hDu i).coeFn_toLp.symm).congr_ae_deriv
      (hD2u i j).coeFn_toLp.symm
  choose d hd using hd1
  obtain ⟨W, hW⟩ := Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn b (hu.toLp u) 1 fun i ↦
    ⟨d i, by
      rw [hd i, hb]
      exact ((hasWeakLineDerivOn_Du h i).congr_ae hu.coeFn_toLp.symm).congr_ae_deriv
        (hDu i).coeFn_toLp.symm⟩
  have hWu : (Wkp.value 2 W : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] u :=
    hW ▸ hu.coeFn_toLp
  refine ⟨W, hWu, fun i ↦ ?_, fun i j ↦ ?_⟩
  · -- The weak gradient.
    have h0 := (Wkp.hasWeakFDerivOn_value (Wkp.lowerOrder 1 W)).hasWeakLineDerivOn
      (EuclideanSpace.single i 1)
    rw [← Wkp.value_succ] at h0
    have h1 := (hasWeakLineDerivOn_Du h i).congr_ae hWu.symm
    filter_upwards [h0.ae_eq h1] with x hx
    simpa [EuclideanSpace.inner_single_right] using hx
  · -- The weak Hessian.
    obtain ⟨e, he, heg⟩ :=
      Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq W (EuclideanSpace.single i 1)
    have hev : (W1p.value e : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] Du i :=
      he.ae_eq ((hasWeakLineDerivOn_Du h i).congr_ae hWu.symm)
    have h0 := ((W1p.hasWeakFDerivOn e).hasWeakLineDerivOn (EuclideanSpace.single j 1)).congr_ae
      hev
    filter_upwards [h0.ae_eq (hasWeakLineDerivOn_D2u h i j), heg (EuclideanSpace.single j 1)]
      with x hx hx'
    simp only [innerSL_apply_apply] at hx
    rw [← hx, hx']
    simp [EuclideanSpace.inner_single_right]

end ReactionDiffusionLib.GilbargTrudinger

end
