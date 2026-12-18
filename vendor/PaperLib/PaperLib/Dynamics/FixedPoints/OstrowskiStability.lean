module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# Ostrowski's Local Linear Convergence Theorem and Adapted Iterate Norms

This module develops the Ostrowski–Ortega–Rheinboldt adapted iterate norm associated with a
continuous linear endomorphism `L : E →L[𝕜] E` and proves Ostrowski's local linear convergence
theorem for fixed-point iterations `x_{k+1} = F(x_k)` near a fixed point `xStar` whose Fréchet
derivative has contractive iterate norm or spectral radius strictly below `1`, under standard Lean
axioms.

## Main declarations

- `Dynamics.adaptedIterNorm`, `Dynamics.norm_le_adaptedIterNorm`,
  `Dynamics.adaptedIterNorm_le_mul_norm`, `Dynamics.adaptedIterNorm_apply_le`,
  `Dynamics.adaptedIterNorm_pow_apply_le`, `Dynamics.exists_norm_pow_le_of_pow_norm_le`:
  adapted iterate norm, norm equivalence, contraction, and geometric iterate bounds.
- `Dynamics.exists_pow_norm_le_of_spectralRadius_lt`,
  `Dynamics.exists_norm_pow_le_of_spectralRadius_lt`: Gelfand formula power bounds on complex
  Banach spaces.
- `Dynamics.realMatrixSpectralRadius`,
  `Dynamics.mem_spectrum_complexifiedEuclideanCLM_iff_hasEigenvalue`,
  `Dynamics.realMatrixSpectralRadius_lt_of_forall_eigenvalue_lt`,
  `Dynamics.norm_eigenvalue_le_realMatrixSpectralRadius`,
  `Dynamics.exists_euclidean_pow_opNorm_le_of_realMatrixSpectralRadius_lt`,
  `Dynamics.exists_euclidean_pow_norm_le_of_realMatrixSpectralRadius_lt`: complexified spectral
  radius of a real matrix and Euclidean iterate bounds.
- `Dynamics.ostrowski_local_linear_convergence_of_pow_norm_le`,
  `Dynamics.ostrowski_complex_local_linear_convergence`,
  `Dynamics.ostrowski_euclidean_local_linear_convergence`: Ostrowski's local linear convergence
  theorem on normed, complex Banach, and real Euclidean spaces.
- `Dynamics.skewRotationHalfMatrix`, `Dynamics.skewRotationCubicMap`,
  `Dynamics.ostrowski_skewRotation_finTwo_witness`,
  `Dynamics.ostrowski_unitSpectralRadius_divergence_counterexample`: planar non-real-eigenvalue
  witness and unit-spectral-radius divergence counterexample.

## Source correspondence

- Ostrowski, *Solution of Equations and Systems of Equations* (2nd ed., Academic Press, 1966);
  Ortega & Rheinboldt, *Iterative Solution of Nonlinear Equations in Several Variables* (Academic
  Press, 1970, Theorem 10.1.3); Bertsekas, *Nonlinear Programming* (2nd ed., Athena Scientific,
  2008, Proposition 4.4.1); Foucart & Rauhut, *A Mathematical Introduction to Compressive Sensing*
  (Birkhäuser, 2013):
  - `\label{def:ostrowski_adapted_iter_norm}`, `\label{prop:ostrowski_adapted_norm_equiv}`,
    `\label{thm:ostrowski_adapted_contraction}`, `\label{thm:ostrowski_gelfand_power_bound}`,
    `\label{def:ostrowski_real_matrix_spectral_radius}`,
    `\label{thm:ostrowski_real_matrix_eigenvalue_bounds}`,
    `\label{thm:ostrowski_real_matrix_euclidean_pow_bound}`,
    `\label{thm:ostrowski_local_linear_convergence}`,
    `\label{prop:ostrowski_skew_rotation_witness}`,
    `\label{prop:ostrowski_unit_spectral_radius_counterexample}`.
-/

@[expose] public section

open Filter
open scoped ENNReal NNReal Topology

namespace Dynamics

/-! ### 1. Adapted iterate norm for continuous linear endomorphisms -/

section AdaptedIterNorm

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The Ostrowski–Ortega–Rheinboldt adapted iterate norm of `x : E` with respect to
`L : E →L[𝕜] E`, scalar rate `r : ℝ`, and horizon `N : ℕ`, given by
`∑ k ∈ Finset.range N, (r ^ k)⁻¹ * ‖(L ^ k) x‖`. -/
noncomputable def adaptedIterNorm (L : E →L[𝕜] E) (r : ℝ) (N : ℕ) (x : E) : ℝ :=
  ∑ k ∈ Finset.range N, (r ^ k)⁻¹ * ‖(L ^ k) x‖

theorem adaptedIterNorm_def (L : E →L[𝕜] E) (r : ℝ) (N : ℕ) (x : E) :
    adaptedIterNorm L r N x = ∑ k ∈ Finset.range N, (r ^ k)⁻¹ * ‖(L ^ k) x‖ := rfl

@[simp]
theorem adaptedIterNorm_zero_right (L : E →L[𝕜] E) (r : ℝ) (N : ℕ) :
    adaptedIterNorm L r N 0 = 0 := by simp [adaptedIterNorm]

@[simp]
theorem adaptedIterNorm_zero_steps (L : E →L[𝕜] E) (r : ℝ) (x : E) :
    adaptedIterNorm L r 0 x = 0 := by simp [adaptedIterNorm]

@[simp]
theorem adaptedIterNorm_one_step (L : E →L[𝕜] E) (r : ℝ) (x : E) :
    adaptedIterNorm L r 1 x = ‖x‖ := by simp [adaptedIterNorm]

/-- For `0 ≤ r`, `adaptedIterNorm L r N x` is nonnegative. -/
theorem adaptedIterNorm_nonneg (L : E →L[𝕜] E) {r : ℝ} (hr : 0 ≤ r) (N : ℕ) (x : E) :
    0 ≤ adaptedIterNorm L r N x :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (inv_nonneg.mpr (pow_nonneg hr k)) (norm_nonneg _)

/-- Positive homogeneity of `adaptedIterNorm` under scalar multiplication. -/
@[simp]
theorem adaptedIterNorm_smul (L : E →L[𝕜] E) (r : ℝ) (N : ℕ) (c : 𝕜) (x : E) :
    adaptedIterNorm L r N (c • x) = ‖c‖ * adaptedIterNorm L r N x := by
  rw [adaptedIterNorm, adaptedIterNorm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, norm_smul, mul_left_comm]

@[simp]
theorem adaptedIterNorm_neg (L : E →L[𝕜] E) (r : ℝ) (N : ℕ) (x : E) :
    adaptedIterNorm L r N (-x) = adaptedIterNorm L r N x := by simp [adaptedIterNorm]

/-- Subadditivity of `adaptedIterNorm` when `0 ≤ r`. -/
theorem adaptedIterNorm_add_le (L : E →L[𝕜] E) {r : ℝ} (hr : 0 ≤ r) (N : ℕ) (x y : E) :
    adaptedIterNorm L r N (x + y) ≤ adaptedIterNorm L r N x + adaptedIterNorm L r N y := by
  rw [adaptedIterNorm, adaptedIterNorm, adaptedIterNorm, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [map_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr (pow_nonneg hr k))

/-- Lower norm-equivalence bound: when `0 ≤ r` and `1 ≤ N`, `‖x‖ ≤ adaptedIterNorm L r N x`. -/
theorem norm_le_adaptedIterNorm (L : E →L[𝕜] E) {r : ℝ} (hr : 0 ≤ r) {N : ℕ} (hN : 1 ≤ N)
    (x : E) : ‖x‖ ≤ adaptedIterNorm L r N x := by
  have h_term : ‖x‖ = (r ^ 0)⁻¹ * ‖(L ^ 0) x‖ := by simp
  rw [h_term, adaptedIterNorm]
  exact Finset.single_le_sum (f := fun k ↦ (r ^ k)⁻¹ * ‖(L ^ k) x‖)
    (fun k _ ↦ mul_nonneg (inv_nonneg.mpr (pow_nonneg hr k)) (norm_nonneg ((L ^ k) x)))
    (Finset.mem_range.mpr hN)

/-- Upper norm-equivalence bound for `adaptedIterNorm` in terms of `‖L ^ k‖`. -/
theorem adaptedIterNorm_le_mul_norm (L : E →L[𝕜] E) {r : ℝ} (hr : 0 ≤ r) (N : ℕ) (x : E) :
    adaptedIterNorm L r N x ≤ (∑ k ∈ Finset.range N, (r ^ k)⁻¹ * ‖L ^ k‖) * ‖x‖ := by
  rw [adaptedIterNorm, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((L ^ k).le_opNorm x) (inv_nonneg.mpr (pow_nonneg hr k))

/-- On a nontrivial normed space, `1 ≤ ∑ k ∈ Finset.range N, (r ^ k)⁻¹ * ‖L ^ k‖` when `0 ≤ r`
and `1 ≤ N`. -/
theorem one_le_sum_inv_pow_mul_opNorm_pow [Nontrivial E] (L : E →L[𝕜] E) {r : ℝ} (hr : 0 ≤ r)
    {N : ℕ} (hN : 1 ≤ N) : 1 ≤ ∑ k ∈ Finset.range N, (r ^ k)⁻¹ * ‖L ^ k‖ := by
  have h_term : (1 : ℝ) = (r ^ 0)⁻¹ * ‖L ^ 0‖ := by simp
  rw [h_term]
  exact Finset.single_le_sum (f := fun k ↦ (r ^ k)⁻¹ * ‖L ^ k‖)
    (fun k _ ↦ mul_nonneg (inv_nonneg.mpr (pow_nonneg hr k)) (norm_nonneg (L ^ k)))
    (Finset.mem_range.mpr hN)

/-- Key contraction inequality: if `0 < r`, `1 ≤ N`, and `‖L ^ N‖ ≤ r ^ N`, then
`adaptedIterNorm L r N (L x) ≤ r * adaptedIterNorm L r N x`. -/
theorem adaptedIterNorm_apply_le {L : E →L[𝕜] E} {r : ℝ} {N : ℕ}
    (hr : 0 < r) (hN : 1 ≤ N) (hLN : ‖L ^ N‖ ≤ r ^ N) (x : E) :
    adaptedIterNorm L r N (L x) ≤ r * adaptedIterNorm L r N x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : N ≠ 0)
  rw [adaptedIterNorm, Finset.sum_range_succ, adaptedIterNorm, Finset.sum_range_succ', mul_add,
    Finset.mul_sum]
  have h_shift : ∑ k ∈ Finset.range m, (r ^ k)⁻¹ * ‖(L ^ k) (L x)‖ =
      ∑ k ∈ Finset.range m, r * ((r ^ (k + 1))⁻¹ * ‖(L ^ (k + 1)) x‖) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hLk : (L ^ k) (L x) = (L ^ (k + 1)) x := by rw [pow_succ]; rfl
    have hrk : r * (r ^ (k + 1))⁻¹ = (r ^ k)⁻¹ := by
      rw [pow_succ', mul_inv_rev, ← mul_assoc, mul_comm r (r ^ k)⁻¹, mul_assoc,
        mul_inv_cancel₀ hr.ne', mul_one]
    rw [hLk, ← mul_assoc, hrk]
  have h_top : (r ^ m)⁻¹ * ‖(L ^ m) (L x)‖ ≤ r * ((r ^ 0)⁻¹ * ‖(L ^ 0) x‖) := by
    have hLm : (L ^ m) (L x) = (L ^ (m + 1)) x := by rw [pow_succ]; rfl
    have h_bd : ‖(L ^ (m + 1)) x‖ ≤ r ^ (m + 1) * ‖x‖ :=
      ((L ^ (m + 1)).le_opNorm x).trans (mul_le_mul_of_nonneg_right hLN (norm_nonneg x))
    calc
      (r ^ m)⁻¹ * ‖(L ^ m) (L x)‖ = (r ^ m)⁻¹ * ‖(L ^ (m + 1)) x‖ := by rw [hLm]
      _ ≤ (r ^ m)⁻¹ * (r ^ (m + 1) * ‖x‖) :=
        mul_le_mul_of_nonneg_left h_bd (inv_nonneg.mpr (pow_nonneg hr.le m))
      _ = r * ‖x‖ := by rw [pow_succ, ← mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero m hr.ne')]
      _ = r * ((r ^ 0)⁻¹ * ‖(L ^ 0) x‖) := by simp
  exact add_le_add (le_of_eq h_shift) h_top

/-- Iterated contraction of `adaptedIterNorm` when `0 < r`, `1 ≤ N`, and `‖L ^ N‖ ≤ r ^ N`. -/
theorem adaptedIterNorm_pow_apply_le {L : E →L[𝕜] E} {r : ℝ} {N : ℕ}
    (hr : 0 < r) (hN : 1 ≤ N) (hLN : ‖L ^ N‖ ≤ r ^ N) (j : ℕ) (x : E) :
    adaptedIterNorm L r N ((L ^ j) x) ≤ r ^ j * adaptedIterNorm L r N x := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hLj : (L ^ (j + 1)) x = L ((L ^ j) x) := by rw [pow_succ']; rfl
    rw [hLj, pow_succ', mul_assoc]
    exact (adaptedIterNorm_apply_le hr hN hLN _).trans (mul_le_mul_of_nonneg_left ih hr.le)

/-- Uniform geometric power bound from `‖L ^ N‖ ≤ r ^ N`: there exists `C ≥ 1` such that
`‖L ^ j‖ ≤ C * r ^ j` and `‖(L ^ j) x‖ ≤ C * r ^ j * ‖x‖` for all `j : ℕ` and `x : E`. -/
theorem exists_norm_pow_le_of_pow_norm_le {L : E →L[𝕜] E} {r : ℝ} {N : ℕ}
    (hr : 0 < r) (hN : 1 ≤ N) (hLN : ‖L ^ N‖ ≤ r ^ N) :
    ∃ C ≥ 1, (∀ j : ℕ, ‖L ^ j‖ ≤ C * r ^ j) ∧
      ∀ (j : ℕ) (x : E), ‖(L ^ j) x‖ ≤ C * r ^ j * ‖x‖ := by
  let S : ℝ := ∑ k ∈ Finset.range N, (r ^ k)⁻¹ * ‖L ^ k‖
  let C : ℝ := max 1 S
  have hC : 1 ≤ C := le_max_left 1 S
  have h_app : ∀ (j : ℕ) (x : E), ‖(L ^ j) x‖ ≤ C * r ^ j * ‖x‖ := fun j x ↦
    calc
      ‖(L ^ j) x‖ ≤ adaptedIterNorm L r N ((L ^ j) x) :=
        norm_le_adaptedIterNorm L hr.le hN ((L ^ j) x)
      _ ≤ r ^ j * adaptedIterNorm L r N x := adaptedIterNorm_pow_apply_le hr hN hLN j x
      _ ≤ r ^ j * (S * ‖x‖) :=
        mul_le_mul_of_nonneg_left (adaptedIterNorm_le_mul_norm L hr.le N x) (pow_nonneg hr.le j)
      _ ≤ r ^ j * (C * ‖x‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_max_right 1 S) (norm_nonneg x)) (pow_nonneg hr.le j)
      _ = C * r ^ j * ‖x‖ := by ring
  exact ⟨C, hC, fun j ↦
    (L ^ j).opNorm_le_bound (mul_nonneg (by linarith) (pow_nonneg hr.le j)) (h_app j), h_app⟩

end AdaptedIterNorm

/-! ### 2. Gelfand formula power bounds on complex Banach spaces -/

section ComplexBanach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- On a complex Banach space, if `0 < r` and `spectralRadius ℂ L < ENNReal.ofReal r`, Gelfand's
formula yields `N ≥ 1` with `‖L ^ N‖ ≤ r ^ N`. -/
theorem exists_pow_norm_le_of_spectralRadius_lt {L : E →L[ℂ] E} {r : ℝ}
    (hr : 0 < r) (hρ : spectralRadius ℂ L < ENNReal.ofReal r) :
    ∃ N ≥ 1, ‖L ^ N‖ ≤ r ^ N := by
  have h_tendsto := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius L
  obtain ⟨N, hN, hlt⟩ :=
    ((eventually_ge_atTop 1).and (h_tendsto.eventually (Iio_mem_nhds hρ))).exists
  have h_rpow_lt : ‖L ^ N‖ ^ (1 / (N : ℝ)) < r := (ENNReal.ofReal_lt_ofReal_iff hr).mp hlt
  have h_eq : (‖L ^ N‖ ^ (1 / (N : ℝ))) ^ N = ‖L ^ N‖ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  exact ⟨N, hN, h_eq ▸ pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) h_rpow_lt.le N⟩

/-- On a complex Banach space, if `0 < r` and `spectralRadius ℂ L < ENNReal.ofReal r`, there exists
`C ≥ 1` such that `‖L ^ j‖ ≤ C * r ^ j` for all `j : ℕ`. -/
theorem exists_norm_pow_le_of_spectralRadius_lt {L : E →L[ℂ] E} {r : ℝ}
    (hr : 0 < r) (hρ : spectralRadius ℂ L < ENNReal.ofReal r) :
    ∃ C ≥ 1, ∀ j : ℕ, ‖L ^ j‖ ≤ C * r ^ j := by
  obtain ⟨N, hN, hLN⟩ := exists_pow_norm_le_of_spectralRadius_lt hr hρ
  obtain ⟨C, hC, h_op, _⟩ := exists_norm_pow_le_of_pow_norm_le hr hN hLN
  exact ⟨C, hC, h_op⟩

end ComplexBanach

/-! ### 3. Complexified spectral radius and Euclidean power bounds for real matrices -/

section RealMatrixSpectralRadius

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The complexified spectral radius of `A : Matrix ι ι ℝ`, defined as the `ℝ`-valued complex
spectral radius of `(A.map Complex.ofReal)` acting on `EuclideanSpace ℂ ι`. -/
noncomputable def realMatrixSpectralRadius (A : Matrix ι ι ℝ) : ℝ :=
  (spectralRadius ℂ ((A.map Complex.ofReal).toEuclideanLin.toContinuousLinearMap)).toReal

theorem realMatrixSpectralRadius_def (A : Matrix ι ι ℝ) :
    realMatrixSpectralRadius A =
      (spectralRadius ℂ ((A.map Complex.ofReal).toEuclideanLin.toContinuousLinearMap)).toReal :=
  rfl

/-- `realMatrixSpectralRadius A` is nonnegative. -/
theorem realMatrixSpectralRadius_nonneg (A : Matrix ι ι ℝ) :
    0 ≤ realMatrixSpectralRadius A := ENNReal.toReal_nonneg

@[simp]
theorem realMatrixSpectralRadius_zero :
    realMatrixSpectralRadius (0 : Matrix ι ι ℝ) = 0 := by simp [realMatrixSpectralRadius]

private theorem toEuclideanCLM_eq_toEuclideanLin_toCLM {𝕜 : Type*} [RCLike 𝕜]
    (B : Matrix ι ι 𝕜) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜) B = B.toEuclideanLin.toContinuousLinearMap := by
  ext x i; rfl

private theorem spectralRadius_complexified_ne_top (A : Matrix ι ι ℝ) :
    spectralRadius ℂ ((A.map Complex.ofReal).toEuclideanLin.toContinuousLinearMap) ≠ ⊤ :=
  ne_of_lt ((spectralRadius_le_nnNorm _).trans_lt ENNReal.coe_lt_top)

/-- The complex spectrum of `(A.map Complex.ofReal).toEuclideanLin.toContinuousLinearMap` coincides
with the complex eigenvalues of `Matrix.toLin' (A.map Complex.ofReal)`. -/
theorem mem_spectrum_complexifiedEuclideanCLM_iff_hasEigenvalue (A : Matrix ι ι ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ ((A.map Complex.ofReal).toEuclideanLin.toContinuousLinearMap) ↔
      Module.End.HasEigenvalue (Matrix.toLin' (A.map Complex.ofReal)) μ := by
  have h_spec :
      spectrum ℂ ((A.map Complex.ofReal).toEuclideanLin.toContinuousLinearMap) =
        spectrum ℂ (A.map Complex.ofReal) := by
    rw [← toEuclideanCLM_eq_toEuclideanLin_toCLM]
    exact AlgEquiv.spectrum_eq (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).toAlgEquiv
      (A.map Complex.ofReal)
  rw [h_spec, ← Matrix.spectrum_toLin', Module.End.hasEigenvalue_iff_mem_spectrum]

/-- If `0 < r` and every complex eigenvalue of `Matrix.toLin' (A.map Complex.ofReal)` has modulus
strictly below `r`, then `realMatrixSpectralRadius A < r`. -/
theorem realMatrixSpectralRadius_lt_of_forall_eigenvalue_lt {A : Matrix ι ι ℝ} {r : ℝ}
    (hr : 0 < r)
    (h_eig : ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (A.map Complex.ofReal)) μ →
      ‖μ‖ < r) :
    realMatrixSpectralRadius A < r := by
  let L_C := (A.map Complex.ofReal).toEuclideanLin.toContinuousLinearMap
  by_cases hι : Nonempty ι
  · have h_nontriv_space : Nontrivial (EuclideanSpace ℂ ι) := by
      obtain ⟨i₀⟩ := hι
      refine ⟨EuclideanSpace.single i₀ 1, 0, fun h ↦ ?_⟩
      have hi := congr_fun (congr_arg WithLp.ofLp h) i₀
      simp at hi
    have h_nontriv : Nontrivial (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) := by
      obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℂ ι)
      exact ⟨ContinuousLinearMap.id ℂ _, 0, fun h ↦ hv (by simpa using DFunLike.congr_fun h v)⟩
    let r_nn : ℝ≥0 := ⟨r, hr.le⟩
    have h_lt : spectralRadius ℂ L_C < (r_nn : ℝ≥0∞) :=
      spectrum.spectralRadius_lt_of_forall_lt L_C fun z hz ↦
        h_eig z ((mem_spectrum_complexifiedEuclideanCLM_iff_hasEigenvalue A z).mp hz)
    have h_toReal :=
      (ENNReal.toReal_lt_toReal (spectralRadius_complexified_ne_top A) ENNReal.coe_ne_top).mpr h_lt
    rw [ENNReal.coe_toReal] at h_toReal
    exact h_toReal
  · have h_empty : IsEmpty ι := not_nonempty_iff.mp hι
    have h_sub : Subsingleton (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
      ⟨fun f g ↦ by ext x i; exact h_empty.elim i⟩
    simpa [realMatrixSpectralRadius, L_C, spectrum.SpectralRadius.of_subsingleton L_C] using hr

/-- Every complex eigenvalue of `Matrix.toLin' (A.map Complex.ofReal)` has modulus at most
`realMatrixSpectralRadius A`. -/
theorem norm_eigenvalue_le_realMatrixSpectralRadius {A : Matrix ι ι ℝ} {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A.map Complex.ofReal)) μ) :
    ‖μ‖ ≤ realMatrixSpectralRadius A := by
  let L_C := (A.map Complex.ofReal).toEuclideanLin.toContinuousLinearMap
  have h_mem : μ ∈ spectrum ℂ L_C :=
    (mem_spectrum_complexifiedEuclideanCLM_iff_hasEigenvalue A μ).mpr hμ
  have h_le : (‖μ‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ L_C := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ L_C) ↦ (‖k‖₊ : ℝ≥0∞)) μ h_mem
  simpa [realMatrixSpectralRadius, L_C] using
    ENNReal.toReal_mono (spectralRadius_complexified_ne_top A) h_le

/-- Compatibility of matrix powers with `toEuclideanLin.toContinuousLinearMap`. -/
theorem toEuclideanLin_pow_toContinuousLinearMap {𝕜 : Type*} [RCLike 𝕜] (A : Matrix ι ι 𝕜)
    (j : ℕ) :
    (A ^ j).toEuclideanLin.toContinuousLinearMap =
      (A.toEuclideanLin.toContinuousLinearMap) ^ j := by
  simp_rw [← toEuclideanCLM_eq_toEuclideanLin_toCLM, map_pow]

private theorem real_toEuclideanCLM_opNorm_le_complexified (B : Matrix ι ι ℝ) :
    ‖B.toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖(B.map Complex.ofReal).toEuclideanLin.toContinuousLinearMap‖ := by
  refine (B.toEuclideanLin.toContinuousLinearMap).opNorm_le_bound (norm_nonneg _) fun x ↦ ?_
  let embed : EuclideanSpace ℝ ι → EuclideanSpace ℂ ι :=
    fun y ↦ WithLp.toLp 2 (fun i ↦ (y.ofLp i : ℂ))
  have h_iso : ∀ y : EuclideanSpace ℝ ι, ‖embed y‖ = ‖y‖ := fun y ↦ by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    exact congr_arg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ by simp [embed, Complex.norm_real])
  have h_intertwine :
      (B.map Complex.ofReal).toEuclideanLin.toContinuousLinearMap (embed x) =
        embed (B.toEuclideanLin x) := by
    ext i; simp [embed, Matrix.mulVec, dotProduct]
  calc
    ‖B.toEuclideanLin.toContinuousLinearMap x‖ = ‖embed (B.toEuclideanLin x)‖ := (h_iso _).symm
    _ = ‖(B.map Complex.ofReal).toEuclideanLin.toContinuousLinearMap (embed x)‖ := by
      rw [h_intertwine]
    _ ≤ ‖(B.map Complex.ofReal).toEuclideanLin.toContinuousLinearMap‖ * ‖embed x‖ :=
      ((B.map Complex.ofReal).toEuclideanLin.toContinuousLinearMap).le_opNorm (embed x)
    _ = ‖(B.map Complex.ofReal).toEuclideanLin.toContinuousLinearMap‖ * ‖x‖ := by rw [h_iso x]

/-- If `0 < r` and `realMatrixSpectralRadius A < r`, there exists `N ≥ 1` with
`‖(A ^ N).toEuclideanLin.toContinuousLinearMap‖ ≤ r ^ N`. -/
theorem exists_euclidean_pow_opNorm_le_of_realMatrixSpectralRadius_lt {A : Matrix ι ι ℝ} {r : ℝ}
    (hr : 0 < r) (hρ : realMatrixSpectralRadius A < r) :
    ∃ N ≥ 1, ‖(A ^ N).toEuclideanLin.toContinuousLinearMap‖ ≤ r ^ N := by
  let L_C := (A.map Complex.ofReal).toEuclideanLin.toContinuousLinearMap
  have h_lt_enn : spectralRadius ℂ L_C < ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_toReal (spectralRadius_complexified_ne_top A)]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr hρ
  obtain ⟨N, hN, hLN⟩ := exists_pow_norm_le_of_spectralRadius_lt hr h_lt_enn
  have h_map_pow : (A ^ N).map Complex.ofReal = (A.map Complex.ofReal) ^ N :=
    Matrix.map_pow A Complex.ofRealHom N
  refine ⟨N, hN, (real_toEuclideanCLM_opNorm_le_complexified (A ^ N)).trans ?_⟩
  rw [h_map_pow, toEuclideanLin_pow_toContinuousLinearMap]
  exact hLN

/-- If `0 < r` and `realMatrixSpectralRadius A < r`, there exist `N ≥ 1` with
`‖(A ^ N).toEuclideanLin.toContinuousLinearMap‖ ≤ r ^ N` and `C ≥ 1` with
`‖(A ^ j).toEuclideanLin x‖ ≤ C * r ^ j * ‖x‖` for all `j : ℕ` and `x : EuclideanSpace ℝ ι`. -/
theorem exists_euclidean_pow_norm_le_of_realMatrixSpectralRadius_lt {A : Matrix ι ι ℝ} {r : ℝ}
    (hr : 0 < r) (hρ : realMatrixSpectralRadius A < r) :
    (∃ N ≥ 1, ‖(A ^ N).toEuclideanLin.toContinuousLinearMap‖ ≤ r ^ N) ∧
      ∃ C ≥ 1, ∀ (j : ℕ) (x : EuclideanSpace ℝ ι),
        ‖(A ^ j).toEuclideanLin x‖ ≤ C * r ^ j * ‖x‖ := by
  obtain ⟨N, hN, hAN⟩ := exists_euclidean_pow_opNorm_le_of_realMatrixSpectralRadius_lt hr hρ
  refine ⟨⟨N, hN, hAN⟩, ?_⟩
  rw [toEuclideanLin_pow_toContinuousLinearMap] at hAN
  obtain ⟨C, hC, _, h_app⟩ := exists_norm_pow_le_of_pow_norm_le hr hN hAN
  refine ⟨C, hC, fun j x ↦ ?_⟩
  have h_eq : (A ^ j).toEuclideanLin x = (A.toEuclideanLin.toContinuousLinearMap ^ j) x := by
    rw [← toEuclideanLin_pow_toContinuousLinearMap]; rfl
  exact h_eq ▸ h_app j x

end RealMatrixSpectralRadius

/-! ### 4. Ostrowski's local linear convergence theorem -/

section OstrowskiConvergence

/-- **Ostrowski's Local Linear Convergence Theorem** (normed-space power-bound form): if
`F xStar = xStar`, `HasFDerivAt F L xStar`, and `‖L ^ N‖ ≤ r₁ ^ N` for `1 ≤ N` and `0 ≤ r₁ < 1`,
then for every `r > r₁` there exist `δ > 0` and `C ≥ 1` such that every `x₀ ∈ Metric.ball xStar δ`
satisfies `‖F^[j] x₀ - xStar‖ ≤ C * r ^ j * ‖x₀ - xStar‖` and `F^[j] x₀ → xStar`. -/
theorem ostrowski_local_linear_convergence_of_pow_norm_le
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : E → E} {L : E →L[𝕜] E} {xStar : E} {r₁ r : ℝ} {N : ℕ}
    (hFix : F xStar = xStar) (hDeriv : HasFDerivAt F L xStar)
    (hr₁_nonneg : 0 ≤ r₁) (hr₁_lt_one : r₁ < 1) (hr₁_lt_r : r₁ < r)
    (hN : 1 ≤ N) (hLN : ‖L ^ N‖ ≤ r₁ ^ N) :
    ∃ δ > 0, ∃ C ≥ 1, ∀ x₀ ∈ Metric.ball xStar δ,
      (∀ j : ℕ, ‖F^[j] x₀ - xStar‖ ≤ C * r ^ j * ‖x₀ - xStar‖) ∧
        Tendsto (fun j : ℕ ↦ F^[j] x₀) atTop (𝓝 xStar) := by
  let r_eff : ℝ := min r ((r₁ + 1) / 2)
  have hr₁_eff : r₁ < r_eff := lt_min hr₁_lt_r (by linarith)
  have heff_le_r : r_eff ≤ r := min_le_left _ _
  have heff_lt_one : r_eff < 1 := (min_le_right r ((r₁ + 1) / 2)).trans_lt (by linarith)
  have heff_pos : 0 < r_eff := hr₁_nonneg.trans_lt hr₁_eff
  let r_mid : ℝ := (r₁ + r_eff) / 2
  have hr₁_mid : r₁ < r_mid := by dsimp only [r_mid]; linarith
  have hmid_pos : 0 < r_mid := hr₁_nonneg.trans_lt hr₁_mid
  have hmid_eff : r_mid < r_eff := by dsimp only [r_mid]; linarith
  have hLN_mid : ‖L ^ N‖ ≤ r_mid ^ N := hLN.trans (pow_le_pow_left₀ hr₁_nonneg hr₁_mid.le N)
  let S : ℝ := ∑ k ∈ Finset.range N, (r_mid ^ k)⁻¹ * ‖L ^ k‖
  let C : ℝ := max 1 S
  have hC_ge_one : 1 ≤ C := le_max_left 1 S
  have hC_pos : 0 < C := by linarith
  have h_upper : ∀ v : E, adaptedIterNorm L r_mid N v ≤ C * ‖v‖ := fun v ↦
    (adaptedIterNorm_le_mul_norm L hmid_pos.le N v).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 S) (norm_nonneg v))
  let η : ℝ := (r_eff - r_mid) / C
  obtain ⟨δ₁, hδ₁_pos, hδ₁_bound⟩ := Metric.eventually_nhds_iff.mp
    ((hasFDerivAt_iff_isLittleO.mp hDeriv).def (div_pos (sub_pos.mpr hmid_eff) hC_pos))
  have h_step : ∀ x : E, adaptedIterNorm L r_mid N (x - xStar) < δ₁ →
      adaptedIterNorm L r_mid N (F x - xStar) ≤ r_eff * adaptedIterNorm L r_mid N (x - xStar) ∧
        adaptedIterNorm L r_mid N (F x - xStar) < δ₁ := by
    intro x hx
    have h_dist : dist x xStar < δ₁ := by
      rw [dist_eq_norm]
      exact (norm_le_adaptedIterNorm L hmid_pos.le hN _).trans_lt hx
    have h_rem : ‖F x - F xStar - L (x - xStar)‖ ≤ η * ‖x - xStar‖ := hδ₁_bound h_dist
    have h_decomp : F x - xStar = L (x - xStar) + (F x - F xStar - L (x - xStar)) := by
      rw [hFix]; abel
    have h_contr : adaptedIterNorm L r_mid N (F x - xStar) ≤
        r_eff * adaptedIterNorm L r_mid N (x - xStar) := calc
      adaptedIterNorm L r_mid N (F x - xStar)
          = adaptedIterNorm L r_mid N (L (x - xStar) + (F x - F xStar - L (x - xStar))) := by
            rw [h_decomp]
      _ ≤ adaptedIterNorm L r_mid N (L (x - xStar)) +
            adaptedIterNorm L r_mid N (F x - F xStar - L (x - xStar)) :=
        adaptedIterNorm_add_le L hmid_pos.le N _ _
      _ ≤ r_mid * adaptedIterNorm L r_mid N (x - xStar) + C * ‖F x - F xStar - L (x - xStar)‖ :=
        add_le_add (adaptedIterNorm_apply_le hmid_pos hN hLN_mid (x - xStar)) (h_upper _)
      _ ≤ r_mid * adaptedIterNorm L r_mid N (x - xStar) + C * (η * ‖x - xStar‖) :=
        add_le_add_right (mul_le_mul_of_nonneg_left h_rem hC_pos.le) _
      _ = r_mid * adaptedIterNorm L r_mid N (x - xStar) + (r_eff - r_mid) * ‖x - xStar‖ := by
        rw [← mul_assoc, mul_div_cancel₀ _ hC_pos.ne']
      _ ≤ r_mid * adaptedIterNorm L r_mid N (x - xStar) +
            (r_eff - r_mid) * adaptedIterNorm L r_mid N (x - xStar) :=
        add_le_add_right (mul_le_mul_of_nonneg_left
          (norm_le_adaptedIterNorm L hmid_pos.le hN (x - xStar)) (sub_nonneg.mpr hmid_eff.le)) _
      _ = r_eff * adaptedIterNorm L r_mid N (x - xStar) := by ring
    refine ⟨h_contr, h_contr.trans_lt ?_⟩
    calc
      r_eff * adaptedIterNorm L r_mid N (x - xStar) ≤
          1 * adaptedIterNorm L r_mid N (x - xStar) :=
        mul_le_mul_of_nonneg_right heff_lt_one.le (adaptedIterNorm_nonneg L hmid_pos.le N _)
      _ < δ₁ := by simpa using hx
  refine ⟨δ₁ / C, div_pos hδ₁_pos hC_pos, C, hC_ge_one, fun x₀ hx₀ ↦ ?_⟩
  have hx₀_an : adaptedIterNorm L r_mid N (x₀ - xStar) < δ₁ := by
    have hx₀_norm : ‖x₀ - xStar‖ < δ₁ / C := by simpa [Metric.mem_ball, dist_eq_norm] using hx₀
    exact (h_upper (x₀ - xStar)).trans_lt
      ((mul_lt_mul_of_pos_left hx₀_norm hC_pos).trans_eq (mul_div_cancel₀ δ₁ hC_pos.ne'))
  have h_iter : ∀ j : ℕ, adaptedIterNorm L r_mid N (F^[j] x₀ - xStar) < δ₁ ∧
      adaptedIterNorm L r_mid N (F^[j] x₀ - xStar) ≤
        r_eff ^ j * adaptedIterNorm L r_mid N (x₀ - xStar) := by
    intro j
    induction j with
    | zero => simp [hx₀_an]
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h_le, h_lt⟩ := h_step (F^[j] x₀) ih.1
      refine ⟨h_lt, ?_⟩
      rw [pow_succ', mul_assoc]
      exact h_le.trans (mul_le_mul_of_nonneg_left ih.2 heff_pos.le)
  have h_eff_bound : ∀ j : ℕ, ‖F^[j] x₀ - xStar‖ ≤ C * r_eff ^ j * ‖x₀ - xStar‖ := fun j ↦ calc
    ‖F^[j] x₀ - xStar‖ ≤ adaptedIterNorm L r_mid N (F^[j] x₀ - xStar) :=
      norm_le_adaptedIterNorm L hmid_pos.le hN _
    _ ≤ r_eff ^ j * adaptedIterNorm L r_mid N (x₀ - xStar) := (h_iter j).2
    _ ≤ r_eff ^ j * (C * ‖x₀ - xStar‖) :=
      mul_le_mul_of_nonneg_left (h_upper (x₀ - xStar)) (pow_nonneg heff_pos.le j)
    _ = C * r_eff ^ j * ‖x₀ - xStar‖ := by ring
  refine ⟨fun j ↦ (h_eff_bound j).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ heff_pos.le heff_le_r j) hC_pos.le)
      (norm_nonneg _)), ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one heff_pos.le heff_lt_one
  exact squeeze_zero (fun _ ↦ norm_nonneg _) h_eff_bound
    (by simpa using (hp.const_mul C).mul_const ‖x₀ - xStar‖)

/-- **Ostrowski's Local Linear Convergence Theorem on Complex Banach Spaces**: if `F xStar = xStar`,
`HasFDerivAt F L xStar`, and `spectralRadius ℂ L < 1`, then for every `ε > 0` there exist `δ > 0`
and `C ≥ 1` such that `F^[j] x₀` converges to `xStar` at rate `(spectralRadius ℂ L).toReal + ε`. -/
theorem ostrowski_complex_local_linear_convergence
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : E → E} {L : E →L[ℂ] E} {xStar : E}
    (hFix : F xStar = xStar) (hDeriv : HasFDerivAt F L xStar)
    (hρ : spectralRadius ℂ L < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ C ≥ 1, ∀ x₀ ∈ Metric.ball xStar δ,
      (∀ j : ℕ, ‖F^[j] x₀ - xStar‖ ≤
        C * ((spectralRadius ℂ L).toReal + ε) ^ j * ‖x₀ - xStar‖) ∧
        Tendsto (fun j : ℕ ↦ F^[j] x₀) atTop (𝓝 xStar) := by
  let ρ : ℝ := (spectralRadius ℂ L).toReal
  have hρ_ne_top : spectralRadius ℂ L ≠ ⊤ := ne_of_lt (hρ.trans_le le_top)
  have hρ_lt_one : ρ < 1 := by
    simpa [ρ] using (ENNReal.toReal_lt_toReal hρ_ne_top ENNReal.one_ne_top).mpr hρ
  let r_cap : ℝ := min (ρ + ε) 1
  have hρ_lt_cap : ρ < r_cap := lt_min (by linarith) hρ_lt_one
  let r₁ : ℝ := (ρ + r_cap) / 2
  have hρ_lt_r₁ : ρ < r₁ := by dsimp only [r₁]; linarith
  have hr₁_pos : 0 < r₁ := ENNReal.toReal_nonneg.trans_lt hρ_lt_r₁
  have hr₁_lt_cap : r₁ < r_cap := by dsimp only [r₁]; linarith
  have h_enn : spectralRadius ℂ L < ENNReal.ofReal r₁ := by
    rw [← ENNReal.ofReal_toReal hρ_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hr₁_pos).mpr hρ_lt_r₁
  obtain ⟨N, hN, hLN⟩ := exists_pow_norm_le_of_spectralRadius_lt hr₁_pos h_enn
  exact ostrowski_local_linear_convergence_of_pow_norm_le hFix hDeriv hr₁_pos.le
    (hr₁_lt_cap.trans_le (min_le_right _ _)) (hr₁_lt_cap.trans_le (min_le_left _ _)) hN hLN

/-- **Ostrowski's Local Linear Convergence Theorem on Real Euclidean Spaces**: if `F xStar = xStar`,
`HasFDerivAt F J.toEuclideanLin.toContinuousLinearMap xStar`, and `realMatrixSpectralRadius J < 1`,
then for every `ε > 0` there exist `δ > 0` and `C ≥ 1` such that `F^[j] x₀` converges to `xStar` at
linear rate `realMatrixSpectralRadius J + ε` on `Metric.ball xStar δ`. -/
theorem ostrowski_euclidean_local_linear_convergence
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {J : Matrix ι ι ℝ} {xStar : EuclideanSpace ℝ ι}
    (hFix : F xStar = xStar)
    (hDeriv : HasFDerivAt F J.toEuclideanLin.toContinuousLinearMap xStar)
    (hρ : realMatrixSpectralRadius J < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ C ≥ 1, ∀ x₀ ∈ Metric.ball xStar δ,
      (∀ j : ℕ, ‖F^[j] x₀ - xStar‖ ≤
        C * (realMatrixSpectralRadius J + ε) ^ j * ‖x₀ - xStar‖) ∧
        Tendsto (fun j : ℕ ↦ F^[j] x₀) atTop (𝓝 xStar) := by
  let ρ : ℝ := realMatrixSpectralRadius J
  let r_cap : ℝ := min (ρ + ε) 1
  have hρ_lt_cap : ρ < r_cap := lt_min (by linarith) hρ
  let r₁ : ℝ := (ρ + r_cap) / 2
  have hρ_lt_r₁ : ρ < r₁ := by dsimp only [r₁]; linarith
  have hr₁_pos : 0 < r₁ := (realMatrixSpectralRadius_nonneg J).trans_lt hρ_lt_r₁
  have hr₁_lt_cap : r₁ < r_cap := by dsimp only [r₁]; linarith
  obtain ⟨N, hN, hJN⟩ :=
    exists_euclidean_pow_opNorm_le_of_realMatrixSpectralRadius_lt hr₁_pos hρ_lt_r₁
  rw [toEuclideanLin_pow_toContinuousLinearMap] at hJN
  exact ostrowski_local_linear_convergence_of_pow_norm_le hFix hDeriv hr₁_pos.le
    (hr₁_lt_cap.trans_le (min_le_right _ _)) (hr₁_lt_cap.trans_le (min_le_left _ _)) hN hJN

end OstrowskiConvergence

/-! ### 5. Non-vacuity witness and unit-spectral-radius sharpness counterexample -/

section WitnessesAndSharpness

/-- Planar real skew-rotation matrix `![![0, -1/2], ![1/2, 0]]` with complexified eigenvalues
`± i / 2` and no real eigenvalues. -/
noncomputable def skewRotationHalfMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(0 : ℝ), -(1 / 2)], ![1 / 2, 0]]

/-- Planar nonlinear map `x ↦ J x + (‖x‖ ^ 2) • x` with Jacobian `skewRotationHalfMatrix` at `0`. -/
noncomputable def skewRotationCubicMap (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  skewRotationHalfMatrix.toEuclideanLin x + (‖x‖ ^ 2) • x

private theorem hasFDerivAt_norm_sq_smul_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    HasFDerivAt (fun x : E ↦ (‖x‖ ^ 2) • x) (0 : E →L[ℝ] E) 0 := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : E) (lt_min one_pos hc)] with x hx
  have hx_lt : ‖x‖ < min 1 c := by simpa [Metric.mem_ball] using hx
  have hx_one : ‖x‖ ≤ 1 := (hx_lt.trans_le (min_le_left _ _)).le
  have hx_c : ‖x‖ ≤ c := (hx_lt.trans_le (min_le_right _ _)).le
  have h_sq : ‖x‖ ^ 2 ≤ c := by nlinarith [norm_nonneg x]
  have h_lhs : ‖(‖x‖ ^ 2) • x - (‖(0 : E)‖ ^ 2) • (0 : E) - (0 : E →L[ℝ] E) (x - 0)‖ =
      ‖x‖ ^ 2 * ‖x‖ := by simp [norm_smul]
  rw [h_lhs, sub_zero]
  exact mul_le_mul_of_nonneg_right h_sq (norm_nonneg x)

private theorem hasEigenvalue_skewRotationHalfMatrix_complex (s : ℂ) (hs : s ^ 2 = -1) :
    Module.End.HasEigenvalue
      (Matrix.toLin' (skewRotationHalfMatrix.map Complex.ofReal)) (s / 2) := by
  let B : Matrix (Fin 2) (Fin 2) ℂ := skewRotationHalfMatrix.map Complex.ofReal
  let v : Fin 2 → ℂ := ![1, -s]
  have hv_ne : v ≠ 0 := fun h ↦ by have h0 := congr_fun h 0; simp [v] at h0
  have h_snd : (s / 2) * (-s) = (2 : ℂ)⁻¹ := by
    calc
      (s / 2) * (-s) = -(s ^ 2) / 2 := by ring
      _ = (2 : ℂ)⁻¹ := by rw [hs]; ring
  have hv_eq : Matrix.toLin' B v = (s / 2) • v := by
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp [B, v, skewRotationHalfMatrix, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, div_eq_mul_inv, mul_comm]
    · simpa [B, v, skewRotationHalfMatrix, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] using h_snd.symm
  exact Module.End.hasEigenvalue_of_hasEigenvector
    (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hv_eq, hv_ne⟩)

/-- Non-degenerate planar witness for Ostrowski's theorem: `skewRotationHalfMatrix` has no real
eigenvalues, complexified eigenvalues `± Complex.I / 2`, and `realMatrixSpectralRadius = 1 / 2 < 1`,
and the nonlinear map `skewRotationCubicMap` converges locally to `0` at linear rate `3 / 4`. -/
theorem ostrowski_skewRotation_finTwo_witness :
    (∀ x : ℝ, ¬ Module.End.HasEigenvalue (Matrix.toLin' skewRotationHalfMatrix) x) ∧
    Module.End.HasEigenvalue
      (Matrix.toLin' (skewRotationHalfMatrix.map Complex.ofReal)) (Complex.I / 2) ∧
    Module.End.HasEigenvalue
      (Matrix.toLin' (skewRotationHalfMatrix.map Complex.ofReal)) (-(Complex.I / 2)) ∧
    (∀ μ : ℂ,
      Module.End.HasEigenvalue (Matrix.toLin' (skewRotationHalfMatrix.map Complex.ofReal)) μ →
        μ = Complex.I / 2 ∨ μ = -(Complex.I / 2)) ∧
    realMatrixSpectralRadius skewRotationHalfMatrix = 1 / 2 ∧
    realMatrixSpectralRadius skewRotationHalfMatrix < 1 ∧
    skewRotationCubicMap 0 = 0 ∧
    skewRotationCubicMap ((2 : ℝ) • EuclideanSpace.single 0 1) ≠
      (2 : ℝ) • skewRotationCubicMap (EuclideanSpace.single 0 1) ∧
    HasFDerivAt skewRotationCubicMap
      skewRotationHalfMatrix.toEuclideanLin.toContinuousLinearMap 0 ∧
    ∃ δ > 0, ∃ C ≥ 1, ∀ x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ,
      (∀ j : ℕ, ‖skewRotationCubicMap^[j] x₀‖ ≤ C * (3 / 4 : ℝ) ^ j * ‖x₀‖) ∧
        Tendsto (fun j : ℕ ↦ skewRotationCubicMap^[j] x₀) atTop (𝓝 0) := by
  have h_no_real :
      ∀ x : ℝ, ¬ Module.End.HasEigenvalue (Matrix.toLin' skewRotationHalfMatrix) x := by
    intro x hx
    obtain ⟨v, hv⟩ := hx.exists_hasEigenvector
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hv
    obtain ⟨hv_eq, hv_ne⟩ := hv
    have h0 : -(2⁻¹ * v 1) = x * v 0 := by
      simpa [skewRotationHalfMatrix, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] using congr_fun hv_eq 0
    have h1 : 2⁻¹ * v 0 = x * v 1 := by
      simpa [skewRotationHalfMatrix, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] using congr_fun hv_eq 1
    have h_sq : (v 0) ^ 2 + (v 1) ^ 2 = 0 := calc
      (v 0) ^ 2 + (v 1) ^ 2 = 2 * ((2⁻¹ * v 0) * v 0 - (-(2⁻¹ * v 1)) * v 1) := by ring
      _ = 2 * ((x * v 1) * v 0 - (x * v 0) * v 1) := by rw [h1, h0]
      _ = 0 := by ring
    have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    exact hv_ne (funext (Fin.forall_fin_two.mpr ⟨hv0, hv1⟩))
  have h_eig_pos := hasEigenvalue_skewRotationHalfMatrix_complex Complex.I Complex.I_sq
  have h_eig_neg : Module.End.HasEigenvalue
      (Matrix.toLin' (skewRotationHalfMatrix.map Complex.ofReal)) (-(Complex.I / 2)) := by
    rw [← neg_div]
    exact hasEigenvalue_skewRotationHalfMatrix_complex (-Complex.I) (by simp [Complex.I_sq])
  have h_eig_only : ∀ μ : ℂ,
      Module.End.HasEigenvalue (Matrix.toLin' (skewRotationHalfMatrix.map Complex.ofReal)) μ →
        μ = Complex.I / 2 ∨ μ = -(Complex.I / 2) := by
    intro μ hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hv
    obtain ⟨hv_eq, hv_ne⟩ := hv
    have h0 : -((2 : ℂ)⁻¹ * v 1) = μ * v 0 := by
      simpa [skewRotationHalfMatrix, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] using congr_fun hv_eq 0
    have h1 : (2 : ℂ)⁻¹ * v 0 = μ * v 1 := by
      simpa [skewRotationHalfMatrix, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] using congr_fun hv_eq 1
    have h_quad : (μ - Complex.I / 2) * (μ + Complex.I / 2) = μ ^ 2 + 1 / 4 := by
      calc
        (μ - Complex.I / 2) * (μ + Complex.I / 2) = μ ^ 2 - Complex.I ^ 2 / 4 := by ring
        _ = μ ^ 2 + 1 / 4 := by rw [Complex.I_sq]; ring
    have h_p0 : ((μ - Complex.I / 2) * (μ + Complex.I / 2)) * v 0 = 0 := by
      rw [h_quad]
      calc
        (μ ^ 2 + 1 / 4) * v 0 = μ * (μ * v 0) + (1 / 2) * (2⁻¹ * v 0) := by ring
        _ = μ * (-(2⁻¹ * v 1)) + (1 / 2) * (μ * v 1) := by rw [← h0, ← h1]
        _ = 0 := by ring
    have h_p1 : ((μ - Complex.I / 2) * (μ + Complex.I / 2)) * v 1 = 0 := by
      rw [h_quad]
      calc
        (μ ^ 2 + 1 / 4) * v 1 = μ * (μ * v 1) - (1 / 2) * (-(2⁻¹ * v 1)) := by ring
        _ = μ * (2⁻¹ * v 0) - (1 / 2) * (μ * v 0) := by rw [← h1, ← h0]
        _ = 0 := by ring
    by_cases hfac : (μ - Complex.I / 2) * (μ + Complex.I / 2) = 0
    · exact (mul_eq_zero.mp hfac).imp sub_eq_zero.mp add_eq_zero_iff_eq_neg.mp
    · exact False.elim (hv_ne (funext (Fin.forall_fin_two.mpr
        ⟨(mul_eq_zero.mp h_p0).resolve_left hfac, (mul_eq_zero.mp h_p1).resolve_left hfac⟩)))
  have h_rho_eq : realMatrixSpectralRadius skewRotationHalfMatrix = 1 / 2 := by
    refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) ?_
    · refine realMatrixSpectralRadius_lt_of_forall_eigenvalue_lt (by linarith) fun μ hμ ↦ ?_
      rcases h_eig_only μ hμ with rfl | rfl <;> simp <;> linarith
    · have h_norm : ‖(Complex.I / 2 : ℂ)‖ = 1 / 2 := by simp
      exact h_norm ▸ norm_eigenvalue_le_realMatrixSpectralRadius h_eig_pos
  have h_rho_lt_one : realMatrixSpectralRadius skewRotationHalfMatrix < 1 := by linarith [h_rho_eq]
  have h_fix : skewRotationCubicMap 0 = 0 := by simp [skewRotationCubicMap]
  have h_nonlin : skewRotationCubicMap ((2 : ℝ) • EuclideanSpace.single 0 1) ≠
      (2 : ℝ) • skewRotationCubicMap (EuclideanSpace.single 0 1) := by
    intro h_eq
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have h0 : (2 : ℝ) = -1 := by
      simpa [skewRotationCubicMap, skewRotationHalfMatrix, e₀, he₀, norm_smul,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun (congr_arg WithLp.ofLp h_eq) 0
    norm_num at h0
  have h_fderiv : HasFDerivAt skewRotationCubicMap
      skewRotationHalfMatrix.toEuclideanLin.toContinuousLinearMap 0 := by
    have h_lin : HasFDerivAt (fun x ↦ skewRotationHalfMatrix.toEuclideanLin x)
        skewRotationHalfMatrix.toEuclideanLin.toContinuousLinearMap 0 :=
      (skewRotationHalfMatrix.toEuclideanLin.toContinuousLinearMap).hasFDerivAt
    have h_sum := h_lin.fun_add hasFDerivAt_norm_sq_smul_zero
    rw [add_zero] at h_sum
    exact h_sum
  obtain ⟨δ, hδ, C, hC, h_conv⟩ :=
    ostrowski_euclidean_local_linear_convergence h_fix h_fderiv h_rho_lt_one
      (ε := 1 / 4) (by norm_num)
  refine ⟨h_no_real, h_eig_pos, h_eig_neg, h_eig_only, h_rho_eq, h_rho_lt_one, h_fix, h_nonlin,
    h_fderiv, δ, hδ, C, hC, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨h_rate, h_lim⟩ := h_conv x₀ hx₀
  have h_34 : realMatrixSpectralRadius skewRotationHalfMatrix + 1 / 4 = 3 / 4 := by
    rw [h_rho_eq]; norm_num
  refine ⟨fun j ↦ ?_, h_lim⟩
  have hj := h_rate j
  rw [h_34, sub_zero, sub_zero] at hj
  exact hj

/-- Sharpness of `< 1` in Ostrowski's theorem: `F : ℝ → ℝ := fun x ↦ x + x ^ 2` satisfies `F 0 = 0`
and `HasDerivAt F 1 0`, yet for every `x₀ > 0` one has `x₀ ≤ F^[j] x₀` for all `j : ℕ`, so
`F^[j] x₀` does not converge to `0`. -/
theorem ostrowski_unitSpectralRadius_divergence_counterexample :
    let F : ℝ → ℝ := fun x ↦ x + x ^ 2
    F 0 = 0 ∧ HasDerivAt F 1 0 ∧
      ∀ x₀ : ℝ, 0 < x₀ →
        (∀ j : ℕ, x₀ ≤ F^[j] x₀) ∧ ¬ Tendsto (fun j : ℕ ↦ F^[j] x₀) atTop (𝓝 0) := by
  dsimp only
  refine ⟨by norm_num, ?_, fun x₀ hx₀ ↦ ?_⟩
  · have hd := (hasDerivAt_id (0 : ℝ)).fun_add ((hasDerivAt_id (0 : ℝ)).pow 2)
    have h1 : (1 : ℝ) + (2 : ℕ) * id (0 : ℝ) ^ (2 - 1) * 1 = 1 := by
      dsimp only [id]
      norm_num
    rw [h1] at hd
    exact hd
  · have h_mono : ∀ j : ℕ, x₀ ≤ (fun x : ℝ ↦ x + x ^ 2)^[j] x₀ := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        nlinarith [sq_nonneg ((fun x : ℝ ↦ x + x ^ 2)^[j] x₀)]
    refine ⟨h_mono, fun h_lim ↦ ?_⟩
    obtain ⟨j, hj⟩ := (h_lim.eventually (Iio_mem_nhds hx₀)).exists
    exact not_lt_of_ge (h_mono j) hj

end WitnessesAndSharpness

end Dynamics
