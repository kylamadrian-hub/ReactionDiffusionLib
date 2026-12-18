/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.Metzler
public import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit

import PaperLib.LinearAlgebra.Matrix.Substochastic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Irreducible Metzler Matrices, Frobenius Eigenvalue, and Semigroup Asymptotics

This module develops spectral and semigroup Perron–Frobenius theory for finite-dimensional
irreducible Metzler (essentially nonnegative) matrices, reusing
`PaperLib.LinearAlgebra.Matrix.Metzler`, `PaperLib.LinearAlgebra.Matrix.Substochastic`, and
`PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit`:

1. **Linear ODE semigroup flow & uniqueness on `[0, ∞)`**: coordinate-space differentiation of
   `t ↦ NormedSpace.exp (t • A) *ᵥ x₀` (`Matrix.MetzlerPerron.hasDerivAt_exp_smul_mulVec`),
   semigroup composition (`Matrix.MetzlerPerron.exp_smul_mulVec_add`), and forward uniqueness of
   solutions to `x'(t) = A *ᵥ x(t)` on `Set.Ici 0`
   (`Matrix.MetzlerPerron.eq_exp_smul_mulVec_of_hasDerivWithinAt`,
   `Matrix.MetzlerPerron.eq_exp_smul_mulVec_of_hasDerivAt`).
2. **Irreducible Metzler matrices**: `Matrix.IsIrreducibleMetzler`, invariance under transposition
   and scalar-identity shifts (`Matrix.isIrreducibleMetzler_add_smul_one_iff`), sufficient
   strictly-positive off-diagonal criterion (`Matrix.isIrreducibleMetzler_of_pos_offDiag`), and
   characterization by shifted primitivity
   (`Matrix.isIrreducibleMetzler_iff_exists_isPrimitive_add_smul_one`).
3. **Frobenius eigenvalue, Perron projection, and spectral gap**: the canonical shift
   `Matrix.metzlerShift`, shift-invariant dominant eigenvalue `Matrix.frobeniusEig`, strictly
   positive rank-one Perron projection `Matrix.IsIrreducibleMetzler.perronProjection`, normalized
   positive right/left eigenpair uniqueness, uniqueness among nonnegative eigenvectors, and strict
   spectral gap `μ.re < A.frobeniusEig` for all `μ ≠ A.frobeniusEig`
   (`Matrix.IsIrreducibleMetzler.re_lt_frobeniusEig_of_mem_spectrum`).
4. **Semigroup positivity and exponential convergence**: forward positivity of `exp (t • A) *ᵥ x₀`
   for general Metzler matrices (`Matrix.IsMetzler.exp_smul_mulVec_pos`), entrywise strict
   positivity of `NormedSpace.exp (t • A)` for `t > 0`
   (`Matrix.IsIrreducibleMetzler.exp_smul_pos`), and semigroup Perron–Frobenius convergence
   `Tendsto (fun t ↦ Real.exp (-(A.frobeniusEig * t)) • NormedSpace.exp (t • A)) atTop
   (𝓝 hA.perronProjection)` (`Matrix.IsIrreducibleMetzler.tendsto_exp_neg_smul_exp`).
5. **Concrete `Fin 2` witnesses**: a negative-diagonal `2 × 2` irreducible Metzler matrix with
   exact Frobenius eigenvalue `-1` and Perron projection `![![1/3, 2/3], ![1/3, 2/3]]`, and the
   identity matrix sharpness witness refuting both irreducibility and convergence to a strictly
   positive rank-one limit.

## Main declarations

* `Matrix.MetzlerPerron.hasDerivAt_exp_smul_mulVec`,
  `Matrix.MetzlerPerron.eq_exp_smul_mulVec_of_hasDerivWithinAt`,
  `Matrix.MetzlerPerron.eq_exp_smul_mulVec_of_hasDerivAt`,
  `Matrix.MetzlerPerron.exp_smul_mulVec_add`.
* `Matrix.IsIrreducibleMetzler`, `Matrix.isIrreducibleMetzler_def`,
  `Matrix.isIrreducibleMetzler_iff`, `Matrix.IsIrreducibleMetzler.isMetzler`,
  `Matrix.IsIrreducibleMetzler.transpose`, `Matrix.isIrreducibleMetzler_transpose_iff`,
  `Matrix.isIrreducibleMetzler_add_smul_one_iff`,
  `Matrix.isIrreducibleMetzler_smul_one_add_iff`,
  `Matrix.isIrreducibleMetzler_of_pos_offDiag`,
  `Matrix.IsIrreducibleMetzler.isPrimitive_add_smul_one`,
  `Matrix.isIrreducibleMetzler_iff_exists_isPrimitive_add_smul_one`.
* `Matrix.metzlerShift`, `Matrix.metzlerShift_def`, `Matrix.frobeniusEig`,
  `Matrix.frobeniusEig_def`, `Matrix.IsIrreducibleMetzler.perronProjection`,
  `Matrix.IsIrreducibleMetzler.perronProjection_def`,
  `Matrix.IsIrreducibleMetzler.perronRoot_sub_eq_frobeniusEig`,
  `Matrix.IsIrreducibleMetzler.frobeniusEig_add_smul_one`,
  `Matrix.IsIrreducibleMetzler.exists_normalized_perron_eigenvectors`,
  `Matrix.IsIrreducibleMetzler.vecMulVec_eq_perronProjection`,
  `Matrix.IsIrreducibleMetzler.perronProjection_pos`,
  `Matrix.IsIrreducibleMetzler.perronProjection_mul_self`,
  `Matrix.IsIrreducibleMetzler.mul_perronProjection`,
  `Matrix.IsIrreducibleMetzler.perronProjection_mul`,
  `Matrix.IsIrreducibleMetzler.transpose_perronProjection`,
  `Matrix.IsIrreducibleMetzler.frobeniusEig_transpose`,
  `Matrix.IsIrreducibleMetzler.frobeniusEig_eq_of_mulVec_eq_smul`,
  `Matrix.IsIrreducibleMetzler.frobeniusEig_mem_spectrum`,
  `Matrix.IsIrreducibleMetzler.re_lt_frobeniusEig_of_mem_spectrum`.
* `Matrix.IsMetzler.exp_smul_diag_pos`, `Matrix.IsMetzler.exp_smul_mulVec_pos`,
  `Matrix.IsIrreducibleMetzler.exp_smul_pos`,
  `Matrix.IsIrreducibleMetzler.exp_smul_mulVec_pos`,
  `Matrix.IsIrreducibleMetzler.tendsto_exp_neg_smul_exp`,
  `Matrix.IsIrreducibleMetzler.tendsto_exp_neg_smul_exp_mulVec`.
* `Matrix.finTwoIrreducibleMetzlerNegDiag`, `Matrix.finTwoIrreducibleMetzlerNegDiag_properties`,
  `Matrix.identity_fin_two_metzler_sharpness`.
-/

@[expose] public section

open Filter Set
open scoped Matrix Topology

namespace Matrix

/-! ### 1. Linear matrix-exponential semigroup flow and uniqueness on `[0, ∞)` -/

section LinearFlow

namespace MetzlerPerron

variable {n : Type*} [Fintype n] [DecidableEq n]

private noncomputable def endCLM : Matrix n n ℝ ≃ₐ[ℝ] ((n → ℝ) →L[ℝ] (n → ℝ)) where
  toFun A := (Matrix.toLin' A).toContinuousLinearMap
  invFun T := LinearMap.toMatrix' T.toLinearMap
  left_inv A := LinearMap.toMatrix'_toLin' A
  right_inv T := by
    ext x i
    change (Matrix.toLin' (LinearMap.toMatrix' T.toLinearMap) x) i = T x i
    rw [Matrix.toLin'_toMatrix']
    rfl
  map_mul' A B := by
    ext x i
    change (Matrix.toLin' (A * B) x) i = (Matrix.toLin' A (Matrix.toLin' B x)) i
    rw [Matrix.toLin'_mul]
    rfl
  map_add' A B := by
    ext x i
    change (Matrix.toLin' (A + B) x) i = (Matrix.toLin' A x) i + (Matrix.toLin' B x) i
    simp
  commutes' c := by
    ext x i
    change (Matrix.toLin' (algebraMap ℝ (Matrix n n ℝ) c) x) i =
      (algebraMap ℝ ((n → ℝ) →L[ℝ] (n → ℝ)) c x) i
    simp [Algebra.algebraMap_eq_smul_one]

private lemma endCLM_apply_single (A : Matrix n n ℝ) (i j : n) :
    endCLM A (Pi.single j 1) i = A i j := by
  change (A *ᵥ Pi.single j 1) i = A i j
  rw [Matrix.mulVec_single_one]
  rfl

private lemma endCLM_symm_continuous : Continuous (endCLM (n := n)).symm := by
  refine continuous_matrix fun i j ↦ ?_
  have h : (fun T : (n → ℝ) →L[ℝ] (n → ℝ) ↦ (endCLM (n := n)).symm T i j) =
      fun T ↦ T (Pi.single j 1) i := by
    funext T
    rw [← endCLM_apply_single ((endCLM (n := n)).symm T) i j, AlgEquiv.apply_symm_apply]
  rw [h]
  exact (continuous_apply i).comp (ContinuousLinearMap.apply ℝ (n → ℝ) (Pi.single j 1)).continuous

private lemma endCLM_hasSum_exp (A : Matrix n n ℝ) :
    HasSum (fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹) • A ^ m) (NormedSpace.exp A) := by
  rw [NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  have hsum_end : Summable (fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹) • (endCLM A) ^ m) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_summable (𝕂 := ℝ) (endCLM A)
  have hhas_end : HasSum (fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹) • (endCLM A) ^ m)
      (NormedSpace.exp (endCLM A)) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact hsum_end.hasSum
  have h := hhas_end.map (endCLM (n := n)).symm.toAddMonoidHom endCLM_symm_continuous
  have heq : (endCLM (n := n)).symm (NormedSpace.exp (endCLM A)) =
      ∑' m : ℕ, ((m.factorial : ℝ)⁻¹) • A ^ m := by
    have hts : HasSum (fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹) • A ^ m)
        ((endCLM (n := n)).symm (∑' m : ℕ, ((m.factorial : ℝ)⁻¹) • (endCLM A) ^ m)) := by
      have h' := hsum_end.hasSum.map (endCLM (n := n)).symm.toAddMonoidHom endCLM_symm_continuous
      simpa [Function.comp_def, map_smul, map_pow] using h'
    rw [hhas_end.tsum_eq] at hts
    exact hts.tsum_eq.symm
  simpa [Function.comp_def, map_smul, map_pow, heq] using h

private lemma endCLM_map_exp (A : Matrix n n ℝ) :
    endCLM (NormedSpace.exp A) = NormedSpace.exp (endCLM A) := by
  rw [NormedSpace.exp_eq_tsum ℝ, NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  have hsum_end : Summable (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (endCLM A) ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_summable (𝕂 := ℝ) (endCLM A)
  have hhas_mat : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • A ^ k)
      ((endCLM (n := n)).symm (∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • (endCLM A) ^ k)) := by
    have h := hsum_end.hasSum.map (endCLM (n := n)).symm.toAddMonoidHom endCLM_symm_continuous
    simpa [Function.comp_def, map_smul, map_pow] using h
  rw [hhas_mat.tsum_eq, AlgEquiv.apply_symm_apply]

private lemma exp_smul_mulVec_eq_endCLM (A : Matrix n n ℝ) (t : ℝ) (x : n → ℝ) :
    NormedSpace.exp (t • A) *ᵥ x = NormedSpace.exp (t • endCLM A) x := by
  rw [← map_smul, ← endCLM_map_exp]
  rfl

/-- Derivative of the linear matrix-exponential trajectory `s ↦ NormedSpace.exp (s • A) *ᵥ x₀`
equals `A *ᵥ (NormedSpace.exp (t • A) *ᵥ x₀)`. -/
theorem hasDerivAt_exp_smul_mulVec (A : Matrix n n ℝ) (x₀ : n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) *ᵥ x₀)
      (A *ᵥ (NormedSpace.exp (t • A) *ᵥ x₀)) t := by
  have hderiv_end : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • endCLM A))
      (NormedSpace.exp (t • endCLM A) * endCLM A) t :=
    hasDerivAt_exp_smul_const (endCLM A) t
  have hfun : (fun s : ℝ ↦ NormedSpace.exp (s • A) *ᵥ x₀) =
      fun s : ℝ ↦ NormedSpace.exp (s • endCLM A) x₀ := by
    funext s
    exact exp_smul_mulVec_eq_endCLM A s x₀
  have hcomm : Commute (endCLM A) (NormedSpace.exp (t • endCLM A)) :=
    ((Commute.refl (endCLM A)).smul_right t).exp_right
  have hval : (NormedSpace.exp (t • endCLM A) * endCLM A) x₀ =
      A *ᵥ (NormedSpace.exp (t • A) *ᵥ x₀) := by
    rw [← hcomm.eq]
    change (endCLM A) (NormedSpace.exp (t • endCLM A) x₀) = A *ᵥ (NormedSpace.exp (t • A) *ᵥ x₀)
    rw [← exp_smul_mulVec_eq_endCLM]
    rfl
  rw [hfun, ← hval]
  simpa using hderiv_end.clm_apply (hasDerivAt_const t x₀)

/-- Semigroup property of the linear matrix-exponential flow on `n → ℝ`. -/
theorem exp_smul_mulVec_add (A : Matrix n n ℝ) (s t : ℝ) (x : n → ℝ) :
    NormedSpace.exp ((s + t) • A) *ᵥ x =
      NormedSpace.exp (s • A) *ᵥ (NormedSpace.exp (t • A) *ᵥ x) := by
  have hcomm : Commute (s • A) (t • A) := ((Commute.refl A).smul_left s).smul_right t
  rw [add_smul, Matrix.exp_add_of_commute _ _ hcomm, Matrix.mulVec_mulVec]

/-- **Forward uniqueness for autonomous linear matrix ODEs**: any curve `x : ℝ → n → ℝ` with
`x 0 = x₀` satisfying `HasDerivWithinAt x (A *ᵥ x t) (Set.Ici 0) t` for all `t ≥ 0` agrees with
`NormedSpace.exp (t • A) *ᵥ x₀` for every `t ≥ 0`. -/
theorem eq_exp_smul_mulVec_of_hasDerivWithinAt {A : Matrix n n ℝ} {x₀ : n → ℝ}
    {x : ℝ → n → ℝ} (hx0 : x 0 = x₀)
    (hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (A *ᵥ x t) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    x t = NormedSpace.exp (t • A) *ᵥ x₀ := by
  let g : ℝ → (n → ℝ) := fun s ↦ NormedSpace.exp ((-s) • A) *ᵥ x s
  have hg_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g 0 (Set.Ici 0) s := by
    intro s hs
    have hF : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-u) • endCLM A))
        (- (NormedSpace.exp ((-s) • endCLM A) * endCLM A)) s := by
      have hcomp := (hasDerivAt_exp_smul_const (endCLM A) (-s)).scomp s
        (hasDerivAt_id s).neg
      simpa [Function.comp_def, smul_neg, neg_smul] using hcomp
    have hg_eq : g = fun u : ℝ ↦ NormedSpace.exp ((-u) • endCLM A) (x u) := by
      funext u
      exact exp_smul_mulVec_eq_endCLM A (-u) (x u)
    rw [hg_eq]
    have hmul := hF.hasDerivWithinAt.clm_apply (hderiv s hs)
    have hzero : (- (NormedSpace.exp ((-s) • endCLM A) * endCLM A)) (x s) +
        NormedSpace.exp ((-s) • endCLM A) (A *ᵥ x s) = 0 := by
      change (-(NormedSpace.exp ((-s) • endCLM A) (endCLM A (x s)))) +
        NormedSpace.exp ((-s) • endCLM A) (endCLM A (x s)) = 0
      exact neg_add_cancel _
    rwa [hzero] at hmul
  have hg_diff : DifferentiableOn ℝ g (Set.Ici 0) := fun s hs ↦
    (hg_deriv s hs).differentiableWithinAt
  have hg_fderiv0 : ∀ s ∈ Set.Ici (0 : ℝ), fderivWithin ℝ g (Set.Ici 0) s = 0 := by
    intro s hs
    have hfd := (hg_deriv s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 s hs)
    simpa using hfd
  have hg_const : g t = g 0 :=
    (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero hg_diff hg_fderiv0 ht Set.self_mem_Ici
  have hg0 : g 0 = x₀ := by
    simp [g, hx0, NormedSpace.exp_zero]
  have heq : NormedSpace.exp ((-t) • A) *ᵥ x t = x₀ := hg_const.trans hg0
  have hleft := congrArg (NormedSpace.exp (t • A) *ᵥ ·) heq
  rw [Matrix.mulVec_mulVec] at hleft
  have hcomm : Commute (t • A) ((-t) • A) := ((Commute.refl A).smul_left t).smul_right (-t)
  rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, add_neg_cancel, zero_smul,
    NormedSpace.exp_zero, Matrix.one_mulVec] at hleft
  exact hleft

/-- Forward uniqueness for solutions of `HasDerivAt x (A *ᵥ x t) t` on `t ≥ 0`. -/
theorem eq_exp_smul_mulVec_of_hasDerivAt {A : Matrix n n ℝ} {x₀ : n → ℝ} {x : ℝ → n → ℝ}
    (hx0 : x 0 = x₀) (hderiv : ∀ t ≥ (0 : ℝ), HasDerivAt x (A *ᵥ x t) t)
    {t : ℝ} (ht : 0 ≤ t) :
    x t = NormedSpace.exp (t • A) *ᵥ x₀ :=
  eq_exp_smul_mulVec_of_hasDerivWithinAt hx0 (fun s hs ↦ (hderiv s hs).hasDerivWithinAt) ht

end MetzlerPerron

end LinearFlow

/-! ### 2. Irreducible Metzler matrices and shifted primitivity -/

section IrreducibleMetzlerDefs

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [LinearOrder R]

/-- A square matrix `A : Matrix n n R` is an **irreducible Metzler matrix** if `A` is Metzler
(`∀ i j, i ≠ j → 0 ≤ A i j`) and there exist a scalar `r : R` and a positive integer `k > 0` such
that every entry of `(r • 1 + A) ^ k` is strictly positive. -/
def IsIrreducibleMetzler (A : Matrix n n R) : Prop :=
  A.IsMetzler ∧ ∃ r : R, ∃ k : ℕ, 0 < k ∧ ∀ i j, 0 < ((r • (1 : Matrix n n R) + A) ^ k) i j

/-- Definitional expansion of `Matrix.IsIrreducibleMetzler`. -/
theorem isIrreducibleMetzler_def (A : Matrix n n R) :
    A.IsIrreducibleMetzler ↔
      A.IsMetzler ∧
        ∃ r : R, ∃ k : ℕ, 0 < k ∧ ∀ i j, 0 < ((r • (1 : Matrix n n R) + A) ^ k) i j :=
  Iff.rfl

/-- Characterization of `Matrix.IsIrreducibleMetzler`. -/
@[grind =]
theorem isIrreducibleMetzler_iff {A : Matrix n n R} :
    A.IsIrreducibleMetzler ↔
      A.IsMetzler ∧
        ∃ r : R, ∃ k : ℕ, 0 < k ∧ ∀ i j, 0 < ((r • (1 : Matrix n n R) + A) ^ k) i j :=
  Iff.rfl

/-- An irreducible Metzler matrix is Metzler. -/
theorem IsIrreducibleMetzler.isMetzler {A : Matrix n n R} (hA : A.IsIrreducibleMetzler) :
    A.IsMetzler :=
  hA.1

/-- Transposition preserves the irreducible Metzler property. -/
theorem IsIrreducibleMetzler.transpose {A : Matrix n n R} (hA : A.IsIrreducibleMetzler) :
    Aᵀ.IsIrreducibleMetzler := by
  obtain ⟨hM, r, k, hk, hpos⟩ := hA
  refine ⟨hM.transpose, r, k, hk, fun i j ↦ ?_⟩
  have htr : r • (1 : Matrix n n R) + Aᵀ = (r • (1 : Matrix n n R) + A)ᵀ := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Ne.symm hab]
  rw [htr, ← Matrix.transpose_pow, Matrix.transpose_apply]
  exact hpos j i

/-- Irreducible Metzler property is invariant under transposition. -/
@[simp, grind =]
theorem isIrreducibleMetzler_transpose_iff {A : Matrix n n R} :
    Aᵀ.IsIrreducibleMetzler ↔ A.IsIrreducibleMetzler :=
  ⟨fun h ↦ by simpa using h.transpose, IsIrreducibleMetzler.transpose⟩

/-- Adding an arbitrary scalar multiple of the identity leaves `IsIrreducibleMetzler` invariant. -/
@[simp, grind =]
theorem isIrreducibleMetzler_add_smul_one_iff (A : Matrix n n R) (c : R) :
    (A + c • (1 : Matrix n n R)).IsIrreducibleMetzler ↔ A.IsIrreducibleMetzler := by
  rw [isIrreducibleMetzler_iff, isIrreducibleMetzler_iff, isMetzler_add_smul_one_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨r, k, hk, hpos⟩
    refine ⟨r + c, k, hk, fun i j ↦ ?_⟩
    have heq : (r + c) • (1 : Matrix n n R) + A = r • 1 + (A + c • 1) := by
      rw [add_smul, add_assoc]
      congr 1
      exact add_comm _ _
    rw [heq]
    exact hpos i j
  · rintro ⟨r, k, hk, hpos⟩
    refine ⟨r - c, k, hk, fun i j ↦ ?_⟩
    have heq : (r - c) • (1 : Matrix n n R) + (A + c • 1) = r • 1 + A := by
      ext a b
      simp [sub_eq_add_neg]
      ring
    rw [heq]
    exact hpos i j

/-- Left-adding an arbitrary scalar multiple of the identity leaves `IsIrreducibleMetzler`
invariant. -/
@[simp, grind =]
theorem isIrreducibleMetzler_smul_one_add_iff (A : Matrix n n R) (c : R) :
    (c • (1 : Matrix n n R) + A).IsIrreducibleMetzler ↔ A.IsIrreducibleMetzler := by
  rw [add_comm, isIrreducibleMetzler_add_smul_one_iff]

end IrreducibleMetzlerDefs

section IrreducibleMetzlerShift

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [LinearOrder R]
  [IsStrictOrderedRing R]

/-- Any square matrix with all off-diagonal entries strictly positive is irreducible Metzler. -/
theorem isIrreducibleMetzler_of_pos_offDiag {A : Matrix n n R}
    (hpos : ∀ i j, i ≠ j → 0 < A i j) : A.IsIrreducibleMetzler := by
  refine ⟨fun i j hij ↦ (hpos i j hij).le, 1 + ∑ l : n, max (-A l l) 0, 1, Nat.one_pos,
    fun i j ↦ ?_⟩
  rw [pow_one]
  by_cases hij : i = j
  · subst hij
    have hterm : -A i i ≤ ∑ l : n, max (-A l l) 0 :=
      (le_max_left _ _).trans <|
        Finset.single_le_sum (fun l _ ↦ le_max_right (-A l l) 0) (Finset.mem_univ i)
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    linarith [zero_lt_one (α := R)]
  · simp [hij, hpos i j hij]

/-- Shifting an irreducible Metzler matrix `A` by `α • 1` so that `B = A + α • 1` is entrywise
nonnegative with strictly positive diagonal yields a **primitive** matrix `B`. -/
theorem IsIrreducibleMetzler.isPrimitive_add_smul_one {A : Matrix n n R}
    (hA : A.IsIrreducibleMetzler) {α : R} (hnn : (A + α • (1 : Matrix n n R)).IsEntrywiseNonneg)
    (hdiag : ∀ i, 0 < (A + α • (1 : Matrix n n R)) i i) :
    (A + α • (1 : Matrix n n R)).IsPrimitive := by
  let B : Matrix n n R := A + α • (1 : Matrix n n R)
  have hBnn : ∀ i j, 0 ≤ B i j := hnn.apply
  rcases isEmpty_or_nonempty n with hempty | hne
  · refine ⟨hBnn, 1, Nat.one_pos, fun i _ ↦ IsEmpty.elim hempty i⟩
  · have hirr : B.IsIrreducible := by
      rw [isIrreducible_iff_forall_hasAccess hBnn]
      intro i j
      obtain ⟨_, r, k, _, hrk⟩ := hA
      have hcomm : Commute B ((r - α) • (1 : Matrix n n R)) :=
        (Commute.one_right B).smul_right (r - α)
      have hsplit : r • (1 : Matrix n n R) + A = B + (r - α) • (1 : Matrix n n R) := by
        ext a b
        simp only [B, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      have hpow : (r • (1 : Matrix n n R) + A) ^ k =
          ∑ m ∈ Finset.range (k + 1),
            ((r - α) ^ (k - m) * (k.choose m : R)) • (B ^ m) := by
        rw [hsplit, hcomm.add_pow]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have h1pow : ((r - α) • (1 : Matrix n n R)) ^ (k - m) =
            ((r - α) ^ (k - m)) • (1 : Matrix n n R) := by
          rw [smul_pow, one_pow]
        rw [h1pow, Matrix.mul_smul, Matrix.mul_one, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul R,
          smul_smul, mul_comm]
      have hex_ne : ∃ m ∈ Finset.range (k + 1), (B ^ m) i j ≠ 0 := by
        by_contra hall
        push Not at hall
        have hzero : ((r • (1 : Matrix n n R) + A) ^ k) i j = 0 := by
          rw [hpow, Matrix.sum_apply]
          exact Finset.sum_eq_zero fun m hm ↦ by simp [hall m hm]
        exact (hrk i j).ne' hzero
      obtain ⟨m, _, hm_ne⟩ := hex_ne
      have hm_pos : 0 < (B ^ m) i j :=
        lt_of_le_of_ne (pow_apply_nonneg hBnn m i j) hm_ne.symm
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · have hij : i = j := by
          by_contra hne_ij
          simp [pow_zero, hne_ij] at hm_pos
        subst hij
        exact ⟨1, Nat.one_pos, by simpa [B] using hdiag i⟩
      · exact ⟨m, hm0, hm_pos⟩
    obtain ⟨i₀⟩ := hne
    exact isPrimitive_of_isIrreducible_of_pos_diag hirr ⟨i₀, hdiag i₀⟩

/-- Exact characterization of `IsIrreducibleMetzler`: `A` is irreducible Metzler if and only if
some scalar-identity shift `A + α • 1` is primitive. -/
theorem isIrreducibleMetzler_iff_exists_isPrimitive_add_smul_one (A : Matrix n n R) :
    A.IsIrreducibleMetzler ↔ ∃ α : R, (A + α • (1 : Matrix n n R)).IsPrimitive := by
  constructor
  · intro hA
    let α : R := 1 + ∑ l : n, max (-A l l) 0
    have hdiag : ∀ i, 0 < (A + α • (1 : Matrix n n R)) i i := by
      intro i
      have hterm : -A i i ≤ ∑ l : n, max (-A l l) 0 :=
        (le_max_left _ _).trans <|
          Finset.single_le_sum (fun l _ ↦ le_max_right (-A l l) 0) (Finset.mem_univ i)
      simp only [α, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      linarith [zero_lt_one (α := R)]
    have hnn : (A + α • (1 : Matrix n n R)).IsEntrywiseNonneg := by
      intro i j
      by_cases hij : i = j
      · subst hij; exact (hdiag i).le
      · simpa [hij] using hA.isMetzler.offDiag hij
    exact ⟨α, hA.isPrimitive_add_smul_one hnn hdiag⟩
  · rintro ⟨α, hP⟩
    have hM : A.IsMetzler :=
      (isMetzler_add_smul_one_iff A α).mp (IsEntrywiseNonneg.isMetzler fun i j ↦ hP.nonneg i j)
    obtain ⟨_, k, hk, hpos⟩ := hP
    refine ⟨hM, α, k, hk, fun i j ↦ ?_⟩
    simpa [add_comm] using hpos i j

end IrreducibleMetzlerShift

/-! ### 3. Canonical shift, Frobenius eigenvalue, Perron projection, and spectral gap -/

section SpectralTheory

variable {n : Type*} [Fintype n]

/-- Canonical positive shift `1 + ∑ i, max (-A i i) 0` ensuring `A + A.metzlerShift • 1` is
entrywise nonnegative with diagonal entries at least `1` whenever `A` is Metzler. -/
noncomputable def metzlerShift (A : Matrix n n ℝ) : ℝ :=
  1 + ∑ i : n, max (-A i i) 0

theorem metzlerShift_def (A : Matrix n n ℝ) :
    A.metzlerShift = 1 + ∑ i : n, max (-A i i) 0 := rfl

/-- The canonical Metzler shift `A.metzlerShift` is at least `1`. -/
theorem one_le_metzlerShift (A : Matrix n n ℝ) : 1 ≤ A.metzlerShift := by
  rw [metzlerShift_def]
  have hsum : 0 ≤ ∑ i : n, max (-A i i) 0 := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  linarith

/-- The canonical Metzler shift `A.metzlerShift` is strictly positive. -/
theorem metzlerShift_pos (A : Matrix n n ℝ) : 0 < A.metzlerShift :=
  lt_of_lt_of_le zero_lt_one (one_le_metzlerShift A)

variable [DecidableEq n]

/-- Every diagonal entry of `A + A.metzlerShift • 1` is at least `1`. -/
theorem one_le_add_metzlerShift_smul_one_diag (A : Matrix n n ℝ) (i : n) :
    1 ≤ (A + A.metzlerShift • (1 : Matrix n n ℝ)) i i := by
  have hterm : -A i i ≤ ∑ l : n, max (-A l l) 0 :=
    (le_max_left _ _).trans <|
      Finset.single_le_sum (fun l _ ↦ le_max_right (-A l l) 0) (Finset.mem_univ i)
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    metzlerShift_def]
  linarith

/-- Whenever `A` is Metzler, `A + A.metzlerShift • 1` is entrywise nonnegative. -/
theorem IsMetzler.isEntrywiseNonneg_add_metzlerShift_smul_one {A : Matrix n n ℝ}
    (hA : A.IsMetzler) : (A + A.metzlerShift • (1 : Matrix n n ℝ)).IsEntrywiseNonneg := by
  intro i j
  by_cases hij : i = j
  · subst hij; exact zero_le_one.trans (one_le_add_metzlerShift_smul_one_diag A i)
  · simpa [hij] using hA.offDiag hij

/-- Whenever `A` is irreducible Metzler, `A + A.metzlerShift • 1` is primitive. -/
theorem IsIrreducibleMetzler.isPrimitive_add_metzlerShift {A : Matrix n n ℝ}
    (hA : A.IsIrreducibleMetzler) :
    (A + A.metzlerShift • (1 : Matrix n n ℝ)).IsPrimitive :=
  hA.isPrimitive_add_smul_one hA.isMetzler.isEntrywiseNonneg_add_metzlerShift_smul_one
    fun i ↦ lt_of_lt_of_le zero_lt_one (one_le_add_metzlerShift_smul_one_diag A i)

/-- The **Frobenius eigenvalue** of a real matrix `A`, defined via its canonical nonnegative shift
as `(A + A.metzlerShift • 1).perronRoot - A.metzlerShift`. -/
noncomputable def frobeniusEig (A : Matrix n n ℝ) : ℝ :=
  (A + A.metzlerShift • (1 : Matrix n n ℝ)).perronRoot - A.metzlerShift

theorem frobeniusEig_def (A : Matrix n n ℝ) :
    A.frobeniusEig = (A + A.metzlerShift • (1 : Matrix n n ℝ)).perronRoot - A.metzlerShift := rfl

section NonemptyReal

variable [Nonempty n]

/-- The **Perron projection** of an irreducible Metzler matrix `A` on a nonempty finite index type,
defined as the canonical rank-one Perron projection of the primitive matrix
`A + A.metzlerShift • 1`. -/
noncomputable def IsIrreducibleMetzler.perronProjection {A : Matrix n n ℝ}
    (hA : A.IsIrreducibleMetzler) : Matrix n n ℝ :=
  hA.isPrimitive_add_metzlerShift.isIrreducible.perronProjection

theorem IsIrreducibleMetzler.perronProjection_def {A : Matrix n n ℝ}
    (hA : A.IsIrreducibleMetzler) :
    hA.perronProjection = hA.isPrimitive_add_metzlerShift.isIrreducible.perronProjection := rfl

/-- Shift invariance of `Matrix.frobeniusEig`: for ANY `β` such that `B = A + β • 1` is
irreducible, `B.perronRoot - β = A.frobeniusEig`. -/
theorem IsIrreducibleMetzler.perronRoot_sub_eq_frobeniusEig {A : Matrix n n ℝ}
    (hA : A.IsIrreducibleMetzler) {β : ℝ} (hB : (A + β • (1 : Matrix n n ℝ)).IsIrreducible) :
    (A + β • (1 : Matrix n n ℝ)).perronRoot - β = A.frobeniusEig := by
  let α := A.metzlerShift
  let B₀ := A + α • (1 : Matrix n n ℝ)
  let B := A + β • (1 : Matrix n n ℝ)
  obtain ⟨r₀, _, hr₀_eq, v, _, hv, _, hB₀v, _, _⟩ :=
    hA.isPrimitive_add_metzlerShift.isIrreducible.exists_normalized_perron_eigenvectors
  have hBv : B *ᵥ v = (r₀ - α + β) • v := by
    calc B *ᵥ v = (B₀ + (β - α) • (1 : Matrix n n ℝ)) *ᵥ v := by
          congr 1; ext a b; simp [B, B₀, sub_eq_add_neg]; ring
      _ = B₀ *ᵥ v + (β - α) • v := by rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = r₀ • v + (β - α) • v := by rw [hB₀v]
      _ = (r₀ - α + β) • v := by rw [← add_smul]; congr 1; ring
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hnn_val : 0 ≤ r₀ - α + β := by
    have hprod : 0 ≤ (B *ᵥ v) i₀ := by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hB.nonneg i₀ j) (hv j).le
    rw [hBv, Pi.smul_apply, smul_eq_mul] at hprod
    exact nonneg_of_mul_nonneg_left hprod (hv i₀)
  have hper := perronRoot_eq_of_isIrreducible_mulVec hB hnn_val hv hBv
  rw [hper, frobeniusEig_def, ← hr₀_eq]
  change (r₀ - α + β) - β = r₀ - α
  ring

/-- Translation law for `Matrix.frobeniusEig`: `(A + c • 1).frobeniusEig = A.frobeniusEig + c`. -/
@[simp, grind =]
theorem IsIrreducibleMetzler.frobeniusEig_add_smul_one {A : Matrix n n ℝ}
    (hA : A.IsIrreducibleMetzler) (c : ℝ) :
    (A + c • (1 : Matrix n n ℝ)).frobeniusEig = A.frobeniusEig + c := by
  have hAc : (A + c • (1 : Matrix n n ℝ)).IsIrreducibleMetzler :=
    (isIrreducibleMetzler_add_smul_one_iff A c).mpr hA
  have hirr : ((A + c • (1 : Matrix n n ℝ)) + (A.metzlerShift - c) • 1).IsIrreducible := by
    have heq : (A + c • (1 : Matrix n n ℝ)) + (A.metzlerShift - c) • 1 =
        A + A.metzlerShift • 1 := by
      ext a b; simp [sub_eq_add_neg]; ring
    rw [heq]
    exact hA.isPrimitive_add_metzlerShift.isIrreducible
  have hsub := hAc.perronRoot_sub_eq_frobeniusEig hirr
  have heq : (A + c • (1 : Matrix n n ℝ)) + (A.metzlerShift - c) • 1 = A + A.metzlerShift • 1 := by
    ext a b; simp [sub_eq_add_neg]; ring
  rw [heq] at hsub
  have hfrobA : A.frobeniusEig =
      (A + A.metzlerShift • (1 : Matrix n n ℝ)).perronRoot - A.metzlerShift :=
    frobeniusEig_def A
  linarith

/-- Normalized strictly positive right and left Frobenius eigenvectors `v, w` realizing
`hA.perronProjection = vecMulVec v w`. -/
theorem IsIrreducibleMetzler.exists_normalized_perron_eigenvectors {A : Matrix n n ℝ}
    (hA : A.IsIrreducibleMetzler) :
    ∃ v w : n → ℝ, (∀ i, 0 < v i) ∧ (∀ i, 0 < w i) ∧ w ⬝ᵥ v = 1 ∧
      A *ᵥ v = A.frobeniusEig • v ∧ Aᵀ *ᵥ w = A.frobeniusEig • w ∧
      vecMulVec v w = hA.perronProjection := by
  let α := A.metzlerShift
  let B := A + α • (1 : Matrix n n ℝ)
  have hirr := hA.isPrimitive_add_metzlerShift.isIrreducible
  obtain ⟨r, _, hr_eq, v, w, hv, hw, hBv, hBw, hwv⟩ := hirr.exists_normalized_perron_eigenvectors
  have hAv : A *ᵥ v = A.frobeniusEig • v := by
    have hshift : A = B + (-α) • (1 : Matrix n n ℝ) := by
      ext a b; simp [B]
    calc A *ᵥ v = B *ᵥ v + (-α) • v := by
          rw [hshift, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = r • v + (-α) • v := by rw [hBv]
      _ = (r - α) • v := by rw [← add_smul, sub_eq_add_neg]
      _ = A.frobeniusEig • v := by rw [frobeniusEig_def, ← hr_eq]
  have hAw : Aᵀ *ᵥ w = A.frobeniusEig • w := by
    have hshift : Aᵀ = Bᵀ + (-α) • (1 : Matrix n n ℝ) := by
      ext a b; simp [B]
    calc Aᵀ *ᵥ w = Bᵀ *ᵥ w + (-α) • w := by
          rw [hshift, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = r • w + (-α) • w := by rw [hBw]
      _ = (r - α) • w := by rw [← add_smul, sub_eq_add_neg]
      _ = A.frobeniusEig • w := by rw [frobeniusEig_def, ← hr_eq]
  refine ⟨v, w, hv, hw, hwv, hAv, hAw, ?_⟩
  rw [perronProjection_def]
  exact hirr.vecMulVec_eq_perronProjection hv hw hBv hBw hwv

/-- Any strictly positive right and left eigenvectors `(v, w)` of `A` normalized by `w ⬝ᵥ v = 1`
realize `hA.perronProjection = vecMulVec v w`. -/
theorem IsIrreducibleMetzler.vecMulVec_eq_perronProjection {A : Matrix n n ℝ}
    (hA : A.IsIrreducibleMetzler) {r₁ r₂ : ℝ} {v w : n → ℝ}
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i)
    (hAv : A *ᵥ v = r₁ • v) (hAw : Aᵀ *ᵥ w = r₂ • w) (hwv : w ⬝ᵥ v = 1) :
    vecMulVec v w = hA.perronProjection := by
  let α := A.metzlerShift
  let B := A + α • (1 : Matrix n n ℝ)
  have hBv : B *ᵥ v = (r₁ + α) • v := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAv, ← add_smul]
  have hBw : Bᵀ *ᵥ w = (r₂ + α) • w := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, hAw, ← add_smul]
  rw [perronProjection_def]
  exact hA.isPrimitive_add_metzlerShift.isIrreducible.vecMulVec_eq_perronProjection
    hv hw hBv hBw hwv

/-- Every entry of `hA.perronProjection` is strictly positive. -/
theorem IsIrreducibleMetzler.perronProjection_pos {A : Matrix n n ℝ}
    (hA : A.IsIrreducibleMetzler) (i j : n) : 0 < hA.perronProjection i j := by
  rw [perronProjection_def]
  exact IsIrreducible.perronProjection_pos hA.isPrimitive_add_metzlerShift.isIrreducible i j

/-- The Perron projection of an irreducible Metzler matrix is idempotent. -/
@[simp, grind =]
theorem IsIrreducibleMetzler.perronProjection_mul_self {A : Matrix n n ℝ}
    (hA : A.IsIrreducibleMetzler) :
    hA.perronProjection * hA.perronProjection = hA.perronProjection := by
  rw [perronProjection_def]
  exact IsIrreducible.perronProjection_mul_self hA.isPrimitive_add_metzlerShift.isIrreducible

/-- Left action of `A` on its Perron projection scales by `A.frobeniusEig`. -/
@[simp, grind =]
theorem IsIrreducibleMetzler.mul_perronProjection {A : Matrix n n ℝ}
    (hA : A.IsIrreducibleMetzler) :
    A * hA.perronProjection = A.frobeniusEig • hA.perronProjection := by
  obtain ⟨v, w, _, _, hwv, hAv, _, hP⟩ := hA.exists_normalized_perron_eigenvectors
  rw [← hP, Matrix.mul_vecMulVec, hAv, Matrix.smul_vecMulVec]

/-- Right action of `A` on its Perron projection scales by `A.frobeniusEig`. -/
@[simp, grind =]
theorem IsIrreducibleMetzler.perronProjection_mul {A : Matrix n n ℝ}
    (hA : A.IsIrreducibleMetzler) :
    hA.perronProjection * A = A.frobeniusEig • hA.perronProjection := by
  obtain ⟨v, w, _, _, _, _, hAw, hP⟩ := hA.exists_normalized_perron_eigenvectors
  have hwA : w ᵥ* A = A.frobeniusEig • w := by rwa [← Matrix.mulVec_transpose]
  rw [← hP, Matrix.vecMulVec_mul, hwA, Matrix.vecMulVec_smul]

/-- Transposing `hA.perronProjection` yields `(hA.transpose).perronProjection`. -/
@[simp, grind =]
theorem IsIrreducibleMetzler.transpose_perronProjection {A : Matrix n n ℝ}
    (hA : A.IsIrreducibleMetzler) :
    hA.perronProjectionᵀ = hA.transpose.perronProjection := by
  obtain ⟨v, w, hv, hw, hwv, hAv, hAw, hP⟩ := hA.exists_normalized_perron_eigenvectors
  rw [← hP, Matrix.transpose_vecMulVec]
  exact hA.transpose.vecMulVec_eq_perronProjection hw hv hAw (by rwa [Matrix.transpose_transpose])
    (by rwa [dotProduct_comm])

/-- Transposition preserves the Frobenius eigenvalue of an irreducible Metzler matrix. -/
@[simp, grind =]
theorem IsIrreducibleMetzler.frobeniusEig_transpose {A : Matrix n n ℝ}
    (hA : A.IsIrreducibleMetzler) : Aᵀ.frobeniusEig = A.frobeniusEig := by
  obtain ⟨v, w, hv, hw, _, _, hAw, _⟩ := hA.exists_normalized_perron_eigenvectors
  let α := A.metzlerShift
  let B := A + α • (1 : Matrix n n ℝ)
  have hirrT : (Aᵀ + α • (1 : Matrix n n ℝ)).IsIrreducible := by
    have heq : Aᵀ + α • (1 : Matrix n n ℝ) = Bᵀ := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp [B]
      · simp [B, hab, Ne.symm hab]
    rw [heq]
    exact hA.isPrimitive_add_metzlerShift.isIrreducible.transpose
  rw [← hA.transpose.perronRoot_sub_eq_frobeniusEig hirrT]
  have hBTw : (Aᵀ + α • (1 : Matrix n n ℝ)) *ᵥ w = (A.frobeniusEig + α) • w := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAw, ← add_smul]
  have hnn : 0 ≤ A.frobeniusEig + α := by
    obtain ⟨i₀⟩ := ‹Nonempty n›
    have hprod : 0 ≤ ((Aᵀ + α • (1 : Matrix n n ℝ)) *ᵥ w) i₀ := by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hirrT.nonneg i₀ j) (hw j).le
    rw [hBTw, Pi.smul_apply, smul_eq_mul] at hprod
    exact nonneg_of_mul_nonneg_left hprod (hw i₀)
  rw [perronRoot_eq_of_isIrreducible_mulVec hirrT hnn hw hBTw]
  ring

/-- Uniqueness of the Frobenius eigenvalue among real eigenvalues having a nonzero nonnegative
eigenvector (in particular, any strictly positive eigenvector). -/
theorem IsIrreducibleMetzler.frobeniusEig_eq_of_mulVec_eq_smul {A : Matrix n n ℝ}
    (hA : A.IsIrreducibleMetzler) {r : ℝ} {u : n → ℝ} (hu : ∀ i, 0 ≤ u i) (hu0 : u ≠ 0)
    (hAu : A *ᵥ u = r • u) : r = A.frobeniusEig := by
  obtain ⟨v, w, _, hw, _, _, hAw, _⟩ := hA.exists_normalized_perron_eigenvectors
  have hwu_pos : 0 < w ⬝ᵥ u := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu0
    have hui₀ : 0 < u i₀ := lt_of_le_of_ne (hu i₀) hi₀.symm
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hw i).le (hu i))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hw i₀) hui₀⟩
  have hpair : r * (w ⬝ᵥ u) = A.frobeniusEig * (w ⬝ᵥ u) := calc
    r * (w ⬝ᵥ u) = w ⬝ᵥ (r • u) := by rw [dotProduct_smul, smul_eq_mul]
    _ = w ⬝ᵥ (A *ᵥ u) := by rw [hAu]
    _ = (w ᵥ* A) ⬝ᵥ u := dotProduct_mulVec w A u
    _ = (Aᵀ *ᵥ w) ⬝ᵥ u := by rw [mulVec_transpose]
    _ = (A.frobeniusEig • w) ⬝ᵥ u := by rw [hAw]
    _ = A.frobeniusEig * (w ⬝ᵥ u) := by rw [smul_dotProduct, smul_eq_mul]
  exact mul_right_cancel₀ hwu_pos.ne' hpair

/-- The Frobenius eigenvalue `A.frobeniusEig` belongs to the complex spectrum of `A`. -/
theorem IsIrreducibleMetzler.frobeniusEig_mem_spectrum {A : Matrix n n ℝ}
    (hA : A.IsIrreducibleMetzler) :
    (A.frobeniusEig : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
  obtain ⟨v, _, hv, _, _, hAv, _, _⟩ := hA.exists_normalized_perron_eigenvectors
  obtain ⟨i₀⟩ := ‹Nonempty n›
  refine mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨fun i ↦ (v i : ℂ), ?_, ?_⟩
  · intro h0
    have h0' := congrFun h0 i₀
    simp only [Pi.zero_apply, Complex.ofReal_eq_zero] at h0'
    exact (hv i₀).ne' h0'
  · ext i
    have hi := congrArg Complex.ofReal (congrFun hAv i)
    simpa [Matrix.mulVec, dotProduct, Complex.ofReal_sum] using hi

/-- **Strict spectral dominance**: every complex eigenvalue `μ ≠ A.frobeniusEig` of an irreducible
Metzler matrix `A` satisfies `μ.re < A.frobeniusEig`. -/
theorem IsIrreducibleMetzler.re_lt_frobeniusEig_of_mem_spectrum {A : Matrix n n ℝ}
    (hA : A.IsIrreducibleMetzler) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) (hne : μ ≠ A.frobeniusEig) :
    μ.re < A.frobeniusEig := by
  let α := A.metzlerShift
  let B := A + α • (1 : Matrix n n ℝ)
  have hB : B.IsPrimitive := hA.isPrimitive_add_metzlerShift
  obtain ⟨z, hz, hAz⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  have hBz : B.map Complex.ofReal *ᵥ z = (μ + (α : ℂ)) • z := by
    have hmap : B.map Complex.ofReal = A.map Complex.ofReal + (α : ℂ) • (1 : Matrix n n ℂ) := by
      ext i j
      by_cases hij : i = j <;> simp [B, hij]
    rw [hmap, Matrix.add_mulVec, hAz, Matrix.smul_mulVec, Matrix.one_mulVec, add_smul]
  have hspecB : μ + (α : ℂ) ∈ spectrum ℂ (B.map Complex.ofReal) :=
    mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨z, hz, hBz⟩
  obtain ⟨r, _, hr_eq, v, _, hv, _, hBv, _, _⟩ :=
    hB.isIrreducible.exists_normalized_perron_eigenvectors
  have hμ_ne_r : μ + (α : ℂ) ≠ (r : ℂ) := by
    intro heq
    apply hne
    have hsum : (r : ℂ) - (α : ℂ) = (A.frobeniusEig : ℂ) := by
      norm_cast
      rw [hr_eq, frobeniusEig_def]
    calc μ = (μ + (α : ℂ)) - (α : ℂ) := by ring
      _ = (r : ℂ) - (α : ℂ) := by rw [heq]
      _ = (A.frobeniusEig : ℂ) := hsum
  have hnorm_lt : ‖μ + (α : ℂ)‖ < r := hB.norm_lt_of_mem_spectrum hv hBv hspecB hμ_ne_r
  have hre_le : (μ + (α : ℂ)).re ≤ ‖μ + (α : ℂ)‖ := Complex.re_le_norm _
  have hre_eq : (μ + (α : ℂ)).re = μ.re + α := by simp
  have hr_sub : r - α = A.frobeniusEig := by
    rw [hr_eq, frobeniusEig_def]
  linarith

end NonemptyReal

end SpectralTheory

/-! ### 4. Positive semigroup and Perron–Frobenius semigroup asymptotics -/

section SemigroupAsymptotics

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma exp_apply_hasSum (M : Matrix n n ℝ) (i j : n) :
    HasSum (fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹) * (M ^ m) i j) (NormedSpace.exp M i j) := by
  let evalAdd : Matrix n n ℝ →+ ℝ :=
    { toFun := fun A ↦ A i j
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hcont : Continuous (evalAdd : Matrix n n ℝ → ℝ) := continuous_apply_apply i j
  have heval := (MetzlerPerron.endCLM_hasSum_exp M).map evalAdd hcont
  exact heval.congr_fun fun _ ↦ rfl

private lemma exp_apply_eq_tsum (M : Matrix n n ℝ) (i j : n) :
    NormedSpace.exp M i j = ∑' m : ℕ, ((m.factorial : ℝ)⁻¹) * (M ^ m) i j :=
  (exp_apply_hasSum M i j).tsum_eq.symm

private lemma exp_apply_summable (M : Matrix n n ℝ) (i j : n) :
    Summable (fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹) * (M ^ m) i j) :=
  (exp_apply_hasSum M i j).summable

private lemma exp_smul_shift_eq (A : Matrix n n ℝ) (α t : ℝ) :
    NormedSpace.exp (t • A) =
      Real.exp (-(t * α)) • NormedSpace.exp (t • (A + α • (1 : Matrix n n ℝ))) := by
  let B := A + α • (1 : Matrix n n ℝ)
  have hsplit : t • A = (-(t * α)) • (1 : Matrix n n ℝ) + t • B := by
    simp [B, smul_add, smul_smul, add_comm]
  have hcomm : Commute ((-(t * α)) • (1 : Matrix n n ℝ)) (t • B) :=
    (Commute.one_left (t • B)).smul_left (-(t * α))
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, exp_smul_one, Matrix.smul_mul, Matrix.one_mul]

/-- For ANY Metzler matrix `A` and any `t ≥ 0`, every diagonal entry of `NormedSpace.exp (t • A)`
is strictly positive. -/
theorem IsMetzler.exp_smul_diag_pos {A : Matrix n n ℝ} (hA : A.IsMetzler) {t : ℝ} (ht : 0 ≤ t)
    (i : n) : 0 < NormedSpace.exp (t • A) i i := by
  let α := A.metzlerShift
  let B := A + α • (1 : Matrix n n ℝ)
  have hBnn : B.IsEntrywiseNonneg := hA.isEntrywiseNonneg_add_metzlerShift_smul_one
  have htsum : 1 ≤ NormedSpace.exp (t • B) i i := by
    rw [exp_apply_eq_tsum]
    have h0 : ((0 : ℕ).factorial : ℝ)⁻¹ * (((t • B) ^ 0) i i) = 1 := by simp
    rw [← h0]
    refine (exp_apply_summable (t • B) i i).le_tsum 0 fun m _ ↦ ?_
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (((hBnn.smul ht).pow m).apply i i)
  rw [exp_smul_shift_eq A α t, Matrix.smul_apply, smul_eq_mul]
  exact mul_pos (Real.exp_pos _) (lt_of_lt_of_le zero_lt_one htsum)

/-- **Forward strict positivity of the open orthant**: for ANY Metzler matrix `A`, `t ≥ 0`, and
entrywise strictly positive `x₀`, the state `NormedSpace.exp (t • A) *ᵥ x₀` remains entrywise
strictly positive. -/
theorem IsMetzler.exp_smul_mulVec_pos {A : Matrix n n ℝ} (hA : A.IsMetzler) {t : ℝ} (ht : 0 ≤ t)
    {x₀ : n → ℝ} (hx₀ : ∀ i, 0 < x₀ i) (i : n) :
    0 < (NormedSpace.exp (t • A) *ᵥ x₀) i := by
  have hexp_nn : (NormedSpace.exp (t • A)).IsEntrywiseNonneg :=
    (isMetzler_iff_forall_exp_nonneg A).mp hA t ht
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hexp_nn.apply i j) (hx₀ j).le)
    ⟨i, Finset.mem_univ i, mul_pos (hA.exp_smul_diag_pos ht i) (hx₀ i)⟩

/-- For an irreducible Metzler matrix `A` and any `t > 0`, **every** entry of
`NormedSpace.exp (t • A)` is strictly positive. -/
theorem IsIrreducibleMetzler.exp_smul_pos {A : Matrix n n ℝ} (hA : A.IsIrreducibleMetzler)
    {t : ℝ} (ht : 0 < t) (i j : n) : 0 < NormedSpace.exp (t • A) i j := by
  let α := A.metzlerShift
  let B := A + α • (1 : Matrix n n ℝ)
  have hB : B.IsPrimitive := hA.isPrimitive_add_metzlerShift
  obtain ⟨hBnn, k, hk, hBpow⟩ := hB
  have hBnn' : B.IsEntrywiseNonneg := fun a b ↦ hBnn a b
  have hk_term : 0 < ((k.factorial : ℝ)⁻¹) * (((t • B) ^ k) i j) := by
    rw [smul_pow, Matrix.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k)))
      (mul_pos (pow_pos ht k) (hBpow i j))
  have hsum_pos : 0 < NormedSpace.exp (t • B) i j := by
    rw [exp_apply_eq_tsum]
    refine hk_term.trans_le ((exp_apply_summable (t • B) i j).le_tsum k fun m _ ↦ ?_)
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (((hBnn'.smul ht.le).pow m).apply i j)
  rw [exp_smul_shift_eq A α t, Matrix.smul_apply, smul_eq_mul]
  exact mul_pos (Real.exp_pos _) hsum_pos

/-- For an irreducible Metzler matrix `A`, `exp (t • A) *ᵥ x₀` is strictly positive for all
`t ≥ 0` and all strictly positive `x₀`. -/
theorem IsIrreducibleMetzler.exp_smul_mulVec_pos {A : Matrix n n ℝ} (hA : A.IsIrreducibleMetzler)
    {t : ℝ} (ht : 0 ≤ t) {x₀ : n → ℝ} (hx₀ : ∀ i, 0 < x₀ i) (i : n) :
    0 < (NormedSpace.exp (t • A) *ᵥ x₀) i :=
  hA.isMetzler.exp_smul_mulVec_pos ht hx₀ i

private lemma hasSum_poissonWeight (ρ t : ℝ) :
    HasSum (fun m : ℕ ↦ Real.exp (-(ρ * t)) * ((ρ * t) ^ m / (m.factorial : ℝ))) 1 := by
  have hpow : HasSum (fun m : ℕ ↦ ((ρ * t) ^ m / (m.factorial : ℝ))) (Real.exp (ρ * t)) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
    dsimp only
    have hsm : Summable (fun m : ℕ ↦ (m.factorial : ℝ)⁻¹ • (ρ * t) ^ m) :=
      (NormedSpace.expSeries_summable (𝕂 := ℝ) (ρ * t)).congr fun m ↦ by
        rw [NormedSpace.expSeries_apply_eq, smul_eq_mul, mul_comm]
    refine hsm.hasSum.congr_fun fun m ↦ ?_
    rw [smul_eq_mul, div_eq_inv_mul, mul_comm]
  have hmul := hpow.mul_left (Real.exp (-(ρ * t)))
  have h1 : Real.exp (-(ρ * t)) * Real.exp (ρ * t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rwa [h1] at hmul

private lemma tendsto_poissonWeight_atTop {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) :
    Tendsto (fun t : ℝ ↦ Real.exp (-(ρ * t)) * ((ρ * t) ^ m / (m.factorial : ℝ)))
      atTop (𝓝 0) := by
  have hu : Tendsto (fun t : ℝ ↦ ρ * t) atTop atTop :=
    tendsto_const_nhds.pos_mul_atTop hρ tendsto_id
  have hdiv := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp hu).div_const
    (m.factorial : ℝ)
  rw [zero_div] at hdiv
  refine hdiv.congr' (Eventually.of_forall fun t ↦ ?_)
  dsimp only [Function.comp_def]
  ring

private lemma rescaled_exp_sub_entry_eq_tsum [Nonempty n] {A : Matrix n n ℝ}
    (hA : A.IsIrreducibleMetzler) (i j : n) (t : ℝ) :
    let B := A + A.metzlerShift • (1 : Matrix n n ℝ)
    let ρ := B.perronRoot
    let S : ℕ → Matrix n n ℝ := fun m ↦ (ρ⁻¹ • B) ^ m
    (Real.exp (-(A.frobeniusEig * t)) • NormedSpace.exp (t • A)) i j -
        hA.perronProjection i j =
      ∑' m : ℕ, (Real.exp (-(ρ * t)) * ((ρ * t) ^ m / (m.factorial : ℝ))) *
        (S m i j - hA.perronProjection i j) := by
  let α := A.metzlerShift
  let B := A + α • (1 : Matrix n n ℝ)
  let ρ := B.perronRoot
  have hρ_pos : 0 < ρ :=
    perronRoot_pos_of_isIrreducible hA.isPrimitive_add_metzlerShift.isIrreducible
  let P := hA.perronProjection
  let S : ℕ → Matrix n n ℝ := fun m ↦ (ρ⁻¹ • B) ^ m
  have hB_eq : B = ρ • (ρ⁻¹ • B) := by
    rw [smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul]
  have hrescaled :
      Real.exp (-(A.frobeniusEig * t)) • NormedSpace.exp (t • A) =
        Real.exp (-(ρ * t)) • NormedSpace.exp (t • B) := by
    rw [exp_smul_shift_eq A α t, smul_smul, ← Real.exp_add]
    congr 2
    rw [frobeniusEig_def]
    change -((ρ - α) * t) + -(t * α) = -(ρ * t)
    ring
  rw [hrescaled, Matrix.smul_apply, smul_eq_mul, exp_apply_eq_tsum]
  have hhasB : HasSum (fun m : ℕ ↦
      (Real.exp (-(ρ * t)) * ((ρ * t) ^ m / (m.factorial : ℝ))) * S m i j)
      (Real.exp (-(ρ * t)) * ∑' m : ℕ, (m.factorial : ℝ)⁻¹ * ((t • B) ^ m) i j) := by
    have hterm : ∀ m : ℕ,
        Real.exp (-(ρ * t)) * ((ρ * t) ^ m / (m.factorial : ℝ)) * S m i j =
          Real.exp (-(ρ * t)) * ((m.factorial : ℝ)⁻¹ * ((t • B) ^ m) i j) := by
      intro m
      have hBm : ((t • B) ^ m) i j = (ρ * t) ^ m * S m i j := by
        calc ((t • B) ^ m) i j = (t ^ m • (B ^ m)) i j := by rw [smul_pow]
          _ = t ^ m * ((ρ • (ρ⁻¹ • B)) ^ m) i j := by rw [← hB_eq]; rfl
          _ = t ^ m * (ρ ^ m * S m i j) := by rw [smul_pow]; rfl
          _ = (ρ * t) ^ m * S m i j := by rw [mul_pow]; ring
      rw [hBm, div_eq_inv_mul]
      ring
    simp_rw [hterm]
    exact (exp_apply_summable (t • B) i j).hasSum.mul_left _
  have hhasP : HasSum (fun m : ℕ ↦
      (Real.exp (-(ρ * t)) * ((ρ * t) ^ m / (m.factorial : ℝ))) * P i j) (P i j) := by
    simpa using (hasSum_poissonWeight ρ t).mul_right (P i j)
  exact (hhasB.sub hhasP).tsum_eq.symm.trans (tsum_congr fun m ↦ by ring)

/-- **Semigroup Perron–Frobenius Asymptotics**: for any irreducible Metzler matrix `A` on a
nonempty finite index type, the rescaled exponential semigroup
`Real.exp (-(A.frobeniusEig * t)) • exp (t • A)` converges to the canonical rank-one Perron
projection `hA.perronProjection` as `t → +∞`. -/
theorem IsIrreducibleMetzler.tendsto_exp_neg_smul_exp [Nonempty n] {A : Matrix n n ℝ}
    (hA : A.IsIrreducibleMetzler) :
    Tendsto (fun t : ℝ ↦ Real.exp (-(A.frobeniusEig * t)) • NormedSpace.exp (t • A))
      atTop (𝓝 hA.perronProjection) := by
  let B := A + A.metzlerShift • (1 : Matrix n n ℝ)
  have hB : B.IsPrimitive := hA.isPrimitive_add_metzlerShift
  let ρ : ℝ := B.perronRoot
  have hρ_pos : 0 < ρ := perronRoot_pos_of_isIrreducible hB.isIrreducible
  let P : Matrix n n ℝ := hA.perronProjection
  let S : ℕ → Matrix n n ℝ := fun m ↦ (ρ⁻¹ • B) ^ m
  have hS_lim : Tendsto S atTop (𝓝 P) := hB.tendsto_pow_perronRoot_inv_smul
  suffices h : ∀ i j, Tendsto
      (fun t : ℝ ↦ (Real.exp (-(A.frobeniusEig * t)) • NormedSpace.exp (t • A)) i j)
      atTop (𝓝 (P i j)) by
    exact tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ h i j
  intro i j
  have hSij_lim : Tendsto (fun m : ℕ ↦ S m i j) atTop (𝓝 (P i j)) :=
    ((continuous_apply_apply i j).tendsto P).comp hS_lim
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hSij_lim (ε / 2) (half_pos hε)
  let M : ℕ := N + 1
  have hM : ∀ m ≥ M, |S m i j - P i j| < ε / 2 := fun m hm ↦ by
    simpa [Real.dist_eq] using hN m (Nat.le_trans (Nat.le_succ N) hm)
  let D : ℝ := (Finset.range M).sup'
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N)) (fun m ↦ |S m i j - P i j|)
  let C : ℝ := 1 + (ε / 2) + D
  have hD_nn : 0 ≤ D :=
    le_trans (abs_nonneg _)
      (Finset.le_sup' (fun m ↦ |S m i j - P i j|) (Finset.mem_range.mpr (Nat.succ_pos N)))
  have hC_pos : 0 < C := by change 0 < 1 + (ε / 2) + D; linarith
  have hC_bound : ∀ m : ℕ, |S m i j - P i j| ≤ C := by
    intro m
    by_cases hm : m < M
    · have hle := Finset.le_sup' (fun k ↦ |S k i j - P i j|) (Finset.mem_range.mpr hm)
      change |S m i j - P i j| ≤ 1 + (ε / 2) + D; linarith
    · push Not at hm
      have hmlt := hM m hm
      change |S m i j - P i j| ≤ 1 + (ε / 2) + D; linarith
  have hfin_lim :
      Tendsto (fun t : ℝ ↦ C * ∑ m ∈ Finset.range M,
          Real.exp (-(ρ * t)) * ((ρ * t) ^ m / (m.factorial : ℝ)))
        atTop (𝓝 0) := by
    have hsum0 : Tendsto (fun t : ℝ ↦ ∑ m ∈ Finset.range M,
          Real.exp (-(ρ * t)) * ((ρ * t) ^ m / (m.factorial : ℝ)))
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.range M) fun m _ ↦ tendsto_poissonWeight_atTop hρ_pos m
    simpa using hsum0.const_mul C
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hfin_lim (ε / 2) (half_pos hε)
  refine ⟨max T₀ 0, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_right T₀ 0).trans ht
  have htT : T₀ ≤ t := (le_max_left T₀ 0).trans ht
  have hwt_nn : ∀ m : ℕ, 0 ≤ Real.exp (-(ρ * t)) * ((ρ * t) ^ m / (m.factorial : ℝ)) := fun m ↦
    mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg (mul_nonneg hρ_pos.le ht0) m)
      (Nat.cast_nonneg _))
  have hsum_abs : Summable (fun m : ℕ ↦
      (Real.exp (-(ρ * t)) * ((ρ * t) ^ m / (m.factorial : ℝ))) * |S m i j - P i j|) :=
    Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (hwt_nn m) (abs_nonneg _))
      (fun m ↦ mul_le_mul_of_nonneg_left (hC_bound m) (hwt_nn m))
      ((hasSum_poissonWeight ρ t).summable.mul_right C)
  have hnorm_le :
      |(Real.exp (-(A.frobeniusEig * t)) • NormedSpace.exp (t • A)) i j - P i j| ≤
        ∑' m : ℕ, (Real.exp (-(ρ * t)) * ((ρ * t) ^ m / (m.factorial : ℝ))) *
          |S m i j - P i j| := by
    have hsum_norm : Summable (fun m : ℕ ↦
        ‖(Real.exp (-(ρ * t)) * ((ρ * t) ^ m / (m.factorial : ℝ))) * (S m i j - P i j)‖) :=
      hsum_abs.congr fun m ↦ by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hwt_nn m)]
    rw [rescaled_exp_sub_entry_eq_tsum hA i j t]
    calc ‖∑' m : ℕ, (Real.exp (-(ρ * t)) * ((ρ * t) ^ m / (m.factorial : ℝ))) *
            (S m i j - P i j)‖
        ≤ ∑' m : ℕ, ‖(Real.exp (-(ρ * t)) * ((ρ * t) ^ m / (m.factorial : ℝ))) *
            (S m i j - P i j)‖ := norm_tsum_le_tsum_norm hsum_norm
      _ = ∑' m : ℕ, (Real.exp (-(ρ * t)) * ((ρ * t) ^ m / (m.factorial : ℝ))) *
            |S m i j - P i j| := tsum_congr fun m ↦ by
              rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hwt_nn m)]
  have hsplit := hsum_abs.sum_add_tsum_nat_add M
  have hhead : ∑ m ∈ Finset.range M,
      (Real.exp (-(ρ * t)) * ((ρ * t) ^ m / (m.factorial : ℝ))) * |S m i j - P i j| ≤
      C * ∑ m ∈ Finset.range M, Real.exp (-(ρ * t)) * ((ρ * t) ^ m / (m.factorial : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC_bound m) (hwt_nn m)
  have htail_hasSum : HasSum (fun m : ℕ ↦
      (Real.exp (-(ρ * t)) * ((ρ * t) ^ (m + M) / ((m + M).factorial : ℝ))) * (ε / 2))
      ((∑' m : ℕ, Real.exp (-(ρ * t)) * ((ρ * t) ^ (m + M) / ((m + M).factorial : ℝ))) *
        (ε / 2)) :=
    ((hasSum_poissonWeight ρ t).summable.comp_injective
      (add_left_injective M)).hasSum.mul_right (ε / 2)
  have htail_le : ∑' m : ℕ,
      (Real.exp (-(ρ * t)) * ((ρ * t) ^ (m + M) / ((m + M).factorial : ℝ))) *
        |S (m + M) i j - P i j| ≤ ε / 2 := by
    have h1 := Summable.tsum_le_tsum
      (fun m ↦ mul_le_mul_of_nonneg_left (hM (m + M) (Nat.le_add_left M m)).le (hwt_nn (m + M)))
      (hsum_abs.comp_injective (add_left_injective M)) htail_hasSum.summable
    have htail_w : ∑' m : ℕ, Real.exp (-(ρ * t)) * ((ρ * t) ^ (m + M) / ((m + M).factorial : ℝ)) ≤
        1 := by
      have hw_split := (hasSum_poissonWeight ρ t).summable.sum_add_tsum_nat_add M
      rw [(hasSum_poissonWeight ρ t).tsum_eq] at hw_split
      have hhead_nn : 0 ≤ ∑ m ∈ Finset.range M,
          Real.exp (-(ρ * t)) * ((ρ * t) ^ m / (m.factorial : ℝ)) :=
        Finset.sum_nonneg fun m _ ↦ hwt_nn m
      linarith
    calc ∑' m : ℕ, (Real.exp (-(ρ * t)) * ((ρ * t) ^ (m + M) / ((m + M).factorial : ℝ))) *
            |S (m + M) i j - P i j|
        ≤ (∑' m : ℕ, Real.exp (-(ρ * t)) * ((ρ * t) ^ (m + M) / ((m + M).factorial : ℝ))) *
            (ε / 2) := by simpa [tsum_mul_right] using h1
      _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right htail_w (half_pos hε).le
      _ = ε / 2 := one_mul _
  have hhead_lt : C * ∑ m ∈ Finset.range M,
      Real.exp (-(ρ * t)) * ((ρ * t) ^ m / (m.factorial : ℝ)) < ε / 2 := by
    have hdist := hT₀ t htT
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans_lt hdist
  rw [Real.dist_eq]
  linarith

/-- Vector-valued semigroup Perron–Frobenius convergence:
`Real.exp (-(A.frobeniusEig * t)) • (NormedSpace.exp (t • A) *ᵥ x₀) → hA.perronProjection *ᵥ x₀`.
-/
theorem IsIrreducibleMetzler.tendsto_exp_neg_smul_exp_mulVec [Nonempty n] {A : Matrix n n ℝ}
    (hA : A.IsIrreducibleMetzler) (x₀ : n → ℝ) :
    Tendsto
      (fun t : ℝ ↦ Real.exp (-(A.frobeniusEig * t)) • (NormedSpace.exp (t • A) *ᵥ x₀))
      atTop (𝓝 (hA.perronProjection *ᵥ x₀)) := by
  have hmul : Continuous (fun M : Matrix n n ℝ ↦ M *ᵥ x₀) := by
    refine continuous_pi fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun j _ ↦
      (continuous_apply_apply i j).mul continuous_const
  have hcomp := (hmul.tendsto hA.perronProjection).comp hA.tendsto_exp_neg_smul_exp
  refine hcomp.congr fun t ↦ ?_
  simp [Matrix.smul_mulVec]

end SemigroupAsymptotics

/-! ### 5. Concrete `Fin 2` witnesses -/

section Witnesses

/-- Concrete `2 × 2` negative-diagonal irreducible Metzler matrix `[[-3, 2], [1, -2]]` with exact
Frobenius eigenvalue `-1` and Perron projection `[[1/3, 2/3], [1/3, 2/3]]`. -/
def finTwoIrreducibleMetzlerNegDiag : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(-3 : ℝ), 2], ![1, -2]]

theorem finTwoIrreducibleMetzlerNegDiag_def :
    finTwoIrreducibleMetzlerNegDiag = Matrix.of ![![(-3 : ℝ), 2], ![1, -2]] := rfl

/-- The `2 × 2` negative-diagonal matrix `[[-3, 2], [1, -2]]` is irreducible Metzler (while not
entrywise nonnegative), has Frobenius eigenvalue `-1`, Perron projection
`![![1/3, 2/3], ![1/3, 2/3]]`, and its rescaled semigroup converges to that projection. -/
theorem finTwoIrreducibleMetzlerNegDiag_properties :
    finTwoIrreducibleMetzlerNegDiag.IsIrreducibleMetzler ∧
      ¬ finTwoIrreducibleMetzlerNegDiag.IsEntrywiseNonneg ∧
      finTwoIrreducibleMetzlerNegDiag.frobeniusEig = -1 ∧
      ∀ hA : finTwoIrreducibleMetzlerNegDiag.IsIrreducibleMetzler,
        hA.perronProjection = Matrix.of ![![(1 : ℝ) / 3, 2 / 3], ![1 / 3, 2 / 3]] ∧
        Tendsto
          (fun t : ℝ ↦ Real.exp t • NormedSpace.exp (t • finTwoIrreducibleMetzlerNegDiag))
          atTop (𝓝 (Matrix.of ![![(1 : ℝ) / 3, 2 / 3], ![1 / 3, 2 / 3]])) := by
  have hirr : finTwoIrreducibleMetzlerNegDiag.IsIrreducibleMetzler := by
    refine isIrreducibleMetzler_of_pos_offDiag fun i j hij ↦ ?_
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · norm_num [finTwoIrreducibleMetzlerNegDiag]
    · norm_num [finTwoIrreducibleMetzlerNegDiag]
    · exact absurd rfl hij
  have hnot : ¬ finTwoIrreducibleMetzlerNegDiag.IsEntrywiseNonneg := by
    intro h
    have h00 : (0 : ℝ) ≤ -3 := by simpa [finTwoIrreducibleMetzlerNegDiag] using h 0 0
    linarith
  let v : Fin 2 → ℝ := ![1, 1]
  let w : Fin 2 → ℝ := ![1 / 3, 2 / 3]
  have hv : ∀ i, 0 < v i := fun i ↦ by fin_cases i <;> norm_num [v]
  have hw : ∀ i, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hwv : w ⬝ᵥ v = 1 := by
    simp [dotProduct, Fin.sum_univ_two, v, w]; norm_num
  have hAv : finTwoIrreducibleMetzlerNegDiag *ᵥ v = (-1 : ℝ) • v := by
    ext i; fin_cases i <;> simp [finTwoIrreducibleMetzlerNegDiag, mulVec, dotProduct,
      Fin.sum_univ_two, v] <;> norm_num
  have hAw : finTwoIrreducibleMetzlerNegDiagᵀ *ᵥ w = (-1 : ℝ) • w := by
    ext i; fin_cases i <;> simp [finTwoIrreducibleMetzlerNegDiag, mulVec, dotProduct,
      Fin.sum_univ_two, w] <;> norm_num
  have hlam : finTwoIrreducibleMetzlerNegDiag.frobeniusEig = -1 :=
    (hirr.frobeniusEig_eq_of_mulVec_eq_smul (fun i ↦ (hv i).le)
      (fun h ↦ one_ne_zero (congrFun h 0)) hAv).symm
  have hvw_eq : vecMulVec v w = Matrix.of ![![(1 : ℝ) / 3, 2 / 3], ![1 / 3, 2 / 3]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply, v, w]
  refine ⟨hirr, hnot, hlam, fun hA ↦ ?_⟩
  have hP : hA.perronProjection = Matrix.of ![![(1 : ℝ) / 3, 2 / 3], ![1 / 3, 2 / 3]] := by
    rw [← hvw_eq]
    exact (hA.vecMulVec_eq_perronProjection hv hw hAv hAw hwv).symm
  refine ⟨hP, ?_⟩
  simpa [hlam, neg_neg, one_mul, hP] using hA.tendsto_exp_neg_smul_exp

/-- Sharpness witness for irreducibility: the `2 × 2` identity matrix `1` is Metzler with
`frobeniusEig 1 = 1`, yet it is not irreducible Metzler, and its rescaled semigroup
`Real.exp (-(1 * t)) • NormedSpace.exp (t • 1) = 1` never converges to an entrywise strictly
positive matrix. -/
theorem identity_fin_two_metzler_sharpness :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).IsMetzler ∧
      ¬ (1 : Matrix (Fin 2) (Fin 2) ℝ).IsIrreducibleMetzler ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ).frobeniusEig = 1 ∧
      (∀ t : ℝ, Real.exp (-(1 * t)) • NormedSpace.exp (t • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1) ∧
      ¬ ∃ P : Matrix (Fin 2) (Fin 2) ℝ, (∀ i j, 0 < P i j) ∧
        Tendsto (fun t : ℝ ↦
          Real.exp (-(1 * t)) • NormedSpace.exp (t • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
          atTop (𝓝 P) := by
  have hM : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsMetzler := isMetzler_one
  have hnot : ¬ (1 : Matrix (Fin 2) (Fin 2) ℝ).IsIrreducibleMetzler := by
    rintro ⟨_, r, k, _, hrk⟩
    have hshift : r • (1 : Matrix (Fin 2) (Fin 2) ℝ) + 1 =
        (r + 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [add_smul, one_smul]
    have hpow : (r • (1 : Matrix (Fin 2) (Fin 2) ℝ) + 1) ^ k =
        ((r + 1) ^ k) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hshift, smul_pow, one_pow]
    have h01 := hrk 0 1
    rw [hpow, Matrix.smul_apply, Matrix.one_apply_ne (by decide), smul_zero] at h01
    exact lt_irrefl 0 h01
  have hshift1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).metzlerShift = 1 := by
    rw [metzlerShift_def]
    simp
  have hfrob : (1 : Matrix (Fin 2) (Fin 2) ℝ).frobeniusEig = 1 := by
    rw [frobeniusEig_def, hshift1, one_smul]
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1 + (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have hBnn : ∀ i j, 0 ≤ B i j := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [B]
    have hrow : ∀ i : Fin 2, ∑ j : Fin 2, B i j = 2 := fun i ↦ by
      fin_cases i <;> simp [B, Fin.sum_univ_two] <;> norm_num
    have hle : 2 ≤ B.perronRoot := le_perronRoot_of_le_rowSum hBnn zero_le_two fun i ↦ (hrow i).ge
    have hge : B.perronRoot ≤ 2 := le_of_forall_gt_imp_ge_of_dense fun θ hθ ↦ by
      simpa using (perronRoot_lt_of_pow_rowSum_lt hBnn Nat.one_pos fun i ↦ by
        rw [pow_one, hrow i]; exact hθ).le
    have hper : B.perronRoot = 2 := le_antisymm hge hle
    change B.perronRoot - 1 = 1
    linarith
  have hsemigroup : ∀ t : ℝ,
      Real.exp (-(1 * t)) • NormedSpace.exp (t • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
    intro t
    rw [exp_smul_one, smul_smul, ← Real.exp_add, one_mul, neg_add_cancel, Real.exp_zero, one_smul]
  refine ⟨hM, hnot, hfrob, hsemigroup, ?_⟩
  rintro ⟨P, hPpos, hlim⟩
  have h01_lim : Tendsto (fun t : ℝ ↦
      (Real.exp (-(1 * t)) • NormedSpace.exp (t • (1 : Matrix (Fin 2) (Fin 2) ℝ))) 0 1)
      atTop (𝓝 (P 0 1)) := ((continuous_apply_apply 0 1).tendsto P).comp hlim
  have h01_const : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atTop (𝓝 (P 0 1)) := by
    refine h01_lim.congr fun t ↦ ?_
    rw [hsemigroup t, Matrix.one_apply_ne (by decide)]
  have hzero : (0 : ℝ) = P 0 1 := tendsto_nhds_unique tendsto_const_nhds h01_const
  linarith [hPpos 0 1]

end Witnesses

end Matrix
