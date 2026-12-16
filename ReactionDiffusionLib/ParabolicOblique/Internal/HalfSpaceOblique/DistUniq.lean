/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.KConv
public import ReactionDiffusionLib.Krylov.Internal.Ch02.SolvTest
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.Theorem4_3_8
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-!
# Uniqueness of `L_p` distributional solutions (constant coefficients, whole space)

Our own lemma, built on Krylov, GSM 96, Theorem 4.3.8 (i). Let `A` be a constant Chapter 4
coefficient (`IsCh4Coeff κ (fun _ => A)`), `λ > 0`, `1 < p < ∞`, and `Z ∈ L_p(ℝ × ℝ^n)` with
`∫ Z (−∂_t φ + A^{ij} D_{ij} φ − λ φ) = 0` for every real `φ ∈ C_0^∞(ℝ × ℝ^n)` (that is,
`Z_t + A^{ij} D_{ij} Z − λ Z = 0` in the sense of distributions). Then `Z = 0` a.e.
(`ae_eq_zero_of_weak_eq`).

Proof: for a mollifier `ρ`, `M = Z ⋆ ρ` (`kconv`) is smooth, bounded with bounded derivatives
(Hölder) and in `L_p` with its derivatives (Young), so `M ∈ W^{1,2}_p(ℝ^{n+1})` with itself as
defining sequence; its derivatives are `Z ⋆ (derivatives of ρ)`, and testing the equation with
`t ↦ ρ(x − t)` gives `M_t + A^{ij} D_{ij} M − λ M = 0` pointwise. By the estimate of Theorem
4.3.8 (i), `M = 0` a.e.; letting `ρ` shrink, `Z = 0` a.e. (Lebesgue differentiation for
mollifiers, Mathlib's `ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal ContDiff

variable {n : ℕ}

attribute [local instance] volume_isAddHaarMeasure_prod

/-- The formal adjoint `−∂_t φ + A^{ij} D_{ij} φ − λ φ` of `∂_t + A^{ij} D_{ij} − λ`, for real
test functions. -/
noncomputable def adjOp (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (φ : ℝ × (Fin n → ℝ) → ℝ)
    (z : ℝ × (Fin n → ℝ)) : ℝ :=
  -dT φ z + ∑ i, ∑ j, A i j * dXX φ i j z - lam * φ z

theorem integrable_kernel_mul {Z : ℝ × (Fin n → ℝ) → ℂ} (hZ : LocallyIntegrable Z volume)
    {k : ℝ × (Fin n → ℝ) → ℝ} (hk : Continuous k) (hks : HasCompactSupport k)
    (x : ℝ × (Fin n → ℝ)) : Integrable (fun t => (k (x - t) : ℂ) * Z t) volume := by
  have h := (hks.convolutionExists_right kconvL hZ hk) x
  refine (Integrable.congr h (Eventually.of_forall fun t => ?_))
  simp [Complex.real_smul]

/-- `D_v [g(x − t)] = −(D_v g)(x − t)`. -/
theorem fderiv_reflect_apply {g : ℝ × (Fin n → ℝ) → ℝ} (hg : Differentiable ℝ g)
    (x t v : ℝ × (Fin n → ℝ)) :
    fderiv ℝ (fun s => g (x - s)) t v = -fderiv ℝ g (x - t) v := by
  have h : HasFDerivAt (fun s => g (x - s))
      ((fderiv ℝ g (x - t)).comp (0 - ContinuousLinearMap.id ℝ _)) t :=
    (hg (x - t)).hasFDerivAt.comp t ((hasFDerivAt_const x t).sub (hasFDerivAt_id t))
  rw [h.fderiv]
  simp

theorem dT_reflect {g : ℝ × (Fin n → ℝ) → ℝ} (hg : Differentiable ℝ g) (x t : ℝ × (Fin n → ℝ)) :
    dT (fun s => g (x - s)) t = -dT g (x - t) :=
  fderiv_reflect_apply hg x t dirT

theorem dX_reflect {g : ℝ × (Fin n → ℝ) → ℝ} (hg : Differentiable ℝ g) (x : ℝ × (Fin n → ℝ))
    (i : Fin n) : dX (fun s => g (x - s)) i = fun t => -dX g i (x - t) :=
  funext fun t => fderiv_reflect_apply hg x t (dirX i)

theorem dXX_reflect {g : ℝ × (Fin n → ℝ) → ℝ} (hg : IsTestR g) (x t : ℝ × (Fin n → ℝ))
    (i j : Fin n) : dXX (fun s => g (x - s)) i j t = dXX g i j (x - t) := by
  have hd : Differentiable ℝ g := hg.1.differentiable (by simp)
  have hdi : Differentiable ℝ (dX g i) := (hg.dX i).1.differentiable (by simp)
  unfold dXX
  rw [dX_reflect hd x i]
  have h : HasFDerivAt (fun s => -dX g i (x - s))
      (-((fderiv ℝ (dX g i) (x - t)).comp (0 - ContinuousLinearMap.id ℝ _))) t :=
    ((hdi (x - t)).hasFDerivAt.comp t ((hasFDerivAt_const x t).sub (hasFDerivAt_id t))).neg
  rw [h.fderiv]
  simp

theorem adjOp_reflect {A : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ} {g : ℝ × (Fin n → ℝ) → ℝ}
    (hg : IsTestR g) (x t : ℝ × (Fin n → ℝ)) :
    adjOp A lam (fun s => g (x - s)) t =
      dT g (x - t) + ∑ i, ∑ j, A i j * dXX g i j (x - t) - lam * g (x - t) := by
  have hd : Differentiable ℝ g := hg.1.differentiable (by simp)
  simp only [adjOp, dT_reflect hd, dXX_reflect hg, neg_neg]

theorem isTestR_reflect {g : ℝ × (Fin n → ℝ) → ℝ} (hg : IsTestR g) (x : ℝ × (Fin n → ℝ)) :
    IsTestR fun s => g (x - s) := by
  refine ⟨hg.1.comp (contDiff_const.sub contDiff_id), ?_⟩
  have h := hg.2.comp_homeomorph (Homeomorph.subLeft x)
  exact h

/-! ### The mollified function -/

section Moll

variable {Z : ℝ × (Fin n → ℝ) → ℂ} (hZ : LocallyIntegrable Z volume)
  {k : ℝ × (Fin n → ℝ) → ℝ} (hk : IsTestR k)
include hZ hk

theorem dTcF_kconv : dTcF (kconv k Z) = kconv (dT k) Z :=
  funext fun x => fderiv_kconv hZ (hk.1.of_le (by simp)) hk.2 x dirT

theorem dXcF_kconv (i : Fin n) : dXcF (kconv k Z) i = kconv (dX k i) Z :=
  funext fun x => fderiv_kconv hZ (hk.1.of_le (by simp)) hk.2 x (dirX i)

theorem dXXcF_kconv (i j : Fin n) : dXXcF (kconv k Z) i j = kconv (dXX k i j) Z := by
  funext x
  have h := hk.dX i
  unfold dXXcF
  rw [dXcF_kconv hZ hk i]
  exact fderiv_kconv hZ (h.1.of_le (by simp)) h.2 x (dirX j)

/-- The classical equation of the mollified function: its residual is the convolution of `Z`
with the residual of the kernel. -/
theorem resid_kconv (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (x : ℝ × (Fin n → ℝ)) :
    dTcF (kconv k Z) x + ∑ i, ∑ j, (A i j : ℂ) * dXXcF (kconv k Z) i j x -
        (lam : ℂ) * kconv k Z x =
      ∫ t, Z t * (adjOp A lam (fun s => k (x - s)) t : ℂ) := by
  simp only [dTcF_kconv hZ hk, dXXcF_kconv hZ hk, kconv_apply]
  have iT := integrable_kernel_mul hZ hk.dT.continuous hk.dT.2 x
  have iX := fun i j => integrable_kernel_mul hZ (hk.dXX i j).continuous (hk.dXX i j).2 x
  have i0 := integrable_kernel_mul hZ hk.continuous hk.2 x
  have hsum : ∑ i, ∑ j, (A i j : ℂ) * ∫ t, (dXX k i j (x - t) : ℂ) * Z t =
      ∫ t, ∑ i, ∑ j, (A i j : ℂ) * ((dXX k i j (x - t) : ℂ) * Z t) := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (iX i j).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (iX i j).const_mul _]
    exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
  have hX : Integrable (fun t => ∑ i, ∑ j, (A i j : ℂ) * ((dXX k i j (x - t) : ℂ) * Z t))
      volume := integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (iX i j).const_mul _
  have e : ∫ t, ((dT k (x - t) : ℂ) * Z t +
        ∑ i, ∑ j, (A i j : ℂ) * ((dXX k i j (x - t) : ℂ) * Z t) -
        (lam : ℂ) * ((k (x - t) : ℂ) * Z t)) =
      (∫ t, (dT k (x - t) : ℂ) * Z t) +
        (∫ t, ∑ i, ∑ j, (A i j : ℂ) * ((dXX k i j (x - t) : ℂ) * Z t)) -
        (lam : ℂ) * ∫ t, (k (x - t) : ℂ) * Z t := by
    have hTX : Integrable (fun t => (dT k (x - t) : ℂ) * Z t +
        ∑ i, ∑ j, (A i j : ℂ) * ((dXX k i j (x - t) : ℂ) * Z t)) volume := iT.add hX
    rw [integral_sub hTX (i0.const_mul _), integral_add iT hX, integral_const_mul]
  rw [hsum, ← e]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [adjOp_reflect hk x t]
  push_cast
  have hs : (∑ i, ∑ j, (A i j : ℂ) * ((dXX k i j (x - t) : ℂ) * Z t)) =
      Z t * ∑ i, ∑ j, (A i j : ℂ) * (dXX k i j (x - t) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hs]
  ring

end Moll

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
