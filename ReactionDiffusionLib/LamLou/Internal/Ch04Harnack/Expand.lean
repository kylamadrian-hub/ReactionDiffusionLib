/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch04.DivParabolicOp
public import ReactionDiffusionLib.LamLou.Ch04.AdjointDivParabolicOp
public import ReactionDiffusionLib.LamLou.Ch01.ParabolicOp

/-!
# Divergence-form operators in non-divergence form (Lam–Lou, Theorem 4.2.2(1))

Where `a^{ij}(·, t)`, `b^i(·, t)` are differentiable at `x` and `D_x φ(·, t)` is differentiable
at `x`, the operators of (4.15) and (4.19) are non-divergence operators (1.1):

* `divParabolicOp_eq`: `∂_t φ − ∂_i(a^{ij} ∂_j φ) + ∂_i(b^i φ) = ∂_t φ − a^{ij} D_{ij} φ
  − b̃^j D_j φ − c̃ φ` with `b̃^j = Σ_i ∂_i a^{ij} − b^j` (`divDrift`) and `c̃ = −Σ_i ∂_i b^i`
  (`divZeroth`);
* `adjointDivParabolicOp_eq`: `−∂_t ψ − ∂_j(a^{ij} ∂_i ψ) − b^i ∂_i ψ = −∂_t ψ
  − (aᵀ)^{ij} D_{ij} ψ − b̂^i D_i ψ` with `b̂^i = Σ_j ∂_j a^{ij} + b^i` (`adjDrift`).

These are the expansions used to apply the non-divergence Harnack inequality (Theorem 1.2.6) to
the Floquet bundle `φ` and to the time-reversed adjoint bundle `ψ`.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch04Harnack

open TauCeti.PDE

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- `e_i`, the `i`-th standard basis vector. -/
local notation "𝐞" i => EuclideanSpace.single i (1 : ℝ)

/-- Derivative of `y ↦ D u(y) v` for a fixed vector `v`. -/
theorem hasFDerivAt_fderiv_apply {u : E → ℝ} {x : E}
    (hu : DifferentiableAt ℝ (fderiv ℝ u) x) (v : E) :
    HasFDerivAt (fun y => fderiv ℝ u y v)
      ((fderiv ℝ (fderiv ℝ u) x).flip v) x := by
  have h := hu.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  convert h using 1
  ext w
  simp

/-- **The divergence term `Σ_i ∂_i (Σ_j A^{ij} ∂_j u)`, expanded.** -/
theorem sum_fderiv_flux {A : E → Matrix (Fin N) (Fin N) ℝ} {u : E → ℝ} {x : E}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x)
    (hu : DifferentiableAt ℝ (fderiv ℝ u) x) :
    ∑ i, fderiv ℝ (fun y => ∑ j, A y i j * fderiv ℝ u y (𝐞 j)) x (𝐞 i) =
      ∑ i, ∑ j, A x i j * fderiv ℝ (fderiv ℝ u) x (𝐞 i) (𝐞 j) +
        ∑ j, (∑ i, fderiv ℝ (fun y => A y i j) x (𝐞 i)) * fderiv ℝ u x (𝐞 j) := by
  have hterm : ∀ i, fderiv ℝ (fun y => ∑ j, A y i j * fderiv ℝ u y (𝐞 j)) x (𝐞 i) =
      ∑ j, (A x i j * fderiv ℝ (fderiv ℝ u) x (𝐞 i) (𝐞 j) +
        fderiv ℝ (fun y => A y i j) x (𝐞 i) * fderiv ℝ u x (𝐞 j)) := fun i => by
    have h : HasFDerivAt (fun y => ∑ j, A y i j * fderiv ℝ u y (𝐞 j))
        (∑ j, (A x i j • (fderiv ℝ (fderiv ℝ u) x).flip (𝐞 j) +
          fderiv ℝ u x (𝐞 j) • fderiv ℝ (fun y => A y i j) x)) x := by
      refine HasFDerivAt.fun_sum fun j _ => ?_
      exact (hA i j).hasFDerivAt.mul (hasFDerivAt_fderiv_apply hu (𝐞 j))
    rw [h.fderiv]
    simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [hterm, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]

/-- **The term `Σ_i ∂_i (B^i u)`, expanded.** -/
theorem sum_fderiv_mul {B : E → E} {u : E → ℝ} {x : E}
    (hB : ∀ i, DifferentiableAt ℝ (fun y => B y i) x) (hu : DifferentiableAt ℝ u x) :
    ∑ i, fderiv ℝ (fun y => B y i * u y) x (𝐞 i) =
      (∑ i, fderiv ℝ (fun y => B y i) x (𝐞 i)) * u x + ∑ i, B x i * fderiv ℝ u x (𝐞 i) := by
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : HasFDerivAt (fun y => B y i * u y)
      (B x i • fderiv ℝ u x + u x • fderiv ℝ (fun y => B y i) x) x :=
    (hB i).hasFDerivAt.mul hu.hasFDerivAt
  rw [h.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- `D u(x)(Σ_j c_j e_j) = Σ_j c_j ∂_j u(x)`. -/
theorem fderiv_apply_sum_single (L : E →L[ℝ] ℝ) (c : Fin N → ℝ) :
    L (∑ j, c j • (𝐞 j)) = ∑ j, c j * L (𝐞 j) := by
  simp [map_sum, map_smul, smul_eq_mul]

/-- The drift `b̃^j = Σ_i ∂_i a^{ij} − b^j` of the expanded operator (4.15). -/
@[expose] noncomputable def divDrift (a : E × ℝ → Matrix (Fin N) (Fin N) ℝ) (b : E × ℝ → E)
    (X : E × ℝ) : E :=
  ∑ j, (∑ i, fderiv ℝ (fun y => a (y, X.2) i j) X.1 (𝐞 i) - b X j) • (𝐞 j)

/-- The zeroth-order coefficient `c̃ = −Σ_i ∂_i b^i` of the expanded operator (4.15). -/
@[expose] noncomputable def divZeroth (b : E × ℝ → E) (X : E × ℝ) : ℝ :=
  -∑ i, fderiv ℝ (fun y => b (y, X.2) i) X.1 (𝐞 i)

/-- The drift `b̂^i = Σ_j ∂_j a^{ij} + b^i` of the expanded adjoint operator (4.19). -/
@[expose] noncomputable def adjDrift (a : E × ℝ → Matrix (Fin N) (Fin N) ℝ) (b : E × ℝ → E)
    (X : E × ℝ) : E :=
  ∑ i, (∑ j, fderiv ℝ (fun y => a (y, X.2) i j) X.1 (𝐞 j) + b X i) • (𝐞 i)

/-- **(4.15) in non-divergence form.** At a point where `a(·, t)`, `b(·, t)` and
`D_x φ(·, t)` are differentiable, `divParabolicOp a b φ = parabolicOp a b̃ c̃ φ`. -/
theorem divParabolicOp_eq {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E}
    {φ : E × ℝ → ℝ} {X : E × ℝ}
    (ha : ∀ i j, DifferentiableAt ℝ (fun y => a (y, X.2) i j) X.1)
    (hb : ∀ i, DifferentiableAt ℝ (fun y => b (y, X.2) i) X.1)
    (hφ : DifferentiableAt ℝ (fun y => φ (y, X.2)) X.1)
    (hφ2 : DifferentiableAt ℝ (fderiv ℝ (fun y => φ (y, X.2))) X.1) :
    divParabolicOp a b φ X = parabolicOp a (divDrift a b) (divZeroth b) φ X := by
  have h1 := sum_fderiv_flux (A := fun y => a (y, X.2)) ha hφ2
  have h2 := sum_fderiv_mul (B := fun y => b (y, X.2)) hb hφ
  beta_reduce at h1 h2
  rw [divParabolicOp, parabolicOp, nonDivergenceOp_apply, h1, h2, divDrift, divZeroth,
    fderiv_apply_sum_single]
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

/-- **(4.19) in non-divergence form.** At a point where `a(·, t)` and `D_x ψ(·, t)` are
differentiable, `adjointDivParabolicOp a b ψ = −∂_t ψ − nonDivergenceOp aᵀ b̂ 0 ψ(·, t)`. -/
theorem adjointDivParabolicOp_eq {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E}
    {ψ : E × ℝ → ℝ} {X : E × ℝ}
    (ha : ∀ i j, DifferentiableAt ℝ (fun y => a (y, X.2) i j) X.1)
    (hψ2 : DifferentiableAt ℝ (fderiv ℝ (fun y => ψ (y, X.2))) X.1) :
    adjointDivParabolicOp a b ψ X = -deriv (fun s => ψ (X.1, s)) X.2 -
      nonDivergenceOp (fun y => (a (y, X.2)).transpose) (fun y => adjDrift a b (y, X.2))
        (fun _ => 0) (fun y => ψ (y, X.2)) X.1 := by
  have h1 := sum_fderiv_flux (A := fun y => (a (y, X.2)).transpose) (fun i j => ha j i) hψ2
  simp only [Matrix.transpose_apply] at h1
  rw [adjointDivParabolicOp, nonDivergenceOp_apply, h1, adjDrift, fderiv_apply_sum_single]
  simp only [Matrix.transpose_apply, add_mul, Finset.sum_add_distrib, zero_mul, add_zero]
  ring

end ReactionDiffusionLib.LamLou.Internal.Ch04Harnack

end
