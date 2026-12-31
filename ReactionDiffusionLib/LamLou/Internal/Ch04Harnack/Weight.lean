/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.ParabolicOp

/-!
# Multiplication by a positive spatial weight (Lam–Lou, Theorem 4.2.2(1))

For `u = w v` with `w > 0` a `C²` function of `x` only, the non-divergence operator (1.1) of `u`
is `w` times a non-divergence operator of `v` with the same principal part:

* `fderiv_fderiv_mul_apply`: `D²(w v)(p, q) = w D²v(p, q) + D w(p) D v(q) + D w(q) D v(p)
  + v D²w(p, q)`;
* `nonDivergenceOp_mul`: `nonDivergenceOp A B C (w v) = w · nonDivergenceOp A B' C' v` with
  `B' = B + w⁻¹ Σ_j (Σ_i (A^{ij} + A^{ji}) ∂_i w) e_j` (`weightDrift`) and
  `C' = C + w⁻¹ (A^{ij} ∂_{ij} w + D w(B))` (`weightZeroth`);
* `parabolicOp_mul`: the same for `parabolicOp` (the weight does not depend on `t`);
* `boundary_mul`: the boundary condition (4.16) for `φ = w v` as an oblique condition for `v`.

Use: in the boundary condition `n_i(a^{ij} ∂_j φ − b^i φ) + p⁰ φ = 0`
of (4.16) the coefficient `p⁰ − b·n` may be negative, while Theorem 1.2.6 asks for `p⁰ ≥ 0`.
With `φ = e^{kρ} φ̃`, `D ρ = s n` on `∂Ω`, `s ≥ s₀ > 0`
(`ObliqueProblem.exists_contDiff_fderiv_eq_mul_inner`), the new coefficient is
`p⁰ − b·n + k s (a n)·n ≥ 0` for `k` large, and `φ̃` solves a non-divergence equation whose
coefficients are bounded in terms of `ρ`, `k` and those of `φ`.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch04Harnack

open Filter Topology TauCeti.PDE

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- `e_i`, the `i`-th standard basis vector. -/
local notation "𝐞" i => EuclideanSpace.single i (1 : ℝ)

/-- **Second derivative of a product.** -/
theorem fderiv_fderiv_mul_apply {w v : E → ℝ} {x : E}
    (hw : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ w y) (hv : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ v y)
    (hw2 : DifferentiableAt ℝ (fderiv ℝ w) x) (hv2 : DifferentiableAt ℝ (fderiv ℝ v) x)
    (p q : E) :
    fderiv ℝ (fderiv ℝ (fun y => w y * v y)) x p q =
      w x * fderiv ℝ (fderiv ℝ v) x p q + fderiv ℝ w x p * fderiv ℝ v x q +
        fderiv ℝ w x q * fderiv ℝ v x p + v x * fderiv ℝ (fderiv ℝ w) x p q := by
  have heq : fderiv ℝ (fun y => w y * v y) =ᶠ[𝓝 x]
      fun y => w y • fderiv ℝ v y + v y • fderiv ℝ w y := by
    filter_upwards [hw, hv] with y hwy hvy
    exact fderiv_mul hwy hvy
  have hwx : DifferentiableAt ℝ w x := hw.self_of_nhds
  have hvx : DifferentiableAt ℝ v x := hv.self_of_nhds
  have hD : HasFDerivAt (fun y => w y • fderiv ℝ v y + v y • fderiv ℝ w y)
      ((w x • fderiv ℝ (fderiv ℝ v) x + (fderiv ℝ w x).smulRight (fderiv ℝ v x)) +
        (v x • fderiv ℝ (fderiv ℝ w) x + (fderiv ℝ v x).smulRight (fderiv ℝ w x))) x :=
    (hwx.hasFDerivAt.smul hv2.hasFDerivAt).add (hvx.hasFDerivAt.smul hw2.hasFDerivAt)
  rw [heq.fderiv_eq, hD.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

/-- The drift `B + w⁻¹ Σ_j (Σ_i (A^{ij} + A^{ji}) ∂_i w) e_j` after the substitution `u = w v`. -/
@[expose] noncomputable def weightDrift (A : E → Matrix (Fin N) (Fin N) ℝ) (B : E → E) (w : E → ℝ)
    (y : E) : E :=
  B y + (w y)⁻¹ • ∑ j, (∑ i, (A y i j + A y j i) * fderiv ℝ w y (𝐞 i)) • (𝐞 j)

/-- The zeroth-order coefficient `C + w⁻¹ (A^{ij} ∂_{ij} w + D w(B))` after `u = w v`. -/
@[expose] noncomputable def weightZeroth (A : E → Matrix (Fin N) (Fin N) ℝ) (B : E → E)
    (C w : E → ℝ) (y : E) : ℝ :=
  C y + (w y)⁻¹ *
    (∑ i, ∑ j, A y i j * fderiv ℝ (fderiv ℝ w) y (𝐞 i) (𝐞 j) + fderiv ℝ w y (B y))

/-- **The substitution `u = w v` in a non-divergence operator.** -/
theorem nonDivergenceOp_mul {A : E → Matrix (Fin N) (Fin N) ℝ} {B : E → E} {C w v : E → ℝ}
    {x : E} (hwpos : w x ≠ 0)
    (hw : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ w y) (hv : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ v y)
    (hw2 : DifferentiableAt ℝ (fderiv ℝ w) x) (hv2 : DifferentiableAt ℝ (fderiv ℝ v) x) :
    nonDivergenceOp A B C (fun y => w y * v y) x =
      w x * nonDivergenceOp A (weightDrift A B w) (weightZeroth A B C w) v x := by
  have hwx : DifferentiableAt ℝ w x := hw.self_of_nhds
  have hvx : DifferentiableAt ℝ v x := hv.self_of_nhds
  have hm : fderiv ℝ (fun y => w y * v y) x = w x • fderiv ℝ v x + v x • fderiv ℝ w x :=
    fderiv_mul hwx hvx
  have hsum : ∀ c : Fin N → ℝ, fderiv ℝ v x (∑ j, c j • (𝐞 j)) =
      ∑ j, c j * fderiv ℝ v x (𝐞 j) := fun c => by simp [map_sum]
  have hmid : ∑ j, (∑ i, (A x i j + A x j i) * fderiv ℝ w x (𝐞 i)) * fderiv ℝ v x (𝐞 j) =
      ∑ i, ∑ j, A x i j * (fderiv ℝ w x (𝐞 i) * fderiv ℝ v x (𝐞 j)) +
        ∑ i, ∑ j, A x i j * (fderiv ℝ w x (𝐞 j) * fderiv ℝ v x (𝐞 i)) := by
    simp only [Finset.sum_mul, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h1 : ∑ i, ∑ j, A x i j * (w x * fderiv ℝ (fderiv ℝ v) x (𝐞 i) (𝐞 j) +
        fderiv ℝ w x (𝐞 i) * fderiv ℝ v x (𝐞 j) + fderiv ℝ w x (𝐞 j) * fderiv ℝ v x (𝐞 i) +
        v x * fderiv ℝ (fderiv ℝ w) x (𝐞 i) (𝐞 j)) =
      w x * ∑ i, ∑ j, A x i j * fderiv ℝ (fderiv ℝ v) x (𝐞 i) (𝐞 j) +
        (∑ i, ∑ j, A x i j * (fderiv ℝ w x (𝐞 i) * fderiv ℝ v x (𝐞 j)) +
          ∑ i, ∑ j, A x i j * (fderiv ℝ w x (𝐞 j) * fderiv ℝ v x (𝐞 i))) +
        v x * ∑ i, ∑ j, A x i j * fderiv ℝ (fderiv ℝ w) x (𝐞 i) (𝐞 j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [nonDivergenceOp_apply, nonDivergenceOp_apply]
  simp only [fderiv_fderiv_mul_apply hw hv hw2 hv2]
  rw [h1, hm, weightDrift, weightZeroth, map_add, map_smul, hsum, ← hmid]
  simp only [add_apply, smul_apply, smul_eq_mul]
  field_simp
  ring

/-- **The substitution `u = w v`, `w = w(x)`, in the parabolic operator (1.1).** -/
theorem parabolicOp_mul {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E}
    {c : E × ℝ → ℝ} {w : E → ℝ} {v : E × ℝ → ℝ} {X : E × ℝ} (hwpos : w X.1 ≠ 0)
    (hw : ∀ᶠ y in 𝓝 X.1, DifferentiableAt ℝ w y)
    (hv : ∀ᶠ y in 𝓝 X.1, DifferentiableAt ℝ (fun z => v (z, X.2)) y)
    (hw2 : DifferentiableAt ℝ (fderiv ℝ w) X.1)
    (hv2 : DifferentiableAt ℝ (fderiv ℝ (fun z => v (z, X.2))) X.1) :
    parabolicOp a b c (fun Y => w Y.1 * v Y) X =
      w X.1 * parabolicOp a
        (fun Y => weightDrift (fun y => a (y, Y.2)) (fun y => b (y, Y.2)) w Y.1)
        (fun Y => weightZeroth (fun y => a (y, Y.2)) (fun y => b (y, Y.2))
          (fun y => c (y, Y.2)) w Y.1) v X := by
  rw [parabolicOp, parabolicOp]
  simp only
  rw [deriv_const_mul_field]
  have h := nonDivergenceOp_mul (A := fun y => a (y, X.2)) (B := fun y => b (y, X.2))
    (C := fun y => c (y, X.2)) hwpos hw hv hw2 hv2
  rw [h, mul_sub]

/-- **The boundary condition (4.16) after `φ = w v`.** If `D φ = w D v + v D w` and
`Σ_i n_i (Σ_j A^{ij} ∂_j φ − B^i φ) + p⁰ φ = 0`, then `D v(p) + p̃⁰ v = 0` with the conormal
`p = Σ_j (Σ_i n_i A^{ij}) e_j` and `p̃⁰ = p⁰ − Σ_i n_i B^i + w⁻¹ D w(p)`. -/
theorem boundary_mul {A : Matrix (Fin N) (Fin N) ℝ} {B n : E} {p0 φ w v : ℝ}
    {Dφ Dw Dv : E →L[ℝ] ℝ} (hw : w ≠ 0) (hφ : φ = w * v) (hD : Dφ = w • Dv + v • Dw)
    (hbc : ∑ i, n i * (∑ j, A i j * Dφ (EuclideanSpace.single j 1) - B i * φ) + p0 * φ = 0) :
    Dv (∑ j, (∑ i, n i * A i j) • (𝐞 j)) +
      (p0 - ∑ i, n i * B i + w⁻¹ * Dw (∑ j, (∑ i, n i * A i j) • (𝐞 j))) * v = 0 := by
  have hsum : ∀ (L : E →L[ℝ] ℝ), L (∑ j, (∑ i, n i * A i j) • (𝐞 j)) =
      ∑ i, n i * ∑ j, A i j * L (𝐞 j) := fun L => by
    simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hbc' : w * (∑ i, n i * ∑ j, A i j * Dv (𝐞 j)) + v * (∑ i, n i * ∑ j, A i j * Dw (𝐞 j))
      - (∑ i, n i * B i) * (w * v) + p0 * (w * v) = 0 := by
    rw [← hbc, hφ, hD]
    simp only [add_apply, smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    ring_nf
  rw [hsum, hsum]
  have : w * ((∑ i, n i * ∑ j, A i j * Dv (𝐞 j)) + (p0 - ∑ i, n i * B i +
      w⁻¹ * ∑ i, n i * ∑ j, A i j * Dw (𝐞 j)) * v) = 0 := by
    rw [← hbc']
    field_simp
    ring
  exact (mul_eq_zero.1 this).resolve_left hw

end ReactionDiffusionLib.LamLou.Internal.Ch04Harnack

end
