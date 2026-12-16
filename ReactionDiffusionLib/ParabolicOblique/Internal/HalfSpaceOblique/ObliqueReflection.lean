/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.LinearChange
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceNeumann.Doubling
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.ModelOperator

/-!
# The oblique reflection along a constant direction `ℓ`

For `k : Fin d` and `ℓ ∈ ℝ^d` with `ℓ^k ≠ 0`, the oblique reflection
`R_ℓ x = x − (2 x^k / ℓ^k) ℓ` (`obliqueRefl k ℓ`, as a matrix) fixes the hyperplane
`{x^k = 0}` pointwise, maps `ℓ` to `−ℓ` and `x^k` to `−x^k`. It is an involution, `|det R_ℓ| = 1`,
so `Φ = (t, x) ↦ (t, R_ℓ x)` preserves Lebesgue measure and exchanges the half-space cylinder
`Q = {t > T, x^k > 0}` with its mirror `{t > T, x^k < 0}`. For `ℓ = e_k`, `R_ℓ` is the reflection
`σ_k` of `HalfSpaceNeumann`.

A function invariant under `R_ℓ` has `D_ℓ u = 0` on `{x^k = 0}` (formally: `D_ℓ (u ∘ R_ℓ) =
−(D_ℓ u) ∘ R_ℓ`). The operator `a^{ij} D_{ij}` commutes with `R_ℓ` when `R_ℓ a R_ℓᵀ = a`, which
holds when `a e_k` is parallel to `ℓ` (`IsConormalDir`: `a^{jk} ℓ^k = a^{kk} ℓ^j` for all `j`),
i.e. when `ℓ` is a multiple of the conormal `a e_k` (`obliqueRefl_conj`; `modelOp_hessComp` in
`Conormal.lean`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The oblique reflection `R_ℓ = I − (2/ℓ^k) ℓ e_kᵀ`, i.e. `R_ℓ x = x − (2 x^k / ℓ^k) ℓ`. -/
noncomputable def obliqueRefl (k : Fin d) (ℓ : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - if j = k then 2 * ℓ i / ℓ k else 0

theorem obliqueRefl_apply (k : Fin d) (ℓ : Fin d → ℝ) (i j : Fin d) :
    obliqueRefl k ℓ i j = (if i = j then 1 else 0) - if j = k then 2 * ℓ i / ℓ k else 0 := rfl

/-- `R_ℓ R_ℓ = 1`. -/
theorem obliqueRefl_mul_self {k : Fin d} {ℓ : Fin d → ℝ} (hℓ : ℓ k ≠ 0) :
    obliqueRefl k ℓ * obliqueRefl k ℓ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have e : ∀ m, obliqueRefl k ℓ i m * obliqueRefl k ℓ m j =
      (if i = m then obliqueRefl k ℓ m j else 0) -
        (if m = k then 2 * ℓ i / ℓ k * obliqueRefl k ℓ m j else 0) := fun m => by
    rw [obliqueRefl_apply k ℓ i m]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun m _ => e m, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true, obliqueRefl_apply]
  by_cases hj : j = k
  · subst hj
    by_cases hij : i = j
    · subst hij; simp only [ite_true]; field_simp; ring
    · simp only [hij, ite_true, ite_false]; field_simp; ring
  · simp [hj, Ne.symm hj]

theorem abs_det_obliqueRefl {k : Fin d} {ℓ : Fin d → ℝ} (hℓ : ℓ k ≠ 0) :
    |(obliqueRefl k ℓ).det| = 1 := by
  have h := congrArg Matrix.det (obliqueRefl_mul_self hℓ)
  rw [Matrix.det_mul, Matrix.det_one] at h
  have h2 : |(obliqueRefl k ℓ).det| * |(obliqueRefl k ℓ).det| = 1 := by
    rw [← abs_mul, h, abs_one]
  nlinarith [abs_nonneg (obliqueRefl k ℓ).det]

/-- `(R_ℓ x)^k = −x^k`. -/
theorem obliqueRefl_mulVec_self {k : Fin d} {ℓ : Fin d → ℝ} (hℓ : ℓ k ≠ 0)
    (x : Fin d → ℝ) : (obliqueRefl k ℓ).mulVec x k = -x k := by
  simp only [Matrix.mulVec, dotProduct, obliqueRefl_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  field_simp
  ring

theorem preimage_obliqueRefl_halfSpace (k : Fin d) (ℓ : Fin d → ℝ) (T : WithBot ℝ) :
    linX (obliqueRefl k ℓ) ⁻¹' halfSpace d T = halfSpace d T := by
  ext z; rfl

theorem preimage_obliqueRefl_neumannCyl {k : Fin d} {ℓ : Fin d → ℝ} (hℓ : ℓ k ≠ 0)
    (T : WithBot ℝ) : linX (obliqueRefl k ℓ) ⁻¹' neumannCyl k T = neumannCylNeg k T := by
  ext z
  simp [neumannCyl, neumannCylNeg, linX, halfSpace, obliqueRefl_mulVec_self hℓ]

theorem preimage_obliqueRefl_neumannCylNeg {k : Fin d} {ℓ : Fin d → ℝ} (hℓ : ℓ k ≠ 0)
    (T : WithBot ℝ) : linX (obliqueRefl k ℓ) ⁻¹' neumannCylNeg k T = neumannCyl k T := by
  ext z
  simp [neumannCyl, neumannCylNeg, linX, halfSpace, obliqueRefl_mulVec_self hℓ]

@[simp] theorem linX_obliqueRefl_linX_obliqueRefl {k : Fin d} {ℓ : Fin d → ℝ} (hℓ : ℓ k ≠ 0)
    (z : ℝ × (Fin d → ℝ)) : linX (obliqueRefl k ℓ) (linX (obliqueRefl k ℓ) z) = z := by
  rw [linX_linX, obliqueRefl_mul_self hℓ]
  simp [linX]

/-- `a e_k` is parallel to `ℓ`: `a^{jk} ℓ^k = a^{kk} ℓ^j` for all `j` (for `ℓ^k ≠ 0`: `ℓ` is a
multiple of the conormal `a e_k`). -/
def IsConormalDir (A : Matrix (Fin d) (Fin d) ℝ) (k : Fin d) (ℓ : Fin d → ℝ) : Prop :=
  ∀ j, A j k * ℓ k = A k k * ℓ j

/-- The conormal `ℓ = A e_k` itself satisfies `IsConormalDir A k ℓ`. -/
theorem isConormalDir_col (A : Matrix (Fin d) (Fin d) ℝ) (k : Fin d) :
    IsConormalDir A k fun j => A j k := fun _ => mul_comm _ _

/-- For `ℓ = e_k`, `IsConormalDir A k ℓ` is the Neumann condition `A^{jk} = 0` (`j ≠ k`) of
`HalfSpaceNeumann`. -/
theorem isConormalDir_single_iff (A : Matrix (Fin d) (Fin d) ℝ) (k : Fin d) :
    IsConormalDir A k (Pi.single k 1) ↔ ∀ j, j ≠ k → A j k = 0 := by
  constructor
  · intro h j hj
    simpa [hj] using h j
  · intro h j
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj, h j hj]

/-- `R_ℓ A R_ℓᵀ = A` for symmetric `A` with `A e_k ∥ ℓ`. -/
theorem obliqueRefl_conj {k : Fin d} {ℓ : Fin d → ℝ} (hℓ : ℓ k ≠ 0)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i j, A i j = A j i) (hc : IsConormalDir A k ℓ)
    (i n : Fin d) :
    ∑ j, ∑ m, obliqueRefl k ℓ i j * A j m * obliqueRefl k ℓ n m = A i n := by
  have hi : A i k = A k k * ℓ i / ℓ k := by
    rw [eq_div_iff hℓ]; exact hc i
  have hn : A k n = A k k * ℓ n / ℓ k := by
    rw [hA k n, eq_div_iff hℓ]; exact hc n
  simp only [obliqueRefl_apply, sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, mul_ite,
    one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [hi, hn]
  field_simp
  ring

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
