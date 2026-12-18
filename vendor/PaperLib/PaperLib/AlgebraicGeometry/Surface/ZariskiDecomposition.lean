module

public import Mathlib.LinearAlgebra.Matrix.PosDef

import TauCeti.LinearAlgebra.Matrix.ZMatrix

/-!
# Stieltjes Matrices and the Fujita–Zariski Decomposition of Surface Divisors

On a smooth projective surface, distinct prime curves intersect nonnegatively. Whenever a divisor
class $D$ splits as $D = P + N$ into a nef class $P$ and an effective combination
$N = \sum_{i \in S} w_i E_i$ ($w_i > 0$) of prime curves whose intersection matrix
$G = (E_i \cdot E_j)_{i, j \in S}$ is negative definite and satisfies $P \cdot E_i = 0$ for all
$i \in S$, the negated Gram matrix $M = -G$ is a Stieltjes matrix (symmetric, positive definite,
with nonpositive off-diagonal entries). Zariski (1962) and Fujita (1979) proved that inverse
monotonicity of Stieltjes matrices makes $N$ coefficientwise minimal among all effective divisors
$N'$ with $D - N'$ nef, yielding unconditional uniqueness and constructive inversion formulas.

Working on canonical `Matrix` and `LinearMap.BilinForm` carriers over linearly ordered rings and
fields, this module develops:

1. **Z-matrices and Stieltjes matrices**: `Matrix.IsZMatrix`, `Matrix.IsStieltjes`, the trivial-star
   bridge `Matrix.isStieltjes_iff_posDef`, inverse monotonicity
   `Matrix.IsStieltjes.nonneg_of_mulVec_nonneg` via
   `Matrix.posPart_dotProduct_mulVec_negPart_nonpos`, invertibility (`Matrix.IsStieltjes.isUnit`,
   `Matrix.IsStieltjes.det_ne_zero`), symmetry and entrywise nonnegativity of $M^{-1}$ with strict
   diagonal positivity (`Matrix.IsStieltjes.isSymm_inv`, `Matrix.IsStieltjes.inv_apply_nonneg`,
   `Matrix.IsStieltjes.inv_diag_pos`), and principal submatrix inheritance
   (`Matrix.IsStieltjes.submatrix_of_injective`).
2. **Prime curve families, relative nefness, and Zariski decompositions**:
   `LinearMap.BilinForm.IsPrimeCurveFamily`, `LinearMap.BilinForm.IsRelNef`,
   `LinearMap.BilinForm.negGramMatrix`, `LinearMap.BilinForm.IsExceptionalCurveFinset`,
   `LinearMap.BilinForm.IsZariskiWitness`, and `LinearMap.BilinForm.IsZariskiDecomposition`.
3. **Fujita extremal dominance, uniqueness, and constructive Stieltjes projection**: linear
   independence of exceptional curves, orthogonality $B(P, N) = 0$, negative definiteness
   $B(N, N) \le 0$, volume excess $B(D, D) = B(P, P) + B(N, N) \le B(P, P)$, Fujita's dominance
   $w(\omega) \le u(\omega)$ (`LinearMap.BilinForm.IsZariskiWitness.le_of_isRelNef_sub`),
   uniqueness $w_1 = w_2, N_1 = N_2, P_1 = P_2$, and constructive Stieltjes projection
   (`LinearMap.BilinForm.zariskiCoeffVec`, `LinearMap.BilinForm.zariskiNegPart`,
   `LinearMap.BilinForm.zariskiPosPart`).
4. **Authentic $A_2$ surface witnesses**: the $2 \times 2$ rational $A_2$ Cartan matrix with
   strictly positive inverse $\frac{1}{3}\begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$, a rational
   surface model $\mathbb{Q} \times \mathbb{Q} \times \mathbb{Q}$ with two intersecting
   $(-2)$-curves $E_1, E_2$ where $B(D, E_1) < 0$ and $B(D, E_2) = 0$ forces both $w(E_1) > 0$ and
   $w(E_2) > 0$, and negative witnesses for `Matrix.IsStieltjes` and
   `LinearMap.BilinForm.IsZariskiDecomposition`.

## Main declarations

* `Matrix`: `IsZMatrix`, `IsStieltjes`, `isStieltjes_iff_posDef`,
  `IsStieltjes.nonneg_of_mulVec_nonneg`, `IsStieltjes.mulVec_injective`, `IsStieltjes.isUnit`,
  `IsStieltjes.det_ne_zero`, `IsStieltjes.isSymm_inv`, `IsStieltjes.inv_apply_nonneg`,
  `IsStieltjes.inv_diag_pos`, `IsStieltjes.submatrix_of_injective`, `cartanA2Rat`,
  `isStieltjes_cartanA2Rat`, `inv_cartanA2Rat_apply`, `affineA1Rat`,
  `exists_isZMatrix_and_not_fin_two_rat`, `exists_isStieltjes_and_not_fin_two_rat`.
* `LinearMap.BilinForm`: `IsPrimeCurveFamily`, `IsRelNef`, `negGramMatrix`,
  `IsExceptionalCurveFinset`, `IsZariskiWitness`, `IsZariskiDecomposition`,
  `IsExceptionalCurveFinset.linearIndependent`, `IsZariskiWitness.linearIndependent_support`,
  `IsZariskiWitness.apply_pos_neg`, `IsZariskiWitness.apply_neg_self_nonpos`,
  `IsZariskiWitness.apply_neg_self_eq_zero_iff`, `IsZariskiWitness.coeff_eq_zero_iff_neg_eq_zero`,
  `IsZariskiWitness.apply_self_eq_add`, `IsZariskiWitness.apply_self_le_pos`,
  `IsZariskiWitness.apply_self_eq_pos_iff_neg_eq_zero`,
  `IsZariskiWitness.apply_self_eq_pos_iff_isRelNef`, `IsZariskiWitness.le_of_isRelNef_sub`,
  `IsZariskiWitness.coeff_unique`, `IsZariskiWitness.neg_unique`, `IsZariskiWitness.pos_unique`,
  `IsZariskiDecomposition.unique`, `zariskiCoeffVec`, `zariskiNegPart`, `zariskiPosPart`,
  `apply_sub_sum_eq_zero_iff_eq_zariskiCoeffVec`, `zariskiCoeffVec_nonneg`,
  `isZariskiDecomposition_zariskiPosPart_zariskiNegPart`,
  `isZariskiDecomposition_iff_eq_zariskiPosPart_zariskiNegPart`, `a2SurfaceForm`, `a2CurveFamily`,
  `a2Divisor`, `isZariskiWitness_a2Divisor`, `exists_a2_zariski_propagation_witness`,
  `not_isZariskiDecomposition_neg_polarization_a2SurfaceForm`,
  `exists_isPrimeCurveFamily_and_not_a2SurfaceForm`, `exists_isRelNef_and_not_a2SurfaceForm`,
  `exists_isExceptionalCurveFinset_and_not_a2SurfaceForm`,
  `exists_isZariskiWitness_and_not_a2SurfaceForm`,
  `exists_isZariskiDecomposition_and_not_a2SurfaceForm`.
-/
public section

open scoped Matrix

/-! ### Z-matrices, Stieltjes matrices, and inverse nonnegativity -/

namespace Matrix
section ZMatrix
variable {ι κ R : Type*}
/-- A square matrix `M : Matrix ι ι R` is a **Z-matrix** if every off-diagonal entry is
nonpositive (`i ≠ j → M i j ≤ 0`). -/
def IsZMatrix [LE R] [Zero R] (M : Matrix ι ι R) : Prop :=
  ∀ ⦃i j : ι⦄, i ≠ j → M i j ≤ 0
/-- Definitional unfolding of `Matrix.IsZMatrix`. -/
theorem isZMatrix_def [LE R] [Zero R] (M : Matrix ι ι R) :
    M.IsZMatrix = ∀ ⦃i j : ι⦄, i ≠ j → M i j ≤ 0 := by rfl
/-- Entrywise characterization of `Matrix.IsZMatrix`. -/
@[grind =] theorem isZMatrix_iff [LE R] [Zero R] {M : Matrix ι ι R} :
    M.IsZMatrix ↔ ∀ ⦃i j : ι⦄, i ≠ j → M i j ≤ 0 := Iff.rfl
/-- Off-diagonal entry bound for a Z-matrix. -/
theorem IsZMatrix.offDiag_nonpos [LE R] [Zero R] {M : Matrix ι ι R} (hM : M.IsZMatrix)
    {i j : ι} (hij : i ≠ j) : M i j ≤ 0 := hM hij
/-- The zero matrix is a Z-matrix. -/
theorem isZMatrix_zero [Preorder R] [Zero R] : (0 : Matrix ι ι R).IsZMatrix :=
  fun _ _ _ ↦ le_rfl
/-- Every diagonal matrix is a Z-matrix. -/
theorem isZMatrix_diagonal [DecidableEq ι] [Preorder R] [Zero R] (d : ι → R) :
    (diagonal d).IsZMatrix := fun _ _ hij ↦ by rw [diagonal_apply_ne _ hij]
/-- Transposing preserves the Z-matrix property. -/
theorem IsZMatrix.transpose [LE R] [Zero R] {M : Matrix ι ι R} (hM : M.IsZMatrix) :
    Mᵀ.IsZMatrix := fun _ _ hij ↦ hM hij.symm
/-- A matrix transpose is a Z-matrix iff the original matrix is a Z-matrix. -/
theorem isZMatrix_transpose_iff [LE R] [Zero R] {M : Matrix ι ι R} :
    Mᵀ.IsZMatrix ↔ M.IsZMatrix := ⟨fun h ↦ h.transpose, fun h ↦ h.transpose⟩
/-- Adding two Z-matrices produces a Z-matrix. -/
theorem IsZMatrix.add [AddZeroClass R] [Preorder R] [AddLeftMono R]
    {M N : Matrix ι ι R} (hM : M.IsZMatrix) (hN : N.IsZMatrix) :
    (M + N).IsZMatrix := fun _ _ hij ↦ add_nonpos (hM hij) (hN hij)
/-- Scaling a Z-matrix by a nonnegative scalar preserves the Z-matrix property. -/
theorem IsZMatrix.smul_of_nonneg [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {M : Matrix ι ι R} (hM : M.IsZMatrix) {c : R} (hc : 0 ≤ c) :
    (c • M).IsZMatrix := fun _ _ hij ↦ mul_nonpos_of_nonneg_of_nonpos hc (hM hij)
/-- Principal submatrices along injective maps inherit the Z-matrix property. -/
theorem IsZMatrix.submatrix_of_injective [LE R] [Zero R] {M : Matrix ι ι R}
    (hM : M.IsZMatrix) {f : κ → ι} (hf : Function.Injective f) :
    (M.submatrix f f).IsZMatrix := fun _ _ hij ↦ hM (hf.ne hij)
/-- Principal reindexing along an equivalence preserves `Matrix.IsZMatrix`. -/
theorem isZMatrix_submatrix_equiv [LE R] [Zero R] {M : Matrix ι ι R} (e : κ ≃ ι) :
    (M.submatrix e e).IsZMatrix ↔ M.IsZMatrix :=
  ⟨fun h ↦ by simpa using h.submatrix_of_injective e.symm.injective,
    fun h ↦ h.submatrix_of_injective e.injective⟩
end ZMatrix

section StieltjesDefs
variable {ι κ R : Type*} [Fintype ι] [Fintype κ]
/-- A finite square matrix `M : Matrix ι ι R` is a **Stieltjes matrix** if it is symmetric, is a
Z-matrix (`i ≠ j → M i j ≤ 0`), and has strictly positive quadratic form
(`0 < x ⬝ᵥ M *ᵥ x` for every `x ≠ 0`). -/
def IsStieltjes [CommSemiring R] [PartialOrder R] (M : Matrix ι ι R) : Prop :=
  M.IsSymm ∧ M.IsZMatrix ∧ ∀ ⦃x : ι → R⦄, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x
/-- Definitional unfolding of `Matrix.IsStieltjes`. -/
theorem isStieltjes_def [CommSemiring R] [PartialOrder R] (M : Matrix ι ι R) :
    M.IsStieltjes =
      (M.IsSymm ∧ M.IsZMatrix ∧
        ∀ ⦃x : ι → R⦄, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x) := by rfl
/-- Characterization of `Matrix.IsStieltjes` via symmetry, Z-matrix off-diagonal nonpositivity,
and positive definiteness of the quadratic form. -/
@[grind =] theorem isStieltjes_iff [CommSemiring R] [PartialOrder R] {M : Matrix ι ι R} :
    M.IsStieltjes ↔
      M.IsSymm ∧ M.IsZMatrix ∧
        ∀ ⦃x : ι → R⦄, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x := Iff.rfl
/-- Every Stieltjes matrix is symmetric. -/
theorem IsStieltjes.isSymm [CommSemiring R] [PartialOrder R] {M : Matrix ι ι R}
    (hM : M.IsStieltjes) : M.IsSymm := hM.1
/-- Every Stieltjes matrix is a Z-matrix. -/
theorem IsStieltjes.isZMatrix [CommSemiring R] [PartialOrder R] {M : Matrix ι ι R}
    (hM : M.IsStieltjes) : M.IsZMatrix := hM.2.1
/-- Every nonzero vector has strictly positive quadratic form under a Stieltjes matrix. -/
theorem IsStieltjes.dotProduct_mulVec_pos [CommSemiring R] [PartialOrder R] {M : Matrix ι ι R}
    (hM : M.IsStieltjes) {x : ι → R} (hx : x ≠ 0) : 0 < x ⬝ᵥ M *ᵥ x := hM.2.2 hx
/-- Over a commutative ring equipped with the trivial star operation, `M.IsStieltjes` holds if and
only if `M` is a Z-matrix and `M.PosDef`. -/
theorem isStieltjes_iff_posDef [CommRing R] [PartialOrder R] [StarRing R] [TrivialStar R]
    {M : Matrix ι ι R} : M.IsStieltjes ↔ M.IsZMatrix ∧ M.PosDef := by
  rw [isStieltjes_iff, posDef_iff_dotProduct_mulVec, isHermitian_iff_isSymm]
  simp only [star_trivial]; tauto
/-- Every Stieltjes matrix over a commutative ring with trivial star is positive definite. -/
theorem IsStieltjes.posDef [CommRing R] [PartialOrder R] [StarRing R] [TrivialStar R]
    {M : Matrix ι ι R} (hM : M.IsStieltjes) : M.PosDef := (isStieltjes_iff_posDef.mp hM).2
/-- Every matrix on an empty index type is vacuously a Stieltjes matrix. -/
theorem isStieltjes_of_isEmpty [IsEmpty ι] [CommSemiring R] [PartialOrder R]
    (M : Matrix ι ι R) : M.IsStieltjes :=
  ⟨Matrix.ext fun i _ ↦ isEmptyElim i, fun i _ _ ↦ isEmptyElim i,
    fun _ hx ↦ (hx (funext fun i ↦ isEmptyElim i)).elim⟩
/-- Transposing preserves the Stieltjes property. -/
theorem IsStieltjes.transpose [CommSemiring R] [PartialOrder R] {M : Matrix ι ι R}
    (hM : M.IsStieltjes) : Mᵀ.IsStieltjes := by rw [hM.isSymm.eq]; exact hM
/-- A matrix transpose is a Stieltjes matrix iff the original matrix is Stieltjes. -/
theorem isStieltjes_transpose_iff [CommSemiring R] [PartialOrder R]
    {M : Matrix ι ι R} : Mᵀ.IsStieltjes ↔ M.IsStieltjes :=
  ⟨fun h ↦ by simpa using h.transpose, fun h ↦ h.transpose⟩
/-- Every diagonal entry of a Stieltjes matrix over a nontrivial ordered ring is positive. -/
theorem IsStieltjes.diag_pos [CommSemiring R] [PartialOrder R] [Nontrivial R]
    {M : Matrix ι ι R} (hM : M.IsStieltjes) (i : ι) : 0 < M i i := by
  classical
  have hne : (Pi.single i (1 : R) : ι → R) ≠ 0 := Function.ne_iff.mpr ⟨i, by simp⟩
  simpa using hM.dotProduct_mulVec_pos hne
/-- The quadratic form of a Stieltjes matrix is nonnegative on every vector. -/
theorem IsStieltjes.dotProduct_mulVec_nonneg [CommSemiring R] [PartialOrder R]
    {M : Matrix ι ι R} (hM : M.IsStieltjes) (x : ι → R) : 0 ≤ x ⬝ᵥ M *ᵥ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact (hM.dotProduct_mulVec_pos hx).le
/-- **Principal submatrix inheritance for Stieltjes matrices**: along any injection `f : κ → ι`
between finite index types, `M.submatrix f f` is again a Stieltjes matrix. -/
theorem IsStieltjes.submatrix_of_injective [CommSemiring R] [PartialOrder R]
    {M : Matrix ι ι R} (hM : M.IsStieltjes) {f : κ → ι} (hf : Function.Injective f) :
    (M.submatrix f f).IsStieltjes := by
  classical
  refine ⟨hM.isSymm.submatrix f, hM.isZMatrix.submatrix_of_injective hf, fun y hy ↦ ?_⟩
  set x : ι → R := Function.extend f y (0 : ι → R)
  have hxf : ∀ k : κ, x (f k) = y k := fun k ↦ hf.extend_apply y (0 : ι → R) k
  have hx_ne : x ≠ 0 := Function.ne_iff.mpr <| by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hy; exact ⟨f k, by simpa [hxf k] using hk⟩
  have hsupp : ∀ i ∉ Finset.univ.image f, x i = 0 := fun i hi ↦
    Function.extend_apply' y (0 : ι → R) i (by simpa using hi)
  have hsum : x ⬝ᵥ M *ᵥ x = y ⬝ᵥ (M.submatrix f f) *ᵥ y := by
    calc
      x ⬝ᵥ M *ᵥ x = ∑ i, ∑ j, x i * (M i j * x j) := by
        simp [dotProduct, mulVec, Finset.mul_sum]
      _ = ∑ i ∈ Finset.univ.image f, ∑ j ∈ Finset.univ.image f, x i * (M i j * x j) := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
          intro j _ hj; simp [hsupp j hj]
        · intro i _ hi; simp [hsupp i hi]
      _ = ∑ k₁ : κ, ∑ k₂ : κ, x (f k₁) * (M (f k₁) (f k₂) * x (f k₂)) := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ hf h)]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_image (fun _ _ _ _ h ↦ hf h)
      _ = y ⬝ᵥ (M.submatrix f f) *ᵥ y := by simp [dotProduct, mulVec, Finset.mul_sum, hxf]
  exact hsum ▸ hM.dotProduct_mulVec_pos hx_ne
/-- Principal reindexing along an equivalence preserves `Matrix.IsStieltjes`. -/
theorem isStieltjes_submatrix_equiv [CommSemiring R] [PartialOrder R] {M : Matrix ι ι R}
    (e : κ ≃ ι) :
    (M.submatrix e e).IsStieltjes ↔ M.IsStieltjes :=
  ⟨fun h ↦ by simpa using h.submatrix_of_injective e.symm.injective,
    fun h ↦ h.submatrix_of_injective e.injective⟩
end StieltjesDefs

section StieltjesOrderedRing
variable {ι R : Type*} [Fintype ι] [CommRing R]
/-- Multiplication of vectors by a Stieltjes matrix is injective. -/
theorem IsStieltjes.mulVec_injective [PartialOrder R] {M : Matrix ι ι R}
    (hM : M.IsStieltjes) : Function.Injective M.mulVec := fun _ _ hxy ↦ by
  by_contra hne
  have hpos := hM.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  rw [mulVec_sub, hxy, sub_self, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
/-- **Inverse monotonicity of Stieltjes matrices**: over any linearly ordered commutative ring, if
`M` is a Stieltjes matrix and `0 ≤ M *ᵥ x` entrywise, then `0 ≤ x` entrywise. -/
theorem IsStieltjes.nonneg_of_mulVec_nonneg [LinearOrder R] [IsStrictOrderedRing R]
    {M : Matrix ι ι R} (hM : M.IsStieltjes) {x : ι → R} (hx : 0 ≤ M *ᵥ x) : 0 ≤ x := by
  have hnn : 0 ≤ x⁻ ⬝ᵥ M *ᵥ x :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (negPart_nonneg x i) (hx i)
  have hexp : x⁻ ⬝ᵥ M *ᵥ x = x⁺ ⬝ᵥ M *ᵥ x⁻ - x⁻ ⬝ᵥ M *ᵥ x⁻ := by
    calc
      x⁻ ⬝ᵥ M *ᵥ x = x⁻ ⬝ᵥ M *ᵥ (x⁺ - x⁻) := by rw [posPart_sub_negPart]
      _ = x⁻ ⬝ᵥ M *ᵥ x⁺ - x⁻ ⬝ᵥ M *ᵥ x⁻ := by rw [mulVec_sub, dotProduct_sub]
      _ = x⁺ ⬝ᵥ M *ᵥ x⁻ - x⁻ ⬝ᵥ M *ᵥ x⁻ := by
        rw [hM.isSymm.dotProduct_mulVec_comm]
  have hoff : x⁺ ⬝ᵥ M *ᵥ x⁻ ≤ 0 :=
    posPart_dotProduct_mulVec_negPart_nonpos (fun _ _ hij ↦ hM.isZMatrix hij) x
  have hle : x⁻ ⬝ᵥ M *ᵥ x⁻ ≤ 0 := by linarith
  have hneg0 : x⁻ = 0 := by by_contra hne; exact (hM.dotProduct_mulVec_pos hne).not_ge hle
  exact negPart_eq_zero.mp hneg0
/-- Comparison monotonicity for Stieltjes matrices: `M *ᵥ x ≤ M *ᵥ y` implies `x ≤ y`. -/
theorem IsStieltjes.le_of_mulVec_le [LinearOrder R] [IsStrictOrderedRing R]
    {M : Matrix ι ι R} (hM : M.IsStieltjes) {x y : ι → R}
    (hxy : M *ᵥ x ≤ M *ᵥ y) : x ≤ y := by
  have hnn : 0 ≤ M *ᵥ (y - x) := by rw [mulVec_sub]; exact fun i ↦ sub_nonneg.mpr (hxy i)
  exact fun i ↦ sub_nonneg.mp (hM.nonneg_of_mulVec_nonneg hnn i)
end StieltjesOrderedRing

section StieltjesField
variable {ι K : Type*} [Fintype ι] [Field K]
/-- Every Stieltjes matrix over a partially ordered field is invertible in `Matrix ι ι K`. -/
theorem IsStieltjes.isUnit [DecidableEq ι] [PartialOrder K] {M : Matrix ι ι K}
    (hM : M.IsStieltjes) : IsUnit M := mulVec_injective_iff_isUnit.mp hM.mulVec_injective
/-- Every Stieltjes matrix over a partially ordered field has nonzero determinant. -/
theorem IsStieltjes.det_ne_zero [DecidableEq ι] [PartialOrder K] {M : Matrix ι ι K}
    (hM : M.IsStieltjes) : M.det ≠ 0 := ((isUnit_iff_isUnit_det M).mp hM.isUnit).ne_zero
/-- The inverse of a Stieltjes matrix is symmetric. -/
theorem IsStieltjes.isSymm_inv [DecidableEq ι] [PartialOrder K] {M : Matrix ι ι K}
    (hM : M.IsStieltjes) : M⁻¹.IsSymm := by rw [IsSymm, transpose_nonsing_inv, hM.isSymm.eq]
/-- **Entrywise nonnegativity of the inverse of a Stieltjes matrix**: over a linearly ordered
field, every entry `(M⁻¹) i j` of `M⁻¹` satisfies `0 ≤ (M⁻¹) i j`. -/
theorem IsStieltjes.inv_apply_nonneg [DecidableEq ι] [LinearOrder K] [IsStrictOrderedRing K]
    {M : Matrix ι ι K} (hM : M.IsStieltjes) (i j : ι) : 0 ≤ M⁻¹ i j := by
  have hunit : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hM.isUnit
  set v : ι → K := M⁻¹ *ᵥ Pi.single j (1 : K)
  have hMv : M *ᵥ v = Pi.single j (1 : K) := by
    rw [mulVec_mulVec, mul_nonsing_inv M hunit, one_mulVec]
  have hnn_Mv : 0 ≤ M *ᵥ v := by
    rw [hMv]; intro k; rcases eq_or_ne k j with rfl | hkj <;> simp [*]
  have hv : 0 ≤ v := hM.nonneg_of_mulVec_nonneg hnn_Mv
  have hvi : v i = M⁻¹ i j := by simp [v]
  exact hvi ▸ hv i
/-- **Strict diagonal positivity of the inverse of a Stieltjes matrix**: over a linearly ordered
field, every diagonal entry `(M⁻¹) i i` is strictly positive. -/
theorem IsStieltjes.inv_diag_pos [DecidableEq ι] [LinearOrder K] [IsStrictOrderedRing K]
    {M : Matrix ι ι K} (hM : M.IsStieltjes) (i : ι) : 0 < M⁻¹ i i := by
  have hunit : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hM.isUnit
  set v : ι → K := M⁻¹ *ᵥ Pi.single i (1 : K)
  have hMv : M *ᵥ v = Pi.single i (1 : K) := by
    rw [mulVec_mulVec, mul_nonsing_inv M hunit, one_mulVec]
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have hc := congrFun hMv i
    rw [hv0, mulVec_zero, Pi.zero_apply, Pi.single_eq_same] at hc; exact one_ne_zero hc.symm
  exact (show v ⬝ᵥ M *ᵥ v = M⁻¹ i i by rw [hMv]; simp [v]) ▸
    hM.dotProduct_mulVec_pos hv_ne
end StieltjesField
end Matrix

/-! ### Prime curve families, relative nefness, and Zariski decompositions -/

namespace LinearMap.BilinForm
section PrimeAndNefSemiring
variable {R V W Ω : Type*} [CommSemiring R] [PartialOrder R]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
/-- A family `C : Ω → V` is a **prime curve family** for a bilinear form `B` if distinct indices
pair nonnegatively (`ω₁ ≠ ω₂ → 0 ≤ B (C ω₁) (C ω₂)`). -/
def IsPrimeCurveFamily (B : LinearMap.BilinForm R V) (C : Ω → V) : Prop :=
  ∀ ⦃ω₁ ω₂ : Ω⦄, ω₁ ≠ ω₂ → 0 ≤ B (C ω₁) (C ω₂)
/-- Definitional unfolding of `LinearMap.BilinForm.IsPrimeCurveFamily`. -/
theorem isPrimeCurveFamily_def (B : LinearMap.BilinForm R V) (C : Ω → V) :
    B.IsPrimeCurveFamily C =
      ∀ ⦃ω₁ ω₂ : Ω⦄, ω₁ ≠ ω₂ → 0 ≤ B (C ω₁) (C ω₂) := by rfl
/-- Pairwise characterization of `LinearMap.BilinForm.IsPrimeCurveFamily`. -/
@[grind =] theorem isPrimeCurveFamily_iff {B : LinearMap.BilinForm R V} {C : Ω → V} :
    B.IsPrimeCurveFamily C ↔
      ∀ ⦃ω₁ ω₂ : Ω⦄, ω₁ ≠ ω₂ → 0 ≤ B (C ω₁) (C ω₂) := Iff.rfl
/-- Pulling back a prime curve family along an injection preserves it. -/
theorem IsPrimeCurveFamily.comp_injective {B : LinearMap.BilinForm R V} {C : Ω → V}
    (hC : B.IsPrimeCurveFamily C) {Θ : Type*} {f : Θ → Ω} (hf : Function.Injective f) :
    B.IsPrimeCurveFamily (C ∘ f) := fun _ _ hne ↦ hC (hf.ne hne)
/-- Transfer of `IsPrimeCurveFamily` across `LinearMap.BilinForm.congr` along a linear
equivalence. -/
theorem isPrimeCurveFamily_congr (e : V ≃ₗ[R] W) (B : LinearMap.BilinForm R V)
    (C : Ω → V) : (B.congr e).IsPrimeCurveFamily (e ∘ C) ↔ B.IsPrimeCurveFamily C := by
  simp [isPrimeCurveFamily_iff]
/-- A vector `P : V` is **`C`-nef** (`IsRelNef`) for `B` if `0 ≤ B P (C ω)` for all `ω : Ω`. -/
def IsRelNef (B : LinearMap.BilinForm R V) (C : Ω → V) (P : V) : Prop :=
  ∀ ω : Ω, 0 ≤ B P (C ω)
/-- Definitional unfolding of `LinearMap.BilinForm.IsRelNef`. -/
theorem isRelNef_def (B : LinearMap.BilinForm R V) (C : Ω → V) (P : V) :
    B.IsRelNef C P = ∀ ω : Ω, 0 ≤ B P (C ω) := by rfl
/-- Pointwise characterization of `LinearMap.BilinForm.IsRelNef`. -/
@[grind =] theorem isRelNef_iff {B : LinearMap.BilinForm R V} {C : Ω → V} {P : V} :
    B.IsRelNef C P ↔ ∀ ω : Ω, 0 ≤ B P (C ω) := Iff.rfl
/-- The zero vector is `C`-nef. -/
theorem isRelNef_zero (B : LinearMap.BilinForm R V) (C : Ω → V) :
    B.IsRelNef C 0 := fun _ ↦ by simp
/-- The sum of two `C`-nef vectors is `C`-nef. -/
theorem IsRelNef.add [AddLeftMono R] {B : LinearMap.BilinForm R V} {C : Ω → V} {P Q : V}
    (hP : B.IsRelNef C P) (hQ : B.IsRelNef C Q) : B.IsRelNef C (P + Q) := fun ω ↦ by
  rw [map_add, LinearMap.add_apply]; exact add_nonneg (hP ω) (hQ ω)
/-- A nonnegative scalar multiple of a `C`-nef vector is `C`-nef. -/
theorem IsRelNef.smul [IsOrderedRing R] {B : LinearMap.BilinForm R V} {C : Ω → V} {P : V}
    (hP : B.IsRelNef C P) {c : R} (hc : 0 ≤ c) : B.IsRelNef C (c • P) := fun ω ↦ by
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; exact mul_nonneg hc (hP ω)
/-- Transfer of `IsRelNef` across `LinearMap.BilinForm.congr` along a linear equivalence. -/
theorem isRelNef_congr (e : V ≃ₗ[R] W) (B : LinearMap.BilinForm R V) (C : Ω → V)
    (P : V) : (B.congr e).IsRelNef (e ∘ C) (e P) ↔ B.IsRelNef C P := by simp [isRelNef_iff]
end PrimeAndNefSemiring

section NegGramRing
variable {R V W Ω : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]
/-- The **negated Gram matrix** `M_{B, C}(S)` on a finite subset `S : Finset Ω`, with entries
`negGramMatrix B C S s₁ s₂ = -B (C s₁.1) (C s₂.1)`. -/
def negGramMatrix (B : LinearMap.BilinForm R V) (C : Ω → V) (S : Finset Ω) : Matrix S S R :=
  Matrix.of fun s₁ s₂ ↦ -B (C s₁.1) (C s₂.1)
/-- Definitional unfolding of `LinearMap.BilinForm.negGramMatrix`. -/
theorem negGramMatrix_def (B : LinearMap.BilinForm R V) (C : Ω → V) (S : Finset Ω) :
    B.negGramMatrix C S = Matrix.of fun s₁ s₂ ↦ -B (C s₁.1) (C s₂.1) := by rfl
/-- Entrywise evaluation `B.negGramMatrix C S s₁ s₂ = -B (C s₁.1) (C s₂.1)`. -/
@[simp, grind =] theorem negGramMatrix_apply (B : LinearMap.BilinForm R V) (C : Ω → V)
    (S : Finset Ω) (s₁ s₂ : S) :
    B.negGramMatrix C S s₁ s₂ = -B (C s₁.1) (C s₂.1) := by simp [negGramMatrix]
/-- If `B` is symmetric, every negated Gram matrix `B.negGramMatrix C S` is symmetric. -/
theorem IsSymm.isSymm_negGramMatrix {B : LinearMap.BilinForm R V} (hB : B.IsSymm)
    (C : Ω → V) (S : Finset Ω) : (B.negGramMatrix C S).IsSymm :=
  Matrix.IsSymm.ext fun s₁ s₂ ↦ by simp [hB.eq (C s₂.1) (C s₁.1)]
/-- Congruence invariance of `negGramMatrix` along a linear equivalence. -/
@[simp] theorem negGramMatrix_congr (e : V ≃ₗ[R] W) (B : LinearMap.BilinForm R V) (C : Ω → V)
    (S : Finset Ω) : (B.congr e).negGramMatrix (e ∘ C) S = B.negGramMatrix C S := by ext; simp
/-- Bilinear expansion of finite linear combinations over `S` via `B.negGramMatrix C S`. -/
theorem apply_sum_eq_neg_dotProduct_negGramMatrix (B : LinearMap.BilinForm R V) (C : Ω → V)
    (S : Finset Ω) (u v : S → R) :
    B (∑ s : S, u s • C s.1) (∑ t : S, v t • C t.1) =
      -(u ⬝ᵥ (B.negGramMatrix C S) *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, negGramMatrix_apply, map_sum, LinearMap.sum_apply,
    map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, neg_mul, mul_neg,
    Finset.sum_neg_distrib, neg_neg]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
end NegGramRing

section ZariskiPartialOrder
variable {R V W Ω : Type*} [CommRing R] [PartialOrder R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
/-- For a prime curve family `C`, every negated Gram matrix `B.negGramMatrix C S` is a Z-matrix. -/
theorem IsPrimeCurveFamily.isZMatrix_negGramMatrix [IsOrderedAddMonoid R]
    {B : LinearMap.BilinForm R V} {C : Ω → V} (hC : B.IsPrimeCurveFamily C) (S : Finset Ω) :
    (B.negGramMatrix C S).IsZMatrix := fun _ _ hne ↦
  neg_nonpos.mpr (hC (Subtype.val_injective.ne hne))
/-- A finite subset `S : Finset Ω` is **`B`-exceptional** (`IsExceptionalCurveFinset`) if its
negated Gram matrix `B.negGramMatrix C S` is a Stieltjes matrix. -/
def IsExceptionalCurveFinset (B : LinearMap.BilinForm R V) (C : Ω → V) (S : Finset Ω) : Prop :=
  (B.negGramMatrix C S).IsStieltjes
/-- Definitional unfolding of `LinearMap.BilinForm.IsExceptionalCurveFinset`. -/
theorem isExceptionalCurveFinset_def (B : LinearMap.BilinForm R V) (C : Ω → V) (S : Finset Ω) :
    B.IsExceptionalCurveFinset C S = (B.negGramMatrix C S).IsStieltjes := by rfl
/-- Characterization of `IsExceptionalCurveFinset` via the Stieltjes property of
`B.negGramMatrix C S`. -/
@[grind =] theorem isExceptionalCurveFinset_iff {B : LinearMap.BilinForm R V} {C : Ω → V}
    {S : Finset Ω} :
    B.IsExceptionalCurveFinset C S ↔ (B.negGramMatrix C S).IsStieltjes := Iff.rfl
/-- The empty curve finset is always `B`-exceptional. -/
theorem isExceptionalCurveFinset_empty (B : LinearMap.BilinForm R V) (C : Ω → V) :
    B.IsExceptionalCurveFinset C ∅ := Matrix.isStieltjes_of_isEmpty _
/-- Subsets of `B`-exceptional curve finsets remain `B`-exceptional. -/
theorem IsExceptionalCurveFinset.subset {B : LinearMap.BilinForm R V} {C : Ω → V}
    {S T : Finset Ω} (hT : B.IsExceptionalCurveFinset C T) (hST : S ⊆ T) :
    B.IsExceptionalCurveFinset C S := by
  set f : S → T := fun s ↦ ⟨s.1, hST s.2⟩
  have hsub : B.negGramMatrix C S = (B.negGramMatrix C T).submatrix f f := by ext; simp [f]
  rw [isExceptionalCurveFinset_iff, hsub]
  exact hT.submatrix_of_injective fun _ _ h ↦ Subtype.ext (congrArg (fun x : T ↦ x.1) h)
/-- For symmetric `B` and a prime curve family `C`, `S` is `B`-exceptional iff `B.negGramMatrix C S`
has strictly positive quadratic form on nonzero vectors. -/
theorem isExceptionalCurveFinset_iff_dotProduct_pos [IsOrderedAddMonoid R]
    {B : LinearMap.BilinForm R V} (hB : B.IsSymm) {C : Ω → V} (hC : B.IsPrimeCurveFamily C)
    {S : Finset Ω} :
    B.IsExceptionalCurveFinset C S ↔
      ∀ ⦃x : S → R⦄, x ≠ 0 → 0 < x ⬝ᵥ (B.negGramMatrix C S) *ᵥ x :=
  ⟨fun h _ hx ↦ h.dotProduct_mulVec_pos hx,
    fun h ↦ ⟨hB.isSymm_negGramMatrix C S, hC.isZMatrix_negGramMatrix S, h⟩⟩
/-- Transfer of `IsExceptionalCurveFinset` across `LinearMap.BilinForm.congr` along a linear
equivalence. -/
theorem isExceptionalCurveFinset_congr (e : V ≃ₗ[R] W) (B : LinearMap.BilinForm R V)
    (C : Ω → V) (S : Finset Ω) :
    (B.congr e).IsExceptionalCurveFinset (e ∘ C) S ↔ B.IsExceptionalCurveFinset C S := by
  simp [isExceptionalCurveFinset_iff]
/-- A finitely supported function `w : Ω →₀ R` **witnesses a Zariski decomposition** `(P, N)`
of `D : V` relative to `C : Ω → V` if `w` is nonnegative, `w.support` is `B`-exceptional,
`D = P + N`, `N = ∑ ω ∈ w.support, w ω • C ω`, `P` is `C`-nef, and `B P (C ω) = 0` for all
`ω ∈ w.support`. -/
def IsZariskiWitness (B : LinearMap.BilinForm R V) (C : Ω → V) (D P N : V)
    (w : Ω →₀ R) : Prop :=
  (∀ ω, 0 ≤ w ω) ∧ B.IsExceptionalCurveFinset C w.support ∧ D = P + N ∧
    N = w.sum (fun ω c ↦ c • C ω) ∧ B.IsRelNef C P ∧ ∀ ω ∈ w.support, B P (C ω) = 0
/-- Definitional unfolding of `LinearMap.BilinForm.IsZariskiWitness`. -/
theorem isZariskiWitness_def (B : LinearMap.BilinForm R V) (C : Ω → V) (D P N : V)
    (w : Ω →₀ R) :
    B.IsZariskiWitness C D P N w =
      ((∀ ω, 0 ≤ w ω) ∧ B.IsExceptionalCurveFinset C w.support ∧ D = P + N ∧
        N = w.sum (fun ω c ↦ c • C ω) ∧ B.IsRelNef C P ∧
        ∀ ω ∈ w.support, B P (C ω) = 0) := by rfl
/-- Conjunctive characterization of `LinearMap.BilinForm.IsZariskiWitness`. -/
@[grind =] theorem isZariskiWitness_iff {B : LinearMap.BilinForm R V} {C : Ω → V}
    {D P N : V} {w : Ω →₀ R} :
    B.IsZariskiWitness C D P N w ↔
      (∀ ω, 0 ≤ w ω) ∧ B.IsExceptionalCurveFinset C w.support ∧ D = P + N ∧
        N = w.sum (fun ω c ↦ c • C ω) ∧ B.IsRelNef C P ∧
        ∀ ω ∈ w.support, B P (C ω) = 0 := Iff.rfl
/-- Every coefficient of a Zariski witness is nonnegative. -/
theorem IsZariskiWitness.coeff_nonneg {B : LinearMap.BilinForm R V} {C : Ω → V}
    {D P N : V} {w : Ω →₀ R} (hw : B.IsZariskiWitness C D P N w) (ω : Ω) :
    0 ≤ w ω := hw.1 ω
/-- Every support curve of a Zariski witness has strictly positive multiplicity. -/
theorem IsZariskiWitness.coeff_pos_of_mem_support {B : LinearMap.BilinForm R V} {C : Ω → V}
    {D P N : V} {w : Ω →₀ R} (hw : B.IsZariskiWitness C D P N w) {ω : Ω}
    (hω : ω ∈ w.support) :
    0 < w ω := (hw.coeff_nonneg ω).lt_of_ne' (Finsupp.mem_support_iff.mp hω)
/-- The support of a Zariski witness is `B`-exceptional. -/
theorem IsZariskiWitness.isExceptionalCurveFinset_support {B : LinearMap.BilinForm R V}
    {C : Ω → V} {D P N : V} {w : Ω →₀ R} (hw : B.IsZariskiWitness C D P N w) :
    B.IsExceptionalCurveFinset C w.support := hw.2.1
/-- Additive splitting `D = P + N` of a Zariski witness. -/
theorem IsZariskiWitness.eq_add {B : LinearMap.BilinForm R V} {C : Ω → V}
    {D P N : V} {w : Ω →₀ R} (hw : B.IsZariskiWitness C D P N w) : D = P + N := hw.2.2.1
/-- Support expansion of the negative part `N` of a Zariski witness. -/
theorem IsZariskiWitness.neg_eq_sum {B : LinearMap.BilinForm R V} {C : Ω → V}
    {D P N : V} {w : Ω →₀ R} (hw : B.IsZariskiWitness C D P N w) :
    N = w.sum (fun ω c ↦ c • C ω) := hw.2.2.2.1
/-- Relative nefness of the positive part `P` of a Zariski witness. -/
theorem IsZariskiWitness.isRelNef_pos {B : LinearMap.BilinForm R V} {C : Ω → V}
    {D P N : V} {w : Ω →₀ R} (hw : B.IsZariskiWitness C D P N w) :
    B.IsRelNef C P := hw.2.2.2.2.1
/-- Orthogonality of `P` to every curve in `w.support`. -/
theorem IsZariskiWitness.ortho_support {B : LinearMap.BilinForm R V} {C : Ω → V}
    {D P N : V} {w : Ω →₀ R} (hw : B.IsZariskiWitness C D P N w) {ω : Ω}
    (hω : ω ∈ w.support) : B P (C ω) = 0 := hw.2.2.2.2.2 ω hω
/-- A pair `(P, N)` is a **Zariski decomposition** of `D` relative to `C` if there exists a
finitely supported weight `w : Ω →₀ R` satisfying `B.IsZariskiWitness C D P N w`. -/
def IsZariskiDecomposition (B : LinearMap.BilinForm R V) (C : Ω → V) (D P N : V) : Prop :=
  ∃ w : Ω →₀ R, B.IsZariskiWitness C D P N w
/-- Definitional unfolding of `LinearMap.BilinForm.IsZariskiDecomposition`. -/
theorem isZariskiDecomposition_def (B : LinearMap.BilinForm R V) (C : Ω → V) (D P N : V) :
    B.IsZariskiDecomposition C D P N = ∃ w : Ω →₀ R, B.IsZariskiWitness C D P N w := by rfl
/-- Existential characterization of `LinearMap.BilinForm.IsZariskiDecomposition`. -/
@[grind =] theorem isZariskiDecomposition_iff {B : LinearMap.BilinForm R V} {C : Ω → V}
    {D P N : V} :
    B.IsZariskiDecomposition C D P N ↔
      ∃ w : Ω →₀ R, B.IsZariskiWitness C D P N w := Iff.rfl
/-- Packaging a `IsZariskiWitness` into an `IsZariskiDecomposition`. -/
theorem IsZariskiWitness.isZariskiDecomposition {B : LinearMap.BilinForm R V} {C : Ω → V}
    {D P N : V} {w : Ω →₀ R} (hw : B.IsZariskiWitness C D P N w) :
    B.IsZariskiDecomposition C D P N := ⟨w, hw⟩
/-- Every `C`-nef element `D` admits the trivial Zariski witness `0` with `(D, 0)`. -/
theorem IsRelNef.isZariskiWitness_zero {B : LinearMap.BilinForm R V} {C : Ω → V} {D : V}
    (hD : B.IsRelNef C D) : B.IsZariskiWitness C D D 0 0 :=
  ⟨fun _ ↦ le_rfl, by rw [Finsupp.support_zero]; exact isExceptionalCurveFinset_empty B C,
    (add_zero D).symm, by simp, hD, fun _ hω ↦ by simp at hω⟩
/-- Every `C`-nef element `D` admits the trivial Zariski decomposition `(D, 0)`. -/
theorem IsRelNef.isZariskiDecomposition_zero {B : LinearMap.BilinForm R V} {C : Ω → V} {D : V}
    (hD : B.IsRelNef C D) : B.IsZariskiDecomposition C D D 0 :=
  hD.isZariskiWitness_zero.isZariskiDecomposition
/-- Transfer of `IsZariskiWitness` across `LinearMap.BilinForm.congr` along a linear
equivalence. -/
theorem isZariskiWitness_congr (e : V ≃ₗ[R] W) (B : LinearMap.BilinForm R V) (C : Ω → V)
    (D P N : V) (w : Ω →₀ R) :
    (B.congr e).IsZariskiWitness (e ∘ C) (e D) (e P) (e N) w ↔
      B.IsZariskiWitness C D P N w := by
  have he : e (w.sum fun ω c ↦ c • C ω) = w.sum fun ω c ↦ c • e (C ω) := by
    simp [Finsupp.sum, map_sum, map_smul]
  rw [isZariskiWitness_iff, isZariskiWitness_iff, isExceptionalCurveFinset_congr, isRelNef_congr]
  refine and_congr_right' (and_congr_right'
    ⟨fun ⟨hD, hN, hP, ho⟩ ↦ ?_, fun ⟨hD, hN, hP, ho⟩ ↦ ?_⟩)
  · refine ⟨e.injective (by simpa [map_add] using hD),
      e.injective (by rw [he]; exact hN), hP, ?_⟩
    exact fun ω hω ↦ by simpa using ho ω hω
  · exact ⟨by simp [hD, map_add], by rw [hN, he]; rfl, hP,
      fun ω hω ↦ by simpa using ho ω hω⟩
/-- Transfer of `IsZariskiDecomposition` across `LinearMap.BilinForm.congr` along a linear
equivalence. -/
theorem isZariskiDecomposition_congr (e : V ≃ₗ[R] W) (B : LinearMap.BilinForm R V)
    (C : Ω → V) (D P N : V) :
    (B.congr e).IsZariskiDecomposition (e ∘ C) (e D) (e P) (e N) ↔
      B.IsZariskiDecomposition C D P N :=
  exists_congr fun w ↦ isZariskiWitness_congr e B C D P N w
end ZariskiPartialOrder

/-! ### Orthogonality, negative definiteness, Fujita dominance, and uniqueness -/

section ZariskiOrderedProperties
variable {R V Ω : Type*} [CommRing R] [PartialOrder R] [AddCommGroup V] [Module R V]
/-- For every Zariski witness, the positive and negative parts are orthogonal (`B P N = 0`). -/
theorem IsZariskiWitness.apply_pos_neg {B : LinearMap.BilinForm R V} {C : Ω → V}
    {D P N : V} {w : Ω →₀ R} (hw : B.IsZariskiWitness C D P N w) : B P N = 0 := by
  rw [hw.neg_eq_sum, Finsupp.sum, map_sum]
  exact Finset.sum_eq_zero fun ω hω ↦ by rw [map_smul, hw.ortho_support hω, smul_zero]
/-- Self-pairing of the negative part `N` expressed via `B.negGramMatrix C w.support`. -/
theorem IsZariskiWitness.apply_neg_self_eq {B : LinearMap.BilinForm R V} {C : Ω → V}
    {D P N : V} {w : Ω →₀ R} (hw : B.IsZariskiWitness C D P N w) :
    B N N = -((fun s : w.support ↦ w s.1) ⬝ᵥ
      (B.negGramMatrix C w.support) *ᵥ (fun s : w.support ↦ w s.1)) := by
  rw [hw.neg_eq_sum, Finsupp.sum, ← Finset.sum_coe_sort w.support (fun ω ↦ w ω • C ω)]
  exact B.apply_sum_eq_neg_dotProduct_negGramMatrix C w.support _ _
/-- **Quadratic volume excess identity**: for symmetric `B`, every Zariski witness satisfies
`B D D = B P P + B N N`. -/
theorem IsZariskiWitness.apply_self_eq_add {B : LinearMap.BilinForm R V} (hB : B.IsSymm)
    {C : Ω → V} {D P N : V} {w : Ω →₀ R} (hw : B.IsZariskiWitness C D P N w) :
    B D D = B P P + B N N := by
  rw [hw.eq_add]; simp only [map_add, LinearMap.add_apply, hB.eq N P, hw.apply_pos_neg]; ring
/-- For a Zariski witness, `B N N = 0` holds if and only if the weight `w` vanishes. -/
theorem IsZariskiWitness.apply_neg_self_eq_zero_iff {B : LinearMap.BilinForm R V} {C : Ω → V}
    {D P N : V} {w : Ω →₀ R} (hw : B.IsZariskiWitness C D P N w) : B N N = 0 ↔ w = 0 := by
  rw [hw.apply_neg_self_eq, neg_eq_zero]
  refine ⟨fun h0 ↦ ?_, fun hw0 ↦ by subst hw0; simp⟩
  have hvec : (fun s : w.support ↦ w s.1) = 0 := by
    by_contra hne; exact (hw.isExceptionalCurveFinset_support.dotProduct_mulVec_pos hne).ne' h0
  ext ω; by_cases hω : ω ∈ w.support
  · exact congrFun hvec ⟨ω, hω⟩
  · exact Finsupp.notMem_support_iff.mp hω
/-- For a Zariski witness, `w = 0` holds if and only if `N = 0`. -/
theorem IsZariskiWitness.coeff_eq_zero_iff_neg_eq_zero {B : LinearMap.BilinForm R V} {C : Ω → V}
    {D P N : V} {w : Ω →₀ R} (hw : B.IsZariskiWitness C D P N w) : w = 0 ↔ N = 0 :=
  ⟨fun hw0 ↦ by rw [hw.neg_eq_sum, hw0, Finsupp.sum_zero_index],
    fun hN0 ↦ by rw [← hw.apply_neg_self_eq_zero_iff, hN0, map_zero]⟩
end ZariskiOrderedProperties

section ZariskiLinearOrderedRing
variable {R V Ω : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup V] [Module R V]
/-- **Linear independence of exceptional curves**: the curve vectors indexed by any `B`-exceptional
finite subset `S` are `R`-linearly independent. -/
theorem IsExceptionalCurveFinset.linearIndependent {B : LinearMap.BilinForm R V} {C : Ω → V}
    {S : Finset Ω} (hS : B.IsExceptionalCurveFinset C S) :
    LinearIndependent R (fun s : S ↦ C s.1) := by
  rw [Fintype.linearIndependent_iff]; intro g hg; by_contra hne; push Not at hne
  have hpos := hS.dotProduct_mulVec_pos (Function.ne_iff.mpr hne)
  have hquad := B.apply_sum_eq_neg_dotProduct_negGramMatrix C S g g
  rw [hg, map_zero] at hquad; linarith
/-- The support curves `{C ω : ω ∈ w.support}` of a Zariski witness are linearly independent. -/
theorem IsZariskiWitness.linearIndependent_support {B : LinearMap.BilinForm R V} {C : Ω → V}
    {D P N : V} {w : Ω →₀ R} (hw : B.IsZariskiWitness C D P N w) :
    LinearIndependent R (fun s : w.support ↦ C s.1) :=
  hw.isExceptionalCurveFinset_support.linearIndependent
/-- The negative part `N` of any Zariski witness satisfies `B N N ≤ 0`. -/
theorem IsZariskiWitness.apply_neg_self_nonpos {B : LinearMap.BilinForm R V} {C : Ω → V}
    {D P N : V} {w : Ω →₀ R} (hw : B.IsZariskiWitness C D P N w) : B N N ≤ 0 := by
  rw [hw.apply_neg_self_eq]
  exact neg_nonpos.mpr (hw.isExceptionalCurveFinset_support.dotProduct_mulVec_nonneg _)
/-- **Quadratic volume excess inequality**: for symmetric `B`, every Zariski witness satisfies
`B D D ≤ B P P`. -/
theorem IsZariskiWitness.apply_self_le_pos {B : LinearMap.BilinForm R V} (hB : B.IsSymm)
    {C : Ω → V} {D P N : V} {w : Ω →₀ R} (hw : B.IsZariskiWitness C D P N w) :
    B D D ≤ B P P := by linarith [hw.apply_self_eq_add hB, hw.apply_neg_self_nonpos]
/-- Equality `B D D = B P P` holds in a Zariski decomposition if and only if `N = 0`. -/
theorem IsZariskiWitness.apply_self_eq_pos_iff_neg_eq_zero {B : LinearMap.BilinForm R V}
    (hB : B.IsSymm) {C : Ω → V} {D P N : V} {w : Ω →₀ R}
    (hw : B.IsZariskiWitness C D P N w) :
    B D D = B P P ↔ N = 0 := by
  have hexp := hw.apply_self_eq_add hB
  have hiff : B N N = 0 ↔ N = 0 :=
    hw.apply_neg_self_eq_zero_iff.trans hw.coeff_eq_zero_iff_neg_eq_zero
  exact ⟨fun heq ↦ hiff.mp (by linarith), fun hN0 ↦ by linarith [hiff.mpr hN0]⟩
/-- Equality `B D D = B P P` holds in a Zariski decomposition if and only if `D` is `C`-nef. -/
theorem IsZariskiWitness.apply_self_eq_pos_iff_isRelNef {B : LinearMap.BilinForm R V}
    (hB : B.IsSymm) {C : Ω → V} {D P N : V} {w : Ω →₀ R}
    (hw : B.IsZariskiWitness C D P N w) :
    B D D = B P P ↔ B.IsRelNef C D := by
  rw [hw.apply_self_eq_pos_iff_neg_eq_zero hB]
  refine ⟨fun hN0 ↦ ?_, fun hnef ↦ ?_⟩
  · rw [hw.eq_add, hN0, add_zero]; exact hw.isRelNef_pos
  · have hDN : 0 ≤ B D N := by
      rw [hw.neg_eq_sum, Finsupp.sum, map_sum]
      exact Finset.sum_nonneg fun ω _ ↦ by
        rw [map_smul, smul_eq_mul]; exact mul_nonneg (hw.coeff_nonneg ω) (hnef ω)
    have hDN_eq : B D N = B N N := by
      rw [hw.eq_add, map_add, LinearMap.add_apply, hw.apply_pos_neg, zero_add]
    have hNN0 : B N N = 0 := le_antisymm hw.apply_neg_self_nonpos (hDN_eq ▸ hDN)
    exact hw.coeff_eq_zero_iff_neg_eq_zero.mp (hw.apply_neg_self_eq_zero_iff.mp hNN0)
/-- Orthogonality, negative semidefiniteness, and quadratic volume excess packaged for any
`IsZariskiDecomposition`. -/
theorem IsZariskiDecomposition.volume_excess {B : LinearMap.BilinForm R V} (hB : B.IsSymm)
    {C : Ω → V} {D P N : V} (hd : B.IsZariskiDecomposition C D P N) :
    B P N = 0 ∧ B N N ≤ 0 ∧ B D D = B P P + B N N ∧ B D D ≤ B P P ∧
      (B D D = B P P ↔ N = 0) ∧ (B D D = B P P ↔ B.IsRelNef C D) := by
  obtain ⟨w, hw⟩ := hd
  exact ⟨hw.apply_pos_neg, hw.apply_neg_self_nonpos, hw.apply_self_eq_add hB,
    hw.apply_self_le_pos hB, hw.apply_self_eq_pos_iff_neg_eq_zero hB,
    hw.apply_self_eq_pos_iff_isRelNef hB⟩
/-- **Fujita's extremal coefficient dominance**: let `(P, N)` be a Zariski decomposition of `D`
relative to a prime curve family `C`, witnessed by `w`. For *every* finitely supported nonnegative
weight `u : Ω →₀ R` (`∀ ω, 0 ≤ u ω`) with `D - u.sum (fun ω c ↦ c • C ω)` `C`-nef, one has
`w ω ≤ u ω` for every `ω : Ω`. -/
theorem IsZariskiWitness.le_of_isRelNef_sub {B : LinearMap.BilinForm R V} (hB : B.IsSymm)
    {C : Ω → V} (hC : B.IsPrimeCurveFamily C) {D P N : V} {w : Ω →₀ R}
    (hw : B.IsZariskiWitness C D P N w) {u : Ω →₀ R} (hu : ∀ ω, 0 ≤ u ω)
    (hnef : B.IsRelNef C (D - u.sum fun ω c ↦ c • C ω)) (ω : Ω) : w ω ≤ u ω := by
  classical
  by_cases hω : ω ∈ w.support
  · set S := w.support
    set P' := D - u.sum fun η c ↦ c • C η
    set N' := u.sum fun η c ↦ c • C η
    have hN'_split : N' = (∑ t ∈ S, u t • C t) + ∑ η ∈ u.support \ S, u η • C η := by
      dsimp [N']; rw [Finsupp.sum]
      have h1 : ∑ η ∈ u.support, u η • C η = ∑ η ∈ S ∪ u.support, u η • C η :=
        Finset.sum_subset Finset.subset_union_right fun η _ hnot ↦ by
          rw [Finsupp.notMem_support_iff.mp hnot, zero_smul]
      rw [h1, add_comm,
        ← Finset.sum_sdiff (Finset.subset_union_left (s₁ := S) (s₂ := u.support))]
      congr 2; ext η; simp [and_comm]
    have hdiff : 0 ≤ (B.negGramMatrix C S) *ᵥ (fun t : S ↦ u t.1 - w t.1) := by
      intro s; change (0 : R) ≤ ((B.negGramMatrix C S) *ᵥ (fun t : S ↦ u t.1 - w t.1)) s
      have hmv : ((B.negGramMatrix C S) *ᵥ (fun t : S ↦ u t.1 - w t.1)) s =
          -∑ t ∈ S, (u t - w t) * B (C t) (C s.1) := by
        rw [Matrix.mulVec, dotProduct, ← Finset.sum_coe_sort S]
        simp only [negGramMatrix_apply, neg_mul, Finset.sum_neg_distrib, hB.eq (C s.1)]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have hN_sub : B (N' - N) (C s.1) = (∑ t ∈ S, (u t - w t) * B (C t) (C s.1)) +
          ∑ η ∈ u.support \ S, u η * B (C η) (C s.1) := by
        rw [map_sub, LinearMap.sub_apply, hN'_split, hw.neg_eq_sum, Finsupp.sum]
        simp only [map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply,
          map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun t _ ↦ (sub_mul (u t) (w t) _).symm
      have hPP' : B (N' - N) (C s.1) = B P (C s.1) - B P' (C s.1) := by
        have hv : N' - N = P - P' := by dsimp [P', N']; rw [hw.eq_add]; abel
        rw [hv, map_sub, LinearMap.sub_apply]
      have hrem_nn : 0 ≤ ∑ η ∈ u.support \ S, u η * B (C η) (C s.1) :=
        Finset.sum_nonneg fun η hη ↦
          mul_nonneg (hu η) (hC fun heq ↦ (Finset.mem_sdiff.mp hη).2 (heq ▸ s.2))
      linarith [hw.ortho_support s.2, hnef s.1]
    exact sub_nonneg.mp
      (hw.isExceptionalCurveFinset_support.nonneg_of_mulVec_nonneg hdiff ⟨ω, hω⟩)
  · rw [Finsupp.notMem_support_iff.mp hω]; exact hu ω
/-- **Unconditional uniqueness of the Zariski multiplicity function**: any two Zariski witnesses
for `D` relative to a prime curve family `C` have identical coefficient functions `w₁ = w₂`. -/
theorem IsZariskiWitness.coeff_unique {B : LinearMap.BilinForm R V} (hB : B.IsSymm)
    {C : Ω → V} (hC : B.IsPrimeCurveFamily C) {D P₁ N₁ P₂ N₂ : V}
    {w₁ w₂ : Ω →₀ R} (hw₁ : B.IsZariskiWitness C D P₁ N₁ w₁)
    (hw₂ : B.IsZariskiWitness C D P₂ N₂ w₂) :
    w₁ = w₂ := by
  have hsub₂ : D - w₂.sum (fun ω c ↦ c • C ω) = P₂ := by
    rw [hw₂.eq_add, ← hw₂.neg_eq_sum, add_sub_cancel_right]
  have hsub₁ : D - w₁.sum (fun ω c ↦ c • C ω) = P₁ := by
    rw [hw₁.eq_add, ← hw₁.neg_eq_sum, add_sub_cancel_right]
  ext ω; exact le_antisymm
    (hw₁.le_of_isRelNef_sub hB hC hw₂.coeff_nonneg (hsub₂ ▸ hw₂.isRelNef_pos) ω)
    (hw₂.le_of_isRelNef_sub hB hC hw₁.coeff_nonneg (hsub₁ ▸ hw₁.isRelNef_pos) ω)
/-- Any two Zariski witnesses for `D` relative to a prime curve family `C` have `N₁ = N₂`. -/
theorem IsZariskiWitness.neg_unique {B : LinearMap.BilinForm R V} (hB : B.IsSymm)
    {C : Ω → V} (hC : B.IsPrimeCurveFamily C) {D P₁ N₁ P₂ N₂ : V}
    {w₁ w₂ : Ω →₀ R} (hw₁ : B.IsZariskiWitness C D P₁ N₁ w₁)
    (hw₂ : B.IsZariskiWitness C D P₂ N₂ w₂) :
    N₁ = N₂ := by rw [hw₁.neg_eq_sum, hw₂.neg_eq_sum, hw₁.coeff_unique hB hC hw₂]
/-- Any two Zariski witnesses for `D` relative to a prime curve family `C` have `P₁ = P₂`. -/
theorem IsZariskiWitness.pos_unique {B : LinearMap.BilinForm R V} (hB : B.IsSymm)
    {C : Ω → V} (hC : B.IsPrimeCurveFamily C) {D P₁ N₁ P₂ N₂ : V}
    {w₁ w₂ : Ω →₀ R} (hw₁ : B.IsZariskiWitness C D P₁ N₁ w₁)
    (hw₂ : B.IsZariskiWitness C D P₂ N₂ w₂) :
    P₁ = P₂ := by
  have hN := hw₁.neg_unique hB hC hw₂
  have hD := hw₁.eq_add.symm.trans hw₂.eq_add; rw [hN] at hD; exact add_right_cancel hD
/-- **Unconditional uniqueness of Zariski decompositions**: if `(P₁, N₁)` and `(P₂, N₂)` are
both Zariski decompositions of `D` relative to a prime curve family `C`, then `P₁ = P₂` and
`N₁ = N₂`. -/
theorem IsZariskiDecomposition.unique {B : LinearMap.BilinForm R V} (hB : B.IsSymm)
    {C : Ω → V} (hC : B.IsPrimeCurveFamily C) {D P₁ N₁ P₂ N₂ : V}
    (hd₁ : B.IsZariskiDecomposition C D P₁ N₁)
    (hd₂ : B.IsZariskiDecomposition C D P₂ N₂) :
    P₁ = P₂ ∧ N₁ = N₂ := by
  obtain ⟨w₁, hw₁⟩ := hd₁; obtain ⟨w₂, hw₂⟩ := hd₂
  exact ⟨hw₁.pos_unique hB hC hw₂, hw₁.neg_unique hB hC hw₂⟩
end ZariskiLinearOrderedRing

/-! ### Constructive Stieltjes projection on an exceptional curve configuration -/

section ConstructiveField
variable {K V Ω : Type*} [Field K] [AddCommGroup V] [Module K V]
/-- The **constructive Stieltjes projection coefficient tuple**
`w_S(D) := (B.negGramMatrix C S)⁻¹ *ᵥ (-B D (C s))_{s ∈ S}` along a finite subset `S`. -/
noncomputable def zariskiCoeffVec (B : LinearMap.BilinForm K V) (C : Ω → V) (S : Finset Ω)
    (D : V) : S → K :=
  let _ : DecidableEq S := Classical.typeDecidableEq S
  (B.negGramMatrix C S)⁻¹ *ᵥ fun s ↦ -B D (C s.1)
/-- Definitional unfolding of `LinearMap.BilinForm.zariskiCoeffVec`. -/
theorem zariskiCoeffVec_def (B : LinearMap.BilinForm K V) (C : Ω → V) (S : Finset Ω) (D : V) :
    B.zariskiCoeffVec C S D =
      (let _ : DecidableEq S := Classical.typeDecidableEq S
      (B.negGramMatrix C S)⁻¹ *ᵥ fun s ↦ -B D (C s.1)) := by rfl
/-- Evaluation of `zariskiCoeffVec` under a `[DecidableEq Ω]` instance. -/
theorem zariskiCoeffVec_eq_mulVec [DecidableEq Ω] (B : LinearMap.BilinForm K V) (C : Ω → V)
    (S : Finset Ω) (D : V) :
    B.zariskiCoeffVec C S D = (B.negGramMatrix C S)⁻¹ *ᵥ fun s ↦ -B D (C s.1) := by
  rw [zariskiCoeffVec_def]; congr!
/-- The constructive Stieltjes projection coefficients of the zero divisor vanish. -/
@[simp] theorem zariskiCoeffVec_zero (B : LinearMap.BilinForm K V) (C : Ω → V) (S : Finset Ω) :
    B.zariskiCoeffVec C S 0 = 0 := by
  classical
  rw [zariskiCoeffVec_eq_mulVec, show (fun s : S ↦ -B 0 (C s.1)) = 0 by ext; simp,
    Matrix.mulVec_zero]
/-- The **constructive Zariski negative part**
`N_S(D) := ∑ s : S, zariskiCoeffVec B C S D s • C s`
supported on `S`. -/
noncomputable def zariskiNegPart (B : LinearMap.BilinForm K V) (C : Ω → V) (S : Finset Ω)
    (D : V) : V := ∑ s : S, B.zariskiCoeffVec C S D s • C s.1
/-- Definitional unfolding of `LinearMap.BilinForm.zariskiNegPart`. -/
theorem zariskiNegPart_def (B : LinearMap.BilinForm K V) (C : Ω → V) (S : Finset Ω) (D : V) :
    B.zariskiNegPart C S D = ∑ s : S, B.zariskiCoeffVec C S D s • C s.1 := by rfl
/-- The constructive Zariski negative part of the zero divisor is `0`. -/
@[simp] theorem zariskiNegPart_zero (B : LinearMap.BilinForm K V) (C : Ω → V) (S : Finset Ω) :
    B.zariskiNegPart C S 0 = 0 := by simp [zariskiNegPart_def]
/-- The constructive Zariski negative part supported on the empty finset is `0`. -/
@[simp] theorem zariskiNegPart_empty (B : LinearMap.BilinForm K V) (C : Ω → V) (D : V) :
    B.zariskiNegPart C ∅ D = 0 := by simp [zariskiNegPart_def]
/-- The **constructive Zariski positive part** `P_S(D) := D - N_S(D)` relative to `S`. -/
noncomputable def zariskiPosPart (B : LinearMap.BilinForm K V) (C : Ω → V) (S : Finset Ω)
    (D : V) : V := D - B.zariskiNegPart C S D
/-- Definitional unfolding of `LinearMap.BilinForm.zariskiPosPart`. -/
theorem zariskiPosPart_def (B : LinearMap.BilinForm K V) (C : Ω → V) (S : Finset Ω) (D : V) :
    B.zariskiPosPart C S D = D - B.zariskiNegPart C S D := by rfl
/-- Additive reconstruction `P_S(D) + N_S(D) = D` for the constructive Zariski parts. -/
@[simp, grind =] theorem zariskiPosPart_add_zariskiNegPart (B : LinearMap.BilinForm K V)
    (C : Ω → V) (S : Finset Ω) (D : V) :
    B.zariskiPosPart C S D + B.zariskiNegPart C S D = D := sub_add_cancel D _
/-- The constructive Zariski positive part of the zero divisor is `0`. -/
@[simp] theorem zariskiPosPart_zero (B : LinearMap.BilinForm K V) (C : Ω → V) (S : Finset Ω) :
    B.zariskiPosPart C S 0 = 0 := by simp [zariskiPosPart_def]
/-- The constructive Zariski positive part relative to the empty finset equals `D`. -/
@[simp] theorem zariskiPosPart_empty (B : LinearMap.BilinForm K V) (C : Ω → V) (D : V) :
    B.zariskiPosPart C ∅ D = D := by simp [zariskiPosPart_def]
end ConstructiveField

section ConstructiveOrderedField
variable {K V Ω : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V]
/-- **Uniqueness of orthogonal projection coefficients**: for symmetric `B` and a `B`-exceptional
finite subset `S`, a tuple `v : S → K` satisfies `B (D - ∑ t : S, v t • C t.1) (C s.1) = 0` for
all `s : S` if and only if `v = B.zariskiCoeffVec C S D`. -/
theorem apply_sub_sum_eq_zero_iff_eq_zariskiCoeffVec {B : LinearMap.BilinForm K V}
    (hB : B.IsSymm) {C : Ω → V} {S : Finset Ω} (hS : B.IsExceptionalCurveFinset C S)
    (D : V) (v : S → K) :
    (∀ s : S, B (D - ∑ t : S, v t • C t.1) (C s.1) = 0) ↔ v = B.zariskiCoeffVec C S D := by
  classical
  have hunit : IsUnit (B.negGramMatrix C S).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit
  have key : (∀ s : S, B (D - ∑ t : S, v t • C t.1) (C s.1) = 0) ↔
      (B.negGramMatrix C S) *ᵥ v = fun s ↦ -B D (C s.1) := by
    rw [funext_iff]; refine forall_congr' fun s ↦ ?_
    have hexp : B (D - ∑ t : S, v t • C t.1) (C s.1) =
        B D (C s.1) + ((B.negGramMatrix C S) *ᵥ v) s := by
      simp only [map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply, map_smul,
        LinearMap.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, negGramMatrix_apply,
        neg_mul, Finset.sum_neg_distrib, hB.eq (C s.1)]
      rw [sub_eq_add_neg]; congr 2; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hexp]; constructor <;> intro h <;> linarith
  rw [key, zariskiCoeffVec_eq_mulVec]
  exact ⟨fun h ↦ by rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit,
    Matrix.one_mulVec], fun h ↦ by rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit,
    Matrix.one_mulVec]⟩
/-- `B.zariskiPosPart C S D` pairs to zero against every curve `C s` with `s ∈ S`. -/
theorem apply_zariskiPosPart_curve_eq_zero {B : LinearMap.BilinForm K V} (hB : B.IsSymm)
    {C : Ω → V} {S : Finset Ω} (hS : B.IsExceptionalCurveFinset C S) (D : V) {s : Ω}
    (hs : s ∈ S) : B (B.zariskiPosPart C S D) (C s) = 0 :=
  (apply_sub_sum_eq_zero_iff_eq_zariskiCoeffVec hB hS D
    (B.zariskiCoeffVec C S D)).mpr rfl ⟨s, hs⟩
/-- **Nonnegativity of Stieltjes projection coefficients**: if `S` is `B`-exceptional and
`B D (C s) ≤ 0` for all `s ∈ S`, then `0 ≤ B.zariskiCoeffVec C S D`. -/
theorem zariskiCoeffVec_nonneg {B : LinearMap.BilinForm K V} {C : Ω → V} {S : Finset Ω}
    (hS : B.IsExceptionalCurveFinset C S) {D : V} (hD : ∀ s ∈ S, B D (C s) ≤ 0) :
    0 ≤ B.zariskiCoeffVec C S D := by
  classical
  rw [zariskiCoeffVec_eq_mulVec]
  have hunit : IsUnit (B.negGramMatrix C S).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit
  refine hS.nonneg_of_mulVec_nonneg ?_
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  exact fun s ↦ neg_nonneg.mpr (hD s.1 s.2)
/-- **Constructive existence of Zariski decomposition via Stieltjes inversion**: if `B` is
symmetric, `S` is `B`-exceptional, `B D (C s) ≤ 0` for all `s ∈ S`, and `B.zariskiPosPart C S D`
is `C`-nef, then `(B.zariskiPosPart C S D, B.zariskiNegPart C S D)` is a Zariski decomposition of
`D` relative to `C`. -/
theorem isZariskiDecomposition_zariskiPosPart_zariskiNegPart {B : LinearMap.BilinForm K V}
    (hB : B.IsSymm) {C : Ω → V} {S : Finset Ω} (hS : B.IsExceptionalCurveFinset C S)
    {D : V} (hD : ∀ s ∈ S, B D (C s) ≤ 0) (hnef : B.IsRelNef C (B.zariskiPosPart C S D)) :
    B.IsZariskiDecomposition C D (B.zariskiPosPart C S D) (B.zariskiNegPart C S D) := by
  classical
  set v : S → K := B.zariskiCoeffVec C S D
  have hv_nn : 0 ≤ v := zariskiCoeffVec_nonneg hS hD
  set wFun : Ω → K := fun ω ↦ if hω : ω ∈ S then v ⟨ω, hω⟩ else 0
  have hw_supp : ∀ ω, wFun ω ≠ 0 → ω ∈ S := fun ω hne ↦ by
    by_contra hnot; exact hne (by simp [wFun, hnot])
  set w : Ω →₀ K := Finsupp.onFinset S wFun hw_supp
  refine ⟨w, ?_, hS.subset Finsupp.support_onFinset_subset,
    (zariskiPosPart_add_zariskiNegPart B C S D).symm, ?_, hnef, fun ω hω ↦
      apply_zariskiPosPart_curve_eq_zero hB hS D (Finsupp.support_onFinset_subset hω)⟩
  · intro ω; change 0 ≤ wFun ω; dsimp [wFun]; split_ifs with hω
    · exact hv_nn ⟨ω, hω⟩
    · exact le_rfl
  · rw [Finsupp.sum]
    have hsum_S : ∑ ω ∈ w.support, w ω • C ω = ∑ ω ∈ S, w ω • C ω :=
      Finset.sum_subset Finsupp.support_onFinset_subset fun ω _ hnot ↦ by
        rw [Finsupp.notMem_support_iff.mp hnot, zero_smul]
    rw [hsum_S, ← Finset.sum_coe_sort S, zariskiNegPart_def]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hws : w s.1 = v s := by change wFun s.1 = v s; simp [wFun, s.2]
    rw [hws]
/-- **Unique characterization of the constructive Stieltjes Zariski decomposition**: when `B` is
symmetric, `C` is a prime curve family, `S` is `B`-exceptional with `∀ s ∈ S, B D (C s) ≤ 0`, and
`P_S(D)` is `C`-nef, a pair `(P, N)` is a Zariski decomposition of `D` relative to `C` if and only
if `P = B.zariskiPosPart C S D` and `N = B.zariskiNegPart C S D`. -/
theorem isZariskiDecomposition_iff_eq_zariskiPosPart_zariskiNegPart {B : LinearMap.BilinForm K V}
    (hB : B.IsSymm) {C : Ω → V} (hC : B.IsPrimeCurveFamily C) {S : Finset Ω}
    (hS : B.IsExceptionalCurveFinset C S) {D : V} (hD : ∀ s ∈ S, B D (C s) ≤ 0)
    (hnef : B.IsRelNef C (B.zariskiPosPart C S D)) {P N : V} :
    B.IsZariskiDecomposition C D P N ↔
      P = B.zariskiPosPart C S D ∧ N = B.zariskiNegPart C S D := by
  have hcons := isZariskiDecomposition_zariskiPosPart_zariskiNegPart hB hS hD hnef
  refine ⟨fun hd ↦ hd.unique hB hC hcons, ?_⟩; rintro ⟨rfl, rfl⟩; exact hcons
end ConstructiveOrderedField
end LinearMap.BilinForm

/-! ### Authentic $A_2$ surface model and Stieltjes / Zariski non-vacuity witnesses -/

namespace Matrix
/-- The $2 \times 2$ rational $A_2$ Cartan matrix $\begin{pmatrix} 2 & -1 \\ -1 & 2 \end{pmatrix}$,
arising as the negated Gram matrix of two transversely intersecting $(-2)$-curves. -/
def cartanA2Rat : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = j then 2 else -1
/-- Definitional unfolding of `Matrix.cartanA2Rat`. -/
theorem cartanA2Rat_def :
    cartanA2Rat = Matrix.of fun i j ↦ if i = j then (2 : ℚ) else -1 := by rfl
/-- Entrywise evaluation of `Matrix.cartanA2Rat`. -/
@[simp, grind =] theorem cartanA2Rat_apply (i j : Fin 2) :
    cartanA2Rat i j = if i = j then 2 else -1 := by simp [cartanA2Rat]
/-- `Matrix.cartanA2Rat` is a Stieltjes matrix over `ℚ`. -/
theorem isStieltjes_cartanA2Rat : cartanA2Rat.IsStieltjes := by
  refine ⟨IsSymm.ext fun i j ↦ by simp [eq_comm],
    fun i j hij ↦ by simp [hij], fun x hx ↦ ?_⟩
  have hexp : x ⬝ᵥ cartanA2Rat *ᵥ x = x 0 ^ 2 + (x 0 - x 1) ^ 2 + x 1 ^ 2 := by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, Fin.isValue, cartanA2Rat_apply,
      ↓reduceIte, zero_ne_one, one_ne_zero]; ring
  rw [hexp]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h; apply hx; ext i; fin_cases i
    · exact h.1
    · exact h.2
  rcases hne with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 - x 1), sq_nonneg (x 1)]
  · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0), sq_nonneg (x 0 - x 1)]
/-- Explicit strictly positive entries $\frac{1}{3}\begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ of
`cartanA2Rat⁻¹`. -/
theorem inv_cartanA2Rat_apply (i j : Fin 2) :
    cartanA2Rat⁻¹ i j = if i = j then (2 / 3 : ℚ) else 1 / 3 := by
  let invM : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun a b ↦ if a = b then (2 / 3 : ℚ) else 1 / 3
  have hmul : cartanA2Rat * invM = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [invM, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hdet : IsUnit cartanA2Rat.det := (isUnit_iff_isUnit_det _).mp isStieltjes_cartanA2Rat.isUnit
  have heq : cartanA2Rat⁻¹ = invM := by
    rw [← Matrix.mul_one cartanA2Rat⁻¹, ← hmul, ← Matrix.mul_assoc,
      nonsing_inv_mul _ hdet, Matrix.one_mul]
  rw [heq]; simp [invM]
/-- The affine $\widetilde{A}_1$ Z-matrix $\begin{pmatrix} 2 & -2 \\ -2 & 2 \end{pmatrix}$ over
`ℚ`, which is symmetric and a Z-matrix yet fails to be Stieltjes since $(1, 1)$ lies in its
kernel. -/
def affineA1Rat : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = j then 2 else -2
/-- Entrywise evaluation of `Matrix.affineA1Rat`. -/
@[simp, grind =] theorem affineA1Rat_apply (i j : Fin 2) :
    affineA1Rat i j = if i = j then 2 else -2 := by simp [affineA1Rat]
/-- `Matrix.affineA1Rat` is a symmetric Z-matrix that is **not** a Stieltjes matrix. -/
theorem isZMatrix_and_not_isStieltjes_affineA1Rat :
    affineA1Rat.IsSymm ∧ affineA1Rat.IsZMatrix ∧ ¬ affineA1Rat.IsStieltjes := by
  refine ⟨IsSymm.ext fun i j ↦ by simp [eq_comm],
    fun i j hij ↦ by simp [hij], fun hS ↦ ?_⟩
  have hpos := hS.dotProduct_mulVec_pos (x := fun _ : Fin 2 ↦ (1 : ℚ))
    (Function.ne_iff.mpr ⟨0, one_ne_zero⟩)
  have hzero :
      (fun _ : Fin 2 ↦ (1 : ℚ)) ⬝ᵥ affineA1Rat *ᵥ (fun _ : Fin 2 ↦ (1 : ℚ)) = 0 := by
    simp [dotProduct, mulVec, Fin.sum_univ_two]
  linarith
/-- Non-vacuity and non-tautology witness for `Matrix.IsZMatrix` on `Matrix (Fin 2) (Fin 2) ℚ`:
`cartanA2Rat` is a Z-matrix whereas the all-ones matrix has positive off-diagonal entries. -/
theorem exists_isZMatrix_and_not_fin_two_rat :
    (∃ M : Matrix (Fin 2) (Fin 2) ℚ, M.IsZMatrix) ∧
      (∃ M : Matrix (Fin 2) (Fin 2) ℚ, ¬ M.IsZMatrix) :=
  ⟨⟨cartanA2Rat, isStieltjes_cartanA2Rat.isZMatrix⟩,
    ⟨Matrix.of fun _ _ ↦ (1 : ℚ), fun hZ ↦ by
      have h := hZ (show (0 : Fin 2) ≠ 1 by decide)
      norm_num at h⟩⟩
/-- Non-vacuity and non-tautology witness for `Matrix.IsStieltjes` on
`Matrix (Fin 2) (Fin 2) ℚ`. -/
theorem exists_isStieltjes_and_not_fin_two_rat :
    (∃ M : Matrix (Fin 2) (Fin 2) ℚ, M.IsStieltjes) ∧
      (∃ M : Matrix (Fin 2) (Fin 2) ℚ, M.IsSymm ∧ M.IsZMatrix ∧ ¬ M.IsStieltjes) :=
  ⟨⟨cartanA2Rat, isStieltjes_cartanA2Rat⟩,
    ⟨affineA1Rat, isZMatrix_and_not_isStieltjes_affineA1Rat⟩⟩
end Matrix

namespace LinearMap.BilinForm
/-- Symmetric intersection form on `ℚ × ℚ × ℚ` of signature `(1, 2)` modeling a polarization
`H = (1, 0, 0)` with `H² = 1` orthogonal to an $A_2$-chain of two intersecting `(-2)`-curves
`E₁ = (0, 1, 0)` and `E₂ = (0, 0, 1)` (`E₁² = -2, E₂² = -2, E₁ · E₂ = 1`). -/
def a2SurfaceForm : LinearMap.BilinForm ℚ (ℚ × ℚ × ℚ) :=
  LinearMap.mk₂ ℚ
    (fun x y ↦ x.1 * y.1 - 2 * x.2.1 * y.2.1 + x.2.1 * y.2.2 + x.2.2 * y.2.1 - 2 * x.2.2 * y.2.2)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
/-- Evaluation formula for `a2SurfaceForm`. -/
@[simp, grind =] theorem a2SurfaceForm_apply (x y : ℚ × ℚ × ℚ) :
    a2SurfaceForm x y =
      x.1 * y.1 - 2 * x.2.1 * y.2.1 + x.2.1 * y.2.2 + x.2.2 * y.2.1 - 2 * x.2.2 * y.2.2 := by
  simp [a2SurfaceForm]
/-- `a2SurfaceForm` is symmetric. -/
theorem isSymm_a2SurfaceForm : a2SurfaceForm.IsSymm :=
  ⟨fun x y ↦ by simp only [a2SurfaceForm_apply]; ring⟩
/-- Three-element prime curve family on `ℚ × ℚ × ℚ`: `C 0 = H = (1, 0, 0)`, `C 1 = E₁ = (0, 1, 0)`,
and `C 2 = E₂ = (0, 0, 1)`. -/
def a2CurveFamily : Fin 3 → ℚ × ℚ × ℚ
  | 0 => (1, 0, 0)
  | 1 => (0, 1, 0)
  | 2 => (0, 0, 1)
/-- Definitional unfolding of `a2CurveFamily`. -/
theorem a2CurveFamily_def (i : Fin 3) :
    a2CurveFamily i = match i with | 0 => (1, 0, 0) | 1 => (0, 1, 0) | 2 => (0, 0, 1) := by rfl
/-- The index-`0` curve of `a2CurveFamily` is `H = (1, 0, 0)`. -/
@[simp] theorem a2CurveFamily_zero : a2CurveFamily 0 = (1, 0, 0) := by rfl
/-- The index-`1` curve of `a2CurveFamily` is `E₁ = (0, 1, 0)`. -/
@[simp] theorem a2CurveFamily_one : a2CurveFamily 1 = (0, 1, 0) := by rfl
/-- The index-`2` curve of `a2CurveFamily` is `E₂ = (0, 0, 1)`. -/
@[simp] theorem a2CurveFamily_two : a2CurveFamily 2 = (0, 0, 1) := by rfl
/-- `a2CurveFamily` is a prime curve family for `a2SurfaceForm` (`E₁ · E₂ = 1 ≥ 0`). -/
theorem isPrimeCurveFamily_a2CurveFamily : a2SurfaceForm.IsPrimeCurveFamily a2CurveFamily := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
/-- The two `(-2)`-curves `{1, 2}` form a `B`-exceptional configuration for `a2SurfaceForm`. -/
theorem isExceptionalCurveFinset_a2Pair :
    a2SurfaceForm.IsExceptionalCurveFinset a2CurveFamily ({1, 2} : Finset (Fin 3)) := by
  let e : Fin 2 ≃ ({1, 2} : Finset (Fin 3)) :=
    { toFun := fun i ↦ if i = 0 then ⟨1, by simp⟩ else ⟨2, by simp⟩
      invFun := fun s ↦ if s.1 = 1 then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> simp
      right_inv := fun s ↦ by
        rcases Finset.mem_insert.mp s.2 with h1 | h2
        · ext; simp [h1]
        · ext; simp [Finset.mem_singleton.mp h2] }
  rw [isExceptionalCurveFinset_iff, ← Matrix.isStieltjes_submatrix_equiv e]
  have hmat : (a2SurfaceForm.negGramMatrix a2CurveFamily {1, 2}).submatrix e e =
      Matrix.cartanA2Rat := by ext i j; fin_cases i <;> fin_cases j <;> simp [e]
  rw [hmat]; exact Matrix.isStieltjes_cartanA2Rat
/-- Explicit divisor `D = H + 2 E₁ + E₂ = (1, 2, 1)` on the $A_2$ surface model:
`D · E₁ = -3 < 0` and `D · E₂ = 0`, yet contracting `E₁` lifts discrepancy on `E₂`, forcing
strictly positive Zariski multiplicities `w(E₁) = 2` and `w(E₂) = 1`. -/
def a2Divisor : ℚ × ℚ × ℚ := (1, 2, 1)
/-- Definitional unfolding of `a2Divisor` as `(1, 2, 1)`. -/
theorem a2Divisor_def : a2Divisor = ((1, 2, 1) : ℚ × ℚ × ℚ) := by rfl
/-- Explicit finitely supported Zariski weight `2 [E₁] + 1 [E₂]` for `a2Divisor`. -/
noncomputable def a2ZariskiWeight : Fin 3 →₀ ℚ := Finsupp.single 1 2 + Finsupp.single 2 1
/-- The weight of `H` in `a2ZariskiWeight` is `0`. -/
@[simp] theorem a2ZariskiWeight_zero : a2ZariskiWeight 0 = 0 := by simp [a2ZariskiWeight]
/-- The weight of `E₁` in `a2ZariskiWeight` is `2`. -/
@[simp] theorem a2ZariskiWeight_one : a2ZariskiWeight 1 = 2 := by simp [a2ZariskiWeight]
/-- The weight of `E₂` in `a2ZariskiWeight` is `1`. -/
@[simp] theorem a2ZariskiWeight_two : a2ZariskiWeight 2 = 1 := by simp [a2ZariskiWeight]
/-- The support of `a2ZariskiWeight` is `{1, 2}`. -/
theorem support_a2ZariskiWeight : a2ZariskiWeight.support = ({1, 2} : Finset (Fin 3)) := by
  ext i; fin_cases i <;> simp
/-- `a2ZariskiWeight` witnesses the Zariski decomposition `a2Divisor = (1, 0, 0) + (0, 2, 1)`. -/
theorem isZariskiWitness_a2Divisor :
    a2SurfaceForm.IsZariskiWitness a2CurveFamily a2Divisor (1, 0, 0) (0, 2, 1) a2ZariskiWeight := by
  refine ⟨fun i ↦ by fin_cases i <;> simp, ?_, by ext <;> simp [a2Divisor], ?_,
    fun i ↦ by fin_cases i <;> simp, ?_⟩
  · rw [support_a2ZariskiWeight]; exact isExceptionalCurveFinset_a2Pair
  · rw [Finsupp.sum, support_a2ZariskiWeight]; ext <;> simp
  · intro i hi; rw [support_a2ZariskiWeight] at hi
    rcases Finset.mem_insert.mp hi with rfl | hi2
    · simp
    · rw [Finset.mem_singleton.mp hi2]; simp
/-- **Domain-authentic $A_2$ propagation witness**: `a2Divisor` satisfies `B D E₁ = -3 < 0` and
`B D E₂ = 0`, yet its unique Zariski decomposition forces *both* exceptional multiplicities
`w(E₁) = 2 > 0` and `w(E₂) = 1 > 0`. -/
theorem exists_a2_zariski_propagation_witness :
    a2SurfaceForm a2Divisor (a2CurveFamily 1) < 0 ∧
      a2SurfaceForm a2Divisor (a2CurveFamily 2) = 0 ∧
      a2SurfaceForm.IsZariskiDecomposition a2CurveFamily a2Divisor (1, 0, 0) (0, 2, 1) ∧
      ∀ P N w, a2SurfaceForm.IsZariskiWitness a2CurveFamily a2Divisor P N w →
        0 < w 1 ∧ 0 < w 2 := by
  refine ⟨by norm_num [a2Divisor], by norm_num [a2Divisor],
    isZariskiWitness_a2Divisor.isZariskiDecomposition, fun P N w hw ↦ ?_⟩
  have heq := hw.coeff_unique isSymm_a2SurfaceForm isPrimeCurveFamily_a2CurveFamily
    isZariskiWitness_a2Divisor
  rw [heq]; simp
/-- Non-pseudoeffective negative witness: `-H = (-1, 0, 0)` admits **no** Zariski decomposition
relative to `a2CurveFamily`, because every effective curve combination pairs nonpositively with `H`
in first-coordinate projection. -/
theorem not_isZariskiDecomposition_neg_polarization_a2SurfaceForm (P N : ℚ × ℚ × ℚ) :
    ¬ a2SurfaceForm.IsZariskiDecomposition a2CurveFamily (-1, 0, 0) P N := by
  rintro ⟨w, hw⟩
  have hP0 : 0 ≤ P.1 := by simpa using hw.isRelNef_pos 0
  have hN0 : N.1 = 0 := by
    rw [hw.neg_eq_sum, Finsupp.sum]
    have hfst : (∑ x ∈ w.support, w x • a2CurveFamily x).1 =
        ∑ x ∈ w.support, w x * (a2CurveFamily x).1 :=
      map_sum (AddMonoidHom.fst ℚ (ℚ × ℚ)) _ _
    rw [hfst]; refine Finset.sum_eq_zero fun i hi ↦ ?_
    fin_cases i
    · have h0not : (0 : Fin 3) ∉ w.support := fun h0mem ↦ by
        have hdiag := hw.isExceptionalCurveFinset_support.diag_pos ⟨0, h0mem⟩
        simp only [negGramMatrix_apply, a2CurveFamily_zero, a2SurfaceForm_apply] at hdiag
        norm_num at hdiag
      exact (h0not hi).elim
    · simp
    · simp
  have hD1 : (-1 : ℚ) = P.1 + N.1 := congrArg Prod.fst hw.eq_add
  linarith
/-- Non-vacuity and non-tautology witness for `IsPrimeCurveFamily` on `a2SurfaceForm`:
`a2CurveFamily` pairs distinct curves nonnegatively, whereas the constant family repeating `E₁`
pairs negatively (`E₁ · E₁ = -2 < 0`). -/
theorem exists_isPrimeCurveFamily_and_not_a2SurfaceForm :
    (∃ C : Fin 3 → ℚ × ℚ × ℚ, a2SurfaceForm.IsPrimeCurveFamily C) ∧
      (∃ C : Fin 3 → ℚ × ℚ × ℚ, ¬ a2SurfaceForm.IsPrimeCurveFamily C) :=
  ⟨⟨a2CurveFamily, isPrimeCurveFamily_a2CurveFamily⟩,
    ⟨fun _ ↦ (0, 1, 0), fun hC ↦ by
      have h := hC (show (0 : Fin 3) ≠ 1 by decide)
      simp only [a2SurfaceForm_apply] at h; norm_num at h⟩⟩
/-- Non-vacuity and non-tautology witness for `IsRelNef` on `a2SurfaceForm`: the polarization
`H = (1, 0, 0)` is `a2CurveFamily`-nef, whereas `a2Divisor = (1, 2, 1)` pairs negatively with `E₁`
(`-3 < 0`). -/
theorem exists_isRelNef_and_not_a2SurfaceForm :
    (∃ P : ℚ × ℚ × ℚ, a2SurfaceForm.IsRelNef a2CurveFamily P) ∧
      (∃ P : ℚ × ℚ × ℚ, ¬ a2SurfaceForm.IsRelNef a2CurveFamily P) :=
  ⟨⟨(1, 0, 0), isZariskiWitness_a2Divisor.isRelNef_pos⟩,
    ⟨a2Divisor, fun hnef ↦ by
      have h := hnef 1
      simp only [a2Divisor_def, a2CurveFamily_one, a2SurfaceForm_apply] at h
      norm_num at h⟩⟩
/-- Non-vacuity and non-tautology witness for `IsExceptionalCurveFinset` on `a2SurfaceForm`:
`{1, 2}` (`E₁, E₂`) is exceptional, whereas `{0}` (`H` with `H² = 1 > 0`) is not. -/
theorem exists_isExceptionalCurveFinset_and_not_a2SurfaceForm :
    (∃ S : Finset (Fin 3), a2SurfaceForm.IsExceptionalCurveFinset a2CurveFamily S) ∧
      (∃ S : Finset (Fin 3), ¬ a2SurfaceForm.IsExceptionalCurveFinset a2CurveFamily S) :=
  ⟨⟨{1, 2}, isExceptionalCurveFinset_a2Pair⟩,
    ⟨{0}, fun hS ↦ by
      have hdiag := hS.diag_pos ⟨0, Finset.mem_singleton_self 0⟩
      simp only [negGramMatrix_apply, a2CurveFamily_zero, a2SurfaceForm_apply] at hdiag
      norm_num at hdiag⟩⟩
/-- Non-vacuity and non-tautology witness for `IsZariskiWitness` on `a2SurfaceForm`:
`a2ZariskiWeight` witnesses `(1, 0, 0) + (0, 2, 1)` for `a2Divisor`, whereas `0` fails to witness
`(a2Divisor, 0)` since `a2Divisor` is not `a2CurveFamily`-nef. -/
theorem exists_isZariskiWitness_and_not_a2SurfaceForm :
    (∃ P N w, a2SurfaceForm.IsZariskiWitness a2CurveFamily a2Divisor P N w) ∧
      (∃ P N w, ¬ a2SurfaceForm.IsZariskiWitness a2CurveFamily a2Divisor P N w) :=
  ⟨⟨(1, 0, 0), (0, 2, 1), a2ZariskiWeight, isZariskiWitness_a2Divisor⟩,
    ⟨a2Divisor, 0, 0, fun hw ↦ by
      have h := hw.isRelNef_pos 1
      simp only [a2Divisor_def, a2CurveFamily_one, a2SurfaceForm_apply] at h
      norm_num at h⟩⟩
/-- Non-vacuity and non-tautology witness for `IsZariskiDecomposition` on `ℚ × ℚ × ℚ`. -/
theorem exists_isZariskiDecomposition_and_not_a2SurfaceForm :
    (∃ D P N : ℚ × ℚ × ℚ,
      a2SurfaceForm.IsZariskiDecomposition a2CurveFamily D P N ∧ N ≠ 0) ∧
    (∃ D : ℚ × ℚ × ℚ,
      ∀ P N, ¬ a2SurfaceForm.IsZariskiDecomposition a2CurveFamily D P N) :=
  ⟨⟨a2Divisor, (1, 0, 0), (0, 2, 1), isZariskiWitness_a2Divisor.isZariskiDecomposition,
    by simp⟩, ⟨(-1, 0, 0), not_isZariskiDecomposition_neg_polarization_a2SurfaceForm⟩⟩
end LinearMap.BilinForm
