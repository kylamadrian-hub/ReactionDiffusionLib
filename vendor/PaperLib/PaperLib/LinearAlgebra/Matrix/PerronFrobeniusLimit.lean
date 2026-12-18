module

public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Primitive

import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Quantitative Perron–Frobenius Power Convergence for Primitive Matrices

For any primitive real matrix `A : Matrix n n ℝ` on a nonempty finite index type `n`, this module
develops the canonical rank-one Perron projection `Matrix.IsIrreducible.perronProjection`
(`vecMulVec v w` built from strictly positive right and left Perron eigenvectors `v, w : n → ℝ`
normalized by `w ⬝ᵥ v = 1`), its uniqueness across all normalized positive right/left eigenvector
pairs, spectral deflation of `Q = r⁻¹ • A - P`, strict contraction of every complex eigenvalue of
`Q`, quantitative exponential convergence of `(r⁻¹ • A) ^ k` to `P` in both the `L^∞` operator norm
and entrywise, topological power convergence `Tendsto (fun k ↦ (r⁻¹ • A) ^ k) atTop (𝓝 P)`, and
concrete `Fin 2` primitive and non-primitive witnesses.

## Main declarations

* Perron projection and uniqueness:
  `Matrix.IsPrimitive.transpose`,
  `Matrix.IsIrreducible.exists_normalized_perron_eigenvectors`,
  `Matrix.IsIrreducible.perronProjection`,
  `Matrix.IsIrreducible.perronProjection_pos`,
  `Matrix.IsIrreducible.perronProjection_mul_self`,
  `Matrix.IsIrreducible.mul_perronProjection`,
  `Matrix.IsIrreducible.perronProjection_mul`,
  `Matrix.IsIrreducible.transpose_perronProjection`,
  `Matrix.IsIrreducible.vecMulVec_eq_of_mulVec_eq_smul`,
  `Matrix.IsIrreducible.vecMulVec_eq_perronProjection`.
* Spectral deflation:
  `Matrix.sub_vecMulVec_mul_vecMulVec`,
  `Matrix.vecMulVec_mul_sub_vecMulVec`,
  `Matrix.pow_smul_eq_add_pow_sub_vecMulVec`,
  `Matrix.IsIrreducible.exists_eq_smul_of_map_mulVec_eq_smul`,
  `Matrix.IsPrimitive.mem_spectrum_mul_of_mem_spectrum_deflation`,
  `Matrix.IsPrimitive.norm_lt_one_of_mem_spectrum_deflation`,
  `Matrix.IsPrimitive.perronRoot_deflation_lt_one`,
  `Matrix.IsPrimitive.perronRoot_deflation_lt_of_lt`.
* Quantitative exponential convergence and power limit:
  `Matrix.IsPrimitive.exists_norm_pow_sub_le_of_lt`,
  `Matrix.IsPrimitive.exists_norm_pow_sub_vecMulVec_le`,
  `Matrix.IsPrimitive.tendsto_pow_smul_vecMulVec`,
  `Matrix.IsPrimitive.exists_perronProjection_exp_bound`,
  `Matrix.IsPrimitive.tendsto_pow_perronRoot_inv_smul`.
* Concrete `Fin 2` witnesses:
  `Matrix.isPrimitive_fin_two_fibonacci`,
  `Matrix.exists_pow_converges_fin_two_fibonacci`,
  `Matrix.isIrreducible_fin_two_swap`,
  `Matrix.perronRoot_fin_two_swap`,
  `Matrix.not_isPrimitive_fin_two_swap`,
  `Matrix.not_tendsto_pow_fin_two_swap`,
  `Matrix.not_exists_rank_one_limit_fin_two_swap`.
-/

@[expose] public section

open scoped Matrix NNReal ENNReal Topology Matrix.Norms.Operator
open Filter

namespace Matrix

/-! ### 1. Normalized right and left Perron eigenvectors and the Perron projection -/

section PerronProjection

section OrderedCommRing
variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [LinearOrder R]

/-- Primitivity of a square matrix is preserved under transposition. -/
theorem IsPrimitive.transpose {A : Matrix n n R} (hA : A.IsPrimitive) : Aᵀ.IsPrimitive := by
  obtain ⟨hnn, k, hk, hpos⟩ := hA
  refine ⟨fun i j ↦ hnn j i, k, hk, fun i j ↦ ?_⟩
  rw [← transpose_pow, transpose_apply]
  exact hpos j i

end OrderedCommRing

section CommRingIdentities
variable {n R : Type*} [Fintype n] [CommRing R]

private lemma vecMulVec_mul_self_of_dotProduct_eq_one {v w : n → R} (hwv : w ⬝ᵥ v = 1) :
    vecMulVec v w * vecMulVec v w = vecMulVec v w := by
  rw [vecMulVec_mul_vecMulVec, hwv, one_smul]

private lemma mul_vecMulVec_of_mulVec_eq_smul {A : Matrix n n R} {r : R} {v w : n → R}
    (hAv : A *ᵥ v = r • v) : A * vecMulVec v w = r • vecMulVec v w := by
  rw [mul_vecMulVec, hAv, smul_vecMulVec]

private lemma vecMulVec_mul_of_transpose_mulVec_eq_smul {A : Matrix n n R} {r : R} {v w : n → R}
    (hAw : Aᵀ *ᵥ w = r • w) : vecMulVec v w * A = r • vecMulVec v w := by
  have hwA : w ᵥ* A = r • w := by rwa [← mulVec_transpose]
  rw [vecMulVec_mul, hwA, vecMulVec_smul]

end CommRingIdentities

section RealIrreducible
variable {n : Type*} [Fintype n] [Nonempty n]

/-- Every irreducible real matrix `A` on a nonempty finite index type admits strictly positive right
and left Perron eigenvectors `v, w : n → ℝ` for `r = A.perronRoot > 0` normalized by `w ⬝ᵥ v = 1`.
-/
theorem IsIrreducible.exists_normalized_perron_eigenvectors {A : Matrix n n ℝ}
    (hA : A.IsIrreducible) :
    ∃ r : ℝ, 0 < r ∧ r = A.perronRoot ∧
      ∃ v w : n → ℝ, (∀ i, 0 < v i) ∧ (∀ i, 0 < w i) ∧
        A *ᵥ v = r • v ∧ Aᵀ *ᵥ w = r • w ∧ w ⬝ᵥ v = 1 := by
  obtain ⟨r, v, w, hr, hv, hw, hAv, hwA, hwv⟩ := exists_left_right_perron_eigenvectors hA
  have hr_eq : r = A.perronRoot := (perronRoot_eq_of_isIrreducible_mulVec hA hr.le hv hAv).symm
  refine ⟨r, hr, hr_eq, v, w, hv, hw, hAv, ?_, hwv⟩
  rwa [mulVec_transpose]

/-- Uniqueness of the rank-one Perron projection: for an irreducible real matrix `A`, any two pairs
of strictly positive right and left eigenvectors `(v, w)` and `(v', w')` normalized by
`w ⬝ᵥ v = 1` and `w' ⬝ᵥ v' = 1` determine the exact same matrix `vecMulVec v' w' = vecMulVec v w`.
-/
theorem IsIrreducible.vecMulVec_eq_of_mulVec_eq_smul {A : Matrix n n ℝ} (hA : A.IsIrreducible)
    {r₁ r₂ s₁ s₂ : ℝ} {v w v' w' : n → ℝ}
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i)
    (hAv : A *ᵥ v = r₁ • v) (hAw : Aᵀ *ᵥ w = r₂ • w) (hwv : w ⬝ᵥ v = 1)
    (hv' : ∀ i, 0 < v' i) (hw' : ∀ i, 0 < w' i)
    (hAv' : A *ᵥ v' = s₁ • v') (hAw' : Aᵀ *ᵥ w' = s₂ • w') (hwv' : w' ⬝ᵥ v' = 1) :
    vecMulVec v' w' = vecMulVec v w := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hv'0 : v' ≠ 0 := fun h ↦ (hv' i₀).ne' (congrFun h i₀)
  have hw'0 : w' ≠ 0 := fun h ↦ (hw' i₀).ne' (congrFun h i₀)
  obtain ⟨c, _, rfl⟩ :=
    hA.exists_pos_eq_smul_of_mulVec_eq_smul hv hAv (fun i ↦ (hv' i).le) hv'0 hAv'
  obtain ⟨d, _, rfl⟩ :=
    hA.transpose.exists_pos_eq_smul_of_mulVec_eq_smul hw hAw (fun i ↦ (hw' i).le) hw'0 hAw'
  have hcd : c * d = 1 := by
    have h1 := hwv'
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hwv, mul_one] at h1
    linarith
  rw [smul_vecMulVec, vecMulVec_smul, smul_smul, hcd, one_smul]

/-- The canonical rank-one Perron projection `P = vecMulVec v w` of an irreducible real matrix `A`
on a nonempty finite index type, where `v` and `w` are strictly positive right and left Perron
eigenvectors normalized by `w ⬝ᵥ v = 1`. -/
noncomputable def IsIrreducible.perronProjection {A : Matrix n n ℝ} (hA : A.IsIrreducible) :
    Matrix n n ℝ :=
  let hv := hA.exists_normalized_perron_eigenvectors.choose_spec.2.2
  vecMulVec hv.choose hv.choose_spec.choose

theorem IsIrreducible.perronProjection_def {A : Matrix n n ℝ} (hA : A.IsIrreducible) :
    hA.perronProjection =
      let hv := hA.exists_normalized_perron_eigenvectors.choose_spec.2.2
      vecMulVec hv.choose hv.choose_spec.choose := rfl

/-- Any normalized pair of strictly positive right and left eigenvectors `(v, w)` of an irreducible
real matrix `A` realizes `hA.perronProjection = vecMulVec v w`. -/
theorem IsIrreducible.vecMulVec_eq_perronProjection {A : Matrix n n ℝ} (hA : A.IsIrreducible)
    {r₁ r₂ : ℝ} {v w : n → ℝ} (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i)
    (hAv : A *ᵥ v = r₁ • v) (hAw : Aᵀ *ᵥ w = r₂ • w) (hwv : w ⬝ᵥ v = 1) :
    vecMulVec v w = hA.perronProjection := by
  let hex := hA.exists_normalized_perron_eigenvectors.choose_spec.2.2
  obtain ⟨hv₀, hw₀, hAv₀, hAw₀, hwv₀⟩ := hex.choose_spec.choose_spec
  exact hA.vecMulVec_eq_of_mulVec_eq_smul hv₀ hw₀ hAv₀ hAw₀ hwv₀ hv hw hAv hAw hwv

/-- Every entry of the Perron projection `hA.perronProjection` is strictly positive. -/
theorem IsIrreducible.perronProjection_pos {A : Matrix n n ℝ} (hA : A.IsIrreducible) (i j : n) :
    0 < hA.perronProjection i j := by
  let hex := hA.exists_normalized_perron_eigenvectors.choose_spec.2.2
  obtain ⟨hv₀, hw₀, _, _, _⟩ := hex.choose_spec.choose_spec
  rw [perronProjection_def, vecMulVec_apply]
  exact mul_pos (hv₀ i) (hw₀ j)

/-- The Perron projection is idempotent: `P * P = P`. -/
@[simp, grind =]
theorem IsIrreducible.perronProjection_mul_self {A : Matrix n n ℝ} (hA : A.IsIrreducible) :
    hA.perronProjection * hA.perronProjection = hA.perronProjection := by
  let hex := hA.exists_normalized_perron_eigenvectors.choose_spec.2.2
  obtain ⟨_, _, _, _, hwv₀⟩ := hex.choose_spec.choose_spec
  exact vecMulVec_mul_self_of_dotProduct_eq_one hwv₀

/-- Right multiplication of `A` by its Perron projection scales by `A.perronRoot`. -/
@[simp, grind =]
theorem IsIrreducible.mul_perronProjection {A : Matrix n n ℝ} (hA : A.IsIrreducible) :
    A * hA.perronProjection = A.perronRoot • hA.perronProjection := by
  have hr := hA.exists_normalized_perron_eigenvectors.choose_spec.2.1
  let hex := hA.exists_normalized_perron_eigenvectors.choose_spec.2.2
  obtain ⟨_, _, hAv₀, _, _⟩ := hex.choose_spec.choose_spec
  rw [← hr]
  exact mul_vecMulVec_of_mulVec_eq_smul hAv₀

/-- Left multiplication of `A` by its Perron projection scales by `A.perronRoot`. -/
@[simp, grind =]
theorem IsIrreducible.perronProjection_mul {A : Matrix n n ℝ} (hA : A.IsIrreducible) :
    hA.perronProjection * A = A.perronRoot • hA.perronProjection := by
  have hr := hA.exists_normalized_perron_eigenvectors.choose_spec.2.1
  let hex := hA.exists_normalized_perron_eigenvectors.choose_spec.2.2
  obtain ⟨_, _, _, hAw₀, _⟩ := hex.choose_spec.choose_spec
  rw [← hr]
  exact vecMulVec_mul_of_transpose_mulVec_eq_smul hAw₀

/-- Transposing the Perron projection of `A` gives the Perron projection of `Aᵀ`. -/
@[simp, grind =]
theorem IsIrreducible.transpose_perronProjection {A : Matrix n n ℝ} (hA : A.IsIrreducible) :
    hA.perronProjectionᵀ = hA.transpose.perronProjection := by
  let hex := hA.exists_normalized_perron_eigenvectors.choose_spec.2.2
  obtain ⟨hv₀, hw₀, hAv₀, hAw₀, hwv₀⟩ := hex.choose_spec.choose_spec
  rw [perronProjection_def, transpose_vecMulVec]
  exact hA.transpose.vecMulVec_eq_perronProjection hw₀ hv₀ hAw₀
    (by rwa [transpose_transpose]) (by rwa [dotProduct_comm])

end RealIrreducible

end PerronProjection

/-! ### 2. Spectral deflation -/

section Deflation

section FieldDeflation
variable {n K : Type*} [Fintype n] [Field K]

/-- Right orthogonality `(r⁻¹ • A - P) * P = 0` for `P = vecMulVec v w` when `A *ᵥ v = r • v`,
`r ≠ 0`, and `w ⬝ᵥ v = 1`. -/
theorem sub_vecMulVec_mul_vecMulVec {A : Matrix n n K} {r : K} (hr : r ≠ 0) {v w : n → K}
    (hAv : A *ᵥ v = r • v) (hwv : w ⬝ᵥ v = 1) :
    (r⁻¹ • A - vecMulVec v w) * vecMulVec v w = 0 := by
  rw [sub_mul, smul_mul_assoc, mul_vecMulVec_of_mulVec_eq_smul hAv,
    vecMulVec_mul_self_of_dotProduct_eq_one hwv, smul_smul, inv_mul_cancel₀ hr, one_smul, sub_self]

/-- Left orthogonality `P * (r⁻¹ • A - P) = 0` for `P = vecMulVec v w` when `Aᵀ *ᵥ w = r • w`,
`r ≠ 0`, and `w ⬝ᵥ v = 1`. -/
theorem vecMulVec_mul_sub_vecMulVec {A : Matrix n n K} {r : K} (hr : r ≠ 0) {v w : n → K}
    (hAw : Aᵀ *ᵥ w = r • w) (hwv : w ⬝ᵥ v = 1) :
    vecMulVec v w * (r⁻¹ • A - vecMulVec v w) = 0 := by
  rw [mul_sub, mul_smul_comm, vecMulVec_mul_of_transpose_mulVec_eq_smul hAw,
    vecMulVec_mul_self_of_dotProduct_eq_one hwv, smul_smul, inv_mul_cancel₀ hr, one_smul, sub_self]

/-- Spectral deflation power decomposition: for `Q = r⁻¹ • A - P` with `P = vecMulVec v w`,
`(r⁻¹ • A) ^ k = P + Q ^ k` for all `k ≥ 1`. -/
theorem pow_smul_eq_add_pow_sub_vecMulVec [DecidableEq n] {A : Matrix n n K} {r : K} (hr : r ≠ 0)
    {v w : n → K} (hAv : A *ᵥ v = r • v) (hAw : Aᵀ *ᵥ w = r • w) (hwv : w ⬝ᵥ v = 1)
    {k : ℕ} (hk : 1 ≤ k) :
    (r⁻¹ • A) ^ k = vecMulVec v w + (r⁻¹ • A - vecMulVec v w) ^ k := by
  set P := vecMulVec v w
  set Q := r⁻¹ • A - P
  have hPP : P * P = P := vecMulVec_mul_self_of_dotProduct_eq_one hwv
  have hQP : Q * P = 0 := sub_vecMulVec_mul_vecMulVec hr hAv hwv
  have hPQ : P * Q = 0 := vecMulVec_mul_sub_vecMulVec hr hAw hwv
  have hdecomp : r⁻¹ • A = P + Q := (add_sub_cancel P (r⁻¹ • A)).symm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  rw [add_comm 1 m]
  induction m with
  | zero =>
    rw [zero_add, pow_one, pow_one, hdecomp]
  | succ m ih =>
    have hpowQP : Q ^ (m + 1) * P = 0 := by
      rw [pow_succ, Matrix.mul_assoc, hQP, Matrix.mul_zero]
    rw [Nat.add_right_comm, pow_succ, ih, hdecomp, add_mul, mul_add, mul_add, hPP, hPQ, hpowQP,
      add_zero, zero_add, ← pow_succ]

end FieldDeflation

section ComplexDeflation
variable {n : Type*} [Fintype n]

/-- Over `ℂ`, the eigenspace of `A.map Complex.ofReal` for the Perron root `r` of an irreducible
real matrix `A` is one-dimensional and spanned by `fun i ↦ (v i : ℂ)`. -/
theorem IsIrreducible.exists_eq_smul_of_map_mulVec_eq_smul {A : Matrix n n ℝ}
    (hA : A.IsIrreducible) {r : ℝ} {v : n → ℝ} (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = r • v)
    {z : n → ℂ} (hAz : A.map ((↑) : ℝ → ℂ) *ᵥ z = (r : ℂ) • z) :
    ∃ c : ℂ, z = c • fun i ↦ (v i : ℂ) := by
  have hre : A *ᵥ (fun i ↦ (z i).re) = r • fun i ↦ (z i).re := by
    ext i
    have hi := congrArg Complex.re (congrFun hAz i)
    simpa [mulVec, dotProduct, Complex.re_sum] using hi
  have him : A *ᵥ (fun i ↦ (z i).im) = r • fun i ↦ (z i).im := by
    ext i
    have hi := congrArg Complex.im (congrFun hAz i)
    simpa [mulVec, dotProduct, Complex.im_sum] using hi
  obtain ⟨a, ha⟩ := hA.exists_eq_smul_of_mulVec_eq_smul hv hAv hre
  obtain ⟨b, hb⟩ := hA.exists_eq_smul_of_mulVec_eq_smul hv hAv him
  refine ⟨⟨a, b⟩, funext fun i ↦ ?_⟩
  apply Complex.ext
  · simpa [Pi.smul_apply] using congrFun ha i
  · simpa [Pi.smul_apply] using congrFun hb i

variable [DecidableEq n]

/-- Every nonzero complex eigenvalue `μ` of the deflated matrix `Q = r⁻¹ • A - vecMulVec v w` of a
primitive real matrix `A` satisfies `r * μ ∈ spectrum ℂ (A.map (↑))` and `r * μ ≠ r`. -/
theorem IsPrimitive.mem_spectrum_mul_of_mem_spectrum_deflation {A : Matrix n n ℝ}
    (hA : A.IsPrimitive) {r : ℝ} (hr : 0 < r) {v w : n → ℝ}
    (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = r • v) (hAw : Aᵀ *ᵥ w = r • w) (hwv : w ⬝ᵥ v = 1)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((r⁻¹ • A - vecMulVec v w).map ((↑) : ℝ → ℂ))) (hμ0 : μ ≠ 0) :
    (r : ℂ) * μ ∈ spectrum ℂ (A.map ((↑) : ℝ → ℂ)) ∧ (r : ℂ) * μ ≠ r := by
  set P := vecMulVec v w
  set Q := r⁻¹ • A - P
  obtain ⟨z, hz, hQz⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  have hPQ : P * Q = 0 := vecMulVec_mul_sub_vecMulVec hr.ne' hAw hwv
  have hPQ_map : P.map ((↑) : ℝ → ℂ) * Q.map ((↑) : ℝ → ℂ) = 0 := by
    ext i j
    have hij := congrFun₂ hPQ i j
    simpa [Matrix.mul_apply] using congrArg Complex.ofReal hij
  have hPz : P.map ((↑) : ℝ → ℂ) *ᵥ z = 0 := by
    have hmul : P.map ((↑) : ℝ → ℂ) *ᵥ (Q.map ((↑) : ℝ → ℂ) *ᵥ z) = 0 := by
      rw [mulVec_mulVec, hPQ_map, zero_mulVec]
    rw [hQz, mulVec_smul, smul_eq_zero] at hmul
    exact hmul.resolve_left hμ0
  have hrA_z : (r⁻¹ • A).map ((↑) : ℝ → ℂ) *ᵥ z = μ • z := by
    have hadd : (r⁻¹ • A).map ((↑) : ℝ → ℂ) = Q.map ((↑) : ℝ → ℂ) + P.map ((↑) : ℝ → ℂ) := by
      ext i j; simp [Q]
    rw [hadd, add_mulVec, hQz, hPz, add_zero]
  have hAz : A.map ((↑) : ℝ → ℂ) *ᵥ z = ((r : ℂ) * μ) • z := by
    have hsmul : (r⁻¹ • A).map ((↑) : ℝ → ℂ) = ((r : ℂ)⁻¹) • A.map ((↑) : ℝ → ℂ) := by
      ext i j; simp
    rw [hsmul, smul_mulVec] at hrA_z
    have h := congrArg ((r : ℂ) • ·) hrA_z
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    simpa [smul_smul, mul_inv_cancel₀ hrC] using h
  refine ⟨mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨z, hz, hAz⟩, fun heq ↦ ?_⟩
  rw [heq] at hAz
  obtain ⟨c, rfl⟩ := hA.isIrreducible.exists_eq_smul_of_map_mulVec_eq_smul hv hAv hAz
  have hPv_real : P *ᵥ v = v := by
    rw [vecMulVec_mulVec, hwv]
    simp
  have hPv : P.map ((↑) : ℝ → ℂ) *ᵥ (fun i ↦ (v i : ℂ)) = fun i ↦ (v i : ℂ) := by
    ext i
    simpa [mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hPv_real i)
  rw [mulVec_smul, hPv] at hPz
  exact hz hPz

/-- Every complex eigenvalue `μ` of the deflated matrix `Q = r⁻¹ • A - vecMulVec v w` of a
primitive real matrix `A` has modulus strictly less than `1`. -/
theorem IsPrimitive.norm_lt_one_of_mem_spectrum_deflation {A : Matrix n n ℝ}
    (hA : A.IsPrimitive) {r : ℝ} (hr : 0 < r) {v w : n → ℝ}
    (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = r • v) (hAw : Aᵀ *ᵥ w = r • w) (hwv : w ⬝ᵥ v = 1)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((r⁻¹ • A - vecMulVec v w).map ((↑) : ℝ → ℂ))) :
    ‖μ‖ < 1 := by
  by_cases hμ0 : μ = 0
  · simp [hμ0]
  · obtain ⟨hspec, hne⟩ :=
      hA.mem_spectrum_mul_of_mem_spectrum_deflation hr hv hAv hAw hwv hμ hμ0
    have hlt : ‖(r : ℂ) * μ‖ < r := hA.norm_lt_of_mem_spectrum hv hAv hspec hne
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le] at hlt
    exact (mul_lt_iff_lt_one_right hr).mp hlt

/-- If every complex eigenvalue `λ ≠ r` of a primitive real matrix `A` satisfies `‖λ‖ < r * ρ` for
`ρ > 0`, then the spectral radius (`perronRoot`) of `r⁻¹ • A - vecMulVec v w` is strictly less than
`ρ`. -/
theorem IsPrimitive.perronRoot_deflation_lt_of_lt [Nonempty n] {A : Matrix n n ℝ}
    (hA : A.IsPrimitive) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) {v w : n → ℝ}
    (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = r • v) (hAw : Aᵀ *ᵥ w = r • w) (hwv : w ⬝ᵥ v = 1)
    (hspec_lt : ∀ μ ∈ spectrum ℂ (A.map ((↑) : ℝ → ℂ)), μ ≠ r → ‖μ‖ < r * ρ) :
    perronRoot (r⁻¹ • A - vecMulVec v w) < ρ := by
  set Q := r⁻¹ • A - vecMulVec v w
  let ρnn : ℝ≥0 := ⟨ρ, hρ.le⟩
  have hQspec : ∀ μ ∈ spectrum ℂ (Q.map Complex.ofReal), ‖μ‖₊ < ρnn := by
    intro μ hμ
    rw [← NNReal.coe_lt_coe, coe_nnNorm]
    change ‖μ‖ < ρ
    by_cases hμ0 : μ = 0
    · simpa [hμ0] using hρ
    · obtain ⟨hmem, hne⟩ :=
        hA.mem_spectrum_mul_of_mem_spectrum_deflation hr hv hAv hAw hwv hμ hμ0
      have hlt : ‖(r : ℂ) * μ‖ < r * ρ := hspec_lt ((r : ℂ) * μ) hmem hne
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le] at hlt
      exact lt_of_mul_lt_mul_left hlt hr.le
  have hsrad : spectralRadius ℂ (Q.map Complex.ofReal) < (ρnn : ℝ≥0∞) :=
    spectrum.spectralRadius_lt_of_forall_lt (Q.map Complex.ofReal) hQspec
  rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot Q] at hsrad
  exact (ENNReal.ofReal_lt_coe_iff (perronRoot_nonneg Q)).mp hsrad

/-- The spectral radius (`perronRoot`) of the deflated matrix `r⁻¹ • A - vecMulVec v w` of a
primitive real matrix `A` is strictly less than `1`. -/
theorem IsPrimitive.perronRoot_deflation_lt_one [Nonempty n] {A : Matrix n n ℝ}
    (hA : A.IsPrimitive) {r : ℝ} (hr : 0 < r) {v w : n → ℝ}
    (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = r • v) (hAw : Aᵀ *ᵥ w = r • w) (hwv : w ⬝ᵥ v = 1) :
    perronRoot (r⁻¹ • A - vecMulVec v w) < 1 := by
  refine hA.perronRoot_deflation_lt_of_lt hr zero_lt_one hv hAv hAw hwv fun μ hμ hne ↦ ?_
  rw [mul_one]
  exact hA.norm_lt_of_mem_spectrum hv hAv hμ hne

end ComplexDeflation

end Deflation

/-! ### 3. Quantitative exponential convergence and power limit -/

section Convergence

section Helpers
variable {n : Type*} [Fintype n]

private lemma map_ofReal_pow_eq [DecidableEq n] (B : Matrix n n ℝ) (k : ℕ) :
    (B.map Complex.ofReal) ^ k = (B ^ k).map Complex.ofReal := by
  induction k with
  | zero =>
    ext i j
    by_cases h : i = j <;> simp [h]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    ext i j
    simp [Matrix.mul_apply]

private lemma linfty_opNorm_real_eq_map_ofReal (B : Matrix n n ℝ) :
    ‖B‖ = ‖B.map Complex.ofReal‖ := by
  rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
  congr 1
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ext
  simp [coe_nnNorm]

end Helpers

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- **Sharp-rate quantitative Perron–Frobenius convergence**: for any `ρ ∈ (0, 1)` such that every
complex eigenvalue `μ ≠ r` of a primitive real matrix `A` satisfies `‖μ‖ < r * ρ`, there exists
`C > 0` such that `‖(r⁻¹ • A) ^ k - vecMulVec v w‖ ≤ C * ρ ^ k` (and entrywise
`|(r⁻¹ • A) ^ k i j - (vecMulVec v w) i j| ≤ C * ρ ^ k`) for all `k ≥ 1`. -/
theorem IsPrimitive.exists_norm_pow_sub_le_of_lt {A : Matrix n n ℝ} (hA : A.IsPrimitive)
    {r ρ : ℝ} (hr : 0 < r) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) {v w : n → ℝ}
    (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = r • v) (hAw : Aᵀ *ᵥ w = r • w) (hwv : w ⬝ᵥ v = 1)
    (hspec_lt : ∀ μ ∈ spectrum ℂ (A.map ((↑) : ℝ → ℂ)), μ ≠ r → ‖μ‖ < r * ρ) :
    ∃ C > 0, ∀ k ≥ 1,
      ‖(r⁻¹ • A) ^ k - vecMulVec v w‖ ≤ C * ρ ^ k ∧
      ∀ i j, |((r⁻¹ • A) ^ k) i j - vecMulVec v w i j| ≤ C * ρ ^ k := by
  set P := vecMulVec v w
  set Q := r⁻¹ • A - P
  have hg_lt : gelfandRadius (Q.map Complex.ofReal) < ρ := by
    rw [← perronRoot_eq_gelfandRadius Q]
    exact hA.perronRoot_deflation_lt_of_lt hr hρ.1 hv hAv hAw hwv hspec_lt
  obtain ⟨C, hC, hbound⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt (Q.map Complex.ofReal) hg_lt
  refine ⟨C, hC, fun k hk ↦ ?_⟩
  have hsub : (r⁻¹ • A) ^ k - P = Q ^ k := by
    rw [pow_smul_eq_add_pow_sub_vecMulVec hr.ne' hAv hAw hwv hk, add_sub_cancel_left]
  have hop : ‖(r⁻¹ • A) ^ k - P‖ ≤ C * ρ ^ k := by
    rw [hsub, linfty_opNorm_real_eq_map_ofReal, ← map_ofReal_pow_eq]
    exact hbound k
  refine ⟨hop, fun i j ↦ ?_⟩
  calc |((r⁻¹ • A) ^ k) i j - P i j|
      = ‖((r⁻¹ • A) ^ k - P) i j‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖(r⁻¹ • A) ^ k - P‖ := Matrix.norm_apply_le_linfty_opNorm _ i j
    _ ≤ C * ρ ^ k := hop

/-- **Specific-eigenvector quantitative Perron–Frobenius convergence**: for any primitive real
matrix `A` and any strictly positive right and left `r`-eigenvectors `v, w` (`r > 0`) normalized by
`w ⬝ᵥ v = 1`, there exist `ρ ∈ (0, 1)` and `C > 0` such that
`‖(r⁻¹ • A) ^ k - vecMulVec v w‖ ≤ C * ρ ^ k` (and entrywise) for all `k ≥ 1`, and `(r⁻¹ • A) ^ k`
tends to `vecMulVec v w` as `k → ∞`. -/
theorem IsPrimitive.exists_norm_pow_sub_vecMulVec_le {A : Matrix n n ℝ} (hA : A.IsPrimitive)
    {r : ℝ} (hr : 0 < r) {v w : n → ℝ}
    (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = r • v) (hAw : Aᵀ *ᵥ w = r • w) (hwv : w ⬝ᵥ v = 1) :
    ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0,
      (∀ k ≥ 1, ‖(r⁻¹ • A) ^ k - vecMulVec v w‖ ≤ C * ρ ^ k ∧
        ∀ i j, |((r⁻¹ • A) ^ k) i j - vecMulVec v w i j| ≤ C * ρ ^ k) ∧
      Tendsto (fun k ↦ (r⁻¹ • A) ^ k) atTop (𝓝 (vecMulVec v w)) := by
  set P := vecMulVec v w
  set Q := r⁻¹ • A - P
  have hQ_lt : perronRoot Q < 1 := hA.perronRoot_deflation_lt_one hr hv hAv hAw hwv
  have hQ_nn : 0 ≤ perronRoot Q := perronRoot_nonneg Q
  set ρ : ℝ := (perronRoot Q + 1) / 2 with hρ_def
  have hρ_mem : ρ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hg_lt : gelfandRadius (Q.map Complex.ofReal) < ρ := by
    rw [← perronRoot_eq_gelfandRadius Q]; linarith
  obtain ⟨C, hC, hbound⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt (Q.map Complex.ofReal) hg_lt
  have hexp : ∀ k ≥ 1, ‖(r⁻¹ • A) ^ k - P‖ ≤ C * ρ ^ k ∧
      ∀ i j, |((r⁻¹ • A) ^ k) i j - P i j| ≤ C * ρ ^ k := by
    intro k hk
    have hsub : (r⁻¹ • A) ^ k - P = Q ^ k := by
      rw [pow_smul_eq_add_pow_sub_vecMulVec hr.ne' hAv hAw hwv hk, add_sub_cancel_left]
    have hop : ‖(r⁻¹ • A) ^ k - P‖ ≤ C * ρ ^ k := by
      rw [hsub, linfty_opNorm_real_eq_map_ofReal, ← map_ofReal_pow_eq]
      exact hbound k
    exact ⟨hop, fun i j ↦ (Real.norm_eq_abs _).symm.trans_le
      ((Matrix.norm_apply_le_linfty_opNorm _ i j).trans hop)⟩
  refine ⟨ρ, hρ_mem, C, hC, hexp, ?_⟩
  have hlim0 : Tendsto (fun k : ℕ ↦ C * ρ ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_mem.1.le hρ_mem.2).const_mul C
  have hsub0 : Tendsto (fun k : ℕ ↦ (r⁻¹ • A) ^ k - P) atTop (𝓝 0) :=
    squeeze_zero_norm'
      (by
        filter_upwards [eventually_ge_atTop 1] with k hk
        exact (hexp k hk).1)
      hlim0
  simpa only [sub_add_cancel, zero_add] using hsub0.add (tendsto_const_nhds (x := P))

/-- **Power limit for specific normalized Perron eigenvectors**: for any primitive real matrix `A`
and any positive right and left `r`-eigenvectors `v, w` (`r > 0`) normalized by `w ⬝ᵥ v = 1`,
`(r⁻¹ • A) ^ k` converges to `vecMulVec v w` as `k → ∞`. -/
theorem IsPrimitive.tendsto_pow_smul_vecMulVec {A : Matrix n n ℝ} (hA : A.IsPrimitive)
    {r : ℝ} (hr : 0 < r) {v w : n → ℝ}
    (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = r • v) (hAw : Aᵀ *ᵥ w = r • w) (hwv : w ⬝ᵥ v = 1) :
    Tendsto (fun k ↦ (r⁻¹ • A) ^ k) atTop (𝓝 (vecMulVec v w)) :=
  let ⟨_, _, _, _, _, hlim⟩ := hA.exists_norm_pow_sub_vecMulVec_le hr hv hAv hAw hwv
  hlim

/-- **Quantitative Perron–Frobenius Power Convergence Theorem**: for any primitive real matrix `A`
on a nonempty finite index type, there exist `r = A.perronRoot > 0`, strictly positive right and
left eigenvectors `v, w : n → ℝ` with `w ⬝ᵥ v = 1`, a contraction rate `ρ ∈ (0, 1)`, and a constant
`C > 0` such that for `P = vecMulVec v w`:
* `A *ᵥ v = r • v`, `Aᵀ *ᵥ w = r • w`, `P * P = P`, `A * P = r • P`, `P * A = r • P`, and
  `∀ i j, 0 < P i j`,
* for every `k ≥ 1`, `‖(r⁻¹ • A) ^ k - P‖ ≤ C * ρ ^ k` in the `L^∞` operator norm and entrywise
  `∀ i j, |((r⁻¹ • A) ^ k) i j - P i j| ≤ C * ρ ^ k`,
* `Tendsto (fun k ↦ (r⁻¹ • A) ^ k) atTop (𝓝 P)`. -/
theorem IsPrimitive.exists_perronProjection_exp_bound {A : Matrix n n ℝ} (hA : A.IsPrimitive) :
    ∃ r : ℝ, 0 < r ∧ r = A.perronRoot ∧
      ∃ v w : n → ℝ, (∀ i, 0 < v i) ∧ (∀ i, 0 < w i) ∧ w ⬝ᵥ v = 1 ∧
        ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0,
          let P := vecMulVec v w
          A *ᵥ v = r • v ∧ Aᵀ *ᵥ w = r • w ∧
          P * P = P ∧ A * P = r • P ∧ P * A = r • P ∧ (∀ i j, 0 < P i j) ∧
          (∀ k ≥ 1, ‖(r⁻¹ • A) ^ k - P‖ ≤ C * ρ ^ k ∧
            ∀ i j, |((r⁻¹ • A) ^ k) i j - P i j| ≤ C * ρ ^ k) ∧
          Tendsto (fun k ↦ (r⁻¹ • A) ^ k) atTop (𝓝 P) := by
  obtain ⟨r, hr, hr_eq, v, w, hv, hw, hAv, hAw, hwv⟩ :=
    hA.isIrreducible.exists_normalized_perron_eigenvectors
  obtain ⟨ρ, hρ, C, hC, hexp, hlim⟩ := hA.exists_norm_pow_sub_vecMulVec_le hr hv hAv hAw hwv
  refine ⟨r, hr, hr_eq, v, w, hv, hw, hwv, ρ, hρ, C, hC, hAv, hAw,
    vecMulVec_mul_self_of_dotProduct_eq_one hwv,
    mul_vecMulVec_of_mulVec_eq_smul hAv,
    vecMulVec_mul_of_transpose_mulVec_eq_smul hAw,
    fun i j ↦ ?_, hexp, hlim⟩
  rw [vecMulVec_apply]
  exact mul_pos (hv i) (hw j)

/-- For any primitive real matrix `A`, `((A.perronRoot)⁻¹ • A) ^ k` converges to the canonical
Perron projection `hA.isIrreducible.perronProjection` as `k → ∞`. -/
theorem IsPrimitive.tendsto_pow_perronRoot_inv_smul {A : Matrix n n ℝ} (hA : A.IsPrimitive) :
    Tendsto (fun k ↦ ((A.perronRoot)⁻¹ • A) ^ k) atTop (𝓝 hA.isIrreducible.perronProjection) := by
  obtain ⟨r, hr, hr_eq, v, w, hv, hw, hAv, hAw, hwv⟩ :=
    hA.isIrreducible.exists_normalized_perron_eigenvectors
  have hP : vecMulVec v w = hA.isIrreducible.perronProjection :=
    hA.isIrreducible.vecMulVec_eq_perronProjection hv hw hAv hAw hwv
  rw [← hr_eq, ← hP]
  exact hA.tendsto_pow_smul_vecMulVec hr hv hAv hAw hwv

end Convergence

/-! ### 4. Concrete `Fin 2` witnesses -/

section Witnesses

/-- Positive witness: the `2 × 2` Fibonacci matrix `[[1, 1], [1, 0]]` is primitive, since its square
`[[2, 1], [1, 1]]` has all entries strictly positive. -/
theorem isPrimitive_fin_two_fibonacci :
    (Matrix.of ![![(1 : ℝ), 1], ![1, 0]]).IsPrimitive := by
  set F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![1, 0]]
  refine ⟨fun i j ↦ ?_, 2, by omega, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [F]
  · fin_cases i <;> fin_cases j <;> norm_num [F, sq, Matrix.mul_apply, Fin.sum_univ_two]

/-- Active power-convergence witness: the rescaled powers of the primitive `2 × 2` Fibonacci matrix
`[[1, 1], [1, 0]]` converge exponentially to a strictly positive rank-one idempotent matrix. -/
theorem exists_pow_converges_fin_two_fibonacci :
    let F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![1, 0]]
    ∃ r : ℝ, 0 < r ∧ ∃ P : Matrix (Fin 2) (Fin 2) ℝ,
      P * P = P ∧ (∀ i j, 0 < P i j) ∧
      (∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∀ k ≥ 1, ‖(r⁻¹ • F) ^ k - P‖ ≤ C * ρ ^ k) ∧
      Tendsto (fun k ↦ (r⁻¹ • F) ^ k) atTop (𝓝 P) := by
  intro F
  obtain ⟨r, hr, _, v, w, _, _, _, ρ, hρ, C, hC, _, _, hPP, _, _, hPpos, hexp, hlim⟩ :=
    isPrimitive_fin_two_fibonacci.exists_perronProjection_exp_bound
  exact ⟨r, hr, vecMulVec v w, hPP, hPpos, ⟨ρ, hρ, C, hC, fun k hk ↦ (hexp k hk).1⟩, hlim⟩

/-- The `2 × 2` cyclic permutation matrix `[[0, 1], [1, 0]]` is irreducible. -/
theorem isIrreducible_fin_two_swap :
    (Matrix.of ![![(0 : ℝ), 1], ![1, 0]]).IsIrreducible := by
  set S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
  have hnn : ∀ i j, 0 ≤ S i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [S]
  rw [isIrreducible_iff_forall_hasAccess hnn]
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨2, by omega, by norm_num [S, sq, Matrix.mul_apply, Fin.sum_univ_two]⟩
  · exact ⟨1, le_rfl, by norm_num [S]⟩
  · exact ⟨1, le_rfl, by norm_num [S]⟩
  · exact ⟨2, by omega, by norm_num [S, sq, Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- The `2 × 2` cyclic permutation matrix `[[0, 1], [1, 0]]` has Perron root `1`. -/
theorem perronRoot_fin_two_swap :
    perronRoot (Matrix.of ![![(0 : ℝ), 1], ![1, 0]]) = 1 := by
  set S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
  refine perronRoot_eq_of_isIrreducible_mulVec isIrreducible_fin_two_swap zero_le_one
    (u := fun _ ↦ 1) (fun _ ↦ zero_lt_one) ?_
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

private lemma pow_fin_two_swap_even_odd (k : ℕ) :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
    S ^ (2 * k) = 1 ∧ S ^ (2 * k + 1) = S := by
  intro S
  have hsq : S * S = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
  induction k with
  | zero => exact ⟨pow_zero S, pow_one S⟩
  | succ k ih =>
    have heven : S ^ (2 * (k + 1)) = 1 := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ, ih.2, hsq]
    refine ⟨heven, ?_⟩
    rw [pow_succ, heven, Matrix.one_mul]

/-- Negative sharpness witness: the irreducible `2 × 2` cyclic permutation matrix `[[0, 1], [1, 0]]`
is not primitive. -/
theorem not_isPrimitive_fin_two_swap :
    ¬ (Matrix.of ![![(0 : ℝ), 1], ![1, 0]]).IsPrimitive := by
  set S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
  rintro ⟨_, k, _, hk⟩
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have h01 := hk 0 1
    rw [(pow_fin_two_swap_even_odd m).1] at h01
    simp at h01
  · have h00 := hk 0 0
    rw [(pow_fin_two_swap_even_odd m).2] at h00
    simp at h00

/-- Negative sharpness witness: although `S = [[0, 1], [1, 0]]` is irreducible with Perron root `1`,
its rescaled powers `((S.perronRoot)⁻¹ • S) ^ k = S ^ k` oscillate and do not converge to any
matrix. -/
theorem not_tendsto_pow_fin_two_swap :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
    ¬ ∃ L : Matrix (Fin 2) (Fin 2) ℝ,
      Tendsto (fun k ↦ ((S.perronRoot)⁻¹ • S) ^ k) atTop (𝓝 L) := by
  intro S ⟨L, hL⟩
  have hS : (S.perronRoot)⁻¹ • S = S := by
    rw [perronRoot_fin_two_swap, inv_one, one_smul]
  rw [hS] at hL
  have h00 : Tendsto (fun k ↦ (S ^ k) 0 0) atTop (𝓝 (L 0 0)) :=
    ((continuous_apply_apply 0 0).tendsto L).comp hL
  have heven_atTop : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ Nat.le_mul_of_pos_left m (by omega)) tendsto_id
  have hodd_atTop : Tendsto (fun m : ℕ ↦ 2 * m + 1) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ by dsimp only [id]; omega) tendsto_id
  have heven : Tendsto (fun m : ℕ ↦ (S ^ (2 * m)) 0 0) atTop (𝓝 (L 0 0)) :=
    h00.comp heven_atTop
  have hodd : Tendsto (fun m : ℕ ↦ (S ^ (2 * m + 1)) 0 0) atTop (𝓝 (L 0 0)) :=
    h00.comp hodd_atTop
  have heven' : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 (L 0 0)) := by
    refine heven.congr fun m ↦ ?_
    rw [(pow_fin_two_swap_even_odd m).1]
    simp
  have hodd' : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 (L 0 0)) := by
    refine hodd.congr fun m ↦ ?_
    rw [(pow_fin_two_swap_even_odd m).2]
    simp
  have h1 : (1 : ℝ) = L 0 0 := tendsto_nhds_unique tendsto_const_nhds heven'
  have h0 : (0 : ℝ) = L 0 0 := tendsto_nhds_unique tendsto_const_nhds hodd'
  linarith

/-- Negative sharpness witness: for ANY scalar `r : ℝ`, the powers `(r⁻¹ • S) ^ k` of the cyclic
permutation matrix `S = [[0, 1], [1, 0]]` never converge to any rank-one projection `vecMulVec v w`
with `w ⬝ᵥ v = 1`. -/
theorem not_exists_rank_one_limit_fin_two_swap :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
    ¬ ∃ (r : ℝ) (v w : Fin 2 → ℝ), w ⬝ᵥ v = 1 ∧
      Tendsto (fun k ↦ (r⁻¹ • S) ^ k) atTop (𝓝 (vecMulVec v w)) := by
  intro S ⟨r, v, w, hwv, hlim⟩
  have hodd_atTop : Tendsto (fun m : ℕ ↦ 2 * m + 1) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ by dsimp only [id]; omega) tendsto_id
  have hodd_diag (i : Fin 2) : vecMulVec v w i i = 0 := by
    have h1 : Tendsto (fun k ↦ ((r⁻¹ • S) ^ k) i i) atTop (𝓝 (vecMulVec v w i i)) :=
      ((continuous_apply_apply i i).tendsto _).comp hlim
    have h2 : Tendsto (fun m : ℕ ↦ (0 : ℝ)) atTop (𝓝 (vecMulVec v w i i)) := by
      refine (h1.comp hodd_atTop).congr fun m ↦ ?_
      change ((r⁻¹ • S) ^ (2 * m + 1)) i i = 0
      rw [smul_pow, (pow_fin_two_swap_even_odd m).2]
      fin_cases i <;> simp
    exact (tendsto_nhds_unique tendsto_const_nhds h2).symm
  have hzero : w ⬝ᵥ v = 0 := by
    rw [dotProduct, Fin.sum_univ_two]
    have h00 := hodd_diag 0
    have h11 := hodd_diag 1
    rw [vecMulVec_apply] at h00 h11
    linarith
  linarith

end Witnesses

end Matrix
