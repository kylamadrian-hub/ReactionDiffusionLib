module

public import PaperLib.Analysis.ParabolicEllipticSchauder.ConormalChart
public import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannWeak
public import TauCeti.Analysis.Sobolev.Trace.Extension

import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Reflected PDE Coefficients Across a Flattened Boundary

Given a local conormal $C^{2,\theta}$ boundary-flattening chart $\chi$ around
$z \in \partial\Omega$, this module defines the reflection geometry across $\{y_m = 0\}$ together
with the reflected principal matrix $\hat{A}$, Jacobian density $\hat{J}$, and forcing $\hat{g}$,
and establishes:

* uniform ellipticity, symmetry, entrywise Lipschitz regularity, and $\theta$-Hölder regularity of
  `matrixBilinearForm ∘ χ.reflectedPrincipal`,
* evenness, positivity, and Lipschitz regularity of `χ.reflectedJacobian`,
* $\theta$-Hölder bounds on `χ.reflectedForcing g` and
  `χ.reflectedJacobian * χ.reflectedForcing g` linear in $\|g\|_{C^\theta(\overline{\Omega})}$.

## Main declarations

* `TauCeti.PDE.scrVertRefl`, `TauCeti.PDE.reflectMat`, `TauCeti.PDE.vertFold`,
  `TauCeti.PDE.scrSplitEq`: reflection across $\{y_m = 0\}$ and half-space splitting isometries.
* `TauCeti.PDE.ConormalChart.reflectedPrincipal`, `TauCeti.PDE.ConormalChart.reflectedJacobian`,
  `TauCeti.PDE.ConormalChart.reflectedForcing`: reflected PDE coefficients and forcing.
* `TauCeti.PDE.ConormalChart.uniformlyEllipticOn_reflectedPrincipal`,
  `TauCeti.PDE.ConormalChart.lipschitzOnWith_reflectedPrincipal_entry`,
  `TauCeti.PDE.ConormalChart.holderOnWith_matrixBilinearForm_reflectedPrincipal`,
  `TauCeti.PDE.ConormalChart.lipschitzOnWith_reflectedJacobian`,
  `TauCeti.PDE.ConormalChart.holderOnWith_reflectedForcing`: coefficient regularity.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology TopologicalSpace TauCeti
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal

namespace TauCeti.PDE

/-! ### Vertical Reflection and Half-Space Splitting Isometries -/

section ReflectionGeometry

/-- Reflection across the hyperplane $\{y_m = 0\}$ in $\mathbb{R}^{m+1}$:
$(y', y_m) \mapsto (y', -y_m)$. -/
def scrVertRefl (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toFun y := WithLp.toLp 2 fun i ↦ if i = Fin.last m then -y i else y i
  map_add' x y := by
    ext i
    change (if i = Fin.last m then -(x i + y i) else x i + y i) =
      (if i = Fin.last m then -x i else x i) + (if i = Fin.last m then -y i else y i)
    split_ifs <;> ring
  map_smul' c x := by
    ext i
    change (if i = Fin.last m then -(c * x i) else c * x i) =
      c * (if i = Fin.last m then -x i else x i)
    split_ifs <;> ring
  invFun y := WithLp.toLp 2 fun i ↦ if i = Fin.last m then -y i else y i
  left_inv y := by
    ext i
    change (if i = Fin.last m then -(if i = Fin.last m then -y i else y i)
      else if i = Fin.last m then -y i else y i) = y i
    split_ifs <;> simp
  right_inv y := by
    ext i
    change (if i = Fin.last m then -(if i = Fin.last m then -y i else y i)
      else if i = Fin.last m then -y i else y i) = y i
    split_ifs <;> simp
  norm_map' y := by
    simp only [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖if i = Fin.last m then -y i else y i‖ ^ 2 = ‖y i‖ ^ 2
    split_ifs <;> simp

/-- Coordinate formula for `scrVertRefl`. -/
@[simp] theorem vertReflect_apply {m : ℕ} (y : EuclideanSpace ℝ (Fin (m + 1)))
    (i : Fin (m + 1)) :
    scrVertRefl m y i = if i = Fin.last m then -y i else y i := by
  rfl

/-- `scrVertRefl` negates `verticalCoord`. -/
theorem verticalCoord_vertReflect {m : ℕ} (y : EuclideanSpace ℝ (Fin (m + 1))) :
    verticalCoord (scrVertRefl m y) = -verticalCoord y := by
  rw [verticalCoord_apply_of_pos (Nat.succ_pos m), verticalCoord_apply_of_pos (Nat.succ_pos m)]
  change (scrVertRefl m y) (Fin.last m) = -(y (Fin.last m))
  simp [vertReflect_apply]

/-- `scrVertRefl` fixes tangential coordinates. -/
theorem vertReflect_castSucc {m : ℕ} (y : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin m) :
    scrVertRefl m y i.castSucc = y i.castSucc := by
  simp [vertReflect_apply, Fin.castSucc_ne_last]

/-- `scrVertRefl` is an involution. -/
@[simp] theorem scrVertRefl_scrVertRefl {m : ℕ} (y : EuclideanSpace ℝ (Fin (m + 1))) :
    scrVertRefl m (scrVertRefl m y) = y := by
  ext i
  rw [vertReflect_apply, vertReflect_apply]
  split_ifs <;> simp

/-- `scrVertRefl` is its own inverse. -/
@[simp] theorem vertReflect_symm (m : ℕ) : (scrVertRefl m).symm = scrVertRefl m := by
  ext y i
  change (if i = Fin.last m then -y i else y i) = if i = Fin.last m then -y i else y i
  rfl

/-- `scrVertRefl` fixes points on $\{y_m = 0\}$. -/
theorem vertReflect_eq_self_of_verticalCoord_zero {m : ℕ} {y : EuclideanSpace ℝ (Fin (m + 1))}
    (hy : verticalCoord y = 0) : scrVertRefl m y = y := by
  ext i
  rw [vertReflect_apply]
  split_ifs with hi
  · subst hi
    have hy' : y (Fin.last m) = 0 := by simpa [verticalCoord_def, Fin.last] using hy
    simp [hy']
  · rfl

/-- `scrVertRefl` maps `eLast m` to `-eLast m`. -/
@[simp] theorem vertReflect_eLast (m : ℕ) : scrVertRefl m (eLast m) = -eLast m := by
  ext i
  rw [vertReflect_apply, eLast_def]
  change (if i = Fin.last m then -(EuclideanSpace.single (Fin.last m) (1 : ℝ) i)
      else EuclideanSpace.single (Fin.last m) (1 : ℝ) i) =
    -(EuclideanSpace.single (Fin.last m) (1 : ℝ) i)
  by_cases hi : i = Fin.last m
  · simp [hi]
  · simp [hi, EuclideanSpace.single]

/-- `scrVertRefl` preserves membership in balls centered at `0`. -/
theorem mem_ball_vertReflect {m : ℕ} {y : EuclideanSpace ℝ (Fin (m + 1))} {r : ℝ} :
    scrVertRefl m y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r ↔
      y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r := by
  simp

/-- `scrVertRefl` preserves membership in closed balls centered at `0`. -/
theorem mem_closedBall_vertReflect {m : ℕ}
    {y : EuclideanSpace ℝ (Fin (m + 1))} {r : ℝ} :
    scrVertRefl m y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r ↔
      y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r := by
  simp

/-- `scrVertRefl` is self-adjoint as a continuous linear map. -/
theorem adjoint_vertReflect (m : ℕ) :
    (scrVertRefl m).toContinuousLinearMap.adjoint = (scrVertRefl m).toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪u, scrVertRefl m v⟫_ℝ = ⟪scrVertRefl m u, v⟫_ℝ
  rw [← (scrVertRefl m).inner_map_map u (scrVertRefl m v), scrVertRefl_scrVertRefl]

/-- `scrVertRefl` preserves Lebesgue volume. -/
theorem scr_mp_vertReflect (m : ℕ) :
    MeasurePreserving (scrVertRefl m) volume volume :=
  (scrVertRefl m).toAffineIsometryEquiv.measurePreserving

/-- Diagonal reflection matrix $R = \mathrm{diag}(1, \dots, 1, -1)$ representing `scrVertRefl m`. -/
def reflectMat (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.diagonal fun i ↦ if i = Fin.last m then (-1 : ℝ) else 1

/-- Entry formula for `reflectMat m`. -/
theorem reflectMat_apply {m : ℕ} (i j : Fin (m + 1)) :
    reflectMat m i j =
      Matrix.diagonal (fun k ↦ if k = Fin.last m then (-1 : ℝ) else 1) i j := by
  rfl

/-- `reflectMat m` is symmetric. -/
@[simp] theorem reflectMat_transpose (m : ℕ) : (reflectMat m)ᵀ = reflectMat m := by
  simp [reflectMat]

/-- `reflectMat m` squares to the identity matrix. -/
@[simp] theorem reflectMat_mul_self (m : ℕ) : reflectMat m * reflectMat m = 1 := by
  ext i j
  simp only [reflectMat, Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
  split_ifs <;> ring

/-- Entry formula for conjugation by `reflectMat m`. -/
theorem reflectMat_mul_mul_apply {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (i j : Fin (m + 1)) :
    (reflectMat m * M * reflectMat m) i j =
      (if i = Fin.last m then (-1 : ℝ) else 1) * (if j = Fin.last m then (-1 : ℝ) else 1) *
        M i j := by
  simp only [reflectMat, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

/-- `reflectMat m` acts on Euclidean vectors as `scrVertRefl m`. -/
theorem toEuclideanCLM_reflectMat (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 1))) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (reflectMat m) v = scrVertRefl m v := by
  ext i
  change (Matrix.toEuclideanCLM (𝕜 := ℝ) (reflectMat m) v).ofLp i = scrVertRefl m v i
  rw [Matrix.ofLp_toEuclideanCLM, reflectMat, Matrix.mulVec_diagonal, vertReflect_apply]
  split_ifs <;> simp

/-- `reflectMat m *ᵥ v.ofLp` equals `(scrVertRefl m v).ofLp`. -/
theorem reflectMat_mulVec (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 1))) :
    reflectMat m *ᵥ v.ofLp = (scrVertRefl m v).ofLp := by
  rw [← Matrix.ofLp_toEuclideanCLM, toEuclideanCLM_reflectMat]

/-- Conjugation by `reflectMat m` pulls back `matrixBilinearForm` along `scrVertRefl m`. -/
theorem matrixBilinearForm_conj_reflectMat {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (η ξ : EuclideanSpace ℝ (Fin (m + 1))) :
    matrixBilinearForm (reflectMat m * M * reflectMat m) η ξ =
      matrixBilinearForm M (scrVertRefl m η) (scrVertRefl m ξ) := by
  rw [matrixBilinearForm_apply, matrixBilinearForm_apply, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, reflectMat_transpose, reflectMat_mulVec, reflectMat_mulVec]

/-- Conjugation by `reflectMat m` pulls back `toQuadraticForm'` along `scrVertRefl m`. -/
theorem toQuadraticForm'_conj_reflectMat {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (ξ : EuclideanSpace ℝ (Fin (m + 1))) :
    (reflectMat m * M * reflectMat m).toQuadraticForm' ξ =
      M.toQuadraticForm' (scrVertRefl m ξ) := by
  have hq : ∀ (N : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
      (v : EuclideanSpace ℝ (Fin (m + 1))),
      N.toQuadraticForm' v.ofLp = matrixBilinearForm N v v := fun N v ↦ by
    simp [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply', matrixBilinearForm_apply]
  rw [hq, hq, matrixBilinearForm_conj_reflectMat]

/-- Folding map $y \mapsto (y', |y_m|)$ mapping $\mathbb{R}^{m+1}$ into the closed upper
half-space $\{y_m \ge 0\}$. -/
def vertFold (m : ℕ) (y : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin (m + 1)) :=
  if 0 ≤ verticalCoord y then y else scrVertRefl m y

/-- `vertFold` fixes points in the closed upper half-space. -/
theorem vertFold_of_nonneg {m : ℕ} {y : EuclideanSpace ℝ (Fin (m + 1))}
    (hy : 0 ≤ verticalCoord y) : vertFold m y = y := by
  simp only [vertFold, hy, ↓reduceIte]

/-- `vertFold` reflects points in the open lower half-space. -/
theorem vertFold_of_neg {m : ℕ} {y : EuclideanSpace ℝ (Fin (m + 1))}
    (hy : verticalCoord y < 0) : vertFold m y = scrVertRefl m y := by
  simp only [vertFold, not_le.mpr hy, ↓reduceIte]

/-- `vertFold` is even under `scrVertRefl`. -/
@[simp] theorem vertFold_vertReflect {m : ℕ} (y : EuclideanSpace ℝ (Fin (m + 1))) :
    vertFold m (scrVertRefl m y) = vertFold m y := by
  rcases lt_trichotomy (verticalCoord y) 0 with hneg | hzero | hpos
  · rw [vertFold_of_neg hneg, vertFold_of_nonneg (by rw [verticalCoord_vertReflect]; linarith)]
  · rw [vertReflect_eq_self_of_verticalCoord_zero hzero]
  · rw [vertFold_of_nonneg hpos.le, vertFold_of_neg (by rw [verticalCoord_vertReflect]; linarith),
      scrVertRefl_scrVertRefl]

/-- `vertFold` always lands in the closed upper half-space $\{y_m \ge 0\}$. -/
theorem verticalCoord_vertFold_nonneg {m : ℕ} (y : EuclideanSpace ℝ (Fin (m + 1))) :
    0 ≤ verticalCoord (vertFold m y) := by
  by_cases hy : 0 ≤ verticalCoord y
  · rw [vertFold_of_nonneg hy]; exact hy
  · rw [vertFold_of_neg (not_le.mp hy), verticalCoord_vertReflect]
    linarith [not_le.mp hy]

/-- `vertFold` preserves the Euclidean norm. -/
@[simp] theorem norm_vertFold {m : ℕ} (y : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖vertFold m y‖ = ‖y‖ := by
  by_cases hy : 0 ≤ verticalCoord y
  · rw [vertFold_of_nonneg hy]
  · rw [vertFold_of_neg (not_le.mp hy), (scrVertRefl m).norm_map]

/-- `vertFold` is globally `1`-Lipschitz. -/
theorem lipschitzWith_vertFold (m : ℕ) : LipschitzWith 1 (vertFold m) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  suffices hsq : ‖vertFold m x - vertFold m y‖ ^ 2 ≤ ‖x - y‖ ^ 2 by
    nlinarith [norm_nonneg (vertFold m x - vertFold m y), norm_nonneg (x - y)]
  simp only [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcoord : ∀ z : EuclideanSpace ℝ (Fin (m + 1)),
      vertFold m z i = if i = Fin.last m then |z i| else z i := fun z ↦ by
    by_cases hz : 0 ≤ verticalCoord z
    · rw [vertFold_of_nonneg hz]
      split_ifs with hi
      · subst hi
        have hz' : 0 ≤ z (Fin.last m) := by simpa [verticalCoord_def, Fin.last] using hz
        exact (abs_of_nonneg hz').symm
      · rfl
    · rw [vertFold_of_neg (not_le.mp hz), vertReflect_apply]
      split_ifs with hi
      · subst hi
        have hz' : z (Fin.last m) < 0 := by simpa [verticalCoord_def, Fin.last] using not_le.mp hz
        exact (abs_of_neg hz').symm
      · rfl
  change ‖vertFold m x i - vertFold m y i‖ ^ 2 ≤ ‖x i - y i‖ ^ 2
  rw [hcoord x, hcoord y]
  split_ifs
  · rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact sq_le_sq.mpr (by simpa [abs_abs] using abs_abs_sub_abs_le_abs_sub (x i) (y i))
  · exact le_rfl

/-- Linear isometry equivalence between `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))` and
`ℝ^{m+1}` placing the scalar first factor into the vertical coordinate `Fin.last m`. -/
def scrSplitEq (m : ℕ) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (m + 1)) where
  toFun p := tangentialEmbedCLM m p.snd + p.fst • eLast m
  map_add' p q := by
    simp only [WithLp.add_fst, WithLp.add_snd, map_add, add_smul]
    abel
  map_smul' c p := by
    simp only [WithLp.smul_fst, WithLp.smul_snd, map_smul, smul_add, smul_smul, smul_eq_mul,
      RingHom.id_apply]
  invFun y := WithLp.toLp 2 (verticalCoord y, tangentialCLM m y)
  left_inv p := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · change verticalCoord (tangentialEmbedCLM m p.snd + p.fst • eLast m) = p.fst
      rw [verticalCoord_add, verticalCoord_tangentialEmbedCLM, zero_add, ← verticalCLM_apply,
        map_smul, verticalCLM_apply, verticalCoord_eLast, smul_eq_mul, mul_one]
    · change tangentialCLM m (tangentialEmbedCLM m p.snd + p.fst • eLast m) = p.snd
      rw [map_add, tangentialCLM_tangentialEmbedCLM, map_smul, tangentialCLM_eLast, smul_zero,
        add_zero]
  right_inv y := by
    change tangentialEmbedCLM m (tangentialCLM m y) + verticalCoord y • eLast m = y
    rw [tangentialCLM_apply, ← euclideanSplitJoin_eq_add_smul m,
      euclideanSplitJoin_tangentialCoord_verticalCoord]
  norm_map' p := by
    change ‖tangentialEmbedCLM m p.snd + p.fst • eLast m‖ = ‖p‖
    suffices hsq : ‖tangentialEmbedCLM m p.snd + p.fst • eLast m‖ ^ 2 = ‖p‖ ^ 2 by
      nlinarith [norm_nonneg (tangentialEmbedCLM m p.snd + p.fst • eLast m), norm_nonneg p]
    rw [← euclideanSplitJoin_eq_add_smul m, norm_sq_euclideanSplitJoin (Nat.succ_pos m),
      WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, add_comm]

/-- Evaluation formula for `scrSplitEq`. -/
theorem scrSplitEq_apply {m : ℕ} (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) :
    scrSplitEq m p = tangentialEmbedCLM m p.snd + p.fst • eLast m := by
  rfl

/-- Inverse evaluation formula for `scrSplitEq`. -/
theorem scrSplitEq_symm_apply {m : ℕ} (y : EuclideanSpace ℝ (Fin (m + 1))) :
    (scrSplitEq m).symm y = WithLp.toLp 2 (verticalCoord y, tangentialCLM m y) := by
  rfl

/-- `scrSplitEq` puts `p.fst` in `verticalCoord`. -/
theorem verticalCoord_splitEquiv {m : ℕ}
    (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) :
    verticalCoord (scrSplitEq m p) = p.fst := by
  rw [scrSplitEq_apply, verticalCoord_add, verticalCoord_tangentialEmbedCLM, zero_add,
    ← verticalCLM_apply, map_smul, verticalCLM_apply, verticalCoord_eLast, smul_eq_mul, mul_one]

/-- `scrSplitEq` intertwines `normalReflection _ 0` with `scrVertRefl m`. -/
theorem splitEquiv_normalReflection {m : ℕ}
    (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) :
    scrSplitEq m (normalReflection (EuclideanSpace ℝ (Fin m)) 0 p) =
      scrVertRefl m (scrSplitEq m p) := by
  ext i
  have hnr : normalReflection (EuclideanSpace ℝ (Fin m)) 0 p = WithLp.toLp 2 (-p.fst, p.snd) := by
    simp [normalReflection_apply]
  rw [hnr, scrSplitEq_apply, vertReflect_apply, scrSplitEq_apply]
  change (tangentialEmbedCLM m p.snd + (-p.fst) • eLast m) i =
    if i = Fin.last m then -(tangentialEmbedCLM m p.snd + p.fst • eLast m) i
    else (tangentialEmbedCLM m p.snd + p.fst • eLast m) i
  have hte : ∀ k, (tangentialEmbedCLM m p.snd) k =
      if k = Fin.last m then 0 else (tangentialEmbedCLM m p.snd) k := fun k ↦ by
    split_ifs with hk
    · subst hk
      have hv := verticalCoord_tangentialEmbedCLM (m := m) p.snd
      rw [verticalCoord_apply_of_pos (Nat.succ_pos m)] at hv
      exact hv
    · rfl
  have hel : ∀ k, (eLast m) k = if k = Fin.last m then 1 else 0 := fun k ↦ by
    rw [eLast_def]
    simp [EuclideanSpace.single]
  change tangentialEmbedCLM m p.snd i + (-p.fst) * eLast m i =
    if i = Fin.last m then -(tangentialEmbedCLM m p.snd i + p.fst * eLast m i)
    else tangentialEmbedCLM m p.snd i + p.fst * eLast m i
  rw [hte i, hel i]
  split_ifs <;> ring

/-- `scrSplitEq` intertwines `normalLinearReflection` with `scrVertRefl m`. -/
theorem splitEquiv_normalLinearReflection {m : ℕ}
    (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) :
    scrSplitEq m (normalLinearReflection (EuclideanSpace ℝ (Fin m)) p) =
      scrVertRefl m (scrSplitEq m p) := by
  have h1 : normalLinearReflection (EuclideanSpace ℝ (Fin m)) p =
      normalReflection (EuclideanSpace ℝ (Fin m)) 0 p := by
    simp [normalLinearReflection_apply, normalReflection_apply]
  rw [h1, splitEquiv_normalReflection]

/-- Preimage of the open upper half-space under `scrSplitEq m` is `normalHalfSpace 0`. -/
theorem preimage_splitEquiv_upperHalf (m : ℕ) :
    (normalHalfSpace (E := EuclideanSpace ℝ (Fin m)) 0 :
      Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) =
      (scrSplitEq m).toAffineIsometryEquiv ⁻¹'
        {y : EuclideanSpace ℝ (Fin (m + 1)) | 0 < verticalCoord y} := by
  ext p
  rw [SetLike.mem_coe, mem_normalHalfSpace, mem_preimage, mem_ofPred_eq]
  change (0 : ℝ) < p.fst ↔ 0 < verticalCoord (scrSplitEq m p)
  rw [verticalCoord_splitEquiv]

/-- The hyperplane $\{y_m = 0\}$ has Lebesgue measure zero in $\mathbb{R}^{m+1}$. -/
theorem volume_verticalCoord_eq_zero (m : ℕ) :
    volume {y : EuclideanSpace ℝ (Fin (m + 1)) | verticalCoord y = 0} = 0 := by
  have hsub : {y : EuclideanSpace ℝ (Fin (m + 1)) | verticalCoord y = 0} =
      (LinearMap.ker (verticalCLM m).toLinearMap : Set (EuclideanSpace ℝ (Fin (m + 1)))) := by
    ext y
    simp [LinearMap.mem_ker, verticalCLM_apply]
  rw [hsub]
  refine Measure.addHaar_submodule volume _ ?_
  intro htop
  have hmem : eLast m ∈ LinearMap.ker (verticalCLM m).toLinearMap := by
    rw [htop]; trivial
  rw [LinearMap.mem_ker] at hmem
  change verticalCLM m (eLast m) = 0 at hmem
  rw [verticalCLM_apply, verticalCoord_eLast] at hmem
  exact one_ne_zero hmem

end ReflectionGeometry

/-! ### Reflected Principal Matrix, Jacobian Density, and Forcing -/

section ReflectedCoefficients

variable {m : ℕ} {θ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
  {z : EuclideanSpace ℝ (Fin (m + 1))} (χ : ConormalChart m θ Ω z)

/-- Even/odd reflected principal coefficient matrix on the flattened ball:
$\hat{A}(y) = A(y)$ for $y_m \ge 0$ and $\hat{A}(y) = R A(Ry) R$ for $y_m < 0$, where
$A = \mathrm{pullbackPrincipal}\,\chi.\mathrm{map}\,1$ and $R = \mathrm{reflectMat}\,m$. -/
def ConormalChart.reflectedPrincipal (y : EuclideanSpace ℝ (Fin (m + 1))) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  if 0 ≤ verticalCoord y then
    pullbackPrincipal χ.map (fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) y
  else
    reflectMat m *
      pullbackPrincipal χ.map (fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ))
        (scrVertRefl m y) * reflectMat m

/-- Evenly reflected Jacobian density $\hat{J}(y) = |\det D\Phi(\mathrm{vertFold}\,y)|$. -/
def ConormalChart.reflectedJacobian (y : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  |(fderiv ℝ χ.map (vertFold m y)).det|

/-- Evenly reflected forcing function $\hat{g}(y) = g(\Phi(\mathrm{vertFold}\,y))$. -/
def ConormalChart.reflectedForcing (g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (y : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  g (χ.map (vertFold m y))

/-- On $\{y_m \ge 0\}$, `reflectedPrincipal` agrees with `pullbackPrincipal`. -/
theorem ConormalChart.reflectedPrincipal_of_nonneg {y : EuclideanSpace ℝ (Fin (m + 1))}
    (hy : 0 ≤ verticalCoord y) :
    χ.reflectedPrincipal y =
      pullbackPrincipal χ.map (fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) y := by
  simp only [ConormalChart.reflectedPrincipal, hy, ↓reduceIte]

/-- On $\{y_m < 0\}$, `reflectedPrincipal` equals $R A(Ry) R$. -/
theorem ConormalChart.reflectedPrincipal_of_neg {y : EuclideanSpace ℝ (Fin (m + 1))}
    (hy : verticalCoord y < 0) :
    χ.reflectedPrincipal y =
      reflectMat m *
        pullbackPrincipal χ.map (fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ))
          (scrVertRefl m y) * reflectMat m := by
  simp only [ConormalChart.reflectedPrincipal, not_le.mpr hy, ↓reduceIte]

/-- Evaluation formula for `reflectedJacobian`. -/
theorem ConormalChart.reflectedJacobian_apply (y : EuclideanSpace ℝ (Fin (m + 1))) :
    χ.reflectedJacobian y = |(fderiv ℝ χ.map (vertFold m y)).det| := by
  simp only [ConormalChart.reflectedJacobian]

/-- `reflectedJacobian` is invariant under vertical reflection. -/
@[simp] theorem ConormalChart.reflectedJacobian_vertReflect (y : EuclideanSpace ℝ (Fin (m + 1))) :
    χ.reflectedJacobian (scrVertRefl m y) = χ.reflectedJacobian y := by
  simp only [ConormalChart.reflectedJacobian, vertFold_vertReflect]

/-- Evaluation formula for `reflectedForcing`. -/
theorem ConormalChart.reflectedForcing_apply (g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (y : EuclideanSpace ℝ (Fin (m + 1))) :
    χ.reflectedForcing g y = g (χ.map (vertFold m y)) := by
  simp only [ConormalChart.reflectedForcing]

/-- `reflectedForcing` is invariant under vertical reflection. -/
@[simp] theorem ConormalChart.reflectedForcing_vertReflect
    (g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (y : EuclideanSpace ℝ (Fin (m + 1))) :
    χ.reflectedForcing g (scrVertRefl m y) = χ.reflectedForcing g y := by
  simp only [ConormalChart.reflectedForcing, vertFold_vertReflect]

/-- `reflectedPrincipal` is symmetric everywhere. -/
theorem ConormalChart.reflectedPrincipal_isSymm (y : EuclideanSpace ℝ (Fin (m + 1))) :
    (χ.reflectedPrincipal y).IsSymm := by
  by_cases hy : 0 ≤ verticalCoord y
  · rw [χ.reflectedPrincipal_of_nonneg hy]
    exact χ.pullbackPrincipal_isSymm y
  · rw [χ.reflectedPrincipal_of_neg (not_le.mp hy), Matrix.IsSymm]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, reflectMat_transpose,
      (χ.pullbackPrincipal_isSymm (scrVertRefl m y)).eq, Matrix.mul_assoc]

/-- Parity of `reflectedPrincipal` entries under `scrVertRefl m` on $\overline{B(0, r)}$. -/
theorem ConormalChart.reflectedPrincipal_entry_vertReflect {y : EuclideanSpace ℝ (Fin (m + 1))}
    (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius)
    (i j : Fin (m + 1)) :
    χ.reflectedPrincipal (scrVertRefl m y) i j =
      (if i = Fin.last m then (-1 : ℝ) else 1) * (if j = Fin.last m then (-1 : ℝ) else 1) *
        χ.reflectedPrincipal y i j := by
  rcases lt_trichotomy (verticalCoord y) 0 with hneg | hzero | hpos
  · have hpos' : 0 ≤ verticalCoord (scrVertRefl m y) := by
      rw [verticalCoord_vertReflect]; linarith
    rw [χ.reflectedPrincipal_of_nonneg hpos', χ.reflectedPrincipal_of_neg hneg,
      reflectMat_mul_mul_apply]
    split_ifs <;> ring
  · rw [vertReflect_eq_self_of_verticalCoord_zero hzero,
      χ.reflectedPrincipal_of_nonneg hzero.symm.le]
    by_cases hi : i = Fin.last m <;> by_cases hj : j = Fin.last m
    · simp [hi, hj]
    · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
      subst hi
      have h0 := χ.pullbackPrincipal_conormal_zero hy hzero j'
      have hsym : pullbackPrincipal χ.map (fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ))
          y (Fin.last m) j'.castSucc =
          pullbackPrincipal χ.map (fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ))
          y j'.castSucc (Fin.last m) := by
        have hs := congrFun (congrFun (χ.pullbackPrincipal_isSymm y).eq j'.castSucc) (Fin.last m)
        simpa [Matrix.transpose_apply] using hs
      simp [hsym, h0]
    · obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi
      subst hj
      have h0 := χ.pullbackPrincipal_conormal_zero hy hzero i'
      simp [h0]
    · simp [hi, hj]
  · have hneg' : verticalCoord (scrVertRefl m y) < 0 := by
      rw [verticalCoord_vertReflect]; linarith
    rw [χ.reflectedPrincipal_of_neg hneg', scrVertRefl_scrVertRefl,
      χ.reflectedPrincipal_of_nonneg hpos.le, reflectMat_mul_mul_apply]

/-- Uniform ellipticity of `χ.reflectedPrincipal` on $\overline{B(0, r)}$. -/
theorem ConormalChart.uniformlyEllipticOn_reflectedPrincipal :
    ∃ lam_A Lam_A : ℝ,
      UniformlyEllipticOn (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius)
        χ.reflectedPrincipal lam_A Lam_A := by
  obtain ⟨lam_A, Lam_A, hEll⟩ := χ.uniformlyEllipticOn_pullbackPrincipal
  obtain ⟨hlam, hlamLam, hpt⟩ := uniformlyEllipticOn_iff.mp hEll
  refine ⟨lam_A, Lam_A, uniformlyEllipticOn_iff.mpr ⟨hlam, hlamLam, fun y hy ↦ ?_⟩⟩
  by_cases hyv : 0 ≤ verticalCoord y
  · rw [χ.reflectedPrincipal_of_nonneg hyv]
    exact hpt hy
  · rw [χ.reflectedPrincipal_of_neg (not_le.mp hyv)]
    have hy' : scrVertRefl m y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius :=
      mem_closedBall_vertReflect.mpr hy
    refine ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩
    · rw [toQuadraticForm'_conj_reflectMat]
      simpa [(scrVertRefl m).norm_map] using (hpt hy').1 (scrVertRefl m ξ)
    · rw [← matrixBilinearForm_apply, matrixBilinearForm_conj_reflectMat,
        matrixBilinearForm_apply]
      simpa [(scrVertRefl m).norm_map] using
        (hpt hy').2 (scrVertRefl m η) (scrVertRefl m ξ)

/-- Helper: an odd reflection across $\{y_m = 0\}$ of a Lipschitz function on $\overline{B(0, r)}$
that vanishes on $\{y_m = 0\}$ remains Lipschitz with the same constant. -/
private lemma lipschitzOnWith_oddReflect_of_zero {r : ℝ} {L : ℝ≥0}
    {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hL : LipschitzOnWith L h (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r))
    (h0 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      verticalCoord y = 0 → h y = 0) :
    LipschitzOnWith L
      (fun y ↦ if 0 ≤ verticalCoord y then h y else -h (scrVertRefl m y))
      (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r) := by
  set K := closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hcross : ∀ a ∈ K, ∀ b ∈ K, 0 ≤ verticalCoord a → verticalCoord b < 0 →
      dist (h a) (-h (scrVertRefl m b)) ≤ L * dist a b := by
    intro a ha b hb ha0 hb0
    have hden : 0 < verticalCoord a - verticalCoord b := by linarith
    set t : ℝ := verticalCoord a / (verticalCoord a - verticalCoord b)
    have ht0 : 0 ≤ t := div_nonneg ha0 hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
    set y₀ : EuclideanSpace ℝ (Fin (m + 1)) := (1 - t) • a + t • b
    have hy₀K : y₀ ∈ K := convex_closedBall 0 r ha hb (by linarith) ht0 (by ring)
    have hy₀_vert : verticalCoord y₀ = 0 := by
      rw [← verticalCLM_apply, map_add, map_smul, map_smul, verticalCLM_apply, verticalCLM_apply,
        smul_eq_mul, smul_eq_mul]
      dsimp only [t]
      field_simp [hden.ne']
      ring
    have hhy₀ : h y₀ = 0 := h0 y₀ hy₀K hy₀_vert
    have hρy₀ : scrVertRefl m y₀ = y₀ := vertReflect_eq_self_of_verticalCoord_zero hy₀_vert
    have hρbK : scrVertRefl m b ∈ K := mem_closedBall_vertReflect.mpr hb
    have h1 : |h a| ≤ L * ‖a - y₀‖ := by
      have hd := hL.dist_le_mul a ha y₀ hy₀K
      simpa [Real.dist_eq, dist_eq_norm, hhy₀] using hd
    have h2 : |h (scrVertRefl m b)| ≤ L * ‖b - y₀‖ := by
      have hd := hL.dist_le_mul (scrVertRefl m b) hρbK y₀ hy₀K
      rw [hhy₀, Real.dist_eq, sub_zero, dist_eq_norm, ← hρy₀, ← map_sub,
        (scrVertRefl m).norm_map] at hd
      exact hd
    have hnorm1 : ‖a - y₀‖ = t * ‖a - b‖ := by
      have hsub : a - y₀ = t • (a - b) := by
        dsimp only [y₀]; module
      rw [hsub, norm_smul, Real.norm_of_nonneg ht0]
    have hnorm2 : ‖b - y₀‖ = (1 - t) * ‖a - b‖ := by
      have hsub : b - y₀ = (1 - t) • (b - a) := by
        dsimp only [y₀]; module
      rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith), norm_sub_rev]
    rw [Real.dist_eq, sub_neg_eq_add, dist_eq_norm]
    calc |h a + h (scrVertRefl m b)|
        ≤ |h a| + |h (scrVertRefl m b)| := abs_add_le _ _
      _ ≤ L * ‖a - y₀‖ + L * ‖b - y₀‖ := add_le_add h1 h2
      _ = L * (t * ‖a - b‖) + L * ((1 - t) * ‖a - b‖) := by rw [hnorm1, hnorm2]
      _ = L * ‖a - b‖ := by ring
  by_cases hxv : 0 ≤ verticalCoord x <;> by_cases hyv : 0 ≤ verticalCoord y
  · simp only [hxv, hyv, ↓reduceIte]
    exact hL.dist_le_mul x hx y hy
  · simp only [hxv, hyv, ↓reduceIte]
    exact hcross x hx y hy hxv (not_le.mp hyv)
  · simp only [hxv, hyv, ↓reduceIte]
    rw [dist_comm, dist_comm x y]
    exact hcross y hy x hx hyv (not_le.mp hxv)
  · simp only [hxv, hyv, ↓reduceIte]
    have hx' : scrVertRefl m x ∈ K := mem_closedBall_vertReflect.mpr hx
    have hy' : scrVertRefl m y ∈ K := mem_closedBall_vertReflect.mpr hy
    have hd := hL.dist_le_mul (scrVertRefl m x) hx' (scrVertRefl m y) hy'
    rw [Real.dist_eq, sub_neg_eq_add,
      show -h (scrVertRefl m x) + h (scrVertRefl m y) =
        -(h (scrVertRefl m x) - h (scrVertRefl m y)) by ring, abs_neg]
    simpa [dist_eq_norm, Real.dist_eq, ← map_sub, (scrVertRefl m).norm_map] using hd

/-- Entrywise Lipschitz continuity of `χ.reflectedPrincipal` on $\overline{B(0, r)}$
(for $0 \le \theta \le 1$). -/
theorem ConormalChart.lipschitzOnWith_reflectedPrincipal_entry
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (i j : Fin (m + 1)) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun y ↦ χ.reflectedPrincipal y i j)
      (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius) := by
  obtain ⟨R, hR, hcd⟩ := χ.contDiffOn_and_holder_fderiv_pullbackPrincipal hθ0 hθ1
  let h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦
    pullbackPrincipal χ.map (fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) y i j
  obtain ⟨L, hL⟩ :=
    exists_lipschitzOnWith_of_contDiffOn_convex_isCompact (hcd i j).1 isOpen_ball
      (isCompact_closedBall 0 χ.radius) (convex_closedBall 0 χ.radius) (closedBall_subset_ball hR)
  refine ⟨L, ?_⟩
  by_cases hsgn :
      (if i = Fin.last m then (-1 : ℝ) else 1) * (if j = Fin.last m then (-1 : ℝ) else 1) = 1
  · have heq : (fun y ↦ χ.reflectedPrincipal y i j) = h ∘ vertFold m := by
      funext y
      by_cases hy : 0 ≤ verticalCoord y
      · rw [χ.reflectedPrincipal_of_nonneg hy, Function.comp_apply, vertFold_of_nonneg hy]
      · rw [χ.reflectedPrincipal_of_neg (not_le.mp hy), reflectMat_mul_mul_apply, hsgn, one_mul,
          Function.comp_apply, vertFold_of_neg (not_le.mp hy)]
    rw [heq]
    have hmaps : MapsTo (vertFold m)
        (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius)
        (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius) := fun y hy ↦ by
      simpa [mem_closedBall_zero_iff] using hy
    simpa [mul_one] using hL.comp ((lipschitzWith_vertFold m).lipschitzOnWith) hmaps
  · have hsgn_neg :
        (if i = Fin.last m then (-1 : ℝ) else 1) *
          (if j = Fin.last m then (-1 : ℝ) else 1) = -1 := by
      by_cases hi : i = Fin.last m <;> by_cases hj : j = Fin.last m <;> simp [hi, hj] at hsgn ⊢
    have h0 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius,
        verticalCoord y = 0 → h y = 0 := by
      intro y hy hyv
      by_cases hi : i = Fin.last m <;> by_cases hj : j = Fin.last m
      · simp [hi, hj] at hsgn
      · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
        subst hi
        have hsym : h y = pullbackPrincipal χ.map
            (fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ))
            y j'.castSucc (Fin.last m) := by
          have hs := congrFun (congrFun (χ.pullbackPrincipal_isSymm y).eq j'.castSucc) (Fin.last m)
          simpa [h, Matrix.transpose_apply] using hs
        rw [hsym]
        exact (χ.pullbackPrincipal_conormal_zero hy hyv j').1
      · obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi
        subst hj
        exact (χ.pullbackPrincipal_conormal_zero hy hyv i').1
      · simp [hi, hj] at hsgn
    have heq : (fun y ↦ χ.reflectedPrincipal y i j) =
        fun y ↦ if 0 ≤ verticalCoord y then h y else -h (scrVertRefl m y) := by
      funext y
      by_cases hy : 0 ≤ verticalCoord y
      · rw [χ.reflectedPrincipal_of_nonneg hy]
        simp only [hy, ↓reduceIte, h]
      · rw [χ.reflectedPrincipal_of_neg (not_le.mp hy), reflectMat_mul_mul_apply, hsgn_neg]
        simp only [hy, ↓reduceIte, neg_mul, one_mul, h]
    rw [heq]
    exact lipschitzOnWith_oddReflect_of_zero hL h0

/-- $\theta$-Hölder continuity of `fun y ↦ matrixBilinearForm (χ.reflectedPrincipal y)` on
$\overline{B(0, r)}$ (for $0 \le \theta \le 1$). -/
theorem ConormalChart.holderOnWith_matrixBilinearForm_reflectedPrincipal
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∃ K_A : ℝ≥0, HolderOnWith K_A θ.toNNReal
      (fun y ↦ matrixBilinearForm (χ.reflectedPrincipal y))
      (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius) := by
  have hent := fun i j ↦ χ.lipschitzOnWith_reflectedPrincipal_entry hθ0 hθ1 i j
  choose L hL using hent
  set Lsum : ℝ≥0 := ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), L i j
  have hlip : LipschitzOnWith Lsum
      (fun y ↦ matrixBilinearForm (χ.reflectedPrincipal y))
      (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : matrixBilinearForm (χ.reflectedPrincipal x) -
        matrixBilinearForm (χ.reflectedPrincipal y) =
        matrixBilinearForm (χ.reflectedPrincipal x - χ.reflectedPrincipal y) := by
      ext η ξ
      simp [matrixBilinearForm_apply]
    rw [hsub]
    calc ‖matrixBilinearForm (χ.reflectedPrincipal x - χ.reflectedPrincipal y)‖
        ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            |(χ.reflectedPrincipal x - χ.reflectedPrincipal y) i j| :=
          norm_matrixBilinearForm_le_sum_abs _
      _ ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (L i j : ℝ) * ‖x - y‖ := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          simpa [Matrix.sub_apply, Real.dist_eq, dist_eq_norm] using (hL i j).dist_le_mul x hx y hy
      _ = (Lsum : ℝ) * ‖x - y‖ := by
          simp only [Lsum, NNReal.coe_sum, Finset.sum_mul]
  exact holderOnWith_of_lipschitzOnWith hlip isBounded_closedBall
    (by exact_mod_cast Real.toNNReal_le_one.mpr hθ1)

/-- Continuity of `χ.reflectedPrincipal` on $\overline{B(0, r)}$ (for $0 \le \theta \le 1$). -/
theorem ConormalChart.continuousOn_reflectedPrincipal (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ContinuousOn χ.reflectedPrincipal
      (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius) := by
  change ContinuousOn (fun y (i j : Fin (m + 1)) ↦ χ.reflectedPrincipal y i j) _
  rw [continuousOn_pi]
  intro i
  rw [continuousOn_pi]
  intro j
  obtain ⟨L, hL⟩ := χ.lipschitzOnWith_reflectedPrincipal_entry hθ0 hθ1 i j
  exact hL.continuousOn

/-- Positivity, upper bound, evenness, and Lipschitz regularity of `χ.reflectedJacobian` on
$\overline{B(0, r)}$ (for $0 \le \theta \le 1$). -/
theorem ConormalChart.lipschitzOnWith_reflectedJacobian (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (∀ y, χ.reflectedJacobian (scrVertRefl m y) = χ.reflectedJacobian y) ∧
    (∃ c₀ M_J : ℝ, 0 < c₀ ∧ 0 ≤ M_J ∧
      ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius,
        c₀ ≤ χ.reflectedJacobian y ∧ χ.reflectedJacobian y ≤ M_J) ∧
    (∃ L_J : ℝ≥0, LipschitzOnWith L_J χ.reflectedJacobian
      (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius)) := by
  have heven : ∀ y,
      χ.reflectedJacobian (scrVertRefl m y) = χ.reflectedJacobian y := fun y ↦ by
    simp [ConormalChart.reflectedJacobian]
  obtain ⟨c₀, hc₀, hdet⟩ := χ.det_lower
  obtain ⟨R, hR, hcd, -, -⟩ := χ.contDiffOn_and_holder_fderiv_abs_det hθ0 hθ1
  obtain ⟨L_J, hLJ⟩ := exists_lipschitzOnWith_of_contDiffOn_convex_isCompact hcd isOpen_ball
    (isCompact_closedBall 0 χ.radius) (convex_closedBall 0 χ.radius) (closedBall_subset_ball hR)
  obtain ⟨M_J, hMJ⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius
    ).exists_bound_of_continuousOn (hcd.continuousOn.mono (closedBall_subset_ball hR))
  have hmaps : MapsTo (vertFold m)
      (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius)
      (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius) := fun y hy ↦ by
    simpa [mem_closedBall_zero_iff] using hy
  refine ⟨heven, ⟨c₀, max 0 M_J, hc₀, le_max_left _ _, fun y hy ↦ ?_⟩, L_J, ?_⟩
  · have hyf := hmaps hy
    refine ⟨hdet (vertFold m y) hyf, ?_⟩
    have h1 := hMJ (vertFold m y) hyf
    rw [Real.norm_eq_abs, abs_abs] at h1
    exact h1.trans (le_max_right _ _)
  · change LipschitzOnWith L_J ((fun y ↦ |(fderiv ℝ χ.map y).det|) ∘ vertFold m) _
    simpa [mul_one] using hLJ.comp ((lipschitzWith_vertFold m).lipschitzOnWith) hmaps

/-- `χ.map ∘ vertFold m` maps $\overline{B(0, r)}$ into `closure Ω`. -/
theorem ConormalChart.map_vertFold_mem_closure {y : EuclideanSpace ℝ (Fin (m + 1))}
    (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius) :
    χ.map (vertFold m y) ∈ closure Ω := by
  have hyf : vertFold m y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius := by
    simpa [mem_closedBall_zero_iff] using hy
  rcases eq_or_lt_of_le (verticalCoord_vertFold_nonneg y) with hzero | hpos
  · exact frontier_subset_closure ((χ.mem_frontier_iff _ hyf).mpr hzero.symm)
  · exact subset_closure ((χ.mem_domain_iff _ hyf).mpr hpos)

/-- Quantitative $\theta$-Hölder and supremum bounds for `χ.reflectedForcing g` and
`χ.reflectedJacobian * χ.reflectedForcing g` on $\overline{B(0, r)}$, with a constant
independent of `g`. -/
theorem ConormalChart.holderOnWith_reflectedForcing (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∃ C_g : ℝ, 0 ≤ C_g ∧ ∀ g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
      MemSpatialHolder θ Ω g →
        (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius,
          |χ.reflectedForcing g y| ≤ spatialHolderNorm θ Ω g ∧
            |χ.reflectedJacobian y * χ.reflectedForcing g y| ≤
              C_g * spatialHolderNorm θ Ω g) ∧
        HolderOnWith (C_g * spatialHolderNorm θ Ω g).toNNReal θ.toNNReal
          (fun y ↦ χ.reflectedJacobian y * χ.reflectedForcing g y)
          (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius) := by
  set K := closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius
  obtain ⟨L_map, hL_map⟩ := exists_lipschitzOnWith_of_contDiffOn_convex_isCompact
    (χ.contDiff_map.of_le one_le_two).contDiffOn isOpen_univ (isCompact_closedBall 0 χ.radius)
    (convex_closedBall 0 χ.radius) (subset_univ K)
  have hmaps_fold : MapsTo (vertFold m) K K := fun y hy ↦ by
    simpa [K, mem_closedBall_zero_iff] using hy
  have hL_comp : LipschitzOnWith L_map (χ.map ∘ vertFold m) K := by
    simpa [mul_one] using hL_map.comp (lipschitzWith_vertFold m).lipschitzOnWith hmaps_fold
  obtain ⟨-, ⟨c₀, M_J, hc₀, hMJ_nn, hJ_bd⟩, L_J, hLJ⟩ :=
    χ.lipschitzOnWith_reflectedJacobian hθ0 hθ1
  obtain ⟨C_J, hCJ⟩ := holderOnWith_of_lipschitzOnWith hLJ isBounded_closedBall
    (by exact_mod_cast Real.toNNReal_le_one.mpr hθ1)
  set C_g : ℝ := M_J + (C_J : ℝ) + M_J * (L_map : ℝ) ^ θ
  have hCg_nn : 0 ≤ C_g := by positivity
  refine ⟨C_g, hCg_nn, fun g hg ↦ ?_⟩
  have hg_nn : 0 ≤ spatialHolderNorm θ Ω g := by
    rw [spatialHolderNorm_apply]; exact ENNReal.toReal_nonneg
  have hfg_bd : ∀ y ∈ K, |χ.reflectedForcing g y| ≤ spatialHolderNorm θ Ω g := fun y hy ↦
    abs_le_spatialHolderNorm hg (χ.map_vertFold_mem_closure hy)
  have hprod_bd : ∀ y ∈ K,
      |χ.reflectedJacobian y * χ.reflectedForcing g y| ≤ C_g * spatialHolderNorm θ Ω g := by
    intro y hy
    rw [abs_mul, abs_of_nonneg (hc₀.trans_le (hJ_bd y hy).1).le]
    have hMJ_le : M_J ≤ C_g := by
      dsimp only [C_g]
      have hnon : 0 ≤ (C_J : ℝ) + M_J * (L_map : ℝ) ^ θ := by positivity
      linarith
    calc χ.reflectedJacobian y * |χ.reflectedForcing g y|
        ≤ M_J * spatialHolderNorm θ Ω g :=
          mul_le_mul (hJ_bd y hy).2 (hfg_bd y hy) (abs_nonneg _) hMJ_nn
      _ ≤ C_g * spatialHolderNorm θ Ω g :=
          mul_le_mul_of_nonneg_right hMJ_le hg_nn
  refine ⟨fun y hy ↦ ⟨hfg_bd y hy, hprod_bd y hy⟩, ?_⟩
  refine holderOnWith_of_norm_sub_le (mul_nonneg hCg_nn hg_nn) fun x hx y hy ↦ ?_
  rw [Real.norm_eq_abs, Real.coe_toNNReal _ hθ0]
  have hsplit : χ.reflectedJacobian x * χ.reflectedForcing g x -
      χ.reflectedJacobian y * χ.reflectedForcing g y =
      (χ.reflectedJacobian x - χ.reflectedJacobian y) * χ.reflectedForcing g x +
        χ.reflectedJacobian y * (χ.reflectedForcing g x - χ.reflectedForcing g y) := by ring
  rw [hsplit]
  have h1 : |(χ.reflectedJacobian x - χ.reflectedJacobian y) * χ.reflectedForcing g x| ≤
      (C_J : ℝ) * spatialHolderNorm θ Ω g * ‖x - y‖ ^ θ := by
    rw [abs_mul]
    have hJd :
        |χ.reflectedJacobian x - χ.reflectedJacobian y| ≤ (C_J : ℝ) * ‖x - y‖ ^ θ := by
      have hd := hCJ.dist_le hx hy
      simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hθ0] using hd
    calc |χ.reflectedJacobian x - χ.reflectedJacobian y| * |χ.reflectedForcing g x|
        ≤ ((C_J : ℝ) * ‖x - y‖ ^ θ) * spatialHolderNorm θ Ω g :=
          mul_le_mul hJd (hfg_bd x hx) (abs_nonneg _) (by positivity)
      _ = (C_J : ℝ) * spatialHolderNorm θ Ω g * ‖x - y‖ ^ θ := by ring
  have h2 : |χ.reflectedJacobian y * (χ.reflectedForcing g x - χ.reflectedForcing g y)| ≤
      M_J * (L_map : ℝ) ^ θ * spatialHolderNorm θ Ω g * ‖x - y‖ ^ θ := by
    rw [abs_mul, abs_of_nonneg (hc₀.trans_le (hJ_bd y hy).1).le]
    have hgd : |χ.reflectedForcing g x - χ.reflectedForcing g y| ≤
        spatialHolderNorm θ Ω g * ((L_map : ℝ) ^ θ * ‖x - y‖ ^ θ) := by
      calc |g (χ.map (vertFold m x)) - g (χ.map (vertFold m y))|
          ≤ spatialHolderNorm θ Ω g *
              ‖χ.map (vertFold m x) - χ.map (vertFold m y)‖ ^ θ :=
            abs_sub_le_spatialHolderNorm hg (χ.map_vertFold_mem_closure hx)
              (χ.map_vertFold_mem_closure hy)
        _ ≤ spatialHolderNorm θ Ω g * ((L_map : ℝ) * ‖x - y‖) ^ θ := by
            gcongr
            simpa [dist_eq_norm] using hL_comp.dist_le_mul x hx y hy
        _ = spatialHolderNorm θ Ω g * ((L_map : ℝ) ^ θ * ‖x - y‖ ^ θ) := by
            rw [Real.mul_rpow L_map.coe_nonneg (norm_nonneg _)]
    calc χ.reflectedJacobian y * |χ.reflectedForcing g x - χ.reflectedForcing g y|
        ≤ M_J * (spatialHolderNorm θ Ω g * ((L_map : ℝ) ^ θ * ‖x - y‖ ^ θ)) :=
          mul_le_mul (hJ_bd y hy).2 hgd (abs_nonneg _) hMJ_nn
      _ = M_J * (L_map : ℝ) ^ θ * spatialHolderNorm θ Ω g * ‖x - y‖ ^ θ := by ring
  calc |(χ.reflectedJacobian x - χ.reflectedJacobian y) * χ.reflectedForcing g x +
        χ.reflectedJacobian y * (χ.reflectedForcing g x - χ.reflectedForcing g y)|
      ≤ |(χ.reflectedJacobian x - χ.reflectedJacobian y) * χ.reflectedForcing g x| +
          |χ.reflectedJacobian y * (χ.reflectedForcing g x - χ.reflectedForcing g y)| :=
        abs_add_le _ _
    _ ≤ (C_J : ℝ) * spatialHolderNorm θ Ω g * ‖x - y‖ ^ θ +
          M_J * (L_map : ℝ) ^ θ * spatialHolderNorm θ Ω g * ‖x - y‖ ^ θ :=
        add_le_add h1 h2
    _ ≤ C_g * spatialHolderNorm θ Ω g * ‖x - y‖ ^ θ := by
        have hle : ((C_J : ℝ) + M_J * (L_map : ℝ) ^ θ) ≤ C_g := by
          dsimp only [C_g]; linarith
        have hfac : 0 ≤ spatialHolderNorm θ Ω g * ‖x - y‖ ^ θ := by positivity
        nlinarith

end ReflectedCoefficients

end TauCeti.PDE

end

end
