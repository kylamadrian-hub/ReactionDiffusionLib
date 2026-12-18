module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSpaces

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Mollified Normal Extension on $\mathbb{R}^{m+1}$

This module constructs the classical Gilbarg--Trudinger / Lieberman mollified normal extension
operator on $\mathbb{R}^{m+1}$ together with the continuous linear tangential/vertical splitting
operators needed to build conormal $C^{2,\theta}$ boundary-flattening charts.

Starting from a compactly supported smooth kernel $\phi \in C^\infty_c(\mathbb{R}^m)$ and a vector
field $q : \mathbb{R}^m \to F$, we define the shifted mollification kernel operator
$$T_\phi(q)(y', t) = \int_{\mathbb{R}^m} \phi(z') \cdot q(y' - t z')\,dz'.$$
Integration by parts in the mollification variable $z'$ yields the fundamental identity
$$t \cdot T_\phi(\partial_{v'} q)(y', t) = T_{\partial_{v'} \phi}(q)(y', t),$$
so for any globally $C^{1,\theta}$ horizontal field $h : \mathbb{R}^m \to \mathbb{R}^m$ with
bounded first derivative and a normalized bump $\rho \in C^\infty_c(\mathbb{R}^m)$
($\int \rho = 1$), the mollified normal extension
$$w(y', t) = t \cdot T_\rho(h)(y', t)$$
is globally $C^{2,\theta}(\mathbb{R}^{m+1}; \mathbb{R}^m)$ and satisfies $w(y', 0) = 0$ and
$Dw(y', 0)(v', v_m) = v_m \cdot h(y')$.

## Main declarations

* `TauCeti.PDE.tangentialCLM`, `TauCeti.PDE.verticalCLM`, `TauCeti.PDE.tangentialEmbedCLM`,
  `TauCeti.PDE.eLast`, `TauCeti.PDE.euclideanSplitJoin_eq_add_smul`,
  `TauCeti.PDE.inner_euclideanSplitJoin`, `TauCeti.PDE.eq_sum_tangential_add_vertical`:
  continuous linear tangential/vertical splitting maps on $\mathbb{R}^{m+1}$.
* `TauCeti.PDE.shiftCLM`, `TauCeti.PDE.kernelOp`, `TauCeti.PDE.kernelOp_eval_vertical_zero`,
  `TauCeti.PDE.norm_kernelOp_le`, `TauCeti.PDE.norm_kernelOp_sub_le`,
  `TauCeti.PDE.continuous_kernelOp`, `TauCeti.PDE.hasFDerivAt_kernelOp`,
  `TauCeti.PDE.verticalCoord_smul_kernelOp_fderiv_eq`,
  `TauCeti.PDE.contDiff_one_and_holder_fderiv_kernelOp`: shifted mollification operator,
  differentiation under the integral sign, and integration-by-parts identity.
* `TauCeti.PDE.normalExtension`, `TauCeti.PDE.normalExtension_vertical_zero`,
  `TauCeti.PDE.fderiv_normalExtension_vertical_zero`,
  `TauCeti.PDE.contDiff_two_and_holder_fderiv_fderiv_normalExtension`: global $C^{2,\theta}$
  mollified normal extension.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti.PDE

/-! ### Continuous Linear Splitting on $\mathbb{R}^{m+1}$ -/

section SplitJoinCLM

variable (m : ℕ)

private lemma euclideanSingle_apply {k : ℕ} (i j : Fin k) (a : ℝ) :
    (EuclideanSpace.single i a : EuclideanSpace ℝ (Fin k)) j = if j = i then a else 0 := by
  simp [EuclideanSpace.single]

/-- Continuous linear tangential projection $\mathbb{R}^{m+1} \to \mathbb{R}^m$. -/
def tangentialCLM : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := tangentialCoord
      map_add' := tangentialCoord_add
      map_smul' := fun r x ↦ by
        ext i
        simp [tangentialCoord_apply] }

/-- Evaluation of `tangentialCLM`. -/
@[simp] theorem tangentialCLM_apply (y : EuclideanSpace ℝ (Fin (m + 1))) :
    tangentialCLM m y = tangentialCoord y := by rfl

/-- Coordinate evaluation of `tangentialCLM`. -/
theorem tangentialCLM_coord (y : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin m) :
    tangentialCLM m y i = y i.castSucc := by
  rw [tangentialCLM_apply, tangentialCoord_apply]
  rfl

/-- Operator norm bound `‖tangentialCLM m‖ ≤ 1`. -/
theorem norm_tangentialCLM_le : ‖tangentialCLM m‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
    simpa [one_mul] using norm_tangentialCoord_le y

/-- Continuous linear vertical projection $y \mapsto y_m$ on $\mathbb{R}^{m+1}$. -/
def verticalCLM : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
  EuclideanSpace.proj (Fin.last m)

/-- Evaluation of `verticalCLM` coincides with `verticalCoord`. -/
@[simp] theorem verticalCLM_apply (y : EuclideanSpace ℝ (Fin (m + 1))) :
    verticalCLM m y = verticalCoord y := by
  simp [verticalCLM, Fin.last]

/-- Operator norm bound `‖verticalCLM m‖ ≤ 1`. -/
theorem norm_verticalCLM_le : ‖verticalCLM m‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
    simpa [verticalCLM, one_mul] using PiLp.norm_apply_le y (Fin.last m)

/-- Last standard basis vector $e_m \in \mathbb{R}^{m+1}$. -/
def eLast : EuclideanSpace ℝ (Fin (m + 1)) :=
  EuclideanSpace.single (Fin.last m) 1

/-- Definitional characterization of `eLast m`. -/
theorem eLast_def : eLast m = EuclideanSpace.single (Fin.last m) 1 := by rfl

/-- Unit norm of `eLast m`. -/
@[simp] theorem norm_eLast : ‖eLast m‖ = 1 := by
  simp [eLast]

/-- Tangential coordinate of `eLast m` vanishes. -/
theorem tangentialCLM_eLast : tangentialCLM m (eLast m) = 0 := by
  ext i
  have hne : i.castSucc ≠ Fin.last m := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_last] at hv
    omega
  rw [tangentialCLM_coord, eLast, euclideanSingle_apply, ite_eq_right (fun h ↦ absurd h hne)]
  rfl

/-- Vertical coordinate of `eLast m` equals `1`. -/
theorem verticalCoord_eLast : verticalCoord (eLast m) = 1 := by
  rw [← verticalCLM_apply]
  simp [verticalCLM, eLast]

/-- Continuous linear tangential embedding $y' \mapsto (y', 0)$ from $\mathbb{R}^m$ into
$\mathbb{R}^{m+1}$. -/
def tangentialEmbedCLM : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y' ↦ @euclideanSplitJoin (m + 1) y' 0
      map_add' := fun a b ↦ by
        ext i
        simp only [WithLp.ofLp_add, Pi.add_apply, euclideanSplitJoin_def, WithLp.ofLp_toLp]
        split_ifs <;> simp
      map_smul' := fun r a ↦ by
        ext i
        simp only [RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply, euclideanSplitJoin_def,
          WithLp.ofLp_toLp]
        split_ifs <;> simp }

/-- Evaluation of `tangentialEmbedCLM`. -/
@[simp] theorem tangentialEmbedCLM_apply (y' : EuclideanSpace ℝ (Fin m)) :
    tangentialEmbedCLM m y' = @euclideanSplitJoin (m + 1) y' 0 := by rfl

/-- Left inverse `tangentialCLM m (tangentialEmbedCLM m y') = y'`. -/
theorem tangentialCLM_tangentialEmbedCLM (y' : EuclideanSpace ℝ (Fin m)) :
    tangentialCLM m (tangentialEmbedCLM m y') = y' := by
  ext i
  rw [tangentialCLM_coord, tangentialEmbedCLM_apply, euclideanSplitJoin_apply]
  simp [i.isLt]

/-- Vertical coordinate of `tangentialEmbedCLM m y'` vanishes. -/
theorem verticalCoord_tangentialEmbedCLM (y' : EuclideanSpace ℝ (Fin m)) :
    verticalCoord (tangentialEmbedCLM m y') = 0 := by
  simp [tangentialEmbedCLM_apply]

/-- `tangentialEmbedCLM` maps standard basis vectors to the first $m$ basis vectors. -/
theorem tangentialEmbedCLM_single (i : Fin m) :
    tangentialEmbedCLM m (EuclideanSpace.single i 1) = EuclideanSpace.single i.castSucc 1 := by
  ext j
  rw [tangentialEmbedCLM_apply, euclideanSplitJoin_apply]
  change (if hi : j.1 < m then (EuclideanSpace.single i (1 : ℝ)) ⟨j.1, hi⟩ else 0) =
    (EuclideanSpace.single i.castSucc (1 : ℝ)) j
  rw [euclideanSingle_apply]
  by_cases hj : j.1 < m
  · simp only [hj, ↓reduceDIte, euclideanSingle_apply]
    by_cases hji : j = i.castSucc
    · simp [hji]
    · have hne : (⟨j.1, hj⟩ : Fin m) ≠ i := fun h ↦
        hji (Fin.ext (by simpa using congrArg (Fin.val : Fin m → ℕ) h))
      simp [hji, hne]
  · have hji : j ≠ i.castSucc := fun h ↦ by subst h; exact hj i.isLt
    simp [hj, hji]

/-- Orthogonal decomposition $(y', t) = (y', 0) + t e_m$ in $\mathbb{R}^{m+1}$. -/
theorem euclideanSplitJoin_eq_add_smul (y' : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    @euclideanSplitJoin (m + 1) y' t = tangentialEmbedCLM m y' + t • eLast m := by
  ext i
  change @euclideanSplitJoin (m + 1) y' t i =
    (tangentialEmbedCLM m y') i + t * (eLast m) i
  rw [euclideanSplitJoin_apply, tangentialEmbedCLM_apply, euclideanSplitJoin_apply,
    eLast, euclideanSingle_apply]
  simp only [Nat.add_sub_cancel]
  by_cases hi : i.1 < m
  · have hlast : i ≠ Fin.last m := fun h ↦ by subst h; exact lt_irrefl m hi
    simp [hi, hlast]
  · have hlast : i = Fin.last m := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
    simp [hlast]

/-- Inner product formula $\langle (a, s), (b, t) \rangle = \langle a, b \rangle + s t$ on
$\mathbb{R}^{m+1}$. -/
theorem inner_euclideanSplitJoin (a b : EuclideanSpace ℝ (Fin m)) (s t : ℝ) :
    ⟪@euclideanSplitJoin (m + 1) a s, @euclideanSplitJoin (m + 1) b t⟫_ℝ =
      ⟪a, b⟫_ℝ + s * t := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [euclideanSplitJoin_apply, i.isLt]
  · simp [euclideanSplitJoin_apply, mul_comm]

/-- Decomposition of any vector in $\mathbb{R}^{m+1}$ into its standard basis components. -/
theorem eq_sum_tangential_add_vertical (v : EuclideanSpace ℝ (Fin (m + 1))) :
    v = (∑ i : Fin m, v i.castSucc • tangentialEmbedCLM m (EuclideanSpace.single i 1)) +
      verticalCoord v • eLast m := by
  have h1 : v = @euclideanSplitJoin (m + 1) (tangentialCLM m v) (verticalCoord v) :=
    (euclideanSplitJoin_tangentialCoord_verticalCoord v).symm
  conv_lhs => rw [h1, euclideanSplitJoin_eq_add_smul m]
  congr 1
  have htan : tangentialCLM m v =
      ∑ i : Fin m, v i.castSucc • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    rw [tangentialCLM_coord]
    change v j.castSucc =
      (∑ i : Fin m, v i.castSucc •
        (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin m))) j
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ i : Fin m,
        v i.castSucc * (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin m)) j =
          if j = i then v i.castSucc else 0 := fun i ↦ by
      rw [euclideanSingle_apply]; split_ifs <;> ring
    simp_rw [hterm]
    simp
  rw [htan, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]

end SplitJoinCLM

/-! ### Mollification Kernel Operator and Global $C^{2,\theta}$ Normal Extension -/

section KernelOperator

variable {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Linear shift map $y \mapsto y' - y_m z'$ used inside the mollification kernel operator. -/
def shiftCLM (z' : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  tangentialCLM m - (verticalCLM m).smulRight z'

/-- Evaluation of `shiftCLM`. -/
@[simp] theorem shiftCLM_apply (z' : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin (m + 1))) :
    shiftCLM z' y = tangentialCLM m y - verticalCoord y • z' := by
  simp [shiftCLM]

/-- Operator norm bound `‖shiftCLM z'‖ ≤ 1 + ‖z'‖`. -/
theorem norm_shiftCLM_le (z' : EuclideanSpace ℝ (Fin m)) :
    ‖shiftCLM z'‖ ≤ 1 + ‖z'‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  calc ‖shiftCLM z' y‖ = ‖tangentialCLM m y - verticalCLM m y • z'‖ := by simp
    _ ≤ ‖tangentialCLM m y‖ + ‖verticalCLM m y • z'‖ := norm_sub_le _ _
    _ ≤ 1 * ‖y‖ + (1 * ‖y‖) * ‖z'‖ := by
        rw [norm_smul]
        refine add_le_add ((tangentialCLM m).le_opNorm y |>.trans
          (mul_le_mul_of_nonneg_right (norm_tangentialCLM_le m) (norm_nonneg y))) ?_
        exact mul_le_mul_of_nonneg_right
          (((verticalCLM m).le_opNorm y).trans
            (mul_le_mul_of_nonneg_right (norm_verticalCLM_le m) (norm_nonneg y)))
          (norm_nonneg z')
    _ = (1 + ‖z'‖) * ‖y‖ := by ring

/-- Mollification kernel operator
$T_\phi(q)(y', t) = \int_{\mathbb{R}^m} \phi(z') \cdot q(y' - t z')\,dz'$. -/
def kernelOp (φ : EuclideanSpace ℝ (Fin m) → ℝ) (q : EuclideanSpace ℝ (Fin m) → F)
    (y : EuclideanSpace ℝ (Fin (m + 1))) : F :=
  ∫ z' : EuclideanSpace ℝ (Fin m), φ z' • q (tangentialCLM m y - verticalCoord y • z')

/-- Evaluation of `kernelOp` on the flat hyperplane $\{y_m = 0\}$. -/
theorem kernelOp_eval_vertical_zero (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (q : EuclideanSpace ℝ (Fin m) → F) {y : EuclideanSpace ℝ (Fin (m + 1))}
    (hy : verticalCoord y = 0) :
    kernelOp φ q y = (∫ z' : EuclideanSpace ℝ (Fin m), φ z') • q (tangentialCLM m y) := by
  simp only [kernelOp, hy, zero_smul, sub_zero, integral_smul_const]

omit [CompleteSpace F] in
/-- Uniform norm bound on `kernelOp φ q` when `q` is globally bounded. -/
theorem norm_kernelOp_le {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {q : EuclideanSpace ℝ (Fin m) → F} {B : ℝ}
    (hφ : Integrable (fun z' ↦ |φ z'|) volume) (hq : ∀ x', ‖q x'‖ ≤ B)
    (y : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖kernelOp φ q y‖ ≤ (∫ z', |φ z'|) * B := by
  calc ‖kernelOp φ q y‖
      ≤ ∫ z', ‖φ z' • q (tangentialCLM m y - verticalCoord y • z')‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ z', |φ z'| * B := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hφ.mul_const B) (Eventually.of_forall fun z' ↦ ?_)
        dsimp only
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hq _) (abs_nonneg _)
    _ = (∫ z', |φ z'|) * B := integral_mul_const B _

omit [CompleteSpace F] in
/-- Global $\theta$-Hölder bound on `kernelOp φ q` when $\phi \in C^0_c(\mathbb{R}^m)$ and `q` is
globally $\theta$-Hölder. -/
theorem norm_kernelOp_sub_le {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {q : EuclideanSpace ℝ (Fin m) → F} {θ K : ℝ} (hθ0 : 0 ≤ θ) (hK : 0 ≤ K)
    (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ)
    (hq_cont : Continuous q)
    (hq_hold : ∀ a b, ‖q a - q b‖ ≤ K * ‖a - b‖ ^ θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y₁ y₂ : EuclideanSpace ℝ (Fin (m + 1)),
      ‖kernelOp φ q y₁ - kernelOp φ q y₂‖ ≤ C * ‖y₁ - y₂‖ ^ θ := by
  obtain ⟨R, hR⟩ := hφ_supp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin m))
  set R₀ : ℝ := max R 0
  have hR₀ : 0 ≤ R₀ := le_max_right R 0
  have hsupp_R : ∀ z', φ z' ≠ 0 → ‖z'‖ ≤ R₀ := fun z' hz' ↦ by
    have hmem : z' ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) R :=
      hR (subset_tsupport φ (Function.mem_support.mpr hz'))
    rw [mem_closedBall_zero_iff] at hmem
    exact hmem.trans (le_max_left R 0)
  have hφ_abs_int : Integrable (fun z' ↦ |φ z'|) volume :=
    hφ_cont.abs.integrable_of_hasCompactSupport hφ_supp.abs
  have hC_nn : 0 ≤ (∫ z', |φ z'|) * (K * (1 + R₀) ^ θ) :=
    mul_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)
      (mul_nonneg hK (Real.rpow_nonneg (by linarith) _))
  refine ⟨(∫ z', |φ z'|) * (K * (1 + R₀) ^ θ), hC_nn, fun y₁ y₂ ↦ ?_⟩
  have hint : ∀ y : EuclideanSpace ℝ (Fin (m + 1)),
      Integrable (fun z' : EuclideanSpace ℝ (Fin m) ↦
        φ z' • q (tangentialCLM m y - verticalCoord y • z')) volume := fun y ↦
    (hφ_cont.smul (hq_cont.comp
      (continuous_const.sub (continuous_id.const_smul (verticalCoord y)))))
      |>.integrable_of_hasCompactSupport hφ_supp.smul_right
  rw [kernelOp, kernelOp, ← integral_sub (hint y₁) (hint y₂)]
  calc ‖∫ z', (φ z' • q (tangentialCLM m y₁ - verticalCoord y₁ • z') -
          φ z' • q (tangentialCLM m y₂ - verticalCoord y₂ • z'))‖
      ≤ ∫ z', ‖φ z' • q (tangentialCLM m y₁ - verticalCoord y₁ • z') -
          φ z' • q (tangentialCLM m y₂ - verticalCoord y₂ • z')‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ z', |φ z'| * (K * (1 + R₀) ^ θ * ‖y₁ - y₂‖ ^ θ) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hφ_abs_int.mul_const _) (Eventually.of_forall fun z' ↦ ?_)
        dsimp only
        by_cases hz' : φ z' = 0
        · simp [hz']
        · rw [← smul_sub, norm_smul, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hdiff : ‖(tangentialCLM m y₁ - verticalCoord y₁ • z') -
              (tangentialCLM m y₂ - verticalCoord y₂ • z')‖ ≤
              (1 + R₀) * ‖y₁ - y₂‖ := by
            have heq : (tangentialCLM m y₁ - verticalCoord y₁ • z') -
                (tangentialCLM m y₂ - verticalCoord y₂ • z') = shiftCLM z' (y₁ - y₂) := by
              rw [map_sub, shiftCLM_apply, shiftCLM_apply]
            rw [heq]
            calc ‖shiftCLM z' (y₁ - y₂)‖ ≤ ‖shiftCLM z'‖ * ‖y₁ - y₂‖ :=
                  (shiftCLM z').le_opNorm _
              _ ≤ (1 + ‖z'‖) * ‖y₁ - y₂‖ :=
                  mul_le_mul_of_nonneg_right (norm_shiftCLM_le z') (norm_nonneg _)
              _ ≤ (1 + R₀) * ‖y₁ - y₂‖ :=
                  mul_le_mul_of_nonneg_right (by linarith [hsupp_R z' hz']) (norm_nonneg _)
          calc ‖q (tangentialCLM m y₁ - verticalCoord y₁ • z') -
                q (tangentialCLM m y₂ - verticalCoord y₂ • z')‖
              ≤ K * ‖(tangentialCLM m y₁ - verticalCoord y₁ • z') -
                  (tangentialCLM m y₂ - verticalCoord y₂ • z')‖ ^ θ := hq_hold _ _
            _ ≤ K * ((1 + R₀) * ‖y₁ - y₂‖) ^ θ :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (norm_nonneg _) hdiff hθ0) hK
            _ = K * (1 + R₀) ^ θ * ‖y₁ - y₂‖ ^ θ := by
                rw [Real.mul_rpow (by positivity) (norm_nonneg _), mul_assoc]
    _ = (∫ z', |φ z'|) * (K * (1 + R₀) ^ θ) * ‖y₁ - y₂‖ ^ θ := by
        rw [integral_mul_const]; ring

omit [CompleteSpace F] in
/-- Continuity of `kernelOp φ q` when $\phi \in C^0_c(\mathbb{R}^m)$ and `q` is bounded and
continuous. -/
theorem continuous_kernelOp {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {q : EuclideanSpace ℝ (Fin m) → F} {B : ℝ}
    (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ)
    (hq_cont : Continuous q) (hq_bd : ∀ x', ‖q x'‖ ≤ B) :
    Continuous (kernelOp φ q) := by
  refine continuous_of_dominated
    (bound := fun z' ↦ |φ z'| * B)
    (fun y ↦ (hφ_cont.smul (hq_cont.comp
      (continuous_const.sub (continuous_id.const_smul (verticalCoord y))))).aestronglyMeasurable)
    (fun y ↦ Eventually.of_forall fun z' ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hq_bd _) (abs_nonneg _))
    ((hφ_cont.abs.integrable_of_hasCompactSupport hφ_supp.abs).mul_const B)
    (Eventually.of_forall fun z' ↦ by
      have heq : (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦
          φ z' • q (tangentialCLM m y - verticalCoord y • z')) =
          fun y ↦ φ z' • q (shiftCLM z' y) := funext fun y ↦ by rw [shiftCLM_apply]
      rw [heq]
      exact continuous_const.smul (hq_cont.comp (shiftCLM z').continuous))

private lemma continuous_shiftCLM_arg (y : EuclideanSpace ℝ (Fin (m + 1))) :
    Continuous (fun z' : EuclideanSpace ℝ (Fin m) ↦ shiftCLM z' y) := by
  have heq : (fun z' : EuclideanSpace ℝ (Fin m) ↦ shiftCLM z' y) =
      fun z' ↦ tangentialCLM m y - verticalCoord y • z' :=
    funext fun z' ↦ shiftCLM_apply z' y
  rw [heq]
  exact continuous_const.sub (continuous_id.const_smul (verticalCoord y))

omit [CompleteSpace F] in
/-- Fréchet differentiability of `kernelOp φ q` under the integral sign for $C^1$ bounded `q` with
bounded derivative. -/
theorem hasFDerivAt_kernelOp {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {q : EuclideanSpace ℝ (Fin m) → F} {B₁ : ℝ}
    (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ)
    (hq : ContDiff ℝ 1 q) (hq_bd : ∀ x', ‖fderiv ℝ q x'‖ ≤ B₁)
    (y : EuclideanSpace ℝ (Fin (m + 1))) :
    HasFDerivAt (kernelOp φ q)
      (∫ z' : EuclideanSpace ℝ (Fin m),
        φ z' • ((fderiv ℝ q (shiftCLM z' y)).comp (shiftCLM z'))) y := by
  have hB₁ : 0 ≤ B₁ := (norm_nonneg (fderiv ℝ q 0)).trans (hq_bd 0)
  have hshift_y_cont := continuous_shiftCLM_arg y
  let F_int : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin m) → F :=
    fun x z' ↦ φ z' • q (shiftCLM z' x)
  let F'_int : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin m) →
      (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] F) :=
    fun x z' ↦ φ z' • ((fderiv ℝ q (shiftCLM z' x)).comp (shiftCLM z'))
  have hF_meas : ∀ x, AEStronglyMeasurable (F_int x) volume := fun x ↦
    (hφ_cont.smul (hq.continuous.comp (continuous_shiftCLM_arg x))).aestronglyMeasurable
  have hF_int : Integrable (F_int y) volume :=
    (hφ_cont.smul (hq.continuous.comp hshift_y_cont)).integrable_of_hasCompactSupport
      hφ_supp.smul_right
  have hF'_cont : Continuous (F'_int y) := by
    have hshift_cont : Continuous (fun z' : EuclideanSpace ℝ (Fin m) ↦ shiftCLM z') :=
      continuous_const.sub
        ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin (m + 1)))
          (EuclideanSpace ℝ (Fin m)) (verticalCLM m)).continuous)
    have hfd_cont : Continuous (fun z' ↦ fderiv ℝ q (shiftCLM z' y)) :=
      (hq.continuous_fderiv one_ne_zero).comp hshift_y_cont
    exact hφ_cont.smul (hfd_cont.clm_comp hshift_cont)
  have hbound_int : Integrable
      (fun z' : EuclideanSpace ℝ (Fin m) ↦ |φ z'| * B₁ * (1 + ‖z'‖)) volume := by
    have hcont : Continuous
        (fun z' : EuclideanSpace ℝ (Fin m) ↦ |φ z'| * B₁ * (1 + ‖z'‖)) :=
      (hφ_cont.abs.mul continuous_const).mul (continuous_const.add continuous_norm)
    have hsupp : HasCompactSupport (fun z' : EuclideanSpace ℝ (Fin m) ↦
        |φ z'| * B₁ * (1 + ‖z'‖)) :=
      hφ_supp.abs.mul_right.mul_right
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hfun_eq : (fun x ↦ ∫ z', F_int x z') = kernelOp φ q := by
    funext x; simp [kernelOp, F_int]
  rw [← hfun_eq]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) univ_mem
    (Eventually.of_forall hF_meas) hF_int hF'_cont.aestronglyMeasurable
    (Eventually.of_forall fun z' x _ ↦ ?_) hbound_int
    (Eventually.of_forall fun z' x _ ↦ ?_)
  · dsimp only [F'_int]
    rw [norm_smul, Real.norm_eq_abs]
    calc |φ z'| * ‖(fderiv ℝ q (shiftCLM z' x)).comp (shiftCLM z')‖
        ≤ |φ z'| * (‖fderiv ℝ q (shiftCLM z' x)‖ * ‖shiftCLM z'‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (abs_nonneg _)
      _ ≤ |φ z'| * (B₁ * (1 + ‖z'‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hq_bd _) (norm_shiftCLM_le z') (norm_nonneg _) hB₁) (abs_nonneg _)
      _ = |φ z'| * B₁ * (1 + ‖z'‖) := by ring
  · have hq_fd : HasFDerivAt q (fderiv ℝ q (shiftCLM z' x)) (shiftCLM z' x) :=
      (hq.differentiable one_ne_zero _).hasFDerivAt
    exact (hq_fd.comp x (shiftCLM z').hasFDerivAt).const_smul (φ z')

/-- Evaluation of the Fréchet derivative of `kernelOp φ q` in a tangential direction
$(v', 0)$ yields `kernelOp φ (fun x' ↦ fderiv ℝ q x' v')`. -/
theorem fderiv_kernelOp_tangential {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {q : EuclideanSpace ℝ (Fin m) → F} {B₁ : ℝ}
    (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ)
    (hq : ContDiff ℝ 1 q) (hq_bd : ∀ x', ‖fderiv ℝ q x'‖ ≤ B₁)
    (y : EuclideanSpace ℝ (Fin (m + 1))) (v' : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (kernelOp φ q) y (tangentialEmbedCLM m v') =
      kernelOp φ (fun x' ↦ fderiv ℝ q x' v') y := by
  rw [(hasFDerivAt_kernelOp hφ_cont hφ_supp hq hq_bd y).fderiv]
  have hshift_y_cont := continuous_shiftCLM_arg y
  have hint : Integrable (fun z' : EuclideanSpace ℝ (Fin m) ↦
      φ z' • ((fderiv ℝ q (shiftCLM z' y)).comp (shiftCLM z'))) volume := by
    have hshift_cont : Continuous (fun z' : EuclideanSpace ℝ (Fin m) ↦ shiftCLM z') :=
      continuous_const.sub
        (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin (m + 1)))
          (EuclideanSpace ℝ (Fin m)) (verticalCLM m)).continuous
    have hfd_cont : Continuous (fun z' ↦ fderiv ℝ q (shiftCLM z' y)) :=
      (hq.continuous_fderiv one_ne_zero).comp hshift_y_cont
    exact (hφ_cont.smul (hfd_cont.clm_comp hshift_cont)).integrable_of_hasCompactSupport
      hφ_supp.smul_right
  have heval := (ContinuousLinearMap.apply ℝ F (tangentialEmbedCLM m v')).integral_comp_comm hint
  simpa [kernelOp, shiftCLM_apply] using heval.symm

/-- Evaluation of the Fréchet derivative of `kernelOp φ q` in the vertical direction $e_m$
expands into scalar-weighted kernel operators applied to coordinate partials of `q`. -/
theorem fderiv_kernelOp_eLast {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {q : EuclideanSpace ℝ (Fin m) → F} {B₁ : ℝ}
    (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ)
    (hq : ContDiff ℝ 1 q) (hq_bd : ∀ x', ‖fderiv ℝ q x'‖ ≤ B₁)
    (y : EuclideanSpace ℝ (Fin (m + 1))) :
    fderiv ℝ (kernelOp φ q) y (eLast m) =
      -∑ k : Fin m, kernelOp (fun z' ↦ z' k * φ z')
        (fun x' ↦ fderiv ℝ q x' (EuclideanSpace.single k 1)) y := by
  rw [(hasFDerivAt_kernelOp hφ_cont hφ_supp hq hq_bd y).fderiv]
  have hshift_y_cont := continuous_shiftCLM_arg y
  have hint : Integrable (fun z' : EuclideanSpace ℝ (Fin m) ↦
      φ z' • ((fderiv ℝ q (shiftCLM z' y)).comp (shiftCLM z'))) volume := by
    have hshift_cont : Continuous (fun z' : EuclideanSpace ℝ (Fin m) ↦ shiftCLM z') :=
      continuous_const.sub
        (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin (m + 1)))
          (EuclideanSpace ℝ (Fin m)) (verticalCLM m)).continuous
    have hfd_cont : Continuous (fun z' ↦ fderiv ℝ q (shiftCLM z' y)) :=
      (hq.continuous_fderiv one_ne_zero).comp hshift_y_cont
    exact (hφ_cont.smul (hfd_cont.clm_comp hshift_cont)).integrable_of_hasCompactSupport
      hφ_supp.smul_right
  have heval := (ContinuousLinearMap.apply ℝ F (eLast m)).integral_comp_comm hint
  change (ContinuousLinearMap.apply ℝ F (eLast m))
      (∫ z', φ z' • ((fderiv ℝ q (shiftCLM z' y)).comp (shiftCLM z'))) = _
  rw [← heval]
  have hterm : ∀ z' : EuclideanSpace ℝ (Fin m),
      (φ z' • ((fderiv ℝ q (shiftCLM z' y)).comp (shiftCLM z'))) (eLast m) =
        -(∑ k : Fin m, (z' k * φ z') •
          fderiv ℝ q (shiftCLM z' y) (EuclideanSpace.single k 1)) := by
    intro z'
    have hs : shiftCLM z' (eLast m) = -z' := by
      rw [shiftCLM_apply, tangentialCLM_eLast, verticalCoord_eLast, one_smul, zero_sub]
    have hz : z' = ∑ k : Fin m, z' k • EuclideanSpace.single k (1 : ℝ) := by
      ext j
      change z' j =
        (∑ k : Fin m, z' k • (EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin m))) j
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have ht : ∀ k : Fin m,
          z' k * (EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin m)) j =
            if j = k then z' k else 0 := fun k ↦ by
        rw [euclideanSingle_apply]; split_ifs <;> ring
      simp_rw [ht]
      simp
    have hq_exp : fderiv ℝ q (shiftCLM z' y) z' =
        ∑ k : Fin m, z' k • fderiv ℝ q (shiftCLM z' y) (EuclideanSpace.single k 1) := by
      generalize fderiv ℝ q (shiftCLM z' y) = L
      conv_lhs => rw [hz]
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ map_smul L _ _
    simp only [smul_apply, ContinuousLinearMap.comp_apply, hs, map_neg, hq_exp, smul_neg,
      Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, mul_comm]
  simp_rw [ContinuousLinearMap.apply_apply, hterm, integral_neg]
  congr 1
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [kernelOp]
  · intro k _
    have hcont : Continuous (fun z' : EuclideanSpace ℝ (Fin m) ↦
        (z' k * φ z') • fderiv ℝ q (shiftCLM z' y) (EuclideanSpace.single k 1)) :=
      (((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).continuous.mul
          hφ_cont).smul
        (((hq.continuous_fderiv one_ne_zero).comp hshift_y_cont).clm_apply continuous_const))
    have hsupp : HasCompactSupport (fun z' : EuclideanSpace ℝ (Fin m) ↦
        (z' k * φ z') • fderiv ℝ q (shiftCLM z' y) (EuclideanSpace.single k 1)) :=
      hφ_supp.mul_left.smul_right
    exact hcont.integrable_of_hasCompactSupport hsupp

omit [CompleteSpace F] in
/-- **Integration-by-parts identity for the mollification kernel operator**:
$y_m \cdot T_\phi(\partial_{v'} q)(y) = T_{\partial_{v'} \phi}(q)(y)$ for every
$y \in \mathbb{R}^{m+1}$ and $v' \in \mathbb{R}^m$. -/
theorem verticalCoord_smul_kernelOp_fderiv_eq {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {q : EuclideanSpace ℝ (Fin m) → F}
    (hφ : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) (hq : ContDiff ℝ 1 q)
    (y : EuclideanSpace ℝ (Fin (m + 1))) (v' : EuclideanSpace ℝ (Fin m)) :
    verticalCoord y • kernelOp φ (fun x' ↦ fderiv ℝ q x' v') y =
      kernelOp (fun z' ↦ fderiv ℝ φ z' v') q y := by
  let u : EuclideanSpace ℝ (Fin m) → F :=
    fun z' ↦ φ z' • q (tangentialCLM m y - verticalCoord y • z')
  have hu_cd : ContDiff ℝ 1 u :=
    hφ.smul (hq.comp (contDiff_const.sub (contDiff_id.const_smul (verticalCoord y))))
  have hu_supp : HasCompactSupport u := hφ_supp.smul_right
  have hzero := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := volume)
    hu_cd hu_supp v'
  have hfd : ∀ z' : EuclideanSpace ℝ (Fin m),
      fderiv ℝ u z' v' =
        (fderiv ℝ φ z' v') • q (tangentialCLM m y - verticalCoord y • z') -
          verticalCoord y •
            (φ z' • fderiv ℝ q (tangentialCLM m y - verticalCoord y • z') v') := by
    intro z'
    have hφd : HasFDerivAt φ (fderiv ℝ φ z') z' :=
      (hφ.differentiable one_ne_zero z').hasFDerivAt
    have hlin : HasFDerivAt (fun w' : EuclideanSpace ℝ (Fin m) ↦
        tangentialCLM m y - verticalCoord y • w')
        ((-verticalCoord y) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) z' := by
      have h1 : HasFDerivAt (fun w' : EuclideanSpace ℝ (Fin m) ↦ verticalCoord y • w')
          (verticalCoord y • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) z' :=
        (hasFDerivAt_id z').const_smul (verticalCoord y)
      have hsub := ((hasFDerivAt_const (tangentialCLM m y) z').sub h1).congr_of_eventuallyEq
        (f₁ := fun w' ↦ tangentialCLM m y - verticalCoord y • w')
        (Eventually.of_forall fun _ ↦ rfl)
      simpa only [zero_sub, neg_smul] using hsub
    have hqd : HasFDerivAt (fun w' ↦ q (tangentialCLM m y - verticalCoord y • w'))
        ((fderiv ℝ q (tangentialCLM m y - verticalCoord y • z')).comp
          ((-verticalCoord y) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))) z' :=
      ((hq.differentiable one_ne_zero _).hasFDerivAt).comp z' hlin
    have hud : HasFDerivAt u _ z' :=
      (hφd.smul hqd).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [hud.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, map_smul, smul_smul]
    rw [mul_neg, mul_comm (φ z') (verticalCoord y), neg_smul]
    abel
  have hint₁ : Integrable (fun z' ↦ (fderiv ℝ φ z' v') •
      q (tangentialCLM m y - verticalCoord y • z')) volume :=
    (((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).smul
      (hq.continuous.comp
        (continuous_const.sub (continuous_id.const_smul (verticalCoord y)))))
      |>.integrable_of_hasCompactSupport (hφ_supp.fderiv_apply (𝕜 := ℝ) v').smul_right
  have hint₂ : Integrable (fun z' ↦ verticalCoord y •
      (φ z' • fderiv ℝ q (tangentialCLM m y - verticalCoord y • z') v')) volume :=
    (continuous_const.smul (hφ.continuous.smul
      (((hq.continuous_fderiv one_ne_zero).comp
        (continuous_const.sub (continuous_id.const_smul (verticalCoord y)))).clm_apply
        continuous_const))).integrable_of_hasCompactSupport
      (hφ_supp.smul_right.smul_left)
  simp_rw [hfd] at hzero
  rw [integral_sub hint₁ hint₂, sub_eq_zero] at hzero
  rw [kernelOp, kernelOp, ← integral_smul]
  exact hzero.symm

/-- Fixed normalized smooth compactly supported mollifier $\rho \in C^\infty_c(\mathbb{R}^m)$ with
$\int_{\mathbb{R}^m} \rho = 1$. -/
private def stdMollifier (m : ℕ) : EuclideanSpace ℝ (Fin m) → ℝ :=
  ({ rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num } :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin m))).normed volume

private theorem contDiff_stdMollifier (m : ℕ) : ContDiff ℝ ∞ (stdMollifier m) :=
  ContDiffBump.contDiff_normed _

private theorem hasCompactSupport_stdMollifier (m : ℕ) : HasCompactSupport (stdMollifier m) :=
  ContDiffBump.hasCompactSupport_normed _

private theorem integral_stdMollifier (m : ℕ) :
    ∫ z' : EuclideanSpace ℝ (Fin m), stdMollifier m z' = 1 :=
  ContDiffBump.integral_normed _

/-- Regularity helper: `kernelOp φ q` is globally $C^1$ with globally $\theta$-Hölder Fréchet
derivative whenever $\phi \in C^0_c(\mathbb{R}^m)$ and `q` is globally $C^{1,\theta}$ with bounded
first derivative. -/
theorem contDiff_one_and_holder_fderiv_kernelOp {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {q : EuclideanSpace ℝ (Fin m) → F} {θ B₁ K₁ : ℝ}
    (hθ0 : 0 ≤ θ) (hK₁ : 0 ≤ K₁)
    (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ)
    (hq : ContDiff ℝ 1 q) (hq_bd : ∀ x', ‖fderiv ℝ q x'‖ ≤ B₁)
    (hq_hold : ∀ a b, ‖fderiv ℝ q a - fderiv ℝ q b‖ ≤ K₁ * ‖a - b‖ ^ θ) :
    ContDiff ℝ 1 (kernelOp φ q) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ y₁ y₂ : EuclideanSpace ℝ (Fin (m + 1)),
        ‖fderiv ℝ (kernelOp φ q) y₁ - fderiv ℝ (kernelOp φ q) y₂‖ ≤
          C * ‖y₁ - y₂‖ ^ θ := by
  have hdiff : Differentiable ℝ (kernelOp φ q) :=
    fun y ↦ (hasFDerivAt_kernelOp hφ_cont hφ_supp hq hq_bd y).differentiableAt
  have hfd_eq : ∀ y, fderiv ℝ (kernelOp φ q) y =
      (∑ i : Fin m,
        (EuclideanSpace.proj i.castSucc : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).smulRight
          (kernelOp φ (fun x' ↦ fderiv ℝ q x' (EuclideanSpace.single i 1)) y)) +
        (verticalCLM m).smulRight
          (-∑ k : Fin m, kernelOp (fun z' ↦ z' k * φ z')
            (fun x' ↦ fderiv ℝ q x' (EuclideanSpace.single k 1)) y) := by
    intro y
    ext v
    conv_lhs => rw [eq_sum_tangential_add_vertical m v]
    rw [map_add, map_sum]
    simp only [add_apply, sum_apply, ContinuousLinearMap.smulRight_apply, verticalCLM_apply]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, fderiv_kernelOp_tangential hφ_cont hφ_supp hq hq_bd y]
      rfl
    · rw [map_smul, fderiv_kernelOp_eLast hφ_cont hφ_supp hq hq_bd y]
  have hpart_cont : ∀ k : Fin m,
      Continuous (fun x' ↦ fderiv ℝ q x' (EuclideanSpace.single k 1)) := fun k ↦
    (hq.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hpart_bd : ∀ k : Fin m, ∀ x',
      ‖fderiv ℝ q x' (EuclideanSpace.single k 1)‖ ≤ B₁ :=
    fun k x' ↦ by
      calc ‖fderiv ℝ q x' (EuclideanSpace.single k 1)‖
          ≤ ‖fderiv ℝ q x'‖ * ‖EuclideanSpace.single k (1 : ℝ)‖ :=
            (fderiv ℝ q x').le_opNorm _
        _ = ‖fderiv ℝ q x'‖ := by simp
        _ ≤ B₁ := hq_bd x'
  have hpart_hold : ∀ k : Fin m, ∀ a b,
      ‖fderiv ℝ q a (EuclideanSpace.single k 1) -
          fderiv ℝ q b (EuclideanSpace.single k 1)‖ ≤
        K₁ * ‖a - b‖ ^ θ := fun k a b ↦ by
    calc ‖fderiv ℝ q a (EuclideanSpace.single k 1) -
          fderiv ℝ q b (EuclideanSpace.single k 1)‖
        = ‖(fderiv ℝ q a - fderiv ℝ q b) (EuclideanSpace.single k 1)‖ := rfl
      _ ≤ ‖fderiv ℝ q a - fderiv ℝ q b‖ * ‖EuclideanSpace.single k (1 : ℝ)‖ :=
          (fderiv ℝ q a - fderiv ℝ q b).le_opNorm _
      _ = ‖fderiv ℝ q a - fderiv ℝ q b‖ := by simp
      _ ≤ K₁ * ‖a - b‖ ^ θ := hq_hold a b
  have hfd_cont : Continuous (fderiv ℝ (kernelOp φ q)) := by
    rw [show fderiv ℝ (kernelOp φ q) = fun y ↦
        (∑ i : Fin m,
          (EuclideanSpace.proj i.castSucc :
            EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).smulRight
            (kernelOp φ (fun x' ↦ fderiv ℝ q x' (EuclideanSpace.single i 1)) y)) +
          (verticalCLM m).smulRight
            (-∑ k : Fin m, kernelOp (fun z' ↦ z' k * φ z')
              (fun x' ↦ fderiv ℝ q x' (EuclideanSpace.single k 1)) y) from funext hfd_eq]
    refine (continuous_finsetSum _ fun i _ ↦ ?_).add ?_
    · exact (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin (m + 1))) F
        (EuclideanSpace.proj i.castSucc)).continuous.comp
        (continuous_kernelOp hφ_cont hφ_supp (hpart_cont i) (hpart_bd i))
    · refine (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin (m + 1))) F
        (verticalCLM m)).continuous.comp (Continuous.neg (continuous_finsetSum _ fun k _ ↦ ?_))
      exact continuous_kernelOp
        ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).continuous.mul hφ_cont)
        hφ_supp.mul_left (hpart_cont k) (hpart_bd k)
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨hdiff, hfd_cont⟩, ?_⟩
  have hC1 : ∀ i : Fin m, ∃ C : ℝ, 0 ≤ C ∧ ∀ y₁ y₂,
      ‖kernelOp φ (fun x' ↦ fderiv ℝ q x' (EuclideanSpace.single i 1)) y₁ -
        kernelOp φ (fun x' ↦ fderiv ℝ q x' (EuclideanSpace.single i 1)) y₂‖ ≤
        C * ‖y₁ - y₂‖ ^ θ := fun i ↦
    norm_kernelOp_sub_le hθ0 hK₁ hφ_cont hφ_supp (hpart_cont i) (hpart_hold i)
  have hC2 : ∀ k : Fin m, ∃ C : ℝ, 0 ≤ C ∧ ∀ y₁ y₂,
      ‖kernelOp (fun z' ↦ z' k * φ z')
          (fun x' ↦ fderiv ℝ q x' (EuclideanSpace.single k 1)) y₁ -
        kernelOp (fun z' ↦ z' k * φ z')
          (fun x' ↦ fderiv ℝ q x' (EuclideanSpace.single k 1)) y₂‖ ≤
        C * ‖y₁ - y₂‖ ^ θ := fun k ↦
    norm_kernelOp_sub_le hθ0 hK₁
      ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).continuous.mul hφ_cont)
      hφ_supp.mul_left (hpart_cont k) (hpart_hold k)
  choose C₁ hC₁_nn hC₁ using hC1
  choose C₂ hC₂_nn hC₂ using hC2
  have hS_nn : 0 ≤ (∑ i : Fin m, C₁ i) + (∑ k : Fin m, C₂ k) :=
    add_nonneg (Finset.sum_nonneg fun i _ ↦ hC₁_nn i) (Finset.sum_nonneg fun k _ ↦ hC₂_nn k)
  refine ⟨(∑ i : Fin m, C₁ i) + (∑ k : Fin m, C₂ k), hS_nn, fun y₁ y₂ ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg hS_nn (Real.rpow_nonneg (norm_nonneg _) _)) fun v ↦ ?_
  rw [sub_apply, hfd_eq y₁, hfd_eq y₂]
  simp only [add_apply, sum_apply, ContinuousLinearMap.smulRight_apply, verticalCLM_apply]
  have hsplit : ((∑ i : Fin m, v i.castSucc •
        kernelOp φ (fun x' ↦ fderiv ℝ q x' (EuclideanSpace.single i 1)) y₁) +
        verticalCoord v • -∑ k : Fin m, kernelOp (fun z' ↦ z' k * φ z')
          (fun x' ↦ fderiv ℝ q x' (EuclideanSpace.single k 1)) y₁) -
      ((∑ i : Fin m, v i.castSucc •
        kernelOp φ (fun x' ↦ fderiv ℝ q x' (EuclideanSpace.single i 1)) y₂) +
        verticalCoord v • -∑ k : Fin m, kernelOp (fun z' ↦ z' k * φ z')
          (fun x' ↦ fderiv ℝ q x' (EuclideanSpace.single k 1)) y₂) =
      (∑ i : Fin m, v i.castSucc •
        (kernelOp φ (fun x' ↦ fderiv ℝ q x' (EuclideanSpace.single i 1)) y₁ -
          kernelOp φ (fun x' ↦ fderiv ℝ q x' (EuclideanSpace.single i 1)) y₂)) -
        verticalCoord v • ∑ k : Fin m,
          (kernelOp (fun z' ↦ z' k * φ z')
              (fun x' ↦ fderiv ℝ q x' (EuclideanSpace.single k 1)) y₁ -
            kernelOp (fun z' ↦ z' k * φ z')
              (fun x' ↦ fderiv ℝ q x' (EuclideanSpace.single k 1)) y₂) := by
    simp only [smul_sub, smul_neg, Finset.sum_sub_distrib]
    abel
  change ‖((∑ i : Fin m, v i.castSucc •
        kernelOp φ (fun x' ↦ fderiv ℝ q x' (EuclideanSpace.single i 1)) y₁) +
        verticalCoord v • -∑ k : Fin m, kernelOp (fun z' ↦ z' k * φ z')
          (fun x' ↦ fderiv ℝ q x' (EuclideanSpace.single k 1)) y₁) -
      ((∑ i : Fin m, v i.castSucc •
        kernelOp φ (fun x' ↦ fderiv ℝ q x' (EuclideanSpace.single i 1)) y₂) +
        verticalCoord v • -∑ k : Fin m, kernelOp (fun z' ↦ z' k * φ z')
          (fun x' ↦ fderiv ℝ q x' (EuclideanSpace.single k 1)) y₂)‖ ≤ _
  rw [hsplit]
  have h1 : ‖∑ i : Fin m, v i.castSucc •
      (kernelOp φ (fun x' ↦ fderiv ℝ q x' (EuclideanSpace.single i 1)) y₁ -
        kernelOp φ (fun x' ↦ fderiv ℝ q x' (EuclideanSpace.single i 1)) y₂)‖ ≤
      (∑ i : Fin m, C₁ i) * ‖y₁ - y₂‖ ^ θ * ‖v‖ := by
    calc ‖∑ i : Fin m, v i.castSucc •
          (kernelOp φ (fun x' ↦ fderiv ℝ q x' (EuclideanSpace.single i 1)) y₁ -
            kernelOp φ (fun x' ↦ fderiv ℝ q x' (EuclideanSpace.single i 1)) y₂)‖
        ≤ ∑ i : Fin m, ‖v i.castSucc •
            (kernelOp φ (fun x' ↦ fderiv ℝ q x' (EuclideanSpace.single i 1)) y₁ -
              kernelOp φ (fun x' ↦ fderiv ℝ q x' (EuclideanSpace.single i 1)) y₂)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i : Fin m, ‖v‖ * (C₁ i * ‖y₁ - y₂‖ ^ θ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (PiLp.norm_apply_le v i.castSucc) (hC₁ i y₁ y₂)
            (norm_nonneg _) (norm_nonneg _)
      _ = (∑ i : Fin m, C₁ i) * ‖y₁ - y₂‖ ^ θ * ‖v‖ := by
          rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
  have h2 : ‖verticalCoord v • ∑ k : Fin m,
      (kernelOp (fun z' ↦ z' k * φ z')
          (fun x' ↦ fderiv ℝ q x' (EuclideanSpace.single k 1)) y₁ -
        kernelOp (fun z' ↦ z' k * φ z')
          (fun x' ↦ fderiv ℝ q x' (EuclideanSpace.single k 1)) y₂)‖ ≤
      (∑ k : Fin m, C₂ k) * ‖y₁ - y₂‖ ^ θ * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hv : |verticalCoord v| ≤ ‖v‖ := by
      rw [← verticalCLM_apply]
      simpa [verticalCLM] using PiLp.norm_apply_le v (Fin.last m)
    have hsum : ‖∑ k : Fin m,
        (kernelOp (fun z' ↦ z' k * φ z')
            (fun x' ↦ fderiv ℝ q x' (EuclideanSpace.single k 1)) y₁ -
          kernelOp (fun z' ↦ z' k * φ z')
            (fun x' ↦ fderiv ℝ q x' (EuclideanSpace.single k 1)) y₂)‖ ≤
        (∑ k : Fin m, C₂ k) * ‖y₁ - y₂‖ ^ θ := by
      calc _ ≤ ∑ k : Fin m, ‖kernelOp (fun z' ↦ z' k * φ z')
              (fun x' ↦ fderiv ℝ q x' (EuclideanSpace.single k 1)) y₁ -
            kernelOp (fun z' ↦ z' k * φ z')
              (fun x' ↦ fderiv ℝ q x' (EuclideanSpace.single k 1)) y₂‖ := norm_sum_le _ _
        _ ≤ ∑ k : Fin m, C₂ k * ‖y₁ - y₂‖ ^ θ :=
            Finset.sum_le_sum fun k _ ↦ hC₂ k y₁ y₂
        _ = (∑ k : Fin m, C₂ k) * ‖y₁ - y₂‖ ^ θ := (Finset.sum_mul ..).symm
    calc |verticalCoord v| * _ ≤ ‖v‖ * ((∑ k : Fin m, C₂ k) * ‖y₁ - y₂‖ ^ θ) :=
          mul_le_mul hv hsum (norm_nonneg _) (norm_nonneg _)
      _ = (∑ k : Fin m, C₂ k) * ‖y₁ - y₂‖ ^ θ * ‖v‖ := by ring
  calc ‖_ - _‖ ≤ _ + _ := norm_sub_le _ _
    _ ≤ (∑ i : Fin m, C₁ i) * ‖y₁ - y₂‖ ^ θ * ‖v‖ +
          (∑ k : Fin m, C₂ k) * ‖y₁ - y₂‖ ^ θ * ‖v‖ := add_le_add h1 h2
    _ = ((∑ i : Fin m, C₁ i) + (∑ k : Fin m, C₂ k)) * ‖y₁ - y₂‖ ^ θ * ‖v‖ := by
        ring

/-- Mollified normal extension $w(y', t) = t \cdot T_\rho(h)(y', t)$ of a $C^{1,\theta}$ horizontal
vector field $h : \mathbb{R}^m \to \mathbb{R}^m$. -/
def normalExtension (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin m) :=
  verticalCoord y • kernelOp (stdMollifier m) h y

/-- `normalExtension h` vanishes on the flat hyperplane $\{y_m = 0\}$. -/
theorem normalExtension_vertical_zero
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : verticalCoord y = 0) :
    normalExtension h y = 0 := by
  rw [normalExtension, hy, zero_smul]

/-- Explicit derivative formula for `normalExtension h` on $\{y_m = 0\}$:
$Dw(y', 0)(v', v_m) = v_m \cdot h(y')$. -/
theorem fderiv_normalExtension_vertical_zero
    {h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {B₁ : ℝ}
    (hh : ContDiff ℝ 1 h) (hh_bd : ∀ x', ‖fderiv ℝ h x'‖ ≤ B₁)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : verticalCoord y = 0)
    (v : EuclideanSpace ℝ (Fin (m + 1))) :
    fderiv ℝ (normalExtension h) y v = verticalCoord v • h (tangentialCLM m y) := by
  have hk_fd := hasFDerivAt_kernelOp (contDiff_stdMollifier m).continuous
    (hasCompactSupport_stdMollifier m) hh hh_bd y
  have hfd : HasFDerivAt (normalExtension h) _ y :=
    ((verticalCLM m).hasFDerivAt.smul hk_fd).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp [normalExtension])
  rw [hfd.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, verticalCLM_apply, hy,
    zero_smul, zero_add, kernelOp_eval_vertical_zero _ _ hy, integral_stdMollifier, one_smul]

/-- Global $C^{2,\theta}(\mathbb{R}^{m+1})$ regularity of `normalExtension h` when `h` is globally
$C^{1,\theta}(\mathbb{R}^m; \mathbb{R}^m)$ with bounded first derivative. -/
theorem contDiff_two_and_holder_fderiv_fderiv_normalExtension
    {h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {θ B₁ K₁ : ℝ}
    (hθ0 : 0 ≤ θ) (hK₁ : 0 ≤ K₁)
    (hh : ContDiff ℝ 1 h) (hh_bd : ∀ x', ‖fderiv ℝ h x'‖ ≤ B₁)
    (hh_hold : ∀ a b, ‖fderiv ℝ h a - fderiv ℝ h b‖ ≤ K₁ * ‖a - b‖ ^ θ) :
    ContDiff ℝ 2 (normalExtension h) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ y₁ y₂ : EuclideanSpace ℝ (Fin (m + 1)),
        ‖fderiv ℝ (fderiv ℝ (normalExtension h)) y₁ -
          fderiv ℝ (fderiv ℝ (normalExtension h)) y₂‖ ≤ C * ‖y₁ - y₂‖ ^ θ := by
  let ρ := stdMollifier m
  have hρ_cd : ContDiff ℝ ∞ ρ := contDiff_stdMollifier m
  have hρ_supp : HasCompactSupport ρ := hasCompactSupport_stdMollifier m
  have hdiff : Differentiable ℝ (normalExtension h) := fun y ↦ by
    have hk_fd := hasFDerivAt_kernelOp hρ_cd.continuous hρ_supp hh hh_bd y
    have hfd : HasFDerivAt (normalExtension h) _ y :=
      ((verticalCLM m).hasFDerivAt.smul hk_fd).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by simp [normalExtension, ρ])
    exact hfd.differentiableAt
  -- Define the smooth compactly supported auxiliary kernels arising from IBP.
  let φ_tan : Fin m → EuclideanSpace ℝ (Fin m) → ℝ :=
    fun i z' ↦ fderiv ℝ ρ z' (EuclideanSpace.single i 1)
  let φ_vert : EuclideanSpace ℝ (Fin m) → ℝ :=
    fun z' ↦ ρ z' - ∑ k : Fin m,
      fderiv ℝ (fun u ↦ u k * ρ u) z' (EuclideanSpace.single k 1)
  have hρ_cd1 : ContDiff ℝ 1 ρ := hρ_cd.of_le (by simp)
  have hφ_tan_cont : ∀ i, Continuous (φ_tan i) := fun i ↦
    (hρ_cd1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hφ_tan_supp : ∀ i, HasCompactSupport (φ_tan i) := fun i ↦
    hρ_supp.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
  have hφ_vert_cont : Continuous φ_vert := by
    refine hρ_cd.continuous.sub (continuous_finsetSum _ fun k _ ↦ ?_)
    have hcd : ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (Fin m) ↦ u k * ρ u) :=
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff.mul hρ_cd1
    exact (hcd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hφ_vert_supp : HasCompactSupport φ_vert := by
    let g_k : Fin m → EuclideanSpace ℝ (Fin m) → ℝ :=
      fun k z' ↦ fderiv ℝ (fun u ↦ u k * ρ u) z' (EuclideanSpace.single k 1)
    have hsum_eq : (fun z' : EuclideanSpace ℝ (Fin m) ↦ ∑ k : Fin m, g_k k z') =
        ∑ k : Fin m, g_k k :=
      funext fun z' ↦ (Finset.sum_apply z' Finset.univ g_k).symm
    change HasCompactSupport (fun z' ↦ ρ z' - ∑ k : Fin m, g_k k z')
    refine hρ_supp.sub ?_
    rw [hsum_eq]
    exact HasCompactSupport.finset_sum fun k _ ↦
      hρ_supp.mul_left.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single k 1)
  -- Express `fderiv ℝ (normalExtension h)` explicitly via `kernelOp (φ_tan i) h` and
  -- `kernelOp φ_vert h` using the IBP identity.
  have hfd_eq : fderiv ℝ (normalExtension h) = fun y ↦
      (∑ i : Fin m,
        (EuclideanSpace.proj i.castSucc : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).smulRight
          (kernelOp (φ_tan i) h y)) +
        (verticalCLM m).smulRight (kernelOp φ_vert h y) := by
    funext y
    have hk_fd := hasFDerivAt_kernelOp hρ_cd.continuous hρ_supp hh hh_bd y
    have hfd_w : fderiv ℝ (normalExtension h) y =
        verticalCoord y • fderiv ℝ (kernelOp ρ h) y +
          (verticalCLM m).smulRight (kernelOp ρ h y) := by
      have hprod : HasFDerivAt (normalExtension h) _ y :=
        ((verticalCLM m).hasFDerivAt.smul hk_fd).congr_of_eventuallyEq
          (Eventually.of_forall fun x ↦ by simp [normalExtension, ρ])
      rw [hprod.fderiv, hk_fd.fderiv]
      simp [verticalCLM_apply]
    ext1 v
    conv_lhs => rw [eq_sum_tangential_add_vertical m v]
    rw [map_add, map_sum]
    simp only [add_apply, sum_apply, ContinuousLinearMap.smulRight_apply, verticalCLM_apply]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, hfd_w]
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        verticalCLM_apply, verticalCoord_tangentialEmbedCLM, zero_smul, add_zero]
      change v i.castSucc • (verticalCoord y •
          fderiv ℝ (kernelOp ρ h) y (tangentialEmbedCLM m (EuclideanSpace.single i 1))) =
        v i.castSucc • kernelOp (φ_tan i) h y
      congr 1
      rw [fderiv_kernelOp_tangential hρ_cd.continuous hρ_supp hh hh_bd y]
      exact verticalCoord_smul_kernelOp_fderiv_eq hρ_cd1 hρ_supp hh y _
    · rw [map_smul, hfd_w]
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        verticalCLM_apply, verticalCoord_eLast, one_smul]
      congr 1
      rw [fderiv_kernelOp_eLast hρ_cd.continuous hρ_supp hh hh_bd y, smul_neg, Finset.smul_sum]
      have hterm_ibp : ∀ k : Fin m,
          verticalCoord y • kernelOp (fun z' ↦ z' k * ρ z')
              (fun x' ↦ fderiv ℝ h x' (EuclideanSpace.single k 1)) y =
            kernelOp (fun z' ↦ fderiv ℝ (fun u ↦ u k * ρ u) z'
              (EuclideanSpace.single k 1)) h y :=
        fun k ↦ verticalCoord_smul_kernelOp_fderiv_eq
          ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff.mul hρ_cd1)
          hρ_supp.mul_left hh y (EuclideanSpace.single k 1)
      simp_rw [hterm_ibp]
      have hshift_y_cont := continuous_shiftCLM_arg y
      have hint_ρ : Integrable (fun z' ↦ ρ z' • h (shiftCLM z' y)) volume :=
        (hρ_cd.continuous.smul (hh.continuous.comp hshift_y_cont)).integrable_of_hasCompactSupport
          hρ_supp.smul_right
      have hint_k : ∀ k : Fin m, Integrable (fun z' ↦
          fderiv ℝ (fun u ↦ u k * ρ u) z' (EuclideanSpace.single k 1) •
            h (shiftCLM z' y)) volume := fun k ↦ by
        have hcd : ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (Fin m) ↦ u k * ρ u) :=
          (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff.mul hρ_cd1
        exact (((hcd.continuous_fderiv one_ne_zero).clm_apply continuous_const).smul
          (hh.continuous.comp hshift_y_cont)).integrable_of_hasCompactSupport
            (hρ_supp.mul_left.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single k 1)).smul_right
      have hrhs : kernelOp φ_vert h y = kernelOp ρ h y -
          ∑ k : Fin m, kernelOp (fun z' ↦
            fderiv ℝ (fun u ↦ u k * ρ u) z' (EuclideanSpace.single k 1)) h y := by
        rw [kernelOp, show (fun z' ↦ φ_vert z' •
              h (tangentialCLM m y - verticalCoord y • z')) =
            fun z' ↦ ρ z' • h (shiftCLM z' y) - ∑ k : Fin m,
              fderiv ℝ (fun u ↦ u k * ρ u) z' (EuclideanSpace.single k 1) •
                h (shiftCLM z' y) by
          funext z'; dsimp only [φ_vert]; rw [shiftCLM_apply, sub_smul, Finset.sum_smul]]
        rw [integral_sub hint_ρ (integrable_finsetSum _ fun k _ ↦ hint_k k),
          integral_finsetSum _ fun k _ ↦ hint_k k]
        simp only [kernelOp, shiftCLM_apply]
      rw [hrhs]
      abel
  -- Each component `kernelOp (φ_tan i) h` and `kernelOp φ_vert h` is `C^{1,θ}`.
  have htan_reg : ∀ i : Fin m, ContDiff ℝ 1 (kernelOp (φ_tan i) h) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ y₁ y₂,
        ‖fderiv ℝ (kernelOp (φ_tan i) h) y₁ - fderiv ℝ (kernelOp (φ_tan i) h) y₂‖ ≤
          C * ‖y₁ - y₂‖ ^ θ := fun i ↦
    contDiff_one_and_holder_fderiv_kernelOp hθ0 hK₁ (hφ_tan_cont i) (hφ_tan_supp i)
      hh hh_bd hh_hold
  have hvert_reg :=
    contDiff_one_and_holder_fderiv_kernelOp hθ0 hK₁ hφ_vert_cont hφ_vert_supp hh hh_bd hh_hold
  -- Hence `fderiv ℝ (normalExtension h)` is `C^1`, so `normalExtension h` is `C^2`.
  have hfd_cd1 : ContDiff ℝ 1 (fderiv ℝ (normalExtension h)) := by
    rw [hfd_eq]
    refine (ContDiff.sum fun i _ ↦ ?_).add ?_
    · exact (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin (m + 1)))
        (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.proj i.castSucc)).contDiff.comp
        (htan_reg i).1
    · exact (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin (m + 1)))
        (EuclideanSpace ℝ (Fin m)) (verticalCLM m)).contDiff.comp hvert_reg.1
  refine ⟨contDiff_succ_iff_fderiv.mpr ⟨hdiff, by simp, hfd_cd1⟩, ?_⟩
  -- Compute the global θ-Hölder bound on `fderiv ℝ (fderiv ℝ (normalExtension h))`.
  choose Ctan hCtan_nn hCtan using fun i ↦ (htan_reg i).2
  obtain ⟨Cvert, hCvert_nn, hCvert⟩ := hvert_reg.2
  let S_tan : Fin m → EuclideanSpace ℝ (Fin m) →L[ℝ]
      (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    fun i ↦ ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin (m + 1)))
      (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.proj i.castSucc)
  let S_vert : EuclideanSpace ℝ (Fin m) →L[ℝ]
      (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin (m + 1)))
      (EuclideanSpace ℝ (Fin m)) (verticalCLM m)
  have hf2 : ∀ y, fderiv ℝ (fderiv ℝ (normalExtension h)) y =
      (∑ i : Fin m, (S_tan i).comp (fderiv ℝ (kernelOp (φ_tan i) h) y)) +
        S_vert.comp (fderiv ℝ (kernelOp φ_vert h) y) := by
    intro y
    rw [hfd_eq]
    have hd_tan : ∀ i : Fin m, HasFDerivAt
        (fun x ↦ S_tan i (kernelOp (φ_tan i) h x))
        ((S_tan i).comp (fderiv ℝ (kernelOp (φ_tan i) h) y)) y := fun i ↦
      (S_tan i).hasFDerivAt.comp y ((htan_reg i).1.differentiable one_ne_zero y).hasFDerivAt
    have hd_vert : HasFDerivAt
        (fun x ↦ S_vert (kernelOp φ_vert h x))
        (S_vert.comp (fderiv ℝ (kernelOp φ_vert h) y)) y :=
      S_vert.hasFDerivAt.comp y (hvert_reg.1.differentiable one_ne_zero y).hasFDerivAt
    have hsum : HasFDerivAt
        (fun x ↦ (∑ i : Fin m, S_tan i (kernelOp (φ_tan i) h x)) +
          S_vert (kernelOp φ_vert h x))
        ((∑ i : Fin m, (S_tan i).comp (fderiv ℝ (kernelOp (φ_tan i) h) y)) +
          S_vert.comp (fderiv ℝ (kernelOp φ_vert h) y)) y :=
      (HasFDerivAt.fun_sum fun i _ ↦ hd_tan i).add hd_vert
    exact hsum.fderiv
  refine ⟨(∑ i : Fin m, ‖S_tan i‖ * Ctan i) + ‖S_vert‖ * Cvert,
    add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (hCtan_nn i))
      (mul_nonneg (norm_nonneg _) hCvert_nn),
    fun y₁ y₂ ↦ ?_⟩
  rw [hf2 y₁, hf2 y₂]
  have hsub : ((∑ i : Fin m, (S_tan i).comp (fderiv ℝ (kernelOp (φ_tan i) h) y₁)) +
        S_vert.comp (fderiv ℝ (kernelOp φ_vert h) y₁)) -
      ((∑ i : Fin m, (S_tan i).comp (fderiv ℝ (kernelOp (φ_tan i) h) y₂)) +
        S_vert.comp (fderiv ℝ (kernelOp φ_vert h) y₂)) =
      (∑ i : Fin m, (S_tan i).comp
        (fderiv ℝ (kernelOp (φ_tan i) h) y₁ - fderiv ℝ (kernelOp (φ_tan i) h) y₂)) +
        S_vert.comp (fderiv ℝ (kernelOp φ_vert h) y₁ -
          fderiv ℝ (kernelOp φ_vert h) y₂) := by
    simp only [ContinuousLinearMap.comp_sub, Finset.sum_sub_distrib]
    abel
  rw [hsub]
  calc ‖_ + _‖ ≤ ‖∑ i : Fin m, (S_tan i).comp
          (fderiv ℝ (kernelOp (φ_tan i) h) y₁ - fderiv ℝ (kernelOp (φ_tan i) h) y₂)‖ +
        ‖S_vert.comp (fderiv ℝ (kernelOp φ_vert h) y₁ -
          fderiv ℝ (kernelOp φ_vert h) y₂)‖ :=
        norm_add_le _ _
    _ ≤ (∑ i : Fin m, ‖S_tan i‖ * (Ctan i * ‖y₁ - y₂‖ ^ θ)) +
          ‖S_vert‖ * (Cvert * ‖y₁ - y₂‖ ^ θ) := by
        refine add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)) ?_
        · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (hCtan i y₁ y₂) (norm_nonneg _))
        · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (hCvert y₁ y₂) (norm_nonneg _))
    _ = ((∑ i : Fin m, ‖S_tan i‖ * Ctan i) + ‖S_vert‖ * Cvert) *
          ‖y₁ - y₂‖ ^ θ := by
        simp_rw [← mul_assoc, ← Finset.sum_mul]
        ring

end KernelOperator

end TauCeti.PDE
