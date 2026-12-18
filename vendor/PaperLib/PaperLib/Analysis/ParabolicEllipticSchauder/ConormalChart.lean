module

public import PaperLib.Analysis.ParabolicEllipticSchauder.HolderCalculus
public import PaperLib.Analysis.ParabolicEllipticSchauder.ScreenedNormExt
public import TauCeti.Analysis.PDE.EnergyForm.ChangeOfVariables

import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.InnerProductSpace.Adjoint

/-!
# Conormal $C^{2,\theta}$ Boundary-Flattening Charts

This module constructs local conormal $C^{2,\theta}$ boundary-flattening diffeomorphisms around
every boundary point of a $C^{2,\theta}$ domain $\Omega \subset \mathbb{R}^{m+1}$ using the
mollified normal extension `TauCeti.PDE.normalExtension`, and proves the regularity, uniform
ellipticity, symmetry, and conormal vanishing properties of the pulled-back principal matrix
$A(y) = |\det D\Phi(y)|\, (D\Phi(y))^{-1} (D\Phi(y))^{-\mathsf{T}}$.

## Main declarations

* `TauCeti.PDE.ConormalChart`, `TauCeti.PDE.exists_conormalChart`: local conormal $C^{2,\theta}$
  boundary-flattening chart around any frontier point of a $C^{2,\theta}$ domain.
* `TauCeti.PDE.ConormalChart.pullbackPrincipal_isSymm`,
  `TauCeti.PDE.ConormalChart.pullbackPrincipal_conormal_zero`,
  `TauCeti.PDE.ConormalChart.uniformlyEllipticOn_pullbackPrincipal`,
  `TauCeti.PDE.ConormalChart.contDiffOn_and_holder_fderiv_abs_det`,
  `TauCeti.PDE.ConormalChart.contDiffOn_and_holder_fderiv_pullbackPrincipal`,
  `TauCeti.PDE.ConormalChart.holderOnWith_fderiv_fderiv_symm`: symmetry, conormal vanishing,
  uniform ellipticity, $C^{1,\theta}$ regularity of the pulled-back Jacobian density and principal
  matrix, and $C^{2,\theta}$ regularity of the inverse chart.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal

namespace TauCeti.PDE

/-! ### Local Conormal $C^{2,\theta}$ Boundary-Flattening Chart -/

section ConormalChartDef

/-- A local conormal $C^{2,\theta}$ boundary-flattening chart around a boundary point
$z \in \partial\Omega$ of a domain $\Omega \subset \mathbb{R}^{m+1}$:
* $\Phi : \mathbb{R}^{m+1} \to \mathbb{R}^{m+1}$ is globally $C^{2,\theta}$ with $\Phi(0) = z$,
* $\Phi$ restricts to a $C^2$ diffeomorphism (`homeomorph`) on an open neighborhood of
  $\overline{B(0, r)}$,
* $\Phi(y) \in \Omega \iff y_m > 0$ and $\Phi(y) \in \partial\Omega \iff y_m = 0$ on
  $\overline{B(0, r)}$,
* $D\Phi(y)$ is uniformly bounded, uniformly coercive, and has $|\det D\Phi(y)| \ge c_0 > 0$ on
  $\overline{B(0, r)}$,
* $D\Phi(y)(e_i) \perp D\Phi(y)(e_m)$ for all $i < m$ whenever $y_m = 0$. -/
structure ConormalChart (m : ℕ) (θ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin (m + 1))))
    (z : EuclideanSpace ℝ (Fin (m + 1))) where
  /-- Flattening diffeomorphism $\Phi : \mathbb{R}^{m+1} \to \mathbb{R}^{m+1}$. -/
  map : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))
  /-- Local open partial homeomorphism with $C^2$ inverse whose forward map is `map`. -/
  homeomorph : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m + 1)))
    (EuclideanSpace ℝ (Fin (m + 1)))
  /-- Forward map of `homeomorph` equals `map`. -/
  coe_homeomorph :
    (homeomorph : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))) = map
  /-- Chart radius $r > 0$. -/
  radius : ℝ
  /-- Positivity of the chart radius. -/
  radius_pos : 0 < radius
  /-- The closed ball $\overline{B(0, r)}$ lies inside `homeomorph.source`. -/
  closedBall_subset_source :
    closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) radius ⊆ homeomorph.source
  /-- `map` maps the origin to the boundary base point $z$. -/
  map_zero : map 0 = z
  /-- Global $C^2$ regularity of `map`. -/
  contDiff_map : ContDiff ℝ 2 map
  /-- Global $\theta$-Hölder bound on the second Fréchet derivative of `map`. -/
  holder_fderiv_fderiv_map : ∃ C : ℝ, 0 ≤ C ∧ ∀ y₁ y₂,
    ‖fderiv ℝ (fderiv ℝ map) y₁ - fderiv ℝ (fderiv ℝ map) y₂‖ ≤
      C * ‖y₁ - y₂‖ ^ θ
  /-- $C^2$ regularity of `homeomorph.symm` on `homeomorph.target`. -/
  contDiffOn_symm : ContDiffOn ℝ 2 homeomorph.symm homeomorph.target
  /-- Domain flattening on $\overline{B(0, r)}$: $\Phi(y) \in \Omega \iff y_m > 0$. -/
  mem_domain_iff : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) radius,
    map y ∈ Ω ↔ 0 < verticalCoord y
  /-- Boundary flattening on $\overline{B(0, r)}$: $\Phi(y) \in \partial\Omega \iff y_m = 0$. -/
  mem_frontier_iff : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) radius,
    map y ∈ frontier Ω ↔ verticalCoord y = 0
  /-- Uniform lower bound on $|\det D\Phi|$ on $\overline{B(0, r)}$. -/
  det_lower : ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) radius,
      c₀ ≤ |(fderiv ℝ map y).det|
  /-- Uniform upper bound on $\|D\Phi\|$ on $\overline{B(0, r)}$. -/
  fderiv_upper : ∃ L : ℝ, 0 < L ∧
    ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) radius, ‖fderiv ℝ map y‖ ≤ L
  /-- Uniform lower coercivity bound on $D\Phi$ on $\overline{B(0, r)}$. -/
  fderiv_lower : ∃ L' : ℝ, 0 < L' ∧
    ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) radius,
      ∀ v, ‖v‖ ≤ L' * ‖fderiv ℝ map y v‖
  /-- Conormal orthogonality on $\{y_m = 0\}$: $D\Phi(y)(e_i) \perp D\Phi(y)(e_m)$ for
  all $i < m$. -/
  conormal_orthog : ∀ y : EuclideanSpace ℝ (Fin (m + 1)), verticalCoord y = 0 →
    ∀ i : Fin m,
      ⟪fderiv ℝ map y (EuclideanSpace.single i.castSucc 1),
        fderiv ℝ map y (eLast m)⟫_ℝ = 0

/-- Construction of the rigid-coordinate conormal flattening map $\Phi_0$ from a $C^{2,\theta}$
graph profile $\psi : \mathbb{R}^m \to \mathbb{R}$ with $\psi(0) = 0$. -/
private lemma exists_conormal_rigid_map {m : ℕ} {θ M : ℝ} (hθ : 0 < θ) (hM : 0 < M)
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} (hψ_0 : ψ 0 = 0) (hψ_cd2 : ContDiff ℝ 2 ψ)
    (hψ_bd2 : ∀ x', ‖fderiv ℝ (fderiv ℝ ψ) x'‖ ≤ M)
    (hψ_hold2 : ∀ a b,
      ‖fderiv ℝ (fderiv ℝ ψ) a - fderiv ℝ (fderiv ℝ ψ) b‖ ≤ M * ‖a - b‖ ^ θ) :
    ∃ Φ₀ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)),
      Φ₀ 0 = 0 ∧
      ContDiff ℝ 2 Φ₀ ∧
      (∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ y₁ y₂,
        ‖fderiv ℝ (fderiv ℝ Φ₀) y₁ - fderiv ℝ (fderiv ℝ Φ₀) y₂‖ ≤
          C₀ * ‖y₁ - y₂‖ ^ θ) ∧
      (∀ y, verticalCoord y = 0 →
        ∀ i : Fin m, ⟪fderiv ℝ Φ₀ y (EuclideanSpace.single i.castSucc 1),
          fderiv ℝ Φ₀ y (eLast m)⟫_ℝ = 0) ∧
      (∀ v, ‖v‖ ≤ ‖fderiv ℝ Φ₀ 0 v‖) ∧
      (∀ y, verticalCoord y = 0 →
        verticalCoord (Φ₀ y) - ψ (tangentialCLM m (Φ₀ y)) = 0) ∧
      (1 ≤ fderiv ℝ (fun y ↦ verticalCoord (Φ₀ y) - ψ (tangentialCLM m (Φ₀ y))) 0
        (eLast m)) := by
  let toGrad : (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    -(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.toContinuousLinearMap
  have htoGrad_norm : ‖toGrad‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ℓ ↦ ?_
    simp [toGrad]
  let h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun x' ↦ toGrad (fderiv ℝ ψ x')
  have hinner_h : ∀ x' v', ⟪h x', v'⟫_ℝ = -(fderiv ℝ ψ x' v') := fun x' v' ↦ by
    simp [h, toGrad, inner_neg_left]
  have hh_cd1 : ContDiff ℝ 1 h := toGrad.contDiff.comp (hψ_cd2.fderiv_right (by norm_num))
  have hh_fderiv : ∀ x',
      fderiv ℝ h x' = toGrad.comp (fderiv ℝ (fderiv ℝ ψ) x') := fun x' ↦ by
    have hfd_ψ : DifferentiableAt ℝ (fderiv ℝ ψ) x' :=
      (hψ_cd2.fderiv_right (by norm_num)).differentiable one_ne_zero x'
    exact (toGrad.hasFDerivAt.comp x' hfd_ψ.hasFDerivAt).fderiv
  have hh_bd : ∀ x', ‖fderiv ℝ h x'‖ ≤ M := fun x' ↦ by
    rw [hh_fderiv]
    calc ‖toGrad.comp (fderiv ℝ (fderiv ℝ ψ) x')‖
        ≤ ‖toGrad‖ * ‖fderiv ℝ (fderiv ℝ ψ) x'‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * M := mul_le_mul htoGrad_norm (hψ_bd2 x') (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  have hh_hold : ∀ a b,
      ‖fderiv ℝ h a - fderiv ℝ h b‖ ≤ M * ‖a - b‖ ^ θ := fun a b ↦ by
    rw [hh_fderiv, hh_fderiv, ← ContinuousLinearMap.comp_sub]
    calc ‖toGrad.comp (fderiv ℝ (fderiv ℝ ψ) a - fderiv ℝ (fderiv ℝ ψ) b)‖
        ≤ ‖toGrad‖ * ‖fderiv ℝ (fderiv ℝ ψ) a - fderiv ℝ (fderiv ℝ ψ) b‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (M * ‖a - b‖ ^ θ) :=
          mul_le_mul htoGrad_norm (hψ_hold2 a b) (norm_nonneg _) zero_le_one
      _ = M * ‖a - b‖ ^ θ := one_mul _
  let w := normalExtension h
  obtain ⟨hw_cd2, Cw, hCw_nn, hw_hold2⟩ :=
    contDiff_two_and_holder_fderiv_fderiv_normalExtension hθ.le hM.le hh_cd1 hh_bd hh_hold
  let Φ₀ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun y ↦ tangentialEmbedCLM m (tangentialCLM m y + w y) +
      (ψ (tangentialCLM m y) + verticalCoord y) • eLast m
  have hΦ₀_zero : Φ₀ 0 = 0 := by
    have hv0 : verticalCoord (0 : EuclideanSpace ℝ (Fin (m + 1))) = 0 := by simp
    have hw0 : w 0 = 0 := normalExtension_vertical_zero h hv0
    dsimp only [Φ₀]
    rw [map_zero, hw0, add_zero, map_zero, zero_add, hψ_0, hv0, add_zero, zero_smul]
  have hΦ₀_cd2 : ContDiff ℝ 2 Φ₀ := by
    refine ((tangentialEmbedCLM m).contDiff.comp ((tangentialCLM m).contDiff.add hw_cd2)).add ?_
    have hsc : ContDiff ℝ 2 (fun y ↦ ψ (tangentialCLM m y) + verticalCoord y) := by
      have heq : (fun y ↦ ψ (tangentialCLM m y) + verticalCoord y) =
          fun y ↦ ψ (tangentialCLM m y) + verticalCLM m y :=
        funext fun y ↦ by rw [verticalCLM_apply]
      rw [heq]
      exact (hψ_cd2.comp (tangentialCLM m).contDiff).add (verticalCLM m).contDiff
    exact hsc.smul contDiff_const
  have hΦ₀_hold2 : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ y₁ y₂,
      ‖fderiv ℝ (fderiv ℝ Φ₀) y₁ - fderiv ℝ (fderiv ℝ Φ₀) y₂‖ ≤
        C₀ * ‖y₁ - y₂‖ ^ θ := by
    let S₁ : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
      tangentialEmbedCLM m
    let S₂ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (eLast m)
    let L₀ : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
      S₁.comp (tangentialCLM m) + (verticalCLM m).smulRight (eLast m)
    have hΦ₀_split : Φ₀ = fun y ↦ L₀ y + S₁ (w y) + S₂ (ψ (tangentialCLM m y)) := by
      funext y
      simp only [Φ₀, L₀, S₁, S₂, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, verticalCLM_apply,
        map_add, add_smul]
      abel
    have hfd_Φ₀ : ∀ y, fderiv ℝ Φ₀ y =
        L₀ + S₁.comp (fderiv ℝ w y) +
          S₂.comp ((fderiv ℝ ψ (tangentialCLM m y)).comp (tangentialCLM m)) := fun y ↦ by
      rw [hΦ₀_split]
      have hd1 : HasFDerivAt L₀ L₀ y := L₀.hasFDerivAt
      have hd2 : HasFDerivAt (fun x ↦ S₁ (w x)) (S₁.comp (fderiv ℝ w y)) y :=
        S₁.hasFDerivAt.comp y (hw_cd2.differentiable (by norm_num) y).hasFDerivAt
      have hd3 : HasFDerivAt (fun x ↦ S₂ (ψ (tangentialCLM m x)))
          (S₂.comp ((fderiv ℝ ψ (tangentialCLM m y)).comp (tangentialCLM m))) y :=
        S₂.hasFDerivAt.comp y
          (((hψ_cd2.differentiable (by norm_num) _).hasFDerivAt).comp y
            (tangentialCLM m).hasFDerivAt)
      exact ((hd1.fun_add hd2).fun_add hd3).fderiv
    let postS₁ : (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m)) →L[ℝ]
        (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) :=
      ContinuousLinearMap.compL ℝ _ _ _ S₁
    let postS₂ : (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) →L[ℝ]
        (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) :=
      (ContinuousLinearMap.compL ℝ _ _ _ S₂).comp
        ((ContinuousLinearMap.compL ℝ _ _ _).flip (tangentialCLM m))
    have hfd2_Φ₀ : ∀ y, fderiv ℝ (fderiv ℝ Φ₀) y =
        postS₁.comp (fderiv ℝ (fderiv ℝ w) y) +
          postS₂.comp ((fderiv ℝ (fderiv ℝ ψ) (tangentialCLM m y)).comp (tangentialCLM m)) :=
      fun y ↦ by
        rw [show fderiv ℝ Φ₀ = fun x ↦ L₀ + postS₁ (fderiv ℝ w x) +
            postS₂ (fderiv ℝ ψ (tangentialCLM m x)) from funext fun x ↦ by
          rw [hfd_Φ₀]; rfl]
        have hd1 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin (m + 1)) ↦ L₀)
            (0 : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ]
              (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))) y :=
          hasFDerivAt_const L₀ y
        have hd2 : HasFDerivAt (fun x ↦ postS₁ (fderiv ℝ w x))
            (postS₁.comp (fderiv ℝ (fderiv ℝ w) y)) y :=
          postS₁.hasFDerivAt.comp y
            ((hw_cd2.fderiv_right (by norm_num)).differentiable one_ne_zero y).hasFDerivAt
        have hd3 : HasFDerivAt (fun x ↦ postS₂ (fderiv ℝ ψ (tangentialCLM m x)))
            (postS₂.comp
              ((fderiv ℝ (fderiv ℝ ψ) (tangentialCLM m y)).comp (tangentialCLM m))) y :=
          postS₂.hasFDerivAt.comp y
            (((hψ_cd2.fderiv_right (by norm_num)).differentiable one_ne_zero _).hasFDerivAt.comp y
              (tangentialCLM m).hasFDerivAt)
        simpa only [zero_add] using ((hd1.fun_add hd2).fun_add hd3).fderiv
    refine ⟨‖postS₁‖ * Cw + ‖postS₂‖ * M, by positivity, fun y₁ y₂ ↦ ?_⟩
    rw [hfd2_Φ₀ y₁, hfd2_Φ₀ y₂]
    have hsplit : (postS₁.comp (fderiv ℝ (fderiv ℝ w) y₁) +
          postS₂.comp ((fderiv ℝ (fderiv ℝ ψ) (tangentialCLM m y₁)).comp
            (tangentialCLM m))) -
        (postS₁.comp (fderiv ℝ (fderiv ℝ w) y₂) +
          postS₂.comp ((fderiv ℝ (fderiv ℝ ψ) (tangentialCLM m y₂)).comp
            (tangentialCLM m))) =
        postS₁.comp (fderiv ℝ (fderiv ℝ w) y₁ - fderiv ℝ (fderiv ℝ w) y₂) +
          postS₂.comp ((fderiv ℝ (fderiv ℝ ψ) (tangentialCLM m y₁) -
            fderiv ℝ (fderiv ℝ ψ) (tangentialCLM m y₂)).comp (tangentialCLM m)) := by
      simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
      abel
    rw [hsplit]
    have ht_le : ‖tangentialCLM m y₁ - tangentialCLM m y₂‖ ≤ ‖y₁ - y₂‖ := by
      rw [← map_sub]
      calc ‖tangentialCLM m (y₁ - y₂)‖
          ≤ ‖tangentialCLM m‖ * ‖y₁ - y₂‖ := (tangentialCLM m).le_opNorm _
        _ ≤ 1 * ‖y₁ - y₂‖ :=
            mul_le_mul_of_nonneg_right (norm_tangentialCLM_le m) (norm_nonneg _)
        _ = ‖y₁ - y₂‖ := one_mul _
    have h1 :
        ‖postS₁.comp (fderiv ℝ (fderiv ℝ w) y₁ - fderiv ℝ (fderiv ℝ w) y₂)‖ ≤
        ‖postS₁‖ * Cw * ‖y₁ - y₂‖ ^ θ := by
      calc _ ≤ ‖postS₁‖ *
            ‖fderiv ℝ (fderiv ℝ w) y₁ - fderiv ℝ (fderiv ℝ w) y₂‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖postS₁‖ * (Cw * ‖y₁ - y₂‖ ^ θ) :=
            mul_le_mul_of_nonneg_left (hw_hold2 y₁ y₂) (norm_nonneg _)
        _ = ‖postS₁‖ * Cw * ‖y₁ - y₂‖ ^ θ := by ring
    have h2 : ‖postS₂.comp ((fderiv ℝ (fderiv ℝ ψ) (tangentialCLM m y₁) -
          fderiv ℝ (fderiv ℝ ψ) (tangentialCLM m y₂)).comp (tangentialCLM m))‖ ≤
        ‖postS₂‖ * M * ‖y₁ - y₂‖ ^ θ := by
      calc _ ≤ ‖postS₂‖ * ‖(fderiv ℝ (fderiv ℝ ψ) (tangentialCLM m y₁) -
              fderiv ℝ (fderiv ℝ ψ) (tangentialCLM m y₂)).comp (tangentialCLM m)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖postS₂‖ * (‖fderiv ℝ (fderiv ℝ ψ) (tangentialCLM m y₁) -
              fderiv ℝ (fderiv ℝ ψ) (tangentialCLM m y₂)‖ * ‖tangentialCLM m‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ ≤ ‖postS₂‖ *
            ((M * ‖tangentialCLM m y₁ - tangentialCLM m y₂‖ ^ θ) * 1) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul (hψ_hold2 _ _)
              (norm_tangentialCLM_le m) (norm_nonneg _) (by positivity)) (norm_nonneg _)
        _ ≤ ‖postS₂‖ * ((M * ‖y₁ - y₂‖ ^ θ) * 1) := by
            gcongr
        _ = ‖postS₂‖ * M * ‖y₁ - y₂‖ ^ θ := by ring
    calc ‖_ + _‖ ≤ _ + _ := norm_add_le _ _
      _ ≤ ‖postS₁‖ * Cw * ‖y₁ - y₂‖ ^ θ +
            ‖postS₂‖ * M * ‖y₁ - y₂‖ ^ θ :=
          add_le_add h1 h2
      _ = (‖postS₁‖ * Cw + ‖postS₂‖ * M) * ‖y₁ - y₂‖ ^ θ := by ring
  have hΦ₀_fd_zero : ∀ y, verticalCoord y = 0 → ∀ v,
      fderiv ℝ Φ₀ y v =
        @euclideanSplitJoin (m + 1)
          (tangentialCLM m v + verticalCoord v • h (tangentialCLM m y))
          (fderiv ℝ ψ (tangentialCLM m y) (tangentialCLM m v) + verticalCoord v) := by
    intro y hy v
    have hd1 : HasFDerivAt (fun x ↦ tangentialEmbedCLM m (tangentialCLM m x + w x))
        ((tangentialEmbedCLM m).comp (tangentialCLM m + fderiv ℝ w y)) y :=
      (tangentialEmbedCLM m).hasFDerivAt.comp y
        ((tangentialCLM m).hasFDerivAt.fun_add
          (hw_cd2.differentiable (by norm_num) y).hasFDerivAt)
    have hd2 : HasFDerivAt (fun x ↦ (ψ (tangentialCLM m x) + verticalCoord x) • eLast m)
        ((((fderiv ℝ ψ (tangentialCLM m y)).comp (tangentialCLM m)) +
          verticalCLM m).smulRight (eLast m)) y := by
      have hsc : HasFDerivAt (fun x ↦ ψ (tangentialCLM m x) + verticalCLM m x)
          (((fderiv ℝ ψ (tangentialCLM m y)).comp (tangentialCLM m)) + verticalCLM m) y :=
        (((hψ_cd2.differentiable (by norm_num) _).hasFDerivAt).comp y
          (tangentialCLM m).hasFDerivAt).fun_add (verticalCLM m).hasFDerivAt
      have hsm := hsc.smul_const (eLast m)
      exact hsm.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp [verticalCLM_apply])
    have hfd_tot : HasFDerivAt Φ₀ _ y :=
      (hd1.fun_add hd2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [hfd_tot.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      verticalCLM_apply]
    rw [fderiv_normalExtension_vertical_zero hh_cd1 hh_bd hy v,
      euclideanSplitJoin_eq_add_smul m]
  have hconormal_Φ₀ : ∀ y, verticalCoord y = 0 → ∀ i : Fin m,
      ⟪fderiv ℝ Φ₀ y (EuclideanSpace.single i.castSucc 1),
        fderiv ℝ Φ₀ y (eLast m)⟫_ℝ = 0 := by
    intro y hy i
    have htan : tangentialCLM m (EuclideanSpace.single i.castSucc (1 : ℝ)) =
        EuclideanSpace.single i 1 := by
      rw [← tangentialEmbedCLM_single, tangentialCLM_tangentialEmbedCLM]
    have hvert : verticalCoord (EuclideanSpace.single i.castSucc (1 : ℝ)) = 0 := by
      rw [← tangentialEmbedCLM_single, verticalCoord_tangentialEmbedCLM]
    rw [hΦ₀_fd_zero y hy, hΦ₀_fd_zero y hy, htan, hvert, tangentialCLM_eLast,
      verticalCoord_eLast, zero_smul, add_zero, zero_add, one_smul, map_zero, zero_add,
      inner_euclideanSplitJoin, real_inner_comm, hinner_h]
    ring
  have hcoerc_0 : ∀ v, ‖v‖ ≤ ‖fderiv ℝ Φ₀ 0 v‖ := by
    intro v
    have h0v : verticalCoord (0 : EuclideanSpace ℝ (Fin (m + 1))) = 0 := by simp
    have horth : ⟪fderiv ℝ Φ₀ 0 (tangentialEmbedCLM m (tangentialCLM m v)),
        fderiv ℝ Φ₀ 0 (verticalCoord v • eLast m)⟫_ℝ = 0 := by
      have htv : tangentialCLM m v =
          ∑ i : Fin m, v i.castSucc • EuclideanSpace.single i (1 : ℝ) := by
        ext j
        rw [tangentialCLM_coord]
        change v j.castSucc =
          (∑ i : Fin m, v i.castSucc • (EuclideanSpace.single i (1 : ℝ) :
            EuclideanSpace ℝ (Fin m))) j
        simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have ht : ∀ i : Fin m,
            v i.castSucc * (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin m)) j =
              if j = i then v i.castSucc else 0 := fun i ↦ by
          simp [EuclideanSpace.single]
        simp_rw [ht]; simp
      rw [htv, map_sum, map_sum, map_smul, inner_smul_right, sum_inner]
      have hzero_sum : ∑ i : Fin m, ⟪fderiv ℝ Φ₀ 0
            (tangentialEmbedCLM m (v i.castSucc • EuclideanSpace.single i 1)),
            fderiv ℝ Φ₀ 0 (eLast m)⟫_ℝ = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [map_smul, map_smul, inner_smul_left, tangentialEmbedCLM_single, hconormal_Φ₀ 0 h0v i]
        simp
      rw [hzero_sum, mul_zero]
    have hv_split : v = tangentialEmbedCLM m (tangentialCLM m v) + verticalCoord v • eLast m := by
      conv_lhs => rw [← euclideanSplitJoin_tangentialCoord_verticalCoord v]
      rw [tangentialCLM_apply]
      exact euclideanSplitJoin_eq_add_smul m (tangentialCoord v) (verticalCoord v)
    have hsq_ge : ‖v‖ ^ 2 ≤ ‖fderiv ℝ Φ₀ 0 v‖ ^ 2 := by
      have hpyth : ‖fderiv ℝ Φ₀ 0 v‖ ^ 2 =
          ‖fderiv ℝ Φ₀ 0 (tangentialEmbedCLM m (tangentialCLM m v))‖ ^ 2 +
            ‖fderiv ℝ Φ₀ 0 (verticalCoord v • eLast m)‖ ^ 2 := by
        conv_lhs => rw [hv_split, map_add]
        rw [norm_add_sq_real, horth, mul_zero, add_zero]
      have h1 : ‖tangentialCLM m v‖ ^ 2 ≤
          ‖fderiv ℝ Φ₀ 0 (tangentialEmbedCLM m (tangentialCLM m v))‖ ^ 2 := by
        rw [hΦ₀_fd_zero 0 h0v, tangentialCLM_tangentialEmbedCLM,
          verticalCoord_tangentialEmbedCLM, zero_smul, add_zero, add_zero,
          norm_sq_euclideanSplitJoin (Nat.succ_pos m)]
        linarith [sq_nonneg (fderiv ℝ ψ (tangentialCLM m 0) (tangentialCLM m v))]
      have hv_smul : verticalCoord (verticalCoord v • eLast m) = verticalCoord v := by
        rw [← verticalCLM_apply, map_smul, verticalCLM_apply, verticalCoord_eLast, smul_eq_mul,
          mul_one]
      have h2 :
          verticalCoord v ^ 2 ≤ ‖fderiv ℝ Φ₀ 0 (verticalCoord v • eLast m)‖ ^ 2 := by
        rw [hΦ₀_fd_zero 0 h0v, map_smul, tangentialCLM_eLast, smul_zero, zero_add,
          hv_smul, map_zero, map_zero, zero_add, norm_sq_euclideanSplitJoin (Nat.succ_pos m)]
        linarith [sq_nonneg ‖verticalCoord v • h 0‖]
      have hv_sq : ‖v‖ ^ 2 = ‖tangentialCLM m v‖ ^ 2 + verticalCoord v ^ 2 := by
        conv_lhs => rw [← euclideanSplitJoin_tangentialCoord_verticalCoord v]
        rw [tangentialCLM_apply]
        exact norm_sq_euclideanSplitJoin (Nat.succ_pos m) (tangentialCoord v) (verticalCoord v)
      linarith
    nlinarith [norm_nonneg v, norm_nonneg (fderiv ℝ Φ₀ 0 v)]
  have hF_vert_zero : ∀ y, verticalCoord y = 0 →
      verticalCoord (Φ₀ y) - ψ (tangentialCLM m (Φ₀ y)) = 0 := fun y hy ↦ by
    simp only [Φ₀, w]
    rw [normalExtension_vertical_zero h hy, add_zero, verticalCoord_add,
      verticalCoord_tangentialEmbedCLM, zero_add, ← verticalCLM_apply, map_smul,
      verticalCLM_apply, verticalCoord_eLast, smul_eq_mul, mul_one, hy, add_zero, map_add,
      tangentialCLM_tangentialEmbedCLM, map_smul, tangentialCLM_eLast, smul_zero, add_zero,
      sub_self]
  have hF_deriv_0 :
      1 ≤ fderiv ℝ (fun y ↦ verticalCoord (Φ₀ y) - ψ (tangentialCLM m (Φ₀ y))) 0
        (eLast m) := by
    have h0v : verticalCoord (0 : EuclideanSpace ℝ (Fin (m + 1))) = 0 := by simp
    have hdF : HasFDerivAt (fun y ↦ verticalCoord (Φ₀ y) - ψ (tangentialCLM m (Φ₀ y)))
        (((verticalCLM m).comp (fderiv ℝ Φ₀ 0)) -
          ((fderiv ℝ ψ (tangentialCLM m (Φ₀ 0))).comp
            ((tangentialCLM m).comp (fderiv ℝ Φ₀ 0)))) 0 := by
      have hd1 : HasFDerivAt (fun y ↦ verticalCLM m (Φ₀ y))
          ((verticalCLM m).comp (fderiv ℝ Φ₀ 0)) 0 :=
        (verticalCLM m).hasFDerivAt.comp 0 (hΦ₀_cd2.differentiable (by norm_num) 0).hasFDerivAt
      have hd2 : HasFDerivAt (fun y ↦ ψ (tangentialCLM m (Φ₀ y)))
          ((fderiv ℝ ψ (tangentialCLM m (Φ₀ 0))).comp
            ((tangentialCLM m).comp (fderiv ℝ Φ₀ 0))) 0 :=
        ((hψ_cd2.differentiable (by norm_num) _).hasFDerivAt).comp 0
          ((tangentialCLM m).hasFDerivAt.comp 0
            (hΦ₀_cd2.differentiable (by norm_num) 0).hasFDerivAt)
      exact (hd1.fun_sub hd2).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        simp [verticalCLM_apply])
    rw [hdF.fderiv]
    simp only [sub_apply, ContinuousLinearMap.comp_apply, verticalCLM_apply, hΦ₀_zero]
    rw [hΦ₀_fd_zero 0 h0v (eLast m), tangentialCLM_eLast, verticalCoord_eLast, zero_add,
      one_smul, map_zero, map_zero, zero_add, tangentialCLM_apply,
      tangentialCoord_euclideanSplitJoin, verticalCoord_euclideanSplitJoin (Nat.succ_pos m)]
    have hneg : -(fderiv ℝ ψ 0 (h 0)) = ‖h 0‖ ^ 2 := by
      rw [← hinner_h, real_inner_self_eq_norm_sq]
    linarith [sq_nonneg ‖h 0‖]
  exact ⟨Φ₀, hΦ₀_zero, hΦ₀_cd2, hΦ₀_hold2, hconormal_Φ₀, hcoerc_0,
    hF_vert_zero, hF_deriv_0⟩

/-- **Existence of a local conormal $C^{2,\theta}$ boundary-flattening chart**: every boundary
point $z \in \partial\Omega$ of a uniformly $C^{2,\theta}$ domain $\Omega \subset \mathbb{R}^{m+1}$
($\theta > 0$) admits a `ConormalChart`. -/
theorem exists_conormalChart {m : ℕ} {θ r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : HasCkHolderBoundary 2 θ r₀ M Ω) (hθ : 0 < θ)
    {z : EuclideanSpace ℝ (Fin (m + 1))} (hz : z ∈ frontier Ω) :
    Nonempty (ConormalChart m θ Ω z) := by
  obtain ⟨_, _, _, _, hr₀, hM, _, hcharts⟩ := hasCkHolderBoundary_iff.mp hΩ
  obtain ⟨C, hcent, h0, hcd, hbd, hhold, hmatch⟩ := hcharts z hz
  let ψ : EuclideanSpace ℝ (Fin m) → ℝ := C.profile
  have hψ_0 : ψ 0 = 0 := h0
  have hψ_cd2 : ContDiff ℝ 2 ψ := hcd
  have hψ_bd2 : ∀ x', ‖fderiv ℝ (fderiv ℝ ψ) x'‖ ≤ M := fun x' ↦ by
    have hnorm : ‖fderiv ℝ (fderiv ℝ ψ) x'‖ = ‖iteratedFDeriv ℝ 2 ψ x'‖ := by
      rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two ψ x',
        LinearIsometryEquiv.norm_map]
    rw [hnorm]
    exact hbd 2 le_rfl x'
  have hψ_hold2 : ∀ a b,
      ‖fderiv ℝ (fderiv ℝ ψ) a - fderiv ℝ (fderiv ℝ ψ) b‖ ≤ M * ‖a - b‖ ^ θ :=
    fun a b ↦ by
      rw [TauCeti.norm_fderiv_fderiv_sub]
      exact hhold hθ a b
  obtain ⟨Φ₀, hΦ₀_zero, hΦ₀_cd2, hΦ₀_hold2, hconormal_Φ₀, hcoerc_Φ₀,
      hF_vert_zero, hF_deriv_0⟩ :=
    exists_conormal_rigid_map hθ hM hψ_0 hψ_cd2 hψ_bd2 hψ_hold2
  let Φ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun y ↦ C.fromCoord (Φ₀ y)
  have hΦ_eq : Φ = fun y ↦ C.center + C.rotation.symm (Φ₀ y) :=
    funext fun y ↦ C.fromCoord_apply (Φ₀ y)
  have hΦ_zero : Φ 0 = z := by
    rw [hΦ_eq]
    simp [hΦ₀_zero, hcent]
  have hΦ_cd2 : ContDiff ℝ 2 Φ := by
    rw [hΦ_eq]
    exact contDiff_const.add (C.rotation.symm.toContinuousLinearMap.contDiff.comp hΦ₀_cd2)
  have hΦ_fderiv : ∀ y, fderiv ℝ Φ y =
      C.rotation.symm.toContinuousLinearMap.comp (fderiv ℝ Φ₀ y) := fun y ↦ by
    rw [hΦ_eq]
    have hd := (hasFDerivAt_const C.center y).fun_add
      (C.rotation.symm.toContinuousLinearMap.hasFDerivAt.comp y
        (hΦ₀_cd2.differentiable (by norm_num) y).hasFDerivAt)
    have hdeq : HasFDerivAt (fun y ↦ C.center + C.rotation.symm (Φ₀ y))
        ((0 : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) +
          C.rotation.symm.toContinuousLinearMap.comp (fderiv ℝ Φ₀ y)) y :=
      hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    simpa only [zero_add] using hdeq.fderiv
  have hΦ_hold2 : ∃ CΦ : ℝ, 0 ≤ CΦ ∧ ∀ y₁ y₂,
      ‖fderiv ℝ (fderiv ℝ Φ) y₁ - fderiv ℝ (fderiv ℝ Φ) y₂‖ ≤
        CΦ * ‖y₁ - y₂‖ ^ θ := by
    obtain ⟨C₀, hC₀_nn, hC₀⟩ := hΦ₀_hold2
    let postQ :
        (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ]
        (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) :=
      ContinuousLinearMap.compL ℝ _ _ _ C.rotation.symm.toContinuousLinearMap
    have hfd2 : ∀ y,
        fderiv ℝ (fderiv ℝ Φ) y = postQ.comp (fderiv ℝ (fderiv ℝ Φ₀) y) := fun y ↦ by
      rw [show fderiv ℝ Φ = fun x ↦ postQ (fderiv ℝ Φ₀ x) from funext hΦ_fderiv]
      exact (postQ.hasFDerivAt.comp y
        ((hΦ₀_cd2.fderiv_right (by norm_num)).differentiable one_ne_zero y).hasFDerivAt).fderiv
    refine ⟨‖postQ‖ * C₀, mul_nonneg (norm_nonneg _) hC₀_nn, fun y₁ y₂ ↦ ?_⟩
    rw [hfd2 y₁, hfd2 y₂, ← ContinuousLinearMap.comp_sub]
    calc ‖postQ.comp (fderiv ℝ (fderiv ℝ Φ₀) y₁ - fderiv ℝ (fderiv ℝ Φ₀) y₂)‖
        ≤ ‖postQ‖ *
            ‖fderiv ℝ (fderiv ℝ Φ₀) y₁ - fderiv ℝ (fderiv ℝ Φ₀) y₂‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖postQ‖ * (C₀ * ‖y₁ - y₂‖ ^ θ) :=
          mul_le_mul_of_nonneg_left (hC₀ y₁ y₂) (norm_nonneg _)
      _ = ‖postQ‖ * C₀ * ‖y₁ - y₂‖ ^ θ := by ring
  have hconormal_Φ : ∀ y, verticalCoord y = 0 → ∀ i : Fin m,
      ⟪fderiv ℝ Φ y (EuclideanSpace.single i.castSucc 1),
        fderiv ℝ Φ y (eLast m)⟫_ℝ = 0 := by
    intro y hy i
    rw [hΦ_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change ⟪C.rotation.symm _, C.rotation.symm _⟫_ℝ = 0
    rw [C.rotation.symm.inner_map_map]
    exact hconormal_Φ₀ y hy i
  have hcoerc_0 : ∀ v, ‖v‖ ≤ ‖fderiv ℝ Φ 0 v‖ := by
    intro v
    rw [hΦ_fderiv, ContinuousLinearMap.comp_apply]
    change ‖v‖ ≤ ‖C.rotation.symm (fderiv ℝ Φ₀ 0 v)‖
    rw [C.rotation.symm.norm_map]
    exact hcoerc_Φ₀ v
  have hbij_0 : Function.Bijective (fderiv ℝ Φ 0) := by
    have hinj : Function.Injective (fderiv ℝ Φ 0) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hle := hcoerc_0 v
      rw [hv, norm_zero] at hle
      exact norm_le_zero_iff.mp hle
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e0 : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    (LinearEquiv.ofBijective (fderiv ℝ Φ 0).toLinearMap hbij_0).toContinuousLinearEquiv
  have he0 : (e0 : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) =
      fderiv ℝ Φ 0 := by ext v; rfl
  obtain ⟨Θ, hΘ_coe, h0_src, -, hΘ_symm⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hΦ_cd2.contDiffOn isOpen_univ (mem_univ 0)
      one_le_two he0
  have hfd_cont : Continuous (fderiv ℝ Φ) := hΦ_cd2.continuous_fderiv (by norm_num)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ : ∃ δ₁ > 0,
      ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) δ₁,
      ‖fderiv ℝ Φ y - fderiv ℝ Φ 0‖ ≤ 1 / 2 := by
    obtain ⟨ε, hε, hball⟩ :=
      Metric.continuousAt_iff.mp hfd_cont.continuousAt (1 / 2) (by norm_num)
    refine ⟨ε / 2, by linarith, fun y hy ↦ ?_⟩
    have hyb : dist y 0 < ε := lt_of_le_of_lt (mem_closedBall.mp hy) (by linarith)
    exact (dist_eq_norm (fderiv ℝ Φ y) (fderiv ℝ Φ 0) ▸ hball hyb).le
  have hdet0_pos : 0 < |(fderiv ℝ Φ 0).det| := by
    have hdet_ne : (fderiv ℝ Φ 0).det ≠ 0 := by
      have hu_lin : IsUnit (fderiv ℝ Φ 0).toLinearMap :=
        (Module.End.isUnit_iff _).mpr hbij_0
      exact ((LinearMap.isUnit_iff_isUnit_det _).mp hu_lin).ne_zero
    exact abs_pos.mpr hdet_ne
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ : ∃ δ₂ > 0,
      ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) δ₂,
      |(fderiv ℝ Φ 0).det| / 2 ≤ |(fderiv ℝ Φ y).det| := by
    have hdet_cont : Continuous (fun y ↦ |(fderiv ℝ Φ y).det|) :=
      continuous_abs.comp (ContinuousLinearMap.continuous_det.comp hfd_cont)
    obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.mp hdet_cont.continuousAt
      (|(fderiv ℝ Φ 0).det| / 2) (half_pos hdet0_pos)
    refine ⟨ε / 2, by linarith, fun y hy ↦ ?_⟩
    have hyb : dist y 0 < ε := lt_of_le_of_lt (mem_closedBall.mp hy) (by linarith)
    have hdist := hball hyb
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ : ∃ δ₃ > 0,
      closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) δ₃ ⊆ Θ.source := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp Θ.open_source 0 h0_src
    exact ⟨ε / 2, by linarith, (closedBall_subset_ball (by linarith)).trans hball⟩
  obtain ⟨δ₄, hδ₄_pos, hδ₄⟩ : ∃ δ₄ > 0,
      ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) δ₄,
        Φ₀ y ∈ boundaryCylinder (m + 1) r₀ M := by
    have hcyl_eq : boundaryCylinder (m + 1) r₀ M =
        {b : EuclideanSpace ℝ (Fin (m + 1)) | ‖tangentialCLM m b‖ < r₀} ∩
          {b : EuclideanSpace ℝ (Fin (m + 1)) | |verticalCoord b| < (2 * M + 2) * r₀} := by
      ext b
      simp [mem_boundaryCylinder, tangentialCLM_apply]
    have hcyl_open : IsOpen (boundaryCylinder (m + 1) r₀ M) := by
      rw [hcyl_eq]
      exact (isOpen_lt ((tangentialCLM m).continuous.norm) continuous_const).inter
        (isOpen_lt (continuous_abs.comp (continuous_verticalCoord (m + 1))) continuous_const)
    have h0_cyl : Φ₀ 0 ∈ boundaryCylinder (m + 1) r₀ M := by
      rw [hΦ₀_zero, mem_boundaryCylinder]
      have ht0 : tangentialCoord (0 : EuclideanSpace ℝ (Fin (m + 1))) = 0 := by ext i; simp
      have hv0 : verticalCoord (0 : EuclideanSpace ℝ (Fin (m + 1))) = 0 := by simp
      rw [ht0, hv0, norm_zero, abs_zero]
      exact ⟨hr₀, by positivity⟩
    have hpre_open : IsOpen (Φ₀ ⁻¹' boundaryCylinder (m + 1) r₀ M) :=
      hcyl_open.preimage hΦ₀_cd2.continuous
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpre_open 0 h0_cyl
    exact ⟨ε / 2, by linarith, fun y hy ↦ hball ((closedBall_subset_ball (by linarith)) hy)⟩
  let F : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun y ↦ verticalCoord (Φ₀ y) - ψ (tangentialCLM m (Φ₀ y))
  have hF_cd1 : ContDiff ℝ 1 F := by
    have hF_eq : F = fun y ↦ verticalCLM m (Φ₀ y) - ψ (tangentialCLM m (Φ₀ y)) :=
      funext fun y ↦ by simp [F, verticalCLM_apply]
    rw [hF_eq]
    exact ((verticalCLM m).contDiff.comp (hΦ₀_cd2.of_le one_le_two)).sub
      ((hψ_cd2.of_le one_le_two).comp
        ((tangentialCLM m).contDiff.comp (hΦ₀_cd2.of_le one_le_two)))
  obtain ⟨δ₅, hδ₅_pos, hδ₅⟩ : ∃ δ₅ > 0,
      ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) δ₅,
        1 / 2 ≤ fderiv ℝ F y (eLast m) := by
    have hcont : Continuous (fun y ↦ fderiv ℝ F y (eLast m)) :=
      (hF_cd1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    obtain ⟨ε, hε, hball⟩ :=
      Metric.continuousAt_iff.mp hcont.continuousAt (1 / 2) (by norm_num)
    refine ⟨ε / 2, by linarith, fun y hy ↦ ?_⟩
    have hyb : dist y 0 < ε := lt_of_le_of_lt (mem_closedBall.mp hy) (by linarith)
    have hdist := hball hyb
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  set r_c : ℝ := min (min (min δ₁ δ₂) (min δ₃ δ₄)) δ₅
  have hr_c_pos : 0 < r_c :=
    lt_min (lt_min (lt_min hδ₁_pos hδ₂_pos) (lt_min hδ₃_pos hδ₄_pos)) hδ₅_pos
  have hr_le₁ : r_c ≤ δ₁ :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hr_le₂ : r_c ≤ δ₂ :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hr_le₃ : r_c ≤ δ₃ :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hr_le₄ : r_c ≤ δ₄ :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hr_le₅ : r_c ≤ δ₅ := min_le_right _ _
  -- Sign equivalence for `F(y)` on `closedBall 0 r_c` via 1D MVT along `s ↦ (y', s)`.
  have hF_sign : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r_c,
      (0 < F y ↔ 0 < verticalCoord y) ∧ (F y = 0 ↔ verticalCoord y = 0) := by
    intro y hy
    let γ : ℝ → EuclideanSpace ℝ (Fin (m + 1)) :=
      fun s ↦ tangentialEmbedCLM m (tangentialCLM m y) + s • eLast m
    have hγ_t : γ (verticalCoord y) = y := by
      dsimp only [γ]
      rw [← euclideanSplitJoin_eq_add_smul m, tangentialCLM_apply,
        euclideanSplitJoin_tangentialCoord_verticalCoord]
    have hγ_0_vert : verticalCoord (γ 0) = 0 := by simp [γ]
    have hFγ_0 : F (γ 0) = 0 := hF_vert_zero (γ 0) hγ_0_vert
    have hγ_deriv : ∀ s, HasDerivAt (F ∘ γ) (fderiv ℝ F (γ s) (eLast m)) s := fun s ↦ by
      have hdγ : HasDerivAt γ (eLast m) s := by
        have h1 : HasDerivAt (fun t : ℝ ↦
            tangentialEmbedCLM m (tangentialCLM m y) + t • eLast m)
            (0 + (1 : ℝ) • eLast m) s :=
          (hasDerivAt_const s (tangentialEmbedCLM m (tangentialCLM m y))).fun_add
            ((hasDerivAt_id' s).smul_const (eLast m))
        simpa only [zero_add, one_smul] using h1
      exact (hF_cd1.differentiable one_ne_zero (γ s)).hasFDerivAt.comp_hasDerivAt s hdγ
    have hγ_in_δ₅ :
        ∀ s, |s| ≤ |verticalCoord y| → γ s ∈ closedBall 0 δ₅ := fun s hs ↦ by
      rw [mem_closedBall_zero_iff] at hy ⊢
      have hsq_s : ‖γ s‖ ^ 2 = ‖tangentialCLM m y‖ ^ 2 + s ^ 2 := by
        dsimp only [γ]
        rw [← euclideanSplitJoin_eq_add_smul m, norm_sq_euclideanSplitJoin (Nat.succ_pos m)]
      have hsq_y : ‖y‖ ^ 2 = ‖tangentialCLM m y‖ ^ 2 + verticalCoord y ^ 2 := by
        conv_lhs => rw [← euclideanSplitJoin_tangentialCoord_verticalCoord y]
        rw [tangentialCLM_apply]
        exact norm_sq_euclideanSplitJoin (Nat.succ_pos m) _ _
      have hs_sq : s ^ 2 ≤ verticalCoord y ^ 2 := sq_le_sq.mpr hs
      have hle_y : ‖γ s‖ ≤ ‖y‖ := by nlinarith [norm_nonneg (γ s), norm_nonneg y]
      exact hle_y.trans (hy.trans hr_le₅)
    have hFγ_cont : Continuous (F ∘ γ) :=
      hF_cd1.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hpos_imp : 0 < verticalCoord y → 0 < F y := fun ht ↦ by
      have hmono := exists_hasDerivAt_eq_slope (F ∘ γ)
        (fun s ↦ fderiv ℝ F (γ s) (eLast m)) ht hFγ_cont.continuousOn
        (fun s _ ↦ hγ_deriv s)
      obtain ⟨c, ⟨hc0, hct⟩, hslope⟩ := hmono
      have hc_in : γ c ∈ closedBall 0 δ₅ := hγ_in_δ₅ c (by
        rw [abs_of_pos hc0, abs_of_pos ht]; exact hct.le)
      have hge : 1 / 2 ≤ fderiv ℝ F (γ c) (eLast m) := hδ₅ (γ c) hc_in
      rw [Function.comp_apply, Function.comp_apply, hγ_t, hFγ_0, sub_zero, sub_zero] at hslope
      have hdiv : 1 / 2 ≤ F y / verticalCoord y := hslope ▸ hge
      have hmul := (le_div_iff₀ ht).mp hdiv
      linarith
    have hneg_imp : verticalCoord y < 0 → F y < 0 := fun ht ↦ by
      have hmono := exists_hasDerivAt_eq_slope (F ∘ γ)
        (fun s ↦ fderiv ℝ F (γ s) (eLast m)) ht hFγ_cont.continuousOn
        (fun s _ ↦ hγ_deriv s)
      obtain ⟨c, ⟨hct, hc0⟩, hslope⟩ := hmono
      have hc_in : γ c ∈ closedBall 0 δ₅ := hγ_in_δ₅ c (by
        rw [abs_of_neg hc0, abs_of_neg ht]; linarith)
      have hge : 1 / 2 ≤ fderiv ℝ F (γ c) (eLast m) := hδ₅ (γ c) hc_in
      rw [Function.comp_apply, Function.comp_apply, hγ_t, hFγ_0, zero_sub, zero_sub,
        neg_div_neg_eq] at hslope
      have hdiv : 1 / 2 ≤ F y / verticalCoord y := hslope ▸ hge
      have hpos_neg : 0 < -verticalCoord y := neg_pos.mpr ht
      have hdiv' : 1 / 2 ≤ (-F y) / (-verticalCoord y) := by rwa [neg_div_neg_eq]
      have hmul := (le_div_iff₀ hpos_neg).mp hdiv'
      linarith
    refine ⟨⟨fun hFpos ↦ ?_, hpos_imp⟩,
      ⟨fun hFz ↦ ?_, fun hyz ↦ hF_vert_zero y hyz⟩⟩
    · rcases lt_trichotomy (verticalCoord y) 0 with hlt | heq | hgt
      · linarith [hneg_imp hlt]
      · linarith [hF_vert_zero y heq]
      · exact hgt
    · rcases lt_trichotomy (verticalCoord y) 0 with hlt | heq | hgt
      · linarith [hneg_imp hlt]
      · exact heq
      · linarith [hpos_imp hgt]
  obtain ⟨hmatch_dom, hmatch_fr⟩ := BoundaryGraphChart.matchesCylinder_iff.mp hmatch
  -- Assemble the `ConormalChart`!
  refine ⟨{
    map := Φ
    homeomorph := Θ
    coe_homeomorph := hΘ_coe
    radius := r_c
    radius_pos := hr_c_pos
    closedBall_subset_source := (closedBall_subset_closedBall hr_le₃).trans hδ₃
    map_zero := hΦ_zero
    contDiff_map := hΦ_cd2
    holder_fderiv_fderiv_map := hΦ_hold2
    contDiffOn_symm := hΘ_symm
    mem_domain_iff := fun y hy ↦ by
      have hcyl : Φ₀ y ∈ boundaryCylinder (m + 1) r₀ M :=
        hδ₄ y (closedBall_subset_closedBall hr_le₄ hy)
      have hiff : Φ y ∈ Ω ↔ ψ (tangentialCLM m (Φ₀ y)) < verticalCoord (Φ₀ y) := by
        have h1 : Φ₀ y ∈ C.toCoord '' Ω ∩ boundaryCylinder (m + 1) r₀ M ↔
            Φ₀ y ∈ {w | w ∈ boundaryCylinder (m + 1) r₀ M ∧
              C.profile (tangentialCoord w) < verticalCoord w} := by
          rw [hmatch_dom]
        simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq] at h1
        rw [tangentialCLM_apply]
        exact ⟨fun hΩy ↦ (h1.mp ⟨hΩy, hcyl⟩).2, fun hlt ↦ (h1.mpr ⟨hcyl, hlt⟩).1⟩
      rw [hiff, ← sub_pos]
      exact (hF_sign y hy).1
    mem_frontier_iff := fun y hy ↦ by
      have hcyl : Φ₀ y ∈ boundaryCylinder (m + 1) r₀ M :=
        hδ₄ y (closedBall_subset_closedBall hr_le₄ hy)
      have hiff :
          Φ y ∈ frontier Ω ↔ verticalCoord (Φ₀ y) = ψ (tangentialCLM m (Φ₀ y)) := by
        have h2 : Φ₀ y ∈ C.toCoord '' frontier Ω ∩ boundaryCylinder (m + 1) r₀ M ↔
            Φ₀ y ∈ {w | w ∈ boundaryCylinder (m + 1) r₀ M ∧
              verticalCoord w = C.profile (tangentialCoord w)} := by
          rw [hmatch_fr]
        simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq] at h2
        rw [tangentialCLM_apply]
        exact ⟨fun hfr ↦ (h2.mp ⟨hfr, hcyl⟩).2, fun heq ↦ (h2.mpr ⟨hcyl, heq⟩).1⟩
      rw [hiff, ← sub_eq_zero]
      exact (hF_sign y hy).2
    det_lower := ⟨|(fderiv ℝ Φ 0).det| / 2, half_pos hdet0_pos,
      fun y hy ↦ hδ₂ y (closedBall_subset_closedBall hr_le₂ hy)⟩
    fderiv_upper := ⟨‖fderiv ℝ Φ 0‖ + 1, by positivity, fun y hy ↦ by
      have hsub := hδ₁ y (closedBall_subset_closedBall hr_le₁ hy)
      calc ‖fderiv ℝ Φ y‖
          = ‖fderiv ℝ Φ 0 + (fderiv ℝ Φ y - fderiv ℝ Φ 0)‖ := by abel_nf
        _ ≤ ‖fderiv ℝ Φ 0‖ + ‖fderiv ℝ Φ y - fderiv ℝ Φ 0‖ := norm_add_le _ _
        _ ≤ ‖fderiv ℝ Φ 0‖ + 1 := by linarith⟩
    fderiv_lower := ⟨2, by norm_num, fun y hy v ↦ by
      have hsub := hδ₁ y (closedBall_subset_closedBall hr_le₁ hy)
      have hdiff : ‖(fderiv ℝ Φ y - fderiv ℝ Φ 0) v‖ ≤ 1 / 2 * ‖v‖ :=
        ((fderiv ℝ Φ y - fderiv ℝ Φ 0).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right hsub (norm_nonneg v))
      have htri : ‖fderiv ℝ Φ 0 v‖ ≤
          ‖fderiv ℝ Φ y v‖ + ‖(fderiv ℝ Φ y - fderiv ℝ Φ 0) v‖ := by
        calc ‖fderiv ℝ Φ 0 v‖
            = ‖fderiv ℝ Φ y v - (fderiv ℝ Φ y - fderiv ℝ Φ 0) v‖ := by
              simp [sub_apply]
          _ ≤ ‖fderiv ℝ Φ y v‖ + ‖(fderiv ℝ Φ y - fderiv ℝ Φ 0) v‖ :=
              norm_sub_le _ _
      linarith [hcoerc_0 v]⟩
    conormal_orthog := hconormal_Φ
  }⟩

end ConormalChartDef

/-! ### Pulled-Back Coefficient Properties and $C^{1,\theta}$ / $C^{2,\theta}$ Regularity -/

section ConormalChartProperties

variable {m : ℕ} {θ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
  {z : EuclideanSpace ℝ (Fin (m + 1))} (χ : ConormalChart m θ Ω z)

/-- At every point of $\overline{B(0, r)}$, `fderiv ℝ χ.map y` has nonzero determinant and is
invertible. -/
theorem ConormalChart.det_ne_zero_of_mem_closedBall
    {y : EuclideanSpace ℝ (Fin (m + 1))}
    (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius) :
    (fderiv ℝ χ.map y).det ≠ 0 := by
  obtain ⟨c₀, hc₀, hdet⟩ := χ.det_lower
  exact abs_pos.mp (hc₀.trans_le (hdet y hy))

/-- At every point of $\overline{B(0, r)}$, `fderiv ℝ χ.map y` is invertible. -/
theorem ConormalChart.isInvertible_fderiv_of_mem_closedBall
    {y : EuclideanSpace ℝ (Fin (m + 1))}
    (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius) :
    (fderiv ℝ χ.map y).IsInvertible := by
  have hdet := χ.det_ne_zero_of_mem_closedBall hy
  have hbij : Function.Bijective (fderiv ℝ χ.map y) :=
    (Module.End.isUnit_iff _).mp ((LinearMap.isUnit_iff_isUnit_det _).mpr hdet.isUnit)
  exact ⟨(LinearEquiv.ofBijective (fderiv ℝ χ.map y).toLinearMap hbij).toContinuousLinearEquiv,
    by ext v; rfl⟩

/-- Symmetry of the pulled-back principal matrix `pullbackPrincipal χ.map (fun _ ↦ 1) y`. -/
theorem ConormalChart.pullbackPrincipal_isSymm (y : EuclideanSpace ℝ (Fin (m + 1))) :
    (pullbackPrincipal χ.map
      (fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) y).IsSymm := by
  rw [Matrix.IsSymm, pullbackPrincipal_apply, Matrix.transpose_smul, Matrix.mul_one,
    Matrix.transpose_mul, Matrix.transpose_transpose]

/-- **Conormal vanishing of mixed entries on the flat boundary $\{y_m = 0\}$**: for every
$y \in \overline{B(0, r)}$ with $y_m = 0$ and every tangential index $i < m$, both mixed entries
$A_{i,m}(y)$ and $A_{m,i}(y)$ of $A = \mathrm{pullbackPrincipal}(\Phi, I)$ vanish. -/
theorem ConormalChart.pullbackPrincipal_conormal_zero
    {y : EuclideanSpace ℝ (Fin (m + 1))}
    (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius)
    (hy0 : verticalCoord y = 0) (i : Fin m) :
    pullbackPrincipal χ.map (fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) y
        i.castSucc (Fin.last m) = 0 ∧
      pullbackPrincipal χ.map (fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) y
        (Fin.last m) i.castSucc = 0 := by
  set L := fderiv ℝ χ.map y
  have hdet0 : L.det ≠ 0 := χ.det_ne_zero_of_mem_closedBall hy
  obtain ⟨L', hL'_pos, hL'⟩ := χ.fderiv_lower
  have hunit : IsUnit L := ContinuousLinearMap.isUnit_iff_bijective.mpr <|
    (Module.End.isUnit_iff _).mp ((LinearMap.isUnit_iff_isUnit_det _).mpr hdet0.isUnit)
  -- Step 1: `L† (L e_m) = ‖L e_m‖² • e_m`.
  have hLe_ne : L (eLast m) ≠ 0 := by
    intro h0
    have hle := hL' y hy (eLast m)
    rw [h0, norm_zero, mul_zero, norm_eLast] at hle
    linarith
  have hnorm_pos : 0 < ‖L (eLast m)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hLe_ne)
  have hadj_eLast : L.adjoint (L (eLast m)) = (‖L (eLast m)‖ ^ 2) • eLast m := by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, inner_smul_left]
    conv_lhs => rw [eq_sum_tangential_add_vertical m v]
    conv_rhs => rw [eq_sum_tangential_add_vertical m v]
    rw [map_add, map_sum, inner_add_right, inner_sum, inner_add_right, inner_sum]
    have htan_l : ∑ k : Fin m,
        ⟪L (eLast m),
          L (v k.castSucc • tangentialEmbedCLM m (EuclideanSpace.single k 1))⟫_ℝ = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [map_smul, inner_smul_right, tangentialEmbedCLM_single, real_inner_comm,
          χ.conormal_orthog y hy0 k, mul_zero]
    have htan_r : ∑ k : Fin m,
        ⟪eLast m, v k.castSucc • tangentialEmbedCLM m (EuclideanSpace.single k 1)⟫_ℝ = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [inner_smul_right, tangentialEmbedCLM_single]
        have hne : k.castSucc ≠ Fin.last m := fun h ↦ by
          have hv := congrArg Fin.val h
          simp only [Fin.val_castSucc, Fin.val_last] at hv
          omega
        simp [eLast_def, EuclideanSpace.inner_single_left, EuclideanSpace.single, hne]
    rw [htan_l, htan_r, zero_add, zero_add, map_smul, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_eLast]
    simp only [starRingEnd_apply, star_trivial, one_pow, mul_one]
    ring
  -- Step 2: `ξ = ‖L e_m‖⁻² • (L e_m)` satisfies `L† ξ = e_m`.
  let ξ : EuclideanSpace ℝ (Fin (m + 1)) := (‖L (eLast m)‖ ^ 2)⁻¹ • L (eLast m)
  have hξ : L.adjoint ξ = eLast m := by
    simp only [ξ, map_smul, hadj_eLast, smul_smul, inv_mul_cancel₀ hnorm_pos.ne', one_smul]
  -- Step 3: Pick `η` with `L† η = e_i`, and compute `⟪η, ξ⟫ = 0`.
  obtain ⟨η, hη, -⟩ := L.exists_adjoint_apply_eq_and_norm_le hunit hL'_pos.le (hL' y hy)
    (EuclideanSpace.single i.castSucc 1)
  have hηξ : ⟪η, ξ⟫_ℝ = 0 := by
    have hne : i.castSucc ≠ Fin.last m := fun h ↦ by
      have hv := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_last] at hv
      omega
    calc ⟪η, ξ⟫_ℝ = (‖L (eLast m)‖ ^ 2)⁻¹ * ⟪η, L (eLast m)⟫_ℝ := by
          simp [ξ, inner_smul_right]
      _ = (‖L (eLast m)‖ ^ 2)⁻¹ * ⟪L.adjoint η, eLast m⟫_ℝ := by
          rw [ContinuousLinearMap.adjoint_inner_left]
      _ = (‖L (eLast m)‖ ^ 2)⁻¹ * ⟪EuclideanSpace.single i.castSucc 1, eLast m⟫_ℝ := by
          rw [hη]
      _ = 0 := by
          simp [eLast_def, EuclideanSpace.inner_single_left, EuclideanSpace.single, hne]
  -- Step 4: Evaluate `matrixBilinearForm` at `(e_i, e_m)`.
  have hbilin := matrixBilinearForm_pullbackPrincipal
    (fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) hdet0 η ξ
  rw [hη, hξ] at hbilin
  have h1_bilin : matrixBilinearForm (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) η ξ = 0 := by
    rw [matrixBilinearForm_apply, Matrix.one_mulVec]
    have hdot : η.ofLp ⬝ᵥ ξ.ofLp = ⟪ξ, η⟫_ℝ := by
      simp [EuclideanSpace.inner_eq_star_dotProduct]
    rw [hdot, real_inner_comm]
    exact hηξ
  rw [h1_bilin, mul_zero] at hbilin
  have hentry : pullbackPrincipal χ.map
        (fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) y i.castSucc (Fin.last m) =
      matrixBilinearForm
        (pullbackPrincipal χ.map (fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) y)
        (EuclideanSpace.single i.castSucc 1) (eLast m) := by
    rw [matrixBilinearForm_apply, eLast_def]
    simp [dotProduct, Matrix.mulVec, EuclideanSpace.single]
  have h_im : pullbackPrincipal χ.map
      (fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) y i.castSucc (Fin.last m) = 0 :=
    hentry.trans hbilin
  have h_mi : pullbackPrincipal χ.map
      (fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) y (Fin.last m) i.castSucc = 0 := by
    have hsym := congrFun (congrFun (χ.pullbackPrincipal_isSymm y).eq i.castSucc) (Fin.last m)
    simpa [Matrix.transpose_apply, h_im] using hsym
  exact ⟨h_im, h_mi⟩

/-- Uniform ellipticity of `pullbackPrincipal χ.map (fun _ ↦ 1)` on $\overline{B(0, r)}$. -/
theorem ConormalChart.uniformlyEllipticOn_pullbackPrincipal :
    ∃ lam_A Lam_A : ℝ, UniformlyEllipticOn
      (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius)
      (pullbackPrincipal χ.map (fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)))
      lam_A Lam_A := by
  obtain ⟨c₀, hc₀, hdet⟩ := χ.det_lower
  obtain ⟨L, -, hL⟩ := χ.fderiv_upper
  obtain ⟨L', -, hL'⟩ := χ.fderiv_lower
  have h1_ell : UniformlyEllipticOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1))))
      (fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) 1 1 := by
    rw [uniformlyEllipticOn_iff]
    refine ⟨zero_lt_one, le_rfl, fun _ _ ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩
    · rw [one_mul, Matrix.toQuadraticForm'_apply, Matrix.one_mulVec,
        ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    · rw [one_mul, Matrix.one_mulVec]
      have h := abs_real_inner_le_norm ξ η
      rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, mul_comm] at h
  exact ⟨_, _, h1_ell.pullbackPrincipal (mapsTo_univ _ _)
    (nonempty_closedBall.mpr χ.radius_pos.le) hL hL' hc₀ hdet⟩

/-- There exists an open ball `ball 0 R` strictly containing `closedBall 0 χ.radius` on which
`fderiv ℝ χ.map` is everywhere invertible (`det ≠ 0`). -/
private theorem ConormalChart.exists_open_ball_det_ne_zero :
    ∃ R : ℝ, χ.radius < R ∧
      closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R ⊆ χ.homeomorph.source ∧
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, (fderiv ℝ χ.map y).det ≠ 0 := by
  let U : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    χ.homeomorph.source ∩ {y | (fderiv ℝ χ.map y).det ≠ 0}
  have hU_open : IsOpen U :=
    χ.homeomorph.open_source.inter
      (isOpen_ne.preimage (ContinuousLinearMap.continuous_det.comp
        (χ.contDiff_map.continuous_fderiv (by norm_num))))
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius ⊆ U :=
    fun y hy ↦ ⟨χ.closedBall_subset_source hy, χ.det_ne_zero_of_mem_closedBall hy⟩
  have hdist :
      ∃ δ > 0, closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (χ.radius + δ) ⊆ U := by
    obtain ⟨δ, hδ_pos, hδ⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1)))
      χ.radius).exists_thickening_subset_open hU_open hsub
    refine ⟨δ / 2, half_pos hδ_pos, fun y hy ↦ ?_⟩
    have hmem_thick :
        y ∈ thickening δ (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius) := by
      rw [Metric.mem_thickening_iff]
      by_cases hy0 : ‖y‖ ≤ χ.radius
      · exact ⟨y, mem_closedBall_zero_iff.mpr hy0, by simpa using hδ_pos⟩
      · push Not at hy0
        have hy_pos : 0 < ‖y‖ := χ.radius_pos.trans hy0
        let p := (χ.radius / ‖y‖) • y
        refine ⟨p, ?_, ?_⟩
        · rw [mem_closedBall_zero_iff, norm_smul,
            Real.norm_of_nonneg (div_nonneg χ.radius_pos.le hy_pos.le),
            div_mul_cancel₀ _ hy_pos.ne']
        · rw [dist_eq_norm]
          have hdiff : y - p = (1 - χ.radius / ‖y‖) • y := by
            dsimp only [p]; rw [sub_smul, one_smul]
          rw [hdiff, norm_smul, Real.norm_of_nonneg (by
            rw [sub_nonneg, div_le_one hy_pos]; exact hy0.le), sub_mul, one_mul,
            div_mul_cancel₀ _ hy_pos.ne']
          rw [mem_closedBall_zero_iff] at hy
          linarith
    exact hδ hmem_thick
  obtain ⟨δ, hδ_pos, hδ⟩ := hdist
  exact ⟨χ.radius + δ, by linarith, fun y hy ↦ (hδ hy).1,
    fun y hy ↦ (hδ (ball_subset_closedBall hy)).2⟩

/-- $C^{1,\theta}$ regularity of the inverse Jacobian family `y ↦ (fderiv ℝ χ.map y).inverse`
on an open neighborhood of $\overline{B(0, r)}$ (for $0 \le \theta \le 1$). -/
theorem ConormalChart.contDiffOn_and_holder_fderiv_inverse (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∃ R : ℝ, χ.radius < R ∧
      ContDiffOn ℝ 1 (fun y ↦ (fderiv ℝ χ.map y).inverse)
        (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R) ∧
      ∃ C : ℝ≥0, HolderOnWith C θ.toNNReal
        (fderiv ℝ (fun y ↦ (fderiv ℝ χ.map y).inverse))
        (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius) := by
  obtain ⟨R, hR, -, hdet⟩ := χ.exists_open_ball_det_ne_zero
  have hinv_ball : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
      (fderiv ℝ χ.map y).IsInvertible := fun y hy ↦ by
    have hbij : Function.Bijective (fderiv ℝ χ.map y) :=
      (Module.End.isUnit_iff _).mp ((LinearMap.isUnit_iff_isUnit_det _).mpr (hdet y hy).isUnit)
    exact ⟨(LinearEquiv.ofBijective (fderiv ℝ χ.map y).toLinearMap hbij)
      |>.toContinuousLinearEquiv, by ext v; rfl⟩
  have hfd_cd1 : ContDiff ℝ 1 (fderiv ℝ χ.map) := χ.contDiff_map.fderiv_right (by norm_num)
  have hinv_cd1 : ContDiffOn ℝ 1 (fun y ↦ (fderiv ℝ χ.map y).inverse)
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R) :=
    hfd_cd1.contDiffOn.clm_inverse hinv_ball
  refine ⟨R, hR, hinv_cd1, ?_⟩
  set K := closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius
  have hKR : K ⊆ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R := closedBall_subset_ball hR
  have hK_comp : IsCompact K := isCompact_closedBall 0 χ.radius
  have hK_bdd : Bornology.IsBounded K := isBounded_closedBall
  -- `y ↦ (fderiv ℝ χ.map y).inverse` is Lipschitz, hence `θ`-Hölder and bounded on `K`.
  obtain ⟨L_inv, hL_inv⟩ := exists_lipschitzOnWith_of_contDiffOn_convex_isCompact hinv_cd1
    isOpen_ball hK_comp (convex_closedBall 0 χ.radius) hKR
  obtain ⟨C_inv, hC_inv⟩ := holderOnWith_of_lipschitzOnWith hL_inv hK_bdd
    (by exact_mod_cast Real.toNNReal_le_one.mpr hθ1)
  obtain ⟨M_inv, hM_inv⟩ :=
    hK_comp.exists_bound_of_continuousOn (hinv_cd1.continuousOn.mono hKR)
  -- `fderiv ℝ (fderiv ℝ χ.map)` is bounded and `θ`-Hölder on `K`.
  obtain ⟨M_f2, hM_f2⟩ := hK_comp.exists_bound_of_continuousOn
    (hfd_cd1.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨C_f2, hC_f2_nn, hC_f2⟩ := χ.holder_fderiv_fderiv_map
  have hf2_hold : HolderOnWith C_f2.toNNReal θ.toNNReal (fderiv ℝ (fderiv ℝ χ.map)) K :=
    holderOnWith_of_norm_sub_le hC_f2_nn fun x _ y _ ↦ by
      simpa only [Real.coe_toNNReal _ hθ0] using hC_f2 x y
  -- Express `fderiv ℝ (fun y ↦ (fderiv ℝ χ.map y).inverse)` bilinearly on `K`.
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let rightCompL : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ E E E).flip
  let B_right :
      (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) (E →L[ℝ] E)).comp rightCompL
  let B_left :
      (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) (E →L[ℝ] E)).comp
      (ContinuousLinearMap.compL ℝ E E E)
  have hmid_hold : ∃ C_m : ℝ≥0, HolderOnWith C_m θ.toNNReal
      (fun y ↦ B_right (fderiv ℝ χ.map y).inverse (fderiv ℝ (fderiv ℝ χ.map) y)) K :=
    holderOnWith_bilinear B_right hM_inv hC_inv hM_f2 hf2_hold
  obtain ⟨C_m, hC_m⟩ := hmid_hold
  have hmid_bd : ∃ M_m : ℝ, ∀ y ∈ K,
      ‖B_right (fderiv ℝ χ.map y).inverse (fderiv ℝ (fderiv ℝ χ.map) y)‖ ≤ M_m := by
    refine ⟨‖B_right‖ * max M_inv 0 * max M_f2 0, fun y hy ↦ ?_⟩
    calc ‖B_right (fderiv ℝ χ.map y).inverse (fderiv ℝ (fderiv ℝ χ.map) y)‖
        ≤ ‖B_right (fderiv ℝ χ.map y).inverse‖ * ‖fderiv ℝ (fderiv ℝ χ.map) y‖ :=
          (B_right _).le_opNorm _
      _ ≤ (‖B_right‖ * ‖(fderiv ℝ χ.map y).inverse‖) *
            ‖fderiv ℝ (fderiv ℝ χ.map) y‖ :=
          mul_le_mul_of_nonneg_right (B_right.le_opNorm _) (norm_nonneg _)
      _ ≤ (‖B_right‖ * max M_inv 0) * max M_f2 0 :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left ((hM_inv y hy).trans (le_max_left _ _))
              (norm_nonneg B_right))
            ((hM_f2 y hy).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
  obtain ⟨M_m, hM_m⟩ := hmid_bd
  obtain ⟨C_tot, hC_tot⟩ := holderOnWith_bilinear B_left hM_inv hC_inv hM_m hC_m
  refine ⟨C_tot, holderOnWith_congr (holderOnWith_neg hC_tot) fun y hy ↦ ?_⟩
  ext1 v
  have hd_at := (hfd_cd1.differentiable one_ne_zero y)
  rw [hd_at.fderiv_clm_inverse (hinv_ball y (hKR hy)) v]
  simp only [neg_apply, B_left, B_right, rightCompL, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]

/-- $C^{1,\theta}$ regularity of the Jacobian density `y ↦ |(fderiv ℝ χ.map y).det|` on an open
neighborhood of $\overline{B(0, r)}$ (for $0 \le \theta \le 1$). -/
theorem ConormalChart.contDiffOn_and_holder_fderiv_abs_det (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∃ R : ℝ, χ.radius < R ∧
      ContDiffOn ℝ 1 (fun y ↦ |(fderiv ℝ χ.map y).det|)
        (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R) ∧
      ∃ C : ℝ≥0, HolderOnWith C θ.toNNReal
        (fderiv ℝ (fun y ↦ |(fderiv ℝ χ.map y).det|))
        (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius) := by
  obtain ⟨R, hR, -, hdet⟩ := χ.exists_open_ball_det_ne_zero
  have hfd_cd1 : ContDiff ℝ 1 (fderiv ℝ χ.map) := χ.contDiff_map.fderiv_right (by norm_num)
  have hdet_cd1 : ContDiff ℝ 1 (fun y ↦ (fderiv ℝ χ.map y).det) :=
    ContinuousLinearMap.contDiff_det.comp hfd_cd1
  have hball_conn : IsPreconnected (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R) :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R).isPreconnected
  have hsign := forall_pos_or_forall_neg_of_continuousOn_ne_zero hball_conn
    hdet_cd1.continuous.continuousOn hdet
  set K := closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius
  have hKR : K ⊆ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R := closedBall_subset_ball hR
  have hK_comp : IsCompact K := isCompact_closedBall 0 χ.radius
  have hK_bdd : Bornology.IsBounded K := isBounded_closedBall
  -- First show `fderiv ℝ (fun y ↦ (fderiv ℝ χ.map y).det)` is `θ`-Hölder on `K`.
  have hdet_fderiv_hold : ∃ C : ℝ≥0, HolderOnWith C θ.toNNReal
      (fderiv ℝ (fun y ↦ (fderiv ℝ χ.map y).det)) K := by
    let E := EuclideanSpace ℝ (Fin (m + 1))
    let g₁ : E → (E →L[ℝ] E) →L[ℝ] ℝ := fun y ↦
      fderiv ℝ (ContinuousLinearMap.det : (E →L[ℝ] E) → ℝ) (fderiv ℝ χ.map y)
    have hdet_cd2 : ContDiff ℝ 2 (ContinuousLinearMap.det : (E →L[ℝ] E) → ℝ) :=
      ContinuousLinearMap.contDiff_det
    have hg₁_cd1 : ContDiff ℝ 1 g₁ :=
      (hdet_cd2.fderiv_right (by norm_num)).comp hfd_cd1
    obtain ⟨Lg₁, hLg₁⟩ := exists_lipschitzOnWith_of_contDiffOn_convex_isCompact
      hg₁_cd1.contDiffOn isOpen_univ hK_comp (convex_closedBall 0 χ.radius) (subset_univ K)
    obtain ⟨Cg₁, hCg₁⟩ := holderOnWith_of_lipschitzOnWith hLg₁ hK_bdd
      (by exact_mod_cast Real.toNNReal_le_one.mpr hθ1)
    obtain ⟨Mg₁, hMg₁⟩ :=
      hK_comp.exists_bound_of_continuousOn hg₁_cd1.continuous.continuousOn
    obtain ⟨Mf2, hMf2⟩ := hK_comp.exists_bound_of_continuousOn
      (hfd_cd1.continuous_fderiv one_ne_zero).continuousOn
    obtain ⟨Cf2, hCf2_nn, hCf2⟩ := χ.holder_fderiv_fderiv_map
    have hf2_hold : HolderOnWith Cf2.toNNReal θ.toNNReal (fderiv ℝ (fderiv ℝ χ.map)) K :=
      holderOnWith_of_norm_sub_le hCf2_nn fun x _ y _ ↦ by
        simpa only [Real.coe_toNNReal _ hθ0] using hCf2 x y
    let compB : ((E →L[ℝ] E) →L[ℝ] ℝ) →L[ℝ]
        (E →L[ℝ] E →L[ℝ] E) →L[ℝ] (E →L[ℝ] ℝ) :=
      ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) ℝ
    obtain ⟨C, hC⟩ := holderOnWith_bilinear compB hMg₁ hCg₁ hMf2 hf2_hold
    refine ⟨C, holderOnWith_congr hC fun y _ ↦ ?_⟩
    have hd_det : HasFDerivAt (ContinuousLinearMap.det : (E →L[ℝ] E) → ℝ)
        (g₁ y) (fderiv ℝ χ.map y) :=
      (hdet_cd2.differentiable (by norm_num) _).hasFDerivAt
    have hd_fd : HasFDerivAt (fderiv ℝ χ.map) (fderiv ℝ (fderiv ℝ χ.map) y) y :=
      (hfd_cd1.differentiable one_ne_zero y).hasFDerivAt
    exact (hd_det.comp y hd_fd).fderiv
  obtain ⟨Cdet, hCdet⟩ := hdet_fderiv_hold
  rcases hsign with hpos | hneg
  · have heq : EqOn (fun y ↦ |(fderiv ℝ χ.map y).det|) (fun y ↦ (fderiv ℝ χ.map y).det)
        (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R) :=
      fun y hy ↦ abs_of_pos (hpos y hy)
    refine ⟨R, hR, hdet_cd1.contDiffOn.congr heq, Cdet,
      holderOnWith_congr hCdet fun y hy ↦ ?_⟩
    exact (Filter.EventuallyEq.fderiv_eq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds (hKR hy)) heq))
  · have heq : EqOn (fun y ↦ |(fderiv ℝ χ.map y).det|)
        (fun y ↦ -((fderiv ℝ χ.map y).det))
        (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R) :=
      fun y hy ↦ abs_of_neg (hneg y hy)
    refine ⟨R, hR, hdet_cd1.neg.contDiffOn.congr heq, Cdet,
      holderOnWith_congr (holderOnWith_neg hCdet) fun y hy ↦ ?_⟩
    have h1 : fderiv ℝ (fun y ↦ |(fderiv ℝ χ.map y).det|) y =
        fderiv ℝ (fun y ↦ -(fderiv ℝ χ.map y).det) y :=
      Filter.EventuallyEq.fderiv_eq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds (hKR hy)) heq)
    rw [h1, fderiv_fun_neg]

/-- Entrywise $C^{1,\theta}$ regularity of the pulled-back principal matrix
`pullbackPrincipal χ.map (fun _ ↦ 1)` on an open neighborhood of $\overline{B(0, r)}$
(for $0 \le \theta \le 1$). -/
theorem ConormalChart.contDiffOn_and_holder_fderiv_pullbackPrincipal
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∃ R : ℝ, χ.radius < R ∧
      ∀ i j : Fin (m + 1),
        ContDiffOn ℝ 1
          (fun y ↦ pullbackPrincipal χ.map
            (fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) y i j)
          (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R) ∧
        ∃ C : ℝ≥0, HolderOnWith C θ.toNNReal
          (fderiv ℝ fun y ↦ pullbackPrincipal χ.map
            (fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) y i j)
          (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius) := by
  obtain ⟨R₁, hR₁, hinv_cd1, Cinv, hCinv⟩ :=
    χ.contDiffOn_and_holder_fderiv_inverse hθ0 hθ1
  obtain ⟨R₂, hR₂, hdet_cd1, Cdet, hCdet⟩ :=
    χ.contDiffOn_and_holder_fderiv_abs_det hθ0 hθ1
  obtain ⟨R₃, hR₃, -, hdet_ne⟩ := χ.exists_open_ball_det_ne_zero
  set R := min (min R₁ R₂) R₃
  have hR : χ.radius < R := lt_min (lt_min hR₁ hR₂) hR₃
  have hR_le₁ : R ≤ R₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hR_le₂ : R ≤ R₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hR_le₃ : R ≤ R₃ := min_le_right _ _
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let Mat := Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ
  set K := closedBall (0 : E) χ.radius
  have hKR : K ⊆ ball (0 : E) R := closedBall_subset_ball hR
  have hK_comp : IsCompact K := isCompact_closedBall 0 χ.radius
  have hK_bdd : Bornology.IsBounded K := isBounded_closedBall
  -- Entry extraction CLM `evalEntry i k L = (L e_k)_i`.
  let evalEntry (i k : Fin (m + 1)) : (E →L[ℝ] E) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp
      (ContinuousLinearMap.apply ℝ E (EuclideanSpace.single k (1 : ℝ)))
  let ent (i k : Fin (m + 1)) : E → ℝ :=
    fun y ↦ evalEntry i k (fderiv ℝ χ.map y).inverse
  let J : E → ℝ := fun y ↦ |(fderiv ℝ χ.map y).det|
  -- Scalar helper: `C¹` on `ball 0 R` implies bounded & `θ`-Hölder on `K`.
  have hsc_bd_hold : ∀ {f : E → ℝ}, ContDiffOn ℝ 1 f (ball (0 : E) R) →
      (∃ M, ∀ y ∈ K, ‖f y‖ ≤ M) ∧
        (∃ C : ℝ≥0, HolderOnWith C θ.toNNReal f K) := by
    intro f hf
    obtain ⟨L, hL⟩ := exists_lipschitzOnWith_of_contDiffOn_convex_isCompact hf isOpen_ball
      hK_comp (convex_closedBall 0 χ.radius) hKR
    exact ⟨hK_comp.exists_bound_of_continuousOn (hf.continuousOn.mono hKR),
      holderOnWith_of_lipschitzOnWith hL hK_bdd
        (by exact_mod_cast Real.toNNReal_le_one.mpr hθ1)⟩
  -- Scalar product helper: `C^{1,θ}` is closed under multiplication.
  have hmul_c1h : ∀ {f₁ f₂ : E → ℝ},
      ContDiffOn ℝ 1 f₁ (ball (0 : E) R) → ContDiffOn ℝ 1 f₂ (ball (0 : E) R) →
      (∃ C₁ : ℝ≥0, HolderOnWith C₁ θ.toNNReal (fderiv ℝ f₁) K) →
      (∃ C₂ : ℝ≥0, HolderOnWith C₂ θ.toNNReal (fderiv ℝ f₂) K) →
      ContDiffOn ℝ 1 (fun y ↦ f₁ y * f₂ y) (ball (0 : E) R) ∧
        ∃ C : ℝ≥0, HolderOnWith C θ.toNNReal (fderiv ℝ fun y ↦ f₁ y * f₂ y) K := by
    intro f₁ f₂ hf₁ hf₂ ⟨C₁', hC₁'⟩ ⟨C₂', hC₂'⟩
    refine ⟨hf₁.mul hf₂, ?_⟩
    obtain ⟨⟨M₁, hM₁⟩, ⟨C₁, hC₁⟩⟩ := hsc_bd_hold hf₁
    obtain ⟨⟨M₂, hM₂⟩, ⟨C₂, hC₂⟩⟩ := hsc_bd_hold hf₂
    obtain ⟨M₁', hM₁'⟩ := hK_comp.exists_bound_of_continuousOn
      ((hf₁.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono hKR)
    obtain ⟨M₂', hM₂'⟩ := hK_comp.exists_bound_of_continuousOn
      ((hf₂.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono hKR)
    let smulB : ℝ →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
      ContinuousLinearMap.lsmul ℝ ℝ
    obtain ⟨Ca, hCa⟩ := holderOnWith_bilinear smulB hM₁ hC₁ hM₂' hC₂'
    obtain ⟨Cb, hCb⟩ := holderOnWith_bilinear smulB hM₂ hC₂ hM₁' hC₁'
    refine ⟨Ca + Cb, holderOnWith_congr (holderOnWith_add hCa hCb) fun y hy ↦ ?_⟩
    have hd₁ : HasFDerivAt f₁ (fderiv ℝ f₁ y) y :=
      ((hf₁.differentiableOn one_ne_zero).differentiableAt
        (isOpen_ball.mem_nhds (hKR hy))).hasFDerivAt
    have hd₂ : HasFDerivAt f₂ (fderiv ℝ f₂ y) y :=
      ((hf₂.differentiableOn one_ne_zero).differentiableAt
        (isOpen_ball.mem_nhds (hKR hy))).hasFDerivAt
    exact (hd₁.mul hd₂).fderiv
  -- Finite sum helper: `C^{1,θ}` is closed under finite sums.
  have hsum_c1h : ∀ (s : Finset (Fin (m + 1))) (f : Fin (m + 1) → E → ℝ),
      (∀ k ∈ s, ContDiffOn ℝ 1 (f k) (ball (0 : E) R) ∧
        ∃ C : ℝ≥0, HolderOnWith C θ.toNNReal (fderiv ℝ (f k)) K) →
      ContDiffOn ℝ 1 (fun y ↦ ∑ k ∈ s, f k y) (ball (0 : E) R) ∧
        ∃ C : ℝ≥0, HolderOnWith C θ.toNNReal
          (fderiv ℝ fun y ↦ ∑ k ∈ s, f k y) K := by
    intro s f
    induction s using Finset.cons_induction with
    | empty =>
      intro _
      refine ⟨contDiffOn_const, 0, ?_⟩
      intro x _ y _
      simp
    | cons a s ha ih =>
      intro h
      obtain ⟨ha_cd, Ca, hCa⟩ := h a (Finset.mem_cons_self a s)
      obtain ⟨hs_cd, Cs, hCs⟩ := ih fun k hk ↦ h k (Finset.mem_cons_of_mem hk)
      refine ⟨by simpa only [Finset.sum_cons] using ha_cd.add hs_cd,
        Ca + Cs, holderOnWith_congr (holderOnWith_add hCa hCs) fun y hy ↦ ?_⟩
      have hda : HasFDerivAt (f a) (fderiv ℝ (f a) y) y :=
        ((ha_cd.differentiableOn one_ne_zero).differentiableAt
          (isOpen_ball.mem_nhds (hKR hy))).hasFDerivAt
      have hds : HasFDerivAt (fun x ↦ ∑ k ∈ s, f k x)
          (fderiv ℝ (fun x ↦ ∑ k ∈ s, f k x) y) y :=
        ((hs_cd.differentiableOn one_ne_zero).differentiableAt
          (isOpen_ball.mem_nhds (hKR hy))).hasFDerivAt
      have hfun : (fun x ↦ ∑ k ∈ Finset.cons a s ha, f k x) =
          (fun x ↦ f a x + ∑ k ∈ s, f k x) := funext fun x ↦ Finset.sum_cons ha
      rw [hfun]
      exact (hda.fun_add hds).fderiv
  -- Each entry `ent i k` is `C^{1,θ}`.
  have hent_c1h : ∀ i k : Fin (m + 1),
      ContDiffOn ℝ 1 (ent i k) (ball (0 : E) R) ∧
        ∃ C : ℝ≥0, HolderOnWith C θ.toNNReal (fderiv ℝ (ent i k)) K := by
    intro i k
    refine ⟨(evalEntry i k).contDiff.comp_contDiffOn
      (hinv_cd1.mono (ball_subset_ball hR_le₁)), ?_⟩
    let postEv : (E →L[ℝ] E →L[ℝ] E) →L[ℝ] (E →L[ℝ] ℝ) :=
      ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) ℝ (evalEntry i k)
    refine ⟨‖postEv‖₊ * Cinv,
      holderOnWith_congr (holderOnWith_clm_comp postEv hCinv) fun y hy ↦ ?_⟩
    have hd := ((hinv_cd1.differentiableOn one_ne_zero).differentiableAt
      (isOpen_ball.mem_nhds (ball_subset_ball hR_le₁ (hKR hy)))).hasFDerivAt
    exact ((evalEntry i k).hasFDerivAt.comp y hd).fderiv
  have hJ_cd1 : ContDiffOn ℝ 1 J (ball (0 : E) R) := hdet_cd1.mono (ball_subset_ball hR_le₂)
  refine ⟨R, hR, fun i j ↦ ?_⟩
  have hsum_ij := hsum_c1h Finset.univ (fun k y ↦ ent i k y * ent j k y) fun k _ ↦
    hmul_c1h (hent_c1h i k).1 (hent_c1h j k).1 (hent_c1h i k).2 (hent_c1h j k).2
  obtain ⟨hprod_cd, CA, hCA⟩ := hmul_c1h hJ_cd1 hsum_ij.1 ⟨Cdet, hCdet⟩ hsum_ij.2
  have hA_eq : EqOn
      (fun y ↦ pullbackPrincipal χ.map (fun _ ↦ (1 : Mat)) y i j)
      (fun y ↦ J y * ∑ k, ent i k y * ent j k y) (ball (0 : E) R) := by
    intro y hy
    have hdet0 : (fderiv ℝ χ.map y).det ≠ 0 := hdet_ne y (ball_subset_ball hR_le₃ hy)
    have hinv_y : (fderiv ℝ χ.map y).IsInvertible := by
      have hbij : Function.Bijective (fderiv ℝ χ.map y) :=
        (Module.End.isUnit_iff _).mp ((LinearMap.isUnit_iff_isUnit_det _).mpr hdet0.isUnit)
      exact ⟨(LinearEquiv.ofBijective (fderiv ℝ χ.map y).toLinearMap hbij)
        |>.toContinuousLinearEquiv, by ext v; rfl⟩
    let M : Mat := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ χ.map y).inverse
    have hmat_inv :
        ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ χ.map y))⁻¹ = M := by
      have hmul : ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ χ.map y)) * M = 1 := by
        change (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ χ.map y) *
            (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ χ.map y).inverse = 1
        rw [← map_mul]
        change (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
          ((fderiv ℝ χ.map y).comp (fderiv ℝ χ.map y).inverse) = 1
        rw [hinv_y.self_comp_inverse]
        exact map_one _
      exact Matrix.inv_eq_right_inv hmul
    have hM_ent : ∀ a b, M a b = ent a b y := fun a b ↦ by
      have h1 : Matrix.toEuclideanCLM (𝕜 := ℝ) M (EuclideanSpace.single b (1 : ℝ)) =
          (fderiv ℝ χ.map y).inverse (EuclideanSpace.single b 1) := by
        dsimp only [M]
        rw [StarAlgEquiv.apply_symm_apply]
      have h2 : Matrix.mulVec M (EuclideanSpace.single b (1 : ℝ)).ofLp a = ent a b y := by
        rw [← Matrix.ofLp_toEuclideanCLM, h1]; rfl
      have h3 : Matrix.mulVec M (EuclideanSpace.single b (1 : ℝ)).ofLp a = M a b := by
        simp [Matrix.mulVec, dotProduct, EuclideanSpace.single]
      exact h3.symm.trans h2
    dsimp only
    rw [pullbackPrincipal_apply, Matrix.mul_one, hmat_inv]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, hM_ent]
    rfl
  refine ⟨hprod_cd.congr hA_eq, CA, holderOnWith_congr hCA fun y hy ↦ ?_⟩
  exact Filter.EventuallyEq.fderiv_eq
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds (hKR hy)) hA_eq)

/-- **$C^{2,\theta}$ regularity of the inverse chart**: `fderiv ℝ (fderiv ℝ χ.homeomorph.symm)`
is $\theta$-Hölder on the compact target image `χ.homeomorph '' closedBall 0 χ.radius`
(for $0 \le \theta \le 1$). -/
theorem ConormalChart.holderOnWith_fderiv_fderiv_symm (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∃ C : ℝ≥0, HolderOnWith C θ.toNNReal (fderiv ℝ (fderiv ℝ χ.homeomorph.symm))
      (χ.homeomorph '' closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let Ψ := χ.homeomorph.symm
  set K := closedBall (0 : E) χ.radius
  set T := χ.homeomorph '' K
  have hT_sub : T ⊆ χ.homeomorph.target := by
    rintro x ⟨y, hyK, rfl⟩
    exact χ.homeomorph.map_source (χ.closedBall_subset_source hyK)
  have hT_comp : IsCompact T :=
    (isCompact_closedBall (0 : E) χ.radius).image_of_continuousOn
      (χ.homeomorph.continuousOn.mono χ.closedBall_subset_source)
  have hT_bdd : Bornology.IsBounded T := hT_comp.isBounded
  have hΨ_maps : MapsTo Ψ T K := by
    rintro x ⟨y, hyK, rfl⟩
    dsimp only [Ψ]
    rwa [χ.homeomorph.left_inv (χ.closedBall_subset_source hyK)]
  -- `Ψ` is Lipschitz on compact `T`, and `fderiv ℝ Ψ` is `C¹` on `χ.homeomorph.target`, hence
  -- bounded and `θ`-Hölder on `T`.
  obtain ⟨LΨ, hLΨ⟩ := exists_lipschitzOnWith_of_contDiffOn_isCompact
    (χ.contDiffOn_symm.of_le one_le_two) χ.homeomorph.open_target hT_comp hT_sub
  have hfdΨ_cd1 : ContDiffOn ℝ 1 (fderiv ℝ Ψ) χ.homeomorph.target :=
    χ.contDiffOn_symm.fderiv_of_isOpen χ.homeomorph.open_target (by norm_num)
  obtain ⟨LfdΨ, hLfdΨ⟩ := exists_lipschitzOnWith_of_contDiffOn_isCompact
    hfdΨ_cd1 χ.homeomorph.open_target hT_comp hT_sub
  obtain ⟨CfdΨ, hCfdΨ⟩ := holderOnWith_of_lipschitzOnWith hLfdΨ hT_bdd
    (by exact_mod_cast Real.toNNReal_le_one.mpr hθ1)
  obtain ⟨MfdΨ, hMfdΨ⟩ := hT_comp.exists_bound_of_continuousOn
    (hfdΨ_cd1.continuousOn.mono hT_sub)
  -- On `χ.homeomorph.target`, `fderiv ℝ Ψ x = (fderiv ℝ χ.map (Ψ x)).inverse`.
  obtain ⟨R, hR, hinv_cd1, Cinv, hCinv⟩ := χ.contDiffOn_and_holder_fderiv_inverse hθ0 hθ1
  have hfdΨ_eq : ∀ x ∈ χ.homeomorph.target,
      (fderiv ℝ χ.map (Ψ x)).IsInvertible →
      fderiv ℝ Ψ x = (fderiv ℝ χ.map (Ψ x)).inverse := fun x hx hinv ↦ by
    have hy_src : Ψ x ∈ χ.homeomorph.source := χ.homeomorph.map_target hx
    have hcomp_id : χ.homeomorph.symm ∘ χ.map =ᶠ[𝓝 (Ψ x)] id :=
      Filter.eventually_of_mem (χ.homeomorph.open_source.mem_nhds hy_src) fun y hy ↦ by
        rw [Function.comp_apply, ← χ.coe_homeomorph, χ.homeomorph.left_inv hy, id]
    have hd_map : HasFDerivAt χ.map (fderiv ℝ χ.map (Ψ x)) (Ψ x) :=
      (χ.contDiff_map.differentiable (by norm_num) (Ψ x)).hasFDerivAt
    have hmap_Ψ : χ.map (Ψ x) = x := by
      rw [← χ.coe_homeomorph]; exact χ.homeomorph.right_inv hx
    have hd_Ψ : HasFDerivAt Ψ (fderiv ℝ Ψ x) (χ.map (Ψ x)) := by
      rw [hmap_Ψ]
      exact ((χ.contDiffOn_symm.differentiableOn (by norm_num)).differentiableAt
        (χ.homeomorph.open_target.mem_nhds hx)).hasFDerivAt
    have hprod : (fderiv ℝ Ψ x).comp (fderiv ℝ χ.map (Ψ x)) = ContinuousLinearMap.id ℝ E :=
      ((hd_Ψ.comp (Ψ x) hd_map).congr_of_eventuallyEq hcomp_id.symm).unique (hasFDerivAt_id _)
    calc fderiv ℝ Ψ x = (fderiv ℝ Ψ x).comp (ContinuousLinearMap.id ℝ E) :=
          (ContinuousLinearMap.comp_id _).symm
      _ = (fderiv ℝ Ψ x).comp
            ((fderiv ℝ χ.map (Ψ x)).comp (fderiv ℝ χ.map (Ψ x)).inverse) := by
          rw [hinv.self_comp_inverse]
      _ = ((fderiv ℝ Ψ x).comp (fderiv ℝ χ.map (Ψ x))).comp
            (fderiv ℝ χ.map (Ψ x)).inverse :=
          (ContinuousLinearMap.comp_assoc _ _ _).symm
      _ = (fderiv ℝ χ.map (Ψ x)).inverse := by rw [hprod, ContinuousLinearMap.id_comp]
  -- Pull back `fderiv ℝ (fun y ↦ (fderiv ℝ χ.map y).inverse)` along `Ψ` on `T`.
  let G_inv : E → E →L[ℝ] E →L[ℝ] E :=
    fderiv ℝ (fun y ↦ (fderiv ℝ χ.map y).inverse)
  have hG_inv_hold : HolderOnWith (Cinv * LΨ ^ (θ.toNNReal : ℝ)) θ.toNNReal (G_inv ∘ Ψ) T :=
    scr_holderOnWith_comp_lipOnWith hCinv hLΨ hΨ_maps
  obtain ⟨MG, hMG⟩ := (isCompact_closedBall (0 : E) χ.radius).exists_bound_of_continuousOn
    ((hinv_cd1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono (closedBall_subset_ball hR))
  have hG_inv_bd : ∀ x ∈ T, ‖(G_inv ∘ Ψ) x‖ ≤ MG := fun x hx ↦
    hMG (Ψ x) (hΨ_maps hx)
  let compB :
      (E →L[ℝ] E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E →L[ℝ] E) :=
    ContinuousLinearMap.compL ℝ E E (E →L[ℝ] E)
  obtain ⟨Ctot, hCtot⟩ := holderOnWith_bilinear compB hG_inv_bd hG_inv_hold hMfdΨ hCfdΨ
  -- Identify `fderiv ℝ (fderiv ℝ Ψ) x = compB (G_inv (Ψ x)) (fderiv ℝ Ψ x)` for `x ∈ T`!
  refine ⟨Ctot, holderOnWith_congr hCtot fun x hx ↦ ?_⟩
  have hx_tgt : x ∈ χ.homeomorph.target := hT_sub hx
  have hΨx_ball : Ψ x ∈ ball (0 : E) R := closedBall_subset_ball hR (hΨ_maps hx)
  have hinv_near : ∀ᶠ x' in 𝓝 x, x' ∈ χ.homeomorph.target ∧ Ψ x' ∈ ball (0 : E) R :=
    Filter.inter_mem (χ.homeomorph.open_target.mem_nhds hx_tgt)
      ((χ.homeomorph.continuousOn_symm.continuousAt (χ.homeomorph.open_target.mem_nhds hx_tgt))
        (isOpen_ball.mem_nhds hΨx_ball))
  have hdet_near : ∀ᶠ x' in 𝓝 x, (fderiv ℝ χ.map (Ψ x')).det ≠ 0 := by
    have hcont : ContinuousAt (fun x' ↦ (fderiv ℝ χ.map (Ψ x')).det) x :=
      (ContinuousLinearMap.continuous_det.comp
        (χ.contDiff_map.continuous_fderiv (by norm_num))).continuousAt.comp
        (χ.homeomorph.continuousOn_symm.continuousAt (χ.homeomorph.open_target.mem_nhds hx_tgt))
    exact hcont (isOpen_ne.mem_nhds (χ.det_ne_zero_of_mem_closedBall (hΨ_maps hx)))
  have hfd_ev : fderiv ℝ Ψ =ᶠ[𝓝 x] fun x' ↦ (fderiv ℝ χ.map (Ψ x')).inverse := by
    filter_upwards [hinv_near, hdet_near] with x' ⟨hx't, _⟩ hdet'
    have hbij : Function.Bijective (fderiv ℝ χ.map (Ψ x')) :=
      (Module.End.isUnit_iff _).mp ((LinearMap.isUnit_iff_isUnit_det _).mpr hdet'.isUnit)
    exact hfdΨ_eq x' hx't
      ⟨(LinearEquiv.ofBijective (fderiv ℝ χ.map (Ψ x')).toLinearMap hbij)
        |>.toContinuousLinearEquiv, by ext v; rfl⟩
  have hd_inv : HasFDerivAt (fun y ↦ (fderiv ℝ χ.map y).inverse) (G_inv (Ψ x)) (Ψ x) :=
    ((hinv_cd1.differentiableOn one_ne_zero).differentiableAt
      (isOpen_ball.mem_nhds hΨx_ball)).hasFDerivAt
  have hd_Ψ : HasFDerivAt Ψ (fderiv ℝ Ψ x) x :=
    ((χ.contDiffOn_symm.differentiableOn (by norm_num)).differentiableAt
      (χ.homeomorph.open_target.mem_nhds hx_tgt)).hasFDerivAt
  have hcomp : HasFDerivAt (fun x' ↦ (fderiv ℝ χ.map (Ψ x')).inverse)
      ((G_inv (Ψ x)).comp (fderiv ℝ Ψ x)) x := hd_inv.comp x hd_Ψ
  rw [hfd_ev.fderiv_eq, hcomp.fderiv]
  rfl

end ConormalChartProperties

end TauCeti.PDE
