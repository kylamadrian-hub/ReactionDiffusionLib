module

public import PaperLib.Analysis.ParabolicEllipticSchauder.EvenHeatPotential

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Nonlinear Chart Pullback and Laplacian Error Decomposition

Constructs the bounded nonlinear pullback `pullbackParabolicC2 Φ` on `ParabolicC2HolderSpace`
along a global normal-preserving $C^{2,\alpha}$ straightening chart `Φ`, decomposes its Laplacian
into the straightened Laplacian plus frozen-principal and lower-order errors, and proves the
small-radius / small-time localized principal-error estimate.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology TauCeti ParabolicSpaceTime ParabolicC2HolderSpace
open scoped ContDiff ENNReal NNReal Gradient InnerProductSpace Laplacian BoundedContinuousFunction

namespace TauCeti.PDE

section NonlinearPullback

variable {n : ℕ}

private local instance instNormedHess (n : ℕ) :
    NormedAddCommGroup
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  inferInstance
private local instance instNormedSpaceHess (n : ℕ) :
    NormedSpace ℝ
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  inferInstance
private local instance instNormedEnd (n : ℕ) :
    NormedAddCommGroup
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  inferInstance
private local instance instNormedSpaceEnd (n : ℕ) :
    NormedSpace ℝ
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  inferInstance
private local instance instNormedD2 (n : ℕ) :
    NormedAddCommGroup
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n)) := inferInstance
private local instance instNormedSpaceD2 (n : ℕ) :
    NormedSpace ℝ
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n)) := inferInstance

/-- Continuous bilinear map `(H, A) ↦ (w₁, w₂ ↦ H (A w₁) w₂)` of norm `≤ 1`. -/
private def bilinPrecompLeft (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)

private lemma bilinPrecompLeft_apply
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (u v : EuclideanSpace ℝ (Fin n)) :
    bilinPrecompLeft n H A u v = H (A u) v := rfl

private lemma norm_bilinPrecompLeft_le (n : ℕ) : ‖bilinPrecompLeft n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun H A ↦ by
    simpa [bilinPrecompLeft] using ContinuousLinearMap.opNorm_comp_le H A

/-- Continuous bilinear map `(K, B) ↦ (w₁, w₂ ↦ K w₁ (B w₂))` of norm `≤ 1`. -/
private def bilinPrecompRight (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  (LinearMap.mk₂ ℝ
    (fun (K : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
         (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ↦
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n)) ℝ).flip B).comp K)
    (fun _ _ _ ↦ by ext _ _; simp)
    (fun _ _ _ ↦ by ext _ _; simp)
    (fun _ _ _ ↦ by ext _ _; simp)
    (fun _ _ _ ↦ by ext _ _; simp)).mkContinuous₂ 1 fun K B ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      change ‖K u (B v)‖ ≤ _
      calc ‖K u (B v)‖ ≤ ‖K‖ * ‖u‖ * ‖B v‖ := K.le_opNorm₂ u (B v)
        _ ≤ ‖K‖ * ‖u‖ * (‖B‖ * ‖v‖) := by gcongr; exact B.le_opNorm v
        _ = 1 * ‖K‖ * ‖B‖ * ‖u‖ * ‖v‖ := by ring

private lemma bilinPrecompRight_apply
    (K : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (u v : EuclideanSpace ℝ (Fin n)) :
    bilinPrecompRight n K B u v = K u (B v) := rfl

private lemma norm_bilinPrecompRight_le (n : ℕ) : ‖bilinPrecompRight n‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

/-- Continuous bilinear map `(L, T) ↦ (w₁, w₂ ↦ L (T w₁ w₂))` of norm `≤ 1`. -/
private def bilinPostcomp (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  (LinearMap.mk₂ ℝ
    (fun (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
         (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
           EuclideanSpace ℝ (Fin n)) ↦
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n)) ℝ L).comp T)
    (fun _ _ _ ↦ by ext _ _; simp)
    (fun _ _ _ ↦ by ext _ _; simp)
    (fun _ _ _ ↦ by ext _ _; simp)
    (fun _ _ _ ↦ by ext _ _; simp)).mkContinuous₂ 1 fun L T ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      change ‖L (T u v)‖ ≤ _
      calc ‖L (T u v)‖ ≤ ‖L‖ * ‖T u v‖ := L.le_opNorm _
        _ ≤ ‖L‖ * (‖T‖ * ‖u‖ * ‖v‖) := by gcongr; exact T.le_opNorm₂ u v
        _ = 1 * ‖L‖ * ‖T‖ * ‖u‖ * ‖v‖ := by ring

private lemma bilinPostcomp_apply (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n))
    (u v : EuclideanSpace ℝ (Fin n)) :
    bilinPostcomp n L T u v = L (T u v) := rfl

private lemma norm_bilinPostcomp_le (n : ℕ) : ‖bilinPostcomp n‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

/-- Continuous bilinear map `(A, G) ↦ traceL (w₁, w₂ ↦ G (A w₁) w₂)` of norm `≤ n`. -/
private def tracePrecompLeft (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
      ℝ :=
  (LinearMap.mk₂ ℝ
    (fun A G ↦ traceL (bilinPrecompLeft n G A))
    (fun _ _ _ ↦ by simp [map_add])
    (fun _ _ _ ↦ by simp [map_smul])
    (fun _ _ _ ↦ by simp [map_add])
    (fun _ _ _ ↦ by simp [map_smul])).mkContinuous₂ (n : ℝ) fun A G ↦ by
      dsimp only [LinearMap.mk₂_apply]
      rw [traceL_apply]
      have hcard :
          (Finset.univ : Finset (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))))).card =
            n := by
        simp
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i, ‖bilinPrecompLeft n G A (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i)
            (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i)‖
          ≤ ∑ _i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
              ‖A‖ * ‖G‖ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            set e := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i
            have he : ‖e‖ = 1 :=
              (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))).norm_eq_one i
            change ‖G (A e) e‖ ≤ _
            calc ‖G (A e) e‖ ≤ ‖G‖ * ‖A e‖ * ‖e‖ := G.le_opNorm₂ _ _
              _ ≤ ‖G‖ * (‖A‖ * ‖e‖) * ‖e‖ := by gcongr; exact A.le_opNorm _
              _ = ‖A‖ * ‖G‖ := by rw [he]; ring
        _ = (n : ℝ) * ‖A‖ * ‖G‖ := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_assoc]

private lemma tracePrecompLeft_apply
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    tracePrecompLeft n A G =
      ∑ i, G (A (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i))
        (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i) := by
  change traceL (bilinPrecompLeft n G A) = _
  rw [traceL_apply]; rfl

private lemma norm_tracePrecompLeft_le (n : ℕ) : ‖tracePrecompLeft n‖ ≤ n :=
  LinearMap.mkContinuous₂_norm_le _ (Nat.cast_nonneg n) _

/-- Continuous bilinear map `(A, G) ↦ traceL (w₁, w₂ ↦ G w₁ (A w₂))` of norm `≤ n`. -/
private def tracePrecompRight (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
      ℝ :=
  (LinearMap.mk₂ ℝ
    (fun A G ↦ traceL (bilinPrecompRight n G A))
    (fun _ _ _ ↦ by simp [map_add])
    (fun _ _ _ ↦ by simp [map_smul])
    (fun _ _ _ ↦ by simp [map_add])
    (fun _ _ _ ↦ by simp [map_smul])).mkContinuous₂ (n : ℝ) fun A G ↦ by
      dsimp only [LinearMap.mk₂_apply]
      rw [traceL_apply]
      have hcard :
          (Finset.univ : Finset (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))))).card =
            n := by
        simp
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i, ‖bilinPrecompRight n G A
              (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i)
            (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i)‖
          ≤ ∑ _i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
              ‖A‖ * ‖G‖ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            set e := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i
            have he : ‖e‖ = 1 :=
              (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))).norm_eq_one i
            rw [bilinPrecompRight_apply]
            calc ‖G e (A e)‖ ≤ ‖G‖ * ‖e‖ * ‖A e‖ := G.le_opNorm₂ _ _
              _ ≤ ‖G‖ * ‖e‖ * (‖A‖ * ‖e‖) := by gcongr; exact A.le_opNorm _
              _ = ‖A‖ * ‖G‖ := by rw [he]; ring
        _ = (n : ℝ) * ‖A‖ * ‖G‖ := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_assoc]

private lemma tracePrecompRight_apply
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    tracePrecompRight n A G =
      ∑ i, G (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i)
        (A (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i)) := by
  change traceL (bilinPrecompRight n G A) = _
  rw [traceL_apply]
  refine Finset.sum_congr rfl fun i _ ↦ bilinPrecompRight_apply G A _ _

private lemma norm_tracePrecompRight_le (n : ℕ) : ‖tracePrecompRight n‖ ≤ n :=
  LinearMap.mkContinuous₂_norm_le _ (Nat.cast_nonneg n) _

/-- Lift a bounded `α`-Hölder spatial field on `ℝⁿ` to a time-independent `HolderSpace` field
on `slab 0 τ`. -/
def liftSpatialHolder {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {α : ℝ≥0} {τ : ℝ} (F : EuclideanSpace ℝ (Fin n) → Y) (M : ℝ) (K : ℝ≥0)
    (hF_cont : Continuous F) (hM : ∀ x, ‖F x‖ ≤ M) (hK : HolderWith K α F) :
    HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) Y :=
  let gBCF : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ →ᵇ Y :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ ↦ F p.1.space)
      (hF_cont.comp ((continuous_space (E := EuclideanSpace ℝ (Fin n))).comp
        continuous_subtype_val)) M
      fun p ↦ hM p.1.space
  have hgH : HolderWith K α (gBCF : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ → Y) := by
    intro p q
    have h1 := hK p.1.space q.1.space
    have h2 : edist p.1.space q.1.space ≤ edist p q := by
      have hlip := lipschitzWith_slabSpace (E := EuclideanSpace ℝ (Fin n)) (a := 0) (b := τ) p q
      simpa using hlip
    have h3 : edist p.1.space q.1.space ^ (α : ℝ) ≤ edist p q ^ (α : ℝ) :=
      ENNReal.rpow_le_rpow h2 α.coe_nonneg
    exact h1.trans (by gcongr)
  HolderSpace.ofBoundedContinuousFunction gBCF hgH.memHolder

@[simp]
theorem liftSpatialHolder_apply {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {α : ℝ≥0} {τ : ℝ} (F : EuclideanSpace ℝ (Fin n) → Y) (M : ℝ) (K : ℝ≥0)
    (hF_cont : Continuous F) (hM : ∀ x, ‖F x‖ ≤ M) (hK : HolderWith K α F)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    liftSpatialHolder F M K hF_cont hM hK p = F p.1.space := by
  simp [liftSpatialHolder]

theorem norm_liftSpatialHolder_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {α : ℝ≥0} {τ : ℝ} (F : EuclideanSpace ℝ (Fin n) → Y) (M : ℝ) (K : ℝ≥0)
    (hM0 : 0 ≤ M) (hF_cont : Continuous F) (hM : ∀ x, ‖F x‖ ≤ M)
    (hK : HolderWith K α F) :
    ‖liftSpatialHolder (τ := τ) F M K hF_cont hM hK‖ ≤ M + K := by
  refine HolderSpace.norm_le_of_norm_le_of_holderWith hM0
    (fun p ↦ by rw [liftSpatialHolder_apply]; exact hM _) fun p q ↦ ?_
  rw [liftSpatialHolder_apply, liftSpatialHolder_apply]
  have h1 := hK p.1.space q.1.space
  have h2 : edist p.1.space q.1.space ≤ edist p q := by
    simpa using lipschitzWith_slabSpace (E := EuclideanSpace ℝ (Fin n)) (a := 0) (b := τ) p q
  have h3 : edist p.1.space q.1.space ^ (α : ℝ) ≤ edist p q ^ (α : ℝ) :=
    ENNReal.rpow_le_rpow h2 α.coe_nonneg
  exact h1.trans (by gcongr)

/-- Convenience criterion for `HolderWith` from a pointwise `‖f a - f b‖ ≤ C * dist a b ^ α`
bound. -/
theorem holderWith_of_norm_sub_le_rpow {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] {α : ℝ≥0} {f : X → Y} {C : ℝ≥0}
    (h : ∀ a b, ‖f a - f b‖ ≤ (C : ℝ) * dist a b ^ (α : ℝ)) : HolderWith C α f := by
  intro a b
  rw [edist_dist, edist_dist, dist_eq_norm,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h a b)

/-- First derivative `D(Φ⁻¹)` lifted to `HolderSpace` on `slab 0 τ`. -/
private def chartD1Holder {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv : ℝ} (hK₂i : 0 ≤ K₂_inv)
    {z₀ : EuclideanSpace ℝ (Fin n)}
    (Φ : StraightenedBoundaryChart (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀)
    (τ : ℝ) :
    HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  liftSpatialHolder (fderiv ℝ Φ.invFun) 2 ⟨K₂_inv + 4, by linarith⟩
    (Φ.contDiff_invFun.continuous_fderiv (by norm_num)) Φ.norm_fderiv_invFun
    (holderWith_of_norm_sub_le_rpow fun a b ↦ by
      rw [dist_eq_norm]
      have hα₀' : (0 : ℝ) < (α : ℝ) := hα₀
      have hα₁' : (α : ℝ) ≤ 1 := by exact_mod_cast hα₁.le
      rcases le_or_gt ‖a - b‖ 1 with hle | hgt
      · have hmv : ‖fderiv ℝ Φ.invFun a - fderiv ℝ Φ.invFun b‖ ≤
            K₂_inv * ‖a - b‖ :=
          convex_univ.norm_image_sub_le_of_norm_fderiv_le
            (fun x _ ↦
              (Φ.contDiff_invFun.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
            (fun x _ ↦ Φ.norm_fderiv2_invFun x) (mem_univ b) (mem_univ a)
        have hpow : ‖a - b‖ ≤ ‖a - b‖ ^ (α : ℝ) := by
          rcases eq_or_lt_of_le (norm_nonneg (a - b)) with h0 | hpos
          · rw [← h0, Real.zero_rpow hα₀'.ne']
          · simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hle hα₁'
        calc ‖fderiv ℝ Φ.invFun a - fderiv ℝ Φ.invFun b‖
            ≤ K₂_inv * ‖a - b‖ := hmv
          _ ≤ (K₂_inv + 4) * ‖a - b‖ ^ (α : ℝ) :=
              mul_le_mul (by linarith) hpow (norm_nonneg _) (by linarith)
      · have hpow : 1 ≤ ‖a - b‖ ^ (α : ℝ) := Real.one_le_rpow hgt.le α.coe_nonneg
        calc ‖fderiv ℝ Φ.invFun a - fderiv ℝ Φ.invFun b‖
            ≤ ‖fderiv ℝ Φ.invFun a‖ + ‖fderiv ℝ Φ.invFun b‖ := norm_sub_le _ _
          _ ≤ 2 + 2 := add_le_add (Φ.norm_fderiv_invFun a) (Φ.norm_fderiv_invFun b)
          _ = 4 * 1 := by ring
          _ ≤ (K₂_inv + 4) * ‖a - b‖ ^ (α : ℝ) :=
              mul_le_mul (by linarith) hpow zero_le_one (by linarith))

private lemma chartD1Holder_apply {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv : ℝ} (hK₂i : 0 ≤ K₂_inv)
    {z₀ : EuclideanSpace ℝ (Fin n)}
    (Φ : StraightenedBoundaryChart (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀)
    (τ : ℝ) (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    chartD1Holder hα₀ hα₁ hK₂i Φ τ p = fderiv ℝ Φ.invFun p.1.space :=
  liftSpatialHolder_apply _ _ _ _ _ _ p

private lemma norm_chartD1Holder_le {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv : ℝ} (hK₂i : 0 ≤ K₂_inv)
    {z₀ : EuclideanSpace ℝ (Fin n)}
    (Φ : StraightenedBoundaryChart (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀)
    (τ : ℝ) :
    ‖chartD1Holder hα₀ hα₁ hK₂i Φ τ‖ ≤ 6 + K₂_inv :=
  (norm_liftSpatialHolder_le _ _ _ (by norm_num) _ _ _).trans (by
    change 2 + (K₂_inv + 4) ≤ 6 + K₂_inv; linarith)

private lemma nnHolderNorm_chartD1Holder_le {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv : ℝ} (hK₂i : 0 ≤ K₂_inv)
    {z₀ : EuclideanSpace ℝ (Fin n)}
    (Φ : StraightenedBoundaryChart (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀)
    (τ : ℝ) :
    (nnHolderNorm α (chartD1Holder hα₀ hα₁ hK₂i Φ τ : _ → _) : ℝ) ≤
      K₂_inv + 4 := by
  have hα₀' : (0 : ℝ) < (α : ℝ) := hα₀
  have hα₁' : (α : ℝ) ≤ 1 := by exact_mod_cast hα₁.le
  let C : ℝ≥0 := ⟨K₂_inv + 4, by linarith⟩
  have h : HolderWith C α (chartD1Holder hα₀ hα₁ hK₂i Φ τ : _ → _) := by
    refine holderWith_of_norm_sub_le_rpow fun p q ↦ ?_
    rw [chartD1Holder_apply, chartD1Holder_apply]
    change ‖fderiv ℝ Φ.invFun p.1.space - fderiv ℝ Φ.invFun q.1.space‖ ≤
      (K₂_inv + 4) * dist p q ^ (α : ℝ)
    have hsp : ‖p.1.space - q.1.space‖ ≤ dist p q := by
      simpa [Subtype.dist_eq, dist_eq_norm] using dist_space_le p.1 q.1
    rcases le_or_gt ‖p.1.space - q.1.space‖ 1 with hle | hgt
    · have hmv : ‖fderiv ℝ Φ.invFun p.1.space - fderiv ℝ Φ.invFun q.1.space‖ ≤
          K₂_inv * ‖p.1.space - q.1.space‖ :=
        convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun x _ ↦
            (Φ.contDiff_invFun.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
          (fun x _ ↦ Φ.norm_fderiv2_invFun x) (mem_univ _) (mem_univ _)
      have hpow : ‖p.1.space - q.1.space‖ ≤ dist p q ^ (α : ℝ) := by
        have h1 : ‖p.1.space - q.1.space‖ ≤ ‖p.1.space - q.1.space‖ ^ (α : ℝ) := by
          rcases eq_or_lt_of_le (norm_nonneg (p.1.space - q.1.space)) with h0 | hpos
          · rw [← h0, Real.zero_rpow hα₀'.ne']
          · simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hle hα₁'
        exact h1.trans (Real.rpow_le_rpow (norm_nonneg _) hsp α.coe_nonneg)
      exact hmv.trans (mul_le_mul (by linarith) hpow (norm_nonneg _) (by linarith))
    · have hpow : 1 ≤ dist p q ^ (α : ℝ) := Real.one_le_rpow (hgt.le.trans hsp) α.coe_nonneg
      calc ‖fderiv ℝ Φ.invFun p.1.space - fderiv ℝ Φ.invFun q.1.space‖
          ≤ ‖fderiv ℝ Φ.invFun p.1.space‖ + ‖fderiv ℝ Φ.invFun q.1.space‖ :=
            norm_sub_le _ _
        _ ≤ 2 + 2 := add_le_add (Φ.norm_fderiv_invFun _) (Φ.norm_fderiv_invFun _)
        _ = 4 * 1 := by ring
        _ ≤ (K₂_inv + 4) * dist p q ^ (α : ℝ) :=
            mul_le_mul (by linarith) hpow zero_le_one (by linarith)
  exact_mod_cast h.nnholderNorm_le

/-- Second derivative `D²(Φ⁻¹)` lifted to `HolderSpace` on `slab 0 τ`. -/
private def chartD2Holder {α : ℝ≥0}
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv : ℝ} (hKδi : 0 ≤ K_δ_inv)
    {z₀ : EuclideanSpace ℝ (Fin n)}
    (Φ : StraightenedBoundaryChart (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀)
    (τ : ℝ) :
    HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n)) :=
  liftSpatialHolder (fderiv ℝ (fderiv ℝ Φ.invFun)) K₂_inv ⟨K_δ_inv, hKδi⟩
    ((Φ.contDiff_invFun.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero)
    Φ.norm_fderiv2_invFun
    (holderWith_of_norm_sub_le_rpow fun a b ↦ by
      rw [dist_eq_norm]; exact Φ.hold_fderiv2_invFun a b)

private lemma chartD2Holder_apply {α : ℝ≥0}
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv : ℝ} (hKδi : 0 ≤ K_δ_inv)
    {z₀ : EuclideanSpace ℝ (Fin n)}
    (Φ : StraightenedBoundaryChart (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀)
    (τ : ℝ) (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    chartD2Holder hKδi Φ τ p = fderiv ℝ (fderiv ℝ Φ.invFun) p.1.space :=
  liftSpatialHolder_apply _ _ _ _ _ _ p

private lemma norm_chartD2Holder_le {α : ℝ≥0}
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv) {z₀ : EuclideanSpace ℝ (Fin n)}
    (Φ : StraightenedBoundaryChart (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀)
    (τ : ℝ) :
    ‖chartD2Holder hKδi Φ τ‖ ≤ K₂_inv + K_δ_inv :=
  norm_liftSpatialHolder_le _ _ _ hK₂i _ _ _

private lemma lipschitzWith_chartInv {δ : ℝ} {D : GaussGreenBundle n}
    {ρ₁ K₂ K_δ K₂_inv K_δ_inv : ℝ} {z₀ : EuclideanSpace ℝ (Fin n)}
    (Φ : StraightenedBoundaryChart δ D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀) :
    LipschitzWith 2 Φ.invFun :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    simpa [dist_eq_norm] using Φ.lip_invFun a b

private lemma lipschitzWith_slabSpaceMap_chartInv {δ : ℝ} {D : GaussGreenBundle n}
    {ρ₁ K₂ K_δ K₂_inv K_δ_inv : ℝ} {z₀ : EuclideanSpace ℝ (Fin n)}
    (Φ : StraightenedBoundaryChart δ D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀) (τ : ℝ) :
    LipschitzWith 2 (slabSpaceMap (a := 0) (b := τ) Φ.invFun) := by
  simpa using lipschitzWith_slabSpaceMap (a := 0) (b := τ) (lipschitzWith_chartInv Φ)

private lemma norm_compLipschitz_chartInv_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {α : ℝ≥0} (hα₁ : α < 1) {D : GaussGreenBundle n}
    {ρ₁ K₂ K_δ K₂_inv K_δ_inv : ℝ} {z₀ : EuclideanSpace ℝ (Fin n)}
    (Φ : StraightenedBoundaryChart (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀) (τ : ℝ)
    (f : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) Y) :
    ‖HolderSpace.compLipschitzL (slabSpaceMap (a := 0) (b := τ) Φ.invFun)
      (lipschitzWith_slabSpaceMap_chartInv Φ τ) f‖ ≤ 2 * ‖f‖ := by
  have h1 :=
    (HolderSpace.compLipschitzL _ (lipschitzWith_slabSpaceMap_chartInv Φ τ)).le_of_opNorm_le
      (HolderSpace.norm_compLipschitzL_le (lipschitzWith_slabSpaceMap_chartInv Φ τ)) f
  have hα₁' : (α : ℝ) ≤ 1 := by exact_mod_cast hα₁.le
  have h2 : max (1 : ℝ) (((2 : ℝ≥0) : ℝ) ^ (α : ℝ)) ≤ 2 := by
    refine max_le (by norm_num) ?_
    simpa [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα₁'
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg f))

/-- Pullback of an order-two parabolic Hölder function along `Φ.invFun`, as a raw map. -/
private def pullbackAux {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv) {z₀ : EuclideanSpace ℝ (Fin n)}
    (Φ : StraightenedBoundaryChart (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀)
    {τ : ℝ} (hτ : 0 < τ)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ) :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ :=
  let hm := lipschitzWith_slabSpaceMap_chartInv Φ τ
  let d1 := chartD1Holder hα₀ hα₁ hK₂i Φ τ
  let d2 := chartD2Holder hKδi Φ τ
  let Dv_m := HolderSpace.compLipschitzL _ hm (spatialFDerivHolderL hα₁.le v)
  let D2v_m := HolderSpace.compLipschitzL _ hm (spatialSecondFDerivL v)
  let uVal := (valueL v).compContinuous ⟨_, hm.continuous⟩
  let uGrad := ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)) ℝ).compHolder₂ Dv_m d1).toBoundedContinuousFunction
  let uHess := (bilinPrecompRight n).compHolder₂
      ((bilinPrecompLeft n).compHolder₂ D2v_m d1) d1 +
      (bilinPostcomp n).compHolder₂ Dv_m d2
  let uTime := HolderSpace.compLipschitzL _ hm (timeDerivL v)
  ParabolicC2HolderSpace.mk uVal uGrad uHess uTime
    (fun t x ↦ by
      have h1 := (v.hasSpatialFDerivAt t (Φ.invFun x)).comp x
        (Φ.contDiff_invFun.differentiable (by norm_num) x).hasFDerivAt
      refine (h1.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)).congr_fderiv ?_
      · simp [uVal, slabSpaceMap_slabMk]
      · ext w
        simp [uGrad, Dv_m, d1, slabSpaceMap_slabMk, chartD1Holder_apply])
    (fun t x ↦ by
      have hdg : HasFDerivAt (fun y ↦ spatialFDerivL v (slabMk (Φ.invFun y) t))
          ((spatialSecondFDerivL v (slabMk (Φ.invFun x) t)).comp (fderiv ℝ Φ.invFun x)) x :=
        (v.hasSpatialSecondFDerivAt t (Φ.invFun x)).comp x
          (Φ.contDiff_invFun.differentiable (by norm_num) x).hasFDerivAt
      have hdf : HasFDerivAt (fderiv ℝ Φ.invFun) (fderiv ℝ (fderiv ℝ Φ.invFun) x) x :=
        ((Φ.contDiff_invFun.fderiv_right (m := 1) (by norm_num)).differentiable
          one_ne_zero x).hasFDerivAt
      have hcomp := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n)) ℝ).hasFDerivAt_of_bilinear hdg hdf
      refine (hcomp.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)).congr_fderiv ?_
      · ext w
        simp [uGrad, Dv_m, d1, slabSpaceMap_slabMk, chartD1Holder_apply]
      · ext u w
        simp only [uHess, HolderSpace.add_apply, ContinuousLinearMap.compHolder₂_apply,
          _root_.add_apply, ContinuousLinearMap.precompR_apply,
          ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
          ContinuousLinearMap.comp_apply, Dv_m, D2v_m, d1, d2, HolderSpace.compLipschitzL_apply,
          spatialFDerivHolderL_apply, chartD1Holder_apply, chartD2Holder_apply,
          space_slabMk, slabSpaceMap_slabMk]
        change (spatialFDerivL v (slabMk (Φ.invFun x) t))
            (fderiv ℝ (fderiv ℝ Φ.invFun) x u w) +
          (spatialSecondFDerivL v (slabMk (Φ.invFun x) t))
            (fderiv ℝ Φ.invFun x u) (fderiv ℝ Φ.invFun x w) =
          (spatialSecondFDerivL v (slabMk (Φ.invFun x) t))
            (fderiv ℝ Φ.invFun x u) (fderiv ℝ Φ.invFun x w) +
          (spatialFDerivL v (slabMk (Φ.invFun x) t))
            (fderiv ℝ (fderiv ℝ Φ.invFun) x u w)
        exact add_comm _ _)
    (fun x t ↦ by
      have h := v.hasTimeDerivWithinAt (Φ.invFun x) t
      have hf : timeExtension hτ.le uVal x = timeExtension hτ.le (valueL v) (Φ.invFun x) := by
        funext s
        simp [uVal, timeExtension_def, slabSpaceMap_slabMk]
      have hd : uTime (slabMk x t) = timeDerivL v (slabMk (Φ.invFun x) t) := by
        simp [uTime, slabSpaceMap_slabMk]
      rw [hf, hd]
      exact h)

private lemma norm_pullbackAux_le {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv) {z₀ : EuclideanSpace ℝ (Fin n)}
    (Φ : StraightenedBoundaryChart (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀)
    {τ : ℝ} (hτ : 0 < τ)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ) :
    ‖pullbackAux hα₀ hα₁ hK₂i hKδi Φ hτ v‖ ≤
      (5 + 2 * (6 + K₂_inv) ^ 2 + 48 * (K₂_inv + K_δ_inv)) * ‖v‖ := by
  have hval :
      ‖valueL (pullbackAux hα₀ hα₁ hK₂i hKδi Φ hτ v)‖ ≤ ‖valueL v‖ := by
    rw [pullbackAux, valueL_mk]
    exact BoundedContinuousFunction.norm_compContinuous_le _ _
  have hgrad : ‖spatialFDerivL (pullbackAux hα₀ hα₁ hK₂i hKδi Φ hτ v)‖ ≤
      2 * ‖spatialFDerivL v‖ := by
    rw [pullbackAux, spatialFDerivL_mk]
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun p ↦ ?_
    have hpt :
        (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
            (EuclideanSpace ℝ (Fin n)) ℝ).compHolder₂
          (HolderSpace.compLipschitzL _ (lipschitzWith_slabSpaceMap_chartInv Φ τ)
            (spatialFDerivHolderL hα₁.le v))
          (chartD1Holder hα₀ hα₁ hK₂i Φ τ)).toBoundedContinuousFunction) p =
        (spatialFDerivL v (slabSpaceMap Φ.invFun p)).comp
          (fderiv ℝ Φ.invFun p.1.space) := by
      ext w
      simp [chartD1Holder_apply]
    rw [hpt]
    calc ‖(spatialFDerivL v (slabSpaceMap Φ.invFun p)).comp
          (fderiv ℝ Φ.invFun p.1.space)‖
        ≤ ‖spatialFDerivL v (slabSpaceMap Φ.invFun p)‖ *
          ‖fderiv ℝ Φ.invFun p.1.space‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖spatialFDerivL v‖ * 2 :=
          mul_le_mul ((spatialFDerivL v).norm_coe_le_norm _) (Φ.norm_fderiv_invFun _)
            (norm_nonneg _) (norm_nonneg _)
      _ = 2 * ‖spatialFDerivL v‖ := mul_comm _ _
  have hD2m : ‖HolderSpace.compLipschitzL _ (lipschitzWith_slabSpaceMap_chartInv Φ τ)
      (spatialSecondFDerivL v)‖ ≤ 2 * ‖spatialSecondFDerivL v‖ :=
    norm_compLipschitz_chartInv_le hα₁ Φ τ _
  have hDvm : ‖HolderSpace.compLipschitzL _ (lipschitzWith_slabSpaceMap_chartInv Φ τ)
      (spatialFDerivHolderL hα₁.le v)‖ ≤ 48 * ‖v‖ := by
    have h1 := norm_compLipschitz_chartInv_le hα₁ Φ τ (spatialFDerivHolderL hα₁.le v)
    have h2 : ‖spatialFDerivHolderL hα₁.le v‖ ≤ 24 * ‖v‖ := by
      have := norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul hα₁.le v
      linarith [norm_nonneg (valueHolderL hα₁.le v)]
    linarith
  have hd1 := norm_chartD1Holder_le hα₀ hα₁ hK₂i Φ τ
  have hd2 := norm_chartD2Holder_le hK₂i hKδi Φ τ
  have hhess : ‖spatialSecondFDerivL (pullbackAux hα₀ hα₁ hK₂i hKδi Φ hτ v)‖ ≤
      (2 * (6 + K₂_inv) ^ 2 + 48 * (K₂_inv + K_δ_inv)) * ‖v‖ := by
    rw [pullbackAux, spatialSecondFDerivL_mk]
    have hterm1 : ‖(bilinPrecompRight n).compHolder₂
        ((bilinPrecompLeft n).compHolder₂
          (HolderSpace.compLipschitzL _ (lipschitzWith_slabSpaceMap_chartInv Φ τ)
            (spatialSecondFDerivL v))
          (chartD1Holder hα₀ hα₁ hK₂i Φ τ))
        (chartD1Holder hα₀ hα₁ hK₂i Φ τ)‖ ≤ 2 * (6 + K₂_inv) ^ 2 * ‖v‖ := by
      have hA1 := (bilinPrecompLeft n).norm_compHolder₂_apply_le
        (HolderSpace.compLipschitzL _ (lipschitzWith_slabSpaceMap_chartInv Φ τ)
          (spatialSecondFDerivL v)) (chartD1Holder hα₀ hα₁ hK₂i Φ τ)
      have hA2 := (bilinPrecompRight n).norm_compHolder₂_apply_le
        ((bilinPrecompLeft n).compHolder₂
          (HolderSpace.compLipschitzL _ (lipschitzWith_slabSpaceMap_chartInv Φ τ)
            (spatialSecondFDerivL v)) (chartD1Holder hα₀ hα₁ hK₂i Φ τ))
        (chartD1Holder hα₀ hα₁ hK₂i Φ τ)
      have hD2v_le : ‖spatialSecondFDerivL v‖ ≤ ‖v‖ := by
        rw [ParabolicC2HolderSpace.norm_eq]
        linarith [norm_nonneg (valueL v), norm_nonneg (spatialFDerivL v),
          norm_nonneg (timeDerivL v)]
      calc ‖(bilinPrecompRight n).compHolder₂ _ _‖
          ≤ 1 * (1 * (2 * ‖v‖) * (6 + K₂_inv)) * (6 + K₂_inv) := by
            refine hA2.trans ?_
            have hbR := norm_bilinPrecompRight_le n
            have hbL := norm_bilinPrecompLeft_le n
            gcongr
            exact hA1.trans (by gcongr; exact hD2m.trans (by gcongr))
        _ = 2 * (6 + K₂_inv) ^ 2 * ‖v‖ := by ring
    have hterm2 : ‖(bilinPostcomp n).compHolder₂
        (HolderSpace.compLipschitzL _ (lipschitzWith_slabSpaceMap_chartInv Φ τ)
          (spatialFDerivHolderL hα₁.le v))
        (chartD2Holder hKδi Φ τ)‖ ≤ 48 * (K₂_inv + K_δ_inv) * ‖v‖ := by
      have hB := (bilinPostcomp n).norm_compHolder₂_apply_le
        (HolderSpace.compLipschitzL _ (lipschitzWith_slabSpaceMap_chartInv Φ τ)
          (spatialFDerivHolderL hα₁.le v)) (chartD2Holder hKδi Φ τ)
      have hbP := norm_bilinPostcomp_le n
      calc ‖(bilinPostcomp n).compHolder₂ _ _‖
          ≤ 1 * (48 * ‖v‖) * (K₂_inv + K_δ_inv) := hB.trans (by gcongr)
        _ = 48 * (K₂_inv + K_δ_inv) * ‖v‖ := by ring
    exact (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))
  have htime :
      ‖timeDerivL (pullbackAux hα₀ hα₁ hK₂i hKδi Φ hτ v)‖ ≤ 2 * ‖timeDerivL v‖ := by
    rw [pullbackAux, timeDerivL_mk]
    exact norm_compLipschitz_chartInv_le hα₁ Φ τ (timeDerivL v)
  rw [ParabolicC2HolderSpace.norm_eq, ParabolicC2HolderSpace.norm_eq v] at *
  have hv0 := norm_nonneg (valueL v)
  have hv1 := norm_nonneg (spatialFDerivL v)
  have hv2 := norm_nonneg (spatialSecondFDerivL v)
  have hvt := norm_nonneg (timeDerivL v)
  linarith

/-- Nonlinear pullback `v ↦ ((x, t) ↦ v (Φ⁻¹ x, t))` as a continuous linear operator on
`ParabolicC2HolderSpace`. -/
def pullbackParabolicC2 {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv) {z₀ : EuclideanSpace ℝ (Fin n)}
    (Φ : StraightenedBoundaryChart (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀)
    {τ : ℝ} (hτ : 0 < τ) :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ →L[ℝ]
      ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ :=
  LinearMap.mkContinuous
    { toFun := pullbackAux hα₀ hα₁ hK₂i hKδi Φ hτ
      map_add' := fun u v ↦ ParabolicC2HolderSpace.ext fun p ↦ by
        simp [pullbackAux]
      map_smul' := fun c u ↦ ParabolicC2HolderSpace.ext fun p ↦ by
        simp [pullbackAux] }
    (5 + 2 * (6 + K₂_inv) ^ 2 + 48 * (K₂_inv + K_δ_inv))
    (norm_pullbackAux_le hα₀ hα₁ hK₂i hKδi Φ hτ)

private theorem pullbackParabolicC2_eq {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv) {z₀ : EuclideanSpace ℝ (Fin n)}
    (Φ : StraightenedBoundaryChart (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀)
    {τ : ℝ} (hτ : 0 < τ)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ) :
    pullbackParabolicC2 hα₀ hα₁ hK₂i hKδi Φ hτ v =
      pullbackAux hα₀ hα₁ hK₂i hKδi Φ hτ v :=
  (rfl)

@[simp]
theorem pullbackParabolicC2_apply {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv) {z₀ : EuclideanSpace ℝ (Fin n)}
    (Φ : StraightenedBoundaryChart (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀)
    {τ : ℝ} (hτ : 0 < τ)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    pullbackParabolicC2 hα₀ hα₁ hK₂i hKδi Φ hτ v p = v (slabSpaceMap Φ.invFun p) := by
  rw [pullbackParabolicC2_eq]
  simp [pullbackAux]

theorem norm_pullbackParabolicC2_apply_le {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv) {z₀ : EuclideanSpace ℝ (Fin n)}
    (Φ : StraightenedBoundaryChart (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀)
    {τ : ℝ} (hτ : 0 < τ)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ) :
    ‖pullbackParabolicC2 hα₀ hα₁ hK₂i hKδi Φ hτ v‖ ≤
      (5 + 2 * (6 + K₂_inv) ^ 2 + 48 * (K₂_inv + K_δ_inv)) * ‖v‖ := by
  rw [pullbackParabolicC2_eq]
  exact norm_pullbackAux_le hα₀ hα₁ hK₂i hKδi Φ hτ v

@[simp]
theorem timeDerivL_pullbackParabolicC2 {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv) {z₀ : EuclideanSpace ℝ (Fin n)}
    (Φ : StraightenedBoundaryChart (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀)
    {τ : ℝ} (hτ : 0 < τ)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    timeDerivL (pullbackParabolicC2 hα₀ hα₁ hK₂i hKδi Φ hτ v) p =
      timeDerivL v (slabSpaceMap Φ.invFun p) := by
  rw [pullbackParabolicC2_eq]
  simp [pullbackAux]

@[simp]
theorem spatialFDerivL_pullbackParabolicC2 {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv) {z₀ : EuclideanSpace ℝ (Fin n)}
    (Φ : StraightenedBoundaryChart (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀)
    {τ : ℝ} (hτ : 0 < τ)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    spatialFDerivL (pullbackParabolicC2 hα₀ hα₁ hK₂i hKδi Φ hτ v) p =
      (spatialFDerivL v (slabSpaceMap Φ.invFun p)).comp
        (fderiv ℝ Φ.invFun p.1.space) := by
  rw [pullbackParabolicC2_eq]
  ext w
  simp [pullbackAux, chartD1Holder_apply]

/-- Lower-order Hölder bound for `pullbackParabolicC2` in terms of `valueHolderL v` and
`spatialFDerivHolderL v` alone. -/
theorem norm_valueHolderL_add_spatialFDerivHolderL_pullbackParabolicC2_le
    {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv) {z₀ : EuclideanSpace ℝ (Fin n)}
    (Φ : StraightenedBoundaryChart (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀)
    {τ : ℝ} (hτ : 0 < τ)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ) :
    ‖valueHolderL hα₁.le (pullbackParabolicC2 hα₀ hα₁ hK₂i hKδi Φ hτ v)‖ +
        ‖spatialFDerivHolderL hα₁.le
          (pullbackParabolicC2 hα₀ hα₁ hK₂i hKδi Φ hτ v)‖ ≤
      2 * (6 + K₂_inv) *
        (‖valueHolderL hα₁.le v‖ + ‖spatialFDerivHolderL hα₁.le v‖) := by
  let hm := lipschitzWith_slabSpaceMap_chartInv Φ τ
  have hval_eq : valueHolderL hα₁.le (pullbackParabolicC2 hα₀ hα₁ hK₂i hKδi Φ hτ v) =
      HolderSpace.compLipschitzL _ hm (valueHolderL hα₁.le v) := by
    ext p
    simp [HolderSpace.compLipschitzL_apply, pullbackParabolicC2_apply]
  have hgrad_eq :
      spatialFDerivHolderL hα₁.le (pullbackParabolicC2 hα₀ hα₁ hK₂i hKδi Φ hτ v) =
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n)) ℝ).compHolder₂
        (HolderSpace.compLipschitzL _ hm (spatialFDerivHolderL hα₁.le v))
        (chartD1Holder hα₀ hα₁ hK₂i Φ τ) := by
    ext p w
    simp [HolderSpace.compLipschitzL_apply, spatialFDerivL_pullbackParabolicC2,
      chartD1Holder_apply]
  have hval_le :
      ‖valueHolderL hα₁.le (pullbackParabolicC2 hα₀ hα₁ hK₂i hKδi Φ hτ v)‖ ≤
      2 * ‖valueHolderL hα₁.le v‖ := by
    rw [hval_eq]
    exact norm_compLipschitz_chartInv_le hα₁ Φ τ (valueHolderL hα₁.le v)
  have hgrad_le :
      ‖spatialFDerivHolderL hα₁.le (pullbackParabolicC2 hα₀ hα₁ hK₂i hKδi Φ hτ v)‖ ≤
      2 * (6 + K₂_inv) * ‖spatialFDerivHolderL hα₁.le v‖ := by
    rw [hgrad_eq]
    have hcomp := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)) ℝ).norm_compHolder₂_apply_le
      (HolderSpace.compLipschitzL _ hm (spatialFDerivHolderL hα₁.le v))
      (chartD1Holder hα₀ hα₁ hK₂i Φ τ)
    have hnormC : ‖ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n)) ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun L₁ L₂ ↦ by
        simpa using ContinuousLinearMap.opNorm_comp_le L₁ L₂
    have h1 := norm_compLipschitz_chartInv_le hα₁ Φ τ (spatialFDerivHolderL hα₁.le v)
    have h2 := norm_chartD1Holder_le hα₀ hα₁ hK₂i Φ τ
    calc _ ≤ 1 * (2 * ‖spatialFDerivHolderL hα₁.le v‖) * (6 + K₂_inv) :=
          hcomp.trans (by gcongr)
      _ = 2 * (6 + K₂_inv) * ‖spatialFDerivHolderL hα₁.le v‖ := by ring
  have h6 : (2 : ℝ) ≤ 2 * (6 + K₂_inv) := by linarith
  have hval_le' :
      ‖valueHolderL hα₁.le (pullbackParabolicC2 hα₀ hα₁ hK₂i hKδi Φ hτ v)‖ ≤
      2 * (6 + K₂_inv) * ‖valueHolderL hα₁.le v‖ :=
    hval_le.trans (mul_le_mul_of_nonneg_right h6 (norm_nonneg _))
  linarith

/-- Frozen-principal-coefficient error `Δ_x (v ∘ Φ⁻¹) - (Δ_w v) ∘ Φ⁻¹ - lowerErr`
in `HolderSpace`. -/
def pullbackPrincipalErr {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv : ℝ}
    (hK₂i : 0 ≤ K₂_inv) {z₀ : EuclideanSpace ℝ (Fin n)}
    (Φ : StraightenedBoundaryChart (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀)
    {τ : ℝ} (hτ : 0 < τ)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ) :
    HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
  let hm := lipschitzWith_slabSpaceMap_chartInv Φ τ
  let d1 := chartD1Holder hα₀ hα₁ hK₂i Φ τ
  let L := d1 - HolderSpace.const Φ.derivAtZero.symm.toLinearIsometry.toContinuousLinearMap
  let D2v_m := HolderSpace.compLipschitzL _ hm (spatialSecondFDerivL v)
  (tracePrecompLeft n).compHolder₂ L ((bilinPrecompRight n).compHolder₂ D2v_m d1) +
    (tracePrecompRight n).compHolder₂ L
      ((bilinPrecompLeft n).compHolder₂ D2v_m
        (HolderSpace.const Φ.derivAtZero.symm.toLinearIsometry.toContinuousLinearMap))

/-- Lower-order curvature error `∑_k Dv(Φ⁻¹ x, t)(D²Φ⁻¹(x) e_k e_k)` as an element of
`HolderSpace`. -/
def pullbackLowerErr {α : ℝ≥0} (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv : ℝ}
    (hKδi : 0 ≤ K_δ_inv) {z₀ : EuclideanSpace ℝ (Fin n)}
    (Φ : StraightenedBoundaryChart (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀)
    {τ : ℝ} (hτ : 0 < τ)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ) :
    HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
  let hm := lipschitzWith_slabSpaceMap_chartInv Φ τ
  let Dv_m := HolderSpace.compLipschitzL _ hm (spatialFDerivHolderL hα₁.le v)
  let d2 := chartD2Holder hKδi Φ τ
  HolderSpace.compLeftL traceL ((bilinPostcomp n).compHolder₂ Dv_m d2)

/-- Exact Laplacian decomposition of `pullbackParabolicC2 Φ v` into the straightened Laplacian
plus `pullbackPrincipalErr` and `pullbackLowerErr`. -/
theorem laplacian_pullbackParabolicC2_eq {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv) {z₀ : EuclideanSpace ℝ (Fin n)}
    (Φ : StraightenedBoundaryChart (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀)
    {τ : ℝ} (hτ : 0 < τ)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    traceL (spatialSecondFDerivL (pullbackParabolicC2 hα₀ hα₁ hK₂i hKδi Φ hτ v) p) =
      traceL (spatialSecondFDerivL v (slabSpaceMap Φ.invFun p)) +
        pullbackPrincipalErr hα₀ hα₁ hK₂i Φ hτ v p +
        pullbackLowerErr hα₁ hKδi Φ hτ v p := by
  obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
  set Q := Φ.derivAtZero.symm
  set H := spatialSecondFDerivL v (slabMk (Φ.invFun x) t)
  set A := fderiv ℝ Φ.invFun x
  set L := A - Q.toLinearIsometry.toContinuousLinearMap
  have hQ_trace : ∑ i, H (Q (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i))
      (Q (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i)) = traceL H := by
    set g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ v (slabMk y t)
    have h1 := congrFun (laplacian_comp_linearIsometryEquiv_right Q g) (Q.symm (Φ.invFun x))
    simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply] at h1
    have h2 := laplacian_comp_continuousLinearEquiv_right_apply Q.toContinuousLinearEquiv
      (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))) g (Q.symm (Φ.invFun x))
    have h_eq : g ∘ Q.toContinuousLinearEquiv = g ∘ Q := rfl
    rw [h_eq, h1, laplacian_eq_traceL, v.fderiv_fderiv_eq t (Φ.invFun x)] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      LinearIsometryEquiv.apply_symm_apply]
    exact (ParabolicC2HolderSpace.iteratedFDeriv_two_apply v t (Φ.invFun x)
      ![Q (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i),
        Q (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i)]).symm
  have hhess_eval : ∀ e : EuclideanSpace ℝ (Fin n),
      spatialSecondFDerivL (pullbackParabolicC2 hα₀ hα₁ hK₂i hKδi Φ hτ v)
        (slabMk x t) e e =
        H (A e) (A e) +
          spatialFDerivL v (slabMk (Φ.invFun x) t)
            (fderiv ℝ (fderiv ℝ Φ.invFun) x e e) := by
    intro e
    rw [pullbackParabolicC2_eq, pullbackAux, spatialSecondFDerivL_mk, HolderSpace.add_apply]
    simp only [_root_.add_apply, ContinuousLinearMap.compHolder₂_apply,
      bilinPrecompRight_apply, bilinPrecompLeft_apply, bilinPostcomp_apply,
      HolderSpace.compLipschitzL_apply, chartD1Holder_apply, chartD2Holder_apply,
      slabSpaceMap_slabMk, space_slabMk, spatialFDerivHolderL_apply]
    rfl
  have hlow_eq : pullbackLowerErr hα₁ hKδi Φ hτ v (slabMk x t) =
      ∑ i, spatialFDerivL v (slabMk (Φ.invFun x) t)
        (fderiv ℝ (fderiv ℝ Φ.invFun) x
          (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i)
          (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i)) := by
    dsimp only [pullbackLowerErr]
    rw [HolderSpace.compLeftL_apply, traceL_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ContinuousLinearMap.compHolder₂_apply, bilinPostcomp_apply,
      HolderSpace.compLipschitzL_apply, chartD2Holder_apply, slabSpaceMap_slabMk,
      space_slabMk, spatialFDerivHolderL_apply]
  have hpe_pt : pullbackPrincipalErr hα₀ hα₁ hK₂i Φ hτ v (slabMk x t) =
      (∑ i, H (L (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i))
          (A (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i))) +
      (∑ i, H (Q (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i))
          (L (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i))) := by
    dsimp only [pullbackPrincipalErr]
    rw [HolderSpace.add_apply]
    congr 1
    · rw [ContinuousLinearMap.compHolder₂_apply, tracePrecompLeft_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ContinuousLinearMap.compHolder₂_apply, bilinPrecompRight_apply,
        HolderSpace.compLipschitzL_apply, HolderSpace.sub_apply, HolderSpace.const_apply,
        chartD1Holder_apply, slabSpaceMap_slabMk, space_slabMk]
    · rw [ContinuousLinearMap.compHolder₂_apply, tracePrecompRight_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ContinuousLinearMap.compHolder₂_apply, bilinPrecompLeft_apply,
        HolderSpace.compLipschitzL_apply, HolderSpace.sub_apply, HolderSpace.const_apply,
        chartD1Holder_apply, slabSpaceMap_slabMk, space_slabMk]
      rfl
  rw [slabSpaceMap_slabMk, traceL_apply, ← hQ_trace, hpe_pt, hlow_eq,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set e := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i
  rw [hhess_eval e]
  have hA : A e = Q e + L e := by
    change A e = Q e + (A e - Q e)
    abel
  have hlin : H (A e) (A e) = H (Q e) (Q e) + H (L e) (A e) + H (Q e) (L e) := by
    rw [hA]
    simp only [map_add, _root_.add_apply]
    ring
  linarith

/-- Norm bound for `pullbackLowerErr` in terms of `spatialFDerivHolderL v` alone. -/
theorem norm_pullbackLowerErr_le {α : ℝ≥0} (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv) {z₀ : EuclideanSpace ℝ (Fin n)}
    (Φ : StraightenedBoundaryChart (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀)
    {τ : ℝ} (hτ : 0 < τ)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ) :
    ‖pullbackLowerErr hα₁ hKδi Φ hτ v‖ ≤
      2 * (n : ℝ) * (K₂_inv + K_δ_inv) * ‖spatialFDerivHolderL hα₁.le v‖ := by
  have htrace : ‖traceL (E := EuclideanSpace ℝ (Fin n)) (F := ℝ)‖ ≤ n := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg n) fun H ↦ ?_
    rw [traceL_apply]
    have hcard :
        (Finset.univ : Finset (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))))).card =
          n := by
      simp
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖H (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i)
          (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i)‖
        ≤ ∑ _i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))), ‖H‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have he := (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))).norm_eq_one i
          exact (H.le_opNorm₂ _ _).trans_eq (by rw [he]; ring)
      _ = (n : ℝ) * ‖H‖ := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
  let cL := HolderSpace.compLeftL (α := α) (X := slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
    (traceL (E := EuclideanSpace ℝ (Fin n)) (F := ℝ))
  let Bv := (bilinPostcomp n).compHolder₂
    (HolderSpace.compLipschitzL _ (lipschitzWith_slabSpaceMap_chartInv Φ τ)
      (spatialFDerivHolderL hα₁.le v))
    (chartD2Holder hKδi Φ τ)
  have h1 : ‖cL Bv‖ ≤ ‖traceL (E := EuclideanSpace ℝ (Fin n)) (F := ℝ)‖ * ‖Bv‖ :=
    (cL.le_opNorm Bv).trans (mul_le_mul_of_nonneg_right (HolderSpace.norm_compLeftL_le _)
      (norm_nonneg Bv))
  have h2 := (bilinPostcomp n).norm_compHolder₂_apply_le
    (HolderSpace.compLipschitzL _ (lipschitzWith_slabSpaceMap_chartInv Φ τ)
      (spatialFDerivHolderL hα₁.le v))
    (chartD2Holder hKδi Φ τ)
  have h3 := norm_compLipschitz_chartInv_le hα₁ Φ τ (spatialFDerivHolderL hα₁.le v)
  have h4 := norm_chartD2Holder_le hK₂i hKδi Φ τ
  have hP := norm_bilinPostcomp_le n
  calc ‖pullbackLowerErr hα₁ hKδi Φ hτ v‖
      ≤ ‖traceL (E := EuclideanSpace ℝ (Fin n)) (F := ℝ)‖ * ‖Bv‖ := h1
    _ ≤ (n : ℝ) *
        (1 * (2 * ‖spatialFDerivHolderL hα₁.le v‖) * (K₂_inv + K_δ_inv)) := by
        gcongr
        exact h2.trans (by gcongr)
    _ = 2 * (n : ℝ) * (K₂_inv + K_δ_inv) * ‖spatialFDerivHolderL hα₁.le v‖ := by ring

/-- Pointwise supremum bound for `ζ * pullbackPrincipalErr Φ v`. -/
theorem norm_bcf_mul_pullbackPrincipalErr_le {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv : ℝ}
    (hK₂i : 0 ≤ K₂_inv) {z₀ : EuclideanSpace ℝ (Fin n)}
    (Φ : StraightenedBoundaryChart (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀)
    {τ : ℝ} (hτ : 0 < τ)
    (ζ : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hζ_le : ∀ p, ‖ζ p‖ ≤ 1)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ) :
    ‖((ContinuousLinearMap.mul ℝ ℝ).compHolder₂ ζ
        (pullbackPrincipalErr hα₀ hα₁ hK₂i Φ hτ v)).toBoundedContinuousFunction‖ ≤
      9 * (n : ℝ) * ‖(spatialSecondFDerivL v).toBoundedContinuousFunction‖ := by
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun p ↦ ?_
  rw [HolderSpace.coe_toBoundedContinuousFunction, ContinuousLinearMap.compHolder₂_apply,
    ContinuousLinearMap.mul_apply', norm_mul]
  set Q := Φ.derivAtZero.symm.toLinearIsometry.toContinuousLinearMap
  have hQ : ‖Q‖ ≤ 1 := Φ.derivAtZero.symm.toLinearIsometry.norm_toContinuousLinearMap_le
  have hL : ‖fderiv ℝ Φ.invFun p.1.space - Q‖ ≤ 3 := by
    refine (norm_sub_le _ _).trans ?_
    linarith [Φ.norm_fderiv_invFun p.1.space]
  have hD2 : ‖spatialSecondFDerivL v (slabSpaceMap Φ.invFun p)‖ ≤
      ‖(spatialSecondFDerivL v).toBoundedContinuousFunction‖ := by
    simpa only [HolderSpace.coe_toBoundedContinuousFunction] using
      (spatialSecondFDerivL v).toBoundedContinuousFunction.norm_coe_le_norm
        (slabSpaceMap Φ.invFun p)
  have hP1 : ‖(tracePrecompLeft n) (fderiv ℝ Φ.invFun p.1.space - Q)
      (bilinPrecompRight n (spatialSecondFDerivL v (slabSpaceMap Φ.invFun p))
        (fderiv ℝ Φ.invFun p.1.space))‖ ≤
      6 * (n : ℝ) * ‖(spatialSecondFDerivL v).toBoundedContinuousFunction‖ := by
    have h1 := (tracePrecompLeft n).le_opNorm₂ (fderiv ℝ Φ.invFun p.1.space - Q)
      (bilinPrecompRight n (spatialSecondFDerivL v (slabSpaceMap Φ.invFun p))
        (fderiv ℝ Φ.invFun p.1.space))
    have h2 := (bilinPrecompRight n).le_opNorm₂
      (spatialSecondFDerivL v (slabSpaceMap Φ.invFun p)) (fderiv ℝ Φ.invFun p.1.space)
    have ht1 := norm_tracePrecompLeft_le n
    have hbR := norm_bilinPrecompRight_le n
    have hd1 := Φ.norm_fderiv_invFun p.1.space
    have h2' : ‖bilinPrecompRight n (spatialSecondFDerivL v (slabSpaceMap Φ.invFun p))
        (fderiv ℝ Φ.invFun p.1.space)‖ ≤
        1 * ‖(spatialSecondFDerivL v).toBoundedContinuousFunction‖ * 2 :=
      h2.trans (by gcongr)
    calc _ ≤ (n : ℝ) * 3 *
          (1 * ‖(spatialSecondFDerivL v).toBoundedContinuousFunction‖ * 2) :=
          h1.trans (by gcongr)
      _ = 6 * (n : ℝ) * ‖(spatialSecondFDerivL v).toBoundedContinuousFunction‖ := by ring
  have hP2 : ‖(tracePrecompRight n) (fderiv ℝ Φ.invFun p.1.space - Q)
      (bilinPrecompLeft n (spatialSecondFDerivL v (slabSpaceMap Φ.invFun p)) Q)‖ ≤
      3 * (n : ℝ) * ‖(spatialSecondFDerivL v).toBoundedContinuousFunction‖ := by
    have h1 := (tracePrecompRight n).le_opNorm₂ (fderiv ℝ Φ.invFun p.1.space - Q)
      (bilinPrecompLeft n (spatialSecondFDerivL v (slabSpaceMap Φ.invFun p)) Q)
    have h2 := (bilinPrecompLeft n).le_opNorm₂
      (spatialSecondFDerivL v (slabSpaceMap Φ.invFun p)) Q
    have ht2 := norm_tracePrecompRight_le n
    have hbL := norm_bilinPrecompLeft_le n
    have h2' : ‖bilinPrecompLeft n (spatialSecondFDerivL v (slabSpaceMap Φ.invFun p)) Q‖ ≤
        1 * ‖(spatialSecondFDerivL v).toBoundedContinuousFunction‖ * 1 :=
      h2.trans (by gcongr)
    calc _ ≤ (n : ℝ) * 3 *
          (1 * ‖(spatialSecondFDerivL v).toBoundedContinuousFunction‖ * 1) :=
          h1.trans (by gcongr)
      _ = 3 * (n : ℝ) * ‖(spatialSecondFDerivL v).toBoundedContinuousFunction‖ := by ring
  have hpe : pullbackPrincipalErr hα₀ hα₁ hK₂i Φ hτ v p =
      (tracePrecompLeft n) (fderiv ℝ Φ.invFun p.1.space - Q)
        (bilinPrecompRight n (spatialSecondFDerivL v (slabSpaceMap Φ.invFun p))
          (fderiv ℝ Φ.invFun p.1.space)) +
      (tracePrecompRight n) (fderiv ℝ Φ.invFun p.1.space - Q)
        (bilinPrecompLeft n (spatialSecondFDerivL v (slabSpaceMap Φ.invFun p)) Q) := by
    dsimp only [pullbackPrincipalErr]
    simp only [HolderSpace.add_apply, ContinuousLinearMap.compHolder₂_apply,
      HolderSpace.sub_apply, HolderSpace.const_apply, HolderSpace.compLipschitzL_apply,
      chartD1Holder_apply, Q]
  rw [hpe]
  calc ‖ζ p‖ * ‖_ + _‖
      ≤ 1 * (6 * (n : ℝ) * ‖(spatialSecondFDerivL v).toBoundedContinuousFunction‖ +
          3 * (n : ℝ) * ‖(spatialSecondFDerivL v).toBoundedContinuousFunction‖) :=
        mul_le_mul (hζ_le p) ((norm_add_le _ _).trans (add_le_add hP1 hP2))
          (norm_nonneg _) zero_le_one
    _ = 9 * (n : ℝ) * ‖(spatialSecondFDerivL v).toBoundedContinuousFunction‖ := by ring

private lemma norm_lsmul_compHolder₂_le {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {α : ℝ≥0}
    (ζ : HolderSpace α X ℝ) (hζ_le : ∀ p, ‖ζ p‖ ≤ 1) (M : HolderSpace α X Y) :
    ‖(ContinuousLinearMap.lsmul ℝ ℝ (E := Y)).compHolder₂ ζ M‖ ≤
      ‖M‖ + (nnHolderNorm α (ζ : _ → _) : ℝ) * ‖M.toBoundedContinuousFunction‖ ∧
    ‖((ContinuousLinearMap.lsmul ℝ ℝ (E := Y)).compHolder₂
        ζ M).toBoundedContinuousFunction‖ ≤
      ‖M.toBoundedContinuousFunction‖ := by
  constructor
  · have h :=
      (ContinuousLinearMap.lsmul ℝ ℝ (E := Y)).norm_compHolder₂_apply_le_of_eq_zero ζ M
        (s := Set.univ) (δ := 1) (fun p _ ↦ by simpa using hζ_le p)
        (fun p hp ↦ (hp (mem_univ p)).elim)
    have hl : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Y)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_lsmul_le
    refine h.trans ?_
    have hnn : 0 ≤ ((1 : ℝ≥0) : ℝ) * ‖M‖ +
        (nnHolderNorm α (ζ : _ → _) : ℝ) * ‖M.toBoundedContinuousFunction‖ := by
      positivity
    exact (mul_le_mul_of_nonneg_right hl hnn).trans_eq (by norm_num)
  · refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun p ↦ ?_
    rw [HolderSpace.coe_toBoundedContinuousFunction, ContinuousLinearMap.compHolder₂_apply,
      ContinuousLinearMap.lsmul_apply, norm_smul]
    have hMp : ‖M p‖ ≤ ‖M.toBoundedContinuousFunction‖ := by
      simpa only [HolderSpace.coe_toBoundedContinuousFunction] using
        M.toBoundedContinuousFunction.norm_coe_le_norm p
    exact (mul_le_mul (hζ_le p) hMp (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

private lemma norm_trace_lsmul_le {X Y Z : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {α : ℝ≥0} (B : Y →L[ℝ] Z →L[ℝ] ℝ) {K_B : ℝ} (hKB : ‖B‖ ≤ K_B)
    (L : HolderSpace α X Y) (ζ : HolderSpace α X ℝ) (M : HolderSpace α X Z)
    {S : Set X} {δL L_semi M_norm M_bcf : ℝ}
    (hδL : 0 ≤ δL) (hL_semi_nn : 0 ≤ L_semi)
    (hζ_le : ∀ p, ‖ζ p‖ ≤ 1) (hζ_supp : ∀ p ∉ S, ζ p = 0)
    (hL_S : ∀ p ∈ S, ‖L p‖ ≤ δL)
    (hL_semi : (nnHolderNorm α (L : _ → _) : ℝ) ≤ L_semi)
    (hM_norm : ‖M‖ ≤ M_norm)
    (hM_bcf : ‖M.toBoundedContinuousFunction‖ ≤ M_bcf) :
    ‖B.compHolder₂ L ((ContinuousLinearMap.lsmul ℝ ℝ (E := Z)).compHolder₂ ζ M)‖ ≤
      K_B * (δL * (M_norm + (nnHolderNorm α (ζ : _ → _) : ℝ) * M_bcf) +
        L_semi * M_bcf) := by
  have hKB_nn : 0 ≤ K_B := (norm_nonneg B).trans hKB
  obtain ⟨hG_base, hG_bcf_base⟩ := norm_lsmul_compHolder₂_le ζ hζ_le M
  have hG_norm : ‖(ContinuousLinearMap.lsmul ℝ ℝ (E := Z)).compHolder₂ ζ M‖ ≤
      M_norm + (nnHolderNorm α (ζ : _ → _) : ℝ) * M_bcf :=
    hG_base.trans (add_le_add hM_norm
      (mul_le_mul_of_nonneg_left hM_bcf (NNReal.coe_nonneg (nnHolderNorm α (ζ : _ → _)))))
  have hG_bcf :
      ‖((ContinuousLinearMap.lsmul ℝ ℝ (E := Z)).compHolder₂ ζ M).toBoundedContinuousFunction‖ ≤
        M_bcf :=
    hG_bcf_base.trans hM_bcf
  have hG_zero : ∀ p ∉ S,
      ((ContinuousLinearMap.lsmul ℝ ℝ (E := Z)).compHolder₂ ζ M) p = 0 := fun p hp ↦ by
    rw [ContinuousLinearMap.compHolder₂_apply, hζ_supp p hp,
      ContinuousLinearMap.lsmul_apply, zero_smul]
  have hT := B.norm_compHolder₂_apply_le_of_eq_zero L
    ((ContinuousLinearMap.lsmul ℝ ℝ (E := Z)).compHolder₂ ζ M) (s := S) (δ := (⟨δL, hδL⟩ : ℝ≥0))
    (fun p hp ↦ hL_S p hp) hG_zero
  exact hT.trans (mul_le_mul hKB
    (add_le_add (mul_le_mul_of_nonneg_left hG_norm hδL)
      (mul_le_mul hL_semi hG_bcf (norm_nonneg _) hL_semi_nn))
    (add_nonneg (mul_nonneg hδL (norm_nonneg _))
      (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _))) hKB_nn)

/-- Small-radius / small-time localized Hölder bound for `ζ * pullbackPrincipalErr Φ v` when
`ζ` is supported in `{‖x - z₀‖ ≤ 3r}` and bounded by `1`. -/
theorem norm_mul_pullbackPrincipalErr_le {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hr : 0 < r) {z₀ : EuclideanSpace ℝ (Fin n)}
    (Φ : StraightenedBoundaryChart (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀)
    {τ : ℝ} (hτ : 0 < τ)
    (ζ : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hζ_le : ∀ p, ‖ζ p‖ ≤ 1)
    (hζ_supp : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ,
      3 * r < ‖p.1.space - z₀‖ → ζ p = 0)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ) :
    ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂ ζ
        (pullbackPrincipalErr hα₀ hα₁ hK₂i Φ hτ v)‖ ≤
      (6 * (n : ℝ) * K₂_inv * (7 + K₂_inv)) * r * ‖v‖ +
        (3 * (n : ℝ) * (3 * K₂_inv * r * (nnHolderNorm α (ζ : _ → _) : ℝ) +
          (K₂_inv + 4))) *
          ‖(spatialSecondFDerivL v).toBoundedContinuousFunction‖ := by
  let Q := Φ.derivAtZero.symm.toLinearIsometry.toContinuousLinearMap
  let hm := lipschitzWith_slabSpaceMap_chartInv Φ τ
  let d1 := chartD1Holder hα₀ hα₁ hK₂i Φ τ
  let L := d1 - HolderSpace.const Q
  let D2v_m := HolderSpace.compLipschitzL _ hm (spatialSecondFDerivL v)
  let M₁ := (bilinPrecompRight n).compHolder₂ D2v_m d1
  let M₂ := (bilinPrecompLeft n).compHolder₂ D2v_m (HolderSpace.const Q)
  have hrew : (ContinuousLinearMap.mul ℝ ℝ).compHolder₂ ζ
      (pullbackPrincipalErr hα₀ hα₁ hK₂i Φ hτ v) =
      (tracePrecompLeft n).compHolder₂ L
        ((ContinuousLinearMap.lsmul ℝ ℝ).compHolder₂ ζ M₁) +
      (tracePrecompRight n).compHolder₂ L
        ((ContinuousLinearMap.lsmul ℝ ℝ).compHolder₂ ζ M₂) := by
    ext p
    dsimp only [pullbackPrincipalErr, M₁, M₂, L, d1, D2v_m, Q]
    simp only [ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.mul_apply',
      HolderSpace.add_apply, ContinuousLinearMap.lsmul_apply, map_smul, smul_eq_mul, mul_add]
  rw [hrew]
  set S : Set (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :=
    {p | ‖p.1.space - z₀‖ ≤ 3 * r}
  have hζ_S : ∀ p ∉ S, ζ p = 0 := fun p hp ↦
    hζ_supp p (by simpa only [S, mem_ofPred_eq, not_le] using hp)
  have hL_S : ∀ p ∈ S, ‖L p‖ ≤ 3 * K₂_inv * r := fun p hp ↦ by
    have hpt : L p = fderiv ℝ Φ.invFun p.1.space - Q := by
      simp [L, d1, chartD1Holder_apply]
    rw [hpt]
    change ‖fderiv ℝ Φ.invFun p.1.space -
      Φ.derivAtZero.symm.toLinearIsometry.toContinuousLinearMap‖ ≤ 3 * K₂_inv * r
    rw [← Φ.fderiv_invFun_center]
    have hmv : ‖fderiv ℝ Φ.invFun p.1.space - fderiv ℝ Φ.invFun z₀‖ ≤
        K₂_inv * ‖p.1.space - z₀‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun x _ ↦
          (Φ.contDiff_invFun.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
        (fun x _ ↦ Φ.norm_fderiv2_invFun x) (mem_univ z₀) (mem_univ _)
    exact hmv.trans ((mul_le_mul_of_nonneg_left hp hK₂i).trans_eq (by ring))
  have hL_semi : (nnHolderNorm α (L : _ → _) : ℝ) ≤ K₂_inv + 4 := by
    have hhold : HolderWith (nnHolderNorm α (d1 : _ → _)) α (L : _ → _) := by
      intro p q
      simpa only [L, HolderSpace.sub_apply, HolderSpace.const_apply, edist_sub_right] using
        d1.holderWith p q
    exact (by exact_mod_cast hhold.nnholderNorm_le :
      (nnHolderNorm α (L : _ → _) : ℝ) ≤ (nnHolderNorm α (d1 : _ → _) : ℝ)).trans
      (nnHolderNorm_chartD1Holder_le hα₀ hα₁ hK₂i Φ τ)
  have hD2v_le : ‖spatialSecondFDerivL v‖ ≤ ‖v‖ := by
    rw [ParabolicC2HolderSpace.norm_eq]
    linarith [norm_nonneg (valueL v), norm_nonneg (spatialFDerivL v),
      norm_nonneg (timeDerivL v)]
  have hD2m_le : ‖D2v_m‖ ≤ 2 * ‖v‖ :=
    (norm_compLipschitz_chartInv_le hα₁ Φ τ (spatialSecondFDerivL v)).trans (by gcongr)
  have hQ_le : ‖Q‖ ≤ 1 := Φ.derivAtZero.symm.toLinearIsometry.norm_toContinuousLinearMap_le
  have hM₁_bcf : ‖M₁.toBoundedContinuousFunction‖ ≤
      2 * ‖(spatialSecondFDerivL v).toBoundedContinuousFunction‖ := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun p ↦ ?_
    rw [HolderSpace.coe_toBoundedContinuousFunction]
    dsimp only [M₁, D2v_m, d1]
    rw [ContinuousLinearMap.compHolder₂_apply, HolderSpace.compLipschitzL_apply,
      chartD1Holder_apply]
    have h1 := (bilinPrecompRight n).le_opNorm₂
      (spatialSecondFDerivL v (slabSpaceMap Φ.invFun p)) (fderiv ℝ Φ.invFun p.1.space)
    have hbR := norm_bilinPrecompRight_le n
    have hD2 : ‖spatialSecondFDerivL v (slabSpaceMap Φ.invFun p)‖ ≤
        ‖(spatialSecondFDerivL v).toBoundedContinuousFunction‖ := by
      simpa only [HolderSpace.coe_toBoundedContinuousFunction] using
        (spatialSecondFDerivL v).toBoundedContinuousFunction.norm_coe_le_norm
          (slabSpaceMap Φ.invFun p)
    have hd1 := Φ.norm_fderiv_invFun p.1.space
    calc _ ≤ 1 * ‖(spatialSecondFDerivL v).toBoundedContinuousFunction‖ * 2 :=
          h1.trans (by gcongr)
      _ = 2 * ‖(spatialSecondFDerivL v).toBoundedContinuousFunction‖ := by ring
  have hM₂_bcf : ‖M₂.toBoundedContinuousFunction‖ ≤
      ‖(spatialSecondFDerivL v).toBoundedContinuousFunction‖ := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun p ↦ ?_
    rw [HolderSpace.coe_toBoundedContinuousFunction]
    dsimp only [M₂, D2v_m]
    rw [ContinuousLinearMap.compHolder₂_apply, HolderSpace.compLipschitzL_apply,
      HolderSpace.const_apply]
    have h1 := (bilinPrecompLeft n).le_opNorm₂
      (spatialSecondFDerivL v (slabSpaceMap Φ.invFun p)) Q
    have hbL := norm_bilinPrecompLeft_le n
    have hD2 : ‖spatialSecondFDerivL v (slabSpaceMap Φ.invFun p)‖ ≤
        ‖(spatialSecondFDerivL v).toBoundedContinuousFunction‖ := by
      simpa only [HolderSpace.coe_toBoundedContinuousFunction] using
        (spatialSecondFDerivL v).toBoundedContinuousFunction.norm_coe_le_norm
          (slabSpaceMap Φ.invFun p)
    calc _ ≤ 1 * ‖(spatialSecondFDerivL v).toBoundedContinuousFunction‖ * 1 :=
          h1.trans (by gcongr)
      _ = ‖(spatialSecondFDerivL v).toBoundedContinuousFunction‖ := by ring
  have hM₁_norm : ‖M₁‖ ≤ 2 * (6 + K₂_inv) * ‖v‖ := by
    have h1 := (bilinPrecompRight n).norm_compHolder₂_apply_le D2v_m d1
    have hbR := norm_bilinPrecompRight_le n
    have hd1 := norm_chartD1Holder_le hα₀ hα₁ hK₂i Φ τ
    calc ‖M₁‖ ≤ 1 * (2 * ‖v‖) * (6 + K₂_inv) := h1.trans (by gcongr)
      _ = 2 * (6 + K₂_inv) * ‖v‖ := by ring
  have hM₂_norm : ‖M₂‖ ≤ 2 * ‖v‖ := by
    have h1 := (bilinPrecompLeft n).norm_compHolder₂_apply_le D2v_m (HolderSpace.const Q)
    have hbL := norm_bilinPrecompLeft_le n
    have hQ : ‖HolderSpace.const (α := α)
        (X := slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) Q‖ ≤ 1 :=
      (HolderSpace.norm_const_le _).trans hQ_le
    calc ‖M₂‖ ≤ 1 * (2 * ‖v‖) * 1 := h1.trans (by gcongr)
      _ = 2 * ‖v‖ := by ring
  have hB₁ := norm_trace_lsmul_le (tracePrecompLeft n) (norm_tracePrecompLeft_le n) L ζ M₁
    (by positivity) (by positivity) hζ_le hζ_S hL_S hL_semi hM₁_norm hM₁_bcf
  have hB₂ := norm_trace_lsmul_le (tracePrecompRight n) (norm_tracePrecompRight_le n) L ζ M₂
    (by positivity) (by positivity) hζ_le hζ_S hL_S hL_semi hM₂_norm hM₂_bcf
  refine (norm_add_le _ _).trans ((add_le_add hB₁ hB₂).trans_eq ?_)
  ring

end NonlinearPullback

end TauCeti.PDE
