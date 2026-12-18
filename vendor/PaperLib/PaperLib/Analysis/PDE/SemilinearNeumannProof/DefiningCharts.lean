module

public import PaperLib.Analysis.ParabolicEllipticSchauder.BoundaryStraightening
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniform $C^{2,\delta}$ Graph Charts and Straightened Charts from Defining Boundaries

This module bridges uniformly $C^{3,\alpha}$ defining-function boundaries
(`TauCeti.PDE.HasCkHolderDefiningBoundary`) on arbitrary (possibly unbounded) open Euclidean
domains $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$) to the uniform normal-preserving $C^{2,\delta}$
boundary straightening chart infrastructure of `BoundaryStraightening`:

1. `definingDomainBundle`: packages any domain $\Omega \subseteq \mathbb{R}^d$ together with
   `frontier Ω` and `-inwardUnitNormal Ω` into a `GaussGreenBundle d`.
2. `householderIso`: explicit Householder orthogonal linear isometry sending any unit vector to
   any target unit vector in `EuclideanSpace ℝ (Fin d)`.
3. `HasCkHolderDefiningBoundary.exists_hasCkHolderBoundary_two`: converts a uniform
   $C^{3,\alpha}$ defining-function boundary into a uniform $C^{2,\delta}$ rotated graph-chart
   boundary (`MeasureTheory.HasCkHolderBoundary 2 δ r₀' M' Ω`) via `GlobalDiffeoInverse`.
4. `exists_uniform_straightened_charts_of_defining`: produces uniform global normal-preserving
   $C^{2,\delta}$ boundary straightening charts
   `StraightenedBoundaryChart δ (definingDomainBundle Ω)` for every $z_0 \in \partial\Omega$ on
   possibly unbounded domains in every dimension $d \ge 1$.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal

open TauCeti.PDE

namespace PaperLib.PDE

/-! ### 1. Defining-Boundary Gauss–Green Bundle and Householder Orthogonal Isometry -/

section BundleAndHouseholder

variable {d : ℕ}

/-- Packages an open domain $\Omega \subseteq \mathbb{R}^d$ together with its topological frontier
and intrinsic outward unit normal `-inwardUnitNormal Ω` into a `GaussGreenBundle d`. -/
def definingDomainBundle (Ω : Set (EuclideanSpace ℝ (Fin d))) : GaussGreenBundle d where
  interiorSet := Ω
  boundarySet := frontier Ω
  interiorMeasure := 0
  boundaryMeasure := 0
  outwardNormal := fun x ↦ -inwardUnitNormal Ω x

@[simp] theorem definingDomainBundle_interiorSet (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    (definingDomainBundle Ω).interiorSet = Ω := by rfl

@[simp] theorem definingDomainBundle_boundarySet (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    (definingDomainBundle Ω).boundarySet = frontier Ω := by rfl

@[simp] theorem definingDomainBundle_outwardNormal (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    (definingDomainBundle Ω).outwardNormal x = -inwardUnitNormal Ω x := by rfl

/-- Householder reflection linear isometry along a unit vector `u` (`‖u‖ = 1`). -/
private def householderReflect {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearIsometryEquiv.ofLinearIsometry
    { toLinearMap :=
        { toFun := fun v ↦ v - (2 * ⟪v, u⟫_ℝ) • u
          map_add' := fun v w ↦ by
            rw [inner_add_left, mul_add, add_smul]
            abel
          map_smul' := fun r v ↦ by
            simp only [real_inner_smul_left, RingHom.id_apply, smul_sub, smul_smul]
            congr 2; ring }
      norm_map' := fun v ↦ by
        change ‖v - (2 * ⟪v, u⟫_ℝ) • u‖ = ‖v‖
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_smul, hu, mul_one,
          Real.norm_eq_abs, sq_abs, real_inner_smul_right]
        ring }
    { toFun := fun v ↦ v - (2 * ⟪v, u⟫_ℝ) • u
      map_add' := fun v w ↦ by
        rw [inner_add_left, mul_add, add_smul]
        abel
      map_smul' := fun r v ↦ by
        simp only [real_inner_smul_left, RingHom.id_apply, smul_sub, smul_smul]
        congr 2; ring }
    (by
      ext v
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
        inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
      have hcoef : 2 * (⟪v, u⟫_ℝ - 2 * ⟪v, u⟫_ℝ) = -(2 * ⟪v, u⟫_ℝ) := by ring
      rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel])
    (by
      ext v
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
        inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
      have hcoef : 2 * (⟪v, u⟫_ℝ - 2 * ⟪v, u⟫_ℝ) = -(2 * ⟪v, u⟫_ℝ) := by ring
      rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel])

/-- Orthogonal linear isometry sending a unit vector `a` to a unit vector `b`. -/
def householderIso {a b : EuclideanSpace ℝ (Fin d)} (_ha : ‖a‖ = 1) (_hb : ‖b‖ = 1) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := by
  classical
  exact if hab : a = b then LinearIsometryEquiv.refl ℝ _
  else
    let u : EuclideanSpace ℝ (Fin d) := ‖a - b‖⁻¹ • (a - b)
    have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
    have hu : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
    householderReflect hu

theorem householderIso_apply_self {a b : EuclideanSpace ℝ (Fin d)} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    householderIso ha hb a = b := by
  classical
  by_cases hab : a = b
  · simp [householderIso, hab]
  · have hdef : householderIso ha hb a =
        a - (2 * ⟪a, ‖a - b‖⁻¹ • (a - b)⟫_ℝ) • (‖a - b‖⁻¹ • (a - b)) := by
      dsimp only [householderIso]
      simp only [hab, ↓reduceDIte]
      rfl
    rw [hdef]
    have hne : ‖a - b‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab)
    have hsq : ‖a - b‖ ^ 2 = 2 * (1 - ⟪a, b⟫_ℝ) := by
      rw [norm_sub_sq_real, ha, hb]; ring
    have hinner : ⟪a, ‖a - b‖⁻¹ • (a - b)⟫_ℝ = ‖a - b‖⁻¹ * (1 - ⟪a, b⟫_ℝ) := by
      rw [real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, ha, one_pow]
    rw [hinner, smul_smul]
    have hcoef : 2 * (‖a - b‖⁻¹ * (1 - ⟪a, b⟫_ℝ)) * ‖a - b‖⁻¹ = 1 := by
      have h1 : 2 * (1 - ⟪a, b⟫_ℝ) = ‖a - b‖ ^ 2 := hsq.symm
      field_simp [hne]
      linarith
    rw [hcoef, one_smul, sub_sub_cancel]

end BundleAndHouseholder

/-! ### 2. From Uniform $C^{3,\alpha}$ Defining Functions to Uniform $C^{2,\delta}$ Graph Charts -/

section DefiningToGraphChart

variable {d : ℕ}

private lemma eq_zero_of_eq_zero_of_norm_gt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {g : E → F} (hg : Continuous g) {ρ : ℝ} (hρ : 0 < ρ)
    (h0 : ∀ y, ρ < ‖y‖ → g y = 0) {y : E} (hy : ρ ≤ ‖y‖) : g y = 0 := by
  rcases eq_or_lt_of_le hy with heq | hlt
  · have hlim : Tendsto (fun n : ℕ ↦ ((1 : ℝ) + 1 / ((n : ℝ) + 1)) • y) atTop (𝓝 y) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 ((1 : ℝ) + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using h1.smul (tendsto_const_nhds (x := y))
    have hval : Tendsto (fun n : ℕ ↦ g (((1 : ℝ) + 1 / ((n : ℝ) + 1)) • y)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' (.of_forall fun n ↦ ?_)
      symm; refine h0 _ ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity), ← heq]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      nlinarith
    exact tendsto_nhds_unique (hg.continuousAt.tendsto.comp hlim) hval
  · exact h0 y hlt

private lemma norm_iteratedFDeriv_two_sub_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (a b : E) :
    ‖iteratedFDeriv ℝ 2 f a - iteratedFDeriv ℝ 2 f b‖ ≤
      ‖fderiv ℝ (fderiv ℝ f) a - fderiv ℝ (fderiv ℝ f) b‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m ↦ ?_
  have happ : (iteratedFDeriv ℝ 2 f a - iteratedFDeriv ℝ 2 f b) m =
      (fderiv ℝ (fderiv ℝ f) a - fderiv ℝ (fderiv ℝ f) b) (m 0) (m 1) := by
    simp [iteratedFDeriv_two_apply]
  rw [happ]
  refine ((fderiv ℝ (fderiv ℝ f) a - fderiv ℝ (fderiv ℝ f) b).le_opNorm₂ (m 0) (m 1)).trans ?_
  simp [Fin.prod_univ_two, mul_assoc]

private lemma norm_iteratedFDeriv_three_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖ = ‖iteratedFDeriv ℝ 3 f x‖ := by
  rw [← norm_iteratedFDeriv_one (fderiv ℝ (fderiv ℝ f)), norm_iteratedFDeriv_fderiv,
    norm_iteratedFDeriv_fderiv]

private lemma fderiv_comp_affine_isometry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hφ : ContDiff ℝ 3 φ) (z₀ : E) (Q : E ≃ₗᵢ[ℝ] E) :
    let Φ : E → ℝ := fun y ↦ φ (z₀ + Q.symm y)
    ContDiff ℝ 3 Φ ∧
    (∀ y, fderiv ℝ Φ y = (fderiv ℝ φ (z₀ + Q.symm y)).comp
      Q.symm.toLinearIsometry.toContinuousLinearMap) ∧
    (∀ m ≤ 3, ∀ y, ‖iteratedFDeriv ℝ m Φ y‖ = ‖iteratedFDeriv ℝ m φ (z₀ + Q.symm y)‖) := by
  intro Φ
  let A : E → E := fun y ↦ z₀ + Q.symm y
  have hA_cd : ContDiff ℝ ∞ A :=
    contDiff_const.add Q.symm.toLinearIsometry.toContinuousLinearMap.contDiff
  have hΦ_cd : ContDiff ℝ 3 Φ := hφ.comp (hA_cd.of_le (by simp))
  refine ⟨hΦ_cd, fun y ↦ ?_, fun m hm y ↦ ?_⟩
  · have hA_fd : HasFDerivAt A Q.symm.toLinearIsometry.toContinuousLinearMap y := by
      simpa [A] using
        (hasFDerivAt_const z₀ y).fun_add Q.symm.toLinearIsometry.toContinuousLinearMap.hasFDerivAt
    exact ((hφ.differentiable (by norm_num) (A y)).hasFDerivAt.comp y hA_fd).fderiv
  · have hcomp : Φ = (fun w ↦ φ (z₀ + w)) ∘ Q.symm.toLinearIsometry.toContinuousLinearMap := rfl
    have hshift_cd : ContDiff ℝ 3 (fun w ↦ φ (z₀ + w)) :=
      hφ.comp (contDiff_const.add contDiff_id)
    have h1 := Q.symm.toLinearIsometry.toContinuousLinearMap.iteratedFDeriv_comp_right
      hshift_cd y (i := m) (by exact_mod_cast hm)
    have hshift_norm : ‖iteratedFDeriv ℝ m (fun w ↦ φ (z₀ + w)) (Q.symm y)‖ =
        ‖iteratedFDeriv ℝ m φ (z₀ + Q.symm y)‖ := by
      have heq : iteratedFDeriv ℝ m (fun w ↦ φ (z₀ + w)) (Q.symm y) =
          iteratedFDeriv ℝ m φ (z₀ + Q.symm y) :=
        iteratedFDeriv_comp_add_left m z₀ (Q.symm y)
      rw [heq]
    rw [hcomp, h1, ← hshift_norm]
    refine le_antisymm ?_ ?_
    · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_
      simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
      refine ((iteratedFDeriv ℝ m (fun w ↦ φ (z₀ + w)) (Q.symm y)).le_opNorm _).trans_eq ?_
      congr 1; exact Finset.prod_congr rfl fun i _ ↦ Q.symm.norm_map (v i)
    · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_
      have heq : iteratedFDeriv ℝ m (fun w ↦ φ (z₀ + w)) (Q.symm y) v =
          (iteratedFDeriv ℝ m (fun w ↦ φ (z₀ + w)) (Q.symm y)).compContinuousLinearMap
            (fun _ ↦ Q.symm.toLinearIsometry.toContinuousLinearMap) (fun i ↦ Q (v i)) := by
        simp
      rw [heq]
      refine (((iteratedFDeriv ℝ m (fun w ↦ φ (z₀ + w)) (Q.symm y)).compContinuousLinearMap
        (fun _ ↦ Q.symm.toLinearIsometry.toContinuousLinearMap)).le_opNorm _).trans_eq ?_
      congr 1; exact Finset.prod_congr rfl fun i _ ↦ Q.norm_map (v i)

private lemma norm_fderiv3_pnsRadCut_le {m : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (y : EuclideanSpace ℝ (Fin m)) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (pnsRadCut m ρ))) y‖ ≤ radialBumpConst m * ρ⁻¹ ^ 3 := by
  have hcd0 : ContDiff ℝ ∞ (stdRadialBump m) := (stdRadialBump m).contDiff
  have hcd1 : ContDiff ℝ ∞ (fderiv ℝ (stdRadialBump m)) := hcd0.fderiv_right (by simp)
  have hcd2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ (stdRadialBump m))) := hcd1.fderiv_right (by simp)
  have hfeq : fderiv ℝ (fderiv ℝ (pnsRadCut m ρ)) =
      fun x ↦ (ρ⁻¹ ^ 2) • fderiv ℝ (fderiv ℝ (stdRadialBump m)) (ρ⁻¹ • x) :=
    funext fun x ↦ fderiv_fderiv_radialCutoff_eq ρ x
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin m) ↦ ρ⁻¹ • x)
      (ρ⁻¹ • ContinuousLinearMap.id ℝ _) y := (hasFDerivAt_id y).const_smul ρ⁻¹
  have h2 : HasFDerivAt (fderiv ℝ (fderiv ℝ (stdRadialBump m)))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ (stdRadialBump m))) (ρ⁻¹ • y)) (ρ⁻¹ • y) :=
    (hcd2.differentiable (by simp) _).hasFDerivAt
  have hcomp : HasFDerivAt
      (fun x ↦ (ρ⁻¹ ^ 2) • fderiv ℝ (fderiv ℝ (stdRadialBump m)) (ρ⁻¹ • x))
      ((ρ⁻¹ ^ 2) • ((fderiv ℝ (fderiv ℝ (fderiv ℝ (stdRadialBump m))) (ρ⁻¹ • y)).comp
        (ρ⁻¹ • ContinuousLinearMap.id ℝ _))) y := (h2.comp y h1).const_smul (ρ⁻¹ ^ 2)
  have hfd3 : fderiv ℝ (fderiv ℝ (fderiv ℝ (pnsRadCut m ρ))) y =
      (ρ⁻¹ ^ 3) • fderiv ℝ (fderiv ℝ (fderiv ℝ (stdRadialBump m))) (ρ⁻¹ • y) := by
    rw [hfeq, hcomp.fderiv]
    ext u v w
    simp [pow_succ, mul_assoc]
  rw [hfd3, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_fderiv3_stdRadialBump_le m _) (by positivity)

private lemma norm_fderiv_fderiv_sub_le_holder {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {δ K₂ K₃ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hK₂ : 0 ≤ K₂) (_hK₃ : 0 ≤ K₃) (hg : ContDiff ℝ 3 g)
    (h2 : ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ K₂)
    (h3 : ∀ x, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x‖ ≤ K₃) (a b : E) :
    ‖fderiv ℝ (fderiv ℝ g) a - fderiv ℝ (fderiv ℝ g) b‖ ≤
      (2 * max K₂ K₃) * ‖a - b‖ ^ δ := by
  have hd : ∀ x ∈ (univ : Set E), DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ g)) x := fun x _ ↦
    ((hg.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).fderiv_right
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero x
  have hlip : ‖fderiv ℝ (fderiv ℝ g) a - fderiv ℝ (fderiv ℝ g) b‖ ≤ K₃ * ‖a - b‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le hd (fun x _ ↦ h3 x) (mem_univ b) (mem_univ a)
  have hsup : ‖fderiv ℝ (fderiv ℝ g) a - fderiv ℝ (fderiv ℝ g) b‖ ≤ 2 * K₂ :=
    (norm_sub_le _ _).trans (by linarith [h2 a, h2 b])
  rcases le_or_gt ‖a - b‖ 1 with hle | hgt
  · rcases eq_or_lt_of_le (norm_nonneg (a - b)) with h0 | hpos
    · have hab : a = b := sub_eq_zero.mp (norm_eq_zero.mp h0.symm)
      subst hab
      rw [sub_self, norm_zero]
      have hM : 0 ≤ max K₂ K₃ := le_max_of_le_left hK₂
      positivity
    · have hpow : ‖a - b‖ ≤ ‖a - b‖ ^ δ := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hle hδ₁
      calc ‖fderiv ℝ (fderiv ℝ g) a - fderiv ℝ (fderiv ℝ g) b‖
          ≤ K₃ * ‖a - b‖ := hlip
        _ ≤ max K₂ K₃ * ‖a - b‖ ^ δ :=
            mul_le_mul (le_max_right _ _) hpow (norm_nonneg _) (le_max_of_le_left hK₂)
        _ ≤ (2 * max K₂ K₃) * ‖a - b‖ ^ δ := by
            have hnn : 0 ≤ ‖a - b‖ ^ δ := Real.rpow_nonneg hpos.le _
            have hM : 0 ≤ max K₂ K₃ := le_max_of_le_left hK₂
            nlinarith
  · have hpow : 1 ≤ ‖a - b‖ ^ δ := Real.one_le_rpow hgt.le hδ₀.le
    calc ‖fderiv ℝ (fderiv ℝ g) a - fderiv ℝ (fderiv ℝ g) b‖
        ≤ 2 * K₂ := hsup
      _ ≤ 2 * max K₂ K₃ := by linarith [le_max_left K₂ K₃]
      _ = (2 * max K₂ K₃) * 1 := by ring
      _ ≤ (2 * max K₂ K₃) * ‖a - b‖ ^ δ :=
          mul_le_mul_of_nonneg_left hpow (by positivity)

private lemma norm_fderiv3_mul_real_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → ℝ} (ha : ContDiff ℝ 3 a) (hb : ContDiff ℝ 3 b)
    {A₀ A₁ A₂ A₃ B₀ B₁ B₂ B₃ : ℝ} (x : E)
    (hA₀ : |a x| ≤ A₀) (hA₁ : ‖fderiv ℝ a x‖ ≤ A₁)
    (hA₂ : ‖fderiv ℝ (fderiv ℝ a) x‖ ≤ A₂)
    (hA₃ : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ a)) x‖ ≤ A₃)
    (hB₀ : |b x| ≤ B₀) (hB₁ : ‖fderiv ℝ b x‖ ≤ B₁)
    (hB₂ : ‖fderiv ℝ (fderiv ℝ b) x‖ ≤ B₂)
    (hB₃ : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ b)) x‖ ≤ B₃) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z ↦ a z * b z))) x‖ ≤
      A₀ * B₃ + 3 * A₁ * B₂ + 3 * A₂ * B₁ + A₃ * B₀ := by
  have h2eq : fderiv ℝ (fderiv ℝ (fun z ↦ a z * b z)) =
      fun z ↦ (a z • fderiv ℝ (fderiv ℝ b) z + (fderiv ℝ a z).smulRight (fderiv ℝ b z)) +
        (b z • fderiv ℝ (fderiv ℝ a) z + (fderiv ℝ b z).smulRight (fderiv ℝ a z)) :=
    funext fun z ↦ fderiv_fderiv_mul_real_eq (ha.of_le (by norm_num)) (hb.of_le (by norm_num)) z
  have hda : HasFDerivAt a (fderiv ℝ a x) x := (ha.differentiable (by norm_num) x).hasFDerivAt
  have hdb : HasFDerivAt b (fderiv ℝ b x) x := (hb.differentiable (by norm_num) x).hasFDerivAt
  have ha1 : ContDiff ℝ 2 (fderiv ℝ a) := ha.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
  have hb1 : ContDiff ℝ 2 (fderiv ℝ b) := hb.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
  have ha2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ a)) :=
    ha1.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hb2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ b)) :=
    hb1.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hdda : HasFDerivAt (fderiv ℝ a) (fderiv ℝ (fderiv ℝ a) x) x :=
    (ha1.differentiable (by norm_num) x).hasFDerivAt
  have hddb : HasFDerivAt (fderiv ℝ b) (fderiv ℝ (fderiv ℝ b) x) x :=
    (hb1.differentiable (by norm_num) x).hasFDerivAt
  have hddda : HasFDerivAt (fderiv ℝ (fderiv ℝ a)) (fderiv ℝ (fderiv ℝ (fderiv ℝ a)) x) x :=
    (ha2.differentiable one_ne_zero x).hasFDerivAt
  have hdddb : HasFDerivAt (fderiv ℝ (fderiv ℝ b)) (fderiv ℝ (fderiv ℝ (fderiv ℝ b)) x) x :=
    (hb2.differentiable one_ne_zero x).hasFDerivAt
  let smulR : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
    (LinearMap.mk₂ ℝ (fun (L M : E →L[ℝ] ℝ) ↦ L.smulRight M)
      (fun _ _ _ ↦ by ext _ _; simp [add_smul])
      (fun _ _ _ ↦ by ext _ _; simp [smul_smul])
      (fun _ _ _ ↦ by ext _ _; simp [smul_add])
      (fun _ _ _ ↦ by
        ext u v
        simp only [ContinuousLinearMap.smulRight_apply, FunLike.coe_smul,
          Pi.smul_apply, smul_eq_mul]
        ring)).mkContinuous₂ 1 fun L M ↦ by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        simp only [LinearMap.mk₂_apply, ContinuousLinearMap.smulRight_apply, norm_smul,
          Real.norm_eq_abs, one_mul]
        calc |L v| * ‖M‖ ≤ (‖L‖ * ‖v‖) * ‖M‖ :=
              mul_le_mul_of_nonneg_right (L.le_opNorm v) (norm_nonneg M)
          _ = ‖L‖ * ‖M‖ * ‖v‖ := by ring
  have hsmulR_le : ‖smulR‖ ≤ 1 := LinearMap.mkContinuous₂_norm_le _ zero_le_one _
  have h1 := hda.fun_smul hdddb
  have h2 := smulR.isBoundedBilinearMap.hasFDerivAt (fderiv ℝ a x, fderiv ℝ b x) |>.comp x
    (hdda.prodMk hddb)
  have h3 := hdb.fun_smul hddda
  have h4 := smulR.isBoundedBilinearMap.hasFDerivAt (fderiv ℝ b x, fderiv ℝ a x) |>.comp x
    (hddb.prodMk hdda)
  have htot : HasFDerivAt
      (fun z ↦ (a z • fderiv ℝ (fderiv ℝ b) z + (fderiv ℝ a z).smulRight (fderiv ℝ b z)) +
        (b z • fderiv ℝ (fderiv ℝ a) z + (fderiv ℝ b z).smulRight (fderiv ℝ a z)))
      ((a x • fderiv ℝ (fderiv ℝ (fderiv ℝ b)) x +
          (fderiv ℝ a x).smulRight (fderiv ℝ (fderiv ℝ b) x) +
          (smulR.isBoundedBilinearMap.deriv (fderiv ℝ a x, fderiv ℝ b x)).comp
            ((fderiv ℝ (fderiv ℝ a) x).prod (fderiv ℝ (fderiv ℝ b) x))) +
        (b x • fderiv ℝ (fderiv ℝ (fderiv ℝ a)) x +
          (fderiv ℝ b x).smulRight (fderiv ℝ (fderiv ℝ a) x) +
          (smulR.isBoundedBilinearMap.deriv (fderiv ℝ b x, fderiv ℝ a x)).comp
            ((fderiv ℝ (fderiv ℝ b) x).prod (fderiv ℝ (fderiv ℝ a) x)))) x :=
    (h1.fun_add h2).fun_add (h3.fun_add h4)
  rw [h2eq, htot.fderiv]
  have hA₀_nn : 0 ≤ A₀ := (abs_nonneg _).trans hA₀
  have hA₁_nn : 0 ≤ A₁ := (norm_nonneg _).trans hA₁
  have hA₂_nn : 0 ≤ A₂ := (norm_nonneg _).trans hA₂
  have hA₃_nn : 0 ≤ A₃ := (norm_nonneg _).trans hA₃
  have hB₀_nn : 0 ≤ B₀ := (abs_nonneg _).trans hB₀
  have hB₁_nn : 0 ≤ B₁ := (norm_nonneg _).trans hB₁
  have hB₂_nn : 0 ≤ B₂ := (norm_nonneg _).trans hB₂
  have hB₃_nn : 0 ≤ B₃ := (norm_nonneg _).trans hB₃
  have hbound_smul : ∀ (c : ℝ) (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
      (L : E →L[ℝ] ℝ) (S : E →L[ℝ] E →L[ℝ] ℝ),
      ‖c • T + L.smulRight S‖ ≤ |c| * ‖T‖ + ‖L‖ * ‖S‖ := fun c T L S ↦ by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
    · rw [ContinuousLinearMap.norm_smulRight_apply]
  have hbound_bilin : ∀ (L₁ L₂ : E →L[ℝ] ℝ) (D₁ D₂ : E →L[ℝ] E →L[ℝ] ℝ),
      ‖(smulR.isBoundedBilinearMap.deriv (L₁, L₂)).comp (D₁.prod D₂)‖ ≤
        ‖L₁‖ * ‖D₂‖ + ‖D₁‖ * ‖L₂‖ := fun L₁ L₂ D₁ D₂ ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      IsBoundedBilinearMap.deriv_apply]
    refine (norm_add_le _ _).trans ?_
    have hn1 : ‖smulR L₁ (D₂ v)‖ ≤ ‖L₁‖ * ‖D₂‖ * ‖v‖ :=
      ((smulR.le_opNorm₂ L₁ (D₂ v)).trans (by
        calc ‖smulR‖ * ‖L₁‖ * ‖D₂ v‖ ≤ 1 * ‖L₁‖ * (‖D₂‖ * ‖v‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hsmulR_le (norm_nonneg _))
                (D₂.le_opNorm v) (norm_nonneg _) (by positivity)
          _ = ‖L₁‖ * ‖D₂‖ * ‖v‖ := by ring))
    have hn2 : ‖smulR (D₁ v) L₂‖ ≤ ‖D₁‖ * ‖L₂‖ * ‖v‖ :=
      ((smulR.le_opNorm₂ (D₁ v) L₂).trans (by
        calc ‖smulR‖ * ‖D₁ v‖ * ‖L₂‖ ≤ 1 * (‖D₁‖ * ‖v‖) * ‖L₂‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hsmulR_le (D₁.le_opNorm v) (norm_nonneg _) zero_le_one) (norm_nonneg _)
          _ = ‖D₁‖ * ‖L₂‖ * ‖v‖ := by ring))
    linarith
  have ht1 : ‖a x • fderiv ℝ (fderiv ℝ (fderiv ℝ b)) x +
      (fderiv ℝ a x).smulRight (fderiv ℝ (fderiv ℝ b) x)‖ ≤ A₀ * B₃ + A₁ * B₂ :=
    (hbound_smul _ _ _ _).trans (add_le_add (mul_le_mul hA₀ hB₃ (norm_nonneg _) hA₀_nn)
      (mul_le_mul hA₁ hB₂ (norm_nonneg _) hA₁_nn))
  have ht2 : ‖(smulR.isBoundedBilinearMap.deriv (fderiv ℝ a x, fderiv ℝ b x)).comp
      ((fderiv ℝ (fderiv ℝ a) x).prod (fderiv ℝ (fderiv ℝ b) x))‖ ≤ A₁ * B₂ + A₂ * B₁ :=
    (hbound_bilin _ _ _ _).trans (add_le_add (mul_le_mul hA₁ hB₂ (norm_nonneg _) hA₁_nn)
      (mul_le_mul hA₂ hB₁ (norm_nonneg _) hA₂_nn))
  have ht3 : ‖b x • fderiv ℝ (fderiv ℝ (fderiv ℝ a)) x +
      (fderiv ℝ b x).smulRight (fderiv ℝ (fderiv ℝ a) x)‖ ≤ A₃ * B₀ + A₂ * B₁ :=
    (hbound_smul _ _ _ _).trans (by
      have h1' := mul_le_mul hB₀ hA₃ (norm_nonneg _) hB₀_nn
      have h2' := mul_le_mul hB₁ hA₂ (norm_nonneg _) hB₁_nn
      linarith)
  have ht4 : ‖(smulR.isBoundedBilinearMap.deriv (fderiv ℝ b x, fderiv ℝ a x)).comp
      ((fderiv ℝ (fderiv ℝ b) x).prod (fderiv ℝ (fderiv ℝ a) x))‖ ≤ A₂ * B₁ + A₁ * B₂ :=
    (hbound_bilin _ _ _ _).trans (by
      have h1' := mul_le_mul hB₁ hA₂ (norm_nonneg _) hB₁_nn
      have h2' := mul_le_mul hB₂ hA₁ (norm_nonneg _) hB₂_nn
      linarith)
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
  linarith

private lemma euclideanSplitJoin_eq_injTan_add_smul {d : ℕ} (hd : 0 < d)
    (y' : EuclideanSpace ℝ (Fin (d - 1))) (t : ℝ) :
    @euclideanSplitJoin d y' t = injTanCLM hd y' + t • verticalBasisVec hd := by
  rw [← euclideanSplitJoin_tangentialCoord_verticalCoord
    (injTanCLM hd y' + t • verticalBasisVec hd)]
  have ht : tangentialCoord (injTanCLM hd y' + t • verticalBasisVec hd) = y' := by
    rw [← tanProjCLM_apply, map_add, map_smul, tanProjCLM_apply, tanProjCLM_apply,
      injTanCLM_apply, tangentialCoord_euclideanSplitJoin,
      tangentialCoord_verticalBasisVec, smul_zero, add_zero]
  have hv : verticalCoord (injTanCLM hd y' + t • verticalBasisVec hd) = t := by
    rw [← vertProjCLM_apply hd, map_add, map_smul, vertProjCLM_apply hd, vertProjCLM_apply hd,
      injTanCLM_apply, verticalCoord_euclideanSplitJoin hd,
      verticalCoord_verticalBasisVec hd, smul_eq_mul, mul_one, zero_add]
  rw [ht, hv]

private lemma defining_cutoff_scalar_bounds {d : ℕ} {r₀ M ρ : ℝ}
    (hρ_pos : 0 < ρ) (hρ_le1 : ρ ≤ 1) (hρ_ler₀ : ρ ≤ r₀ / 4) (hM : 0 < M)
    (hρ_small : 8 * (radialBumpConst d + 1) * (M + 1) ^ 2 * ρ ≤ 1)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cd : ContDiff ℝ 3 f)
    (hf_val_bd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) ρ, |f y| ≤ M * ρ ^ 2)
    (hf_d1_bd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r₀, ‖fderiv ℝ f y‖ ≤ M * ‖y‖)
    (hf_d2_bd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r₀, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ M)
    (hf_d3_bd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r₀,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y‖ ≤ M) :
    let h : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ pnsRadCut d ρ y * f y
    ContDiff ℝ 3 h ∧
    (∀ y, ‖fderiv ℝ h y‖ ≤ 1 / 2) ∧
    (∀ y, ‖fderiv ℝ (fderiv ℝ h) y‖ ≤ (3 * radialBumpConst d + 1) * M) ∧
    (∀ y, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ h)) y‖ ≤ (7 * radialBumpConst d + 1) * M * ρ⁻¹) := by
  intro h
  set B := radialBumpConst d
  have hB1 : 1 ≤ B := one_le_radialBumpConst d
  set K₂ : ℝ := (3 * B + 1) * M
  set K₃ : ℝ := (7 * B + 1) * M * ρ⁻¹
  have hK₂_nn : 0 ≤ K₂ := by positivity
  have hK₃_nn : 0 ≤ K₃ := by positivity
  let χ : EuclideanSpace ℝ (Fin d) → ℝ := pnsRadCut d ρ
  have hχ_cd : ContDiff ℝ 3 χ := (pns_cd_radCut d ρ).of_le (by simp)
  have hh_cd : ContDiff ℝ 3 h := hχ_cd.mul hf_cd
  have hχ_d1 : ∀ y, ‖fderiv ℝ χ y‖ ≤ B * ρ⁻¹ := norm_fderiv_radialCutoff_le hρ_pos
  have hχ_d2 : ∀ y, ‖fderiv ℝ (fderiv ℝ χ) y‖ ≤ B * ρ⁻¹ ^ 2 :=
    norm_fderiv_fderiv_radialCutoff_le ρ
  have hχ_d3 : ∀ y, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ χ)) y‖ ≤ B * ρ⁻¹ ^ 3 :=
    norm_fderiv3_pnsRadCut_le hρ_pos
  have hh_zero_gt : ∀ y, ρ < ‖y‖ → h =ᶠ[𝓝 y] 0 := fun y hy ↦ by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with w hw
    simp [h, pnsRadCut_eq_zero_le_norm hρ_pos hw.le]
  have hh_d1_zero : ∀ y, ρ ≤ ‖y‖ → fderiv ℝ h y = 0 := fun y hy ↦
    eq_zero_of_eq_zero_of_norm_gt (hh_cd.continuous_fderiv (by norm_num)) hρ_pos
      (fun w hw ↦ by rw [(hh_zero_gt w hw).fderiv_eq]; simp) hy
  have hh_d2_zero : ∀ y, ρ ≤ ‖y‖ → fderiv ℝ (fderiv ℝ h) y = 0 := fun y hy ↦
    eq_zero_of_eq_zero_of_norm_gt
      ((hh_cd.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).continuous_fderiv
        (by norm_num)) hρ_pos
      (fun w hw ↦ by
        have hev : fderiv ℝ h =ᶠ[𝓝 w] 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hw] with u hu
          exact hh_d1_zero u hu.le
        rw [hev.fderiv_eq]; simp) hy
  have hh_d3_zero : ∀ y, ρ ≤ ‖y‖ → fderiv ℝ (fderiv ℝ (fderiv ℝ h)) y = 0 := fun y hy ↦
    eq_zero_of_eq_zero_of_norm_gt
      (((hh_cd.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).fderiv_right
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous_fderiv one_ne_zero) hρ_pos
      (fun w hw ↦ by
        have hev : fderiv ℝ (fderiv ℝ h) =ᶠ[𝓝 w] 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hw] with u hu
          exact hh_d2_zero u hu.le
        rw [hev.fderiv_eq]; simp) hy
  refine ⟨hh_cd, fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩
  · by_cases hy : ‖y‖ < ρ
    · have hy_r₀ : y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r₀ :=
        mem_ball_zero_iff.mpr (by linarith)
      have hy_ρ : y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) ρ := mem_ball_zero_iff.mpr hy
      change ‖fderiv ℝ (fun z ↦ χ z * f z) y‖ ≤ 1 / 2
      rw [fderiv_mul_real_eq (hχ_cd.of_le (by norm_num)) (hf_cd.of_le (by norm_num)) y]
      have h1 : ‖χ y • fderiv ℝ f y‖ ≤ M * ρ := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |χ y| * ‖fderiv ℝ f y‖ ≤ 1 * (M * ‖y‖) :=
              mul_le_mul (abs_radialCutoff_le_one d ρ y) (hf_d1_bd y hy_r₀) (norm_nonneg _)
                zero_le_one
          _ ≤ M * ρ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hy.le hM.le
      have h2 : ‖f y • fderiv ℝ χ y‖ ≤ B * M * ρ := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |f y| * ‖fderiv ℝ χ y‖ ≤ (M * ρ ^ 2) * (B * ρ⁻¹) :=
              mul_le_mul (hf_val_bd y hy_ρ) (hχ_d1 y) (norm_nonneg _) (by positivity)
          _ = B * M * ρ := by field_simp [hρ_pos.ne']
      have hMle : M ≤ (M + 1) ^ 2 := by nlinarith
      have hBM : (B + 1) * M ≤ (B + 1) * (M + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left hMle (by linarith)
      calc ‖χ y • fderiv ℝ f y + f y • fderiv ℝ χ y‖
          ≤ ‖χ y • fderiv ℝ f y‖ + ‖f y • fderiv ℝ χ y‖ := norm_add_le _ _
        _ ≤ M * ρ + B * M * ρ := add_le_add h1 h2
        _ = (B + 1) * M * ρ := by ring
        _ ≤ (B + 1) * (M + 1) ^ 2 * ρ := mul_le_mul_of_nonneg_right hBM hρ_pos.le
        _ ≤ 1 / 2 := by linarith [hρ_small]
    · push Not at hy
      rw [hh_d1_zero y hy, norm_zero]; norm_num
  · by_cases hy : ‖y‖ < ρ
    · have hy_r₀ : y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r₀ :=
        mem_ball_zero_iff.mpr (by linarith)
      have hy_ρ : y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) ρ := mem_ball_zero_iff.mpr hy
      change ‖fderiv ℝ (fderiv ℝ (fun z ↦ χ z * f z)) y‖ ≤ K₂
      rw [fderiv_fderiv_mul_real_eq (hχ_cd.of_le (by norm_num)) (hf_cd.of_le (by norm_num)) y]
      have h1 : ‖χ y • fderiv ℝ (fderiv ℝ f) y‖ ≤ M := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul (abs_radialCutoff_le_one d ρ y) (hf_d2_bd y hy_r₀) (norm_nonneg _)
          zero_le_one).trans (by rw [one_mul])
      have h2 : ‖(fderiv ℝ χ y).smulRight (fderiv ℝ f y)‖ ≤ B * M := by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        calc ‖fderiv ℝ χ y‖ * ‖fderiv ℝ f y‖ ≤ (B * ρ⁻¹) * (M * ‖y‖) :=
              mul_le_mul (hχ_d1 y) (hf_d1_bd y hy_r₀) (norm_nonneg _) (by positivity)
          _ ≤ (B * ρ⁻¹) * (M * ρ) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy.le hM.le) (by positivity)
          _ = B * M := by field_simp [hρ_pos.ne']
      have h3 : ‖f y • fderiv ℝ (fderiv ℝ χ) y‖ ≤ B * M := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |f y| * ‖fderiv ℝ (fderiv ℝ χ) y‖ ≤ (M * ρ ^ 2) * (B * ρ⁻¹ ^ 2) :=
              mul_le_mul (hf_val_bd y hy_ρ) (hχ_d2 y) (norm_nonneg _) (by positivity)
          _ = B * M := by field_simp [hρ_pos.ne']
      have h4 : ‖(fderiv ℝ f y).smulRight (fderiv ℝ χ y)‖ ≤ B * M := by
        rw [ContinuousLinearMap.norm_smulRight_apply, mul_comm]
        simpa [ContinuousLinearMap.norm_smulRight_apply] using h2
      exact ((norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) (norm_add_le _ _))).trans (by dsimp only [K₂]; linarith)
    · push Not at hy
      rw [hh_d2_zero y hy, norm_zero]; exact hK₂_nn
  · by_cases hy : ‖y‖ < ρ
    · have hy_r₀ : y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r₀ :=
        mem_ball_zero_iff.mpr (by linarith)
      have hy_ρ : y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) ρ := mem_ball_zero_iff.mpr hy
      change ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z ↦ χ z * f z))) y‖ ≤ K₃
      have hbound := norm_fderiv3_mul_real_le hχ_cd hf_cd y
        (abs_radialCutoff_le_one d ρ y) (hχ_d1 y) (hχ_d2 y) (hχ_d3 y)
        (hf_val_bd y hy_ρ)
        ((hf_d1_bd y hy_r₀).trans (mul_le_mul_of_nonneg_left hy.le hM.le))
        (hf_d2_bd y hy_r₀) (hf_d3_bd y hy_r₀)
      have hsimp : 1 * M + 3 * (B * ρ⁻¹) * M + 3 * (B * ρ⁻¹ ^ 2) * (M * ρ) +
          (B * ρ⁻¹ ^ 3) * (M * ρ ^ 2) = (7 * B * ρ⁻¹ + 1) * M := by
        field_simp [hρ_pos.ne']; ring
      rw [hsimp] at hbound
      have h1_le : (1 : ℝ) ≤ ρ⁻¹ := (one_le_inv₀ hρ_pos).mpr hρ_le1
      have hle : (7 * B * ρ⁻¹ + 1) * M ≤ K₃ := by
        dsimp only [K₃]
        nlinarith [hM, hB1]
      exact hbound.trans hle
    · push Not at hy
      rw [hh_d3_zero y hy, norm_zero]; exact hK₃_nn

private lemma exists_defining_perturb {d : ℕ} (hd_pos : 0 < d) {δ r₀ M : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hr₀ : 0 < r₀) (hM : 0 < M)
    {z₀ : EuclideanSpace ℝ (Fin d)} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 3 φ) (hφz₀ : φ z₀ = 0) (hgrad1 : 1 ≤ ‖gradient φ z₀‖)
    (hbd : ∀ m ≤ 3, ∀ x ∈ ball z₀ r₀, ‖iteratedFDeriv ℝ m φ x‖ ≤ M) :
    let B := radialBumpConst d
    let ρ : ℝ := min (min 1 (r₀ / 4)) (1 / (8 * (B + 1) * (M + 1) ^ 2))
    let K₂ : ℝ := (3 * B + 1) * M
    let K₃ : ℝ := (7 * B + 1) * M * ρ⁻¹
    let K_δ : ℝ := 2 * max K₂ K₃
    ∃ (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
      (R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      let Φ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ φ (z₀ + Q.symm y)
      let g₀ : ℝ := ‖gradient φ z₀‖
      ContDiff ℝ 3 Φ ∧
      ContDiff ℝ 2 R ∧
      (∀ y, ‖fderiv ℝ R y‖ ≤ 1 / 2) ∧
      (∀ y, ‖fderiv ℝ (fderiv ℝ R) y‖ ≤ K₂) ∧
      (∀ a b, ‖fderiv ℝ (fderiv ℝ R) a - fderiv ℝ (fderiv ℝ R) b‖ ≤ K_δ * ‖a - b‖ ^ δ) ∧
      R 0 = 0 ∧
      (∀ y, tangentialCoord (y + R y) = tangentialCoord y) ∧
      (∀ y, ρ ≤ ‖y‖ → R y = 0) ∧
      (∀ y, ‖y‖ ≤ ρ / 2 → verticalCoord y + verticalCoord (R y) = g₀⁻¹ * Φ y) ∧
      (∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r₀,
        |g₀⁻¹ * fderiv ℝ Φ y (verticalBasisVec hd_pos) - 1| ≤ M * ‖y‖) := by
  intro B ρ K₂ K₃ K_δ
  have hB1 : 1 ≤ B := one_le_radialBumpConst d
  have hρ_pos : 0 < ρ := lt_min (lt_min one_pos (by linarith)) (by positivity)
  have hρ_le1 : ρ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ_ler₀ : ρ ≤ r₀ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ_small : 8 * (B + 1) * (M + 1) ^ 2 * ρ ≤ 1 := by
    have hle : ρ ≤ 1 / (8 * (B + 1) * (M + 1) ^ 2) := min_le_right _ _
    have hpos : 0 < 8 * (B + 1) * (M + 1) ^ 2 := by positivity
    calc 8 * (B + 1) * (M + 1) ^ 2 * ρ
        ≤ 8 * (B + 1) * (M + 1) ^ 2 * (1 / (8 * (B + 1) * (M + 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left hle hpos.le
      _ = 1 := by field_simp
  have hK₂_nn : 0 ≤ K₂ := by positivity
  have hK₃_nn : 0 ≤ K₃ := by positivity
  let g₀ : ℝ := ‖gradient φ z₀‖
  have hg₀_ge1 : 1 ≤ g₀ := hgrad1
  have hg₀_pos : 0 < g₀ := lt_of_lt_of_le zero_lt_one hg₀_ge1
  have hg₀_inv_le1 : g₀⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hg₀_ge1
  let ν₀ : EuclideanSpace ℝ (Fin d) := g₀⁻¹ • gradient φ z₀
  have hν₀_norm : ‖ν₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg₀_pos.le), inv_mul_cancel₀ hg₀_pos.ne']
  have he_norm : ‖verticalBasisVec hd_pos‖ = 1 := by
    have hsq := norm_sq_euclideanSplitJoin hd_pos (tangentialCoord (verticalBasisVec hd_pos))
      (verticalCoord (verticalBasisVec hd_pos))
    rw [euclideanSplitJoin_tangentialCoord_verticalCoord, tangentialCoord_verticalBasisVec,
      verticalCoord_verticalBasisVec, norm_zero] at hsq
    nlinarith [norm_nonneg (verticalBasisVec hd_pos)]
  let Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    householderIso hν₀_norm he_norm
  have hQν : Q ν₀ = verticalBasisVec hd_pos := householderIso_apply_self hν₀_norm he_norm
  let Φ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ φ (z₀ + Q.symm y)
  obtain ⟨hΦ_cd, hΦ_fd, hΦ_iter⟩ := fderiv_comp_affine_isometry hφ z₀ Q
  have hΦ0 : Φ 0 = 0 := by simp [Φ, hφz₀]
  have hΦ_fd0 : fderiv ℝ Φ 0 = g₀ • vertProjCLM hd_pos := by
    rw [hΦ_fd 0]
    ext v
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, map_zero, add_zero, smul_apply,
      vertProjCLM_apply, smul_eq_mul]
    rw [← inner_gradient_left, ← Q.inner_map_map (gradient φ z₀) (Q.symm v),
      LinearIsometryEquiv.apply_symm_apply]
    have hQg : Q (gradient φ z₀) = g₀ • verticalBasisVec hd_pos := by
      have : gradient φ z₀ = g₀ • ν₀ := by
        simp [ν₀, smul_smul, mul_inv_cancel₀ hg₀_pos.ne']
      rw [this, map_smul, hQν]
    rw [hQg, real_inner_smul_left]
    congr 1
    have hplus := norm_sq_euclideanSplitJoin hd_pos
      (tangentialCoord (verticalBasisVec hd_pos + v))
      (verticalCoord (verticalBasisVec hd_pos + v))
    have hminus := norm_sq_euclideanSplitJoin hd_pos
      (tangentialCoord (verticalBasisVec hd_pos - v))
      (verticalCoord (verticalBasisVec hd_pos - v))
    rw [euclideanSplitJoin_tangentialCoord_verticalCoord] at hplus hminus
    have htp : tangentialCoord (verticalBasisVec hd_pos + v) = tangentialCoord v := by
      rw [← tanProjCLM_apply, map_add, tanProjCLM_apply, tanProjCLM_apply,
        tangentialCoord_verticalBasisVec, zero_add]
    have htm : tangentialCoord (verticalBasisVec hd_pos - v) = -tangentialCoord v := by
      rw [← tanProjCLM_apply, map_sub, tanProjCLM_apply, tanProjCLM_apply,
        tangentialCoord_verticalBasisVec, zero_sub]
    have hvp : verticalCoord (verticalBasisVec hd_pos + v) = 1 + verticalCoord v := by
      rw [← vertProjCLM_apply hd_pos, map_add, vertProjCLM_apply hd_pos, vertProjCLM_apply hd_pos,
        verticalCoord_verticalBasisVec hd_pos]
    have hvm : verticalCoord (verticalBasisVec hd_pos - v) = 1 - verticalCoord v := by
      rw [← vertProjCLM_apply hd_pos, map_sub, vertProjCLM_apply hd_pos, vertProjCLM_apply hd_pos,
        verticalCoord_verticalBasisVec hd_pos]
    rw [htp, hvp] at hplus
    rw [htm, hvm, norm_neg] at hminus
    have hpol : ‖verticalBasisVec hd_pos + v‖ ^ 2 - ‖verticalBasisVec hd_pos - v‖ ^ 2 =
        4 * ⟪verticalBasisVec hd_pos, v⟫_ℝ := by
      rw [norm_add_sq_real, norm_sub_sq_real]; ring
    linarith
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ g₀⁻¹ * Φ y - vertProjCLM hd_pos y
  have hf_cd : ContDiff ℝ 3 f :=
    (contDiff_const.mul hΦ_cd).sub (vertProjCLM hd_pos).contDiff
  have hf0 : f 0 = 0 := by simp [f, hΦ0]
  have hf_fd : ∀ y, fderiv ℝ f y = g₀⁻¹ • fderiv ℝ Φ y - vertProjCLM hd_pos := fun y ↦ by
    have h1 : HasFDerivAt (fun w ↦ g₀⁻¹ * Φ w) (g₀⁻¹ • fderiv ℝ Φ y) y :=
      (hΦ_cd.differentiable (by norm_num) y).hasFDerivAt.const_mul g₀⁻¹
    exact (h1.sub (vertProjCLM hd_pos).hasFDerivAt).fderiv
  have hf_fd0 : fderiv ℝ f 0 = 0 := by
    rw [hf_fd 0, hΦ_fd0, smul_smul, inv_mul_cancel₀ hg₀_pos.ne', one_smul, sub_self]
  have hf_d2 : ∀ y, fderiv ℝ (fderiv ℝ f) y = g₀⁻¹ • fderiv ℝ (fderiv ℝ Φ) y := fun y ↦ by
    have hfun : fderiv ℝ f = fun w ↦ g₀⁻¹ • fderiv ℝ Φ w - vertProjCLM hd_pos := funext hf_fd
    rw [hfun]
    have hΦ1 : ContDiff ℝ 2 (fderiv ℝ Φ) :=
      hΦ_cd.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
    have h1 : HasFDerivAt (fun w ↦ g₀⁻¹ • fderiv ℝ Φ w) (g₀⁻¹ • fderiv ℝ (fderiv ℝ Φ) y) y :=
      (hΦ1.differentiable (by norm_num) y).hasFDerivAt.const_smul g₀⁻¹
    simpa using (h1.fun_sub (hasFDerivAt_const (vertProjCLM hd_pos) y)).fderiv
  have hf_d3 : ∀ y, fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y =
      g₀⁻¹ • fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) y := fun y ↦ by
    have hfun : fderiv ℝ (fderiv ℝ f) = fun w ↦ g₀⁻¹ • fderiv ℝ (fderiv ℝ Φ) w := funext hf_d2
    rw [hfun]
    have hΦ2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ Φ)) :=
      (hΦ_cd.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).fderiv_right
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    exact ((hΦ2.differentiable one_ne_zero y).hasFDerivAt.const_smul g₀⁻¹).fderiv
  have hmem_ball : ∀ y, ‖y‖ < r₀ → z₀ + Q.symm y ∈ ball z₀ r₀ := fun y hy ↦ by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Q.symm.norm_map]; exact hy
  have hf_d2_bd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r₀,
      ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ M := fun y hy ↦ by
    rw [mem_ball_zero_iff] at hy
    rw [hf_d2 y, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg₀_pos.le),
      norm_fderiv_fderiv_eq_norm_iteratedFDeriv_two, hΦ_iter 2 (by norm_num) y]
    exact (mul_le_of_le_one_left (norm_nonneg _) hg₀_inv_le1).trans
      (hbd 2 (by norm_num) _ (hmem_ball y hy))
  have hf_d3_bd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r₀,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y‖ ≤ M := fun y hy ↦ by
    rw [mem_ball_zero_iff] at hy
    rw [hf_d3 y, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg₀_pos.le),
      norm_iteratedFDeriv_three_eq, hΦ_iter 3 le_rfl y]
    exact (mul_le_of_le_one_left (norm_nonneg _) hg₀_inv_le1).trans
      (hbd 3 le_rfl _ (hmem_ball y hy))
  have hf_d1_bd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r₀,
      ‖fderiv ℝ f y‖ ≤ M * ‖y‖ := fun y hy ↦ by
    have hf1_diff : ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r₀,
        DifferentiableAt ℝ (fderiv ℝ f) w := fun w _ ↦
      (hf_cd.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).differentiable
        (by norm_num) w
    have hmv := (convex_ball (0 : EuclideanSpace ℝ (Fin d)) r₀).norm_image_sub_le_of_norm_fderiv_le
      hf1_diff hf_d2_bd (mem_ball_self hr₀) hy
    simpa [hf_fd0] using hmv
  have hf_val_bd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) ρ,
      |f y| ≤ M * ρ ^ 2 := fun y hy ↦ by
    have hsub : ball (0 : EuclideanSpace ℝ (Fin d)) ρ ⊆ ball 0 r₀ :=
      ball_subset_ball (by linarith)
    have hmv := (convex_ball (0 : EuclideanSpace ℝ (Fin d)) ρ).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ hf_cd.differentiable (by norm_num) w)
      (fun w hw ↦ (hf_d1_bd w (hsub hw)).trans
        (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hw).le hM.le))
      (mem_ball_self hρ_pos) hy
    rw [hf0, sub_zero, sub_zero, Real.norm_eq_abs] at hmv
    have hy_le : ‖y‖ ≤ ρ := (mem_ball_zero_iff.mp hy).le
    calc |f y| ≤ M * ρ * ‖y‖ := hmv
      _ ≤ M * ρ * ρ := mul_le_mul_of_nonneg_left hy_le (by positivity)
      _ = M * ρ ^ 2 := by ring
  let χ : EuclideanSpace ℝ (Fin d) → ℝ := pnsRadCut d ρ
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ χ y * f y
  let eCLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (verticalBasisVec hd_pos)
  have heCLM_le : ‖eCLM‖ ≤ 1 := by
    rw [ContinuousLinearMap.norm_smulRight_apply, he_norm, mul_one]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by simp
  let R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ eCLM (h y)
  obtain ⟨hh_cd, hh_d1_bd, hh_d2_bd, hh_d3_bd⟩ :=
    defining_cutoff_scalar_bounds hρ_pos hρ_le1 hρ_ler₀ hM hρ_small hf_cd hf_val_bd hf_d1_bd
      hf_d2_bd hf_d3_bd
  have hR_cd3 : ContDiff ℝ 3 R := eCLM.contDiff.comp hh_cd
  have hR_cd : ContDiff ℝ 2 R := hR_cd3.of_le (by norm_num)
  -- Transfer bounds from scalar `h` to vector `R = eCLM ∘ h`
  have hR_fd : ∀ y, fderiv ℝ R y = eCLM.comp (fderiv ℝ h y) := fun y ↦
    (eCLM.hasFDerivAt.comp y (hh_cd.differentiable (by norm_num) y).hasFDerivAt).fderiv
  have hR_d2 : ∀ y, fderiv ℝ (fderiv ℝ R) y =
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) ℝ (EuclideanSpace ℝ (Fin d)))
        eCLM).comp (fderiv ℝ (fderiv ℝ h) y) := fun y ↦ by
    have hfun : fderiv ℝ R = fun w ↦
        (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) ℝ (EuclideanSpace ℝ (Fin d)) eCLM)
          (fderiv ℝ h w) := funext hR_fd
    rw [hfun]
    have h1 : ContDiff ℝ 2 (fderiv ℝ h) :=
      hh_cd.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
    exact ((ContinuousLinearMap.compL ℝ _ _ _ eCLM).hasFDerivAt.comp y
      (h1.differentiable (by norm_num) y).hasFDerivAt).fderiv
  have hcomp_eCLM_le :
      ‖ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) ℝ (EuclideanSpace ℝ (Fin d))
        eCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦
      (ContinuousLinearMap.opNorm_comp_le eCLM L).trans
        ((mul_le_mul_of_nonneg_right heCLM_le (norm_nonneg L)).trans (by rw [one_mul]))
  have hR_lip : ∀ y, ‖fderiv ℝ R y‖ ≤ 1 / 2 := fun y ↦ by
    rw [hR_fd y]
    exact (ContinuousLinearMap.opNorm_comp_le eCLM (fderiv ℝ h y)).trans
      ((mul_le_mul heCLM_le (hh_d1_bd y) (norm_nonneg _) zero_le_one).trans (by norm_num))
  have hR_c2 : ∀ y, ‖fderiv ℝ (fderiv ℝ R) y‖ ≤ K₂ := fun y ↦ by
    rw [hR_d2 y]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hcomp_eCLM_le (hh_d2_bd y) (norm_nonneg _) zero_le_one).trans (by rw [one_mul]))
  have hR_hold : ∀ a b, ‖fderiv ℝ (fderiv ℝ R) a - fderiv ℝ (fderiv ℝ R) b‖ ≤
      K_δ * ‖a - b‖ ^ δ := fun a b ↦ by
    rw [hR_d2 a, hR_d2 b, ← ContinuousLinearMap.comp_sub]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) hcomp_eCLM_le).trans ?_
    exact norm_fderiv_fderiv_sub_le_holder hδ₀ hδ₁.le hK₂_nn hK₃_nn hh_cd hh_d2_bd hh_d3_bd a b
  refine ⟨Q, R, hΦ_cd, hR_cd, hR_lip, hR_c2, hR_hold, by simp [R, h, hf0], fun y ↦ ?_,
    fun y hy ↦ by simp [R, h, χ, pnsRadCut_eq_zero_le_norm hρ_pos hy], fun y hy ↦ ?_,
    fun y hy ↦ ?_⟩
  · rw [tangentialCoord_add]
    have hRt : tangentialCoord (R y) = 0 := by
      rw [← tanProjCLM_apply d]
      change tanProjCLM d (h y • verticalBasisVec hd_pos) = 0
      rw [map_smul, tanProjCLM_apply, tangentialCoord_verticalBasisVec hd_pos, smul_zero]
    rw [hRt, add_zero]
  · have hchi1 : χ y = 1 := pnsRadCut_eq_one_norm_le hρ_pos hy
    have hvR : verticalCoord (R y) = h y := by
      rw [← vertProjCLM_apply hd_pos]
      change vertProjCLM hd_pos (h y • verticalBasisVec hd_pos) = h y
      rw [map_smul, vertProjCLM_apply, verticalCoord_verticalBasisVec hd_pos, smul_eq_mul, mul_one]
    rw [hvR]
    simp [h, hchi1, f, vertProjCLM_apply hd_pos, g₀, Φ]
  · have hval : fderiv ℝ f y (verticalBasisVec hd_pos) =
        g₀⁻¹ * fderiv ℝ Φ y (verticalBasisVec hd_pos) - 1 := by
      rw [hf_fd y, sub_apply, smul_apply, vertProjCLM_apply hd_pos,
        verticalCoord_verticalBasisVec hd_pos, smul_eq_mul]
    rw [← hval]
    have hle := (fderiv ℝ f y).le_opNorm (verticalBasisVec hd_pos)
    rw [he_norm, mul_one] at hle
    exact hle.trans (hf_d1_bd y hy)

/-- Every domain satisfying `HasCkHolderDefiningBoundary 3 α r₀ M Ω` ($0 < \delta < 1$) admits
a uniform $C^{2,\delta}$ rotated graph-chart boundary `HasCkHolderBoundary 2 δ r₀' M' Ω`. -/
theorem HasCkHolderDefiningBoundary.exists_hasCkHolderBoundary_two
    {α δ r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 3 α r₀ M Ω) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ r₀' M' : ℝ, HasCkHolderBoundary 2 δ r₀' M' Ω := by
  obtain ⟨hd, _, _, hr₀, hM, hopen, hdef⟩ := hasCkHolderDefiningBoundary_iff.mp hΩ
  have hd_pos : 0 < d := hd
  let B := radialBumpConst d
  have hB1 : 1 ≤ B := one_le_radialBumpConst d
  let ρ : ℝ := min (min 1 (r₀ / 4)) (1 / (8 * (B + 1) * (M + 1) ^ 2))
  have hρ_pos : 0 < ρ := lt_min (lt_min one_pos (by linarith)) (by positivity)
  have hρ_le1 : ρ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ_ler₀ : ρ ≤ r₀ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ_small : 8 * (B + 1) * (M + 1) ^ 2 * ρ ≤ 1 := by
    have hle : ρ ≤ 1 / (8 * (B + 1) * (M + 1) ^ 2) := min_le_right _ _
    have hpos : 0 < 8 * (B + 1) * (M + 1) ^ 2 := by positivity
    calc 8 * (B + 1) * (M + 1) ^ 2 * ρ
        ≤ 8 * (B + 1) * (M + 1) ^ 2 * (1 / (8 * (B + 1) * (M + 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left hle hpos.le
      _ = 1 := by field_simp
  let K₂ : ℝ := (3 * B + 1) * M
  let K₃ : ℝ := (7 * B + 1) * M * ρ⁻¹
  let K_δ : ℝ := 2 * max K₂ K₃
  let K₂_inv : ℝ := 8 * K₂
  let K_δ_inv : ℝ := 12 * K₂ * (8 * K₂ + 4) + 16 * K_δ
  let M' : ℝ := max 2 (max K₂_inv K_δ_inv)
  let r₀' : ℝ := ρ / (8 * (M' + 2))
  have hK₂_nn : 0 ≤ K₂ := by positivity
  have hK₃_nn : 0 ≤ K₃ := by positivity
  have hKδ_nn : 0 ≤ K_δ := by positivity
  have hM'_pos : 0 < M' := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr₀'_pos : 0 < r₀' := by positivity
  refine ⟨r₀', M', hasCkHolderBoundary_iff.mpr
    ⟨hd_pos, by norm_num, hδ₀.le, hδ₁.le, hr₀'_pos, hM'_pos, hopen, fun z₀ hz₀ ↦ ?_⟩⟩
  obtain ⟨φ, hφ, hφz₀, hgrad1, hbd, _, hΩ_eq, hfr_eq⟩ := hdef z₀ hz₀
  obtain ⟨Q, R, hΦ_cd, hR_cd, hR_lip, hR_c2, hR_hold, hR0, htan_G, hR_out, hR_in, hΦ_vert⟩ :=
    exists_defining_perturb hd_pos hδ₀ hδ₁ hr₀ hM hφ hφz₀ hgrad1 hbd
  let Φ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ φ (z₀ + Q.symm y)
  let g₀ : ℝ := ‖gradient φ z₀‖
  have hg₀_pos : 0 < g₀ := lt_of_lt_of_le zero_lt_one hgrad1
  have hmem_ball : ∀ y, ‖y‖ < r₀ → z₀ + Q.symm y ∈ ball z₀ r₀ := fun y hy ↦ by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Q.symm.norm_map]; exact hy
  -- Construct global inverse `Ginv` and graph profile `ψ`
  let Ginv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := globalPerturbInv R
  have hGinv_cd : ContDiff ℝ 2 Ginv := contDiff_two_globalPerturbInv hR_cd hR_lip
  have hGinv_fd : ∀ w, ‖fderiv ℝ Ginv w‖ ≤ 2 := norm_fderiv_globalPerturbInv_le hR_cd hR_lip
  have hGinv_c2 : ∀ w, ‖fderiv ℝ (fderiv ℝ Ginv) w‖ ≤ K₂_inv :=
    norm_fderiv_fderiv_globalPerturbInv_le hR_cd hR_lip hK₂_nn hR_c2
  have hGinv_hold : ∀ a b, ‖fderiv ℝ (fderiv ℝ Ginv) a - fderiv ℝ (fderiv ℝ Ginv) b‖ ≤
      K_δ_inv * ‖a - b‖ ^ δ :=
    norm_fderiv_fderiv_globalPerturbInv_sub_le hR_cd hR_lip hδ₀.le hδ₁.le hK₂_nn hKδ_nn hR_c2
      hR_hold
  have hGinv0 : Ginv 0 = 0 := by
    have h0 : (0 : EuclideanSpace ℝ (Fin d)) + R 0 = 0 := by rw [zero_add, hR0]
    simpa [Ginv, h0] using globalPerturbInv_left hR_cd hR_lip 0
  have htan_Ginv : ∀ w, tangentialCoord (Ginv w) = tangentialCoord w := fun w ↦ by
    have h1 := congrArg tangentialCoord (globalPerturbInv_right hR_cd hR_lip w)
    rw [htan_G] at h1; exact h1
  let ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ :=
    fun y' ↦ vertProjCLM hd_pos (Ginv (injTanCLM hd_pos y'))
  have hψ_0 : ψ 0 = 0 := by simp [ψ, hGinv0]
  have hψ_cd : ContDiff ℝ 2 ψ :=
    (vertProjCLM hd_pos).contDiff.comp (hGinv_cd.comp (injTanCLM hd_pos).contDiff)
  have hψ_val : ∀ y', |ψ y'| ≤ 2 := fun y' ↦ by
    by_cases hy' : ‖y'‖ < ρ
    · have hnorm_in : ‖injTanCLM hd_pos y'‖ = ‖y'‖ := by
        rw [injTanCLM_apply]
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_euclideanSplitJoin hd_pos]
        simp
      have hG_le : ‖Ginv (injTanCLM hd_pos y')‖ ≤ 2 * ‖y'‖ := by
        have h1 := norm_globalPerturbInv_sub_le hR_cd hR_lip (injTanCLM hd_pos y') 0
        simpa [Ginv, hGinv0, hnorm_in] using h1
      calc |ψ y'| = ‖vertProjCLM hd_pos (Ginv (injTanCLM hd_pos y'))‖ := rfl
        _ ≤ ‖vertProjCLM hd_pos‖ * ‖Ginv (injTanCLM hd_pos y')‖ :=
            (vertProjCLM hd_pos).le_opNorm _
        _ ≤ 1 * (2 * ‖y'‖) :=
            mul_le_mul (opNorm_vertProjCLM_le hd_pos) hG_le (norm_nonneg _) zero_le_one
        _ ≤ 2 * ρ := by linarith
        _ ≤ 2 := by linarith
    · push Not at hy'
      have hnorm_in : ρ ≤ ‖injTanCLM hd_pos y'‖ := by
        have : ‖injTanCLM hd_pos y'‖ = ‖y'‖ := by
          rw [injTanCLM_apply, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
            norm_sq_euclideanSplitJoin hd_pos]; simp
        linarith
      have hR_zero : R (injTanCLM hd_pos y') = 0 := hR_out _ hnorm_in
      have hG_fix : Ginv (injTanCLM hd_pos y') = injTanCLM hd_pos y' := by
        have h1 : injTanCLM hd_pos y' + R (injTanCLM hd_pos y') = injTanCLM hd_pos y' := by
          rw [hR_zero, add_zero]
        simpa [Ginv, h1] using globalPerturbInv_left hR_cd hR_lip (injTanCLM hd_pos y')
      have hψ0 : ψ y' = 0 := by
        dsimp only [ψ]
        rw [hG_fix, vertProjCLM_apply, injTanCLM_apply, verticalCoord_euclideanSplitJoin hd_pos]
      rw [hψ0, abs_zero]; norm_num
  have hψ_fd : ∀ y', fderiv ℝ ψ y' =
      ((vertProjCLM hd_pos).comp (fderiv ℝ Ginv (injTanCLM hd_pos y'))).comp
        (injTanCLM hd_pos) := fun y' ↦
    fderiv_clm_comp_clm (vertProjCLM hd_pos) (injTanCLM hd_pos) hGinv_cd y'
  have hψ_d1 : ∀ y', ‖fderiv ℝ ψ y'‖ ≤ 2 := fun y' ↦ by
    rw [hψ_fd y']
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) (opNorm_injTanCLM_le hd_pos)).trans ?_
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (opNorm_vertProjCLM_le hd_pos)).trans (hGinv_fd _))
  have hψ_d2 : ∀ y', ‖fderiv ℝ (fderiv ℝ ψ) y'‖ ≤ K₂_inv := fun y' ↦ by
    exact (norm_fderiv_fderiv_clm_comp_clm_le (opNorm_vertProjCLM_le hd_pos)
      (opNorm_injTanCLM_le hd_pos) hGinv_cd y').trans (hGinv_c2 _)
  have hψ_hold : ∀ a b, ‖iteratedFDeriv ℝ 2 ψ a - iteratedFDeriv ℝ 2 ψ b‖ ≤ M' * ‖a - b‖ ^ δ := by
    intro a b
    refine (norm_iteratedFDeriv_two_sub_le ψ a b).trans ?_
    refine (norm_fderiv_fderiv_clm_comp_clm_sub_le (opNorm_vertProjCLM_le hd_pos)
      (opNorm_injTanCLM_le hd_pos) hGinv_cd a b).trans ?_
    refine (hGinv_hold _ _).trans ?_
    have hnorm_sub : ‖injTanCLM hd_pos a - injTanCLM hd_pos b‖ = ‖a - b‖ := by
      rw [← map_sub, injTanCLM_apply, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        norm_sq_euclideanSplitJoin hd_pos]; simp
    rw [hnorm_sub]
    exact mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (Real.rpow_nonneg (norm_nonneg _) _)
  -- Assemble the `BoundaryGraphChart` and verify `MatchesCylinder`
  let C : BoundaryGraphChart d := ⟨z₀, Q, ψ⟩
  refine ⟨C, rfl, hψ_0, hψ_cd, fun m hm x ↦ ?_, fun _ a b ↦ hψ_hold a b, ?_⟩
  · interval_cases m
    · rw [norm_iteratedFDeriv_zero]
      exact (hψ_val x).trans (le_max_left _ _)
    · rw [norm_iteratedFDeriv_one]
      exact (hψ_d1 x).trans (le_max_left _ _)
    · rw [← norm_fderiv_fderiv_eq_norm_iteratedFDeriv_two]
      exact (hψ_d2 x).trans ((le_max_left _ _).trans (le_max_right _ _))
  · -- Verify `C.MatchesCylinder r₀' M' Ω`
    have hball_of_cyl : ∀ y ∈ boundaryCylinder d r₀' M', ‖y‖ < ρ / 2 := fun y hy ↦ by
      rw [mem_boundaryCylinder] at hy
      have hdecomp : ‖y‖ ^ 2 = ‖tangentialCoord y‖ ^ 2 + |verticalCoord y| ^ 2 := by
        have h1 := norm_sq_euclideanSplitJoin hd_pos (tangentialCoord y) (verticalCoord y)
        rw [euclideanSplitJoin_tangentialCoord_verticalCoord, ← sq_abs (verticalCoord y)] at h1
        exact h1
      have hnorm_le : ‖y‖ ≤ ‖tangentialCoord y‖ + |verticalCoord y| := by
        nlinarith [norm_nonneg y, norm_nonneg (tangentialCoord y), abs_nonneg (verticalCoord y)]
      have hsum : r₀' + (2 * M' + 2) * r₀' < ρ / 2 := by
        have hpos : 0 < 8 * (M' + 2) := by positivity
        have h1 : (2 * M' + 3) * r₀' = (2 * M' + 3) / (8 * (M' + 2)) * ρ := by
          dsimp only [r₀']; ring
        have hfrac : (2 * M' + 3) / (8 * (M' + 2)) < 1 / 2 := by
          rw [div_lt_div_iff₀ hpos two_pos]; linarith
        nlinarith
      linarith
    have hΦ_graph : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)), ‖y'‖ < r₀' →
        Φ (@euclideanSplitJoin d y' (ψ y')) = 0 := fun y' hy' ↦ by
      let w0 := injTanCLM hd_pos y'
      let ystar := Ginv w0
      have hw0_norm : ‖w0‖ = ‖y'‖ := by
        dsimp only [w0]
        rw [injTanCLM_apply, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
          norm_sq_euclideanSplitJoin hd_pos]; simp
      have hystar_norm : ‖ystar‖ < ρ / 2 := by
        have h1 : ‖Ginv w0 - Ginv 0‖ ≤ 2 * ‖w0 - 0‖ :=
          norm_globalPerturbInv_sub_le hR_cd hR_lip w0 0
        rw [hGinv0, sub_zero, sub_zero, hw0_norm] at h1
        have hr0_lt : 2 * r₀' < ρ / 2 := by
          have : 2 * r₀' = ρ / (4 * (M' + 2)) := by dsimp only [r₀']; field_simp; ring
          rw [this]
          have h4 : 4 * (M' + 2) > 2 := by linarith
          exact div_lt_div_of_pos_left hρ_pos two_pos h4
        linarith
      have hright := globalPerturbInv_right hR_cd hR_lip w0
      have hv_eq := congrArg verticalCoord hright
      rw [verticalCoord_add, hR_in ystar hystar_norm.le] at hv_eq
      have hvw0 : verticalCoord w0 = 0 := by
        dsimp only [w0]; rw [injTanCLM_apply]; exact verticalCoord_euclideanSplitJoin hd_pos y' 0
      rw [hvw0] at hv_eq
      have hΦy : Φ ystar = 0 := (mul_eq_zero.mp hv_eq).resolve_left (inv_ne_zero hg₀_pos.ne')
      have hystar_eq : ystar = @euclideanSplitJoin d y' (ψ y') := by
        have ht : tangentialCoord ystar = y' := by
          rw [htan_Ginv]; dsimp only [w0]; rw [injTanCLM_apply]
          exact tangentialCoord_euclideanSplitJoin y' 0
        have hv : verticalCoord ystar = ψ y' := by
          dsimp only [ψ, ystar]; rw [vertProjCLM_apply]
        rw [← euclideanSplitJoin_tangentialCoord_verticalCoord ystar, ht, hv]
      rwa [← hystar_eq]
    have hΦ_deriv_pos : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)), ‖y'‖ < r₀' →
        ∀ s : ℝ, |s| < ρ / 2 →
          0 < deriv (fun t : ℝ ↦ Φ (@euclideanSplitJoin d y' t)) s := fun y' hy' s hs ↦ by
      let y := @euclideanSplitJoin d y' s
      have hy_ρ : ‖y‖ ≤ ρ := by
        have hdecomp : ‖y‖ ^ 2 = ‖y'‖ ^ 2 + s ^ 2 := norm_sq_euclideanSplitJoin hd_pos y' s
        have hnorm_le : ‖y‖ ≤ ‖y'‖ + |s| := by
          have : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
          nlinarith [norm_nonneg y, norm_nonneg y', abs_nonneg s]
        have hr_lt : r₀' < ρ / 2 := div_lt_div_of_pos_left hρ_pos two_pos (by linarith)
        linarith
      have hy_r₀ : y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r₀ :=
        mem_ball_zero_iff.mpr (by linarith)
      have hray : HasDerivAt (fun t : ℝ ↦ @euclideanSplitJoin d y' t)
          (verticalBasisVec hd_pos) s := by
        have heq : (fun t : ℝ ↦ @euclideanSplitJoin d y' t) =
            fun t ↦ injTanCLM hd_pos y' + t • verticalBasisVec hd_pos :=
          funext (euclideanSplitJoin_eq_injTan_add_smul hd_pos y')
        rw [heq]
        simpa using ((hasDerivAt_id s).smul_const (verticalBasisVec hd_pos)).const_add
          (injTanCLM hd_pos y')
      have hcomp : HasDerivAt (fun t : ℝ ↦ Φ (@euclideanSplitJoin d y' t))
          (fderiv ℝ Φ y (verticalBasisVec hd_pos)) s :=
        (hΦ_cd.differentiable (by norm_num) y).hasFDerivAt.comp_hasDerivAt s hray
      rw [hcomp.deriv]
      have hfnorm : |g₀⁻¹ * fderiv ℝ Φ y (verticalBasisVec hd_pos) - 1| ≤ 1 / 2 := by
        have hMle : M ≤ (B + 1) * (M + 1) ^ 2 := by
          have h1 : M ≤ (M + 1) ^ 2 := by nlinarith
          nlinarith [hB1]
        calc |g₀⁻¹ * fderiv ℝ Φ y (verticalBasisVec hd_pos) - 1|
            ≤ M * ‖y‖ := hΦ_vert y hy_r₀
          _ ≤ M * ρ := mul_le_mul_of_nonneg_left hy_ρ hM.le
          _ ≤ (B + 1) * (M + 1) ^ 2 * ρ := mul_le_mul_of_nonneg_right hMle hρ_pos.le
          _ ≤ 1 / 2 := by linarith [hρ_small]
      have hge : (1 / 2 : ℝ) ≤ g₀⁻¹ * fderiv ℝ Φ y (verticalBasisVec hd_pos) := by
        linarith [(abs_le.mp hfnorm).1]
      have hmul := mul_le_mul_of_nonneg_left hge hg₀_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hg₀_pos.ne', one_mul] at hmul
      linarith
    have hΦ_sign : ∀ y ∈ boundaryCylinder d r₀' M',
        (0 < Φ y ↔ ψ (tangentialCoord y) < verticalCoord y) ∧
        (Φ y = 0 ↔ verticalCoord y = ψ (tangentialCoord y)) := fun y hy ↦ by
      have hy_cyl := mem_boundaryCylinder.mp hy
      set y' := tangentialCoord y
      set yn := verticalCoord y
      let γ : ℝ → ℝ := fun t ↦ Φ (@euclideanSplitJoin d y' t)
      have hγ_cd : ContDiff ℝ 1 γ := by
        have hray_eq : (euclideanSplitJoin y' : ℝ → EuclideanSpace ℝ (Fin d)) =
            fun t ↦ injTanCLM hd_pos y' + t • verticalBasisVec hd_pos :=
          funext (euclideanSplitJoin_eq_injTan_add_smul hd_pos y')
        exact (hΦ_cd.of_le (by norm_num)).comp
          (hray_eq ▸ contDiff_const.add (contDiff_id.smul contDiff_const))
      have hγ_yn : γ yn = Φ y := by
        simp [γ, y', yn, euclideanSplitJoin_tangentialCoord_verticalCoord]
      have hγ_ψ : γ (ψ y') = 0 := hΦ_graph y' hy_cyl.1
      have hψ_lt : |ψ y'| < ρ / 2 := by
        have h1 : ‖Ginv (injTanCLM hd_pos y') - Ginv 0‖ ≤ 2 * ‖injTanCLM hd_pos y' - 0‖ :=
          norm_globalPerturbInv_sub_le hR_cd hR_lip (injTanCLM hd_pos y') 0
        have hn : ‖injTanCLM hd_pos y'‖ = ‖y'‖ := by
          rw [injTanCLM_apply, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
            norm_sq_euclideanSplitJoin hd_pos]; simp
        rw [hGinv0, sub_zero, sub_zero, hn] at h1
        have h2 : |ψ y'| ≤ 2 * ‖y'‖ := by
          calc |ψ y'| = ‖vertProjCLM hd_pos (Ginv (injTanCLM hd_pos y'))‖ := rfl
            _ ≤ 1 * ‖Ginv (injTanCLM hd_pos y')‖ :=
                (vertProjCLM hd_pos).le_opNorm _ |>.trans
                  (mul_le_mul_of_nonneg_right (opNorm_vertProjCLM_le hd_pos) (norm_nonneg _))
            _ ≤ 2 * ‖y'‖ := by linarith
        have hr0_lt : 2 * r₀' < ρ / 2 := by
          have : 2 * r₀' = ρ / (4 * (M' + 2)) := by dsimp only [r₀']; field_simp; ring
          rw [this]; exact div_lt_div_of_pos_left hρ_pos two_pos (by linarith)
        linarith [hy_cyl.1]
      have hyn_lt : |yn| < ρ / 2 := by
        have h1 : |yn| ≤ ‖y‖ := by
          have hdecomp : ‖y‖ ^ 2 = ‖y'‖ ^ 2 + |yn| ^ 2 := by
            have := norm_sq_euclideanSplitJoin hd_pos y' yn
            rw [euclideanSplitJoin_tangentialCoord_verticalCoord, ← sq_abs yn] at this
            exact this
          nlinarith [norm_nonneg y, norm_nonneg y', abs_nonneg yn]
        exact h1.trans_lt (hball_of_cyl y hy)
      have hstrict : StrictMonoOn γ (Set.Ioo (-(ρ / 2)) (ρ / 2)) :=
        strictMonoOn_of_deriv_pos (convex_Ioo _ _) hγ_cd.continuous.continuousOn fun s hs ↦ by
          rw [interior_Ioo] at hs
          exact hΦ_deriv_pos y' hy_cyl.1 s (abs_lt.mpr hs)
      have hψ_mem : ψ y' ∈ Set.Ioo (-(ρ / 2)) (ρ / 2) := abs_lt.mp hψ_lt
      have hyn_mem : yn ∈ Set.Ioo (-(ρ / 2)) (ρ / 2) := abs_lt.mp hyn_lt
      rw [← hγ_yn, ← hγ_ψ]
      exact ⟨hstrict.lt_iff_lt hψ_mem hyn_mem, (hstrict.injOn.eq_iff hyn_mem hψ_mem)⟩
    have hφ_from : ∀ y, φ (C.fromCoord y) = Φ y := fun y ↦ by
      rw [BoundaryGraphChart.fromCoord_apply]
    rw [BoundaryGraphChart.matchesCylinder_iff]
    constructor
    · ext y
      simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq]
      constructor
      · rintro ⟨hmem, hcyl⟩
        have hball : C.fromCoord y ∈ ball z₀ r₀ := by
          rw [BoundaryGraphChart.fromCoord_apply]
          exact hmem_ball y ((hball_of_cyl y hcyl).trans (by linarith))
        have hm : C.fromCoord y ∈ Ω ∩ ball z₀ r₀ := ⟨hmem, hball⟩
        rw [hΩ_eq, mem_ofPred_eq, hφ_from] at hm
        exact ⟨hcyl, (hΦ_sign y hcyl).1.mp hm.2⟩
      · rintro ⟨hcyl, hlt⟩
        have hball : C.fromCoord y ∈ ball z₀ r₀ := by
          rw [BoundaryGraphChart.fromCoord_apply]
          exact hmem_ball y ((hball_of_cyl y hcyl).trans (by linarith))
        have hpos : 0 < φ (C.fromCoord y) := by
          rw [hφ_from]; exact (hΦ_sign y hcyl).1.mpr hlt
        have hm : C.fromCoord y ∈ {x ∈ ball z₀ r₀ | 0 < φ x} := ⟨hball, hpos⟩
        rw [← hΩ_eq] at hm
        exact ⟨hm.1, hcyl⟩
    · ext y
      simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq]
      constructor
      · rintro ⟨hmem, hcyl⟩
        have hball : C.fromCoord y ∈ ball z₀ r₀ := by
          rw [BoundaryGraphChart.fromCoord_apply]
          exact hmem_ball y ((hball_of_cyl y hcyl).trans (by linarith))
        have hm : C.fromCoord y ∈ frontier Ω ∩ ball z₀ r₀ := ⟨hmem, hball⟩
        rw [hfr_eq, mem_ofPred_eq, hφ_from] at hm
        exact ⟨hcyl, (hΦ_sign y hcyl).2.mp hm.2⟩
      · rintro ⟨hcyl, heq⟩
        have hball : C.fromCoord y ∈ ball z₀ r₀ := by
          rw [BoundaryGraphChart.fromCoord_apply]
          exact hmem_ball y ((hball_of_cyl y hcyl).trans (by linarith))
        have hzero : φ (C.fromCoord y) = 0 := by
          rw [hφ_from]; exact (hΦ_sign y hcyl).2.mpr heq
        have hm : C.fromCoord y ∈ {x ∈ ball z₀ r₀ | φ x = 0} := ⟨hball, hzero⟩
        rw [← hfr_eq] at hm
        exact ⟨hm.1, hcyl⟩

/-! ### 3. Outward-Normal Identification and Uniform Straightened Charts -/

/-- On any `BoundaryGraphChart` matching `Ω` on `boundaryCylinder d r₀ M` with $C^2$ profile,
the intrinsic outward normal `-inwardUnitNormal Ω` agrees with `chartOutwardNormal C`. -/
theorem neg_inwardUnitNormal_eq_chartOutwardNormal {r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {C : BoundaryGraphChart d}
    (hd : 0 < d) (hr₀ : 0 < r₀) (hM : 0 < M) (h0 : C.profile 0 = 0)
    (hψ : ContDiff ℝ 2 C.profile) (hM₁ : ∀ x, ‖iteratedFDeriv ℝ 1 C.profile x‖ ≤ M)
    (hmatch : C.MatchesCylinder r₀ M Ω)
    {z' : EuclideanSpace ℝ (Fin (d - 1))} (hz' : ‖z'‖ < r₀) :
    -inwardUnitNormal Ω (C.fromCoord (@euclideanSplitJoin d z' (C.profile z'))) =
      chartOutwardNormal C z' := by
  let y₀ : EuclideanSpace ℝ (Fin d) := @euclideanSplitJoin d z' (C.profile z')
  let x₀ : EuclideanSpace ℝ (Fin d) := C.fromCoord y₀
  have hLip : ∀ a b, |C.profile a - C.profile b| ≤ M * ‖a - b‖ := fun a b ↦ by
    have hd1 : ∀ x ∈ (univ : Set (EuclideanSpace ℝ (Fin (d - 1)))),
        DifferentiableAt ℝ C.profile x := fun x _ ↦ hψ.differentiable (by norm_num) x
    have hbd1 : ∀ x ∈ (univ : Set (EuclideanSpace ℝ (Fin (d - 1)))),
        ‖fderiv ℝ C.profile x‖ ≤ M := fun x _ ↦ by
      rw [← norm_iteratedFDeriv_one]; exact hM₁ x
    simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le hd1 hbd1
      (mem_univ b) (mem_univ a)
  have hψz'_le : |C.profile z'| ≤ M * ‖z'‖ := by simpa [h0] using hLip z' 0
  have hy₀_cyl : y₀ ∈ boundaryCylinder d r₀ M := by
    rw [mem_boundaryCylinder, tangentialCoord_euclideanSplitJoin,
      verticalCoord_euclideanSplitJoin hd]
    exact ⟨hz', hψz'_le.trans_lt (by nlinarith)⟩
  have hcyl_open : IsOpen (boundaryCylinder d r₀ M) := by
    have heq : boundaryCylinder d r₀ M =
        {y | ‖tangentialCoord y‖ < r₀} ∩ {y | |vertProjCLM hd y| < (2 * M + 2) * r₀} := by
      ext y; simp [mem_boundaryCylinder, vertProjCLM_apply hd]
    rw [heq]
    exact (isOpen_lt (continuous_norm.comp (continuous_tangentialCoord d)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (vertProjCLM hd).continuous) continuous_const)
  have hto_eq : C.toCoord = fun x ↦ C.rotation (x - C.center) :=
    funext fun x ↦ C.toCoord_apply x
  have hto_cont : Continuous C.toCoord := by
    rw [hto_eq]; exact C.rotation.continuous.comp (continuous_id.sub continuous_const)
  have hx₀_open : IsOpen (C.toCoord ⁻¹' boundaryCylinder d r₀ M) := hcyl_open.preimage hto_cont
  have hx₀_mem : x₀ ∈ C.toCoord ⁻¹' boundaryCylinder d r₀ M := by
    simpa [x₀, C.toCoord_fromCoord] using hy₀_cyl
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hx₀_open x₀ hx₀_mem
  have hht_cd : ContDiff ℝ 1 C.height := by
    have heq : C.height = fun x ↦ vertProjCLM hd (C.toCoord x) -
        C.profile (tanProjCLM d (C.toCoord x)) := funext fun x ↦ by
      simp [BoundaryGraphChart.height_apply, vertProjCLM_apply, tanProjCLM_apply]
    rw [heq]
    have hto_cd : ContDiff ℝ ∞ C.toCoord := by
      rw [hto_eq]
      exact C.rotation.toLinearIsometry.toContinuousLinearMap.contDiff.comp
        (contDiff_id.sub contDiff_const)
    exact ((vertProjCLM hd).contDiff.comp hto_cd |>.of_le (by simp)).sub
      ((hψ.of_le (by norm_num)).comp ((tanProjCLM d).contDiff.comp hto_cd |>.of_le (by simp)))
  have hht_x₀ : C.height x₀ = 0 := by
    simp [BoundaryGraphChart.height_apply, x₀, y₀, C.toCoord_fromCoord,
      verticalCoord_euclideanSplitJoin hd, tangentialCoord_euclideanSplitJoin]
  have hgrad_eq : gradient C.height x₀ = C.inwardNormal z' := by
    have h1 := C.gradient_height_eq hd (hψ.of_le (by norm_num)) (x := x₀)
    have htan : tangentialCoord (C.toCoord x₀) = z' := by
      simp [x₀, y₀, C.toCoord_fromCoord, tangentialCoord_euclideanSplitJoin]
    simpa [htan] using h1
  have hgrad_ne : gradient C.height x₀ ≠ 0 := by
    rw [hgrad_eq]; exact norm_pos_iff.mp (C.norm_inwardNormal_pos hd z')
  have hmatch' := BoundaryGraphChart.matchesCylinder_iff.mp hmatch
  have hΩ_loc : Ω ∩ ball x₀ ε = {x ∈ ball x₀ ε | 0 < C.height x} := by
    ext x; simp only [mem_inter_iff, mem_ofPred_eq, BoundaryGraphChart.height_apply]
    constructor
    · rintro ⟨hxΩ, hxB⟩
      have hcyl : C.toCoord x ∈ boundaryCylinder d r₀ M := hε_sub hxB
      have hm : C.toCoord x ∈ C.toCoord '' Ω ∩ boundaryCylinder d r₀ M := ⟨⟨x, hxΩ, rfl⟩, hcyl⟩
      rw [hmatch'.1, mem_ofPred_eq] at hm
      exact ⟨hxB, sub_pos.mpr hm.2⟩
    · rintro ⟨hxB, hpos⟩
      have hcyl : C.toCoord x ∈ boundaryCylinder d r₀ M := hε_sub hxB
      have hm : C.toCoord x ∈
          {y | y ∈ boundaryCylinder d r₀ M ∧ C.profile (tangentialCoord y) < verticalCoord y} :=
        ⟨hcyl, sub_pos.mp hpos⟩
      rw [← hmatch'.1, mem_inter_iff, C.mem_image_toCoord, C.fromCoord_toCoord] at hm
      exact ⟨hm.1, hxB⟩
  have hfr_loc : frontier Ω ∩ ball x₀ ε = {x ∈ ball x₀ ε | C.height x = 0} := by
    ext x; simp only [mem_inter_iff, mem_ofPred_eq, BoundaryGraphChart.height_apply]
    constructor
    · rintro ⟨hxfr, hxB⟩
      have hcyl : C.toCoord x ∈ boundaryCylinder d r₀ M := hε_sub hxB
      have hm : C.toCoord x ∈ C.toCoord '' frontier Ω ∩ boundaryCylinder d r₀ M :=
        ⟨⟨x, hxfr, rfl⟩, hcyl⟩
      rw [hmatch'.2, mem_ofPred_eq] at hm
      exact ⟨hxB, sub_eq_zero.mpr hm.2⟩
    · rintro ⟨hxB, hzero⟩
      have hcyl : C.toCoord x ∈ boundaryCylinder d r₀ M := hε_sub hxB
      have hm : C.toCoord x ∈
          {y | y ∈ boundaryCylinder d r₀ M ∧ verticalCoord y = C.profile (tangentialCoord y)} :=
        ⟨hcyl, sub_eq_zero.mp hzero⟩
      rw [← hmatch'.2, mem_inter_iff, C.mem_image_toCoord, C.fromCoord_toCoord] at hm
      exact ⟨hm.1, hxB⟩
  have hinw := inwardUnitNormal_eq_of_localDefining hε_pos hht_cd.contDiffOn hht_x₀ hgrad_ne
    hΩ_loc hfr_loc
  rw [hinw, hgrad_eq]
  have hnorm_inw : ‖C.inwardNormal z'‖ = Real.sqrt (1 + ‖gradient C.profile z'‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), C.norm_sq_inwardNormal hd z']
  have hneg_inw : -C.inwardNormal z' = chartRawNormal C z' := by
    rw [BoundaryGraphChart.inwardNormal_apply, chartRawNormal_apply, ← map_neg]
    congr 1; ext i
    simp only [PiLp.neg_apply, euclideanSplitJoin_apply]
    split_ifs <;> simp
  rw [hnorm_inw, ← smul_neg, hneg_inw, chartOutwardNormal_apply]

/-- Every (possibly unbounded) open domain $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$) with
uniformly $C^{3,\alpha}$ defining-function boundary admits a uniform family of global
normal-preserving $C^{2,\delta}$ boundary straightening charts ($0 < \delta < 1$) on
`definingDomainBundle Ω`. -/
theorem exists_uniform_straightened_charts_of_defining {α δ r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 3 α r₀ M Ω) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ ρ₁ K₂ K_δ K₂_inv K_δ_inv : ℝ,
      0 < ρ₁ ∧ 0 ≤ K₂ ∧ 0 ≤ K_δ ∧ 0 ≤ K₂_inv ∧ 0 ≤ K_δ_inv ∧
      ∀ z₀ ∈ (definingDomainBundle Ω).boundarySet,
        Nonempty (StraightenedBoundaryChart δ (definingDomainBundle Ω)
          ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀) := by
  obtain ⟨r₀', M', hck⟩ :=
    HasCkHolderDefiningBoundary.exists_hasCkHolderBoundary_two hΩ hδ₀ hδ₁
  obtain ⟨hd, _, _, _, hr₀', hM', _, _⟩ := hasCkHolderBoundary_iff.mp hck
  exact exists_uniform_straightened_charts_of_boundary hδ₀ hck rfl
    fun C _ h0 hψ hM₁ hmatch z' hz' ↦
      neg_inwardUnitNormal_eq_chartOutwardNormal hd hr₀' hM' h0 hψ hM₁ hmatch hz'

end DefiningToGraphChart

end PaperLib.PDE
