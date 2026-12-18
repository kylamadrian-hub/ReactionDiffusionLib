module

public import PaperLib.Analysis.EllipticPDE.MaximumPrinciple
public import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannWeak
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
public import TauCeti.Analysis.Distribution.TestFunction.Basic
public import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

import Mathlib.Analysis.Calculus.LineDeriv.Measurable

/-!
# Whole-Space Barrier Decay, Integration by Parts, and Coercive Weak Uniqueness

This module establishes the whole-space elliptic identification machinery used to show that
classical $C^{2,\theta}(\mathbb{R}^{m+1})$ Schauder lifts coincide with compactly supported
$C^{1,\theta}$ localizations of weak Neumann solutions:

1. **Integrability of rational radial weights**: `((1 + ε ‖x‖²) ^ (m + 1))⁻¹` is integrable
   on `ℝ^{m+1}` for every `ε > 0`, via comparison with the coordinate product
   `∏ i, (1 + ε xᵢ²)⁻¹`.
2. **Whole-space polynomial barrier decay**: every bounded classical $C^2(\mathbb{R}^{m+1})$
   solution of a uniformly elliptic coercive non-divergence equation
   `∑ Aᵢⱼ ∂ᵢ∂ⱼ u - γ u = -H` with compactly supported bounded forcing `H` satisfies
   `|u(x)| ≤ M / (1 + ε ‖x‖²)^(m+1)` and is hence globally integrable on `ℝ^{m+1}`.
3. **Lipschitz integration by parts**: converts a classical $C^2$ non-divergence principal term
   with globally Lipschitz a.e.-differentiable matrix `A` into divergence weak form against
   test functions `φ ∈ 𝓓(⊤, ℝ)`.
4. **Whole-space coercive weak uniqueness**: if `e ∈ C¹(ℝ^{m+1})` is globally integrable with
   globally bounded gradient solving the homogeneous weak divergence-plus-drift equation
   `∫ ⟨A ∇ e, ∇ φ⟩ + ∫ (b · ∇ e) φ + γ ∫ e φ = 0` for all `φ` with
   `γ ≥ B² / (2 λ_a) + 1`, then `e = 0` everywhere on `ℝ^{m+1}`.

## Main declarations

* `TauCeti.PDE.integrable_inv_one_add_mul_norm_sq_pow`
* `TauCeti.PDE.abs_le_barrier_of_nondivergence_compactForcing`
* `TauCeti.PDE.integrable_of_nondivergence_compactForcing`
* `TauCeti.PDE.integral_matrixBilinearForm_eq_neg_nondivergence`
* `TauCeti.PDE.eq_zero_of_weak_wholeSpace_coercive`
-/

public section

noncomputable section

open MeasureTheory Metric Set Topology TopologicalSpace Filter
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal
open scoped RealInnerProductSpace

namespace TauCeti.PDE

/-! ### Integrability of Rational Radial Weights -/

section RadialWeight

/-- The rational radial weight `((1 + ε ‖x‖²) ^ (m + 1))⁻¹` is integrable on `ℝ^{m+1}`
for every `ε > 0`. -/
theorem integrable_inv_one_add_mul_norm_sq_pow {m : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
      ((1 + ε * ‖x‖ ^ 2) ^ (m + 1))⁻¹) volume := by
  have h1d : Integrable (fun t : ℝ ↦ (1 + ε * t ^ 2)⁻¹) volume := by
    have hsq_pos : 0 < √ε := Real.sqrt_pos.mpr hε
    have hcomp : Integrable (fun t : ℝ ↦ (1 + (√ε * t) ^ 2)⁻¹) volume :=
      integrable_inv_one_add_sq.comp_mul_left' hsq_pos.ne'
    refine hcomp.congr (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [mul_pow, Real.sq_sqrt hε.le]
  have hprod_pi : Integrable (fun v : Fin (m + 1) → ℝ ↦
      ∏ i : Fin (m + 1), (1 + ε * (v i) ^ 2)⁻¹) volume :=
    Integrable.fintype_prod fun _ ↦ h1d
  have hprod_euc : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
      ∏ i : Fin (m + 1), (1 + ε * (x i) ^ 2)⁻¹) volume := by
    rw [← (PiLp.volume_preserving_toLp (Fin (m + 1))).integrable_comp_emb
      (MeasurableEquiv.toLp 2 _).measurableEmbedding]
    exact hprod_pi
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
      ((1 + ε * ‖x‖ ^ 2) ^ (m + 1))⁻¹) := by
    refine Continuous.inv₀ ?_ fun x ↦ pow_ne_zero _ (by positivity)
    exact (continuous_const.add (continuous_const.mul (continuous_norm.pow 2))).pow _
  refine hprod_euc.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hterm : ∀ i : Fin (m + 1),
      (1 + ε * ‖x‖ ^ 2)⁻¹ ≤ (1 + ε * (x i) ^ 2)⁻¹ := fun i ↦ by
    have hxi_sq : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
      have h1 : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
      rw [Real.norm_eq_abs] at h1
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      simpa only [sq_abs] using h2
    exact inv_anti₀ (by positivity) (by nlinarith)
  have hprod_mono : ∀ s : Finset (Fin (m + 1)),
      ∏ _i ∈ s, (1 + ε * ‖x‖ ^ 2)⁻¹ ≤ ∏ i ∈ s, (1 + ε * (x i) ^ 2)⁻¹ := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      exact mul_le_mul (hterm a) ih (by positivity) (by positivity)
  calc ((1 + ε * ‖x‖ ^ 2) ^ (m + 1))⁻¹
      = ((1 + ε * ‖x‖ ^ 2)⁻¹) ^ (m + 1) := (inv_pow _ _).symm
    _ = ∏ _i : Fin (m + 1), (1 + ε * ‖x‖ ^ 2)⁻¹ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∏ i : Fin (m + 1), (1 + ε * (x i) ^ 2)⁻¹ := hprod_mono Finset.univ

end RadialWeight

/-! ### Whole-Space Polynomial Barrier Decay -/

section BarrierDecay

private lemma fderiv_radialBarrier {m : ℕ} (ε : ℝ) (hε : 0 < ε) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ ((1 + ε * ‖y‖ ^ 2) ^ k)⁻¹)
      ((-2 * (k : ℝ) * ε * ((1 + ε * ‖x‖ ^ 2) ^ (k + 1))⁻¹) • innerSL ℝ x) x := by
  let s : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦ 1 + ε * ‖y‖ ^ 2
  have hs_pos : 0 < s x := by dsimp only [s]; positivity
  have hs_ne : s x ≠ 0 := hs_pos.ne'
  have hs_deriv : HasFDerivAt s ((2 * ε) • innerSL ℝ x) x := by
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖y‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ x) x := by
      have hst := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
      simpa only [two_smul, smul_eq_mul] using hst
    have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ ε * ‖y‖ ^ 2)
        (ε • ((2 : ℝ) • innerSL ℝ x)) x := h1.const_mul ε
    have h3 := h2.const_add 1
    convert h3 using 1
    ext v
    simp only [smul_apply, smul_eq_mul]
    ring
  have hg_deriv : HasDerivAt (fun t : ℝ ↦ (t ^ k)⁻¹)
      (-(k : ℝ) * (s x ^ (k + 1))⁻¹) (s x) := by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ k) ((k : ℝ) * s x ^ (k - 1)) (s x) :=
      hasDerivAt_pow k (s x)
    have hinv := hp.inv (pow_ne_zero k hs_ne)
    convert hinv using 1
    cases k with
    | zero => simp
    | succ k' =>
      simp only [Nat.add_sub_cancel]
      field_simp [hs_ne]
      ring
  have hcomp := hg_deriv.comp_hasFDerivAt x hs_deriv
  have hL : (-(k : ℝ) * (s x ^ (k + 1))⁻¹) • ((2 * ε) • innerSL ℝ x) =
      (-2 * (k : ℝ) * ε * ((1 + ε * ‖x‖ ^ 2) ^ (k + 1))⁻¹) • innerSL ℝ x := by
    rw [smul_smul]
    congr 1
    dsimp only [s]
    ring
  rwa [hL] at hcomp

private lemma fderiv_fderiv_radialBarrier {m : ℕ} (ε : ℝ) (hε : 0 < ε) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) (i j : Fin (m + 1)) :
    fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦
        ((1 + ε * ‖y‖ ^ 2) ^ k)⁻¹)) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
    4 * (k : ℝ) * ((k : ℝ) + 1) * ε ^ 2 *
        ((1 + ε * ‖x‖ ^ 2) ^ (k + 2))⁻¹ * (x i * x j) -
      2 * (k : ℝ) * ε * ((1 + ε * ‖x‖ ^ 2) ^ (k + 1))⁻¹ *
        (if i = j then (1 : ℝ) else 0) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let φ : E → ℝ := fun y ↦ ((1 + ε * ‖y‖ ^ 2) ^ k)⁻¹
  let ej : E := EuclideanSpace.single j 1
  let ei : E := EuclideanSpace.single i 1
  have hfd_eq : fderiv ℝ φ =
      fun y ↦ (-2 * (k : ℝ) * ε * ((1 + ε * ‖y‖ ^ 2) ^ (k + 1))⁻¹) • innerSL ℝ y :=
    funext fun y ↦ (fderiv_radialBarrier ε hε k y).fderiv
  have hcd_s : ContDiff ℝ 2 (fun y : E ↦ 1 + ε * ‖y‖ ^ 2) :=
    contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))
  have hcd_φ : ContDiff ℝ 2 φ :=
    (hcd_s.pow k).inv fun y ↦ pow_ne_zero k (by positivity)
  have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hcd_φ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  let evj : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ej
  have hev_eq : fderiv ℝ (fderiv ℝ φ) x ei ej =
      fderiv ℝ (fun y ↦ fderiv ℝ φ y ej) x ei := by
    have hc : HasFDerivAt (fun y ↦ evj (fderiv ℝ φ y))
        (evj.comp (fderiv ℝ (fderiv ℝ φ) x)) x :=
      evj.hasFDerivAt.comp x hdiff_fd.hasFDerivAt
    change (evj.comp (fderiv ℝ (fderiv ℝ φ) x)) ei =
      fderiv ℝ (fun y ↦ evj (fderiv ℝ φ y)) x ei
    rw [hc.fderiv]
  rw [hev_eq, hfd_eq]
  have hfun_eq : (fun y : E ↦
      ((-2 * (k : ℝ) * ε * ((1 + ε * ‖y‖ ^ 2) ^ (k + 1))⁻¹) • innerSL ℝ y) ej) =
      fun y ↦ (-2 * (k : ℝ) * ε) *
        (((1 + ε * ‖y‖ ^ 2) ^ (k + 1))⁻¹ * (innerSL ℝ ej y)) := by
    funext y
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
    rw [real_inner_comm]
    ring
  rw [hfun_eq]
  have hd1 : HasFDerivAt (fun y : E ↦ ((1 + ε * ‖y‖ ^ 2) ^ (k + 1))⁻¹)
      ((-2 * ((k + 1 : ℕ) : ℝ) * ε *
        ((1 + ε * ‖x‖ ^ 2) ^ (k + 2))⁻¹) • innerSL ℝ x) x :=
    fderiv_radialBarrier ε hε (k + 1) x
  have hd2 : HasFDerivAt (fun y : E ↦ innerSL ℝ ej y) (innerSL ℝ ej) x :=
    (innerSL ℝ ej).hasFDerivAt
  have hprod := (hd1.fun_mul hd2).const_mul (-2 * (k : ℝ) * ε)
  rw [hprod.fderiv]
  have hinner_x : ∀ r : Fin (m + 1),
      ⟪x, EuclideanSpace.single r (1 : ℝ)⟫_ℝ = x r := fun r ↦ by
    simp [PiLp.inner_apply, EuclideanSpace.single, PiLp.single_apply]
  have hinner_basis :
      ⟪EuclideanSpace.single j (1 : ℝ), EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
        if i = j then (1 : ℝ) else 0 := by
    simp [PiLp.inner_apply, EuclideanSpace.single, PiLp.single_apply, eq_comm]
  simp only [smul_apply, add_apply, smul_eq_mul, innerSL_apply_apply, ei, ej, Nat.cast_add,
    Nat.cast_one]
  rw [real_inner_comm x (EuclideanSpace.single j (1 : ℝ)), hinner_x i, hinner_x j, hinner_basis]
  ring

/-- **Whole-space polynomial barrier decay**: if `A` is uniformly elliptic on `univ`, `γ > 0`,
`H` is bounded and supported inside `ball 0 R₀`, and `u ∈ C²(ℝ^{m+1})` is globally bounded
and solves `∑ Aᵢⱼ ∂ᵢ∂ⱼ u - γ u = -H`, then
`|u(x)| ≤ M_bar * ((1 + ε ‖x‖²) ^ (m + 1))⁻¹` everywhere on `ℝ^{m+1}` for explicit
positive `ε` and nonnegative `M_bar`. -/
theorem abs_le_barrier_of_nondivergence_compactForcing {m : ℕ}
    {A : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {lam_a Lam_a γ R₀ M_H : ℝ}
    (hEll : UniformlyEllipticOn univ A lam_a Lam_a)
    (hγ : 0 < γ) (hM_H : 0 ≤ M_H)
    {u H : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu_cd : ContDiff ℝ 2 u)
    (hu_bd : ∃ M₀ : ℝ, ∀ x, |u x| ≤ M₀)
    (hH_supp : ∀ x, x ∉ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R₀ → H x = 0)
    (hH_bd : ∀ x, |H x| ≤ M_H)
    (hpde : ∀ x,
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), A x i j *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
      γ * u x = -H x) :
    ∃ ε M_bar : ℝ, 0 < ε ∧ 0 ≤ M_bar ∧
      ∀ x, |u x| ≤ M_bar * ((1 + ε * ‖x‖ ^ 2) ^ (m + 1))⁻¹ := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let k : ℕ := m + 1
  have hLam_pos : 0 < Lam_a := lt_of_lt_of_le hEll.pos hEll.le
  let ε : ℝ := γ / (8 * (k : ℝ) * ((k : ℝ) + 1) * Lam_a + 1)
  have hε_pos : 0 < ε := by dsimp only [ε, k]; positivity
  let R₁ : ℝ := max R₀ 0
  have hR₁_nn : 0 ≤ R₁ := le_max_right _ _
  let φ : E → ℝ := fun x ↦ ((1 + ε * ‖x‖ ^ 2) ^ k)⁻¹
  have hφ_pos : ∀ x, 0 < φ x := fun x ↦ by dsimp only [φ]; positivity
  have hφ_cd : ContDiff ℝ 2 φ :=
    ((contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))).pow k).inv
      fun x ↦ pow_ne_zero k (by positivity)
  have hA_nonneg : ∀ x (ξ : E), 0 ≤ (A x).toQuadraticForm' ξ := fun x ξ ↦
    le_trans (mul_nonneg hEll.pos.le (sq_nonneg _)) (hEll.lower_bound (mem_univ x) ξ)
  have hA_tr_nonneg : ∀ x, 0 ≤ (A x).trace := fun x ↦ by
    simp only [Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hq := hA_nonneg x (EuclideanSpace.single i 1)
    have hqi : (A x).toQuadraticForm' (EuclideanSpace.single i 1) = A x i i := by
      simp [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply', Matrix.mulVec, dotProduct,
        EuclideanSpace.single, Pi.single_apply]
    rwa [hqi] at hq
  have hA_tr_le : ∀ x, (A x).trace ≤ (m + 1 : ℝ) * Lam_a := fun x ↦ by
    simp only [Matrix.trace, Matrix.diag_apply]
    calc ∑ i : Fin (m + 1), A x i i
        ≤ ∑ _i : Fin (m + 1), Lam_a := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hu := ((uniformlyEllipticOn_iff.mp hEll).2.2 (mem_univ x)).2
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)
          have hnorm : ‖(EuclideanSpace.single i (1 : ℝ) : E)‖ = 1 := by
            simp [EuclideanSpace.single, PiLp.norm_single]
          have hdot : (EuclideanSpace.single i (1 : ℝ) : E).ofLp ⬝ᵥ
              (A x).mulVec (EuclideanSpace.single i (1 : ℝ) : E).ofLp = A x i i := by
            simp [Matrix.mulVec, dotProduct, EuclideanSpace.single, PiLp.single_apply]
          rw [hdot, hnorm, mul_one, mul_one] at hu
          exact (le_abs_self _).trans hu
      _ = (m + 1 : ℝ) * Lam_a := by simp
  -- Core barrier inequality: `L φ ≤ -(γ / 2) * φ` everywhere on `ℝ^{m+1}`.
  have hLφ : ∀ x,
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), A x i j *
        fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
      γ * φ x ≤ -(γ / 2) * φ x := fun x ↦ by
    have hsum_eq :
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), A x i j *
          fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        4 * (k : ℝ) * ((k : ℝ) + 1) * ε ^ 2 * ((1 + ε * ‖x‖ ^ 2) ^ (k + 2))⁻¹ *
            (A x).toQuadraticForm' x -
          2 * (k : ℝ) * ε * ((1 + ε * ‖x‖ ^ 2) ^ (k + 1))⁻¹ * (A x).trace := by
      have hterm_eq :
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), A x i j *
            fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            A x i j * (4 * (k : ℝ) * ((k : ℝ) + 1) * ε ^ 2 *
              ((1 + ε * ‖x‖ ^ 2) ^ (k + 2))⁻¹ * (x i * x j))) -
          (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            A x i j * (2 * (k : ℝ) * ε * ((1 + ε * ‖x‖ ^ 2) ^ (k + 1))⁻¹ *
              (if i = j then (1 : ℝ) else 0))) := by
        calc ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), A x i j *
              fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
            = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              (A x i j * (4 * (k : ℝ) * ((k : ℝ) + 1) * ε ^ 2 *
                ((1 + ε * ‖x‖ ^ 2) ^ (k + 2))⁻¹ * (x i * x j)) -
              A x i j * (2 * (k : ℝ) * ε * ((1 + ε * ‖x‖ ^ 2) ^ (k + 1))⁻¹ *
                (if i = j then (1 : ℝ) else 0))) :=
                Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
                  rw [fderiv_fderiv_radialBarrier ε hε_pos k x i j, mul_sub]
          _ = _ := by simp only [Finset.sum_sub_distrib]
      rw [hterm_eq]
      congr 1
      · have hq : (A x).toQuadraticForm' x =
            ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), A x i j * (x i * x j) := by
          simp only [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
            Matrix.toLinearMap₂'_apply', dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [hq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      · rw [Matrix.trace, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Matrix.diag_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
        ring
    rw [hsum_eq]
    have hquad_le : (A x).toQuadraticForm' x ≤ Lam_a * ‖x‖ ^ 2 := by
      have hu := ((uniformlyEllipticOn_iff.mp hEll).2.2 (mem_univ x)).2 x x
      have h1 : (A x).toQuadraticForm' x ≤ |(A x).toQuadraticForm' x| := le_abs_self _
      have h2 : |(A x).toQuadraticForm' x| ≤ Lam_a * ‖x‖ * ‖x‖ := by
        simpa only [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
          Matrix.toLinearMap₂'_apply'] using hu
      nlinarith
    have hs_ge1 : 1 ≤ 1 + ε * ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]
    have hfac_le :
        ε ^ 2 * ((1 + ε * ‖x‖ ^ 2) ^ (k + 2))⁻¹ * ‖x‖ ^ 2 ≤ ε * φ x := by
      dsimp only [φ]
      have hpos_s : 0 < 1 + ε * ‖x‖ ^ 2 := by positivity
      have hpow : (1 + ε * ‖x‖ ^ 2) ^ (k + 2) =
          (1 + ε * ‖x‖ ^ 2) ^ k * (1 + ε * ‖x‖ ^ 2) ^ 2 := by ring
      rw [hpow, mul_inv]
      have hratio : ε * ‖x‖ ^ 2 * ((1 + ε * ‖x‖ ^ 2) ^ 2)⁻¹ ≤ 1 := by
        rw [mul_inv_le_iff₀ (pow_pos hpos_s 2), one_mul]
        nlinarith [sq_nonneg (1 + ε * ‖x‖ ^ 2)]
      have hrew :
          ε ^ 2 * (((1 + ε * ‖x‖ ^ 2) ^ k)⁻¹ *
            ((1 + ε * ‖x‖ ^ 2) ^ 2)⁻¹) * ‖x‖ ^ 2 =
          (ε * ‖x‖ ^ 2 * ((1 + ε * ‖x‖ ^ 2) ^ 2)⁻¹) *
            (ε * ((1 + ε * ‖x‖ ^ 2) ^ k)⁻¹) := by ring
      rw [hrew]
      nlinarith [show 0 ≤ ε * ((1 + ε * ‖x‖ ^ 2) ^ k)⁻¹ by positivity]
    have hcoeff_le : 4 * (k : ℝ) * ((k : ℝ) + 1) * Lam_a * ε ≤ γ / 2 := by
      dsimp only [ε]
      have hden : 0 < 8 * (k : ℝ) * ((k : ℝ) + 1) * Lam_a + 1 := by positivity
      rw [mul_div_assoc', div_le_iff₀ hden]
      nlinarith [hγ, hLam_pos]
    have htr_term :
        0 ≤ 2 * (k : ℝ) * ε * ((1 + ε * ‖x‖ ^ 2) ^ (k + 1))⁻¹ * (A x).trace :=
      mul_nonneg (by positivity) (hA_tr_nonneg x)
    have hmain :
        4 * (k : ℝ) * ((k : ℝ) + 1) * ε ^ 2 * ((1 + ε * ‖x‖ ^ 2) ^ (k + 2))⁻¹ *
        (A x).toQuadraticForm' x ≤ (γ / 2) * φ x := by
      calc 4 * (k : ℝ) * ((k : ℝ) + 1) * ε ^ 2 * ((1 + ε * ‖x‖ ^ 2) ^ (k + 2))⁻¹ *
              (A x).toQuadraticForm' x
          ≤ 4 * (k : ℝ) * ((k : ℝ) + 1) * ε ^ 2 * ((1 + ε * ‖x‖ ^ 2) ^ (k + 2))⁻¹ *
              (Lam_a * ‖x‖ ^ 2) := by
            exact mul_le_mul_of_nonneg_left hquad_le (by positivity)
        _ = (4 * (k : ℝ) * ((k : ℝ) + 1) * Lam_a) *
              (ε ^ 2 * ((1 + ε * ‖x‖ ^ 2) ^ (k + 2))⁻¹ * ‖x‖ ^ 2) := by ring
        _ ≤ (4 * (k : ℝ) * ((k : ℝ) + 1) * Lam_a) * (ε * φ x) := by
            exact mul_le_mul_of_nonneg_left hfac_le (by positivity)
        _ = (4 * (k : ℝ) * ((k : ℝ) + 1) * Lam_a * ε) * φ x := by ring
        _ ≤ (γ / 2) * φ x := mul_le_mul_of_nonneg_right hcoeff_le (hφ_pos x).le
    linarith
  let M_bar : ℝ := (2 * M_H / γ) * (1 + ε * R₁ ^ 2) ^ k
  have hMbar_nn : 0 ≤ M_bar := by dsimp only [M_bar]; positivity
  have hH_le_bar : ∀ x, |H x| ≤ M_bar * ((γ / 2) * φ x) := fun x ↦ by
    by_cases hx : x ∈ ball (0 : E) R₀
    · have hnorm_lt : ‖x‖ < R₁ := by
        rw [mem_ball_zero_iff] at hx
        exact hx.trans_le (le_max_left _ _)
      have hsq_le : ‖x‖ ^ 2 ≤ R₁ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_lt.le 2
      have hs_le : 1 + ε * ‖x‖ ^ 2 ≤ 1 + ε * R₁ ^ 2 := by nlinarith
      have hpow_le : (1 + ε * ‖x‖ ^ 2) ^ k ≤ (1 + ε * R₁ ^ 2) ^ k :=
        pow_le_pow_left₀ (by positivity) hs_le k
      have hinv_ge : ((1 + ε * R₁ ^ 2) ^ k)⁻¹ ≤ φ x :=
        inv_anti₀ (by positivity) hpow_le
      have h1 : M_H = M_bar * ((γ / 2) * ((1 + ε * R₁ ^ 2) ^ k)⁻¹) := by
        dsimp only [M_bar]
        have hγne : γ ≠ 0 := hγ.ne'
        have hpne : (1 + ε * R₁ ^ 2) ^ k ≠ 0 := pow_ne_zero k (by positivity)
        field_simp [hγne, hpne]
      calc |H x| ≤ M_H := hH_bd x
        _ = M_bar * ((γ / 2) * ((1 + ε * R₁ ^ 2) ^ k)⁻¹) := h1
        _ ≤ M_bar * ((γ / 2) * φ x) := by gcongr
    · rw [hH_supp x hx, abs_zero]
      exact mul_nonneg hMbar_nn (mul_nonneg (by linarith) (hφ_pos x).le)
  -- Helper applying the whole-space maximum principle to `v = s * u - M_bar * φ`.
  have hsign : ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ x, s * u x ≤ M_bar * φ x := by
    intro s hs x
    let v : E → ℝ := fun y ↦ s * u y - M_bar * φ y
    have hv_cd : ContDiff ℝ 2 v :=
      (contDiff_const.mul hu_cd).sub (contDiff_const.mul hφ_cd)
    obtain ⟨M₀, hM₀⟩ := hu_bd
    have hv_bdd : BddAbove (range v) := by
      refine ⟨|s| * M₀, ?_⟩
      rintro _ ⟨y, rfl⟩
      have h1 : s * u y ≤ |s| * M₀ := by
        calc s * u y ≤ |s * u y| := le_abs_self _
          _ = |s| * |u y| := abs_mul _ _
          _ ≤ |s| * M₀ := mul_le_mul_of_nonneg_left (hM₀ y) (abs_nonneg _)
      have h2 : 0 ≤ M_bar * φ y := mul_nonneg hMbar_nn (hφ_pos y).le
      dsimp only [v]
      linarith
    have hsub : ∀ y, -(0 : ℝ) ≤
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), A y i j *
          fderiv ℝ (fderiv ℝ v) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        fderiv ℝ v y 0 - γ * v y := fun y ↦ by
      have hfd_v : fderiv ℝ v = s • fderiv ℝ u - M_bar • fderiv ℝ φ := by
        funext z
        have hdu := (hu_cd.differentiable (by norm_num) z).hasFDerivAt
        have hdφ := (hφ_cd.differentiable (by norm_num) z).hasFDerivAt
        exact ((hdu.const_mul s).sub (hdφ.const_mul M_bar)).fderiv
      have hfd2_v : ∀ i j,
          fderiv ℝ (fderiv ℝ v) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          s * fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
            M_bar * fderiv ℝ (fderiv ℝ φ) y (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) := fun i j ↦ by
        rw [hfd_v]
        have hdu2 := ((hu_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y
          ).hasFDerivAt
        have hdφ2 := ((hφ_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y
          ).hasFDerivAt
        rw [((hdu2.const_smul s).sub (hdφ2.const_smul M_bar)).fderiv]
        simp only [sub_apply, smul_apply, smul_eq_mul]
      have hlin :
          (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), A y i j *
            fderiv ℝ (fderiv ℝ v) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
          γ * v y =
          s * ((∑ i : Fin (m + 1), ∑ j : Fin (m + 1), A y i j *
              fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
            γ * u y) -
          M_bar * ((∑ i : Fin (m + 1), ∑ j : Fin (m + 1), A y i j *
              fderiv ℝ (fderiv ℝ φ) y (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)) -
            γ * φ y) := by
        have hsum_v :
            (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), A y i j *
              fderiv ℝ (fderiv ℝ v) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
            s * (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), A y i j *
                fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1)
                  (EuclideanSpace.single j 1)) -
              M_bar * (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), A y i j *
                fderiv ℝ (fderiv ℝ φ) y (EuclideanSpace.single i 1)
                  (EuclideanSpace.single j 1)) := by
          calc ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), A y i j *
                fderiv ℝ (fderiv ℝ v) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
              = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
                (s * (A y i j * fderiv ℝ (fderiv ℝ u) y
                    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
                  M_bar * (A y i j * fderiv ℝ (fderiv ℝ φ) y
                    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) :=
                  Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
                    rw [hfd2_v i j]; ring
            _ = _ := by simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hsum_v]
        dsimp only [v]
        ring
      rw [map_zero, add_zero, hlin, hpde y]
      have hsu : -|H y| ≤ s * (-H y) := by
        rcases hs with rfl | rfl
        · simp only [one_mul]; linarith [le_abs_self (H y)]
        · simp only [neg_one_mul, neg_neg]; linarith [neg_abs_le (H y)]
      have hbar := mul_le_mul_of_nonneg_left (hLφ y) hMbar_nn
      linarith [hH_le_bar y]
    have hmp := le_div_of_neg_le_sum_mul_fderiv_fderiv_add_fderiv_sub_mul
      (γ := fun _ ↦ γ) (b := fun _ ↦ (0 : E)) (β := 0) (T := (m + 1 : ℝ) * Lam_a) (F := 0)
      hγ le_rfl hA_nonneg hA_tr_le (fun _ ↦ by simp) (fun _ ↦ le_rfl) hv_cd hv_bdd hsub x
    simp only [zero_div, v] at hmp
    linarith
  refine ⟨ε, M_bar, hε_pos, hMbar_nn, fun x ↦ ?_⟩
  rw [abs_le]
  exact ⟨by linarith [hsign (-1) (Or.inr rfl) x], by linarith [hsign 1 (Or.inl rfl) x]⟩

/-- Corollary: any bounded $C^2(\mathbb{R}^{m+1})$ solution of a uniformly elliptic coercive
non-divergence equation with compactly supported bounded forcing is globally integrable. -/
theorem integrable_of_nondivergence_compactForcing {m : ℕ}
    {A : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {lam_a Lam_a γ R₀ M_H : ℝ}
    (hEll : UniformlyEllipticOn univ A lam_a Lam_a)
    (hγ : 0 < γ) (hM_H : 0 ≤ M_H)
    {u H : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu_cd : ContDiff ℝ 2 u)
    (hu_bd : ∃ M₀ : ℝ, ∀ x, |u x| ≤ M₀)
    (hH_supp : ∀ x, x ∉ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R₀ → H x = 0)
    (hH_bd : ∀ x, |H x| ≤ M_H)
    (hpde : ∀ x,
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), A x i j *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
      γ * u x = -H x) :
    Integrable u volume := by
  obtain ⟨ε, M_bar, hε, hMbar_nn, hbound⟩ :=
    abs_le_barrier_of_nondivergence_compactForcing hEll hγ hM_H hu_cd hu_bd hH_supp hH_bd hpde
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
      M_bar * ((1 + ε * ‖x‖ ^ 2) ^ (m + 1))⁻¹) volume :=
    (integrable_inv_one_add_mul_norm_sq_pow hε).const_mul M_bar
  refine hdom.mono' hu_cd.continuous.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hbound x

end BarrierDecay

/-! ### Lipschitz Integration by Parts from Non-Divergence to Divergence Form -/

section NonDivergenceIBP

/-- **Non-divergence to divergence integration by parts**: for a globally Lipschitz,
a.e.-differentiable matrix field `A` and a classical $C^2(\mathbb{R}^{m+1})$ function `w`,
testing the divergence bilinear form against `φ ∈ 𝓓(⊤, ℝ)` equals minus the integral of
`∑ Aᵢⱼ ∂ᵢ∂ⱼ w + ∑ (∂ᵢ Aᵢⱼ) ∂ⱼ w` against `φ`. -/
theorem integral_matrixBilinearForm_eq_neg_nondivergence {m : ℕ}
    {A : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA_lip : ∀ i j, ∃ L : ℝ≥0, LipschitzWith L (fun x ↦ A x i j))
    (hA_diff : ∀ᵐ x ∂volume, ∀ i j, DifferentiableAt ℝ (fun y ↦ A y i j) x)
    {w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hw : ContDiff ℝ 2 w)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))), ℝ)) :
    ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
        matrixBilinearForm (A x) (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) (∇ w x) =
      -∫ x : EuclideanSpace ℝ (Fin (m + 1)),
        ((∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            A x i j * fderiv ℝ (fderiv ℝ w) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            fderiv ℝ (fun y ↦ A y i j) x (EuclideanSpace.single i 1) *
              fderiv ℝ w x (EuclideanSpace.single j 1)) *
          (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let φf : E → ℝ := φ
  have hφ_cd : ContDiff ℝ 1 φf := φ.contDiff.of_le (by simp)
  have hφ_cpt : HasCompactSupport φf := φ.hasCompactSupport
  obtain ⟨Lφ, hLφ⟩ := hφ_cd.lipschitzWith_of_hasCompactSupport hφ_cpt one_ne_zero
  obtain ⟨Mφ, hMφ⟩ := hφ_cpt.exists_bound_of_continuous hφ_cd.continuous
  have hMφ_nn : 0 ≤ Mφ := le_trans (norm_nonneg _) (hMφ 0)
  -- Per-entry integration by parts for each pair `(i, j)`.
  have hentry : ∀ i j : Fin (m + 1),
      (∫ x : E, (fderiv ℝ (fun y ↦ A y i j) x (EuclideanSpace.single i 1) *
          fderiv ℝ w x (EuclideanSpace.single j 1)) * φf x) +
        (∫ x : E, A x i j * fderiv ℝ φf x (EuclideanSpace.single i 1) *
          fderiv ℝ w x (EuclideanSpace.single j 1)) =
      -∫ x : E, A x i j * fderiv ℝ (fderiv ℝ w) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) * φf x := by
    intro i j
    obtain ⟨LA, hLA⟩ := hA_lip i j
    let g : E → ℝ := fun x ↦ A x i j * φf x
    let f : E → ℝ := fun x ↦ fderiv ℝ w x (EuclideanSpace.single j 1)
    let ei : E := EuclideanSpace.single i 1
    let ej : E := EuclideanSpace.single j 1
    have hg_cpt : HasCompactSupport g := hφ_cpt.mul_left
    have hK_cpt : IsCompact (tsupport φf) := hφ_cpt
    obtain ⟨MA, hMA⟩ := hK_cpt.exists_bound_of_continuousOn hLA.continuous.continuousOn
    let MA' : ℝ := max 0 MA
    have hMA'_nn : 0 ≤ MA' := le_max_left _ _
    have hMA' : ∀ x ∈ tsupport φf, |A x i j| ≤ MA' := fun x hx ↦
      (Real.norm_eq_abs _ ▸ hMA x hx).trans (le_max_right _ _)
    have hg_lip : LipschitzWith (LA * Mφ.toNNReal + MA'.toNNReal * Lφ) g := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [Real.dist_eq, dist_eq_norm]
      by_cases hx : x ∈ tsupport φf
      · have hsplit : A x i j * φf x - A y i j * φf y =
            (A x i j - A y i j) * φf x + A y i j * (φf x - φf y) := by ring
        by_cases hy : y ∈ tsupport φf
        · dsimp only [g]
          rw [hsplit]
          have h1 : |(A x i j - A y i j) * φf x| ≤ (LA : ℝ) * Mφ * ‖x - y‖ := by
            rw [abs_mul]
            have hA := hLA.dist_le_mul x y
            rw [Real.dist_eq, dist_eq_norm] at hA
            have hφx : |φf x| ≤ Mφ := by simpa only [Real.norm_eq_abs] using hMφ x
            calc |A x i j - A y i j| * |φf x|
                ≤ ((LA : ℝ) * ‖x - y‖) * Mφ :=
                  mul_le_mul hA hφx (abs_nonneg _) (by positivity)
              _ = (LA : ℝ) * Mφ * ‖x - y‖ := by ring
          have h2 : |A y i j * (φf x - φf y)| ≤ MA' * (Lφ : ℝ) * ‖x - y‖ := by
            rw [abs_mul]
            have hφd := hLφ.dist_le_mul x y
            rw [Real.dist_eq, dist_eq_norm] at hφd
            calc |A y i j| * |φf x - φf y|
                ≤ MA' * ((Lφ : ℝ) * ‖x - y‖) :=
                  mul_le_mul (hMA' y hy) hφd (abs_nonneg _) hMA'_nn
              _ = MA' * (Lφ : ℝ) * ‖x - y‖ := by ring
          calc |(A x i j - A y i j) * φf x + A y i j * (φf x - φf y)|
              ≤ |(A x i j - A y i j) * φf x| + |A y i j * (φf x - φf y)| := abs_add_le _ _
            _ ≤ (LA : ℝ) * Mφ * ‖x - y‖ + MA' * (Lφ : ℝ) * ‖x - y‖ :=
                add_le_add h1 h2
            _ = (((LA * Mφ.toNNReal + MA'.toNNReal * Lφ : ℝ≥0) : ℝ)) * ‖x - y‖ := by
                simp only [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ hMφ_nn,
                  Real.coe_toNNReal _ hMA'_nn]
                ring
        · have hφy0 : φf y = 0 := image_eq_zero_of_notMem_tsupport hy
          dsimp only [g]
          rw [hφy0, mul_zero, sub_zero, abs_mul]
          have hφd := hLφ.dist_le_mul x y
          rw [hφy0, Real.dist_eq, sub_zero, dist_eq_norm] at hφd
          calc |A x i j| * |φf x|
              ≤ MA' * ((Lφ : ℝ) * ‖x - y‖) :=
                mul_le_mul (hMA' x hx) hφd (abs_nonneg _) hMA'_nn
            _ ≤ (((LA * Mφ.toNNReal + MA'.toNNReal * Lφ : ℝ≥0) : ℝ)) * ‖x - y‖ := by
                simp only [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ hMφ_nn,
                  Real.coe_toNNReal _ hMA'_nn]
                have htr : 0 ≤ (LA : ℝ) * Mφ * ‖x - y‖ :=
                  mul_nonneg (mul_nonneg (NNReal.coe_nonneg LA) hMφ_nn) (norm_nonneg (x - y))
                linarith
      · have hφx0 : φf x = 0 := image_eq_zero_of_notMem_tsupport hx
        by_cases hy : y ∈ tsupport φf
        · dsimp only [g]
          rw [hφx0, mul_zero, zero_sub, abs_neg, abs_mul]
          have hφd := hLφ.dist_le_mul y x
          rw [hφx0, Real.dist_eq, sub_zero, dist_eq_norm, norm_sub_rev] at hφd
          calc |A y i j| * |φf y|
              ≤ MA' * ((Lφ : ℝ) * ‖x - y‖) :=
                mul_le_mul (hMA' y hy) hφd (abs_nonneg _) hMA'_nn
            _ ≤ (((LA * Mφ.toNNReal + MA'.toNNReal * Lφ : ℝ≥0) : ℝ)) * ‖x - y‖ := by
                simp only [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ hMφ_nn,
                  Real.coe_toNNReal _ hMA'_nn]
                have htr : 0 ≤ (LA : ℝ) * Mφ * ‖x - y‖ :=
                  mul_nonneg (mul_nonneg (NNReal.coe_nonneg LA) hMφ_nn) (norm_nonneg (x - y))
                linarith
        · have hφy0 : φf y = 0 := image_eq_zero_of_notMem_tsupport hy
          dsimp only [g]
          rw [hφx0, hφy0, mul_zero, mul_zero, sub_self, abs_zero]
          positivity
    have hf_cd1 : ContDiff ℝ 1 f :=
      (ContinuousLinearMap.apply ℝ ℝ ej).contDiff.comp (hw.fderiv_right (m := 1) (by norm_num))
    have hibp := TauCeti.integral_lineDeriv_mul_eq_neg_of_contDiffOn (μ := volume) isOpen_univ
      hf_cd1.contDiffOn hg_lip hg_cpt (subset_univ _) ei
    have hfd_f : ∀ x, fderiv ℝ f x ei = fderiv ℝ (fderiv ℝ w) x ei ej := fun x ↦ by
      have hdw := ((hw.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
        ).hasFDerivAt
      have hcomp := ((ContinuousLinearMap.apply ℝ ℝ ej).hasFDerivAt.comp x hdw).fderiv
      exact congrArg (fun L ↦ L ei) hcomp
    have hld_ae : ∀ᵐ x ∂volume, lineDeriv ℝ g x ei * f x =
        (fderiv ℝ (fun y ↦ A y i j) x ei * f x) * φf x +
          A x i j * fderiv ℝ φf x ei * f x := by
      filter_upwards [hA_diff] with x hx
      have hdA : HasFDerivAt (fun y ↦ A y i j) (fderiv ℝ (fun y ↦ A y i j) x) x :=
        (hx i j).hasFDerivAt
      have hdφ : HasFDerivAt φf (fderiv ℝ φf x) x :=
        (hφ_cd.differentiable one_ne_zero x).hasFDerivAt
      have hdg : HasFDerivAt g (φf x • fderiv ℝ (fun y ↦ A y i j) x +
          A x i j • fderiv ℝ φf x) x := by
        convert hdA.mul hdφ using 1
        ext v
        simp only [add_apply, smul_apply, smul_eq_mul]
        ring
      rw [hdg.differentiableAt.lineDeriv_eq_fderiv, hdg.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    have hint2 : Integrable (fun x : E ↦ A x i j * fderiv ℝ φf x ei * f x) volume := by
      have hcont : Continuous (fun x : E ↦ A x i j * fderiv ℝ φf x ei * f x) :=
        (hLA.continuous.mul ((hφ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)).mul
          hf_cd1.continuous
      have hcpt : HasCompactSupport (fun x : E ↦ A x i j * fderiv ℝ φf x ei * f x) := by
        refine HasCompactSupport.of_support_subset_isCompact hφ_cpt fun x hx ↦
          by_contra fun hnot ↦ hx ?_
        have h0 := notMem_tsupport_iff_eventuallyEq.mp hnot
        have hfd0 : fderiv ℝ φf x = 0 := by rw [h0.fderiv_eq]; simp
        simp [hfd0]
      exact hcont.integrable_of_hasCompactSupport hcpt
    have hint1 : Integrable (fun x : E ↦
        (fderiv ℝ (fun y ↦ A y i j) x ei * f x) * φf x) volume := by
      have hld_mem := hg_lip.memLp_lineDeriv_of_hasCompactSupport (q := 1) (ν := volume) hg_cpt ei
      have hprod_int : Integrable (fun x : E ↦ lineDeriv ℝ g x ei * f x) volume := by
        obtain ⟨Mf, hMf⟩ := hK_cpt.exists_bound_of_continuousOn hf_cd1.continuous.continuousOn
        have h1_int : Integrable (fun x : E ↦ lineDeriv ℝ g x ei) volume :=
          (memLp_one_iff_integrable).mp hld_mem
        have hbound : ∀ x, ‖lineDeriv ℝ g x ei * f x‖ ≤
            (max 0 Mf) * ‖lineDeriv ℝ g x ei‖ := fun x ↦ by
          by_cases hx : x ∈ tsupport φf
          · rw [norm_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right ((hMf x hx).trans (le_max_right _ _)) (norm_nonneg _)
          · have hnot : x ∉ tsupport g := fun hm ↦ hx (tsupport_mul_subset_right hm)
            rw [lineDeriv_of_notMem_tsupport hnot, zero_mul, norm_zero, mul_zero]
        exact (h1_int.norm.const_mul (max 0 Mf)).mono'
          (h1_int.aestronglyMeasurable.mul hf_cd1.continuous.aestronglyMeasurable)
          (Eventually.of_forall hbound)
      have hdiff_int := hprod_int.sub hint2
      refine hdiff_int.congr ?_
      filter_upwards [hld_ae] with x hx
      dsimp only [Pi.sub_apply]
      linarith
    calc (∫ x : E, (fderiv ℝ (fun y ↦ A y i j) x ei * f x) * φf x) +
            (∫ x : E, A x i j * fderiv ℝ φf x ei * f x)
        = ∫ x : E, ((fderiv ℝ (fun y ↦ A y i j) x ei * f x) * φf x +
            A x i j * fderiv ℝ φf x ei * f x) := (integral_add hint1 hint2).symm
      _ = ∫ x : E, lineDeriv ℝ g x ei * f x :=
            integral_congr_ae (hld_ae.mono fun x hx ↦ hx.symm)
      _ = -∫ x : E, g x * fderiv ℝ f x ei := hibp
      _ = -∫ x : E, A x i j * fderiv ℝ (fderiv ℝ w) x ei ej * φf x := by
            congr 1
            refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            dsimp only [g]
            rw [hfd_f x]
            ring
  -- Integrability of each summand so we can swap finite sums and Bochner integrals.
  have hint_bil : ∀ i j : Fin (m + 1),
      Integrable (fun x : E ↦ A x i j * fderiv ℝ φf x (EuclideanSpace.single i 1) *
        fderiv ℝ w x (EuclideanSpace.single j 1)) volume := fun i j ↦ by
    obtain ⟨LA, hLA⟩ := hA_lip i j
    have hcont : Continuous (fun x : E ↦ A x i j * fderiv ℝ φf x (EuclideanSpace.single i 1) *
        fderiv ℝ w x (EuclideanSpace.single j 1)) :=
      (hLA.continuous.mul ((hφ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)).mul
        (((hw.of_le one_le_two).continuous_fderiv one_ne_zero).clm_apply continuous_const)
    have hcpt : HasCompactSupport (fun x : E ↦
        A x i j * fderiv ℝ φf x (EuclideanSpace.single i 1) *
        fderiv ℝ w x (EuclideanSpace.single j 1)) := by
      refine HasCompactSupport.of_support_subset_isCompact hφ_cpt fun x hx ↦
        by_contra fun hnot ↦ hx ?_
      have h0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hfd0 : fderiv ℝ φf x = 0 := by rw [h0.fderiv_eq]; simp
      simp [hfd0]
    exact hcont.integrable_of_hasCompactSupport hcpt
  have hint_hes : ∀ i j : Fin (m + 1),
      Integrable (fun x : E ↦ A x i j * fderiv ℝ (fderiv ℝ w) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) * φf x) volume := fun i j ↦ by
    obtain ⟨LA, hLA⟩ := hA_lip i j
    have hcont2 : Continuous (fun x : E ↦ fderiv ℝ (fderiv ℝ w) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) :=
      (((hw.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).clm_apply continuous_const
    have hcont : Continuous (fun x : E ↦ A x i j * fderiv ℝ (fderiv ℝ w) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) * φf x) :=
      (hLA.continuous.mul hcont2).mul hφ_cd.continuous
    exact hcont.integrable_of_hasCompactSupport hφ_cpt.mul_left
  have hint_dr : ∀ i j : Fin (m + 1),
      Integrable (fun x : E ↦ (fderiv ℝ (fun y ↦ A y i j) x (EuclideanSpace.single i 1) *
        fderiv ℝ w x (EuclideanSpace.single j 1)) * φf x) volume := fun i j ↦ by
    obtain ⟨LA, hLA⟩ := hA_lip i j
    have haesm : AEStronglyMeasurable
        (fun x : E ↦ fderiv ℝ (fun y ↦ A y i j) x (EuclideanSpace.single i 1)) volume := by
      have h1 : AEStronglyMeasurable
          (fun x : E ↦ lineDeriv ℝ (fun y ↦ A y i j) x (EuclideanSpace.single i 1)) volume :=
        aestronglyMeasurable_lineDeriv hLA.continuous volume
      refine h1.congr ?_
      filter_upwards [hA_diff] with x hx
      exact (hx i j).lineDeriv_eq_fderiv
    have hcont_w : Continuous (fun x : E ↦ fderiv ℝ w x (EuclideanSpace.single j 1)) :=
      ((hw.of_le one_le_two).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hK_cpt : IsCompact (tsupport φf) := hφ_cpt
    obtain ⟨Mw, hMw⟩ := hK_cpt.exists_bound_of_continuousOn hcont_w.continuousOn
    have hbound : Integrable (fun x : E ↦ ((LA : ℝ) * max 0 Mw) * |φf x|) volume :=
      (hφ_cd.continuous.integrable_of_hasCompactSupport hφ_cpt).abs.const_mul _
    refine hbound.mono'
      ((haesm.mul hcont_w.aestronglyMeasurable).mul hφ_cd.continuous.aestronglyMeasurable) ?_
    filter_upwards [hA_diff] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    by_cases hxm : x ∈ tsupport φf
    · have hfdA : |fderiv ℝ (fun y ↦ A y i j) x (EuclideanSpace.single i 1)| ≤ LA := by
        have hnorm_e : ‖(EuclideanSpace.single i (1 : ℝ) : E)‖ = 1 := by
          simp [EuclideanSpace.single, PiLp.norm_single]
        have h1 := norm_fderiv_le_of_lipschitz ℝ hLA (x₀ := x)
        have h2 : ‖fderiv ℝ (fun y ↦ A y i j) x (EuclideanSpace.single i 1)‖ ≤
            ‖fderiv ℝ (fun y ↦ A y i j) x‖ *
              ‖(EuclideanSpace.single i (1 : ℝ) : E)‖ :=
          ContinuousLinearMap.le_opNorm _ _
        rw [hnorm_e, mul_one, Real.norm_eq_abs] at h2
        exact h2.trans h1
      have hfw : |fderiv ℝ w x (EuclideanSpace.single j 1)| ≤ max 0 Mw :=
        (Real.norm_eq_abs _ ▸ hMw x hxm).trans (le_max_right _ _)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hfdA hfw (abs_nonneg _) LA.2) (abs_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hxm, abs_zero, mul_zero, mul_zero]
  have hbil_eq : ∀ x : E, matrixBilinearForm (A x) (∇ φf x) (∇ w x) =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        A x i j * fderiv ℝ φf x (EuclideanSpace.single i 1) *
          fderiv ℝ w x (EuclideanSpace.single j 1) := fun x ↦ by
    simp only [matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Finset.mul_sum,
      gradient_apply_eq_fderiv]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hsum_all := Finset.sum_congr (s₁ := Finset.univ) rfl fun i (_ : i ∈ Finset.univ) ↦
    Finset.sum_congr (s₁ := Finset.univ) rfl fun j (_ : j ∈ Finset.univ) ↦ hentry i j
  simp_rw [Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsum_all
  have hI_bil : ∫ x : E, matrixBilinearForm (A x) (∇ φf x) (∇ w x) =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        ∫ x : E, A x i j * fderiv ℝ φf x (EuclideanSpace.single i 1) *
          fderiv ℝ w x (EuclideanSpace.single j 1) := by
    simp_rw [hbil_eq]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_bil i j]
    exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint_bil i j
  have hI_rhs : ∫ x : E,
      ((∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          A x i j * fderiv ℝ (fderiv ℝ w) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          fderiv ℝ (fun y ↦ A y i j) x (EuclideanSpace.single i 1) *
            fderiv ℝ w x (EuclideanSpace.single j 1)) * φf x =
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        ∫ x : E, A x i j * fderiv ℝ (fderiv ℝ w) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) * φf x) +
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        ∫ x : E, (fderiv ℝ (fun y ↦ A y i j) x (EuclideanSpace.single i 1) *
          fderiv ℝ w x (EuclideanSpace.single j 1)) * φf x) := by
    have hfun : (fun x : E ↦
        ((∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            A x i j * fderiv ℝ (fderiv ℝ w) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            fderiv ℝ (fun y ↦ A y i j) x (EuclideanSpace.single i 1) *
              fderiv ℝ w x (EuclideanSpace.single j 1)) * φf x) =
        fun x ↦ (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            A x i j * fderiv ℝ (fderiv ℝ w) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) * φf x) +
          (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            (fderiv ℝ (fun y ↦ A y i j) x (EuclideanSpace.single i 1) *
              fderiv ℝ w x (EuclideanSpace.single j 1)) * φf x) := by
      funext x
      rw [add_mul, Finset.sum_mul, Finset.sum_mul]
      congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul _ _ _
    rw [hfun, integral_add
      (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_hes i j)
      (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_dr i j)]
    congr 1
    · rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_hes i j]
      exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint_hes i j
    · rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_dr i j]
      exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint_dr i j
  rw [hI_bil, hI_rhs]
  linarith

end NonDivergenceIBP

/-! ### Whole-Space Coercive Weak Uniqueness -/

section WeakUniqueness

/-- Density extension of the homogeneous weak whole-space PDE from `𝓓(⊤, ℝ)` to any
`C¹(ℝ^{m+1})` test function `v` vanishing on `frontier (ball 0 R₁)`. -/
private lemma weak_wholeSpace_test_c1_ball {m : ℕ}
    {A : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {lam_a Lam_a B γ M₁' R₁ : ℝ}
    (hEll : UniformlyEllipticOn univ A lam_a Lam_a)
    (hA_cont : ∀ i j, Continuous (fun x ↦ A x i j))
    (hb_aesm : AEStronglyMeasurable b volume)
    (hB_nn : 0 ≤ B)
    (hb_bd : ∀ᵐ x ∂volume, ‖b x‖ ≤ B)
    (hγ_pos : 0 < γ)
    {e v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (he_cd1 : ContDiff ℝ 1 e)
    (hgrad_bd : ∀ x, ‖∇ e x‖ ≤ M₁')
    (hv_cd1 : ContDiff ℝ 1 v)
    (hv_bdry : ∀ x ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R₁), v x = 0)
    (hweak : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))), ℝ),
      ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
        (matrixBilinearForm (A x)
            (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) (∇ e x) +
          ⟪b x, ∇ e x⟫_ℝ * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x +
          γ * e x * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) = 0) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R₁,
      (matrixBilinearForm (A x) (∇ v x) (∇ e x) +
        (⟪b x, ∇ e x⟫_ℝ + γ * e x) * v x) = 0 := by
  have hLam_nn : 0 ≤ Lam_a := le_trans hEll.pos.le hEll.le
  have hA_aesm_univ : AEStronglyMeasurable A volume :=
    (continuous_pi fun i ↦ continuous_pi fun j ↦ hA_cont i j).aestronglyMeasurable
  let U : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨ball 0 R₁, isOpen_ball⟩
  have hvol_U : volume (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) < ⊤ := measure_ball_lt_top
  obtain ⟨e_sob, _, he_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := U)
      (p := 2) isOpen_univ he_cd1.contDiffOn
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R₁)
      ball_subset_closedBall (subset_univ _)
  obtain ⟨v_sob, hv_val, hv_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := U)
      (p := 2) isOpen_univ hv_cd1.contDiffOn
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R₁)
      ball_subset_closedBall (subset_univ _)
  have hv_w1p0 : v_sob ∈ w1p0Submodule volume U 2 :=
    W1p.mem_w1p0Submodule_of_continuousOn_closure (by norm_num) isBounded_ball
      hv_cd1.continuous.continuousOn hv_bdry hv_val
  have hcoeff : MemLp
      (fun x ↦ energyIntegrand (A x) ((0 : EuclideanSpace ℝ (Fin (m + 1)) → _) x)
        ((0 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x)) ⊤
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
    memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0) hLam_nn hA_aesm_univ.restrict
      aestronglyMeasurable_const aestronglyMeasurable_const
      (fun x _ η ξ ↦ ((uniformlyEllipticOn_iff.mp hEll).2.2 (mem_univ x)).2 η ξ)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  let rhs_fn : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun x ↦ ⟪b x, ∇ e x⟫_ℝ + γ * e x
  have hrhs_memLp :
      MemLp rhs_fn 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) := by
    have hge_cont : Continuous (fun x ↦ ∇ e x) :=
      (contDiff_gradient (k := 0) he_cd1).continuous
    have hrhs_aesm : AEStronglyMeasurable rhs_fn
        (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
      (hb_aesm.restrict.inner hge_cont.aestronglyMeasurable.restrict).add
        (he_cd1.continuous.aestronglyMeasurable.restrict.const_mul γ)
    obtain ⟨Me, hMe⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1)))
        R₁).exists_bound_of_continuousOn he_cd1.continuous.continuousOn
    rw [memLp_two_iff_integrable_sq hrhs_aesm]
    refine (integrableOn_const hvol_U.ne (C := (B * M₁' + γ * max 0 Me) ^ 2)).mono'
      (hrhs_aesm.pow 2) ?_
    filter_upwards [ae_restrict_of_ae hb_bd, ae_restrict_mem measurableSet_ball] with x hbx hxu
    have hMe_x : |e x| ≤ max 0 Me :=
      (Real.norm_eq_abs _ ▸ hMe x (ball_subset_closedBall hxu)).trans (le_max_right _ _)
    have h1 : |⟪b x, ∇ e x⟫_ℝ| ≤ B * M₁' := by
      calc |⟪b x, ∇ e x⟫_ℝ| ≤ ‖b x‖ * ‖∇ e x‖ := abs_real_inner_le_norm _ _
        _ ≤ B * M₁' := mul_le_mul hbx (hgrad_bd x) (norm_nonneg _) hB_nn
    have h2 : |γ * e x| ≤ γ * max 0 Me := by
      rw [abs_mul, abs_of_pos hγ_pos]
      exact mul_le_mul_of_nonneg_left hMe_x hγ_pos.le
    have h3 : |rhs_fn x| ≤ B * M₁' + γ * max 0 Me :=
      (abs_add_le _ _).trans (add_le_add h1 h2)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (rhs_fn x)]
    exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  let rhsLp : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
    hrhs_memLp.toLp rhs_fn
  let L : W1p volume U 2 →L[ℝ] ℝ :=
    energyFormH1L hcoeff e_sob + (innerSL ℝ rhsLp).comp W1p.valueL
  have h1_memLp : MemLp (fun _ : EuclideanSpace ℝ (Fin (m + 1)) ↦ (1 : ℝ)) 2
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) := by
    rw [memLp_two_iff_integrable_sq aestronglyMeasurable_const]
    exact integrableOn_const hvol_U.ne
  have hL_eval : ∀ w : W1p volume U 2,
      L w = ∫ x in (U : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        (matrixBilinearForm (A x) (W1p.gradient w x) (∇ e x) +
          (⟪b x, ∇ e x⟫_ℝ + γ * e x) * W1p.value w x) := fun w ↦ by
    dsimp only [L]
    rw [add_apply, energyFormH1L_apply, energyFormH1_def,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, W1p.valueL_apply, L2.inner_def]
    have h1 : ∫ x in (U : Set (EuclideanSpace ℝ (Fin (m + 1)))),
          energyIntegrand (A x) (0 : EuclideanSpace ℝ (Fin (m + 1))) (0 : ℝ)
            (jetField e_sob x) (jetField w x) =
        ∫ x in (U : Set (EuclideanSpace ℝ (Fin (m + 1)))),
          matrixBilinearForm (A x) (W1p.gradient w x) (∇ e x) := by
      refine integral_congr_ae ?_
      filter_upwards [he_grad] with x hgx
      simp only [energyIntegrand_apply, jetField_apply, driftForm_apply, massForm_apply,
        inner_zero_left, zero_mul, add_zero, hgx]
    have h2 : ∫ x in (U : Set (EuclideanSpace ℝ (Fin (m + 1)))),
          ⟪(rhsLp : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x, W1p.value w x⟫_ℝ =
        ∫ x in (U : Set (EuclideanSpace ℝ (Fin (m + 1)))),
          (⟪b x, ∇ e x⟫_ℝ + γ * e x) * W1p.value w x := by
      refine integral_congr_ae ?_
      filter_upwards [hrhs_memLp.coeFn_toLp] with x hx
      dsimp only [rhsLp]
      rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
    have hint_a : Integrable (fun x ↦ matrixBilinearForm (A x) (W1p.gradient w x) (∇ e x))
        (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) := by
      have haesm : AEStronglyMeasurable
          (fun x ↦ matrixBilinearForm (A x) (W1p.gradient w x) (∇ e x))
          (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) := by
        have hsum : (fun x ↦ matrixBilinearForm (A x) (W1p.gradient w x) (∇ e x)) =
            fun x ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              A x i j * (W1p.gradient w x i) * (∇ e x j) := by
          funext x
          simp only [matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [hsum]
        refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
          Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ ?_
        have hgw : AEStronglyMeasurable (fun x ↦ W1p.gradient w x i)
            (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
          (PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) i).comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable (W1p.gradient w))
        have hge : Continuous (fun x ↦ ∇ e x j) :=
          (PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) j).comp
            (contDiff_gradient (k := 0) he_cd1).continuous
        exact ((hA_cont i j).aestronglyMeasurable.restrict.mul hgw).mul
          hge.aestronglyMeasurable.restrict
      have hgw_int : Integrable (fun x ↦ ‖W1p.gradient w x‖)
          (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
        ((Lp.memLp (W1p.gradient w)).norm.integrable_mul h1_memLp).congr
          (Eventually.of_forall fun x ↦ by simp)
      refine (hgw_int.const_mul (Lam_a * M₁')).mono' haesm (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs]
      have hu := ((uniformlyEllipticOn_iff.mp hEll).2.2 (mem_univ x)).2
        (W1p.gradient w x) (∇ e x)
      calc |matrixBilinearForm (A x) (W1p.gradient w x) (∇ e x)|
          ≤ Lam_a * ‖W1p.gradient w x‖ * ‖∇ e x‖ := by
            simpa only [matrixBilinearForm_apply] using hu
        _ ≤ Lam_a * ‖W1p.gradient w x‖ * M₁' :=
            mul_le_mul_of_nonneg_left (hgrad_bd x) (mul_nonneg hLam_nn (norm_nonneg _))
        _ = (Lam_a * M₁') * ‖W1p.gradient w x‖ := by ring
    have hint_b : Integrable (fun x ↦ (⟪b x, ∇ e x⟫_ℝ + γ * e x) * W1p.value w x)
        (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
      hrhs_memLp.integrable_mul (Lp.memLp (W1p.value w))
    simp only [Pi.zero_apply]
    rw [h1, h2, ← integral_add hint_a hint_b]
  have hL_zero_sub := w1p0Submodule_subset_of_isClosed (isClosed_eq L.continuous continuous_const)
    fun φ : 𝓓(U, ℝ) ↦ by
      change L (W1p.ofTestFunctionₗ volume U 2 φ) = 0
      rw [hL_eval]
      let φ_top : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))), ℝ) :=
        ⟨φ, φ.contDiff, φ.hasCompactSupport, subset_univ _⟩
      have h1 : ∫ x in (U : Set (EuclideanSpace ℝ (Fin (m + 1)))),
            (matrixBilinearForm (A x)
                (W1p.gradient (W1p.ofTestFunctionₗ volume U 2 φ) x) (∇ e x) +
              (⟪b x, ∇ e x⟫_ℝ + γ * e x) *
                W1p.value (W1p.ofTestFunctionₗ volume U 2 φ) x) =
          ∫ x in (U : Set (EuclideanSpace ℝ (Fin (m + 1)))),
            (matrixBilinearForm (A x)
                (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) (∇ e x) +
              ⟪b x, ∇ e x⟫_ℝ * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x +
              γ * e x * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) := by
        refine integral_congr_ae ?_
        have hgv := W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ
        have hgg :
            W1p.gradient (W1p.ofTestFunctionₗ volume U 2 φ) =ᵐ[volume.restrict
              (U : Set (EuclideanSpace ℝ (Fin (m + 1))))]
            fun x ↦ ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x := by
          rw [W1p.gradient_ofTestFunctionₗ]
          exact gradientTestFunctionLp_apply_ae (mu := volume) 2 φ
        filter_upwards [hgv, hgg] with x hxv hxg
        rw [hxv, hxg]
        ring
      rw [h1]
      have h2 : ∫ x in (U : Set (EuclideanSpace ℝ (Fin (m + 1)))),
            (matrixBilinearForm (A x)
                (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) (∇ e x) +
              ⟪b x, ∇ e x⟫_ℝ * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x +
              γ * e x * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) =
          ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
            (matrixBilinearForm (A x)
                (∇ (φ_top : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) (∇ e x) +
              ⟪b x, ∇ e x⟫_ℝ * (φ_top : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x +
              γ * e x * (φ_top : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) := by
        symm
        rw [← setIntegral_univ]
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero MeasurableSet.univ.nullMeasurableSet
          (subset_univ _) (Eventually.of_forall fun x hx ↦ ?_)
        have hx_not : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :=
          fun hm ↦ hx.2 (φ.tsupport_subset hm)
        have hφ0 : (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x = 0 :=
          image_eq_zero_of_notMem_tsupport hx_not
        have hgr0 : ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x = 0 := by
          have h0 := notMem_tsupport_iff_eventuallyEq.mp hx_not
          have hfd0 : fderiv ℝ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x = 0 := by
            rw [h0.fderiv_eq]; simp
          simp only [gradient, hfd0, map_zero]
        change matrixBilinearForm (A x)
            (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) (∇ e x) +
          ⟪b x, ∇ e x⟫_ℝ * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x +
          γ * e x * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x = 0
        rw [hφ0, hgr0, map_zero, _root_.zero_apply]
        ring
      rw [h2]
      exact hweak φ_top
  have hLv : L v_sob = 0 := hL_zero_sub hv_w1p0
  rw [hL_eval] at hLv
  rw [← hLv]
  refine integral_congr_ae ?_
  filter_upwards [hv_val, hv_grad] with x hxv hxg
  rw [hxv, hxg]

/-- Core ball-cutoff energy estimate for `eq_zero_of_weak_wholeSpace_coercive`:
testing the weak equation on `ball 0 (3 * R)` against `χ(x) * e(x)` bounds
`∫_{ball 0 R} e² ≤ (Lam_a * Mχ' * M₁' * ∫ |e|) / R` for every `R ≥ 1`. -/
private lemma weak_wholeSpace_coercive_ball_est {m : ℕ}
    {A : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {lam_a Lam_a B γ M₁' Mχ' R : ℝ}
    (hEll : UniformlyEllipticOn univ A lam_a Lam_a)
    (hA_cont : ∀ i j, Continuous (fun x ↦ A x i j))
    (hb_aesm : AEStronglyMeasurable b volume)
    (hB_nn : 0 ≤ B)
    (hb_bd : ∀ᵐ x ∂volume, ‖b x‖ ≤ B)
    (hγ_coer : B ^ 2 / (2 * lam_a) + 1 ≤ γ)
    {e : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (he_cd1 : ContDiff ℝ 1 e)
    (he_int : Integrable e volume)
    (hM₁'_nn : 0 ≤ M₁')
    (hgrad_bd : ∀ x, ‖∇ e x‖ ≤ M₁')
    (χ₁ : ContDiffBump (0 : EuclideanSpace ℝ (Fin (m + 1))))
    (hχ₁_rIn : χ₁.rIn = 1) (hχ₁_rOut : χ₁.rOut = 2)
    (hMχ'_nn : 0 ≤ Mχ')
    (hMχ : ∀ x, ‖fderiv ℝ (χ₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x‖ ≤ Mχ')
    (hweak : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))), ℝ),
      ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
        (matrixBilinearForm (A x)
            (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) (∇ e x) +
          ⟪b x, ∇ e x⟫_ℝ * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x +
          γ * e x * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) = 0)
    (hR : 1 ≤ R) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, (e x) ^ 2 ≤
      (Lam_a * Mχ' * M₁' * ∫ x : EuclideanSpace ℝ (Fin (m + 1)), |e x|) / R := by
  have hlam_pos : 0 < lam_a := hEll.pos
  have hLam_nn : 0 ≤ Lam_a := le_trans hlam_pos.le hEll.le
  have hγ_pos : 0 < γ := by
    have h1 : 0 ≤ B ^ 2 / (2 * lam_a) := by positivity
    linarith
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hχ₁_cd : ContDiff ℝ 1 (χ₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :=
    χ₁.contDiff
  have hvol_U :
      volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 * R)) < ⊤ :=
    measure_ball_lt_top
  let χ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ χ₁ (R⁻¹ • x)
  have hχ_cd : ContDiff ℝ 1 χ := hχ₁_cd.comp (contDiff_id.const_smul R⁻¹)
  have hχ_nonneg : ∀ x, 0 ≤ χ x := fun _ ↦ χ₁.nonneg
  have hχ_one : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R, χ x = 1 :=
    fun x hx ↦ by
      refine χ₁.one_of_mem_closedBall ?_
      rw [hχ₁_rIn, mem_closedBall_zero_iff, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
      rw [mem_closedBall_zero_iff] at hx
      rw [inv_mul_le_iff₀ hR_pos, mul_one]
      exact hx
  have hχ_zero : ∀ x, 2 * R ≤ ‖x‖ → χ x = 0 := fun x hx ↦ by
    refine χ₁.zero_of_le_dist ?_
    rw [hχ₁_rOut, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
    rw [le_inv_mul_iff₀ hR_pos]
    linarith
  have hχ_grad_bd : ∀ x, ‖∇ χ x‖ ≤ Mχ' / R := fun x ↦ by
    have hfd : HasFDerivAt χ
        ((fderiv ℝ (χ₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (R⁻¹ • x)).comp
          (R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 1))))) x :=
      ((hχ₁_cd.differentiable one_ne_zero _).hasFDerivAt).comp x
        ((hasFDerivAt_id x).const_smul R⁻¹)
    have h1 : ‖∇ χ x‖ = ‖fderiv ℝ χ x‖ := by
      simp only [gradient, LinearIsometryEquiv.norm_map]
    rw [h1, hfd.fderiv]
    calc ‖(fderiv ℝ (χ₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (R⁻¹ • x)).comp
            (R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 1))))‖
        ≤ ‖fderiv ℝ (χ₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (R⁻¹ • x)‖ *
            ‖R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 1)))‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ Mχ' * (R⁻¹ * 1) := by
          refine mul_le_mul (hMχ _) ?_ (norm_nonneg _) hMχ'_nn
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
          exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by positivity)
      _ = Mχ' / R := by rw [mul_one, div_eq_mul_inv]
  let v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ χ x * e x
  have hv_cd1 : ContDiff ℝ 1 v := hχ_cd.mul he_cd1
  have hv_bdry :
      ∀ x ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 * R)), v x = 0 :=
    fun x hx ↦ by
      have hx_norm : ‖x‖ = 3 * R := by
        have h1 : x ∈ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 * R) :=
          frontier_ball_subset_sphere hx
        simpa only [mem_sphere_zero_iff_norm] using h1
      dsimp only [v]
      rw [hχ_zero x (by linarith), zero_mul]
  have hLv := weak_wholeSpace_test_c1_ball hEll hA_cont hb_aesm hB_nn hb_bd hγ_pos
    he_cd1 hgrad_bd hv_cd1 hv_bdry hweak
  have hgrad_v : ∀ x, ∇ v x = χ x • ∇ e x + e x • ∇ χ x := fun x ↦ by
    have hdχ := (hχ_cd.differentiable one_ne_zero x).hasFDerivAt
    have hde := (he_cd1.differentiable one_ne_zero x).hasFDerivAt
    have hdv : HasFDerivAt v (χ x • fderiv ℝ e x + e x • fderiv ℝ χ x) x := hdχ.mul hde
    simp only [gradient, hdv.fderiv, map_add, map_smul]
  have hcont_sum : ∀ {s : Finset (Fin (m + 1))} {F : Fin (m + 1) → _ → ℝ},
      (∀ i ∈ s, Continuous (F i)) →
      Continuous (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ ∑ i ∈ s, F i x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro F _; simp [continuous_const]
    | @insert a t ha ih =>
      intro F hF
      have hfun : (fun x ↦ ∑ i ∈ insert a t, F i x) =
          fun x ↦ F a x + ∑ i ∈ t, F i x := by
        funext x; exact Finset.sum_insert ha
      rw [hfun]
      exact (hF a (Finset.mem_insert_self _ _)).add
        (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
  let T_coer : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦
    χ x * (matrixBilinearForm (A x) (∇ e x) (∇ e x) +
      ⟪b x, ∇ e x⟫_ℝ * e x + γ * (e x) ^ 2)
  let T_cut : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦
    e x * matrixBilinearForm (A x) (∇ χ x) (∇ e x)
  have hsplit : ∀ x,
      matrixBilinearForm (A x) (∇ v x) (∇ e x) + (⟪b x, ∇ e x⟫_ℝ + γ * e x) * v x =
      T_coer x + T_cut x := fun x ↦ by
    rw [hgrad_v x, map_add, map_smul, map_smul, add_apply,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    dsimp only [T_coer, T_cut, v]
    ring
  have hint_cut :
      IntegrableOn T_cut (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 * R)) volume := by
    have hcont : Continuous T_cut := by
      have hbil_cont : Continuous (fun x ↦ matrixBilinearForm (A x) (∇ χ x) (∇ e x)) := by
        have hsum : (fun x ↦ matrixBilinearForm (A x) (∇ χ x) (∇ e x)) =
            fun x ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              A x i j * (∇ χ x i) * (∇ e x j) := by
          funext x
          simp only [matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [hsum]
        refine hcont_sum fun i _ ↦ hcont_sum fun j _ ↦ ?_
        exact ((hA_cont i j).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) i).comp
            (contDiff_gradient (k := 0) hχ_cd).continuous)).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) j).comp
            (contDiff_gradient (k := 0) he_cd1).continuous)
      exact he_cd1.continuous.mul hbil_cont
    exact (hcont.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 * R))).mono_set
      ball_subset_closedBall
  have hint_coer :
      IntegrableOn T_coer (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 * R)) volume := by
    have hcont1 : Continuous (fun x ↦ χ x * (matrixBilinearForm (A x) (∇ e x) (∇ e x) +
        γ * (e x) ^ 2)) := by
      have hbil_cont : Continuous (fun x ↦ matrixBilinearForm (A x) (∇ e x) (∇ e x)) := by
        have hsum : (fun x ↦ matrixBilinearForm (A x) (∇ e x) (∇ e x)) =
            fun x ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              A x i j * (∇ e x i) * (∇ e x j) := by
          funext x
          simp only [matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [hsum]
        refine hcont_sum fun i _ ↦ hcont_sum fun j _ ↦ ?_
        have hge : Continuous (fun x ↦ ∇ e x) :=
          (contDiff_gradient (k := 0) he_cd1).continuous
        exact ((hA_cont i j).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) i).comp hge)).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) j).comp hge)
      exact hχ_cd.continuous.mul (hbil_cont.add (continuous_const.mul (he_cd1.continuous.pow 2)))
    have hint1 : IntegrableOn (fun x ↦ χ x * (matrixBilinearForm (A x) (∇ e x) (∇ e x) +
        γ * (e x) ^ 2)) (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 * R)) volume :=
      (hcont1.continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 * R))).mono_set
        ball_subset_closedBall
    have hint2 : IntegrableOn (fun x ↦ χ x * (⟪b x, ∇ e x⟫_ℝ * e x))
        (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 * R)) volume := by
      have hge : Continuous (fun x ↦ ∇ e x) := (contDiff_gradient (k := 0) he_cd1).continuous
      have haesm : AEStronglyMeasurable (fun x ↦ χ x * (⟪b x, ∇ e x⟫_ℝ * e x))
          (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 * R))) :=
        hχ_cd.continuous.aestronglyMeasurable.restrict.mul
          ((hb_aesm.restrict.inner hge.aestronglyMeasurable.restrict).mul
            he_cd1.continuous.aestronglyMeasurable.restrict)
      obtain ⟨Me, hMe⟩ :=
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1)))
          (3 * R)).exists_bound_of_continuousOn he_cd1.continuous.continuousOn
      refine (integrableOn_const hvol_U.ne (C := B * M₁' * max 0 Me)).mono' haesm ?_
      filter_upwards [ae_restrict_of_ae hb_bd, ae_restrict_mem measurableSet_ball] with x hbx hxu
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hχ_nonneg x)]
      have hχ1 : χ x ≤ 1 := χ₁.le_one
      have h1 : |⟪b x, ∇ e x⟫_ℝ| ≤ B * M₁' := by
        calc |⟪b x, ∇ e x⟫_ℝ| ≤ ‖b x‖ * ‖∇ e x‖ := abs_real_inner_le_norm _ _
          _ ≤ B * M₁' := mul_le_mul hbx (hgrad_bd x) (norm_nonneg _) hB_nn
      have h2 : |e x| ≤ max 0 Me :=
        (Real.norm_eq_abs _ ▸ hMe x (ball_subset_closedBall hxu)).trans (le_max_right _ _)
      calc χ x * (|⟪b x, ∇ e x⟫_ℝ| * |e x|)
          ≤ 1 * (B * M₁' * max 0 Me) :=
            mul_le_mul hχ1 (mul_le_mul h1 h2 (abs_nonneg _) (by positivity))
              (by positivity) zero_le_one
        _ = B * M₁' * max 0 Me := one_mul _
    have hrew : T_coer = fun x ↦
        χ x * (matrixBilinearForm (A x) (∇ e x) (∇ e x) + γ * (e x) ^ 2) +
          χ x * (⟪b x, ∇ e x⟫_ℝ * e x) := by
      funext x; dsimp only [T_coer]; ring
    rw [hrew]
    exact hint1.add hint2
  have hsum_zero :
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 * R), T_coer x) +
        (∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 * R), T_cut x) = 0 := by
    rw [← integral_add hint_coer hint_cut]
    simpa only [hsplit] using hLv
  have hcoer_ae :
      ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 * R)),
      χ x * (e x) ^ 2 ≤ T_coer x := by
    filter_upwards [ae_restrict_of_ae hb_bd] with x hbx
    dsimp only [T_coer]
    refine mul_le_mul_of_nonneg_left ?_ (hχ_nonneg x)
    have hell : lam_a * ‖∇ e x‖ ^ 2 ≤ matrixBilinearForm (A x) (∇ e x) (∇ e x) := by
      simpa only [matrixBilinearForm_apply, Matrix.toQuadraticForm',
        LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply'] using
        hEll.lower_bound (mem_univ x) (∇ e x)
    have hdrift : -(B * ‖∇ e x‖ * |e x|) ≤ ⟪b x, ∇ e x⟫_ℝ * e x := by
      have h1 : |⟪b x, ∇ e x⟫_ℝ * e x| ≤ B * ‖∇ e x‖ * |e x| := by
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        calc |⟪b x, ∇ e x⟫_ℝ| ≤ ‖b x‖ * ‖∇ e x‖ := abs_real_inner_le_norm _ _
          _ ≤ B * ‖∇ e x‖ := mul_le_mul_of_nonneg_right hbx (norm_nonneg _)
      linarith [neg_abs_le (⟪b x, ∇ e x⟫_ℝ * e x)]
    have hmul_pos : 0 < 2 * lam_a := by linarith
    have hcoer_mul : B ^ 2 + 2 * lam_a ≤ 2 * lam_a * γ := by
      have h1 := mul_le_mul_of_nonneg_left hγ_coer hmul_pos.le
      have hne : (2 * lam_a) ≠ 0 := hmul_pos.ne'
      have h2 : 2 * lam_a * (B ^ 2 / (2 * lam_a) + 1) = B ^ 2 + 2 * lam_a := by
        field_simp [hne]
      linarith
    have hsq_e : |e x| ^ 2 = (e x) ^ 2 := sq_abs _
    have hyoung : 2 * lam_a * (e x) ^ 2 ≤
        2 * lam_a * (lam_a * ‖∇ e x‖ ^ 2 - B * ‖∇ e x‖ * |e x| + γ * (e x) ^ 2) := by
      nlinarith [sq_nonneg (lam_a * ‖∇ e x‖ - B * |e x|), sq_nonneg (lam_a * ‖∇ e x‖),
        sq_nonneg (e x), hsq_e, hcoer_mul]
    nlinarith
  have hball_sub :
      ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R ⊆
        ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 * R) :=
    ball_subset_ball (by linarith)
  have hint_esq :
      IntegrableOn (fun x ↦ (e x) ^ 2) (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R) volume :=
    ((he_cd1.continuous.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R)).mono_set
      ball_subset_closedBall
  have hlow : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, (e x) ^ 2 ≤
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 * R), T_coer x := by
    have h1 : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, (e x) ^ 2 ≤
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, T_coer x := by
      refine integral_mono_ae hint_esq (hint_coer.mono_set hball_sub) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hball_sub hcoer_ae,
        ae_restrict_mem measurableSet_ball] with x hx hxR
      have hχ1 : χ x = 1 := hχ_one x (ball_subset_closedBall hxR)
      rwa [hχ1, one_mul] at hx
    have h2 : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, T_coer x ≤
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 * R), T_coer x := by
      refine setIntegral_mono_set hint_coer ?_ hball_sub.eventuallySubset
      filter_upwards [hcoer_ae] with x hx
      exact le_trans (mul_nonneg (hχ_nonneg x) (sq_nonneg _)) hx
    exact h1.trans h2
  have hup : -(∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 * R), T_cut x) ≤
      (Lam_a * Mχ' * M₁' * ∫ x : EuclideanSpace ℝ (Fin (m + 1)), |e x|) / R := by
    have hpt : ∀ x, |T_cut x| ≤ (Lam_a * Mχ' * M₁' / R) * |e x| := fun x ↦ by
      dsimp only [T_cut]
      rw [abs_mul]
      have hu := ((uniformlyEllipticOn_iff.mp hEll).2.2 (mem_univ x)).2 (∇ χ x) (∇ e x)
      calc |e x| * |matrixBilinearForm (A x) (∇ χ x) (∇ e x)|
          ≤ |e x| * (Lam_a * ‖∇ χ x‖ * ‖∇ e x‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            simpa only [matrixBilinearForm_apply] using hu
        _ ≤ |e x| * (Lam_a * (Mχ' / R) * M₁') := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hχ_grad_bd x) hLam_nn)
              (hgrad_bd x) (norm_nonneg _) (by positivity)
        _ = (Lam_a * Mχ' * M₁' / R) * |e x| := by ring
    calc -(∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 * R), T_cut x)
        ≤ |∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 * R), T_cut x| := neg_le_abs _
      _ ≤ ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 * R), |T_cut x| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 * R),
            (Lam_a * Mχ' * M₁' / R) * |e x| := by
          refine integral_mono_ae hint_cut.abs
            (he_int.abs.integrableOn.const_mul _) (Eventually.of_forall hpt)
      _ = (Lam_a * Mχ' * M₁' / R) *
            ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 * R), |e x| :=
          integral_const_mul _ _
      _ ≤ (Lam_a * Mχ' * M₁' / R) * ∫ x : EuclideanSpace ℝ (Fin (m + 1)), |e x| := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hle : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 * R), |e x| ≤
              ∫ x in (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))), |e x| :=
            setIntegral_mono_set he_int.abs.integrableOn
              (Eventually.of_forall fun x ↦ abs_nonneg (e x))
              (Eventually.of_forall (subset_univ _))
          simpa only [setIntegral_univ] using hle
      _ = (Lam_a * Mχ' * M₁' * ∫ x : EuclideanSpace ℝ (Fin (m + 1)), |e x|) / R := by ring
  linarith

/-- **Whole-space coercive weak uniqueness**: if `A` is uniformly elliptic and entrywise
continuous on `ℝ^{m+1}`, `b` is a bounded a.e.-measurable drift (`‖b x‖ ≤ B` a.e.), `γ`
satisfies `B² / (2 λ_a) + 1 ≤ γ`, and `e ∈ C¹(ℝ^{m+1})` is globally integrable with
bounded gradient solving `∫ (⟨A ∇ e, ∇ φ⟩ + ⟨b, ∇ e⟩ φ + γ e φ) = 0` for all
`φ ∈ 𝓓(⊤, ℝ)`, then `e = 0` everywhere on `ℝ^{m+1}`. -/
theorem eq_zero_of_weak_wholeSpace_coercive {m : ℕ}
    {A : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {lam_a Lam_a B γ : ℝ}
    (hEll : UniformlyEllipticOn univ A lam_a Lam_a)
    (hA_cont : ∀ i j, Continuous (fun x ↦ A x i j))
    (hb_aesm : AEStronglyMeasurable b volume)
    (hB_nn : 0 ≤ B)
    (hb_bd : ∀ᵐ x ∂volume, ‖b x‖ ≤ B)
    (hγ_coer : B ^ 2 / (2 * lam_a) + 1 ≤ γ)
    {e : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (he_cd1 : ContDiff ℝ 1 e)
    (he_int : Integrable e volume)
    (he_grad_bd : ∃ M₁ : ℝ, ∀ x, ‖fderiv ℝ e x‖ ≤ M₁)
    (hweak : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))), ℝ),
      ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
        (matrixBilinearForm (A x)
            (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) (∇ e x) +
          ⟪b x, ∇ e x⟫_ℝ * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x +
          γ * e x * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) = 0) :
    ∀ x, e x = 0 := by
  have hLam_nn : 0 ≤ Lam_a := le_trans hEll.pos.le hEll.le
  obtain ⟨M₁, hM₁⟩ := he_grad_bd
  let M₁' : ℝ := max 0 M₁
  have hM₁'_nn : 0 ≤ M₁' := le_max_left _ _
  have hgrad_bd : ∀ x, ‖∇ e x‖ ≤ M₁' := fun x ↦ by
    have h1 : ‖∇ e x‖ = ‖fderiv ℝ e x‖ := by
      simp only [gradient, LinearIsometryEquiv.norm_map]
    rw [h1]
    exact (hM₁ x).trans (le_max_right _ _)
  let χ₁ : ContDiffBump (0 : EuclideanSpace ℝ (Fin (m + 1))) :=
    { rIn := 1, rOut := 2, rIn_pos := zero_lt_one, rIn_lt_rOut := one_lt_two }
  have hχ₁_cd : ContDiff ℝ 1 (χ₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :=
    χ₁.contDiff
  obtain ⟨Mχ, hMχ⟩ := (χ₁.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hχ₁_cd.continuous_fderiv one_ne_zero)
  let Mχ' : ℝ := max 0 Mχ
  have hMχ'_nn : 0 ≤ Mχ' := le_max_left _ _
  have hMχ' : ∀ x,
      ‖fderiv ℝ (χ₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x‖ ≤ Mχ' :=
    fun x ↦ (hMχ x).trans (le_max_right _ _)
  have hball_est : ∀ R : ℝ, 1 ≤ R →
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, (e x) ^ 2 ≤
        (Lam_a * Mχ' * M₁' * ∫ x : EuclideanSpace ℝ (Fin (m + 1)), |e x|) / R :=
    fun R hR ↦ weak_wholeSpace_coercive_ball_est hEll hA_cont hb_aesm hB_nn hb_bd hγ_coer
      he_cd1 he_int hM₁'_nn hgrad_bd χ₁ rfl rfl hMχ'_nn hMχ' hweak hR
  intro x
  let R₀ : ℝ := max 1 (‖x‖ + 1)
  have hR₀_ge1 : 1 ≤ R₀ := le_max_left _ _
  have hx_in : x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R₀ := by
    rw [mem_ball_zero_iff]
    exact lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hint_R₀ : IntegrableOn (fun y ↦ (e y) ^ 2)
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R₀) volume :=
    ((he_cd1.continuous.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R₀)).mono_set
      ball_subset_closedBall
  have hI_nonneg : 0 ≤ ∫ y in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R₀, (e y) ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun y _ ↦ sq_nonneg _
  have hI_le : ∀ R : ℝ, R₀ ≤ R →
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R₀, (e y) ^ 2 ≤
        (Lam_a * Mχ' * M₁' * ∫ y : EuclideanSpace ℝ (Fin (m + 1)), |e y|) / R := by
    intro R hR
    have hsub :
        ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R₀ ⊆
          ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R := ball_subset_ball hR
    have hint_R :
        IntegrableOn (fun y ↦ (e y) ^ 2) (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R) volume :=
      ((he_cd1.continuous.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R)).mono_set
        ball_subset_closedBall
    have hmono : ∫ y in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R₀, (e y) ^ 2 ≤
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, (e y) ^ 2 :=
      setIntegral_mono_set hint_R (Eventually.of_forall fun y ↦ sq_nonneg _) hsub.eventuallySubset
    exact hmono.trans (hball_est R (hR₀_ge1.trans hR))
  have hI_zero : ∫ y in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R₀, (e y) ^ 2 = 0 := by
    by_contra hne
    have hpos : 0 < ∫ y in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R₀, (e y) ^ 2 :=
      lt_of_le_of_ne hI_nonneg (Ne.symm hne)
    let I₀ : ℝ := ∫ y in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R₀, (e y) ^ 2
    let C_num : ℝ := Lam_a * Mχ' * M₁' * ∫ y : EuclideanSpace ℝ (Fin (m + 1)), |e y|
    have hC_nn : 0 ≤ C_num :=
      mul_nonneg (by positivity) (integral_nonneg fun y ↦ abs_nonneg _)
    let R_big : ℝ := max R₀ ((C_num + 1) / I₀ + 1)
    have hR_ge : R₀ ≤ R_big := le_max_left _ _
    have hR_pos : 0 < R_big := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hR₀_ge1) hR_ge
    have h1 : I₀ ≤ C_num / R_big := hI_le R_big hR_ge
    have h2 : (C_num + 1) / I₀ < R_big := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have h3 : C_num + 1 < R_big * I₀ := by
      rw [div_lt_iff₀ hpos] at h2
      linarith
    have h4 : R_big * I₀ ≤ C_num := by
      have h1' := (le_div_iff₀ hR_pos).mp h1
      linarith
    linarith
  have hae_zero : (fun y ↦ (e y) ^ 2) =ᵐ[volume.restrict
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R₀)] 0 := by
    rw [integral_eq_zero_iff_of_nonneg (fun y ↦ sq_nonneg (e y)) hint_R₀] at hI_zero
    exact hI_zero
  have hpt_sq :
      EqOn (fun y ↦ (e y) ^ 2) 0 (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R₀) :=
    Measure.eqOn_open_of_ae_eq hae_zero isOpen_ball (he_cd1.continuous.pow 2).continuousOn
      continuousOn_const
  exact sq_eq_zero_iff.mp (hpt_sq hx_in)

end WeakUniqueness

end TauCeti.PDE
