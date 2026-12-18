module

public import PaperLib.Analysis.ParabolicEllipticSchauder.HolderHierarchy
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Neumann Energy Identities, Parabolic Gronwall Uniqueness, and Parabolic Hölder Compactness

Under standard Lean axioms, analytical foundations for classical screened elliptic and linear
parabolic homogeneous
Neumann problems on smooth $C^{2,\theta}$ bounded Euclidean domains (`IsSmoothNeumannDomain`),
together with Ascoli--Arzelà compactness of parabolic Hölder balls in
`BoundedContinuousFunction` and the coupled parabolic--elliptic Schauder fixed-point theorem via
`TauCeti.schauderFixedPoint_compactConvex`.

## Main declarations

* `TauCeti.PDE.IsSmoothNeumannDomain.integral_grad_sq_add_screened_eq`,
  `TauCeti.PDE.IsSmoothNeumannDomain.integral_sq_le_of_isClassicalScreenedNeumannSolution`,
  `TauCeti.PDE.IsSmoothNeumannDomain.eqOn_of_isClassicalScreenedNeumannSolution`: Green's energy
  identity, $L^2(\Omega)$ stability, and uniqueness on $\overline{\Omega}$ for classical screened
  elliptic Neumann solutions when $\lambda > 0$.
* `TauCeti.PDE.isClassicalScreenedNeumannSolution_zero_const`,
  `TauCeti.PDE.not_unique_screenedNeumann_at_zero`,
  `TauCeti.PDE.not_exists_screenedNeumann_at_zero_const_one`: sharpness under standard Lean axioms
  witnesses at
  $\lambda = 0$ showing that both uniqueness and solvability fail on every smooth Neumann domain.
* `TauCeti.PDE.IsSmoothNeumannDomain.eqOn_of_isClassicalParabolicNeumannSolution`: $L^2(\Omega)$
  Gronwall uniqueness on $\overline{Q_T}$ for classical parabolic homogeneous Neumann solutions in
  $C^{2+\delta, 1+\delta/2}(\overline{Q_T})$.
* `TauCeti.PDE.parabolicHolderBallBCF`, `TauCeti.PDE.parabolicHolderBallBCF_def`,
  `TauCeti.PDE.mem_parabolicHolderBallBCF_iff`,
  `TauCeti.PDE.memParabolicHolder_extend_of_mem_parabolicHolderBallBCF`,
  `TauCeti.PDE.parabolicHolderNorm_extend_le_of_mem_parabolicHolderBallBCF`,
  `TauCeti.PDE.convex_parabolicHolderBallBCF`, `TauCeti.PDE.isClosed_parabolicHolderBallBCF`,
  `TauCeti.PDE.nonempty_parabolicHolderBallBCF`, `TauCeti.PDE.const_mem_parabolicHolderBallBCF`,
  `TauCeti.PDE.const_not_mem_parabolicHolderBallBCF`,
  `TauCeti.PDE.isCompact_parabolicHolderBallBCF`,
  `TauCeti.PDE.exists_parabolicHolderBallBCF_fixedPoint`,
  `TauCeti.PDE.exists_coupled_parabolic_elliptic_schauder_fixedPoint`: parabolic Hölder balls in
  `BoundedContinuousFunction`, positive/negative witnesses, Ascoli--Arzelà compactness, and Schauder
  fixed-point existence for coupled parabolic--elliptic Neumann systems.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti ParabolicSpaceTime
open scoped ENNReal Gradient InnerProductSpace Laplacian BoundedContinuousFunction

namespace TauCeti.PDE

/-! ### Elliptic Screened Neumann Energy Identity, $L^2$ Stability, and $\lambda = 0$ Sharpness -/

section EllipticNeumannEnergy

variable {n : ℕ}

private lemma integrableOn_of_continuousOn_closure {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded Ω) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContinuousOn φ (closure Ω)) : IntegrableOn φ Ω volume :=
  (hφ.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure

private lemma continuous_fderivDivergence_of_contDiff
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hF : ContDiff ℝ 1 F) :
    Continuous (fderivDivergence F) := by
  rw [fderivDivergence_def]
  refine continuous_finsetSum _ fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
  exact ((pj.contDiff.comp hF).continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma continuous_laplacian_of_contDiff {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContDiff ℝ 2 v) : Continuous (Δ v) := by
  have hfun : Δ v = fderivDivergence (gradient v) :=
    funext fun x ↦ (fderivDivergence_gradient_eq_laplacian hv x).symm
  rw [hfun]
  exact continuous_fderivDivergence_of_contDiff (contDiff_gradient (k := 1) hv)

private lemma eqOn_zero_closure_of_setIntegral_sq_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContinuousOn φ (closure Ω))
    (hint0 : ∫ x in Ω, φ x ^ 2 = 0) :
    EqOn φ 0 (closure Ω) := by
  have hint_sq : IntegrableOn (fun x ↦ φ x ^ 2) Ω volume :=
    integrableOn_of_continuousOn_closure hΩ_bdd (hφ.pow 2)
  have hae0 : (fun x ↦ φ x ^ 2) =ᵐ[volume.restrict Ω] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      hint_sq.integrable).mp hint0
  have hφ_int : EqOn φ 0 Ω := by
    intro x hx
    by_contra hne
    have hcont_at : ContinuousAt φ x := (hφ.mono subset_closure).continuousAt (hΩ_open.mem_nhds hx)
    have hmem : Ω ∩ {y | φ y ≠ 0} ∈ nhds x :=
      Filter.inter_mem (hΩ_open.mem_nhds hx) (hcont_at.preimage_mem_nhds (isOpen_ne.mem_nhds hne))
    obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp hmem
    have hpos : 0 < volume U := hU_open.measure_pos volume ⟨x, hxU⟩
    have hsub : U ⊆ Ω ∩ {y | φ y ^ 2 ≠ 0} := fun y hy ↦
      ⟨(hU_sub hy).1, pow_ne_zero 2 (hU_sub hy).2⟩
    have hzero : volume (Ω ∩ {y | φ y ^ 2 ≠ 0}) = 0 := by
      have h1 : (volume.restrict Ω) {y | φ y ^ 2 ≠ 0} = 0 := by
        simpa [Filter.EventuallyEq, ae_iff] using hae0
      rw [Measure.restrict_apply' hΩ_open.measurableSet, Set.inter_comm] at h1
      exact h1
    exact hpos.ne' (measure_mono_null hsub hzero)
  exact hφ_int.of_subset_closure hφ continuousOn_const subset_closure Subset.rfl

private lemma integral_grad_sq_add_mul_laplacian_eq_zero {θ : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContDiff ℝ 2 v) (hbnd_v : ∀ x ∈ D.boundarySet, ⟪gradient v x, D.outwardNormal x⟫_ℝ = 0) :
    IntegrableOn (fun x ↦ ‖gradient v x‖ ^ 2) D.interiorSet volume ∧
      IntegrableOn (fun x ↦ v x * Δ v x) D.interiorSet volume ∧
      (∫ x in D.interiorSet, ‖gradient v x‖ ^ 2) + ∫ x in D.interiorSet, v x * Δ v x = 0 := by
  have hv_c1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have hgrad_c1 : ContDiff ℝ 1 (gradient v) := contDiff_gradient (k := 1) hv
  have hgg := (isGaussGreenBoundaryDomain_iff.mp hD.isGaussGreen).2.2.2.2.2.2.2
    (fun y ↦ v y • gradient v y) (hv_c1.smul hgrad_c1)
  have hbnd : ∫ x in frontier D.interiorSet,
      ⟪v x • gradient v x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure = 0 := by
    rw [← hD.boundarySet_eq]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      rw [real_inner_smul_left, hbnd_v x hx, mul_zero]
  have hdiv_zero : ∫ x in D.interiorSet, fderivDivergence (fun y ↦ v y • gradient v y) x = 0 :=
    hgg.2.2.trans hbnd
  have hint_grad : IntegrableOn (fun x ↦ ‖gradient v x‖ ^ 2) D.interiorSet volume :=
    integrableOn_of_continuousOn_closure hD.isBounded
      (hgrad_c1.continuous.norm.pow 2).continuousOn
  have hint_vlap : IntegrableOn (fun x ↦ v x * Δ v x) D.interiorSet volume :=
    integrableOn_of_continuousOn_closure hD.isBounded
      (hv_c1.continuous.mul (continuous_laplacian_of_contDiff hv)).continuousOn
  refine ⟨hint_grad, hint_vlap, ?_⟩
  rw [← integral_add hint_grad hint_vlap]
  refine (setIntegral_congr_fun hD.isOpen.measurableSet fun x _ ↦ ?_).trans hdiv_zero
  rw [fderivDivergence_smul_eq hv_c1 hgrad_c1 x, real_inner_self_eq_norm_sq,
    fderivDivergence_gradient_eq_laplacian hv x]

/-- Green's energy identity for a classical screened elliptic Neumann solution $V$ on a smooth
$C^{2,\theta}$ bounded domain $D$:
$\int_\Omega (\|\nabla V(x)\|^2 + \lambda V(x)^2)\,dx = \int_\Omega V(x) g(x)\,dx$. -/
theorem IsSmoothNeumannDomain.integral_grad_sq_add_screened_eq {θ : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) {lam : ℝ} {g V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsClassicalScreenedNeumannSolution D lam g V) :
    ∫ x in D.interiorSet, (‖gradient V x‖ ^ 2 + lam * V x ^ 2) ∂D.interiorMeasure =
      ∫ x in D.interiorSet, V x * g x ∂D.interiorMeasure := by
  obtain ⟨hV2, hpde, hbc⟩ := isClassicalScreenedNeumannSolution_iff.mp hV
  obtain ⟨hint_grad, hint_vlap, hgreen⟩ :=
    integral_grad_sq_add_mul_laplacian_eq_zero hD hV2 hbc
  have hint_v2 : IntegrableOn (fun x ↦ lam * V x ^ 2) D.interiorSet volume :=
    integrableOn_of_continuousOn_closure hD.isBounded
      (continuous_const.mul (hV2.continuous.pow 2)).continuousOn
  rw [hD.interiorMeasure_eq]
  calc ∫ x in D.interiorSet, (‖gradient V x‖ ^ 2 + lam * V x ^ 2)
    _ = (∫ x in D.interiorSet, ‖gradient V x‖ ^ 2) +
          ∫ x in D.interiorSet, lam * V x ^ 2 := integral_add hint_grad hint_v2
    _ = (∫ x in D.interiorSet, -(V x * Δ V x)) +
          ∫ x in D.interiorSet, lam * V x ^ 2 := by rw [integral_neg]; linarith
    _ = ∫ x in D.interiorSet, (-(V x * Δ V x) + lam * V x ^ 2) :=
        (integral_add hint_vlap.neg hint_v2).symm
    _ = ∫ x in D.interiorSet, V x * (-Δ V x + lam * V x) :=
        setIntegral_congr_fun hD.isOpen.measurableSet fun _ _ ↦ by ring
    _ = ∫ x in D.interiorSet, V x * g x :=
        setIntegral_congr_fun hD.isOpen.measurableSet fun x hx ↦ by rw [hpde x hx]

/-- Energy $L^2(\Omega)$ stability for classical screened elliptic Neumann solutions with
$\lambda > 0$:
$\int_\Omega V(x)^2\,dx \le \lambda^{-2} \int_\Omega g(x)^2\,dx$. -/
theorem IsSmoothNeumannDomain.integral_sq_le_of_isClassicalScreenedNeumannSolution {θ : ℝ}
    {D : GaussGreenBundle n} (hD : IsSmoothNeumannDomain θ D) {lam : ℝ} (hlam : 0 < lam)
    {g V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : IsClassicalScreenedNeumannSolution D lam g V)
    (hg : IntegrableOn (fun x ↦ g x ^ 2) D.interiorSet D.interiorMeasure) :
    ∫ x in D.interiorSet, V x ^ 2 ∂D.interiorMeasure ≤
      (1 / lam ^ 2) * ∫ x in D.interiorSet, g x ^ 2 ∂D.interiorMeasure := by
  have henergy := hD.integral_grad_sq_add_screened_eq hV
  obtain ⟨hV2, hpde, _⟩ := isClassicalScreenedNeumannSolution_iff.mp hV
  rw [hD.interiorMeasure_eq] at henergy hg ⊢
  have hV2_int : IntegrableOn (fun x ↦ V x ^ 2) D.interiorSet volume :=
    integrableOn_of_continuousOn_closure hD.isBounded (hV2.continuous.pow 2).continuousOn
  have hgrad_int : IntegrableOn (fun x ↦ ‖gradient V x‖ ^ 2) D.interiorSet volume :=
    integrableOn_of_continuousOn_closure hD.isBounded
      ((contDiff_gradient (k := 1) hV2).continuous.norm.pow 2).continuousOn
  have hVg_int : IntegrableOn (fun x ↦ V x * g x) D.interiorSet volume := by
    have hcont : IntegrableOn (fun x ↦ V x * (-Δ V x + lam * V x)) D.interiorSet volume :=
      integrableOn_of_continuousOn_closure hD.isBounded
        (hV2.continuous.mul
          ((continuous_laplacian_of_contDiff hV2).neg.add
            (continuous_const.mul hV2.continuous))).continuousOn
    exact hcont.congr_fun (fun x hx ↦ by dsimp only; rw [hpde x hx]) hD.isOpen.measurableSet
  have hyoung : ∀ x ∈ D.interiorSet,
      V x * g x ≤ (2 * lam)⁻¹ * g x ^ 2 + (lam / 2) * V x ^ 2 := fun x _ ↦ by
    have hpos : 0 < 2 * lam := by positivity
    have hnn : 0 ≤ 2 * lam * ((2 * lam)⁻¹ * g x - V x / 2) ^ 2 := mul_nonneg hpos.le (sq_nonneg _)
    calc V x * g x
      _ = (2 * lam)⁻¹ * g x ^ 2 + (lam / 2) * V x ^ 2 -
            2 * lam * ((2 * lam)⁻¹ * g x - V x / 2) ^ 2 := by field_simp; ring
      _ ≤ (2 * lam)⁻¹ * g x ^ 2 + (lam / 2) * V x ^ 2 := by linarith
  have hint_rhs : IntegrableOn (fun x ↦ (2 * lam)⁻¹ * g x ^ 2 + (lam / 2) * V x ^ 2)
      D.interiorSet volume := (hg.const_mul (2 * lam)⁻¹).add (hV2_int.const_mul (lam / 2))
  have hint_young : ∫ x in D.interiorSet, V x * g x ≤
      (2 * lam)⁻¹ * (∫ x in D.interiorSet, g x ^ 2) +
        (lam / 2) * ∫ x in D.interiorSet, V x ^ 2 := by
    calc ∫ x in D.interiorSet, V x * g x
      _ ≤ ∫ x in D.interiorSet, ((2 * lam)⁻¹ * g x ^ 2 + (lam / 2) * V x ^ 2) :=
          setIntegral_mono_on hVg_int hint_rhs hD.isOpen.measurableSet hyoung
      _ = (2 * lam)⁻¹ * (∫ x in D.interiorSet, g x ^ 2) +
            (lam / 2) * ∫ x in D.interiorSet, V x ^ 2 := by
          rw [integral_add (hg.const_mul _) (hV2_int.const_mul _),
            integral_const_mul, integral_const_mul]
  have hgrad_nn : 0 ≤ ∫ x in D.interiorSet, ‖gradient V x‖ ^ 2 :=
    setIntegral_nonneg hD.isOpen.measurableSet fun _ _ ↦ sq_nonneg _
  have hlhs : lam * ∫ x in D.interiorSet, V x ^ 2 ≤
      ∫ x in D.interiorSet, (‖gradient V x‖ ^ 2 + lam * V x ^ 2) := by
    rw [integral_add hgrad_int (hV2_int.const_mul _), integral_const_mul]; linarith
  have hcomb : (lam / 2) * ∫ x in D.interiorSet, V x ^ 2 ≤
      (2 * lam)⁻¹ * ∫ x in D.interiorSet, g x ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 2 / lam)
  calc ∫ x in D.interiorSet, V x ^ 2
    _ = (2 / lam) * ((lam / 2) * ∫ x in D.interiorSet, V x ^ 2) := by field_simp
    _ ≤ (2 / lam) * ((2 * lam)⁻¹ * ∫ x in D.interiorSet, g x ^ 2) := hmul
    _ = (1 / lam ^ 2) * ∫ x in D.interiorSet, g x ^ 2 := by field_simp

/-- Uniqueness on $\overline{\Omega}$ for classical screened elliptic Neumann solutions with
$\lambda > 0$. -/
theorem IsSmoothNeumannDomain.eqOn_of_isClassicalScreenedNeumannSolution {θ : ℝ}
    {D : GaussGreenBundle n} (hD : IsSmoothNeumannDomain θ D) {lam : ℝ} (hlam : 0 < lam)
    {g V₁ V₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₁ : IsClassicalScreenedNeumannSolution D lam g V₁)
    (h₂ : IsClassicalScreenedNeumannSolution D lam g V₂) :
    EqOn V₁ V₂ (closure D.interiorSet) := by
  let W : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ V₁ x - V₂ x
  have hW : IsClassicalScreenedNeumannSolution D lam (fun _ ↦ 0) W := by
    have hsub := h₁.sub h₂
    have hg0 : (fun x ↦ g x - g x) = fun _ ↦ 0 := funext fun _ ↦ sub_self _
    rwa [hg0] at hsub
  have hle : ∫ x in D.interiorSet, W x ^ 2 ≤ 0 := by
    have hg0 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ) ^ 2)
        D.interiorSet D.interiorMeasure := by simp
    have h := hD.integral_sq_le_of_isClassicalScreenedNeumannSolution hlam hW hg0
    rw [hD.interiorMeasure_eq] at h
    simpa using h
  have hint0 : ∫ x in D.interiorSet, W x ^ 2 = 0 :=
    le_antisymm hle (setIntegral_nonneg hD.isOpen.measurableSet fun _ _ ↦ sq_nonneg _)
  have hW_cl := eqOn_zero_closure_of_setIntegral_sq_eq_zero hD.isOpen hD.isBounded
    (isClassicalScreenedNeumannSolution_iff.mp hW).1.continuous.continuousOn hint0
  exact fun x hx ↦ sub_eq_zero.mp (hW_cl hx)

/-- Every constant function $c_0$ solves the unscreened ($\lambda = 0$) homogeneous Neumann
problem $-\Delta V = 0$ on any `GaussGreenBundle`. -/
theorem isClassicalScreenedNeumannSolution_zero_const (D : GaussGreenBundle n) (c₀ : ℝ) :
    IsClassicalScreenedNeumannSolution D 0 (fun _ ↦ 0) (fun _ ↦ c₀) := by
  have hgrad0 : gradient (fun _ : EuclideanSpace ℝ (Fin n) ↦ c₀) = fun _ ↦ 0 := by
    funext x
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
    simp
  rw [isClassicalScreenedNeumannSolution_iff]
  refine ⟨contDiff_const, fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · rw [← fderivDivergence_gradient_eq_laplacian contDiff_const x, hgrad0, fderivDivergence_apply]
    simp
  · rw [hgrad0]; simp

/-- Sharpness of $\lambda > 0$ for elliptic Neumann uniqueness: at $\lambda = 0$, every smooth
$C^{2,\theta}$ Neumann domain admits distinct $C^{2,\theta}(\overline{\Omega})$ classical
solutions of $-\Delta V = 0$ with homogeneous Neumann boundary condition. -/
theorem not_unique_screenedNeumann_at_zero {θ : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) :
    ∃ V₁ V₂ : EuclideanSpace ℝ (Fin n) → ℝ,
      MemSpatialC2Holder θ D.interiorSet V₁ ∧
      MemSpatialC2Holder θ D.interiorSet V₂ ∧
      IsClassicalScreenedNeumannSolution D 0 (fun _ ↦ 0) V₁ ∧
      IsClassicalScreenedNeumannSolution D 0 (fun _ ↦ 0) V₂ ∧
      ¬ EqOn V₁ V₂ (closure D.interiorSet) := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 1,
    MemSpatialC2Holder.of_contDiff hD.theta_pos hD.theta_lt_one hD.isBounded contDiff_const,
    MemSpatialC2Holder.of_contDiff hD.theta_pos hD.theta_lt_one hD.isBounded contDiff_const,
    isClassicalScreenedNeumannSolution_zero_const D 0,
    isClassicalScreenedNeumannSolution_zero_const D 1, ?_⟩
  intro heq
  obtain ⟨x₀, hx₀⟩ := hD.nonempty
  have h01 : (0 : ℝ) = 1 := heq (subset_closure hx₀)
  norm_num at h01

/-- Sharpness of $\lambda > 0$ for elliptic Neumann solvability: at $\lambda = 0$, on every smooth
$C^{2,\theta}$ Neumann domain $D$, the equation $-\Delta V = 1$ in $\Omega$ with
$\langle \nabla V, \nu \rangle = 0$ on $\partial\Omega$ has no classical $C^2(\mathbb{R}^n)$
solution. -/
theorem not_exists_screenedNeumann_at_zero_const_one {θ : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) :
    ¬ ∃ V : EuclideanSpace ℝ (Fin n) → ℝ,
      IsClassicalScreenedNeumannSolution D 0 (fun _ ↦ 1) V := by
  rintro ⟨V, hV⟩
  obtain ⟨hV2, hpde, hbc⟩ := isClassicalScreenedNeumannSolution_iff.mp hV
  have hgg := (isGaussGreenBoundaryDomain_iff.mp hD.isGaussGreen).2.2.2.2.2.2.2
    (gradient V) (contDiff_gradient (k := 1) hV2)
  have hbnd : ∫ x in frontier D.interiorSet,
      ⟪gradient V x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure = 0 := by
    rw [← hD.boundarySet_eq]
    exact setIntegral_eq_zero_of_forall_eq_zero hbc
  have hint_zero : ∫ x in D.interiorSet, fderivDivergence (gradient V) x = 0 :=
    hgg.2.2.trans hbnd
  have hint_neg : ∫ x in D.interiorSet, fderivDivergence (gradient V) x =
      -volume.real D.interiorSet := by
    have hcongr : ∫ x in D.interiorSet, fderivDivergence (gradient V) x =
        ∫ _ in D.interiorSet, (-1 : ℝ) :=
      setIntegral_congr_fun hD.isOpen.measurableSet fun x hx ↦ by
        rw [fderivDivergence_gradient_eq_laplacian hV2 x]
        have hx' := hpde x hx; linarith
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_neg_one]
  have hvol_pos : 0 < volume.real D.interiorSet :=
    ENNReal.toReal_pos (hD.isOpen.measure_pos volume hD.nonempty).ne' hD.isBounded.measure_lt_top.ne
  linarith

end EllipticNeumannEnergy

/-! ### Parabolic Neumann $L^2$ Gronwall Uniqueness -/

section ParabolicNeumannUniqueness

variable {n : ℕ}

private lemma mem_closure_parabolicCylinder_ofCoords {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    (hT : 0 < T) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Ω)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ofCoords x t ∈ closure (parabolicCylinder Ω T) := by
  rw [mem_closure_parabolicCylinder_iff hT, space_ofCoords, time_ofCoords]; exact ⟨hx, ht⟩

private lemma eq_zero_of_hasDerivAt_le_mul {E E' : ℝ → ℝ} {T K : ℝ} (hT : 0 < T)
    (hcont : ContinuousOn E (Icc 0 T)) (h0 : E 0 ≤ 0)
    (hnn : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ E t)
    (hderiv : ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt E (E' t) t)
    (hle : ∀ t ∈ Ioo (0 : ℝ) T, E' t ≤ K * E t) :
    ∀ t ∈ Icc (0 : ℝ) T, E t = 0 := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-K * t) * E t
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hcont
  have hg_deriv : ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt g
      (Real.exp (-K * t) * (E' t - K * E t)) t := fun t ht ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -K * s) (-K) t := by
      simpa using (hasDerivAt_id t).const_mul (-K)
    exact (hlin.exp.mul (hderiv t ht)).congr_deriv (by ring)
  have hg_anti : AntitoneOn g (Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hg_cont
      (fun t ht ↦
        (hg_deriv t (by rwa [interior_Icc] at ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        rw [(hg_deriv t ht).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hle t ht)))
  intro t ht
  have hgt : g t ≤ g 0 := hg_anti (left_mem_Icc.mpr hT.le) ht ht.1
  have hg0 : g 0 ≤ 0 := by dsimp [g]; simpa using h0
  exact le_antisymm (nonpos_of_mul_nonpos_right (hgt.trans hg0) (Real.exp_pos _)) (hnn t ht)

private lemma continuousOn_setIntegral_sq_slice {T M_w : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hT : 0 < T)
    {w : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hw_cont : ContinuousOn w (closure (parabolicCylinder Ω T)))
    (hw_bdd : ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T, |w (ofCoords x t)| ≤ M_w) :
    ContinuousOn (fun t ↦ ∫ x in Ω, w (ofCoords x t) ^ 2) (Icc 0 T) := by
  have hμ_const : Integrable (fun _ : EuclideanSpace ℝ (Fin n) ↦ M_w ^ 2) (volume.restrict Ω) :=
    (integrableOn_of_continuousOn_closure hΩ_bdd continuousOn_const).integrable
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_seqContinuous.mpr fun seq t₀ hlim ↦ ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M_w ^ 2) ?_ ?_ hμ_const ?_
  · exact Filter.Eventually.of_forall fun k ↦
      (((hw_cont.comp
          (continuous_ofCoords.comp (continuous_id.prodMk continuous_const)).continuousOn
          (fun _ hx ↦ mem_closure_parabolicCylinder_ofCoords hT hx (seq k).2)).pow 2).mono
        subset_closure).aestronglyMeasurable hΩ_open.measurableSet
  · exact Filter.Eventually.of_forall fun k ↦
      (ae_restrict_iff' hΩ_open.measurableSet).mpr <| Filter.Eventually.of_forall fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hb := hw_bdd x (subset_closure hx) (seq k).1 (seq k).2
        nlinarith [abs_nonneg (w (ofCoords x (seq k).1)), sq_abs (w (ofCoords x (seq k).1))]
  · refine (ae_restrict_iff' hΩ_open.measurableSet).mpr <|
      Filter.Eventually.of_forall fun x hx ↦ ?_
    have h_pair : Filter.Tendsto (fun k ↦ ofCoords x (seq k).1) Filter.atTop
        (nhds (ofCoords x t₀.1)) :=
      (continuous_ofCoords.tendsto (x, t₀.1)).comp
        (tendsto_const_nhds.prodMk_nhds ((continuous_subtype_val.tendsto t₀).comp hlim))
    have h_in : ∀ k, ofCoords x (seq k).1 ∈ closure (parabolicCylinder Ω T) :=
      fun k ↦ mem_closure_parabolicCylinder_ofCoords hT (subset_closure hx) (seq k).2
    have h_t0 : ofCoords x t₀.1 ∈ closure (parabolicCylinder Ω T) :=
      mem_closure_parabolicCylinder_ofCoords hT (subset_closure hx) t₀.2
    exact ((hw_cont _ h_t0).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h_pair
        (Filter.Eventually.of_forall h_in))).pow 2

private lemma hasDerivAt_setIntegral_sq_slice {T M_w M_dt : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hT : 0 < T)
    {w w_dt : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hw_cont : ContinuousOn w (closure (parabolicCylinder Ω T)))
    (hw_dt_cont : ContinuousOn w_dt (closure (parabolicCylinder Ω T)))
    (hw_bdd : ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T, |w (ofCoords x t)| ≤ M_w)
    (hdt_bdd : ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T, |w_dt (ofCoords x t)| ≤ M_dt)
    (hw_dt_eq : ∀ x ∈ Ω, ∀ t ∈ Ioo (0 : ℝ) T,
      HasDerivAt (fun s ↦ w (ofCoords x s)) (w_dt (ofCoords x t)) t)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) :
    HasDerivAt (fun s ↦ ∫ x in Ω, w (ofCoords x s) ^ 2)
      (∫ x in Ω, 2 * w (ofCoords x t) * w_dt (ofCoords x t)) t := by
  have hs_nhds : Ioo (0 : ℝ) T ∈ nhds t := isOpen_Ioo.mem_nhds ht
  have hμ_const : Integrable (fun _ : EuclideanSpace ℝ (Fin n) ↦ 2 * M_w * M_dt)
      (volume.restrict Ω) :=
    (integrableOn_of_continuousOn_closure hΩ_bdd continuousOn_const).integrable
  have hslice_cont : ∀ s ∈ Icc (0 : ℝ) T, ContinuousOn (fun x ↦ w (ofCoords x s)) (closure Ω) :=
    fun s hs ↦ hw_cont.comp
      (continuous_ofCoords.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun _ hx ↦ mem_closure_parabolicCylinder_ofCoords hT hx hs)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict Ω)
    (F := fun s x ↦ w (ofCoords x s) ^ 2)
    (F' := fun s x ↦ 2 * w (ofCoords x s) * w_dt (ofCoords x s))
    (bound := fun _ ↦ 2 * M_w * M_dt) hs_nhds ?_ ?_ ?_ ?_ hμ_const ?_).2
  · filter_upwards [hs_nhds] with s hs
    exact (((hslice_cont s ⟨hs.1.le, hs.2.le⟩).pow 2).mono subset_closure).aestronglyMeasurable
      hΩ_open.measurableSet
  · exact (integrableOn_of_continuousOn_closure hΩ_bdd
      ((hslice_cont t ⟨ht.1.le, ht.2.le⟩).pow 2)).integrable
  · have hc_dt : ContinuousOn (fun x ↦ 2 * w (ofCoords x t) * w_dt (ofCoords x t)) (closure Ω) :=
      (continuousOn_const.mul (hslice_cont t ⟨ht.1.le, ht.2.le⟩)).mul
        (hw_dt_cont.comp
          (continuous_ofCoords.comp (continuous_id.prodMk continuous_const)).continuousOn
          (fun _ hx ↦ mem_closure_parabolicCylinder_ofCoords hT hx ⟨ht.1.le, ht.2.le⟩))
    exact (hc_dt.mono subset_closure).aestronglyMeasurable hΩ_open.measurableSet
  · refine (ae_restrict_iff' hΩ_open.measurableSet).mpr <|
      Filter.Eventually.of_forall fun x hx s hs ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg zero_le_two]
    have h1 := hw_bdd x (subset_closure hx) s ⟨hs.1.le, hs.2.le⟩
    have h2 := hdt_bdd x (subset_closure hx) s ⟨hs.1.le, hs.2.le⟩
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 zero_le_two) h2 (abs_nonneg _)
      (mul_nonneg zero_le_two (le_trans (abs_nonneg _) h1))
  · refine (ae_restrict_iff' hΩ_open.measurableSet).mpr <|
      Filter.Eventually.of_forall fun x hx s hs ↦ ?_
    have hmul := (hw_dt_eq x hx s hs).mul (hw_dt_eq x hx s hs)
    have hfn : (fun r ↦ w (ofCoords x r) ^ 2) = fun r ↦ w (ofCoords x r) * w (ofCoords x r) :=
      funext fun _ ↦ sq _
    rw [hfn]
    exact hmul.congr_deriv (by ring)

private lemma parabolic_energy_pointwise_le {δ T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hT : 0 < T)
    {b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    {c : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hbc : IsHolderRegularParabolicCoeffs δ Ω T b c)
    {w : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ} {w_dt_val : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hx : x ∈ Ω) (ht_icc : t ∈ Icc (0 : ℝ) T)
    (hdt_w : parabolicTimeDeriv w (ofCoords x t) = w_dt_val)
    (hpde : parabolicNeumannOp b c w (ofCoords x t) = 0) :
    2 * w (ofCoords x t) * w_dt_val ≤
      2 * (w (ofCoords x t) * Δ (fun y ↦ w (ofCoords y t)) x) +
        2 * ‖gradient (fun y ↦ w (ofCoords y t)) x‖ ^ 2 +
        ((∑ i : Fin n, parabolicHolderNorm δ Ω T (fun p ↦ b p i) ^ 2) +
          2 * parabolicHolderNorm δ Ω T c) * w (ofCoords x t) ^ 2 := by
  obtain ⟨hb_hol, hc_hol⟩ := isHolderRegularParabolicCoeffs_iff.mp hbc
  set p := ofCoords x t
  set B_b_sq := ∑ i : Fin n, parabolicHolderNorm δ Ω T (fun q ↦ b q i) ^ 2
  set B_c := parabolicHolderNorm δ Ω T c
  have hp_mem : p ∈ closure (parabolicCylinder Ω T) :=
    mem_closure_parabolicCylinder_ofCoords hT (subset_closure hx) ht_icc
  rw [parabolicNeumannOp_apply, hdt_w, parabolicSpatialGrad_apply, space_ofCoords,
    time_ofCoords] at hpde
  have hb_norm : ‖b p‖ ^ 2 ≤ B_b_sq := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    have hi := abs_le_parabolicHolderNorm (hb_hol i) hp_mem
    nlinarith [abs_nonneg (b p i), sq_abs (b p i)]
  have hc_abs : |c p| ≤ B_c := abs_le_parabolicHolderNorm hc_hol hp_mem
  have hcs : |⟪b p, gradient (fun y ↦ w (ofCoords y t)) x⟫_ℝ| ≤
      ‖b p‖ * ‖gradient (fun y ↦ w (ofCoords y t)) x‖ := abs_real_inner_le_norm _ _
  have hyoung_b : 2 * |w p| * (‖b p‖ * ‖gradient (fun y ↦ w (ofCoords y t)) x‖) ≤
      2 * ‖gradient (fun y ↦ w (ofCoords y t)) x‖ ^ 2 + B_b_sq * w p ^ 2 := by
    have hsq : 0 ≤ (2 * ‖gradient (fun y ↦ w (ofCoords y t)) x‖ - ‖b p‖ * |w p|) ^ 2 :=
      sq_nonneg _
    have habs_sq : |w p| ^ 2 = w p ^ 2 := sq_abs _
    have hb2 : ‖b p‖ ^ 2 * w p ^ 2 ≤ B_b_sq * w p ^ 2 :=
      mul_le_mul_of_nonneg_right hb_norm (sq_nonneg _)
    nlinarith [sq_nonneg ‖gradient (fun y ↦ w (ofCoords y t)) x‖]
  have h_inner_bd : -2 * w p * ⟪b p, gradient (fun y ↦ w (ofCoords y t)) x⟫_ℝ ≤
      2 * |w p| * (‖b p‖ * ‖gradient (fun y ↦ w (ofCoords y t)) x‖) := by
    have h1 : -(2 * w p * ⟪b p, gradient (fun y ↦ w (ofCoords y t)) x⟫_ℝ) ≤
        |2 * w p * ⟪b p, gradient (fun y ↦ w (ofCoords y t)) x⟫_ℝ| := neg_le_abs _
    rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two] at h1
    have h2 : -2 * w p * ⟪b p, gradient (fun y ↦ w (ofCoords y t)) x⟫_ℝ =
        -(2 * w p * ⟪b p, gradient (fun y ↦ w (ofCoords y t)) x⟫_ℝ) := by ring
    rw [h2]
    exact h1.trans (mul_le_mul_of_nonneg_left hcs (mul_nonneg zero_le_two (abs_nonneg _)))
  have hc_bd : -2 * c p * w p ^ 2 ≤ 2 * B_c * w p ^ 2 := by
    have h1 : -c p ≤ B_c := (neg_le_abs _).trans hc_abs
    nlinarith [sq_nonneg (w p)]
  have hmul_pde : 2 * w p * w_dt_val =
      2 * (w p * Δ (fun y ↦ w (ofCoords y t)) x) +
        (-2 * w p * ⟪b p, gradient (fun y ↦ w (ofCoords y t)) x⟫_ℝ) +
        (-2 * c p * w p ^ 2) := by
    linarith [congrArg (fun r ↦ 2 * w p * r) hpde]
  linarith

private lemma parabolic_energy_deriv_le {θ δ T : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D)
    {b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    {c : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hbc : IsHolderRegularParabolicCoeffs δ D.interiorSet T b c)
    {w w_dt : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hw_sol : IsClassicalParabolicNeumannSolution D T b c (fun _ ↦ 0) (fun _ ↦ 0) w)
    (hw_dt_cont : ContinuousOn w_dt (closure (parabolicCylinder D.interiorSet T)))
    (hw_dt_eq : ∀ x ∈ D.interiorSet, ∀ t ∈ Ioo (0 : ℝ) T,
      HasDerivAt (fun s ↦ w (ofCoords x s)) (w_dt (ofCoords x t)) t)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) :
    (∫ x in D.interiorSet, 2 * w (ofCoords x t) * w_dt (ofCoords x t)) ≤
      ((∑ i : Fin n, parabolicHolderNorm δ D.interiorSet T (fun p ↦ b p i) ^ 2) +
        2 * parabolicHolderNorm δ D.interiorSet T c) *
        ∫ x in D.interiorSet, w (ofCoords x t) ^ 2 := by
  set Ω := D.interiorSet
  obtain ⟨hT, _, hc2, _, hpde, hneu, _⟩ := isClassicalParabolicNeumannSolution_iff.mp hw_sol
  have ht_ioc : t ∈ Ioc (0 : ℝ) T := ⟨ht.1, ht.2.le⟩
  have ht_icc : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2.le⟩
  have hw_c2 : ContDiff ℝ 2 (fun x ↦ w (ofCoords x t)) := hc2 t ht_ioc
  obtain ⟨hint_grad_on, hint_wlap_on, hgreen⟩ :=
    integral_grad_sq_add_mul_laplacian_eq_zero hD hw_c2 (fun x hx ↦ hneu x hx t ht_ioc)
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict Ω
  have hint_grad : Integrable (fun x ↦ ‖gradient (fun y ↦ w (ofCoords y t)) x‖ ^ 2) μ :=
    hint_grad_on.integrable
  have hint_wlap : Integrable (fun x ↦ w (ofCoords x t) * Δ (fun y ↦ w (ofCoords y t)) x) μ :=
    hint_wlap_on.integrable
  have hint_w2 : Integrable (fun x ↦ w (ofCoords x t) ^ 2) μ :=
    (integrableOn_of_continuousOn_closure hD.isBounded
      (hw_c2.continuous.pow 2).continuousOn).integrable
  have hint_dt : Integrable (fun x ↦ 2 * w (ofCoords x t) * w_dt (ofCoords x t)) μ := by
    have hc_dt : ContinuousOn (fun x ↦ 2 * w (ofCoords x t) * w_dt (ofCoords x t)) (closure Ω) :=
      (continuousOn_const.mul hw_c2.continuous.continuousOn).mul
        (hw_dt_cont.comp
          (continuous_ofCoords.comp (continuous_id.prodMk continuous_const)).continuousOn
          (fun _ hx ↦ mem_closure_parabolicCylinder_ofCoords hT hx ht_icc))
    exact (integrableOn_of_continuousOn_closure hD.isBounded hc_dt).integrable
  set K_gron := (∑ i : Fin n, parabolicHolderNorm δ Ω T (fun p ↦ b p i) ^ 2) +
    2 * parabolicHolderNorm δ Ω T c
  have hpt_le : ∀ x ∈ Ω,
      2 * w (ofCoords x t) * w_dt (ofCoords x t) ≤
        2 * (w (ofCoords x t) * Δ (fun y ↦ w (ofCoords y t)) x) +
          2 * ‖gradient (fun y ↦ w (ofCoords y t)) x‖ ^ 2 + K_gron * w (ofCoords x t) ^ 2 :=
    fun x hx ↦ parabolic_energy_pointwise_le hT hbc hx ht_icc
      (by
        rw [parabolicTimeDeriv_apply, space_ofCoords, time_ofCoords]
        exact (hw_dt_eq x hx t ht).deriv)
      (hpde x hx t ht_ioc)
  have hint_12 : Integrable
      (fun x ↦ 2 * (w (ofCoords x t) * Δ (fun y ↦ w (ofCoords y t)) x) +
        2 * ‖gradient (fun y ↦ w (ofCoords y t)) x‖ ^ 2) μ :=
    (hint_wlap.const_mul 2).add (hint_grad.const_mul 2)
  have hint_rhs : Integrable
      (fun x ↦ 2 * (w (ofCoords x t) * Δ (fun y ↦ w (ofCoords y t)) x) +
        2 * ‖gradient (fun y ↦ w (ofCoords y t)) x‖ ^ 2 + K_gron * w (ofCoords x t) ^ 2) μ :=
    hint_12.add (hint_w2.const_mul K_gron)
  calc ∫ x, 2 * w (ofCoords x t) * w_dt (ofCoords x t) ∂μ
    _ ≤ ∫ x, (2 * (w (ofCoords x t) * Δ (fun y ↦ w (ofCoords y t)) x) +
          2 * ‖gradient (fun y ↦ w (ofCoords y t)) x‖ ^ 2 + K_gron * w (ofCoords x t) ^ 2) ∂μ :=
        setIntegral_mono_on hint_dt hint_rhs hD.isOpen.measurableSet hpt_le
    _ = (∫ x, (2 * (w (ofCoords x t) * Δ (fun y ↦ w (ofCoords y t)) x) +
          2 * ‖gradient (fun y ↦ w (ofCoords y t)) x‖ ^ 2) ∂μ) +
          ∫ x, K_gron * w (ofCoords x t) ^ 2 ∂μ :=
        integral_add hint_12 (hint_w2.const_mul K_gron)
    _ = 2 * (∫ x, w (ofCoords x t) * Δ (fun y ↦ w (ofCoords y t)) x ∂μ) +
          2 * (∫ x, ‖gradient (fun y ↦ w (ofCoords y t)) x‖ ^ 2 ∂μ) +
          K_gron * ∫ x, w (ofCoords x t) ^ 2 ∂μ := by
        rw [integral_add (hint_wlap.const_mul 2) (hint_grad.const_mul 2),
          integral_const_mul, integral_const_mul, integral_const_mul]
    _ = K_gron * ∫ x, w (ofCoords x t) ^ 2 ∂μ := by dsimp only [μ, Ω]; linarith [hgreen]

/-- **Homogeneous parabolic Neumann $L^2$ Gronwall Uniqueness**: on a smooth $C^{2,\theta}$
bounded domain $D$ with $\delta$-Hölder coefficients $(b, c)$, every classical parabolic homogeneous
Neumann solution $w$ with zero source and zero initial datum that admits a bounded continuous time
derivative $w_{\mathrm{dt}}$ on $\overline{Q_T}$ vanishes identically on $\overline{Q_T}$. -/
theorem IsSmoothNeumannDomain.eqOn_zero_of_isClassicalParabolicNeumannSolution {θ δ T : ℝ}
    {D : GaussGreenBundle n} (hD : IsSmoothNeumannDomain θ D)
    {b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    {c w w_dt : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hbc : IsHolderRegularParabolicCoeffs δ D.interiorSet T b c)
    (hw_sol : IsClassicalParabolicNeumannSolution D T b c (fun _ ↦ 0) (fun _ ↦ 0) w)
    (hw_dt_cont : ContinuousOn w_dt (closure (parabolicCylinder D.interiorSet T)))
    {M_w M_dt : ℝ}
    (hw_bdd : ∀ x ∈ closure D.interiorSet, ∀ t ∈ Icc (0 : ℝ) T, |w (ofCoords x t)| ≤ M_w)
    (hdt_bdd : ∀ x ∈ closure D.interiorSet, ∀ t ∈ Icc (0 : ℝ) T, |w_dt (ofCoords x t)| ≤ M_dt)
    (hw_dt_eq : ∀ x ∈ D.interiorSet, ∀ t ∈ Ioo (0 : ℝ) T,
      HasDerivAt (fun s ↦ w (ofCoords x s)) (w_dt (ofCoords x t)) t) :
    EqOn w 0 (closure (parabolicCylinder D.interiorSet T)) := by
  set Ω := D.interiorSet
  obtain ⟨hT, hw_cont, _, _, _, _, hw_ic⟩ := isClassicalParabolicNeumannSolution_iff.mp hw_sol
  let E : ℝ → ℝ := fun t ↦ ∫ x in Ω, w (ofCoords x t) ^ 2
  let E' : ℝ → ℝ := fun t ↦ ∫ x in Ω, 2 * w (ofCoords x t) * w_dt (ofCoords x t)
  have hE_cont : ContinuousOn E (Icc 0 T) :=
    continuousOn_setIntegral_sq_slice hD.isOpen hD.isBounded hT hw_cont hw_bdd
  have hE_deriv : ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt E (E' t) t := fun t ht ↦
    hasDerivAt_setIntegral_sq_slice hD.isOpen hD.isBounded hT hw_cont hw_dt_cont hw_bdd hdt_bdd
      hw_dt_eq ht
  have hE_gron : ∀ t ∈ Ioo (0 : ℝ) T,
      E' t ≤ ((∑ i : Fin n, parabolicHolderNorm δ Ω T (fun p ↦ b p i) ^ 2) +
        2 * parabolicHolderNorm δ Ω T c) * E t :=
    fun t ht ↦ parabolic_energy_deriv_le hD hbc hw_sol hw_dt_cont hw_dt_eq ht
  have hE0 : E 0 ≤ 0 := by
    have h0_eq : ∫ x in Ω, w (ofCoords x 0) ^ 2 = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        rw [hw_ic x (subset_closure hx)]; simp
    exact h0_eq.le
  have hE_nn : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ E t :=
    fun _ _ ↦ setIntegral_nonneg hD.isOpen.measurableSet fun _ _ ↦ sq_nonneg _
  have hE_zero := eq_zero_of_hasDerivAt_le_mul hT hE_cont hE0 hE_nn hE_deriv hE_gron
  have hw_zero_slice : ∀ t ∈ Icc (0 : ℝ) T, EqOn (fun x ↦ w (ofCoords x t)) 0 (closure Ω) :=
    fun t ht ↦ eqOn_zero_closure_of_setIntegral_sq_eq_zero hD.isOpen hD.isBounded
      (hw_cont.comp
        (continuous_ofCoords.comp (continuous_id.prodMk continuous_const)).continuousOn
        (fun _ hx ↦ mem_closure_parabolicCylinder_ofCoords hT hx ht))
      (hE_zero t ht)
  intro p hp
  obtain ⟨hp1, hp2⟩ := (mem_closure_parabolicCylinder_iff hT).mp hp
  have hzero : w (ofCoords p.space p.time) = 0 := hw_zero_slice p.time hp2 hp1
  rwa [ofCoords_space_time] at hzero

/-- **Parabolic Neumann $L^2$ Gronwall Uniqueness**: on a smooth $C^{2,\theta}$ bounded domain $D$
with $\delta$-Hölder coefficients $(b, c)$, any two classical parabolic homogeneous Neumann
solutions $u_1, u_2 \in C^{2+\delta, 1+\delta/2}(\overline{Q_T})$ with the same source $f$ and
initial datum $u_0$ agree on $\overline{Q_T}$. -/
theorem IsSmoothNeumannDomain.eqOn_of_isClassicalParabolicNeumannSolution {θ δ T : ℝ}
    {D : GaussGreenBundle n} (hD : IsSmoothNeumannDomain θ D)
    {b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    {c f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u₁ u₂ : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hbc : IsHolderRegularParabolicCoeffs δ D.interiorSet T b c)
    (hu₁_reg : MemParabolicC21Holder δ D.interiorSet T u₁)
    (hu₂_reg : MemParabolicC21Holder δ D.interiorSet T u₂)
    (hu₁ : IsClassicalParabolicNeumannSolution D T b c f u₀ u₁)
    (hu₂ : IsClassicalParabolicNeumannSolution D T b c f u₀ u₂) :
    EqOn u₁ u₂ (closure (parabolicCylinder D.interiorSet T)) := by
  set Ω := D.interiorSet
  obtain ⟨hT, _, _, hdiff₁, _, _, _⟩ := isClassicalParabolicNeumannSolution_iff.mp hu₁
  obtain ⟨_, _, _, hdiff₂, _, _, _⟩ := isClassicalParabolicNeumannSolution_iff.mp hu₂
  let w : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ := fun p ↦ u₁ p - u₂ p
  let w_dt : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun p ↦ parabolicTimeDeriv u₁ p - parabolicTimeDeriv u₂ p
  have hw_sol : IsClassicalParabolicNeumannSolution D T b c (fun _ ↦ 0) (fun _ ↦ 0) w := by
    have hsub := hu₁.sub hu₂
    have hf0 : (fun p ↦ f p - f p) = fun _ ↦ 0 := funext fun _ ↦ sub_self _
    have hu0 : (fun x ↦ u₀ x - u₀ x) = fun _ ↦ 0 := funext fun _ ↦ sub_self _
    rwa [hf0, hu0] at hsub
  have hdt_hol1 : MemParabolicHolder δ Ω T (parabolicTimeDeriv u₁) :=
    hu₁_reg.memParabolicHolder_timeDeriv
  have hdt_hol2 : MemParabolicHolder δ Ω T (parabolicTimeDeriv u₂) :=
    hu₂_reg.memParabolicHolder_timeDeriv
  have hzero := hD.eqOn_zero_of_isClassicalParabolicNeumannSolution hbc hw_sol
    ((memParabolicHolder_iff.mp hdt_hol1).2.2.1.sub (memParabolicHolder_iff.mp hdt_hol2).2.2.1)
    (fun x hx t ht ↦ by
      have hp := mem_closure_parabolicCylinder_ofCoords hT hx ht
      exact (abs_sub _ _).trans (add_le_add
        (abs_le_parabolicHolderNorm hu₁_reg.memParabolicHolder hp)
        (abs_le_parabolicHolderNorm hu₂_reg.memParabolicHolder hp)))
    (fun x hx t ht ↦ by
      have hp := mem_closure_parabolicCylinder_ofCoords hT hx ht
      exact (abs_sub _ _).trans (add_le_add
        (abs_le_parabolicHolderNorm hdt_hol1 hp) (abs_le_parabolicHolderNorm hdt_hol2 hp)))
    (fun x hx t ht ↦ by
      have h1 := (hdiff₁ x hx t ⟨ht.1, ht.2.le⟩).hasDerivAt
      have h2 := (hdiff₂ x hx t ⟨ht.1, ht.2.le⟩).hasDerivAt
      simpa [w, w_dt, parabolicTimeDeriv_apply, space_ofCoords, time_ofCoords] using h1.fun_sub h2)
  exact fun p hp ↦ sub_eq_zero.mp (hzero hp)

end ParabolicNeumannUniqueness

/-! ### Ascoli--Arzelà Compactness of Parabolic Hölder Balls and Coupled Schauder Fixed Point -/

section HolderCompactnessAndSchauderFixedPoint

variable {n : ℕ}

/-- Closed parabolic $C^{\alpha, \alpha/2}(\overline{Q_T})$ ball of radius $(R_0, R_1)$ inside the
Banach space `BoundedContinuousFunction (closure (parabolicCylinder Ω T)) ℝ`: bounded continuous
functions $v$ on $\overline{Q_T}$ satisfying $|v(z)| \le R_0$ and
$|v(z) - v(w)| \le R_1 d_{\mathrm{par}}(z, w)^\alpha$ for all $z, w \in \overline{Q_T}$. -/
def parabolicHolderBallBCF (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (T R₀ R₁ : ℝ) :
    Set (closure (parabolicCylinder Ω T) →ᵇ ℝ) :=
  {v | (∀ z : closure (parabolicCylinder Ω T), |v z| ≤ R₀) ∧
    ∀ z w : closure (parabolicCylinder Ω T), |v z - v w| ≤ R₁ * dist z.1 w.1 ^ α}

/-- Unfolding identity for `parabolicHolderBallBCF`. -/
theorem parabolicHolderBallBCF_def (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (T R₀ R₁ : ℝ) :
    parabolicHolderBallBCF α Ω T R₀ R₁ =
      {v | (∀ z : closure (parabolicCylinder Ω T), |v z| ≤ R₀) ∧
        ∀ z w : closure (parabolicCylinder Ω T), |v z - v w| ≤ R₁ * dist z.1 w.1 ^ α} := by rfl

/-- Membership characterization for `parabolicHolderBallBCF`. -/
@[simp, grind =] theorem mem_parabolicHolderBallBCF_iff {α : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T R₀ R₁ : ℝ}
    {v : closure (parabolicCylinder Ω T) →ᵇ ℝ} :
    v ∈ parabolicHolderBallBCF α Ω T R₀ R₁ ↔
      (∀ z : closure (parabolicCylinder Ω T), |v z| ≤ R₀) ∧
        ∀ z w : closure (parabolicCylinder Ω T), |v z - v w| ≤ R₁ * dist z.1 w.1 ^ α := by rfl

private lemma parabolicHolderENorm_extend_le_of_mem_parabolicHolderBallBCF {α T R₀ R₁ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {v : closure (parabolicCylinder Ω T) →ᵇ ℝ}
    (hv : v ∈ parabolicHolderBallBCF α Ω T R₀ R₁)
    (extV : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ)
    (hext : ∀ z : closure (parabolicCylinder Ω T), extV z.1 = v z) :
    parabolicHolderENorm α Ω T extV ≤ ENNReal.ofReal R₀ + ENNReal.ofReal R₁ :=
  parabolicHolderENorm_le_of_bounds
    (fun p hp ↦ by rw [hext ⟨p, hp⟩]; exact hv.1 ⟨p, hp⟩)
    (fun p hp q hq ↦ by rw [hext ⟨p, hp⟩, hext ⟨q, hq.1⟩]; exact hv.2 ⟨p, hp⟩ ⟨q, hq.1⟩)

/-- For every element $v$ of `parabolicHolderBallBCF` ($0 < \alpha < 1$), any space-time extension
agreeing with $v$ on $\overline{Q_T}$ belongs to `MemParabolicHolder`. -/
theorem memParabolicHolder_extend_of_mem_parabolicHolderBallBCF {α T R₀ R₁ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hα0 : 0 < α) (hα1 : α < 1)
    {v : closure (parabolicCylinder Ω T) →ᵇ ℝ} (hv : v ∈ parabolicHolderBallBCF α Ω T R₀ R₁)
    (extV : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ)
    (hext : ∀ z : closure (parabolicCylinder Ω T), extV z.1 = v z) :
    MemParabolicHolder α Ω T extV := by
  have hcont : ContinuousOn extV (closure (parabolicCylinder Ω T)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfn : (closure (parabolicCylinder Ω T)).domRestrict extV = v := funext fun z ↦ hext z
    rw [hfn]
    exact v.continuous
  have hlt : parabolicHolderENorm α Ω T extV < ⊤ :=
    lt_of_le_of_lt (parabolicHolderENorm_extend_le_of_mem_parabolicHolderBallBCF hv extV hext)
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)
  exact memParabolicHolder_iff.mpr ⟨hα0, hα1, hcont, hlt⟩

/-- For every element $v$ of `parabolicHolderBallBCF` ($R_0, R_1 \ge 0$), any space-time extension
agreeing with $v$ on $\overline{Q_T}$ satisfies
`parabolicHolderNorm α Ω T extV ≤ R₀ + R₁`. -/
theorem parabolicHolderNorm_extend_le_of_mem_parabolicHolderBallBCF {α T R₀ R₁ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hR₀ : 0 ≤ R₀) (hR₁ : 0 ≤ R₁)
    {v : closure (parabolicCylinder Ω T) →ᵇ ℝ} (hv : v ∈ parabolicHolderBallBCF α Ω T R₀ R₁)
    (extV : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ)
    (hext : ∀ z : closure (parabolicCylinder Ω T), extV z.1 = v z) :
    parabolicHolderNorm α Ω T extV ≤ R₀ + R₁ := by
  have hen := parabolicHolderENorm_extend_le_of_mem_parabolicHolderBallBCF hv extV hext
  rw [← ENNReal.ofReal_add hR₀ hR₁] at hen
  rw [parabolicHolderNorm_apply]
  exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hen).trans_eq
    (ENNReal.toReal_ofReal (add_nonneg hR₀ hR₁))

/-- `parabolicHolderBallBCF` is convex in `BoundedContinuousFunction` on $\overline{Q_T}$. -/
theorem convex_parabolicHolderBallBCF (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (T R₀ R₁ : ℝ) :
    Convex ℝ (parabolicHolderBallBCF α Ω T R₀ R₁) := by
  intro u hu v hv a b ha hb hab
  refine ⟨fun z ↦ ?_, fun z w ↦ ?_⟩
  · calc |(a • u + b • v) z|
      _ = |a * u z + b * v z| := rfl
      _ ≤ |a * u z| + |b * v z| := abs_add_le _ _
      _ = a * |u z| + b * |v z| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * R₀ + b * R₀ :=
          add_le_add (mul_le_mul_of_nonneg_left (hu.1 z) ha)
            (mul_le_mul_of_nonneg_left (hv.1 z) hb)
      _ = R₀ := by rw [← add_mul, hab, one_mul]
  · calc |(a • u + b • v) z - (a • u + b • v) w|
      _ = |a * (u z - u w) + b * (v z - v w)| := by
          simp only [add_apply, smul_apply, smul_eq_mul]
          ring_nf
      _ ≤ |a * (u z - u w)| + |b * (v z - v w)| := abs_add_le _ _
      _ = a * |u z - u w| + b * |v z - v w| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (R₁ * dist z.1 w.1 ^ α) + b * (R₁ * dist z.1 w.1 ^ α) :=
          add_le_add (mul_le_mul_of_nonneg_left (hu.2 z w) ha)
            (mul_le_mul_of_nonneg_left (hv.2 z w) hb)
      _ = R₁ * dist z.1 w.1 ^ α := by rw [← add_mul, hab, one_mul]

/-- `parabolicHolderBallBCF` is closed in the uniform norm topology of
`BoundedContinuousFunction` on $\overline{Q_T}$. -/
theorem isClosed_parabolicHolderBallBCF (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (T R₀ R₁ : ℝ) :
    IsClosed (parabolicHolderBallBCF α Ω T R₀ R₁) := by
  have heq : parabolicHolderBallBCF α Ω T R₀ R₁ =
      (⋂ z : closure (parabolicCylinder Ω T),
        {v : closure (parabolicCylinder Ω T) →ᵇ ℝ | |v z| ≤ R₀}) ∩
      ⋂ (z : closure (parabolicCylinder Ω T)) (w : closure (parabolicCylinder Ω T)),
        {v : closure (parabolicCylinder Ω T) →ᵇ ℝ | |v z - v w| ≤ R₁ * dist z.1 w.1 ^ α} := by
    ext v; simp [parabolicHolderBallBCF_def]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun z ↦ ?_)
    (isClosed_iInter fun z ↦ isClosed_iInter fun w ↦ ?_)
  · exact isClosed_le (continuous_abs.comp (BoundedContinuousFunction.evalCLM ℝ z).continuous)
      continuous_const
  · exact isClosed_le
      (continuous_abs.comp ((BoundedContinuousFunction.evalCLM ℝ z).continuous.sub
        (BoundedContinuousFunction.evalCLM ℝ w).continuous))
      continuous_const

/-- For $R_0, R_1 \ge 0$, `parabolicHolderBallBCF` is nonempty (containing $0$). -/
theorem nonempty_parabolicHolderBallBCF (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (T : ℝ) {R₀ R₁ : ℝ} (hR₀ : 0 ≤ R₀) (hR₁ : 0 ≤ R₁) :
    (parabolicHolderBallBCF α Ω T R₀ R₁).Nonempty :=
  ⟨0, fun _ ↦ by simpa using hR₀, fun z w ↦ by
    simpa using mul_nonneg hR₁ (Real.rpow_nonneg dist_nonneg α)⟩

/-- Positive witness for `parabolicHolderBallBCF`: every constant function $c$ with $|c| \le R_0$
belongs to `parabolicHolderBallBCF α Ω T R₀ R₁` whenever $R_1 \ge 0$ (in particular $c = R_0$
gives a nonzero element whenever $R_0 > 0$). -/
theorem const_mem_parabolicHolderBallBCF (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (T : ℝ) {R₀ R₁ c : ℝ} (hc : |c| ≤ R₀) (hR₁ : 0 ≤ R₁) :
    BoundedContinuousFunction.const (closure (parabolicCylinder Ω T)) c ∈
      parabolicHolderBallBCF α Ω T R₀ R₁ := by
  rw [mem_parabolicHolderBallBCF_iff]
  refine ⟨fun _ ↦ by simpa using hc, fun z w ↦ ?_⟩
  simpa using mul_nonneg hR₁ (Real.rpow_nonneg dist_nonneg α)

/-- Negative (non-tautology) witness for `parabolicHolderBallBCF`: on any nonempty spatial set
$\Omega$ with horizon $T > 0$, a constant function $c$ with $R_0 < |c|$ does not belong to
`parabolicHolderBallBCF α Ω T R₀ R₁`. -/
theorem const_not_mem_parabolicHolderBallBCF (α : ℝ) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {T R₀ R₁ c : ℝ} (hΩ : Ω.Nonempty) (hT : 0 < T) (hc : R₀ < |c|) :
    BoundedContinuousFunction.const (closure (parabolicCylinder Ω T)) c ∉
      parabolicHolderBallBCF α Ω T R₀ R₁ := by
  intro hmem
  obtain ⟨x₀, hx₀⟩ := hΩ
  have hp : ofCoords x₀ 0 ∈ closure (parabolicCylinder Ω T) :=
    mem_closure_parabolicCylinder_ofCoords hT (subset_closure hx₀) ⟨le_rfl, hT.le⟩
  have hle := (mem_parabolicHolderBallBCF_iff.mp hmem).1 ⟨ofCoords x₀ 0, hp⟩
  simp only [BoundedContinuousFunction.const_apply] at hle
  linarith

/-- **Ascoli--Arzelà Parabolic Hölder Compactness**: on any bounded spatial domain
$\Omega \subset \mathbb{R}^n$ and finite horizon $T > 0$, for every $\alpha > 0$ and
$R_0, R_1 \in \mathbb{R}$, `parabolicHolderBallBCF α Ω T R₀ R₁` is compact in
`BoundedContinuousFunction` on $\overline{Q_T}$. -/
theorem isCompact_parabolicHolderBallBCF {α T R₀ R₁ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hα : 0 < α) (hT : 0 < T)
    (hΩ : Bornology.IsBounded Ω) :
    IsCompact (parabolicHolderBallBCF α Ω T R₀ R₁) := by
  have hK_cyl : IsCompact (closure (parabolicCylinder Ω T)) := by
    rw [closure_parabolicCylinder_eq Ω hT, coordsHomeomorph.isCompact_preimage]
    exact hΩ.isCompact_closure.prod isCompact_Icc
  have : CompactSpace (closure (parabolicCylinder Ω T)) := isCompact_iff_compactSpace.mp hK_cyl
  have hK_val : IsCompact (Icc (-R₀) R₀) := isCompact_Icc
  have hmem_val : ∀ (f : closure (parabolicCylinder Ω T) →ᵇ ℝ)
      (z : closure (parabolicCylinder Ω T)),
      f ∈ parabolicHolderBallBCF α Ω T R₀ R₁ → f z ∈ Icc (-R₀) R₀ :=
    fun f z hf ↦ abs_le.mp (hf.1 z)
  have hequi : Equicontinuous
      (fun f : parabolicHolderBallBCF α Ω T R₀ R₁ ↦
        (f.1 : closure (parabolicCylinder Ω T) → ℝ)) := by
    intro z₀
    refine Metric.equicontinuousAt_iff.mpr fun ε hε ↦ ?_
    set K := max R₁ 0 + 1
    have hK_pos : 0 < K := by positivity
    set r := (ε / K) ^ (1 / α)
    refine ⟨r, by positivity, fun z hz_dist ⟨f, hf⟩ ↦ ?_⟩
    rw [Subtype.dist_eq] at hz_dist
    have hd_rpow : dist z.1 z₀.1 ^ α ≤ ε / K := by
      calc dist z.1 z₀.1 ^ α
        _ ≤ r ^ α := Real.rpow_le_rpow dist_nonneg hz_dist.le hα.le
        _ = ε / K := by
            dsimp [r]
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
    rw [Real.dist_eq, abs_sub_comm]
    calc |f z - f z₀|
      _ ≤ R₁ * dist z.1 z₀.1 ^ α := hf.2 z z₀
      _ ≤ max R₁ 0 * dist z.1 z₀.1 ^ α :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg α)
      _ ≤ max R₁ 0 * (ε / K) := mul_le_mul_of_nonneg_left hd_rpow (le_max_right _ _)
      _ < K * (ε / K) := mul_lt_mul_of_pos_right (by dsimp [K]; linarith) (div_pos hε hK_pos)
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'
  have hcomp_cl : IsCompact (closure (parabolicHolderBallBCF α Ω T R₀ R₁)) :=
    BoundedContinuousFunction.arzela_ascoli (Icc (-R₀) R₀) hK_val
      (parabolicHolderBallBCF α Ω T R₀ R₁) hmem_val hequi
  rwa [(isClosed_parabolicHolderBallBCF α Ω T R₀ R₁).closure_eq] at hcomp_cl

/-- **Parabolic Hölder Ball Schauder Fixed Point**: on a bounded spatial domain
$\Omega \subset \mathbb{R}^n$ and finite horizon $T > 0$, any continuous self-map $\Phi$ of
`parabolicHolderBallBCF α Ω T R₀ R₁` ($\alpha > 0$, $R_0, R_1 \ge 0$) admits a fixed point
$u^* \in \mathrm{parabolicHolderBallBCF}\,\alpha\,\Omega\,T\,R_0\,R_1$ with $\Phi(u^*) = u^*$. -/
theorem exists_parabolicHolderBallBCF_fixedPoint {α T R₀ R₁ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hα : 0 < α) (hT : 0 < T)
    (hΩ : Bornology.IsBounded Ω) (hR₀ : 0 ≤ R₀) (hR₁ : 0 ≤ R₁)
    {Φ : (closure (parabolicCylinder Ω T) →ᵇ ℝ) → (closure (parabolicCylinder Ω T) →ᵇ ℝ)}
    (hΦ_cont : ContinuousOn Φ (parabolicHolderBallBCF α Ω T R₀ R₁))
    (hΦ_maps : MapsTo Φ (parabolicHolderBallBCF α Ω T R₀ R₁)
      (parabolicHolderBallBCF α Ω T R₀ R₁)) :
    ∃ uStar ∈ parabolicHolderBallBCF α Ω T R₀ R₁, Φ uStar = uStar := by
  let B := parabolicHolderBallBCF α Ω T R₀ R₁
  let f : C(B, B) := ⟨hΦ_maps.restrict Φ B B, hΦ_cont.mapsToRestrict hΦ_maps⟩
  obtain ⟨uStar, hfix⟩ := TauCeti.schauderFixedPoint_compactConvex
    (isCompact_parabolicHolderBallBCF hα hT hΩ)
    (convex_parabolicHolderBallBCF α Ω T R₀ R₁)
    (nonempty_parabolicHolderBallBCF α Ω T hR₀ hR₁) f
  exact ⟨uStar.1, uStar.2, congrArg Subtype.val hfix⟩

/-- **Coupled Parabolic--Elliptic Schauder Fixed Point via Invariant Hölder Ball**: on a
`GaussGreenBundle` $D$ with bounded interior $\Omega$, $\delta > 0$, $T > 0$, and $R_0, R_1 \ge 0$,
any continuous self-map $\Phi$ of `parabolicHolderBallBCF δ D.interiorSet T R₀ R₁` lifting each
$w$ to a coupled classical parabolic--elliptic Neumann solution $(U(w), V(w))$ with
$U(w) \in C^{2+\delta, 1+\delta/2}(\overline{Q_T})$ admits a fixed point $u^*$ whose lift
$U(u^*)$ agrees with $u^*$ on $\overline{Q_T}$ and solves the self-consistent coupled
parabolic--elliptic Neumann system together with $V(u^*)$. -/
theorem exists_coupled_parabolic_elliptic_schauder_fixedPoint {δ T lam R₀ R₁ : ℝ}
    {D : GaussGreenBundle n} (hD : Bornology.IsBounded D.interiorSet)
    (hδ0 : 0 < δ) (hT : 0 < T) (hR₀ : 0 ≤ R₀) (hR₁ : 0 ≤ R₁)
    {Φ : (closure (parabolicCylinder D.interiorSet T) →ᵇ ℝ) →
      (closure (parabolicCylinder D.interiorSet T) →ᵇ ℝ)}
    (hΦ_cont : ContinuousOn Φ (parabolicHolderBallBCF δ D.interiorSet T R₀ R₁))
    (hΦ_maps : MapsTo Φ (parabolicHolderBallBCF δ D.interiorSet T R₀ R₁)
      (parabolicHolderBallBCF δ D.interiorSet T R₀ R₁))
    {U V gSource fSource c : (closure (parabolicCylinder D.interiorSet T) →ᵇ ℝ) →
      ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    {b : (closure (parabolicCylinder D.interiorSet T) →ᵇ ℝ) →
      ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU_restr : ∀ w ∈ parabolicHolderBallBCF δ D.interiorSet T R₀ R₁,
      ∀ z : closure (parabolicCylinder D.interiorSet T), U w z.1 = Φ w z)
    (hcoupled : ∀ w ∈ parabolicHolderBallBCF δ D.interiorSet T R₀ R₁,
      MemParabolicC21Holder δ D.interiorSet T (U w) ∧
        (∀ t ∈ Icc (0 : ℝ) T,
          IsClassicalScreenedNeumannSolution D lam (fun x ↦ gSource w (ofCoords x t))
            (fun x ↦ V w (ofCoords x t))) ∧
        IsClassicalParabolicNeumannSolution D T (b w) (c w) (fSource w) u₀ (U w)) :
    ∃ uStar ∈ parabolicHolderBallBCF δ D.interiorSet T R₀ R₁,
      Φ uStar = uStar ∧
        (∀ z : closure (parabolicCylinder D.interiorSet T), U uStar z.1 = uStar z) ∧
        MemParabolicC21Holder δ D.interiorSet T (U uStar) ∧
        (∀ t ∈ Icc (0 : ℝ) T,
          IsClassicalScreenedNeumannSolution D lam (fun x ↦ gSource uStar (ofCoords x t))
            (fun x ↦ V uStar (ofCoords x t))) ∧
        IsClassicalParabolicNeumannSolution D T (b uStar) (c uStar) (fSource uStar) u₀
          (U uStar) := by
  obtain ⟨uStar, hu_mem, hfp⟩ :=
    exists_parabolicHolderBallBCF_fixedPoint hδ0 hT hD hR₀ hR₁ hΦ_cont hΦ_maps
  obtain ⟨hc21, hell, hpar⟩ := hcoupled uStar hu_mem
  refine ⟨uStar, hu_mem, hfp, fun z ↦ ?_, hc21, hell, hpar⟩
  rw [hU_restr uStar hu_mem z, hfp]

end HolderCompactnessAndSchauderFixedPoint

end TauCeti.PDE

end
