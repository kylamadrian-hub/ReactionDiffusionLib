module

public import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSpaces

import PaperLib.Analysis.ParabolicEllipticSchauder.BoundaryNormal
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr

/-!
# Smooth Neumann Barriers, Boundary Hopf Sign Lemma, and Parabolic Weak Maximum Principle

This module establishes the weak maximum principle and uniform $C^0(\overline{Q_T})$ stability
estimate for classical solutions of linear second-order parabolic homogeneous Neumann problems on
bounded smooth $C^{2,\theta}$ domains (`TauCeti.PDE.IsSmoothNeumannDomain`):

1. **Global smooth outward-flux barrier** (`exists_smooth_neumann_barrier`): glues local chart
   signed-height functions `-C_i.height` against a smooth boundary partition of unity to obtain a
   compactly supported $C^2(\mathbb{R}^n)$ function $\psi$ satisfying
   $\langle \nabla \psi(x), \nu(x) \rangle \ge 1$ for every $x \in \partial\Omega$.
2. **Boundary spatial-maximum outward-normal sign lemma** (`nonneg_inner_outwardNormal_of_isMaxOn`):
   if $v \in C^1(\mathbb{R}^n)$ attains its maximum on $\overline{\Omega}$ at a boundary point
   $x_0 \in \partial\Omega$, moving along the inward ray $s \mapsto x_0 - s \nu(x_0)$ enters
   $\Omega$ for small $s > 0$ and forces $\langle \nabla v(x_0), \nu(x_0) \rangle \ge 0$.
3. **Parabolic homogeneous Neumann weak maximum principle**
   (`abs_le_of_isClassicalParabolicNeumannSolution`): applying exponential time-damping and a small
   multiple $-\varepsilon \psi(x)$ of the strict outward-flux barrier rules out lateral boundary
   maximizers and bounds $|u|$ on $\overline{Q_T}$ in terms of $\|u_0\|_{C^0(\overline{\Omega})}$
   and $\sup_{\Omega \times (0, T]} |f|$.

## Main declarations

* `TauCeti.PDE.exists_smooth_neumann_barrier`: existence of a compactly supported $C^2$ barrier
  with outward normal derivative $\ge 1$ on $\partial\Omega$.
* `TauCeti.PDE.nonneg_inner_outwardNormal_of_isMaxOn`: outward normal derivative nonnegativity at a
  boundary spatial maximum on $\overline{\Omega}$.
* `TauCeti.PDE.le_of_isClassicalParabolicNeumannSolution`: one-sided parabolic Neumann maximum
  principle.
* `TauCeti.PDE.abs_le_of_isClassicalParabolicNeumannSolution`: two-sided $C^0(\overline{Q_T})$
  stability estimate for `IsClassicalParabolicNeumannSolution`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology ContinuousLinearMap TauCeti ParabolicSpaceTime
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian

namespace TauCeti.PDE

/-! ### Section 1: Global Smooth Outward-Flux Barrier on $\partial\Omega$ -/

section SmoothBarrier

private abbrev Amb (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Tang (n : ℕ) := EuclideanSpace ℝ (Fin (n - 1))

/-- Smooth 1D bump used to regularize the boundary partition-of-unity denominator away from $0$. -/
private def barrierDenomBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def smoothRecipBarrier (s : ℝ) : ℝ :=
  (1 - barrierDenomBump s) * s / (s ^ 2 + barrierDenomBump s)

private lemma barrierDenom_pos (s : ℝ) : 0 < s ^ 2 + barrierDenomBump s := by
  by_cases hs : |s| ≤ 1 / 4
  · have hmem : s ∈ closedBall (0 : ℝ) barrierDenomBump.rIn := by
      simpa [barrierDenomBump, mem_closedBall, Real.dist_eq] using hs
    rw [barrierDenomBump.one_of_mem_closedBall hmem]
    nlinarith [sq_nonneg s]
  · push Not at hs
    have hsq : 0 < s ^ 2 := sq_pos_of_ne_zero (by intro h0; rw [h0, abs_zero] at hs; linarith)
    linarith [barrierDenomBump.nonneg' s]

private lemma smoothRecipBarrier_contDiff : ContDiff ℝ (⊤ : ℕ∞) smoothRecipBarrier := by
  have hb : ContDiff ℝ (⊤ : ℕ∞) (barrierDenomBump : ℝ → ℝ) := barrierDenomBump.contDiff
  have hnum : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ (1 - barrierDenomBump s) * s) :=
    (contDiff_const.sub hb).mul contDiff_id
  have hden : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ s ^ 2 + barrierDenomBump s) :=
    (contDiff_id.pow 2).add hb
  exact hnum.div hden fun s ↦ (barrierDenom_pos s).ne'

private lemma smoothRecipBarrier_eq_inv {s : ℝ} (hs : 1 ≤ s) : smoothRecipBarrier s = s⁻¹ := by
  have hb0 : barrierDenomBump s = 0 := barrierDenomBump.zero_of_le_dist (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (lt_of_lt_of_le zero_lt_one hs)]
    dsimp [barrierDenomBump]; linarith)
  simp only [smoothRecipBarrier, hb0, sub_zero, add_zero, one_mul]
  have hs0 : s ≠ 0 := by linarith
  field_simp [hs0]

private def tanCoordCLM (n : ℕ) : Amb n →L[ℝ] Tang n :=
  LinearMap.toContinuousLinearMap
    { toFun := @tangentialCoord n
      map_add' := tangentialCoord_add
      map_smul' := fun r x ↦ by ext i; simp }

private def vertCoordCLM (n : ℕ) : Amb n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := @verticalCoord n
      map_add' := verticalCoord_add
      map_smul' := fun r x ↦ by by_cases hn : 0 < n <;> simp [verticalCoord_def, hn] }

private lemma contDiff_chart_height {n : ℕ} {C : BoundaryGraphChart n}
    (hprof : ContDiff ℝ 2 C.profile) : ContDiff ℝ 2 C.height := by
  have hto : ContDiff ℝ 2 C.toCoord := by
    have heq : C.toCoord = fun x ↦ C.rotation.toContinuousLinearMap x - C.rotation C.center := by
      funext x; rw [BoundaryGraphChart.toCoord_apply, map_sub]; rfl
    rw [heq]
    exact C.rotation.toContinuousLinearMap.contDiff.sub contDiff_const
  have heq_h : C.height = fun x ↦ vertCoordCLM n (C.toCoord x) -
      C.profile (tanCoordCLM n (C.toCoord x)) := by
    funext x
    rw [BoundaryGraphChart.height_apply]
    rfl
  rw [heq_h]
  exact ((vertCoordCLM n).contDiff.comp hto).sub
    (hprof.comp ((tanCoordCLM n).contDiff.comp hto))

private lemma inner_gradient_eq_fderiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x v : E) :
    ⟪gradient f x, v⟫_ℝ = fderiv ℝ f x v := by
  rw [gradient, InnerProductSpace.toDual_symm_apply]

/-- Every smooth $C^{2,\theta}$ Neumann domain admits a compactly supported $C^2(\mathbb{R}^n)$
barrier function $\psi$ whose outward normal derivative satisfies
$\langle \nabla \psi(x), \nu(x) \rangle \ge 1$ at every boundary point $x \in \partial\Omega$. -/
theorem exists_smooth_neumann_barrier {n : ℕ} {θ : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) :
    ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 2 ψ ∧ HasCompactSupport ψ ∧
        ∀ x ∈ D.boundarySet, 1 ≤ ⟪gradient ψ x, D.outwardNormal x⟫_ℝ := by
  obtain ⟨r₀, M, hck⟩ := hD.hasCkHolderBoundary
  obtain ⟨hn, _, _, _, hr₀, hM, _, hcharts⟩ := hasCkHolderBoundary_iff.mp hck
  have hbd_cpt : IsCompact (frontier D.interiorSet) :=
    hD.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨S, hS_sub, hS_fin, hS_cov⟩ := hbd_cpt.elim_finite_subcover_image
    (c := fun z : Amb n ↦ ball z (r₀ / 4))
    (fun _ _ ↦ isOpen_ball)
    (fun x hx ↦ mem_biUnion hx (mem_ball_self (by positivity)))
  let Sfin : Finset (Amb n) := hS_fin.toFinset
  let k : ℕ := Sfin.card
  let e : {z : Amb n // z ∈ Sfin} ≃ Fin k := Sfin.equivFin
  have hmem_fr : ∀ i : Fin k, (e.symm i).1 ∈ frontier D.interiorSet := fun i ↦
    hS_sub (hS_fin.mem_toFinset.mp (e.symm i).2)
  have hchoose_chart : ∀ i : Fin k, ∃ C : BoundaryGraphChart n,
      C.center = (e.symm i).1 ∧ ContDiff ℝ 2 C.profile ∧
      C.MatchesCylinder r₀ M D.interiorSet := fun i ↦ by
    obtain ⟨C, hcent, _, hcd, _, _, hmatch⟩ := hcharts (e.symm i).1 (hmem_fr i)
    exact ⟨C, hcent, hcd, hmatch⟩
  choose C hC_cent hC_c2 hC_match using hchoose_chart
  obtain ⟨_, _, hcut⟩ := TauCeti.exists_forall_contDiff_cutoff_closedBall (E := Amb n)
  have hchoose_beta : ∀ i : Fin k, ∃ β : Amb n → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) β ∧ (∀ x, 0 ≤ β x ∧ β x ≤ 1) ∧
      (∀ x ∈ closedBall (C i).center (r₀ / 4), β x = 1) ∧
      tsupport β ⊆ closedBall (C i).center (3 * r₀ / 8) := fun i ↦ by
    obtain ⟨β, hβ_cd, hβ_rng, hβ_eq, hβ_supp, _, _⟩ :=
      hcut (C i).center (r := r₀ / 4) (R := 3 * r₀ / 8) (by linarith) (by linarith)
    refine ⟨β, hβ_cd, fun x ↦ hβ_rng (mem_range_self x), fun x hx ↦ hβ_eq hx, hβ_supp⟩
  choose β hβ_cd hβ_rng hβ_eq hβ_supp using hchoose_beta
  let χ : Fin k → Amb n → ℝ := fun i x ↦ smoothRecipBarrier (∑ j : Fin k, β j x) * β i x
  have hχ_cd : ∀ i : Fin k, ContDiff ℝ (⊤ : ℕ∞) (χ i) := fun i ↦
    (smoothRecipBarrier_contDiff.comp (ContDiff.sum fun j _ ↦ hβ_cd j)).mul (hβ_cd i)
  have hχ_nonneg : ∀ i : Fin k, ∀ x : Amb n, 0 ≤ χ i x := fun i x ↦ by
    have hsum_nn : 0 ≤ ∑ j : Fin k, β j x := Finset.sum_nonneg fun j _ ↦ (hβ_rng j x).1
    have hrec_nn : 0 ≤ smoothRecipBarrier (∑ j : Fin k, β j x) := by
      dsimp only [smoothRecipBarrier]
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr (barrierDenomBump.le_one)) hsum_nn)
        (barrierDenom_pos _).le
    exact mul_nonneg hrec_nn (hβ_rng i x).1
  have hχ_supp : ∀ i : Fin k, tsupport (χ i) ⊆ ball (C i).center (r₀ / 2) := fun i ↦ by
    have hsub1 : tsupport (χ i) ⊆ tsupport (β i) :=
      closure_minimal (fun x hx ↦ subset_closure fun h0 ↦ hx (by simp [χ, h0]))
        (isClosed_tsupport _)
    exact hsub1.trans ((hβ_supp i).trans (closedBall_subset_ball (by linarith)))
  have hχ_cs : ∀ i : Fin k, HasCompactSupport (χ i) := fun i ↦
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (C i).center (3 * r₀ / 8))
      (fun x hx ↦ (hβ_supp i) (subset_closure fun h0 ↦ hx (by simp [χ, h0])))
  have hχ_sum : ∀ x ∈ frontier D.interiorSet, ∑ i : Fin k, χ i x = 1 := by
    intro x hx
    obtain ⟨z, hzS, hxz⟩ := mem_iUnion₂.mp (hS_cov hx)
    let i₀ : Fin k := e ⟨z, hS_fin.mem_toFinset.mpr hzS⟩
    have hcent_eq : (C i₀).center = z := by rw [hC_cent i₀]; simp [i₀]
    have hβ_one : β i₀ x = 1 :=
      hβ_eq i₀ x (by rw [hcent_eq]; exact ball_subset_closedBall hxz)
    have hsum_ge : 1 ≤ ∑ j : Fin k, β j x := by
      rw [← hβ_one]
      exact Finset.single_le_sum (fun j _ ↦ (hβ_rng j x).1) (Finset.mem_univ i₀)
    have hsum_pos : (∑ j : Fin k, β j x) ≠ 0 := by linarith
    simp only [χ, ← Finset.mul_sum, smoothRecipBarrier_eq_inv hsum_ge, inv_mul_cancel₀ hsum_pos]
  let term : Fin k → Amb n → ℝ := fun i x ↦ χ i x * (-(C i).height x)
  let ψ : Amb n → ℝ := fun x ↦ ∑ i : Fin k, term i x
  have hterm_c2 : ∀ i : Fin k, ContDiff ℝ 2 (term i) := fun i ↦
    ((hχ_cd i).of_le (by norm_num)).mul (contDiff_chart_height (hC_c2 i)).neg
  have hψ_c2 : ContDiff ℝ 2 ψ := ContDiff.sum fun i _ ↦ hterm_c2 i
  have hψ_cs : HasCompactSupport ψ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (Finset.univ.isCompact_biUnion fun i _ ↦ isCompact_closedBall (C i).center (3 * r₀ / 8))
      fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    refine mem_biUnion (Finset.mem_univ i) ?_
    exact hβ_supp i (subset_closure fun h0 ↦ hi (by simp [term, χ, h0]))
  refine ⟨ψ, hψ_c2, hψ_cs, fun x hx ↦ ?_⟩
  have hx_fr : x ∈ frontier D.interiorSet := by rwa [← hD.boundarySet_eq]
  let ν := D.outwardNormal x
  have hterm_deriv : ∀ i : Fin k,
      fderiv ℝ (term i) x ν ≥ χ i x := fun i ↦ by
    by_cases hx_supp : x ∈ tsupport (χ i)
    · have hx_ball_half : x ∈ ball (C i).center (r₀ / 2) := hχ_supp i hx_supp
      have hx_ball : x ∈ ball (C i).center r₀ :=
        ball_subset_ball (by linarith) hx_ball_half
      have hheight_zero : (C i).height x = 0 := by
        have hm : x ∈ ball (C i).center r₀ ∩ frontier D.interiorSet := ⟨hx_ball, hx_fr⟩
        rw [(C i).inter_ball_frontier_eq (hC_match i) hr₀ hM.le, mem_ofPred_eq] at hm
        rw [BoundaryGraphChart.height_apply, hm.2, sub_self]
      have hd_χ : HasFDerivAt (χ i) (fderiv ℝ (χ i) x) x :=
        (((hχ_cd i).of_le (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
      have hd_h : HasFDerivAt (fun y ↦ -(C i).height y) (-fderiv ℝ (C i).height x) x :=
        (((contDiff_chart_height (hC_c2 i)).differentiable (by norm_num) x).hasFDerivAt).neg
      have hd_prod : HasFDerivAt (term i)
          (χ i x • (-fderiv ℝ (C i).height x) + (-(C i).height x) • fderiv ℝ (χ i) x) x :=
        hd_χ.fun_mul hd_h
      rw [hd_prod.fderiv]
      simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, hheight_zero, neg_zero,
        zero_mul, add_zero]
      have hν_eq : ν = (C i).unitOutwardNormal (tangentialCoord ((C i).toCoord x)) :=
        hD.outwardNormal_eq_unitOutwardNormal hr₀ hM.le (C i) (hC_c2 i)
          (hC_match i) ⟨hx_ball, hx⟩
      have hg_eq : fderiv ℝ (C i).height x ν =
          ⟪(C i).inwardNormal (tangentialCoord ((C i).toCoord x)), ν⟫_ℝ := by
        rw [← inner_gradient_eq_fderiv,
          (C i).gradient_height_eq hn ((hC_c2 i).of_le (by norm_num)) x]
      rw [hg_eq, hν_eq, (C i).inner_inwardNormal_unitOutwardNormal hn, neg_neg]
      have h1 := (C i).one_le_norm_inwardNormal hn (tangentialCoord ((C i).toCoord x))
      nlinarith [hχ_nonneg i x]
    · have hzero_ev : term i =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport (χ i)).isOpen_compl.mem_nhds hx_supp] with y hy
        simp [term, image_eq_zero_of_notMem_tsupport hy]
      have hχ0 : χ i x = 0 := image_eq_zero_of_notMem_tsupport hx_supp
      rw [hzero_ev.fderiv_eq, fderiv_zero, Pi.zero_apply, zero_apply, hχ0]
  have hsum_fd : fderiv ℝ ψ x ν = ∑ i : Fin k, fderiv ℝ (term i) x ν := by
    have hd_sum : HasFDerivAt ψ (∑ i : Fin k, fderiv ℝ (term i) x) x :=
      HasFDerivAt.fun_sum fun i _ ↦ ((hterm_c2 i).differentiable (by norm_num) x).hasFDerivAt
    rw [hd_sum.fderiv, FunLike.coe_sum, Finset.sum_apply]
  rw [inner_gradient_eq_fderiv, hsum_fd]
  calc 1 = ∑ i : Fin k, χ i x := (hχ_sum x hx_fr).symm
    _ ≤ ∑ i : Fin k, fderiv ℝ (term i) x ν := Finset.sum_le_sum fun i _ ↦ hterm_deriv i

end SmoothBarrier

/-! ### Section 2: Boundary Spatial-Maximum Outward-Normal Sign Lemma -/

section BoundaryHopfSign

/-- At any boundary point $x_0 \in \partial\Omega$ where a $C^1(\mathbb{R}^n)$ function $v$ attains
its maximum over $\overline{\Omega}$, the outward normal derivative is nonnegative:
$\langle \nabla v(x_0), \nu(x_0) \rangle \ge 0$. -/
theorem nonneg_inner_outwardNormal_of_isMaxOn {n : ℕ} {θ : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContDiff ℝ 1 v) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ D.boundarySet) (hmax : IsMaxOn v (closure D.interiorSet) x₀) :
    0 ≤ ⟪gradient v x₀, D.outwardNormal x₀⟫_ℝ := by
  obtain ⟨r₀, M, hck⟩ := hD.hasCkHolderBoundary
  obtain ⟨hn, _, _, _, hr₀, hM, _, hcharts⟩ := hasCkHolderBoundary_iff.mp hck
  have hx₀_fr : x₀ ∈ frontier D.interiorSet := by rwa [← hD.boundarySet_eq]
  obtain ⟨C, hcent, _, hprof_c2, _, _, hmatch⟩ := hcharts x₀ hx₀_fr
  let ν := D.outwardNormal x₀
  have hx₀_ball : x₀ ∈ ball C.center r₀ := by rw [hcent]; exact mem_ball_self hr₀
  have hν_eq : ν = C.unitOutwardNormal (tangentialCoord (C.toCoord x₀)) :=
    hD.outwardNormal_eq_unitOutwardNormal hr₀ hM.le C hprof_c2 hmatch ⟨hx₀_ball, hx₀⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ x₀ - s • ν
  have hγ0 : γ 0 = x₀ := by simp [γ]
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (-ν) s := fun s ↦ by
    simpa [γ] using (hasDerivAt_const s x₀).fun_sub ((hasDerivAt_id s).smul_const ν)
  have hh0 : C.height x₀ = 0 := by
    have hm : x₀ ∈ ball C.center r₀ ∩ frontier D.interiorSet := ⟨hx₀_ball, hx₀_fr⟩
    rw [C.inter_ball_frontier_eq hmatch hr₀ hM.le, mem_ofPred_eq] at hm
    rw [BoundaryGraphChart.height_apply, hm.2, sub_self]
  let hcurve : ℝ → ℝ := fun s ↦ C.height (γ s)
  have hh_deriv0 : HasDerivAt hcurve ‖C.inwardNormal (tangentialCoord (C.toCoord x₀))‖ 0 := by
    have hd_h : HasFDerivAt C.height (fderiv ℝ C.height x₀) (γ 0) := by
      rw [hγ0]
      exact ((contDiff_chart_height hprof_c2).differentiable (by norm_num) x₀).hasFDerivAt
    have hd_comp := hd_h.comp_hasDerivAt 0 (hγ_deriv 0)
    have hval : fderiv ℝ C.height x₀ (-ν) =
        ‖C.inwardNormal (tangentialCoord (C.toCoord x₀))‖ := by
      rw [ContinuousLinearMap.map_neg, ← inner_gradient_eq_fderiv,
        C.gradient_height_eq hn (hprof_c2.of_le (by norm_num)) x₀, hν_eq,
        C.inner_inwardNormal_unitOutwardNormal hn, neg_neg]
    exact hd_comp.congr_deriv hval
  have hpos_slope : 0 < ‖C.inwardNormal (tangentialCoord (C.toCoord x₀))‖ :=
    C.norm_inwardNormal_pos hn _
  have hhcurve0 : hcurve 0 = 0 := by dsimp only [hcurve]; rw [hγ0, hh0]
  -- Since `hcurve 0 = 0` and `hcurve' 0 > 0`, `hcurve s > 0` for small `s > 0`.
  have hev_pos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < hcurve s := by
    have hlim := hh_deriv0.hasDerivWithinAt (s := Ioi 0)
    rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds] at hlim
    have hmem : {s : ℝ | dist (slope hcurve 0 s)
        ‖C.inwardNormal (tangentialCoord (C.toCoord x₀))‖ <
        ‖C.inwardNormal (tangentialCoord (C.toCoord x₀))‖ / 2} ∈ 𝓝[>] (0 : ℝ) := by
      have hsub : Ioi (0 : ℝ) \ {0} = Ioi 0 := by ext s; simp
      have := hlim _ (half_pos hpos_slope)
      rwa [hsub] at this
    filter_upwards [hmem, self_mem_nhdsWithin] with s hs hs_pos
    rw [slope_def_field, hhcurve0, sub_zero, sub_zero, Real.dist_eq] at hs
    have h1 := (abs_lt.mp hs).1
    have hdiv_pos : 0 < hcurve s / s := by linarith
    exact (div_pos_iff_of_pos_right hs_pos).mp hdiv_pos
  have hev_ball : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∈ ball C.center r₀ := by
    have hcont : Continuous γ :=
      continuous_const.sub (continuous_id.smul continuous_const)
    have hopen : IsOpen (γ ⁻¹' ball C.center r₀) := isOpen_ball.preimage hcont
    exact nhdsWithin_le_nhds (hopen.mem_nhds (by simp [hγ0, hx₀_ball]))
  have hev_int : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∈ D.interiorSet := by
    filter_upwards [hev_pos, hev_ball] with s hs_h hs_b
    have hcyl : C.toCoord (γ s) ∈ boundaryCylinder n r₀ M :=
      C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM.le hs_b
    have hprof_lt : C.profile (tangentialCoord (C.toCoord (γ s))) <
        verticalCoord (C.toCoord (γ s)) := by
      dsimp only [hcurve] at hs_h
      rw [BoundaryGraphChart.height_apply] at hs_h
      linarith
    have hm : C.toCoord (γ s) ∈
        {y | y ∈ boundaryCylinder n r₀ M ∧ C.profile (tangentialCoord y) < verticalCoord y} :=
      ⟨hcyl, hprof_lt⟩
    rw [← (BoundaryGraphChart.matchesCylinder_iff.mp hmatch).1, mem_inter_iff,
      C.mem_image_toCoord, C.fromCoord_toCoord] at hm
    exact hm.1
  have hloc_max : IsLocalMaxOn (v ∘ γ) (Ici 0) 0 := by
    rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]
    rw [eventually_nhdsWithin_iff] at hev_int
    filter_upwards [hev_int] with s hs hs_ici
    rcases eq_or_lt_of_le (mem_Ici.mp hs_ici) with rfl | hs_pos
    · exact le_rfl
    · simp only [Function.comp_apply, hγ0]
      exact isMaxOn_iff.mp hmax (γ s) (subset_closure (hs hs_pos))
  have hd_vγ : HasDerivAt (v ∘ γ) (-⟪gradient v x₀, ν⟫_ℝ) 0 := by
    have hd_v : HasFDerivAt v (fderiv ℝ v x₀) (γ 0) := by
      rw [hγ0]; exact (hv.differentiable one_ne_zero x₀).hasFDerivAt
    have hd_c := hd_v.comp_hasDerivAt 0 (hγ_deriv 0)
    refine hd_c.congr_deriv ?_
    rw [ContinuousLinearMap.map_neg, inner_gradient_eq_fderiv]
  have hle0 := hloc_max.hasDerivWithinAt_Ici_nonpos hd_vγ.hasDerivWithinAt
  linarith

end BoundaryHopfSign

/-! ### Section 3: Parabolic Homogeneous Neumann Weak Maximum Principle -/

section ParabolicWeakMaximumPrinciple

private lemma gradient_sub_apply' {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y ↦ f y - g y) x = gradient f x - gradient g x := by
  ext i
  rw [PiLp.sub_apply, gradient_apply_eq_fderiv, gradient_apply_eq_fderiv,
    gradient_apply_eq_fderiv, (hf.hasFDerivAt.fun_sub hg.hasFDerivAt).fderiv, sub_apply]

private lemma gradient_const_mul' {n : ℕ} (κ : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) :
    gradient (fun y ↦ κ * f y) x = κ • gradient f x := by
  ext i
  rw [PiLp.smul_apply, smul_eq_mul, gradient_apply_eq_fderiv, gradient_apply_eq_fderiv,
    (hf.hasFDerivAt.const_mul κ).fderiv, smul_apply, smul_eq_mul]

/-- **One-sided parabolic homogeneous Neumann weak maximum principle**: if $u$ is a classical
parabolic Neumann solution on $D \times (0, T]$ with $|b| \le M_b$, $|c| \le M_c$
($M_b, M_c \ge 0$), $u_0 \le M_0$ on $\overline{\Omega}$ ($M_0 \ge 0$), and $f \le M_f$ on
$\Omega \times (0, T]$ ($M_f \ge 0$), then $u(p) \le e^{(M_c + 1) T} (M_0 + M_f)$ for all
$p \in \overline{Q_T}$. -/
theorem le_of_isClassicalParabolicNeumannSolution {n : ℕ} {θ T M_b M_c M₀ M_f : ℝ}
    {D : GaussGreenBundle n} (hD : IsSmoothNeumannDomain θ D)
    {b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    {c f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hsol : IsClassicalParabolicNeumannSolution D T b c f u₀ u)
    (hMb_nn : 0 ≤ M_b) (hMc_nn : 0 ≤ M_c) (hM₀_nn : 0 ≤ M₀) (hMf_nn : 0 ≤ M_f)
    (hb_bd : ∀ x ∈ D.interiorSet, ∀ t ∈ Ioc (0 : ℝ) T, ‖b (ofCoords x t)‖ ≤ M_b)
    (hc_bd : ∀ x ∈ D.interiorSet, ∀ t ∈ Ioc (0 : ℝ) T, |c (ofCoords x t)| ≤ M_c)
    (hu₀_le : ∀ x ∈ closure D.interiorSet, u₀ x ≤ M₀)
    (hf_le : ∀ x ∈ D.interiorSet, ∀ t ∈ Ioc (0 : ℝ) T, f (ofCoords x t) ≤ M_f) :
    ∀ p ∈ closure (parabolicCylinder D.interiorSet T),
      u p ≤ Real.exp ((M_c + 1) * T) * (M₀ + M_f) := by
  set Ω := D.interiorSet
  obtain ⟨hT, hu_cont, hu_c2, hu_tdiff, hu_pde, hu_bc, hu_ic⟩ :=
    isClassicalParabolicNeumannSolution_iff.mp hsol
  obtain ⟨ψ, hψ_c2, _, hψ_bc⟩ := exists_smooth_neumann_barrier hD
  have hK_cl : IsCompact (closure Ω) := hD.isBounded.isCompact_closure
  -- Bounds for `ψ`, `∇ψ`, and `Δψ` on compact `closure Ω`
  obtain ⟨B_ψ0, hB_ψ0⟩ := hK_cl.exists_bound_of_continuousOn hψ_c2.continuous.continuousOn
  obtain ⟨B_ψ1, hB_ψ1⟩ := hK_cl.exists_bound_of_continuousOn
    (contDiff_gradient (k := 1) hψ_c2).continuous.continuousOn
  have hlap_cont : Continuous (Δ ψ) := by
    have hfun : Δ ψ = fderivDivergence (gradient ψ) :=
      funext fun x ↦ (fderivDivergence_gradient_eq_laplacian hψ_c2 x).symm
    rw [hfun, fderivDivergence_def]
    refine continuous_finsetSum _ fun j _ ↦ ?_
    let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
    exact ((pj.contDiff.comp (contDiff_gradient (k := 1) hψ_c2)).continuous_fderiv
      one_ne_zero).clm_apply continuous_const
  obtain ⟨B_ψ2, hB_ψ2⟩ := hK_cl.exists_bound_of_continuousOn hlap_cont.continuousOn
  set A₀ : ℝ := max B_ψ0 0
  set A₁ : ℝ := max B_ψ1 0
  set A₂ : ℝ := max B_ψ2 0
  set lam : ℝ := M_c + 1
  have hlam_pos : 0 < lam := by dsimp [lam]; linarith
  set K_op : ℝ := A₂ + M_b * A₁ + (M_c + lam) * A₀
  set K_tot : ℝ := max A₀ K_op + 1
  have hK_tot_pos : 0 < K_tot := by
    have : 0 ≤ max A₀ K_op := le_trans (le_max_right B_ψ0 0) (le_max_left _ _)
    dsimp [K_tot]; linarith
  intro p hp
  obtain ⟨hp_sp, hp_tm⟩ := (mem_closure_parabolicCylinder_iff hT).mp hp
  suffices hdamped : Real.exp (-lam * p.time) * u p ≤ M₀ + M_f by
    have hexp_pos : 0 < Real.exp (lam * p.time) := Real.exp_pos _
    have hu_le : u p ≤ Real.exp (lam * p.time) * (M₀ + M_f) := by
      have hmul := mul_le_mul_of_nonneg_left hdamped hexp_pos.le
      have hexp_cancel : Real.exp (lam * p.time) * (Real.exp (-lam * p.time) * u p) = u p := by
        rw [← mul_assoc, ← Real.exp_add]
        simp
      rwa [hexp_cancel] at hmul
    have hexp_mono : Real.exp (lam * p.time) ≤ Real.exp ((M_c + 1) * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp_tm.2 hlam_pos.le)
    exact hu_le.trans (mul_le_mul_of_nonneg_right hexp_mono (add_nonneg hM₀_nn hMf_nn))
  -- Perturbed damped function `v_ε(q) = exp(-lam * q.time) * u q - ε * ψ(q.space)`
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  set ε : ℝ := δ / (2 * K_tot + 2 * A₀ + 1)
  have hden_pos : 0 < 2 * K_tot + 2 * A₀ + 1 := by
    have : 0 ≤ A₀ := le_max_right B_ψ0 0
    linarith
  have hε_pos : 0 < ε := div_pos hδ hden_pos
  let v : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun q ↦ Real.exp (-lam * q.time) * u q - ε * ψ q.space
  have hK_cyl : IsCompact (closure (parabolicCylinder Ω T)) := by
    rw [closure_parabolicCylinder_eq Ω hT]
    have heq : coordsHomeomorph ⁻¹' (closure Ω ×ˢ Icc 0 T) =
        coordsHomeomorph.symm '' (closure Ω ×ˢ Icc 0 T) := by
      ext q
      simp only [mem_preimage, mem_image]
      refine ⟨fun hq ↦ ⟨coordsHomeomorph q, hq, coordsHomeomorph.symm_apply_apply q⟩, ?_⟩
      rintro ⟨z, hz, rfl⟩
      rwa [coordsHomeomorph.apply_symm_apply]
    rw [heq]
    exact (hK_cl.prod isCompact_Icc).image coordsHomeomorph.symm.continuous
  have hv_cont : ContinuousOn v (closure (parabolicCylinder Ω T)) := by
    have hexp_cont : Continuous (fun q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) ↦
        Real.exp (-lam * q.time)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_time)
    have hψ_sp_cont : Continuous (fun q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) ↦
        ε * ψ q.space) :=
      continuous_const.mul (hψ_c2.continuous.comp continuous_space)
    exact (hexp_cont.continuousOn.mul hu_cont).sub hψ_sp_cont.continuousOn
  obtain ⟨q₀, hq₀_mem, hq₀_max⟩ := hK_cyl.exists_isMaxOn ⟨p, hp⟩ hv_cont
  obtain ⟨hq₀_sp, hq₀_tm⟩ := (mem_closure_parabolicCylinder_iff hT).mp hq₀_mem
  set x₀ := q₀.space
  set t₀ := q₀.time
  have hq₀_eq : ofCoords x₀ t₀ = q₀ := ofCoords_space_time q₀
  have hv_le_max : v p ≤ v q₀ := isMaxOn_iff.mp hq₀_max p hp
  have hv_q₀_bound : v q₀ ≤ M₀ + M_f + ε * K_tot := by
    rcases eq_or_lt_of_le hq₀_tm.1 with ht0 | ht_pos
    · -- Case 1: Initial slice `t₀ = 0`
      have hq₀_0 : q₀ = ofCoords x₀ 0 := by rw [← hq₀_eq, ← ht0]
      have hu0_val : u q₀ = u₀ x₀ := by rw [hq₀_0]; exact hu_ic x₀ hq₀_sp
      have hψ_abs : |ψ x₀| ≤ A₀ := by
        have h1 := hB_ψ0 x₀ hq₀_sp
        rw [Real.norm_eq_abs] at h1
        exact h1.trans (le_max_left B_ψ0 0)
      have hψ_neg : -ψ x₀ ≤ K_tot := by
        have h1 : -ψ x₀ ≤ A₀ := (neg_le_abs _).trans hψ_abs
        have h2 : A₀ ≤ max A₀ K_op := le_max_left _ _
        dsimp [K_tot]; linarith
      dsimp only [v]
      rw [show q₀.time = 0 from ht0.symm, mul_zero, Real.exp_zero, one_mul, hu0_val]
      have hu₀_x₀ := hu₀_le x₀ hq₀_sp
      nlinarith
    · -- `t₀ ∈ Ioc 0 T`
      have ht₀_ioc : t₀ ∈ Ioc (0 : ℝ) T := ⟨ht_pos, hq₀_tm.2⟩
      by_cases hx₀_bd : x₀ ∈ D.boundarySet
      · -- Case 2: Lateral boundary `x₀ ∈ ∂Ω`, impossible by outward-flux barrier!
        exfalso
        let v_slice : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ v (ofCoords y t₀)
        have hv_slice_eq : v_slice =
            fun y ↦ Real.exp (-lam * t₀) * u (ofCoords y t₀) - ε * ψ y := by
          funext y; simp [v_slice, v]
        have hv_slice_c2 : ContDiff ℝ 2 v_slice := by
          rw [hv_slice_eq]
          exact (contDiff_const.mul (hu_c2 t₀ ht₀_ioc)).sub (contDiff_const.mul hψ_c2)
        have hv_slice_max : IsMaxOn v_slice (closure Ω) x₀ := by
          rw [isMaxOn_iff]
          intro y hy
          have hy_mem : ofCoords y t₀ ∈ closure (parabolicCylinder Ω T) := by
            rw [mem_closure_parabolicCylinder_iff hT, space_ofCoords, time_ofCoords]
            exact ⟨hy, hq₀_tm⟩
          dsimp only [v_slice]
          rw [hq₀_eq]
          exact isMaxOn_iff.mp hq₀_max (ofCoords y t₀) hy_mem
        have hsign := nonneg_inner_outwardNormal_of_isMaxOn hD
          (hv_slice_c2.of_le (by norm_num)) hx₀_bd hv_slice_max
        have hd_u : DifferentiableAt ℝ (fun y ↦ u (ofCoords y t₀)) x₀ :=
          (hu_c2 t₀ ht₀_ioc).differentiable (by norm_num) x₀
        have hd_ψ : DifferentiableAt ℝ ψ x₀ := hψ_c2.differentiable (by norm_num) x₀
        have hgrad_v : gradient v_slice x₀ =
            Real.exp (-lam * t₀) • gradient (fun y ↦ u (ofCoords y t₀)) x₀ -
              ε • gradient ψ x₀ := by
          rw [hv_slice_eq, gradient_sub_apply' (hd_u.const_mul _) (hd_ψ.const_mul _),
            gradient_const_mul' _ hd_u, gradient_const_mul' _ hd_ψ]
        rw [hgrad_v, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
          hu_bc x₀ hx₀_bd t₀ ht₀_ioc, mul_zero, zero_sub] at hsign
        have hψ_ge1 := hψ_bc x₀ hx₀_bd
        nlinarith
      · -- Case 3: Interior point `x₀ ∈ Ω`, `t₀ ∈ (0, T]`
        have hx₀_int : x₀ ∈ Ω := by
          have hfr : x₀ ∉ frontier Ω := by rwa [← hD.boundarySet_eq]
          by_contra hx₀_not_Ω
          exact hfr ⟨hq₀_sp, by rwa [hD.isOpen.interior_eq]⟩
        rcases le_or_gt (v q₀) 0 with hv_nonpos | hv_pos
        · exact hv_nonpos.trans (by positivity)
        · -- Spatial local maximum at `x₀ ∈ Ω`
          set E₀ := Real.exp (-lam * t₀)
          have hE₀_pos : 0 < E₀ := Real.exp_pos _
          have hE₀_le1 : E₀ ≤ 1 :=
            Real.exp_le_one_iff.mpr (by dsimp [lam]; nlinarith [ht_pos.le, hMc_nn])
          let v_slice : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ v (ofCoords y t₀)
          have hv_slice_eq : v_slice = fun y ↦ E₀ * u (ofCoords y t₀) - ε * ψ y := by
            funext y; simp [v_slice, v, E₀]
          have hv_slice_c2 : ContDiff ℝ 2 v_slice := by
            rw [hv_slice_eq]
            exact (contDiff_const.mul (hu_c2 t₀ ht₀_ioc)).sub (contDiff_const.mul hψ_c2)
          have hloc_sp : IsLocalMax v_slice x₀ := by
            filter_upwards [hD.isOpen.mem_nhds hx₀_int] with y hy
            have hy_mem : ofCoords y t₀ ∈ closure (parabolicCylinder Ω T) := by
              rw [mem_closure_parabolicCylinder_iff hT, space_ofCoords, time_ofCoords]
              exact ⟨subset_closure hy, hq₀_tm⟩
            dsimp only [v_slice]
            rw [hq₀_eq]
            exact isMaxOn_iff.mp hq₀_max (ofCoords y t₀) hy_mem
          have hgrad_v0 : gradient v_slice x₀ = 0 := by
            ext i
            rw [PiLp.zero_apply, gradient_apply_eq_fderiv, hloc_sp.fderiv_eq_zero, zero_apply]
          have hlap_v_nonpos : Δ v_slice x₀ ≤ 0 :=
            TauCeti.laplacian_nonpos_of_isLocalMax hv_slice_c2.contDiffAt hloc_sp
          -- Express `∇_x u` and `Δ_x u` in terms of `v_slice` and `ψ`
          have hd_u : DifferentiableAt ℝ (fun y ↦ u (ofCoords y t₀)) x₀ :=
            (hu_c2 t₀ ht₀_ioc).differentiable (by norm_num) x₀
          have hd_ψ : DifferentiableAt ℝ ψ x₀ := hψ_c2.differentiable (by norm_num) x₀
          have hgrad_rel : E₀ • gradient (fun y ↦ u (ofCoords y t₀)) x₀ = ε • gradient ψ x₀ := by
            have hg := hgrad_v0
            rw [hv_slice_eq, gradient_sub_apply' (hd_u.const_mul _) (hd_ψ.const_mul _),
              gradient_const_mul' _ hd_u, gradient_const_mul' _ hd_ψ, sub_eq_zero] at hg
            exact hg
          have hlap_rel : E₀ * Δ (fun y ↦ u (ofCoords y t₀)) x₀ ≤ ε * Δ ψ x₀ := by
            have hv_eq2 : v_slice = E₀ • (fun y ↦ u (ofCoords y t₀)) + (-ε) • ψ := by
              rw [hv_slice_eq]; ext y; simp [Pi.add_apply, Pi.smul_apply]; ring
            have hlap_add : Δ v_slice x₀ =
                Δ (E₀ • fun y ↦ u (ofCoords y t₀)) x₀ + Δ ((-ε) • ψ) x₀ := by
              rw [hv_eq2]
              exact ((hu_c2 t₀ ht₀_ioc).const_smul E₀).contDiffAt.laplacian_add
                (hψ_c2.const_smul (-ε)).contDiffAt
            rw [hlap_add, InnerProductSpace.laplacian_smul E₀ (hu_c2 t₀ ht₀_ioc).contDiffAt,
              InnerProductSpace.laplacian_smul (-ε) hψ_c2.contDiffAt,
              smul_eq_mul, smul_eq_mul, neg_mul] at hlap_v_nonpos
            linarith
          -- Time derivative `∂_t (s ↦ v(x₀, s)) ≥ 0` at `t₀` from the left on `Iic t₀`
          let vt : ℝ → ℝ := fun s ↦ v (ofCoords x₀ s)
          have hvt_max : IsLocalMaxOn vt (Iic t₀) t₀ := by
            filter_upwards [Icc_mem_nhdsLE ht_pos] with s hs
            have hs_mem : ofCoords x₀ s ∈ closure (parabolicCylinder Ω T) := by
              rw [mem_closure_parabolicCylinder_iff hT, space_ofCoords, time_ofCoords]
              exact ⟨hq₀_sp, ⟨hs.1, hs.2.trans hq₀_tm.2⟩⟩
            dsimp only [vt]
            rw [hq₀_eq]
            exact isMaxOn_iff.mp hq₀_max (ofCoords x₀ s) hs_mem
          have hd_vt : HasDerivAt vt
              (-lam * (E₀ * u (ofCoords x₀ t₀)) + E₀ * parabolicTimeDeriv u (ofCoords x₀ t₀))
              t₀ := by
            have hd_exp : HasDerivAt (fun s ↦ Real.exp (-lam * s)) (-lam * E₀) t₀ := by
              have h1 := (((hasDerivAt_id t₀).const_mul (-lam)).exp)
              exact h1.congr_deriv (by dsimp [E₀]; ring)
            have hd_ut : HasDerivAt (fun s ↦ u (ofCoords x₀ s))
                (parabolicTimeDeriv u (ofCoords x₀ t₀)) t₀ := by
              rw [parabolicTimeDeriv_apply, space_ofCoords, time_ofCoords]
              exact (hu_tdiff x₀ hx₀_int t₀ ht₀_ioc).hasDerivAt
            have hvt_eq : vt = fun s ↦ Real.exp (-lam * s) * u (ofCoords x₀ s) - ε * ψ x₀ := by
              funext s; simp [vt, v]
            rw [hvt_eq]
            exact ((hd_exp.mul hd_ut).sub_const (ε * ψ x₀)).congr_deriv
              (by dsimp [E₀]; ring)
          have hdt_nonneg : 0 ≤ -lam * (E₀ * u (ofCoords x₀ t₀)) +
              E₀ * parabolicTimeDeriv u (ofCoords x₀ t₀) :=
            hvt_max.hasDerivWithinAt_Iic_nonneg hd_vt.hasDerivWithinAt
          -- Combine with PDE at `(x₀, t₀)`
          have hpde0 := hu_pde x₀ hx₀_int t₀ ht₀_ioc
          rw [parabolicNeumannOp_apply, parabolicSpatialGrad_apply, space_ofCoords,
            time_ofCoords] at hpde0
          have hmul_pde : E₀ * parabolicTimeDeriv u (ofCoords x₀ t₀) =
              E₀ * Δ (fun y ↦ u (ofCoords y t₀)) x₀ -
                ⟪b (ofCoords x₀ t₀), E₀ • gradient (fun y ↦ u (ofCoords y t₀)) x₀⟫_ℝ -
                c (ofCoords x₀ t₀) * (E₀ * u (ofCoords x₀ t₀)) +
                E₀ * f (ofCoords x₀ t₀) := by
            rw [real_inner_smul_right]; linarith [congrArg (E₀ * ·) hpde0]
          have hv_at_q₀ : E₀ * u (ofCoords x₀ t₀) = v q₀ + ε * ψ x₀ := by
            rw [hq₀_eq]; dsimp only [v, E₀, t₀, x₀]; ring
          have hineq1 : (lam + c (ofCoords x₀ t₀)) * v q₀ ≤
              E₀ * f (ofCoords x₀ t₀) + ε * (Δ ψ x₀ - ⟪b (ofCoords x₀ t₀), gradient ψ x₀⟫_ℝ -
                (lam + c (ofCoords x₀ t₀)) * ψ x₀) := by
            rw [hmul_pde, hgrad_rel, hv_at_q₀, real_inner_smul_right] at hdt_nonneg
            linarith [hlap_rel]
          have hcoef_ge1 : 1 ≤ lam + c (ofCoords x₀ t₀) := by
            have hc0 := (neg_le_abs _).trans (hc_bd x₀ hx₀_int t₀ ht₀_ioc)
            dsimp [lam]; linarith
          have hψ0_bd : |ψ x₀| ≤ A₀ := by
            have h1 := hB_ψ0 x₀ hq₀_sp
            rw [Real.norm_eq_abs] at h1
            exact h1.trans (le_max_left B_ψ0 0)
          have hψ1_bd : ‖gradient ψ x₀‖ ≤ A₁ :=
            (hB_ψ1 x₀ hq₀_sp).trans (le_max_left B_ψ1 0)
          have hψ2_bd : |Δ ψ x₀| ≤ A₂ := by
            have h1 := hB_ψ2 x₀ hq₀_sp
            rw [Real.norm_eq_abs] at h1
            exact h1.trans (le_max_left B_ψ2 0)
          have herr_bd : Δ ψ x₀ - ⟪b (ofCoords x₀ t₀), gradient ψ x₀⟫_ℝ -
              (lam + c (ofCoords x₀ t₀)) * ψ x₀ ≤ K_op := by
            have h1 : Δ ψ x₀ ≤ A₂ := (le_abs_self _).trans hψ2_bd
            have h2 : -⟪b (ofCoords x₀ t₀), gradient ψ x₀⟫_ℝ ≤ M_b * A₁ := by
              have hcs := (neg_le_abs _).trans
                (abs_real_inner_le_norm (b (ofCoords x₀ t₀)) (gradient ψ x₀))
              exact hcs.trans (mul_le_mul (hb_bd x₀ hx₀_int t₀ ht₀_ioc) hψ1_bd
                (norm_nonneg _) hMb_nn)
            have h3 : -(lam + c (ofCoords x₀ t₀)) * ψ x₀ ≤ (M_c + lam) * A₀ := by
              have hc_le : |lam + c (ofCoords x₀ t₀)| ≤ M_c + lam := by
                have hc_abs := hc_bd x₀ hx₀_int t₀ ht₀_ioc
                rw [abs_of_pos (lt_of_lt_of_le zero_lt_one hcoef_ge1)]
                linarith [(le_abs_self (c (ofCoords x₀ t₀))).trans hc_abs]
              have hmul_abs : |-(lam + c (ofCoords x₀ t₀)) * ψ x₀| ≤ (M_c + lam) * A₀ := by
                rw [abs_mul, abs_neg]
                exact mul_le_mul hc_le hψ0_bd (abs_nonneg _) (by positivity)
              exact (le_abs_self _).trans hmul_abs
            dsimp [K_op]; linarith
          have hf_bd : E₀ * f (ofCoords x₀ t₀) ≤ M_f := by
            calc E₀ * f (ofCoords x₀ t₀)
                ≤ E₀ * M_f := mul_le_mul_of_nonneg_left (hf_le x₀ hx₀_int t₀ ht₀_ioc) hE₀_pos.le
              _ ≤ 1 * M_f := mul_le_mul_of_nonneg_right hE₀_le1 hMf_nn
              _ = M_f := one_mul _
          have hv_le1 : v q₀ ≤ (lam + c (ofCoords x₀ t₀)) * v q₀ :=
            le_mul_of_one_le_left hv_pos.le hcoef_ge1
          have hKop_le : K_op ≤ K_tot := (le_max_right A₀ K_op).trans (by dsimp [K_tot]; linarith)
          linarith [mul_le_mul_of_nonneg_left herr_bd hε_pos.le,
            mul_le_mul_of_nonneg_left hKop_le hε_pos.le]
  -- Recover bound at `p` from `v p ≤ v q₀`
  have hψ_p : |ψ p.space| ≤ A₀ := by
    have h1 := hB_ψ0 p.space hp_sp
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left B_ψ0 0)
  have hp_step : Real.exp (-lam * p.time) * u p ≤ M₀ + M_f + ε * (K_tot + A₀) := by
    have h1 : Real.exp (-lam * p.time) * u p = v p + ε * ψ p.space := by dsimp [v]; ring
    have h2 : ψ p.space ≤ A₀ := (le_abs_self _).trans hψ_p
    nlinarith
  have hε_small : ε * (K_tot + A₀) < δ := by
    have hnum_lt : ε * (K_tot + A₀) < ε * (2 * K_tot + 2 * A₀ + 1) :=
      mul_lt_mul_of_pos_left (by linarith [le_max_right B_ψ0 0]) hε_pos
    have hcancel : ε * (2 * K_tot + 2 * A₀ + 1) = δ := div_mul_cancel₀ δ hden_pos.ne'
    linarith
  linarith

/-- **Two-sided $C^0(\overline{Q_T})$ weak maximum principle for parabolic homogeneous Neumann
solutions**: if $u$ solves $\mathcal{P}_{b,c} u = f$ in $\Omega \times (0, T]$ with homogeneous
Neumann boundary condition and initial trace $u_0$, where $\|b\| \le M_b$, $|c| \le M_c$,
$|u_0| \le M_0$ on $\overline{\Omega}$, and $|f| \le M_f$ on $\Omega \times (0, T]$
($M_b, M_c, M_0, M_f \ge 0$), then
$|u(p)| \le e^{(M_c + 1) T} (M_0 + M_f)$ for every $p \in \overline{Q_T}$. -/
theorem abs_le_of_isClassicalParabolicNeumannSolution {n : ℕ} {θ T M_b M_c M₀ M_f : ℝ}
    {D : GaussGreenBundle n} (hD : IsSmoothNeumannDomain θ D)
    {b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    {c f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hsol : IsClassicalParabolicNeumannSolution D T b c f u₀ u)
    (hMb_nn : 0 ≤ M_b) (hMc_nn : 0 ≤ M_c) (hM₀_nn : 0 ≤ M₀) (hMf_nn : 0 ≤ M_f)
    (hb_bd : ∀ x ∈ D.interiorSet, ∀ t ∈ Ioc (0 : ℝ) T, ‖b (ofCoords x t)‖ ≤ M_b)
    (hc_bd : ∀ x ∈ D.interiorSet, ∀ t ∈ Ioc (0 : ℝ) T, |c (ofCoords x t)| ≤ M_c)
    (hu₀_bd : ∀ x ∈ closure D.interiorSet, |u₀ x| ≤ M₀)
    (hf_bd : ∀ x ∈ D.interiorSet, ∀ t ∈ Ioc (0 : ℝ) T, |f (ofCoords x t)| ≤ M_f) :
    ∀ p ∈ closure (parabolicCylinder D.interiorSet T),
      |u p| ≤ Real.exp ((M_c + 1) * T) * (M₀ + M_f) := by
  intro p hp
  have hupper := le_of_isClassicalParabolicNeumannSolution hD hsol hMb_nn hMc_nn hM₀_nn hMf_nn
    hb_bd hc_bd (fun x hx ↦ (le_abs_self _).trans (hu₀_bd x hx))
    (fun x hx t ht ↦ (le_abs_self _).trans (hf_bd x hx t ht)) p hp
  have hneg_sol := hsol.smul (-1)
  have hlower_neg := le_of_isClassicalParabolicNeumannSolution hD hneg_sol hMb_nn hMc_nn
    hM₀_nn hMf_nn hb_bd hc_bd
    (fun x hx ↦ by simp only [neg_one_mul]; exact (neg_le_abs _).trans (hu₀_bd x hx))
    (fun x hx t ht ↦ by simp only [neg_one_mul]; exact (neg_le_abs _).trans (hf_bd x hx t ht))
    p hp
  simp only [neg_one_mul] at hlower_neg
  exact abs_le.mpr ⟨by linarith, hupper⟩

end ParabolicWeakMaximumPrinciple

end TauCeti.PDE

end
