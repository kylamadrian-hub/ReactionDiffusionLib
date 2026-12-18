module

public import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSpaces

import PaperLib.Analysis.ParabolicEllipticSchauder.BoundaryNormal
import PaperLib.Analysis.ParabolicEllipticSchauder.HolderCalc
import PaperLib.Analysis.ParabolicEllipticSchauder.HolderHierarchy
import PaperLib.Analysis.ParabolicEllipticSchauder.HolderMollifier
import PaperLib.Analysis.ParabolicEllipticSchauder.NormalLift
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.LinearMap
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Neumann-Compatible $C^{2,\delta}$ Approximation of Nonnegative $C^\theta$ Data

This module proves `TauCeti.PDE.neumann_compatible_holder_approximation_proof`, which discharges
the canonical megatheorem `TauCeti.PDE.neumann_compatible_holder_approximation` on every smooth
$C^{2,\theta}$ Neumann domain `D` in $\mathbb{R}^n$ ($n \ge 2$, $0 < \delta < \theta < 1$).

## Proof outline

1. **Smooth boundary partition of unity** (`exists_boundary_partition`): cover the compact frontier
   $\partial\Omega$ by finitely many $C^{2,\theta}$ boundary graph charts `C i` and construct smooth
   compactly supported cutoffs `χ i` supported in `ball (C i).center (r₀ / 2)` summing to $1$ on
   $\partial\Omega$.
2. **Chart geometry and normal-correction algebra** (`chart_geometry_bounds`,
   `local_correction_bounds`): extend $u_0$ globally via `mcshaneHolderExt`, mollify at scale
   $h \in (0, 1]$ via `spatialMollify` to $w_h$, and subtract localized normal-lift corrections
   $\chi_i(x)\,\chi_1(h^{-1} t_i(x))\,\Phi(g_{h,i})(y'_i(x), t_i(x))$ built from `normalLift`.
3. **Affine rescaling** (`neumann_compatible_holder_approximation_proof`): combine the uniform
   $O(h^\theta)$ error bound, the scale-invariant $C^\theta$ interpolation bound, and the exact
   boundary Neumann cancellation into a sequence $u_{0m} \in C^{2,\delta}(\overline{\Omega})$
   satisfying $0 \le u_{0m} \le \|u_0\|_{C^0(\overline{\Omega})}$ and
   $\|u_{0m}\|_{C^\delta(\overline{\Omega})} \le C_{\mathrm{app}}\|u_0\|_{C^\theta}$.

## Main declarations

* `TauCeti.PDE.neumann_compatible_holder_approximation_proof`: pure-proof in Lean with standard
  axioms of the Neumann-
  compatible $C^{2,\delta}$ approximation theorem.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology ContinuousLinearMap
open scoped ContDiff ENNReal Gradient InnerProductSpace

namespace TauCeti.PDE

section LocalHelpers

private abbrev Amb (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Tang (n : ℕ) := EuclideanSpace ℝ (Fin (n - 1))

/-- Continuous linear map version of `tangentialCoord`. -/
private def tanCoordCLM (n : ℕ) : Amb n →L[ℝ] Tang n :=
  LinearMap.toContinuousLinearMap
    { toFun := @tangentialCoord n
      map_add' := tangentialCoord_add
      map_smul' := fun r x ↦ by ext i; simp }

/-- Continuous linear map version of `verticalCoord`. -/
private def vertCoordCLM (n : ℕ) : Amb n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := @verticalCoord n
      map_add' := verticalCoord_add
      map_smul' := fun r x ↦ by by_cases hn : 0 < n <;> simp [verticalCoord_def, hn] }

/-- Continuous linear map version of `euclideanSplitJoin`. -/
private def splitJoinCLM (n : ℕ) : (Tang n × ℝ) →L[ℝ] Amb n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ @euclideanSplitJoin n p.1 p.2
      map_add' := fun p q ↦ by
        ext i
        by_cases h : i.val < n - 1
        · simp [euclideanSplitJoin_apply, h]
        · simp [euclideanSplitJoin_apply, h]
      map_smul' := fun r p ↦ by
        ext i
        by_cases h : i.val < n - 1
        · simp [euclideanSplitJoin_apply, h]
        · simp [euclideanSplitJoin_apply, h] }

/-- Every continuous compactly supported map into a normed space is globally bounded. -/
private lemma exists_global_bound_of_compactSupport {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {f : E → F} (hcont : Continuous f) (hcs : HasCompactSupport f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : E, ‖f x‖ ≤ B := by
  obtain ⟨B₀, hB₀⟩ := hcs.isCompact.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max B₀ 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hB₀ x hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_right _ _

/-- Scale-power bound $h^{\theta - 1} \le h^{\theta - 2}$ for $0 < h \le 1$. -/
private lemma rpow_sub_one_le_sub_two {θ h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) :
    h ^ (θ - 1) ≤ h ^ (θ - 2) := by
  have h1 : h ^ (θ - 1) = h * h ^ (θ - 2) := by
    conv_lhs => rw [show θ - 1 = 1 + (θ - 2) by ring]
    rw [Real.rpow_add hh0, Real.rpow_one]
  rw [h1]
  simpa [one_mul] using
    mul_le_mul_of_nonneg_right hh1 (Real.rpow_nonneg hh0.le (θ - 2))

/-- Scale-power bound $h^\theta \le h^{\theta - 1}$ for $0 < h \le 1$. -/
private lemma rpow_le_rpow_sub_one {θ h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) :
    h ^ θ ≤ h ^ (θ - 1) := by
  have h1 : h ^ θ = h * h ^ (θ - 1) := by
    conv_lhs => rw [show θ = 1 + (θ - 1) by ring]
    rw [Real.rpow_add hh0, Real.rpow_one]
  rw [h1]
  simpa [one_mul] using
    mul_le_mul_of_nonneg_right hh1 (Real.rpow_nonneg hh0.le (θ - 1))

/-- Product identity $h \cdot h^{\theta - 1} = h^\theta$ for $h > 0$. -/
private lemma mul_rpow_sub_one {θ h : ℝ} (hh0 : 0 < h) : h * h ^ (θ - 1) = h ^ θ := by
  conv_rhs => rw [show θ = 1 + (θ - 1) by ring]
  rw [Real.rpow_add hh0, Real.rpow_one]

/-- Product identity $h \cdot h^{\theta - 2} = h^{\theta - 1}$ for $h > 0$. -/
private lemma mul_rpow_sub_two {θ h : ℝ} (hh0 : 0 < h) :
    h * h ^ (θ - 2) = h ^ (θ - 1) := by
  conv_rhs => rw [show θ - 1 = 1 + (θ - 2) by ring]
  rw [Real.rpow_add hh0, Real.rpow_one]

/-- Product identity $h^{-1} \cdot h^\theta = h^{\theta - 1}$ for $h > 0$. -/
private lemma inv_mul_rpow {θ h : ℝ} (hh0 : 0 < h) : h⁻¹ * h ^ θ = h ^ (θ - 1) := by
  rw [Real.rpow_sub hh0, Real.rpow_one, div_eq_inv_mul]

/-- Smooth 1D bump function supported in $[-1, 1]$ and equal to $1$ on $[-1/2, 1/2]$. -/
private def oneDBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Smooth 1D bump used to regularize the partition-of-unity denominator away from $0$. -/
private def denomBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Smooth reciprocal surrogate $\gamma(s) = (1 - b(s)) s / (s^2 + b(s))$, equal to $s^{-1}$ for
all $s \ge 1$. -/
private def smoothRecip (s : ℝ) : ℝ :=
  (1 - denomBump s) * s / (s ^ 2 + denomBump s)

private lemma denom_pos (s : ℝ) : 0 < s ^ 2 + denomBump s := by
  by_cases hs : |s| ≤ 1 / 4
  · have hmem : s ∈ closedBall (0 : ℝ) denomBump.rIn := by
      simpa [denomBump, mem_closedBall, Real.dist_eq] using hs
    rw [denomBump.one_of_mem_closedBall hmem]
    nlinarith [sq_nonneg s]
  · push Not at hs
    have hsq : 0 < s ^ 2 := sq_pos_of_ne_zero (by intro h0; rw [h0, abs_zero] at hs; linarith)
    linarith [denomBump.nonneg' s]

private lemma smoothRecip_contDiff : ContDiff ℝ (⊤ : ℕ∞) smoothRecip := by
  have hb : ContDiff ℝ (⊤ : ℕ∞) (denomBump : ℝ → ℝ) := denomBump.contDiff
  have hnum : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ (1 - denomBump s) * s) :=
    (contDiff_const.sub hb).mul contDiff_id
  have hden : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ s ^ 2 + denomBump s) :=
    (contDiff_id.pow 2).add hb
  exact hnum.div hden fun s ↦ (denom_pos s).ne'

private lemma smoothRecip_eq_inv {s : ℝ} (hs : 1 ≤ s) : smoothRecip s = s⁻¹ := by
  have hb0 : denomBump s = 0 := denomBump.zero_of_le_dist (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (lt_of_lt_of_le zero_lt_one hs)]
    dsimp [denomBump]; linarith)
  simp only [smoothRecip, hb0, sub_zero, add_zero, one_mul]
  have hs0 : s ≠ 0 := by linarith
  field_simp [hs0]

/-- Inner product with `gradient f x` equals directional evaluation of `fderiv ℝ f x`. -/
private lemma inner_gradient_eq_fderiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x v : E) :
    ⟪gradient f x, v⟫_ℝ = fderiv ℝ f x v := by
  rw [gradient, InnerProductSpace.toDual_symm_apply]

/-- Exponent-lowering inequality $d^\theta \le \max(1, B^{\theta - \delta}) d^\delta$
for $0 < d \le B$ and $\delta \le \theta$. -/
private lemma rpow_le_max_mul_rpow {d B δ θ : ℝ} (hd : 0 < d) (hdB : d ≤ B)
    (hδθ : δ ≤ θ) :
    d ^ θ ≤ max 1 (B ^ (θ - δ)) * d ^ δ := by
  have hpos : 0 < d ^ δ := Real.rpow_pos_of_pos hd δ
  rcases le_or_gt d 1 with hle | hgt
  · exact (Real.rpow_le_rpow_of_exponent_ge hd hle hδθ).trans
      ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le))
  · rw [show d ^ θ = d ^ (θ - δ) * d ^ δ by rw [← Real.rpow_add hd, sub_add_cancel]]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow hd.le hdB (sub_nonneg.mpr hδθ)).trans (le_max_right _ _)) hpos.le

/-- Global derivative and $\theta$-Hölder $D^2$ bounds for `oneDBump`. -/
private lemma oneDBump_fderiv_bounds {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ M₁ K₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ K₂ ∧
      (∀ s : ℝ, ‖fderiv ℝ (oneDBump : ℝ → ℝ) s‖ ≤ M₁) ∧
      (∀ s : ℝ, ‖fderiv ℝ (fderiv ℝ (oneDBump : ℝ → ℝ)) s‖ ≤ K₂) ∧
      (∀ s t : ℝ, ‖fderiv ℝ (fderiv ℝ (oneDBump : ℝ → ℝ)) s -
          fderiv ℝ (fderiv ℝ (oneDBump : ℝ → ℝ)) t‖ ≤ K₂ * ‖s - t‖ ^ θ) := by
  have hcd3 : ContDiff ℝ 3 (oneDBump : ℝ → ℝ) := oneDBump.contDiff (n := 3)
  have hcd1 : ContDiff ℝ 1 (oneDBump : ℝ → ℝ) := hcd3.of_le (by norm_num)
  have hfd1_c2 : ContDiff ℝ 2 (fderiv ℝ (oneDBump : ℝ → ℝ)) :=
    hcd3.fderiv_right (m := 2) (by norm_num)
  have hfd2_c1 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (oneDBump : ℝ → ℝ))) :=
    hfd1_c2.fderiv_right (m := 1) (by norm_num)
  have hcs : HasCompactSupport (oneDBump : ℝ → ℝ) := oneDBump.hasCompactSupport
  obtain ⟨M₁, hM₁, hbd1⟩ := exists_global_bound_of_compactSupport
    (hcd1.continuous_fderiv one_ne_zero) (hcs.fderiv (𝕜 := ℝ))
  obtain ⟨B₂, hB₂, hbd2⟩ := exists_global_bound_of_compactSupport
    hfd2_c1.continuous ((hcs.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ))
  obtain ⟨B₃, hB₃, hbd3⟩ := exists_global_bound_of_compactSupport
    (hfd2_c1.continuous_fderiv one_ne_zero)
    (((hcs.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ))
  have hlip2 : ∀ s t : ℝ,
      ‖fderiv ℝ (fderiv ℝ (oneDBump : ℝ → ℝ)) s -
        fderiv ℝ (fderiv ℝ (oneDBump : ℝ → ℝ)) t‖ ≤ B₃ * ‖s - t‖ := fun s t ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hfd2_c1.differentiable one_ne_zero z) (fun z _ ↦ hbd3 z)
      (mem_univ t) (mem_univ s)
  set K₂ : ℝ := max B₂ (max B₃ (2 * B₂))
  refine ⟨M₁, K₂, hM₁, le_trans hB₂ (le_max_left _ _), hbd1,
    fun s ↦ (hbd2 s).trans (le_max_left _ _), fun s t ↦ ?_⟩
  exact (holder_of_bounded_and_lipschitz hθ0 hθ1 hB₂ hB₃ hbd2 hlip2 s t).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) θ))

end LocalHelpers

/-! ### Smooth Boundary Partition of Unity -/

section BoundaryPartition

/-- Finite smooth boundary cover and partition of unity subordinated to $C^{2,\theta}$ boundary
graph charts on a smooth Neumann domain. -/
private lemma exists_boundary_partition {n : ℕ} {θ r₀ M : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) (hck : HasCkHolderBoundary 2 θ r₀ M D.interiorSet) :
    0 < r₀ ∧ 0 ≤ M ∧
    ∃ (k : ℕ) (C : Fin k → BoundaryGraphChart n) (χ : Fin k → Amb n → ℝ) (Kχ : ℝ),
      0 ≤ Kχ ∧
      (∀ i : Fin k, ContDiff ℝ 2 (C i).profile) ∧
      (∀ i : Fin k, ∀ m ≤ 2, ∀ y' : Tang n,
        ‖iteratedFDeriv ℝ m (C i).profile y'‖ ≤ M) ∧
      (∀ i : Fin k, ∀ a b : Tang n,
        ‖iteratedFDeriv ℝ 2 (C i).profile a - iteratedFDeriv ℝ 2 (C i).profile b‖ ≤
          M * ‖a - b‖ ^ θ) ∧
      (∀ i : Fin k, (C i).MatchesCylinder r₀ M D.interiorSet) ∧
      (∀ i : Fin k, ContDiff ℝ (⊤ : ℕ∞) (χ i)) ∧
      (∀ i : Fin k, tsupport (χ i) ⊆ ball (C i).center (r₀ / 2)) ∧
      (∀ i : Fin k, ∀ x : Amb n, |χ i x| ≤ Kχ ∧ ‖fderiv ℝ (χ i) x‖ ≤ Kχ) ∧
      (∀ x ∈ frontier D.interiorSet, ∑ i : Fin k, χ i x = 1) := by
  obtain ⟨_, _, _, _, hr₀, hM, _, hcharts⟩ := hasCkHolderBoundary_iff.mp hck
  have hθ0 : 0 < θ := hD.theta_pos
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
      (∀ m ≤ 2, ∀ y' : Tang n, ‖iteratedFDeriv ℝ m C.profile y'‖ ≤ M) ∧
      (∀ a b : Tang n,
        ‖iteratedFDeriv ℝ 2 C.profile a - iteratedFDeriv ℝ 2 C.profile b‖ ≤
          M * ‖a - b‖ ^ θ) ∧
      C.MatchesCylinder r₀ M D.interiorSet := fun i ↦ by
    obtain ⟨C, hcent, _, hcd, hbd, hhold, hmatch⟩ := hcharts (e.symm i).1 (hmem_fr i)
    exact ⟨C, hcent, hcd, hbd, hhold hθ0, hmatch⟩
  choose C hC_cent hC_c2 hC_bd hC_hold hC_match using hchoose_chart
  obtain ⟨_, _, hcut⟩ :=
    TauCeti.exists_forall_contDiff_cutoff_closedBall (E := Amb n)
  have hchoose_beta : ∀ i : Fin k, ∃ β : Amb n → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) β ∧ (∀ x, 0 ≤ β x ∧ β x ≤ 1) ∧
      (∀ x ∈ closedBall (C i).center (r₀ / 4), β x = 1) ∧
      tsupport β ⊆ closedBall (C i).center (3 * r₀ / 8) := fun i ↦ by
    obtain ⟨β, hβ_cd, hβ_rng, hβ_eq, hβ_supp, _, _⟩ :=
      hcut (C i).center (r := r₀ / 4) (R := 3 * r₀ / 8) (by linarith) (by linarith)
    refine ⟨β, hβ_cd, fun x ↦ hβ_rng (mem_range_self x), fun x hx ↦ hβ_eq hx, hβ_supp⟩
  choose β hβ_cd hβ_rng hβ_eq hβ_supp using hchoose_beta
  let χ : Fin k → Amb n → ℝ := fun i x ↦ smoothRecip (∑ j : Fin k, β j x) * β i x
  have hχ_cd : ∀ i : Fin k, ContDiff ℝ (⊤ : ℕ∞) (χ i) := fun i ↦
    (smoothRecip_contDiff.comp (ContDiff.sum fun j _ ↦ hβ_cd j)).mul (hβ_cd i)
  have hχ_supp : ∀ i : Fin k, tsupport (χ i) ⊆ ball (C i).center (r₀ / 2) := fun i ↦ by
    have hsub1 : tsupport (χ i) ⊆ tsupport (β i) :=
      closure_minimal (fun x hx ↦ subset_closure fun h0 ↦ hx (by simp [χ, h0]))
        (isClosed_tsupport _)
    refine hsub1.trans ((hβ_supp i).trans ?_)
    exact closedBall_subset_ball (by linarith)
  have hχ_cs : ∀ i : Fin k, HasCompactSupport (χ i) := fun i ↦
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (C i).center (3 * r₀ / 8))
      (fun x hx ↦ (hβ_supp i) (subset_closure fun h0 ↦ hx (by simp [χ, h0])))
  have hχ_bd_each : ∀ i : Fin k, ∃ Bi : ℝ, 0 ≤ Bi ∧
      ∀ x : Amb n, |χ i x| ≤ Bi ∧ ‖fderiv ℝ (χ i) x‖ ≤ Bi := fun i ↦ by
    obtain ⟨B0, hB0_nn, hB0⟩ :=
      exists_global_bound_of_compactSupport (hχ_cd i).continuous (hχ_cs i)
    have hc1 : ContDiff ℝ 1 (χ i) := (hχ_cd i).of_le (by norm_num)
    obtain ⟨B1, hB1_nn, hB1⟩ :=
      exists_global_bound_of_compactSupport (hc1.continuous_fderiv one_ne_zero)
        ((hχ_cs i).fderiv (𝕜 := ℝ))
    refine ⟨max B0 B1, le_trans hB0_nn (le_max_left _ _), fun x ↦ ⟨?_, ?_⟩⟩
    · simpa [Real.norm_eq_abs] using (hB0 x).trans (le_max_left _ _)
    · exact (hB1 x).trans (le_max_right _ _)
  choose Bχ hBχ_nn hBχ using hχ_bd_each
  let Kχ : ℝ := ∑ i : Fin k, Bχ i
  have hKχ_nn : 0 ≤ Kχ := Finset.sum_nonneg fun i _ ↦ hBχ_nn i
  have hKχ : ∀ i : Fin k, ∀ x : Amb n,
      |χ i x| ≤ Kχ ∧ ‖fderiv ℝ (χ i) x‖ ≤ Kχ := fun i x ↦ by
    have hle : Bχ i ≤ Kχ :=
      Finset.single_le_sum (fun j _ ↦ hBχ_nn j) (Finset.mem_univ i)
    exact ⟨(hBχ i x).1.trans hle, (hBχ i x).2.trans hle⟩
  have hχ_sum : ∀ x ∈ frontier D.interiorSet, ∑ i : Fin k, χ i x = 1 := by
    intro x hx
    obtain ⟨z, hzS, hxz⟩ := mem_iUnion₂.mp (hS_cov hx)
    let i₀ : Fin k := e ⟨z, hS_fin.mem_toFinset.mpr hzS⟩
    have hcent_eq : (C i₀).center = z := by
      rw [hC_cent i₀]
      simp [i₀]
    have hβ_one : β i₀ x = 1 :=
      hβ_eq i₀ x (by rw [hcent_eq]; exact ball_subset_closedBall hxz)
    have hsum_ge : 1 ≤ ∑ j : Fin k, β j x := by
      rw [← hβ_one]
      exact Finset.single_le_sum (fun j _ ↦ (hβ_rng j x).1) (Finset.mem_univ i₀)
    have hsum_pos : (∑ j : Fin k, β j x) ≠ 0 := by linarith
    simp only [χ, ← Finset.mul_sum, smoothRecip_eq_inv hsum_ge, inv_mul_cancel₀ hsum_pos]
  exact ⟨hr₀, hM.le, k, C, χ, Kχ, hKχ_nn, hC_c2, hC_bd, hC_hold, hC_match,
    hχ_cd, hχ_supp, hKχ, hχ_sum⟩

end BoundaryPartition

/-! ### Chart Geometry and Normal-Correction Regularity -/

section ChartRegularity

/-- Rescaled inward normal $a_C(y') = \|N_C(y')\|^{-2} N_C(y')$ for a boundary graph chart. -/
private def chartDualNormal {n : ℕ} (C : BoundaryGraphChart n) (y' : Tang n) : Amb n :=
  (⟪C.inwardNormal y', C.inwardNormal y'⟫_ℝ)⁻¹ • C.inwardNormal y'

/-- Local chart coordinate map
$\Psi_C(x) = (\mathrm{tan}(C.\mathrm{toCoord}(x)), C.\mathrm{height}(x))$. -/
private def chartCoordMap {n : ℕ} (C : BoundaryGraphChart n) (x : Amb n) : Tang n × ℝ :=
  (tangentialCoord (C.toCoord x), C.height x)

/-- Regularity and uniform derivative bounds for the geometric maps associated to a single
$C^{2,\theta}$ boundary graph chart `C`. -/
private lemma chart_geometry_bounds {n : ℕ} {θ M : ℝ} (hn : 0 < n) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hM : 0 ≤ M) (C : BoundaryGraphChart n) (hprof_c2 : ContDiff ℝ 2 C.profile)
    (hprof_bd : ∀ m ≤ 2, ∀ y' : Tang n, ‖iteratedFDeriv ℝ m C.profile y'‖ ≤ M)
    (hprof_hold : ∀ a b : Tang n,
      ‖iteratedFDeriv ℝ 2 C.profile a - iteratedFDeriv ℝ 2 C.profile b‖ ≤
        M * ‖a - b‖ ^ θ) :
    ContDiff ℝ 2 C.graphPoint ∧
    (∃ Kg : ℝ, 0 ≤ Kg ∧
      (∀ y' : Tang n, ‖fderiv ℝ C.graphPoint y'‖ ≤ Kg) ∧
      (∀ a b : Tang n, ‖fderiv ℝ C.graphPoint a - fderiv ℝ C.graphPoint b‖ ≤
        Kg * ‖a - b‖ ^ θ)) ∧
    IsGlobalC1Holder θ (chartDualNormal C) ∧
    (∃ KΨ : ℝ, 0 ≤ KΨ ∧
      (∀ x : Amb n, ‖fderiv ℝ C.height x‖ ≤ KΨ) ∧
      (∀ x : Amb n, ‖fderiv ℝ (chartCoordMap C) x‖ ≤ KΨ)) ∧
    (∀ K : Set (Amb n), IsCompact K → Convex ℝ K →
      IsC2HolderOn θ K C.height ∧ IsC2HolderOn θ K (chartCoordMap C)) := by
  have hθ1_le : θ ≤ 1 := hθ1.le
  have hfd1_bd : ∀ y' : Tang n, ‖fderiv ℝ C.profile y'‖ ≤ M := fun y' ↦ by
    have h1 := hprof_bd 1 (by norm_num) y'
    rwa [norm_iteratedFDeriv_one] at h1
  have hfd2_bd : ∀ y' : Tang n, ‖fderiv ℝ (fderiv ℝ C.profile) y'‖ ≤ M := fun y' ↦
    (norm_fderiv_fderiv_le_iteratedFDeriv_two hprof_c2 y').trans (hprof_bd 2 le_rfl y')
  have hfd2_hold : ∀ a b : Tang n,
      ‖fderiv ℝ (fderiv ℝ C.profile) a - fderiv ℝ (fderiv ℝ C.profile) b‖ ≤
        M * ‖a - b‖ ^ θ := fun a b ↦
    (norm_fderiv_fderiv_sub_le_iteratedFDeriv_two hprof_c2 a b).trans (hprof_hold a b)
  -- 1. `C.graphPoint` regularity and derivative bounds
  let G_lin : (Tang n × ℝ) →L[ℝ] Amb n :=
    C.rotation.symm.toContinuousLinearMap.comp (splitJoinCLM n)
  have hgraph_eq : C.graphPoint = fun y' ↦ C.center + G_lin (y', C.profile y') := by
    funext y'
    rw [BoundaryGraphChart.graphPoint_apply, BoundaryGraphChart.fromCoord_apply]
    rfl
  have hgraph_c2 : ContDiff ℝ 2 C.graphPoint := by
    rw [hgraph_eq]
    exact contDiff_const.add (G_lin.contDiff.comp (contDiff_id.prodMk hprof_c2))
  have hgraph_fd : ∀ y' : Tang n,
      fderiv ℝ C.graphPoint y' =
        G_lin.comp ((ContinuousLinearMap.id ℝ (Tang n)).prod (fderiv ℝ C.profile y')) := by
    intro y'
    rw [hgraph_eq]
    have hpair : HasFDerivAt (fun z' : Tang n ↦ (z', C.profile z'))
        ((ContinuousLinearMap.id ℝ (Tang n)).prod (fderiv ℝ C.profile y')) y' :=
      (hasFDerivAt_id y').prodMk ((hprof_c2.differentiable (by norm_num) y').hasFDerivAt)
    exact ((G_lin.hasFDerivAt.comp y' hpair).const_add C.center).fderiv
  let Kg₀ : ℝ := ‖G_lin‖ * max 1 M
  let Kg : ℝ := max Kg₀ (‖G_lin‖ * max M (2 * M))
  have hKg_nn : 0 ≤ Kg := le_trans (by positivity) (le_max_left _ _)
  have hgraph_fd_bd : ∀ y' : Tang n, ‖fderiv ℝ C.graphPoint y'‖ ≤ Kg := fun y' ↦ by
    refine le_trans ?_ (le_max_left _ _)
    rw [hgraph_fd y']
    refine (opNorm_comp_le _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [ContinuousLinearMap.prod_apply, Prod.norm_def, id_apply]
    exact max_le
      (by simpa [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 M) (norm_nonneg v))
      ((ContinuousLinearMap.le_opNorm _ v).trans
        (mul_le_mul_of_nonneg_right ((hfd1_bd y').trans (le_max_right 1 M)) (norm_nonneg v)))
  have hfd1_c1 : ContDiff ℝ 1 (fderiv ℝ C.profile) :=
    hprof_c2.fderiv_right (m := 1) (by norm_num)
  have hgraph_fd_hold : ∀ a b : Tang n,
      ‖fderiv ℝ C.graphPoint a - fderiv ℝ C.graphPoint b‖ ≤ Kg * ‖a - b‖ ^ θ := by
    intro a b
    rw [hgraph_fd a, hgraph_fd b]
    have hsub : G_lin.comp ((ContinuousLinearMap.id ℝ (Tang n)).prod (fderiv ℝ C.profile a)) -
          G_lin.comp ((ContinuousLinearMap.id ℝ (Tang n)).prod (fderiv ℝ C.profile b)) =
        G_lin.comp ((0 : Tang n →L[ℝ] Tang n).prod
          (fderiv ℝ C.profile a - fderiv ℝ C.profile b)) :=
      ContinuousLinearMap.ext fun v ↦ by
        simp [ContinuousLinearMap.prod_apply, ← map_sub]
    rw [hsub]
    have hprod_le :
        ‖(0 : Tang n →L[ℝ] Tang n).prod
            (fderiv ℝ C.profile a - fderiv ℝ C.profile b)‖ ≤
          ‖fderiv ℝ C.profile a - fderiv ℝ C.profile b‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
        rw [ContinuousLinearMap.prod_apply, Prod.norm_def, zero_apply, norm_zero,
          max_eq_right (norm_nonneg _)]
        exact ContinuousLinearMap.le_opNorm _ v
    have hfd1_hold : ‖fderiv ℝ C.profile a - fderiv ℝ C.profile b‖ ≤
        max M (2 * M) * ‖a - b‖ ^ θ :=
      holder_of_bounded_and_lipschitz hθ0 hθ1_le hM hM hfd1_bd
        (fun x y ↦ convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun z _ ↦ hfd1_c1.differentiable one_ne_zero z) (fun z _ ↦ hfd2_bd z)
          (mem_univ y) (mem_univ x)) a b
    calc ‖G_lin.comp ((0 : Tang n →L[ℝ] Tang n).prod
            (fderiv ℝ C.profile a - fderiv ℝ C.profile b))‖
        ≤ ‖G_lin‖ * ‖(0 : Tang n →L[ℝ] Tang n).prod
            (fderiv ℝ C.profile a - fderiv ℝ C.profile b)‖ := opNorm_comp_le _ _
      _ ≤ ‖G_lin‖ * (max M (2 * M) * ‖a - b‖ ^ θ) :=
          mul_le_mul_of_nonneg_left (hprod_le.trans hfd1_hold) (norm_nonneg _)
      _ = (‖G_lin‖ * max M (2 * M)) * ‖a - b‖ ^ θ := by ring
      _ ≤ Kg * ‖a - b‖ ^ θ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) θ)
  -- 2. `chartDualNormal C` is globally $C^{1,\theta}$
  let dualSymm : (Tang n →L[ℝ] ℝ) →L[ℝ] Tang n :=
    (InnerProductSpace.toDual ℝ (Tang n)).symm.toContinuousLinearMap
  let L_inw : (Tang n →L[ℝ] ℝ) →L[ℝ] Amb n :=
    G_lin.comp ((ContinuousLinearMap.inl ℝ (Tang n) ℝ).comp (-dualSymm))
  let c_inw : Amb n := G_lin (0, 1)
  have hinw_eq : C.inwardNormal = fun y' ↦ L_inw (fderiv ℝ C.profile y') + c_inw := by
    funext y'
    rw [BoundaryGraphChart.inwardNormal_apply]
    have hsplit : (-gradient C.profile y', (1 : ℝ)) = (-gradient C.profile y', 0) + (0, 1) := by
      ext <;> simp
    change G_lin (-gradient C.profile y', 1) = L_inw (fderiv ℝ C.profile y') + c_inw
    rw [hsplit, map_add]
    congr 1
  have hinw_c1 : ContDiff ℝ 1 C.inwardNormal := by
    rw [hinw_eq]
    exact (L_inw.contDiff.comp hfd1_c1).add contDiff_const
  have hinw_fd : ∀ y' : Tang n,
      fderiv ℝ C.inwardNormal y' = L_inw.comp (fderiv ℝ (fderiv ℝ C.profile) y') := by
    intro y'
    rw [hinw_eq]
    exact ((L_inw.hasFDerivAt.comp y'
      (hfd1_c1.differentiable one_ne_zero y').hasFDerivAt).add_const c_inw).fderiv
  set B_inw : ℝ := ‖L_inw‖ * M + ‖c_inw‖
  have hB_inw_nn : 0 ≤ B_inw := by positivity
  have hinw_c1h : IsGlobalC1Holder θ C.inwardNormal := by
    refine isGlobalC1Holder_iff.mpr
      ⟨hinw_c1, B_inw, hB_inw_nn, fun y' ↦ ?_, fun y' ↦ ?_, fun a b ↦ ?_⟩
    · rw [hinw_eq]
      calc ‖L_inw (fderiv ℝ C.profile y') + c_inw‖
          ≤ ‖L_inw (fderiv ℝ C.profile y')‖ + ‖c_inw‖ := norm_add_le _ _
        _ ≤ ‖L_inw‖ * ‖fderiv ℝ C.profile y'‖ + ‖c_inw‖ :=
            add_le_add (ContinuousLinearMap.le_opNorm _ _) le_rfl
        _ ≤ ‖L_inw‖ * M + ‖c_inw‖ :=
            add_le_add (mul_le_mul_of_nonneg_left (hfd1_bd y') (norm_nonneg _)) le_rfl
    · rw [hinw_fd y']
      calc ‖L_inw.comp (fderiv ℝ (fderiv ℝ C.profile) y')‖
          ≤ ‖L_inw‖ * ‖fderiv ℝ (fderiv ℝ C.profile) y'‖ := opNorm_comp_le _ _
        _ ≤ ‖L_inw‖ * M := mul_le_mul_of_nonneg_left (hfd2_bd y') (norm_nonneg _)
        _ ≤ B_inw := le_add_of_nonneg_right (norm_nonneg _)
    · rw [hinw_fd a, hinw_fd b]
      have hsub : L_inw.comp (fderiv ℝ (fderiv ℝ C.profile) a) -
            L_inw.comp (fderiv ℝ (fderiv ℝ C.profile) b) =
          L_inw.comp (fderiv ℝ (fderiv ℝ C.profile) a - fderiv ℝ (fderiv ℝ C.profile) b) :=
        ContinuousLinearMap.ext fun v ↦ by simp
      rw [hsub]
      calc ‖L_inw.comp (fderiv ℝ (fderiv ℝ C.profile) a -
              fderiv ℝ (fderiv ℝ C.profile) b)‖
          ≤ ‖L_inw‖ * ‖fderiv ℝ (fderiv ℝ C.profile) a -
              fderiv ℝ (fderiv ℝ C.profile) b‖ := opNorm_comp_le _ _
        _ ≤ ‖L_inw‖ * (M * ‖a - b‖ ^ θ) :=
            mul_le_mul_of_nonneg_left (hfd2_hold a b) (norm_nonneg _)
        _ = (‖L_inw‖ * M) * ‖a - b‖ ^ θ := by ring
        _ ≤ B_inw * ‖a - b‖ ^ θ :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _))
              (Real.rpow_nonneg (norm_nonneg _) θ)
  have hd_c1h :
      IsGlobalC1Holder θ (fun y' : Tang n ↦ ⟪C.inwardNormal y', C.inwardNormal y'⟫_ℝ) :=
    hinw_c1h.bilinear hθ0 hθ1_le (innerSL ℝ) hinw_c1h
  have hd_ge1 : ∀ y' : Tang n, 1 ≤ ⟪C.inwardNormal y', C.inwardNormal y'⟫_ℝ := by
    intro y'
    rw [real_inner_self_eq_norm_sq]
    nlinarith [C.one_le_norm_inwardNormal hn y']
  have hdual_c1h : IsGlobalC1Holder θ (chartDualNormal C) :=
    (hd_c1h.inv_of_one_le hθ0 hθ1_le hd_ge1).bilinear hθ0 hθ1_le
      (ContinuousLinearMap.lsmul ℝ ℝ) hinw_c1h
  -- 3. Derivative bounds and `IsC2HolderOn` for `C.height` and `chartCoordMap C`
  let L_tan : Amb n →L[ℝ] Tang n := (tanCoordCLM n).comp C.rotation.toContinuousLinearMap
  let L_vert : Amb n →L[ℝ] ℝ := (vertCoordCLM n).comp C.rotation.toContinuousLinearMap
  have htan_eq : (fun x : Amb n ↦ tangentialCoord (C.toCoord x)) =
      fun x ↦ L_tan x - L_tan C.center := by
    funext x
    rw [BoundaryGraphChart.toCoord_apply, map_sub]
    change tanCoordCLM n (C.rotation x - C.rotation C.center) = _
    rw [map_sub]; rfl
  have hvert_eq : (fun x : Amb n ↦ verticalCoord (C.toCoord x)) =
      fun x ↦ L_vert x - L_vert C.center := by
    funext x
    rw [BoundaryGraphChart.toCoord_apply, map_sub]
    change vertCoordCLM n (C.rotation x - C.rotation C.center) = _
    rw [map_sub]; rfl
  have hheight_eq : C.height = fun y ↦
      verticalCoord (C.toCoord y) - (C.profile ∘ fun z ↦ tangentialCoord (C.toCoord z)) y :=
    funext fun y ↦ BoundaryGraphChart.height_apply C y
  have htan_hfd : ∀ x : Amb n, HasFDerivAt (fun y ↦ tangentialCoord (C.toCoord y)) L_tan x :=
    fun x ↦ by rw [htan_eq]; exact L_tan.hasFDerivAt.sub_const _
  have hvert_hfd : ∀ x : Amb n, HasFDerivAt (fun y ↦ verticalCoord (C.toCoord y)) L_vert x :=
    fun x ↦ by rw [hvert_eq]; exact L_vert.hasFDerivAt.sub_const _
  have hheight_hfd : ∀ x : Amb n,
      HasFDerivAt C.height
        (L_vert - (fderiv ℝ C.profile (tangentialCoord (C.toCoord x))).comp L_tan) x := by
    intro x
    rw [hheight_eq]
    have hcomp := (hprof_c2.differentiable (by norm_num)
      (tangentialCoord (C.toCoord x))).hasFDerivAt.comp x (htan_hfd x)
    exact (hvert_hfd x).fun_sub hcomp
  let KΨ : ℝ := max ‖L_tan‖ (‖L_vert‖ + M * ‖L_tan‖)
  have hKΨ_nn : 0 ≤ KΨ := le_trans (norm_nonneg _) (le_max_left _ _)
  have hheight_fd_bd : ∀ x : Amb n, ‖fderiv ℝ C.height x‖ ≤ ‖L_vert‖ + M * ‖L_tan‖ := by
    intro x
    rw [(hheight_hfd x).fderiv]
    calc ‖L_vert - (fderiv ℝ C.profile (tangentialCoord (C.toCoord x))).comp L_tan‖
        ≤ ‖L_vert‖ +
            ‖(fderiv ℝ C.profile (tangentialCoord (C.toCoord x))).comp L_tan‖ :=
          norm_sub_le _ _
      _ ≤ ‖L_vert‖ +
            ‖fderiv ℝ C.profile (tangentialCoord (C.toCoord x))‖ * ‖L_tan‖ :=
          add_le_add le_rfl (opNorm_comp_le _ _)
      _ ≤ ‖L_vert‖ + M * ‖L_tan‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right (hfd1_bd _) (norm_nonneg _))
  have hcoord_fd_bd : ∀ x : Amb n, ‖fderiv ℝ (chartCoordMap C) x‖ ≤ KΨ := fun x ↦ by
    have hpair : HasFDerivAt (chartCoordMap C) (L_tan.prod (fderiv ℝ C.height x)) x :=
      (htan_hfd x).prodMk ((hheight_hfd x).differentiableAt.hasFDerivAt)
    rw [hpair.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ hKΨ_nn fun v ↦ ?_
    rw [ContinuousLinearMap.prod_apply, Prod.norm_def]
    exact max_le
      ((ContinuousLinearMap.le_opNorm _ v).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v)))
      ((ContinuousLinearMap.le_opNorm _ v).trans
        (mul_le_mul_of_nonneg_right ((hheight_fd_bd x).trans (le_max_right _ _)) (norm_nonneg v)))
  refine ⟨hgraph_c2, ⟨Kg, hKg_nn, hgraph_fd_bd, hgraph_fd_hold⟩, hdual_c1h,
    ⟨KΨ, hKΨ_nn, fun x ↦ (hheight_fd_bd x).trans (le_max_right _ _), hcoord_fd_bd⟩, ?_⟩
  intro K hKc hKv
  have htan_c2h : IsC2HolderOn θ K (fun x : Amb n ↦ tangentialCoord (C.toCoord x)) := by
    rw [htan_eq]
    exact IsC2HolderOn.of_contDiff3 hθ0 hθ1_le hKc hKv (L_tan.contDiff.sub contDiff_const)
  have hvert_c2h : IsC2HolderOn θ K (fun x : Amb n ↦ verticalCoord (C.toCoord x)) := by
    rw [hvert_eq]
    exact IsC2HolderOn.of_contDiff3 hθ0 hθ1_le hKc hKv (L_vert.contDiff.sub contDiff_const)
  have hprof_comp :
      IsC2HolderOn θ K (C.profile ∘ fun x : Amb n ↦ tangentialCoord (C.toCoord x)) :=
    IsC2HolderOn.comp_global hθ0 hθ1_le hKc hKv hprof_c2 hM hfd2_bd hfd2_hold htan_c2h
  have hheight_c2h : IsC2HolderOn θ K C.height := by
    rw [hheight_eq]
    exact hvert_c2h.sub hprof_comp
  exact ⟨hheight_c2h, htan_c2h.prodMk hheight_c2h⟩

/-- Quantitative regularity, $C^0$/$C^1$ scaling bounds, and exact boundary normal-derivative
matching for a single localized normal-lift correction term on a chart `(C, χ)`. -/
private lemma local_correction_bounds {n : ℕ} {θ r₀ M Kχ C₁ C₂ : ℝ}
    {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) (hr₀ : 0 < r₀) (hM : 0 ≤ M) (hKχ : 0 ≤ Kχ)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (C : BoundaryGraphChart n) (hprof_c2 : ContDiff ℝ 2 C.profile)
    (hprof_bd : ∀ m ≤ 2, ∀ y' : Tang n, ‖iteratedFDeriv ℝ m C.profile y'‖ ≤ M)
    (hprof_hold : ∀ a b : Tang n,
      ‖iteratedFDeriv ℝ 2 C.profile a - iteratedFDeriv ℝ 2 C.profile b‖ ≤
        M * ‖a - b‖ ^ θ)
    (hmatch : C.MatchesCylinder r₀ M D.interiorSet)
    (χ : Amb n → ℝ) (hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ_supp : tsupport χ ⊆ ball C.center (r₀ / 2))
    (hχ_bd : ∀ x : Amb n, |χ x| ≤ Kχ ∧ ‖fderiv ℝ χ x‖ ≤ Kχ) :
    ∃ A_C B_C : ℝ, 0 ≤ A_C ∧ 0 ≤ B_C ∧
      ∀ (L h : ℝ) (w : Amb n → ℝ), 0 ≤ L → 0 < h → h ≤ 1 →
        ContDiff ℝ (⊤ : ℕ∞) w →
        (∀ x, ‖fderiv ℝ w x‖ ≤ C₁ * L * h ^ (θ - 1)) →
        (∀ x, ‖fderiv ℝ (fderiv ℝ w) x‖ ≤ C₂ * L * h ^ (θ - 2)) →
        (∀ x y, ‖fderiv ℝ (fderiv ℝ w) x - fderiv ℝ (fderiv ℝ w) y‖ ≤
          (C₂ * L * h⁻¹ ^ 2) * ‖x - y‖ ^ θ) →
        let g : Tang n → ℝ := fun y' ↦ fderiv ℝ w (C.graphPoint y') (chartDualNormal C y')
        let corr : Amb n → ℝ := fun x ↦
          χ x * (oneDBump (h⁻¹ * C.height x) * normalLift g (chartCoordMap C x))
        (∀ K : Set (Amb n), IsCompact K → Convex ℝ K → IsC2HolderOn θ K corr) ∧
        (∀ x : Amb n, |corr x| ≤ A_C * L * h ^ θ) ∧
        (∀ x : Amb n, ‖fderiv ℝ corr x‖ ≤ B_C * L * h ^ (θ - 1)) ∧
        (∀ x ∈ D.boundarySet,
          fderiv ℝ corr x (D.outwardNormal x) = χ x * fderiv ℝ w x (D.outwardNormal x)) := by
  have hn : 0 < n := lt_of_lt_of_le zero_lt_two hD.two_le_dim
  have hθ0 : 0 < θ := hD.theta_pos
  have hθ1 : θ < 1 := hD.theta_lt_one
  have hθ1_le : θ ≤ 1 := hθ1.le
  obtain ⟨hgraph_c2, ⟨Kg, hKg_nn, hgraph_fd_bd, hgraph_fd_hold⟩, hdual_c1h,
    ⟨KΨ, hKΨ_nn, hheight_fd_bd, hcoord_fd_bd⟩, hchart_c2h⟩ :=
    chart_geometry_bounds hn hθ0 hθ1 hM C hprof_c2 hprof_bd hprof_hold
  obtain ⟨hdual_c1, Ba, hBa_nn, hdual_bd, hdual_fd_bd, _⟩ := isGlobalC1Holder_iff.mp hdual_c1h
  obtain ⟨Mb1, Kb2, hMb1_nn, hKb2_nn, hbump_d1, hbump_d2, hbump_d2_hold⟩ :=
    oneDBump_fderiv_bounds hθ0 hθ1_le
  have hheight_c2 : ContDiff ℝ 2 C.height :=
    (isC2HolderOn_iff.mp (hchart_c2h {0} isCompact_singleton (convex_singleton 0)).1).1
  have hcoord_c2 : ContDiff ℝ 2 (chartCoordMap C) :=
    (isC2HolderOn_iff.mp (hchart_c2h {0} isCompact_singleton (convex_singleton 0)).2).1
  let B₀_C : ℝ := Ba * C₁
  let B₁_C : ℝ := Ba * C₁ + Ba * Kg * C₂
  let A_C : ℝ := Kχ * B₀_C
  let B_C : ℝ := Kχ * ((B₀_C + 2 * B₁_C) * KΨ + B₀_C * Mb1 * KΨ + B₀_C)
  have hB₀_nn : 0 ≤ B₀_C := by positivity
  have hB₁_nn : 0 ≤ B₁_C := by positivity
  refine ⟨A_C, B_C, by positivity, by positivity, ?_⟩
  intro L h w hL hh0 hh1 hw_smooth hw_d1 hw_d2 hw_d2_hold
  dsimp only
  let g : Tang n → ℝ := fun y' ↦ fderiv ℝ w (C.graphPoint y') (chartDualNormal C y')
  let b_h : Amb n → ℝ := fun x ↦ oneDBump (h⁻¹ * C.height x)
  let Φ_g : Amb n → ℝ := fun x ↦ normalLift g (chartCoordMap C x)
  let corr : Amb n → ℝ := fun x ↦ χ x * (b_h x * Φ_g x)
  have hw_c2 : ContDiff ℝ 2 w := hw_smooth.of_le (by norm_num)
  have hfdw_c1 : ContDiff ℝ 1 (fderiv ℝ w) := hw_c2.fderiv_right (m := 1) (by norm_num)
  -- `IsGlobalC1Holder θ g`
  have hfdw_c1h : IsGlobalC1Holder θ (fderiv ℝ w) := by
    set Bw : ℝ :=
      max (C₁ * L * h ^ (θ - 1)) (max (C₂ * L * h ^ (θ - 2)) (C₂ * L * h⁻¹ ^ 2))
    refine isGlobalC1Holder_iff.mpr ⟨hfdw_c1, Bw, le_trans (by positivity) (le_max_left _ _),
      fun x ↦ (hw_d1 x).trans (le_max_left _ _),
      fun x ↦ (hw_d2 x).trans ((le_max_left _ _).trans (le_max_right _ _)),
      fun x y ↦ (hw_d2_hold x y).trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (Real.rpow_nonneg (norm_nonneg _) θ))⟩
  have hcomp_c1h : IsGlobalC1Holder θ (fderiv ℝ w ∘ C.graphPoint) :=
    hfdw_c1h.comp hθ0 (hgraph_c2.of_le (by norm_num)) hKg_nn hgraph_fd_bd hgraph_fd_hold
  have hg_c1h : IsGlobalC1Holder θ g :=
    hcomp_c1h.bilinear hθ0 hθ1_le (ContinuousLinearMap.id ℝ (Amb n →L[ℝ] ℝ)) hdual_c1h
  obtain ⟨hg_c1, Bg, hBg_nn, hg_bd_raw, hg_d1_raw, hg_d2_raw⟩ := isGlobalC1Holder_iff.mp hg_c1h
  have hg_bd_abs : ∀ y' : Tang n, |g y'| ≤ Bg := fun y' ↦ by
    simpa [Real.norm_eq_abs] using hg_bd_raw y'
  -- Explicit scale-dependent bounds for `g`
  let B₀ : ℝ := B₀_C * L * h ^ (θ - 1)
  let B₁ : ℝ := B₁_C * L * h ^ (θ - 2)
  have hB₀_val : 0 ≤ B₀ := by positivity
  have hB₁_val : 0 ≤ B₁ := by positivity
  have hg_abs_le : ∀ y' : Tang n, |g y'| ≤ B₀ := fun y' ↦ by
    rw [← Real.norm_eq_abs]
    calc ‖fderiv ℝ w (C.graphPoint y') (chartDualNormal C y')‖
        ≤ ‖fderiv ℝ w (C.graphPoint y')‖ * ‖chartDualNormal C y'‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C₁ * L * h ^ (θ - 1)) * Ba :=
          mul_le_mul (hw_d1 _) (hdual_bd _) (norm_nonneg _) (by positivity)
      _ = B₀ := by dsimp [B₀, B₀_C]; ring
  have hg_fd_le : ∀ y' : Tang n, ‖fderiv ℝ g y'‖ ≤ B₁ := fun y' ↦ by
    let evalB : (Amb n →L[ℝ] ℝ) →L[ℝ] Amb n →L[ℝ] ℝ :=
      ContinuousLinearMap.id ℝ (Amb n →L[ℝ] ℝ)
    have hcomp_hfd := (hfdw_c1.differentiable one_ne_zero (C.graphPoint y')).hasFDerivAt.comp y'
      (hgraph_c2.differentiable (by norm_num) y').hasFDerivAt
    have ha_hfd := (hdual_c1.differentiable one_ne_zero y').hasFDerivAt
    have hg_hfd := (evalB.isBoundedBilinearMap.hasFDerivAt
      (fderiv ℝ w (C.graphPoint y'), chartDualNormal C y')).comp y' (hcomp_hfd.prodMk ha_hfd)
    have hfd_g : fderiv ℝ g y' = _ := hg_hfd.fderiv
    refine ContinuousLinearMap.opNorm_le_bound _ hB₁_val fun v ↦ ?_
    rw [hfd_g]
    simp only [comp_apply, ContinuousLinearMap.prod_apply, evalB,
      IsBoundedBilinearMap.deriv_apply, id_apply]
    have ht1 : ‖fderiv ℝ w (C.graphPoint y') (fderiv ℝ (chartDualNormal C) y' v)‖ ≤
        (Ba * C₁ * L * h ^ (θ - 1)) * ‖v‖ := by
      calc ‖fderiv ℝ w (C.graphPoint y') (fderiv ℝ (chartDualNormal C) y' v)‖
          ≤ ‖fderiv ℝ w (C.graphPoint y')‖ * ‖fderiv ℝ (chartDualNormal C) y' v‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (C₁ * L * h ^ (θ - 1)) * (Ba * ‖v‖) :=
            mul_le_mul (hw_d1 _)
              ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (hdual_fd_bd y') (norm_nonneg v)))
              (norm_nonneg _) (by positivity)
        _ = (Ba * C₁ * L * h ^ (θ - 1)) * ‖v‖ := by ring
    have ht2 : ‖fderiv ℝ (fderiv ℝ w) (C.graphPoint y') (fderiv ℝ C.graphPoint y' v)
          (chartDualNormal C y')‖ ≤ (Ba * Kg * C₂ * L * h ^ (θ - 2)) * ‖v‖ := by
      calc ‖fderiv ℝ (fderiv ℝ w) (C.graphPoint y') (fderiv ℝ C.graphPoint y' v)
              (chartDualNormal C y')‖
          ≤ ‖fderiv ℝ (fderiv ℝ w) (C.graphPoint y') (fderiv ℝ C.graphPoint y' v)‖ *
              ‖chartDualNormal C y'‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ w) (C.graphPoint y')‖ *
              ‖fderiv ℝ C.graphPoint y' v‖) * Ba :=
            mul_le_mul (ContinuousLinearMap.le_opNorm _ _) (hdual_bd y')
              (norm_nonneg _) (by positivity)
        _ ≤ ((C₂ * L * h ^ (θ - 2)) * (Kg * ‖v‖)) * Ba :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (hw_d2 _)
                ((ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_right (hgraph_fd_bd y') (norm_nonneg v)))
                (norm_nonneg _) (by positivity)) hBa_nn
        _ = (Ba * Kg * C₂ * L * h ^ (θ - 2)) * ‖v‖ := by ring
    have hpow := rpow_sub_one_le_sub_two (θ := θ) hh0 hh1
    calc ‖fderiv ℝ w (C.graphPoint y') (fderiv ℝ (chartDualNormal C) y' v) +
            fderiv ℝ (fderiv ℝ w) (C.graphPoint y') (fderiv ℝ C.graphPoint y' v)
              (chartDualNormal C y')‖
        ≤ ‖fderiv ℝ w (C.graphPoint y') (fderiv ℝ (chartDualNormal C) y' v)‖ +
            ‖fderiv ℝ (fderiv ℝ w) (C.graphPoint y') (fderiv ℝ C.graphPoint y' v)
              (chartDualNormal C y')‖ := norm_add_le _ _
      _ ≤ (Ba * C₁ * L * h ^ (θ - 1)) * ‖v‖ +
            (Ba * Kg * C₂ * L * h ^ (θ - 2)) * ‖v‖ := add_le_add ht1 ht2
      _ ≤ (Ba * C₁ * L * h ^ (θ - 2)) * ‖v‖ +
            (Ba * Kg * C₂ * L * h ^ (θ - 2)) * ‖v‖ :=
          add_le_add (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow (by positivity)) (norm_nonneg v)) le_rfl
      _ = B₁ * ‖v‖ := by dsimp [B₁, B₁_C]; ring
  -- Global $C^{2,\theta}$ regularity of `normalLift g`
  have hΦ_c2 : ContDiff ℝ 2 (normalLift g) :=
    normalLift_contDiff hθ0 hBg_nn hBg_nn hBg_nn hg_c1 hg_bd_abs hg_d1_raw hg_d2_raw
  obtain ⟨KΦ, hKΦ_nn, hΦ_d2_bd, hΦ_d2_hold⟩ :=
    exists_holder_fderiv_fderiv_normalLift hθ0 hBg_nn hBg_nn hBg_nn
      hg_c1 hg_bd_abs hg_d1_raw hg_d2_raw
  -- Pointwise Fréchet derivatives of `Φ_g`, `b_h`, and `corr`
  have hΦg_hfd : ∀ x : Amb n,
      HasFDerivAt Φ_g
        ((fderiv ℝ (normalLift g) (chartCoordMap C x)).comp (fderiv ℝ (chartCoordMap C) x)) x :=
    fun x ↦ (hΦ_c2.differentiable (by norm_num) (chartCoordMap C x)).hasFDerivAt.comp x
      (hcoord_c2.differentiable (by norm_num) x).hasFDerivAt
  have hbh_hfd : ∀ x : Amb n,
      HasFDerivAt b_h
        ((fderiv ℝ (oneDBump : ℝ → ℝ) (h⁻¹ * C.height x)).comp
          (h⁻¹ • fderiv ℝ C.height x)) x := fun x ↦
    ((oneDBump.contDiff (n := 1)).differentiable one_ne_zero _).hasFDerivAt.comp x
      ((hheight_c2.differentiable (by norm_num) x).hasFDerivAt.const_mul h⁻¹)
  have hprod_hfd : ∀ x : Amb n,
      HasFDerivAt (fun y ↦ b_h y * Φ_g y)
        (b_h x • fderiv ℝ Φ_g x + Φ_g x • fderiv ℝ b_h x) x := fun x ↦
    ((hbh_hfd x).differentiableAt.hasFDerivAt).fun_mul
      ((hΦg_hfd x).differentiableAt.hasFDerivAt)
  have hcorr_hfd : ∀ x : Amb n,
      HasFDerivAt corr
        (χ x • fderiv ℝ (fun y ↦ b_h y * Φ_g y) x +
          (b_h x * Φ_g x) • fderiv ℝ χ x) x :=
    fun x ↦ (((hχ_cd.of_le (by norm_num)).differentiable one_ne_zero x).hasFDerivAt).fun_mul
      ((hprod_hfd x).differentiableAt.hasFDerivAt)
  have hb_zero_of_gt : ∀ {y : Amb n}, h < |C.height y| → b_h y = 0 := by
    intro y hy
    refine oneDBump.zero_of_le_dist ?_
    rw [Real.dist_eq, sub_zero, abs_mul, abs_inv, abs_of_pos hh0]
    have h1 : 1 < h⁻¹ * |C.height y| := by
      calc (1 : ℝ) = h⁻¹ * h := (inv_mul_cancel₀ hh0.ne').symm
        _ < h⁻¹ * |C.height y| := mul_lt_mul_of_pos_left hy (inv_pos.mpr hh0)
    change (1 : ℝ) ≤ h⁻¹ * |C.height y|
    exact h1.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) `IsC2HolderOn θ K corr`
    intro K hKc hKv
    obtain ⟨hheight_c2h, hcoord_c2h⟩ := hchart_c2h K hKc hKv
    have hχ_c2h : IsC2HolderOn θ K χ :=
      IsC2HolderOn.of_contDiff3 hθ0 hθ1_le hKc hKv (hχ_cd.of_le (by norm_num))
    have hbh_c2h : IsC2HolderOn θ K b_h :=
      IsC2HolderOn.comp_global (Φ := (oneDBump : ℝ → ℝ)) (Ψ := fun x ↦ h⁻¹ * C.height x)
        hθ0 hθ1_le hKc hKv (oneDBump.contDiff (n := 2)) hKb2_nn hbump_d2 hbump_d2_hold
        (hheight_c2h.const_smul h⁻¹)
    have hΦg_c2h : IsC2HolderOn θ K Φ_g :=
      IsC2HolderOn.comp_global (Φ := normalLift g) (Ψ := chartCoordMap C)
        hθ0 hθ1_le hKc hKv hΦ_c2 hKΦ_nn hΦ_d2_bd hΦ_d2_hold hcoord_c2h
    exact hχ_c2h.mul hθ0 hθ1_le hKc hKv (hbh_c2h.mul hθ0 hθ1_le hKc hKv hΦg_c2h)
  · -- (2) $C^0$ bound $|corr x| \le A_C L h^\theta$
    intro x
    rcases le_or_gt |C.height x| h with hle | hgt
    · have hΦ_abs : |Φ_g x| ≤ B₀_C * L * h ^ θ := by
        calc |normalLift g (chartCoordMap C x)|
            ≤ |C.height x| * B₀ := abs_normalLift_le hg_abs_le (chartCoordMap C x)
          _ ≤ h * B₀ := mul_le_mul_of_nonneg_right hle hB₀_val
          _ = B₀_C * L * (h * h ^ (θ - 1)) := by dsimp [B₀]; ring
          _ = B₀_C * L * h ^ θ := by rw [mul_rpow_sub_one hh0]
      have hb_abs : |b_h x| ≤ 1 := by
        rw [abs_of_nonneg (oneDBump.nonneg' _)]
        exact oneDBump.le_one
      calc |χ x * (b_h x * Φ_g x)|
          = |χ x| * (|b_h x| * |Φ_g x|) := by rw [abs_mul, abs_mul]
        _ ≤ Kχ * (1 * (B₀_C * L * h ^ θ)) :=
            mul_le_mul (hχ_bd x).1
              (mul_le_mul hb_abs hΦ_abs (abs_nonneg _) zero_le_one)
              (by positivity) hKχ
        _ = A_C * L * h ^ θ := by dsimp [A_C]; ring
    · have h0 : corr x = 0 := by dsimp [corr]; rw [hb_zero_of_gt hgt, zero_mul, mul_zero]
      change |corr x| ≤ _
      rw [h0, abs_zero]
      positivity
  · -- (3) $C^1$ bound $\|D corr(x)\| \le B_C L h^{\theta - 1}$
    intro x
    rcases le_or_gt |C.height x| h with hle | hgt
    · have hΦ_abs : |Φ_g x| ≤ B₀_C * L * h ^ θ := by
        calc |normalLift g (chartCoordMap C x)|
            ≤ |C.height x| * B₀ := abs_normalLift_le hg_abs_le (chartCoordMap C x)
          _ ≤ h * B₀ := mul_le_mul_of_nonneg_right hle hB₀_val
          _ = B₀_C * L * (h * h ^ (θ - 1)) := by dsimp [B₀]; ring
          _ = B₀_C * L * h ^ θ := by rw [mul_rpow_sub_one hh0]
      have hb_abs : |b_h x| ≤ 1 := by
        rw [abs_of_nonneg (oneDBump.nonneg' _)]
        exact oneDBump.le_one
      have hΦg_fd :
          ‖fderiv ℝ Φ_g x‖ ≤ (B₀_C + 2 * B₁_C) * KΨ * L * h ^ (θ - 1) := by
        rw [(hΦg_hfd x).fderiv]
        have hnl_bd : ‖fderiv ℝ (normalLift g) (chartCoordMap C x)‖ ≤
            (B₀_C + 2 * B₁_C) * L * h ^ (θ - 1) := by
          calc ‖fderiv ℝ (normalLift g) (chartCoordMap C x)‖
              ≤ B₀ + 2 * |C.height x| * B₁ :=
                norm_fderiv_normalLift_le hB₀_val hB₁_val hg_c1 hg_abs_le hg_fd_le _
            _ ≤ B₀ + 2 * h * B₁ :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hle zero_le_two) hB₁_val)
            _ = B₀_C * L * h ^ (θ - 1) + 2 * B₁_C * L * (h * h ^ (θ - 2)) := by
                dsimp [B₀, B₁]; ring
            _ = (B₀_C + 2 * B₁_C) * L * h ^ (θ - 1) := by rw [mul_rpow_sub_two hh0]; ring
        calc ‖(fderiv ℝ (normalLift g) (chartCoordMap C x)).comp
                (fderiv ℝ (chartCoordMap C) x)‖
            ≤ ‖fderiv ℝ (normalLift g) (chartCoordMap C x)‖ *
                ‖fderiv ℝ (chartCoordMap C) x‖ := opNorm_comp_le _ _
          _ ≤ ((B₀_C + 2 * B₁_C) * L * h ^ (θ - 1)) * KΨ :=
              mul_le_mul hnl_bd (hcoord_fd_bd x) (norm_nonneg _) (by positivity)
          _ = (B₀_C + 2 * B₁_C) * KΨ * L * h ^ (θ - 1) := by ring
      have hbh_fd : ‖fderiv ℝ b_h x‖ ≤ Mb1 * h⁻¹ * KΨ := by
        rw [(hbh_hfd x).fderiv]
        calc ‖(fderiv ℝ (oneDBump : ℝ → ℝ) (h⁻¹ * C.height x)).comp
                (h⁻¹ • fderiv ℝ C.height x)‖
            ≤ ‖fderiv ℝ (oneDBump : ℝ → ℝ) (h⁻¹ * C.height x)‖ *
                ‖h⁻¹ • fderiv ℝ C.height x‖ := opNorm_comp_le _ _
          _ = ‖fderiv ℝ (oneDBump : ℝ → ℝ) (h⁻¹ * C.height x)‖ *
                (h⁻¹ * ‖fderiv ℝ C.height x‖) := by
              rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh0]
          _ ≤ Mb1 * (h⁻¹ * KΨ) :=
              mul_le_mul (hbump_d1 _)
                (mul_le_mul_of_nonneg_left (hheight_fd_bd x) (inv_nonneg.mpr hh0.le))
                (by positivity) hMb1_nn
          _ = Mb1 * h⁻¹ * KΨ := by ring
      have hprod_fd : ‖fderiv ℝ (fun y ↦ b_h y * Φ_g y) x‖ ≤
          ((B₀_C + 2 * B₁_C) * KΨ + B₀_C * Mb1 * KΨ) * L * h ^ (θ - 1) := by
        rw [(hprod_hfd x).fderiv]
        calc ‖b_h x • fderiv ℝ Φ_g x + Φ_g x • fderiv ℝ b_h x‖
            ≤ ‖b_h x • fderiv ℝ Φ_g x‖ +
                ‖Φ_g x • fderiv ℝ b_h x‖ := norm_add_le _ _
          _ = |b_h x| * ‖fderiv ℝ Φ_g x‖ + |Φ_g x| * ‖fderiv ℝ b_h x‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ 1 * ((B₀_C + 2 * B₁_C) * KΨ * L * h ^ (θ - 1)) +
                (B₀_C * L * h ^ θ) * (Mb1 * h⁻¹ * KΨ) :=
              add_le_add
                (mul_le_mul hb_abs hΦg_fd (norm_nonneg _) zero_le_one)
                (mul_le_mul hΦ_abs hbh_fd (norm_nonneg _) (by positivity))
          _ = (B₀_C + 2 * B₁_C) * KΨ * L * h ^ (θ - 1) +
                (B₀_C * Mb1 * KΨ * L) * (h⁻¹ * h ^ θ) := by ring
          _ = ((B₀_C + 2 * B₁_C) * KΨ + B₀_C * Mb1 * KΨ) * L * h ^ (θ - 1) := by
              rw [inv_mul_rpow hh0]; ring
      rw [(hcorr_hfd x).fderiv]
      have hpow_le := rpow_le_rpow_sub_one (θ := θ) hh0 hh1
      calc ‖χ x • fderiv ℝ (fun y ↦ b_h y * Φ_g y) x +
              (b_h x * Φ_g x) • fderiv ℝ χ x‖
          ≤ ‖χ x • fderiv ℝ (fun y ↦ b_h y * Φ_g y) x‖ +
              ‖(b_h x * Φ_g x) • fderiv ℝ χ x‖ := norm_add_le _ _
        _ = |χ x| * ‖fderiv ℝ (fun y ↦ b_h y * Φ_g y) x‖ +
              (|b_h x| * |Φ_g x|) * ‖fderiv ℝ χ x‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        _ ≤ Kχ * (((B₀_C + 2 * B₁_C) * KΨ + B₀_C * Mb1 * KΨ) * L * h ^ (θ - 1)) +
              (1 * (B₀_C * L * h ^ θ)) * Kχ :=
            add_le_add
              (mul_le_mul (hχ_bd x).1 hprod_fd (norm_nonneg _) hKχ)
              (mul_le_mul (mul_le_mul hb_abs hΦ_abs (abs_nonneg _) zero_le_one)
                (hχ_bd x).2 (norm_nonneg _) (by positivity))
        _ ≤ Kχ * (((B₀_C + 2 * B₁_C) * KΨ + B₀_C * Mb1 * KΨ) * L * h ^ (θ - 1)) +
              (B₀_C * L * h ^ (θ - 1)) * Kχ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right
              (by simpa [one_mul] using mul_le_mul_of_nonneg_left hpow_le (by positivity)) hKχ)
        _ = B_C * L * h ^ (θ - 1) := by dsimp [B_C]; ring
    · have hU_open : IsOpen {y : Amb n | h < |C.height y|} :=
        isOpen_lt continuous_const hheight_c2.continuous.abs
      have hev : corr =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        Filter.eventuallyEq_of_mem (hU_open.mem_nhds hgt) fun y hy ↦ by
          dsimp [corr]; rw [hb_zero_of_gt hy, zero_mul, mul_zero]
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
      positivity
  · -- (4) Exact boundary normal derivative on `D.boundarySet`
    intro x hx_bd
    by_cases hx_ball : x ∈ ball C.center (r₀ / 2)
    · have hx_r0 : x ∈ ball C.center r₀ :=
        ball_subset_ball (by linarith) hx_ball
      have hx_fr : x ∈ ball C.center r₀ ∩ frontier D.interiorSet := by
        refine ⟨hx_r0, ?_⟩
        rwa [← hD.boundarySet_eq]
      let y' : Tang n := tangentialCoord (C.toCoord x)
      have hprof_eq : verticalCoord (C.toCoord x) = C.profile y' := by
        rw [C.inter_ball_frontier_eq hmatch hr₀ hM, mem_ofPred_eq] at hx_fr
        exact hx_fr.2
      have hheight0 : C.height x = 0 := by
        rw [BoundaryGraphChart.height_apply, hprof_eq, sub_self]
      have hgraph_x : C.graphPoint y' = x := by
        rw [BoundaryGraphChart.graphPoint_apply, ← hprof_eq,
          euclideanSplitJoin_tangentialCoord_verticalCoord, C.fromCoord_toCoord]
      have hν_eq : D.outwardNormal x = C.unitOutwardNormal y' :=
        hD.outwardNormal_eq_unitOutwardNormal hr₀ hM C hprof_c2 hmatch ⟨hx_r0, hx_bd⟩
      have hcoord_x : chartCoordMap C x = (y', 0) := by
        dsimp [chartCoordMap]; rw [hheight0]
      have hΦ0 : Φ_g x = 0 := by
        dsimp [Φ_g]; rw [hcoord_x, normalLift_zero]
      have hb1 : b_h x = 1 := by
        dsimp [b_h]
        rw [hheight0, mul_zero]
        exact oneDBump.one_of_mem_closedBall (mem_closedBall_self oneDBump.rIn_pos.le)
      have hcorr_fd : fderiv ℝ corr x = χ x • fderiv ℝ Φ_g x := by
        rw [(hcorr_hfd x).fderiv, (hprod_hfd x).fderiv, hΦ0, hb1]
        simp
      have hsnd : (fderiv ℝ (chartCoordMap C) x (D.outwardNormal x)).2 =
          fderiv ℝ C.height x (D.outwardNormal x) := by
        have hcomp : HasFDerivAt C.height
            ((ContinuousLinearMap.snd ℝ (Tang n) ℝ).comp
              (fderiv ℝ (chartCoordMap C) x)) x :=
          (ContinuousLinearMap.snd ℝ (Tang n) ℝ).hasFDerivAt.comp x
            (hcoord_c2.differentiable (by norm_num) x).hasFDerivAt
        rw [hcomp.fderiv]; rfl
      have hΦg_dir : fderiv ℝ Φ_g x (D.outwardNormal x) =
          fderiv ℝ C.height x (D.outwardNormal x) * g y' := by
        rw [(hΦg_hfd x).fderiv, comp_apply, hcoord_x]
        have hf0 := fderiv_normalLift_zero hB₀_val hB₁_val hg_c1 hg_abs_le hg_fd_le y'
          (fderiv ℝ (chartCoordMap C) x (D.outwardNormal x)).1
          (fderiv ℝ (chartCoordMap C) x (D.outwardNormal x)).2
        rw [Prod.mk.eta] at hf0
        rw [hf0, hsnd]
      have hheight_dir : fderiv ℝ C.height x (D.outwardNormal x) = -‖C.inwardNormal y'‖ := by
        rw [← inner_gradient_eq_fderiv, C.gradient_height_eq hn (hprof_c2.of_le (by norm_num)) x,
          hν_eq]
        exact C.inner_inwardNormal_unitOutwardNormal hn y'
      have hN_pos : 0 < ‖C.inwardNormal y'‖ := C.norm_inwardNormal_pos hn y'
      have hN_eq : C.inwardNormal y' = -(‖C.inwardNormal y'‖ • D.outwardNormal x) := by
        rw [hν_eq, ← C.neg_inwardNormal_eq_smul_unitOutwardNormal hn y', neg_neg]
      have hfdw_N : fderiv ℝ w x (C.inwardNormal y') =
          -(‖C.inwardNormal y'‖ * fderiv ℝ w x (D.outwardNormal x)) := by
        conv_lhs => rw [hN_eq]
        rw [map_neg, map_smul, smul_eq_mul]
      have hg_val : g y' =
          -((‖C.inwardNormal y'‖ ^ 2)⁻¹ * (‖C.inwardNormal y'‖ *
            fderiv ℝ w x (D.outwardNormal x))) := by
        dsimp [g, chartDualNormal]
        rw [hgraph_x, real_inner_self_eq_norm_sq, map_smul, hfdw_N, smul_eq_mul]
        ring
      rw [hcorr_fd, smul_apply, smul_eq_mul, hΦg_dir, hheight_dir, hg_val]
      have hN_ne : ‖C.inwardNormal y'‖ ≠ 0 := hN_pos.ne'
      field_simp [hN_ne]
    · have hx_not : x ∉ tsupport χ := fun ht ↦ hx_ball (hχ_supp ht)
      have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hx_not
      have hχ_ev : χ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        Filter.eventuallyEq_of_mem ((isClosed_tsupport χ).isOpen_compl.mem_nhds hx_not)
          fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
      have hcorr_ev : corr =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        hχ_ev.mono fun y hy ↦ by dsimp [corr]; rw [hy, zero_mul]
      rw [hcorr_ev.fderiv_eq, fderiv_const_apply, zero_apply, hχ0, zero_mul]

end ChartRegularity

/-! ### Main Theorem Proof -/

section MainApproximation

/-- Pure-proof under standard Lean axioms of Neumann-compatible $C^{2,\delta}$ approximation of
nonnegative $C^\theta$
initial data on every smooth $C^{2,\theta}$ Neumann domain `D`. -/
theorem neumann_compatible_holder_approximation_proof {n : ℕ} {θ δ : ℝ}
    {D : GaussGreenBundle n} (hD : IsSmoothNeumannDomain θ D) (hδ0 : 0 < δ) (hδθ : δ < θ) :
    ∃ C_app : ℝ, 1 ≤ C_app ∧
      ∀ u₀ : EuclideanSpace ℝ (Fin n) → ℝ,
        MemSpatialHolder θ D.interiorSet u₀ →
        (∀ x ∈ closure D.interiorSet, 0 ≤ u₀ x) →
        ∃ u₀_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
          (∀ m : ℕ, MemSpatialC2Holder δ D.interiorSet (u₀_seq m)) ∧
          (∀ m : ℕ, ∀ x ∈ D.boundarySet,
            ⟪gradient (u₀_seq m) x, D.outwardNormal x⟫_ℝ = 0) ∧
          (∀ m : ℕ, ∀ x ∈ closure D.interiorSet,
            0 ≤ u₀_seq m x ∧ u₀_seq m x ≤ spatialC0Norm D.interiorSet u₀) ∧
          (∀ m : ℕ, spatialHolderNorm δ D.interiorSet (u₀_seq m) ≤
            C_app * spatialHolderNorm θ D.interiorSet u₀) ∧
          ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
            ∀ x ∈ closure D.interiorSet, |u₀_seq m x - u₀ x| < ε := by
  have hθ0 : 0 < θ := hD.theta_pos
  have hθ1 : θ < 1 := hD.theta_lt_one
  have hθ1_le : θ ≤ 1 := hθ1.le
  have hδ1 : δ < 1 := hδθ.trans hθ1
  obtain ⟨r₀, M, hck⟩ := hD.hasCkHolderBoundary
  obtain ⟨hr₀, hM, k, C, χ, Kχ, hKχ_nn, hC_c2, hC_bd, hC_hold, hC_match,
    hχ_cd, hχ_supp, hKχ, hχ_sum⟩ := exists_boundary_partition hD hck
  obtain ⟨C₁, C₂, hC₁, hC₂, hmoll⟩ := exists_spatialMollify_constants n
  have hchoose_corr : ∀ i : Fin k, ∃ Ai Bi : ℝ, 0 ≤ Ai ∧ 0 ≤ Bi ∧
      ∀ (L h : ℝ) (w : Amb n → ℝ), 0 ≤ L → 0 < h → h ≤ 1 →
        ContDiff ℝ (⊤ : ℕ∞) w →
        (∀ x, ‖fderiv ℝ w x‖ ≤ C₁ * L * h ^ (θ - 1)) →
        (∀ x, ‖fderiv ℝ (fderiv ℝ w) x‖ ≤ C₂ * L * h ^ (θ - 2)) →
        (∀ x y, ‖fderiv ℝ (fderiv ℝ w) x - fderiv ℝ (fderiv ℝ w) y‖ ≤
          (C₂ * L * h⁻¹ ^ 2) * ‖x - y‖ ^ θ) →
        let g : Tang n → ℝ :=
          fun y' ↦ fderiv ℝ w ((C i).graphPoint y') (chartDualNormal (C i) y')
        let corr : Amb n → ℝ := fun x ↦
          χ i x * (oneDBump (h⁻¹ * (C i).height x) * normalLift g (chartCoordMap (C i) x))
        (∀ K : Set (Amb n), IsCompact K → Convex ℝ K → IsC2HolderOn θ K corr) ∧
        (∀ x : Amb n, |corr x| ≤ Ai * L * h ^ θ) ∧
        (∀ x : Amb n, ‖fderiv ℝ corr x‖ ≤ Bi * L * h ^ (θ - 1)) ∧
        (∀ x ∈ D.boundarySet,
          fderiv ℝ corr x (D.outwardNormal x) = χ i x * fderiv ℝ w x (D.outwardNormal x)) :=
    fun i ↦ local_correction_bounds hD hr₀ hM hKχ_nn hC₁ hC₂ (C i) (hC_c2 i) (hC_bd i)
      (hC_hold i) (hC_match i) (χ i) (hχ_cd i) (hχ_supp i) (hKχ i)
  choose A B hA_nn hB_nn hcorr using hchoose_corr
  let A_tot : ℝ := ∑ i : Fin k, A i
  let B_tot : ℝ := ∑ i : Fin k, B i
  have hA_tot_nn : 0 ≤ A_tot := Finset.sum_nonneg fun i _ ↦ hA_nn i
  have hB_tot_nn : 0 ≤ B_tot := Finset.sum_nonneg fun i _ ↦ hB_nn i
  obtain ⟨R, hR_pos, hR_bd⟩ := hD.isBounded.closure.exists_pos_norm_le
  let K : Set (Amb n) := closedBall (0 : Amb n) R
  have hKc : IsCompact K := isCompact_closedBall 0 R
  have hKv : Convex ℝ K := convex_closedBall 0 R
  have hsubK : closure D.interiorSet ⊆ K := fun x hx ↦ by
    simpa [K, mem_closedBall, dist_zero_right] using hR_bd x hx
  let C_err : ℝ := 1 + A_tot
  let C_hold : ℝ := 1 + max B_tot (2 * A_tot)
  let C_mono : ℝ := max 1 ((2 * R) ^ (θ - δ))
  let C_app : ℝ := max 1 (1 + C_hold * C_mono)
  have hC_err_pos : 0 < C_err := by dsimp [C_err]; linarith
  have hC_hold_nn : 0 ≤ C_hold := by
    dsimp [C_hold]
    linarith [le_trans hB_tot_nn (le_max_left B_tot (2 * A_tot))]
  have hC_mono_nn : 0 ≤ C_mono := le_trans zero_le_one (le_max_left _ _)
  refine ⟨C_app, le_max_left _ _, fun u₀ hu₀ hu₀_nn ↦ ?_⟩
  let M₀ : ℝ := spatialC0Norm D.interiorSet u₀
  let L : ℝ := spatialHolderNorm θ D.interiorSet u₀
  have hM₀_nn : 0 ≤ M₀ := by
    dsimp [M₀]; rw [spatialC0Norm_apply]; exact ENNReal.toReal_nonneg
  have hL_nn : 0 ≤ L := by
    dsimp [L]; rw [spatialHolderNorm_apply]; exact ENNReal.toReal_nonneg
  obtain ⟨_, _, _, hu₀_lt⟩ := memSpatialHolder_iff.mp hu₀
  have hC0_lt : spatialC0ENorm D.interiorSet u₀ < ⊤ := by
    rw [spatialHolderENorm_apply] at hu₀_lt
    exact lt_of_le_of_lt le_self_add hu₀_lt
  have hM₀_le_L : M₀ ≤ L := by
    dsimp [M₀, L]
    rw [spatialC0Norm_apply, spatialHolderNorm_apply]
    refine ENNReal.toReal_mono hu₀_lt.ne ?_
    rw [spatialHolderENorm_apply]
    exact le_self_add
  have hu₀_le_M₀ : ∀ x ∈ closure D.interiorSet, u₀ x ≤ M₀ := fun x hx ↦
    (le_abs_self _).trans (abs_le_spatialC0Norm_of_lt_top hC0_lt hx)
  rcases hM₀_nn.eq_or_lt with hM₀_zero | hM₀_pos
  · -- Degenerate case $M_0 = 0$: $u_0 \equiv 0$ on $\overline{\Omega}$
    refine ⟨fun _ _ ↦ 0,
      fun _ ↦ MemSpatialC2Holder.of_contDiff hδ0 hδ1 hD.isBounded contDiff_const,
      fun _ x _ ↦ by rw [inner_gradient_eq_fderiv, fderiv_const_apply, zero_apply],
      fun _ _ _ ↦ ⟨le_rfl, hM₀_nn⟩, fun _ ↦ ?_,
      fun ε hε ↦ ⟨0, fun _ _ x hx ↦ ?_⟩⟩
    · have h0_norm : spatialHolderNorm δ D.interiorSet (fun _ ↦ 0) = 0 := by
        rw [spatialHolderNorm_apply, spatialHolderENorm_apply, spatialC0ENorm_apply]
        simp
      rw [h0_norm]
      exact mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hL_nn
    · have hu0 : u₀ x = 0 := le_antisymm (by linarith [hu₀_le_M₀ x hx]) (hu₀_nn x hx)
      simpa [hu0] using hε
  · -- Main case $M_0 > 0$: McShane extension + mollification + boundary normal lift + rescaling
    let u_ext : Amb n → ℝ := mcshaneHolderExt θ D.interiorSet u₀
    have hu_ext_eq : ∀ x ∈ closure D.interiorSet, u_ext x = u₀ x := fun x hx ↦
      mcshaneHolderExt_eq_of_mem hD.nonempty hu₀ hu₀_nn hx
    have hu_ext_bd : ∀ x : Amb n, 0 ≤ u_ext x ∧ u_ext x ≤ M₀ := fun x ↦
      mcshaneHolderExt_bounds hD.nonempty hu₀_nn x
    have hu_ext_hold : ∀ a b : Amb n, |u_ext a - u_ext b| ≤ L * ‖a - b‖ ^ θ := fun a b ↦
      abs_sub_mcshaneHolderExt_le hθ0 hθ1_le hD.nonempty hu₀_nn a b
    have hu_ext_cont : Continuous u_ext := by
      rw [continuous_iff_continuousAt]
      intro x
      rw [Metric.continuousAt_iff]
      intro ε hε
      rcases hL_nn.eq_or_lt with hL0 | hLpos
      · refine ⟨1, zero_lt_one, fun y _ ↦ ?_⟩
        rw [Real.dist_eq]
        have hle := hu_ext_hold y x
        rw [← hL0, zero_mul] at hle
        exact lt_of_le_of_lt hle hε
      · refine ⟨(ε / (2 * L)) ^ θ⁻¹,
          Real.rpow_pos_of_pos (by positivity) _, fun y hy ↦ ?_⟩
        rw [Real.dist_eq]
        rw [dist_eq_norm] at hy
        calc |u_ext y - u_ext x| ≤ L * ‖y - x‖ ^ θ := hu_ext_hold y x
          _ < L * ((ε / (2 * L)) ^ θ⁻¹) ^ θ :=
              mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (norm_nonneg _) hy hθ0) hLpos
          _ = L * (ε / (2 * L)) := by
              rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hθ0.ne', Real.rpow_one]
          _ = ε / 2 := by field_simp [hLpos.ne']
          _ < ε := half_lt_self hε
    let hseq : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
    have hh_pos : ∀ m : ℕ, 0 < hseq m := fun m ↦ by dsimp [hseq]; positivity
    have hh_le1 : ∀ m : ℕ, hseq m ≤ 1 := fun m ↦ by
      dsimp [hseq]
      exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])
    let wseq : ℕ → Amb n → ℝ := fun m ↦ spatialMollify (hseq m) u_ext
    let corrseq : ℕ → Fin k → Amb n → ℝ := fun m i x ↦
      χ i x * (oneDBump ((hseq m)⁻¹ * (C i).height x) *
        normalLift (fun y' ↦ fderiv ℝ (wseq m) ((C i).graphPoint y') (chartDualNormal (C i) y'))
          (chartCoordMap (C i) x))
    let Rseq : ℕ → Amb n → ℝ := fun m x ↦ ∑ i : Fin k, corrseq m i x
    let vseq : ℕ → Amb n → ℝ := fun m x ↦ wseq m x - Rseq m x
    let εseq : ℕ → ℝ := fun m ↦ C_err * L * (hseq m) ^ θ
    let αseq : ℕ → ℝ := fun m ↦ M₀ / (M₀ + 2 * εseq m)
    let u₀_seq : ℕ → Amb n → ℝ := fun m x ↦
      αseq m * vseq m x + (1 - αseq m) * (M₀ / 2)
    have hε_nn : ∀ m : ℕ, 0 ≤ εseq m := fun m ↦
      mul_nonneg (mul_nonneg hC_err_pos.le hL_nn) (Real.rpow_nonneg (hh_pos m).le θ)
    have hden_pos : ∀ m : ℕ, 0 < M₀ + 2 * εseq m := fun m ↦ by linarith [hε_nn m]
    have hα_pos : ∀ m : ℕ, 0 < αseq m := fun m ↦ div_pos hM₀_pos (hden_pos m)
    have hα_le1 : ∀ m : ℕ, αseq m ≤ 1 := fun m ↦
      (div_le_one (hden_pos m)).mpr (by linarith [hε_nn m])
    -- Collect per-step mollifier and correction properties
    have hm_props : ∀ m : ℕ,
        IsC2HolderOn θ K (vseq m) ∧
        (∀ x ∈ D.boundarySet, fderiv ℝ (vseq m) x (D.outwardNormal x) = 0) ∧
        (∀ x : Amb n, -εseq m ≤ vseq m x ∧ vseq m x ≤ M₀ + εseq m) ∧
        (∀ x ∈ closure D.interiorSet, |vseq m x - u₀ x| ≤ εseq m) ∧
        (∀ x y : Amb n, |vseq m x - vseq m y| ≤ C_hold * L * ‖x - y‖ ^ θ) := by
      intro m
      obtain ⟨hw_sm, hw_app, hw_hold, hw_d1, hw_d2, hw_d2h⟩ :=
        hmoll hθ0 hL_nn (hh_pos m) hu_ext_hold
      have hci : ∀ i : Fin k,
          IsC2HolderOn θ K (corrseq m i) ∧
          (∀ x : Amb n, |corrseq m i x| ≤ A i * L * (hseq m) ^ θ) ∧
          (∀ x : Amb n, ‖fderiv ℝ (corrseq m i) x‖ ≤ B i * L * (hseq m) ^ (θ - 1)) ∧
          (∀ x ∈ D.boundarySet,
            fderiv ℝ (corrseq m i) x (D.outwardNormal x) =
              χ i x * fderiv ℝ (wseq m) x (D.outwardNormal x)) := fun i ↦ by
        obtain ⟨h1, h2, h3, h4⟩ :=
          hcorr i L (hseq m) (wseq m) hL_nn (hh_pos m) (hh_le1 m) hw_sm hw_d1 hw_d2 hw_d2h
        exact ⟨h1 K hKc hKv, h2, h3, h4⟩
      have hR_c2h : IsC2HolderOn θ K (Rseq m) :=
        IsC2HolderOn.sum (s := Finset.univ) fun i _ ↦ (hci i).1
      have hw_c2h : IsC2HolderOn θ K (wseq m) :=
        IsC2HolderOn.of_contDiff3 hθ0 hθ1_le hKc hKv (hw_sm.of_le (by norm_num))
      have hv_c2h : IsC2HolderOn θ K (vseq m) := hw_c2h.sub hR_c2h
      have hR_c1 : ContDiff ℝ 1 (Rseq m) :=
        (isC2HolderOn_iff.mp hR_c2h).1.of_le (by norm_num)
      have hR_abs : ∀ x : Amb n, |Rseq m x| ≤ A_tot * L * (hseq m) ^ θ := fun x ↦ by
        calc |∑ i : Fin k, corrseq m i x|
            ≤ ∑ i : Fin k, |corrseq m i x| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin k, A i * L * (hseq m) ^ θ :=
              Finset.sum_le_sum fun i _ ↦ (hci i).2.1 x
          _ = A_tot * L * (hseq m) ^ θ := by
              dsimp [A_tot]; simp_rw [Finset.sum_mul]
      have hR_fd_eq : ∀ x : Amb n,
          fderiv ℝ (Rseq m) x = ∑ i : Fin k, fderiv ℝ (corrseq m i) x := fun x ↦
        (HasFDerivAt.fun_sum fun i _ ↦
          ((isC2HolderOn_iff.mp (hci i).1).1.differentiable (by norm_num) x).hasFDerivAt).fderiv
      have hR_fd_bd : ∀ x : Amb n,
          ‖fderiv ℝ (Rseq m) x‖ ≤ B_tot * L * (hseq m) ^ (θ - 1) := fun x ↦ by
        rw [hR_fd_eq x]
        calc ‖∑ i : Fin k, fderiv ℝ (corrseq m i) x‖
            ≤ ∑ i : Fin k, ‖fderiv ℝ (corrseq m i) x‖ := norm_sum_le _ _
          _ ≤ ∑ i : Fin k, B i * L * (hseq m) ^ (θ - 1) :=
              Finset.sum_le_sum fun i _ ↦ (hci i).2.2.1 x
          _ = B_tot * L * (hseq m) ^ (θ - 1) := by
              dsimp [B_tot]; simp_rw [Finset.sum_mul]
      have hR_hold : ∀ x y : Amb n,
          |Rseq m x - Rseq m y| ≤ (max B_tot (2 * A_tot) * L) * ‖x - y‖ ^ θ := fun x y ↦ by
        have hsc := abs_sub_le_of_c0_c1_scale hθ0 hθ1 (hh_pos m)
          (mul_nonneg hA_tot_nn hL_nn) (mul_nonneg hB_tot_nn hL_nn) hR_c1 hR_abs hR_fd_bd x y
        have hmax_eq : max (B_tot * L) (2 * (A_tot * L)) = max B_tot (2 * A_tot) * L := by
          rw [show 2 * (A_tot * L) = (2 * A_tot) * L by ring, max_mul_of_nonneg _ _ hL_nn]
        rwa [hmax_eq] at hsc
      refine ⟨hv_c2h, ?_, ?_, ?_, ?_⟩
      · intro x hx
        have hv_fd : fderiv ℝ (vseq m) x = fderiv ℝ (wseq m) x - fderiv ℝ (Rseq m) x :=
          (((hw_sm.of_le (by norm_num)).differentiable one_ne_zero x).hasFDerivAt.fun_sub
            (hR_c1.differentiable one_ne_zero x).hasFDerivAt).fderiv
        rw [hv_fd, sub_apply, hR_fd_eq x, sum_apply]
        have hsum_eq : ∑ i : Fin k, fderiv ℝ (corrseq m i) x (D.outwardNormal x) =
            (∑ i : Fin k, χ i x) * fderiv ℝ (wseq m) x (D.outwardNormal x) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ (hci i).2.2.2 x hx
        rw [hsum_eq, hχ_sum x (by rwa [← hD.boundarySet_eq]), one_mul, sub_self]
      · intro x
        have hw_rng := spatialMollify_mem_Icc (h := hseq m) hu_ext_cont hu_ext_bd x
        have hR_le_ε : |Rseq m x| ≤ εseq m := by
          refine (hR_abs x).trans ?_
          dsimp [εseq, C_err]
          nlinarith [mul_nonneg hL_nn (Real.rpow_nonneg (hh_pos m).le θ)]
        have hRb := abs_le.mp hR_le_ε
        exact ⟨by dsimp [vseq]; linarith [hw_rng.1, hRb.2],
          by dsimp [vseq]; linarith [hw_rng.2, hRb.1]⟩
      · intro x hx
        have hrew : vseq m x - u₀ x = (wseq m x - u_ext x) - Rseq m x := by
          dsimp [vseq]; rw [hu_ext_eq x hx]; ring
        rw [hrew]
        calc |(wseq m x - u_ext x) - Rseq m x|
            ≤ |wseq m x - u_ext x| + |Rseq m x| := abs_sub _ _
          _ ≤ L * (hseq m) ^ θ + A_tot * L * (hseq m) ^ θ := add_le_add (hw_app x) (hR_abs x)
          _ = εseq m := by dsimp [εseq, C_err]; ring
      · intro x y
        have hrew : vseq m x - vseq m y = (wseq m x - wseq m y) - (Rseq m x - Rseq m y) := by
          dsimp [vseq]; ring
        rw [hrew]
        calc |(wseq m x - wseq m y) - (Rseq m x - Rseq m y)|
            ≤ |wseq m x - wseq m y| + |Rseq m x - Rseq m y| := abs_sub _ _
          _ ≤ L * ‖x - y‖ ^ θ + (max B_tot (2 * A_tot) * L) * ‖x - y‖ ^ θ :=
              add_le_add (hw_hold x y) (hR_hold x y)
          _ = C_hold * L * ‖x - y‖ ^ θ := by dsimp [C_hold]; ring
    have hseq_rng : ∀ m : ℕ, ∀ x : Amb n, 0 ≤ u₀_seq m x ∧ u₀_seq m x ≤ M₀ := by
      intro m x
      obtain ⟨hv_lo, hv_hi⟩ := (hm_props m).2.2.1 x
      have h1m : 1 - αseq m = (2 * εseq m) / (M₀ + 2 * εseq m) := by
        dsimp [αseq]; have hd := (hden_pos m).ne'; field_simp [hd]; ring
      have hzero : αseq m * (-εseq m) + (1 - αseq m) * (M₀ / 2) = 0 := by
        rw [h1m]; dsimp [αseq]; have hd := (hden_pos m).ne'; field_simp [hd]; ring
      have htop : αseq m * (M₀ + εseq m) + (1 - αseq m) * (M₀ / 2) = M₀ := by
        rw [h1m]; dsimp [αseq]; have hd := (hden_pos m).ne'; field_simp [hd]; ring
      have hlo := mul_le_mul_of_nonneg_left hv_lo (hα_pos m).le
      have hhi := mul_le_mul_of_nonneg_left hv_hi (hα_pos m).le
      exact ⟨by dsimp [u₀_seq]; linarith, by dsimp [u₀_seq]; linarith⟩
    refine ⟨u₀_seq, ?_, ?_, fun m x _ ↦ hseq_rng m x, ?_, ?_⟩
    · -- (1) `MemSpatialC2Holder δ D.interiorSet (u₀_seq m)`
      intro m
      have hu_c2h : IsC2HolderOn θ K (u₀_seq m) :=
        ((hm_props m).1.const_smul (αseq m)).add
          (IsC2HolderOn.of_contDiff3 hθ0 hθ1_le hKc hKv contDiff_const)
      exact (memSpatialC2Holder_of_isC2HolderOn hθ0 hθ1 hD.isBounded
        (hu_c2h.mono hsubK)).mono_exponent hδ0 hδθ.le hD.isBounded
    · -- (2) Neumann boundary condition
      intro m x hx
      rw [inner_gradient_eq_fderiv]
      have hfd : fderiv ℝ (u₀_seq m) x = αseq m • fderiv ℝ (vseq m) x := by
        have hv_c2 := (isC2HolderOn_iff.mp (hm_props m).1).1
        exact (((hv_c2.differentiable (by norm_num) x).hasFDerivAt.const_mul
          (αseq m)).add_const _).fderiv
      rw [hfd, smul_apply, (hm_props m).2.1 x hx, smul_zero]
    · -- (4) Uniform $C^\delta$ norm bound
      intro m
      have hC0_le : spatialC0ENorm D.interiorSet (u₀_seq m) ≤ ENNReal.ofReal L := by
        rw [spatialC0ENorm_apply]
        refine iSup₂_le fun x _ ↦ ENNReal.ofReal_le_ofReal ?_
        rw [abs_of_nonneg (hseq_rng m x).1]
        exact (hseq_rng m x).2.trans hM₀_le_L
      have hsemi_le :
          (⨆ x ∈ closure D.interiorSet, ⨆ y ∈ closure D.interiorSet \ {x},
            ENNReal.ofReal (|u₀_seq m x - u₀_seq m y| / ‖x - y‖ ^ δ)) ≤
            ENNReal.ofReal (C_hold * C_mono * L) := by
        refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
        have hne : x ≠ y := fun h ↦ hy.2 h.symm
        have hxy_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hne
        have hxy_diam : ‖x - y‖ ≤ 2 * R := by
          linarith [norm_sub_le x y, hR_bd x hx, hR_bd y hy.1]
        have hdiff_eq : u₀_seq m x - u₀_seq m y = αseq m * (vseq m x - vseq m y) := by
          dsimp [u₀_seq]; ring
        have hdiff_le : |u₀_seq m x - u₀_seq m y| ≤ C_hold * L * ‖x - y‖ ^ θ := by
          rw [hdiff_eq, abs_mul, abs_of_pos (hα_pos m)]
          calc αseq m * |vseq m x - vseq m y|
              ≤ 1 * (C_hold * L * ‖x - y‖ ^ θ) :=
                mul_le_mul (hα_le1 m) ((hm_props m).2.2.2.2 x y) (abs_nonneg _) zero_le_one
            _ = C_hold * L * ‖x - y‖ ^ θ := one_mul _
        refine (div_le_iff₀ (Real.rpow_pos_of_pos hxy_pos δ)).mpr ?_
        calc |u₀_seq m x - u₀_seq m y|
            ≤ C_hold * L * ‖x - y‖ ^ θ := hdiff_le
          _ ≤ C_hold * L * (C_mono * ‖x - y‖ ^ δ) :=
              mul_le_mul_of_nonneg_left
                (rpow_le_max_mul_rpow hxy_pos hxy_diam hδθ.le) (mul_nonneg hC_hold_nn hL_nn)
          _ = C_hold * C_mono * L * ‖x - y‖ ^ δ := by ring
      have henorm_le :
          spatialHolderENorm δ D.interiorSet (u₀_seq m) ≤ ENNReal.ofReal (C_app * L) := by
        rw [spatialHolderENorm_apply]
        calc spatialC0ENorm D.interiorSet (u₀_seq m) +
              ⨆ x ∈ closure D.interiorSet, ⨆ y ∈ closure D.interiorSet \ {x},
                ENNReal.ofReal (|u₀_seq m x - u₀_seq m y| / ‖x - y‖ ^ δ)
            ≤ ENNReal.ofReal L + ENNReal.ofReal (C_hold * C_mono * L) :=
              add_le_add hC0_le hsemi_le
          _ = ENNReal.ofReal ((1 + C_hold * C_mono) * L) := by
              rw [← ENNReal.ofReal_add hL_nn (by positivity)]
              congr 1; ring
          _ ≤ ENNReal.ofReal (C_app * L) :=
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hL_nn)
      rw [spatialHolderNorm_apply]
      calc (spatialHolderENorm δ D.interiorSet (u₀_seq m)).toReal
          ≤ (ENNReal.ofReal (C_app * L)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top henorm_le
        _ = C_app * L := ENNReal.toReal_ofReal (mul_nonneg (le_trans zero_le_one (le_max_left _ _))
            hL_nn)
    · -- (5) Uniform convergence on $\overline{\Omega}$
      intro ε hε
      have herr_bound : ∀ m : ℕ, ∀ x ∈ closure D.interiorSet,
          |u₀_seq m x - u₀ x| ≤ 2 * εseq m := by
        intro m x hx
        have hsplit : u₀_seq m x - u₀ x =
            αseq m * (vseq m x - u₀ x) + (1 - αseq m) * (M₀ / 2 - u₀ x) := by
          dsimp [u₀_seq]; ring
        have h1m : 1 - αseq m = (2 * εseq m) / (M₀ + 2 * εseq m) := by
          dsimp [αseq]; have hd := (hden_pos m).ne'; field_simp [hd]; ring
        have h1m_le : 1 - αseq m ≤ (2 * εseq m) / M₀ := by
          rw [h1m]
          exact div_le_div_of_nonneg_left (by linarith [hε_nn m]) hM₀_pos
            (by linarith [hε_nn m])
        have hmid_le : |M₀ / 2 - u₀ x| ≤ M₀ / 2 :=
          abs_le.mpr ⟨by linarith [hu₀_le_M₀ x hx], by linarith [hu₀_nn x hx]⟩
        have h1m_nn : 0 ≤ 1 - αseq m := sub_nonneg.mpr (hα_le1 m)
        rw [hsplit]
        calc |αseq m * (vseq m x - u₀ x) + (1 - αseq m) * (M₀ / 2 - u₀ x)|
            ≤ |αseq m * (vseq m x - u₀ x)| +
                |(1 - αseq m) * (M₀ / 2 - u₀ x)| := abs_add_le _ _
          _ = αseq m * |vseq m x - u₀ x| + (1 - αseq m) * |M₀ / 2 - u₀ x| := by
              rw [abs_mul, abs_mul, abs_of_pos (hα_pos m), abs_of_nonneg h1m_nn]
          _ ≤ 1 * εseq m + ((2 * εseq m) / M₀) * (M₀ / 2) :=
              add_le_add (mul_le_mul (hα_le1 m) ((hm_props m).2.2.2.1 x hx) (abs_nonneg _)
                  zero_le_one)
                (mul_le_mul h1m_le hmid_le (abs_nonneg _) (by positivity))
          _ = 2 * εseq m := by field_simp [hM₀_pos.ne']; ring
      have hL_pos : 0 < L := lt_of_lt_of_le hM₀_pos hM₀_le_L
      obtain ⟨N, hN⟩ := exists_nat_gt ((2 * C_err * L / ε) ^ θ⁻¹)
      refine ⟨N, fun m hm x hx ↦ (herr_bound m x hx).trans_lt ?_⟩
      have hm_gt : (2 * C_err * L / ε) ^ θ⁻¹ < (m : ℝ) + 1 := by
        have hmN : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        linarith
      have hpow_gt : 2 * C_err * L / ε < ((m : ℝ) + 1) ^ θ := by
        have hbase_nn : 0 ≤ (2 * C_err * L / ε) ^ θ⁻¹ := Real.rpow_nonneg (by positivity) _
        have hlt := Real.rpow_lt_rpow hbase_nn hm_gt hθ0
        rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hθ0.ne', Real.rpow_one] at hlt
        exact hlt
      have hm_pos : 0 < (m : ℝ) + 1 := by positivity
      have hdiv_pow : (hseq m) ^ θ = (((m : ℝ) + 1) ^ θ)⁻¹ := by
        dsimp [hseq]
        rw [one_div, Real.inv_rpow hm_pos.le]
      have hden_pow_pos : 0 < ((m : ℝ) + 1) ^ θ := Real.rpow_pos_of_pos hm_pos θ
      dsimp [εseq]
      rw [hdiv_pow]
      have hmul := mul_lt_mul_of_pos_right hpow_gt hε
      rw [div_mul_cancel₀ _ hε.ne'] at hmul
      calc 2 * (C_err * L * (((m : ℝ) + 1) ^ θ)⁻¹)
          = (2 * C_err * L) / ((m : ℝ) + 1) ^ θ := by ring
        _ < ε := (div_lt_iff₀ hden_pow_pos).mpr (by linarith)

end MainApproximation

end TauCeti.PDE

end
