module

public import PaperLib.Analysis.ParabolicEllipticSchauder.HolderHierarchy
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.PDE.Regularity.Classical
import TauCeti.Analysis.Sobolev.W1p.ChainRule

/-!
# Weak Screened Neumann Solutions, Global $L^\infty$ Bounds, and Boundary Measure Positivity

This module constructs weak $H^1(\Omega)$ solutions of the screened homogeneous Neumann problem
$-\Delta u + \lambda u = g$ in $\Omega$ ($\lambda > 0$) on smooth bounded $C^{2,\theta}$ Neumann
domains via Lax--Milgram, establishes the global $L^\infty(\Omega)$ bound
$\|u\|_{L^\infty(\Omega)} \le \|g\|_{C^\theta(\overline{\Omega})} / \lambda$ by positive-part
truncation, proves positivity of the Gauss--Green boundary measure on open boundary patches, and
shows that any $C^2(\mathbb{R}^n)$ representative of a weak solution is a classical screened
Neumann solution.

## Main declarations

* `TauCeti.PDE.IsWeakScreenedNeumannSolution`: weak $H^1(\Omega)$ screened Neumann formulation.
* `TauCeti.PDE.ae_abs_value_le_of_isWeakScreenedNeumannSolution`: global $L^\infty$ maximum bound
  via `W1p.posPartAbove`.
* `TauCeti.PDE.exists_isWeakScreenedNeumannSolution`: Lax--Milgram existence with quantitative
  $H^1(\Omega)$ and $L^\infty(\Omega)$ estimates.
* `TauCeti.PDE.measurePreserving_euclideanSplitJoin`: volume-preserving coordinate splitting
  $\mathbb{R}^{n-1} \times \mathbb{R} \to \mathbb{R}^n$.
* `TauCeti.PDE.boundaryMeasure_inter_pos_of_isOpen`: positivity of `D.boundaryMeasure` on every
  nonempty open boundary patch.
* `TauCeti.PDE.isClassicalScreenedNeumannSolution_of_contDiff_ae_eq`: any $C^2(\mathbb{R}^n)$
  representative of a weak screened Neumann solution is a classical screened Neumann solution.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Laplacian Matrix Topology

namespace TauCeti.PDE

/-! ### Weak Screened Neumann Formulation and Lax--Milgram Existence -/

section WeakExistence

variable {n : ℕ}

private noncomputable local instance instNormedAddCommGroupW1pLocal
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} :
    NormedAddCommGroup (W1p volume Ω 2) := inferInstance

private noncomputable local instance instInnerProductSpaceW1pLocal
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} :
    InnerProductSpace ℝ (W1p volume Ω 2) := inferInstance

/-- Weak $H^1(\Omega)$ formulation of the screened homogeneous Neumann problem
$-\Delta u + \lambda u = g$ in $\Omega$, $\partial_\nu u = 0$ on $\partial\Omega$:
for every test function $v \in H^1(\Omega)$,
$\int_\Omega (\langle \nabla u, \nabla v \rangle + \lambda u v)\,dx = \int_\Omega g v\,dx$. -/
def IsWeakScreenedNeumannSolution {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (lam : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ) (u : W1p volume Ω 2) : Prop :=
  ∀ v : W1p volume Ω 2,
    energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 (fun _ ↦ lam) u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), g x * W1p.value v x

/-- Characterization of `IsWeakScreenedNeumannSolution`. -/
@[simp] theorem isWeakScreenedNeumannSolution_iff {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {lam : ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ} {u : W1p volume Ω 2} :
    IsWeakScreenedNeumannSolution lam g u ↔
      ∀ v : W1p volume Ω 2,
        energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 (fun _ ↦ lam) u v =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), g x * W1p.value v x := Iff.rfl

private lemma memLp_energyIntegrand_screened {Ω : Opens (EuclideanSpace ℝ (Fin n))} (lam : ℝ) :
    MemLp (fun _ : EuclideanSpace ℝ (Fin n) ↦
      energyIntegrand (1 : Matrix (Fin n) (Fin n) ℝ) 0 lam) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  memLp_top_const _

private lemma energyFormH1_screened_eq_setIntegral {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (lam : ℝ) (u v : W1p volume Ω 2) :
    energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 (fun _ ↦ lam) u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (W1p.gradient v x ⬝ᵥ W1p.gradient u x + lam * W1p.value u x * W1p.value v x) := by
  rw [energyFormH1_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp

private lemma energyFormH1_screened_self {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (lam : ℝ) (u : W1p volume Ω 2) :
    energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 (fun _ ↦ lam) u u =
      ‖W1p.gradient u‖ ^ 2 + lam * ‖W1p.value u‖ ^ 2 := by
  rw [energyFormH1_def]
  have h1 : Integrable (fun x ↦ ‖W1p.gradient u x‖ ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (Lp.memLp (W1p.gradient u)).norm.integrable_sq
  have h2 : Integrable (fun x ↦ lam * (W1p.value u x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
    have hv : Integrable (fun x ↦ (W1p.value u x) ^ 2)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
      have h := (memLp_two_iff_integrable_sq_norm
        (Lp.memLp (W1p.value u)).aestronglyMeasurable).1 (Lp.memLp (W1p.value u))
      exact h.congr (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
    exact hv.const_mul lam
  calc ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        energyIntegrand (1 : Matrix (Fin n) (Fin n) ℝ) 0 lam (jetField u x) (jetField u x)
      = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (‖W1p.gradient u x‖ ^ 2 + lam * (W1p.value u x) ^ 2) := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simpa [jetField_apply] using energyIntegrand_one_zero_mass_self lam (jetField u x)
    _ = (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖W1p.gradient u x‖ ^ 2) +
          lam * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (W1p.value u x) ^ 2 := by
        rw [integral_add h1 h2, integral_const_mul]
    _ = ‖W1p.gradient u‖ ^ 2 + lam * ‖W1p.value u‖ ^ 2 := by
        rw [W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
          W1p.integral_value_sq_eq_norm_value_sq]

private lemma isCoercive_energyFormH1L_screened {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {lam : ℝ} (hlam : 0 < lam) :
    IsCoercive (energyFormH1L (mu := volume) (Omega := Ω)
      (a := fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) (b := 0) (c := fun _ ↦ lam)
      (memLp_energyIntegrand_screened lam)) := by
  refine ⟨min 1 lam, lt_min zero_lt_one hlam, fun u ↦ ?_⟩
  rw [energyFormH1L_apply, energyFormH1_screened_self]
  have hsq := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u
  have h1 : min 1 lam * ‖W1p.gradient u‖ ^ 2 ≤ 1 * ‖W1p.gradient u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left 1 lam) (sq_nonneg _)
  have h2 : min 1 lam * ‖W1p.value u‖ ^ 2 ≤ lam * ‖W1p.value u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right 1 lam) (sq_nonneg _)
  have hexp : min 1 lam * ‖u‖ * ‖u‖ =
      min 1 lam * ‖W1p.value u‖ ^ 2 + min 1 lam * ‖W1p.gradient u‖ ^ 2 := by
    calc min 1 lam * ‖u‖ * ‖u‖ = min 1 lam * ‖u‖ ^ 2 := by ring
      _ = min 1 lam * (‖W1p.value u‖ ^ 2 + ‖W1p.gradient u‖ ^ 2) := by rw [hsq]
      _ = min 1 lam * ‖W1p.value u‖ ^ 2 + min 1 lam * ‖W1p.gradient u‖ ^ 2 := by ring
  linarith [hexp, h1, h2]

private lemma ae_le_div_of_isWeakScreenedNeumannSolution
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {lam M : ℝ} (hlam : 0 < lam) (hM : 0 ≤ M)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {u : W1p volume Ω 2}
    (hg_int : MemLp g 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hg_le : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), g x ≤ M)
    (hu : IsWeakScreenedNeumannSolution lam g u) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      W1p.value u x ≤ M / lam := by
  set K : ℝ := M / lam
  have hK : 0 ≤ K := div_nonneg hM hlam.le
  set w : W1p volume Ω 2 := W1p.posPartAbove ENNReal.ofNat_ne_top hK u
  have hweak := hu w
  rw [energyFormH1_screened_eq_setIntegral] at hweak
  have hmem_gw : Integrable (fun x ↦ g x * W1p.value w x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    hg_int.integrable_mul (Lp.memLp (W1p.value w))
  have hmem_lhs : Integrable
      (fun x ↦ W1p.gradient w x ⬝ᵥ W1p.gradient u x + lam * W1p.value u x * W1p.value w x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
    have h1 := integrable_energyIntegrand_jetField
      (memLp_energyIntegrand_screened (Ω := Ω) lam) u w
    exact h1.congr (Eventually.of_forall fun x ↦ by simp [jetField_apply])
  have hmem_wsq : Integrable (fun x ↦ lam * (W1p.value w x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
    have h := (memLp_two_iff_integrable_sq_norm
      (Lp.memLp (W1p.value w)).aestronglyMeasurable).1 (Lp.memLp (W1p.value w))
    exact (h.congr (Eventually.of_forall fun x ↦ by
      simp [Real.norm_eq_abs, sq_abs])).const_mul lam
  have hmono : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      lam * (W1p.value w x) ^ 2 ≤
        (W1p.gradient w x ⬝ᵥ W1p.gradient u x + lam * W1p.value u x * W1p.value w x) -
          g x * W1p.value w x := by
    filter_upwards [W1p.value_posPartAbove_ae ENNReal.ofNat_ne_top hK u,
      W1p.gradient_posPartAbove_ae ENNReal.ofNat_ne_top hK u, hg_le] with x hvw hgw hgx
    rw [hvw, hgw]
    by_cases hgt : K < W1p.value u x
    · have hpos : 0 < W1p.value u x - K := sub_pos.mpr hgt
      rw [max_eq_left hpos.le, indicator_of_mem hgt]
      have hdot : 0 ≤ W1p.gradient u x ⬝ᵥ W1p.gradient u x := by
        have h := real_inner_self_nonneg (x := W1p.gradient u x)
        rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
      have hlamK : lam * K = M := mul_div_cancel₀ M hlam.ne'
      nlinarith
    · have hle : W1p.value u x - K ≤ 0 := sub_nonpos.mpr (le_of_not_gt hgt)
      rw [max_eq_right hle, indicator_of_notMem hgt]
      simp
  have hint_le : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      lam * (W1p.value w x) ^ 2 ≤ 0 := by
    calc ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), lam * (W1p.value w x) ^ 2
        ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            ((W1p.gradient w x ⬝ᵥ W1p.gradient u x + lam * W1p.value u x * W1p.value w x) -
              g x * W1p.value w x) :=
          integral_mono_ae hmem_wsq (hmem_lhs.sub hmem_gw) hmono
      _ = (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            (W1p.gradient w x ⬝ᵥ W1p.gradient u x + lam * W1p.value u x * W1p.value w x)) -
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), g x * W1p.value w x :=
          integral_sub hmem_lhs hmem_gw
      _ = 0 := sub_eq_zero.mpr hweak
  rw [integral_const_mul, W1p.integral_value_sq_eq_norm_value_sq] at hint_le
  have hnorm0 : ‖W1p.value w‖ = 0 := by
    have hsq0 : ‖W1p.value w‖ ^ 2 ≤ 0 := by nlinarith
    have hsq_eq : ‖W1p.value w‖ ^ 2 = 0 := le_antisymm hsq0 (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq_eq
  have hw0 : W1p.value w = 0 := norm_eq_zero.mp hnorm0
  filter_upwards [W1p.value_posPartAbove_ae ENNReal.ofNat_ne_top hK u,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))] with x hvw hz
  rw [hw0] at hvw
  have hmax : max (W1p.value u x - K) 0 = 0 := hvw.symm.trans hz
  linarith [le_max_left (W1p.value u x - K) 0]

/-- Global $L^\infty(\Omega)$ bound for weak screened Neumann solutions: if $|g| \le M$ a.e. on
$\Omega$ and $\lambda > 0$, then $|u| \le M / \lambda$ a.e. on $\Omega$. -/
theorem ae_abs_value_le_of_isWeakScreenedNeumannSolution
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {lam M : ℝ} (hlam : 0 < lam) (hM : 0 ≤ M)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {u : W1p volume Ω 2}
    (hg_int : MemLp g 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hg_abs : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), |g x| ≤ M)
    (hu : IsWeakScreenedNeumannSolution lam g u) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      |W1p.value u x| ≤ M / lam := by
  have hpos := ae_le_div_of_isWeakScreenedNeumannSolution hlam hM hg_int
    (hg_abs.mono fun x hx ↦ (le_abs_self _).trans hx) hu
  have hneg_sol : IsWeakScreenedNeumannSolution lam (-g) (-u) := by
    intro v
    rw [energyFormH1_neg_left, hu v, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp
  have hneg := ae_le_div_of_isWeakScreenedNeumannSolution hlam hM hg_int.neg
    (hg_abs.mono fun x hx ↦ by simpa using (neg_le_abs (g x)).trans hx) hneg_sol
  filter_upwards [hpos, hneg, W1p.value_neg_ae u] with x h1 h2 hvn
  rw [hvn, Pi.neg_apply] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- Existence of a weak screened Neumann solution $u \in H^1(\Omega)$ for every
$g \in C^\theta(\overline{\Omega})$ on a smooth Neumann domain $D$ with $\lambda > 0$,
together with explicit $H^1(\Omega)$ and $L^\infty(\Omega)$ bounds linear in
$\|g\|_{C^\theta(\overline{\Omega})}$. -/
theorem exists_isWeakScreenedNeumannSolution {θ lam : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) (hlam : 0 < lam)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : MemSpatialHolder θ D.interiorSet g) :
    ∃ u : W1p volume ⟨D.interiorSet, hD.isOpen⟩ 2,
      IsWeakScreenedNeumannSolution lam g u ∧
      ‖u‖ ≤ (min 1 lam)⁻¹ * Real.sqrt (volume D.interiorSet).toReal *
        spatialHolderNorm θ D.interiorSet g ∧
      ∀ᵐ x ∂volume.restrict D.interiorSet,
        |W1p.value u x| ≤ spatialHolderNorm θ D.interiorSet g / lam := by
  let Ω : Opens (EuclideanSpace ℝ (Fin n)) := ⟨D.interiorSet, hD.isOpen⟩
  have hvol_lt : volume D.interiorSet < ⊤ := hD.isBounded.measure_lt_top
  have hg_cont : ContinuousOn g (closure D.interiorSet) := (memSpatialHolder_iff.mp hg).2.2.1
  have hg_memLp : MemLp g 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    hg_cont.memLp_restrict_of_subset_isCompact hD.isBounded.isCompact_closure
      hD.isOpen.measurableSet subset_closure 2
  set gL2 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := hg_memLp.toLp g
  let ell : StrongDual ℝ (W1p volume Ω 2) := (innerSL ℝ gL2).comp W1p.valueL
  have hcoer := isCoercive_energyFormH1L_screened (Ω := Ω) hlam
  let u : W1p volume Ω 2 := hcoer.solutionOfFunctional ell
  have hu_eq : IsWeakScreenedNeumannSolution lam g u := by
    intro v
    have h := hcoer.apply_solutionOfFunctional_eq ell v
    rw [energyFormH1L_apply] at h
    rw [h]
    simp only [ell, ContinuousLinearMap.comp_apply, innerSL_apply_apply, W1p.valueL_apply]
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg_memLp.coeFn_toLp] with x hgx
    have hgx' : gL2 x = g x := hgx
    rw [hgx']
    simp [RCLike.inner_apply, mul_comm]
  have hM_nn : 0 ≤ spatialHolderNorm θ D.interiorSet g := by
    rw [spatialHolderNorm_apply]; exact ENNReal.toReal_nonneg
  have hg_abs : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      |g x| ≤ spatialHolderNorm θ D.interiorSet g := by
    filter_upwards [ae_restrict_mem hD.isOpen.measurableSet] with x hx
    exact abs_le_spatialHolderNorm hg (subset_closure hx)
  have hgL2_norm : ‖gL2‖ ≤
      Real.sqrt (volume D.interiorSet).toReal * spatialHolderNorm θ D.interiorSet g := by
    have hnorm_sq : ‖gL2‖ ^ 2 = ∫ x in D.interiorSet, ‖gL2 x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq gL2, L2.inner_def]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp [Real.norm_eq_abs, sq]
    have hsq : ‖gL2‖ ^ 2 ≤ (volume D.interiorSet).toReal *
        (spatialHolderNorm θ D.interiorSet g) ^ 2 := by
      rw [hnorm_sq]
      have h1 : Integrable (fun x ↦ ‖gL2 x‖ ^ 2) (volume.restrict D.interiorSet) :=
        (memLp_two_iff_integrable_sq_norm (Lp.memLp gL2).aestronglyMeasurable).1 (Lp.memLp gL2)
      have h2 : Integrable (fun _ : EuclideanSpace ℝ (Fin n) ↦
          (spatialHolderNorm θ D.interiorSet g) ^ 2) (volume.restrict D.interiorSet) :=
        integrable_const_iff.mpr (Or.inr ⟨by rw [Measure.restrict_apply_univ]; exact hvol_lt⟩)
      calc ∫ x in D.interiorSet, ‖gL2 x‖ ^ 2
          ≤ ∫ _ in D.interiorSet, (spatialHolderNorm θ D.interiorSet g) ^ 2 := by
            refine integral_mono_ae h1 h2 ?_
            filter_upwards [hg_memLp.coeFn_toLp, hg_abs] with x hgx hle
            have hgx' : gL2 x = g x := hgx
            rw [hgx', Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hle 2
        _ = (volume D.interiorSet).toReal * (spatialHolderNorm θ D.interiorSet g) ^ 2 := by
            simp [Measure.real]
    have h_rhs_nn : 0 ≤ Real.sqrt (volume D.interiorSet).toReal *
        spatialHolderNorm θ D.interiorSet g := mul_nonneg (Real.sqrt_nonneg _) hM_nn
    rw [← sq_le_sq₀ (norm_nonneg gL2) h_rhs_nn, mul_pow,
      Real.sq_sqrt ENNReal.toReal_nonneg]
    exact hsq
  have hu_norm : ‖u‖ ≤ (min 1 lam)⁻¹ * Real.sqrt (volume D.interiorSet).toReal *
      spatialHolderNorm θ D.interiorSet g := by
    have hmin_pos : 0 < min 1 lam := lt_min zero_lt_one hlam
    have hdiag := hcoer.apply_solutionOfFunctional_eq ell u
    rw [energyFormH1L_apply, energyFormH1_screened_self] at hdiag
    have hsq := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u
    have hlow : min 1 lam * ‖u‖ ^ 2 ≤ ‖gL2‖ * ‖u‖ := by
      have h1 : min 1 lam * ‖W1p.gradient u‖ ^ 2 ≤ 1 * ‖W1p.gradient u‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_left 1 lam) (sq_nonneg _)
      have h2 : min 1 lam * ‖W1p.value u‖ ^ 2 ≤ lam * ‖W1p.value u‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_right 1 lam) (sq_nonneg _)
      have h3 : ell u ≤ ‖gL2‖ * ‖u‖ := by
        simp only [ell, ContinuousLinearMap.comp_apply, innerSL_apply_apply, W1p.valueL_apply]
        exact (le_abs_self _).trans <| (abs_real_inner_le_norm _ _).trans <|
          mul_le_mul_of_nonneg_left (W1p.norm_value_le u) (norm_nonneg gL2)
      nlinarith
    have hstep : min 1 lam * ‖u‖ ≤ ‖gL2‖ := by
      by_cases hu0 : ‖u‖ = 0
      · rw [hu0, mul_zero]; exact norm_nonneg gL2
      · have hupos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
        nlinarith
    have hdiv : ‖u‖ ≤ (min 1 lam)⁻¹ * ‖gL2‖ := by
      rw [inv_mul_eq_div, le_div_iff₀' hmin_pos]
      exact hstep
    calc ‖u‖ ≤ (min 1 lam)⁻¹ * ‖gL2‖ := hdiv
      _ ≤ (min 1 lam)⁻¹ *
            (Real.sqrt (volume D.interiorSet).toReal * spatialHolderNorm θ D.interiorSet g) :=
          mul_le_mul_of_nonneg_left hgL2_norm (inv_nonneg.mpr hmin_pos.le)
      _ = (min 1 lam)⁻¹ * Real.sqrt (volume D.interiorSet).toReal *
            spatialHolderNorm θ D.interiorSet g := by ring
  exact ⟨u, hu_eq, hu_norm,
    ae_abs_value_le_of_isWeakScreenedNeumannSolution hlam hM_nn hg_memLp hg_abs hu_eq⟩

end WeakExistence

/-! ### Coordinate Splitting Measure Preservation and Boundary Measure Positivity -/

section BoundaryMeasurePositivity

variable {n : ℕ}

private def euclideanSplitJoinLIE (hn : 0 < n) :
    WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin n) where
  toFun p := @euclideanSplitJoin n p.ofLp.1 p.ofLp.2
  map_add' p q := by
    ext i
    simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      euclideanSplitJoin_def, WithLp.ofLp_toLp]
    split_ifs <;> rfl
  map_smul' r p := by
    ext i
    simp only [RingHom.id_apply, WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      euclideanSplitJoin_def, WithLp.ofLp_toLp]
    split_ifs <;> rfl
  invFun x := WithLp.toLp 2 (tangentialCoord x, verticalCoord x)
  left_inv p := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext (tangentialCoord_euclideanSplitJoin _ _)
      (verticalCoord_euclideanSplitJoin hn _ _)
  right_inv x := euclideanSplitJoin_tangentialCoord_verticalCoord x
  norm_map' p := by
    change ‖@euclideanSplitJoin n p.ofLp.1 p.ofLp.2‖ = ‖p‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_euclideanSplitJoin hn,
      WithLp.prod_norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs]

/-- For $n > 0$, the orthogonal coordinate recombination
$(y', y_n) \mapsto \mathrm{euclideanSplitJoin}(y', y_n)$ preserves Lebesgue volume from
`volume.prod volume` on $\mathbb{R}^{n-1} \times \mathbb{R}$ to `volume` on $\mathbb{R}^n$. -/
theorem measurePreserving_euclideanSplitJoin (hn : 0 < n) :
    MeasurePreserving
      (fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦ @euclideanSplitJoin n p.1 p.2)
      (volume.prod volume) volume := by
  have h : MeasurePreserving (⇑(euclideanSplitJoinLIE hn) ∘ WithLp.toLp 2) volume volume :=
    ((euclideanSplitJoinLIE hn).measurePreserving).comp
      (WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin (n - 1))) ℝ)
  rw [← Measure.volume_eq_prod]
  exact h

private lemma hasDerivAt_comp_euclideanSplitJoin
    {φ₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ₀ : ContDiff ℝ 1 φ₀)
    (y' : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ) :
    HasDerivAt (fun s ↦ φ₀ (@euclideanSplitJoin n y' s))
      (fderiv ℝ φ₀ (@euclideanSplitJoin n y' t) (@euclideanSplitJoin n 0 1)) t := by
  have hline : (fun s : ℝ ↦ @euclideanSplitJoin n y' s) =
      fun s ↦ @euclideanSplitJoin n y' 0 + s • @euclideanSplitJoin n 0 1 := by
    funext s; ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, euclideanSplitJoin_apply, smul_eq_mul]
    split_ifs <;> simp
  have hlin_deriv : HasDerivAt (fun s : ℝ ↦ @euclideanSplitJoin n y' s)
      (@euclideanSplitJoin n 0 1) t := by
    rw [hline]
    have h1 := (hasDerivAt_const t (@euclideanSplitJoin n y' 0)).fun_add
      ((hasDerivAt_id' t).smul_const (@euclideanSplitJoin n 0 1))
    simpa only [zero_add, one_smul] using h1
  exact (hφ₀.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hlin_deriv

private lemma integral_Ioi_deriv_eq_neg_of_eq_zero_large {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) {a R : ℝ} (haR : a ≤ R) (hzero : ∀ s, R ≤ s → g s = 0) :
    ∫ t in Ioi a, deriv g t = -g a := by
  have hzero_deriv : ∀ t, R < t → deriv g t = 0 := by
    intro t ht
    have hloc : g =ᶠ[𝓝 t] 0 := Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦
      hzero s (le_of_lt hs)
    simpa using hloc.deriv_eq
  have hsub : ∫ t in Ioi a, deriv g t = ∫ t in Ioc a R, deriv g t := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      Ioc_subset_Ioi_self ?_
    refine Eventually.of_forall fun t ht ↦ ?_
    have hgt : R < t := lt_of_not_ge fun hle ↦ ht.2 ⟨ht.1, hle⟩
    exact hzero_deriv t hgt
  rw [hsub, ← intervalIntegral.integral_of_le haR,
    intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hg.differentiable one_ne_zero x)
      ((hg.continuous_deriv le_rfl).intervalIntegrable a R),
    hzero R le_rfl, zero_sub]

/-- Every nonempty open boundary patch $U \cap \partial\Omega$ of a smooth $C^{2,\theta}$ Neumann
domain has strictly positive Gauss--Green boundary measure. -/
theorem boundaryMeasure_inter_pos_of_isOpen {θ : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ D.boundarySet)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hzU : z ∈ U) :
    0 < D.boundaryMeasure (D.boundarySet ∩ U) := by
  have hn : 0 < n := lt_of_lt_of_le (by norm_num) hD.two_le_dim
  obtain ⟨r₀, M, hck⟩ := hD.hasCkHolderBoundary
  obtain ⟨_, _, _, _, hr₀, hM, _, hcharts⟩ := hasCkHolderBoundary_iff.mp hck
  have hz_fr : z ∈ frontier D.interiorSet := hD.boundarySet_eq ▸ hz
  obtain ⟨C, hcent, h0, hcd, _, _, hmatch⟩ := hcharts z hz_fr
  obtain ⟨rU, hrU_pos, hrU_sub⟩ := Metric.isOpen_iff.mp hU z hzU
  set ρ : ℝ := min rU r₀
  have hρ_pos : 0 < ρ := lt_min hrU_pos hr₀
  have hρ_rU : ρ ≤ rU := min_le_left _ _
  have hρ_r₀ : ρ ≤ r₀ := min_le_right _ _
  let φ₀ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    { rIn := ρ / 4, rOut := ρ / 2, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  let e_n : EuclideanSpace ℝ (Fin n) := @euclideanSplitJoin n 0 1
  let v : EuclideanSpace ℝ (Fin n) := C.rotation.symm e_n
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ φ₀ (C.toCoord x)
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ φ x • v
  have htoCoord_cd : ContDiff ℝ ∞ C.toCoord := by
    rw [BoundaryGraphChart.toCoord_def]
    exact C.rotation.toContinuousLinearEquiv.contDiff.comp (contDiff_id.sub contDiff_const)
  have hφ_cd : ContDiff ℝ ∞ φ := φ₀.contDiff.comp htoCoord_cd
  have hF_c1 : ContDiff ℝ 1 F := (hφ_cd.of_le (by simp)).smul contDiff_const
  -- Compute divergence of F in chart coordinates
  have hdiv_F : ∀ x, fderivDivergence F x = fderiv ℝ φ₀ (C.toCoord x) e_n := by
    intro x
    have hdiv_v : fderivDivergence (fun _ ↦ v) x = 0 := by
      simp [fderivDivergence_apply]
    rw [fderivDivergence_smul_eq (hφ_cd.of_le (by simp)) contDiff_const x, hdiv_v, mul_zero,
      add_zero, inner_gradient_left]
    have hfd_toCoord : HasFDerivAt C.toCoord C.rotation.toContinuousLinearMap x := by
      rw [BoundaryGraphChart.toCoord_def]
      have h1 := C.rotation.toContinuousLinearMap.hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub (hasFDerivAt_const C.center x))
      rw [sub_zero, ContinuousLinearMap.comp_id] at h1
      exact h1
    have hfd_φ : HasFDerivAt φ
        ((fderiv ℝ φ₀ (C.toCoord x)).comp C.rotation.toContinuousLinearMap) x :=
      ((φ₀.contDiff (n := 1)).differentiable one_ne_zero (C.toCoord x)).hasFDerivAt.comp x
        hfd_toCoord
    rw [hfd_φ.fderiv]
    simp [v]
  -- Support of φ₀ and its derivative inside ball 0 ρ ⊆ boundaryCylinder n r₀ M
  have hball_cyl : ball (0 : EuclideanSpace ℝ (Fin n)) ρ ⊆ boundaryCylinder n r₀ M := by
    intro y hy
    rw [mem_ball_zero_iff] at hy
    rw [mem_boundaryCylinder]
    have hv : |verticalCoord y| ≤ ‖y‖ := by
      simpa [verticalCoord_apply_of_pos hn] using
        PiLp.norm_apply_le y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    exact ⟨(norm_tangentialCoord_le y).trans_lt (hy.trans_le hρ_r₀),
      hv.trans_lt (hy.trans_le (by nlinarith))⟩
  have hφ₀_zero_out : ∀ y, ρ / 2 ≤ ‖y‖ → φ₀ y = 0 := fun y hy ↦
    φ₀.zero_of_le_dist (by simpa [dist_eq_norm] using hy)
  have hfderiv_zero_out : ∀ y, y ∉ ball (0 : EuclideanSpace ℝ (Fin n)) ρ →
      fderiv ℝ φ₀ y e_n = 0 := by
    intro y hy
    have hnot : y ∉ tsupport φ₀ := fun hmem ↦
      hy (Metric.closedBall_subset_ball (by linarith : ρ / 2 < ρ) (φ₀.tsupport_eq ▸ hmem))
    have hloc : φ₀ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    rw [hloc.fderiv_eq]; simp
  -- Measure preservation of C.toCoord
  have hmp_toCoord : MeasurePreserving C.toCoord volume volume := by
    rw [BoundaryGraphChart.toCoord_def]
    have h1 : MeasurePreserving (fun x ↦ x - C.center) volume volume :=
      measurePreserving_sub_right volume C.center
    exact C.rotation.measurePreserving.comp h1
  let hemb_toCoord : MeasurableEquiv (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    (Homeomorph.subRight C.center).toMeasurableEquiv.trans
      C.rotation.toHomeomorph.toMeasurableEquiv
  have htoCoord_eq : (hemb_toCoord : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      C.toCoord := by
    funext x; simp [hemb_toCoord, BoundaryGraphChart.toCoord_apply]
  have hcont_tang : Continuous (@tangentialCoord n) := by
    have hfn : (@tangentialCoord n) = fun x ↦
        (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ
          ((euclideanSplitJoinLIE hn).symm x)).1 := by
      funext x; rfl
    rw [hfn]
    exact continuous_fst.comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ
        (EuclideanSpace ℝ (Fin (n - 1))) ℝ).continuous.comp
        (euclideanSplitJoinLIE hn).symm.continuous)
  have hset_open : IsOpen {y : EuclideanSpace ℝ (Fin n) |
      C.profile (tangentialCoord y) < verticalCoord y} :=
    isOpen_lt (hcd.continuous.comp hcont_tang) (continuous_verticalCoord n)
  -- Change of variables x ↦ y = C.toCoord x
  have hint_ch : ∫ x in D.interiorSet, fderivDivergence F x =
      ∫ y in {y | C.profile (tangentialCoord y) < verticalCoord y}, fderiv ℝ φ₀ y e_n := by
    have h1 : ∫ x in D.interiorSet, fderivDivergence F x =
        ∫ y in C.toCoord '' D.interiorSet, fderiv ℝ φ₀ y e_n := by
      simp_rw [hdiv_F]
      have hmp' : MeasurePreserving hemb_toCoord volume volume := by
        simpa [htoCoord_eq] using hmp_toCoord
      have h := hmp'.setIntegral_preimage_emb hemb_toCoord.measurableEmbedding
        (fun y ↦ fderiv ℝ φ₀ y e_n) (C.toCoord '' D.interiorSet)
      have hpre : hemb_toCoord ⁻¹' (C.toCoord '' D.interiorSet) = D.interiorSet := by
        ext x; simp [htoCoord_eq, C.mem_image_toCoord]
      rw [hpre] at h
      simpa [htoCoord_eq] using h
    rw [h1]
    have hmeas_img : NullMeasurableSet (C.toCoord '' D.interiorSet) volume := by
      rw [← htoCoord_eq]
      exact (hemb_toCoord.measurableEmbedding.measurableSet_image.mpr
        hD.isOpen.measurableSet).nullMeasurableSet
    have h2 : ∫ y in C.toCoord '' D.interiorSet, fderiv ℝ φ₀ y e_n =
        ∫ y in C.toCoord '' D.interiorSet ∩ boundaryCylinder n r₀ M,
          fderiv ℝ φ₀ y e_n := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hmeas_img
        inter_subset_left (Eventually.of_forall fun y hy ↦ ?_)
      exact hfderiv_zero_out y fun hb ↦ hy.2 ⟨hy.1, hball_cyl hb⟩
    rw [h2, (BoundaryGraphChart.matchesCylinder_iff.mp hmatch).1]
    symm
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hset_open.measurableSet.nullMeasurableSet
      (fun _ hy ↦ hy.2) (Eventually.of_forall fun y hy ↦ ?_)
    exact hfderiv_zero_out y fun hb ↦ hy.2 ⟨hball_cyl hb, hy.1⟩
  -- Split into tangential and vertical coordinates via Fubini
  let splitME : (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
    (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)).trans
      (euclideanSplitJoinLIE hn).toHomeomorph.toMeasurableEquiv
  have hsplit_eq : (splitME : EuclideanSpace ℝ (Fin (n - 1)) × ℝ →
      EuclideanSpace ℝ (Fin n)) =
      fun p ↦ @euclideanSplitJoin n p.1 p.2 := by
    funext p; simp [splitME, euclideanSplitJoinLIE]
  have hmp_split : MeasurePreserving splitME (volume.prod volume) volume := by
    simpa [hsplit_eq] using measurePreserving_euclideanSplitJoin hn
  have hf_int_all : Integrable (fun y ↦ fderiv ℝ φ₀ y e_n) volume := by
    have hcont : Continuous (fun y ↦ fderiv ℝ φ₀ y e_n) :=
      ((φ₀.contDiff (n := 1)).continuous_fderiv one_ne_zero).clm_apply continuous_const
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ) fun y hy ↦ ?_
    by_contra hnot
    exact hy (hfderiv_zero_out y fun hb ↦ hnot (Metric.ball_subset_closedBall hb))
  have hint_fubini :
      ∫ y in {y | C.profile (tangentialCoord y) < verticalCoord y}, fderiv ℝ φ₀ y e_n =
        -∫ y' : EuclideanSpace ℝ (Fin (n - 1)),
          φ₀ (@euclideanSplitJoin n y' (C.profile y')) := by
    let S : Set (EuclideanSpace ℝ (Fin n)) :=
      {y | C.profile (tangentialCoord y) < verticalCoord y}
    have hpre : splitME ⁻¹' S = {p | C.profile p.1 < p.2} := by
      ext ⟨y', t⟩
      simp [S, hsplit_eq, hn]
    have hpull := (hmp_split.setIntegral_preimage_emb splitME.measurableEmbedding
      (fun y ↦ fderiv ℝ φ₀ y e_n) S).symm
    rw [hpull, hpre]
    simp_rw [hsplit_eq]
    have hind_eq : ∀ p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ,
        ({q : EuclideanSpace ℝ (Fin (n - 1)) × ℝ | C.profile q.1 < q.2}.indicator
          (fun q ↦ fderiv ℝ φ₀ (@euclideanSplitJoin n q.1 q.2) e_n) p) =
        (Ioi (C.profile p.1)).indicator
          (fun t ↦ fderiv ℝ φ₀ (@euclideanSplitJoin n p.1 t) e_n) p.2 := by
      intro ⟨y', t⟩
      by_cases h : C.profile y' < t <;> simp [h]
    have hint_prod : Integrable
        ({q : EuclideanSpace ℝ (Fin (n - 1)) × ℝ | C.profile q.1 < q.2}.indicator
          (fun q ↦ fderiv ℝ φ₀ (@euclideanSplitJoin n q.1 q.2) e_n))
        (volume.prod volume) := by
      have hmeas_pre : MeasurableSet (splitME ⁻¹' S) :=
        splitME.measurable hset_open.measurableSet
      have hcomp := (hmp_split.integrable_comp_emb splitME.measurableEmbedding |>.mpr
        hf_int_all).indicator hmeas_pre
      rw [hpre] at hcomp
      simpa only [Function.comp_def, hsplit_eq] using hcomp
    rw [← integral_indicator (hpre ▸ splitME.measurable hset_open.measurableSet),
      integral_prod _ hint_prod]
    simp_rw [hind_eq, integral_indicator measurableSet_Ioi]
    have h1d : ∀ y' : EuclideanSpace ℝ (Fin (n - 1)),
        ∫ t in Ioi (C.profile y'), fderiv ℝ φ₀ (@euclideanSplitJoin n y' t) e_n =
          -φ₀ (@euclideanSplitJoin n y' (C.profile y')) := by
      intro y'
      have hcd1 : ContDiff ℝ 1 (fun s : ℝ ↦ φ₀ (@euclideanSplitJoin n y' s)) := by
        have hlin : ContDiff ℝ 1 (fun s : ℝ ↦ @euclideanSplitJoin n y' s) := by
          have : (fun s : ℝ ↦ @euclideanSplitJoin n y' s) =
              fun s ↦ (euclideanSplitJoinLIE hn) (WithLp.toLp 2 (y', s)) := by
            funext s; simp [euclideanSplitJoinLIE]
          rw [this]
          exact (euclideanSplitJoinLIE hn).toContinuousLinearEquiv.contDiff.comp <|
            (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ)
              |>.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)
        exact (φ₀.contDiff (n := 1)).comp hlin
      have hderiv_eq : ∀ t : ℝ,
          fderiv ℝ φ₀ (@euclideanSplitJoin n y' t) e_n =
            deriv (fun s ↦ φ₀ (@euclideanSplitJoin n y' s)) t := fun t ↦
        (hasDerivAt_comp_euclideanSplitJoin (φ₀.contDiff (n := 1)) y' t).deriv.symm
      simp_rw [hderiv_eq]
      refine integral_Ioi_deriv_eq_neg_of_eq_zero_large hcd1
        (le_max_left (C.profile y') (ρ / 2)) fun s hs ↦ ?_
      refine hφ₀_zero_out _ ?_
      have hρs : ρ / 2 ≤ s := (le_max_right _ _).trans hs
      have hsq := norm_sq_euclideanSplitJoin hn y' s
      have hsn : 0 ≤ s := (by positivity : (0 : ℝ) ≤ ρ / 2).trans hρs
      nlinarith [norm_nonneg (@euclideanSplitJoin n y' s), sq_nonneg ‖y'‖]
    simp_rw [h1d, integral_neg]
  -- Positivity of ∫ φ₀(y', ψ(y')) dy'
  have hpos_int :
      0 < ∫ y' : EuclideanSpace ℝ (Fin (n - 1)),
        φ₀ (@euclideanSplitJoin n y' (C.profile y')) := by
    let ψφ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ :=
      fun y' ↦ φ₀ (@euclideanSplitJoin n y' (C.profile y'))
    have hψφ_cont : Continuous ψφ := by
      have : ψφ = fun y' ↦
          φ₀ ((euclideanSplitJoinLIE hn) (WithLp.toLp 2 (y', C.profile y'))) := by
        funext y'; simp [ψφ, euclideanSplitJoinLIE]
      rw [this]
      exact φ₀.continuous.comp <| (euclideanSplitJoinLIE hn).continuous.comp <|
        (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ)
          |>.symm.continuous.comp (continuous_id.prodMk hcd.continuous)
    have hψφ_int : Integrable ψφ volume := by
      refine hψφ_cont.integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) (ρ / 2)) fun y' hy' ↦ ?_
      rw [mem_closedBall_zero_iff]
      by_contra hgt
      push Not at hgt
      have hge : ρ / 2 ≤ ‖@euclideanSplitJoin n y' (C.profile y')‖ := by
        have hsq := norm_sq_euclideanSplitJoin hn y' (C.profile y')
        nlinarith [norm_nonneg (@euclideanSplitJoin n y' (C.profile y')), norm_nonneg y',
          sq_nonneg (C.profile y')]
      exact hy' (hφ₀_zero_out _ hge)
    have hopen_pos : IsOpen {y' | (1 / 2 : ℝ) < ψφ y'} :=
      isOpen_lt continuous_const hψφ_cont
    have h0_mem : (0 : EuclideanSpace ℝ (Fin (n - 1))) ∈ {y' | (1 / 2 : ℝ) < ψφ y'} := by
      have hjoin0 : @euclideanSplitJoin n 0 (C.profile 0) = 0 := by
        ext i; simp [h0]
      change (1 / 2 : ℝ) < φ₀ (@euclideanSplitJoin n 0 (C.profile 0))
      rw [hjoin0, φ₀.one_of_mem_closedBall (Metric.mem_closedBall_self φ₀.rIn_pos.le)]
      norm_num
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen_pos 0 h0_mem
    have hball_meas_pos : 0 < volume (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) δ) :=
      Metric.measure_ball_pos volume 0 hδ_pos
    have hball_meas_lt : volume (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) δ) < ⊤ :=
      measure_ball_lt_top
    have hlb : (1 / 2 : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) δ)).toReal ≤
        ∫ y' : EuclideanSpace ℝ (Fin (n - 1)), ψφ y' := by
      calc (1 / 2 : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) δ)).toReal
          = ∫ _ in ball (0 : EuclideanSpace ℝ (Fin (n - 1))) δ, (1 / 2 : ℝ) := by
            simp [Measure.real, mul_comm]
        _ ≤ ∫ y' in ball (0 : EuclideanSpace ℝ (Fin (n - 1))) δ, ψφ y' := by
            refine setIntegral_mono_on (integrableOn_const hball_meas_lt.ne)
              hψφ_int.integrableOn measurableSet_ball fun y' hy' ↦ (hδ_sub hy').le
        _ ≤ ∫ y' : EuclideanSpace ℝ (Fin (n - 1)), ψφ y' :=
            setIntegral_le_integral hψφ_int (Eventually.of_forall fun _ ↦ φ₀.nonneg)
    have hpos_prod : 0 < (1 / 2 : ℝ) *
        (volume (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) δ)).toReal :=
      mul_pos (by norm_num) (ENNReal.toReal_pos hball_meas_pos.ne' hball_meas_lt.ne)
    exact hpos_prod.trans_le hlb
  -- Compare with Gauss-Green boundary integral
  have hgg := (isGaussGreenBoundaryDomain_iff.mp hD.isGaussGreen).2.2.2.2.2.2.2 F hF_c1
  have hneg_lhs : ∫ x in D.interiorSet, fderivDivergence F x < 0 := by
    rw [hint_ch, hint_fubini]; linarith
  by_contra hnotpos
  have hzero_meas : D.boundaryMeasure (D.boundarySet ∩ U) = 0 :=
    le_antisymm (not_lt.mp hnotpos) bot_le
  have hzero_rhs : ∫ x in frontier D.interiorSet,
      ⟪F x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure = 0 := by
    rw [← hD.boundarySet_eq]
    have hsplit_eq_sub :
        ∫ x in D.boundarySet, ⟪F x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure =
        ∫ x in D.boundarySet ∩ U, ⟪F x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        (hD.boundarySet_eq ▸ isClosed_frontier.measurableSet).nullMeasurableSet
        inter_subset_left (Eventually.of_forall fun x hx ↦ ?_)
      have hx_notU : x ∉ U := fun h ↦ hx.2 ⟨hx.1, h⟩
      have hx_dist : ρ / 2 ≤ ‖C.toCoord x‖ := by
        have hle : rU ≤ dist x z := not_lt.mp fun h ↦ hx_notU (hrU_sub h)
        rw [BoundaryGraphChart.toCoord_apply, C.rotation.norm_map, hcent, ← dist_eq_norm]
        linarith
      have hφx : φ x = 0 := hφ₀_zero_out _ hx_dist
      simp [F, hφx]
    rw [hsplit_eq_sub, Measure.restrict_eq_zero.mpr hzero_meas, integral_zero_measure]
  linarith [hgg.2.2, hzero_rhs]

end BoundaryMeasurePositivity

/-! ### Classical Screened Neumann Solution from a $C^2$ Representative -/

section ClassicalBridge

variable {n : ℕ}

private lemma divMatrixGradient_one_eq_laplacian {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : ContDiff ℝ 2 V) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    divMatrixGradient (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) V x = Δ V x := by
  rw [divMatrixGradient_eq_sum_fderiv_fderiv_apply hV.contDiffOn hx]
  have hdiff : DifferentiableAt ℝ (fderiv ℝ V) x :=
    (hV.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ) hdiff]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Matrix.one_apply_ne hij.symm]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma interior_pde_of_isWeakScreenedNeumannSolution {θ lam : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) {g V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContinuousOn g D.interiorSet)
    {u : W1p volume ⟨D.interiorSet, hD.isOpen⟩ 2}
    (hu : IsWeakScreenedNeumannSolution lam g u)
    (hV : ContDiff ℝ 2 V)
    (hVu : W1p.value u =ᵐ[volume.restrict D.interiorSet] V) :
    ∀ x ∈ D.interiorSet, -Δ V x + lam * V x = g x := by
  let Ω : Opens (EuclideanSpace ℝ (Fin n)) := ⟨D.interiorSet, hD.isOpen⟩
  have htest : ∀ φ : 𝓓(Ω, ℝ),
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 u
        (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (g x - lam * V x) * φ x := by
    intro φ
    set v : W1p volume Ω 2 := W1p.ofTestFunctionₗ volume Ω 2 φ
    have hweak := hu v
    rw [energyFormH1_screened_eq_setIntegral] at hweak
    have h0_eq : energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 u v =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          W1p.gradient v x ⬝ᵥ W1p.gradient u x := by
      rw [energyFormH1_def]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp
    have hphi_ae : W1p.value v =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] φ := by
      dsimp only [v]
      rw [W1p.value_ofTestFunctionₗ]
      exact testFunctionLp_apply_ae (mu := volume) 2 φ
    have hint_grad : Integrable (fun x ↦ W1p.gradient v x ⬝ᵥ W1p.gradient u x)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
      have h := L2.integrable_inner (𝕜 := ℝ) (W1p.gradient u) (W1p.gradient v)
      refine h.congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have hint_mass : Integrable (fun x ↦ lam * W1p.value u x * W1p.value v x)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
      have h := L2.integrable_inner (𝕜 := ℝ) (W1p.value v) (W1p.value u)
      have h' : Integrable (fun x ↦ W1p.value u x * W1p.value v x)
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
        refine h.congr (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [RCLike.inner_apply, conj_trivial]
      exact (h'.const_mul lam).congr (Eventually.of_forall fun x ↦ by dsimp only; ring)
    have hint_gv : Integrable (fun x ↦ g x * W1p.value v x)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
      have hloc : LocallyIntegrableOn g (Ω : Set (EuclideanSpace ℝ (Fin n))) volume :=
        hg.locallyIntegrableOn hD.isOpen.measurableSet
      have hint_gφ : Integrable (fun x ↦ g x * φ x)
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
        have h := (φ.integrable_smul hloc).integrableOn
          (s := (Ω : Set (EuclideanSpace ℝ (Fin n))))
        exact h.congr (Eventually.of_forall fun x ↦ by simp [smul_eq_mul, mul_comm])
      refine hint_gφ.congr ?_
      filter_upwards [hphi_ae] with x hpx
      rw [hpx]
    rw [integral_add hint_grad hint_mass] at hweak
    rw [h0_eq, show (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          W1p.gradient v x ⬝ᵥ W1p.gradient u x) =
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), g x * W1p.value v x) -
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), lam * W1p.value u x * W1p.value v x by
        linarith, ← integral_sub hint_gv hint_mass]
    refine integral_congr_ae ?_
    filter_upwards [hVu, hphi_ae] with x hVx hpx
    rw [hpx, hVx]
    ring
  have hdiv := divMatrixGradient_eq_neg_of_forall_energyFormH1_eq (mu := volume) (Omega := Ω)
    (A := (1 : Matrix (Fin n) (Fin n) ℝ)) (f := fun x ↦ g x - lam * V x)
    hV.contDiffOn (hg.sub (continuousOn_const.mul hV.continuous.continuousOn)) hVu htest
  intro x hx
  have h1 := hdiv x hx
  rw [divMatrixGradient_one_eq_laplacian (Ω := Ω) hV hx] at h1
  linarith

private lemma neumann_bc_of_isWeakScreenedNeumannSolution {θ lam : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) {g V : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : W1p volume ⟨D.interiorSet, hD.isOpen⟩ 2}
    (hu : IsWeakScreenedNeumannSolution lam g u)
    (hV : ContDiff ℝ 2 V)
    (hVu : W1p.value u =ᵐ[volume.restrict D.interiorSet] V)
    (hgrad_ae : W1p.gradient u =ᵐ[volume.restrict D.interiorSet] ∇ V)
    (hpde : ∀ x ∈ D.interiorSet, -Δ V x + lam * V x = g x) :
    ∀ z ∈ D.boundarySet, ⟪gradient V z, D.outwardNormal z⟫_ℝ = 0 := by
  let Ω : Opens (EuclideanSpace ℝ (Fin n)) := ⟨D.interiorSet, hD.isOpen⟩
  intro z hz
  by_contra hne
  set val : ℝ := ⟪gradient V z, D.outwardNormal z⟫_ℝ
  set s : ℝ := if 0 < val then 1 else -1
  have hsval_pos : 0 < s * val := by
    by_cases hpos : 0 < val
    · simp [s, hpos]
    · have hneg : val < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
      simp only [s, hpos, ↓reduceIte]; linarith
  have hcont_bnd : ContinuousOn (fun x ↦ s * ⟪gradient V x, D.outwardNormal x⟫_ℝ)
      D.boundarySet :=
    continuousOn_const.mul
      ((contDiff_gradient (k := 1) hV).continuous.continuousOn.inner hD.continuousOn_outwardNormal)
  have hnhds : {x ∈ D.boundarySet |
      (s * val) / 2 < s * ⟪gradient V x, D.outwardNormal x⟫_ℝ} ∈
      nhdsWithin z D.boundarySet := by
    have hopen_gt : IsOpen {y : ℝ | (s * val) / 2 < y} :=
      isOpen_lt continuous_const continuous_id
    have hpre := (hcont_bnd z hz).preimage_mem_nhdsWithin (hopen_gt.mem_nhds (by linarith :
      (s * val) / 2 < s * val))
    exact Filter.inter_mem self_mem_nhdsWithin hpre
  rw [Metric.mem_nhdsWithin_iff] at hnhds
  obtain ⟨r, hr_pos, hr_sub⟩ := hnhds
  let η : ContDiffBump z :=
    { rIn := r / 2, rOut := r, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ s * η x
  have hv_cd : ContDiff ℝ 1 v := contDiff_const.mul (η.contDiff (n := 1))
  obtain ⟨v_sob, hv_val, hv_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := Ω)
      (p := 2) isOpen_univ hv_cd.contDiffOn hD.isBounded.isCompact_closure subset_closure
      (subset_univ _)
  have hgg := (isGaussGreenBoundaryDomain_iff.mp hD.isGaussGreen).2.2.2.2.2.2.2
    (fun y ↦ v y • gradient V y) (hv_cd.smul (contDiff_gradient (k := 1) hV))
  have hweak := hu v_sob
  rw [energyFormH1_screened_eq_setIntegral] at hweak
  have hint_bnd_zero : ∫ x in D.boundarySet,
      v x * ⟪gradient V x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure = 0 := by
    have hstep : ∫ x in D.boundarySet,
        v x * ⟪gradient V x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure =
        ∫ x in D.interiorSet, fderivDivergence (fun y ↦ v y • gradient V y) x := by
      rw [hD.boundarySet_eq, hgg.2.2]
      refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x _ ↦ ?_
      exact (real_inner_smul_left (gradient V x) (D.outwardNormal x) (v x)).symm
    rw [hstep]
    have hdiv_eq : EqOn (fun x ↦ fderivDivergence (fun y ↦ v y • gradient V y) x)
        (fun x ↦ (⟪∇ V x, ∇ v x⟫_ℝ + lam * V x * v x) - g x * v x) D.interiorSet := by
      intro x hx
      dsimp only
      rw [fderivDivergence_smul_eq hv_cd (contDiff_gradient (k := 1) hV) x,
        fderivDivergence_gradient_eq_laplacian hV x,
        real_inner_comm (∇ v x) (∇ V x)]
      have hpdex := hpde x hx
      rw [← hpdex]
      ring
    have hint_lhs : Integrable (fun x ↦ ⟪∇ V x, ∇ v x⟫_ℝ + lam * V x * v x)
        (volume.restrict D.interiorSet) := by
      have hcont : Continuous (fun x ↦ ⟪∇ V x, ∇ v x⟫_ℝ + lam * V x * v x) :=
        ((contDiff_gradient (k := 1) hV).continuous.inner
          (contDiff_gradient (k := 0) hv_cd).continuous).add
          ((continuous_const.mul hV.continuous).mul hv_cd.continuous)
      exact (hcont.continuousOn.integrableOn_compact hD.isBounded.isCompact_closure).mono_set
        subset_closure
    have hint_gv : Integrable (fun x ↦ g x * v x) (volume.restrict D.interiorSet) := by
      have hcont : Continuous (fun x ↦ (-Δ V x + lam * V x) * v x) := by
        have hlap : Continuous (Δ V) := by
          have hfun : Δ V = fderivDivergence (gradient V) :=
            funext fun x ↦ (fderivDivergence_gradient_eq_laplacian hV x).symm
          rw [hfun, fderivDivergence_def]
          refine continuous_finsetSum _ fun j _ ↦ ?_
          let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
          exact ((pj.contDiff.comp (contDiff_gradient (k := 1) hV)).continuous_fderiv
            one_ne_zero).clm_apply continuous_const
        exact (hlap.neg.add (continuous_const.mul hV.continuous)).mul hv_cd.continuous
      have hint_c : IntegrableOn (fun x ↦ (-Δ V x + lam * V x) * v x)
          D.interiorSet volume :=
        (hcont.continuousOn.integrableOn_compact hD.isBounded.isCompact_closure).mono_set
          subset_closure
      exact hint_c.congr_fun (fun x hx ↦ by dsimp only; rw [hpde x hx]) hD.isOpen.measurableSet
    rw [setIntegral_congr_fun hD.isOpen.measurableSet hdiv_eq,
      integral_sub hint_lhs hint_gv]
    have h1 : ∫ x in D.interiorSet, (⟪∇ V x, ∇ v x⟫_ℝ + lam * V x * v x) =
        ∫ x in D.interiorSet,
          (W1p.gradient v_sob x ⬝ᵥ W1p.gradient u x +
            lam * W1p.value u x * W1p.value v_sob x) := by
      refine integral_congr_ae ?_
      filter_upwards [hv_val, hv_grad, hVu, hgrad_ae] with x h1 h2 h3 h4
      rw [← h1, ← h2, ← h3, ← h4, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have h2 : ∫ x in D.interiorSet, g x * v x =
        ∫ x in D.interiorSet, g x * W1p.value v_sob x := by
      refine integral_congr_ae ?_
      filter_upwards [hv_val] with x h1
      rw [h1]
    dsimp only [Opens.coe_mk] at hweak
    rw [h1, h2, hweak, sub_self]
  have hnonneg : ∀ x ∈ D.boundarySet,
      0 ≤ v x * ⟪gradient V x, D.outwardNormal x⟫_ℝ := by
    intro x hx
    by_cases hxr : x ∈ ball z r
    · have hgt := (hr_sub ⟨hxr, hx⟩).2
      have hη : 0 ≤ η x := η.nonneg
      have : v x * ⟪gradient V x, D.outwardNormal x⟫_ℝ =
          η x * (s * ⟪gradient V x, D.outwardNormal x⟫_ℝ) := by ring
      rw [this]
      exact mul_nonneg hη (by linarith)
    · have hη0 : η x = 0 := η.zero_of_le_dist (not_lt.mp (by simpa [mem_ball] using hxr))
      simp [v, hη0]
  have hfin_bnd : IsFiniteMeasure D.boundaryMeasure :=
    (isGaussGreenBoundaryDomain_iff.mp hD.isGaussGreen).2.2.2.1
  have hmeas_pos : 0 < D.boundaryMeasure (D.boundarySet ∩ ball z (r / 2)) :=
    boundaryMeasure_inter_pos_of_isOpen hD hz isOpen_ball (Metric.mem_ball_self (by positivity))
  have hmeas_lt : D.boundaryMeasure (D.boundarySet ∩ ball z (r / 2)) < ⊤ :=
    measure_lt_top _ _
  have hint_bnd_int : IntegrableOn (fun x ↦ v x * ⟪gradient V x, D.outwardNormal x⟫_ℝ)
      D.boundarySet D.boundaryMeasure := by
    rw [hD.boundarySet_eq]
    refine hgg.2.1.congr_fun (fun x _ ↦ ?_) isClosed_frontier.measurableSet
    dsimp only
    exact real_inner_smul_left (gradient V x) (D.outwardNormal x) (v x)
  have hlb : ((s * val) / 2) *
      (D.boundaryMeasure (D.boundarySet ∩ ball z (r / 2))).toReal ≤
      ∫ x in D.boundarySet,
        v x * ⟪gradient V x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure := by
    have hsub : D.boundarySet ∩ ball z (r / 2) ⊆ D.boundarySet := inter_subset_left
    have hmeas_sub : MeasurableSet (D.boundarySet ∩ ball z (r / 2)) :=
      (hD.boundarySet_eq ▸ isClosed_frontier.measurableSet).inter measurableSet_ball
    calc ((s * val) / 2) *
          (D.boundaryMeasure (D.boundarySet ∩ ball z (r / 2))).toReal
        = ∫ _ in D.boundarySet ∩ ball z (r / 2), ((s * val) / 2) ∂D.boundaryMeasure := by
          simp [Measure.real, mul_comm]
      _ ≤ ∫ x in D.boundarySet ∩ ball z (r / 2),
            v x * ⟪gradient V x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure := by
          refine setIntegral_mono_on (integrableOn_const hmeas_lt.ne)
            (hint_bnd_int.mono_set hsub) hmeas_sub fun x hx ↦ ?_
          have hη1 : η x = 1 :=
            η.one_of_mem_closedBall (Metric.ball_subset_closedBall hx.2)
          have hball : x ∈ ball z r :=
            Metric.ball_subset_ball (by linarith : r / 2 ≤ r) hx.2
          have hgt := (hr_sub ⟨hball, hx.1⟩).2
          simp only [v, hη1, mul_one]
          exact hgt.le
      _ ≤ ∫ x in D.boundarySet,
            v x * ⟪gradient V x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure :=
          setIntegral_mono_set hint_bnd_int
            (ae_restrict_of_forall_mem (hD.boundarySet_eq ▸ isClosed_frontier.measurableSet)
              hnonneg)
            hsub.eventuallySubset
  have hpos_prod : 0 < ((s * val) / 2) *
      (D.boundaryMeasure (D.boundarySet ∩ ball z (r / 2))).toReal :=
    mul_pos (by linarith) (ENNReal.toReal_pos hmeas_pos.ne' hmeas_lt.ne)
  linarith

/-- Any global $C^2(\mathbb{R}^n)$ representative of a weak screened Neumann solution on a smooth
Neumann domain $D$ (with continuous forcing $g$ on $\Omega$) is a classical screened Neumann
solution of $-\Delta V + \lambda V = g$ in $\Omega$, $\langle \nabla V, \nu \rangle = 0$ on
$\partial\Omega$. -/
theorem isClassicalScreenedNeumannSolution_of_contDiff_ae_eq {θ lam : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) {g V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContinuousOn g D.interiorSet)
    {u : W1p volume ⟨D.interiorSet, hD.isOpen⟩ 2}
    (hu : IsWeakScreenedNeumannSolution lam g u)
    (hV : ContDiff ℝ 2 V)
    (hVu : W1p.value u =ᵐ[volume.restrict D.interiorSet] V) :
    IsClassicalScreenedNeumannSolution D lam g V := by
  have hgrad_ae : W1p.gradient u =ᵐ[volume.restrict D.interiorSet] ∇ V := by
    have hweak := (W1p.hasWeakFDerivOn u).congr_ae hVu
    have hderiv := hweak.ae_eq (hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume)
      (hV.of_le one_le_two).contDiffOn)
    exact hderiv.mono fun x hx ↦ innerSL_inj.mp hx
  have hpde := interior_pde_of_isWeakScreenedNeumannSolution hD hg hu hV hVu
  have hbc := neumann_bc_of_isWeakScreenedNeumannSolution hD hu hV hVu hgrad_ae hpde
  exact isClassicalScreenedNeumannSolution_iff.mpr ⟨hV, hpde, hbc⟩

end ClassicalBridge

end TauCeti.PDE
