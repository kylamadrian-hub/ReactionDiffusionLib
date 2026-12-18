module

public import PaperLib.Analysis.ParabolicEllipticSchauder.CutoffExtension
public import TauCeti.Analysis.PDE.Parabolic.Holder.Localization

import Mathlib.Topology.MetricSpace.Contracting

/-!
# Short-Time Parabolic Neumann Right Regularizer and Contraction Solver

Constructs the localized parabolic Neumann right regularizer on a smooth $C^{2,\alpha}$ Neumann
domain $D$ for zero initial data and proves a uniform short-time existence and Schauder bound
(`exists_short_time_zero_init_solver`) via a two-stage Banach contraction argument:
1. Choose the boundary chart localization radius $r > 0$ (using $r$-independent partition overlap
   and $r^{1-\alpha}$ decay) so that the leading frozen-coefficient error is $\le 1/8$.
2. For fixed $r$, shrink the slab horizon $\tau_0 > 0$ so that the $\tau^{\alpha/2}$ Hessian
   supremum error is $\le 1/8$ and all lower-order, commutator, and drift/potential errors are
   $\le 1/4$, yielding a $1/2$-contraction on `CylHolder α D.interiorSet τ`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology Finset TauCeti ParabolicSpaceTime
  ParabolicC2HolderSpace
open scoped ContDiff ENNReal NNReal Gradient InnerProductSpace Laplacian
  BoundedContinuousFunction

namespace TauCeti.PDE

/-! ### Section 1: Parabolic Operators, Right Regularizer, and Exact Decomposition -/

private local instance instNormedGradReg (n : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := inferInstance
private local instance instNormedSpaceGradReg (n : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := inferInstance
private local instance instNormedHessReg (n : ℕ) :
    NormedAddCommGroup
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  inferInstance
private local instance instNormedSpaceHessReg (n : ℕ) :
    NormedSpace ℝ
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  inferInstance

section RightRegularizer

variable {n : ℕ}

private lemma mulC2_eq_comp {α : ℝ≥0} (hα : α ≤ 1) {τ : ℝ} (hτ : 0 < τ)
    (χ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ) :
    mulC2 hα hτ χ u = (ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ hα χ u :=
  ParabolicC2HolderSpace.ext fun p ↦ by
    rw [mulC2_apply, ContinuousLinearMap.compParabolicC2Holder₂_apply,
      ContinuousLinearMap.mul_apply']

/-- The global Euclidean heat operator `∂ₜ - Δ` on `ParabolicC2HolderSpace`. -/
def heatOpL {α : ℝ≥0} (hα : α ≤ 1) {τ : ℝ} {hτ : 0 < τ} :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ →L[ℝ]
      HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
  parabolicOperatorL hα (HolderSpace.const (traceL (E := EuclideanSpace ℝ (Fin n)) (F := ℝ))) 0 0

@[simp]
theorem heatOpL_apply {α : ℝ≥0} (hα : α ≤ 1) {τ : ℝ} {hτ : 0 < τ}
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    heatOpL hα u p = timeDerivL u p - traceL (spatialSecondFDerivL u p) := by
  simp [heatOpL, parabolicOperatorL_apply]

theorem heatOpL_apply_laplacian {α : ℝ≥0} (hα : α ≤ 1) {τ : ℝ} {hτ : 0 < τ}
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    heatOpL hα u p =
      timeDerivL u p - Δ (fun y ↦ u (slabMk y (slabTime p))) p.1.space := by
  rw [heatOpL_apply, laplacian_eq_traceL, u.fderiv_fderiv_eq (slabTime p) p.1.space,
    slabMk_space_slabTime]

@[simp]
theorem heatOpL_heatDuhamelPotentialL {α τ : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hτ : (0 : ℝ) < τ) (g : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ) :
    heatOpL hα₁.le (heatDuhamelPotentialL hα₀ hα₁ hτ g) = g := by
  ext p
  rw [heatOpL_apply_laplacian, timeDerivL_heatDuhamelPotentialL_eq_laplacian_add,
    add_sub_cancel_left]

/-- Cylinder parabolic operator `∂ₜu - Δu + ⟨b, ∇u⟩ + c·u` in `CylHolder α Ω τ`. -/
def parabolicOpCyl {α : ℝ≥0} (hα : α ≤ 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ} (hτ : 0 < τ)
    (b_cyl : HolderSpace α (closure (parabolicCylinder Ω τ)) (EuclideanSpace ℝ (Fin n)))
    (c_cyl : CylHolder α Ω τ)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ) :
    CylHolder α Ω τ :=
  restrictToCyl α Ω hτ (heatOpL hα u) +
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).compHolder₂
      (HolderSpace.compLipschitzL (cylToSlab hτ) (isometry_cylToSlab hτ).lipschitzWith
        (spatialFDerivHolderL hα u)) b_cyl +
    (ContinuousLinearMap.mul ℝ ℝ).compHolder₂ c_cyl
      (restrictToCyl α Ω hτ (valueHolderL hα u))

theorem parabolicOpCyl_apply {α : ℝ≥0} (hα : α ≤ 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ} (hτ : 0 < τ)
    (b_cyl : HolderSpace α (closure (parabolicCylinder Ω τ)) (EuclideanSpace ℝ (Fin n)))
    (c_cyl : CylHolder α Ω τ)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (p : closure (parabolicCylinder Ω τ)) :
    parabolicOpCyl hα hτ b_cyl c_cyl u p =
      timeDerivL u (cylToSlab hτ p) -
        Δ (fun y ↦ u (slabMk y (slabTime (cylToSlab hτ p)))) p.1.space +
        ⟪b_cyl p, gradient (fun y ↦ u (slabMk y (slabTime (cylToSlab hτ p)))) p.1.space⟫_ℝ +
        c_cyl p * u (cylToSlab hτ p) := by
  have hgrad : spatialFDerivL u (cylToSlab hτ p) (b_cyl p) =
      ⟪b_cyl p, gradient (fun y ↦ u (slabMk y (slabTime (cylToSlab hτ p)))) p.1.space⟫_ℝ := by
    rw [real_inner_comm, inner_gradient_eq_fderiv,
      (u.hasSpatialFDerivAt (slabTime (cylToSlab hτ p)) p.1.space).fderiv]
    have hmk : slabMk p.1.space (slabTime (cylToSlab hτ p)) = cylToSlab hτ p := by
      simpa only [coe_cylToSlab] using slabMk_space_slabTime (cylToSlab hτ p)
    rw [hmk]
  simp only [parabolicOpCyl, HolderSpace.add_apply, restrictToCyl_apply,
    ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.mul_apply', HolderSpace.compLipschitzL_apply,
    spatialFDerivHolderL_apply, valueHolderL_apply, heatOpL_apply_laplacian, coe_cylToSlab,
    hgrad]

/-- Interior cutoff lifted to `ParabolicC2HolderSpace`. -/
def interiorCutoffC2 {α : ℝ≥0}
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (P : NeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    {τ : ℝ} (hτ : 0 < τ) :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ :=
  liftSpatialC2 hτ P.zeta0 P.zeta0Const P.zeta0Const_nonneg P.contDiff_zeta0
    (fun x ↦ abs_le.mpr ⟨by linarith [P.zeta0_nonneg x], P.zeta0_le_one x⟩)
    P.norm_fderiv_zeta0 P.norm_fderiv2_zeta0 P.hold_fderiv2_zeta0

/-- Boundary cutoff `j` lifted to `ParabolicC2HolderSpace`. -/
def boundaryCutoffC2 {α : ℝ≥0}
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (P : NeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    (j : Fin n → ℤ) {τ : ℝ} (hτ : 0 < τ) :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ :=
  liftSpatialC2 hτ (P.zeta j) P.zetaConst P.zetaConst_nonneg (P.contDiff_zeta j)
    (fun x ↦ abs_le.mpr ⟨by linarith [P.zeta_nonneg j x], P.zeta_le_one j x⟩)
    (P.norm_fderiv_zeta j) (P.norm_fderiv2_zeta j) (P.hold_fderiv2_zeta j)

/-- Interior Duhamel potential `v₀(f)`. -/
def regInteriorPot {α τ : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (P : NeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    (hτ : (0 : ℝ) < τ) (f : CylHolder α D.interiorSet (τ : ℝ)) :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ :=
  heatDuhamelPotentialL hα₀ hα₁ hτ (extInterior0 hα₀ hα₁ P hτ f)

/-- Boundary even-reflected Duhamel potential `vⱼ(f)` in straightened coordinates. -/
def regBdryPot (hn : 0 < n) {α τ : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ} (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : NeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r) {j : Fin n → ℤ}
    (hj : j ∈ P.bdryIdx) (hτ : (0 : ℝ) < τ) (f : CylHolder α D.interiorSet (τ : ℝ)) :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ :=
  heatDuhamelPotentialL hα₀ hα₁ hτ (extBoundaryEven hn hα₀ hα₁ hr h4r P hj hτ f)

/-- Pulled-back boundary potential `wⱼ(f) = vⱼ(f) ∘ Φⱼ⁻¹`. -/
def regBdryPullback (hn : 0 < n) {α τ : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv) (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : NeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r) {j : Fin n → ℤ}
    (hj : j ∈ P.bdryIdx) (hτ : (0 : ℝ) < τ) (f : CylHolder α D.interiorSet (τ : ℝ)) :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ :=
  pullbackParabolicC2 hα₀ hα₁ hK₂i hKδi (P.chart j) hτ
    (regBdryPot hn hα₀ hα₁ hr h4r P hj hτ f)

/-- Localized parabolic Neumann right regularizer
`R(f) = χ₀ v₀(f) + ∑_{j ∈ J_bdry} χⱼ wⱼ(f)`. -/
def regularizer (hn : 0 < n) {α τ : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv) (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : NeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    (hτ : (0 : ℝ) < τ) (f : CylHolder α D.interiorSet (τ : ℝ)) :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ :=
  mulC2 hα₁.le hτ (interiorCutoffC2 P hτ) (regInteriorPot hα₀ hα₁ P hτ f) +
    ∑ j ∈ P.bdryIdx,
      if hj : j ∈ P.bdryIdx then
        mulC2 hα₁.le hτ (boundaryCutoffC2 P j hτ)
          (regBdryPullback hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f)
      else 0

theorem regularizer_sub (hn : 0 < n) {α τ : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv) (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : NeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    (hτ : (0 : ℝ) < τ) (f₁ f₂ : CylHolder α D.interiorSet (τ : ℝ)) :
    regularizer hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ (f₁ - f₂) =
      regularizer hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ f₁ -
      regularizer hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ f₂ := by
  have h0 : regInteriorPot hα₀ hα₁ P hτ (f₁ - f₂) =
      regInteriorPot hα₀ hα₁ P hτ f₁ - regInteriorPot hα₀ hα₁ P hτ f₂ := by
    simp [regInteriorPot, extInterior0_sub]
  have hb : ∀ j (hj : j ∈ P.bdryIdx),
      regBdryPullback hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ (f₁ - f₂) =
      regBdryPullback hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f₁ -
      regBdryPullback hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f₂ := fun j hj ↦ by
    simp [regBdryPullback, regBdryPot, extBoundaryEven_sub]
  simp only [regularizer, h0, mulC2_sub]
  have hsum : (∑ j ∈ P.bdryIdx,
      if hj : j ∈ P.bdryIdx then
        mulC2 hα₁.le hτ (boundaryCutoffC2 P j hτ)
          (regBdryPullback hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ (f₁ - f₂))
      else 0) =
      (∑ j ∈ P.bdryIdx,
        if hj : j ∈ P.bdryIdx then
          mulC2 hα₁.le hτ (boundaryCutoffC2 P j hτ)
            (regBdryPullback hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f₁)
        else 0) -
      (∑ j ∈ P.bdryIdx,
        if hj : j ∈ P.bdryIdx then
          mulC2 hα₁.le hτ (boundaryCutoffC2 P j hτ)
            (regBdryPullback hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f₂)
        else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [hj, ↓reduceDIte, hb j hj, mulC2_sub]
  rw [hsum]
  abel

theorem regularizer_zero_init (hn : 0 < n) {α τ : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv) (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : NeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    (hτ : (0 : ℝ) < τ) (f : CylHolder α D.interiorSet (τ : ℝ))
    (x : EuclideanSpace ℝ (Fin n)) :
    regularizer hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ f
      (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0 := by
  have hv0 : regInteriorPot hα₀ hα₁ P hτ f (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0 := by
    simp [regInteriorPot]
  have hvb : ∀ j (hj : j ∈ P.bdryIdx),
      regBdryPullback hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f
        (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0 := fun j hj ↦ by
    rw [regBdryPullback, pullbackParabolicC2_apply, slabSpaceMap_slabMk]
    simp [regBdryPot]
  have hval : valueL (regularizer hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ f)
      (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0 := by
    rw [regularizer, map_add, map_sum, _root_.add_apply]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    have h1 : valueL (mulC2 hα₁.le hτ (interiorCutoffC2 P hτ) (regInteriorPot hα₀ hα₁ P hτ f))
        (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0 := by
      simp [hv0]
    have h2 : ∑ j ∈ P.bdryIdx,
        valueL (if hj : j ∈ P.bdryIdx then
          mulC2 hα₁.le hτ (boundaryCutoffC2 P j hτ)
            (regBdryPullback hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f)
        else 0) (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp [hj, hvb j hj]
    rw [h1, h2, add_zero]
  simpa only [valueL_apply] using hval

theorem regularizer_neumann (hn : 0 < n) {α τ : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} (hD : IsSmoothNeumannDomain (α : ℝ) D)
    {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv) (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : NeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    (hτ : (0 : ℝ) < τ) (f : CylHolder α D.interiorSet (τ : ℝ))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D.boundarySet) (t : Icc (0 : ℝ) (τ : ℝ)) :
    ⟪gradient (fun y ↦ regularizer hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ f (slabMk y t)) x,
      D.outwardNormal x⟫_ℝ = 0 := by
  set u := regularizer hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ f
  rw [inner_gradient_eq_fderiv, (u.hasSpatialFDerivAt t x).fderiv]
  change spatialFDerivL (regularizer hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ f)
    (slabMk x t) (D.outwardNormal x) = 0
  rw [regularizer, map_add, map_sum, _root_.add_apply]
  simp only [FunLike.coe_sum, Finset.sum_apply, _root_.add_apply]
  have h0 : spatialFDerivL
      (mulC2 hα₁.le hτ (interiorCutoffC2 P hτ) (regInteriorPot hα₀ hα₁ P hτ f))
      (slabMk x t) (D.outwardNormal x) = 0 := by
    rw [mulC2_eq_comp, ContinuousLinearMap.spatialFDerivL_compParabolicC2Holder₂]
    simp only [ContinuousLinearMap.mul_apply', interiorCutoffC2, liftSpatialC2_apply,
      spatialFDerivL_liftSpatialC2, space_slabMk]
    have hx_not : x ∉ D.interiorSet := by
      rw [hD.boundarySet_eq] at hx
      intro hmem
      exact hx.2 (hD.isOpen.interior_eq.symm ▸ hmem)
    have hζ0 : P.zeta0 x = 0 := by
      by_contra hne
      exact hx_not (P.tsupport_zeta0_subset (subset_tsupport _ hne))
    have hdζ0 : fderiv ℝ P.zeta0 x (D.outwardNormal x) = 0 := by
      rw [← inner_gradient_eq_fderiv]; exact P.zeta0_neumann x hx
    rw [hζ0, hdζ0]; ring
  have hb : ∑ j ∈ P.bdryIdx,
      spatialFDerivL (if hj : j ∈ P.bdryIdx then
        mulC2 hα₁.le hτ (boundaryCutoffC2 P j hτ)
          (regBdryPullback hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f)
      else 0) (slabMk x t) (D.outwardNormal x) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    simp only [hj, ↓reduceDIte]
    rw [mulC2_eq_comp, ContinuousLinearMap.spatialFDerivL_compParabolicC2Holder₂]
    simp only [ContinuousLinearMap.mul_apply', boundaryCutoffC2, liftSpatialC2_apply,
      spatialFDerivL_liftSpatialC2, space_slabMk]
    have hdζ : fderiv ℝ (P.zeta j) x (D.outwardNormal x) = 0 := by
      rw [← inner_gradient_eq_fderiv]; exact P.zeta_neumann j hj x hx
    rw [hdζ, zero_mul, add_zero]
    by_cases hζ0 : P.zeta j x = 0
    · rw [hζ0, zero_mul]
    · set wj := regBdryPullback hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f
      set vj := regBdryPot hn hα₀ hα₁ hr h4r P hj hτ f
      set w := (P.chart j).invFun x
      have hts : x ∈ tsupport (P.zeta j) := subset_tsupport _ hζ0
      have hnw : ‖w‖ ≤ Real.sqrt 2 * r := P.tsupport_zeta_inv_subset j hj x hts
      have hsqrt2 : Real.sqrt 2 < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hw_lt : ‖w‖ < ρ₁ := by nlinarith
      have hvw : verticalCoord w = 0 :=
        ((P.chart j).mem_boundary_iff w hw_lt).mp (by rwa [(P.chart j).right_inv])
      have hcomp_eq : (fun y ↦ wj (slabMk y t)) ∘ (P.chart j).toFun = fun z ↦ vj (slabMk z t) := by
        funext z
        simp only [Function.comp_apply, wj, vj, regBdryPullback, pullbackParabolicC2_apply,
          slabSpaceMap_slabMk, (P.chart j).left_inv]
      have hfd_vert :
          fderiv ℝ ((fun y ↦ wj (slabMk y t)) ∘ (P.chart j).toFun) w (verticalBasisVec hn) = 0 := by
        rw [hcomp_eq, (vj.hasSpatialFDerivAt t w).fderiv]
        exact spatialFDerivL_heatDuhamelPotentialL_verticalBasisVec_eq_zero hn hα₀ hα₁ hτ
          (extBoundaryEven hn hα₀ hα₁ hr h4r P hj hτ f)
          (extBoundaryEven_verticalReflect hn hα₀ hα₁ hr h4r P hj hτ f) t hvw
      have hgrad_w : ⟪gradient (fun y ↦ wj (slabMk y t)) x, D.outwardNormal x⟫_ℝ = 0 := by
        have hiff := (P.chart j).neumann_iff hn w hw_lt hvw (fun y ↦ wj (slabMk y t))
          (by rw [(P.chart j).right_inv]; exact (wj.hasSpatialFDerivAt t x).differentiableAt)
        rw [(P.chart j).right_inv] at hiff
        exact hiff.mpr hfd_vert
      have hfd_w : spatialFDerivL wj (slabMk x t) (D.outwardNormal x) = 0 := by
        rw [← (wj.hasSpatialFDerivAt t x).fderiv, ← inner_gradient_eq_fderiv]
        exact hgrad_w
      rw [hfd_w, mul_zero]
  rw [h0, hb, add_zero]

/-- Principal frozen-coefficient error term of the right regularizer on `closure Q_τ`. -/
def errPrin (hn : 0 < n) {α τ : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : NeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    (hτ : (0 : ℝ) < τ) (f : CylHolder α D.interiorSet (τ : ℝ)) :
    CylHolder α D.interiorSet (τ : ℝ) :=
  -restrictToCyl α D.interiorSet hτ
    (∑ j ∈ P.bdryIdx,
      if hj : j ∈ P.bdryIdx then
        (ContinuousLinearMap.mul ℝ ℝ).compHolder₂
          (valueHolderL hα₁.le (boundaryCutoffC2 P j hτ))
          (pullbackPrincipalErr hα₀ hα₁ hK₂i (P.chart j) hτ
            (regBdryPot hn hα₀ hα₁ hr h4r P hj hτ f))
      else 0)

/-- Lower-order curvature error term of the right regularizer on `closure Q_τ`. -/
def errLow (hn : 0 < n) {α τ : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (hKδi : 0 ≤ K_δ_inv) (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : NeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    (hτ : (0 : ℝ) < τ) (f : CylHolder α D.interiorSet (τ : ℝ)) :
    CylHolder α D.interiorSet (τ : ℝ) :=
  -restrictToCyl α D.interiorSet hτ
    (∑ j ∈ P.bdryIdx,
      if hj : j ∈ P.bdryIdx then
        (ContinuousLinearMap.mul ℝ ℝ).compHolder₂
          (valueHolderL hα₁.le (boundaryCutoffC2 P j hτ))
          (pullbackLowerErr hα₁ hKδi (P.chart j) hτ
            (regBdryPot hn hα₀ hα₁ hr h4r P hj hτ f))
      else 0)

/-- Cutoff commutator error term of the right regularizer on `closure Q_τ`. -/
def errComm (hn : 0 < n) {α τ : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv) (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : NeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    (hτ : (0 : ℝ) < τ) (f : CylHolder α D.interiorSet (τ : ℝ)) :
    CylHolder α D.interiorSet (τ : ℝ) :=
  restrictToCyl α D.interiorSet hτ
    ((heatOpL hα₁.le
        (mulC2 hα₁.le hτ (interiorCutoffC2 P hτ) (regInteriorPot hα₀ hα₁ P hτ f)) -
      (ContinuousLinearMap.mul ℝ ℝ).compHolder₂
        (valueHolderL hα₁.le (interiorCutoffC2 P hτ))
        (heatOpL hα₁.le (regInteriorPot hα₀ hα₁ P hτ f))) +
    ∑ j ∈ P.bdryIdx,
      if hj : j ∈ P.bdryIdx then
        heatOpL hα₁.le
          (mulC2 hα₁.le hτ (boundaryCutoffC2 P j hτ)
            (regBdryPullback hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f)) -
        (ContinuousLinearMap.mul ℝ ℝ).compHolder₂
          (valueHolderL hα₁.le (boundaryCutoffC2 P j hτ))
          (heatOpL hα₁.le (regBdryPullback hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f))
      else 0)

/-- Lower-order drift and potential error term `⟨b, ∇(R f)⟩ + c (R f)` on `closure Q_τ`. -/
def errBC (hn : 0 < n) {α τ : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv) (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : NeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    (hτ : (0 : ℝ) < τ)
    (b_cyl : HolderSpace α (closure (parabolicCylinder D.interiorSet (τ : ℝ)))
      (EuclideanSpace ℝ (Fin n)))
    (c_cyl : CylHolder α D.interiorSet (τ : ℝ))
    (f : CylHolder α D.interiorSet (τ : ℝ)) :
    CylHolder α D.interiorSet (τ : ℝ) :=
  (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).compHolder₂
      (HolderSpace.compLipschitzL (cylToSlab hτ) (isometry_cylToSlab hτ).lipschitzWith
        (spatialFDerivHolderL hα₁.le
          (regularizer hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ f))) b_cyl +
    (ContinuousLinearMap.mul ℝ ℝ).compHolder₂ c_cyl
      (restrictToCyl α D.interiorSet hτ
        (valueHolderL hα₁.le (regularizer hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ f)))

/-- Exact right-regularizer error decomposition in `CylHolder α D.interiorSet τ`:
`L (R f) - f = errPrin f + errLow f + errComm f + errBC f`. -/
theorem parabolicOpCyl_regularizer_sub (hn : 0 < n) {α τ : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv) (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : NeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    (hτ : (0 : ℝ) < τ)
    (b_cyl : HolderSpace α (closure (parabolicCylinder D.interiorSet (τ : ℝ)))
      (EuclideanSpace ℝ (Fin n)))
    (c_cyl : CylHolder α D.interiorSet (τ : ℝ))
    (f : CylHolder α D.interiorSet (τ : ℝ)) :
    parabolicOpCyl hα₁.le hτ b_cyl c_cyl
        (regularizer hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ f) - f =
      errPrin hn hα₀ hα₁ hK₂i hr h4r P hτ f +
      errLow hn hα₀ hα₁ hKδi hr h4r P hτ f +
      errComm hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ f +
      errBC hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ b_cyl c_cyl f := by
  ext p
  have hpart := partition_ext_sum_eq hn hα₀ hα₁ hr h4r P hτ f p
  have hv0_eq : heatOpL hα₁.le (regInteriorPot hα₀ hα₁ P hτ f) (cylToSlab hτ p) =
      extInterior0 hα₀ hα₁ P hτ f (cylToSlab hτ p) := by
    rw [regInteriorPot, heatOpL_heatDuhamelPotentialL]
  have hw_eq : ∀ j (hj : j ∈ P.bdryIdx),
      heatOpL hα₁.le (regBdryPullback hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f) (cylToSlab hτ p) =
      extBoundaryEven hn hα₀ hα₁ hr h4r P hj hτ f
        (slabSpaceMap (P.chart j).invFun (cylToSlab hτ p)) -
      pullbackPrincipalErr hα₀ hα₁ hK₂i (P.chart j) hτ
        (regBdryPot hn hα₀ hα₁ hr h4r P hj hτ f) (cylToSlab hτ p) -
      pullbackLowerErr hα₁ hKδi (P.chart j) hτ
        (regBdryPot hn hα₀ hα₁ hr h4r P hj hτ f) (cylToSlab hτ p) := fun j hj ↦ by
    rw [heatOpL_apply, regBdryPullback, timeDerivL_pullbackParabolicC2,
      laplacian_pullbackParabolicC2_eq]
    have hpot := congrArg (fun g ↦ g (slabSpaceMap (P.chart j).invFun (cylToSlab hτ p)))
      (heatOpL_heatDuhamelPotentialL hα₀ hα₁ hτ
        (extBoundaryEven hn hα₀ hα₁ hr h4r P hj hτ f))
    rw [heatOpL_apply] at hpot
    change timeDerivL (regBdryPot hn hα₀ hα₁ hr h4r P hj hτ f)
        (slabSpaceMap (P.chart j).invFun (cylToSlab hτ p)) - _ = _
    have hpot' : timeDerivL (regBdryPot hn hα₀ hα₁ hr h4r P hj hτ f)
        (slabSpaceMap (P.chart j).invFun (cylToSlab hτ p)) -
        traceL (spatialSecondFDerivL (regBdryPot hn hα₀ hα₁ hr h4r P hj hτ f)
          (slabSpaceMap (P.chart j).invFun (cylToSlab hτ p))) =
        extBoundaryEven hn hα₀ hα₁ hr h4r P hj hτ f
          (slabSpaceMap (P.chart j).invFun (cylToSlab hτ p)) := hpot
    linarith
  have hsum_bdry :
      ∑ j ∈ P.bdryIdx,
        (if hj : j ∈ P.bdryIdx then
          heatOpL hα₁.le (mulC2 hα₁.le hτ (boundaryCutoffC2 P j hτ)
            (regBdryPullback hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f))
        else 0) (cylToSlab hτ p) =
      (∑ j ∈ P.bdryIdx, P.zeta j p.1.space *
        (if hj : j ∈ P.bdryIdx then
          extBoundaryEven hn hα₀ hα₁ hr h4r P hj hτ f
            (slabSpaceMap (P.chart j).invFun (cylToSlab hτ p))
        else 0)) -
      (∑ j ∈ P.bdryIdx,
        (if hj : j ∈ P.bdryIdx then
          (ContinuousLinearMap.mul ℝ ℝ).compHolder₂
            (valueHolderL hα₁.le (boundaryCutoffC2 P j hτ))
            (pullbackPrincipalErr hα₀ hα₁ hK₂i (P.chart j) hτ
              (regBdryPot hn hα₀ hα₁ hr h4r P hj hτ f))
        else 0) (cylToSlab hτ p)) -
      (∑ j ∈ P.bdryIdx,
        (if hj : j ∈ P.bdryIdx then
          (ContinuousLinearMap.mul ℝ ℝ).compHolder₂
            (valueHolderL hα₁.le (boundaryCutoffC2 P j hτ))
            (pullbackLowerErr hα₁ hKδi (P.chart j) hτ
              (regBdryPot hn hα₀ hα₁ hr h4r P hj hτ f))
        else 0) (cylToSlab hτ p)) +
      (∑ j ∈ P.bdryIdx,
        (if hj : j ∈ P.bdryIdx then
          heatOpL hα₁.le (mulC2 hα₁.le hτ (boundaryCutoffC2 P j hτ)
            (regBdryPullback hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f)) -
          (ContinuousLinearMap.mul ℝ ℝ).compHolder₂
            (valueHolderL hα₁.le (boundaryCutoffC2 P j hτ))
            (heatOpL hα₁.le (regBdryPullback hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f))
        else 0) (cylToSlab hτ p)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [hj, ↓reduceDIte, HolderSpace.sub_apply, ContinuousLinearMap.compHolder₂_apply,
      ContinuousLinearMap.mul_apply', valueHolderL_apply, boundaryCutoffC2,
      liftSpatialC2_apply, coe_cylToSlab]
    rw [hw_eq j hj]
    ring
  simp only [parabolicOpCyl, errPrin, errLow, errComm, errBC, HolderSpace.sub_apply,
    HolderSpace.add_apply, HolderSpace.neg_apply, restrictToCyl_apply]
  have hheat : heatOpL hα₁.le (regularizer hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ f) (cylToSlab hτ p) =
      heatOpL hα₁.le (mulC2 hα₁.le hτ (interiorCutoffC2 P hτ) (regInteriorPot hα₀ hα₁ P hτ f))
        (cylToSlab hτ p) +
      ∑ j ∈ P.bdryIdx,
        (if hj : j ∈ P.bdryIdx then
          heatOpL hα₁.le (mulC2 hα₁.le hτ (boundaryCutoffC2 P j hτ)
            (regBdryPullback hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f))
        else 0) (cylToSlab hτ p) := by
    rw [regularizer, map_add, map_sum, HolderSpace.add_apply, HolderSpace.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [hj, ↓reduceDIte]
  rw [hheat, hsum_bdry]
  simp only [HolderSpace.sum_apply, ContinuousLinearMap.compHolder₂_apply,
    ContinuousLinearMap.mul_apply', valueHolderL_apply, interiorCutoffC2, liftSpatialC2_apply,
    coe_cylToSlab, hv0_eq]
  linarith [hpart]

/-- Linearity (difference formula) of the parabolic operator `parabolicOpCyl`. -/
theorem parabolicOpCyl_sub {α : ℝ≥0} (hα : α ≤ 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ} (hτ : 0 < τ)
    (b_cyl : HolderSpace α (closure (parabolicCylinder Ω τ)) (EuclideanSpace ℝ (Fin n)))
    (c_cyl : CylHolder α Ω τ)
    (u₁ u₂ : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ) :
    parabolicOpCyl hα hτ b_cyl c_cyl (u₁ - u₂) =
      parabolicOpCyl hα hτ b_cyl c_cyl u₁ - parabolicOpCyl hα hτ b_cyl c_cyl u₂ := by
  ext p
  simp only [parabolicOpCyl, HolderSpace.add_apply, HolderSpace.sub_apply, restrictToCyl_apply,
    ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.mul_apply', HolderSpace.compLipschitzL_apply,
    spatialFDerivHolderL_apply, valueHolderL_apply, map_sub, _root_.sub_apply]
  ring

end RightRegularizer

/-! ### Section 2: Two-Stage Contraction and Short-Time Solver -/

section TwoStageContraction

variable {n : ℕ}

private lemma norm_sum_parabolicC2_le {ι : Type*} {α : ℝ≥0} {τ : ℝ} {hτ : 0 < τ}
    (s : Finset ι) (g : ι → ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ) :
    ‖∑ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖g i‖ := by
  rw [ParabolicC2HolderSpace.norm_eq, map_sum, map_sum, map_sum, map_sum]
  simp_rw [ParabolicC2HolderSpace.norm_eq, Finset.sum_add_distrib]
  linarith [norm_sum_le s (fun i ↦ valueL (g i)), norm_sum_le s (fun i ↦ spatialFDerivL (g i)),
    norm_sum_le s (fun i ↦ spatialSecondFDerivL (g i)), norm_sum_le s (fun i ↦ timeDerivL (g i))]

private lemma norm_regularizer_le (hn : 0 < n) {α τ : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv) (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : NeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    (hτ : (0 : ℝ) < τ) {C_D : ℝ} (hCD_nn : 0 ≤ C_D)
    (hCD : ∀ g : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      ‖heatDuhamelPotentialL hα₀ hα₁ hτ g‖ ≤ C_D * ‖g‖)
    (f : CylHolder α D.interiorSet (τ : ℝ)) :
    ‖regularizer hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ f‖ ≤
      (1200 * (1 + 3 * P.zeta0Const) * C_D * (2 + P.eta0HolderConst) +
        (P.bdryIdx.card : ℝ) *
          (1200 * (1 + 3 * P.zetaConst) *
            (5 + 2 * (6 + K₂_inv) ^ 2 + 48 * (K₂_inv + K_δ_inv)) *
            C_D * (3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ)))) * ‖f‖ := by
  have hζ0 : ‖interiorCutoffC2 P hτ‖ ≤ 1 + 3 * P.zeta0Const := by
    rw [interiorCutoffC2]; exact norm_liftSpatialC2_le ..
  have hv0 : ‖regInteriorPot hα₀ hα₁ P hτ f‖ ≤ C_D * ((2 + P.eta0HolderConst) * ‖f‖) := by
    have heq : ‖regInteriorPot hα₀ hα₁ P hτ f‖ =
        ‖heatDuhamelPotentialL hα₀ hα₁ hτ (extInterior0 hα₀ hα₁ P hτ f)‖ := by
      rw [ParabolicC2HolderSpace.norm_eq, ParabolicC2HolderSpace.norm_eq]; rfl
    rw [heq]
    exact (hCD _).trans (mul_le_mul_of_nonneg_left (norm_extInterior0_le hα₀ hα₁ P hτ f) hCD_nn)
  have hterm0 :
      ‖mulC2 hα₁.le hτ (interiorCutoffC2 P hτ) (regInteriorPot hα₀ hα₁ P hτ f)‖ ≤
        1200 * (1 + 3 * P.zeta0Const) * C_D * (2 + P.eta0HolderConst) * ‖f‖ := by
    have h1 := norm_mulC2_le hα₁.le hτ (interiorCutoffC2 P hτ) (regInteriorPot hα₀ hα₁ P hτ f)
    have hnn0 : 0 ≤ 1 + 3 * P.zeta0Const := by linarith [P.zeta0Const_nonneg]
    calc _ ≤ 1200 * (1 + 3 * P.zeta0Const) * (C_D * ((2 + P.eta0HolderConst) * ‖f‖)) :=
          h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hζ0 (by norm_num)) hv0
            (norm_nonneg _) (by positivity))
      _ = _ := by ring
  have htermb : ∀ j ∈ P.bdryIdx,
      ‖if hj : j ∈ P.bdryIdx then
        mulC2 hα₁.le hτ (boundaryCutoffC2 P j hτ)
          (regBdryPullback hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f)
      else 0‖ ≤
        1200 * (1 + 3 * P.zetaConst) *
          (5 + 2 * (6 + K₂_inv) ^ 2 + 48 * (K₂_inv + K_δ_inv)) *
          C_D * (3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ)) * ‖f‖ := fun j hj ↦ by
    simp only [hj, ↓reduceDIte]
    have hζj : ‖boundaryCutoffC2 P j hτ‖ ≤ 1 + 3 * P.zetaConst := by
      rw [boundaryCutoffC2]; exact norm_liftSpatialC2_le ..
    have hvj : ‖regBdryPot hn hα₀ hα₁ hr h4r P hj hτ f‖ ≤
        C_D * ((3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ)) * ‖f‖) := by
      have heq : ‖regBdryPot hn hα₀ hα₁ hr h4r P hj hτ f‖ =
          ‖heatDuhamelPotentialL hα₀ hα₁ hτ (extBoundaryEven hn hα₀ hα₁ hr h4r P hj hτ f)‖ := by
        rw [ParabolicC2HolderSpace.norm_eq, ParabolicC2HolderSpace.norm_eq]; rfl
      rw [heq]
      exact (hCD _).trans (mul_le_mul_of_nonneg_left
        (norm_extBoundaryEven_le hn hα₀ hα₁ hr h4r P hj hτ f) hCD_nn)
    have hwj : ‖regBdryPullback hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f‖ ≤
        (5 + 2 * (6 + K₂_inv) ^ 2 + 48 * (K₂_inv + K_δ_inv)) *
          (C_D * ((3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ)) * ‖f‖)) := by
      rw [regBdryPullback]
      exact (norm_pullbackParabolicC2_apply_le ..).trans
        (mul_le_mul_of_nonneg_left hvj (by positivity))
    have hnnj : 0 ≤ 1 + 3 * P.zetaConst := by linarith [P.zetaConst_nonneg]
    calc _ ≤ 1200 * ‖boundaryCutoffC2 P j hτ‖ *
          ‖regBdryPullback hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f‖ := norm_mulC2_le ..
      _ ≤ 1200 * (1 + 3 * P.zetaConst) *
          ((5 + 2 * (6 + K₂_inv) ^ 2 + 48 * (K₂_inv + K_δ_inv)) *
            (C_D * ((3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ)) * ‖f‖))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hζj (by norm_num)) hwj
            (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hsum : ‖∑ j ∈ P.bdryIdx,
      if hj : j ∈ P.bdryIdx then
        mulC2 hα₁.le hτ (boundaryCutoffC2 P j hτ)
          (regBdryPullback hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f)
      else 0‖ ≤
      (P.bdryIdx.card : ℝ) *
        (1200 * (1 + 3 * P.zetaConst) *
          (5 + 2 * (6 + K₂_inv) ^ 2 + 48 * (K₂_inv + K_δ_inv)) *
          C_D * (3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ)) * ‖f‖) :=
    (norm_sum_parabolicC2_le P.bdryIdx _).trans ((Finset.sum_le_sum htermb).trans_eq (by simp))
  have hreg_eq : ‖regularizer hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ f‖ ≤
      ‖mulC2 hα₁.le hτ (interiorCutoffC2 P hτ) (regInteriorPot hα₀ hα₁ P hτ f)‖ +
      ‖∑ j ∈ P.bdryIdx,
        if hj : j ∈ P.bdryIdx then
          mulC2 hα₁.le hτ (boundaryCutoffC2 P j hτ)
            (regBdryPullback hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f)
        else 0‖ := by
    rw [regularizer, ParabolicC2HolderSpace.norm_eq, ParabolicC2HolderSpace.norm_eq,
      ParabolicC2HolderSpace.norm_eq, map_add, map_add, map_add, map_add]
    generalize mulC2 hα₁.le hτ (interiorCutoffC2 P hτ) (regInteriorPot hα₀ hα₁ P hτ f) = u0
    generalize (∑ j ∈ P.bdryIdx,
      if hj : j ∈ P.bdryIdx then
        mulC2 hα₁.le hτ (boundaryCutoffC2 P j hτ)
          (regBdryPullback hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f)
      else 0) = ub
    linarith [norm_add_le (valueL u0) (valueL ub),
      norm_add_le (spatialFDerivL u0) (spatialFDerivL ub),
      norm_add_le (spatialSecondFDerivL u0) (spatialSecondFDerivL ub),
      norm_add_le (timeDerivL u0) (timeDerivL ub)]
  exact (hreg_eq.trans (add_le_add hterm0 hsum)).trans_eq (by ring)

private lemma norm_errPrin_le (hn : 0 < n) {α τ : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hr : 0 < r) (hr1 : r ≤ 1) (h4r : 4 * r ≤ ρ₁)
    (P : NeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    (hτ : (0 : ℝ) < τ) {C_D : ℝ} (hCD_nn : 0 ≤ C_D)
    (hCD : ∀ g : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      ‖heatDuhamelPotentialL hα₀ hα₁ hτ g‖ ≤ C_D * ‖g‖)
    (f : CylHolder α D.interiorSet (τ : ℝ)) :
    ‖errPrin hn hα₀ hα₁ hK₂i hr h4r P hτ f‖ ≤
      ((P.overlapPair : ℝ) * (6 * (n : ℝ) * K₂_inv * (7 + K₂_inv)) * C_D *
          (3 + 2 * P.etaHolderConst)) * r ^ (1 - (α : ℝ)) * ‖f‖ +
      ((P.overlapPair : ℝ) *
          (3 * (n : ℝ) * (3 * K₂_inv * r * (1 + 2 * max 1 P.zetaConst) + (K₂_inv + 4)) +
            (1 + 2 * r⁻¹ ^ (α : ℝ)) * (9 * (n : ℝ))) *
          C_D * (3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ))) *
        (τ : ℝ) ^ ((α : ℝ) / 2) * ‖f‖ := by
  let g : (Fin n → ℤ) → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ := fun j ↦
    if hj : j ∈ P.bdryIdx then
      (ContinuousLinearMap.mul ℝ ℝ).compHolder₂
        (valueHolderL hα₁.le (boundaryCutoffC2 P j hτ))
        (pullbackPrincipalErr hα₀ hα₁ hK₂i (P.chart j) hτ
          (regBdryPot hn hα₀ hα₁ hr h4r P hj hτ f))
    else 0
  have hrest : ‖errPrin hn hα₀ hα₁ hK₂i hr h4r P hτ f‖ ≤ ‖∑ j ∈ P.bdryIdx, g j‖ := by
    rw [errPrin, norm_neg]
    exact ((restrictToCyl α D.interiorSet hτ).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_restrictToCyl_le α D.interiorSet hτ))
  have hsupp : ∀ j ∈ P.bdryIdx, ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ,
      p.1.space ∉ tsupport (P.zeta j) → g j p = 0 := fun j hj p hp ↦ by
    dsimp only [g]
    simp only [hj, ↓reduceDIte, ContinuousLinearMap.compHolder₂_apply,
      ContinuousLinearMap.mul_apply', valueHolderL_apply, boundaryCutoffC2, liftSpatialC2_apply]
    have h0 : P.zeta j p.1.space = 0 := by
      by_contra hne; exact hp (subset_tsupport _ hne)
    rw [h0, zero_mul]
  have hMext : 0 ≤ 3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ) :=
    add_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) P.etaHolderConst_nonneg)
      (Real.rpow_nonneg (inv_nonneg.mpr hr.le) _))
  set M_ext := 3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ)
  set C_p1 := 6 * (n : ℝ) * K₂_inv * (7 + K₂_inv)
  set C_p2 := 3 * (n : ℝ) * (3 * K₂_inv * r * (1 + 2 * max 1 P.zetaConst) + (K₂_inv + 4))
  set M_H := C_p1 * r * (C_D * M_ext * ‖f‖) +
    C_p2 * ((τ : ℝ) ^ ((α : ℝ) / 2) * (C_D * M_ext * ‖f‖))
  set M_sup := 9 * (n : ℝ) * ((τ : ℝ) ^ ((α : ℝ) / 2) * (C_D * M_ext * ‖f‖))
  have hnorm : ∀ j ∈ P.bdryIdx, ‖g j‖ ≤ M_H := fun j hj ↦ by
    dsimp only [g]
    simp only [hj, ↓reduceDIte]
    have hζ_le : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ,
        ‖valueHolderL hα₁.le (boundaryCutoffC2 P j hτ) p‖ ≤ 1 := fun p ↦ by
      rw [valueHolderL_apply, boundaryCutoffC2, liftSpatialC2_apply, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [P.zeta_nonneg j p.1.space], P.zeta_le_one j p.1.space⟩
    have hζ_supp : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ,
        3 * r < ‖p.1.space - P.center j‖ →
        valueHolderL hα₁.le (boundaryCutoffC2 P j hτ) p = 0 := fun p hgt ↦ by
      rw [valueHolderL_apply, boundaryCutoffC2, liftSpatialC2_apply]
      by_contra hne
      linarith [P.tsupport_zeta_dist_center j hj p.1.space (subset_tsupport _ hne)]
    have hmain := norm_mul_pullbackPrincipalErr_le hα₀ hα₁ hK₂i hr (P.chart j) hτ
      (valueHolderL hα₁.le (boundaryCutoffC2 P j hτ)) hζ_le hζ_supp
      (regBdryPot hn hα₀ hα₁ hr h4r P hj hτ f)
    have hnn_ζ : (nnHolderNorm α (valueHolderL hα₁.le (boundaryCutoffC2 P j hτ) : _ → _) : ℝ) ≤
        1 + 2 * max 1 P.zetaConst := by
      have h1 : (nnHolderNorm α (valueHolderL hα₁.le (boundaryCutoffC2 P j hτ) : _ → _) : ℝ) ≤
          ‖valueHolderL hα₁.le (boundaryCutoffC2 P j hτ)‖ := by
        simpa only [HolderSpace.coe_toBoundedContinuousFunction] using
          (valueHolderL hα₁.le (boundaryCutoffC2 P j hτ)).nnHolderNorm_le
      exact h1.trans (norm_valueHolderL_liftSpatialC2_le hα₀ hα₁ hτ ..)
    have hvj : ‖regBdryPot hn hα₀ hα₁ hr h4r P hj hτ f‖ ≤ C_D * M_ext * ‖f‖ := by
      have heq : ‖regBdryPot hn hα₀ hα₁ hr h4r P hj hτ f‖ =
          ‖heatDuhamelPotentialL hα₀ hα₁ hτ (extBoundaryEven hn hα₀ hα₁ hr h4r P hj hτ f)‖ := by
        rw [ParabolicC2HolderSpace.norm_eq, ParabolicC2HolderSpace.norm_eq]; rfl
      rw [heq]
      have h1 := (hCD _).trans (mul_le_mul_of_nonneg_left
        (norm_extBoundaryEven_le hn hα₀ hα₁ hr h4r P hj hτ f) hCD_nn)
      simpa only [M_ext, mul_assoc] using h1
    have hD2 : ‖(spatialSecondFDerivL
        (regBdryPot hn hα₀ hα₁ hr h4r P hj hτ f)).toBoundedContinuousFunction‖ ≤
        (τ : ℝ) ^ ((α : ℝ) / 2) * (C_D * M_ext * ‖f‖) := by
      have h1 := norm_spatialSecondFDerivL_bcf_heatDuhamelPotentialL_le hα₀ hα₁ hτ
        (extBoundaryEven hn hα₀ hα₁ hr h4r P hj hτ f)
      have hvj' : ‖heatDuhamelPotentialL hα₀ hα₁ hτ
          (extBoundaryEven hn hα₀ hα₁ hr h4r P hj hτ f)‖ ≤ C_D * M_ext * ‖f‖ := by
        have heq : ‖regBdryPot hn hα₀ hα₁ hr h4r P hj hτ f‖ =
            ‖heatDuhamelPotentialL hα₀ hα₁ hτ (extBoundaryEven hn hα₀ hα₁ hr h4r P hj hτ f)‖ := by
          rw [ParabolicC2HolderSpace.norm_eq, ParabolicC2HolderSpace.norm_eq]; rfl
        rwa [← heq]
      exact h1.trans (mul_le_mul_of_nonneg_left hvj' (Real.rpow_nonneg τ.coe_nonneg _))
    refine hmain.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left hvj (by positivity)
    · have hcoef : 3 * (n : ℝ) * (3 * K₂_inv * r *
          (nnHolderNorm α (valueHolderL hα₁.le (boundaryCutoffC2 P j hτ) : _ → _) : ℝ) +
          (K₂_inv + 4)) ≤ C_p2 := by
        dsimp only [C_p2]; gcongr
      exact mul_le_mul hcoef hD2 (norm_nonneg _) (by positivity)
  have hbcf : ∀ j ∈ P.bdryIdx, ‖(g j).toBoundedContinuousFunction‖ ≤ M_sup := fun j hj ↦ by
    dsimp only [g]
    simp only [hj, ↓reduceDIte]
    have hζ_le : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ,
        ‖valueHolderL hα₁.le (boundaryCutoffC2 P j hτ) p‖ ≤ 1 := fun p ↦ by
      rw [valueHolderL_apply, boundaryCutoffC2, liftSpatialC2_apply, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [P.zeta_nonneg j p.1.space], P.zeta_le_one j p.1.space⟩
    have hvj' : ‖heatDuhamelPotentialL hα₀ hα₁ hτ
        (extBoundaryEven hn hα₀ hα₁ hr h4r P hj hτ f)‖ ≤ C_D * M_ext * ‖f‖ := by
      have h1 := (hCD _).trans (mul_le_mul_of_nonneg_left
        (norm_extBoundaryEven_le hn hα₀ hα₁ hr h4r P hj hτ f) hCD_nn)
      simpa only [M_ext, mul_assoc] using h1
    have hD2 : ‖(spatialSecondFDerivL
        (regBdryPot hn hα₀ hα₁ hr h4r P hj hτ f)).toBoundedContinuousFunction‖ ≤
        (τ : ℝ) ^ ((α : ℝ) / 2) * (C_D * M_ext * ‖f‖) :=
      (norm_spatialSecondFDerivL_bcf_heatDuhamelPotentialL_le hα₀ hα₁ hτ _).trans
        (mul_le_mul_of_nonneg_left hvj' (Real.rpow_nonneg τ.coe_nonneg _))
    exact (norm_bcf_mul_pullbackPrincipalErr_le hα₀ hα₁ hK₂i (P.chart j) hτ _ hζ_le _).trans
      (mul_le_mul_of_nonneg_left hD2 (by positivity))
  have hsum := norm_sum_supported_le hr P g hsupp (by positivity) (by positivity) hnorm hbcf
  have hr_dec : r * M_ext ≤ (3 + 2 * P.etaHolderConst) * r ^ (1 - (α : ℝ)) := by
    have hr_le : r ≤ r ^ (1 - (α : ℝ)) := by
      have h1 : (1 - (α : ℝ)) ≤ 1 := by linarith [show (0 : ℝ) < (α : ℝ) from hα₀]
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr hr1 h1
    have hrr : r * r⁻¹ ^ (α : ℝ) = r ^ (1 - (α : ℝ)) := by
      rw [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, ← Real.rpow_one_add' hr.le
        (by linarith [show (α : ℝ) < 1 from hα₁])]
      ring_nf
    calc r * M_ext = 3 * r + 2 * P.etaHolderConst * (r * r⁻¹ ^ (α : ℝ)) := by
          dsimp only [M_ext]; ring
      _ = 3 * r + 2 * P.etaHolderConst * r ^ (1 - (α : ℝ)) := by rw [hrr]
      _ ≤ 3 * r ^ (1 - (α : ℝ)) + 2 * P.etaHolderConst * r ^ (1 - (α : ℝ)) := by
          gcongr
      _ = (3 + 2 * P.etaHolderConst) * r ^ (1 - (α : ℝ)) := by ring
  have hlead : (P.overlapPair : ℝ) * (C_p1 * r * (C_D * M_ext * ‖f‖)) ≤
      ((P.overlapPair : ℝ) * C_p1 * C_D * (3 + 2 * P.etaHolderConst)) *
        r ^ (1 - (α : ℝ)) * ‖f‖ := by
    have hrw : (P.overlapPair : ℝ) * (C_p1 * r * (C_D * M_ext * ‖f‖)) =
        ((P.overlapPair : ℝ) * C_p1 * C_D * ‖f‖) * (r * M_ext) := by ring
    rw [hrw]
    exact (mul_le_mul_of_nonneg_left hr_dec (by positivity)).trans_eq (by ring)
  calc ‖errPrin hn hα₀ hα₁ hK₂i hr h4r P hτ f‖
      ≤ (P.overlapPair : ℝ) * M_H +
        (P.overlapPair : ℝ) * (1 + 2 * r⁻¹ ^ (α : ℝ)) * M_sup := hrest.trans hsum
    _ = (P.overlapPair : ℝ) * (C_p1 * r * (C_D * M_ext * ‖f‖)) +
        ((P.overlapPair : ℝ) * (C_p2 + (1 + 2 * r⁻¹ ^ (α : ℝ)) * (9 * (n : ℝ))) *
          C_D * M_ext) * (τ : ℝ) ^ ((α : ℝ) / 2) * ‖f‖ := by
        dsimp only [M_H, M_sup]; ring
    _ ≤ _ := add_le_add hlead le_rfl

private lemma norm_errLow_le (hn : 0 < n) {α τ : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv) (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : NeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    (hτ : (0 : ℝ) < τ) {ε : ℝ} (hε : 0 ≤ ε)
    (hlow_duh : ∀ g : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      ‖valueHolderL hα₁.le (heatDuhamelPotentialL hα₀ hα₁ hτ g)‖ +
        ‖spatialFDerivHolderL hα₁.le (heatDuhamelPotentialL hα₀ hα₁ hτ g)‖ ≤ ε * ‖g‖)
    (f : CylHolder α D.interiorSet (τ : ℝ)) :
    ‖errLow hn hα₀ hα₁ hKδi hr h4r P hτ f‖ ≤
      (P.bdryIdx.card : ℝ) * (1 + 2 * max 1 P.zetaConst) *
        (2 * (n : ℝ) * (K₂_inv + K_δ_inv)) *
        (3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ)) * ε * ‖f‖ := by
  set M_ext := 3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ)
  have hM_ext : 0 ≤ M_ext := add_nonneg (by norm_num)
    (mul_nonneg (mul_nonneg (by norm_num) P.etaHolderConst_nonneg)
      (Real.rpow_nonneg (inv_nonneg.mpr hr.le) _))
  rw [errLow, norm_neg]
  refine (((restrictToCyl α D.interiorSet hτ).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_restrictToCyl_le α D.interiorSet hτ))).trans ?_
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ j ∈ P.bdryIdx,
      ‖if hj : j ∈ P.bdryIdx then
        (ContinuousLinearMap.mul ℝ ℝ).compHolder₂
          (valueHolderL hα₁.le (boundaryCutoffC2 P j hτ))
          (pullbackLowerErr hα₁ hKδi (P.chart j) hτ
            (regBdryPot hn hα₀ hα₁ hr h4r P hj hτ f))
      else 0‖ ≤
        (1 + 2 * max 1 P.zetaConst) * (2 * (n : ℝ) * (K₂_inv + K_δ_inv)) *
          M_ext * ε * ‖f‖ := fun j hj ↦ by
    simp only [hj, ↓reduceDIte]
    have hχj_v : ‖valueHolderL hα₁.le (boundaryCutoffC2 P j hτ)‖ ≤ 1 + 2 * max 1 P.zetaConst :=
      norm_valueHolderL_liftSpatialC2_le hα₀ hα₁ hτ ..
    have h1 := (ContinuousLinearMap.mul ℝ ℝ).norm_compHolder₂_apply_le
      (valueHolderL hα₁.le (boundaryCutoffC2 P j hτ))
      (pullbackLowerErr hα₁ hKδi (P.chart j) hτ (regBdryPot hn hα₀ hα₁ hr h4r P hj hτ f))
    have h1' : ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂
        (valueHolderL hα₁.le (boundaryCutoffC2 P j hτ))
        (pullbackLowerErr hα₁ hKδi (P.chart j) hτ (regBdryPot hn hα₀ hα₁ hr h4r P hj hτ f))‖ ≤
        ‖valueHolderL hα₁.le (boundaryCutoffC2 P j hτ)‖ *
          ‖pullbackLowerErr hα₁ hKδi (P.chart j) hτ
            (regBdryPot hn hα₀ hα₁ hr h4r P hj hτ f)‖ :=
      h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.opNorm_mul_le ℝ ℝ))
        (norm_nonneg _))
    have h2 := norm_pullbackLowerErr_le hα₁ hK₂i hKδi (P.chart j) hτ
      (regBdryPot hn hα₀ hα₁ hr h4r P hj hτ f)
    have hvj_low :
        ‖valueHolderL hα₁.le (regBdryPot hn hα₀ hα₁ hr h4r P hj hτ f)‖ +
          ‖spatialFDerivHolderL hα₁.le (regBdryPot hn hα₀ hα₁ hr h4r P hj hτ f)‖ ≤
          ε * (M_ext * ‖f‖) :=
      (hlow_duh _).trans (mul_le_mul_of_nonneg_left
        (norm_extBoundaryEven_le hn hα₀ hα₁ hr h4r P hj hτ f) hε)
    have h3 : ‖spatialFDerivHolderL hα₁.le (regBdryPot hn hα₀ hα₁ hr h4r P hj hτ f)‖ ≤
        ε * (M_ext * ‖f‖) := by
      have hvnn := norm_nonneg (valueHolderL hα₁.le (regBdryPot hn hα₀ hα₁ hr h4r P hj hτ f))
      linarith
    calc _ ≤ (1 + 2 * max 1 P.zetaConst) *
          ((2 * (n : ℝ) * (K₂_inv + K_δ_inv)) * (ε * (M_ext * ‖f‖))) :=
          h1'.trans (mul_le_mul hχj_v
            (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
            (norm_nonneg _) (by positivity))
      _ = _ := by ring
  exact (Finset.sum_le_sum hterm).trans_eq (by simp [mul_assoc])

private lemma norm_errComm_le (hn : 0 < n) {α τ : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv) (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : NeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    (hτ : (0 : ℝ) < τ) {ε : ℝ} (hε : 0 ≤ ε)
    (hlow_duh : ∀ g : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      ‖valueHolderL hα₁.le (heatDuhamelPotentialL hα₀ hα₁ hτ g)‖ +
        ‖spatialFDerivHolderL hα₁.le (heatDuhamelPotentialL hα₀ hα₁ hτ g)‖ ≤ ε * ‖g‖)
    (f : CylHolder α D.interiorSet (τ : ℝ)) :
    ‖errComm hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ f‖ ≤
      (8 * (n : ℝ) * P.zeta0Const * (2 + P.eta0HolderConst) +
        (P.bdryIdx.card : ℝ) * (16 * (n : ℝ) * P.zetaConst * (6 + K₂_inv)) *
          (3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ))) * ε * ‖f‖ := by
  set M_ext0 := 2 + P.eta0HolderConst
  set M_ext := 3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ)
  have hM_ext0 : 0 ≤ M_ext0 := by linarith [P.eta0HolderConst_nonneg]
  have hM_ext : 0 ≤ M_ext := add_nonneg (by norm_num)
    (mul_nonneg (mul_nonneg (by norm_num) P.etaHolderConst_nonneg)
      (Real.rpow_nonneg (inv_nonneg.mpr hr.le) _))
  have hv0_low :
      ‖valueHolderL hα₁.le (regInteriorPot hα₀ hα₁ P hτ f)‖ +
        ‖spatialFDerivHolderL hα₁.le (regInteriorPot hα₀ hα₁ P hτ f)‖ ≤
        ε * (M_ext0 * ‖f‖) :=
    (hlow_duh _).trans (mul_le_mul_of_nonneg_left (norm_extInterior0_le hα₀ hα₁ P hτ f) hε)
  have hwj_low : ∀ j (hj : j ∈ P.bdryIdx),
      ‖valueHolderL hα₁.le (regBdryPullback hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f)‖ +
        ‖spatialFDerivHolderL hα₁.le
          (regBdryPullback hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f)‖ ≤
        2 * (6 + K₂_inv) * (ε * (M_ext * ‖f‖)) := fun j hj ↦
    (norm_valueHolderL_add_spatialFDerivHolderL_pullbackParabolicC2_le ..).trans
      (mul_le_mul_of_nonneg_left
        ((hlow_duh _).trans (mul_le_mul_of_nonneg_left
          (norm_extBoundaryEven_le hn hα₀ hα₁ hr h4r P hj hτ f) hε)) (by positivity))
  have hA : ‖HolderSpace.const (α := α) (X := slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
      (traceL (E := EuclideanSpace ℝ (Fin n)) (F := ℝ))‖ ≤ n :=
    (HolderSpace.norm_const_le _).trans (norm_traceL_le n)
  rw [errComm]
  refine (((restrictToCyl α D.interiorSet hτ).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_restrictToCyl_le α D.interiorSet hτ))).trans ?_
  have hc0 : ‖heatOpL hα₁.le
      (mulC2 hα₁.le hτ (interiorCutoffC2 P hτ) (regInteriorPot hα₀ hα₁ P hτ f)) -
      (ContinuousLinearMap.mul ℝ ℝ).compHolder₂
        (valueHolderL hα₁.le (interiorCutoffC2 P hτ))
        (heatOpL hα₁.le (regInteriorPot hα₀ hα₁ P hτ f))‖ ≤
      8 * (n : ℝ) * P.zeta0Const * M_ext0 * ε * ‖f‖ := by
    rw [heatOpL, mulC2_eq_comp]
    have h1 := norm_parabolicOperatorL_mul_sub_mul_parabolicOperatorL_le hα₁.le
      (HolderSpace.const (traceL (E := EuclideanSpace ℝ (Fin n)) (F := ℝ))) 0 0
      (interiorCutoffC2 P hτ) (regInteriorPot hα₀ hα₁ P hτ f)
    have hχ0_g : ‖spatialFDerivHolderL hα₁.le (interiorCutoffC2 P hτ)‖ ≤ 3 * P.zeta0Const :=
      norm_spatialFDerivHolderL_liftSpatialC2_le hα₀ hα₁ hτ ..
    have hχ0_h : ‖spatialSecondFDerivL (interiorCutoffC2 P hτ)‖ ≤ 2 * P.zeta0Const :=
      norm_spatialSecondFDerivL_liftSpatialC2_le ..
    have ht0 : ‖timeDerivL (interiorCutoffC2 P hτ)‖ = 0 := by
      rw [interiorCutoffC2, timeDerivL_liftSpatialC2, norm_zero]
    have hcoef : ‖timeDerivL (interiorCutoffC2 P hτ)‖ +
        ‖HolderSpace.const (α := α) (X := slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
          (traceL (E := EuclideanSpace ℝ (Fin n)) (F := ℝ))‖ *
          ‖spatialSecondFDerivL (interiorCutoffC2 P hτ)‖ +
        (‖(0 : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
            ((EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ))‖ +
          2 * ‖HolderSpace.const (α := α) (X := slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
            (traceL (E := EuclideanSpace ℝ (Fin n)) (F := ℝ))‖) *
          ‖spatialFDerivHolderL hα₁.le (interiorCutoffC2 P hτ)‖ ≤
        8 * (n : ℝ) * P.zeta0Const := by
      rw [ht0, norm_zero, zero_add, zero_add]
      have h_a : ‖HolderSpace.const (α := α) (X := slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
          (traceL (E := EuclideanSpace ℝ (Fin n)) (F := ℝ))‖ *
          ‖spatialSecondFDerivL (interiorCutoffC2 P hτ)‖ ≤ (n : ℝ) * (2 * P.zeta0Const) :=
        mul_le_mul hA hχ0_h (norm_nonneg _) (Nat.cast_nonneg n)
      have h_b : 2 * ‖HolderSpace.const (α := α) (X := slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
          (traceL (E := EuclideanSpace ℝ (Fin n)) (F := ℝ))‖ *
          ‖spatialFDerivHolderL hα₁.le (interiorCutoffC2 P hτ)‖ ≤
          (2 * (n : ℝ)) * (3 * P.zeta0Const) :=
        mul_le_mul (by linarith) hχ0_g (norm_nonneg _) (by positivity)
      linarith
    have hnn_c : 0 ≤ 8 * (n : ℝ) * P.zeta0Const :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) P.zeta0Const_nonneg
    exact h1.trans ((mul_le_mul hcoef hv0_low (by positivity) hnn_c).trans_eq (by ring))
  have hcb : ∀ j ∈ P.bdryIdx,
      ‖if hj : j ∈ P.bdryIdx then
        heatOpL hα₁.le
          (mulC2 hα₁.le hτ (boundaryCutoffC2 P j hτ)
            (regBdryPullback hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f)) -
        (ContinuousLinearMap.mul ℝ ℝ).compHolder₂
          (valueHolderL hα₁.le (boundaryCutoffC2 P j hτ))
          (heatOpL hα₁.le (regBdryPullback hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f))
      else 0‖ ≤
        16 * (n : ℝ) * P.zetaConst * (6 + K₂_inv) * M_ext * ε * ‖f‖ := fun j hj ↦ by
    simp only [hj, ↓reduceDIte]
    rw [heatOpL, mulC2_eq_comp]
    have h1 := norm_parabolicOperatorL_mul_sub_mul_parabolicOperatorL_le hα₁.le
      (HolderSpace.const (traceL (E := EuclideanSpace ℝ (Fin n)) (F := ℝ))) 0 0
      (boundaryCutoffC2 P j hτ) (regBdryPullback hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f)
    have hχj_g : ‖spatialFDerivHolderL hα₁.le (boundaryCutoffC2 P j hτ)‖ ≤ 3 * P.zetaConst :=
      norm_spatialFDerivHolderL_liftSpatialC2_le hα₀ hα₁ hτ ..
    have hχj_h : ‖spatialSecondFDerivL (boundaryCutoffC2 P j hτ)‖ ≤ 2 * P.zetaConst :=
      norm_spatialSecondFDerivL_liftSpatialC2_le ..
    have ht0 : ‖timeDerivL (boundaryCutoffC2 P j hτ)‖ = 0 := by
      rw [boundaryCutoffC2, timeDerivL_liftSpatialC2, norm_zero]
    have hcoef : ‖timeDerivL (boundaryCutoffC2 P j hτ)‖ +
        ‖HolderSpace.const (α := α) (X := slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
          (traceL (E := EuclideanSpace ℝ (Fin n)) (F := ℝ))‖ *
          ‖spatialSecondFDerivL (boundaryCutoffC2 P j hτ)‖ +
        (‖(0 : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
            ((EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ))‖ +
          2 * ‖HolderSpace.const (α := α) (X := slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
            (traceL (E := EuclideanSpace ℝ (Fin n)) (F := ℝ))‖) *
          ‖spatialFDerivHolderL hα₁.le (boundaryCutoffC2 P j hτ)‖ ≤
        8 * (n : ℝ) * P.zetaConst := by
      rw [ht0, norm_zero, zero_add, zero_add]
      have h_a : ‖HolderSpace.const (α := α) (X := slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
          (traceL (E := EuclideanSpace ℝ (Fin n)) (F := ℝ))‖ *
          ‖spatialSecondFDerivL (boundaryCutoffC2 P j hτ)‖ ≤ (n : ℝ) * (2 * P.zetaConst) :=
        mul_le_mul hA hχj_h (norm_nonneg _) (Nat.cast_nonneg n)
      have h_b : 2 * ‖HolderSpace.const (α := α) (X := slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
          (traceL (E := EuclideanSpace ℝ (Fin n)) (F := ℝ))‖ *
          ‖spatialFDerivHolderL hα₁.le (boundaryCutoffC2 P j hτ)‖ ≤
          (2 * (n : ℝ)) * (3 * P.zetaConst) :=
        mul_le_mul (by linarith) hχj_g (norm_nonneg _) (by positivity)
      linarith
    have hnn_c : 0 ≤ 8 * (n : ℝ) * P.zetaConst :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) P.zetaConst_nonneg
    exact h1.trans ((mul_le_mul hcoef (hwj_low j hj) (by positivity) hnn_c).trans_eq (by ring))
  have hsum_cb : ‖∑ j ∈ P.bdryIdx,
      if hj : j ∈ P.bdryIdx then
        heatOpL hα₁.le
          (mulC2 hα₁.le hτ (boundaryCutoffC2 P j hτ)
            (regBdryPullback hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f)) -
        (ContinuousLinearMap.mul ℝ ℝ).compHolder₂
          (valueHolderL hα₁.le (boundaryCutoffC2 P j hτ))
          (heatOpL hα₁.le (regBdryPullback hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f))
      else 0‖ ≤
      (P.bdryIdx.card : ℝ) * (16 * (n : ℝ) * P.zetaConst * (6 + K₂_inv) * M_ext * ε * ‖f‖) :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum hcb).trans_eq (by simp))
  exact ((norm_add_le _ _).trans (add_le_add hc0 hsum_cb)).trans_eq (by ring)

private lemma norm_errBC_le (hn : 0 < n) {α τ : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv) (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : NeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    (hτ : (0 : ℝ) < τ) {M_bc ε : ℝ} (hM_bc : 0 ≤ M_bc) (hε : 0 ≤ ε)
    (b_cyl : HolderSpace α (closure (parabolicCylinder D.interiorSet (τ : ℝ)))
      (EuclideanSpace ℝ (Fin n)))
    (c_cyl : CylHolder α D.interiorSet (τ : ℝ))
    (hb : ‖b_cyl‖ ≤ M_bc) (hc : ‖c_cyl‖ ≤ M_bc)
    (hlow_duh : ∀ g : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      ‖valueHolderL hα₁.le (heatDuhamelPotentialL hα₀ hα₁ hτ g)‖ +
        ‖spatialFDerivHolderL hα₁.le (heatDuhamelPotentialL hα₀ hα₁ hτ g)‖ ≤ ε * ‖g‖)
    (f : CylHolder α D.interiorSet (τ : ℝ)) :
    ‖errBC hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ b_cyl c_cyl f‖ ≤
      M_bc * ((1 + 2 * max 1 P.zeta0Const + 3 * P.zeta0Const) * (2 + P.eta0HolderConst) +
        (P.bdryIdx.card : ℝ) * (1 + 2 * max 1 P.zetaConst + 3 * P.zetaConst) *
          (2 * (6 + K₂_inv)) * (3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ))) * ε * ‖f‖ := by
  set M_ext0 := 2 + P.eta0HolderConst
  set M_ext := 3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ)
  have hM_ext0 : 0 ≤ M_ext0 := by linarith [P.eta0HolderConst_nonneg]
  have hM_ext : 0 ≤ M_ext := add_nonneg (by norm_num)
    (mul_nonneg (mul_nonneg (by norm_num) P.etaHolderConst_nonneg)
      (Real.rpow_nonneg (inv_nonneg.mpr hr.le) _))
  have hv0_low :
      ‖valueHolderL hα₁.le (regInteriorPot hα₀ hα₁ P hτ f)‖ +
        ‖spatialFDerivHolderL hα₁.le (regInteriorPot hα₀ hα₁ P hτ f)‖ ≤
        ε * (M_ext0 * ‖f‖) :=
    (hlow_duh _).trans (mul_le_mul_of_nonneg_left (norm_extInterior0_le hα₀ hα₁ P hτ f) hε)
  have hwj_low : ∀ j (hj : j ∈ P.bdryIdx),
      ‖valueHolderL hα₁.le (regBdryPullback hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f)‖ +
        ‖spatialFDerivHolderL hα₁.le
          (regBdryPullback hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f)‖ ≤
        2 * (6 + K₂_inv) * (ε * (M_ext * ‖f‖)) := fun j hj ↦
    (norm_valueHolderL_add_spatialFDerivHolderL_pullbackParabolicC2_le ..).trans
      (mul_le_mul_of_nonneg_left
        ((hlow_duh _).trans (mul_le_mul_of_nonneg_left
          (norm_extBoundaryEven_le hn hα₀ hα₁ hr h4r P hj hτ f) hε)) (by positivity))
  have hreg_low :
      ‖valueHolderL hα₁.le (regularizer hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ f)‖ +
        ‖spatialFDerivHolderL hα₁.le (regularizer hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ f)‖ ≤
      ((1 + 2 * max 1 P.zeta0Const + 3 * P.zeta0Const) * M_ext0 +
        (P.bdryIdx.card : ℝ) * (1 + 2 * max 1 P.zetaConst + 3 * P.zetaConst) *
          (2 * (6 + K₂_inv)) * M_ext) * ε * ‖f‖ := by
    have hz0 := P.zeta0Const_nonneg
    have hzj := P.zetaConst_nonneg
    have hχ0_v : ‖valueHolderL hα₁.le (interiorCutoffC2 P hτ)‖ ≤ 1 + 2 * max 1 P.zeta0Const :=
      norm_valueHolderL_liftSpatialC2_le hα₀ hα₁ hτ ..
    have hχ0_g : ‖spatialFDerivHolderL hα₁.le (interiorCutoffC2 P hτ)‖ ≤ 3 * P.zeta0Const :=
      norm_spatialFDerivHolderL_liftSpatialC2_le hα₀ hα₁ hτ ..
    rw [regularizer, map_add, map_add, map_sum, map_sum]
    have h0 : ‖valueHolderL hα₁.le
          (mulC2 hα₁.le hτ (interiorCutoffC2 P hτ) (regInteriorPot hα₀ hα₁ P hτ f))‖ +
        ‖spatialFDerivHolderL hα₁.le
          (mulC2 hα₁.le hτ (interiorCutoffC2 P hτ) (regInteriorPot hα₀ hα₁ P hτ f))‖ ≤
        (1 + 2 * max 1 P.zeta0Const + 3 * P.zeta0Const) * M_ext0 * ε * ‖f‖ :=
      (norm_mulC2_lower_le ..).trans ((mul_le_mul (add_le_add hχ0_v hχ0_g) hv0_low
        (by positivity) (by positivity)).trans_eq (by ring))
    have hbj : ∀ j ∈ P.bdryIdx,
        ‖valueHolderL hα₁.le (if hj : j ∈ P.bdryIdx then
          mulC2 hα₁.le hτ (boundaryCutoffC2 P j hτ)
            (regBdryPullback hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f)
        else 0)‖ +
        ‖spatialFDerivHolderL hα₁.le (if hj : j ∈ P.bdryIdx then
          mulC2 hα₁.le hτ (boundaryCutoffC2 P j hτ)
            (regBdryPullback hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f)
        else 0)‖ ≤
        (1 + 2 * max 1 P.zetaConst + 3 * P.zetaConst) * (2 * (6 + K₂_inv)) *
          M_ext * ε * ‖f‖ := fun j hj ↦ by
      simp only [hj, ↓reduceDIte]
      have hχj_v : ‖valueHolderL hα₁.le (boundaryCutoffC2 P j hτ)‖ ≤ 1 + 2 * max 1 P.zetaConst :=
        norm_valueHolderL_liftSpatialC2_le hα₀ hα₁ hτ ..
      have hχj_g : ‖spatialFDerivHolderL hα₁.le (boundaryCutoffC2 P j hτ)‖ ≤ 3 * P.zetaConst :=
        norm_spatialFDerivHolderL_liftSpatialC2_le hα₀ hα₁ hτ ..
      exact (norm_mulC2_lower_le ..).trans ((mul_le_mul (add_le_add hχj_v hχj_g)
        (hwj_low j hj) (by positivity) (by positivity)).trans_eq (by ring))
    have hsum_low :
        (∑ j ∈ P.bdryIdx, ‖valueHolderL hα₁.le (if hj : j ∈ P.bdryIdx then
          mulC2 hα₁.le hτ (boundaryCutoffC2 P j hτ)
            (regBdryPullback hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f)
        else 0)‖) +
        (∑ j ∈ P.bdryIdx, ‖spatialFDerivHolderL hα₁.le (if hj : j ∈ P.bdryIdx then
          mulC2 hα₁.le hτ (boundaryCutoffC2 P j hτ)
            (regBdryPullback hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f)
        else 0)‖) ≤
        (P.bdryIdx.card : ℝ) * (1 + 2 * max 1 P.zetaConst + 3 * P.zetaConst) *
          (2 * (6 + K₂_inv)) * M_ext * ε * ‖f‖ := by
      rw [← Finset.sum_add_distrib]
      exact (Finset.sum_le_sum hbj).trans_eq (by simp [mul_assoc])
    have hv_sum := norm_sum_le P.bdryIdx fun j ↦
      valueHolderL hα₁.le (if hj : j ∈ P.bdryIdx then
        mulC2 hα₁.le hτ (boundaryCutoffC2 P j hτ)
          (regBdryPullback hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f)
      else 0)
    have hg_sum := norm_sum_le P.bdryIdx fun j ↦
      spatialFDerivHolderL hα₁.le (if hj : j ∈ P.bdryIdx then
        mulC2 hα₁.le hτ (boundaryCutoffC2 P j hτ)
          (regBdryPullback hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f)
      else 0)
    have hv_add := norm_add_le
      (valueHolderL hα₁.le
        (mulC2 hα₁.le hτ (interiorCutoffC2 P hτ) (regInteriorPot hα₀ hα₁ P hτ f)))
      (∑ j ∈ P.bdryIdx, valueHolderL hα₁.le (if hj : j ∈ P.bdryIdx then
        mulC2 hα₁.le hτ (boundaryCutoffC2 P j hτ)
          (regBdryPullback hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f)
      else 0))
    have hg_add := norm_add_le
      (spatialFDerivHolderL hα₁.le
        (mulC2 hα₁.le hτ (interiorCutoffC2 P hτ) (regInteriorPot hα₀ hα₁ P hτ f)))
      (∑ j ∈ P.bdryIdx, spatialFDerivHolderL hα₁.le (if hj : j ∈ P.bdryIdx then
        mulC2 hα₁.le hτ (boundaryCutoffC2 P j hτ)
          (regBdryPullback hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f)
      else 0))
    linarith
  set u := regularizer hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ f
  have hgrad_r : ‖HolderSpace.compLipschitzL (cylToSlab (Ω := D.interiorSet) hτ)
      (isometry_cylToSlab (Ω := D.interiorSet) hτ).lipschitzWith
      (spatialFDerivHolderL hα₁.le u)‖ ≤ ‖spatialFDerivHolderL hα₁.le u‖ :=
    ((HolderSpace.compLipschitzL (cylToSlab (Ω := D.interiorSet) hτ)
      (isometry_cylToSlab (Ω := D.interiorSet) hτ).lipschitzWith).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _)
        (HolderSpace.norm_compLipschitzL_le_one
          (isometry_cylToSlab (Ω := D.interiorSet) hτ).lipschitzWith))
  have hval_r : ‖restrictToCyl α D.interiorSet hτ (valueHolderL hα₁.le u)‖ ≤
      ‖valueHolderL hα₁.le u‖ :=
    ((restrictToCyl α D.interiorSet hτ).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_restrictToCyl_le α D.interiorSet hτ))
  have hb_term : ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).compHolder₂
      (HolderSpace.compLipschitzL (cylToSlab (Ω := D.interiorSet) hτ)
        (isometry_cylToSlab (Ω := D.interiorSet) hτ).lipschitzWith
        (spatialFDerivHolderL hα₁.le u))
      b_cyl‖ ≤ M_bc * ‖spatialFDerivHolderL hα₁.le u‖ :=
    (ContinuousLinearMap.norm_id_compHolder₂_apply_le _ _).trans
      ((mul_le_mul hgrad_r hb (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hc_term : ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂ c_cyl
      (restrictToCyl α D.interiorSet hτ (valueHolderL hα₁.le u))‖ ≤
      M_bc * ‖valueHolderL hα₁.le u‖ :=
    ((ContinuousLinearMap.mul ℝ ℝ).norm_compHolder₂_apply_le _ _).trans
      (mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _)
        (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)).trans hc) hval_r (norm_nonneg _) hM_bc)
  rw [errBC]
  refine (norm_add_le _ _).trans ?_
  have hcomb : M_bc * ‖spatialFDerivHolderL hα₁.le u‖ + M_bc * ‖valueHolderL hα₁.le u‖ =
      M_bc * (‖valueHolderL hα₁.le u‖ + ‖spatialFDerivHolderL hα₁.le u‖) := by ring
  exact ((add_le_add hb_term hc_term).trans_eq hcomb).trans
    ((mul_le_mul_of_nonneg_left hreg_low hM_bc).trans_eq (by ring))

private lemma norm_lower_errors_le (hn : 0 < n) {α τ : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv) (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : NeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    (hτ : (0 : ℝ) < τ) {M_bc ε : ℝ} (hM_bc : 0 ≤ M_bc) (hε : 0 ≤ ε)
    (b_cyl : HolderSpace α (closure (parabolicCylinder D.interiorSet (τ : ℝ)))
      (EuclideanSpace ℝ (Fin n)))
    (c_cyl : CylHolder α D.interiorSet (τ : ℝ))
    (hb : ‖b_cyl‖ ≤ M_bc) (hc : ‖c_cyl‖ ≤ M_bc)
    (hlow_duh : ∀ g : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      ‖valueHolderL hα₁.le (heatDuhamelPotentialL hα₀ hα₁ hτ g)‖ +
        ‖spatialFDerivHolderL hα₁.le (heatDuhamelPotentialL hα₀ hα₁ hτ g)‖ ≤ ε * ‖g‖)
    (f : CylHolder α D.interiorSet (τ : ℝ)) :
    ‖errLow hn hα₀ hα₁ hKδi hr h4r P hτ f‖ +
      ‖errComm hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ f‖ +
      ‖errBC hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ b_cyl c_cyl f‖ ≤
      ((P.bdryIdx.card : ℝ) * (1 + 2 * max 1 P.zetaConst) *
          (2 * (n : ℝ) * (K₂_inv + K_δ_inv)) * (3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ)) +
        (8 * (n : ℝ) * P.zeta0Const * (2 + P.eta0HolderConst) +
          (P.bdryIdx.card : ℝ) * (16 * (n : ℝ) * P.zetaConst * (6 + K₂_inv)) *
            (3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ))) +
        M_bc * ((1 + 2 * max 1 P.zeta0Const + 3 * P.zeta0Const) * (2 + P.eta0HolderConst) +
          (P.bdryIdx.card : ℝ) * (1 + 2 * max 1 P.zetaConst + 3 * P.zetaConst) *
            (2 * (6 + K₂_inv)) * (3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ)))) *
        ε * ‖f‖ := by
  have h1 := norm_errLow_le hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hε hlow_duh f
  have h2 := norm_errComm_le hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hε hlow_duh f
  have h3 := norm_errBC_le hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hM_bc hε b_cyl c_cyl hb hc hlow_duh f
  linarith

/-- **Uniform short-time zero-initial-data parabolic Neumann solver.**
Given a smooth $C^{2,\alpha}$ Neumann domain $D$ and coefficient bound $M_{bc} \ge 0$, there exist
uniform $\tau_0 \in (0, 1]$ and $C_{\mathrm{sol}} \ge 0$ such that for every $\tau \in (0, \tau_0]$,
every $(b, c)$ on $\overline{Q_\tau}$ with $\|b\|, \|c\| \le M_{bc}$, and every forcing
$f \in C^{\alpha,\alpha/2}(\overline{Q_\tau})$, there exists
$u \in C^{2+\alpha, 1+\alpha/2}(\mathbb{R}^n \times [0, \tau])$ solving
$\partial_t u - \Delta u + \langle b, \nabla u \rangle + c u = f$ on $\overline{Q_\tau}$ with
$u(\cdot, 0) = 0$, $\langle \nabla u, \nu \rangle = 0$ on $\partial\Omega \times [0, \tau]$, and
$\|u\| \le C_{\mathrm{sol}} \|f\|$. -/
theorem exists_short_time_zero_init_solver {n : ℕ} {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} (hD : IsSmoothNeumannDomain (α : ℝ) D)
    {M_bc : ℝ} (hM_bc : 0 ≤ M_bc) :
    ∃ (τ₀ C_sol : ℝ), 0 < τ₀ ∧ τ₀ ≤ 1 ∧ 0 ≤ C_sol ∧
      ∀ (τ : ℝ≥0) (hτ : (0 : ℝ) < τ), (τ : ℝ) ≤ τ₀ →
        ∀ (b_cyl : HolderSpace α (closure (parabolicCylinder D.interiorSet (τ : ℝ)))
              (EuclideanSpace ℝ (Fin n)))
          (c_cyl : CylHolder α D.interiorSet (τ : ℝ)),
          ‖b_cyl‖ ≤ M_bc → ‖c_cyl‖ ≤ M_bc →
          ∀ f : CylHolder α D.interiorSet (τ : ℝ),
            ∃ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ,
              (∀ p : closure (parabolicCylinder D.interiorSet (τ : ℝ)),
                timeDerivL u (cylToSlab hτ p) -
                  Δ (fun y ↦ u (slabMk y (slabTime (cylToSlab hτ p)))) p.1.space +
                  ⟪b_cyl p, gradient (fun y ↦ u (slabMk y (slabTime (cylToSlab hτ p))))
                    p.1.space⟫_ℝ +
                  c_cyl p * u (cylToSlab hτ p) = f p) ∧
              (∀ x : EuclideanSpace ℝ (Fin n),
                u (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
              (∀ x ∈ D.boundarySet, ∀ t : Icc (0 : ℝ) (τ : ℝ),
                ⟪gradient (fun y ↦ u (slabMk y t)) x, D.outwardNormal x⟫_ℝ = 0) ∧
              ‖u‖ ≤ C_sol * ‖f‖ := by
  have hn : 0 < n := lt_of_lt_of_le (by norm_num) hD.two_le_dim
  obtain ⟨ρ₁, K₂, K_δ, K₂_inv, K_δ_inv, hρ₁, _, _, hK₂i, hKδi, hcharts⟩ :=
    exists_uniform_straightened_charts hD
  obtain ⟨C_eta, N_pair, hCeta_nn, hpart_ex⟩ :=
    exists_neumannPartition hD hK₂i hKδi hcharts
  obtain ⟨C_D, hCD_nn, hCD_all⟩ := exists_duhamel_short_time_const n hα₀ hα₁
  -- Stage 1: choose localization radius `r` (independent of `τ`) so leading `r^{1-α}` term ≤ 1/8
  set A₁ : ℝ := (N_pair : ℝ) * (6 * (n : ℝ) * K₂_inv * (7 + K₂_inv)) * C_D * (3 + 2 * C_eta)
  have hA₁_nn : 0 ≤ A₁ := by positivity
  have h1mα : 0 < 1 - (α : ℝ) := sub_pos.mpr hα₁
  set r : ℝ := min (min 1 (ρ₁ / 4)) ((1 / (8 * (A₁ + 1))) ^ (1 - (α : ℝ))⁻¹)
  have hr : 0 < r := lt_min (lt_min one_pos (by linarith)) (Real.rpow_pos_of_pos (by positivity) _)
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have h4r : 4 * r ≤ ρ₁ := by
    have : r ≤ ρ₁ / 4 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hr_pow : A₁ * r ^ (1 - (α : ℝ)) ≤ 1 / 8 := by
    have hr_le : r ≤ (1 / (8 * (A₁ + 1))) ^ (1 - (α : ℝ))⁻¹ := min_le_right _ _
    have hpow : r ^ (1 - (α : ℝ)) ≤ 1 / (8 * (A₁ + 1)) := by
      calc r ^ (1 - (α : ℝ))
          ≤ ((1 / (8 * (A₁ + 1))) ^ (1 - (α : ℝ))⁻¹) ^ (1 - (α : ℝ)) :=
            Real.rpow_le_rpow hr.le hr_le h1mα.le
        _ = (1 / (8 * (A₁ + 1))) ^ ((1 - (α : ℝ))⁻¹ * (1 - (α : ℝ))) :=
            (Real.rpow_mul (by positivity) _ _).symm
        _ = 1 / (8 * (A₁ + 1)) := by rw [inv_mul_cancel₀ h1mα.ne', Real.rpow_one]
    calc A₁ * r ^ (1 - (α : ℝ))
        ≤ (A₁ + 1) * (1 / (8 * (A₁ + 1))) :=
          mul_le_mul (by linarith) hpow (Real.rpow_nonneg hr.le _) (by positivity)
      _ = 1 / 8 := by field_simp
  obtain ⟨P, hP_eta, hP_ov⟩ := hpart_ex r hr hr1 h4r
  -- Stage 2: for fixed `r` and `P`, shrink `τ₀` to control `τ^{α/2}` and all lower-order errors
  set B_prin : ℝ := (P.overlapPair : ℝ) *
      (3 * (n : ℝ) * (3 * K₂_inv * r * (1 + 2 * max 1 P.zetaConst) + (K₂_inv + 4)) +
        (1 + 2 * r⁻¹ ^ (α : ℝ)) * (9 * (n : ℝ))) *
      C_D * (3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ))
  have hBprin_nn : 0 ≤ B_prin := by
    have := P.etaHolderConst_nonneg
    have := P.zetaConst_nonneg
    positivity
  set B_low : ℝ := (P.bdryIdx.card : ℝ) * (1 + 2 * max 1 P.zetaConst) *
        (2 * (n : ℝ) * (K₂_inv + K_δ_inv)) * (3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ)) +
      (8 * (n : ℝ) * P.zeta0Const * (2 + P.eta0HolderConst) +
        (P.bdryIdx.card : ℝ) * (16 * (n : ℝ) * P.zetaConst * (6 + K₂_inv)) *
          (3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ))) +
      M_bc * ((1 + 2 * max 1 P.zeta0Const + 3 * P.zeta0Const) * (2 + P.eta0HolderConst) +
        (P.bdryIdx.card : ℝ) * (1 + 2 * max 1 P.zetaConst + 3 * P.zetaConst) *
          (2 * (6 + K₂_inv)) * (3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ)))
  have hBlow_nn : 0 ≤ B_low := by
    have := P.etaHolderConst_nonneg
    have := P.eta0HolderConst_nonneg
    have := P.zeta0Const_nonneg
    have := P.zetaConst_nonneg
    positivity
  set τ_prin : ℝ := min 1 ((1 / (8 * (B_prin + 1))) ^ (2 / (α : ℝ)))
  have hτ_prin_pos : 0 < τ_prin :=
    lt_min one_pos (Real.rpow_pos_of_pos (by positivity) _)
  set ε : ℝ := 1 / (4 * (B_low + 1))
  have hε_pos : 0 < ε := by positivity
  obtain ⟨τ_low, hτ_low_pos, hτ_low_le1, hlow_all⟩ :=
    exists_small_time_duhamel_lower_bound n hα₀ hα₁ hε_pos
  set τ₀ : ℝ := min τ_prin τ_low
  have hτ₀_pos : 0 < τ₀ := lt_min hτ_prin_pos hτ_low_pos
  have hτ₀_le1 : τ₀ ≤ 1 := (min_le_right _ _).trans hτ_low_le1
  set C_reg : ℝ := 1200 * (1 + 3 * P.zeta0Const) * C_D * (2 + P.eta0HolderConst) +
      (P.bdryIdx.card : ℝ) *
        (1200 * (1 + 3 * P.zetaConst) *
          (5 + 2 * (6 + K₂_inv) ^ 2 + 48 * (K₂_inv + K_δ_inv)) *
          C_D * (3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ)))
  have hCreg_nn : 0 ≤ C_reg := by
    have := P.etaHolderConst_nonneg
    have := P.eta0HolderConst_nonneg
    have := P.zeta0Const_nonneg
    have := P.zetaConst_nonneg
    positivity
  refine ⟨τ₀, 2 * C_reg, hτ₀_pos, hτ₀_le1, by positivity,
    fun τ hτ hτ_le b_cyl c_cyl hb hc f ↦ ?_⟩
  have hτ1 : (τ : ℝ) ≤ 1 := hτ_le.trans hτ₀_le1
  have hτ_p : (τ : ℝ) ≤ (1 / (8 * (B_prin + 1))) ^ (2 / (α : ℝ)) :=
    (hτ_le.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hτ_l : (τ : ℝ) ≤ τ_low := hτ_le.trans (min_le_right _ _)
  have hBprin_τ : B_prin * (τ : ℝ) ^ ((α : ℝ) / 2) ≤ 1 / 8 := by
    have hα2 : 0 < (α : ℝ) / 2 := div_pos hα₀ two_pos
    have hpow : (τ : ℝ) ^ ((α : ℝ) / 2) ≤ 1 / (8 * (B_prin + 1)) := by
      calc (τ : ℝ) ^ ((α : ℝ) / 2)
          ≤ ((1 / (8 * (B_prin + 1))) ^ (2 / (α : ℝ))) ^ ((α : ℝ) / 2) :=
            Real.rpow_le_rpow τ.coe_nonneg hτ_p hα2.le
        _ = (1 / (8 * (B_prin + 1))) ^ ((2 / (α : ℝ)) * ((α : ℝ) / 2)) :=
            (Real.rpow_mul (by positivity) _ _).symm
        _ = 1 / (8 * (B_prin + 1)) := by
            have hne : (α : ℝ) ≠ 0 := (show (0 : ℝ) < (α : ℝ) from hα₀).ne'
            have h1 : (2 / (α : ℝ)) * ((α : ℝ) / 2) = 1 := by field_simp
            rw [h1, Real.rpow_one]
    calc B_prin * (τ : ℝ) ^ ((α : ℝ) / 2)
        ≤ (B_prin + 1) * (1 / (8 * (B_prin + 1))) :=
          mul_le_mul (by linarith) hpow (Real.rpow_nonneg τ.coe_nonneg _) (by positivity)
      _ = 1 / 8 := by field_simp
  have hBlow_ε : B_low * ε ≤ 1 / 4 := by
    calc B_low * ε ≤ (B_low + 1) * (1 / (4 * (B_low + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) hε_pos.le
      _ = 1 / 4 := by field_simp
  -- Define error operator `E(g) = L(R(g)) - g` and verify `‖E(g)‖ ≤ (1/2) ‖g‖`
  let E : CylHolder α D.interiorSet (τ : ℝ) → CylHolder α D.interiorSet (τ : ℝ) := fun g ↦
    parabolicOpCyl hα₁.le hτ b_cyl c_cyl
      (regularizer hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ g) - g
  have hE_sub : ∀ g₁ g₂, E g₁ - E g₂ = E (g₁ - g₂) := fun g₁ g₂ ↦ by
    dsimp only [E]
    rw [regularizer_sub, parabolicOpCyl_sub]
    abel
  have hE_bound : ∀ g, ‖E g‖ ≤ (1 / 2 : ℝ) * ‖g‖ := fun g ↦ by
    have hdec := parabolicOpCyl_regularizer_sub hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ b_cyl c_cyl g
    have hp := norm_errPrin_le hn hα₀ hα₁ hK₂i hr hr1 h4r P hτ hCD_nn (hCD_all τ hτ hτ1) g
    have hl := norm_lower_errors_le hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hM_bc hε_pos.le
      b_cyl c_cyl hb hc (hlow_all τ hτ hτ_l) g
    have hp' : ‖errPrin hn hα₀ hα₁ hK₂i hr h4r P hτ g‖ ≤
        (1 / 8 + 1 / 8) * ‖g‖ := by
      have hA1_eq : (P.overlapPair : ℝ) * (6 * (n : ℝ) * K₂_inv * (7 + K₂_inv)) * C_D *
          (3 + 2 * P.etaHolderConst) = A₁ := by
        rw [hP_ov, hP_eta]
      rw [hA1_eq] at hp
      have h1 : A₁ * r ^ (1 - (α : ℝ)) * ‖g‖ ≤ (1 / 8) * ‖g‖ :=
        mul_le_mul_of_nonneg_right hr_pow (norm_nonneg g)
      have h2 : B_prin * (τ : ℝ) ^ ((α : ℝ) / 2) * ‖g‖ ≤ (1 / 8) * ‖g‖ :=
        mul_le_mul_of_nonneg_right hBprin_τ (norm_nonneg g)
      linarith
    have hl' : ‖errLow hn hα₀ hα₁ hKδi hr h4r P hτ g‖ +
        ‖errComm hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ g‖ +
        ‖errBC hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ b_cyl c_cyl g‖ ≤ (1 / 4) * ‖g‖ :=
      hl.trans (mul_le_mul_of_nonneg_right hBlow_ε (norm_nonneg g))
    have htri : ‖E g‖ ≤ ‖errPrin hn hα₀ hα₁ hK₂i hr h4r P hτ g‖ +
        (‖errLow hn hα₀ hα₁ hKδi hr h4r P hτ g‖ +
          ‖errComm hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ g‖ +
          ‖errBC hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ b_cyl c_cyl g‖) := by
      change ‖parabolicOpCyl hα₁.le hτ b_cyl c_cyl
        (regularizer hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ g) - g‖ ≤ _
      rw [hdec]
      have h1 := norm_add_le
        (errPrin hn hα₀ hα₁ hK₂i hr h4r P hτ g + errLow hn hα₀ hα₁ hKδi hr h4r P hτ g +
          errComm hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ g)
        (errBC hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ b_cyl c_cyl g)
      have h2 := norm_add_le
        (errPrin hn hα₀ hα₁ hK₂i hr h4r P hτ g + errLow hn hα₀ hα₁ hKδi hr h4r P hτ g)
        (errComm hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ g)
      have h3 := norm_add_le (errPrin hn hα₀ hα₁ hK₂i hr h4r P hτ g)
        (errLow hn hα₀ hα₁ hKδi hr h4r P hτ g)
      linarith
    linarith
  -- Apply Banach fixed-point theorem to `T(g) = f - E(g)`
  let T : CylHolder α D.interiorSet (τ : ℝ) → CylHolder α D.interiorSet (τ : ℝ) :=
    fun g ↦ f - E g
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : T g₁ - T g₂ = -E (g₁ - g₂) := by
      dsimp only [T]
      rw [← hE_sub g₁ g₂]
      abel
    rw [hdiff, norm_neg]
    simpa using hE_bound (g₁ - g₂)
  obtain ⟨g, hfix, -, -⟩ := hcontr.exists_fixedPoint 0 (edist_ne_top _ _)
  have hg_eq : f - E g = g := hfix
  have hLg_eq : parabolicOpCyl hα₁.le hτ b_cyl c_cyl
      (regularizer hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ g) = f := by
    have : E g + g = f := by
      have h1 := congrArg (fun x ↦ x + E g) hg_eq
      rw [sub_add_cancel] at h1
      simpa [add_comm] using h1.symm
    simpa [E, sub_add_cancel] using this
  have hg_norm : ‖g‖ ≤ 2 * ‖f‖ := by
    have h1 : ‖g‖ ≤ ‖f‖ + ‖E g‖ := by
      conv_lhs => rw [← hg_eq]
      exact norm_sub_le f (E g)
    linarith [hE_bound g]
  have hreg_norm : ‖regularizer hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ g‖ ≤ 2 * C_reg * ‖f‖ := by
    have hrn := norm_regularizer_le hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hCD_nn (hCD_all τ hτ hτ1) g
    calc ‖regularizer hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ g‖
        ≤ C_reg * ‖g‖ := hrn
      _ ≤ C_reg * (2 * ‖f‖) := mul_le_mul_of_nonneg_left hg_norm hCreg_nn
      _ = 2 * C_reg * ‖f‖ := by ring
  refine ⟨regularizer hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ g, ?_, ?_, ?_, hreg_norm⟩
  · intro p
    have hpt := congrArg (fun h ↦ h p) hLg_eq
    rwa [parabolicOpCyl_apply] at hpt
  · exact regularizer_zero_init hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ g
  · intro x hx t
    exact regularizer_neumann hn hα₀ hα₁ hD hK₂i hKδi hr h4r P hτ g hx t

end TwoStageContraction

end TauCeti.PDE
