module

public import PaperLib.Analysis.Holder.BoundaryTrace
public import PaperLib.Analysis.Holder.DomainOperations

import Mathlib.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry

/-!
# Boundary and Closure `C^{1,α}` Rescaling Under Positive Dilations

This module builds continuous linear equivalences for `TauCeti.HolderSpace`,
`HolderPotential.ClosureC1Holder`, `HolderPotential.HarmonicClosureC1Holder`,
`HolderPotential.BoundaryC1Holder`, and `HolderPotential.BoundaryC1HolderZero` under positive
domain dilations `r • Ω` (`0 < r`).

## Main declarations

* `HolderPotential.mem_frontier_smul_iff`, `HolderPotential.mem_frontier_inv_smul_iff`,
  `HolderPotential.mem_closure_smul_iff`, `HolderPotential.mem_closure_inv_smul_iff`:
  boundary and closure membership equivalences under positive dilation.
* `HolderPotential.holderRescalingCLE`, `HolderPotential.holderClosureRescalingCLE`:
  precomposition equivalences on `frontier` and `closure` Hölder spaces under positive dilation.
* `HolderPotential.ClosureC1Holder.rescalingCLE`,
  `HolderPotential.HarmonicClosureC1Holder.rescalingCLE`: positive dilation equivalences for
  `C^{1,α}(\overline{U}; F)` and `C^{1,α}_{harm}(\overline{U})`.
* `HolderPotential.BoundaryC1Holder.rescalingCLE`,
  `HolderPotential.BoundaryC1Holder.rescalingCLE_ofClosureC1HolderCLM`,
  `HolderPotential.BoundaryC1HolderZero.rescalingCLE`: positive dilation equivalences for
  `C^{1,α}(\partial\Omega)` and mean-zero `C^{1,α}_0(\partial\Omega)`, commuting with trace.

## Source correspondence

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer-Verlag, Berlin, 1983, Chapter 6.
-/

public section

noncomputable section

namespace HolderPotential

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

section Rescaling

private lemma frontier_smul_of_pos {n : ℕ} {r : ℝ} (hr : 0 < r)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    frontier (r • Ω) = r • frontier Ω :=
  ((Homeomorph.smulOfNeZero r hr.ne').image_frontier Ω).symm

private lemma closure_smul_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (U : Set E) :
    closure (r • U) = r • closure U :=
  ((Homeomorph.smulOfNeZero r hr.ne').image_closure U).symm

private lemma interior_smul_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (U : Set E) :
    interior (r • U) = r • interior U :=
  ((Homeomorph.smulOfNeZero r hr.ne').image_interior U).symm

/-- For `0 < r`, `x ∈ frontier Ω ↔ r • x ∈ frontier (r • Ω)`. -/
theorem mem_frontier_smul_iff {n : ℕ} {r : ℝ} (hr : 0 < r)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ frontier Ω ↔ r • x ∈ frontier (r • Ω) := by
  rw [frontier_smul_of_pos hr]
  exact ⟨fun hx ↦ Set.smul_mem_smul_set hx, fun ⟨y, hy, heq⟩ ↦ by
    rwa [← smul_right_injective (EuclideanSpace ℝ (Fin n)) hr.ne' heq]⟩

/-- For `0 < r`, `w ∈ frontier (r • Ω) ↔ r⁻¹ • w ∈ frontier Ω`. -/
theorem mem_frontier_inv_smul_iff {n : ℕ} {r : ℝ} (hr : 0 < r)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ frontier (r • Ω) ↔ r⁻¹ • w ∈ frontier Ω := by
  conv_lhs => rw [show w = r • (r⁻¹ • w) by simp [smul_smul, hr.ne']]
  exact (mem_frontier_smul_iff hr).symm

/-- For `0 < r`, `x ∈ closure U ↔ r • x ∈ closure (r • U)`. -/
theorem mem_closure_smul_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) {U : Set E} {x : E} :
    x ∈ closure U ↔ r • x ∈ closure (r • U) := by
  rw [closure_smul_of_pos hr]
  exact ⟨fun hx ↦ Set.smul_mem_smul_set hx, fun ⟨y, hy, heq⟩ ↦ by
    rwa [← smul_right_injective E hr.ne' heq]⟩

/-- For `0 < r`, `w ∈ closure (r • U) ↔ r⁻¹ • w ∈ closure U`. -/
theorem mem_closure_inv_smul_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) {U : Set E} {w : E} :
    w ∈ closure (r • U) ↔ r⁻¹ • w ∈ closure U := by
  conv_lhs => rw [show w = r • (r⁻¹ • w) by simp [smul_smul, hr.ne']]
  exact (mem_closure_smul_iff hr).symm

private def smulFrontierEquiv {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) {r : ℝ}
    (hr : 0 < r) : frontier Ω ≃ frontier (r • Ω) where
  toFun z := ⟨r • z.1, (mem_frontier_smul_iff hr).mp z.2⟩
  invFun w := ⟨r⁻¹ • w.1, (mem_frontier_inv_smul_iff hr).mp w.2⟩
  left_inv z := Subtype.ext (by simp [smul_smul, hr.ne'])
  right_inv w := Subtype.ext (by simp [smul_smul, hr.ne'])

private lemma lipschitzWith_smulFrontierEquiv {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {r : ℝ} (hr : 0 < r) :
    LipschitzWith ⟨r, hr.le⟩ (smulFrontierEquiv Ω hr) :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    change dist (r • a.1) (r • b.1) ≤ r * dist a.1 b.1
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le]

private lemma lipschitzWith_smulFrontierEquiv_symm {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) {r : ℝ} (hr : 0 < r) :
    LipschitzWith ⟨r⁻¹, (inv_pos.mpr hr).le⟩ (smulFrontierEquiv Ω hr).symm :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    change dist (r⁻¹ • a.1) (r⁻¹ • b.1) ≤ r⁻¹ * dist a.1 b.1
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hr).le]

/-- Positive boundary dilation equivalence `TauCeti.HolderSpace α (frontier (r • Ω)) Y ≃L[ℝ]
TauCeti.HolderSpace α (frontier Ω) Y` (`0 < r`). -/
def holderRescalingCLE {n : ℕ} {α : ℝ≥0} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Ω : Set (EuclideanSpace ℝ (Fin n))) {r : ℝ} (hr : 0 < r) :
    TauCeti.HolderSpace α (frontier (r • Ω)) Y ≃L[ℝ] TauCeti.HolderSpace α (frontier Ω) Y :=
  TauCeti.HolderSpace.compBiLipschitzCLE (smulFrontierEquiv Ω hr)
    (lipschitzWith_smulFrontierEquiv Ω hr) (lipschitzWith_smulFrontierEquiv_symm Ω hr)

@[simp]
theorem holderRescalingCLE_apply {n : ℕ} {α : ℝ≥0} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (Ω : Set (EuclideanSpace ℝ (Fin n))) {r : ℝ} (hr : 0 < r)
    (f : TauCeti.HolderSpace α (frontier (r • Ω)) Y) (z : frontier Ω) :
    holderRescalingCLE Ω hr f z = f ⟨r • z.1, (mem_frontier_smul_iff hr).mp z.2⟩ :=
  TauCeti.HolderSpace.compBiLipschitzCLE_apply _ _ _ f z

@[simp]
theorem holderRescalingCLE_symm_apply {n : ℕ} {α : ℝ≥0} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (Ω : Set (EuclideanSpace ℝ (Fin n))) {r : ℝ} (hr : 0 < r)
    (f : TauCeti.HolderSpace α (frontier Ω) Y) (w : frontier (r • Ω)) :
    (holderRescalingCLE Ω hr).symm f w = f ⟨r⁻¹ • w.1, (mem_frontier_inv_smul_iff hr).mp w.2⟩ :=
  TauCeti.HolderSpace.compBiLipschitzCLE_symm_apply _ _ _ f w

private def smulClosureEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) {r : ℝ} (hr : 0 < r) : closure U ≃ closure (r • U) where
  toFun z := ⟨r • z.1, (mem_closure_smul_iff hr).mp z.2⟩
  invFun w := ⟨r⁻¹ • w.1, (mem_closure_inv_smul_iff hr).mp w.2⟩
  left_inv z := Subtype.ext (by simp [smul_smul, hr.ne'])
  right_inv w := Subtype.ext (by simp [smul_smul, hr.ne'])

private lemma lipschitzWith_smulClosureEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (U : Set E) {r : ℝ} (hr : 0 < r) :
    LipschitzWith ⟨r, hr.le⟩ (smulClosureEquiv U hr) :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    change dist (r • a.1) (r • b.1) ≤ r * dist a.1 b.1
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le]

private lemma lipschitzWith_smulClosureEquiv_symm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (U : Set E) {r : ℝ} (hr : 0 < r) :
    LipschitzWith ⟨r⁻¹, (inv_pos.mpr hr).le⟩ (smulClosureEquiv U hr).symm :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    change dist (r⁻¹ • a.1) (r⁻¹ • b.1) ≤ r⁻¹ * dist a.1 b.1
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hr).le]

/-- Positive closure dilation equivalence `TauCeti.HolderSpace α (closure (r • U)) Y ≃L[ℝ]
TauCeti.HolderSpace α (closure U) Y` (`0 < r`). -/
def holderClosureRescalingCLE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U : Set E) {r : ℝ} (hr : 0 < r) :
    TauCeti.HolderSpace α (closure (r • U)) Y ≃L[ℝ] TauCeti.HolderSpace α (closure U) Y :=
  TauCeti.HolderSpace.compBiLipschitzCLE (smulClosureEquiv U hr)
    (lipschitzWith_smulClosureEquiv U hr) (lipschitzWith_smulClosureEquiv_symm U hr)

@[simp]
theorem holderClosureRescalingCLE_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U : Set E) {r : ℝ} (hr : 0 < r)
    (f : TauCeti.HolderSpace α (closure (r • U)) Y) (z : closure U) :
    holderClosureRescalingCLE U hr f z = f ⟨r • z.1, (mem_closure_smul_iff hr).mp z.2⟩ :=
  TauCeti.HolderSpace.compBiLipschitzCLE_apply _ _ _ f z

@[simp]
theorem holderClosureRescalingCLE_symm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U : Set E) {r : ℝ} (hr : 0 < r)
    (f : TauCeti.HolderSpace α (closure U) Y) (w : closure (r • U)) :
    (holderClosureRescalingCLE U hr).symm f w =
      f ⟨r⁻¹ • w.1, (mem_closure_inv_smul_iff hr).mp w.2⟩ :=
  TauCeti.HolderSpace.compBiLipschitzCLE_symm_apply _ _ _ f w

namespace ClosureC1Holder

private def rescalingForwardFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} {U : Set E}
    (hU : IsOpen U) {r : ℝ} (hr : 0 < r) (u : ClosureC1Holder α (r • U) F) :
    ClosureC1Holder α U F :=
  let valH := holderClosureRescalingCLE U hr u.valHolder
  let gradH := r • holderClosureRescalingCLE U hr u.gradHolder
  ClosureC1Holder.mkOfHolder (fun x ↦ u.extZero (r • x)) valH gradH
    (fun z ↦ by
      dsimp only [valH]
      rw [holderClosureRescalingCLE_apply, valHolder_apply,
        u.extZero_of_mem ((mem_closure_smul_iff hr).mp z.2)])
    (fun x hx ↦ by
      have hrx : r • x ∈ interior (r • U) := by
        rw [interior_smul_of_pos hr]; exact Set.smul_mem_smul_set hx
      have hcomp := (u.hasFDerivAt_extZero hrx).comp x ((hasFDerivAt_id x).const_smul r)
      have heq_d :
          (u.gradHolder ⟨r • x, subset_closure (interior_subset hrx)⟩).comp
            (r • ContinuousLinearMap.id ℝ E) =
            gradH ⟨x, subset_closure (interior_subset hx)⟩ := by
        ext v; dsimp only [gradH]
        rw [ContinuousLinearMap.comp_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
          TauCeti.HolderSpace.smul_apply, holderClosureRescalingCLE_apply, map_smul,
          _root_.smul_apply]
      rwa [heq_d] at hcomp)
    (fun z hz ↦ (hz (by rw [hU.interior_eq]; exact z.2)).elim)

private lemma rescalingForwardFun_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} {U : Set E}
    (hU : IsOpen U) {r : ℝ} (hr : 0 < r) (u : ClosureC1Holder α (r • U) F) (z : closure U) :
    rescalingForwardFun hU hr u z = u ⟨r • z.1, (mem_closure_smul_iff hr).mp z.2⟩ := by
  rw [← valHolder_apply, rescalingForwardFun, valHolder_mkOfHolder,
    holderClosureRescalingCLE_apply, valHolder_apply]

private lemma rescalingForwardFun_gradHolder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} {U : Set E}
    (hU : IsOpen U) {r : ℝ} (hr : 0 < r) (u : ClosureC1Holder α (r • U) F) (z : closure U) :
    (rescalingForwardFun hU hr u).gradHolder z =
      r • u.gradHolder ⟨r • z.1, (mem_closure_smul_iff hr).mp z.2⟩ := by
  dsimp only [rescalingForwardFun]
  rw [gradHolder_mkOfHolder, TauCeti.HolderSpace.smul_apply, holderClosureRescalingCLE_apply]

private def rescalingBackwardFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} {U : Set E}
    (hU : IsOpen U) {r : ℝ} (hr : 0 < r) (u : ClosureC1Holder α U F) :
    ClosureC1Holder α (r • U) F :=
  let hU' : IsOpen (r • U) := (Homeomorph.smulOfNeZero r hr.ne').isOpen_image.mpr hU
  let valH := (holderClosureRescalingCLE U hr).symm u.valHolder
  let gradH := r⁻¹ • (holderClosureRescalingCLE U hr).symm u.gradHolder
  ClosureC1Holder.mkOfHolder (fun w ↦ u.extZero (r⁻¹ • w)) valH gradH
    (fun w ↦ by
      dsimp only [valH]
      rw [holderClosureRescalingCLE_symm_apply, valHolder_apply,
        u.extZero_of_mem ((mem_closure_inv_smul_iff hr).mp w.2)])
    (fun w hw ↦ by
      have hwinv : r⁻¹ • w ∈ interior U := by
        rw [interior_smul_of_pos hr] at hw
        obtain ⟨x, hx, heq⟩ := hw
        simpa [← heq, smul_smul, hr.ne'] using hx
      have hcomp := (u.hasFDerivAt_extZero hwinv).comp w ((hasFDerivAt_id w).const_smul r⁻¹)
      have heq_d :
          (u.gradHolder ⟨r⁻¹ • w, subset_closure (interior_subset hwinv)⟩).comp
            (r⁻¹ • ContinuousLinearMap.id ℝ E) =
            gradH ⟨w, subset_closure (interior_subset hw)⟩ := by
        ext v; dsimp only [gradH]
        rw [ContinuousLinearMap.comp_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
          TauCeti.HolderSpace.smul_apply, holderClosureRescalingCLE_symm_apply, map_smul,
          _root_.smul_apply]
      rwa [heq_d] at hcomp)
    (fun w hw ↦ (hw (by rw [hU'.interior_eq]; exact w.2)).elim)

private lemma rescalingBackwardFun_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} {U : Set E}
    (hU : IsOpen U) {r : ℝ} (hr : 0 < r) (u : ClosureC1Holder α U F) (w : closure (r • U)) :
    rescalingBackwardFun hU hr u w = u ⟨r⁻¹ • w.1, (mem_closure_inv_smul_iff hr).mp w.2⟩ := by
  rw [← valHolder_apply, rescalingBackwardFun, valHolder_mkOfHolder,
    holderClosureRescalingCLE_symm_apply, valHolder_apply]

private def rescalingForwardCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} {U : Set E}
    (hU : IsOpen U) {r : ℝ} (hr : 0 < r) :
    ClosureC1Holder α (r • U) F →L[ℝ] ClosureC1Holder α U F :=
  let hc := (holderClosureRescalingCLE (α := α) (Y := F) U hr).toContinuousLinearMap
  let hcg := (holderClosureRescalingCLE (α := α) (Y := E →L[ℝ] F) U hr).toContinuousLinearMap
  let C : ℝ := max ‖hc‖ (r * ‖hcg‖)
  LinearMap.mkContinuous
    { toFun := rescalingForwardFun hU hr
      map_add' := fun u v ↦ by
        apply ClosureC1Holder.ext; intro z; simp only [rescalingForwardFun_apply, add_apply]
      map_smul' := fun c u ↦ by
        apply ClosureC1Holder.ext; intro z
        simp only [rescalingForwardFun_apply, RingHom.id_apply, smul_apply] }
    C fun u ↦ by
      rw [ClosureC1Holder.norm_def]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, rescalingForwardFun]
      rw [valHolder_mkOfHolder, gradHolder_mkOfHolder]
      have hC0 : 0 ≤ C := le_trans (norm_nonneg hc) (le_max_left _ _)
      refine max_le ?_ ?_
      · exact (hc.le_opNorm u.valHolder).trans
          (mul_le_mul (le_max_left _ _) u.norm_valHolder_le (norm_nonneg _) hC0)
      · rw [norm_smul, Real.norm_of_nonneg hr.le]
        calc
          r * ‖hcg u.gradHolder‖ ≤ (r * ‖hcg‖) * ‖u.gradHolder‖ := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hcg.le_opNorm _) hr.le
          _ ≤ C * ‖u‖ := mul_le_mul (le_max_right _ _) u.norm_gradHolder_le (norm_nonneg _) hC0

private def rescalingBackwardCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} {U : Set E}
    (hU : IsOpen U) {r : ℝ} (hr : 0 < r) :
    ClosureC1Holder α U F →L[ℝ] ClosureC1Holder α (r • U) F :=
  let hc := (holderClosureRescalingCLE (α := α) (Y := F) U hr).symm.toContinuousLinearMap
  let hcg := (holderClosureRescalingCLE (α := α) (Y := E →L[ℝ] F) U hr).symm.toContinuousLinearMap
  let C : ℝ := max ‖hc‖ (r⁻¹ * ‖hcg‖)
  LinearMap.mkContinuous
    { toFun := rescalingBackwardFun hU hr
      map_add' := fun u v ↦ by
        apply ClosureC1Holder.ext; intro w; simp only [rescalingBackwardFun_apply, add_apply]
      map_smul' := fun c u ↦ by
        apply ClosureC1Holder.ext; intro w
        simp only [rescalingBackwardFun_apply, RingHom.id_apply, smul_apply] }
    C fun u ↦ by
      rw [ClosureC1Holder.norm_def]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, rescalingBackwardFun]
      rw [valHolder_mkOfHolder, gradHolder_mkOfHolder]
      have hC0 : 0 ≤ C := le_trans (norm_nonneg hc) (le_max_left _ _)
      refine max_le ?_ ?_
      · exact (hc.le_opNorm u.valHolder).trans
          (mul_le_mul (le_max_left _ _) u.norm_valHolder_le (norm_nonneg _) hC0)
      · rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le]
        calc
          r⁻¹ * ‖hcg u.gradHolder‖ ≤ (r⁻¹ * ‖hcg‖) * ‖u.gradHolder‖ := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hcg.le_opNorm _) (inv_pos.mpr hr).le
          _ ≤ C * ‖u‖ := mul_le_mul (le_max_right _ _) u.norm_gradHolder_le (norm_nonneg _) hC0

/-- Positive dilation equivalence `ClosureC1Holder α (r • U) F ≃L[ℝ] ClosureC1Holder α U F`
for an open set `U ⊆ E` and `r > 0`. -/
def rescalingCLE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} {U : Set E}
    (hU : IsOpen U) {r : ℝ} (hr : 0 < r) :
    ClosureC1Holder α (r • U) F ≃L[ℝ] ClosureC1Holder α U F :=
  ContinuousLinearEquiv.equivOfInverse
    (rescalingForwardCLM hU hr) (rescalingBackwardCLM hU hr)
    (fun u ↦ by
      apply ClosureC1Holder.ext; intro w
      change rescalingBackwardFun hU hr (rescalingForwardFun hU hr u) w = u w
      rw [rescalingBackwardFun_apply, rescalingForwardFun_apply]
      congr 1; apply Subtype.ext; simp [smul_smul, hr.ne'])
    (fun u ↦ by
      apply ClosureC1Holder.ext; intro z
      change rescalingForwardFun hU hr (rescalingBackwardFun hU hr u) z = u z
      rw [rescalingForwardFun_apply, rescalingBackwardFun_apply]
      congr 1; apply Subtype.ext; simp [smul_smul, hr.ne'])

@[simp]
theorem rescalingCLE_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} {U : Set E}
    (hU : IsOpen U) {r : ℝ} (hr : 0 < r)
    (u : ClosureC1Holder α (r • U) F) (z : closure U) :
    rescalingCLE (α := α) hU hr u z = u ⟨r • z.1, (mem_closure_smul_iff hr).mp z.2⟩ :=
  rescalingForwardFun_apply hU hr u z

@[simp]
theorem rescalingCLE_symm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} {U : Set E}
    (hU : IsOpen U) {r : ℝ} (hr : 0 < r)
    (u : ClosureC1Holder α U F) (w : closure (r • U)) :
    (rescalingCLE (α := α) hU hr).symm u w =
      u ⟨r⁻¹ • w.1, (mem_closure_inv_smul_iff hr).mp w.2⟩ :=
  rescalingBackwardFun_apply hU hr u w

@[simp]
theorem gradHolder_rescalingCLE_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} {U : Set E}
    (hU : IsOpen U) {r : ℝ} (hr : 0 < r)
    (u : ClosureC1Holder α (r • U) F) (z : closure U) :
    (rescalingCLE (α := α) hU hr u).gradHolder z =
      r • u.gradHolder ⟨r • z.1, (mem_closure_smul_iff hr).mp z.2⟩ :=
  rescalingForwardFun_gradHolder hU hr u z

end ClosureC1Holder

namespace HarmonicClosureC1Holder

open Laplacian in
private lemma harmonicAt_rescalingForward {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ≥0} {U : Set E} (hU : IsOpen U)
    {r : ℝ} (hr : 0 < r) (u : HarmonicClosureC1Holder α (r • U)) {x : E}
    (hx : x ∈ interior U) :
    HarmonicAt (ClosureC1Holder.rescalingCLE hU hr u.toClosureC1Holder).extZero x := by
  have hrx : r • x ∈ interior (r • U) := by
    rw [interior_smul_of_pos hr]; exact Set.smul_mem_smul_set hx
  have hu_harm := u.harmonicOnNhd_extZero (r • x) hrx
  have hcd : ContDiffAt ℝ 2 (fun y : E ↦ u.toClosureC1Holder.extZero (r • y)) x :=
    hu_harm.1.comp x (contDiffAt_id.const_smul r)
  have hlap : ∀ᶠ y in 𝓝 x, Δ (fun z : E ↦ u.toClosureC1Holder.extZero (r • z)) y = 0 := by
    filter_upwards [(continuous_const_smul r).continuousAt.preimage_mem_nhds hu_harm.2]
      with y hy
    have hy' : Δ u.toClosureC1Holder.extZero (r • y) = 0 := hy
    rw [TauCeti.laplacian_comp_smul_right]
    dsimp only
    rw [hy', smul_zero]
  refine (harmonicAt_congr_nhds ?_).mp ⟨hcd, hlap⟩
  filter_upwards [isOpen_interior.mem_nhds hx] with y hy
  rw [ClosureC1Holder.extZero_of_mem _ (subset_closure (interior_subset hy)),
    ClosureC1Holder.rescalingCLE_apply,
    u.toClosureC1Holder.extZero_of_mem
      ((mem_closure_smul_iff hr).mp (subset_closure (interior_subset hy)))]

open Laplacian in
private lemma harmonicAt_rescalingBackward {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ≥0} {U : Set E} (hU : IsOpen U)
    {r : ℝ} (hr : 0 < r) (u : HarmonicClosureC1Holder α U) {w : E}
    (hw : w ∈ interior (r • U)) :
    HarmonicAt ((ClosureC1Holder.rescalingCLE hU hr).symm u.toClosureC1Holder).extZero w := by
  have hwinv : r⁻¹ • w ∈ interior U := by
    rw [interior_smul_of_pos hr] at hw
    obtain ⟨x, hx, heq⟩ := hw
    simpa [← heq, smul_smul, hr.ne'] using hx
  have hu_harm := u.harmonicOnNhd_extZero (r⁻¹ • w) hwinv
  have hcd : ContDiffAt ℝ 2 (fun y : E ↦ u.toClosureC1Holder.extZero (r⁻¹ • y)) w :=
    hu_harm.1.comp w (contDiffAt_id.const_smul r⁻¹)
  have hlap : ∀ᶠ y in 𝓝 w, Δ (fun z : E ↦ u.toClosureC1Holder.extZero (r⁻¹ • z)) y = 0 := by
    filter_upwards [(continuous_const_smul r⁻¹).continuousAt.preimage_mem_nhds hu_harm.2]
      with y hy
    have hy' : Δ u.toClosureC1Holder.extZero (r⁻¹ • y) = 0 := hy
    rw [TauCeti.laplacian_comp_smul_right]
    dsimp only
    rw [hy', smul_zero]
  refine (harmonicAt_congr_nhds ?_).mp ⟨hcd, hlap⟩
  filter_upwards [isOpen_interior.mem_nhds hw] with y hy
  rw [ClosureC1Holder.extZero_of_mem _ (subset_closure (interior_subset hy)),
    ClosureC1Holder.rescalingCLE_symm_apply,
    u.toClosureC1Holder.extZero_of_mem
      ((mem_closure_inv_smul_iff hr).mp (subset_closure (interior_subset hy)))]

private def rescalingForwardFun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {α : ℝ≥0} {U : Set E} (hU : IsOpen U) {r : ℝ} (hr : 0 < r)
    (u : HarmonicClosureC1Holder α (r • U)) : HarmonicClosureC1Holder α U :=
  mkOfHarmonic (ClosureC1Holder.rescalingCLE hU hr u.toClosureC1Holder)
    (fun _ hx ↦ harmonicAt_rescalingForward hU hr u hx)

private lemma rescalingForwardFun_toClosure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ≥0} {U : Set E} (hU : IsOpen U)
    {r : ℝ} (hr : 0 < r) (u : HarmonicClosureC1Holder α (r • U)) :
    (rescalingForwardFun hU hr u).toClosureC1Holder =
      ClosureC1Holder.rescalingCLE hU hr u.toClosureC1Holder :=
  toClosureC1Holder_mkOfHarmonic _ _

private def rescalingBackwardFun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {α : ℝ≥0} {U : Set E} (hU : IsOpen U) {r : ℝ} (hr : 0 < r)
    (u : HarmonicClosureC1Holder α U) : HarmonicClosureC1Holder α (r • U) :=
  mkOfHarmonic ((ClosureC1Holder.rescalingCLE hU hr).symm u.toClosureC1Holder)
    (fun _ hw ↦ harmonicAt_rescalingBackward hU hr u hw)

private lemma rescalingBackwardFun_toClosure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ≥0} {U : Set E} (hU : IsOpen U)
    {r : ℝ} (hr : 0 < r) (u : HarmonicClosureC1Holder α U) :
    (rescalingBackwardFun hU hr u).toClosureC1Holder =
      (ClosureC1Holder.rescalingCLE hU hr).symm u.toClosureC1Holder :=
  toClosureC1Holder_mkOfHarmonic _ _

private def rescalingForwardCLM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {α : ℝ≥0} {U : Set E} (hU : IsOpen U) {r : ℝ} (hr : 0 < r) :
    HarmonicClosureC1Holder α (r • U) →L[ℝ] HarmonicClosureC1Holder α U :=
  let L := ClosureC1Holder.rescalingCLE (α := α) (F := ℝ) hU hr
  LinearMap.mkContinuous
    { toFun := rescalingForwardFun hU hr
      map_add' := fun u v ↦ by
        apply toClosureC1Holder_injective
        rw [toClosureC1Holder_add, rescalingForwardFun_toClosure,
          rescalingForwardFun_toClosure, rescalingForwardFun_toClosure, toClosureC1Holder_add,
          map_add]
      map_smul' := fun c u ↦ by
        apply toClosureC1Holder_injective
        rw [RingHom.id_apply, toClosureC1Holder_smul, rescalingForwardFun_toClosure,
          rescalingForwardFun_toClosure, toClosureC1Holder_smul, map_smul] }
    ‖L.toContinuousLinearMap‖ fun u ↦ by
      rw [HarmonicClosureC1Holder.norm_def, HarmonicClosureC1Holder.norm_def]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [rescalingForwardFun_toClosure]
      exact L.toContinuousLinearMap.le_opNorm u.toClosureC1Holder

private def rescalingBackwardCLM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {α : ℝ≥0} {U : Set E} (hU : IsOpen U) {r : ℝ} (hr : 0 < r) :
    HarmonicClosureC1Holder α U →L[ℝ] HarmonicClosureC1Holder α (r • U) :=
  let L := ClosureC1Holder.rescalingCLE (α := α) (F := ℝ) hU hr
  LinearMap.mkContinuous
    { toFun := rescalingBackwardFun hU hr
      map_add' := fun u v ↦ by
        apply toClosureC1Holder_injective
        rw [toClosureC1Holder_add, rescalingBackwardFun_toClosure,
          rescalingBackwardFun_toClosure, rescalingBackwardFun_toClosure, toClosureC1Holder_add,
          map_add]
      map_smul' := fun c u ↦ by
        apply toClosureC1Holder_injective
        rw [RingHom.id_apply, toClosureC1Holder_smul, rescalingBackwardFun_toClosure,
          rescalingBackwardFun_toClosure, toClosureC1Holder_smul, map_smul] }
    ‖L.symm.toContinuousLinearMap‖ fun u ↦ by
      rw [HarmonicClosureC1Holder.norm_def, HarmonicClosureC1Holder.norm_def]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [rescalingBackwardFun_toClosure]
      exact L.symm.toContinuousLinearMap.le_opNorm u.toClosureC1Holder

/-- Positive dilation equivalence `HarmonicClosureC1Holder α (r • U) ≃L[ℝ]
HarmonicClosureC1Holder α U` for an open set `U ⊆ E` and `r > 0`. -/
def rescalingCLE {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {α : ℝ≥0} {U : Set E} (hU : IsOpen U) {r : ℝ} (hr : 0 < r) :
    HarmonicClosureC1Holder α (r • U) ≃L[ℝ] HarmonicClosureC1Holder α U :=
  ContinuousLinearEquiv.equivOfInverse
    (rescalingForwardCLM hU hr) (rescalingBackwardCLM hU hr)
    (fun u ↦ by
      apply toClosureC1Holder_injective
      change (rescalingBackwardFun hU hr (rescalingForwardFun hU hr u)).toClosureC1Holder =
        u.toClosureC1Holder
      rw [rescalingBackwardFun_toClosure, rescalingForwardFun_toClosure]
      exact (ClosureC1Holder.rescalingCLE (α := α) (F := ℝ) hU hr).left_inv u.toClosureC1Holder)
    (fun u ↦ by
      apply toClosureC1Holder_injective
      change (rescalingForwardFun hU hr (rescalingBackwardFun hU hr u)).toClosureC1Holder =
        u.toClosureC1Holder
      rw [rescalingForwardFun_toClosure, rescalingBackwardFun_toClosure]
      exact (ClosureC1Holder.rescalingCLE (α := α) (F := ℝ) hU hr).right_inv u.toClosureC1Holder)

@[simp]
theorem rescalingCLE_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {α : ℝ≥0} {U : Set E} (hU : IsOpen U) {r : ℝ} (hr : 0 < r)
    (u : HarmonicClosureC1Holder α (r • U)) (z : closure U) :
    rescalingCLE (α := α) hU hr u z = u ⟨r • z.1, (mem_closure_smul_iff hr).mp z.2⟩ := by
  rw [← toClosureC1Holder_apply]
  change (rescalingForwardFun hU hr u).toClosureC1Holder z = _
  rw [rescalingForwardFun_toClosure, ClosureC1Holder.rescalingCLE_apply]; rfl

@[simp]
theorem rescalingCLE_symm_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {α : ℝ≥0} {U : Set E} (hU : IsOpen U) {r : ℝ} (hr : 0 < r)
    (u : HarmonicClosureC1Holder α U) (w : closure (r • U)) :
    (rescalingCLE (α := α) hU hr).symm u w =
      u ⟨r⁻¹ • w.1, (mem_closure_inv_smul_iff hr).mp w.2⟩ := by
  rw [← toClosureC1Holder_apply]
  change (rescalingBackwardFun hU hr u).toClosureC1Holder w = _
  rw [rescalingBackwardFun_toClosure, ClosureC1Holder.rescalingCLE_symm_apply]; rfl

end HarmonicClosureC1Holder

namespace BoundaryC1Holder

private def rescalingForwardFun {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {r : ℝ} (hr : 0 < r)
    (u : BoundaryC1Holder α (r • Ω)) : BoundaryC1Holder α Ω :=
  let hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim
  let hΩ' := isBoundedCkHolderDomain_smul hΩ hr
  let hC1 := isC1Domain_of_isBoundedCkHolderDomain hΩ
  let valH := holderRescalingCLE Ω hr u.valHolder
  let gradH := r • holderRescalingCLE Ω hr u.tangGradHolder
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    by classical exact if hx : r • x ∈ frontier (r • Ω) then u ⟨r • x, hx⟩ else 0
  BoundaryC1Holder.mkOfDomain hΩ valH gradH
    (fun x ↦ by
      dsimp only [gradH]
      rw [TauCeti.HolderSpace.smul_apply, holderRescalingCLE_apply, real_inner_smul_left,
        ← c1OutwardNormal_smul hn hC1 hr x.2,
        u.tangGradHolder_inner_normal hΩ' ⟨r • x.1, (mem_frontier_smul_iff hr).mp x.2⟩, mul_zero])
    (g := g)
    (fun x ↦ by
      dsimp only [valH, g]
      rw [holderRescalingCLE_apply, BoundaryC1Holder.valHolder_apply]
      classical exact (dite_eq_iff'.mpr ⟨fun _ ↦ rfl,
        fun hnx ↦ (hnx ((mem_frontier_smul_iff hr).mp x.2)).elim⟩).symm)
    (fun x ↦ by
      let x' : frontier (r • Ω) := ⟨r • x.1, (mem_frontier_smul_iff hr).mp x.2⟩
      let g' : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
        by classical exact if hy : y ∈ frontier (r • Ω) then u ⟨y, hy⟩ else 0
      have hd' := u.hasFDerivWithinAt_frontier hΩ' (g := g') (fun w ↦ by
        dsimp only [g']; classical exact dite_eq_iff'.mpr ⟨fun _ ↦ rfl, fun hnw ↦ (hnw w.2).elim⟩)
        x'
      have hmaps : MapsTo (fun y : EuclideanSpace ℝ (Fin n) ↦ r • y)
          (frontier Ω) (frontier (r • Ω)) := fun _ hy ↦ (mem_frontier_smul_iff hr).mp hy
      have hcomp := hd'.comp x.1 ((hasFDerivAt_id x.1).const_smul r).hasFDerivWithinAt hmaps
      have heq_f : g' ∘ (r • id) = g := rfl
      have heq_d :
          (innerSL ℝ (u.tangGradHolder x')).comp (r • ContinuousLinearMap.id ℝ _) =
            innerSL ℝ (gradH x) := by
        ext v; dsimp only [gradH, x']
        simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
          innerSL_apply_apply, TauCeti.HolderSpace.smul_apply, holderRescalingCLE_apply,
          real_inner_smul_right, real_inner_smul_left]
      rwa [heq_f, heq_d] at hcomp)

private lemma rescalingForwardFun_apply {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {r : ℝ} (hr : 0 < r)
    (u : BoundaryC1Holder α (r • Ω)) (z : frontier Ω) :
    rescalingForwardFun hΩ hr u z = u ⟨r • z.1, (mem_frontier_smul_iff hr).mp z.2⟩ := by
  rw [← valHolder_apply, rescalingForwardFun, valHolder_mkOfDomain, holderRescalingCLE_apply,
    valHolder_apply]

private lemma rescalingForwardFun_tangGradHolder {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {r : ℝ} (hr : 0 < r)
    (u : BoundaryC1Holder α (r • Ω)) (z : frontier Ω) :
    (rescalingForwardFun hΩ hr u).tangGradHolder z =
      r • u.tangGradHolder ⟨r • z.1, (mem_frontier_smul_iff hr).mp z.2⟩ := by
  dsimp only [rescalingForwardFun]
  rw [tangGradHolder_mkOfDomain, TauCeti.HolderSpace.smul_apply, holderRescalingCLE_apply]

private def rescalingBackwardFun {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {r : ℝ} (hr : 0 < r)
    (u : BoundaryC1Holder α Ω) : BoundaryC1Holder α (r • Ω) :=
  let hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim
  let hΩ' := isBoundedCkHolderDomain_smul hΩ hr
  let hC1 := isC1Domain_of_isBoundedCkHolderDomain hΩ
  let valH := (holderRescalingCLE Ω hr).symm u.valHolder
  let gradH := r⁻¹ • (holderRescalingCLE Ω hr).symm u.tangGradHolder
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦
    by classical exact if hw : r⁻¹ • w ∈ frontier Ω then u ⟨r⁻¹ • w, hw⟩ else 0
  BoundaryC1Holder.mkOfDomain hΩ' valH gradH
    (fun w ↦ by
      dsimp only [gradH]
      rw [TauCeti.HolderSpace.smul_apply, holderRescalingCLE_symm_apply, real_inner_smul_left]
      have hwinv := (mem_frontier_inv_smul_iff hr).mp w.2
      have hnorm : TauCeti.PDE.c1OutwardNormal hn (r • Ω) w.1 =
          TauCeti.PDE.c1OutwardNormal hn Ω (r⁻¹ • w.1) := by
        conv_lhs => rw [show w.1 = r • (r⁻¹ • w.1) by simp [smul_smul, hr.ne']]
        exact c1OutwardNormal_smul hn hC1 hr hwinv
      rw [hnorm, u.tangGradHolder_inner_normal hΩ ⟨r⁻¹ • w.1, hwinv⟩, mul_zero])
    (g := g)
    (fun w ↦ by
      dsimp only [valH, g]
      rw [holderRescalingCLE_symm_apply, BoundaryC1Holder.valHolder_apply]
      classical exact (dite_eq_iff'.mpr ⟨fun _ ↦ rfl,
        fun hnw ↦ (hnw ((mem_frontier_inv_smul_iff hr).mp w.2)).elim⟩).symm)
    (fun w ↦ by
      let w' : frontier Ω := ⟨r⁻¹ • w.1, (mem_frontier_inv_smul_iff hr).mp w.2⟩
      let g' : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
        by classical exact if hy : y ∈ frontier Ω then u ⟨y, hy⟩ else 0
      have hd' := u.hasFDerivWithinAt_frontier hΩ (g := g') (fun z ↦ by
        dsimp only [g']; classical exact dite_eq_iff'.mpr ⟨fun _ ↦ rfl, fun hnz ↦ (hnz z.2).elim⟩)
        w'
      have hmaps : MapsTo (fun y : EuclideanSpace ℝ (Fin n) ↦ r⁻¹ • y)
          (frontier (r • Ω)) (frontier Ω) := fun _ hy ↦ (mem_frontier_inv_smul_iff hr).mp hy
      have hcomp := hd'.comp w.1 ((hasFDerivAt_id w.1).const_smul r⁻¹).hasFDerivWithinAt hmaps
      have heq_f : g' ∘ (r⁻¹ • id) = g := rfl
      have heq_d :
          (innerSL ℝ (u.tangGradHolder w')).comp (r⁻¹ • ContinuousLinearMap.id ℝ _) =
            innerSL ℝ (gradH w) := by
        ext v; dsimp only [gradH, w']
        simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
          innerSL_apply_apply, TauCeti.HolderSpace.smul_apply, holderRescalingCLE_symm_apply,
          real_inner_smul_right, real_inner_smul_left]
      rwa [heq_f, heq_d] at hcomp)

private lemma rescalingBackwardFun_apply {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {r : ℝ} (hr : 0 < r)
    (u : BoundaryC1Holder α Ω) (w : frontier (r • Ω)) :
    rescalingBackwardFun hΩ hr u w = u ⟨r⁻¹ • w.1, (mem_frontier_inv_smul_iff hr).mp w.2⟩ := by
  rw [← valHolder_apply, rescalingBackwardFun, valHolder_mkOfDomain,
    holderRescalingCLE_symm_apply, valHolder_apply]

private def rescalingForwardCLM {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {r : ℝ} (hr : 0 < r) :
    BoundaryC1Holder α (r • Ω) →L[ℝ] BoundaryC1Holder α Ω :=
  let hc := (holderRescalingCLE (α := α) (Y := ℝ) Ω hr).toContinuousLinearMap
  let hcg :=
    (holderRescalingCLE (α := α) (Y := EuclideanSpace ℝ (Fin n)) Ω hr).toContinuousLinearMap
  let C : ℝ := max ‖hc‖ (r * ‖hcg‖)
  LinearMap.mkContinuous
    { toFun := rescalingForwardFun hΩ hr
      map_add' := fun u v ↦ by
        apply BoundaryC1Holder.ext; intro z; simp only [rescalingForwardFun_apply, add_apply]
      map_smul' := fun c u ↦ by
        apply BoundaryC1Holder.ext; intro z
        simp only [rescalingForwardFun_apply, RingHom.id_apply, smul_apply] }
    C fun u ↦ by
      rw [BoundaryC1Holder.norm_def]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, rescalingForwardFun]
      rw [valHolder_mkOfDomain, tangGradHolder_mkOfDomain]
      have hC0 : 0 ≤ C := le_trans (norm_nonneg hc) (le_max_left _ _)
      refine max_le ?_ ?_
      · exact (hc.le_opNorm u.valHolder).trans
          (mul_le_mul (le_max_left _ _) u.norm_valHolder_le (norm_nonneg _) hC0)
      · rw [norm_smul, Real.norm_of_nonneg hr.le]
        calc
          r * ‖hcg u.tangGradHolder‖ ≤ (r * ‖hcg‖) * ‖u.tangGradHolder‖ := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hcg.le_opNorm _) hr.le
          _ ≤ C * ‖u‖ :=
            mul_le_mul (le_max_right _ _) u.norm_tangGradHolder_le (norm_nonneg _) hC0

private def rescalingBackwardCLM {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {r : ℝ} (hr : 0 < r) :
    BoundaryC1Holder α Ω →L[ℝ] BoundaryC1Holder α (r • Ω) :=
  let hc := (holderRescalingCLE (α := α) (Y := ℝ) Ω hr).symm.toContinuousLinearMap
  let hcg :=
    (holderRescalingCLE (α := α) (Y := EuclideanSpace ℝ (Fin n)) Ω hr).symm.toContinuousLinearMap
  let C : ℝ := max ‖hc‖ (r⁻¹ * ‖hcg‖)
  LinearMap.mkContinuous
    { toFun := rescalingBackwardFun hΩ hr
      map_add' := fun u v ↦ by
        apply BoundaryC1Holder.ext; intro w; simp only [rescalingBackwardFun_apply, add_apply]
      map_smul' := fun c u ↦ by
        apply BoundaryC1Holder.ext; intro w
        simp only [rescalingBackwardFun_apply, RingHom.id_apply, smul_apply] }
    C fun u ↦ by
      rw [BoundaryC1Holder.norm_def]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, rescalingBackwardFun]
      rw [valHolder_mkOfDomain, tangGradHolder_mkOfDomain]
      have hC0 : 0 ≤ C := le_trans (norm_nonneg hc) (le_max_left _ _)
      refine max_le ?_ ?_
      · exact (hc.le_opNorm u.valHolder).trans
          (mul_le_mul (le_max_left _ _) u.norm_valHolder_le (norm_nonneg _) hC0)
      · rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le]
        calc
          r⁻¹ * ‖hcg u.tangGradHolder‖ ≤ (r⁻¹ * ‖hcg‖) * ‖u.tangGradHolder‖ := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hcg.le_opNorm _) (inv_pos.mpr hr).le
          _ ≤ C * ‖u‖ :=
            mul_le_mul (le_max_right _ _) u.norm_tangGradHolder_le (norm_nonneg _) hC0

/-- Positive boundary dilation equivalence `BoundaryC1Holder α (r • Ω) ≃L[ℝ] BoundaryC1Holder α Ω`
for a bounded `C^{1,α}` domain `Ω ⊆ ℝⁿ` and `r > 0`. -/
def rescalingCLE {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {r : ℝ} (hr : 0 < r) :
    BoundaryC1Holder α (r • Ω) ≃L[ℝ] BoundaryC1Holder α Ω :=
  ContinuousLinearEquiv.equivOfInverse
    (rescalingForwardCLM hΩ hr) (rescalingBackwardCLM hΩ hr)
    (fun u ↦ by
      apply BoundaryC1Holder.ext; intro w
      change rescalingBackwardFun hΩ hr (rescalingForwardFun hΩ hr u) w = u w
      rw [rescalingBackwardFun_apply, rescalingForwardFun_apply]
      congr 1; apply Subtype.ext; simp [smul_smul, hr.ne'])
    (fun u ↦ by
      apply BoundaryC1Holder.ext; intro z
      change rescalingForwardFun hΩ hr (rescalingBackwardFun hΩ hr u) z = u z
      rw [rescalingForwardFun_apply, rescalingBackwardFun_apply]
      congr 1; apply Subtype.ext; simp [smul_smul, hr.ne'])

@[simp]
theorem rescalingCLE_apply {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {r : ℝ} (hr : 0 < r)
    (u : BoundaryC1Holder α (r • Ω)) (z : frontier Ω) :
    rescalingCLE hΩ hr u z = u ⟨r • z.1, (mem_frontier_smul_iff hr).mp z.2⟩ :=
  rescalingForwardFun_apply hΩ hr u z

@[simp]
theorem rescalingCLE_symm_apply {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {r : ℝ} (hr : 0 < r)
    (u : BoundaryC1Holder α Ω) (w : frontier (r • Ω)) :
    (rescalingCLE hΩ hr).symm u w =
      u ⟨r⁻¹ • w.1, (mem_frontier_inv_smul_iff hr).mp w.2⟩ :=
  rescalingBackwardFun_apply hΩ hr u w

@[simp]
theorem tangGradHolder_rescalingCLE_apply {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {r : ℝ} (hr : 0 < r)
    (u : BoundaryC1Holder α (r • Ω)) (z : frontier Ω) :
    (rescalingCLE hΩ hr u).tangGradHolder z =
      r • u.tangGradHolder ⟨r • z.1, (mem_frontier_smul_iff hr).mp z.2⟩ :=
  rescalingForwardFun_tangGradHolder hΩ hr u z

/-- Dilation rescaling commutes with the boundary trace operator `ofClosureC1HolderCLM`. -/
theorem rescalingCLE_ofClosureC1HolderCLM {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {r : ℝ} (hr : 0 < r)
    (u : ClosureC1Holder α (r • Ω) ℝ) :
    rescalingCLE hΩ hr (ofClosureC1HolderCLM (isBoundedCkHolderDomain_smul hΩ hr) u) =
      ofClosureC1HolderCLM hΩ (ClosureC1Holder.rescalingCLE hΩ.isOpen hr u) := by
  ext z; simp

end BoundaryC1Holder

namespace BoundaryC1HolderZero

private lemma boundaryIntegralCLM_smul {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {r : ℝ} (hr : 0 < r)
    (u : BoundaryC1Holder α (r • Ω)) :
    let hΩ' := isBoundedCkHolderDomain_smul hΩ hr
    let hfin := TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain
      hΩ.isBoundedLipschitzDomain
    let hfin' := TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain
      hΩ'.isBoundedLipschitzDomain
    boundaryIntegralCLM hfin' u =
      r ^ (n - 1) * boundaryIntegralCLM hfin (BoundaryC1Holder.rescalingCLE hΩ hr u) := by
  intro hΩ' hfin hfin'
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦
    by classical exact if hw : w ∈ frontier (r • Ω) then u ⟨w, hw⟩ else 0
  rw [boundaryIntegralCLM_eq_integral_of_eqOn hfin' u (g := g) (fun w ↦ by
    dsimp only [g]; classical exact dite_eq_iff'.mpr ⟨fun _ ↦ rfl, fun hnw ↦ (hnw w.2).elim⟩)]
  rw [euclideanSurfaceMeasure_smul_integral hr Ω g, smul_eq_mul]
  congr 1
  symm
  refine boundaryIntegralCLM_eq_integral_of_eqOn hfin
    (BoundaryC1Holder.rescalingCLE hΩ hr u) (g := fun x ↦ g (r • x)) fun z ↦ ?_
  dsimp only [g]
  rw [BoundaryC1Holder.rescalingCLE_apply]
  classical
  exact dite_eq_iff'.mpr
    ⟨fun _ ↦ rfl, fun hnx ↦ (hnx ((mem_frontier_smul_iff hr).mp z.2)).elim⟩

private def rescalingForwardFun {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {r : ℝ} (hr : 0 < r)
    (u : BoundaryC1HolderZero α (r • Ω)) : BoundaryC1HolderZero α Ω :=
  let hΩ' := isBoundedCkHolderDomain_smul hΩ hr
  let hfin := TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain
    hΩ.isBoundedLipschitzDomain
  let hfin' := TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain
    hΩ'.isBoundedLipschitzDomain
  mkOfIntegralZero hfin (BoundaryC1Holder.rescalingCLE hΩ hr u.toBoundaryC1Holder) (by
    have h0 := boundaryIntegralCLM_toBoundaryC1Holder hfin' u
    rw [boundaryIntegralCLM_smul hΩ hr u.toBoundaryC1Holder] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_pos hr (n - 1)).ne')

private lemma rescalingForwardFun_toBoundary {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {r : ℝ} (hr : 0 < r)
    (u : BoundaryC1HolderZero α (r • Ω)) :
    (rescalingForwardFun hΩ hr u).toBoundaryC1Holder =
      BoundaryC1Holder.rescalingCLE hΩ hr u.toBoundaryC1Holder :=
  toBoundaryC1Holder_mkOfIntegralZero _ _ _

private def rescalingBackwardFun {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {r : ℝ} (hr : 0 < r)
    (u : BoundaryC1HolderZero α Ω) : BoundaryC1HolderZero α (r • Ω) :=
  let hΩ' := isBoundedCkHolderDomain_smul hΩ hr
  let hfin := TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain
    hΩ.isBoundedLipschitzDomain
  let hfin' := TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain
    hΩ'.isBoundedLipschitzDomain
  mkOfIntegralZero hfin' ((BoundaryC1Holder.rescalingCLE hΩ hr).symm u.toBoundaryC1Holder) (by
    rw [boundaryIntegralCLM_smul hΩ hr _,
      (BoundaryC1Holder.rescalingCLE hΩ hr).apply_symm_apply,
      boundaryIntegralCLM_toBoundaryC1Holder hfin u, mul_zero])

private lemma rescalingBackwardFun_toBoundary {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {r : ℝ} (hr : 0 < r)
    (u : BoundaryC1HolderZero α Ω) :
    (rescalingBackwardFun hΩ hr u).toBoundaryC1Holder =
      (BoundaryC1Holder.rescalingCLE hΩ hr).symm u.toBoundaryC1Holder :=
  toBoundaryC1Holder_mkOfIntegralZero _ _ _

private def rescalingForwardCLM {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {r : ℝ} (hr : 0 < r) :
    BoundaryC1HolderZero α (r • Ω) →L[ℝ] BoundaryC1HolderZero α Ω :=
  let E := (BoundaryC1Holder.rescalingCLE (α := α) hΩ hr).toContinuousLinearMap
  LinearMap.mkContinuous
    { toFun := rescalingForwardFun hΩ hr
      map_add' := fun u v ↦ by
        apply toBoundaryC1Holder_injective
        rw [toBoundaryC1Holder_add, rescalingForwardFun_toBoundary,
          rescalingForwardFun_toBoundary, rescalingForwardFun_toBoundary, toBoundaryC1Holder_add,
          map_add]
      map_smul' := fun c u ↦ by
        apply toBoundaryC1Holder_injective
        rw [RingHom.id_apply, toBoundaryC1Holder_smul, rescalingForwardFun_toBoundary,
          rescalingForwardFun_toBoundary, toBoundaryC1Holder_smul, map_smul] }
    ‖E‖ fun u ↦ by
      rw [BoundaryC1HolderZero.norm_def, BoundaryC1HolderZero.norm_def]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [rescalingForwardFun_toBoundary]
      exact E.le_opNorm u.toBoundaryC1Holder

private def rescalingBackwardCLM {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {r : ℝ} (hr : 0 < r) :
    BoundaryC1HolderZero α Ω →L[ℝ] BoundaryC1HolderZero α (r • Ω) :=
  let E := (BoundaryC1Holder.rescalingCLE (α := α) hΩ hr).symm.toContinuousLinearMap
  LinearMap.mkContinuous
    { toFun := rescalingBackwardFun hΩ hr
      map_add' := fun u v ↦ by
        apply toBoundaryC1Holder_injective
        rw [toBoundaryC1Holder_add, rescalingBackwardFun_toBoundary,
          rescalingBackwardFun_toBoundary, rescalingBackwardFun_toBoundary, toBoundaryC1Holder_add,
          map_add]
      map_smul' := fun c u ↦ by
        apply toBoundaryC1Holder_injective
        rw [RingHom.id_apply, toBoundaryC1Holder_smul, rescalingBackwardFun_toBoundary,
          rescalingBackwardFun_toBoundary, toBoundaryC1Holder_smul, map_smul] }
    ‖E‖ fun u ↦ by
      rw [BoundaryC1HolderZero.norm_def, BoundaryC1HolderZero.norm_def]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [rescalingBackwardFun_toBoundary]
      exact E.le_opNorm u.toBoundaryC1Holder

/-- Positive boundary dilation equivalence `BoundaryC1HolderZero α (r • Ω) ≃L[ℝ]
BoundaryC1HolderZero α Ω` for a bounded `C^{1,α}` domain `Ω ⊆ ℝⁿ` and `r > 0`. -/
def rescalingCLE {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {r : ℝ} (hr : 0 < r) :
    BoundaryC1HolderZero α (r • Ω) ≃L[ℝ] BoundaryC1HolderZero α Ω :=
  ContinuousLinearEquiv.equivOfInverse
    (rescalingForwardCLM hΩ hr) (rescalingBackwardCLM hΩ hr)
    (fun u ↦ by
      apply toBoundaryC1Holder_injective
      change (rescalingBackwardFun hΩ hr (rescalingForwardFun hΩ hr u)).toBoundaryC1Holder =
        u.toBoundaryC1Holder
      rw [rescalingBackwardFun_toBoundary, rescalingForwardFun_toBoundary]
      exact (BoundaryC1Holder.rescalingCLE (α := α) hΩ hr).left_inv u.toBoundaryC1Holder)
    (fun u ↦ by
      apply toBoundaryC1Holder_injective
      change (rescalingForwardFun hΩ hr (rescalingBackwardFun hΩ hr u)).toBoundaryC1Holder =
        u.toBoundaryC1Holder
      rw [rescalingForwardFun_toBoundary, rescalingBackwardFun_toBoundary]
      exact (BoundaryC1Holder.rescalingCLE (α := α) hΩ hr).right_inv u.toBoundaryC1Holder)

@[simp]
theorem rescalingCLE_apply {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {r : ℝ} (hr : 0 < r)
    (u : BoundaryC1HolderZero α (r • Ω)) (z : frontier Ω) :
    rescalingCLE hΩ hr u z = u ⟨r • z.1, (mem_frontier_smul_iff hr).mp z.2⟩ := by
  rw [← toBoundaryC1Holder_apply]
  change (rescalingForwardFun hΩ hr u).toBoundaryC1Holder z = _
  rw [rescalingForwardFun_toBoundary, BoundaryC1Holder.rescalingCLE_apply]; rfl

@[simp]
theorem rescalingCLE_symm_apply {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {r : ℝ} (hr : 0 < r)
    (u : BoundaryC1HolderZero α Ω) (w : frontier (r • Ω)) :
    (rescalingCLE hΩ hr).symm u w = u ⟨r⁻¹ • w.1, (mem_frontier_inv_smul_iff hr).mp w.2⟩ := by
  rw [← toBoundaryC1Holder_apply]
  change (rescalingBackwardFun hΩ hr u).toBoundaryC1Holder w = _
  rw [rescalingBackwardFun_toBoundary, BoundaryC1Holder.rescalingCLE_symm_apply]; rfl

end BoundaryC1HolderZero

end Rescaling

end HolderPotential

end
