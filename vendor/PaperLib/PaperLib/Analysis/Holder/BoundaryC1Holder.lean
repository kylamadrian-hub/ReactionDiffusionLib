module

public import PaperLib.Analysis.Holder.CkDomainNormal
public import PaperLib.Analysis.Holder.ClosureC1Holder
public import PaperLib.Analysis.Holder.Equiv
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Holder.Inclusion

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.InnerProductSpace.Dual
import TauCeti.Topology.MetricSpace.Holder

/-!
# Boundary Hölder Spaces `C^{1,α}(\partial\Omega)` and Compact Closure Inclusions

This module defines the Banach space `HolderPotential.BoundaryC1Holder α Ω` of `C^{1,α}`
functions on the boundary `frontier Ω` of a bounded `C^{1,α}` domain `Ω ⊆ ℝⁿ` via value and
tangential-gradient jets, together with its canonical projection, evaluation, constant, and
pointwise-multiplication continuous linear operators, tangential-derivative constructors and
destructors, and compact inclusions `C^{1,α}(\overline{U}; F) ↪ C^{1,β}(\overline{U}; F)`.

## Main declarations

* `HolderPotential.BoundaryJet`, `HolderPotential.boundaryC1HolderSubmodule`,
  `HolderPotential.isClosed_boundaryC1HolderSubmodule`, `HolderPotential.BoundaryC1Holder`:
  ambient jet product, closed jet submodule, and Banach space `C^{1,α}(\partial\Omega)`.
* `HolderPotential.BoundaryC1Holder.mkOfDomain`,
  `HolderPotential.BoundaryC1Holder.hasFDerivWithinAt_frontier`,
  `HolderPotential.BoundaryC1Holder.tangGradHolder_inner_normal`: boundary constructor and
  tangential-differentiability interface decoupling downstream modules from jet internals.
* `HolderPotential.BoundaryC1Holder.valHolderCLM`,
  `HolderPotential.BoundaryC1Holder.tangGradHolderCLM`, `HolderPotential.BoundaryC1Holder.evalCLM`,
  `HolderPotential.BoundaryC1Holder.constCLM`, `HolderPotential.BoundaryC1Holder.mulCLM`: canonical
  continuous linear operators on `BoundaryC1Holder α Ω`.
* `HolderPotential.ClosureC1Holder.inclusionCLM`,
  `HolderPotential.isCompactOperator_closureInclusionCLM`: compact inclusion between
  `ClosureC1Holder α U F` and `ClosureC1Holder β U F` for `β < α` on bounded open sets.

## Source correspondence

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer-Verlag, Berlin, 1983, Chapters 4 and 6.
-/

public section

noncomputable section

namespace HolderPotential

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

section BoundaryC1HolderDefs

private def extBoundaryFun {n : ℕ} {F : Type*} [Zero F]
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : frontier Ω → F)
    (x : EuclideanSpace ℝ (Fin n)) : F :=
  by classical exact if hx : x ∈ frontier Ω then f ⟨x, hx⟩ else 0

private theorem extBoundaryFun_of_mem {n : ℕ} {F : Type*} [Zero F]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (f : frontier Ω → F)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) :
    extBoundaryFun Ω f x = f ⟨x, hx⟩ := by
  classical exact dite_eq_iff'.mpr ⟨fun _ ↦ rfl, fun hnx ↦ (hnx hx).elim⟩

private theorem extBoundaryFun_of_notMem {n : ℕ} {F : Type*} [Zero F]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (f : frontier Ω → F)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ frontier Ω) :
    extBoundaryFun Ω f x = 0 := by
  classical exact dite_eq_iff'.mpr ⟨fun h ↦ (hx h).elim, fun _ ↦ rfl⟩

private theorem extBoundaryFun_add {n : ℕ} {F : Type*} [AddZeroClass F]
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (f g : frontier Ω → F) :
    extBoundaryFun Ω (f + g) = extBoundaryFun Ω f + extBoundaryFun Ω g := by
  ext x; classical by_cases hx : x ∈ frontier Ω <;> simp [extBoundaryFun, hx]

private theorem extBoundaryFun_smul {n : ℕ} {F : Type*} [AddZeroClass F]
    [SMulZeroClass ℝ F] (Ω : Set (EuclideanSpace ℝ (Fin n))) (c : ℝ) (f : frontier Ω → F) :
    extBoundaryFun Ω (c • f) = c • extBoundaryFun Ω f := by
  ext x; classical by_cases hx : x ∈ frontier Ω <;> simp [extBoundaryFun, hx]

private def tangentialCoordCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ tangentialCoord x
      map_add' := fun x y ↦ tangentialCoord_add x y
      map_smul' := fun c x ↦ by ext i; simp }
    1 (fun x ↦ by
      change ‖tangentialCoord x‖ ≤ 1 * ‖x‖
      rw [one_mul]; exact norm_tangentialCoord_le x)

private def joinVerticalCLM {n : ℕ} (hn : 0 < n) :
    ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous
    { toFun := fun r ↦ @euclideanSplitJoin n 0 r
      map_add' := fun a b ↦ by
        ext i; by_cases hi : i.1 < n - 1 <;> simp [euclideanSplitJoin_apply, hi]
      map_smul' := fun c a ↦ by
        ext i; by_cases hi : i.1 < n - 1 <;> simp [euclideanSplitJoin_apply, hi] }
    1 (fun r ↦ by
      change ‖@euclideanSplitJoin n 0 r‖ ≤ 1 * ‖r‖
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_euclideanSplitJoin hn,
        norm_zero, zero_pow two_ne_zero, zero_add, Real.norm_eq_abs, sq_abs])

private def joinTangentialCLM {n : ℕ} (hn : 0 < n) :
    EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous
    { toFun := fun y' ↦ @euclideanSplitJoin n y' 0
      map_add' := fun y₁' y₂' ↦ by
        ext i; by_cases hi : i.1 < n - 1 <;> simp [euclideanSplitJoin_apply, hi]
      map_smul' := fun c y' ↦ by
        ext i; by_cases hi : i.1 < n - 1 <;> simp [euclideanSplitJoin_apply, hi] }
    1 (fun y' ↦ by
      change ‖@euclideanSplitJoin n y' 0‖ ≤ 1 * ‖y'‖
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_euclideanSplitJoin hn,
        zero_pow two_ne_zero, add_zero])

private lemma euclideanSplitJoin_eq_add {n : ℕ} (hn : 0 < n)
    (y' : EuclideanSpace ℝ (Fin (n - 1))) (r : ℝ) :
    @euclideanSplitJoin n y' r = joinTangentialCLM hn y' + joinVerticalCLM hn r := by
  ext i
  by_cases hi : i.1 < n - 1 <;>
    simp [euclideanSplitJoin_apply, joinTangentialCLM, joinVerticalCLM, hi]

private lemma fromCoord_contDiff {n : ℕ} (C : BoundaryGraphChart n) :
    ContDiff ℝ 1 C.fromCoord := by
  have heq : C.fromCoord = fun y ↦ C.center + C.rotation.symm.toContinuousLinearMap y := by
    ext y; simp [BoundaryGraphChart.fromCoord_apply]
  rw [heq]
  exact (contDiff_const.add C.rotation.symm.toContinuousLinearMap.contDiff).of_le le_top

/-- The ambient Hölder jet product `HolderSpace α (frontier Ω) ℝ × HolderSpace α (frontier Ω) ℝⁿ`.
-/
abbrev BoundaryJet {n : ℕ} (α : ℝ≥0) (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
  TauCeti.HolderSpace α (frontier Ω) ℝ ×
    TauCeti.HolderSpace α (frontier Ω) (EuclideanSpace ℝ (Fin n))

private def boundaryJetCond {n : ℕ} (α : ℝ≥0) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (J : BoundaryJet α Ω) : Prop :=
  by
    classical
    exact if hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω then
      ∀ x : frontier Ω,
        ⟪J.2 x, TauCeti.PDE.c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω
          x.1⟫_ℝ = 0 ∧
        HasFDerivWithinAt (extBoundaryFun Ω (fun z ↦ J.1 z))
          (innerSL ℝ (J.2 x)) (frontier Ω) x.1
    else J.2 = 0

private theorem boundaryJetCond_pos {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (J : BoundaryJet α Ω) :
    boundaryJetCond α Ω J ↔
      (∀ x : frontier Ω,
        ⟪J.2 x, TauCeti.PDE.c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω
          x.1⟫_ℝ = 0) ∧
      (∀ x : frontier Ω,
        HasFDerivWithinAt (extBoundaryFun Ω (fun z ↦ J.1 z)) (innerSL ℝ (J.2 x))
          (frontier Ω) x.1) := by
  classical
  change (if h : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω then _ else _) ↔ _
  rw [dite_eq_left hΩ, forall_and]

private theorem boundaryJetCond_neg {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : ¬ TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (J : BoundaryJet α Ω) :
    boundaryJetCond α Ω J ↔ J.2 = 0 := by
  classical
  change (if h : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω then _ else _) ↔ _
  rw [dite_eq_right hΩ]

/-- The closed `ℝ`-submodule of `C^{1,α}(\partial\Omega)` value/tangential-gradient jets. When
`TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω` holds, a jet `(φ, g)` belongs to the
submodule iff `g(x) ⊥ ν_Ω(x)` and `HasFDerivWithinAt (extBoundaryFun Ω φ) (innerSL ℝ (g x))
(frontier Ω) x` at all `x ∈ frontier Ω`. Otherwise `g = 0` so the value projection remains
injective. -/
def boundaryC1HolderSubmodule {n : ℕ} (α : ℝ≥0) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    Submodule ℝ (BoundaryJet α Ω) where
  carrier := {J | boundaryJetCond α Ω J}
  zero_mem' := by
    by_cases hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω
    · rw [mem_ofPred_eq, boundaryJetCond_pos hΩ]
      refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
      · change ⟪(0 : TauCeti.HolderSpace α (frontier Ω) (EuclideanSpace ℝ (Fin n))) x, _⟫_ℝ = 0
        rw [TauCeti.HolderSpace.zero_apply, inner_zero_left]
      · have h0 : extBoundaryFun Ω (fun z ↦ (0 : BoundaryJet α Ω).1 z) = fun _ ↦ 0 := by
          ext y; classical by_cases hy : y ∈ frontier Ω <;> simp [extBoundaryFun, hy]
        have hg : innerSL ℝ ((0 : BoundaryJet α Ω).2 x) = 0 := by
          change innerSL ℝ ((0 : TauCeti.HolderSpace α (frontier Ω)
            (EuclideanSpace ℝ (Fin n))) x) = 0
          rw [TauCeti.HolderSpace.zero_apply, map_zero]
        rw [h0, hg]
        exact hasFDerivWithinAt_const 0 x.1 (frontier Ω)
    · rw [mem_ofPred_eq, boundaryJetCond_neg hΩ]
      rfl
  add_mem' := by
    intro J K hJ hK
    by_cases hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω
    · rw [mem_ofPred_eq, boundaryJetCond_pos hΩ] at hJ hK ⊢
      refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
      · change ⟪J.2 x + K.2 x, _⟫_ℝ = 0
        rw [inner_add_left, hJ.1 x, hK.1 x, add_zero]
      · have hadd : extBoundaryFun Ω (fun z ↦ (J + K).1 z) =
            extBoundaryFun Ω (fun z ↦ J.1 z) + extBoundaryFun Ω (fun z ↦ K.1 z) := by
          simpa [Pi.add_def, TauCeti.HolderSpace.add_apply] using
            extBoundaryFun_add Ω (fun z ↦ J.1 z) (fun z ↦ K.1 z)
        have hg : innerSL ℝ ((J + K).2 x) = innerSL ℝ (J.2 x) + innerSL ℝ (K.2 x) := by
          change innerSL ℝ (J.2 x + K.2 x) = _
          exact map_add (innerSL ℝ) _ _
        rw [hadd, hg]
        exact (hJ.2 x).add (hK.2 x)
    · rw [mem_ofPred_eq, boundaryJetCond_neg hΩ] at hJ hK ⊢
      change J.2 + K.2 = 0
      rw [hJ, hK, add_zero]
  smul_mem' := by
    intro c J hJ
    by_cases hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω
    · rw [mem_ofPred_eq, boundaryJetCond_pos hΩ] at hJ ⊢
      refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
      · change ⟪c • J.2 x, _⟫_ℝ = 0
        rw [real_inner_smul_left, hJ.1 x, mul_zero]
      · have hsm : extBoundaryFun Ω (fun z ↦ (c • J).1 z) =
            c • extBoundaryFun Ω (fun z ↦ J.1 z) := by
          simpa [Pi.smul_def, TauCeti.HolderSpace.smul_apply] using
            extBoundaryFun_smul Ω c (fun z ↦ J.1 z)
        have hg : innerSL ℝ ((c • J).2 x) = c • innerSL ℝ (J.2 x) := by
          change innerSL ℝ (c • J.2 x) = _
          exact map_smul (innerSL ℝ) _ _
        rw [hsm, hg]
        exact (hJ.2 x).const_smul c
    · rw [mem_ofPred_eq, boundaryJetCond_neg hΩ] at hJ ⊢
      change c • J.2 = 0
      rw [hJ, smul_zero]

private theorem mem_boundaryC1HolderSubmodule_iff_pos {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (J : BoundaryJet α Ω) :
    J ∈ boundaryC1HolderSubmodule α Ω ↔
      (∀ x : frontier Ω,
        ⟪J.2 x, TauCeti.PDE.c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω
          x.1⟫_ℝ = 0) ∧
      (∀ x : frontier Ω,
        HasFDerivWithinAt (extBoundaryFun Ω (fun z ↦ J.1 z)) (innerSL ℝ (J.2 x))
          (frontier Ω) x.1) :=
  boundaryJetCond_pos hΩ J

private theorem mem_boundaryC1HolderSubmodule_iff_neg {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : ¬ TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (J : BoundaryJet α Ω) :
    J ∈ boundaryC1HolderSubmodule α Ω ↔ J.2 = 0 :=
  boundaryJetCond_neg hΩ J

/-- `boundaryC1HolderSubmodule α Ω` is closed in `BoundaryJet α Ω`. -/
theorem isClosed_boundaryC1HolderSubmodule {n : ℕ} (α : ℝ≥0)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsClosed (boundaryC1HolderSubmodule α Ω : Set (BoundaryJet α Ω)) := by
  classical
  by_cases hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω
  · have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim
    have hsub_eq : (boundaryC1HolderSubmodule α Ω : Set (BoundaryJet α Ω)) =
        {J : BoundaryJet α Ω |
          (∀ x : frontier Ω, ⟪J.2 x, TauCeti.PDE.c1OutwardNormal hn Ω x.1⟫_ℝ = 0) ∧
          (∀ x : frontier Ω, HasFDerivWithinAt (extBoundaryFun Ω (fun z ↦ J.1 z))
            (innerSL ℝ (J.2 x)) (frontier Ω) x.1)} := by
      ext J
      exact mem_boundaryC1HolderSubmodule_iff_pos hΩ J
    rw [hsub_eq]
    have h1 : IsClosed {J : BoundaryJet α Ω |
        ∀ x : frontier Ω, ⟪J.2 x, TauCeti.PDE.c1OutwardNormal hn Ω x.1⟫_ℝ = 0} := by
      have heq : {J : BoundaryJet α Ω |
          ∀ x : frontier Ω, ⟪J.2 x, TauCeti.PDE.c1OutwardNormal hn Ω x.1⟫_ℝ = 0} =
          ⋂ x : frontier Ω,
            ((innerSL ℝ (TauCeti.PDE.c1OutwardNormal hn Ω x.1)).comp
              ((TauCeti.HolderSpace.evalCLM (α := α)
                (Y := EuclideanSpace ℝ (Fin n)) x).comp
                (ContinuousLinearMap.snd ℝ _ _))) ⁻¹' {0} := by
        ext J; simp [real_inner_comm]
      rw [heq]
      exact isClosed_iInter fun _ ↦ isClosed_singleton.preimage (ContinuousLinearMap.continuous _)
    have h2 : IsClosed {J : BoundaryJet α Ω |
        ∀ x : frontier Ω, HasFDerivWithinAt (extBoundaryFun Ω (fun z ↦ J.1 z))
          (innerSL ℝ (J.2 x)) (frontier Ω) x.1} := by
      rw [← isSeqClosed_iff_isClosed]
      intro J L hJ hlim x
      obtain ⟨_, _, _, r₀, M, hck⟩ :=
        TauCeti.PDE.isBoundedCkHolderDomain_iff.mp hΩ.isBoundedCkHolderDomain_one_zero
      rcases MeasureTheory.hasCkHolderBoundary_iff.mp hck with
        ⟨_, _, _, _, hr₀, hM, _, hcharts⟩
      obtain ⟨C, hcent, h0, hcd, hbd, _, hmatch⟩ := hcharts x.1 x.2
      let γ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n) :=
        fun y' ↦ C.fromCoord (@euclideanSplitJoin n y' (C.profile y'))
      have hγ0 : γ 0 = x.1 := by
        have h0_join : (@euclideanSplitJoin n 0 0 : EuclideanSpace ℝ (Fin n)) = 0 := by
          ext i; by_cases hi : i.1 < n - 1 <;> simp [euclideanSplitJoin_apply, hi]
        simp [γ, h0, h0_join, BoundaryGraphChart.fromCoord_apply, hcent]
      have hγ_cd : ContDiff ℝ 1 γ := by
        have heq : γ = fun y' ↦ C.fromCoord (joinTangentialCLM hn y' +
            joinVerticalCLM hn (C.profile y')) := by
          funext y'; exact congrArg C.fromCoord (euclideanSplitJoin_eq_add hn y' (C.profile y'))
        rw [heq]
        exact (fromCoord_contDiff C).comp (((joinTangentialCLM hn).contDiff.of_le le_top).add
          (((joinVerticalCLM hn).contDiff.of_le le_top).comp hcd))
      have hγ_fr : ∀ y' ∈ ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r₀,
          γ y' ∈ frontier Ω := fun y' hy' ↦ by
        rw [mem_ball_zero_iff] at hy'
        exact C.graphPoint_mem_frontier hn hr₀ hM.le h0 (fun a b ↦ by
          have hfd_le : ∀ z, ‖fderiv ℝ C.profile z‖ ≤ M := fun z ↦ by
            rw [← norm_iteratedFDeriv_one]; exact hbd 1 le_rfl z
          simpa only [Real.norm_eq_abs] using
            convex_univ.norm_image_sub_le_of_norm_fderiv_le
              (fun z _ ↦ hcd.differentiable one_ne_zero z) (fun z _ ↦ hfd_le z)
              (mem_univ b) (mem_univ a)) hmatch hy'
      have hγ_norm : ∀ y', ‖fderiv ℝ γ y'‖ ≤ 1 + M := fun y' ↦ by
        have heq : γ = fun u' ↦ C.fromCoord (joinTangentialCLM hn u' +
            joinVerticalCLM hn (C.profile u')) := by
          funext u'; exact congrArg C.fromCoord (euclideanSplitJoin_eq_add hn u' (C.profile u'))
        have hfc : HasFDerivAt C.fromCoord C.rotation.symm.toContinuousLinearMap
            (joinTangentialCLM hn y' + joinVerticalCLM hn (C.profile y')) := by
          have hfrom :
              C.fromCoord = fun w ↦ C.center + C.rotation.symm.toContinuousLinearMap w := by
            ext w; simp [BoundaryGraphChart.fromCoord_apply]
          rw [hfrom]
          exact C.rotation.symm.toContinuousLinearMap.hasFDerivAt.const_add C.center
        have hin : HasFDerivAt (fun u' ↦ joinTangentialCLM hn u' +
              joinVerticalCLM hn (C.profile u'))
            (joinTangentialCLM hn + (joinVerticalCLM hn).comp (fderiv ℝ C.profile y')) y' :=
          (joinTangentialCLM hn).hasFDerivAt.add
            ((joinVerticalCLM hn).hasFDerivAt.comp y'
              (hcd.differentiable one_ne_zero y').hasFDerivAt)
        have hd : HasFDerivAt γ (C.rotation.symm.toContinuousLinearMap.comp
            (joinTangentialCLM hn + (joinVerticalCLM hn).comp (fderiv ℝ C.profile y'))) y' := by
          rw [heq]; exact hfc.comp y' hin
        rw [hd.fderiv]
        refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun u' ↦ ?_
        rw [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
          LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
          C.rotation.symm.norm_map, add_apply, ContinuousLinearMap.comp_apply]
        have hsum : joinTangentialCLM hn u' + joinVerticalCLM hn (fderiv ℝ C.profile y' u') =
            @euclideanSplitJoin n u' (fderiv ℝ C.profile y' u') :=
          (euclideanSplitJoin_eq_add hn u' (fderiv ℝ C.profile y' u')).symm
        rw [hsum]
        have hfd_le : ‖fderiv ℝ C.profile y'‖ ≤ M := by
          rw [← norm_iteratedFDeriv_one]; exact hbd 1 le_rfl y'
        have hsq : ‖@euclideanSplitJoin n u' (fderiv ℝ C.profile y' u')‖ ^ 2 ≤
            ((1 + M) * ‖u'‖) ^ 2 := by
          rw [norm_sq_euclideanSplitJoin hn]
          have hfu : |fderiv ℝ C.profile y' u'| ≤ M * ‖u'‖ :=
            (fderiv ℝ C.profile y').le_opNorm u' |>.trans
              (mul_le_mul_of_nonneg_right hfd_le (norm_nonneg u'))
          have hfu_sq : (fderiv ℝ C.profile y' u') ^ 2 ≤ (M * ‖u'‖) ^ 2 := by
            rw [← sq_abs]
            exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hfu
          nlinarith [norm_nonneg u', hM.le]
        exact le_of_sq_le_sq hsq (by positivity)
      have hlim1 : Tendsto (fun m ↦ (J m).1) atTop (𝓝 L.1) :=
        (continuous_fst.tendsto L).comp hlim
      have hlim2 : Tendsto (fun m ↦ (J m).2) atTop (𝓝 L.2) :=
        (continuous_snd.tendsto L).comp hlim
      let G : ℕ → EuclideanSpace ℝ (Fin (n - 1)) →
          EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ :=
        fun m y' ↦ if hy' : y' ∈ ball 0 r₀ then
          (innerSL ℝ ((J m).2 ⟨γ y', hγ_fr y' hy'⟩)).comp (fderiv ℝ γ y') else 0
      let G₀ : EuclideanSpace ℝ (Fin (n - 1)) →
          EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ :=
        fun y' ↦ if hy' : y' ∈ ball 0 r₀ then
          (innerSL ℝ (L.2 ⟨γ y', hγ_fr y' hy'⟩)).comp (fderiv ℝ γ y') else 0
      have hunif : TendstoUniformlyOn G G₀ atTop
          (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r₀) := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        have hε' : 0 < ε / (1 + M) := div_pos hε (by linarith)
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim2) (ε / (1 + M)) hε'
        refine eventually_atTop.mpr ⟨N, fun m hm y' hy' ↦ ?_⟩
        dsimp only [G, G₀]
        rw [dite_eq_left_of_eq_true (eq_true hy'), dite_eq_left_of_eq_true (eq_true hy'),
          dist_comm, dist_eq_norm, ← ContinuousLinearMap.sub_comp]
        have h2diff : ‖(J m).2 ⟨γ y', hγ_fr y' hy'⟩ - L.2 ⟨γ y', hγ_fr y' hy'⟩‖ <
            ε / (1 + M) := by
          rw [← TauCeti.HolderSpace.sub_apply]
          exact ((J m).2 - L.2).norm_apply_le ⟨γ y', hγ_fr y' hy'⟩ |>.trans_lt
            (by simpa [dist_eq_norm] using hN m hm)
        have hsub_inn : innerSL ℝ ((J m).2 ⟨γ y', hγ_fr y' hy'⟩) -
            innerSL ℝ (L.2 ⟨γ y', hγ_fr y' hy'⟩) =
            innerSL ℝ ((J m).2 ⟨γ y', hγ_fr y' hy'⟩ - L.2 ⟨γ y', hγ_fr y' hy'⟩) :=
          (map_sub (innerSL ℝ) _ _).symm
        rw [hsub_inn]
        calc
          ‖(innerSL ℝ ((J m).2 ⟨γ y', hγ_fr y' hy'⟩ - L.2 ⟨γ y', hγ_fr y' hy'⟩)).comp
              (fderiv ℝ γ y')‖
            ≤ ‖innerSL ℝ ((J m).2 ⟨γ y', hγ_fr y' hy'⟩ - L.2 ⟨γ y', hγ_fr y' hy'⟩)‖ *
                ‖fderiv ℝ γ y'‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖(J m).2 ⟨γ y', hγ_fr y' hy'⟩ - L.2 ⟨γ y', hγ_fr y' hy'⟩‖ * (1 + M) := by
              rw [innerSL_apply_norm]
              exact mul_le_mul_of_nonneg_left (hγ_norm y') (norm_nonneg _)
          _ < (ε / (1 + M)) * (1 + M) := by gcongr
          _ = ε := div_mul_cancel₀ ε (by linarith)
      have hderiv_γ : HasFDerivAt (extBoundaryFun Ω (fun z ↦ L.1 z) ∘ γ) (G₀ 0) 0 := by
        refine hasFDerivAt_of_tendstoUniformlyOn
          (f := fun m y' ↦ extBoundaryFun Ω (fun z ↦ (J m).1 z) (γ y'))
          isOpen_ball hunif ?_ ?_ (mem_ball_self hr₀)
        · intro m y' hy'
          dsimp only [G]
          rw [dite_eq_left_of_eq_true (eq_true hy')]
          have hJ_y := hJ m ⟨γ y', hγ_fr y' hy'⟩
          have hγ_within : HasFDerivWithinAt γ (fderiv ℝ γ y') (ball 0 r₀) y' :=
            (hγ_cd.differentiable one_ne_zero y').hasFDerivAt.hasFDerivWithinAt
          exact (hJ_y.comp y' hγ_within hγ_fr).hasFDerivAt (isOpen_ball.mem_nhds hy')
        · intro y' hy'
          let z : frontier Ω := ⟨γ y', hγ_fr y' hy'⟩
          have hev := ((TauCeti.HolderSpace.evalCLM (α := α) (Y := ℝ) z).continuous.tendsto
            L.1).comp hlim1
          have h1eq : (fun m ↦ extBoundaryFun Ω (fun w ↦ (J m).1 w) (γ y')) =
              fun m ↦ TauCeti.HolderSpace.evalCLM (α := α) (Y := ℝ) z (J m).1 := by
            ext m
            rw [TauCeti.HolderSpace.evalCLM_apply]
            exact extBoundaryFun_of_mem _ z.2
          dsimp only [Function.comp_apply]
          rw [h1eq, extBoundaryFun_of_mem _ z.2]
          simpa only [TauCeti.HolderSpace.evalCLM_apply, Function.comp_def, Subtype.eta] using hev
      dsimp only [G₀] at hderiv_γ
      rw [dite_eq_left_of_eq_true (eq_true (mem_ball_self hr₀))] at hderiv_γ
      simp only [hγ0, Subtype.coe_eta] at hderiv_γ
      let π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n - 1)) :=
        fun y ↦ tangentialCoord (C.toCoord y)
      have hπ0 : π x.1 = 0 := by
        ext i; simp [π, BoundaryGraphChart.toCoord_apply, hcent, tangentialCoord_apply]
      have hπ_lip : LipschitzWith 1 π := LipschitzWith.of_dist_le_mul fun a b ↦ by
        rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
        have hsub : π a - π b = tangentialCoord (C.rotation (a - b)) := by
          simp only [π, BoundaryGraphChart.toCoord_apply]
          ext i; simp [map_sub]
        rw [hsub]
        exact (norm_tangentialCoord_le _).trans_eq (C.rotation.norm_map _)
      have hγ_π : ∀ y ∈ ball x.1 r₀ ∩ frontier Ω, γ (π y) = y := fun y ⟨hyb, hyf⟩ ↦ by
        have hyb' : y ∈ ball C.center r₀ := by rwa [hcent]
        have hinter := C.inter_ball_frontier_eq hmatch hr₀ hM.le
        have hy_mem : y ∈ {z | z ∈ ball C.center r₀ ∧
            verticalCoord (C.toCoord z) = C.profile (tangentialCoord (C.toCoord z))} := by
          rw [← hinter]; exact ⟨hyb', hyf⟩
        dsimp only [mem_ofPred_eq] at hy_mem
        change C.fromCoord (@euclideanSplitJoin n (π y) (C.profile (π y))) = y
        rw [← hy_mem.2, euclideanSplitJoin_tangentialCoord_verticalCoord, C.fromCoord_toCoord]
      have hπ_tendsto : Tendsto π (𝓝[frontier Ω] x.1) (𝓝 0) := by
        rw [← hπ0]
        exact hπ_lip.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hπ_norm : ∀ y, ‖π y‖ ≤ ‖y - x.1‖ := fun y ↦ by
        have := hπ_lip.dist_le_mul y x.1
        simpa [hπ0, dist_eq_norm] using this
      let u := extBoundaryFun Ω (fun z ↦ L.1 z)
      let A := innerSL ℝ (L.2 x)
      let B₀ := fderiv ℝ γ 0
      have ho_uγ : (fun y' ↦ u (γ y') - u (γ 0) - A (B₀ y')) =o[𝓝 0] (fun y' ↦ y') := by
        simpa [sub_zero, u, A, B₀] using hderiv_γ.isLittleO
      have ho_γ : (fun y' ↦ γ y' - γ 0 - B₀ y') =o[𝓝 0] (fun y' ↦ y') := by
        have hdiff0 := (hγ_cd.differentiable one_ne_zero 0).hasFDerivAt
        simpa [sub_zero, B₀] using hdiff0.isLittleO
      have ho_sub1 : (fun y ↦ u y - u x.1 - A (B₀ (π y))) =o[𝓝[frontier Ω] x.1]
          fun y ↦ y - x.1 := by
        have hcomp := (ho_uγ.comp_tendsto hπ_tendsto).trans_isBigO
          (Asymptotics.isBigO_of_le _ (fun y ↦ hπ_norm y))
        have hev : (fun y ↦ u y - u x.1 - A (B₀ (π y))) =ᶠ[𝓝[frontier Ω] x.1]
            fun y ↦ u (γ (π y)) - u (γ 0) - A (B₀ (π y)) := by
          filter_upwards [inter_mem (nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self hr₀)))
            self_mem_nhdsWithin] with y ⟨hyb, hyf⟩
          rw [hγ_π y ⟨hyb, hyf⟩, hγ0]
        exact hcomp.congr' hev.symm EventuallyEq.rfl
      have ho_sub2 : (fun y ↦ A (y - x.1 - B₀ (π y))) =o[𝓝[frontier Ω] x.1]
          fun y ↦ y - x.1 := by
        have hcomp := ((A.isBigO_comp _ _).trans_isLittleO ho_γ).comp_tendsto hπ_tendsto
        have hcomp' := hcomp.trans_isBigO (Asymptotics.isBigO_of_le _ (fun y ↦ hπ_norm y))
        have hev : (fun y ↦ A (y - x.1 - B₀ (π y))) =ᶠ[𝓝[frontier Ω] x.1]
            fun y ↦ A (γ (π y) - γ 0 - B₀ (π y)) := by
          filter_upwards [inter_mem (nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self hr₀)))
            self_mem_nhdsWithin] with y ⟨hyb, hyf⟩
          rw [hγ_π y ⟨hyb, hyf⟩, hγ0]
        exact hcomp'.congr' hev.symm EventuallyEq.rfl
      rw [hasFDerivWithinAt_iff_isLittleO]
      have ho_final := ho_sub1.sub ho_sub2
      refine ho_final.congr' ?_ EventuallyEq.rfl
      filter_upwards with y
      dsimp only [u, A]
      rw [map_sub, map_sub]
      abel
    exact h1.inter h2
  · have hsub_eq : (boundaryC1HolderSubmodule α Ω : Set (BoundaryJet α Ω)) =
        {J : BoundaryJet α Ω | J.2 = 0} := by
      ext J
      exact mem_boundaryC1HolderSubmodule_iff_neg hΩ J
    rw [hsub_eq]
    exact isClosed_singleton.preimage continuous_snd

end BoundaryC1HolderDefs

/-- The Banach space `C^{1,α}(\partial\Omega)` of `α`-Hölder continuously differentiable
functions on the boundary `frontier Ω` of a `C^{1,α}` domain `Ω ⊆ ℝⁿ`. -/
structure BoundaryC1Holder {n : ℕ} (α : ℝ≥0) (Ω : Set (EuclideanSpace ℝ (Fin n))) where
  /-- The underlying element of `boundaryC1HolderSubmodule α Ω`. -/
  toSubmodule : boundaryC1HolderSubmodule α Ω

namespace BoundaryC1Holder

section BasicAPI

variable {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- `toSubmodule` is injective. -/
theorem toSubmodule_injective :
    Function.Injective (toSubmodule : BoundaryC1Holder α Ω → boundaryC1HolderSubmodule α Ω) :=
  fun ⟨_⟩ ⟨_⟩ h ↦ congrArg mk h

/-- The underlying `α`-Hölder value function on `frontier Ω`. -/
def valHolder (u : BoundaryC1Holder α Ω) : TauCeti.HolderSpace α (frontier Ω) ℝ :=
  u.toSubmodule.1.1

/-- The underlying `α`-Hölder tangential gradient field on `frontier Ω`. -/
def tangGradHolder (u : BoundaryC1Holder α Ω) :
    TauCeti.HolderSpace α (frontier Ω) (EuclideanSpace ℝ (Fin n)) :=
  u.toSubmodule.1.2

/-- The canonical tangential gradient is orthogonal to the outward unit normal along `frontier Ω`.
-/
theorem tangGradHolder_inner_normal (u : BoundaryC1Holder α Ω)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (x : frontier Ω) :
    ⟪u.tangGradHolder x,
      TauCeti.PDE.c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω x.1⟫_ℝ = 0 :=
  ((mem_boundaryC1HolderSubmodule_iff_pos hΩ u.toSubmodule.1).mp u.toSubmodule.2).1 x

private theorem hasFDerivWithinAt_valHolder_ext (u : BoundaryC1Holder α Ω)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (x : frontier Ω) :
    HasFDerivWithinAt (extBoundaryFun Ω (fun z ↦ u.valHolder z))
      (innerSL ℝ (u.tangGradHolder x)) (frontier Ω) x.1 :=
  ((mem_boundaryC1HolderSubmodule_iff_pos hΩ u.toSubmodule.1).mp u.toSubmodule.2).2 x

private theorem tangGradHolder_eq_zero_of_not_domain (u : BoundaryC1Holder α Ω)
    (hΩ : ¬ TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    u.tangGradHolder = 0 :=
  (mem_boundaryC1HolderSubmodule_iff_neg hΩ u.toSubmodule.1).mp u.toSubmodule.2

/-- Any ambient function agreeing with `u` on `frontier Ω` has Fréchet derivative
`innerSL ℝ (u.tangGradHolder x)` within `frontier Ω`. -/
theorem hasFDerivWithinAt_frontier (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (u : BoundaryC1Holder α Ω) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ z : frontier Ω, g z.1 = u.valHolder z) (x : frontier Ω) :
    HasFDerivWithinAt g (innerSL ℝ (u.tangGradHolder x)) (frontier Ω) x.1 := by
  have hev : g =ᶠ[𝓝[frontier Ω] x.1] extBoundaryFun Ω (fun z ↦ u.valHolder z) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [extBoundaryFun_of_mem _ hy, hg ⟨y, hy⟩]
  exact (u.hasFDerivWithinAt_valHolder_ext hΩ x).congr_of_eventuallyEq hev
    (by rw [hg x, extBoundaryFun_of_mem _ x.2])

/-- Construct an element of `BoundaryC1Holder α Ω` on a bounded `C^{1,α}` domain `Ω` from its
`α`-Hölder value and tangential gradient fields, verifying differentiability via any ambient
extension `g`. -/
def mkOfDomain (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (valH : TauCeti.HolderSpace α (frontier Ω) ℝ)
    (gradH : TauCeti.HolderSpace α (frontier Ω) (EuclideanSpace ℝ (Fin n)))
    (horth : ∀ x : frontier Ω,
      ⟪gradH x, TauCeti.PDE.c1OutwardNormal
        (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω x.1⟫_ℝ = 0)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ x : frontier Ω, valH x = g x.1)
    (hderiv : ∀ x : frontier Ω,
      HasFDerivWithinAt g (innerSL ℝ (gradH x)) (frontier Ω) x.1) :
    BoundaryC1Holder α Ω :=
  ⟨⟨(valH, gradH), (mem_boundaryC1HolderSubmodule_iff_pos hΩ (valH, gradH)).mpr
    ⟨horth, fun x ↦ by
      have hev : extBoundaryFun Ω (fun z ↦ valH z) =ᶠ[𝓝[frontier Ω] x.1] g := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [extBoundaryFun_of_mem _ hy, hg ⟨y, hy⟩]
      exact (hderiv x).congr_of_eventuallyEq hev (by rw [extBoundaryFun_of_mem _ x.2, hg x])⟩⟩⟩

@[simp] theorem valHolder_mkOfDomain
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (valH : TauCeti.HolderSpace α (frontier Ω) ℝ)
    (gradH : TauCeti.HolderSpace α (frontier Ω) (EuclideanSpace ℝ (Fin n)))
    (horth : ∀ x : frontier Ω,
      ⟪gradH x, TauCeti.PDE.c1OutwardNormal
        (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω x.1⟫_ℝ = 0)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ x : frontier Ω, valH x = g x.1)
    (hderiv : ∀ x : frontier Ω,
      HasFDerivWithinAt g (innerSL ℝ (gradH x)) (frontier Ω) x.1) :
    (mkOfDomain hΩ valH gradH horth hg hderiv).valHolder = valH := by rfl

@[simp] theorem tangGradHolder_mkOfDomain
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (valH : TauCeti.HolderSpace α (frontier Ω) ℝ)
    (gradH : TauCeti.HolderSpace α (frontier Ω) (EuclideanSpace ℝ (Fin n)))
    (horth : ∀ x : frontier Ω,
      ⟪gradH x, TauCeti.PDE.c1OutwardNormal
        (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω x.1⟫_ℝ = 0)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ x : frontier Ω, valH x = g x.1)
    (hderiv : ∀ x : frontier Ω,
      HasFDerivWithinAt g (innerSL ℝ (gradH x)) (frontier Ω) x.1) :
    (mkOfDomain hΩ valH gradH horth hg hderiv).tangGradHolder = gradH := by rfl

/-- The boundary value projection `valHolder` is injective on `BoundaryC1Holder α Ω`. -/
theorem valHolder_injective :
    Function.Injective (valHolder : BoundaryC1Holder α Ω → TauCeti.HolderSpace α (frontier Ω) ℝ) :=
  fun u v huv ↦ by
    apply toSubmodule_injective
    apply Subtype.ext
    refine Prod.ext huv ?_
    by_cases hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω
    · have hC1 := isC1Domain_of_isBoundedCkHolderDomain hΩ
      apply TauCeti.HolderSpace.ext
      intro x
      let τ : EuclideanSpace ℝ (Fin n) := u.tangGradHolder x - v.tangGradHolder x
      have hτ_orth : ⟪τ,
          TauCeti.PDE.c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω x.1⟫_ℝ =
          0 := by
        rw [inner_sub_left, u.tangGradHolder_inner_normal hΩ x,
          v.tangGradHolder_inner_normal hΩ x, sub_zero]
      obtain ⟨γ, hγ0, hγd, hγf⟩ := TauCeti.PDE.exists_c1_boundary_curve hC1 x.2 hτ_orth
      have hdu := u.hasFDerivWithinAt_valHolder_ext hΩ x
      have hdv := v.hasFDerivWithinAt_valHolder_ext hΩ x
      have hfun : extBoundaryFun Ω (fun z ↦ u.valHolder z) =
          extBoundaryFun Ω (fun z ↦ v.valHolder z) := by rw [huv]
      rw [hfun] at hdu
      have hdiff_zero : HasFDerivWithinAt (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ))
          (innerSL ℝ τ) (frontier Ω) (γ 0) := by
        rw [hγ0]
        have hs := hdu.sub hdv
        refine (hs.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_) (by simp)).congr_fderiv
          ?_
        · simp
        · ext w
          simp only [τ, sub_apply, innerSL_apply_apply, inner_sub_left]
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hγf
      have hmaps : MapsTo γ (ball (0 : ℝ) δ) (frontier Ω) := fun t ht ↦ hball (by simpa using ht)
      have hcomp := (hdiff_zero.comp_hasDerivWithinAt 0 hγd.hasDerivWithinAt hmaps).hasDerivAt
        (ball_mem_nhds 0 hδ)
      have h0 := hcomp.unique (hasDerivAt_const 0 0)
      change ⟪τ, τ⟫_ℝ = 0 at h0
      exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
    · change u.tangGradHolder = v.tangGradHolder
      rw [u.tangGradHolder_eq_zero_of_not_domain hΩ, v.tangGradHolder_eq_zero_of_not_domain hΩ]

instance : FunLike (BoundaryC1Holder α Ω) (frontier Ω) ℝ where
  coe u := u.valHolder
  coe_injective _ _ h := valHolder_injective (TauCeti.HolderSpace.ext (congrFun h))

/-- Pointwise extensionality for `BoundaryC1Holder α Ω`. -/
@[ext]
theorem ext {u v : BoundaryC1Holder α Ω} (h : ∀ z : frontier Ω, u z = v z) : u = v :=
  DFunLike.ext u v h

@[simp]
theorem valHolder_apply (u : BoundaryC1Holder α Ω) (z : frontier Ω) : u.valHolder z = u z := rfl

instance : Zero (BoundaryC1Holder α Ω) := ⟨⟨0⟩⟩
instance : Add (BoundaryC1Holder α Ω) := ⟨fun u v ↦ ⟨u.toSubmodule + v.toSubmodule⟩⟩
instance : Neg (BoundaryC1Holder α Ω) := ⟨fun u ↦ ⟨-u.toSubmodule⟩⟩
instance : Sub (BoundaryC1Holder α Ω) := ⟨fun u v ↦ ⟨u.toSubmodule - v.toSubmodule⟩⟩
instance : SMul ℝ (BoundaryC1Holder α Ω) := ⟨fun c u ↦ ⟨c • u.toSubmodule⟩⟩
instance : SMul ℕ (BoundaryC1Holder α Ω) := ⟨fun m u ↦ ⟨m • u.toSubmodule⟩⟩
instance : SMul ℤ (BoundaryC1Holder α Ω) := ⟨fun m u ↦ ⟨m • u.toSubmodule⟩⟩

@[simp] theorem valHolder_zero : (0 : BoundaryC1Holder α Ω).valHolder = 0 := by rfl
@[simp] theorem valHolder_add (u v : BoundaryC1Holder α Ω) :
    (u + v).valHolder = u.valHolder + v.valHolder := by rfl
@[simp] theorem valHolder_sub (u v : BoundaryC1Holder α Ω) :
    (u - v).valHolder = u.valHolder - v.valHolder := by rfl
@[simp] theorem valHolder_neg (u : BoundaryC1Holder α Ω) :
    (-u).valHolder = -u.valHolder := by rfl
@[simp] theorem valHolder_smul (c : ℝ) (u : BoundaryC1Holder α Ω) :
    (c • u).valHolder = c • u.valHolder := by rfl

@[simp] theorem tangGradHolder_zero : (0 : BoundaryC1Holder α Ω).tangGradHolder = 0 := by rfl
@[simp] theorem tangGradHolder_add (u v : BoundaryC1Holder α Ω) :
    (u + v).tangGradHolder = u.tangGradHolder + v.tangGradHolder := by rfl
@[simp] theorem tangGradHolder_sub (u v : BoundaryC1Holder α Ω) :
    (u - v).tangGradHolder = u.tangGradHolder - v.tangGradHolder := by rfl
@[simp] theorem tangGradHolder_neg (u : BoundaryC1Holder α Ω) :
    (-u).tangGradHolder = -u.tangGradHolder := by rfl
@[simp] theorem tangGradHolder_smul (c : ℝ) (u : BoundaryC1Holder α Ω) :
    (c • u).tangGradHolder = c • u.tangGradHolder := by rfl

@[simp] theorem zero_apply (z : frontier Ω) : (0 : BoundaryC1Holder α Ω) z = 0 :=
  TauCeti.HolderSpace.zero_apply z
@[simp] theorem add_apply (u v : BoundaryC1Holder α Ω) (z : frontier Ω) :
    (u + v) z = u z + v z := TauCeti.HolderSpace.add_apply u.valHolder v.valHolder z
@[simp] theorem sub_apply (u v : BoundaryC1Holder α Ω) (z : frontier Ω) :
    (u - v) z = u z - v z := TauCeti.HolderSpace.sub_apply u.valHolder v.valHolder z
@[simp] theorem neg_apply (u : BoundaryC1Holder α Ω) (z : frontier Ω) :
    (-u) z = -u z := TauCeti.HolderSpace.neg_apply u.valHolder z
@[simp] theorem smul_apply (c : ℝ) (u : BoundaryC1Holder α Ω) (z : frontier Ω) :
    (c • u) z = c • u z := TauCeti.HolderSpace.smul_apply c u.valHolder z

private theorem toSubmodule_zero : (0 : BoundaryC1Holder α Ω).toSubmodule = 0 := rfl

instance : AddCommGroup (BoundaryC1Holder α Ω) := by
  exact Function.Injective.addCommGroup toSubmodule toSubmodule_injective
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℝ (BoundaryC1Holder α Ω) := by
  exact Function.Injective.module ℝ
    { toFun := toSubmodule, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    toSubmodule_injective (fun _ _ ↦ rfl)

instance instNorm : Norm (BoundaryC1Holder α Ω) := ⟨fun u ↦ ‖u.toSubmodule‖⟩

theorem norm_def (u : BoundaryC1Holder α Ω) :
    ‖u‖ = max ‖u.valHolder‖ ‖u.tangGradHolder‖ := by
  change ‖(u.toSubmodule : BoundaryJet α Ω)‖ = max ‖u.valHolder‖ ‖u.tangGradHolder‖
  rw [Prod.norm_def]
  rfl

instance instNormedAddCommGroup : NormedAddCommGroup (BoundaryC1Holder α Ω) :=
  NormedAddCommGroup.ofCore
    { norm_nonneg := fun u ↦ norm_nonneg u.toSubmodule
      norm_smul := fun (c : ℝ) u ↦ norm_smul c u.toSubmodule
      norm_triangle := fun u v ↦ norm_add_le u.toSubmodule v.toSubmodule
      norm_eq_zero_iff := fun u ↦ by
        change ‖u.toSubmodule‖ = 0 ↔ u = 0
        rw [norm_eq_zero]
        exact ⟨fun h ↦ toSubmodule_injective h, fun h ↦ by rw [h, toSubmodule_zero]⟩ }

instance instNormedSpace : NormedSpace ℝ (BoundaryC1Holder α Ω) where
  norm_smul_le c u := (norm_smul c u.toSubmodule).le

private theorem isometry_toSubmodule :
    Isometry (toSubmodule : BoundaryC1Holder α Ω → boundaryC1HolderSubmodule α Ω) :=
  Isometry.of_dist_eq fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact (Submodule.norm_coe (u.toSubmodule - v.toSubmodule)).symm

instance instCompleteSpace : CompleteSpace (BoundaryC1Holder α Ω) := by
  have : CompleteSpace (boundaryC1HolderSubmodule α Ω) :=
    (isClosed_boundaryC1HolderSubmodule α Ω).completeSpace_coe
  exact (isometry_toSubmodule.isUniformInducing.completeSpace_congr
    fun s ↦ ⟨⟨s⟩, rfl⟩).2 inferInstance

theorem norm_valHolder_le (u : BoundaryC1Holder α Ω) : ‖u.valHolder‖ ≤ ‖u‖ := by
  rw [norm_def]; exact le_max_left _ _

theorem norm_tangGradHolder_le (u : BoundaryC1Holder α Ω) : ‖u.tangGradHolder‖ ≤ ‖u‖ := by
  rw [norm_def]; exact le_max_right _ _

theorem norm_apply_le (u : BoundaryC1Holder α Ω) (z : frontier Ω) : ‖u z‖ ≤ ‖u‖ :=
  (u.valHolder.norm_apply_le z).trans u.norm_valHolder_le

/-- Continuous linear inclusion `BoundaryC1Holder α Ω →L[ℝ] TauCeti.HolderSpace α (frontier Ω) ℝ`.
-/
def valHolderCLM : BoundaryC1Holder α Ω →L[ℝ] TauCeti.HolderSpace α (frontier Ω) ℝ :=
  LinearMap.mkContinuous
    { toFun := valHolder, map_add' := valHolder_add, map_smul' := valHolder_smul }
    1 (fun u ↦ by rw [one_mul]; exact u.norm_valHolder_le)

@[simp] theorem valHolderCLM_apply (u : BoundaryC1Holder α Ω) :
    valHolderCLM u = u.valHolder := by rfl

theorem norm_valHolderCLM_le_one :
    ‖(valHolderCLM : BoundaryC1Holder α Ω →L[ℝ] TauCeti.HolderSpace α (frontier Ω) ℝ)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Continuous linear projection onto the tangential gradient field. -/
def tangGradHolderCLM :
    BoundaryC1Holder α Ω →L[ℝ] TauCeti.HolderSpace α (frontier Ω) (EuclideanSpace ℝ (Fin n)) :=
  LinearMap.mkContinuous
    { toFun := tangGradHolder, map_add' := tangGradHolder_add, map_smul' := tangGradHolder_smul }
    1 (fun u ↦ by rw [one_mul]; exact u.norm_tangGradHolder_le)

@[simp] theorem tangGradHolderCLM_apply (u : BoundaryC1Holder α Ω) :
    tangGradHolderCLM u = u.tangGradHolder := by rfl

/-- Pointwise evaluation at `z : frontier Ω` as a continuous linear functional of norm at most `1`.
-/
def evalCLM (z : frontier Ω) : BoundaryC1Holder α Ω →L[ℝ] ℝ :=
  (TauCeti.HolderSpace.evalCLM (α := α) (Y := ℝ) z).comp valHolderCLM

@[simp] theorem evalCLM_apply (z : frontier Ω) (u : BoundaryC1Holder α Ω) :
    evalCLM z u = u z := by
  change TauCeti.HolderSpace.evalCLM (α := α) (Y := ℝ) z (valHolderCLM u) = u z
  rw [TauCeti.HolderSpace.evalCLM_apply, valHolderCLM_apply, valHolder_apply]

/-- Constant-function embedding `ℝ →L[ℝ] BoundaryC1Holder α Ω`. -/
def constCLM : ℝ →L[ℝ] BoundaryC1Holder α Ω :=
  LinearMap.mkContinuous
    { toFun := fun c ↦
        ⟨⟨(TauCeti.HolderSpace.constL (α := α) (X := frontier Ω) c, 0), by
          by_cases hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω
          · rw [mem_boundaryC1HolderSubmodule_iff_pos hΩ]
            refine ⟨fun x ↦ by simp, fun x ↦ ?_⟩
            have hev : extBoundaryFun Ω (fun z ↦
                TauCeti.HolderSpace.constL (α := α) (X := frontier Ω) c z) =ᶠ[𝓝[frontier Ω] x.1]
                fun _ ↦ c := by
              filter_upwards [self_mem_nhdsWithin] with y hy
              rw [extBoundaryFun_of_mem _ hy, TauCeti.HolderSpace.constL_apply,
                TauCeti.HolderSpace.const_apply]
            have hg : innerSL ℝ ((0 :
                TauCeti.HolderSpace α (frontier Ω) (EuclideanSpace ℝ (Fin n))) x) = 0 := by
              simp
            rw [hg]
            exact (hasFDerivWithinAt_const c x.1 (frontier Ω)).congr_of_eventuallyEq hev
              (by rw [extBoundaryFun_of_mem _ x.2, TauCeti.HolderSpace.constL_apply,
                TauCeti.HolderSpace.const_apply])
          · rw [mem_boundaryC1HolderSubmodule_iff_neg hΩ]⟩⟩
      map_add' := fun c d ↦ by
        apply ext; intro z
        change TauCeti.HolderSpace.constL (α := α) (X := frontier Ω) (c + d) z =
          TauCeti.HolderSpace.constL (α := α) (X := frontier Ω) c z +
            TauCeti.HolderSpace.constL (α := α) (X := frontier Ω) d z
        simp [TauCeti.HolderSpace.constL_apply]
      map_smul' := fun r c ↦ by
        apply ext; intro z
        change TauCeti.HolderSpace.constL (α := α) (X := frontier Ω) (r • c) z =
          r • TauCeti.HolderSpace.constL (α := α) (X := frontier Ω) c z
        simp [TauCeti.HolderSpace.constL_apply] }
    1 fun c ↦ by
      rw [one_mul, norm_def]
      change max ‖TauCeti.HolderSpace.constL (α := α) (X := frontier Ω) c‖
        ‖(0 : TauCeti.HolderSpace α (frontier Ω) (EuclideanSpace ℝ (Fin n)))‖ ≤ ‖c‖
      rw [norm_zero]
      exact max_le (by simpa [TauCeti.HolderSpace.constL_apply] using
        TauCeti.HolderSpace.norm_const_le (α := α) (X := frontier Ω) c) (norm_nonneg c)

@[simp] theorem constCLM_apply (c : ℝ) (z : frontier Ω) :
    (constCLM (α := α) (Ω := Ω) c : BoundaryC1Holder α Ω) z = c := by
  change TauCeti.HolderSpace.constL (α := α) (X := frontier Ω) c z = c
  simp [TauCeti.HolderSpace.constL_apply]

@[simp] theorem tangGradHolder_constCLM (c : ℝ) :
    (constCLM (α := α) (Ω := Ω) c : BoundaryC1Holder α Ω).tangGradHolder = 0 := by rfl

/-- Pointwise multiplication `BoundaryC1Holder α Ω →L[ℝ] BoundaryC1Holder α Ω →L[ℝ]
BoundaryC1Holder α Ω`. -/
def mulCLM : BoundaryC1Holder α Ω →L[ℝ] BoundaryC1Holder α Ω →L[ℝ] BoundaryC1Holder α Ω :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦
            let valH := (ContinuousLinearMap.mul ℝ ℝ).compHolder₂ u.valHolder v.valHolder
            let gradH := (ContinuousLinearMap.lsmul ℝ ℝ).compHolder₂ u.valHolder v.tangGradHolder +
              (ContinuousLinearMap.lsmul ℝ ℝ).compHolder₂ v.valHolder u.tangGradHolder
            ⟨⟨(valH, gradH), by
              by_cases hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω
              · rw [mem_boundaryC1HolderSubmodule_iff_pos hΩ]
                refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
                · simp only [gradH, TauCeti.HolderSpace.add_apply,
                    ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.lsmul_apply,
                    inner_add_left, real_inner_smul_left,
                    u.tangGradHolder_inner_normal hΩ x, v.tangGradHolder_inner_normal hΩ x,
                    mul_zero, add_zero]
                · have hev : extBoundaryFun Ω (fun w ↦ valH w) =
                      extBoundaryFun Ω (fun w ↦ u.valHolder w) *
                        extBoundaryFun Ω (fun w ↦ v.valHolder w) := by
                    ext y
                    classical
                    by_cases hy : y ∈ frontier Ω
                    · simp [extBoundaryFun_of_mem _ hy, valH,
                        ContinuousLinearMap.compHolder₂_apply]
                    · simp [extBoundaryFun_of_notMem _ hy]
                  have hd := (u.hasFDerivWithinAt_valHolder_ext hΩ x).mul
                    (v.hasFDerivWithinAt_valHolder_ext hΩ x)
                  rw [hev]
                  refine hd.congr_fderiv ?_
                  ext w
                  simp only [_root_.add_apply, FunLike.coe_smul, Pi.smul_apply,
                    smul_eq_mul, innerSL_apply_apply, extBoundaryFun_of_mem _ x.2, valHolder_apply,
                    gradH, TauCeti.HolderSpace.add_apply, ContinuousLinearMap.compHolder₂_apply,
                    ContinuousLinearMap.lsmul_apply, inner_add_left, real_inner_smul_left]
              · rw [mem_boundaryC1HolderSubmodule_iff_neg hΩ]
                simp [gradH, u.tangGradHolder_eq_zero_of_not_domain hΩ,
                  v.tangGradHolder_eq_zero_of_not_domain hΩ]⟩⟩
          map_add' := fun v₁ v₂ ↦ by
            apply ext; intro z
            change (ContinuousLinearMap.mul ℝ ℝ).compHolder₂ u.valHolder (v₁ + v₂).valHolder z =
              (ContinuousLinearMap.mul ℝ ℝ).compHolder₂ u.valHolder v₁.valHolder z +
                (ContinuousLinearMap.mul ℝ ℝ).compHolder₂ u.valHolder v₂.valHolder z
            rw [valHolder_add, map_add, TauCeti.HolderSpace.add_apply]
          map_smul' := fun c v ↦ by
            apply ext; intro z
            change (ContinuousLinearMap.mul ℝ ℝ).compHolder₂ u.valHolder (c • v).valHolder z =
              c • (ContinuousLinearMap.mul ℝ ℝ).compHolder₂ u.valHolder v.valHolder z
            rw [valHolder_smul, map_smul, TauCeti.HolderSpace.smul_apply] }
      map_add' := fun u₁ u₂ ↦ by
        ext v z
        change (ContinuousLinearMap.mul ℝ ℝ).compHolder₂ (u₁ + u₂).valHolder v.valHolder z =
          (ContinuousLinearMap.mul ℝ ℝ).compHolder₂ u₁.valHolder v.valHolder z +
            (ContinuousLinearMap.mul ℝ ℝ).compHolder₂ u₂.valHolder v.valHolder z
        rw [valHolder_add, map_add, _root_.add_apply, TauCeti.HolderSpace.add_apply]
      map_smul' := fun c u ↦ by
        ext v z
        change (ContinuousLinearMap.mul ℝ ℝ).compHolder₂ (c • u).valHolder v.valHolder z =
          c • (ContinuousLinearMap.mul ℝ ℝ).compHolder₂ u.valHolder v.valHolder z
        rw [valHolder_smul, map_smul, _root_.smul_apply, TauCeti.HolderSpace.smul_apply] }
    2 fun u v ↦ by
      rw [norm_def]
      have hmul_norm : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦
          ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
        simp
      have hlsmul_norm : ‖(ContinuousLinearMap.lsmul ℝ ℝ :
          ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦
          ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
        simp [norm_smul]
      have hv0 : ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂ u.valHolder v.valHolder‖ ≤
          ‖u‖ * ‖v‖ := by
        calc
          _ ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖u.valHolder‖ * ‖v.valHolder‖ :=
              (ContinuousLinearMap.mul ℝ ℝ).norm_compHolder₂_apply_le _ _
          _ ≤ 1 * ‖u‖ * ‖v‖ := by
              gcongr
              · exact u.norm_valHolder_le
              · exact v.norm_valHolder_le
          _ = ‖u‖ * ‖v‖ := by rw [one_mul]
      have hg1 : ‖(ContinuousLinearMap.lsmul ℝ ℝ).compHolder₂ u.valHolder v.tangGradHolder‖ ≤
          ‖u‖ * ‖v‖ := by
        calc
          _ ≤ ‖(ContinuousLinearMap.lsmul ℝ ℝ :
                ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ *
              ‖u.valHolder‖ * ‖v.tangGradHolder‖ :=
              (ContinuousLinearMap.lsmul ℝ ℝ).norm_compHolder₂_apply_le _ _
          _ ≤ 1 * ‖u‖ * ‖v‖ := by
              gcongr
              · exact u.norm_valHolder_le
              · exact v.norm_tangGradHolder_le
          _ = ‖u‖ * ‖v‖ := by rw [one_mul]
      have hg2 : ‖(ContinuousLinearMap.lsmul ℝ ℝ).compHolder₂ v.valHolder u.tangGradHolder‖ ≤
          ‖u‖ * ‖v‖ := by
        calc
          _ ≤ ‖(ContinuousLinearMap.lsmul ℝ ℝ :
                ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ *
              ‖v.valHolder‖ * ‖u.tangGradHolder‖ :=
              (ContinuousLinearMap.lsmul ℝ ℝ).norm_compHolder₂_apply_le _ _
          _ ≤ 1 * ‖v‖ * ‖u‖ := by
              gcongr
              · exact v.norm_valHolder_le
              · exact u.norm_tangGradHolder_le
          _ = ‖u‖ * ‖v‖ := by ring
      change max ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂ u.valHolder v.valHolder‖
          ‖(ContinuousLinearMap.lsmul ℝ ℝ).compHolder₂ u.valHolder v.tangGradHolder +
            (ContinuousLinearMap.lsmul ℝ ℝ).compHolder₂ v.valHolder u.tangGradHolder‖ ≤
        2 * ‖u‖ * ‖v‖
      exact max_le
        (hv0.trans (by
          have hnn : 0 ≤ ‖u‖ * ‖v‖ := by positivity
          calc
            ‖u‖ * ‖v‖ ≤ 2 * (‖u‖ * ‖v‖) := by linarith
            _ = 2 * ‖u‖ * ‖v‖ := by ring))
        ((norm_add_le _ _).trans (by
          calc
            ‖_‖ + ‖_‖ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ := add_le_add hg1 hg2
            _ = 2 * ‖u‖ * ‖v‖ := by ring))

@[simp] theorem mulCLM_apply (u v : BoundaryC1Holder α Ω) (z : frontier Ω) :
    mulCLM u v z = u z * v z :=
  (ContinuousLinearMap.mul ℝ ℝ).compHolder₂_apply u.valHolder v.valHolder z

end BasicAPI

end BoundaryC1Holder

section CompactInclusion

private lemma boundedSpace_of_isBounded {X : Type*} [PseudoMetricSpace X] {s : Set X}
    (hs : Bornology.IsBounded s) : BoundedSpace s := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hs
  exact Metric.boundedSpace_iff.mpr ⟨C, fun a b ↦ hC a.2 b.2⟩

private def closureInclusionFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {α β : ℝ≥0} {U : Set E}
    [BoundedSpace (closure U)] (hU_open : IsOpen U) (hβα : β ≤ α)
    (u : ClosureC1Holder α U F) : ClosureC1Holder β U F :=
  ClosureC1Holder.mkOfHolder u.extZero
    (TauCeti.HolderSpace.inclusionL (X := closure U) (Y := F) hβα u.valHolder)
    (TauCeti.HolderSpace.inclusionL (X := closure U) (Y := E →L[ℝ] F) hβα u.gradHolder)
    (fun z ↦ by
      rw [u.extZero_of_mem z.2]
      exact TauCeti.HolderSpace.inclusionL_apply hβα u.valHolder z)
    (fun x hx ↦ by
      rw [TauCeti.HolderSpace.inclusionL_apply hβα u.gradHolder]
      exact u.hasFDerivAt_extZero hx)
    (fun z hz ↦ (hz (by simp [hU_open.interior_eq])).elim)

private lemma valHolder_closureInclusionFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {α β : ℝ≥0} {U : Set E}
    [BoundedSpace (closure U)] (hU_open : IsOpen U) (hβα : β ≤ α)
    (u : ClosureC1Holder α U F) :
    (closureInclusionFun hU_open hβα u).valHolder =
      TauCeti.HolderSpace.inclusionL (X := closure U) (Y := F) hβα u.valHolder :=
  ClosureC1Holder.valHolder_mkOfHolder _ _ _ _ _ _

private lemma gradHolder_closureInclusionFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {α β : ℝ≥0} {U : Set E}
    [BoundedSpace (closure U)] (hU_open : IsOpen U) (hβα : β ≤ α)
    (u : ClosureC1Holder α U F) :
    (closureInclusionFun hU_open hβα u).gradHolder =
      TauCeti.HolderSpace.inclusionL (X := closure U) (Y := E →L[ℝ] F) hβα u.gradHolder :=
  ClosureC1Holder.gradHolder_mkOfHolder _ _ _ _ _ _

/-- Continuous linear inclusion `ClosureC1Holder α U F →L[ℝ] ClosureC1Holder β U F` for `β ≤ α`
on a bounded open set `U ⊆ E`. -/
def ClosureC1Holder.inclusionCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {α β : ℝ≥0} {U : Set E}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U) (hβα : β ≤ α) :
    ClosureC1Holder α U F →L[ℝ] ClosureC1Holder β U F :=
  have : BoundedSpace (closure U) := boundedSpace_of_isBounded hU_bdd.closure
  let incV := TauCeti.HolderSpace.inclusionL (X := closure U) (Y := F) hβα
  let incG := TauCeti.HolderSpace.inclusionL (X := closure U) (Y := E →L[ℝ] F) hβα
  let D : ℝ := max (‖incV‖) (‖incG‖)
  LinearMap.mkContinuous
    { toFun := closureInclusionFun hU_open hβα
      map_add' := fun u v ↦ by
        apply ClosureC1Holder.ext; intro z
        rw [← ClosureC1Holder.valHolder_apply, ClosureC1Holder.add_apply,
          ← ClosureC1Holder.valHolder_apply, ← ClosureC1Holder.valHolder_apply,
          valHolder_closureInclusionFun, valHolder_closureInclusionFun,
          valHolder_closureInclusionFun, ClosureC1Holder.valHolder_add, map_add,
          TauCeti.HolderSpace.add_apply]
      map_smul' := fun c u ↦ by
        apply ClosureC1Holder.ext; intro z
        simp only [RingHom.id_apply]
        rw [← ClosureC1Holder.valHolder_apply, ClosureC1Holder.smul_apply,
          ← ClosureC1Holder.valHolder_apply, valHolder_closureInclusionFun,
          valHolder_closureInclusionFun, ClosureC1Holder.valHolder_smul, map_smul,
          TauCeti.HolderSpace.smul_apply] }
    D fun u ↦ by
      change ‖closureInclusionFun hU_open hβα u‖ ≤ D * ‖u‖
      rw [ClosureC1Holder.norm_def, valHolder_closureInclusionFun, gradHolder_closureInclusionFun]
      refine max_le ?_ ?_
      · calc
          ‖incV u.valHolder‖ ≤ ‖incV‖ * ‖u.valHolder‖ := incV.le_opNorm _
          _ ≤ D * ‖u‖ := mul_le_mul (le_max_left _ _) u.norm_valHolder_le (norm_nonneg _)
              (le_trans (norm_nonneg incV) (le_max_left _ _))
      · calc
          ‖incG u.gradHolder‖ ≤ ‖incG‖ * ‖u.gradHolder‖ := incG.le_opNorm _
          _ ≤ D * ‖u‖ := mul_le_mul (le_max_right _ _) u.norm_gradHolder_le (norm_nonneg _)
              (le_trans (norm_nonneg incV) (le_max_left _ _))

@[simp] theorem ClosureC1Holder.inclusionCLM_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {α β : ℝ≥0}
    {U : Set E} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U) (hβα : β ≤ α)
    (u : ClosureC1Holder α U F) (z : closure U) :
    ClosureC1Holder.inclusionCLM hU_open hU_bdd hβα u z = u z := by
  have : BoundedSpace (closure U) := boundedSpace_of_isBounded hU_bdd.closure
  change (closureInclusionFun hU_open hβα u).valHolder z = u z
  rw [valHolder_closureInclusionFun, TauCeti.HolderSpace.inclusionL_apply hβα]
  rfl

private theorem ClosureC1Holder.gradHolder_inclusionCLM {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {α β : ℝ≥0}
    {U : Set E} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U) (hβα : β ≤ α)
    (u : ClosureC1Holder α U F) :
    let : BoundedSpace (closure U) := boundedSpace_of_isBounded hU_bdd.closure
    (ClosureC1Holder.inclusionCLM hU_open hU_bdd hβα u).gradHolder =
      TauCeti.HolderSpace.inclusionL (X := closure U) (Y := E →L[ℝ] F) hβα u.gradHolder := by
  have : BoundedSpace (closure U) := boundedSpace_of_isBounded hU_bdd.closure
  exact gradHolder_closureInclusionFun hU_open hβα u

/-- Compactness of the Hölder inclusion `ClosureC1Holder α U F →L[ℝ] ClosureC1Holder β U F` for
`β < α` on a bounded open set `U` in finite dimensions. -/
theorem isCompactOperator_closureInclusionCLM {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {α β : ℝ≥0} {U : Set E}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U) (hβα : β < α) :
    IsCompactOperator (ClosureC1Holder.inclusionCLM (E := E) (F := F) hU_open hU_bdd hβα.le) := by
  have : CompactSpace (closure U) := isCompact_iff_compactSpace.mp hU_bdd.isCompact_closure
  have : BoundedSpace (closure U) := boundedSpace_of_isBounded hU_bdd.closure
  let inc : ClosureC1Holder α U F →L[ℝ] ClosureC1Holder β U F :=
    ClosureC1Holder.inclusionCLM hU_open hU_bdd hβα.le
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    (inc : ClosureC1Holder α U F →ₗ[ℝ] ClosureC1Holder β U F) one_pos).mpr ?_
  let emb : ClosureC1Holder β U F →L[ℝ] ClosureJet β U F :=
    LinearMap.mkContinuous
      { toFun := fun u ↦ (u.valHolder, u.gradHolder)
        map_add' := fun u v ↦ Prod.ext (ClosureC1Holder.valHolder_add u v)
          (ClosureC1Holder.gradHolder_add u v)
        map_smul' := fun c u ↦ Prod.ext (ClosureC1Holder.valHolder_smul c u)
          (ClosureC1Holder.gradHolder_smul c u) }
      1 fun u ↦ by
        change max ‖u.valHolder‖ ‖u.gradHolder‖ ≤ 1 * ‖u‖
        rw [one_mul, ClosureC1Holder.norm_def]
  have hemb_iso : Isometry emb := Isometry.of_dist_eq fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm, ClosureC1Holder.norm_def]
    change max ‖u.valHolder - v.valHolder‖ ‖u.gradHolder - v.gradHolder‖ =
      max ‖(u - v).valHolder‖ ‖(u - v).gradHolder‖
    rw [ClosureC1Holder.valHolder_sub, ClosureC1Holder.gradHolder_sub]
  let incV := (TauCeti.HolderSpace.inclusionL (X := closure U) (Y := F) hβα.le).comp
    ClosureC1Holder.valHolderCLM
  let incG := (TauCeti.HolderSpace.inclusionL (X := closure U) (Y := E →L[ℝ] F) hβα.le).comp
    ClosureC1Holder.gradHolderCLM
  have hcompV : IsCompactOperator (incV : ClosureC1Holder α U F →
      TauCeti.HolderSpace β (closure U) F) :=
    (TauCeti.HolderSpace.isCompactOperator_inclusionL hβα).comp_clm ClosureC1Holder.valHolderCLM
  have hcompG : IsCompactOperator (incG : ClosureC1Holder α U F →
      TauCeti.HolderSpace β (closure U) (E →L[ℝ] F)) :=
    (TauCeti.HolderSpace.isCompactOperator_inclusionL hβα).comp_clm ClosureC1Holder.gradHolderCLM
  let inl : TauCeti.HolderSpace β (closure U) F →L[ℝ] ClosureJet β U F :=
    ContinuousLinearMap.inl ℝ _ _
  let inr : TauCeti.HolderSpace β (closure U) (E →L[ℝ] F) →L[ℝ] ClosureJet β U F :=
    ContinuousLinearMap.inr ℝ _ _
  have hsumCLM : emb.comp inc = inl.comp incV + inr.comp incG := by
    apply ContinuousLinearMap.ext; intro u
    apply Prod.ext
    · apply TauCeti.HolderSpace.ext; intro z
      change (inc u).valHolder z = incV u z + 0
      rw [ClosureC1Holder.valHolder_apply, ClosureC1Holder.inclusionCLM_apply hU_open hU_bdd hβα.le,
        add_zero]
      simp [incV, TauCeti.HolderSpace.inclusionL_apply]
    · change (inc u).gradHolder = 0 + incG u
      rw [zero_add, ClosureC1Holder.gradHolder_inclusionCLM hU_open hU_bdd hβα.le]
      simp only [incG, ContinuousLinearMap.comp_apply, ClosureC1Holder.gradHolderCLM_apply]
  have hcomp_prod : IsCompactOperator (emb.comp inc) := by
    rw [hsumCLM, FunLike.coe_add]
    exact (hcompV.clm_comp inl).add (hcompG.clm_comp inr)
  have himg_tot : TotallyBounded ((emb.comp inc) '' closedBall 0 1) := by
    obtain ⟨K, hKc, hsub⟩ := IsCompactOperator.image_closedBall_subset_compact
      (f := ((emb.comp inc : ClosureC1Holder α U F →L[ℝ] ClosureJet β U F) :
        ClosureC1Holder α U F →ₗ[ℝ] ClosureJet β U F)) hcomp_prod 1
    exact hKc.totallyBounded.subset hsub
  have himg_eq : (emb.comp inc) '' closedBall 0 1 = emb '' (inc '' closedBall 0 1) :=
    (image_image emb inc (closedBall 0 1)).symm
  rw [himg_eq] at himg_tot
  exact isCompact_iff_totallyBounded_isComplete.mpr
    ⟨((totallyBounded_image_iff hemb_iso.isUniformInducing).mp himg_tot).closure,
      isClosed_closure.isComplete⟩

end CompactInclusion

end HolderPotential

end
