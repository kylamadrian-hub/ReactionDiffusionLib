module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Analysis.Holder.Bilinear

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.Topology.EMetricSpace.Lipschitz
import TauCeti.Topology.MetricSpace.Holder

/-!
# Banach Spaces `C^{1,α}(\overline{U}; F)`

This module defines the Banach space `HolderPotential.ClosureC1Holder α U F` of functions in
`C^{1,α}(\overline{U}; F)` on the closure of an arbitrary subset `U` of a real normed space `E`
with values in a real normed space `F`, together with value and gradient projections, pointwise
evaluation, constants, restriction to open subsets, bilinear multiplication, and a non-degenerate
linear witness on the unit ball.

## Main declarations

* `HolderPotential.ClosureJet`, `HolderPotential.closureC1HolderSubmodule`,
  `HolderPotential.isClosed_closureC1HolderSubmodule`: ambient Hölder jet product and closed
  `ℝ`-submodule defining `C^{1,α}(\overline{U}; F)`.
* `HolderPotential.ClosureC1Holder`: Banach space `C^{1,α}(\overline{U}; F)`, with `valHolder`,
  `gradHolder`, `extZero`, `valHolderCLM`, `gradHolderCLM`, `evalCLM`, `constCLM`, `restrictCLM`,
  and `hasFDerivAt_interior`.
* `HolderPotential.ClosureC1Holder.compBilinearCLM`, `HolderPotential.ClosureC1Holder.mulCLM`,
  `HolderPotential.ClosureC1Holder.smulCLM`: continuous bilinear composition and pointwise product.
* `HolderPotential.ClosureC1Holder.exists_nontrivial_closureC1Holder_ball`: non-degenerate witness
  induced by any continuous linear map on `ball (0 : E) 1`.

## Source correspondence

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer-Verlag, Berlin, 1983, Chapter 4.
-/

public section

noncomputable section

namespace HolderPotential

open Filter Metric Set Topology
open scoped NNReal ENNReal

section ClosureC1HolderDefs

private def extClosureFun {E F : Type*} [TopologicalSpace E] [Zero F]
    (U : Set E) (f : closure U → F) (x : E) : F :=
  by classical exact if hx : x ∈ closure U then f ⟨x, hx⟩ else 0

private theorem extClosureFun_of_mem {E F : Type*} [TopologicalSpace E] [Zero F]
    {U : Set E} (f : closure U → F) {x : E} (hx : x ∈ closure U) :
    extClosureFun U f x = f ⟨x, hx⟩ := by
  classical exact dite_eq_iff'.mpr ⟨fun _ ↦ rfl, fun hnx ↦ (hnx hx).elim⟩

private theorem extClosureFun_add {E F : Type*} [TopologicalSpace E] [AddZeroClass F]
    (U : Set E) (f g : closure U → F) :
    extClosureFun U (f + g) = extClosureFun U f + extClosureFun U g := by
  ext x; classical by_cases hx : x ∈ closure U <;> simp [extClosureFun, hx]

private theorem extClosureFun_smul {E F : Type*} [TopologicalSpace E] [AddZeroClass F]
    [SMulZeroClass ℝ F] (U : Set E) (c : ℝ) (f : closure U → F) :
    extClosureFun U (c • f) = c • extClosureFun U f := by
  ext x; classical by_cases hx : x ∈ closure U <;> simp [extClosureFun, hx]

/-- The ambient Banach product carrying value and gradient Hölder fields on `closure U`. -/
abbrev ClosureJet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ≥0) (U : Set E) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  TauCeti.HolderSpace α (closure U) F × TauCeti.HolderSpace α (closure U) (E →L[ℝ] F)

/-- The closed `ℝ`-submodule of `C^{1,α}(\overline{U}; F)` jets inside
`HolderSpace α (closure U) F × HolderSpace α (closure U) (E →L[ℝ] F)`. -/
def closureC1HolderSubmodule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ≥0) (U : Set E) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Submodule ℝ (ClosureJet α U F) where
  carrier := {J |
    (∀ x (hx : x ∈ interior U),
      HasFDerivAt (extClosureFun U (fun z ↦ J.1 z))
        (J.2 ⟨x, subset_closure (interior_subset hx)⟩) x) ∧
    (∀ z : closure U, (z : E) ∉ closure (interior U) → J.2 z = 0)}
  zero_mem' := by
    refine ⟨fun x _ ↦ ?_, fun _ _ ↦ rfl⟩
    have h0 : extClosureFun U (fun z ↦ (0 : ClosureJet α U F).1 z) = fun _ ↦ 0 := by
      ext y; classical by_cases hy : y ∈ closure U <;> simp [extClosureFun]
    rw [h0]
    exact hasFDerivAt_const 0 x
  add_mem' := by
    intro J K hJ hK
    refine ⟨fun x hx ↦ ?_, fun z hz ↦ ?_⟩
    · have hadd : extClosureFun U (fun z ↦ (J + K).1 z) =
          extClosureFun U (fun z ↦ J.1 z) + extClosureFun U (fun z ↦ K.1 z) := by
        simpa [Pi.add_def, TauCeti.HolderSpace.add_apply] using
          extClosureFun_add U (fun z ↦ J.1 z) (fun z ↦ K.1 z)
      rw [hadd]
      exact (hJ.1 x hx).add (hK.1 x hx)
    · change J.2 z + K.2 z = 0
      rw [hJ.2 z hz, hK.2 z hz, add_zero]
  smul_mem' := by
    intro c J hJ
    refine ⟨fun x hx ↦ ?_, fun z hz ↦ ?_⟩
    · have hsm : extClosureFun U (fun z ↦ (c • J).1 z) =
          c • extClosureFun U (fun z ↦ J.1 z) := by
        simpa [Pi.smul_def, TauCeti.HolderSpace.smul_apply] using
          extClosureFun_smul U c (fun z ↦ J.1 z)
      rw [hsm]
      exact (hJ.1 x hx).const_smul c
    · change c • J.2 z = 0
      rw [hJ.2 z hz, smul_zero]

/-- `closureC1HolderSubmodule α U F` is closed in the product Hölder Banach space. -/
theorem isClosed_closureC1HolderSubmodule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ≥0) (U : Set E) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    IsClosed (closureC1HolderSubmodule α U F : Set (ClosureJet α U F)) := by
  classical
  have h1 : IsClosed {J : ClosureJet α U F |
      ∀ x (hx : x ∈ interior U), HasFDerivAt (extClosureFun U (fun z ↦ J.1 z))
        (J.2 ⟨x, subset_closure (interior_subset hx)⟩) x} := by
    rw [← isSeqClosed_iff_isClosed]
    intro J L hJ hlim x hx
    have hlim1 : Tendsto (fun m ↦ (J m).1) atTop (𝓝 L.1) :=
      (continuous_fst.tendsto L).comp hlim
    have hlim2 : Tendsto (fun m ↦ (J m).2) atTop (𝓝 L.2) :=
      (continuous_snd.tendsto L).comp hlim
    let G : ℕ → E → E →L[ℝ] F := fun m y ↦
      if hy : y ∈ interior U then (J m).2 ⟨y, subset_closure (interior_subset hy)⟩ else 0
    let G₀ : E → E →L[ℝ] F := fun y ↦
      if hy : y ∈ interior U then L.2 ⟨y, subset_closure (interior_subset hy)⟩ else 0
    have hunif : TendstoUniformlyOn G G₀ atTop (interior U) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim2) ε hε
      refine eventually_atTop.mpr ⟨N, fun m hm y hy ↦ ?_⟩
      have hG : G m y = (J m).2 ⟨y, subset_closure (interior_subset hy)⟩ :=
        dite_eq_iff'.mpr ⟨fun _ ↦ rfl, fun hny ↦ (hny hy).elim⟩
      have hG0 : G₀ y = L.2 ⟨y, subset_closure (interior_subset hy)⟩ :=
        dite_eq_iff'.mpr ⟨fun _ ↦ rfl, fun hny ↦ (hny hy).elim⟩
      rw [hG, hG0, dist_comm, dist_eq_norm, ← TauCeti.HolderSpace.sub_apply]
      exact ((J m).2 - L.2).norm_apply_le ⟨y, subset_closure (interior_subset hy)⟩ |>.trans_lt
        (by simpa [dist_eq_norm] using hN m hm)
    have hderiv := hasFDerivAt_of_tendstoUniformlyOn isOpen_interior hunif
      (fun m y hy ↦ by
        have hG : G m y = (J m).2 ⟨y, subset_closure (interior_subset hy)⟩ :=
          dite_eq_iff'.mpr ⟨fun _ ↦ rfl, fun hny ↦ (hny hy).elim⟩
        rw [hG]
        exact hJ m y hy)
      (fun y hy ↦ by
        let z : closure U := ⟨y, subset_closure (interior_subset hy)⟩
        have hev := ((TauCeti.HolderSpace.evalCLM (α := α) (Y := F) z).continuous.tendsto
          L.1).comp hlim1
        have h1eq : (fun m ↦ extClosureFun U (fun w ↦ (J m).1 w) y) =
            fun m ↦ TauCeti.HolderSpace.evalCLM (α := α) (Y := F) z (J m).1 := by
          ext m
          rw [extClosureFun_of_mem _ z.2, TauCeti.HolderSpace.evalCLM_apply]
        have hev' : Tendsto (fun m ↦ extClosureFun U (fun w ↦ (J m).1 w) y) atTop
            (𝓝 (extClosureFun U (fun w ↦ L.1 w) y)) := by
          rw [h1eq, extClosureFun_of_mem _ z.2,
            ← TauCeti.HolderSpace.evalCLM_apply (α := α) (Y := F) z L.1]
          exact hev
        exact hev')
      hx
    have hG0 : G₀ x = L.2 ⟨x, subset_closure (interior_subset hx)⟩ :=
      dite_eq_iff'.mpr ⟨fun _ ↦ rfl, fun hnx ↦ (hnx hx).elim⟩
    rwa [hG0] at hderiv
  have h2 : IsClosed {J : ClosureJet α U F |
      ∀ z : closure U, (z : E) ∉ closure (interior U) → J.2 z = 0} := by
    have heq : {J : ClosureJet α U F |
        ∀ z : closure U, (z : E) ∉ closure (interior U) → J.2 z = 0} =
        ⋂ z : closure U, ⋂ _ : (z : E) ∉ closure (interior U),
          ((TauCeti.HolderSpace.evalCLM (α := α) (Y := E →L[ℝ] F) z).comp
            (ContinuousLinearMap.snd ℝ _ _)) ⁻¹' {0} := by
      ext J; simp
    rw [heq]
    exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_singleton.preimage (ContinuousLinearMap.continuous _)
  exact h1.inter h2

end ClosureC1HolderDefs

/-- The Banach space `C^{1,α}(\overline{U}; F)` of `α`-Hölder continuously differentiable
functions on the closure of `U ⊆ E` with values in `F`. -/
structure ClosureC1Holder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ≥0) (U : Set E) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  /-- The underlying element of `closureC1HolderSubmodule α U F`. -/
  toSubmodule : closureC1HolderSubmodule α U F

namespace ClosureC1Holder

section BasicAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {α : ℝ≥0} {U : Set E}

/-- `toSubmodule` is injective. -/
theorem toSubmodule_injective :
    Function.Injective (toSubmodule : ClosureC1Holder α U F → closureC1HolderSubmodule α U F) :=
  fun ⟨_⟩ ⟨_⟩ h ↦ congrArg mk h

/-- The underlying `α`-Hölder value function in `TauCeti.HolderSpace α (closure U) F`. -/
def valHolder (u : ClosureC1Holder α U F) : TauCeti.HolderSpace α (closure U) F :=
  u.toSubmodule.1.1

/-- The underlying `α`-Hölder Fréchet derivative field in
`TauCeti.HolderSpace α (closure U) (E →L[ℝ] F)`. -/
def gradHolder (u : ClosureC1Holder α U F) : TauCeti.HolderSpace α (closure U) (E →L[ℝ] F) :=
  u.toSubmodule.1.2

/-- Construct an element of `ClosureC1Holder α U F` from an ambient map `f : E → F` agreeing
with `valH` on `closure U`, whose Fréchet derivative on `interior U` matches `gradH`, and where
`gradH` vanishes outside `closure (interior U)`. -/
def mkOfHolder (f : E → F) (valH : TauCeti.HolderSpace α (closure U) F)
    (gradH : TauCeti.HolderSpace α (closure U) (E →L[ℝ] F))
    (hval : ∀ z : closure U, valH z = f z.1)
    (hderiv : ∀ x (hx : x ∈ interior U),
      HasFDerivAt f (gradH ⟨x, subset_closure (interior_subset hx)⟩) x)
    (hzero : ∀ z : closure U, (z : E) ∉ closure (interior U) → gradH z = 0) :
    ClosureC1Holder α U F :=
  ⟨⟨(valH, gradH), ⟨fun x hx ↦ by
    refine (hderiv x hx).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    have hycl : y ∈ closure U := subset_closure (interior_subset hy)
    rw [extClosureFun_of_mem _ hycl, hval ⟨y, hycl⟩],
    hzero⟩⟩⟩

@[simp]
theorem valHolder_mkOfHolder (f : E → F) (valH : TauCeti.HolderSpace α (closure U) F)
    (gradH : TauCeti.HolderSpace α (closure U) (E →L[ℝ] F))
    (hval : ∀ z : closure U, valH z = f z.1)
    (hderiv : ∀ x (hx : x ∈ interior U),
      HasFDerivAt f (gradH ⟨x, subset_closure (interior_subset hx)⟩) x)
    (hzero : ∀ z : closure U, (z : E) ∉ closure (interior U) → gradH z = 0) :
    (mkOfHolder f valH gradH hval hderiv hzero).valHolder = valH := by rfl

@[simp]
theorem gradHolder_mkOfHolder (f : E → F) (valH : TauCeti.HolderSpace α (closure U) F)
    (gradH : TauCeti.HolderSpace α (closure U) (E →L[ℝ] F))
    (hval : ∀ z : closure U, valH z = f z.1)
    (hderiv : ∀ x (hx : x ∈ interior U),
      HasFDerivAt f (gradH ⟨x, subset_closure (interior_subset hx)⟩) x)
    (hzero : ∀ z : closure U, (z : E) ∉ closure (interior U) → gradH z = 0) :
    (mkOfHolder f valH gradH hval hderiv hzero).gradHolder = gradH := by rfl

private theorem hasFDerivAt_extClosureFun (u : ClosureC1Holder α U F) {x : E}
    (hx : x ∈ interior U) :
    HasFDerivAt (extClosureFun U (fun z ↦ u.valHolder z))
      (u.gradHolder ⟨x, subset_closure (interior_subset hx)⟩) x :=
  u.toSubmodule.2.1 x hx

private theorem gradHolder_eq_zero_of_notMem (u : ClosureC1Holder α U F) (z : closure U)
    (hz : (z : E) ∉ closure (interior U)) : u.gradHolder z = 0 :=
  u.toSubmodule.2.2 z hz

/-- The value projection `valHolder` is injective on `ClosureC1Holder α U F`. -/
theorem valHolder_injective :
    Function.Injective (valHolder : ClosureC1Holder α U F → TauCeti.HolderSpace α (closure U) F) :=
  fun u v huv ↦ by
    apply toSubmodule_injective
    apply Subtype.ext
    refine Prod.ext huv ?_
    apply TauCeti.HolderSpace.ext
    intro z
    by_cases hz : (z : E) ∈ closure (interior U)
    · have hcont : Continuous fun y : closure (interior U) ↦
          u.gradHolder ⟨y.1, closure_mono interior_subset y.2⟩ -
          v.gradHolder ⟨y.1, closure_mono interior_subset y.2⟩ := by
        let inc : closure (interior U) → closure U := Set.inclusion (closure_mono interior_subset)
        have hinc : Continuous inc := continuous_inclusion (closure_mono interior_subset)
        exact (u.gradHolder.continuous.comp hinc).sub (v.gradHolder.continuous.comp hinc)
      have hzero : ∀ (y : E) (hy : y ∈ interior U),
          u.gradHolder ⟨y, subset_closure (interior_subset hy)⟩ -
            v.gradHolder ⟨y, subset_closure (interior_subset hy)⟩ = 0 := by
        intro y hy
        have hu := u.hasFDerivAt_extClosureFun hy
        have hv := v.hasFDerivAt_extClosureFun hy
        have hfun : extClosureFun U (fun w ↦ u.valHolder w) =
            extClosureFun U (fun w ↦ v.valHolder w) := by
          rw [huv]
        rw [hfun] at hu
        exact sub_eq_zero.mpr (hu.unique hv)
      let j : interior U → closure (interior U) := Set.inclusion subset_closure
      have hden : DenseRange j := denseRange_iff_closure_range.mpr (by
        ext ⟨w, hw⟩
        simp only [Set.mem_univ, iff_true, Metric.mem_closure_iff, Set.mem_range]
        intro ε hε
        rw [Metric.mem_closure_iff] at hw
        obtain ⟨y, hy, hwy⟩ := hw ε hε
        exact ⟨⟨y, subset_closure hy⟩, ⟨⟨y, hy⟩, rfl⟩, hwy⟩)
      have heq_on : ∀ w : closure (interior U),
          u.gradHolder ⟨w.1, closure_mono interior_subset w.2⟩ -
            v.gradHolder ⟨w.1, closure_mono interior_subset w.2⟩ = 0 :=
        congr_fun (hden.equalizer hcont continuous_const (funext fun y ↦ hzero y.1 y.2))
      exact sub_eq_zero.mp (heq_on ⟨z.1, hz⟩)
    · change u.gradHolder z = v.gradHolder z
      rw [u.gradHolder_eq_zero_of_notMem z hz, v.gradHolder_eq_zero_of_notMem z hz]

instance : FunLike (ClosureC1Holder α U F) (closure U) F where
  coe u := u.valHolder
  coe_injective _ _ h := valHolder_injective (TauCeti.HolderSpace.ext (congrFun h))

/-- Pointwise extensionality for `ClosureC1Holder α U F`. -/
@[ext]
theorem ext {u v : ClosureC1Holder α U F} (h : ∀ z : closure U, u z = v z) : u = v :=
  DFunLike.ext u v h

@[simp]
theorem valHolder_apply (u : ClosureC1Holder α U F) (z : closure U) : u.valHolder z = u z := rfl

instance : Zero (ClosureC1Holder α U F) := ⟨⟨0⟩⟩
instance : Add (ClosureC1Holder α U F) := ⟨fun u v ↦ ⟨u.toSubmodule + v.toSubmodule⟩⟩
instance : Neg (ClosureC1Holder α U F) := ⟨fun u ↦ ⟨-u.toSubmodule⟩⟩
instance : Sub (ClosureC1Holder α U F) := ⟨fun u v ↦ ⟨u.toSubmodule - v.toSubmodule⟩⟩
instance : SMul ℝ (ClosureC1Holder α U F) := ⟨fun c u ↦ ⟨c • u.toSubmodule⟩⟩
instance : SMul ℕ (ClosureC1Holder α U F) := ⟨fun n u ↦ ⟨n • u.toSubmodule⟩⟩
instance : SMul ℤ (ClosureC1Holder α U F) := ⟨fun n u ↦ ⟨n • u.toSubmodule⟩⟩

@[simp] theorem valHolder_zero : (0 : ClosureC1Holder α U F).valHolder = 0 := by rfl
@[simp] theorem valHolder_add (u v : ClosureC1Holder α U F) :
    (u + v).valHolder = u.valHolder + v.valHolder := by rfl
@[simp] theorem valHolder_sub (u v : ClosureC1Holder α U F) :
    (u - v).valHolder = u.valHolder - v.valHolder := by rfl
@[simp] theorem valHolder_neg (u : ClosureC1Holder α U F) :
    (-u).valHolder = -u.valHolder := by rfl
@[simp] theorem valHolder_smul (c : ℝ) (u : ClosureC1Holder α U F) :
    (c • u).valHolder = c • u.valHolder := by rfl

@[simp] theorem gradHolder_zero : (0 : ClosureC1Holder α U F).gradHolder = 0 := by rfl
@[simp] theorem gradHolder_add (u v : ClosureC1Holder α U F) :
    (u + v).gradHolder = u.gradHolder + v.gradHolder := by rfl
@[simp] theorem gradHolder_sub (u v : ClosureC1Holder α U F) :
    (u - v).gradHolder = u.gradHolder - v.gradHolder := by rfl
@[simp] theorem gradHolder_neg (u : ClosureC1Holder α U F) :
    (-u).gradHolder = -u.gradHolder := by rfl
@[simp] theorem gradHolder_smul (c : ℝ) (u : ClosureC1Holder α U F) :
    (c • u).gradHolder = c • u.gradHolder := by rfl

@[simp] theorem zero_apply (z : closure U) : (0 : ClosureC1Holder α U F) z = 0 :=
  TauCeti.HolderSpace.zero_apply z
@[simp] theorem add_apply (u v : ClosureC1Holder α U F) (z : closure U) :
    (u + v) z = u z + v z := TauCeti.HolderSpace.add_apply u.valHolder v.valHolder z
@[simp] theorem sub_apply (u v : ClosureC1Holder α U F) (z : closure U) :
    (u - v) z = u z - v z := TauCeti.HolderSpace.sub_apply u.valHolder v.valHolder z
@[simp] theorem neg_apply (u : ClosureC1Holder α U F) (z : closure U) :
    (-u) z = -u z := TauCeti.HolderSpace.neg_apply u.valHolder z
@[simp] theorem smul_apply (c : ℝ) (u : ClosureC1Holder α U F) (z : closure U) :
    (c • u) z = c • u z := TauCeti.HolderSpace.smul_apply c u.valHolder z

private theorem toSubmodule_zero : (0 : ClosureC1Holder α U F).toSubmodule = 0 := rfl

instance : AddCommGroup (ClosureC1Holder α U F) := by
  exact Function.Injective.addCommGroup toSubmodule toSubmodule_injective
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℝ (ClosureC1Holder α U F) := by
  exact Function.Injective.module ℝ
    { toFun := toSubmodule, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    toSubmodule_injective (fun _ _ ↦ rfl)

instance instNorm : Norm (ClosureC1Holder α U F) := ⟨fun u ↦ ‖u.toSubmodule‖⟩

theorem norm_def (u : ClosureC1Holder α U F) :
    ‖u‖ = max ‖u.valHolder‖ ‖u.gradHolder‖ := by
  change ‖(u.toSubmodule : ClosureJet α U F)‖ = max ‖u.valHolder‖ ‖u.gradHolder‖
  rw [Prod.norm_def]
  rfl

instance instNormedAddCommGroup : NormedAddCommGroup (ClosureC1Holder α U F) :=
  NormedAddCommGroup.ofCore
    { norm_nonneg := fun u ↦ norm_nonneg u.toSubmodule
      norm_smul := fun (c : ℝ) u ↦ norm_smul c u.toSubmodule
      norm_triangle := fun u v ↦ norm_add_le u.toSubmodule v.toSubmodule
      norm_eq_zero_iff := fun u ↦ by
        change ‖u.toSubmodule‖ = 0 ↔ u = 0
        rw [norm_eq_zero]
        exact ⟨fun h ↦ toSubmodule_injective h, fun h ↦ by rw [h, toSubmodule_zero]⟩ }

instance instNormedSpace : NormedSpace ℝ (ClosureC1Holder α U F) where
  norm_smul_le c u := (norm_smul c u.toSubmodule).le

private theorem isometry_toSubmodule :
    Isometry (toSubmodule : ClosureC1Holder α U F → closureC1HolderSubmodule α U F) :=
  Isometry.of_dist_eq fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact (Submodule.norm_coe (u.toSubmodule - v.toSubmodule)).symm

instance instCompleteSpace [CompleteSpace F] : CompleteSpace (ClosureC1Holder α U F) := by
  have : CompleteSpace (closureC1HolderSubmodule α U F) :=
    (isClosed_closureC1HolderSubmodule α U F).completeSpace_coe
  exact (isometry_toSubmodule.isUniformInducing.completeSpace_congr
    fun s ↦ ⟨⟨s⟩, rfl⟩).2 inferInstance

theorem norm_valHolder_le (u : ClosureC1Holder α U F) : ‖u.valHolder‖ ≤ ‖u‖ := by
  rw [norm_def]; exact le_max_left _ _

theorem norm_gradHolder_le (u : ClosureC1Holder α U F) : ‖u.gradHolder‖ ≤ ‖u‖ := by
  rw [norm_def]; exact le_max_right _ _

theorem norm_apply_le (u : ClosureC1Holder α U F) (z : closure U) : ‖u z‖ ≤ ‖u‖ :=
  (u.valHolder.norm_apply_le z).trans u.norm_valHolder_le

/-- Extension of `u : ClosureC1Holder α U F` by `0` outside `closure U`. -/
def extZero (u : ClosureC1Holder α U F) (x : E) : F :=
  by classical exact if hx : x ∈ closure U then u ⟨x, hx⟩ else 0

@[simp]
theorem extZero_of_mem (u : ClosureC1Holder α U F) {x : E} (hx : x ∈ closure U) :
    u.extZero x = u ⟨x, hx⟩ := by
  classical exact dite_eq_iff'.mpr ⟨fun _ ↦ rfl, fun hnx ↦ (hnx hx).elim⟩

@[simp]
theorem extZero_of_notMem (u : ClosureC1Holder α U F) {x : E} (hx : x ∉ closure U) :
    u.extZero x = 0 := by
  classical exact dite_eq_iff'.mpr ⟨fun h ↦ (hx h).elim, fun _ ↦ rfl⟩

@[simp]
theorem extZero_zero : (0 : ClosureC1Holder α U F).extZero = fun _ ↦ 0 := by
  ext x; classical by_cases hx : x ∈ closure U <;> simp [extZero, hx]

@[simp]
theorem extZero_add (u v : ClosureC1Holder α U F) :
    (u + v).extZero = u.extZero + v.extZero := by
  ext x; classical by_cases hx : x ∈ closure U <;> simp [extZero, hx]

@[simp]
theorem extZero_smul (c : ℝ) (u : ClosureC1Holder α U F) :
    (c • u).extZero = c • u.extZero := by
  ext x; classical by_cases hx : x ∈ closure U <;> simp [extZero, hx]

/-- At every `x ∈ interior U`, `u.extZero` has Fréchet derivative `u.gradHolder x`. -/
theorem hasFDerivAt_extZero (u : ClosureC1Holder α U F) {x : E} (hx : x ∈ interior U) :
    HasFDerivAt u.extZero (u.gradHolder ⟨x, subset_closure (interior_subset hx)⟩) x :=
  u.hasFDerivAt_extClosureFun hx

/-- Any ambient extension of `u : ClosureC1Holder α U F` on an open set `U` has Fréchet
derivative `u.gradHolder x` at every `x ∈ U`. -/
theorem hasFDerivAt_interior (hU : IsOpen U) (u : ClosureC1Holder α U F) {x : E} (hx : x ∈ U)
    {g : E → F} (hg : ∀ y (hy : y ∈ U), g y = u ⟨y, subset_closure hy⟩) :
    HasFDerivAt g (u.gradHolder ⟨x, subset_closure hx⟩) x := by
  have hx' : x ∈ interior U := hU.interior_eq.symm ▸ hx
  have hev : g =ᶠ[𝓝 x] u.extZero := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [hg y hy, u.extZero_of_mem (subset_closure hy)]
  exact (u.hasFDerivAt_extZero hx').congr_of_eventuallyEq hev

/-- The continuous linear projection onto the value component
`TauCeti.HolderSpace α (closure U) F`. -/
def valHolderCLM : ClosureC1Holder α U F →L[ℝ] TauCeti.HolderSpace α (closure U) F :=
  LinearMap.mkContinuous
    { toFun := valHolder, map_add' := valHolder_add, map_smul' := valHolder_smul }
    1 (fun u ↦ by rw [one_mul]; exact u.norm_valHolder_le)

@[simp] theorem valHolderCLM_apply (u : ClosureC1Holder α U F) :
    valHolderCLM u = u.valHolder := by rfl

/-- The continuous linear projection onto the gradient component
`TauCeti.HolderSpace α (closure U) (E →L[ℝ] F)`. -/
def gradHolderCLM : ClosureC1Holder α U F →L[ℝ] TauCeti.HolderSpace α (closure U) (E →L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun := gradHolder, map_add' := gradHolder_add, map_smul' := gradHolder_smul }
    1 (fun u ↦ by rw [one_mul]; exact u.norm_gradHolder_le)

@[simp] theorem gradHolderCLM_apply (u : ClosureC1Holder α U F) :
    gradHolderCLM u = u.gradHolder := by rfl

/-- Pointwise evaluation at `z : closure U` as a continuous linear map of norm at most `1`. -/
def evalCLM (z : closure U) : ClosureC1Holder α U F →L[ℝ] F :=
  (TauCeti.HolderSpace.evalCLM (α := α) (Y := F) z).comp valHolderCLM

@[simp] theorem evalCLM_apply (z : closure U) (u : ClosureC1Holder α U F) :
    evalCLM z u = u z := by
  change TauCeti.HolderSpace.evalCLM (α := α) (Y := F) z (valHolderCLM u) = u z
  rw [TauCeti.HolderSpace.evalCLM_apply, valHolderCLM_apply, valHolder_apply]

/-- Constant-function embedding `F →L[ℝ] ClosureC1Holder α U F`. -/
def constCLM : F →L[ℝ] ClosureC1Holder α U F :=
  LinearMap.mkContinuous
    { toFun := fun c ↦
        ⟨⟨(TauCeti.HolderSpace.constL (α := α) (X := closure U) c, 0), by
          refine ⟨fun x hx ↦ ?_, fun _ _ ↦ rfl⟩
          have hev : extClosureFun U (fun z ↦ TauCeti.HolderSpace.constL (α := α)
              (X := closure U) c z) =ᶠ[𝓝 x] fun _ ↦ c := by
            filter_upwards [isOpen_interior.mem_nhds hx] with y hy
            rw [extClosureFun_of_mem _ (subset_closure (interior_subset hy)),
              TauCeti.HolderSpace.constL_apply, TauCeti.HolderSpace.const_apply]
          exact (hasFDerivAt_const c x).congr_of_eventuallyEq hev⟩⟩
      map_add' := fun c d ↦ by
        apply ext; intro z
        change TauCeti.HolderSpace.constL (α := α) (X := closure U) (c + d) z =
          TauCeti.HolderSpace.constL (α := α) (X := closure U) c z +
            TauCeti.HolderSpace.constL (α := α) (X := closure U) d z
        simp [TauCeti.HolderSpace.constL_apply]
      map_smul' := fun r c ↦ by
        apply ext; intro z
        change TauCeti.HolderSpace.constL (α := α) (X := closure U) (r • c) z =
          r • TauCeti.HolderSpace.constL (α := α) (X := closure U) c z
        simp [TauCeti.HolderSpace.constL_apply] }
    1 fun c ↦ by
      rw [one_mul, norm_def]
      change max ‖TauCeti.HolderSpace.constL (α := α) (X := closure U) c‖ ‖(0 :
          TauCeti.HolderSpace α (closure U) (E →L[ℝ] F))‖ ≤ ‖c‖
      rw [norm_zero]
      exact max_le (by simpa [TauCeti.HolderSpace.constL_apply] using
        TauCeti.HolderSpace.norm_const_le (α := α) (X := closure U) c) (norm_nonneg c)

@[simp] theorem constCLM_apply (c : F) (z : closure U) :
    (constCLM (α := α) (U := U) c : ClosureC1Holder α U F) z = c := by
  change TauCeti.HolderSpace.constL (α := α) (X := closure U) c z = c
  simp [TauCeti.HolderSpace.constL_apply]

@[simp] theorem gradHolder_constCLM (c : F) :
    (constCLM (α := α) (U := U) c : ClosureC1Holder α U F).gradHolder = 0 := by rfl

theorem norm_constCLM_le_one : ‖(constCLM : F →L[ℝ] ClosureC1Holder α U F)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Continuous linear restriction `C^{1,α}(\overline{U}; F) →L[ℝ] C^{1,α}(\overline{V}; F)`
for an open subset `V ⊆ U`, of operator norm at most `1`. -/
def restrictCLM {V U : Set E} (hV : IsOpen V) (hVU : V ⊆ U) :
    ClosureC1Holder α U F →L[ℝ] ClosureC1Holder α V F :=
  have hcl : closure V ⊆ closure U := closure_mono hVU
  let inc : closure V → closure U := Set.inclusion hcl
  have hinc : LipschitzWith 1 inc := LipschitzWith.inclusion hcl
  let restV : TauCeti.HolderSpace α (closure U) F →L[ℝ] TauCeti.HolderSpace α (closure V) F :=
    TauCeti.HolderSpace.compLipschitzL inc hinc
  let restG : TauCeti.HolderSpace α (closure U) (E →L[ℝ] F) →L[ℝ]
      TauCeti.HolderSpace α (closure V) (E →L[ℝ] F) :=
    TauCeti.HolderSpace.compLipschitzL inc hinc
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ⟨⟨(restV u.valHolder, restG u.gradHolder), by
          refine ⟨fun x hx ↦ ?_, fun z hz ↦ ?_⟩
          · have hxV : x ∈ V := interior_subset hx
            have hxU : x ∈ interior U := (interior_mono hVU) (hV.interior_eq.symm ▸ hxV)
            have hev : extClosureFun V (fun w ↦ restV u.valHolder w) =ᶠ[𝓝 x]
                extClosureFun U (fun w ↦ u.valHolder w) := by
              filter_upwards [hV.mem_nhds hxV] with y hy
              rw [extClosureFun_of_mem _ (subset_closure hy),
                extClosureFun_of_mem _ (subset_closure (hVU hy))]
              exact TauCeti.HolderSpace.compLipschitzL_apply hinc u.valHolder ⟨y, subset_closure hy⟩
            have hd := (u.hasFDerivAt_extClosureFun hxU).congr_of_eventuallyEq hev
            simpa only [restG, TauCeti.HolderSpace.compLipschitzL_apply, inc,
              Set.inclusion_mk] using hd
          · exact False.elim (hz (by simp [hV.interior_eq]))⟩⟩
      map_add' := fun u v ↦ by
        apply ext; intro z
        change restV (u + v).valHolder z = restV u.valHolder z + restV v.valHolder z
        simp [restV, TauCeti.HolderSpace.compLipschitzL_apply]
      map_smul' := fun c u ↦ by
        apply ext; intro z
        change restV (c • u).valHolder z = c • restV u.valHolder z
        simp [restV, TauCeti.HolderSpace.compLipschitzL_apply] }
    1 fun u ↦ by
      rw [one_mul, norm_def, norm_def]
      change max ‖restV u.valHolder‖ ‖restG u.gradHolder‖ ≤ max ‖u.valHolder‖ ‖u.gradHolder‖
      have hv : ‖restV u.valHolder‖ ≤ ‖u.valHolder‖ := by
        simpa [one_mul] using restV.le_of_opNorm_le
          (TauCeti.HolderSpace.norm_compLipschitzL_le_one hinc) u.valHolder
      have hg : ‖restG u.gradHolder‖ ≤ ‖u.gradHolder‖ := by
        simpa [one_mul] using restG.le_of_opNorm_le
          (TauCeti.HolderSpace.norm_compLipschitzL_le_one hinc) u.gradHolder
      exact max_le_max hv hg

@[simp] theorem restrictCLM_apply {V U : Set E} (hV : IsOpen V) (hVU : V ⊆ U)
    (u : ClosureC1Holder α U F) (z : closure V) :
    restrictCLM (α := α) (F := F) hV hVU u z = u ⟨z.1, closure_mono hVU z.2⟩ := by
  change TauCeti.HolderSpace.compLipschitzL _ (LipschitzWith.inclusion (closure_mono hVU))
    u.valHolder z = u ⟨z.1, closure_mono hVU z.2⟩
  rw [TauCeti.HolderSpace.compLipschitzL_apply]
  rfl

@[simp] theorem gradHolder_restrictCLM_apply {V U : Set E} (hV : IsOpen V) (hVU : V ⊆ U)
    (u : ClosureC1Holder α U F) (z : closure V) :
    (restrictCLM (α := α) (F := F) hV hVU u).gradHolder z =
      u.gradHolder ⟨z.1, closure_mono hVU z.2⟩ := by
  change TauCeti.HolderSpace.compLipschitzL _ (LipschitzWith.inclusion (closure_mono hVU))
    u.gradHolder z = u.gradHolder ⟨z.1, closure_mono hVU z.2⟩
  rw [TauCeti.HolderSpace.compLipschitzL_apply]

theorem norm_restrictCLM_le_one {V U : Set E} (hV : IsOpen V) (hVU : V ⊆ U) :
    ‖(restrictCLM hV hVU : ClosureC1Holder α U F →L[ℝ] ClosureC1Holder α V F)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul, norm_def, norm_def]
    have hinc : LipschitzWith 1 (Set.inclusion (closure_mono hVU)) :=
      LipschitzWith.inclusion (closure_mono hVU)
    have hveq : (restrictCLM (α := α) (F := F) hV hVU u).valHolder =
        TauCeti.HolderSpace.compLipschitzL _ hinc u.valHolder :=
      TauCeti.HolderSpace.ext fun z ↦ by
        rw [TauCeti.HolderSpace.compLipschitzL_apply, valHolder_apply, restrictCLM_apply]
        rfl
    have hgeq : (restrictCLM (α := α) (F := F) hV hVU u).gradHolder =
        TauCeti.HolderSpace.compLipschitzL _ hinc u.gradHolder :=
      TauCeti.HolderSpace.ext fun z ↦ by
        rw [TauCeti.HolderSpace.compLipschitzL_apply, gradHolder_restrictCLM_apply]
    have hv : ‖(restrictCLM (α := α) (F := F) hV hVU u).valHolder‖ ≤ ‖u.valHolder‖ := by
      rw [hveq]
      simpa [one_mul] using (TauCeti.HolderSpace.compLipschitzL _ hinc).le_of_opNorm_le
        (TauCeti.HolderSpace.norm_compLipschitzL_le_one hinc) u.valHolder
    have hg : ‖(restrictCLM (α := α) (F := F) hV hVU u).gradHolder‖ ≤ ‖u.gradHolder‖ := by
      rw [hgeq]
      simpa [one_mul] using (TauCeti.HolderSpace.compLipschitzL _ hinc).le_of_opNorm_le
        (TauCeti.HolderSpace.norm_compLipschitzL_le_one hinc) u.gradHolder
    exact max_le_max hv hg

end BasicAPI

section Bilinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {α : ℝ≥0} {U : Set E}

private def compRightBilin (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) :
    F₁ →L[ℝ] (E →L[ℝ] F₂) →L[ℝ] (E →L[ℝ] F₃) :=
  (ContinuousLinearMap.compL ℝ E F₂ F₃).comp B

private theorem norm_compRightBilin_le (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) :
    ‖compRightBilin (E := E) B‖ ≤ ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun y ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg B) (norm_nonneg y))
    fun T ↦ ?_
  calc
    ‖(B y).comp T‖ ≤ ‖B y‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖B‖ * ‖y‖) * ‖T‖ := mul_le_mul_of_nonneg_right (B.le_opNorm y) (norm_nonneg T)

private def compLeftBilin (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) :
    (E →L[ℝ] F₁) →L[ℝ] F₂ →L[ℝ] (E →L[ℝ] F₃) :=
  ((ContinuousLinearMap.compL ℝ E F₁ F₃).comp B.flip).flip

private theorem norm_compLeftBilin_le (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) :
    ‖compLeftBilin (E := E) B‖ ≤ ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun T ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg B) (norm_nonneg T))
    fun z ↦ ?_
  calc
    ‖(B.flip z).comp T‖ ≤ ‖B.flip z‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖B.flip‖ * ‖z‖) * ‖T‖ := mul_le_mul_of_nonneg_right (B.flip.le_opNorm z) (norm_nonneg T)
    _ ≤ (‖B‖ * ‖z‖) * ‖T‖ := by gcongr; exact (ContinuousLinearMap.opNorm_flip B).le
    _ = ‖B‖ * ‖T‖ * ‖z‖ := by ring

/-- Pointwise bilinear composition of two `ClosureC1Holder` functions as a continuous bilinear map
into `ClosureC1Holder α U F₃`. -/
def compBilinearCLM (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) :
    ClosureC1Holder α U F₁ →L[ℝ] ClosureC1Holder α U F₂ →L[ℝ] ClosureC1Holder α U F₃ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦
            let valH := B.compHolder₂ u.valHolder v.valHolder
            let gradH := (compRightBilin (E := E) B).compHolder₂ u.valHolder v.gradHolder +
              (compLeftBilin (E := E) B).compHolder₂ u.gradHolder v.valHolder
            ⟨⟨(valH, gradH), by
              refine ⟨fun x hx ↦ ?_, fun z hz ↦ ?_⟩
              · have hev : extClosureFun U (fun w ↦ valH w) =ᶠ[𝓝 x]
                    fun y ↦ B (u.extZero y) (v.extZero y) := by
                  filter_upwards [isOpen_interior.mem_nhds hx] with y hy
                  have hycl : y ∈ closure U := subset_closure (interior_subset hy)
                  rw [extClosureFun_of_mem _ hycl, u.extZero_of_mem hycl, v.extZero_of_mem hycl]
                  exact B.compHolder₂_apply u.valHolder v.valHolder ⟨y, hycl⟩
                have hd1 : HasFDerivAt (fun y ↦ B (u.extZero y))
                    (B.comp (u.gradHolder ⟨x, subset_closure (interior_subset hx)⟩)) x :=
                  (ContinuousLinearMap.hasFDerivAt B).comp x (u.hasFDerivAt_extZero hx)
                have hdB := HasFDerivAt.clm_apply hd1 (v.hasFDerivAt_extZero hx)
                refine (hdB.congr_of_eventuallyEq hev).congr_fderiv ?_
                have hxcl : x ∈ closure U := subset_closure (interior_subset hx)
                ext h
                simp only [gradH, TauCeti.HolderSpace.add_apply,
                  ContinuousLinearMap.compHolder₂_apply, compRightBilin, compLeftBilin,
                  ContinuousLinearMap.compL_apply, ContinuousLinearMap.coe_comp,
                  Function.comp_apply, ContinuousLinearMap.flip_apply,
                  _root_.add_apply, u.extZero_of_mem hxcl, v.extZero_of_mem hxcl]
                rfl
              · simp only [gradH, TauCeti.HolderSpace.add_apply,
                  ContinuousLinearMap.compHolder₂_apply, u.gradHolder_eq_zero_of_notMem z hz,
                  v.gradHolder_eq_zero_of_notMem z hz, map_zero, _root_.zero_apply,
                  add_zero]⟩⟩
          map_add' := fun v₁ v₂ ↦ by
            apply ext; intro z
            change B.compHolder₂ u.valHolder (v₁ + v₂).valHolder z =
              B.compHolder₂ u.valHolder v₁.valHolder z + B.compHolder₂ u.valHolder v₂.valHolder z
            rw [valHolder_add, map_add, TauCeti.HolderSpace.add_apply]
          map_smul' := fun c v ↦ by
            apply ext; intro z
            change B.compHolder₂ u.valHolder (c • v).valHolder z =
              c • B.compHolder₂ u.valHolder v.valHolder z
            rw [valHolder_smul, map_smul, TauCeti.HolderSpace.smul_apply] }
      map_add' := fun u₁ u₂ ↦ by
        ext v z
        change B.compHolder₂ (u₁ + u₂).valHolder v.valHolder z =
          B.compHolder₂ u₁.valHolder v.valHolder z + B.compHolder₂ u₂.valHolder v.valHolder z
        rw [valHolder_add, map_add, _root_.add_apply, TauCeti.HolderSpace.add_apply]
      map_smul' := fun c u ↦ by
        ext v z
        change B.compHolder₂ (c • u).valHolder v.valHolder z =
          c • B.compHolder₂ u.valHolder v.valHolder z
        rw [valHolder_smul, map_smul, _root_.smul_apply, TauCeti.HolderSpace.smul_apply] }
    (2 * ‖B‖) fun u v ↦ by
      rw [norm_def]
      have hval : ‖B.compHolder₂ u.valHolder v.valHolder‖ ≤ ‖B‖ * ‖u‖ * ‖v‖ := by
        calc
          ‖B.compHolder₂ u.valHolder v.valHolder‖
            ≤ ‖B‖ * ‖u.valHolder‖ * ‖v.valHolder‖ := B.norm_compHolder₂_apply_le _ _
          _ ≤ ‖B‖ * ‖u‖ * ‖v‖ := by
            gcongr
            · exact u.norm_valHolder_le
            · exact v.norm_valHolder_le
      have hr : ‖(compRightBilin (E := E) B).compHolder₂ u.valHolder v.gradHolder‖ ≤
          ‖B‖ * ‖u‖ * ‖v‖ := by
        calc
          ‖(compRightBilin (E := E) B).compHolder₂ u.valHolder v.gradHolder‖
            ≤ ‖compRightBilin (E := E) B‖ * ‖u.valHolder‖ * ‖v.gradHolder‖ :=
              (compRightBilin B).norm_compHolder₂_apply_le _ _
          _ ≤ ‖B‖ * ‖u‖ * ‖v‖ := by
            gcongr
            · exact norm_compRightBilin_le B
            · exact u.norm_valHolder_le
            · exact v.norm_gradHolder_le
      have hl : ‖(compLeftBilin (E := E) B).compHolder₂ u.gradHolder v.valHolder‖ ≤
          ‖B‖ * ‖u‖ * ‖v‖ := by
        calc
          ‖(compLeftBilin (E := E) B).compHolder₂ u.gradHolder v.valHolder‖
            ≤ ‖compLeftBilin (E := E) B‖ * ‖u.gradHolder‖ * ‖v.valHolder‖ :=
              (compLeftBilin B).norm_compHolder₂_apply_le _ _
          _ ≤ ‖B‖ * ‖u‖ * ‖v‖ := by
            gcongr
            · exact norm_compLeftBilin_le B
            · exact u.norm_gradHolder_le
            · exact v.norm_valHolder_le
      change max ‖B.compHolder₂ u.valHolder v.valHolder‖
          ‖(compRightBilin (E := E) B).compHolder₂ u.valHolder v.gradHolder +
            (compLeftBilin (E := E) B).compHolder₂ u.gradHolder v.valHolder‖ ≤
        2 * ‖B‖ * ‖u‖ * ‖v‖
      exact max_le (hval.trans (by
          have hnn : 0 ≤ ‖B‖ * ‖u‖ * ‖v‖ := by positivity
          linarith))
        ((norm_add_le _ _).trans (by linarith))

@[simp]
theorem compBilinearCLM_apply (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (u : ClosureC1Holder α U F₁) (v : ClosureC1Holder α U F₂) (z : closure U) :
    compBilinearCLM B u v z = B (u z) (v z) :=
  B.compHolder₂_apply u.valHolder v.valHolder z

/-- Pointwise real multiplication `ClosureC1Holder α U ℝ →L[ℝ] ClosureC1Holder α U ℝ →L[ℝ]
ClosureC1Holder α U ℝ`. -/
def mulCLM : ClosureC1Holder α U ℝ →L[ℝ] ClosureC1Holder α U ℝ →L[ℝ] ClosureC1Holder α U ℝ :=
  compBilinearCLM (ContinuousLinearMap.mul ℝ ℝ)

@[simp]
theorem mulCLM_apply (u v : ClosureC1Holder α U ℝ) (z : closure U) :
    mulCLM u v z = u z * v z :=
  compBilinearCLM_apply (ContinuousLinearMap.mul ℝ ℝ) u v z

/-- Pointwise scalar multiplication `ClosureC1Holder α U ℝ →L[ℝ] ClosureC1Holder α U F →L[ℝ]
ClosureC1Holder α U F`. -/
def smulCLM : ClosureC1Holder α U ℝ →L[ℝ] ClosureC1Holder α U F →L[ℝ] ClosureC1Holder α U F :=
  compBilinearCLM (ContinuousLinearMap.lsmul ℝ ℝ)

@[simp]
theorem smulCLM_apply (a : ClosureC1Holder α U ℝ) (v : ClosureC1Holder α U F) (z : closure U) :
    smulCLM a v z = a z • v z :=
  compBilinearCLM_apply (ContinuousLinearMap.lsmul ℝ ℝ) a v z

end Bilinear

section Witness

/-- Non-degenerate witness: for any `α ≤ 1`, a continuous linear map `L : E →L[ℝ] F` induces an
element of `ClosureC1Holder α (ball (0 : E) 1) F` with exact value and constant derivative `L`. -/
theorem exists_nontrivial_closureC1Holder_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) (L : E →L[ℝ] F) :
    ∃ u : ClosureC1Holder α (ball (0 : E) 1) F,
      (∀ z : closure (ball (0 : E) 1), u z = L z.1) ∧
      (∀ z : closure (ball (0 : E) 1), u.gradHolder z = L) := by
  let U : Set E := ball 0 1
  have hL_lip : LipschitzWith ‖L‖₊ L := L.lipschitzWith
  have hval_mem : MemHolder α fun z : closure U ↦ L z.1 := by
    refine (holderOnWith_univ.mp (LipschitzOnWith.holderOnWith_of_norm_le
      (M := ‖L‖₊)
      ((hL_lip.comp (LipschitzWith.subtype_val (closure U))).lipschitzOnWith (s := Set.univ))
      (fun z _ ↦ ?_) (by exact_mod_cast hα))).memHolder
    change ‖L z.1‖ ≤ (‖L‖₊ : ℝ)
    have hnorm : ‖z.1‖ ≤ 1 := by
      simpa [mem_closedBall, dist_zero_right] using closure_ball_subset_closedBall z.2
    exact (L.le_opNorm z.1).trans (by simpa using mul_le_mul_of_nonneg_left hnorm (norm_nonneg L))
  let bcfV : BoundedContinuousFunction (closure U) F :=
    BoundedContinuousFunction.mkOfBound ⟨fun z : closure U ↦ L z.1,
      L.continuous.comp continuous_subtype_val⟩ (2 * ‖L‖) fun x y ↦ by
      rw [dist_eq_norm]
      have hx : ‖x.1‖ ≤ 1 := by
        simpa [mem_closedBall, dist_zero_right] using closure_ball_subset_closedBall x.2
      have hy : ‖y.1‖ ≤ 1 := by
        simpa [mem_closedBall, dist_zero_right] using closure_ball_subset_closedBall y.2
      have hLx : ‖L x.1‖ ≤ ‖L‖ :=
        (L.le_opNorm x.1).trans (by simpa using mul_le_mul_of_nonneg_left hx (norm_nonneg L))
      have hLy : ‖L y.1‖ ≤ ‖L‖ :=
        (L.le_opNorm y.1).trans (by simpa using mul_le_mul_of_nonneg_left hy (norm_nonneg L))
      exact (norm_sub_le (L x.1) (L y.1)).trans (by linarith)
  let valH : TauCeti.HolderSpace α (closure U) F :=
    TauCeti.HolderSpace.ofBoundedContinuousFunction bcfV hval_mem
  let gradH : TauCeti.HolderSpace α (closure U) (E →L[ℝ] F) :=
    TauCeti.HolderSpace.constL (α := α) (X := closure U) L
  have hmem : (valH, gradH) ∈ closureC1HolderSubmodule α U F := by
    refine ⟨fun x hx ↦ ?_, fun z hz ↦ (hz (by simp [U, isOpen_ball.interior_eq])).elim⟩
    have hev : extClosureFun U (fun z ↦ valH z) =ᶠ[𝓝 x] L := by
      filter_upwards [isOpen_interior.mem_nhds hx] with y hy
      rw [extClosureFun_of_mem _ (subset_closure (interior_subset hy))]
      exact TauCeti.HolderSpace.ofBoundedContinuousFunction_apply bcfV hval_mem _
    have hgx : gradH ⟨x, subset_closure (interior_subset hx)⟩ = L := by
      simp [gradH, TauCeti.HolderSpace.constL_apply]
    rw [hgx]
    exact L.hasFDerivAt.congr_of_eventuallyEq hev
  refine ⟨⟨⟨(valH, gradH), hmem⟩⟩, fun z ↦ ?_, fun z ↦ ?_⟩
  · exact TauCeti.HolderSpace.ofBoundedContinuousFunction_apply bcfV hval_mem z
  · change gradH z = L
    simp [gradH, TauCeti.HolderSpace.constL_apply]

end Witness

end ClosureC1Holder

end HolderPotential

end
