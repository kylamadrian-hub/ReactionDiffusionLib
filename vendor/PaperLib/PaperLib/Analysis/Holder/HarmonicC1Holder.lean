module

public import PaperLib.Analysis.Holder.ClosureC1Holder
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.InnerProductSpace.Harmonic.Convergence

/-!
# Harmonic Subspaces `C^{1,α}_{\mathrm{harm}}(\overline{U})`

This module defines the closed Banach subspace `HolderPotential.HarmonicClosureC1Holder α U` of
functions in `ClosureC1Holder α U ℝ` that are harmonic on `interior U`, together with continuous
linear inclusion, constant embedding, restriction to open subsets, Laplacian vanishing on
`interior U`, and a nontrivial linear harmonic witness on the unit ball.

## Main declarations

* `HolderPotential.harmonicClosureSubmodule`,
  `HolderPotential.isClosed_harmonicClosureSubmodule`: closed `ℝ`-submodule of harmonic
  `C^{1,α}(\overline{U})` functions.
* `HolderPotential.HarmonicClosureC1Holder`: Banach subspace `C^{1,α}_{\mathrm{harm}}(\overline{U})`
  with `toClosureC1Holder`, `toClosureC1HolderCLM`, `gradHolder`, `harmonicOnNhd`,
  `laplacian_eq_zero`, `constCLM`, and `restrictCLM`.
* `HolderPotential.HarmonicClosureC1Holder.exists_nontrivial_harmonicClosureC1Holder_ball`:
  non-degenerate linear harmonic function in `HarmonicClosureC1Holder α (ball 0 1)`.

## Source correspondence

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer-Verlag, Berlin, 1983, Chapters 2 and 4.
-/

public section

noncomputable section

namespace HolderPotential

open Filter InnerProductSpace Metric Set Topology
open scoped NNReal

section HarmonicClosureDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open Laplacian in
/-- The closed `ℝ`-submodule of `ClosureC1Holder α U ℝ` consisting of functions harmonic on
`interior U`. -/
def harmonicClosureSubmodule (α : ℝ≥0) (U : Set E) :
    Submodule ℝ (ClosureC1Holder α U ℝ) where
  carrier := {u | HarmonicOnNhd u.extZero (interior U)}
  zero_mem' := by
    rw [Set.mem_ofPred_eq]
    change HarmonicOnNhd (0 : ClosureC1Holder α U ℝ).extZero (interior U)
    rw [ClosureC1Holder.extZero_zero]
    exact harmonicOnNhd_const 0
  add_mem' := by
    intro u v hu hv
    rw [Set.mem_ofPred_eq]
    change HarmonicOnNhd (u + v).extZero (interior U)
    rw [ClosureC1Holder.extZero_add]
    exact hu.add hv
  smul_mem' := by
    intro c u hu
    rw [Set.mem_ofPred_eq]
    change HarmonicOnNhd (c • u).extZero (interior U)
    rw [ClosureC1Holder.extZero_smul]
    exact hu.const_smul

/-- `harmonicClosureSubmodule α U` is closed in `ClosureC1Holder α U ℝ`. -/
theorem isClosed_harmonicClosureSubmodule (α : ℝ≥0) (U : Set E) :
    IsClosed (harmonicClosureSubmodule α U : Set (ClosureC1Holder α U ℝ)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u L hu hlim
  have hF : ∀ᶠ m in atTop, HarmonicOnNhd (u m).extZero (interior U) :=
    Eventually.of_forall hu
  have hlim_unif : TendstoUniformlyOn (fun m ↦ (u m).extZero) L.extZero atTop (interior U) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
    refine eventually_atTop.mpr ⟨N, fun m hm x hx ↦ ?_⟩
    have hxcl : x ∈ closure U := subset_closure (interior_subset hx)
    rw [(u m).extZero_of_mem hxcl, L.extZero_of_mem hxcl, dist_comm, dist_eq_norm,
      ← ClosureC1Holder.sub_apply]
    exact ((u m - L).norm_apply_le ⟨x, hxcl⟩).trans_lt (by simpa [dist_eq_norm] using hN m hm)
  exact TauCeti.harmonicOnNhd_of_tendstoLocallyUniformlyOn isOpen_interior hF
    hlim_unif.tendstoLocallyUniformlyOn

end HarmonicClosureDefs

/-- The Banach subspace `C^{1,α}_{\mathrm{harm}}(\overline{U})` of `C^{1,α}(\overline{U})`
functions harmonic on `interior U`. -/
structure HarmonicClosureC1Holder {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (α : ℝ≥0) (U : Set E) where
  /-- The underlying element of `harmonicClosureSubmodule α U`. -/
  toSubmodule : harmonicClosureSubmodule α U

namespace HarmonicClosureC1Holder

section API

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {α : ℝ≥0} {U : Set E}

/-- `toSubmodule` is injective. -/
theorem toSubmodule_injective :
    Function.Injective (toSubmodule : HarmonicClosureC1Holder α U → harmonicClosureSubmodule α U) :=
  fun ⟨_⟩ ⟨_⟩ h ↦ congrArg mk h

/-- The underlying element in `ClosureC1Holder α U ℝ`. -/
def toClosureC1Holder (u : HarmonicClosureC1Holder α U) : ClosureC1Holder α U ℝ :=
  u.toSubmodule.1

/-- `toClosureC1Holder` is injective. -/
theorem toClosureC1Holder_injective :
    Function.Injective (toClosureC1Holder : HarmonicClosureC1Holder α U → ClosureC1Holder α U ℝ) :=
  fun _ _ h ↦ toSubmodule_injective (Subtype.ext h)

instance : FunLike (HarmonicClosureC1Holder α U) (closure U) ℝ where
  coe u := u.toClosureC1Holder
  coe_injective _ _ h := toClosureC1Holder_injective (ClosureC1Holder.ext (congrFun h))

/-- Pointwise extensionality for `HarmonicClosureC1Holder α U`. -/
@[ext]
theorem ext {u v : HarmonicClosureC1Holder α U} (h : ∀ z : closure U, u z = v z) : u = v :=
  DFunLike.ext u v h

@[simp] theorem toClosureC1Holder_apply (u : HarmonicClosureC1Holder α U) (z : closure U) :
    u.toClosureC1Holder z = u z := rfl

instance : Zero (HarmonicClosureC1Holder α U) := ⟨⟨0⟩⟩
instance : Add (HarmonicClosureC1Holder α U) := ⟨fun u v ↦ ⟨u.toSubmodule + v.toSubmodule⟩⟩
instance : Neg (HarmonicClosureC1Holder α U) := ⟨fun u ↦ ⟨-u.toSubmodule⟩⟩
instance : Sub (HarmonicClosureC1Holder α U) := ⟨fun u v ↦ ⟨u.toSubmodule - v.toSubmodule⟩⟩
instance : SMul ℝ (HarmonicClosureC1Holder α U) := ⟨fun c u ↦ ⟨c • u.toSubmodule⟩⟩
instance : SMul ℕ (HarmonicClosureC1Holder α U) := ⟨fun n u ↦ ⟨n • u.toSubmodule⟩⟩
instance : SMul ℤ (HarmonicClosureC1Holder α U) := ⟨fun n u ↦ ⟨n • u.toSubmodule⟩⟩

@[simp] theorem toClosureC1Holder_zero :
    (0 : HarmonicClosureC1Holder α U).toClosureC1Holder = 0 := by rfl
@[simp] theorem toClosureC1Holder_add (u v : HarmonicClosureC1Holder α U) :
    (u + v).toClosureC1Holder = u.toClosureC1Holder + v.toClosureC1Holder := by rfl
@[simp] theorem toClosureC1Holder_sub (u v : HarmonicClosureC1Holder α U) :
    (u - v).toClosureC1Holder = u.toClosureC1Holder - v.toClosureC1Holder := by rfl
@[simp] theorem toClosureC1Holder_neg (u : HarmonicClosureC1Holder α U) :
    (-u).toClosureC1Holder = -u.toClosureC1Holder := by rfl
@[simp] theorem toClosureC1Holder_smul (c : ℝ) (u : HarmonicClosureC1Holder α U) :
    (c • u).toClosureC1Holder = c • u.toClosureC1Holder := by rfl

@[simp] theorem zero_apply (z : closure U) : (0 : HarmonicClosureC1Holder α U) z = 0 :=
  ClosureC1Holder.zero_apply z
@[simp] theorem add_apply (u v : HarmonicClosureC1Holder α U) (z : closure U) :
    (u + v) z = u z + v z := ClosureC1Holder.add_apply u.toClosureC1Holder v.toClosureC1Holder z
@[simp] theorem sub_apply (u v : HarmonicClosureC1Holder α U) (z : closure U) :
    (u - v) z = u z - v z := ClosureC1Holder.sub_apply u.toClosureC1Holder v.toClosureC1Holder z
@[simp] theorem neg_apply (u : HarmonicClosureC1Holder α U) (z : closure U) :
    (-u) z = -u z := ClosureC1Holder.neg_apply u.toClosureC1Holder z
@[simp] theorem smul_apply (c : ℝ) (u : HarmonicClosureC1Holder α U) (z : closure U) :
    (c • u) z = c • u z := ClosureC1Holder.smul_apply c u.toClosureC1Holder z

instance : AddCommGroup (HarmonicClosureC1Holder α U) := by
  exact Function.Injective.addCommGroup toSubmodule toSubmodule_injective
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℝ (HarmonicClosureC1Holder α U) := by
  exact Function.Injective.module ℝ
    { toFun := toSubmodule, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    toSubmodule_injective (fun _ _ ↦ rfl)

instance instNorm : Norm (HarmonicClosureC1Holder α U) := ⟨fun u ↦ ‖u.toClosureC1Holder‖⟩

theorem norm_def (u : HarmonicClosureC1Holder α U) : ‖u‖ = ‖u.toClosureC1Holder‖ := rfl

instance instNormedAddCommGroup : NormedAddCommGroup (HarmonicClosureC1Holder α U) :=
  NormedAddCommGroup.ofCore
    { norm_nonneg := fun u ↦ norm_nonneg u.toClosureC1Holder
      norm_smul := fun (c : ℝ) u ↦ by
        change ‖(c • u).toClosureC1Holder‖ = ‖c‖ * ‖u.toClosureC1Holder‖
        rw [toClosureC1Holder_smul, norm_smul]
      norm_triangle := fun u v ↦ by
        change ‖(u + v).toClosureC1Holder‖ ≤ ‖u.toClosureC1Holder‖ + ‖v.toClosureC1Holder‖
        rw [toClosureC1Holder_add]
        exact norm_add_le _ _
      norm_eq_zero_iff := fun u ↦ by
        change ‖u.toClosureC1Holder‖ = 0 ↔ u = 0
        rw [norm_eq_zero]
        exact ⟨fun h ↦ toClosureC1Holder_injective h, fun h ↦ by rw [h, toClosureC1Holder_zero]⟩ }

instance instNormedSpace : NormedSpace ℝ (HarmonicClosureC1Holder α U) where
  norm_smul_le c u := by
    change ‖(c • u).toClosureC1Holder‖ ≤ ‖c‖ * ‖u.toClosureC1Holder‖
    rw [toClosureC1Holder_smul]
    exact norm_smul_le c u.toClosureC1Holder

private theorem isometry_toSubmodule :
    Isometry (toSubmodule : HarmonicClosureC1Holder α U → harmonicClosureSubmodule α U) :=
  Isometry.of_dist_eq fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    change ‖(u - v).toClosureC1Holder‖ = ‖u.toSubmodule - v.toSubmodule‖
    rw [toClosureC1Holder_sub]
    rfl

instance instCompleteSpace : CompleteSpace (HarmonicClosureC1Holder α U) := by
  have : CompleteSpace (harmonicClosureSubmodule α U) :=
    (isClosed_harmonicClosureSubmodule α U).completeSpace_coe
  exact (isometry_toSubmodule.isUniformInducing.completeSpace_congr
    fun s ↦ ⟨⟨s⟩, rfl⟩).2 inferInstance

/-- Continuous linear inclusion `HarmonicClosureC1Holder α U →L[ℝ] ClosureC1Holder α U ℝ`. -/
def toClosureC1HolderCLM : HarmonicClosureC1Holder α U →L[ℝ] ClosureC1Holder α U ℝ :=
  LinearMap.mkContinuous
    { toFun := toClosureC1Holder
      map_add' := toClosureC1Holder_add
      map_smul' := toClosureC1Holder_smul }
    1 (fun u ↦ by rw [one_mul]; rfl)

@[simp] theorem toClosureC1HolderCLM_apply (u : HarmonicClosureC1Holder α U) :
    toClosureC1HolderCLM u = u.toClosureC1Holder := by rfl

/-- The underlying `α`-Hölder Fréchet derivative field of `u : HarmonicClosureC1Holder α U`. -/
def gradHolder (u : HarmonicClosureC1Holder α U) :
    TauCeti.HolderSpace α (closure U) (E →L[ℝ] ℝ) :=
  u.toClosureC1Holder.gradHolder

@[simp] theorem gradHolder_eq (u : HarmonicClosureC1Holder α U) :
    u.gradHolder = u.toClosureC1Holder.gradHolder := by rfl

/-- The zero-extension of `u : HarmonicClosureC1Holder α U` is harmonic on `interior U`. -/
theorem harmonicOnNhd_extZero (u : HarmonicClosureC1Holder α U) :
    HarmonicOnNhd u.toClosureC1Holder.extZero (interior U) :=
  u.toSubmodule.2

/-- Construct `HarmonicClosureC1Holder α U` from `u : ClosureC1Holder α U ℝ` whose zero-extension
is harmonic on `interior U`. -/
def mkOfHarmonic (u : ClosureC1Holder α U ℝ)
    (hu : HarmonicOnNhd u.extZero (interior U)) : HarmonicClosureC1Holder α U :=
  ⟨⟨u, hu⟩⟩

@[simp]
theorem toClosureC1Holder_mkOfHarmonic (u : ClosureC1Holder α U ℝ)
    (hu : HarmonicOnNhd u.extZero (interior U)) :
    (mkOfHarmonic u hu).toClosureC1Holder = u := by rfl

@[simp]
theorem mkOfHarmonic_apply (u : ClosureC1Holder α U ℝ)
    (hu : HarmonicOnNhd u.extZero (interior U)) (z : closure U) :
    mkOfHarmonic u hu z = u z := by rfl

theorem gradHolder_mkOfHarmonic (u : ClosureC1Holder α U ℝ)
    (hu : HarmonicOnNhd u.extZero (interior U)) :
    (mkOfHarmonic u hu).gradHolder = u.gradHolder := by rfl

/-- Any ambient function agreeing with `u : HarmonicClosureC1Holder α U` on `interior U` is
harmonic on `interior U`. -/
theorem harmonicOnNhd (u : HarmonicClosureC1Holder α U) {g : E → ℝ}
    (hg : ∀ x (hx : x ∈ interior U), g x = u ⟨x, subset_closure (interior_subset hx)⟩) :
    HarmonicOnNhd g (interior U) := by
  intro x hx
  have hev : g =ᶠ[𝓝 x] u.toClosureC1Holder.extZero := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    rw [hg y hy, u.toClosureC1Holder.extZero_of_mem (subset_closure (interior_subset hy)),
      toClosureC1Holder_apply]
  exact (harmonicAt_congr_nhds hev).mpr (u.harmonicOnNhd_extZero x hx)

open Laplacian in
/-- Any ambient function agreeing with `u : HarmonicClosureC1Holder α U` on `interior U` has
vanishing Laplacian at every point of `interior U`. -/
theorem laplacian_eq_zero (u : HarmonicClosureC1Holder α U) {g : E → ℝ}
    (hg : ∀ x (hx : x ∈ interior U), g x = u ⟨x, subset_closure (interior_subset hx)⟩)
    {x : E} (hx : x ∈ interior U) : Δ g x = 0 :=
  ((u.harmonicOnNhd hg x hx).2).eq_of_nhds

/-- Constant-function embedding `ℝ →L[ℝ] HarmonicClosureC1Holder α U`. -/
def constCLM : ℝ →L[ℝ] HarmonicClosureC1Holder α U :=
  LinearMap.mkContinuous
    { toFun := fun c ↦
        ⟨⟨ClosureC1Holder.constCLM c, by
          intro x hx
          have hx' : (ClosureC1Holder.constCLM (α := α) (U := U) c).extZero =ᶠ[𝓝 x]
              fun _ ↦ c := by
            filter_upwards [isOpen_interior.mem_nhds hx] with y hy
            rw [ClosureC1Holder.extZero_of_mem _ (subset_closure (interior_subset hy)),
              ClosureC1Holder.constCLM_apply]
          exact (harmonicAt_congr_nhds hx').mpr (harmonicAt_const c)⟩⟩
      map_add' := fun c d ↦ by
        apply toClosureC1Holder_injective
        change ClosureC1Holder.constCLM (c + d) =
          ClosureC1Holder.constCLM c + ClosureC1Holder.constCLM d
        exact map_add _ c d
      map_smul' := fun r c ↦ by
        apply toClosureC1Holder_injective
        change ClosureC1Holder.constCLM (r • c) = r • ClosureC1Holder.constCLM c
        exact map_smul _ r c }
    1 fun c ↦ by
      rw [one_mul]
      change ‖ClosureC1Holder.constCLM (α := α) (U := U) c‖ ≤ ‖c‖
      have hle := ClosureC1Holder.constCLM (α := α) (U := U) (F := ℝ) |>.le_of_opNorm_le
        ClosureC1Holder.norm_constCLM_le_one c
      simpa using hle

@[simp] theorem constCLM_apply (c : ℝ) (z : closure U) :
    (constCLM (α := α) (U := U) c : HarmonicClosureC1Holder α U) z = c := by
  change ClosureC1Holder.constCLM c z = c
  exact ClosureC1Holder.constCLM_apply c z

/-- Continuous linear restriction `HarmonicClosureC1Holder α U →L[ℝ] HarmonicClosureC1Holder α V`
for an open subset `V ⊆ U`. -/
def restrictCLM {V U : Set E} (hV : IsOpen V) (hVU : V ⊆ U) :
    HarmonicClosureC1Holder α U →L[ℝ] HarmonicClosureC1Holder α V :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ⟨⟨ClosureC1Holder.restrictCLM hV hVU u.toClosureC1Holder, by
          intro x hx
          have hxV : x ∈ V := interior_subset hx
          have hxU : x ∈ interior U := (interior_mono hVU) (hV.interior_eq.symm ▸ hxV)
          have hev :
              (ClosureC1Holder.restrictCLM hV hVU u.toClosureC1Holder).extZero =ᶠ[𝓝 x]
                u.toClosureC1Holder.extZero := by
            filter_upwards [hV.mem_nhds hxV] with y hy
            rw [ClosureC1Holder.extZero_of_mem _ (subset_closure hy),
              ClosureC1Holder.extZero_of_mem _ (subset_closure (hVU hy))]
            exact ClosureC1Holder.restrictCLM_apply hV hVU u.toClosureC1Holder
              ⟨y, subset_closure hy⟩
          exact (harmonicAt_congr_nhds hev).mpr (u.toSubmodule.2 x hxU)⟩⟩
      map_add' := fun u v ↦ by
        apply toClosureC1Holder_injective
        change ClosureC1Holder.restrictCLM hV hVU (u.toClosureC1Holder + v.toClosureC1Holder) =
          ClosureC1Holder.restrictCLM hV hVU u.toClosureC1Holder +
            ClosureC1Holder.restrictCLM hV hVU v.toClosureC1Holder
        exact map_add _ _ _
      map_smul' := fun c u ↦ by
        apply toClosureC1Holder_injective
        change ClosureC1Holder.restrictCLM hV hVU (c • u.toClosureC1Holder) =
          c • ClosureC1Holder.restrictCLM hV hVU u.toClosureC1Holder
        exact map_smul _ c _ }
    1 fun u ↦ by
      rw [one_mul]
      change ‖ClosureC1Holder.restrictCLM hV hVU u.toClosureC1Holder‖ ≤ ‖u.toClosureC1Holder‖
      have hle := ClosureC1Holder.restrictCLM (α := α) (F := ℝ) hV hVU |>.le_of_opNorm_le
        (ClosureC1Holder.norm_restrictCLM_le_one hV hVU) u.toClosureC1Holder
      simpa using hle

@[simp] theorem restrictCLM_apply {V U : Set E} (hV : IsOpen V) (hVU : V ⊆ U)
    (u : HarmonicClosureC1Holder α U) (z : closure V) :
    restrictCLM (α := α) hV hVU u z = u ⟨z.1, closure_mono hVU z.2⟩ := by
  change ClosureC1Holder.restrictCLM hV hVU u.toClosureC1Holder z =
    u.toClosureC1Holder ⟨z.1, closure_mono hVU z.2⟩
  exact ClosureC1Holder.restrictCLM_apply hV hVU u.toClosureC1Holder z

open Laplacian in
/-- Non-degenerate witness: for any `α ≤ 1` and continuous linear functional `L : E →L[ℝ] ℝ`,
there exists `u ∈ HarmonicClosureC1Holder α (ball 0 1)` agreeing with `L` on `closure (ball 0 1)`.
-/
theorem exists_nontrivial_harmonicClosureC1Holder_ball {α : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    (L : E →L[ℝ] ℝ) :
    ∃ u : HarmonicClosureC1Holder α (ball (0 : E) 1),
      ∀ z : closure (ball (0 : E) 1), u z = L z.1 := by
  obtain ⟨u₀, hval, _⟩ :=
    ClosureC1Holder.exists_nontrivial_closureC1Holder_ball (E := E) (α := α) hα L
  have hL_harm : HarmonicOnNhd L (univ : Set E) := fun x _ ↦ by
    refine ⟨L.contDiff.contDiffAt, Filter.Eventually.of_forall fun y ↦ ?_⟩
    have hd : fderiv ℝ (fderiv ℝ (L : E → ℝ)) y = 0 := by
      rw [show fderiv ℝ (L : E → ℝ) = fun _ ↦ L from funext fun _ ↦ L.fderiv]
      exact fderiv_const_apply L
    rw [Pi.zero_apply, laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    simp [iteratedFDeriv_two_apply, hd]
  refine ⟨⟨⟨u₀, fun x hx ↦ ?_⟩⟩, hval⟩
  have hev : u₀.extZero =ᶠ[𝓝 x] L := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    have hycl : y ∈ closure (ball (0 : E) 1) := subset_closure (interior_subset hy)
    rw [u₀.extZero_of_mem hycl, hval ⟨y, hycl⟩]
  exact (harmonicAt_congr_nhds hev).mpr (hL_harm x (mem_univ x))

end API

end HarmonicClosureC1Holder

end HolderPotential

end
