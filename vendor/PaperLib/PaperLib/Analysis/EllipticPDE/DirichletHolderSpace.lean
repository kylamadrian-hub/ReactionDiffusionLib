module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
public import TauCeti.Analysis.Holder.Normed

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Dirichlet `C_0^{2,α}` Banach Space and Method of Continuity

This module defines the unified Banach space `TauCeti.PDE.DirichletC2AlphaSpace α hU` of bounded
`C^{2,α}` functions on an arbitrary open set `U ⊆ E` that extend continuously to `closure U` and
vanish on `frontier U`, together with its completeness, calculus accessors, constructor from
classical `ContDiffOn ℝ 2` data, Hölder-space helpers, and the abstract Banach-space method of
continuity.

## Main declarations

* `TauCeti.PDE.extendZero`: zero extension of a subtype function `S → F` to the ambient space `E`.
* `TauCeti.PDE.holderSpaceOfHolderOnWith`: promotes a bounded `α`-Hölder function on a set `S`
  to `TauCeti.HolderSpace α S F` with norm bound `M + K`.
* `TauCeti.PDE.DirichletC2AlphaSpace`: closed Banach subspace of
  `(closure U →ᵇ ℝ) × (U →ᵇ (E →L[ℝ] ℝ)) × HolderSpace α U (E →L[ℝ] E →L[ℝ] ℝ)` encoding
  homogeneous Dirichlet boundary values and Fréchet derivative compatibilities on an open set `U`.
* `TauCeti.PDE.DirichletC2AlphaSpace.mkOfContDiffOn`: constructs an element from classical
  `ContinuousOn` / `ContDiffOn ℝ 2` data with explicit norm bound.
* `TauCeti.PDE.method_of_continuity`: Banach-space method of continuity for a homotopy
  `(1 - t) • L₀ + t • L₁` satisfying a uniform a priori estimate `‖x‖ ≤ C * ‖L_t x‖`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Metric Set Topology
open scoped NNReal BoundedContinuousFunction

/-! ### Zero extension and Hölder-space promotion -/

section Helpers

/-- Extend a function defined on a subset `S ⊆ E` by zero outside `S`. -/
def extendZero {E F : Type*} [Zero F] (S : Set E) (f : S → F) : E → F :=
  fun x ↦ @dite _ (x ∈ S) (Classical.propDecidable _) (fun hx ↦ f ⟨x, hx⟩) (fun _ ↦ 0)

@[simp]
theorem extendZero_of_mem {E F : Type*} [Zero F] {S : Set E} (f : S → F) {x : E} (hx : x ∈ S) :
    extendZero S f x = f ⟨x, hx⟩ := by
  dsimp only [extendZero]
  split_ifs
  rfl

@[simp]
theorem extendZero_of_notMem {E F : Type*} [Zero F] {S : Set E} (f : S → F) {x : E}
    (hx : x ∉ S) : extendZero S f x = 0 := by
  dsimp only [extendZero]
  split_ifs
  rfl

theorem extendZero_zero {E F : Type*} [Zero F] (S : Set E) :
    extendZero S (0 : S → F) = 0 := by
  funext x
  by_cases hx : x ∈ S
  · simp [hx]
  · simp [hx]

theorem extendZero_add {E F : Type*} [AddZeroClass F] (S : Set E) (f g : S → F) :
    extendZero S (f + g) = extendZero S f + extendZero S g := by
  funext x
  by_cases hx : x ∈ S
  · simp [hx]
  · simp [hx]

theorem extendZero_smul {E F : Type*} [AddCommMonoid F] [Module ℝ F] (S : Set E)
    (c : ℝ) (f : S → F) :
    extendZero S (c • f) = c • extendZero S f := by
  funext x
  by_cases hx : x ∈ S
  · simp [hx]
  · simp [hx]

/-- Promote a bounded `α`-Hölder function (`α > 0`) on a subset `S ⊆ E` to `HolderSpace α S F`. -/
def holderSpaceOfHolderOnWith {E F : Type*} [MetricSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} (hα : 0 < α)
    {S : Set E} (g : E → F) {M : ℝ} {K : ℝ≥0}
    (hbdd : ∀ x ∈ S, ‖g x‖ ≤ M) (hH : HolderOnWith K α g S) :
    HolderSpace α S F :=
  have hHW : HolderWith K α (fun x : S ↦ g x.1) := fun x y ↦ hH x.1 x.2 y.1 y.2
  HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup (fun x : S ↦ g x.1)
      (hHW.continuous hα) M fun x ↦ hbdd x.1 x.2)
    hHW.memHolder

@[simp]
theorem holderSpaceOfHolderOnWith_apply {E F : Type*} [MetricSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} (hα : 0 < α)
    {S : Set E} (g : E → F) {M : ℝ} {K : ℝ≥0}
    (hbdd : ∀ x ∈ S, ‖g x‖ ≤ M) (hH : HolderOnWith K α g S) (x : S) :
    holderSpaceOfHolderOnWith hα g hbdd hH x = g x.1 :=
  HolderSpace.ofBoundedContinuousFunction_apply _ _ x

theorem norm_holderSpaceOfHolderOnWith_le {E F : Type*} [MetricSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} (hα : 0 < α)
    {S : Set E} (g : E → F) {M : ℝ} {K : ℝ≥0} (hM : 0 ≤ M)
    (hbdd : ∀ x ∈ S, ‖g x‖ ≤ M) (hH : HolderOnWith K α g S) :
    ‖holderSpaceOfHolderOnWith hα g hbdd hH‖ ≤ M + K := by
  refine HolderSpace.norm_le_of_norm_le_of_holderWith hM (fun x ↦ ?_) (fun x y ↦ ?_)
  · rw [holderSpaceOfHolderOnWith_apply]
    exact hbdd x.1 x.2
  · rw [holderSpaceOfHolderOnWith_apply, holderSpaceOfHolderOnWith_apply]
    exact hH x.1 x.2 y.1 y.2

private lemma tendstoUniformlyOn_extendZero {E Y : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup Y] {U : Set E} {J : ℕ → (U →ᵇ Y)} {j : U →ᵇ Y}
    (hlim : Tendsto J atTop (𝓝 j)) :
    TendstoUniformlyOn (fun k ↦ extendZero U (J k)) (extendZero U j) atTop U := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim ε hε
  refine Filter.eventually_atTop.mpr ⟨N, fun k hk x hx ↦ ?_⟩
  rw [extendZero_of_mem _ hx, extendZero_of_mem _ hx]
  have hdist : dist (J k ⟨x, hx⟩) (j ⟨x, hx⟩) ≤ dist (J k) j :=
    BoundedContinuousFunction.dist_coe_le_dist (⟨x, hx⟩ : U)
  rw [dist_comm]
  exact hdist.trans_lt (hN k hk)

private lemma isClosed_hasFDerivAt_open {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S U : Set E} (hU : IsOpen U) (hUS : U ⊆ S) :
    IsClosed {J : (S →ᵇ Y) × (U →ᵇ (E →L[ℝ] Y)) |
      ∀ x : U, HasFDerivAt (extendZero S J.1) (J.2 x) x.1} := by
  rw [← isSeqClosed_iff_isClosed]
  intro J j hJ hlim x
  have hlim1 : Tendsto (fun k ↦ (J k).1) atTop (𝓝 j.1) := (continuous_fst.tendsto j).comp hlim
  have hlim2 : Tendsto (fun k ↦ (J k).2) atTop (𝓝 j.2) := (continuous_snd.tendsto j).comp hlim
  have hunif : TendstoUniformlyOn (fun k ↦ extendZero U (J k).2) (extendZero U j.2) atTop U :=
    tendstoUniformlyOn_extendZero hlim2
  have hderiv := hasFDerivAt_of_tendstoUniformlyOn hU hunif
    (fun k y hy ↦ by
      rw [extendZero_of_mem _ hy]
      exact hJ k ⟨y, hy⟩)
    (fun y hy ↦ by
      have hpt : Tendsto (fun k ↦ (J k).1 ⟨y, hUS hy⟩) atTop (𝓝 (j.1 ⟨y, hUS hy⟩)) := by
        simpa only [Function.comp_def, BoundedContinuousFunction.evalCLM_apply] using
          ((BoundedContinuousFunction.evalCLM ℝ (⟨y, hUS hy⟩ : S)).continuous.tendsto j.1).comp
            hlim1
      have hpt' : Tendsto (fun k ↦ extendZero S (J k).1 y) atTop (𝓝 (extendZero S j.1 y)) := by
        simpa only [extendZero_of_mem _ (hUS hy)] using hpt
      exact hpt')
    x.2
  simpa only [extendZero_of_mem _ x.2] using hderiv

end Helpers

/-! ### Unified Dirichlet `C_0^{2,α}` Banach space -/

section DirichletSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Ambient product Banach space carrying value, gradient, and `α`-Hölder Hessian fields. -/
private abbrev DirichletJet (α : ℝ≥0) (U : Set E) :=
  (closure U →ᵇ ℝ) × (U →ᵇ (E →L[ℝ] ℝ)) × HolderSpace α U (E →L[ℝ] E →L[ℝ] ℝ)

/-- The Banach space `C_0^{2,α}(closure U)` of functions continuous and bounded on `closure U`,
vanishing on `frontier U`, and `C^{2,α}` on the open set `U` with bounded first and second
derivatives and globally `α`-Hölder Hessian on `U`. -/
@[expose] def DirichletC2AlphaSpace (α : ℝ≥0) {U : Set E} (_hU : IsOpen U) : Type _ :=
  let sub : Submodule ℝ
      ((closure U →ᵇ ℝ) × (U →ᵇ (E →L[ℝ] ℝ)) × HolderSpace α U (E →L[ℝ] E →L[ℝ] ℝ)) :=
    { carrier := {J |
        (∀ z (hz : z ∈ frontier U), J.1 ⟨z, frontier_subset_closure hz⟩ = 0) ∧
        (∀ x : U, HasFDerivAt (extendZero (closure U) J.1) (J.2.1 x) x.1) ∧
        (∀ x : U, HasFDerivAt (extendZero U J.2.1) (J.2.2 x) x.1)}
      zero_mem' := ⟨fun _ _ ↦ rfl,
        fun x ↦ by
          have h0 : extendZero (closure U) (0 : closure U →ᵇ ℝ) = fun _ ↦ 0 :=
            extendZero_zero (closure U)
          change HasFDerivAt (extendZero (closure U) (0 : closure U →ᵇ ℝ)) 0 x.1
          rw [h0]
          exact hasFDerivAt_const 0 x.1,
        fun x ↦ by
          have h0 : extendZero U (0 : U →ᵇ (E →L[ℝ] ℝ)) = fun _ ↦ 0 := extendZero_zero U
          change HasFDerivAt (extendZero U (0 : U →ᵇ (E →L[ℝ] ℝ))) 0 x.1
          rw [h0]
          exact hasFDerivAt_const 0 x.1⟩
      add_mem' := fun {f g} hf hg ↦
        ⟨fun z hz ↦ by
          change f.1 ⟨z, frontier_subset_closure hz⟩ + g.1 ⟨z, frontier_subset_closure hz⟩ = 0
          rw [hf.1 z hz, hg.1 z hz, add_zero],
        fun x ↦ by
          change HasFDerivAt (extendZero (closure U) (f.1 + g.1 : closure U →ᵇ ℝ))
            (f.2.1 x + g.2.1 x) x.1
          have hadd : extendZero (closure U) (f.1 + g.1 : closure U →ᵇ ℝ) =
              extendZero (closure U) f.1 + extendZero (closure U) g.1 :=
            extendZero_add (closure U) f.1 g.1
          rw [hadd]
          exact (hf.2.1 x).add (hg.2.1 x),
        fun x ↦ by
          change HasFDerivAt (extendZero U (f.2.1 + g.2.1 : U →ᵇ (E →L[ℝ] ℝ)))
            (f.2.2 x + g.2.2 x) x.1
          have hadd : extendZero U (f.2.1 + g.2.1 : U →ᵇ (E →L[ℝ] ℝ)) =
              extendZero U f.2.1 + extendZero U g.2.1 :=
            extendZero_add U f.2.1 g.2.1
          rw [hadd]
          exact (hf.2.2 x).add (hg.2.2 x)⟩
      smul_mem' := fun c {f} hf ↦
        ⟨fun z hz ↦ by
          change c * f.1 ⟨z, frontier_subset_closure hz⟩ = 0
          rw [hf.1 z hz, mul_zero],
        fun x ↦ by
          change HasFDerivAt (extendZero (closure U) (c • f.1 : closure U →ᵇ ℝ))
            (c • f.2.1 x) x.1
          have hsm : extendZero (closure U) (c • f.1 : closure U →ᵇ ℝ) =
              c • extendZero (closure U) f.1 :=
            extendZero_smul (closure U) c f.1
          rw [hsm]
          exact (hf.2.1 x).const_smul c,
        fun x ↦ by
          change HasFDerivAt (extendZero U (c • f.2.1 : U →ᵇ (E →L[ℝ] ℝ)))
            (c • f.2.2 x) x.1
          have hsm : extendZero U (c • f.2.1 : U →ᵇ (E →L[ℝ] ℝ)) =
              c • extendZero U f.2.1 :=
            extendZero_smul U c f.2.1
          rw [hsm]
          exact (hf.2.2 x).const_smul c⟩ }
  sub

namespace DirichletC2AlphaSpace

variable {α : ℝ≥0} {U : Set E} {hU : IsOpen U}

instance instNormedAddCommGroup : NormedAddCommGroup (DirichletC2AlphaSpace α hU) := by
  unfold DirichletC2AlphaSpace
  infer_instance

instance instNormedSpace : NormedSpace ℝ (DirichletC2AlphaSpace α hU) := by
  unfold DirichletC2AlphaSpace
  infer_instance

/-- Underlying bounded continuous function on `closure U`. -/
def value (u : DirichletC2AlphaSpace α hU) : closure U →ᵇ ℝ := u.1.1

/-- Underlying bounded continuous first derivative field on `U`. -/
def grad (u : DirichletC2AlphaSpace α hU) : U →ᵇ (E →L[ℝ] ℝ) := u.1.2.1

/-- Underlying `α`-Hölder second derivative field on `U`. -/
def hess (u : DirichletC2AlphaSpace α hU) : HolderSpace α U (E →L[ℝ] E →L[ℝ] ℝ) := u.1.2.2

/-- Coerce a `DirichletC2AlphaSpace` element to a function `E → ℝ` (zero outside `closure U`). -/
instance instFunLike : FunLike (DirichletC2AlphaSpace α hU) E ℝ where
  coe u := extendZero (closure U) u.value
  coe_injective u v h := by
    dsimp only at h
    have hval : u.value = v.value := by
      ext x
      have hx := congrFun h x.1
      rwa [extendZero_of_mem u.value x.2, extendZero_of_mem v.value x.2] at hx
    have hgrad : u.grad = v.grad := by
      ext x w
      have hu := (u.2.2.1 x).fderiv
      have hv := (v.2.2.1 x).fderiv
      change fderiv ℝ (extendZero (closure U) u.value) x.1 = u.grad x at hu
      change fderiv ℝ (extendZero (closure U) v.value) x.1 = v.grad x at hv
      rw [h] at hu
      exact congrArg (fun L : E →L[ℝ] ℝ ↦ L w) (hu.symm.trans hv)
    have hhess : u.hess = v.hess := by
      ext x w₁ w₂
      have hu := (u.2.2.2 x).fderiv
      have hv := (v.2.2.2 x).fderiv
      change fderiv ℝ (extendZero U u.grad) x.1 = u.hess x at hu
      change fderiv ℝ (extendZero U v.grad) x.1 = v.hess x at hv
      rw [hgrad] at hu
      exact congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ ↦ L w₁ w₂) (hu.symm.trans hv)
    exact Subtype.ext (Prod.ext hval (Prod.ext hgrad hhess))

theorem coe_eq_extendZero (u : DirichletC2AlphaSpace α hU) :
    (u : E → ℝ) = extendZero (closure U) u.value :=
  rfl

theorem apply_of_mem_closure (u : DirichletC2AlphaSpace α hU) {x : E} (hx : x ∈ closure U) :
    u x = u.value ⟨x, hx⟩ :=
  extendZero_of_mem u.value hx

theorem value_apply (u : DirichletC2AlphaSpace α hU) (x : closure U) :
    u.value x = u x.1 :=
  (u.apply_of_mem_closure x.2).symm

theorem norm_eq_max (u : DirichletC2AlphaSpace α hU) :
    ‖u‖ = max ‖u.value‖ (max ‖u.grad‖ ‖u.hess‖) := by
  change ‖(u.1 : DirichletJet α U)‖ = max ‖u.1.1‖ (max ‖u.1.2.1‖ ‖u.1.2.2‖)
  rw [Prod.norm_def, Prod.norm_def]

theorem norm_value_le (u : DirichletC2AlphaSpace α hU) : ‖u.value‖ ≤ ‖u‖ := by
  rw [norm_eq_max]; exact le_max_left _ _

theorem norm_grad_le (u : DirichletC2AlphaSpace α hU) : ‖u.grad‖ ≤ ‖u‖ := by
  rw [norm_eq_max]; exact (le_max_left _ _).trans (le_max_right _ _)

theorem norm_hess_le (u : DirichletC2AlphaSpace α hU) : ‖u.hess‖ ≤ ‖u‖ := by
  rw [norm_eq_max]; exact (le_max_right _ _).trans (le_max_right _ _)

@[simp] theorem value_zero : (0 : DirichletC2AlphaSpace α hU).value = 0 := by rfl
@[simp] theorem value_add (u v : DirichletC2AlphaSpace α hU) :
    (u + v).value = u.value + v.value := by rfl
@[simp] theorem value_sub (u v : DirichletC2AlphaSpace α hU) :
    (u - v).value = u.value - v.value := by rfl
@[simp] theorem value_neg (u : DirichletC2AlphaSpace α hU) : (-u).value = -u.value := by rfl
@[simp] theorem value_smul (c : ℝ) (u : DirichletC2AlphaSpace α hU) :
    (c • u).value = c • u.value := by rfl

@[simp] theorem grad_zero : (0 : DirichletC2AlphaSpace α hU).grad = 0 := by rfl
@[simp] theorem grad_add (u v : DirichletC2AlphaSpace α hU) :
    (u + v).grad = u.grad + v.grad := by rfl
@[simp] theorem grad_sub (u v : DirichletC2AlphaSpace α hU) :
    (u - v).grad = u.grad - v.grad := by rfl
@[simp] theorem grad_neg (u : DirichletC2AlphaSpace α hU) : (-u).grad = -u.grad := by rfl
@[simp] theorem grad_smul (c : ℝ) (u : DirichletC2AlphaSpace α hU) :
    (c • u).grad = c • u.grad := by rfl

@[simp] theorem hess_zero : (0 : DirichletC2AlphaSpace α hU).hess = 0 := by rfl
@[simp] theorem hess_add (u v : DirichletC2AlphaSpace α hU) :
    (u + v).hess = u.hess + v.hess := by rfl
@[simp] theorem hess_sub (u v : DirichletC2AlphaSpace α hU) :
    (u - v).hess = u.hess - v.hess := by rfl
@[simp] theorem hess_neg (u : DirichletC2AlphaSpace α hU) : (-u).hess = -u.hess := by rfl
@[simp] theorem hess_smul (c : ℝ) (u : DirichletC2AlphaSpace α hU) :
    (c • u).hess = c • u.hess := by rfl

@[simp] theorem zero_apply (x : E) : (0 : DirichletC2AlphaSpace α hU) x = 0 := by
  change extendZero (closure U) (0 : DirichletC2AlphaSpace α hU).value x = 0
  by_cases hx : x ∈ closure U <;> simp [hx]

@[simp] theorem add_apply (u v : DirichletC2AlphaSpace α hU) (x : E) :
    (u + v) x = u x + v x := by
  change extendZero (closure U) (u + v).value x =
    extendZero (closure U) u.value x + extendZero (closure U) v.value x
  by_cases hx : x ∈ closure U <;> simp [hx]

@[simp] theorem sub_apply (u v : DirichletC2AlphaSpace α hU) (x : E) :
    (u - v) x = u x - v x := by
  change extendZero (closure U) (u - v).value x =
    extendZero (closure U) u.value x - extendZero (closure U) v.value x
  by_cases hx : x ∈ closure U <;> simp [hx]

@[simp] theorem neg_apply (u : DirichletC2AlphaSpace α hU) (x : E) :
    (-u) x = -u x := by
  change extendZero (closure U) (-u).value x = -extendZero (closure U) u.value x
  by_cases hx : x ∈ closure U <;> simp [hx]

@[simp] theorem smul_apply (c : ℝ) (u : DirichletC2AlphaSpace α hU) (x : E) :
    (c • u) x = c * u x := by
  change extendZero (closure U) (c • u).value x = c * extendZero (closure U) u.value x
  by_cases hx : x ∈ closure U <;> simp [hx]

theorem eq_zero_of_mem_frontier (u : DirichletC2AlphaSpace α hU) {z : E} (hz : z ∈ frontier U) :
    u z = 0 := by
  rw [u.apply_of_mem_closure (frontier_subset_closure hz)]
  exact u.2.1 z hz

theorem hasFDerivAt_of_mem (u : DirichletC2AlphaSpace α hU) {x : E} (hx : x ∈ U) :
    HasFDerivAt (u : E → ℝ) (u.grad ⟨x, hx⟩) x :=
  u.2.2.1 ⟨x, hx⟩

theorem fderiv_eq (u : DirichletC2AlphaSpace α hU) {x : E} (hx : x ∈ U) :
    fderiv ℝ (u : E → ℝ) x = u.grad ⟨x, hx⟩ :=
  (u.hasFDerivAt_of_mem hx).fderiv

theorem hasFDerivAt_fderiv_of_mem (u : DirichletC2AlphaSpace α hU) {x : E} (hx : x ∈ U) :
    HasFDerivAt (fderiv ℝ (u : E → ℝ)) (u.hess ⟨x, hx⟩) x := by
  have hev : fderiv ℝ (u : E → ℝ) =ᶠ[𝓝 x] extendZero U u.grad :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ by
      rw [u.fderiv_eq hy, extendZero_of_mem _ hy]
  exact (u.2.2.2 ⟨x, hx⟩).congr_of_eventuallyEq hev

theorem fderiv_fderiv_eq (u : DirichletC2AlphaSpace α hU) {x : E} (hx : x ∈ U) :
    fderiv ℝ (fderiv ℝ (u : E → ℝ)) x = u.hess ⟨x, hx⟩ :=
  (u.hasFDerivAt_fderiv_of_mem hx).fderiv

/-- Two elements of `DirichletC2AlphaSpace` agreeing on `closure U` are equal. -/
@[ext]
theorem ext {u v : DirichletC2AlphaSpace α hU} (h : ∀ x ∈ closure U, u x = v x) : u = v := by
  have hval : u.value = v.value := by
    ext x
    rw [u.value_apply, v.value_apply]
    exact h x.1 x.2
  have hcoe : (u : E → ℝ) = (v : E → ℝ) := by
    rw [u.coe_eq_extendZero, v.coe_eq_extendZero, hval]
  have hgrad : u.grad = v.grad := by
    ext x w
    have h1 := u.fderiv_eq x.2
    have h2 := v.fderiv_eq x.2
    rw [hcoe] at h1
    exact congrArg (fun L : E →L[ℝ] ℝ ↦ L w) (h1.symm.trans h2)
  have hhess : u.hess = v.hess := by
    ext x w₁ w₂
    have h1 := u.fderiv_fderiv_eq x.2
    have h2 := v.fderiv_fderiv_eq x.2
    rw [hcoe] at h1
    exact congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ ↦ L w₁ w₂) (h1.symm.trans h2)
  exact Subtype.ext (Prod.ext hval (Prod.ext hgrad hhess))

theorem continuousOn_closure (u : DirichletC2AlphaSpace α hU) :
    ContinuousOn (u : E → ℝ) (closure U) := by
  have hcomp : Continuous (fun x : closure U ↦ u.value x) := u.value.continuous
  rw [continuousOn_iff_continuous_domRestrict]
  convert hcomp using 1
  funext x
  exact u.apply_of_mem_closure x.2

theorem contDiffOn_two (u : DirichletC2AlphaSpace α hU) :
    ContDiffOn ℝ 2 (u : E → ℝ) U := by
  rw [← one_add_one_eq_two, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun x hx ↦ (u.hasFDerivAt_of_mem hx).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun x hx ↦ (u.hasFDerivAt_fderiv_of_mem hx).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [Nat.cast_zero, contDiffOn_zero, continuousOn_iff_continuous_domRestrict]
  have hc : Continuous (fun x : U ↦ u.hess x) := u.hess.continuous
  convert hc using 1
  funext x
  exact u.fderiv_fderiv_eq x.2

theorem abs_le_norm (u : DirichletC2AlphaSpace α hU) {x : E} (hx : x ∈ closure U) :
    |u x| ≤ ‖u‖ := by
  rw [u.apply_of_mem_closure hx, ← Real.norm_eq_abs]
  exact (u.value.norm_coe_le_norm ⟨x, hx⟩).trans u.norm_value_le

theorem norm_fderiv_le_norm (u : DirichletC2AlphaSpace α hU) {x : E} (hx : x ∈ U) :
    ‖fderiv ℝ (u : E → ℝ) x‖ ≤ ‖u‖ := by
  rw [u.fderiv_eq hx]
  exact (u.grad.norm_coe_le_norm ⟨x, hx⟩).trans u.norm_grad_le

theorem norm_iteratedFDeriv_two_le_norm (u : DirichletC2AlphaSpace α hU) {x : E} (hx : x ∈ U) :
    ‖iteratedFDeriv ℝ 2 (u : E → ℝ) x‖ ≤ ‖u‖ := by
  rw [← LinearIsometryEquiv.norm_map (continuousMultilinearCurryFin2 ℝ E ℝ),
    continuousMultilinearCurryFin2_iteratedFDeriv_two, u.fderiv_fderiv_eq hx]
  exact (u.hess.norm_apply_le ⟨x, hx⟩).trans u.norm_hess_le

theorem holderOnWith_iteratedFDeriv_two (u : DirichletC2AlphaSpace α hU) :
    HolderOnWith ‖u.hess‖₊ α (iteratedFDeriv ℝ 2 (u : E → ℝ)) U := by
  intro x hx y hy
  have heq : ∀ z (hz : z ∈ U),
      continuousMultilinearCurryFin2 ℝ E ℝ (iteratedFDeriv ℝ 2 (u : E → ℝ) z) =
        u.hess ⟨z, hz⟩ := fun z hz ↦ by
    rw [continuousMultilinearCurryFin2_iteratedFDeriv_two, u.fderiv_fderiv_eq hz]
  rw [← (continuousMultilinearCurryFin2 ℝ E ℝ).isometry.edist_eq, heq x hx, heq y hy]
  exact u.hess.holderWith_nnnorm ⟨x, hx⟩ ⟨y, hy⟩

/-- Completeness of `DirichletC2AlphaSpace α hU`. -/
instance instCompleteSpace : CompleteSpace (DirichletC2AlphaSpace α hU) := by
  unfold DirichletC2AlphaSpace
  refine IsComplete.completeSpace_coe (IsClosed.isComplete ?_)
  have h1 : IsClosed {J : DirichletJet α U |
      ∀ z (hz : z ∈ frontier U), J.1 ⟨z, frontier_subset_closure hz⟩ = 0} := by
    have heq : {J : DirichletJet α U |
        ∀ z (hz : z ∈ frontier U), J.1 ⟨z, frontier_subset_closure hz⟩ = 0} =
        ⋂ z, ⋂ hz : z ∈ frontier U,
          {J : DirichletJet α U | J.1 ⟨z, frontier_subset_closure hz⟩ = 0} := by
      ext J; simp
    rw [heq]
    exact isClosed_iInter fun z ↦ isClosed_iInter fun hz ↦
      isClosed_eq ((BoundedContinuousFunction.evalCLM ℝ
        (⟨z, frontier_subset_closure hz⟩ : closure U)).continuous.comp continuous_fst)
        continuous_const
  have h2 : IsClosed {J : DirichletJet α U |
      ∀ x : U, HasFDerivAt (extendZero (closure U) J.1) (J.2.1 x) x.1} := by
    let proj : DirichletJet α U → (closure U →ᵇ ℝ) × (U →ᵇ (E →L[ℝ] ℝ)) :=
      fun J ↦ (J.1, J.2.1)
    have hcont : Continuous proj :=
      continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    exact (isClosed_hasFDerivAt_open hU subset_closure).preimage hcont
  have h3 : IsClosed {J : DirichletJet α U |
      ∀ x : U, HasFDerivAt (extendZero U J.2.1) (J.2.2 x) x.1} := by
    let proj : DirichletJet α U → (U →ᵇ (E →L[ℝ] ℝ)) × (U →ᵇ (E →L[ℝ] E →L[ℝ] ℝ)) :=
      fun J ↦ (J.2.1, HolderSpace.toBoundedContinuousFunctionCLM J.2.2)
    have hcont : Continuous proj :=
      (continuous_fst.comp continuous_snd).prodMk
        (HolderSpace.toBoundedContinuousFunctionCLM.continuous.comp
          (continuous_snd.comp continuous_snd))
    have heq : {J : DirichletJet α U |
        ∀ x : U, HasFDerivAt (extendZero U J.2.1) (J.2.2 x) x.1} =
        proj ⁻¹' {K : (U →ᵇ (E →L[ℝ] ℝ)) × (U →ᵇ (E →L[ℝ] E →L[ℝ] ℝ)) |
          ∀ x : U, HasFDerivAt (extendZero U K.1) (K.2 x) x.1} := by
      ext J
      simp only [mem_preimage, mem_ofPred_eq, proj,
        HolderSpace.toBoundedContinuousFunctionCLM_apply,
        HolderSpace.toBoundedContinuousFunction_apply]
    rw [heq]
    exact (isClosed_hasFDerivAt_open hU subset_rfl).preimage hcont
  exact h1.inter (h2.inter h3)

/-- Construct a `DirichletC2AlphaSpace` element from classical `ContinuousOn` / `ContDiffOn ℝ 2`
data vanishing on `frontier U`, with explicit norm bound `max M₀ (max M₁ (M₂ + K))`. -/
def mkOfContDiffOn (hα : 0 < α) {u : E → ℝ}
    (hu_cont : ContinuousOn u (closure U)) (hu_cd : ContDiffOn ℝ 2 u U)
    (hu_bdry : ∀ z ∈ frontier U, u z = 0)
    {M₀ M₁ M₂ : ℝ} {K : ℝ≥0}
    (hb0 : ∀ x ∈ closure U, |u x| ≤ M₀)
    (hb1 : ∀ x ∈ U, ‖fderiv ℝ u x‖ ≤ M₁)
    (hb2 : ∀ x ∈ U, ‖iteratedFDeriv ℝ 2 u x‖ ≤ M₂)
    (hH2 : HolderOnWith K α (iteratedFDeriv ℝ 2 u) U) :
    DirichletC2AlphaSpace α hU := by
  let val : closure U →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x : closure U ↦ u x.1)
      (continuousOn_iff_continuous_domRestrict.mp hu_cont) M₀
      (fun x ↦ by rw [Real.norm_eq_abs]; exact hb0 x.1 x.2)
  let gr : U →ᵇ (E →L[ℝ] ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x : U ↦ fderiv ℝ u x.1)
      (continuousOn_iff_continuous_domRestrict.mp
        (hu_cd.fderiv_of_isOpen hU (m := 1) le_rfl).continuousOn) M₁
      (fun x ↦ hb1 x.1 x.2)
  have hb2' : ∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ M₂ := fun x hx ↦ by
    rw [← continuousMultilinearCurryFin2_iteratedFDeriv_two, LinearIsometryEquiv.norm_map]
    exact hb2 x hx
  have hH2' : HolderOnWith K α (fderiv ℝ (fderiv ℝ u)) U :=
    (holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two u).mpr hH2
  let hs : HolderSpace α U (E →L[ℝ] E →L[ℝ] ℝ) :=
    holderSpaceOfHolderOnWith hα (fderiv ℝ (fderiv ℝ u)) hb2' hH2'
  refine ⟨(val, gr, hs), ?_, ?_, ?_⟩
  · intro z hz
    exact hu_bdry z hz
  · intro x
    have hev : extendZero (closure U) val =ᶠ[𝓝 x.1] u :=
      Filter.eventually_of_mem (hU.mem_nhds x.2) fun y hy ↦
        extendZero_of_mem val (subset_closure hy)
    exact ((hu_cd.contDiffAt (hU.mem_nhds x.2)).differentiableAt
      two_ne_zero).hasFDerivAt.congr_of_eventuallyEq hev
  · intro x
    have hev : extendZero U gr =ᶠ[𝓝 x.1] fderiv ℝ u :=
      Filter.eventually_of_mem (hU.mem_nhds x.2) fun y hy ↦ extendZero_of_mem gr hy
    rw [show hs x = fderiv ℝ (fderiv ℝ u) x.1 from holderSpaceOfHolderOnWith_apply hα _ hb2' hH2' x]
    exact (((hu_cd.fderiv_of_isOpen hU (m := 1) le_rfl).contDiffAt
      (hU.mem_nhds x.2)).differentiableAt one_ne_zero).hasFDerivAt.congr_of_eventuallyEq hev

@[simp]
theorem mkOfContDiffOn_apply (hα : 0 < α) {u : E → ℝ}
    (hu_cont : ContinuousOn u (closure U)) (hu_cd : ContDiffOn ℝ 2 u U)
    (hu_bdry : ∀ z ∈ frontier U, u z = 0)
    {M₀ M₁ M₂ : ℝ} {K : ℝ≥0}
    (hb0 : ∀ x ∈ closure U, |u x| ≤ M₀)
    (hb1 : ∀ x ∈ U, ‖fderiv ℝ u x‖ ≤ M₁)
    (hb2 : ∀ x ∈ U, ‖iteratedFDeriv ℝ 2 u x‖ ≤ M₂)
    (hH2 : HolderOnWith K α (iteratedFDeriv ℝ 2 u) U)
    {x : E} (hx : x ∈ closure U) :
    mkOfContDiffOn (hU := hU) hα hu_cont hu_cd hu_bdry hb0 hb1 hb2 hH2 x = u x := by
  rw [apply_of_mem_closure _ hx]
  rfl

theorem norm_mkOfContDiffOn_le (hα : 0 < α) {u : E → ℝ}
    (hu_cont : ContinuousOn u (closure U)) (hu_cd : ContDiffOn ℝ 2 u U)
    (hu_bdry : ∀ z ∈ frontier U, u z = 0)
    {M₀ M₁ M₂ : ℝ} {K : ℝ≥0} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hb0 : ∀ x ∈ closure U, |u x| ≤ M₀)
    (hb1 : ∀ x ∈ U, ‖fderiv ℝ u x‖ ≤ M₁)
    (hb2 : ∀ x ∈ U, ‖iteratedFDeriv ℝ 2 u x‖ ≤ M₂)
    (hH2 : HolderOnWith K α (iteratedFDeriv ℝ 2 u) U) :
    ‖mkOfContDiffOn (hU := hU) hα hu_cont hu_cd hu_bdry hb0 hb1 hb2 hH2‖ ≤
      max M₀ (max M₁ (M₂ + K)) := by
  rw [norm_eq_max]
  have hb2' : ∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ M₂ := fun x hx ↦ by
    rw [← continuousMultilinearCurryFin2_iteratedFDeriv_two, LinearIsometryEquiv.norm_map]
    exact hb2 x hx
  have hH2' : HolderOnWith K α (fderiv ℝ (fderiv ℝ u)) U :=
    (holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two u).mpr hH2
  refine max_le_max ?_ (max_le_max ?_ ?_)
  · exact (BoundedContinuousFunction.norm_le hM₀).mpr fun x ↦ by
      change |u x.1| ≤ M₀; exact hb0 x.1 x.2
  · exact (BoundedContinuousFunction.norm_le hM₁).mpr fun x ↦ hb1 x.1 x.2
  · exact norm_holderSpaceOfHolderOnWith_le hα (fderiv ℝ (fderiv ℝ u)) hM₂ hb2' hH2'

/-- The second partial derivative `x ↦ D²u(x)(eᵢ, eⱼ)` as a continuous linear map
`DirichletC2AlphaSpace α hU →L[ℝ] HolderSpace α U ℝ`. -/
def secondPartialHolderL {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} {hU : IsOpen U}
    (i j : Fin n) :
    DirichletC2AlphaSpace α hU →L[ℝ] HolderSpace α U ℝ :=
  let evalB : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (EuclideanSpace.single i (1 : ℝ)))
  let hessCLM : DirichletC2AlphaSpace α hU →L[ℝ]
      HolderSpace α U (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    LinearMap.mkContinuous
      { toFun := hess
        map_add' := hess_add
        map_smul' := hess_smul }
      1 fun u ↦ by rw [one_mul]; exact u.norm_hess_le
  (HolderSpace.compLeftL (α := α) (X := U) evalB).comp hessCLM

@[simp]
theorem secondPartialHolderL_apply {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} {hU : IsOpen U}
    (i j : Fin n) (u : DirichletC2AlphaSpace α hU) (x : U) :
    secondPartialHolderL i j u x =
      fderiv ℝ (fderiv ℝ (u : EuclideanSpace ℝ (Fin n) → ℝ)) x.1
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  dsimp only [secondPartialHolderL, ContinuousLinearMap.comp_apply]
  rw [HolderSpace.compLeftL_apply]
  change u.hess x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = _
  rw [u.fderiv_fderiv_eq x.2]

end DirichletC2AlphaSpace

end DirichletSpace

/-! ### Abstract Banach-space Method of Continuity -/

section MethodOfContinuity

private lemma method_of_continuity_step {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L₀ L₁ : X →L[ℝ] Y) {C : ℝ} (hC : 0 < C)
    (hest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : X,
      ‖x‖ ≤ C * ‖((1 - t) • L₀ + t • L₁) x‖)
    {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hsurj_t : Function.Surjective ((1 - t) • L₀ + t • L₁))
    (hstep : |s - t| ≤ 1 / (2 * C * (‖L₁ - L₀‖ + 1))) :
    Function.Surjective ((1 - s) • L₀ + s • L₁) := by
  let Lt : X →L[ℝ] Y := (1 - t) • L₀ + t • L₁
  let Ls : X →L[ℝ] Y := (1 - s) • L₀ + s • L₁
  have hinj : Function.Injective Lt := fun x₁ x₂ h ↦ by
    have h0 := hest t ht (x₁ - x₂)
    rw [map_sub, h, sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at h0
    exact h0
  let eqv : X ≃ₗ[ℝ] Y := LinearEquiv.ofBijective Lt.toLinearMap ⟨hinj, hsurj_t⟩
  let T : Y →L[ℝ] X := eqv.symm.toLinearMap.mkContinuous C fun y ↦ by
    have hLt : Lt (eqv.symm y) = y := eqv.apply_symm_apply y
    have h0 := hest t ht (eqv.symm y)
    rwa [hLt] at h0
  have hTLt : ∀ y, Lt (T y) = y := fun y ↦ eqv.apply_symm_apply y
  have hT_norm : ‖T‖ ≤ C := LinearMap.mkContinuous_norm_le _ hC.le _
  have hdiff : Lt - Ls = (t - s) • (L₁ - L₀) := by
    ext x
    simp only [Lt, Ls, FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
    module
  have hM_pos : 0 < ‖L₁ - L₀‖ + 1 := by positivity
  have hdiff_norm : ‖Lt - Ls‖ ≤ 1 / (2 * C) := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_sub_comm]
    have h1 : |s - t| * ‖L₁ - L₀‖ ≤ |s - t| * (‖L₁ - L₀‖ + 1) := by
      gcongr; linarith
    have h2 : |s - t| * (‖L₁ - L₀‖ + 1) ≤ (1 / (2 * C * (‖L₁ - L₀‖ + 1))) * (‖L₁ - L₀‖ + 1) :=
      mul_le_mul_of_nonneg_right hstep hM_pos.le
    have h3 : (1 / (2 * C * (‖L₁ - L₀‖ + 1))) * (‖L₁ - L₀‖ + 1) = 1 / (2 * C) := by
      field_simp [hC.ne', hM_pos.ne']
    linarith
  intro y
  let Φ : X → X := fun x ↦ T (y + (Lt - Ls) x)
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : Φ x₁ - Φ x₂ = T ((Lt - Ls) (x₁ - x₂)) := by
      simp only [Φ, ← map_sub, add_sub_add_left_eq_sub]
    rw [hsub]
    calc ‖T ((Lt - Ls) (x₁ - x₂))‖
        ≤ ‖T‖ * ‖(Lt - Ls) (x₁ - x₂)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * (‖Lt - Ls‖ * ‖x₁ - x₂‖) :=
          mul_le_mul hT_norm (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) hC.le
      _ ≤ C * ((1 / (2 * C)) * ‖x₁ - x₂‖) := by gcongr
      _ = ((1 / 2 : ℝ≥0) : ℝ) * ‖x₁ - x₂‖ := by push_cast; field_simp [hC.ne']
  obtain ⟨x, hx_fix, -, -⟩ := hcontr.exists_fixedPoint (0 : X) (edist_ne_top _ _)
  refine ⟨x, ?_⟩
  have h1 := congrArg Lt hx_fix
  dsimp only [Function.IsFixedPt, Φ] at h1
  rw [hTLt] at h1
  have h2 : y + (Lt x - Ls x) = Lt x := by
    simpa only [FunLike.coe_sub, Pi.sub_apply] using h1
  calc Ls x = y + Lt x - (y + (Lt x - Ls x)) := by abel
    _ = y + Lt x - Lt x := by rw [h2]
    _ = y := by abel

/-- **Banach-space Method of Continuity** (Gilbarg-Trudinger Theorem 5.2): if `L₀, L₁ : X →L[ℝ] Y`
between Banach spaces satisfy a uniform a priori estimate `‖x‖ ≤ C * ‖((1 - t) • L₀ + t • L₁) x‖`
for all `t ∈ [0, 1]` and `L₀` is surjective, then `L₁` is surjective. -/
theorem method_of_continuity {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L₀ L₁ : X →L[ℝ] Y) {C : ℝ} (hC : 0 < C)
    (hest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : X,
      ‖x‖ ≤ C * ‖((1 - t) • L₀ + t • L₁) x‖)
    (hsurj₀ : Function.Surjective L₀) :
    Function.Surjective L₁ := by
  set δ : ℝ := 1 / (2 * C * (‖L₁ - L₀‖ + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN1_pos : (0 : ℝ) < (N + 1 : ℕ) := by positivity
  have hstep : 1 / ((N + 1 : ℕ) : ℝ) ≤ δ := by
    rw [div_le_iff₀ hN1_pos]
    have h1 : 1 / δ < (N + 1 : ℕ) := by push_cast; linarith
    have h2 := (div_lt_iff₀ hδ).mp h1
    linarith
  have hind : ∀ k : ℕ, k ≤ N + 1 →
      Function.Surjective ((1 - (k : ℝ) / (N + 1 : ℕ)) • L₀ + ((k : ℝ) / (N + 1 : ℕ)) • L₁) := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa only [Nat.cast_zero, zero_div, sub_zero, one_smul, zero_smul, add_zero] using hsurj₀
    | succ k ih =>
      intro hk
      have hk_le : k ≤ N + 1 := Nat.le_of_succ_le hk
      have ht : (k : ℝ) / (N + 1 : ℕ) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hN1_pos).mpr (by exact_mod_cast hk_le)⟩
      have hdist : |((k + 1 : ℕ) : ℝ) / (N + 1 : ℕ) - (k : ℝ) / (N + 1 : ℕ)| ≤ δ := by
        have hdiff : ((k + 1 : ℕ) : ℝ) / (N + 1 : ℕ) - (k : ℝ) / (N + 1 : ℕ) =
            1 / ((N + 1 : ℕ) : ℝ) := by
          push_cast; ring
        rw [hdiff, abs_of_pos (div_pos one_pos hN1_pos)]
        exact hstep
      exact method_of_continuity_step L₀ L₁ hC hest ht (ih hk_le) hdist
  have hfinal := hind (N + 1) le_rfl
  rwa [div_self hN1_pos.ne', sub_self, zero_smul, zero_add, one_smul] at hfinal

end MethodOfContinuity

end TauCeti.PDE
