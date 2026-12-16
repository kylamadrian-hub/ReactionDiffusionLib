/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Portions copyright (c) 2026 The PaperLib contributors
(PaperLib/Analysis/EllipticPDE/DirichletHolderSpace.lean).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.DirichletHolderSpace

/-!
# The Banach space of `C^{2,α}(Ω̄)` functions with a homogeneous oblique boundary condition

For an open set `U` and boundary coefficients `γ`, `β`, `ObliqueC2AlphaSpace α hU γ β` is the
space of functions `u` that are continuous and bounded on `Ū`, whose gradient extends to a
bounded continuous field `Du` on `Ū`, which are `C²` in `U` with bounded `α`-Hölder second
derivative, and which satisfy `γ u + Du · β = 0` on `∂U`. It is a closed subspace of the product
of the spaces of bounded continuous functions on `Ū` (values and gradients) and the `α`-Hölder
space on `U` (second derivatives), hence a Banach space with the norm
`max (sup |u|) (max (sup ‖Du‖) ‖D²u‖_{0,α})`. It is the space `𝔅₁` of Gilbarg–Trudinger's proof
of Theorem 6.31 (p. 129), restricted to the kernel of the boundary operator; the construction
follows PaperLib's `TauCeti.PDE.DirichletC2AlphaSpace`.

## Main definitions

* `ReactionDiffusionLib.ObliqueProblem.Thm631.ObliqueC2AlphaSpace`, with `toFun`, `gradExt`,
  `hess`, its completeness, and the constructor `ObliqueC2AlphaSpace.mk'` from classical data.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem.Thm631

open Set Filter Topology TauCeti TauCeti.PDE
open scoped NNReal BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pairs (function, derivative field) on sets `S`, `T ⊇ U` for which the zero extension of the
function has the given derivative at every point of the open set `U` form a closed set. -/
theorem isClosed_setOf_hasFDerivAt {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S T U : Set E} (hU : IsOpen U) (hUS : U ⊆ S) (hUT : U ⊆ T) :
    IsClosed {J : (S →ᵇ Y) × (T →ᵇ (E →L[ℝ] Y)) |
      ∀ x : U, HasFDerivAt (extendZero S J.1) (J.2 ⟨x.1, hUT x.2⟩) x.1} := by
  rw [← isSeqClosed_iff_isClosed]
  intro J j hJ hlim x
  have hlim1 : Tendsto (fun k ↦ (J k).1) atTop (𝓝 j.1) := (continuous_fst.tendsto j).comp hlim
  have hlim2 : Tendsto (fun k ↦ (J k).2) atTop (𝓝 j.2) := (continuous_snd.tendsto j).comp hlim
  have hunif : TendstoUniformlyOn (fun k y ↦ extendZero T (J k).2 y) (extendZero T j.2)
      atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 hlim2 ε hε] with k hk y hy
    rw [extendZero_of_mem _ (hUT hy), extendZero_of_mem _ (hUT hy), dist_comm]
    exact (BoundedContinuousFunction.dist_coe_le_dist _).trans_lt hk
  have hderiv := hasFDerivAt_of_tendstoUniformlyOn (f := fun k ↦ extendZero S (J k).1)
    (g := extendZero S j.1) hU hunif
    (fun k y hy ↦ by rw [extendZero_of_mem _ (hUT hy)]; exact hJ k ⟨y, hy⟩)
    (fun y hy ↦ by
      have hpt := ((BoundedContinuousFunction.evalCLM ℝ (⟨y, hUS hy⟩ : S)).continuous.tendsto
        j.1).comp hlim1
      simp only [Function.comp_def, BoundedContinuousFunction.evalCLM_apply] at hpt
      simpa only [extendZero_of_mem _ (hUS hy)] using hpt)
    x.2
  simpa only [extendZero_of_mem _ (hUT x.2)] using hderiv

/-- The ambient Banach space of jets: values and gradients on `Ū`, second derivatives on `U`. -/
abbrev ObliqueJet (α : ℝ≥0) (U : Set E) :=
  (closure U →ᵇ ℝ) × (closure U →ᵇ (E →L[ℝ] ℝ)) × HolderSpace α U (E →L[ℝ] E →L[ℝ] ℝ)

/-- The jets of `C^{2,α}(Ū)` functions satisfying `γ u + Du · β = 0` on `∂U`. -/
@[expose] def obliqueSubmodule (α : ℝ≥0) (U : Set E) (γ : E → ℝ) (β : E → E) :
    Submodule ℝ (ObliqueJet α U) where
  carrier := {J |
    (∀ x : U, HasFDerivAt (extendZero (closure U) J.1) (J.2.1 ⟨x.1, subset_closure x.2⟩) x.1) ∧
    (∀ x : U, HasFDerivAt (extendZero (closure U) J.2.1) (J.2.2 ⟨x.1, x.2⟩) x.1) ∧
    ∀ z (hz : z ∈ frontier U), γ z * J.1 ⟨z, frontier_subset_closure hz⟩ +
      J.2.1 ⟨z, frontier_subset_closure hz⟩ (β z) = 0}
  zero_mem' := ⟨fun x ↦ by
      have h0 : extendZero (closure U) ⇑(0 : closure U →ᵇ ℝ) = fun _ ↦ 0 := extendZero_zero _
      change HasFDerivAt (extendZero (closure U) ⇑(0 : closure U →ᵇ ℝ)) 0 x.1
      rw [h0]
      exact hasFDerivAt_const 0 x.1,
    fun x ↦ by
      have h0 : extendZero (closure U) ⇑(0 : closure U →ᵇ (E →L[ℝ] ℝ)) = fun _ ↦ 0 :=
        extendZero_zero _
      change HasFDerivAt (extendZero (closure U) ⇑(0 : closure U →ᵇ (E →L[ℝ] ℝ))) 0 x.1
      rw [h0]
      exact hasFDerivAt_const 0 x.1,
    fun z hz ↦ by simp⟩
  add_mem' := fun {f g} hf hg ↦
    ⟨fun x ↦ by
      have h : extendZero (closure U) ⇑(f.1 + g.1) =
          extendZero (closure U) f.1 + extendZero (closure U) g.1 := extendZero_add _ f.1 g.1
      change HasFDerivAt (extendZero (closure U) ⇑(f.1 + g.1)) (f.2.1 _ + g.2.1 _) x.1
      rw [h]
      exact (hf.1 x).add (hg.1 x),
    fun x ↦ by
      have h : extendZero (closure U) ⇑(f.2.1 + g.2.1) =
          extendZero (closure U) f.2.1 + extendZero (closure U) g.2.1 :=
        extendZero_add _ f.2.1 g.2.1
      change HasFDerivAt (extendZero (closure U) ⇑(f.2.1 + g.2.1)) (f.2.2 _ + g.2.2 _) x.1
      rw [h]
      exact (hf.2.1 x).add (hg.2.1 x),
    fun z hz ↦ by
      change γ z * (f.1 _ + g.1 _) + (f.2.1 _ + g.2.1 _) (β z) = 0
      rw [_root_.add_apply]
      linear_combination hf.2.2 z hz + hg.2.2 z hz⟩
  smul_mem' := fun c {f} hf ↦
    ⟨fun x ↦ by
      have h : extendZero (closure U) ⇑(c • f.1) = c • extendZero (closure U) f.1 :=
        extendZero_smul _ c f.1
      change HasFDerivAt (extendZero (closure U) ⇑(c • f.1)) (c • f.2.1 _) x.1
      rw [h]
      exact (hf.1 x).const_smul c,
    fun x ↦ by
      have h : extendZero (closure U) ⇑(c • f.2.1) = c • extendZero (closure U) f.2.1 :=
        extendZero_smul _ c f.2.1
      change HasFDerivAt (extendZero (closure U) ⇑(c • f.2.1)) (c • f.2.2 _) x.1
      rw [h]
      exact (hf.2.1 x).const_smul c,
    fun z hz ↦ by
      change γ z * (c • f.1 _) + (c • f.2.1 _) (β z) = 0
      rw [_root_.smul_apply, smul_eq_mul, smul_eq_mul]
      linear_combination c * hf.2.2 z hz⟩

/-- The Banach space of `C^{2,α}(Ū)` functions with `γ u + Du · β = 0` on `∂U`. -/
@[expose] def ObliqueC2AlphaSpace (α : ℝ≥0) {U : Set E} (_hU : IsOpen U) (γ : E → ℝ)
    (β : E → E) : Type _ :=
  obliqueSubmodule α U γ β

namespace ObliqueC2AlphaSpace

variable {α : ℝ≥0} {U : Set E} {hU : IsOpen U} {γ : E → ℝ} {β : E → E}

instance instNormedAddCommGroup : NormedAddCommGroup (ObliqueC2AlphaSpace α hU γ β) := by
  unfold ObliqueC2AlphaSpace
  infer_instance

instance instNormedSpace : NormedSpace ℝ (ObliqueC2AlphaSpace α hU γ β) := by
  unfold ObliqueC2AlphaSpace
  infer_instance

/-- Values on `Ū`. -/
def value (u : ObliqueC2AlphaSpace α hU γ β) : closure U →ᵇ ℝ := u.1.1

/-- Gradient field on `Ū`. -/
def grad (u : ObliqueC2AlphaSpace α hU γ β) : closure U →ᵇ (E →L[ℝ] ℝ) := u.1.2.1

/-- Second derivative field on `U`. -/
def hess (u : ObliqueC2AlphaSpace α hU γ β) : HolderSpace α U (E →L[ℝ] E →L[ℝ] ℝ) := u.1.2.2

/-- The function `u` (zero outside `Ū`). -/
def toFun (u : ObliqueC2AlphaSpace α hU γ β) : E → ℝ := extendZero (closure U) u.value

/-- The gradient extension `Du` (zero outside `Ū`). -/
def gradExt (u : ObliqueC2AlphaSpace α hU γ β) : E → E →L[ℝ] ℝ :=
  extendZero (closure U) u.grad

@[simp] theorem hess_add (u v : ObliqueC2AlphaSpace α hU γ β) : (u + v).hess = u.hess + v.hess := by
  rfl

@[simp] theorem hess_smul (c : ℝ) (u : ObliqueC2AlphaSpace α hU γ β) :
    (c • u).hess = c • u.hess := by
  rfl

theorem norm_eq_max (u : ObliqueC2AlphaSpace α hU γ β) :
    ‖u‖ = max ‖u.value‖ (max ‖u.grad‖ ‖u.hess‖) := by
  change ‖(u.1 : ObliqueJet α U)‖ = max ‖u.1.1‖ (max ‖u.1.2.1‖ ‖u.1.2.2‖)
  rw [Prod.norm_def, Prod.norm_def]

theorem toFun_apply (u : ObliqueC2AlphaSpace α hU γ β) {x : E} (hx : x ∈ closure U) :
    u.toFun x = u.value ⟨x, hx⟩ :=
  extendZero_of_mem _ hx

theorem toFun_add (u v : ObliqueC2AlphaSpace α hU γ β) : (u + v).toFun = u.toFun + v.toFun := by
  funext x
  by_cases hx : x ∈ closure U
  · rw [Pi.add_apply, toFun_apply _ hx, toFun_apply _ hx, toFun_apply _ hx]; rfl
  · simp [toFun, extendZero_of_notMem _ hx]

theorem toFun_smul (c : ℝ) (u : ObliqueC2AlphaSpace α hU γ β) :
    (c • u).toFun = c • u.toFun := by
  funext x
  by_cases hx : x ∈ closure U
  · rw [Pi.smul_apply, toFun_apply _ hx, toFun_apply _ hx]; rfl
  · simp [toFun, extendZero_of_notMem _ hx]

theorem toFun_sub (u v : ObliqueC2AlphaSpace α hU γ β) : (u - v).toFun = u.toFun - v.toFun := by
  funext x
  by_cases hx : x ∈ closure U
  · rw [Pi.sub_apply, toFun_apply _ hx, toFun_apply _ hx, toFun_apply _ hx]; rfl
  · simp [toFun, extendZero_of_notMem _ hx]

theorem gradExt_apply (u : ObliqueC2AlphaSpace α hU γ β) {x : E} (hx : x ∈ closure U) :
    u.gradExt x = u.grad ⟨x, hx⟩ :=
  extendZero_of_mem _ hx

theorem gradExt_add (u v : ObliqueC2AlphaSpace α hU γ β) :
    (u + v).gradExt = u.gradExt + v.gradExt := by
  funext x
  by_cases hx : x ∈ closure U
  · rw [Pi.add_apply, gradExt_apply _ hx, gradExt_apply _ hx, gradExt_apply _ hx]; rfl
  · simp [gradExt, extendZero_of_notMem _ hx]

theorem gradExt_smul (c : ℝ) (u : ObliqueC2AlphaSpace α hU γ β) :
    (c • u).gradExt = c • u.gradExt := by
  funext x
  by_cases hx : x ∈ closure U
  · rw [Pi.smul_apply, gradExt_apply _ hx, gradExt_apply _ hx]; rfl
  · simp [gradExt, extendZero_of_notMem _ hx]

theorem hasFDerivAt_gradExt (u : ObliqueC2AlphaSpace α hU γ β) {x : E} (hx : x ∈ U) :
    HasFDerivAt u.gradExt (u.hess ⟨x, hx⟩) x :=
  u.2.2.1 ⟨x, hx⟩

theorem hasFDerivAt (u : ObliqueC2AlphaSpace α hU γ β) {x : E} (hx : x ∈ U) :
    HasFDerivAt u.toFun (u.gradExt x) x := by
  rw [u.gradExt_apply (subset_closure hx)]
  exact u.2.1 ⟨x, hx⟩

theorem fderiv_eq (u : ObliqueC2AlphaSpace α hU γ β) {x : E} (hx : x ∈ U) :
    fderiv ℝ u.toFun x = u.gradExt x :=
  (u.hasFDerivAt hx).fderiv

theorem hasFDerivAt_fderiv (u : ObliqueC2AlphaSpace α hU γ β) {x : E} (hx : x ∈ U) :
    HasFDerivAt (fderiv ℝ u.toFun) (u.hess ⟨x, hx⟩) x := by
  have hev : fderiv ℝ u.toFun =ᶠ[𝓝 x] u.gradExt :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ u.fderiv_eq hy
  exact (u.2.2.1 ⟨x, hx⟩).congr_of_eventuallyEq hev

theorem fderiv_fderiv_eq (u : ObliqueC2AlphaSpace α hU γ β) {x : E} (hx : x ∈ U) :
    fderiv ℝ (fderiv ℝ u.toFun) x = u.hess ⟨x, hx⟩ :=
  (u.hasFDerivAt_fderiv hx).fderiv

theorem continuousOn_toFun (u : ObliqueC2AlphaSpace α hU γ β) :
    ContinuousOn u.toFun (closure U) := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert u.value.continuous using 1
  funext x
  exact u.toFun_apply x.2

theorem continuousOn_gradExt (u : ObliqueC2AlphaSpace α hU γ β) :
    ContinuousOn u.gradExt (closure U) := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert u.grad.continuous using 1
  funext x
  exact u.gradExt_apply x.2

theorem eqOn_gradExt_fderiv (u : ObliqueC2AlphaSpace α hU γ β) :
    EqOn u.gradExt (fderiv ℝ u.toFun) U :=
  fun _ hx ↦ (u.fderiv_eq hx).symm

theorem contDiffOn_two (u : ObliqueC2AlphaSpace α hU γ β) : ContDiffOn ℝ 2 u.toFun U := by
  rw [← one_add_one_eq_two, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun x hx ↦ (u.hasFDerivAt hx).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun x hx ↦ (u.hasFDerivAt_fderiv hx).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [Nat.cast_zero, contDiffOn_zero, continuousOn_iff_continuous_domRestrict]
  convert u.hess.continuous using 1
  funext x
  exact u.fderiv_fderiv_eq x.2

theorem boundary (u : ObliqueC2AlphaSpace α hU γ β) {z : E} (hz : z ∈ frontier U) :
    γ z * u.toFun z + u.gradExt z (β z) = 0 := by
  rw [u.toFun_apply (frontier_subset_closure hz), u.gradExt_apply (frontier_subset_closure hz)]
  exact u.2.2.2 z hz

theorem abs_le_norm (u : ObliqueC2AlphaSpace α hU γ β) {x : E} (hx : x ∈ closure U) :
    |u.toFun x| ≤ ‖u‖ := by
  rw [u.toFun_apply hx, ← Real.norm_eq_abs, norm_eq_max]
  exact (u.value.norm_coe_le_norm ⟨x, hx⟩).trans (le_max_left _ _)

theorem norm_gradExt_le_norm (u : ObliqueC2AlphaSpace α hU γ β) {x : E} (hx : x ∈ closure U) :
    ‖u.gradExt x‖ ≤ ‖u‖ := by
  rw [u.gradExt_apply hx, norm_eq_max]
  exact (u.grad.norm_coe_le_norm ⟨x, hx⟩).trans ((le_max_left _ _).trans (le_max_right _ _))

theorem norm_fderiv_le_norm (u : ObliqueC2AlphaSpace α hU γ β) {x : E} (hx : x ∈ U) :
    ‖fderiv ℝ u.toFun x‖ ≤ ‖u‖ := by
  rw [u.fderiv_eq hx]
  exact u.norm_gradExt_le_norm (subset_closure hx)

theorem norm_hess_le (u : ObliqueC2AlphaSpace α hU γ β) : ‖u.hess‖ ≤ ‖u‖ := by
  rw [norm_eq_max]; exact (le_max_right _ _).trans (le_max_right _ _)

theorem norm_iteratedFDeriv_two_le_norm (u : ObliqueC2AlphaSpace α hU γ β) {x : E}
    (hx : x ∈ U) : ‖iteratedFDeriv ℝ 2 u.toFun x‖ ≤ ‖u‖ := by
  rw [← LinearIsometryEquiv.norm_map (continuousMultilinearCurryFin2 ℝ E ℝ),
    continuousMultilinearCurryFin2_iteratedFDeriv_two, u.fderiv_fderiv_eq hx]
  exact (u.hess.norm_apply_le ⟨x, hx⟩).trans u.norm_hess_le

theorem holderOnWith_iteratedFDeriv_two (u : ObliqueC2AlphaSpace α hU γ β) :
    HolderOnWith ‖u.hess‖₊ α (iteratedFDeriv ℝ 2 u.toFun) U := by
  rw [← holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two]
  intro x hx y hy
  rw [u.fderiv_fderiv_eq hx, u.fderiv_fderiv_eq hy]
  exact u.hess.holderWith_nnnorm ⟨x, hx⟩ ⟨y, hy⟩

/-- An element of `ObliqueC2AlphaSpace` from classical data: `u ∈ C(Ū) ∩ C²(U)` with gradient
extension `Du ∈ C(Ū)`, bounds `M₀, M₁, M₂` on `|u|`, `‖Du‖`, `‖D²u‖`, `D²u` `(K, α)`-Hölder,
and `γ u + Du · β = 0` on `∂U`. -/
def mk' (hα : 0 < α) {u : E → ℝ} {Du : E → E →L[ℝ] ℝ}
    (hu : ContinuousOn u (closure U)) (hu2 : ContDiffOn ℝ 2 u U)
    (hDu : ContinuousOn Du (closure U)) (hDuEq : EqOn Du (fderiv ℝ u) U)
    {M₀ M₁ M₂ : ℝ} {K : ℝ≥0}
    (hb0 : ∀ x ∈ closure U, |u x| ≤ M₀) (hb1 : ∀ x ∈ closure U, ‖Du x‖ ≤ M₁)
    (hb2 : ∀ x ∈ U, ‖iteratedFDeriv ℝ 2 u x‖ ≤ M₂)
    (hH2 : HolderOnWith K α (iteratedFDeriv ℝ 2 u) U)
    (hbd : ∀ z ∈ frontier U, γ z * u z + Du z (β z) = 0) :
    ObliqueC2AlphaSpace α hU γ β :=
  let val : closure U →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x : closure U ↦ u x.1)
      (continuousOn_iff_continuous_domRestrict.mp hu) M₀
      (fun x ↦ by rw [Real.norm_eq_abs]; exact hb0 x.1 x.2)
  let gr : closure U →ᵇ (E →L[ℝ] ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x : closure U ↦ Du x.1)
      (continuousOn_iff_continuous_domRestrict.mp hDu) M₁ (fun x ↦ hb1 x.1 x.2)
  have hb2' : ∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ M₂ := fun x hx ↦ by
    rw [← continuousMultilinearCurryFin2_iteratedFDeriv_two, LinearIsometryEquiv.norm_map]
    exact hb2 x hx
  have hH2' : HolderOnWith K α (fderiv ℝ (fderiv ℝ u)) U :=
    (holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two u).mpr hH2
  have hval : ∀ x ∈ closure U, extendZero (closure U) val x = u x := fun x hx ↦ by
    rw [extendZero_of_mem _ hx]; rfl
  have hgr : ∀ x ∈ closure U, extendZero (closure U) gr x = Du x := fun x hx ↦ by
    rw [extendZero_of_mem _ hx]; rfl
  ⟨(val, gr, holderSpaceOfHolderOnWith hα (fderiv ℝ (fderiv ℝ u)) hb2' hH2'),
    fun x ↦ by
      have hev : u =ᶠ[𝓝 x.1] extendZero (closure U) val :=
        Filter.eventually_of_mem (hU.mem_nhds x.2) fun y hy ↦ (hval y (subset_closure hy)).symm
      change HasFDerivAt _ (Du x.1) x.1
      rw [hDuEq x.2]
      exact ((hu2.contDiffAt (hU.mem_nhds x.2)).differentiableAt
        two_ne_zero).hasFDerivAt.congr_of_eventuallyEq hev.symm,
    fun x ↦ by
      have hev : fderiv ℝ u =ᶠ[𝓝 x.1] extendZero (closure U) gr :=
        Filter.eventually_of_mem (hU.mem_nhds x.2) fun y hy ↦ by
          rw [hgr y (subset_closure hy), hDuEq hy]
      rw [show holderSpaceOfHolderOnWith hα (fderiv ℝ (fderiv ℝ u)) hb2' hH2' ⟨x.1, x.2⟩ =
        fderiv ℝ (fderiv ℝ u) x.1 from holderSpaceOfHolderOnWith_apply hα _ hb2' hH2' _]
      exact (((hu2.fderiv_of_isOpen hU (m := 1) le_rfl).contDiffAt
        (hU.mem_nhds x.2)).differentiableAt one_ne_zero).hasFDerivAt.congr_of_eventuallyEq
          hev.symm,
    fun z hz ↦ hbd z hz⟩

theorem mk'_toFun (hα : 0 < α) {u : E → ℝ} {Du : E → E →L[ℝ] ℝ}
    (hu : ContinuousOn u (closure U)) (hu2 : ContDiffOn ℝ 2 u U)
    (hDu : ContinuousOn Du (closure U)) (hDuEq : EqOn Du (fderiv ℝ u) U)
    {M₀ M₁ M₂ : ℝ} {K : ℝ≥0}
    (hb0 : ∀ x ∈ closure U, |u x| ≤ M₀) (hb1 : ∀ x ∈ closure U, ‖Du x‖ ≤ M₁)
    (hb2 : ∀ x ∈ U, ‖iteratedFDeriv ℝ 2 u x‖ ≤ M₂)
    (hH2 : HolderOnWith K α (iteratedFDeriv ℝ 2 u) U)
    (hbd : ∀ z ∈ frontier U, γ z * u z + Du z (β z) = 0) {x : E} (hx : x ∈ closure U) :
    (mk' (hU := hU) hα hu hu2 hDu hDuEq hb0 hb1 hb2 hH2 hbd).toFun x = u x := by
  rw [toFun_apply _ hx]; rfl

theorem mk'_gradExt (hα : 0 < α) {u : E → ℝ} {Du : E → E →L[ℝ] ℝ}
    (hu : ContinuousOn u (closure U)) (hu2 : ContDiffOn ℝ 2 u U)
    (hDu : ContinuousOn Du (closure U)) (hDuEq : EqOn Du (fderiv ℝ u) U)
    {M₀ M₁ M₂ : ℝ} {K : ℝ≥0}
    (hb0 : ∀ x ∈ closure U, |u x| ≤ M₀) (hb1 : ∀ x ∈ closure U, ‖Du x‖ ≤ M₁)
    (hb2 : ∀ x ∈ U, ‖iteratedFDeriv ℝ 2 u x‖ ≤ M₂)
    (hH2 : HolderOnWith K α (iteratedFDeriv ℝ 2 u) U)
    (hbd : ∀ z ∈ frontier U, γ z * u z + Du z (β z) = 0) {x : E} (hx : x ∈ closure U) :
    (mk' (hU := hU) hα hu hu2 hDu hDuEq hb0 hb1 hb2 hH2 hbd).gradExt x = Du x := by
  rw [gradExt_apply _ hx]; rfl

/-- Completeness of `ObliqueC2AlphaSpace α hU γ β`. -/
instance instCompleteSpace : CompleteSpace (ObliqueC2AlphaSpace α hU γ β) := by
  unfold ObliqueC2AlphaSpace
  refine IsComplete.completeSpace_coe (IsClosed.isComplete ?_)
  have h1 : IsClosed {J : ObliqueJet α U | ∀ x : U,
      HasFDerivAt (extendZero (closure U) J.1) (J.2.1 ⟨x.1, subset_closure x.2⟩) x.1} :=
    (isClosed_setOf_hasFDerivAt (Y := ℝ) hU subset_closure subset_closure).preimage
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have h2 : IsClosed {J : ObliqueJet α U | ∀ x : U,
      HasFDerivAt (extendZero (closure U) J.2.1) (J.2.2 ⟨x.1, x.2⟩) x.1} := by
    let proj : ObliqueJet α U → (closure U →ᵇ (E →L[ℝ] ℝ)) × (U →ᵇ (E →L[ℝ] E →L[ℝ] ℝ)) :=
      fun J ↦ (J.2.1, HolderSpace.toBoundedContinuousFunctionCLM J.2.2)
    have hcont : Continuous proj :=
      (continuous_fst.comp continuous_snd).prodMk
        (HolderSpace.toBoundedContinuousFunctionCLM.continuous.comp
          (continuous_snd.comp continuous_snd))
    have heq : {J : ObliqueJet α U | ∀ x : U,
        HasFDerivAt (extendZero (closure U) J.2.1) (J.2.2 ⟨x.1, x.2⟩) x.1} =
        proj ⁻¹' {K | ∀ x : U, HasFDerivAt (extendZero (closure U) K.1) (K.2 ⟨x.1, x.2⟩) x.1} := by
      ext J
      simp only [mem_preimage, mem_ofPred_eq, proj,
        HolderSpace.toBoundedContinuousFunctionCLM_apply,
        HolderSpace.toBoundedContinuousFunction_apply]
    rw [heq]
    exact (isClosed_setOf_hasFDerivAt hU subset_closure subset_rfl).preimage hcont
  have h3 : IsClosed {J : ObliqueJet α U | ∀ z (hz : z ∈ frontier U),
      γ z * J.1 ⟨z, frontier_subset_closure hz⟩ +
        J.2.1 ⟨z, frontier_subset_closure hz⟩ (β z) = 0} := by
    simp only [ofPred_forall]
    refine isClosed_iInter fun z ↦ isClosed_iInter fun hz ↦ isClosed_eq ?_ continuous_const
    refine (continuous_const.mul ((BoundedContinuousFunction.evalCLM ℝ
      (⟨z, frontier_subset_closure hz⟩ : closure U)).continuous.comp continuous_fst)).add ?_
    exact (ContinuousLinearMap.apply ℝ ℝ (β z)).continuous.comp
      ((BoundedContinuousFunction.evalCLM ℝ (⟨z, frontier_subset_closure hz⟩ :
        closure U)).continuous.comp (continuous_fst.comp continuous_snd))
  exact h1.inter (h2.inter h3)

end ObliqueC2AlphaSpace

end ReactionDiffusionLib.ObliqueProblem.Thm631
