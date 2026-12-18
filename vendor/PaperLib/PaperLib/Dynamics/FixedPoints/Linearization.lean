/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.FixedPoints.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Target Connected Components, Linear Equivalence Transfer, and Fréchet Linearization

This module develops the topological and differential-calculus properties of the axiomatic Brouwer
degree (`Dynamics.BrouwerDegreeTheory`):
1. **Target connected components**: path invariance, ball constancy, local constancy, and
   connected-component constancy of `y ↦ brouwerDegree f U y` on `(f '' frontier U)ᶜ` (with
   automatic closedness in `[ProperSpace E]`).
2. **Transfer across continuous linear equivalences**: pullback equivalence for
   `Dynamics.IsAdmissibleTriple` and induced
   `PaperLib.Dynamics.BrouwerDegreeTheory.ofContinuousLinearEquiv` along `e : E ≃L[ℝ] F`.
3. **Axiom sharpness and concrete `ℝ` examples**: non-admissibility of the zero degree, sharpness
   of disjoint additivity (`PaperLib.Dynamics.exists_brouwerDegree_ne_twice_left`), sharpness of
   `+1` normalization via `PaperLib.Dynamics.negBrouwerDegree`, and explicit shifted ball examples
   on `ℝ`.
4. **Homotopy continuation and Fréchet linearization**: continuation of solutions and zeros along
   admissible homotopies with nonzero initial degree, and quantitative zero isolation and Rouché
   linearization stability of `Dynamics.brouwerDegree` on small balls at zeros with coercive or
   invertible Fréchet derivatives.

## Main declarations

- `PaperLib.Dynamics.brouwerDegree_eq_of_joinedIn_compl_frontier`,
  `PaperLib.Dynamics.isLocallyConstant_brouwerDegree_compl_frontier`,
  `PaperLib.Dynamics.brouwerDegree_eq_of_mem_connectedComponentIn`:
  path invariance, local constancy, and connected-component invariance on `(f '' frontier U)ᶜ`.
- `PaperLib.Dynamics.IsAdmissibleTriple.preimage_continuousLinearEquiv`,
  `PaperLib.Dynamics.isBrouwerDegree_map_continuousLinearEquiv`,
  `PaperLib.Dynamics.BrouwerDegreeTheory.ofContinuousLinearEquiv`: pullback of admissible triples
  and transfer of `BrouwerDegreeTheory` along `E ≃L[ℝ] F`.
- `PaperLib.Dynamics.not_isBrouwerDegree_zero`,
  `PaperLib.Dynamics.exists_brouwerDegree_ne_twice_left`, `PaperLib.Dynamics.negBrouwerDegree`:
  sharpness witnesses for the Brouwer degree axioms.
- `PaperLib.Dynamics.exists_mem_eq_of_homotopy_brouwerDegree_ne_zero`,
  `PaperLib.Dynamics.exists_zero_of_homotopy_brouwerDegree_ne_zero`: homotopy continuation of
  solutions and zeros from nonzero initial Brouwer degree.
- `PaperLib.Dynamics.exists_pos_forall_mem_closedBall_ne_zero_of_hasFDerivAt`,
  `PaperLib.Dynamics.exists_pos_forall_mem_Ioo_brouwerDegree_ball_eq_linear_of_hasFDerivAt`,
`PaperLib.Dynamics.exists_pos_forall_mem_Ioo_brouwerDegree_ball_eq_linear_of_continuousLinearEquiv`
  (isolation and Rouché linearization stability at coercive and invertible Fréchet derivatives).
-/

public section

open Dynamics

namespace PaperLib.Dynamics

section TargetConnectedComponents

variable {E : Type*} [NormedAddCommGroup E]

/-- In a proper normed additive commutative group, the image of `frontier U` under a map continuous
on `closure U` is compact whenever `U` is bounded. -/
theorem isCompact_image_frontier_of_isBounded [ProperSpace E] {f : E → E} {U : Set E}
    (hU_bdd : Bornology.IsBounded U) (hf : ContinuousOn f (closure U)) :
    IsCompact (f '' frontier U) := by
  have h_fr_bdd : Bornology.IsBounded (frontier U) :=
    hU_bdd.closure.subset frontier_subset_closure
  have h_fr_comp : IsCompact (frontier U) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier h_fr_bdd
  exact h_fr_comp.image_of_continuousOn (hf.mono frontier_subset_closure)

/-- In a proper normed additive commutative group, the image of `frontier U` under a map continuous
on `closure U` is closed whenever `U` is bounded. -/
theorem isClosed_image_frontier_of_isBounded [ProperSpace E] {f : E → E} {U : Set E}
    (hU_bdd : Bornology.IsBounded U) (hf : ContinuousOn f (closure U)) :
    IsClosed (f '' frontier U) :=
  (isCompact_image_frontier_of_isBounded hU_bdd hf).isClosed

variable [NormedSpace ℝ E] [BrouwerDegreeTheory E]
variable {f : E → E} {U : Set E} {p q : E}

/-- Path invariance in the target complement: if `p` and `q` are joined by a continuous path in
`(f '' frontier U)ᶜ`, then `brouwerDegree f U q = brouwerDegree f U p`. -/
theorem brouwerDegree_eq_of_joinedIn_compl_frontier (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) (hf : ContinuousOn f (closure U))
    (hjoin : JoinedIn (f '' frontier U)ᶜ p q) :
    brouwerDegree f U q = brouwerDegree f U p := by
  let γ := hjoin.somePath
  let H : ℝ → E → E := fun _ ↦ f
  let y : ℝ → E := fun t ↦ γ (Set.projIcc 0 1 zero_le_one t)
  have hH : ContinuousOn (Function.uncurry H) (Set.Icc 0 1 ×ˢ closure U) :=
    hf.comp continuousOn_snd fun _ hq ↦ hq.2
  have hy_cont : Continuous y := γ.continuous.comp continuous_projIcc
  have h_fr : ∀ t ∈ Set.Icc (0 : ℝ) 1, y t ∉ H t '' frontier U := fun t _ ↦
    hjoin.somePath_mem (Set.projIcc 0 1 zero_le_one t)
  have h1 := brouwerDegree_homotopy_invariant_one hU_open hU_bdd hH hy_cont.continuousOn h_fr
  have hy0 : y 0 = p := by simp [y]
  have hy1 : y 1 = q := by simp [y]
  simpa [H, hy0, hy1] using h1

/-- Constancy of `brouwerDegree f U` on any open ball `Metric.ball p r` (`0 < r`) disjoint from
`f '' frontier U`. -/
theorem brouwerDegree_eq_on_ball_of_subset_compl_frontier (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) (hf : ContinuousOn f (closure U)) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball p r ⊆ (f '' frontier U)ᶜ) (hq : q ∈ Metric.ball p r) :
    brouwerDegree f U q = brouwerDegree f U p := by
  have hpc : IsPathConnected (Metric.ball p r) :=
    (convex_ball p r).isPathConnected ⟨p, Metric.mem_ball_self hr⟩
  have hjoin : JoinedIn (Metric.ball p r) p q :=
    hpc.joinedIn p (Metric.mem_ball_self hr) q hq
  exact brouwerDegree_eq_of_joinedIn_compl_frontier hU_open hU_bdd hf (hjoin.mono hball)

/-- When `f '' frontier U` is closed, the target-value map `y ↦ brouwerDegree f U y.1` on the
complement `↥(f '' frontier U)ᶜ` is locally constant. -/
theorem isLocallyConstant_brouwerDegree_compl_frontier_of_isClosed (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) (hf : ContinuousOn f (closure U))
    (hcl : IsClosed (f '' frontier U)) :
    IsLocallyConstant (fun y : ↥(f '' frontier U)ᶜ ↦ brouwerDegree f U y.1) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro y
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl y.1 y.2
  refine ⟨Subtype.val ⁻¹' Metric.ball y.1 r,
    Metric.isOpen_ball.preimage continuous_subtype_val,
    Metric.mem_ball_self hr, fun y' hy' ↦ ?_⟩
  exact brouwerDegree_eq_on_ball_of_subset_compl_frontier hU_open hU_bdd hf hr hball hy'

/-- When `f '' frontier U` is closed, `brouwerDegree f U` is constant on every connected component
of `(f '' frontier U)ᶜ`: if `q ∈ connectedComponentIn (f '' frontier U)ᶜ p`, then
`brouwerDegree f U q = brouwerDegree f U p`. -/
theorem brouwerDegree_eq_of_mem_connectedComponentIn_of_isClosed (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) (hf : ContinuousOn f (closure U))
    (hcl : IsClosed (f '' frontier U)) (hp : p ∈ (f '' frontier U)ᶜ)
    (hq : q ∈ connectedComponentIn (f '' frontier U)ᶜ p) :
    brouwerDegree f U q = brouwerDegree f U p := by
  have hloc := isLocallyConstant_brouwerDegree_compl_frontier_of_isClosed hU_open hU_bdd hf hcl
  rw [connectedComponentIn_eq_image hp] at hq
  rcases hq with ⟨q', hq', rfl⟩
  exact hloc.apply_eq_of_isPreconnected isPreconnected_connectedComponent hq'
    mem_connectedComponent

/-- In a proper real normed space `E`, the target-value map `y ↦ brouwerDegree f U y.1` on
`↥(f '' frontier U)ᶜ` is locally constant for every bounded open set `U` and map `f` continuous on
`closure U`. -/
theorem isLocallyConstant_brouwerDegree_compl_frontier [ProperSpace E] (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) (hf : ContinuousOn f (closure U)) :
    IsLocallyConstant (fun y : ↥(f '' frontier U)ᶜ ↦ brouwerDegree f U y.1) :=
  isLocallyConstant_brouwerDegree_compl_frontier_of_isClosed hU_open hU_bdd hf
    (isClosed_image_frontier_of_isBounded hU_bdd hf)

/-- In a proper real normed space `E`, `brouwerDegree f U` is constant on connected components of
`(f '' frontier U)ᶜ`: for any `p ∈ (f '' frontier U)ᶜ` and
`q ∈ connectedComponentIn (f '' frontier U)ᶜ p`, `brouwerDegree f U q = brouwerDegree f U p`. -/
theorem brouwerDegree_eq_of_mem_connectedComponentIn [ProperSpace E] (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) (hf : ContinuousOn f (closure U))
    (hp : p ∈ (f '' frontier U)ᶜ) (hq : q ∈ connectedComponentIn (f '' frontier U)ᶜ p) :
    brouwerDegree f U q = brouwerDegree f U p :=
  brouwerDegree_eq_of_mem_connectedComponentIn_of_isClosed hU_open hU_bdd hf
    (isClosed_image_frontier_of_isBounded hU_bdd hf) hp hq

end TargetConnectedComponents

section ContinuousLinearEquivTransfer

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Conjugating a map continuous on `closure U` by `e : E ≃L[ℝ] F` yields a map continuous on
`closure (e ⁻¹' U)`. -/
theorem continuousOn_conj_of_continuousLinearEquiv (e : E ≃L[ℝ] F) {f : F → F} {U : Set F}
    (hf : ContinuousOn f (closure U)) :
    ContinuousOn (e.symm ∘ f ∘ e) (closure (e ⁻¹' U)) := by
  have hcl : closure (e ⁻¹' U) = e ⁻¹' closure U := (e.toHomeomorph.preimage_closure U).symm
  rw [hcl]
  exact e.symm.continuous.comp_continuousOn (hf.comp e.continuous.continuousOn fun _ hx ↦ hx)

/-- Pulling back an admissible triple `(f, U, p)` on `F` along a continuous linear equivalence
`e : E ≃L[ℝ] F` yields an admissible triple `(e.symm ∘ f ∘ e, e ⁻¹' U, e.symm p)` on `E`. -/
theorem IsAdmissibleTriple.preimage_continuousLinearEquiv {f : F → F} {U : Set F} {p : F}
    (h : IsAdmissibleTriple f U p) (e : E ≃L[ℝ] F) :
    IsAdmissibleTriple (e.symm ∘ f ∘ e) (e ⁻¹' U) (e.symm p) := by
  rw [isAdmissibleTriple_iff]
  refine ⟨h.isOpen.preimage e.continuous, e.antilipschitzWith.isBounded_preimage h.isBounded,
    continuousOn_conj_of_continuousLinearEquiv e h.continuousOn, ?_⟩
  have hfr : frontier (e ⁻¹' U) = e ⁻¹' frontier U := (e.toHomeomorph.preimage_frontier U).symm
  rw [hfr]
  rintro ⟨x, hx, hEq⟩
  exact h.notMem_image_frontier ⟨e x, hx, by simpa [Function.comp_apply] using congrArg e hEq⟩

/-- A triple `(f, U, p)` on `F` is admissible if and only if its pullback along `e : E ≃L[ℝ] F` is
an admissible triple on `E`. -/
theorem isAdmissibleTriple_preimage_continuousLinearEquiv_iff {f : F → F} {U : Set F} {p : F}
    (e : E ≃L[ℝ] F) :
    IsAdmissibleTriple (e.symm ∘ f ∘ e) (e ⁻¹' U) (e.symm p) ↔ IsAdmissibleTriple f U p := by
  constructor
  · intro h
    have h' := IsAdmissibleTriple.preimage_continuousLinearEquiv h e.symm
    have hf : (e.symm.symm ∘ (e.symm ∘ f ∘ e) ∘ e.symm) = f := by ext y; simp
    have hU : e.symm ⁻¹' (e ⁻¹' U) = U := by ext y; simp
    have hp : e.symm.symm (e.symm p) = p := by simp
    rwa [hf, hU, hp] at h'
  · exact fun h ↦ IsAdmissibleTriple.preimage_continuousLinearEquiv h e

/-- Pulling back a degree function satisfying `IsBrouwerDegree` along `e : E ≃L[ℝ] F` yields a
degree function on `F` satisfying `IsBrouwerDegree`. -/
theorem isBrouwerDegree_map_continuousLinearEquiv {d : (E → E) → Set E → E → ℤ}
    (hd : IsBrouwerDegree d) (e : E ≃L[ℝ] F) :
    IsBrouwerDegree (fun f U p ↦ d (e.symm ∘ f ∘ e) (e ⁻¹' U) (e.symm p)) := by
  rw [isBrouwerDegree_iff] at hd ⊢
  have hcl_eq : ∀ s : Set F, closure (e ⁻¹' s) = e ⁻¹' closure s :=
    fun s ↦ (e.toHomeomorph.preimage_closure s).symm
  have hfr_eq : ∀ s : Set F, frontier (e ⁻¹' s) = e ⁻¹' frontier s :=
    fun s ↦ (e.toHomeomorph.preimage_frontier s).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f g U p hfg
    refine hd.1 fun x hx ↦ ?_
    rw [hcl_eq] at hx
    simp [Function.comp_apply, hfg hx]
  · intro f U p hU_open hU_bdd hf hp hdeg
    have h_adm : IsAdmissibleTriple (e.symm ∘ f ∘ e) (e ⁻¹' U) (e.symm p) :=
      IsAdmissibleTriple.preimage_continuousLinearEquiv
        ((isAdmissibleTriple_iff f U p).mpr ⟨hU_open, hU_bdd, hf, hp⟩) e
    rcases hd.2.1 h_adm.isOpen h_adm.isBounded h_adm.continuousOn h_adm.notMem_image_frontier hdeg
      with ⟨x, hx, hEq⟩
    exact ⟨e x, hx, by simpa [Function.comp_apply] using congrArg e hEq⟩
  · intro U p hU_open hU_bdd hp
    have h_id : (e.symm ∘ (id : F → F) ∘ e) = id := by ext x; simp
    simpa [h_id] using hd.2.2.1 (hU_open.preimage e.continuous)
      (e.antilipschitzWith.isBounded_preimage hU_bdd) (by simpa using hp)
  · intro f U U₁ U₂ p hU_open hU_bdd hf hU₁_open hU₂_open hdisj hU₁U hU₂U hp
    refine hd.2.2.2.1 (hU_open.preimage e.continuous)
      (e.antilipschitzWith.isBounded_preimage hU_bdd)
      (continuousOn_conj_of_continuousLinearEquiv e hf)
      (hU₁_open.preimage e.continuous) (hU₂_open.preimage e.continuous)
      (hdisj.preimage e) (Set.preimage_mono hU₁U) (Set.preimage_mono hU₂U) ?_
    rw [hcl_eq]
    rintro ⟨x, ⟨hx_cl, hx_not_union⟩, hEq⟩
    exact hp ⟨e x, ⟨hx_cl, hx_not_union⟩, by simpa [Function.comp_apply] using congrArg e hEq⟩
  · intro H U y hU_open hU_bdd hH hy h_fr t ht
    let H' : ℝ → E → E := fun s x ↦ e.symm (H s (e x))
    let y' : ℝ → E := fun s ↦ e.symm (y s)
    have hH' : ContinuousOn (Function.uncurry H') (Set.Icc 0 1 ×ˢ closure (e ⁻¹' U)) := by
      rw [hcl_eq]
      have h_map : ContinuousOn (fun q : ℝ × E ↦ (q.1, e q.2))
          (Set.Icc 0 1 ×ˢ (e ⁻¹' closure U)) :=
        continuousOn_fst.prodMk
          (e.continuous.continuousOn.comp continuousOn_snd (Set.mapsTo_univ _ _))
      exact e.symm.continuous.comp_continuousOn (hH.comp h_map fun ⟨_, _⟩ ⟨hs, hx⟩ ↦ ⟨hs, hx⟩)
    have h_fr' : ∀ s ∈ Set.Icc 0 1, y' s ∉ H' s '' frontier (e ⁻¹' U) := fun s hs ↦ by
      rw [hfr_eq]; rintro ⟨x, hx, hEq⟩
      exact h_fr s hs ⟨e x, hx, by simpa [H', y'] using congrArg e hEq⟩
    exact hd.2.2.2.2 (hU_open.preimage e.continuous)
      (e.antilipschitzWith.isBounded_preimage hU_bdd) hH'
      (e.symm.continuous.comp_continuousOn hy) h_fr' t ht

namespace BrouwerDegreeTheory

variable [BrouwerDegreeTheory E]

/-- Transfer a `BrouwerDegreeTheory` structure from `E` to `F` across a continuous linear
equivalence `e : E ≃L[ℝ] F`. -/
@[expose, instance_reducible]
def ofContinuousLinearEquiv (e : E ≃L[ℝ] F) : BrouwerDegreeTheory F :=
  Dynamics.BrouwerDegreeTheory.ofIsBrouwerDegree
    (fun f U p ↦ brouwerDegree (e.symm ∘ f ∘ e) (e ⁻¹' U) (e.symm p))
    (isBrouwerDegree_map_continuousLinearEquiv Dynamics.BrouwerDegreeTheory.isBrouwerDegree_deg e)

/-- Evaluating the Brouwer degree transferred along `e : E ≃L[ℝ] F` reduces to the degree of the
conjugated map `e.symm ∘ f ∘ e` on `e ⁻¹' U` at `e.symm p`. -/
@[simp]
theorem ofContinuousLinearEquiv_deg (e : E ≃L[ℝ] F) (f : F → F) (U : Set F) (p : F) :
    (ofContinuousLinearEquiv e).deg f U p =
      brouwerDegree (e.symm ∘ f ∘ e) (e ⁻¹' U) (e.symm p) := rfl

end BrouwerDegreeTheory

end ContinuousLinearEquivTransfer

section AxiomSharpness

variable {E : Type*} [NormedAddCommGroup E]

/-- The identically zero function `(f, U, p) ↦ 0` does not satisfy `IsBrouwerDegree`. -/
theorem not_isBrouwerDegree_zero :
    ¬ IsBrouwerDegree (fun (_ : E → E) (_ : Set E) (_ : E) ↦ (0 : ℤ)) := by
  rw [isBrouwerDegree_iff]
  intro h
  have h1 := h.2.2.1 Metric.isOpen_ball Metric.isBounded_ball
    (Metric.mem_ball_self (x := (0 : E)) zero_lt_one)
  norm_num at h1

variable [NormedSpace ℝ E] [BrouwerDegreeTheory E]

/-- Sharpness of domain additivity: on any nontrivial real normed space `E`, there exist a bounded
open set `U`, nonempty disjoint open subsets `U₁, U₂ ⊆ U`, and `p ∈ U` with
`p ∉ id '' (closure U \ (U₁ ∪ U₂))` such that
`brouwerDegree id U p ≠ brouwerDegree id U₁ p + brouwerDegree id U₁ p`. -/
theorem exists_brouwerDegree_ne_twice_left [Nontrivial E] :
    ∃ (U U₁ U₂ : Set E) (p : E),
      IsOpen U ∧ Bornology.IsBounded U ∧ IsOpen U₁ ∧ IsOpen U₂ ∧
      U₁.Nonempty ∧ U₂.Nonempty ∧ Disjoint U₁ U₂ ∧ U₁ ⊆ U ∧ U₂ ⊆ U ∧ p ∈ U ∧
      p ∉ (id : E → E) '' (closure U \ (U₁ ∪ U₂)) ∧
      brouwerDegree (id : E → E) U p ≠
        brouwerDegree (id : E → E) U₁ p + brouwerDegree (id : E → E) U₁ p := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hr : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let U₁ : Set E := Metric.ball ((3 : ℝ) • v) ‖v‖
  let U₂ : Set E := Metric.ball (0 : E) ‖v‖
  let U : Set E := U₁ ∪ U₂
  have hdisj : Disjoint U₁ U₂ := by
    refine Metric.ball_disjoint_ball ?_
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith
  have h0U : (0 : E) ∈ U := Or.inr (Metric.mem_ball_self hr)
  refine ⟨U, U₁, U₂, 0, Metric.isOpen_ball.union Metric.isOpen_ball,
    Metric.isBounded_ball.union Metric.isBounded_ball, Metric.isOpen_ball, Metric.isOpen_ball,
    ⟨(3 : ℝ) • v, Metric.mem_ball_self hr⟩, ⟨0, Metric.mem_ball_self hr⟩, hdisj,
    Set.subset_union_left, Set.subset_union_right, h0U, ?_, ?_⟩
  · rintro ⟨_, ⟨_, hx_not⟩, rfl⟩
    exact hx_not h0U
  · have hdegU : brouwerDegree (id : E → E) U 0 = 1 :=
      brouwerDegree_id (Metric.isOpen_ball.union Metric.isOpen_ball)
        (Metric.isBounded_ball.union Metric.isBounded_ball) h0U
    have h0_not_cl₁ : (0 : E) ∉ closure U₁ := by
      intro h0
      have hmem : (0 : E) ∈ Metric.closedBall ((3 : ℝ) • v) ‖v‖ :=
        Metric.closure_ball_subset_closedBall h0
      rw [Metric.mem_closedBall, dist_zero_left, norm_smul,
        Real.norm_of_nonneg (by positivity)] at hmem
      linarith
    have hdegU₁ : brouwerDegree (id : E → E) U₁ 0 = 0 :=
      brouwerDegree_eq_zero_of_notMem_image_closure Metric.isOpen_ball Metric.isBounded_ball
        continuousOn_id (by simpa using h0_not_cl₁)
    rw [hdegU, hdegU₁]
    decide

/-- The negated Brouwer degree `negBrouwerDegree f U p = -brouwerDegree f U p`. -/
@[expose]
def negBrouwerDegree (f : E → E) (U : Set E) (p : E) : ℤ :=
  -brouwerDegree f U p

/-- Definitional equality for `PaperLib.Dynamics.negBrouwerDegree`. -/
theorem negBrouwerDegree_def (f : E → E) (U : Set E) :
    negBrouwerDegree f U = fun p ↦ -brouwerDegree f U p := rfl

/-- Evaluation of `negBrouwerDegree f U p` as `-brouwerDegree f U p`. -/
@[simp, grind =]
theorem negBrouwerDegree_apply (f : E → E) (U : Set E) (p : E) :
    negBrouwerDegree f U p = -brouwerDegree f U p := rfl

/-- Closure congruence for `negBrouwerDegree`. -/
theorem negBrouwerDegree_congr_closure {f g : E → E} {U : Set E} {p : E}
    (hfg : Set.EqOn f g (closure U)) :
    negBrouwerDegree f U p = negBrouwerDegree g U p :=
  congrArg Neg.neg (brouwerDegree_congr_closure hfg)

/-- Kronecker solution property for `negBrouwerDegree`. -/
theorem mem_image_of_negBrouwerDegree_ne_zero {f : E → E} {U : Set E} {p : E}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U) (hf : ContinuousOn f (closure U))
    (hp : p ∉ f '' frontier U) (hdeg : negBrouwerDegree f U p ≠ 0) :
    p ∈ f '' U :=
  mem_image_of_brouwerDegree_ne_zero hU_open hU_bdd hf hp (neg_ne_zero.mp hdeg)

/-- Weakened `±1` normalization for `negBrouwerDegree`: on any bounded open set `U` containing `p`,
`negBrouwerDegree id U p = 1 ∨ negBrouwerDegree id U p = -1`. -/
theorem negBrouwerDegree_id_eq_one_or_neg_one {U : Set E} {p : E}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U) (hp : p ∈ U) :
    negBrouwerDegree id U p = 1 ∨ negBrouwerDegree id U p = -1 :=
  Or.inr (by simp [brouwerDegree_id hU_open hU_bdd hp])

/-- Domain additivity for `negBrouwerDegree`. -/
theorem negBrouwerDegree_add_of_disjoint {f : E → E} {U U₁ U₂ : Set E} {p : E}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U) (hf : ContinuousOn f (closure U))
    (hU₁_open : IsOpen U₁) (hU₂_open : IsOpen U₂) (hdisj : Disjoint U₁ U₂)
    (hU₁U : U₁ ⊆ U) (hU₂U : U₂ ⊆ U) (hp : p ∉ f '' (closure U \ (U₁ ∪ U₂))) :
    negBrouwerDegree f U p = negBrouwerDegree f U₁ p + negBrouwerDegree f U₂ p := by
  simp [brouwerDegree_add_of_disjoint hU_open hU_bdd hf hU₁_open hU₂_open hdisj hU₁U hU₂U hp,
    add_comm]

/-- Homotopy invariance for `negBrouwerDegree`. -/
theorem negBrouwerDegree_homotopy_invariant {H : ℝ → E → E} {U : Set E} {y : ℝ → E}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hH : ContinuousOn (Function.uncurry H) (Set.Icc 0 1 ×ˢ closure U))
    (hy : ContinuousOn y (Set.Icc 0 1)) (h_fr : ∀ t ∈ Set.Icc 0 1, y t ∉ H t '' frontier U)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    negBrouwerDegree (H t) U (y t) = negBrouwerDegree (H 0) U (y 0) :=
  congrArg Neg.neg (brouwerDegree_homotopy_invariant hU_open hU_bdd hH hy h_fr ht)

/-- Sharpness of `+1` normalization: `negBrouwerDegree` disagrees with `brouwerDegree` on
`(id, Metric.ball 0 1, 0)`. -/
theorem negBrouwerDegree_id_ne_brouwerDegree_id :
    negBrouwerDegree (id : E → E) (Metric.ball (0 : E) 1) 0 ≠
      brouwerDegree (id : E → E) (Metric.ball (0 : E) 1) 0 := by
  simp [brouwerDegree_id Metric.isOpen_ball Metric.isBounded_ball
    (Metric.mem_ball_self zero_lt_one)]

end AxiomSharpness

section Examples

private theorem admissibleLinearHomotopy_id_add_quarter_ball :
    AdmissibleLinearHomotopy (id : ℝ → ℝ) (fun x : ℝ ↦ x + 1 / 4) (Metric.ball (0 : ℝ) 1) 0 := by
  apply admissibleLinearHomotopy_of_norm_sub_lt_on_frontier Metric.isOpen_ball
    Metric.isBounded_ball continuousOn_id (by fun_prop)
  rw [frontier_ball (0 : ℝ) one_ne_zero]
  intro x hx
  rw [Metric.mem_sphere, dist_zero_right] at hx
  simpa [hx] using (by norm_num : |(1 / 4 : ℝ)| < 1)

example : IsAdmissibleTriple (fun x : ℝ ↦ x + 1 / 4) (Metric.ball (0 : ℝ) 1) 0 :=
  admissibleLinearHomotopy_id_add_quarter_ball.isAdmissibleTriple_right

example : IsAdmissiblePair (fun x : ℝ ↦ 2 * x + 1 / 2) (Metric.ball (0 : ℝ) 1) := by
  rw [isAdmissiblePair_iff]
  refine ⟨Metric.isOpen_ball, Metric.isBounded_ball, by fun_prop, ?_⟩
  rw [frontier_ball (0 : ℝ) one_ne_zero]
  rintro ⟨x, hx, hEq⟩
  rw [Metric.mem_sphere, dist_zero_right, Real.norm_eq_abs] at hx
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hx with rfl | rfl <;> linarith

example : ¬ IsAdmissiblePair (fun _ : ℝ ↦ (0 : ℝ)) (Metric.ball (0 : ℝ) 1) := by
  rw [isAdmissiblePair_iff_isAdmissibleTriple]
  exact not_isAdmissibleTriple_const_ball 0

example :
    ¬ AdmissibleLinearHomotopy (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ (0 : ℝ))
      (Metric.ball (0 : ℝ) 1) 0 :=
  fun h ↦ not_isAdmissibleTriple_const_ball 0 h.isAdmissibleTriple_left

example [BrouwerDegreeTheory ℝ] :
    brouwerDegree (fun x : ℝ ↦ x + 1 / 4) (Metric.ball (0 : ℝ) 1) 0 = 1 :=
  admissibleLinearHomotopy_id_add_quarter_ball.brouwerDegree_eq.trans
    (brouwerDegree_id Metric.isOpen_ball Metric.isBounded_ball (Metric.mem_ball_self zero_lt_one))

end Examples

section HomotopyContinuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [BrouwerDegreeTheory E]

/-- Homotopy continuation of solutions: if `(H, y)` is an admissible homotopy on a bounded open set
`V ⊆ E` with `brouwerDegree (H 0) V (y 0) ≠ 0`, then `H t x = y t` has a solution `x ∈ V` for every
`t ∈ Set.Icc 0 1`. -/
theorem exists_mem_eq_of_homotopy_brouwerDegree_ne_zero
    {H : ℝ → E → E} {V : Set E} {y : ℝ → E} (hV_open : IsOpen V) (hV_bdd : Bornology.IsBounded V)
    (hH : ContinuousOn (Function.uncurry H) (Set.Icc 0 1 ×ˢ closure V))
    (hy : ContinuousOn y (Set.Icc 0 1)) (h_front : ∀ t ∈ Set.Icc 0 1, y t ∉ H t '' frontier V)
    (hdeg : brouwerDegree (H 0) V (y 0) ≠ 0) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    ∃ x ∈ V, H t x = y t :=
  exists_mem_and_eq_of_brouwerDegree_ne_zero hV_open hV_bdd
    (hH.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx ↦ ⟨ht, hx⟩) (h_front t ht)
    (by rwa [brouwerDegree_homotopy_invariant hV_open hV_bdd hH hy h_front ht])

/-- Homotopy continuation of zeros when `(0 : E) ∉ H t '' frontier V` on `Set.Icc 0 1` and
`brouwerDegree (H 0) V 0 ≠ 0`. -/
theorem exists_zero_of_homotopy_brouwerDegree_ne_zero
    {H : ℝ → E → E} {V : Set E} (hV_open : IsOpen V) (hV_bdd : Bornology.IsBounded V)
    (hH : ContinuousOn (Function.uncurry H) (Set.Icc 0 1 ×ˢ closure V))
    (h_front : ∀ t ∈ Set.Icc 0 1, (0 : E) ∉ H t '' frontier V)
    (hdeg : brouwerDegree (H 0) V 0 ≠ 0) {t : ℝ} (ht : t ∈ Set.Icc 0 1) : ∃ x ∈ V, H t x = 0 :=
  exists_mem_eq_of_homotopy_brouwerDegree_ne_zero hV_open hV_bdd hH continuousOn_const h_front
    hdeg ht

end HomotopyContinuation

section FrechetLinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `f a = 0` and `HasFDerivAt f f' a` holds with coercive derivative `c * ‖v‖ ≤ ‖f' v‖`
(`0 < c`), then on a punctured closed ball around `a`, `‖f z - f' (z - a)‖ < ‖f' (z - a)‖` and
`f z ≠ 0`. -/
theorem exists_pos_forall_mem_closedBall_ne_zero_of_hasFDerivAt {f : E → E} {f' : E →L[ℝ] E}
    {a : E} {c : ℝ} (hc : 0 < c) (hfa : f a = 0) (hd : HasFDerivAt f f' a)
    (hf' : ∀ v, c * ‖v‖ ≤ ‖f' v‖) : ∃ r₀ > 0, ∀ z ∈ Metric.closedBall a r₀ \ {a},
      ‖f z - f' (z - a)‖ < ‖f' (z - a)‖ ∧ f z ≠ 0 := by
  rcases Metric.eventually_nhds_iff.mp (hd.isLittleO.bound (half_pos hc)) with ⟨δ, hδ_pos, hδ⟩
  refine ⟨δ / 2, half_pos hδ_pos, fun z ⟨hz_cl, hza⟩ ↦ ?_⟩
  have h_le : ‖f z - f' (z - a)‖ ≤ (c / 2) * ‖z - a‖ := by
    simpa [hfa] using hδ ((Metric.mem_closedBall.mp hz_cl).trans_lt (half_lt_self hδ_pos))
  have h_lt : ‖f z - f' (z - a)‖ < ‖f' (z - a)‖ := h_le.trans_lt
    ((mul_lt_mul_of_pos_right (half_lt_self hc) (norm_sub_pos_iff.mpr hza)).trans_le (hf' (z - a)))
  exact ⟨h_lt, fun hfz ↦ lt_irrefl _ (by rwa [hfz, zero_sub, norm_neg] at h_lt)⟩

/-- Linearization stability of `brouwerDegree` on small balls around a zero `f a = 0` with coercive
Fréchet derivative `c * ‖v‖ ≤ ‖f' v‖` (`0 < c`). -/
theorem exists_pos_forall_mem_Ioo_brouwerDegree_ball_eq_linear_of_hasFDerivAt
    [BrouwerDegreeTheory E] {f : E → E} {f' : E →L[ℝ] E} {D : Set E} {a : E} {c : ℝ}
    (hD : D ∈ nhds a) (hf : ContinuousOn f D) (hc : 0 < c) (hfa : f a = 0)
    (hd : HasFDerivAt f f' a) (hf' : ∀ v, c * ‖v‖ ≤ ‖f' v‖) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀, Metric.closedBall a r ⊆ D ∧
      (∀ z ∈ Metric.closedBall a r \ {a}, f z ≠ 0) ∧ brouwerDegree f (Metric.ball a r) 0 =
        brouwerDegree (fun z ↦ f' (z - a)) (Metric.ball a r) 0 := by
  obtain ⟨r₁, hr₁_pos, hr₁⟩ :=
    exists_pos_forall_mem_closedBall_ne_zero_of_hasFDerivAt hc hfa hd hf'
  rcases Metric.mem_nhds_iff.mp hD with ⟨δ, hδ_pos, hδ⟩
  refine ⟨min r₁ (δ / 2), lt_min hr₁_pos (half_pos hδ_pos), fun r ⟨hr_pos, hr_lt⟩ ↦ ?_⟩
  have h_sub_D : Metric.closedBall a r ⊆ D := (Metric.closedBall_subset_ball
    ((lt_of_lt_of_le hr_lt (min_le_right _ _)).trans (half_lt_self hδ_pos))).trans hδ
  have h_sub_r₁ : Metric.closedBall a r \ {a} ⊆ Metric.closedBall a r₁ \ {a} :=
    Set.sdiff_subset_sdiff_left (Metric.closedBall_subset_closedBall (hr_lt.le.trans
      (min_le_left _ _)))
  refine ⟨h_sub_D, fun z hz ↦ (hr₁ z (h_sub_r₁ hz)).2,
    brouwerDegree_eq_of_norm_sub_lt_on_frontier Metric.isOpen_ball Metric.isBounded_ball
      (f'.continuous.comp (continuous_id.sub continuous_const)).continuousOn
      (hf.mono (Metric.closure_ball_subset_closedBall.trans h_sub_D)) fun z hz ↦ ?_⟩
  simpa using (hr₁ z (h_sub_r₁ ⟨Metric.closure_ball_subset_closedBall hz.1, fun hza ↦
    hz.2 (by rw [Metric.isOpen_ball.interior_eq]
             exact Set.mem_singleton_iff.mp hza ▸ Metric.mem_ball_self hr_pos)⟩)).1

/-- Invertible Fréchet derivative at a zero `f a = 0` implies isolation of `a` and agreement of
`brouwerDegree` with its linearization `z ↦ f' (z - a)` on small balls around `a`. -/
theorem exists_pos_forall_mem_Ioo_brouwerDegree_ball_eq_linear_of_continuousLinearEquiv
    [BrouwerDegreeTheory E] {f : E → E} {f' : E ≃L[ℝ] E} {D : Set E} {a : E} (hD : D ∈ nhds a)
    (hf : ContinuousOn f D) (hfa : f a = 0) (hd : HasFDerivAt f (f' : E →L[ℝ] E) a) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀, Metric.closedBall a r ⊆ D ∧
      (∀ z ∈ Metric.closedBall a r \ {a}, f z ≠ 0) ∧ brouwerDegree f (Metric.ball a r) 0 =
        brouwerDegree (fun z ↦ f' (z - a)) (Metric.ball a r) 0 := by
  have hc_pos : 0 < ‖(f'.symm : E →L[ℝ] E)‖ + 1 := by positivity
  refine exists_pos_forall_mem_Ioo_brouwerDegree_ball_eq_linear_of_hasFDerivAt hD hf
    (inv_pos.mpr hc_pos) hfa hd fun v ↦ (inv_mul_le_iff₀ hc_pos).mpr ?_
  calc ‖v‖ = ‖f'.symm (f' v)‖ := by simp
    _ ≤ ‖(f'.symm : E →L[ℝ] E)‖ * ‖f' v‖ := ContinuousLinearMap.le_opNorm (f'.symm : E →L[ℝ] E) _
    _ ≤ (‖(f'.symm : E →L[ℝ] E)‖ + 1) * ‖f' v‖ := by gcongr; linarith

end FrechetLinearization

end PaperLib.Dynamics
