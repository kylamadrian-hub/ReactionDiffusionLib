/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.DirichletRemoval.HalfBall
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Affine.Convex
import TauCeti.Topology.MetricSpace.Holder

/-!
# Traces of the derivatives of the Dirichlet removal on the flat part

`exists_dirichletRemoval` gives `w` with `Δ w = f` on `B₁⁺ = B₁(0) ∩ {xₙ > 0}` and bounds on
`|w|, ‖Dw‖, ‖D²w‖` and the Hölder seminorm of `D²w` on `B₁⁺`. Here we extend `Dw` and `D²w`
continuously to `B₁ ∩ {xₙ ≥ 0}`, with the same bounds and the same Hölder bound there, and show
that the extensions are derivatives within `B₁ ∩ {xₙ ≥ 0}`: `w` has derivative `G₁`, and `G₁`
has derivative `L`, where `L x v u = G₂ x ![v, u]`. In particular the tangential derivatives of
`x' ↦ G₁ (ι x') b` on the flat part are given by `L` and bounded and Hölder by `C M`.

The extensions come from the uniform Hölder bounds on the convex set `B₁⁺`
(`HolderOnWith.extend_of_dense` on the subtype `B₁ ∩ {xₙ ≥ 0}`); the derivative statements come
from the mean value inequality on `B₁⁺` and passage to the limit.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.exists_dirichletRemoval_withTraces`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem

open Set Metric Filter Topology Asymptotics TauCeti.PDE
open scoped NNReal ENNReal Laplacian

namespace DirichletRemoval

section General

variable {X Y : Type*} [MetricSpace X] [EMetricSpace Y] [CompleteSpace Y]

/-- A Hölder function on `s` extends to a Hölder function on any `t` with `s ⊆ t ⊆ closure s`,
with the same constant and exponent. -/
theorem HolderOnWith.exists_extension_of_subset_closure {K r : ℝ≥0} {f : X → Y} {s t : Set X}
    (hst : s ⊆ t) (hts : t ⊆ closure s) (hf : HolderOnWith K r f s) :
    ∃ G : X → Y, HolderOnWith K r G t ∧ EqOn G f s := by
  classical
  set s' : Set t := {p | (p : X) ∈ s}
  have hd : Dense s' := by
    refine Subtype.dense_iff.2 (hts.trans (closure_mono fun x hx ↦ ?_))
    exact ⟨⟨x, hst hx⟩, hx, rfl⟩
  have hf' : HolderOnWith K r (fun p : t ↦ f p) s' := fun p hp q hq ↦ hf _ hp _ hq
  obtain ⟨g, hg, heq⟩ := hf'.extend_of_dense hd
  refine ⟨fun x ↦ if h : x ∈ t then g ⟨x, h⟩ else f x, fun x hx y hy ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [hx, hy, dite_true]
    exact hg ⟨x, hx⟩ ⟨y, hy⟩
  · simp only [hst hx, dite_true]
    exact (heq (show (⟨x, hst hx⟩ : t) ∈ s' from hx)).symm

end General

/-- An inequality between functions continuous on `t` passes from `s` to `t ⊆ closure s`. -/
theorem le_of_continuousOn_of_subset_closure {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hst : s ⊆ t) (hts : t ⊆ closure s) {a b : X → ℝ} (ha : ContinuousOn a t)
    (hb : ContinuousOn b t) (h : ∀ x ∈ s, a x ≤ b x) : ∀ x ∈ t, a x ≤ b x := by
  intro x hx
  have := mem_closure_iff_nhdsWithin_neBot.1 (hts hx)
  exact le_of_tendsto_of_tendsto (((ha x hx).mono hst).tendsto)
    (((hb x hx).mono hst).tendsto) (eventually_nhdsWithin_of_forall h)

section Deriv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Derivatives up to the boundary.** Let `f` have derivative `f'` on a convex set `s`, with
`f'` Hölder of positive exponent on `s`. If `F₀, F₁` are continuous on `t`, `s ⊆ t ⊆ closure s`,
and agree with `f, f'` on `s`, then `F₀` has derivative `F₁ x` within `t` at every `x ∈ t`. -/
theorem hasFDerivWithinAt_of_holderOnWith {s t : Set E} {f F₀ : E → F}
    {f' F₁ : E → E →L[ℝ] F} {K β : ℝ≥0} (hβ : 0 < β) (hs : Convex ℝ s) (hst : s ⊆ t)
    (hts : t ⊆ closure s) (hf : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hhol : HolderOnWith K β f' s) (hF₀ : ContinuousOn F₀ t) (hF₁ : ContinuousOn F₁ t)
    (h₀ : EqOn F₀ f s) (h₁ : EqOn F₁ f' s) :
    ∀ x ∈ t, HasFDerivWithinAt F₀ (F₁ x) t x := by
  -- the Taylor remainder bound on `s`
  have hmv : ∀ y ∈ s, ∀ z ∈ s,
      ‖F₀ z - F₀ y - F₁ y (z - y)‖ ≤ K * ‖z - y‖ ^ (β : ℝ) * ‖z - y‖ := by
    intro y hy z hz
    rw [h₀ hy, h₀ hz, h₁ hy]
    have hseg : segment ℝ y z ⊆ s := hs.segment_subset hy hz
    refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun ξ hξ ↦ (hf ξ (hseg hξ)).mono hseg) (fun ξ hξ ↦ ?_) (convex_segment y z)
      (left_mem_segment ℝ y z) (right_mem_segment ℝ y z)
    rw [← dist_eq_norm]
    have hd : dist ξ y ≤ ‖z - y‖ := by
      have := dist_add_dist_of_mem_segment hξ
      rw [← dist_eq_norm, dist_comm z y, dist_comm ξ y]
      linarith [dist_nonneg (x := ξ) (y := z)]
    calc dist (f' ξ) (f' y) ≤ K * dist ξ y ^ (β : ℝ) := hhol.dist_le (hseg hξ) hy
      _ ≤ K * ‖z - y‖ ^ (β : ℝ) := by gcongr
  have hcz : ∀ y ∈ t, ContinuousOn (fun z ↦ ‖F₀ z - F₀ y - F₁ y (z - y)‖) t := fun y _ ↦
    ((hF₀.sub continuousOn_const).sub ((F₁ y).continuous.comp_continuousOn
      (continuousOn_id.sub continuousOn_const))).norm
  have hbound : ∀ y z : E, ContinuousOn (fun z ↦ (K : ℝ) * ‖z - y‖ ^ (β : ℝ) * ‖z - y‖) t ∧
      ContinuousOn (fun y ↦ (K : ℝ) * ‖z - y‖ ^ (β : ℝ) * ‖z - y‖) t := fun y z ↦ by
    constructor <;>
    · refine Continuous.continuousOn ?_
      exact (continuous_const.mul ((by fun_prop : Continuous _).rpow_const
        fun _ ↦ Or.inr β.coe_nonneg)).mul (by fun_prop)
  -- pass to `t` in `z`, then in `y`
  have hmv₁ : ∀ y ∈ s, ∀ z ∈ t,
      ‖F₀ z - F₀ y - F₁ y (z - y)‖ ≤ K * ‖z - y‖ ^ (β : ℝ) * ‖z - y‖ := fun y hy ↦
    le_of_continuousOn_of_subset_closure hst hts (hcz y (hst hy)) (hbound y y).1 (hmv y hy)
  have hmv₂ : ∀ y ∈ t, ∀ z ∈ t,
      ‖F₀ z - F₀ y - F₁ y (z - y)‖ ≤ K * ‖z - y‖ ^ (β : ℝ) * ‖z - y‖ := by
    intro y hy z hz
    refine le_of_continuousOn_of_subset_closure hst hts (a := fun y ↦ ‖F₀ z - F₀ y - F₁ y (z - y)‖)
      ?_ (hbound z z).2 (fun y hy ↦ hmv₁ y hy z hz) y hy
    exact ((continuousOn_const.sub hF₀).sub (hF₁.clm_apply
      (continuousOn_const.sub continuousOn_id))).norm
  intro x hx
  refine HasFDerivWithinAt.of_isLittleO ?_
  have hO : (fun z ↦ F₀ z - F₀ x - F₁ x (z - x)) =O[𝓝[t] x]
      (fun z ↦ (K * ‖z - x‖ ^ (β : ℝ)) * ‖z - x‖) := by
    refine IsBigO.of_bound 1 (eventually_nhdsWithin_of_forall fun z hz ↦ ?_)
    rw [one_mul, Real.norm_of_nonneg (by positivity)]
    exact hmv₂ x hx z hz
  refine hO.trans_isLittleO ?_
  refine IsLittleO.of_norm_right ?_
  have hlim : Tendsto (fun z ↦ (K : ℝ) * ‖z - x‖ ^ (β : ℝ)) (𝓝[t] x) (𝓝 0) := by
    have hc : Continuous fun z ↦ (K : ℝ) * ‖z - x‖ ^ (β : ℝ) :=
      continuous_const.mul ((by fun_prop : Continuous _).rpow_const
        fun _ ↦ Or.inr β.coe_nonneg)
    have h := (hc.tendsto x).mono_left (nhdsWithin_le_nhds (s := t))
    rwa [sub_self, norm_zero, Real.zero_rpow (NNReal.coe_ne_zero.2 hβ.ne'), mul_zero] at h
  simpa using (isLittleO_one_iff ℝ).2 hlim |>.mul_isBigO (isBigO_refl (fun z ↦ ‖z - x‖) _)

end Deriv

/-- The linear isometry identifying `fderiv (fderiv w) x` with `iteratedFDeriv 2 w x`. -/
@[expose] def secondDerivEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E →L[ℝ] E →L[ℝ] ℝ) ≃ₗᵢ[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) ℝ :=
  (continuousMultilinearCurryFin1 ℝ E (E →L[ℝ] ℝ)).symm.trans
    (continuousMultilinearCurryRightEquiv' ℝ 1 E ℝ).symm

theorem secondDerivEquiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (v u : E) : secondDerivEquiv E B ![v, u] = B v u := by
  simp [secondDerivEquiv, continuousMultilinearCurryRightEquiv_symm_apply', Fin.init]

theorem iteratedFDeriv_two_eq_secondDerivEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (w : E → ℝ) (x : E) :
    iteratedFDeriv ℝ 2 w x = secondDerivEquiv E (fderiv ℝ (fderiv ℝ w) x) := by
  rw [iteratedFDeriv_succ_eq_comp_right]
  ext m
  simp [secondDerivEquiv, continuousMultilinearCurryRightEquiv_symm_apply']

end DirichletRemoval

open DirichletRemoval

/-- **Removing the right-hand side, with traces of the derivatives** (normal coordinate
`xₙ = x (Fin.last m)`, `0 < α < 1`). With the constant `C` of `exists_dirichletRemoval`
(same quantifier order), the function `w` given there has, besides its conclusions:
`|w| ≤ C M` on `B₁ ∩ {xₙ ≥ 0}`; extensions `G₁` of `Dw` and `G₂` of `D²w`, continuous on
`B₁ ∩ {xₙ ≥ 0}` and bounded by `C M` there, `G₂` being `α`-Hölder with constant `C M` there;
`w` has derivative `G₁ x` and `G₁` has derivative `L x` within `B₁ ∩ {xₙ ≥ 0}` at each of its
points, where `L x v u = G₂ x ![v, u]`, `L = D(Dw)` on `B₁⁺`, `‖L‖ ≤ C M` and `L` is
`α`-Hölder with constant `C M` on `B₁ ∩ {xₙ ≥ 0}`. -/
theorem exists_dirichletRemoval_withTraces {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {M : ℝ}, 0 ≤ M →
      (∀ x ∈ ball 0 1 ∩ {x | 0 < x (Fin.last m)}, |f x| ≤ M) →
      HolderOnWith M.toNNReal α f (ball 0 1 ∩ {x | 0 < x (Fin.last m)}) →
      ∃ w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
      ∃ G₁ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ,
      ∃ G₂ : EuclideanSpace ℝ (Fin (m + 1)) →
        ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin (m + 1))) ℝ,
      ∃ L : EuclideanSpace ℝ (Fin (m + 1)) →
        EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ,
        ContinuousOn w (closedBall 0 1 ∩ {x | 0 ≤ x (Fin.last m)}) ∧
        ContDiffOn ℝ 2 w (ball 0 1 ∩ {x | 0 < x (Fin.last m)}) ∧
        (∀ x ∈ ball 0 1 ∩ {x | 0 < x (Fin.last m)}, Δ w x = f x) ∧
        (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, x (Fin.last m) = 0 →
          w x = 0) ∧
        (∀ x ∈ ball 0 1 ∩ {x | 0 < x (Fin.last m)}, |w x| ≤ C * M ∧
          ‖fderiv ℝ w x‖ ≤ C * M ∧ ‖iteratedFDeriv ℝ 2 w x‖ ≤ C * M) ∧
        HolderOnWith (C * M).toNNReal α (iteratedFDeriv ℝ 2 w)
          (ball 0 1 ∩ {x | 0 < x (Fin.last m)}) ∧
        -- traces on `B₁ ∩ {xₙ ≥ 0}`
        ContinuousOn G₁ (ball 0 1 ∩ {x | 0 ≤ x (Fin.last m)}) ∧
        EqOn G₁ (fderiv ℝ w) (ball 0 1 ∩ {x | 0 < x (Fin.last m)}) ∧
        ContinuousOn G₂ (ball 0 1 ∩ {x | 0 ≤ x (Fin.last m)}) ∧
        EqOn G₂ (iteratedFDeriv ℝ 2 w) (ball 0 1 ∩ {x | 0 < x (Fin.last m)}) ∧
        (∀ x ∈ ball 0 1 ∩ {x | 0 ≤ x (Fin.last m)}, |w x| ≤ C * M ∧
          ‖G₁ x‖ ≤ C * M ∧ ‖G₂ x‖ ≤ C * M ∧ ‖L x‖ ≤ C * M) ∧
        HolderOnWith (C * M).toNNReal α G₂ (ball 0 1 ∩ {x | 0 ≤ x (Fin.last m)}) ∧
        HolderOnWith (C * M).toNNReal α L (ball 0 1 ∩ {x | 0 ≤ x (Fin.last m)}) ∧
        (∀ x v u, L x v u = G₂ x ![v, u]) ∧
        EqOn L (fderiv ℝ (fderiv ℝ w)) (ball 0 1 ∩ {x | 0 < x (Fin.last m)}) ∧
        (∀ x ∈ ball 0 1 ∩ {x | 0 ≤ x (Fin.last m)},
          HasFDerivWithinAt w (G₁ x) (ball 0 1 ∩ {x | 0 ≤ x (Fin.last m)}) x) ∧
        (∀ x ∈ ball 0 1 ∩ {x | 0 ≤ x (Fin.last m)},
          HasFDerivWithinAt G₁ (L x) (ball 0 1 ∩ {x | 0 ≤ x (Fin.last m)}) x) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_dirichletRemoval hα hα1 m
  refine ⟨C, hC_pos, fun {f M} hM hf_bdd hf_hol ↦ ?_⟩
  obtain ⟨w, hw_cont, hw_cd, hw_lap, hw_zero, hw_est, hw_hol⟩ := hC hM hf_bdd hf_hol
  set Up : Set (EuclideanSpace ℝ (Fin (m + 1))) := ball 0 1 ∩ {x | 0 < x (Fin.last m)} with hUp
  set Ucl : Set (EuclideanSpace ℝ (Fin (m + 1))) := ball 0 1 ∩ {x | 0 ≤ x (Fin.last m)}
    with hUcl
  set Ψ := secondDerivEquiv (EuclideanSpace ℝ (Fin (m + 1)))
  set K := (C * M).toNNReal
  have hCM : 0 ≤ C * M := mul_nonneg hC_pos.le hM
  have hK : (K : ℝ) = C * M := Real.coe_toNNReal _ hCM
  have hcoord : Continuous fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ x (Fin.last m) := by
    fun_prop
  have hUo : IsOpen Up := isOpen_ball.inter (isOpen_lt continuous_const hcoord)
  have hUc : Convex ℝ Up := (convex_ball 0 1).inter
    (convex_halfSpace_gt (EuclideanSpace.proj (Fin.last m)).toLinearMap.isLinear 0)
  have hsub : Up ⊆ Ucl := fun x hx ↦ ⟨hx.1, (show 0 < x (Fin.last m) from hx.2).le⟩
  have hcl : Ucl ⊆ closure Up := by
    intro x hx
    set e : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (Fin.last m) 1
    have ht : Tendsto (fun ε : ℝ ↦ x + ε • e) (𝓝[>] 0) (𝓝 x) := by
      have hc : Continuous fun ε : ℝ ↦ x + ε • e := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [ht.eventually (isOpen_ball.mem_nhds hx.1), self_mem_nhdsWithin]
      with ε h1 h2
    refine ⟨h1, ?_⟩
    have hx2 : 0 ≤ x (Fin.last m) := hx.2
    have h2' : 0 < ε := h2
    change 0 < (x + ε • e) (Fin.last m)
    simp [e]
    linarith
  have hcd : ∀ x ∈ Up, ContDiffAt ℝ 2 w x := fun x hx ↦ hw_cd.contDiffAt (hUo.mem_nhds hx)
  have hD1 : ∀ x ∈ Up, HasFDerivAt w (fderiv ℝ w x) x := fun x hx ↦
    ((hcd x hx).differentiableAt (by norm_num)).hasFDerivAt
  have hD2 : ∀ x ∈ Up, HasFDerivAt (fderiv ℝ w) (fderiv ℝ (fderiv ℝ w) x) x := fun x hx ↦
    (((hcd x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt
  have hΨ : ∀ x, iteratedFDeriv ℝ 2 w x = Ψ (fderiv ℝ (fderiv ℝ w) x) :=
    iteratedFDeriv_two_eq_secondDerivEquiv w
  -- Hölder bounds of `Dw` and `D(Dw)` on `B₁⁺`
  have hlip : HolderOnWith K 1 (fderiv ℝ w) Up := by
    refine LipschitzOnWith.holderOnWith (Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx ↦ (hD2 x hx).differentiableAt) (fun x hx ↦ ?_) hUc)
    rw [← NNReal.coe_le_coe, coe_nnNorm, hK, ← Ψ.norm_map, ← hΨ]
    exact (hw_est x hx).2.2
  have hhol2 : HolderOnWith K α (fderiv ℝ (fderiv ℝ w)) Up := fun x hx y hy ↦ by
    have := hw_hol x hx y hy
    rwa [hΨ, hΨ, Ψ.edist_map] at this
  obtain ⟨G₁, hG₁h, hG₁e⟩ := hlip.exists_extension_of_subset_closure hsub hcl
  obtain ⟨G₂, hG₂h, hG₂e⟩ := hw_hol.exists_extension_of_subset_closure hsub hcl
  have hG₁c : ContinuousOn G₁ Ucl := hG₁h.continuousOn one_pos
  have hG₂c : ContinuousOn G₂ Ucl := hG₂h.continuousOn hα
  set L := fun x ↦ Ψ.symm (G₂ x)
  have hLc : ContinuousOn L Ucl := Ψ.symm.continuous.comp_continuousOn hG₂c
  have hLe : EqOn L (fderiv ℝ (fderiv ℝ w)) Up := fun x hx ↦ by
    simp only [L, hG₂e hx, hΨ, LinearIsometryEquiv.symm_apply_apply]
  have hwc : ContinuousOn w Ucl := hw_cont.mono fun x hx ↦ ⟨ball_subset_closedBall hx.1, hx.2⟩
  have hbd : ∀ {a : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}, ContinuousOn a Ucl →
      (∀ x ∈ Up, a x ≤ C * M) → ∀ x ∈ Ucl, a x ≤ C * M := fun ha h ↦
    le_of_continuousOn_of_subset_closure hsub hcl ha continuousOn_const h
  have hG₂b : ∀ x ∈ Ucl, ‖G₂ x‖ ≤ C * M := hbd hG₂c.norm fun x hx ↦ by
    rw [hG₂e hx]; exact (hw_est x hx).2.2
  refine ⟨w, G₁, G₂, L, hw_cont, hw_cd, hw_lap, hw_zero, hw_est, hw_hol, hG₁c, hG₁e, hG₂c,
    hG₂e, fun x hx ↦ ⟨?_, ?_, hG₂b x hx, ?_⟩, hG₂h, ?_, fun x v u ↦ ?_, hLe, ?_, ?_⟩
  · exact hbd hwc.abs (fun x hx ↦ (hw_est x hx).1) x hx
  · exact hbd hG₁c.norm (fun x hx ↦ by rw [hG₁e hx]; exact (hw_est x hx).2.1) x hx
  · simpa only [L, LinearIsometryEquiv.norm_map] using hG₂b x hx
  · intro x hx y hy
    simpa only [L, LinearIsometryEquiv.edist_map] using hG₂h x hx y hy
  · simp only [L]
    rw [← secondDerivEquiv_apply, LinearIsometryEquiv.apply_symm_apply]
  · exact hasFDerivWithinAt_of_holderOnWith one_pos hUc hsub hcl
      (fun x hx ↦ (hD1 x hx).hasFDerivWithinAt) hlip hwc hG₁c (fun _ _ ↦ rfl) hG₁e
  · exact hasFDerivWithinAt_of_holderOnWith hα hUc hsub hcl
      (fun x hx ↦ (hD2 x hx).hasFDerivWithinAt) hhol2 hG₁c hLc hG₁e hLe

end ReactionDiffusionLib.ObliqueProblem
