/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicNeumannAdmissible
public import ReactionDiffusionLib.LamLou.Ch02.FrequencyOp
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.HasW2pWeakDerivs
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakCalculus
import ReactionDiffusionLib.LamLou.Internal.Comparison.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-!
# Functions of the cone `𝕊₊` (internal)

Lam–Lou, §2.2.4 (p. 46): `ζ ∈ 𝕊₊` (`IsPeriodicNeumannAdmissible`). This file unpacks the
definition (`AdmData`) and records, for `X = (x, t) ∈ Ω × (0, 1)`:

* the spatial Hessian entries `hess ζ i j X = D_j D_i ζ(·, t)(x)`, continuous on `Ω × (0, 1)` and
  bounded there by the Lipschitz constant of `D_x ζ` (`AdmData.abs_hess_le`);
* each time slice `ζ(·, t)` lies in `W^{2,q}(Ω)` for every `q ≥ 1` with these classical
  derivatives (`AdmData.slice_hasW2p`; no Schauder theory, the Lipschitz gradient suffices);
* `L_τ ζ = τ ζ_t − Δζ − c ζ` in coordinates (`AdmData.frequencyOp_eq`);
* the Neumann condition in coordinates (`AdmData.neumann`).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Reg

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
open scoped NNReal ENNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- The data of a function `f ∈ 𝕊₊` with its time derivative `ft` and spatial derivative `Df`. -/
structure AdmData (Ω : Set E) (f ft : E × ℝ → ℝ) (Df : E × ℝ → E →L[ℝ] ℝ) : Prop where
  c21 : IsC21On (Ω ×ˢ Ioo 0 1) f
  cont : ContinuousOn f (closure Ω ×ˢ Icc 0 1)
  contT : ContinuousOn ft (closure Ω ×ˢ Icc 0 1)
  contD : ContinuousOn Df (closure Ω ×ˢ Icc 0 1)
  lip : ∃ K : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) 1, LipschitzOnWith K (fun x => Df (x, t)) (closure Ω)
  der : ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 1, HasDerivAt (fun s => f (X.1, s)) (ft X) X.2 ∧
    HasFDerivAt (fun y => f (y, X.2)) (Df X) X.1
  neu : ∀ X ∈ frontier Ω ×ˢ Icc (0 : ℝ) 1, Df X (-inwardUnitNormal Ω X.1) = 0
  per : ∀ x ∈ Ω, f (x, 0) = f (x, 1)
  pos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < f X

theorem exists_admData {Ω : Set E} {f : E × ℝ → ℝ} (h : IsPeriodicNeumannAdmissible Ω f) :
    ∃ ft Df, AdmData Ω f ft Df := by
  obtain ⟨h1, h2, ⟨ft, Df, h3, h4, h5, h6, h7⟩, h8, h9⟩ := h
  exact ⟨ft, Df, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

/-- The spatial Hessian entry `D_j D_i f(·, t)(x)` at `X = (x, t)`. -/
@[expose] def hess (f : E × ℝ → ℝ) (i j : Fin N) (X : E × ℝ) : ℝ :=
  fderiv ℝ (fderiv ℝ (fun y => f (y, X.2))) X.1 (EuclideanSpace.single j 1)
    (EuclideanSpace.single i 1)

namespace AdmData

variable {Ω : Set E} {f ft : E × ℝ → ℝ} {Df : E × ℝ → E →L[ℝ] ℝ}

theorem cyl_subset : Ω ×ˢ Ioo (0 : ℝ) 1 ⊆ closure Ω ×ˢ Icc 0 1 :=
  Set.prod_mono subset_closure Ioo_subset_Icc_self

theorem contDi (h : AdmData Ω f ft Df) (i : Fin N) :
    ContinuousOn (fun X => Df X (EuclideanSpace.single i 1)) (closure Ω ×ˢ Icc 0 1) :=
  h.contD.clm_apply continuousOn_const

/-- Near `x ∈ Ω`, the derivative of the slice is `Df(·, t)`. -/
theorem fderiv_eventuallyEq (h : AdmData Ω f ft Df) (hΩo : IsOpen Ω) {X : E × ℝ}
    (hX : X ∈ Ω ×ˢ Ioo (0 : ℝ) 1) :
    fderiv ℝ (fun y => f (y, X.2)) =ᶠ[𝓝 X.1] fun y => Df (y, X.2) := by
  filter_upwards [hΩo.mem_nhds hX.1] with y hy
  exact (h.der (y, X.2) ⟨hy, hX.2⟩).2.fderiv

/-- The slice `y ↦ Df(y, t)` is differentiable at `x`, with derivative the Hessian. -/
theorem hasFDerivAt_D (h : AdmData Ω f ft Df) (hΩo : IsOpen Ω) {X : E × ℝ}
    (hX : X ∈ Ω ×ˢ Ioo (0 : ℝ) 1) :
    HasFDerivAt (fun y => Df (y, X.2)) (fderiv ℝ (fderiv ℝ (fun y => f (y, X.2))) X.1) X.1 :=
  (h.c21.2.2.1 X hX).hasFDerivAt.congr_of_eventuallyEq (h.fderiv_eventuallyEq hΩo hX).symm

theorem hasLineDerivAt_Di (h : AdmData Ω f ft Df) (hΩo : IsOpen Ω) {X : E × ℝ}
    (hX : X ∈ Ω ×ˢ Ioo (0 : ℝ) 1) (i j : Fin N) :
    HasLineDerivAt ℝ (fun y => Df (y, X.2) (EuclideanSpace.single i 1)) (hess f i j X) X.1
      (EuclideanSpace.single j 1) := by
  have h1 := ((h.hasFDerivAt_D hΩo hX).clm_apply
    (hasFDerivAt_const (EuclideanSpace.single (𝕜 := ℝ) i 1) X.1)).hasLineDerivAt
    (EuclideanSpace.single j 1)
  simpa [hess] using h1

theorem continuousOn_hess (h : AdmData Ω f ft Df) (i j : Fin N) :
    ContinuousOn (hess f i j) (Ω ×ˢ Ioo 0 1) :=
  (h.c21.2.2.2.clm_apply continuousOn_const).clm_apply continuousOn_const

/-- **The Hessian is bounded** by the Lipschitz constant of `D_x f`. -/
theorem abs_hess_le (h : AdmData Ω f ft Df) (hΩo : IsOpen Ω) :
    ∃ K : ℝ, ∀ i j, ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 1, |hess f i j X| ≤ K := by
  obtain ⟨K, hK⟩ := h.lip
  refine ⟨K, fun i j X hX => ?_⟩
  have hH : ‖fderiv ℝ (fderiv ℝ (fun y => f (y, X.2))) X.1‖ ≤ K := by
    rw [(h.fderiv_eventuallyEq hΩo hX).fderiv_eq]
    exact norm_fderiv_le_of_lipschitzOn ℝ (mem_of_superset (hΩo.mem_nhds hX.1) subset_closure)
      (hK X.2 (Ioo_subset_Icc_self hX.2))
  have he : ∀ k : Fin N, ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := fun k =>
    EuclideanSpace.orthonormal_single.1 k
  rw [← Real.norm_eq_abs, hess]
  refine ((fderiv ℝ (fderiv ℝ (fun y => f (y, X.2))) X.1).le_opNorm₂ _ _).trans ?_
  rw [he, he, mul_one, mul_one]
  exact hH

/-- A function continuous on `Ω` and bounded is in `L^q(Ω)`. -/
theorem memLp_of_bdd {Ω : Set E} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {g : E → ℝ}
    (hg : ContinuousOn g Ω) {C : ℝ} (hC : ∀ x ∈ Ω, |g x| ≤ C) (q : ℝ≥0∞) :
    MemLp g q (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  exact MemLp.of_bound (hg.aestronglyMeasurable hΩo.measurableSet) C
    (ae_restrict_of_forall_mem hΩo.measurableSet fun x hx => by
      rw [Real.norm_eq_abs]; exact hC x hx)

/-- **Time slices are in `W^{2,q}(Ω)`.** -/
theorem slice_hasW2p (h : AdmData Ω f ft Df) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    HasW2pWeakDerivs Ω q (fun y => f (y, t)) (fun i y => Df (y, t) (EuclideanSpace.single i 1))
      (fun i j y => hess f i j (y, t)) := by
  have hmap : MapsTo (fun y : E => (y, t)) Ω (Ω ×ˢ Ioo (0 : ℝ) 1) := fun y hy => ⟨hy, ht⟩
  have hmapc : MapsTo (fun y : E => (y, t)) (closure Ω) (closure Ω ×ˢ Icc (0 : ℝ) 1) :=
    fun y hy => ⟨hy, Ioo_subset_Icc_self ht⟩
  have hcl : ∀ {g : E × ℝ → ℝ}, ContinuousOn g (closure Ω ×ˢ Icc 0 1) →
      ∃ C, ∀ x ∈ Ω, |g (x, t)| ≤ C := fun {g} hg => by
    obtain ⟨C, hC⟩ := (hΩb.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn hg
    exact ⟨C, fun x hx => by
      rw [← Real.norm_eq_abs]; exact hC _ (hmapc (subset_closure hx))⟩
  have hsl : ∀ {g : E × ℝ → ℝ}, ContinuousOn g (closure Ω ×ˢ Icc 0 1) →
      ContinuousOn (fun y => g (y, t)) Ω := fun hg =>
    (hg.comp (continuousOn_id.prodMk continuousOn_const) hmapc).mono subset_closure
  have hHs : ∀ i j, ContinuousOn (fun y => hess f i j (y, t)) Ω := fun i j =>
    (h.continuousOn_hess i j).comp (continuousOn_id.prodMk continuousOn_const) hmap
  obtain ⟨K, hK⟩ := h.abs_hess_le hΩo
  obtain ⟨C0, hC0⟩ := hcl h.cont
  refine PrincipalEigen.hasW2pWeakDerivs_of_hasWeakLineDerivOn hΩo hq
    (memLp_of_bdd hΩo hΩb (hsl h.cont) hC0 q) (fun i => ?_)
    (fun i j => memLp_of_bdd hΩo hΩb (hHs i j) (fun x hx => hK i j _ (hmap hx)) q)
    (fun i => ?_) (fun i j => ?_)
  · obtain ⟨C, hC⟩ := hcl (h.contDi i)
    exact memLp_of_bdd hΩo hΩb (hsl (h.contDi i)) hC q
  · refine hasWeakLineDerivOn_of_hasLineDerivAt
      ((hsl h.cont).locallyIntegrableOn hΩo.measurableSet)
      ((hsl (h.contDi i)).locallyIntegrableOn hΩo.measurableSet) fun x hx => ?_
    exact (h.der (x, t) (hmap hx)).2.hasLineDerivAt _
  · exact hasWeakLineDerivOn_of_hasLineDerivAt
      ((hsl (h.contDi i)).locallyIntegrableOn hΩo.measurableSet)
      ((hHs i j).locallyIntegrableOn hΩo.measurableSet) fun x hx =>
        h.hasLineDerivAt_Di hΩo (hmap hx) i j

/-- **`L_τ f` in coordinates** on `Ω × (0, 1)`. -/
theorem frequencyOp_eq (h : AdmData Ω f ft Df) (τ : ℝ) (c : E × ℝ → ℝ) {X : E × ℝ}
    (hX : X ∈ Ω ×ˢ Ioo (0 : ℝ) 1) :
    frequencyOp τ c f X = τ * ft X - ((∑ i, hess f i i X) + c X * f X) := by
  simp only [frequencyOp, nonDivergenceOp_def, (h.der X hX).1.deriv, Prod.mk.eta, hess]
  simp [Matrix.one_apply]

/-- **The Neumann condition in coordinates.** -/
theorem neumann (h : AdmData Ω f ft Df) {x : E} (hx : x ∈ frontier Ω) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ∑ i, inwardUnitNormal Ω x i * Df (x, t) (EuclideanSpace.single i 1) = 0 := by
  rw [Comparison.sum_mul_apply_single]
  have h1 := h.neu (x, t) ⟨hx, ht⟩
  rw [map_neg, neg_eq_zero] at h1
  exact h1

end AdmData

end ReactionDiffusionLib.LamLou.Internal.Ch02Reg

end
