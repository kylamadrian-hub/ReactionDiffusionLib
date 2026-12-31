/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Large.AdjAvg
import ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.GreenDual
import ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.GreenSpace
import ReactionDiffusionLib.LamLou.Internal.Ch02Large.TimeWeight

/-!
# The weighted energy identity of the adjoint and the gradient pairing (internal)

Lam–Lou, Remark 2.2.12 (p. 45); identities. Let
`φ > 0` solve `φ_t − d Δφ − c φ = ℓ φ` and `ψ > 0` solve `−ψ_t − d Δψ − c ψ = ℓ ψ` (periodic,
Neumann, `PerData`), `a = ⨍_Ω φ`, `b = ⨍_Ω ψ`, `ψ* = ψ − b`, `e = φ_t − a'`.

* `PerData.sub_tfun`: `u − g(t)` has `PerData` for `g` of class `C¹` on `[0, 1]`, `g(0) = g(1)`;
* `integral_tweight_dev`: `∫∫ w(t) (u − ⨍_Ω u) = 0`;
* `weighted_adj`: for a `C¹` periodic weight `W(t)`,
  `∫∫ (c + ℓ) W ψ ψ* = d ∫∫ W |∇ψ|² + ½ ∫∫ W' ψ*²` (test the adjoint equation with `W ψ*`);
* `grad_pair_eq`: `d ∫∫ ∇φ · ∇ψ = ∫∫ (c + ℓ) φ ψ* − ∫∫ ψ* e` (test the equation of `φ` with
  `ψ*`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.PerData.sub_tfun`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.integral_tweight_dev`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.weighted_adj`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.grad_pair_eq`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Large

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE TopologicalSpace
  ReactionDiffusionLib.LamLou.Internal.Ch02Reg ReactionDiffusionLib.LamLou.Internal.Ch02Adj2
open scoped ENNReal NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

attribute [local instance] volume_isAddHaarMeasure_prod

variable {Ω : Set E} {O : Opens (E × ℝ)} {u φ ψ : E × ℝ → ℝ} {Du Dφ Dψ : E × ℝ → E →L[ℝ] ℝ}
  {uxx φxx ψxx : Fin N → Fin N → E × ℝ → ℝ} {ut φt ψt : E × ℝ → ℝ}

/-- **`PerData` of `u − g(t)`** for `g` of class `C¹` on `[0, 1]` with `g(0) = g(1)`. -/
theorem PerData.sub_tfun (hu : PerData Ω O u Du uxx ut) {g g' : ℝ → ℝ}
    (hgc : ContinuousOn g (Icc 0 1)) (hg'c : ContinuousOn g' (Icc 0 1))
    (hg : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t) (hg01 : g 0 = g 1) :
    PerData Ω O (fun X => u X - g X.2) Du uxx (fun X => ut X - g' X.2) := by
  have hsub : (O : Set (E × ℝ)) ⊆ closure Ω ×ˢ Icc 0 1 := by
    rw [hu.hO]; exact prod_mono subset_closure Ioo_subset_Icc_self
  have hGc := PerData.continuousOn_tweight (Ω := Ω) hgc
  have hG'c := PerData.continuousOn_tweight (Ω := Ω) hg'c
  have hw : HasWeakLineDerivOn volume O (fun X : E × ℝ => g X.2) (fun X => g' X.2) (0, 1) := by
    refine hasWeakLineDerivOn_of_hasLineDerivAt
      ((hGc.mono hsub).locallyIntegrableOn O.isOpen.measurableSet)
      ((hG'c.mono hsub).locallyIntegrableOn O.isOpen.measurableSet) fun X hX => ?_
    rw [hu.hO] at hX
    exact hasLineDerivAt_time (W := fun X : E × ℝ => g X.2) (hg X.2 hX.2)
  have := hu.isFiniteMeasure
  exact ⟨hu.isOpen, hu.bdd, hu.hO, hu.cont.sub hGc, hu.contD,
    fun X hX => (hu.hasFDeriv X hX).sub_const (g X.2), hu.weak_xx, hu.memLp_xx, hu.weak_t.sub hw,
    hu.memLp_t.sub (memLp_two_of_contOn hu hG'c), fun x hx => by simp only [hu.per x hx, hg01],
    hu.neumann⟩

/-- `∫_Ω (u(·, t) − ⨍_Ω u(·, t)) = 0`. -/
theorem integral_slice_dev (hΩ : IsSmoothConnectedDomain Ω) {f : E × ℝ → ℝ}
    (hf : ContinuousOn f (closure Ω ×ˢ Icc 0 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∫ x in Ω, (f (x, t) - savg Ω f t) = 0 := by
  have hfin : volume Ω ≠ ∞ := hΩ.isBounded.measure_lt_top.ne
  have hi : IntegrableOn (fun x => f (x, t)) Ω :=
    ParamDependence.integrableOn_of_continuousOn_closure hΩ.isBounded
      (hf.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, ht⟩)
  rw [integral_sub hi (integrableOn_const hfin), setIntegral_const, smul_eq_mul,
    integral_eq_mul_savg hΩ, sub_self]

/-- **`∫∫ w(t) (u − ⨍_Ω u) = 0`** for `w` continuous on `[0, 1]`. -/
theorem integral_tweight_dev (hΩ : IsSmoothConnectedDomain Ω) {f : E × ℝ → ℝ}
    (hf : ContinuousOn f (closure Ω ×ˢ Icc 0 1)) {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1)) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, w X.2 * (f X - savg Ω f X.2) = 0 := by
  have hwc := PerData.continuousOn_tweight (Ω := Ω) hw
  have hdc := continuousOn_dev hΩ.isOpen hΩ.isBounded hf
  rw [integral_tweight_mul (integrableOn_cyl_of_continuousOn hΩ.isBounded (hwc.mul hdc))]
  have e : ∀ t ∈ uIcc (0 : ℝ) 1, w t * ∫ x in Ω, (f (x, t) - savg Ω f (x, t).2) = 0 :=
    fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      simp only [integral_slice_dev hΩ hf ht, mul_zero]
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_zero]

section Adjoint

variable (hΩ : IsSmoothConnectedDomain Ω) (hψ : PerData Ω O ψ Dψ ψxx ψt)
  (hpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < ψ X) {c : E × ℝ → ℝ}
  (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) {d ℓ : ℝ}
  (heq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
    -ψt X - ∑ i, d * ψxx i i X - c X * ψ X = ℓ * ψ X)
include hΩ hψ hpos hcc heq

/-- **The weighted energy identity of the adjoint**: for `W` of class `C¹` on `[0, 1]` with
`W(0) = W(1)`, `∫∫ (c + ℓ) W ψ ψ* = d ∫∫ W |∇ψ|² + ½ ∫∫ W' ψ*²`, `ψ* = ψ − b`. -/
theorem weighted_adj {W W' : ℝ → ℝ} (hWc : ContinuousOn W (Icc 0 1))
    (hW'c : ContinuousOn W' (Icc 0 1)) (hW : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt W (W' t) t)
    (hW01 : W 0 = W 1) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X + ℓ) * W X.2 * ψ X * (ψ X - savg Ω ψ X.2) =
      d * (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
          W X.2 * ∑ i, (Dψ X (EuclideanSpace.single i 1)) ^ 2) +
        1 / 2 * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, W' X.2 * (ψ X - savg Ω ψ X.2) ^ 2 := by
  have hΩb := hψ.bdd
  set b := savg Ω ψ with hb
  set b' : ℝ → ℝ := fun t => -sder Ω c ℓ ψ t with hb'
  have hbc : ContinuousOn b (Icc 0 1) := continuousOn_savg hψ.isOpen hΩb hψ.cont
  have hb'c : ContinuousOn b' (Icc 0 1) := (continuousOn_sder hψ hcc ℓ).neg
  have hS := PerData.sub_tfun hψ hbc hb'c (adj_savg_hasDerivAt hΩ hψ hpos hcc heq)
    (savg_zero_eq_one hψ)
  set ψs : E × ℝ → ℝ := fun X => ψ X - b X.2 with hψs
  have hWc' := PerData.continuousOn_tweight (Ω := Ω) hWc
  have hW'c' := PerData.continuousOn_tweight (Ω := Ω) hW'c
  have hb'c' := PerData.continuousOn_tweight (Ω := Ω) hb'c
  have hψsc : ContinuousOn ψs (closure Ω ×ˢ Icc 0 1) := hS.cont
  have h1 := PerData.integral_tweight_pair hS hS hWc hW'c hW hW01
  have iA : IntegrableOn (fun X => W X.2 * ψs X * ψt X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_contOn_mul hψ (hWc'.mul hψsc) hψ.memLp_t
  have iB : IntegrableOn (fun X => W X.2 * b' X.2 * ψs X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hΩb ((hWc'.mul hb'c').mul hψsc)
  have iC : IntegrableOn (fun X => W' X.2 * ψs X ^ 2) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hΩb (hW'c'.mul (hψsc.pow 2))
  have h1' : 2 * (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, W X.2 * ψs X * ψt X) -
      2 * (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, W X.2 * b' X.2 * ψs X) +
      ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, W' X.2 * ψs X ^ 2 = 0 := by
    have e : (fun X => W X.2 * (ψs X * (ψt X - b' X.2) + ψs X * (ψt X - b' X.2)) +
        W' X.2 * (ψs X * ψs X)) = fun X => (2 * (W X.2 * ψs X * ψt X) -
          2 * (W X.2 * b' X.2 * ψs X)) + W' X.2 * ψs X ^ 2 := by
      funext X; ring
    have iAB : IntegrableOn (fun X => 2 * (W X.2 * ψs X * ψt X) -
        2 * (W X.2 * b' X.2 * ψs X)) (Ω ×ˢ Ioo (0 : ℝ) 1) := (iA.const_mul 2).sub (iB.const_mul 2)
    rw [e, integral_add iAB iC,
      integral_sub (iA.const_mul 2) (iB.const_mul 2), integral_const_mul,
      integral_const_mul] at h1
    exact h1
  have h2 : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, W X.2 * b' X.2 * ψs X = 0 :=
    integral_tweight_dev hΩ hψ.cont (hWc.mul hb'c)
  have hae : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)), W X.2 * ψs X * ψt X =
      -d * (W X.2 * ψs X * ∑ i, ψxx i i X) - (c X + ℓ) * W X.2 * ψ X * ψs X := by
    filter_upwards [heq] with X hX
    rw [← Finset.mul_sum] at hX
    linear_combination (-(W X.2 * ψs X)) * hX
  have iL : IntegrableOn (fun X => W X.2 * ψs X * ∑ i, ψxx i i X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    hψ.integrableOn_mul_lap (hWc'.mul hψsc)
  have iE : IntegrableOn (fun X => (c X + ℓ) * W X.2 * ψ X * ψs X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hΩb
      ((((hcc.add continuousOn_const).mul hWc').mul hψ.cont).mul hψsc)
  have h3 : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, W X.2 * ψs X * ψt X =
      -d * (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, W X.2 * ψs X * ∑ i, ψxx i i X) -
        ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X + ℓ) * W X.2 * ψ X * ψs X := by
    rw [integral_congr_ae hae, integral_sub (iL.const_mul _) iE, integral_const_mul]
  have hG := hψ.integral_mul_lap_eq hΩ (v := fun X => W X.2 * ψs X)
    (Dv := fun X => W X.2 • Dψ X) (hWc'.mul hψsc) (hWc'.smul hψ.contD)
    (fun X hX => ((hψ.hasFDeriv X hX).sub_const (b X.2)).const_mul (W X.2))
  have hG' : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ∑ i, (W X.2 • Dψ X) (EuclideanSpace.single i 1) *
      Dψ X (EuclideanSpace.single i 1) = ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
        W X.2 * ∑ i, (Dψ X (EuclideanSpace.single i 1)) ^ 2 := by
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only [smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hG'] at hG
  rw [hG] at h3
  change ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X + ℓ) * W X.2 * ψ X * ψs X =
    d * (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, W X.2 * ∑ i, (Dψ X (EuclideanSpace.single i 1)) ^ 2) +
      1 / 2 * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, W' X.2 * ψs X ^ 2
  linarith

end Adjoint

/-- **The gradient pairing**: for `φ` solving `φ_t − d Δφ − c φ = ℓ φ` and any `ψ` with
`PerData`, `d ∫∫ ∇φ · ∇ψ = ∫∫ (c + ℓ) φ ψ* − ∫∫ ψ* (φ_t − a')`. -/
theorem grad_pair_eq (hΩ : IsSmoothConnectedDomain Ω) (hφ : PerData Ω O φ Dφ φxx φt)
    {c : E × ℝ → ℝ} (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) {d ℓ : ℝ}
    (hφeq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      φt X - ∑ i, d * φxx i i X - c X * φ X = ℓ * φ X)
    (hψ : PerData Ω O ψ Dψ ψxx ψt) :
    d * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
        ∑ i, Dφ X (EuclideanSpace.single i 1) * Dψ X (EuclideanSpace.single i 1) =
      (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X + ℓ) * φ X * (ψ X - savg Ω ψ X.2)) -
        ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (ψ X - savg Ω ψ X.2) * (φt X - sder Ω c ℓ φ X.2) := by
  have hΩb := hφ.bdd
  set ψs : E × ℝ → ℝ := fun X => ψ X - savg Ω ψ X.2 with hψs
  have hψsc : ContinuousOn ψs (closure Ω ×ˢ Icc 0 1) := continuousOn_dev hψ.isOpen hΩb hψ.cont
  have hac' := continuousOn_sder' hφ hcc ℓ
  have hG := hφ.integral_mul_lap_eq hΩ (v := ψs) (Dv := Dψ) hψsc hψ.contD
    (fun X hX => (hψ.hasFDeriv X hX).sub_const (savg Ω ψ X.2))
  have hsym : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
      ∑ i, Dψ X (EuclideanSpace.single i 1) * Dφ X (EuclideanSpace.single i 1) =
      ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
        ∑ i, Dφ X (EuclideanSpace.single i 1) * Dψ X (EuclideanSpace.single i 1) :=
    integral_congr_ae (Eventually.of_forall fun X =>
      Finset.sum_congr rfl fun i _ => mul_comm _ _)
  rw [hsym] at hG
  have hae : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)), ψs X * φt X =
      d * (ψs X * ∑ i, φxx i i X) + (c X + ℓ) * φ X * ψs X := by
    filter_upwards [hφeq] with X hX
    rw [← Finset.mul_sum] at hX
    linear_combination (ψs X) * hX
  have iT : IntegrableOn (fun X => ψs X * φt X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_contOn_mul hφ hψsc hφ.memLp_t
  have iL : IntegrableOn (fun X => ψs X * ∑ i, φxx i i X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    hφ.integrableOn_mul_lap hψsc
  have iE : IntegrableOn (fun X => (c X + ℓ) * φ X * ψs X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hΩb (((hcc.add continuousOn_const).mul hφ.cont).mul hψsc)
  have iA : IntegrableOn (fun X => ψs X * sder Ω c ℓ φ X.2) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hΩb (hψsc.mul hac')
  have h1 : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ψs X * φt X =
      d * (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ψs X * ∑ i, φxx i i X) +
        ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X + ℓ) * φ X * ψs X := by
    rw [integral_congr_ae hae, integral_add (iL.const_mul _) iE, integral_const_mul]
  have h2 : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ψs X * sder Ω c ℓ φ X.2 = 0 := by
    refine (integral_congr_ae (Eventually.of_forall fun X => mul_comm (ψs X) _)).trans ?_
    exact integral_tweight_dev hΩ hψ.cont (continuousOn_sder hφ hcc ℓ)
  have h3 : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ψs X * (φt X - sder Ω c ℓ φ X.2) =
      (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ψs X * φt X) -
        ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ψs X * sder Ω c ℓ φ X.2 := by
    rw [← integral_sub iT iA]
    exact integral_congr_ae (Eventually.of_forall fun X => mul_sub _ _ _)
  have h4 : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X + ℓ) * φ X * (ψ X - savg Ω ψ X.2) =
      ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X + ℓ) * φ X * ψs X := rfl
  rw [h4, h3, h2, h1, hG]
  ring

end ReactionDiffusionLib.LamLou.Internal.Ch02Large

end
