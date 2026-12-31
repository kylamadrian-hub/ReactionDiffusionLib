/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.GreenDual
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder

/-!
# Time integration by parts against a `C¹` weight (internal)

Lam–Lou, Remark 2.2.12 (p. 45). For a function `L` on
`Ω × (0, 1)` with a weak time derivative `L_t ∈ L²` and a weight `W` with a continuous classical
time derivative `W_t` on `Ω̄ × [0, 1]`, periodic in the sense `W L (·, 0) = W L (·, 1)`:
`∫∫ (W L_t + W_t L) = 0`. The weight need not be smooth (for example `W(x, t) = a(t)` with `a`
the spatial average of an eigenfunction, which is only `C¹`); this is the `C¹` counterpart of
`Ch02Lim.integral_tder_sq` (smooth weights, TauCeti Leibniz rule).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.integral_weight_time`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.PerData.integral_weight`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.PerData.integral_weight_pair`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.PerData.integral_tweight`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.PerData.integral_tweight_pair`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Large

open MeasureTheory Set Filter Topology TauCeti TopologicalSpace
  ReactionDiffusionLib.LamLou.Internal.Ch02Reg ReactionDiffusionLib.LamLou.Internal.Ch02Adj2
open scoped ENNReal NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

attribute [local instance] volume_isAddHaarMeasure_prod

/-- A classical time derivative is a line derivative in the direction `(0, 1)`. -/
theorem hasLineDerivAt_time {W : E × ℝ → ℝ} {X : E × ℝ} {w : ℝ}
    (h : HasDerivAt (fun s => W (X.1, s)) w X.2) :
    HasLineDerivAt ℝ W w X ((0 : E), (1 : ℝ)) := by
  have h1 : HasDerivAt (fun t : ℝ => X.2 + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add X.2
  have h2 : HasDerivAt (fun s => W (X.1, s)) w (X.2 + 0) := by simpa using h
  have h3 := h2.comp (0 : ℝ) h1
  simp only [mul_one] at h3
  unfold HasLineDerivAt
  convert h3 using 2 with t
  simp only [Function.comp_apply, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
  congr 1
  ext <;> simp

/-- **Weighted periodic time integration by parts**: `∫∫ (W L_t + W_t L) = 0`. -/
theorem integral_weight_time {Ω : Set E} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {O : Opens (E × ℝ)} (hO : (O : Set (E × ℝ)) = Ω ×ˢ Ioo 0 1) {L Lt W Wt : E × ℝ → ℝ}
    (hL : HasWeakLineDerivOn volume O L Lt (0, 1))
    (hLc : ContinuousOn L (closure Ω ×ˢ Icc 0 1))
    (hLt : MemLp Lt 2 (volume.restrict (Ω ×ˢ Ioo 0 1)))
    (hWc : ContinuousOn W (closure Ω ×ˢ Icc 0 1))
    (hWtc : ContinuousOn Wt (closure Ω ×ˢ Icc 0 1))
    (hW : ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 1, HasDerivAt (fun s => W (X.1, s)) (Wt X) X.2)
    (hper : ∀ x ∈ Ω, W (x, 0) * L (x, 0) = W (x, 1) * L (x, 1)) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (W X * Lt X + Wt X * L X) = 0 := by
  have hsub : (O : Set (E × ℝ)) ⊆ closure Ω ×ˢ Icc 0 1 := by
    rw [hO]; exact prod_mono subset_closure Ioo_subset_Icc_self
  have hK : ∀ {f : E × ℝ → ℝ}, ContinuousOn f (closure Ω ×ˢ Icc 0 1) →
      ∀ K, IsCompact K → K ⊆ (O : Set (E × ℝ)) → MemLp f 2 (volume.restrict K) :=
    fun hf _ hK hKO => Ch02Reg.memLp_of_continuousOn_compact hK (hf.mono (hKO.trans hsub)) 2
  have hWw : HasWeakLineDerivOn volume O W Wt (0, 1) := by
    refine hasWeakLineDerivOn_of_hasLineDerivAt
      ((hWc.mono hsub).locallyIntegrableOn O.isOpen.measurableSet)
      ((hWtc.mono hsub).locallyIntegrableOn O.isOpen.measurableSet) fun X hX => ?_
    rw [hO] at hX
    exact hasLineDerivAt_time (hW X hX)
  have h1 := hWw.bilin_of_memLp (ContinuousLinearMap.mul ℝ ℝ) (p := 2) (p' := 2)
    (q := 2) (q' := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ENNReal.inv_two_add_inv_two]) (by norm_num [ENNReal.inv_two_add_inv_two])
    (by norm_num [ENNReal.inv_two_add_inv_two]) hL (hK hWc) (hK hWtc) (hK hLc)
    (fun _ _ hKO => hLt.mono_measure (Measure.restrict_mono (hKO.trans hO.le) le_rfl))
  simp only [ContinuousLinearMap.mul_apply'] at h1
  have hint : IntegrableOn (fun X => W X * Lt X + Wt X * L X) (Ω ×ˢ Ioo (0 : ℝ) 1) := by
    have : IsFiniteMeasure (volume.restrict (Ω ×ˢ Ioo (0 : ℝ) 1)) :=
      isFiniteMeasure_restrict.2
        ((hΩb.prod (Metric.isBounded_Ioo (0 : ℝ) 1)).measure_lt_top (μ := volume)).ne
    exact (memLp_one_iff_integrable.1 ((memLp_contOn_mul hΩo hΩb hWc hLt).mono_exponent
      (by norm_num))).add (integrableOn_cyl_of_continuousOn hΩb (hWtc.mul hLc))
  have hL' : HasWeakLineDerivOn volume O (fun X => W X * L X)
      (fun X => W X * Lt X + Wt X * L X) (0, 1) :=
    h1.congr_ae_deriv (Eventually.of_forall fun X => by ring)
  have hWLc : ContinuousOn (fun X => W X * L X) (closure Ω ×ˢ Icc 0 1) := hWc.mul hLc
  have hae := ae_integral_timeDeriv_eq_zero (Ω := ⟨Ω, hΩo⟩) hO.ge hL'
    (fun _ _ hKΩ => (integrableOn_cyl_of_continuousOn hΩb hWLc).mono_set
      (prod_mono hKΩ subset_rfl))
    (fun _ _ hKΩ => hint.mono_set (prod_mono hKΩ subset_rfl))
    (hWLc.mono (prod_mono subset_closure subset_rfl)) hper
  rw [integral_cyl_space hint]
  refine integral_eq_zero_of_ae ?_
  rw [EventuallyEq, ae_restrict_iff' hΩo.measurableSet]
  exact hae

namespace PerData

variable {Ω : Set E} {O : Opens (E × ℝ)} {u v : E × ℝ → ℝ} {Du Dv : E × ℝ → E →L[ℝ] ℝ}
  {uxx vxx : Fin N → Fin N → E × ℝ → ℝ} {ut vt : E × ℝ → ℝ}

/-- `∫∫ (W u_t + W_t u) = 0` for a weight with `W(·, 0) = W(·, 1)`. -/
theorem integral_weight (hu : PerData Ω O u Du uxx ut) {W Wt : E × ℝ → ℝ}
    (hWc : ContinuousOn W (closure Ω ×ˢ Icc 0 1))
    (hWtc : ContinuousOn Wt (closure Ω ×ˢ Icc 0 1))
    (hW : ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 1, HasDerivAt (fun s => W (X.1, s)) (Wt X) X.2)
    (hW01 : ∀ x ∈ Ω, W (x, 0) = W (x, 1)) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (W X * ut X + Wt X * u X) = 0 :=
  integral_weight_time hu.isOpen hu.bdd hu.hO hu.weak_t hu.cont hu.memLp_t hWc hWtc hW
    fun x hx => by rw [hW01 x hx, hu.per x hx]

/-- `∫∫ (W (v u_t + u v_t) + W_t u v) = 0` for a weight with `W(·, 0) = W(·, 1)`. -/
theorem integral_weight_pair (hu : PerData Ω O u Du uxx ut) (hv : PerData Ω O v Dv vxx vt)
    {W Wt : E × ℝ → ℝ} (hWc : ContinuousOn W (closure Ω ×ˢ Icc 0 1))
    (hWtc : ContinuousOn Wt (closure Ω ×ˢ Icc 0 1))
    (hW : ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 1, HasDerivAt (fun s => W (X.1, s)) (Wt X) X.2)
    (hW01 : ∀ x ∈ Ω, W (x, 0) = W (x, 1)) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (W X * (v X * ut X + u X * vt X) + Wt X * (u X * v X)) = 0 := by
  have h1 := hu.weak_t.bilin_of_memLp (ContinuousLinearMap.mul ℝ ℝ) (p := 2) (p' := 2)
    (q := 2) (q' := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ENNReal.inv_two_add_inv_two]) (by norm_num [ENNReal.inv_two_add_inv_two])
    (by norm_num [ENNReal.inv_two_add_inv_two]) hv.weak_t (hu.memLp_K hu.cont)
    (hu.memLp_K' hu.memLp_t) (hu.memLp_K hv.cont) (hu.memLp_K' hv.memLp_t)
  simp only [ContinuousLinearMap.mul_apply'] at h1
  have hL : HasWeakLineDerivOn volume O (fun X => u X * v X)
      (fun X => v X * ut X + u X * vt X) (0, 1) :=
    h1.congr_ae_deriv (Eventually.of_forall fun X => by ring)
  have := hu.isFiniteMeasure
  have hLt : MemLp (fun X => v X * ut X + u X * vt X) 2
      (volume.restrict (Ω ×ˢ Ioo (0 : ℝ) 1)) :=
    (memLp_contOn_mul hu.isOpen hu.bdd hv.cont hu.memLp_t).add
      (memLp_contOn_mul hu.isOpen hu.bdd hu.cont hv.memLp_t)
  exact integral_weight_time hu.isOpen hu.bdd hu.hO hL (hu.cont.mul hv.cont) hLt hWc hWtc hW
    fun x hx => by rw [hW01 x hx, hu.per x hx, hv.per x hx]

/-- The weight `(x, t) ↦ G(t)` is continuous on `Ω̄ × [0, 1]`. -/
theorem continuousOn_tweight {G : ℝ → ℝ} (hG : ContinuousOn G (Icc 0 1)) :
    ContinuousOn (fun X : E × ℝ => G X.2) (closure Ω ×ˢ Icc 0 1) :=
  hG.comp continuous_snd.continuousOn fun _ hX => hX.2

/-- `∫∫ (G(t) u_t + G'(t) u) = 0` for `G` of class `C¹` on `[0, 1]` with `G(0) = G(1)`. -/
theorem integral_tweight (hu : PerData Ω O u Du uxx ut) {G G' : ℝ → ℝ}
    (hGc : ContinuousOn G (Icc 0 1)) (hG'c : ContinuousOn G' (Icc 0 1))
    (hG : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt G (G' t) t) (hG01 : G 0 = G 1) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (G X.2 * ut X + G' X.2 * u X) = 0 :=
  integral_weight hu (W := fun X => G X.2) (Wt := fun X => G' X.2) (continuousOn_tweight hGc)
    (continuousOn_tweight hG'c) (fun X hX => hG X.2 hX.2) fun _ _ => hG01

/-- `∫∫ (G(t) (v u_t + u v_t) + G'(t) u v) = 0` for `G` of class `C¹` on `[0, 1]`,
`G(0) = G(1)`. -/
theorem integral_tweight_pair (hu : PerData Ω O u Du uxx ut) (hv : PerData Ω O v Dv vxx vt)
    {G G' : ℝ → ℝ} (hGc : ContinuousOn G (Icc 0 1)) (hG'c : ContinuousOn G' (Icc 0 1))
    (hG : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt G (G' t) t) (hG01 : G 0 = G 1) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
      (G X.2 * (v X * ut X + u X * vt X) + G' X.2 * (u X * v X)) = 0 :=
  integral_weight_pair hu hv (W := fun X => G X.2) (Wt := fun X => G' X.2)
    (continuousOn_tweight hGc) (continuousOn_tweight hG'c) (fun X hX => hG X.2 hX.2)
    fun _ _ => hG01

end PerData

end ReactionDiffusionLib.LamLou.Internal.Ch02Large

end
