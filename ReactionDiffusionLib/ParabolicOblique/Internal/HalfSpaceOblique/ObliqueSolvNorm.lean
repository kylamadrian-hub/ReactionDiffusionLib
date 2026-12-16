/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.ObliqueShear
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.DistUniqMain
public import ReactionDiffusionLib.Krylov.Internal.Ch04b.Interp

/-!
# Norms on `ℝ × ℝ^{d+1}` of `R_ℓ`-invariant functions

Our own lemmas (for the method of continuity in the oblique model, `T = −∞`). For
`u ∈ W^{1,2}_p(ℝ × ℝ^{d+1})` invariant under the oblique reflection `R_ℓ`, the `L_p` norms on the
whole space of `u`, `u_t`, `D_i u`, `D_i D_j u` are bounded by a constant (depending on `ℓ`, `d`)
times `S = ‖u_t‖ + ‖D²u‖ + ‖u‖` in `L_p(Q)` (`eLpNorm_whole_le_of_inv`): `u` and `u_t` are
`R_ℓ`-invariant, `D²u = R_ℓᵀ (D²u ∘ R_ℓ) R_ℓ`, and `‖D_i u‖ ≤ 2‖u‖ + ‖D_i D_i u‖` (Krylov's
interpolation inequality, `Ch04b.eLpNorm_ux_le_W12p`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ}

/-- `‖g‖_{L_p(ℝ^{d+1}_T)} ≤ ‖g‖_{L_p(Q)} + ‖g‖_{L_p(σQ)}`. -/
theorem eLpNorm_halfSpace_le_add {n : ℕ} (k : Fin n) (T : WithBot ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {E : Type*} [NormedAddCommGroup E] (g : ℝ × (Fin n → ℝ) → E) :
    eLpNorm g p (volume.restrict (halfSpace n T)) ≤
      eLpNorm g p (volume.restrict (neumannCyl k T)) +
        eLpNorm g p (volume.restrict (neumannCylNeg k T)) := by
  have hsplit : g =ᵐ[volume.restrict (halfSpace n T)]
      (neumannCyl k T).indicator g + (neumannCylNeg k T).indicator g := by
    rw [restrict_halfSpace_eq k T, Filter.EventuallyEq, ae_add_measure_iff]
    constructor
    · filter_upwards [ae_restrict_mem (measurableSet_neumannCyl k T)] with z hz
      have hn : z ∉ neumannCylNeg k T := fun h =>
        Set.disjoint_left.1 (disjoint_neumannCyl k T) hz h
      simp [indicator_of_mem hz, indicator_of_notMem hn]
    · filter_upwards [ae_restrict_mem (measurableSet_neumannCylNeg k T)] with z hz
      have hn : z ∉ neumannCyl k T := fun h =>
        Set.disjoint_left.1 (disjoint_neumannCyl k T) h hz
      simp [indicator_of_mem hz, indicator_of_notMem hn]
  rw [eLpNorm_congr_ae hsplit]
  refine (eLpNorm_add_le hp).trans (le_of_eq ?_)
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_neumannCyl k T).nullMeasurableSet,
    eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_neumannCylNeg k T).nullMeasurableSet,
    Measure.restrict_restrict (measurableSet_neumannCyl k T),
    Measure.restrict_restrict (measurableSet_neumannCylNeg k T),
    inter_eq_left.2 (neumannCyl_subset k T), inter_eq_left.2 (neumannCylNeg_subset k T)]

/-- **Whole-space norms of `R_ℓ`-invariant functions.** -/
theorem eLpNorm_whole_le_of_inv {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ∞) (k : Fin (d + 1))
    {ℓ : Fin (d + 1) → ℝ} (hℓ : ℓ k ≠ 0) {u ut : ℝ × (Fin (d + 1) → ℝ) → ℂ}
    {ux : Fin (d + 1) → ℝ × (Fin (d + 1) → ℝ) → ℂ}
    {uxx : Fin (d + 1) → Fin (d + 1) → ℝ × (Fin (d + 1) → ℝ) → ℂ}
    (hu : IsW12pSobolev p (halfSpace (d + 1) ⊥) u ut ux uxx)
    (hinv : (fun z => u (linX (obliqueRefl k ℓ) z)) =ᵐ[volume.restrict
      (halfSpace (d + 1) ⊥)] u) :
    let S := eLpNorm ut p (volume.restrict (neumannCyl k ⊥)) +
      eLpNorm (hessNorm uxx) p (volume.restrict (neumannCyl k ⊥)) +
      eLpNorm u p (volume.restrict (neumannCyl k ⊥))
    let C := 1 + ENNReal.ofReal ((d + 1 : ℕ) * absSum (obliqueRefl k ℓ) ^ 2)
    eLpNorm u p (volume.restrict (halfSpace (d + 1) ⊥)) ≤ 2 * S ∧
      eLpNorm ut p (volume.restrict (halfSpace (d + 1) ⊥)) ≤ 2 * S ∧
      (∀ i j, eLpNorm (uxx i j) p (volume.restrict (halfSpace (d + 1) ⊥)) ≤ C * S) ∧
      ∀ i, eLpNorm (ux i) p (volume.restrict (halfSpace (d + 1) ⊥)) ≤ (4 + C) * S := by
  intro S C
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  set R := obliqueRefl k ℓ
  have hRR : R * R = 1 := obliqueRefl_mul_self hℓ
  have hdet : |R.det| = 1 := abs_det_obliqueRefl hℓ
  have hH := isOpen_halfSpace (d + 1) (⊥ : WithBot ℝ)
  have hR := IsW12pSobolev.comp_linX hH hu hRR hRR hdet
  rw [preimage_obliqueRefl_halfSpace] at hR
  have hR' := HalfSpaceNeumann.IsW12pSobolev.congr_ae (u' := u) hR hinv
  obtain ⟨ht, -, hxx⟩ := IsW12pSobolev.ae_eq hp.le hH hu hR'
  have h2 := two_rpow_inv_le_two hp (lt_top_iff_ne_top.2 hpt)
  -- `u` and `u_t`
  have hU : eLpNorm u p (volume.restrict (halfSpace (d + 1) ⊥)) ≤ 2 * S := by
    rw [eLpNorm_halfSpace_eq_obl hℓ ⊥ hp0 hpt hu.1.aestronglyMeasurable
      (hinv.mono fun z hz => by simp only at hz; rw [hz])]
    calc 2 ^ (1 / p.toReal) * eLpNorm u p (volume.restrict (neumannCyl k ⊥))
        ≤ 2 * eLpNorm u p (volume.restrict (neumannCyl k ⊥)) := by gcongr
      _ ≤ 2 * S := by gcongr; exact le_add_self
  have hT : eLpNorm ut p (volume.restrict (halfSpace (d + 1) ⊥)) ≤ 2 * S := by
    rw [eLpNorm_halfSpace_eq_obl hℓ ⊥ hp0 hpt hu.2.1.aestronglyMeasurable
      (ht.mono fun z hz => by rw [hz])]
    calc 2 ^ (1 / p.toReal) * eLpNorm ut p (volume.restrict (neumannCyl k ⊥))
        ≤ 2 * eLpNorm ut p (volume.restrict (neumannCyl k ⊥)) := by gcongr
      _ ≤ 2 * S := by gcongr; exact le_add_right (le_add_right le_rfl)
  -- second derivatives
  have hHm : AEStronglyMeasurable (hessNorm uxx) (volume.restrict (halfSpace (d + 1) ⊥)) :=
    aestronglyMeasurable_hessNorm' fun i j => (hu.2.2.2.1 i j).aestronglyMeasurable
  set c : ℝ := (d + 1 : ℕ) * absSum R ^ 2
  have hc0 : 0 ≤ c := by positivity
  have hHess : eLpNorm (hessNorm uxx) p (volume.restrict (halfSpace (d + 1) ⊥)) ≤ C * S := by
    have hb : ∀ᵐ z ∂volume.restrict (halfSpace (d + 1) ⊥),
        ‖hessNorm uxx z‖ ≤ ‖(c • fun y => hessNorm uxx (linX R y)) z‖ := by
      filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun j => hxx i j] with z hz
      have hz' : hessNorm uxx z = hessNorm (hessComp R uxx) z := by
        unfold hessNorm; simp only [hz]; rfl
      have h0 : 0 ≤ hessNorm uxx z := Real.sqrt_nonneg _
      have h1 : 0 ≤ c * hessNorm uxx (linX R z) := mul_nonneg hc0 (Real.sqrt_nonneg _)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0, Pi.smul_apply, smul_eq_mul,
        abs_of_nonneg h1, hz']
      exact hessNorm_hessComp_le R uxx z
    have hQn : eLpNorm (hessNorm uxx) p (volume.restrict (neumannCylNeg k ⊥)) ≤
        ENNReal.ofReal c * eLpNorm (hessNorm uxx) p (volume.restrict (neumannCyl k ⊥)) := by
      have hle : volume.restrict (neumannCylNeg k ⊥) ≤ volume.restrict (halfSpace (d + 1) ⊥) :=
        Measure.restrict_mono (neumannCylNeg_subset k ⊥) le_rfl
      refine (eLpNorm_mono_ae (hHm.mono_measure hle) (ae_mono hle hb)).trans (le_of_eq ?_)
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hc0]
      congr 1
      rw [← eLpNorm_comp_linX hRR hRR hdet (neumannCyl k ⊥) (hessNorm uxx) p,
        preimage_obliqueRefl_neumannCyl hℓ]
    calc eLpNorm (hessNorm uxx) p (volume.restrict (halfSpace (d + 1) ⊥))
        ≤ eLpNorm (hessNorm uxx) p (volume.restrict (neumannCyl k ⊥)) +
            eLpNorm (hessNorm uxx) p (volume.restrict (neumannCylNeg k ⊥)) :=
          eLpNorm_halfSpace_le_add k ⊥ hp.le _
      _ ≤ eLpNorm (hessNorm uxx) p (volume.restrict (neumannCyl k ⊥)) +
            ENNReal.ofReal c * eLpNorm (hessNorm uxx) p (volume.restrict (neumannCyl k ⊥)) :=
          add_le_add le_rfl hQn
      _ = C * eLpNorm (hessNorm uxx) p (volume.restrict (neumannCyl k ⊥)) := by
          simp only [C, c, R]; ring
      _ ≤ C * S := by gcongr; exact le_add_right (le_add_left le_rfl)
  have hXX : ∀ i j, eLpNorm (uxx i j) p (volume.restrict (halfSpace (d + 1) ⊥)) ≤ C * S :=
    fun i j => (eLpNorm_mono_real (hu.2.2.2.1 i j).aestronglyMeasurable
      fun z => norm_le_hessNorm uxx z i j).trans hHess
  refine ⟨hU, hT, hXX, fun i => ?_⟩
  have hu' := hu
  rw [halfSpace_bot] at hu'
  have hI := Ch04b.eLpNorm_ux_le_W12p hp hpt hu' i
  have e : volume.restrict (halfSpace (d + 1) (⊥ : WithBot ℝ)) = volume := by
    rw [halfSpace_bot, Measure.restrict_univ]
  rw [e] at hU hXX ⊢
  calc eLpNorm (ux i) p volume ≤ 2 * eLpNorm u p volume + eLpNorm (uxx i i) p volume := hI
    _ ≤ 2 * (2 * S) + C * S := by gcongr; exact hXX i i
    _ = (4 + C) * S := by ring

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
