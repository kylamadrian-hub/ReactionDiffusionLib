/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.TanBlock
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.SliceW12p
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.ObliqueAssembly
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.ObliqueShear
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.Theorem4_3_8

/-!
# Step 4 of the oblique half-space estimate: the slice estimate

Our own result (parabolic version of the slice step in Krylov, GSM 96, proof of Lemma 9.3.4).
Krylov's normal form: `a = a(t)` a Chapter 4 coefficient on `ℝ^{d+1}` with `a^{kj} = 0`
(`j ≠ k`), `ℓ = e_k + m`, `m^k = 0`, `Q = {t > T, x^k > 0}`. For `u ∈ W^{1,2}_p(Q)`,
`1 < p < ∞`, `λ > 0` (`oblique_step4`):
`‖u_t‖, λ‖u‖, ‖D_iD_j u‖ (i, j ≠ k) ≤ N₄ ‖u_t + T^{ij} D_{ij} u − λu‖` (norms in `L_p(Q)`),
with `N₄` the constant of Krylov, Theorem 4.3.8 (i) in dimension `d` for
`κ′ = κ/(1 + |m|²)`. These are exactly the hypotheses `h4t`, `h4u`, `h4x` of
`oblique_estimate_of_steps`.

Proof: for a.e. `s > 0` the slice of `u` is in `W^{1,2}_p` of the `d`-dimensional half-space
(`IsW12pSobolev.slice`) and solves the parabolic equation with the tangential coefficients
`tanBlock` (`tanResid_slice`, `isCh4Coeff_tanBlock`); Theorem 4.3.8 (i) applies on each slice,
and the slice bounds are integrated in `s` (`eLpNorm_le_of_ae_slice`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **Integration of slice bounds.** If `‖X(slice s)‖ ≤ C ‖Y(slice s)‖` in `L_p(H)` for a.e.
`s > 0`, then `‖X‖ ≤ C ‖Y‖` in `L_p(Q)`. -/
theorem eLpNorm_le_of_ae_slice {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞) {k : Fin (d + 1)}
    {T : WithBot ℝ} {X Y : ℝ × (Fin (d + 1) → ℝ) → ℂ}
    (hX : AEStronglyMeasurable X (volume.restrict (neumannCyl k T)))
    (hY : AEStronglyMeasurable Y (volume.restrict (neumannCyl k T))) (C : ℝ≥0∞)
    (h : ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioi 0),
      eLpNorm (fun w => X (sliceIncl k s w)) p (volume.restrict (halfSpace d T)) ≤
        C * eLpNorm (fun w => Y (sliceIncl k s w)) p (volume.restrict (halfSpace d T))) :
    eLpNorm X p (volume.restrict (neumannCyl k T)) ≤
      C * eLpNorm Y p (volume.restrict (neumannCyl k T)) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  rw [← ENNReal.rpow_le_rpow_iff hq, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
    ← lintegral_eq_eLpNorm_rpow hp0 hpt hX, ← lintegral_eq_eLpNorm_rpow hp0 hpt hY]
  have hXm := hX.eNorm.pow_const p.toReal
  have hYm := hY.eNorm.pow_const p.toReal
  rw [lintegral_neumannCyl_slice_ae k T hXm, lintegral_neumannCyl_slice_ae k T hYm,
    ← lintegral_const_mul'' _ (aemeasurable_lintegral_slice k T hYm)]
  refine lintegral_mono_ae ?_
  filter_upwards [h, aestronglyMeasurable_slice k T hX, aestronglyMeasurable_slice k T hY]
    with s hs hxs hys
  rw [lintegral_eq_eLpNorm_rpow hp0 hpt hxs, lintegral_eq_eLpNorm_rpow hp0 hpt hys,
    ← ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  exact ENNReal.rpow_le_rpow hs hq.le

theorem eLpNorm_ofReal_mul {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}
    {lam : ℝ} (hlam : 0 ≤ lam) (f : X → ℂ) :
    eLpNorm (fun z => (lam : ℂ) * f z) p μ = ENNReal.ofReal lam * eLpNorm f p μ := by
  rw [show (fun z => (lam : ℂ) * f z) = (lam : ℂ) • f from rfl, eLpNorm_const_smul]
  congr 1
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hlam]

theorem aestronglyMeasurable_obliqueTanResid {κ : ℝ} {k : Fin (d + 1)} {m : Fin (d + 1) → ℝ}
    {a : ℝ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (ha : IsCh4Coeff κ a) (lam : ℝ)
    {Ω : Set (ℝ × (Fin (d + 1) → ℝ))} {u ut : ℝ × (Fin (d + 1) → ℝ) → ℂ}
    {uxx : Fin (d + 1) → Fin (d + 1) → ℝ × (Fin (d + 1) → ℝ) → ℂ}
    (hu : AEStronglyMeasurable u (volume.restrict Ω))
    (hut : AEStronglyMeasurable ut (volume.restrict Ω))
    (huxx : ∀ i j, AEStronglyMeasurable (uxx i j) (volume.restrict Ω)) :
    AEStronglyMeasurable (obliqueTanResid k m a lam u ut uxx) (volume.restrict Ω) := by
  have hA : ∀ i j, AEStronglyMeasurable (fun z : ℝ × (Fin (d + 1) → ℝ) => (a z.1 i j : ℂ))
      (volume.restrict Ω) := fun i j =>
    (Complex.measurable_ofReal.comp_aemeasurable
      (((ha.1 i j).comp_fst (ν := (volume : Measure (Fin (d + 1) → ℝ)))).mono_measure
        Measure.restrict_le_self)).aestronglyMeasurable
  have hc : ∀ i j, AEStronglyMeasurable (fun z : ℝ × (Fin (d + 1) → ℝ) =>
      obliqueTanCoeff k (fun a' b => (a z.1 a' b : ℂ)) (fun j => (m j : ℂ)) i j)
      (volume.restrict Ω) := fun i j => by
    unfold obliqueTanCoeff
    by_cases h : i = k ∧ j = k
    · simp only [h, and_self, ite_true]
      exact ((hA _ _).sub (hA k k)).add
        (((hA k k).mul aestronglyMeasurable_const).mul aestronglyMeasurable_const)
    · simp only [h, ite_false, sub_zero]
      exact (hA i j).add
        (((hA k k).mul aestronglyMeasurable_const).mul aestronglyMeasurable_const)
  unfold obliqueTanResid
  exact (hut.add (Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hc i j).mul (huxx i j))).sub
    (aestronglyMeasurable_const.mul hu)

/-- **Step 4: the slice estimate** (hypotheses `h4t`, `h4u`, `h4x` of
`oblique_estimate_of_steps`). -/
theorem oblique_step4 {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞)
    (k : Fin (d + 1)) (m : Fin (d + 1) → ℝ) (hmk : m k = 0) :
    ∃ N₄ : ℝ≥0, ∀ a : ℝ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ, IsCh4Coeff κ a →
      (∀ t j, j ≠ k → a t k j = 0) → ∀ lam : ℝ, 0 < lam → ∀ T : WithBot ℝ,
      ∀ u ut ux uxx, IsW12pSobolev p (neumannCyl k T) u ut ux uxx →
        eLpNorm ut p (volume.restrict (neumannCyl k T)) ≤
            N₄ * eLpNorm (obliqueTanResid k m a lam u ut uxx) p
              (volume.restrict (neumannCyl k T)) ∧
          ENNReal.ofReal lam * eLpNorm u p (volume.restrict (neumannCyl k T)) ≤
            N₄ * eLpNorm (obliqueTanResid k m a lam u ut uxx) p
              (volume.restrict (neumannCyl k T)) ∧
          ∀ i j, i ≠ k → j ≠ k → eLpNorm (uxx i j) p (volume.restrict (neumannCyl k T)) ≤
            N₄ * eLpNorm (obliqueTanResid k m a lam u ut uxx) p
              (volume.restrict (neumannCyl k T)) := by
  have hM := tanNormSq_nonneg k m
  have hκ' : 0 < κ / (1 + tanNormSq k m) ∧ κ / (1 + tanNormSq k m) < 1 :=
    ⟨div_pos hκ.1 (by linarith), (div_le_self hκ.1.le (by linarith)).trans_lt hκ.2⟩
  obtain ⟨N, hN⟩ := (krylov_thm_4_3_8 d hκ' hp hp').1
  refine ⟨N, fun a ha hak lam hlam T u ut ux uxx hu => ?_⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpt : p ≠ ∞ := hp'.ne
  have est := (hN _ (isCh4Coeff_tanBlock hκ.1 ha k m) lam hlam T).2
  have hsl := IsW12pSobolev.slice hp.le hpt hu
  set G := obliqueTanResid k m a lam u ut uxx
  have hGm : AEStronglyMeasurable G (volume.restrict (neumannCyl k T)) :=
    aestronglyMeasurable_obliqueTanResid ha lam hu.1.aestronglyMeasurable
      hu.2.1.aestronglyMeasurable fun i j => (hu.2.2.2.1 i j).aestronglyMeasurable
  -- the slice estimate, a.e. in `s`
  have hE : ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioi 0),
      eLpNorm (fun w => ut (sliceIncl k s w)) p (volume.restrict (halfSpace d T)) +
          eLpNorm (hessNorm fun i j w => uxx (k.succAbove i) (k.succAbove j)
            (sliceIncl k s w)) p (volume.restrict (halfSpace d T)) +
          ENNReal.ofReal lam * eLpNorm (fun w => u (sliceIncl k s w)) p
            (volume.restrict (halfSpace d T)) ≤
        N * eLpNorm (fun w => G (sliceIncl k s w)) p (volume.restrict (halfSpace d T)) := by
    filter_upwards [hsl] with s hs
    have h := est _ _ _ _ hs
    have he : (fun w => G (sliceIncl k s w)) = fun w =>
        modelOp (tanBlock k m a) (fun i j w => uxx (k.succAbove i) (k.succAbove j)
          (sliceIncl k s w)) w + ut (sliceIncl k s w) - (lam : ℂ) * u (sliceIncl k s w) :=
      funext fun w => tanResid_slice hmk hak ha.2.1 lam u ut uxx s w
    rw [he]
    exact h
  refine ⟨eLpNorm_le_of_ae_slice hp0 hpt hu.2.1.aestronglyMeasurable hGm _ ?_, ?_, ?_⟩
  · filter_upwards [hE] with s hs
    exact le_self_add.trans (le_self_add.trans hs)
  · rw [← eLpNorm_ofReal_mul hlam.le]
    refine eLpNorm_le_of_ae_slice hp0 hpt (X := fun z => (lam : ℂ) * u z)
      (aestronglyMeasurable_const.mul hu.1.aestronglyMeasurable) hGm _ ?_
    filter_upwards [hE] with s hs
    rw [eLpNorm_ofReal_mul hlam.le]
    exact le_add_self.trans hs
  · intro i j hi hj
    obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
    refine eLpNorm_le_of_ae_slice hp0 hpt (hu.2.2.2.1 _ _).aestronglyMeasurable hGm _ ?_
    filter_upwards [hE, hsl] with s hs hs'
    refine le_trans ?_ ((le_add_self.trans le_self_add).trans hs)
    refine eLpNorm_mono_real (hs'.2.2.2.1 i' j').aestronglyMeasurable fun w => ?_
    exact norm_le_hessNorm (fun i j w => uxx (k.succAbove i) (k.succAbove j)
      (sliceIncl k s w)) w i' j'

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
