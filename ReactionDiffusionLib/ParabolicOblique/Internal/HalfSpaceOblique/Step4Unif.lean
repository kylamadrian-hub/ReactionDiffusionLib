/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.Step4

/-!
# Step 4 of the oblique model with a constant uniform in the direction

Our own result: the slice estimate of `oblique_step4` with one constant `N₄` for all `m` with
`m^k = 0` and `|m′|² ≤ M` (`oblique_step4_unif`), obtained from Krylov, Theorem 4.3.8 (i) with
the ellipticity constant `κ/(1 + M)` (`IsCh4Coeff.mono`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ}

/-- A Chapter 4 coefficient is also one for every smaller ellipticity constant. -/
theorem IsCh4Coeff.mono {n : ℕ} {κ κ' : ℝ} {a : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsCh4Coeff κ a) (hκ' : 0 < κ') (hle : κ' ≤ κ) : IsCh4Coeff κ' a := by
  obtain ⟨h1, h2, h3⟩ := ha
  refine ⟨h1, h2, fun t ξ => ?_⟩
  have hs : 0 ≤ ∑ i, ξ i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hinv : κ⁻¹ ≤ κ'⁻¹ := inv_anti₀ hκ' hle
  obtain ⟨l, r⟩ := h3 t ξ
  exact ⟨(mul_le_mul_of_nonneg_right hle hs).trans l,
    r.trans (mul_le_mul_of_nonneg_right hinv hs)⟩

/-- **Step 4 with a constant uniform in `m`.** -/
theorem oblique_step4_unif {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞)
    (k : Fin (d + 1)) {M : ℝ} (hM0 : 0 ≤ M) :
    ∃ N₄ : ℝ≥0, ∀ m : Fin (d + 1) → ℝ, m k = 0 → tanNormSq k m ≤ M →
      ∀ a : ℝ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ, IsCh4Coeff κ a →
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
  have hκ' : 0 < κ / (1 + M) ∧ κ / (1 + M) < 1 :=
    ⟨div_pos hκ.1 (by linarith), (div_le_self hκ.1.le (by linarith)).trans_lt hκ.2⟩
  obtain ⟨N, hN⟩ := (krylov_thm_4_3_8 d hκ' hp hp').1
  refine ⟨N, fun m hmk hmM a ha hak lam hlam T u ut ux uxx hu => ?_⟩
  have hM := tanNormSq_nonneg k m
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpt : p ≠ ∞ := hp'.ne
  have hmono : κ / (1 + M) ≤ κ / (1 + tanNormSq k m) :=
    div_le_div_of_nonneg_left hκ.1.le (by linarith) (by linarith)
  have est := (hN _ (IsCh4Coeff.mono (isCh4Coeff_tanBlock hκ.1 ha k m) hκ'.1 hmono) lam hlam T).2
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
