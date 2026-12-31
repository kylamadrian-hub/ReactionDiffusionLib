/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Refl.LMPMeas
public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.Thm127Zero
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySupersolution
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary

/-!
# Lam–Lou, Corollary 1.2.8, in dimension zero (internal)

For `N = 0` the space `ℝ⁰` is a point, a smooth connected domain is all of it, there is no
boundary, and the statement is the one-dimensional (time-only) local maximum principle
`lamlou_thm_1_2_7_zero` with `R = √T`, top `T` and `(rR)² = T − t₀`; the top time `T` is reached
almost everywhere.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Refl.lamlou_cor_1_2_8_zero`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Corollary 1.2.8, p. 13.
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Refl

open MeasureTheory Set Filter TopologicalSpace Metric TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch01KS
open scoped ENNReal NNReal Topology

/-- **Lam–Lou, Corollary 1.2.8, for `N = 0`.** -/
theorem lamlou_cor_1_2_8_zero {N : ℕ} (hN : N = 0) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {T : ℝ} (hT : 0 < T) (p : ℝ) (hp : 0 < p) (t₀ : ℝ)
    (ht₀ : t₀ ∈ Ioo 0 T) (Λ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
      (c f u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
      ContinuousOn b (closure Ω ×ˢ Icc 0 T) → ContinuousOn c (closure Ω ×ˢ Icc 0 T) →
      (∀ X ∈ (Ω ×ˢ Ioc 0 T), ‖b X‖ ≤ Λ ∧ |c X| ≤ Λ) →
      LamLou.IsParabolicStrongSubsolution ((N : ℝ) + 1) (Ω ×ˢ Ioc 0 T) (fun _ => 1)
        (fun X => -b X) (fun X => -c X) f u →
      LamLou.IsParabolicClassicalBoundarySubsolution Ω (Icc 0 T) (Ioc 0 T)
        (fun X => -inwardUnitNormal Ω X.1) (fun _ => 0) (fun _ => 0) u →
      LamLou.IsParabolicClassicalBoundarySupersolution Ω (Icc 0 T) (Ioc 0 T)
        (fun X => -inwardUnitNormal Ω X.1) (fun _ => 0) (fun _ => 0) u →
      ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioc t₀ T)),
        ENNReal.ofReal (u X) ≤ ENNReal.ofReal C *
          (eLpNorm (fun X => max (u X) 0) (ENNReal.ofReal p)
              (volume.restrict (Ω ×ˢ Ioc 0 T)) +
            eLpNorm f (ENNReal.ofReal ((N : ℝ) + 1)) (volume.restrict (Ω ×ˢ Ioc 0 T))) := by
  subst hN
  have hΩu : Ω = univ := Subsingleton.eq_univ_of_nonempty hΩ.isConnected.nonempty
  set R : ℝ := Real.sqrt T with hR
  have hR0 : 0 < R := Real.sqrt_pos.2 hT
  have hR2 : R ^ 2 = T := Real.sq_sqrt hT.le
  set r : ℝ := Real.sqrt ((T - t₀) / T) with hr
  have hq0 : 0 < (T - t₀) / T := div_pos (by linarith [ht₀.2]) hT
  have hq1 : (T - t₀) / T < 1 := by rw [div_lt_one hT]; linarith [ht₀.1]
  have hr0 : 0 < r := Real.sqrt_pos.2 hq0
  have hr1 : r < 1 := by
    rw [hr, Real.sqrt_lt' one_pos]; simpa using hq1
  have hrR : (r * R) ^ 2 = T - t₀ := by
    rw [mul_pow, hr, hR2, Real.sq_sqrt hq0.le]; field_simp
  obtain ⟨C₀, hC₀, hmain⟩ := lamlou_thm_1_2_7_zero (N := 0) rfl p hp r hr0 hr1 R hR0 1 |Λ|
    one_pos
  set A : ℝ := R ^ (-(((0 : ℕ) : ℝ) + 2) / p) with hA
  set B : ℝ := R ^ (((0 : ℕ) : ℝ) / (((0 : ℕ) : ℝ) + 1)) with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  refine ⟨C₀ * (A + B + 1), by positivity, fun b c f u hb hc hbd hsub _ _ => ?_⟩
  set X₀ : EuclideanSpace ℝ (Fin 0) × ℝ := (0, T) with hX₀
  set Q : Set (EuclideanSpace ℝ (Fin 0) × ℝ) :=
    {X | ‖X.1 - X₀.1‖ < R ∧ X₀.2 - R ^ 2 < X.2 ∧ X.2 < X₀.2} with hQ
  set Qr : Set (EuclideanSpace ℝ (Fin 0) × ℝ) :=
    {X | ‖X.1 - X₀.1‖ < r * R ∧ X₀.2 - (r * R) ^ 2 < X.2 ∧ X.2 < X₀.2} with hQr
  have hnorm0 : ∀ x : EuclideanSpace ℝ (Fin 0), ‖x‖ = 0 := fun x => by
    rw [Subsingleton.elim x 0, norm_zero]
  have hQsub : Q ⊆ Ω ×ˢ Ioc 0 T := by
    intro X hX
    refine ⟨by rw [hΩu]; trivial, ?_, hX.2.2.le⟩
    have := hX.2.1; rw [hR2] at this; simpa [hX₀] using this
  have hclQ : closure Q ⊆ closure Ω ×ˢ Icc 0 T := by
    refine closure_minimal (fun X hX => ⟨subset_closure (by rw [hΩu]; trivial),
      (hQsub hX).2.1.le, (hQsub hX).2.2⟩) ?_
    rw [hΩu, closure_univ]; exact isClosed_univ.prod isClosed_Icc
  have h := hmain R hR0 le_rfl X₀ Q Qr rfl rfl (fun _ => 1) (fun X => -b X) (fun X => -c X) f u
    continuousOn_const (hb.mono hclQ).neg (hc.mono hclQ).neg
    (fun X _ ξ => by simp [hnorm0 ξ])
    (fun X hX => ⟨fun i => i.elim0, by rw [hnorm0]; positivity,
      by rw [abs_neg]; exact (hbd X (hQsub hX)).2.trans (le_abs_self _)⟩)
    (IsParabolicStrongSubsolution.mono hQsub hsub)
  have hQrm : MeasurableSet Qr := by
    refine IsOpen.measurableSet ?_
    exact (isOpen_lt (continuous_fst.sub continuous_const).norm continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const))
  rw [ae_restrict_iff' hQrm] at h
  have hT0 : ∀ᵐ X : EuclideanSpace ℝ (Fin 0) × ℝ, X.2 ≠ T := by
    rw [ae_iff]
    simp only [ne_eq, not_not]
    have : {X : EuclideanSpace ℝ (Fin 0) × ℝ | X.2 = T} = univ ×ˢ {T} := by ext X; simp
    rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hU : eLpNorm (fun X => max (u X) 0) (ENNReal.ofReal p) (volume.restrict Q) ≤
      eLpNorm (fun X => max (u X) 0) (ENNReal.ofReal p) (volume.restrict (Ω ×ˢ Ioc 0 T)) :=
    eLpNorm_mono_measure _ (Measure.restrict_mono hQsub le_rfl)
  have hF : eLpNorm f (ENNReal.ofReal (((0 : ℕ) : ℝ) + 1)) (volume.restrict Q) ≤
      eLpNorm f (ENNReal.ofReal (((0 : ℕ) : ℝ) + 1)) (volume.restrict (Ω ×ˢ Ioc 0 T)) :=
    eLpNorm_mono_measure _ (Measure.restrict_mono hQsub le_rfl)
  rw [ae_restrict_iff' ((by rw [hΩu]; exact MeasurableSet.univ : MeasurableSet Ω).prod
    measurableSet_Ioc)]
  filter_upwards [h, hT0] with X hX hXT hXm
  have hXQr : X ∈ Qr := by
    refine ⟨by rw [hnorm0]; positivity, ?_, lt_of_le_of_ne hXm.2.2 hXT⟩
    simp only [hX₀, hrR]; linarith [hXm.2.1]
  refine (hX hXQr).trans ?_
  rw [ENNReal.ofReal_mul hC₀.le, mul_assoc]
  refine mul_le_mul_right ?_ _
  have hA' : ENNReal.ofReal A ≤ ENNReal.ofReal (A + B + 1) :=
    ENNReal.ofReal_le_ofReal (le_add_of_le_of_nonneg (le_add_of_nonneg_right hB0) zero_le_one)
  have hB' : ENNReal.ofReal B ≤ ENNReal.ofReal (A + B + 1) :=
    ENNReal.ofReal_le_ofReal (le_add_of_le_of_nonneg (le_add_of_nonneg_left hA0) zero_le_one)
  rw [mul_add]
  exact add_le_add ((mul_le_mul_left hA' _).trans (mul_le_mul_right hU _))
    ((mul_le_mul_left hB' _).trans (mul_le_mul_right hF _))

end ReactionDiffusionLib.LamLou.Internal.Ch01Refl

end
