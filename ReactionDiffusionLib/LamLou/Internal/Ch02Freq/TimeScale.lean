/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Freq.WeakScale
public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicPrincipalEigenvalue
import ReactionDiffusionLib.LamLou.Internal.Ch01KS.KSUnit

/-!
# Periodic strong solutions under a time dilation (internal)

Also used for Remark 2.2.15. For `κ > 0`, `m ∈ ℝ` and
`e = tscale κ : (x, s) ↦ (x, κ s)`: if `u` is a periodic strong solution of
`u_t − a^{ij} D_{ij} u − b^i D_i u − c u = f` on `Ω × (0, T]` with `B u = 0` and period `T`,
then `u' = m (u ∘ e)` is a periodic strong solution of the problem with coefficients
`κ a ∘ e, κ b ∘ e, κ c ∘ e`, boundary operator `(p ∘ e, p⁰ ∘ e)`, right side `m κ (f ∘ e)` and
period `T' = T / κ` (`isPeriodicStrong_tscale`). The coefficients are given up to pointwise
equality, so the lemma applies to `c(x, τ t)`-type potentials without rewriting.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Freq

open MeasureTheory Set ReactionDiffusionLib.ParabolicEmbedding
open scoped ENNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

theorem mem_Ioc_iff_mul {κ : ℝ} (hκ : 0 < κ) {T T' : ℝ} (hT : κ * T' = T) (s : ℝ) :
    κ * s ∈ Ioc 0 T ↔ s ∈ Ioc 0 T' := by
  subst hT
  simp only [mem_Ioc, mul_pos_iff_of_pos_left hκ, mul_le_mul_iff_right₀ hκ]

theorem mem_Icc_iff_mul {κ : ℝ} (hκ : 0 < κ) {T T' : ℝ} (hT : κ * T' = T) (s : ℝ) :
    κ * s ∈ Icc 0 T ↔ s ∈ Icc 0 T' := by
  subst hT
  simp only [mem_Icc, mul_nonneg_iff_of_pos_left hκ, mul_le_mul_iff_right₀ hκ]

/-- The cylinder `Ω × (0, T]` pulls back to `Ω × (0, T/κ]`. -/
theorem preimage_tscale_Ioc (Ω : Set E) {κ : ℝ} (hκ : 0 < κ) {T T' : ℝ} (hT : κ * T' = T) :
    tscale κ hκ.ne' ⁻¹' (Ω ×ˢ Ioc 0 T) = Ω ×ˢ Ioc 0 T' := by
  ext X
  simp only [mem_preimage, tscale_apply, mem_prod, mem_Ioc_iff_mul hκ hT]

/-- **Strong solutions under a time dilation and a constant factor.** -/
theorem strongSol_tscale {q : ℝ} {Q : Set (E × ℝ)} (hQ : MeasurableSet Q) {κ : ℝ} (hκ : 0 < κ)
    (m : ℝ) {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E} {c f u : E × ℝ → ℝ}
    (h : IsParabolicStrongSolution q Q a b c f u) :
    IsParabolicStrongSolution q (tscale κ hκ.ne' ⁻¹' Q)
      (fun X => κ • a (tscale κ hκ.ne' X)) (fun X => κ • b (tscale κ hκ.ne' X))
      (fun X => κ * c (tscale κ hκ.ne' X)) (fun X => m * (κ * f (tscale κ hκ.ne' X)))
      (fun X => m * u (tscale κ hκ.ne' X)) := by
  set e := tscale (N := N) κ hκ.ne' with he_def
  obtain ⟨ut, ux, uxx, hW, hae⟩ := h
  have hW1 := isW21pSobolev_tscale hQ hκ hW
  have hW2 : IsW21pSobolev q (e ⁻¹' Q) (fun X => (u (e X) : ℂ))
      (fun X => ((κ * ut (e X) : ℝ) : ℂ)) (fun i X => (ux i (e X) : ℂ))
      (fun i j X => (uxx i j (e X) : ℂ)) := by
    convert hW1 using 2 with X
    push_cast
    rfl
  refine ⟨fun X => m * (κ * ut (e X)), fun i X => m * ux i (e X), fun i j X => m * uxx i j (e X),
    Ch01KS.isW21pSobolev_const_mul m hW2, ?_⟩
  set a' : ℝ≥0∞ := ENNReal.ofReal |κ⁻¹|
  have heQ : MeasurePreserving e (volume.restrict (e ⁻¹' Q)) ((a' • volume).restrict Q) :=
    (measurePreserving_tscale κ hκ.ne').restrict_preimage hQ
  have hae' : ∀ᵐ X ∂((a' • volume).restrict Q),
      ut X - ∑ i, ∑ j, a X i j * uxx i j X - ∑ i, b X i * ux i X - c X * u X = f X := by
    rw [Measure.restrict_smul]
    exact Measure.ae_smul_measure hae _
  filter_upwards [heQ.quasiMeasurePreserving.ae hae'] with X hX
  simp only [Matrix.smul_apply, PiLp.smul_apply, smul_eq_mul]
  rw [← hX]
  simp only [mul_sub, Finset.mul_sum]
  ring_nf

/-- The time dilation maps `Ω̄ × [0, T']` into `Ω̄ × [0, T]`. -/
theorem mapsTo_tscale_Icc (Ω : Set E) {κ : ℝ} (hκ : 0 < κ) {T T' : ℝ} (hT : κ * T' = T) :
    MapsTo (fun X : E × ℝ => (X.1, κ * X.2)) (closure Ω ×ˢ Icc 0 T') (closure Ω ×ˢ Icc 0 T) :=
  fun X hX => ⟨hX.1, (mem_Icc_iff_mul hκ hT X.2).2 hX.2⟩

theorem continuous_tscale_fun (κ : ℝ) : Continuous fun X : E × ℝ => (X.1, κ * X.2) :=
  continuous_fst.prodMk (continuous_const.mul continuous_snd)

/-- The data part of a classical boundary inequality under the time dilation and a factor `m`. -/
theorem bdryData_tscale {Ω : Set E} {κ : ℝ} (hκ : 0 < κ) {T T' : ℝ} (hT : κ * T' = T) (m : ℝ)
    {u : E × ℝ → ℝ} {Du : E × ℝ → E →L[ℝ] ℝ} (hcont : ContinuousOn u (closure Ω ×ˢ Icc 0 T))
    (hDc : ContinuousOn Du (closure Ω ×ˢ Icc 0 T))
    (hD : ∀ X ∈ Ω ×ˢ Icc 0 T, HasFDerivAt (fun y => u (y, X.2)) (Du X) X.1) :
    ContinuousOn (fun X => m * u (X.1, κ * X.2)) (closure Ω ×ˢ Icc 0 T') ∧
      ContinuousOn (fun X => m • Du (X.1, κ * X.2)) (closure Ω ×ˢ Icc 0 T') ∧
      ∀ X ∈ Ω ×ˢ Icc 0 T', HasFDerivAt (fun y => m * u (y, κ * X.2))
        (m • Du (X.1, κ * X.2)) X.1 := by
  have hmaps := mapsTo_tscale_Icc Ω hκ hT
  refine ⟨continuousOn_const.mul (hcont.comp (continuous_tscale_fun κ).continuousOn hmaps),
    (continuousOn_const (c := m)).smul (hDc.comp (continuous_tscale_fun κ).continuousOn hmaps),
    fun X hX => ?_⟩
  exact (hD (X.1, κ * X.2) ⟨hX.1, (mem_Icc_iff_mul hκ hT X.2).2 hX.2⟩).const_mul m

/-- A classical boundary subsolution (`B u ≤ 0`) under the time dilation and a factor `m`:
a subsolution for `m ≥ 0`, a supersolution for `m ≤ 0`. -/
theorem sub_tscale {Ω : Set E} {κ : ℝ} (hκ : 0 < κ) {T T' : ℝ} (hT : κ * T' = T) (m : ℝ)
    {p : E × ℝ → E} {p0 u : E × ℝ → ℝ}
    (h : IsParabolicClassicalBoundarySubsolution Ω (Icc 0 T) (Ioc 0 T) p p0 (fun _ => 0) u) :
    (0 ≤ m → IsParabolicClassicalBoundarySubsolution Ω (Icc 0 T') (Ioc 0 T')
      (fun X => p (X.1, κ * X.2)) (fun X => p0 (X.1, κ * X.2)) (fun _ => 0)
      (fun X => m * u (X.1, κ * X.2))) ∧
    (m ≤ 0 → IsParabolicClassicalBoundarySupersolution Ω (Icc 0 T') (Ioc 0 T')
      (fun X => p (X.1, κ * X.2)) (fun X => p0 (X.1, κ * X.2)) (fun _ => 0)
      (fun X => m * u (X.1, κ * X.2))) := by
  obtain ⟨hcont, Du, hDc, hD, hB⟩ := h
  obtain ⟨h1, h2, h3⟩ := bdryData_tscale hκ hT m hcont hDc hD
  have hval : ∀ X ∈ frontier Ω ×ˢ Ioc 0 T',
      (m • Du (X.1, κ * X.2)) (p (X.1, κ * X.2)) + p0 (X.1, κ * X.2) * (m * u (X.1, κ * X.2)) =
        m * (Du (X.1, κ * X.2) (p (X.1, κ * X.2)) + p0 (X.1, κ * X.2) * u (X.1, κ * X.2)) ∧
      Du (X.1, κ * X.2) (p (X.1, κ * X.2)) + p0 (X.1, κ * X.2) * u (X.1, κ * X.2) ≤ 0 :=
    fun X hX => ⟨by simp only [smul_apply, smul_eq_mul]; ring,
      hB (X.1, κ * X.2) ⟨hX.1, (mem_Ioc_iff_mul hκ hT X.2).2 hX.2⟩⟩
  refine ⟨fun hm => ⟨h1, _, h2, h3, fun X hX => ?_⟩, fun hm => ⟨h1, _, h2, h3, fun X hX => ?_⟩⟩
  · obtain ⟨e1, e2⟩ := hval X hX
    rw [e1]
    exact mul_nonpos_of_nonneg_of_nonpos hm e2
  · obtain ⟨e1, e2⟩ := hval X hX
    rw [e1]
    exact mul_nonneg_of_nonpos_of_nonpos hm e2

/-- A classical boundary supersolution (`B u ≥ 0`) under the time dilation and a factor `m`. -/
theorem super_tscale {Ω : Set E} {κ : ℝ} (hκ : 0 < κ) {T T' : ℝ} (hT : κ * T' = T) (m : ℝ)
    {p : E × ℝ → E} {p0 u : E × ℝ → ℝ}
    (h : IsParabolicClassicalBoundarySupersolution Ω (Icc 0 T) (Ioc 0 T) p p0 (fun _ => 0) u) :
    (0 ≤ m → IsParabolicClassicalBoundarySupersolution Ω (Icc 0 T') (Ioc 0 T')
      (fun X => p (X.1, κ * X.2)) (fun X => p0 (X.1, κ * X.2)) (fun _ => 0)
      (fun X => m * u (X.1, κ * X.2))) ∧
    (m ≤ 0 → IsParabolicClassicalBoundarySubsolution Ω (Icc 0 T') (Ioc 0 T')
      (fun X => p (X.1, κ * X.2)) (fun X => p0 (X.1, κ * X.2)) (fun _ => 0)
      (fun X => m * u (X.1, κ * X.2))) := by
  obtain ⟨hcont, Du, hDc, hD, hB⟩ := h
  obtain ⟨h1, h2, h3⟩ := bdryData_tscale hκ hT m hcont hDc hD
  have hval : ∀ X ∈ frontier Ω ×ˢ Ioc 0 T',
      (m • Du (X.1, κ * X.2)) (p (X.1, κ * X.2)) + p0 (X.1, κ * X.2) * (m * u (X.1, κ * X.2)) =
        m * (Du (X.1, κ * X.2) (p (X.1, κ * X.2)) + p0 (X.1, κ * X.2) * u (X.1, κ * X.2)) ∧
      0 ≤ Du (X.1, κ * X.2) (p (X.1, κ * X.2)) + p0 (X.1, κ * X.2) * u (X.1, κ * X.2) :=
    fun X hX => ⟨by simp only [smul_apply, smul_eq_mul]; ring,
      hB (X.1, κ * X.2) ⟨hX.1, (mem_Ioc_iff_mul hκ hT X.2).2 hX.2⟩⟩
  refine ⟨fun hm => ⟨h1, _, h2, h3, fun X hX => ?_⟩, fun hm => ⟨h1, _, h2, h3, fun X hX => ?_⟩⟩
  · obtain ⟨e1, e2⟩ := hval X hX
    rw [e1]
    exact mul_nonneg hm e2
  · obtain ⟨e1, e2⟩ := hval X hX
    rw [e1]
    exact mul_nonpos_of_nonpos_of_nonneg hm e2

/-- **Periodic strong solutions under a time dilation**: `u' = m (u ∘ e)`,
`e(x, s) = (x, κ s)`, solves the dilated problem with period `T'`, `κ T' = T`. -/
theorem isPeriodicStrong_tscale {Ω : Set E} (hΩ : IsOpen Ω) {κ : ℝ} (hκ : 0 < κ) (m : ℝ)
    {T T' : ℝ} (hT : κ * T' = T)
    {a a' : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b b' p p' : E × ℝ → E}
    {c c' p0 p0' u u' f f' : E × ℝ → ℝ}
    (h : IsPeriodicParabolicStrongSolution Ω T a b c p p0 u f)
    (ha : ∀ X, a' X = κ • a (X.1, κ * X.2)) (hb : ∀ X, b' X = κ • b (X.1, κ * X.2))
    (hc : ∀ X, c' X = κ * c (X.1, κ * X.2)) (hp : ∀ X, p' X = p (X.1, κ * X.2))
    (hp0 : ∀ X, p0' X = p0 (X.1, κ * X.2)) (hu : ∀ X, u' X = m * u (X.1, κ * X.2))
    (hf : ∀ X, f' X = m * (κ * f (X.1, κ * X.2))) :
    IsPeriodicParabolicStrongSolution Ω T' a' b' c' p' p0' u' f' := by
  obtain rfl : a' = _ := funext ha
  obtain rfl : b' = _ := funext hb
  obtain rfl : c' = _ := funext hc
  obtain rfl : p' = _ := funext hp
  obtain rfl : p0' = _ := funext hp0
  obtain rfl : u' = _ := funext hu
  obtain rfl : f' = _ := funext hf
  obtain ⟨hs, hsub, hsup, hper⟩ := h
  have hQ : MeasurableSet (Ω ×ˢ Ioc (0 : ℝ) T) := hΩ.measurableSet.prod measurableSet_Ioc
  refine ⟨fun q hq => ?_, ?_, ?_, fun x hx => ?_⟩
  · have h1 := strongSol_tscale hQ hκ m (hs q hq)
    rw [preimage_tscale_Ioc Ω hκ hT] at h1
    exact h1
  · rcases le_total 0 m with hm | hm
    · exact (sub_tscale hκ hT m hsub).1 hm
    · exact (super_tscale hκ hT m hsup).2 hm
  · rcases le_total 0 m with hm | hm
    · exact (super_tscale hκ hT m hsup).1 hm
    · exact (sub_tscale hκ hT m hsub).2 hm
  · simp only [mul_zero, hT]
    rw [hper x hx]

end ReactionDiffusionLib.LamLou.Internal.Ch02Freq

end
