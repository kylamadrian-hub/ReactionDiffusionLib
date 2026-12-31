/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueStrongSolution
import ReactionDiffusionLib.LamLou.Internal.StrongMax.Lemma135Main
import ReactionDiffusionLib.LamLou.Internal.StrongMax.SmoothW2p
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakDeriv
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Setting

/-!
# Maximum principle, strong positivity and uniqueness for strong solutions

Lam–Lou, proof of Theorem 1.3.6 (p. 16): after the shift, `c ≤ −1`, the solution operator `T` of
`L v = f`, `B v = 0` is well defined and strongly monotone ("by the classical maximum principle").
Here this is derived from the touching lemma (Lemma 1.3.5, internal form
`StrongMax.lemma135_main`) for strong solutions in the sense of `IsObliqueStrongSolution`, when
`c < 0` in `Ω`:
* (weak maximum principle) `L w = f ≥ 0`, `B w = 0` imply `w ≥ 0` on `Ω̄`: apply the touching
  lemma to `w − min w`;
* (strong positivity) if moreover `f` is continuous, `f ≥ 0`, `f ≢ 0`, then `w > 0` on `Ω̄`;
* (uniqueness) two strong solutions with the same right-hand side agree on `Ω̄`.

## Main statements

* `nonneg_of_isObliqueStrongSolution`
* `pos_of_isObliqueStrongSolution`
* `eqOn_closure_of_isObliqueStrongSolution`
-/

public section

open MeasureTheory Set Metric Filter
open scoped ENNReal

namespace ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

open ReactionDiffusionLib.GilbargTrudinger ReactionDiffusionLib.LamLou.StrongMax

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) → ℝ}

/-- If `z ≥ 0` on `Ω`, `z` is continuous on `Ω̄` and vanishes at a point of `Ω̄`, then
`inf_Ω z = 0`. -/
theorem sInf_image_eq_zero {z : EuclideanSpace ℝ (Fin N) → ℝ} (hz : ContinuousOn z (closure Ω))
    (hnn : ∀ x ∈ Ω, 0 ≤ z x) {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ closure Ω)
    (hz₀ : z x₀ = 0) : sInf (z '' Ω) = 0 := by
  have hne : Ω.Nonempty := closure_nonempty_iff.mp ⟨x₀, hx₀⟩
  have hbdd : BddBelow (z '' Ω) := ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact hnn y hy⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (le_csInf (hne.image z) (by rintro _ ⟨y, hy, rfl⟩; exact hnn y hy))
  obtain ⟨δ, hδ, hcδ⟩ := Metric.continuousWithinAt_iff.mp (hz x₀ hx₀) ε hε
  obtain ⟨y, hy, hyx⟩ := Metric.mem_closure_iff.mp hx₀ δ hδ
  have h1 := hcδ (subset_closure hy) (by rw [dist_comm]; exact hyx)
  rw [hz₀, Real.dist_eq, sub_zero] at h1
  have h2 : sInf (z '' Ω) ≤ z y := csInf_le hbdd ⟨y, hy, rfl⟩
  linarith [le_abs_self (z y)]

/-- A `W^{2,q}` function constant on the open bounded set `Ω` has `L w = c κ` a.e. in `Ω`. -/
theorem strongOp_ae_eq_of_eqOn_const (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {q : ℝ≥0∞} {w : EuclideanSpace ℝ (Fin N) → ℝ} {Dw : Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    {D2w : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ} (hW : HasW2pWeakDerivs Ω q w Dw D2w)
    {κ : ℝ} (hκ : ∀ x ∈ Ω, w x = κ) :
    ∀ᵐ x ∂(volume.restrict Ω), strongOp a b c w Dw D2w x = c x * κ := by
  have hK : HasW2pWeakDerivs Ω q (fun x => κ * 1) (fun _ x => κ * 0) (fun _ _ x => κ * 0) :=
    StrongMax.HasW2pWeakDerivs.const_mul (hasW2pWeakDerivs_one hΩb hW.1) κ
  have hww : w =ᵐ[volume.restrict Ω] fun x => κ * 1 :=
    (ae_restrict_iff' hΩ.measurableSet).mpr (Eventually.of_forall fun x hx => by
      simp [hκ x hx])
  have hD : ∀ i, Dw i =ᵐ[volume.restrict Ω] fun _ => (0 : ℝ) := fun i =>
    (HasW2pWeakDerivs.ae_eq_grad hΩ hW hK hww i).mono fun x hx => by simpa using hx
  have hD2 : ∀ i j, D2w i j =ᵐ[volume.restrict Ω] fun _ => (0 : ℝ) := fun i j =>
    (HasW2pWeakDerivs.ae_eq_hess hΩ hW hK hww i j).mono fun x hx => by simpa using hx
  have hall : ∀ᵐ x ∂(volume.restrict Ω), (∀ i, Dw i x = 0) ∧ ∀ i j, D2w i j x = 0 := by
    exact (ae_all_iff.mpr hD).and (ae_all_iff.mpr fun i => ae_all_iff.mpr (hD2 i))
  filter_upwards [hall, hww] with x hx hwx
  simp only [strongOp, hx.1, hx.2, mul_zero, Finset.sum_const_zero, zero_add]
  rw [hwx, mul_one]

/-- An a.e. statement that fails everywhere on a nonempty open set is impossible. -/
theorem false_of_ae_restrict_of_isOpen (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    {P : EuclideanSpace ℝ (Fin N) → Prop} (hP : ∀ᵐ x ∂(volume.restrict Ω), P x)
    (hnot : ∀ x ∈ Ω, ¬ P x) : False := by
  have h1 : ∀ᵐ x ∂(volume.restrict Ω), False := by
    filter_upwards [hP, ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
    exact hnot x hxΩ hx
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at h1
  exact (hΩ.measure_pos volume hne).ne' h1

/-- The exponent used to apply the touching lemma. -/
theorem lt_exponent (N : ℕ) : (N : ℝ≥0∞) < (N + 2 : ℕ) := by exact_mod_cast (by omega)

/-- **Weak maximum principle for strong solutions.** In the setting of Lam–Lou Chapter 1 with
`c < 0` in `Ω`, a strong solution of `L w = f`, `B w = 0` with `f ≥ 0` a.e. is `≥ 0` on `Ω̄`. -/
theorem nonneg_of_isObliqueStrongSolution (hset : IsObliqueEllipticSetting Ω a b c p p0)
    (hc : ∀ x ∈ Ω, c x < 0) {w f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hw : IsObliqueStrongSolution Ω a b c p p0 w f)
    (hf : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ f x) : ∀ x ∈ closure Ω, 0 ≤ w x := by
  obtain ⟨hwc, Dw, D2w, hW, hDc, heq, hB⟩ := hw
  have hΩo := setting_isOpen hset
  have hΩb := setting_isBounded hset
  have hne : Ω.Nonempty := (setting_isConnected hset).nonempty
  have hWq := hW ((N + 2 : ℕ) : ℝ≥0∞) (by exact_mod_cast (by omega)) (ENNReal.natCast_lt_top _)
  obtain ⟨x₀, hx₀, hmin⟩ := (setting_isCompact_closure hset).exists_isMinOn hne.closure hwc
  by_contra hneg
  push Not at hneg
  obtain ⟨x₁, hx₁, hx₁neg⟩ := hneg
  set m := w x₀ with hm
  have hm0 : m < 0 := lt_of_le_of_lt (hmin hx₁) hx₁neg
  -- `z = w − m` touches zero at `x₀`
  set z : EuclideanSpace ℝ (Fin N) → ℝ := fun x => w x - m with hz
  have hWz : HasW2pWeakDerivs Ω ((N + 2 : ℕ) : ℝ≥0∞) z Dw D2w := by
    have h := StrongMax.HasW2pWeakDerivs.add hWq
      (StrongMax.HasW2pWeakDerivs.const_mul (hasW2pWeakDerivs_one hΩb hWq.1) (-m))
    refine HasW2pWeakDerivs.congr_ae h (Eventually.of_forall fun x => ?_)
      (fun i => Eventually.of_forall fun x => ?_) (fun i j => Eventually.of_forall fun x => ?_)
    · simp [hz, sub_eq_add_neg]
    · simp
    · simp
  have hzc : ContinuousOn z (closure Ω) := hwc.sub continuousOn_const
  have hznn : ∀ x ∈ Ω, 0 ≤ z x := fun x hx => sub_nonneg.mpr (hmin (subset_closure hx))
  have hzop : ∀ x, strongOp a b c z Dw D2w x = strongOp a b c w Dw D2w x - c x * m := by
    intro x; simp only [strongOp, hz]; ring
  have hLz : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ -strongOp a b c z Dw D2w x := by
    filter_upwards [heq, hf, ae_restrict_mem hΩo.measurableSet] with x hx hfx hxΩ
    rw [hzop, neg_sub, ← neg_neg (strongOp a b c w Dw D2w x), hx]
    nlinarith [hc x hxΩ]
  have hBz : ∀ x ∈ frontier Ω, 0 ≤ ∑ i, p x i * Dw i x + p0 x * z x := by
    intro x hx
    have h1 := hB x hx
    have h2 := hset.2.2.2.2.2.2 x hx
    simp only [hz, mul_sub]
    nlinarith
  have hinf := sInf_image_eq_zero hzc hznn hx₀ (by simp [hz, hm])
  have hz0 := lemma135_main hset.1 hset.2.1 hset.2.2.1 hset.2.2.2.1 hset.2.2.2.2.1
    hset.2.2.2.2.2.1 (lt_exponent N) hWz hzc hDc hznn hLz hBz hinf
  -- then `w ≡ m`, and `L w = −c m < 0`, contradicting `f ≥ 0`
  have hwm : ∀ x ∈ Ω, w x = m := fun x hx => by
    have := hz0 x (subset_closure hx); simp only [hz] at this; linarith
  have hop := strongOp_ae_eq_of_eqOn_const (a := a) (b := b) (c := c) hΩo hΩb hWq hwm
  refine false_of_ae_restrict_of_isOpen hΩo hne (heq.and (hf.and hop)) fun x hxΩ h => ?_
  obtain ⟨h1, h2, h3⟩ := h
  rw [h3] at h1
  nlinarith [hc x hxΩ]

/-- **Strong positivity.** With `c < 0` in `Ω`, a strong solution of `L w = f`, `B w = 0` with
`f` continuous on `Ω`, `f ≥ 0` and `f ≢ 0` is `> 0` on `Ω̄`. -/
theorem pos_of_isObliqueStrongSolution (hset : IsObliqueEllipticSetting Ω a b c p p0)
    (hc : ∀ x ∈ Ω, c x < 0) {w f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hw : IsObliqueStrongSolution Ω a b c p p0 w f) (hfc : ContinuousOn f Ω)
    (hf : ∀ x ∈ Ω, 0 ≤ f x) (hf0 : ∃ x ∈ Ω, f x ≠ 0) : ∀ x ∈ closure Ω, 0 < w x := by
  have hΩo := setting_isOpen hset
  have hΩb := setting_isBounded hset
  have hnn := nonneg_of_isObliqueStrongSolution hset hc hw
    ((ae_restrict_iff' hΩo.measurableSet).mpr (Eventually.of_forall hf))
  obtain ⟨hwc, Dw, D2w, hW, hDc, heq, hB⟩ := hw
  have hWq := hW ((N + 2 : ℕ) : ℝ≥0∞) (by exact_mod_cast (by omega)) (ENNReal.natCast_lt_top _)
  by_contra hneg
  push Not at hneg
  obtain ⟨x₀, hx₀, hx₀le⟩ := hneg
  have hw0 : w x₀ = 0 := le_antisymm hx₀le (hnn x₀ hx₀)
  have hinf := sInf_image_eq_zero hwc (fun x hx => hnn x (subset_closure hx)) hx₀ hw0
  have hLw : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ -strongOp a b c w Dw D2w x := by
    filter_upwards [heq, ae_restrict_mem hΩo.measurableSet] with x hx hxΩ
    rw [hx]; exact hf x hxΩ
  have hBw : ∀ x ∈ frontier Ω, 0 ≤ ∑ i, p x i * Dw i x + p0 x * w x := fun x hx =>
    (hB x hx).symm.le
  have hz := lemma135_main hset.1 hset.2.1 hset.2.2.1 hset.2.2.2.1 hset.2.2.2.2.1
    hset.2.2.2.2.2.1 (lt_exponent N) hWq hwc hDc (fun x hx => hnn x (subset_closure hx)) hLw
    hBw hinf
  have hop := strongOp_ae_eq_of_eqOn_const (a := a) (b := b) (c := c) hΩo hΩb hWq (κ := 0)
    fun x hx => hz x (subset_closure hx)
  -- `f = 0` a.e. in `Ω`, but `f ≠ 0` on a nonempty open subset
  obtain ⟨x₁, hx₁, hfx₁⟩ := hf0
  set U := Ω ∩ f ⁻¹' {0}ᶜ with hU
  have hUo : IsOpen U := hfc.isOpen_inter_preimage hΩo isOpen_compl_singleton
  have hfz : ∀ᵐ x ∂(volume.restrict U), f x = 0 := by
    have h : ∀ᵐ x ∂(volume.restrict Ω), f x = 0 := by
      filter_upwards [heq, hop] with x h1 h2
      rw [← h1, h2]; simp
    exact ae_restrict_of_ae_restrict_of_subset inter_subset_left h
  exact false_of_ae_restrict_of_isOpen hUo ⟨x₁, hx₁, hfx₁⟩ hfz fun x hx => hx.2

/-- The difference of two strong solutions is a strong solution with the difference of the
right-hand sides. -/
theorem IsObliqueStrongSolution.sub' {w₁ w₂ f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (h₁ : IsObliqueStrongSolution Ω a b c p p0 w₁ f₁)
    (h₂ : IsObliqueStrongSolution Ω a b c p p0 w₂ f₂) :
    IsObliqueStrongSolution Ω a b c p p0 (fun x => w₁ x - w₂ x) (fun x => f₁ x - f₂ x) := by
  obtain ⟨hc₁, D₁, E₁, hW₁, hD₁, he₁, hB₁⟩ := h₁
  obtain ⟨hc₂, D₂, E₂, hW₂, hD₂, he₂, hB₂⟩ := h₂
  refine ⟨hc₁.sub hc₂, fun i x => D₁ i x - D₂ i x, fun i j x => E₁ i j x - E₂ i j x,
    fun q hq hq' => ?_, fun i => (hD₁ i).sub (hD₂ i), ?_, fun x hx => ?_⟩
  · refine HasW2pWeakDerivs.congr_ae (StrongMax.HasW2pWeakDerivs.add (hW₁ q hq hq')
      (StrongMax.HasW2pWeakDerivs.const_mul (hW₂ q hq hq') (-1)))
      (Eventually.of_forall fun x => ?_) (fun i => Eventually.of_forall fun x => ?_)
      (fun i j => Eventually.of_forall fun x => ?_) <;> simp [sub_eq_add_neg]
  · filter_upwards [he₁, he₂] with x h1 h2
    rw [← h1, ← h2]; simp only [strongOp]; ring_nf
    simp only [Finset.sum_sub_distrib]; ring
  · have := congrArg₂ (· - ·) (hB₁ x hx) (hB₂ x hx)
    simp only [sub_zero] at this
    rw [← this]; simp only [mul_sub, Finset.sum_sub_distrib]; ring

/-- **Uniqueness of strong solutions** (`c < 0` in `Ω`): two strong solutions of `L w = f`,
`B w = 0` agree on `Ω̄`. -/
theorem eqOn_closure_of_isObliqueStrongSolution (hset : IsObliqueEllipticSetting Ω a b c p p0)
    (hc : ∀ x ∈ Ω, c x < 0) {w₁ w₂ f : EuclideanSpace ℝ (Fin N) → ℝ}
    (h₁ : IsObliqueStrongSolution Ω a b c p p0 w₁ f)
    (h₂ : IsObliqueStrongSolution Ω a b c p p0 w₂ f) : EqOn w₁ w₂ (closure Ω) := by
  have hz : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ f x - f x := Eventually.of_forall fun x => by simp
  have h12 := nonneg_of_isObliqueStrongSolution hset hc
    (IsObliqueStrongSolution.sub' h₁ h₂) hz
  have h21 := nonneg_of_isObliqueStrongSolution hset hc
    (IsObliqueStrongSolution.sub' h₂ h₁) hz
  intro x hx
  linarith [h12 x hx, h21 x hx]

end ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

end
