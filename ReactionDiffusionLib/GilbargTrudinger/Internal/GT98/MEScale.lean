/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.StrongME
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The measure estimate at every level

`ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.exists_mul_volume_ball_le_lot_of_wkp` applied
to `s⁻¹ W` for every level `s ≥ s₀` and every ball `B̄(z, r) ⊆ Ω₀ = B(c₁, ρ₁)`, in the form of the
hypothesis of `ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.small_weak_harnack`.

## Main statements

* `ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.measureEstimate_levels`
-/

public section

noncomputable section

open Metric MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal

namespace ReactionDiffusionLib.GilbargTrudinger.Internal.GT98

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [DecidableEq ι] in
/-- A closed ball inside an open ball has the smaller radius. -/
theorem le_of_closedBall_subset_ball {z c : EuclideanSpace ℝ ι} {r ρ : ℝ} (hr : 0 < r)
    (h : closedBall z r ⊆ ball c ρ) : r ≤ ρ := by
  have : Nontrivial (EuclideanSpace ℝ ι) := inferInstance
  have h1 := measure_mono (μ := volume) h
  rw [Measure.addHaar_closedBall _ _ hr.le] at h1
  by_contra hlt
  push Not at hlt
  have hρ : 0 < ρ := by
    have := h (mem_closedBall_self hr.le); exact pos_of_mem_ball this
  rw [Measure.addHaar_ball _ _ hρ.le] at h1
  have hω : volume (ball (0 : EuclideanSpace ℝ ι) 1) ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
  have hωt : volume (ball (0 : EuclideanSpace ℝ ι) 1) ≠ ∞ := measure_ball_lt_top.ne
  rw [ENNReal.mul_le_mul_iff_left hω hωt, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have := pow_lt_pow_left₀ hlt hρ.le (Module.finrank_pos (R := ℝ)
    (M := EuclideanSpace ℝ ι)).ne'
  linarith

omit [Nonempty ι] [DecidableEq ι] in
theorem smul_lot_eq (s c u : ℝ) (A G : ι → ι → ℝ) (B H : ι → ℝ) :
    s * (∑ i, ∑ j, A i j * G i j + ∑ i, B i * H i + c * -u) =
      ∑ i, ∑ j, A i j * (s * G i j) + ∑ i, B i * (s * H i) + c * -(s * u) := by
  rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    · exact Finset.sum_congr rfl fun i _ ↦ by ring
  · ring

/-- **The measure estimate at every level.** -/
theorem measureEstimate_levels [Fact (1 ≤ (Fintype.card ι : ℝ≥0∞))] {κ : ℝ} (hκ : 0 < κ) :
    ∃ M μ ε₀ ε₁ : ℝ, 0 < M ∧ 0 < μ ∧ 0 < ε₀ ∧ 0 < ε₁ ∧
      ∀ ⦃Lam Λ' β γ₀ ρ₁ s₀ : ℝ⦄ ⦃c₁ : EuclideanSpace ℝ ι⦄
        ⦃a : EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄ ⦃b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι⦄
        ⦃c₀ ū f : EuclideanSpace ℝ ι → ℝ⦄ ⦃Ω : Opens (EuclideanSpace ℝ ι)⦄
        (W : Wkp volume Ω (Fintype.card ι : ℝ≥0∞) 2),
        ball c₁ ρ₁ ⊆ Ω → 0 < s₀ →
        UniformlyEllipticOn (ball c₁ ρ₁) a 1 Lam → Lam ≤ κ →
        (∀ x ∈ ball c₁ ρ₁, (a x).IsSymm) → (∀ x ∈ ball c₁ ρ₁, ∀ i j, |a x i j| ≤ Λ') →
        (∀ x ∈ ball c₁ ρ₁, ‖b x‖ ≤ β) → (∀ x ∈ ball c₁ ρ₁, |c₀ x| ≤ γ₀) →
        β * ρ₁ ≤ ε₁ → γ₀ * ρ₁ ^ 2 ≤ ε₁ → 0 ≤ β → 0 ≤ γ₀ →
        ContinuousOn ū Ω →
        (Wkp.value 2 W : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume.restrict Ω] (fun x ↦ -ū x) →
        (∀ x ∈ ball c₁ ρ₁, 0 ≤ ū x) →
        (∀ᵐ x ∂volume.restrict (ball c₁ ρ₁), -f x ≤
          ∑ i, ∑ j, a x i j * Wkp.iteratedGradient 1 W x (EuclideanSpace.single j 1) i +
            ∑ i, b x i * Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 W) x i + c₀ x * -ū x) →
        ENNReal.ofReal ρ₁ * eLpNorm (fun x ↦ (f x)⁺) (Fintype.card ι)
          (volume.restrict (ball c₁ ρ₁)) ≤ ENNReal.ofReal (ε₀ * s₀) →
        ∀ (z : EuclideanSpace ℝ ι) (r s : ℝ), 0 < r → closedBall z r ⊆ ball c₁ ρ₁ → s₀ ≤ s →
          (∃ x ∈ ball z (r / 2), ū x ≤ s / 2) →
          ENNReal.ofReal μ * volume (ball z (r / (8 * √(Fintype.card ι)))) ≤
            volume ({x | ū x < M * s} ∩ ball z (r / (8 * √(Fintype.card ι)))) := by
  have hsn : 0 < √(Fintype.card ι : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  have hsn1 : 1 ≤ √(Fintype.card ι : ℝ) :=
    Real.one_le_sqrt.2 (Nat.one_le_cast.2 Fintype.card_pos)
  obtain ⟨M, μ, ε₀, ε₁, hM, hμ, hε₀, hε₁, H⟩ := exists_mul_volume_ball_le_lot_of_wkp (ι := ι) hκ
    (θ := 1 / (8 * √(Fintype.card ι))) (by positivity)
    (by rw [div_le_one (by positivity)]; linarith) (τ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨M, μ, ε₀, ε₁, hM, hμ, hε₀, hε₁, ?_⟩
  intro Lam Λ' β γ₀ ρ₁ s₀ c₁ a b c₀ ū f Ω W hΩ hs₀ ha hLam hsymm haΛ hb hc₀ hbR hcR hβ hγ hcont
    hW hnn hsub hf z r s hr hzr hs hx
  have hs0 : 0 < s := hs₀.trans_le hs
  have hrρ : r ≤ ρ₁ := le_of_closedBall_subset_ball hr hzr
  have hB : ball z r ⊆ ball c₁ ρ₁ := ball_subset_closedBall.trans hzr
  -- The rescaled Sobolev function `s⁻¹ W`.
  set W' := s⁻¹ • W
  have hval : (Wkp.value 2 W' : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume.restrict Ω]
      fun x ↦ -(s⁻¹ * ū x) := by
    have e : Wkp.value 2 W' = s⁻¹ • Wkp.value 2 W := Wkp.value_smul 2 s⁻¹ W
    rw [e]
    filter_upwards [Lp.coeFn_smul s⁻¹ (Wkp.value 2 W), hW] with x h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]; ring
  have hg1 : (Wkp.iteratedGradient 1 W' : EuclideanSpace ℝ ι → _) =ᵐ[volume.restrict Ω]
      s⁻¹ • (Wkp.iteratedGradient 1 W : EuclideanSpace ℝ ι → _) := by
    have e : Wkp.iteratedGradient 1 W' = s⁻¹ • Wkp.iteratedGradient 1 W := by
      rw [← Wkp.iteratedGradientL_apply, ← Wkp.iteratedGradientL_apply]
      exact map_smul (Wkp.iteratedGradientL (mu := volume) (Omega := Ω) 1) s⁻¹ W
    rw [e]; exact Lp.coeFn_smul _ _
  have hg0 : (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 W') : EuclideanSpace ℝ ι → _)
      =ᵐ[volume.restrict Ω]
      s⁻¹ • (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 W) : EuclideanSpace ℝ ι → _) := by
    have e1 : Wkp.lowerOrder 1 W' = s⁻¹ • Wkp.lowerOrder 1 W := by
      rw [← Wkp.lowerOrderL_apply, ← Wkp.lowerOrderL_apply]
      exact map_smul (Wkp.lowerOrderL (mu := volume) (Omega := Ω) 1) s⁻¹ W
    have e : Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 W') =
        s⁻¹ • Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 W) := by
      rw [e1, ← Wkp.iteratedGradientL_apply, ← Wkp.iteratedGradientL_apply]
      exact map_smul (Wkp.iteratedGradientL (mu := volume) (Omega := Ω) 0) s⁻¹ _
    rw [e]; exact Lp.coeFn_smul _ _
  have hsub' : ∀ᵐ x ∂volume.restrict (ball z r), -(s⁻¹ * f x) ≤
      ∑ i, ∑ j, a x i j * Wkp.iteratedGradient 1 W' x (EuclideanSpace.single j 1) i +
        ∑ i, b x i * Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 W') x i +
          c₀ x * -(s⁻¹ * ū x) := by
    have hΩr : ∀ᵐ x ∂volume.restrict (ball z r), x ∈ (Ω : Set (EuclideanSpace ℝ ι)) →
        (Wkp.iteratedGradient 1 W' : EuclideanSpace ℝ ι → _) x =
          (s⁻¹ • (Wkp.iteratedGradient 1 W : EuclideanSpace ℝ ι → _)) x ∧
        (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 W') : EuclideanSpace ℝ ι → _) x =
          (s⁻¹ • (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 W) :
            EuclideanSpace ℝ ι → _)) x := by
      have h := (hg1.and hg0)
      rw [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet] at *
      exact ae_restrict_of_ae (by simpa using h)
    filter_upwards [hΩr, ae_restrict_of_ae_restrict_of_subset hB hsub,
      ae_restrict_mem measurableSet_ball] with x hx1 hx2 hx3
    obtain ⟨e1, e2⟩ := hx1 (hΩ (hB hx3))
    rw [e1, e2]
    have hs' : 0 < s⁻¹ := inv_pos.2 hs0
    calc -(s⁻¹ * f x) = s⁻¹ * -f x := by ring
      _ ≤ s⁻¹ * (∑ i, ∑ j, a x i j * Wkp.iteratedGradient 1 W x (EuclideanSpace.single j 1) i +
            ∑ i, b x i * Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 W) x i + c₀ x * -ū x) :=
          mul_le_mul_of_nonneg_left hx2 hs'.le
      _ = _ := by
          refine (smul_lot_eq s⁻¹ (c₀ x) (ū x) (fun i j ↦ a x i j)
            (fun i j ↦ Wkp.iteratedGradient 1 W x (EuclideanSpace.single j 1) i) (fun i ↦ b x i)
            (fun i ↦ Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 W) x i)).trans ?_
          rfl
  have hf' : ENNReal.ofReal r * eLpNorm (fun x ↦ (s⁻¹ * f x)⁺) (Fintype.card ι)
      (volume.restrict (ball z r)) ≤ ENNReal.ofReal (ε₀ * 1) := by
    have e : (fun x ↦ (s⁻¹ * f x)⁺) = s⁻¹ • fun x ↦ (f x)⁺ := by
      funext x
      simp only [Pi.smul_apply, smul_eq_mul, posPart_def,
        mul_max_of_nonneg _ _ (inv_pos.2 hs0).le, mul_zero]
    rw [e, eLpNorm_const_smul, Real.eNorm_eq_ofReal (inv_pos.2 hs0).le]
    calc ENNReal.ofReal r * (ENNReal.ofReal s⁻¹ * eLpNorm (fun x ↦ (f x)⁺) (Fintype.card ι)
          (volume.restrict (ball z r)))
        ≤ ENNReal.ofReal s⁻¹ * (ENNReal.ofReal ρ₁ * eLpNorm (fun x ↦ (f x)⁺) (Fintype.card ι)
          (volume.restrict (ball c₁ ρ₁))) := by
          rw [mul_left_comm]
          gcongr
      _ ≤ ENNReal.ofReal s⁻¹ * ENNReal.ofReal (ε₀ * s₀) := by gcongr
      _ = ENNReal.ofReal (ε₀ * (s₀ / s)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ ≤ ENNReal.ofReal (ε₀ * 1) := by
          gcongr
          rw [div_le_one hs0]; exact hs
  have hcl : closedBall z r ⊆ Ω := hzr.trans hΩ
  obtain ⟨x, hxb, hxs⟩ := hx
  have key := H (lam := 1) (Lam := Lam) (Λ' := Λ') (R := r) (β := β) (γ₀ := γ₀) (c := z) (a := a)
    (b := b) (c₀ := c₀) (ū := fun x ↦ s⁻¹ * ū x) (f := fun x ↦ s⁻¹ * f x) (Ω := Ω) W' hr hcl
    (ha.mono_set hB) (by linarith) (fun x hx ↦ hsymm x (hB hx)) (fun x hx ↦ haΛ x (hB hx))
    (fun x hx ↦ hb x (hB hx)) (fun x hx ↦ hc₀ x (hB hx))
    (by nlinarith) (by nlinarith [sq_nonneg r, pow_le_pow_left₀ hr.le hrρ 2])
    (continuousOn_const.mul hcont) hval
    (fun x hx ↦ mul_nonneg (inv_pos.2 hs0).le (hnn x (hzr hx))) hsub' hf'
    ⟨x, by rwa [show 1 / 2 * r = r / 2 by ring], by
      rw [inv_mul_le_iff₀ hs0]; linarith⟩
  have e1 : 1 / (8 * √(Fintype.card ι : ℝ)) * r = r / (8 * √(Fintype.card ι)) := by ring
  rw [e1] at key
  refine key.trans (measure_mono fun y hy ↦ ⟨?_, hy.2⟩)
  have := hy.1
  simp only [Set.mem_ofPred_eq] at this ⊢
  rw [inv_mul_lt_iff₀ hs0] at this
  linarith

end ReactionDiffusionLib.GilbargTrudinger.Internal.GT98

end
