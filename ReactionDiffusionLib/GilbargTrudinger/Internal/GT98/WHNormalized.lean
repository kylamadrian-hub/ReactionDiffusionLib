/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.MEScale
import ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.SmallWH
import ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.ChainWH
import ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.NormSetup
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The weak Harnack inequality for normalised operators (GT Theorem 9.22, core)

Combination of `measureEstimate_levels` (at every level, on balls of radius
`ρ₁ = 10√n R/L`), `small_weak_harnack` (on balls of radius `R/L`) and `large_of_small`
(to `B_R(y)`), for a strong subsolution `W = −ū` of a normalised operator with lower-order terms
`‖b‖ R ≤ √K`, `|c| R² ≤ K` on `B_{2R}(y)`.

## Main statements

* `ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.weak_harnack_normalized`
-/

public section

noncomputable section

open Metric MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal

namespace ReactionDiffusionLib.GilbargTrudinger.Internal.GT98

variable {n : ℕ}

/-- **The weak Harnack inequality for normalised operators.** -/
theorem weak_harnack_normalized (hn : 0 < n) [Fact (1 ≤ ((Fintype.card (Fin n) : ℕ) : ℝ≥0∞))]
    {κ K : ℝ} (hκ : 0 < κ) (hK : 0 ≤ K) :
    ∃ p C ε' : ℝ, 0 < p ∧ 0 ≤ C ∧ 0 < ε' ∧
      ∀ ⦃Lam Λ' β γ₀ R s₀ : ℝ⦄ ⦃y : EuclideanSpace ℝ (Fin n)⦄
        ⦃a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ⦄
        ⦃b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)⦄
        ⦃c₀ ū f : EuclideanSpace ℝ (Fin n) → ℝ⦄ ⦃Ω : Opens (EuclideanSpace ℝ (Fin n))⦄
        (W : Wkp volume Ω ((Fintype.card (Fin n) : ℕ) : ℝ≥0∞) 2),
        0 < R → ball y (2 * R) ⊆ Ω → 0 < s₀ →
        UniformlyEllipticOn (ball y (2 * R)) a 1 Lam → Lam ≤ κ →
        (∀ x ∈ ball y (2 * R), (a x).IsSymm) → (∀ x ∈ ball y (2 * R), ∀ i j, |a x i j| ≤ Λ') →
        (∀ x ∈ ball y (2 * R), ‖b x‖ ≤ β) → (∀ x ∈ ball y (2 * R), |c₀ x| ≤ γ₀) →
        β * R ≤ √K → γ₀ * R ^ 2 ≤ K → 0 ≤ β → 0 ≤ γ₀ →
        ContinuousOn ū Ω →
        (Wkp.value 2 W : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] (fun x ↦ -ū x) →
        (∀ x ∈ ball y (2 * R), 0 ≤ ū x) →
        (∀ᵐ x ∂volume.restrict (ball y (2 * R)), -f x ≤
          ∑ i, ∑ j, a x i j * Wkp.iteratedGradient 1 W x (EuclideanSpace.single j 1) i +
            ∑ i, b x i * Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 W) x i + c₀ x * -ū x) →
        ENNReal.ofReal R * eLpNorm (fun x ↦ (f x)⁺) n (volume.restrict (ball y (2 * R))) ≤
          ENNReal.ofReal (ε' * s₀) →
        ∀ᵐ x' ∂(volume.restrict (ball y R)),
          ∫⁻ x in ball y R, ENNReal.ofReal (ū x) ^ p ≤ ENNReal.ofReal C * volume (ball y R) *
            (ENNReal.ofReal (ū x') ^ p + ENNReal.ofReal s₀ ^ p) := by
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨M, μ, ε₀, ε₁, hM, hμ, hε₀, hε₁, HME⟩ := measureEstimate_levels (ι := Fin n) hκ
  obtain ⟨p, C₀, hp, hC₀, HS⟩ := small_weak_harnack hn (M := max M 2) (μ := min μ 1)
    (lt_max_of_lt_right one_lt_two) (lt_min hμ one_pos) (min_le_right _ _)
  set L : ℕ := ⌈10 * √n * (1 + √K / ε₁ + √(K / ε₁))⌉₊ + 1
  have hL0 : (0 : ℝ) < L := by positivity
  have hL : 0 < L := by exact_mod_cast hL0
  have hLge : 10 * √n * (1 + √K / ε₁ + √(K / ε₁)) ≤ L := by
    have := Nat.le_ceil (10 * √n * (1 + √K / ε₁ + √(K / ε₁)))
    simp only [L]; push_cast; linarith
  set c : ℝ≥0∞ := ENNReal.ofReal C₀ * ENNReal.ofReal (2 ^ p)
  obtain ⟨C', hC', HL⟩ := large_of_small hn (c := c)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hL
  refine ⟨p, C'.toReal, ε₀ * L / (10 * √n), hp, ENNReal.toReal_nonneg, by positivity, ?_⟩
  intro Lam Λ' β γ₀ R s₀ y a b c₀ ū f Ω W hR hBΩ hs₀ ha hLam hsymm haΛ hb hc₀ hbR hcR hβ hγ
    hcont hW hnn hsub hf
  rw [ENNReal.ofReal_toReal hC']
  refine HL hR fun z hz => ?_
  set ρ : ℝ := R / L
  have hρ : 0 < ρ := by positivity
  set ρ₁ : ℝ := 10 * √n * ρ
  have hρ₁R : ρ₁ ≤ R := by
    simp only [ρ₁, ρ]
    rw [mul_div_assoc', div_le_iff₀ hL0]
    have : 10 * √n ≤ L := by
      have h1 : 0 ≤ √K / ε₁ + √(K / ε₁) := by positivity
      nlinarith
    nlinarith
  have hball : ball z ρ₁ ⊆ ball y (2 * R) := by
    refine ball_subset_ball' ?_
    rw [mem_ball] at hz; linarith
  -- Smallness of the lower-order terms at radius `ρ₁`.
  have hβρ : β * ρ₁ ≤ ε₁ := by
    have e : β * ρ₁ = 10 * √n * (β * R) / L := by simp only [ρ₁, ρ]; ring
    rw [e, div_le_iff₀ hL0]
    have h1 : 10 * √n * √K ≤ ε₁ * L := by
      have := hLge
      have h2 : 10 * √n * (√K / ε₁) ≤ L := by
        have : 0 ≤ 10 * √n * (1 + √(K / ε₁)) := by positivity
        nlinarith
      rw [mul_div_assoc', div_le_iff₀ hε₁] at h2
      linarith
    nlinarith
  have hγρ : γ₀ * ρ₁ ^ 2 ≤ ε₁ := by
    have e : γ₀ * ρ₁ ^ 2 = 100 * n * (γ₀ * R ^ 2) / L ^ 2 := by
      simp only [ρ₁, ρ]; rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
    rw [e, div_le_iff₀ (by positivity)]
    have h2 : 10 * √n * √(K / ε₁) ≤ L := by
      have : 0 ≤ 10 * √n * (1 + √K / ε₁) := by positivity
      nlinarith
    have h3 : 100 * n * (K / ε₁) ≤ (L : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h2 2
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (by positivity)]
        at this
      linarith
    have h4 : 100 * n * K ≤ ε₁ * L ^ 2 := by
      rw [mul_div_assoc', div_le_iff₀ hε₁] at h3; linarith
    nlinarith
  -- The `Lⁿ` condition on `B(z, ρ₁)`.
  have hfz : ENNReal.ofReal ρ₁ * eLpNorm (fun x ↦ (f x)⁺) (Fintype.card (Fin n))
      (volume.restrict (ball z ρ₁)) ≤ ENNReal.ofReal (ε₀ * s₀) := by
    rw [Fintype.card_fin]
    have e : ρ₁ = 10 * √n / L * R := by simp only [ρ₁, ρ]; ring
    calc ENNReal.ofReal ρ₁ * eLpNorm (fun x ↦ (f x)⁺) n (volume.restrict (ball z ρ₁))
        ≤ ENNReal.ofReal (10 * √n / L) * (ENNReal.ofReal R *
          eLpNorm (fun x ↦ (f x)⁺) n (volume.restrict (ball y (2 * R)))) := by
          rw [e, ENNReal.ofReal_mul (by positivity), mul_assoc]
          gcongr
          rw [← e]; exact hball
      _ ≤ ENNReal.ofReal (10 * √n / L) * ENNReal.ofReal (ε₀ * L / (10 * √n) * s₀) := by
          gcongr
      _ = ENNReal.ofReal (ε₀ * s₀) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
  have hME := HME (Lam := Lam) (Λ' := Λ') (β := β) (γ₀ := γ₀) (ρ₁ := ρ₁) (s₀ := s₀) (c₁ := z)
    (a := a) (b := b) (c₀ := c₀) (ū := ū) (f := f) W (hball.trans hBΩ) hs₀ (ha.mono_set hball)
    hLam (fun x hx => hsymm x (hball hx)) (fun x hx => haΛ x (hball hx))
    (fun x hx => hb x (hball hx)) (fun x hx => hc₀ x (hball hx)) hβρ hγρ hβ hγ hcont hW
    (fun x hx => hnn x (hball hx)) (ae_restrict_of_ae_restrict_of_subset hball hsub) hfz
  have hME' : ∀ (w : EuclideanSpace ℝ (Fin n)) (r s : ℝ), 0 < r → closedBall w r ⊆ ball z ρ₁ →
      s₀ ≤ s → (∃ x ∈ ball w (r / 2), ū x ≤ s / 2) →
      ENNReal.ofReal (min μ 1) * volume (ball w (r / (8 * √n))) ≤
        volume ({x | ū x < max M 2 * s} ∩ ball w (r / (8 * √n))) := by
    intro w r s hr hw hs hx
    have h := hME w r s hr hw hs hx
    simp only [Fintype.card_fin] at h
    have hs0 : 0 < s := hs₀.trans_le hs
    refine le_trans ?_ (h.trans (measure_mono fun x hx => ⟨?_, hx.2⟩))
    · gcongr; exact min_le_left _ _
    · have h1 : ū x < M * s := hx.1
      have h2 : M * s ≤ max M 2 * s := mul_le_mul_of_nonneg_right (le_max_left _ _) hs0.le
      exact lt_of_lt_of_le h1 h2
  have hsmall := HS (ū := ū) (z₀ := z) (r₀ := ρ) (s₀ := s₀) (Ω₀ := ball z ρ₁) hρ hs₀
    (closedBall_subset_ball (by simp only [ρ₁]; nlinarith)) (hcont.mono (hball.trans hBΩ))
    (fun x hx => hnn x (hball hx)) hME'
  have hρball : ball z ρ ⊆ ball y (2 * R) := (ball_subset_ball (by
    simp only [ρ₁]; have : (1 : ℝ) ≤ √n := Real.one_le_sqrt.2 (Nat.one_le_cast.2 hn)
    nlinarith)).trans hball
  filter_upwards [hsmall, ae_restrict_mem measurableSet_ball] with x hx hxb
  refine hx.trans ?_
  have hux := hnn x (hρball hxb)
  calc ENNReal.ofReal C₀ * volume (ball z ρ) * ENNReal.ofReal (ū x + s₀) ^ p
      ≤ ENNReal.ofReal C₀ * volume (ball z ρ) *
          (ENNReal.ofReal (2 ^ p) * (ENNReal.ofReal (ū x) ^ p + ENNReal.ofReal s₀ ^ p)) := by
        gcongr; exact ofReal_add_rpow_le hux hs₀.le hp
    _ = c * volume (ball z ρ) * (ENNReal.ofReal (ū x) ^ p + ENNReal.ofReal s₀ ^ p) := by
        simp only [c]; ring

end ReactionDiffusionLib.GilbargTrudinger.Internal.GT98

end
