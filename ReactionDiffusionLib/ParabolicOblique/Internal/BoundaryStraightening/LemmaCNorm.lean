/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.W2InftyMul

/-!
# Lemma C: the `λ`-weighted norm estimate for small multipliers

Boundary-straightening argument, Lemma C. With the `λ`-weighted norm
`‖u‖_{W,λ} = ‖u_t‖ + Σ_{i,j} ‖D_j D_i u‖ + √λ Σ_i ‖D_i u‖ + λ ‖u‖` (`wNormLam`), let `f` be a
`W^{2,∞}`-multiplier with `|f| ≤ M λ^{−1/2}`, `|∂_t f| ≤ M`, `|D_i f| ≤ M`, `|D_j D_i f| ≤ M √λ`
and `λ ≥ 1`. Then the Leibniz expressions of `v = f u` satisfy
`‖v‖_{W,λ} ≤ ((d + 1)² + 1) M λ^{−1/2} ‖u‖_{W,λ}` (`wNormLam_mul_le`).
The multiplier bounds need only `Measurable` multipliers; no measurability of `u` is assumed.
For `f = x_k χ(√λ x_k) E m` (`χ` supported in `[0, 1)`) these pointwise bounds are expected to
hold with `M` depending on `K, L, H` (`|f| ≤ λ^{−1/2} K`, `|∂_t f| ≤ C H` by (E3), `|D f| ≤ C`,
`|D² f| ≤ C√λ` by (E2), (E4)); the derivation of these pointwise bounds is not in this file.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The `λ`-weighted `W^{1,2}_p` norm. -/
noncomputable def wNormLam (p : ℝ≥0∞) (Ω : Set (ℝ × (Fin d → ℝ))) (lam : ℝ)
    (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) : ℝ≥0∞ :=
  eLpNorm ut p (volume.restrict Ω) + ∑ i, ∑ j, eLpNorm (uxx i j) p (volume.restrict Ω) +
    ENNReal.ofReal (Real.sqrt lam) * ∑ i, eLpNorm (ux i) p (volume.restrict Ω) +
    ENNReal.ofReal lam * eLpNorm u p (volume.restrict Ω)

/-- Multiplication by a bounded measurable real function. -/
theorem eLpNorm_mul_ofReal_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    {g : α → ℂ} {c : α → ℝ} {A : ℝ} (hA : 0 ≤ A) (hcm : Measurable c)
    (hc : ∀ z, |c z| ≤ A) :
    eLpNorm (fun z => g z * (c z : ℂ)) p μ ≤ ENNReal.ofReal A * eLpNorm g p μ := by
  rcases hA.eq_or_lt with h0 | hpos
  · have : (fun z => g z * (c z : ℂ)) = 0 := by
      funext z
      have := hc z
      rw [← h0] at this
      simp [abs_nonpos_iff.1 this]
    rw [this, eLpNorm_zero]
    exact zero_le
  by_cases hg : AEStronglyMeasurable g μ
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hg,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hpos).ne']
    exact le_top
  have hm : AEStronglyMeasurable (fun z => g z * (c z : ℂ)) μ :=
    hg.mul (Complex.measurable_ofReal.comp hcm).aestronglyMeasurable
  calc eLpNorm (fun z => g z * (c z : ℂ)) p μ ≤ eLpNorm ((A : ℂ) • g) p μ := by
        refine eLpNorm_mono_ae hm (Eventually.of_forall fun z => ?_)
        rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real,
            Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hA, mul_comm]
        exact mul_le_mul_of_nonneg_right (hc z) (norm_nonneg _)
    _ = ENNReal.ofReal A * eLpNorm g p μ := by
        rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hA]

/-- Two-term Leibniz bound. -/
theorem eLpNorm_mul_add_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {g h : α → ℂ} {c e : α → ℝ} {A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hcm : Measurable c) (hem : Measurable e)
    (hc : ∀ z, |c z| ≤ A) (he : ∀ z, |e z| ≤ B) :
    eLpNorm (fun z => g z * (c z : ℂ) + h z * (e z : ℂ)) p μ ≤
      ENNReal.ofReal A * eLpNorm g p μ + ENNReal.ofReal B * eLpNorm h p μ :=
  (eLpNorm_add_le hp).trans
    (add_le_add (eLpNorm_mul_ofReal_le hA hcm hc) (eLpNorm_mul_ofReal_le hB hem he))

/-- Four-term Leibniz bound. -/
theorem eLpNorm_mul_add4_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {g₁ g₂ g₃ g₄ : α → ℂ} {c₁ c₂ c₃ c₄ : α → ℝ}
    {A₁ A₂ A₃ A₄ : ℝ} (h₁ : 0 ≤ A₁) (h₂ : 0 ≤ A₂) (h₃ : 0 ≤ A₃) (h₄ : 0 ≤ A₄)
    (m₁ : Measurable c₁) (m₂ : Measurable c₂) (m₃ : Measurable c₃) (m₄ : Measurable c₄)
    (b₁ : ∀ z, |c₁ z| ≤ A₁) (b₂ : ∀ z, |c₂ z| ≤ A₂) (b₃ : ∀ z, |c₃ z| ≤ A₃)
    (b₄ : ∀ z, |c₄ z| ≤ A₄) :
    eLpNorm (fun z => g₁ z * (c₁ z : ℂ) + g₂ z * (c₂ z : ℂ) + g₃ z * (c₃ z : ℂ) +
        g₄ z * (c₄ z : ℂ)) p μ ≤
      ENNReal.ofReal A₁ * eLpNorm g₁ p μ + ENNReal.ofReal A₂ * eLpNorm g₂ p μ +
        ENNReal.ofReal A₃ * eLpNorm g₃ p μ + ENNReal.ofReal A₄ * eLpNorm g₄ p μ := by
  refine (eLpNorm_add_le hp).trans (add_le_add ?_
    (eLpNorm_mul_ofReal_le h₄ m₄ b₄))
  refine (eLpNorm_add_le hp).trans (add_le_add ?_
    (eLpNorm_mul_ofReal_le h₃ m₃ b₃))
  exact (eLpNorm_add_le hp).trans
    (add_le_add (eLpNorm_mul_ofReal_le h₁ m₁ b₁) (eLpNorm_mul_ofReal_le h₂ m₂ b₂))

/-- **Lemma C, norm estimate.** If the multiplier `f` and its derivatives satisfy
`|f| ≤ M λ^{−1/2}`, `|∂_t f| ≤ M`, `|D_i f| ≤ M`, `|D_j D_i f| ≤ M √λ` with `λ ≥ 1`, then the
Leibniz expressions of `v = u f` satisfy
`‖v‖_{W,λ} ≤ ((d + 1)² + 1) M λ^{−1/2} ‖u‖_{W,λ}`. -/
theorem wNormLam_mul_le {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set (ℝ × (Fin d → ℝ))} {lam M : ℝ}
    (hlam : 1 ≤ lam) (hM : 0 ≤ M)
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {f ft : ℝ × (Fin d → ℝ) → ℝ} {fx : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {fxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ}
    (hf : Measurable f) (hft : Measurable ft) (hfx : ∀ i, Measurable (fx i))
    (hfxx : ∀ i j, Measurable (fxx i j))
    (bf : ∀ z, |f z| ≤ M / Real.sqrt lam) (bft : ∀ z, |ft z| ≤ M)
    (bfx : ∀ i z, |fx i z| ≤ M) (bfxx : ∀ i j z, |fxx i j z| ≤ M * Real.sqrt lam) :
    wNormLam p Ω lam (fun z => u z * (f z : ℂ))
        (fun z => ut z * (f z : ℂ) + u z * (ft z : ℂ))
        (fun i z => ux i z * (f z : ℂ) + u z * (fx i z : ℂ))
        (fun i j z => uxx i j z * (f z : ℂ) + ux i z * (fx j z : ℂ) +
          ux j z * (fx i z : ℂ) + u z * (fxx i j z : ℂ)) ≤
      ENNReal.ofReal (((d + 1) ^ 2 + 1) * M / Real.sqrt lam) *
        wNormLam p Ω lam u ut ux uxx := by
  set μ := volume.restrict Ω
  have hs0 : 0 < Real.sqrt lam := Real.sqrt_pos.2 (by linarith)
  have hss : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt (by linarith)
  have hsl : Real.sqrt lam ≤ lam := by nlinarith [Real.sqrt_nonneg lam]
  have ha0 : 0 ≤ M / Real.sqrt lam := div_nonneg hM hs0.le
  set a := ENNReal.ofReal (M / Real.sqrt lam)
  set s := ENNReal.ofReal (Real.sqrt lam)
  set l := ENNReal.ofReal lam
  have has : ENNReal.ofReal M = a * s := by
    rw [← ENNReal.ofReal_mul ha0, div_mul_cancel₀ _ hs0.ne']
  have hal : ENNReal.ofReal (M * Real.sqrt lam) = a * l := by
    rw [← ENNReal.ofReal_mul ha0]
    congr 1
    rw [div_mul_eq_mul_div, eq_div_iff hs0.ne', mul_assoc, hss]
  have hsl' : s ≤ l := ENNReal.ofReal_le_ofReal hsl
  have hssl : s * s = l := by rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), hss]
  -- the four pieces
  set X1 := eLpNorm ut p μ
  set X2 := ∑ i, ∑ j, eLpNorm (uxx i j) p μ
  set X3 := s * ∑ i, eLpNorm (ux i) p μ
  set X4 := l * eLpNorm u p μ
  have hT : eLpNorm (fun z => ut z * (f z : ℂ) + u z * (ft z : ℂ)) p μ ≤ a * (X1 + X4) := by
    refine (eLpNorm_mul_add_mul_le hp ha0 hM hf hft bf bft).trans ?_
    rw [has, mul_add, mul_assoc]
    gcongr
    exact mul_le_mul_left hsl' _
  have hX : s * ∑ i, eLpNorm (fun z => ux i z * (f z : ℂ) + u z * (fx i z : ℂ)) p μ ≤
      a * (X3 + d * X4) := by
    calc s * ∑ i, eLpNorm (fun z => ux i z * (f z : ℂ) + u z * (fx i z : ℂ)) p μ
        ≤ s * ∑ i : Fin d, (a * eLpNorm (ux i) p μ + a * s * eLpNorm u p μ) := by
          gcongr with i
          rw [← has]
          exact eLpNorm_mul_add_mul_le hp ha0 hM hf (hfx i) bf (bfx i)
      _ = a * (X3 + d * X4) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
          simp only [X3, X4, ← hssl]
          ring
  have hXX : ∑ i, ∑ j, eLpNorm (fun z => uxx i j z * (f z : ℂ) + ux i z * (fx j z : ℂ) +
        ux j z * (fx i z : ℂ) + u z * (fxx i j z : ℂ)) p μ ≤
      a * (X2 + 2 * d * X3 + d * d * X4) := by
    calc ∑ i, ∑ j, eLpNorm (fun z => uxx i j z * (f z : ℂ) + ux i z * (fx j z : ℂ) +
          ux j z * (fx i z : ℂ) + u z * (fxx i j z : ℂ)) p μ
        ≤ ∑ i : Fin d, ∑ j : Fin d, (a * eLpNorm (uxx i j) p μ +
            a * s * eLpNorm (ux i) p μ + a * s * eLpNorm (ux j) p μ +
            a * l * eLpNorm u p μ) := by
          gcongr with i _ j
          rw [← has, ← hal]
          exact eLpNorm_mul_add4_le hp ha0 hM hM (mul_nonneg hM (Real.sqrt_nonneg _))
            hf (hfx j) (hfx i) (hfxx i j) bf (bfx j) (bfx i) (bfxx i j)
      _ = a * (X2 + 2 * d * X3 + d * d * X4) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, X2, X3, X4]
          ring
  have hV : l * eLpNorm (fun z => u z * (f z : ℂ)) p μ ≤ a * X4 := by
    calc l * eLpNorm (fun z => u z * (f z : ℂ)) p μ ≤ l * (a * eLpNorm u p μ) := by
          gcongr
          exact eLpNorm_mul_ofReal_le ha0 hf bf
      _ = a * X4 := by ring
  have hK : ENNReal.ofReal (((d + 1) ^ 2 + 1) * M / Real.sqrt lam) =
      ((((d + 1) ^ 2 + 1 : ℕ) : ℝ≥0∞)) * a := by
    rw [mul_div_assoc, ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← ENNReal.ofReal_natCast]
    push_cast
    rfl
  unfold wNormLam
  rw [hK]
  calc _ ≤ a * (X1 + X4) + a * (X2 + 2 * d * X3 + d * d * X4) + a * (X3 + d * X4) +
        a * X4 := by
        gcongr
    _ = a * (X1 + X2 + (2 * d + 1) * X3 + (d * d + d + 2) * X4) := by ring
    _ ≤ a * ((((d + 1) ^ 2 + 1 : ℕ) : ℝ≥0∞) * (X1 + X2 + X3 + X4)) := by
        gcongr
        rw [mul_add, mul_add, mul_add]
        have h1 : (1 : ℝ≥0∞) ≤ (((d + 1) ^ 2 + 1 : ℕ) : ℝ≥0∞) := by
          exact_mod_cast Nat.le_add_left 1 _
        have h2 : (2 * d + 1 : ℝ≥0∞) ≤ (((d + 1) ^ 2 + 1 : ℕ) : ℝ≥0∞) := by
          exact_mod_cast (by nlinarith : 2 * d + 1 ≤ (d + 1) ^ 2 + 1)
        have h3 : (d * d + d + 2 : ℝ≥0∞) ≤ (((d + 1) ^ 2 + 1 : ℕ) : ℝ≥0∞) := by
          exact_mod_cast (by nlinarith : d * d + d + 2 ≤ (d + 1) ^ 2 + 1)
        gcongr
        · exact le_mul_of_one_le_left zero_le h1
        · exact le_mul_of_one_le_left zero_le h1
    _ = _ := by ring

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
