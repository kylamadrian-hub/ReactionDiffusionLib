/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.Internal.SubsolutionAE
public import ReactionDiffusionLib.Papers.CalvezLam.Internal.Lagrangian
public import ReactionDiffusionLib.Papers.CalvezLam.Internal.ValueBasic
import ReactionDiffusionLib.Papers.CalvezLam.Internal.ConstrainedMin
import ReactionDiffusionLib.Papers.CalvezLam.Internal.DistributionalIntegrated
import ReactionDiffusionLib.Papers.CalvezLam.Internal.DominatingFunction
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Theorem 9: staying at a point, for subsolutions

Calvez–Lam (arXiv:1809.05317v1), (4.1) (p. 14): "`0 ≤ ∫ₜ^{t+h} L(I(s′), γ₁(s′), γ̇₁(s′)) ds′ ≤
∫ₜ^{t+h} L(I(s′), xᵗ, 0) ds′`". In the paper this comes from `u = V` and the curve that stays at
`xᵗ`. Here the inequality behind it,
`u(t₂, x) − u(t₁, x) ≤ ∫_{t₁}^{t₂} L(I(s), x, 0) ds`,
is proved directly for a locally Lipschitz subsolution in the sense of Lions–Perthame (9)
(`sub_le_integral_lagrangian_zero`), with the test functions `κ |y − x|² + χ(y)`, `κ → ∞`, and
the Fenchel inequality `H(I, y, p) ≥ −L(I, y, 0)`.
-/

public section

namespace CalvezLam.Internal

open MeasureTheory Filter Set Topology Metric InnerProductSpace ReactionDiffusionLib.Viscosity
open scoped RealInnerProductSpace

variable {d : ℕ}

/-- The space `ℝᵈ`, for the section variable `d`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `d)))

/-- A continuous function of `(i, y, p)` is uniformly close to its value at `(i, x₀, 0)` for
`i ∈ [−J, J]` and `(y, p)` near `(x₀, 0)`. -/
theorem exists_modulus_of_continuous {F : ℝ × 𝔼 × 𝔼 → ℝ} (hF : Continuous F) (J : ℝ) (x₀ : 𝔼)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ i ∈ Icc (-J) J, ∀ y p : 𝔼, ‖y - x₀‖ ≤ ρ → ‖p‖ ≤ ρ →
      |F (i, y, p) - F (i, x₀, 0)| ≤ ε := by
  have hcomp : IsCompact (Icc (-J) J ×ˢ (closedBall x₀ 1 ×ˢ closedBall (0 : 𝔼) 1)) :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp
    (hcomp.uniformContinuousOn_of_continuous hF.continuousOn) ε hε
  refine ⟨min (δ / 2) 1, lt_min (half_pos hδ) one_pos, fun i hi y p hy hp ↦ ?_⟩
  have hy1 : ‖y - x₀‖ ≤ 1 := hy.trans (min_le_right _ _)
  have hp1 : ‖p‖ ≤ 1 := hp.trans (min_le_right _ _)
  have h1 := h (i, y, p) ⟨hi, by rwa [mem_closedBall, dist_eq_norm], by simpa using hp1⟩
    (i, x₀, 0) ⟨hi, mem_closedBall_self zero_le_one, mem_closedBall_self zero_le_one⟩ (by
      rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_eq_norm, dist_zero_right]
      refine max_lt hδ (max_lt ?_ ?_) <;> linarith [min_le_left (δ / 2) 1])
  rw [Real.dist_eq] at h1
  exact h1.le

variable {H : ℝ → 𝔼 → 𝔼 → ℝ} {I : ℝ → ℝ} {T : ℝ} {u : ℝ → 𝔼 → ℝ}

/-- **Staying at `x`.** For a locally Lipschitz subsolution (Lions–Perthame (9)),
`u(t₂, x) − u(t₁, x) ≤ ∫_{t₁}^{t₂} L(I(s), x, 0) ds`. -/
theorem sub_le_integral_lagrangian_zero
    (hH : ContDiff ℝ 2 (fun z : ℝ × 𝔼 × 𝔼 ↦ H z.1 z.2.1 z.2.2)) (hH1 : SatisfiesH1 H)
    (hu : LocallyLipschitzOn (Ico 0 T ×ˢ univ) (fun z : ℝ × 𝔼 ↦ u z.1 z.2))
    (hsub : IsTimeMeasurableHJSubsolution (fun t x p ↦ H (I t) x p) T u)
    (hI : BoundedVariationOn I (Ioo 0 T)) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (h12 : t₁ ≤ t₂)
    (ht₂ : t₂ < T) (x : 𝔼) :
    u t₂ x - u t₁ x ≤ ∫ s in t₁..t₂, lagrangian H (I s) x 0 := by
  have hLc := continuous_lagrangian hH hH1
  have hHc := hH.continuous
  obtain ⟨J, -, hIJ⟩ := exists_mem_Ioo_of_boundedVariationOn hI
  have hIJ' : ∀ s ∈ Ioo 0 T, I s ∈ Icc (-J) J := fun s hs ↦ ⟨(hIJ s hs).1.le, (hIJ s hs).2.le⟩
  set a : ℝ := t₁ / 2 with ha
  set b : ℝ := (t₂ + T) / 2 with hb
  have hIcc : Icc a b ⊆ Ioo 0 T := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hIco : Icc a b ⊆ Ico 0 T := fun t ht ↦ ⟨(hIcc ht).1.le, (hIcc ht).2⟩
  have hucont : ContinuousOn (fun z : ℝ × 𝔼 ↦ u z.1 z.2) (Ico 0 T ×ˢ univ) := hu.continuousOn
  have hKsub : ∀ ρ : ℝ, Icc a b ×ˢ closedBall x ρ ⊆ Ico 0 T ×ˢ (univ : Set 𝔼) :=
    fun ρ z hz ↦ ⟨hIco hz.1, mem_univ _⟩
  obtain ⟨Lu, hLu⟩ := (hu.mono (hKsub 2)).exists_lipschitzOnWith_of_compact
    (isCompact_Icc.prod (isCompact_closedBall x 2))
  have hbdd : ∀ k : ℕ, ∃ M : ℝ, ∀ t ∈ Icc a b, ∀ y : 𝔼, ‖y - x‖ ≤ k → |u t y| ≤ M := fun k ↦ by
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod
      (isCompact_closedBall x (k : ℝ))).exists_bound_of_continuousOn (hucont.mono (hKsub k))
    exact ⟨M, fun t ht y hy ↦ hM (t, y) ⟨ht, by rwa [mem_closedBall, dist_eq_norm]⟩⟩
  choose Mu hMu using hbdd
  set N : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range (k + 1), |Mu j| with hN
  have hNmono : Monotone N := fun i j hij ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ ↦ abs_nonneg _
  have hMN : ∀ k, Mu k ≤ N k := fun k ↦ (le_abs_self _).trans
    (Finset.single_le_sum (f := fun j ↦ |Mu j|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_self k)))
  have huN : ∀ t ∈ Icc a b, ∀ y : 𝔼, |u t y| ≤ N ⌈‖y - x‖⌉₊ := fun t ht y ↦
    (hMu _ t ht y (Nat.le_ceil _)).trans (hMN _)
  obtain ⟨χ, hχ, hχ0, hχz, hχB⟩ := exists_contDiff_dominating x one_pos
    (B := fun y ↦ 2 * N ⌈‖y - x‖⌉₊ + 1) fun r ↦ ⟨2 * N ⌈r⌉₊ + 1, fun y hy ↦ by
      have h1 := hNmono (Nat.ceil_mono hy)
      linarith⟩
  have hχx : χ x = 0 := hχz x (by simp)
  have hint : IntervalIntegrable (fun s ↦ lagrangian H (I s) x 0) volume t₁ t₂ :=
    (intervalIntegrable_comp_of_bounded hLc hI (⟨ht₁.le.trans h12, ht₂⟩ : t₂ ∈ Ico 0 T)
      aestronglyMeasurable_const aestronglyMeasurable_const (K := ‖x‖) (R := 0)
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp)).mono_set
      (uIcc_subset_uIcc (by rw [uIcc_of_le (ht₁.le.trans h12)]; exact ⟨ht₁.le, h12⟩)
        right_mem_uIcc)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set ε₁ : ℝ := ε / (2 * (T + 1)) with hε₁
  have hT0 : 0 < T := ht₁.trans (h12.trans_lt ht₂)
  have hε₁pos : 0 < ε₁ := by positivity
  obtain ⟨ρ₀, hρ₀, hmod⟩ := exists_modulus_of_continuous hLc J x hε₁pos
  set κ : ℝ := Lu / min ρ₀ 1 + 2 * Lu ^ 2 / ε + 1 with hκ
  have hκpos : 0 < κ := by positivity
  have hLuκ : Lu / κ ≤ min ρ₀ 1 := by
    rw [div_le_iff₀ hκpos]
    have h1 : (Lu : ℝ) = Lu / min ρ₀ 1 * min ρ₀ 1 := by
      field_simp
    have h2 : 0 < min ρ₀ 1 := lt_min hρ₀ one_pos
    nlinarith [div_nonneg Lu.coe_nonneg h2.le, div_nonneg (by positivity : (0 : ℝ) ≤ 2 * Lu ^ 2)
      hε.le]
  have hLu2 : (Lu : ℝ) ^ 2 / κ ≤ ε / 2 := by
    rw [div_le_iff₀ hκpos]
    have h1 : (2 * (Lu : ℝ) ^ 2 / ε) * (ε / 2) = Lu ^ 2 := by
      field_simp
    have h2 : 0 < min ρ₀ 1 := lt_min hρ₀ one_pos
    nlinarith [div_nonneg Lu.coe_nonneg h2.le]
  set φ : 𝔼 → ℝ := fun y ↦ κ * ‖y - x‖ ^ 2 + χ y with hφdef
  have hφ : ContDiff ℝ 1 φ :=
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).add hχ
  set w : ℝ → 𝔼 → ℝ := fun t y ↦ u t y - φ y with hw
  have hwx : ∀ t, w t x = u t x := fun t ↦ by simp [hw, hφdef, hχx]
  have habm : ∀ t ∈ Ioo a b, t ∈ Icc a b := fun t ht ↦ ⟨ht.1.le, ht.2.le⟩
  obtain ⟨m, hmg, hmconf, hmge, hmcont⟩ := exists_isGreatest_of_confined (w := w) (x₀ := x)
    (a := a) (b := b) (r := 2) (ρ := Lu / κ) (Λ := Lu) zero_le_two Lu.coe_nonneg
    (fun t ht ↦ by
      have h1 : ContinuousOn (fun y : 𝔼 ↦ u t y) (closedBall x 2) :=
        hucont.comp (Continuous.prodMk_right t).continuousOn fun y _ ↦
          ⟨hIco (habm t ht), mem_univ _⟩
      exact h1.sub hφ.continuous.continuousOn)
    (fun t ht y hy ↦ by
      have h1 := hχB y (by linarith)
      have h2 := huN t (habm t ht) y
      have h3 := huN t (habm t ht) x
      have h4 : N ⌈‖x - x‖⌉₊ ≤ N ⌈‖y - x‖⌉₊ := hNmono (Nat.ceil_mono (by simp))
      have h6 : 0 ≤ κ * ‖y - x‖ ^ 2 := by positivity
      have hwy : w t y = u t y - (κ * ‖y - x‖ ^ 2 + χ y) := rfl
      rw [hwy, hwx t]
      linarith [le_abs_self (u t y), neg_abs_le (u t x)])
    (fun t ht y hy hle' ↦ by
      have h1 := hLu.dist_le_mul (t, y) ⟨habm t ht, by rwa [mem_closedBall, dist_eq_norm]⟩
        (t, x) ⟨habm t ht, mem_closedBall_self zero_le_two⟩
      rw [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm] at h1
      have hwy : w t y = u t y - (κ * ‖y - x‖ ^ 2 + χ y) := rfl
      rw [hwy, hwx t] at hle'
      have h2 : κ * ‖y - x‖ ^ 2 ≤ Lu * ‖y - x‖ := by
        linarith [le_abs_self (u t y - u t x), hχ0 y]
      rw [le_div_iff₀ hκpos]
      rcases (norm_nonneg (y - x)).eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul]
        exact Lu.coe_nonneg
      · nlinarith)
    (fun t ht s' hs' y hy ↦ by
      have h1 := hLu.dist_le_mul (t, y) ⟨habm t ht, by rwa [mem_closedBall, dist_eq_norm]⟩
        (s', y) ⟨habm s' hs', by rwa [mem_closedBall, dist_eq_norm]⟩
      rw [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq] at h1
      simp only [hw]
      rw [sub_sub_sub_cancel_right]
      exact h1)
  -- Lions–Perthame (9) on `(a, b)`
  have hgc : Continuous (gradient φ) :=
    (toDual ℝ 𝔼).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero)
  have hgF : ∀ i : ℝ, Continuous fun y : 𝔼 ↦ H i y (gradient φ y) := fun i ↦
    hHc.comp (continuous_const.prodMk (continuous_id.prodMk hgc))
  set S : ℝ → ℝ := fun t ↦
    sInf ((fun y ↦ H (I t) y (gradient φ y)) '' {y | u t y - φ y = m t}) with hS
  have hSne : ∀ t ∈ Ioo a b,
      ((fun y ↦ H (I t) y (gradient φ y)) '' {y | u t y - φ y = m t}).Nonempty := fun t ht ↦ by
    obtain ⟨y, hy⟩ := (hmg t ht).1
    exact ⟨_, y, hy, rfl⟩
  have hSbdd : ∀ t ∈ Ioo a b,
      BddBelow ((fun y ↦ H (I t) y (gradient φ y)) '' {y | u t y - φ y = m t}) := fun t ht ↦
    ((isCompact_closedBall x (Lu / κ)).bddBelow_image (hgF (I t)).continuousOn).mono
      (image_mono fun y hy ↦ by
        rw [mem_closedBall, dist_eq_norm]
        exact hmconf t ht y hy)
  obtain ⟨-, hSli, hdist⟩ := hsub a b (by positivity) (by linarith) (by linarith) φ
    (‖x‖ + Lu / κ + 1) m S hφ (fun t ht ↦ hmg t ht)
    (fun t ht y hy ↦ by
      have h1 : w t y ≤ m t := (hmg t ht).2 (mem_range_self y)
      refine lt_of_le_of_ne h1 fun heq ↦ ?_
      have h2 := hmconf t ht y heq
      have h3 := norm_le_insert' y x
      linarith)
    (fun t ht ↦ isGLB_csInf (hSne t ht) (hSbdd t ht))
  have h1m : t₁ ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have h2m : t₂ ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hintS := sub_le_neg_integral_of_forall_integral_le hmcont hSli hdist h1m h2m h12
  have hSge : ∀ t ∈ Icc t₁ t₂, -(lagrangian H (I t) x 0 + ε₁) ≤ S t := fun t ht ↦ by
    have htm : t ∈ Ioo a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine le_csInf (hSne t htm) ?_
    rintro _ ⟨y, hy, rfl⟩
    have h1 : ‖y - x‖ ≤ ρ₀ := (hmconf t htm y hy).trans (hLuκ.trans (min_le_left _ _))
    have h2 := hmod (I t) (hIJ' t (hIcc (habm t htm))) y 0 h1 (by simpa using hρ₀.le)
    have h3 := inner_le_add_lagrangian hH hH1 (I t) y (gradient φ y) 0
    rw [inner_zero_right] at h3
    change -(lagrangian H (I t) x 0 + ε₁) ≤ H (I t) y (gradient φ y)
    linarith [(abs_le.mp h2).2]
  have hSint : IntervalIntegrable S volume t₁ t₂ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h12).mpr
      (hSli.integrableOn_compact_subset
        (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩) isCompact_Icc)
  have hSlow : ∫ t in t₁..t₂, -(lagrangian H (I t) x 0 + ε₁) ≤ ∫ t in t₁..t₂, S t :=
    intervalIntegral.integral_mono_on h12 (hint.add intervalIntegrable_const).neg hSint hSge
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_add hint intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hSlow
  -- the values of `m`
  have hm2 : u t₂ x ≤ m t₂ := (hwx t₂) ▸ hmge t₂ h2m
  have hm1 : m t₁ ≤ u t₁ x + Lu ^ 2 / κ := by
    obtain ⟨y, hy⟩ := (hmg t₁ h1m).1
    have hy' : w t₁ y = m t₁ := hy
    have hr := hmconf t₁ h1m y hy'
    have h1 := hLu.dist_le_mul (t₁, y) ⟨habm t₁ h1m, by
      rw [mem_closedBall, dist_eq_norm]
      exact hr.trans (hLuκ.trans ((min_le_right _ _).trans one_le_two))⟩
      (t₁, x) ⟨habm t₁ h1m, mem_closedBall_self zero_le_two⟩
    rw [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm] at h1
    have hwy : w t₁ y = u t₁ y - (κ * ‖y - x‖ ^ 2 + χ y) := rfl
    have h2 : (Lu : ℝ) * ‖y - x‖ ≤ Lu * (Lu / κ) := mul_le_mul_of_nonneg_left hr Lu.coe_nonneg
    have h3 : (Lu : ℝ) * (Lu / κ) = Lu ^ 2 / κ := by ring
    have h4 : 0 ≤ κ * ‖y - x‖ ^ 2 := by positivity
    rw [← hy', hwy]
    linarith [le_abs_self (u t₁ y - u t₁ x), hχ0 y]
  have h5 : ε₁ * (t₂ - t₁) ≤ ε / 2 := by
    have h6 : t₂ - t₁ ≤ T + 1 := by linarith
    have h7 : ε₁ * (T + 1) = ε / 2 := by
      rw [hε₁]
      field_simp
    nlinarith
  linarith

end CalvezLam.Internal
