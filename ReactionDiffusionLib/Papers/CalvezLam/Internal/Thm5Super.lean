/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.Internal.Thm5Sub
public import ReactionDiffusionLib.Papers.CalvezLam.SatisfiesL5
public import ReactionDiffusionLib.Viscosity.IsTimeMeasurableHJSupersolution
import ReactionDiffusionLib.Papers.CalvezLam.Internal.DistributionalIntegrated
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Theorem 9, Step #1, for supersolutions

Calvez–Lam (arXiv:1809.05317v1), Section 4, Step #1 (p. 13): "`L(I(t−), xᵗ, 0) ≤ 0` for all
`t`", where `xᵗ` is a minimum point of `u(t, ·)`. In the paper this comes from `u = V`, a
minimising curve and (L5). Here its integrated form,
`∫_{t₀−h}^{t₀} L(I(s), x₀, 0) ds ≤ η h` for small `h`, at a zero `x₀` of `u(t₀, ·)`,
is proved directly for a nonnegative locally Lipschitz supersolution in the sense of
Definition 13 (`integral_lagrangian_zero_le`), with the test function `−|y − x₀|²` (the minimum
of `u(t, ·) + |y − x₀|²` is nonnegative and vanishes at `t₀`) and `H(I, x, 0) = −L(I, x, 0)`
under (L5).
-/

public section

namespace CalvezLam.Internal

open MeasureTheory Filter Set Topology Metric InnerProductSpace ReactionDiffusionLib.Viscosity
open scoped RealInnerProductSpace

variable {d : ℕ}

/-- The space `ℝᵈ`, for the section variable `d`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `d)))

variable {H : ℝ → 𝔼 → 𝔼 → ℝ} {I : ℝ → ℝ} {T : ℝ} {u : ℝ → 𝔼 → ℝ}

/-- Under (L5), `H(I, x, 0) ≤ −L(I, x, 0)`. -/
theorem hamiltonian_zero_le_neg_lagrangian_zero
    (hH : ContDiff ℝ 2 (fun z : ℝ × 𝔼 × 𝔼 ↦ H z.1 z.2.1 z.2.2)) (hH1 : SatisfiesH1 H)
    (hL5 : SatisfiesL5 (lagrangian H)) (i : ℝ) (x : 𝔼) :
    H i x 0 ≤ -lagrangian H i x 0 := by
  have h1 := (inner_eq_add_lagrangian_iff hH hH1 i x 0 (gradient (H i x) 0)).mpr rfl
  rw [inner_zero_left] at h1
  linarith [hL5 i x (gradient (H i x) 0)]

/-- **Step #1 of Theorem 9 in integrated form.** -/
theorem integral_lagrangian_zero_le
    (hH : ContDiff ℝ 2 (fun z : ℝ × 𝔼 × 𝔼 ↦ H z.1 z.2.1 z.2.2)) (hH1 : SatisfiesH1 H)
    (hL5 : SatisfiesL5 (lagrangian H))
    (hu : LocallyLipschitzOn (Ico 0 T ×ˢ univ) (fun z : ℝ × 𝔼 ↦ u z.1 z.2))
    (hsup : IsTimeMeasurableHJSupersolution (fun t x p ↦ H (I t) x p) T u)
    (hI : BoundedVariationOn I (Ioo 0 T)) (hu0 : ∀ t ∈ Ioo 0 T, ∀ x, 0 ≤ u t x) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo 0 T) {x₀ : 𝔼} (hx₀ : u t₀ x₀ = 0) {η : ℝ} (hη : 0 < η) :
    ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀, 0 < t₀ - h ∧
      ∫ s in (t₀ - h)..t₀, lagrangian H (I s) x₀ 0 ≤ η * h := by
  have hLc := continuous_lagrangian hH hH1
  have hHc := hH.continuous
  obtain ⟨J, -, hIJ⟩ := exists_mem_Ioo_of_boundedVariationOn hI
  have hIJ' : ∀ s ∈ Ioo 0 T, I s ∈ Icc (-J) J := fun s hs ↦ ⟨(hIJ s hs).1.le, (hIJ s hs).2.le⟩
  obtain ⟨ρH, hρH, hmod⟩ := exists_modulus_of_continuous hHc J x₀ hη
  -- the test function
  set φ : 𝔼 → ℝ := fun y ↦ -‖y - x₀‖ ^ 2 with hφdef
  have hφ : ContDiff ℝ 1 φ := ((contDiff_id.sub contDiff_const).norm_sq ℝ).neg
  have hφx₀ : φ x₀ = 0 := by simp [hφdef]
  have hgc : Continuous (gradient φ) :=
    (toDual ℝ 𝔼).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero)
  have hgx₀ : gradient φ x₀ = 0 := by
    have hmax : IsLocalMax φ x₀ := Eventually.of_forall fun y ↦ by
      rw [hφx₀]
      simp only [hφdef]
      linarith [sq_nonneg ‖y - x₀‖]
    rw [gradient, hmax.fderiv_eq_zero, map_zero]
  obtain ⟨ρψ, hρψ, hψc⟩ : ∃ ρψ > 0, ∀ y, ‖y - x₀‖ < ρψ → ‖gradient φ y‖ < ρH := by
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (hgc.continuousAt (x := x₀)) ρH hρH
    exact ⟨δ, hδ, fun y hy ↦ by
      have := h (x := y) (by rwa [dist_eq_norm])
      rwa [dist_eq_norm, hgx₀, sub_zero] at this⟩
  set ρs : ℝ := min (1 / 2) (min ρH (ρψ / 2)) with hρs
  have hρspos : 0 < ρs := lt_min (by norm_num) (lt_min hρH (half_pos hρψ))
  have hρs1 : ρs ≤ 1 / 2 := min_le_left _ _
  set rA : ℝ := min t₀ (T - t₀) / 2 with hrA
  have hrApos : 0 < rA := by
    have := lt_min ht₀.1 (sub_pos.mpr ht₀.2)
    positivity
  have hrA1 : rA < t₀ := by linarith [min_le_left t₀ (T - t₀), ht₀.1]
  have hrA2 : rA < T - t₀ := by linarith [min_le_right t₀ (T - t₀), ht₀.2]
  have hIcc : Icc (t₀ - rA) (t₀ + rA) ⊆ Ioo 0 T := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hIco : Icc (t₀ - rA) (t₀ + rA) ⊆ Ico 0 T := fun t ht ↦ ⟨(hIcc ht).1.le, (hIcc ht).2⟩
  have hucont : ContinuousOn (fun z : ℝ × 𝔼 ↦ u z.1 z.2) (Ico 0 T ×ˢ univ) := hu.continuousOn
  have hKsub : Icc (t₀ - rA) (t₀ + rA) ×ˢ closedBall x₀ 1 ⊆ Ico 0 T ×ˢ (univ : Set 𝔼) :=
    fun z hz ↦ ⟨hIco hz.1, mem_univ _⟩
  obtain ⟨Lu, hLu⟩ := (hu.mono hKsub).exists_lipschitzOnWith_of_compact
    (isCompact_Icc.prod (isCompact_closedBall x₀ 1))
  set h₁ : ℝ := min rA (ρs ^ 2 / (Lu + 1)) with hh₁
  have hh₁pos : 0 < h₁ := lt_min hrApos (by positivity)
  have hh₁rA : h₁ ≤ rA := min_le_left _ _
  have hLuh : Lu * h₁ ≤ ρs ^ 2 := by
    have h1 : h₁ ≤ ρs ^ 2 / (Lu + 1) := min_le_right _ _
    have h2 : (Lu : ℝ) * h₁ ≤ Lu * (ρs ^ 2 / (Lu + 1)) :=
      mul_le_mul_of_nonneg_left h1 Lu.coe_nonneg
    have h3 : (Lu : ℝ) * (ρs ^ 2 / (Lu + 1)) ≤ ρs ^ 2 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg ρs, Lu.coe_nonneg]
    exact h2.trans h3
  have hab : ∀ t ∈ Ioo (t₀ - h₁) (t₀ + h₁), t ∈ Icc (t₀ - rA) (t₀ + rA) ∧ |t - t₀| ≤ h₁ :=
    fun t ht ↦ ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
      by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]⟩
  set w : ℝ → 𝔼 → ℝ := fun t y ↦ u t y - φ y with hw
  have hwy : ∀ t y, w t y = u t y + ‖y - x₀‖ ^ 2 := fun t y ↦ by
    simp only [hw, hφdef]
    ring
  have hwx₀ : ∀ t ∈ Ioo (t₀ - h₁) (t₀ + h₁), w t x₀ ≤ ρs ^ 2 := fun t ht ↦ by
    have h1 := hLu.dist_le_mul (t, x₀) ⟨(hab t ht).1, mem_closedBall_self zero_le_one⟩ (t₀, x₀)
      ⟨⟨by linarith, by linarith⟩, mem_closedBall_self zero_le_one⟩
    rw [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, hx₀,
      sub_zero] at h1
    have h2 : (Lu : ℝ) * |t - t₀| ≤ Lu * h₁ := mul_le_mul_of_nonneg_left (hab t ht).2
      Lu.coe_nonneg
    rw [hwy]
    simp only [sub_self, norm_zero]
    linarith [le_abs_self (u t x₀)]
  obtain ⟨m, hmleast, hmconf, hmle, hmcont⟩ := exists_isLeast_of_confined (w := w) (x₀ := x₀)
    (a := t₀ - h₁) (b := t₀ + h₁) (r := 1) (ρ := ρs) (Λ := Lu) zero_le_one Lu.coe_nonneg
    (fun t ht ↦ by
      have h1 : ContinuousOn (fun y : 𝔼 ↦ u t y) (closedBall x₀ 1) :=
        hucont.comp (Continuous.prodMk_right t).continuousOn fun y _ ↦
          ⟨hIco (hab t ht).1, mem_univ _⟩
      exact h1.sub hφ.continuous.continuousOn)
    (fun t ht y hy ↦ by
      have h1 := hwx₀ t ht
      have h2 := hu0 t (hIcc (hab t ht).1) y
      rw [hwy t y]
      nlinarith)
    (fun t ht y hy hle' ↦ by
      have h1 := hwx₀ t ht
      have h2 := hu0 t (hIcc (hab t ht).1) y
      rw [hwy t y] at hle'
      exact (abs_le_of_sq_le_sq' (by linarith) hρspos.le).2)
    (fun t ht s' hs' y hy ↦ by
      have h1 := hLu.dist_le_mul (t, y) ⟨(hab t ht).1, by rwa [mem_closedBall, dist_eq_norm]⟩
        (s', y) ⟨(hab s' hs').1, by rwa [mem_closedBall, dist_eq_norm]⟩
      rw [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq] at h1
      simp only [hw]
      rw [sub_sub_sub_cancel_right]
      exact h1)
  -- Definition 13 on `(t₀ − h₁, t₀ + h₁)`
  have hgF : ∀ i : ℝ, Continuous fun y : 𝔼 ↦ H i y (gradient φ y) := fun i ↦
    hHc.comp (continuous_const.prodMk (continuous_id.prodMk hgc))
  set S : ℝ → ℝ := fun t ↦
    sSup ((fun y ↦ H (I t) y (gradient φ y)) '' {y | u t y - φ y = m t}) with hS
  have hSne : ∀ t ∈ Ioo (t₀ - h₁) (t₀ + h₁),
      ((fun y ↦ H (I t) y (gradient φ y)) '' {y | u t y - φ y = m t}).Nonempty := fun t ht ↦ by
    obtain ⟨y, hy⟩ := (hmleast t ht).1
    exact ⟨_, y, hy, rfl⟩
  have hSbdd : ∀ t ∈ Ioo (t₀ - h₁) (t₀ + h₁),
      BddAbove ((fun y ↦ H (I t) y (gradient φ y)) '' {y | u t y - φ y = m t}) := fun t ht ↦
    ((isCompact_closedBall x₀ ρs).bddAbove_image (hgF (I t)).continuousOn).mono
      (image_mono fun y hy ↦ by
        rw [mem_closedBall, dist_eq_norm]
        exact hmconf t ht y hy)
  obtain ⟨-, hSli, hdist⟩ := hsup (t₀ - h₁) (t₀ + h₁) (by linarith) (by linarith) (by linarith)
    φ (‖x₀‖ + ρs) m S hφ (fun t ht ↦ hmleast t ht)
    (fun t ht y hy ↦ by
      have h1 := hmconf t ht y hy
      have h2 := norm_le_insert' y x₀
      linarith)
    (fun t ht ↦ isLUB_csSup (hSne t ht) (hSbdd t ht))
  refine ⟨h₁, hh₁pos, fun h hh ↦ ⟨by linarith [hh.2], ?_⟩⟩
  have h1m : t₀ - h ∈ Ioo (t₀ - h₁) (t₀ + h₁) := ⟨by linarith [hh.2], by linarith [hh.1]⟩
  have h0m : t₀ ∈ Ioo (t₀ - h₁) (t₀ + h₁) := ⟨by linarith, by linarith⟩
  have hint := neg_integral_le_sub_of_forall_integral_le hmcont hSli hdist h1m h0m
    (by linarith [hh.1])
  have hm0 : m t₀ ≤ 0 := by
    have h1 := hmle t₀ h0m
    rw [hwy] at h1
    simpa [hx₀] using h1
  have hm1 : 0 ≤ m (t₀ - h) := by
    obtain ⟨y, hy⟩ := (hmleast _ h1m).1
    have hy' : w (t₀ - h) y = m (t₀ - h) := hy
    rw [← hy', hwy]
    linarith [hu0 _ (hIcc (hab _ h1m).1) y, sq_nonneg ‖y - x₀‖]
  have hsubI : Icc (t₀ - h) t₀ ⊆ Ioo (t₀ - h₁) (t₀ + h₁) := fun t ht ↦
    ⟨by linarith [ht.1, hh.2], by linarith [ht.2]⟩
  have hSle : ∀ t ∈ Icc (t₀ - h) t₀, S t ≤ -lagrangian H (I t) x₀ 0 + η := fun t ht ↦ by
    have htm := hsubI ht
    refine csSup_le (hSne t htm) ?_
    rintro _ ⟨y, hy, rfl⟩
    have h1 : ‖y - x₀‖ ≤ ρs := hmconf t htm y hy
    have h2 : ‖y - x₀‖ ≤ ρH := h1.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h3 : ‖gradient φ y‖ ≤ ρH := (hψc y (lt_of_le_of_lt h1 (lt_of_le_of_lt
      ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hρψ)))).le
    have h4 := hmod (I t) (hIJ' t (hIcc (hab t htm).1)) y (gradient φ y) h2 h3
    have h5 := hamiltonian_zero_le_neg_lagrangian_zero hH hH1 hL5 (I t) x₀
    change H (I t) y (gradient φ y) ≤ -lagrangian H (I t) x₀ 0 + η
    linarith [(abs_le.mp h4).2]
  have hle : t₀ - h ≤ t₀ := by linarith [hh.1]
  have hSint : IntervalIntegrable S volume (t₀ - h) t₀ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr
      (hSli.integrableOn_compact_subset hsubI isCompact_Icc)
  have hLint : IntervalIntegrable (fun s ↦ lagrangian H (I s) x₀ 0) volume (t₀ - h) t₀ :=
    (intervalIntegrable_comp_of_bounded hLc hI (⟨ht₀.1.le, ht₀.2⟩ : t₀ ∈ Ico 0 T)
      aestronglyMeasurable_const aestronglyMeasurable_const (K := ‖x₀‖) (R := 0)
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp)).mono_set
      (uIcc_subset_uIcc (by rw [uIcc_of_le ht₀.1.le]; exact ⟨by linarith [hh.2], hle⟩)
        right_mem_uIcc)
  have hLneg : IntervalIntegrable (fun s ↦ -lagrangian H (I s) x₀ 0) volume (t₀ - h) t₀ :=
    hLint.neg
  have hSup : ∫ t in (t₀ - h)..t₀, S t ≤ ∫ t in (t₀ - h)..t₀, (-lagrangian H (I t) x₀ 0 + η) :=
    intervalIntegral.integral_mono_on hle hSint (hLneg.add intervalIntegrable_const) hSle
  rw [intervalIntegral.integral_add hLneg intervalIntegrable_const,
    intervalIntegral.integral_neg, intervalIntegral.integral_const, smul_eq_mul,
    sub_sub_cancel] at hSup
  linarith [mul_comm h η]

end CalvezLam.Internal
