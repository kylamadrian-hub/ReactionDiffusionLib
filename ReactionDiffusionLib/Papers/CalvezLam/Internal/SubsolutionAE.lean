/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.Internal.Remark4
public import ReactionDiffusionLib.Viscosity.IsTimeMeasurableHJSubsolution
import ReactionDiffusionLib.Papers.CalvezLam.Internal.DistributionalIntegrated
import ReactionDiffusionLib.Papers.CalvezLam.Internal.DominatingFunction
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Subsolutions in the sense of Lions–Perthame satisfy the equation at points of differentiability

Calvez–Lam (arXiv:1809.05317v1), Appendix A (p. 14): "sub-solutions in the almost everywhere
sense, and viscosity sub-solutions in particular, lie automatically below the variational
solution"; Proposition 12 assumes `∂ₜu + H(I(t), x, dₓu) ≤ 0` almost everywhere (A.1).
For the subsolutions of Lions–Perthame (9) (`IsTimeMeasurableHJSubsolution`) this is proved here
at every point `(t₀, x₀)` of differentiability of `u` such that `I` is continuous at `t₀`
(`add_le_zero_of_isTimeMeasurableHJSubsolution`); for `I` of bounded variation all but countably
many `t₀` qualify.

The test function depends on the time step `s`:
`ψ(y) = p₀ · (y − x₀) + (ε/s) |y − x₀|² + χ(y)`, with `χ` a `C¹` function dominating `u` far away;
the maximisers of `u(t, ·) − ψ` for `t ∈ (t₀ − s, t₀ + 2s)` lie in `B̄(x₀, 3s)`.
-/

public section

namespace CalvezLam.Internal

open MeasureTheory Filter Set Topology Metric InnerProductSpace ReactionDiffusionLib.Viscosity
open scoped RealInnerProductSpace

variable {d : ℕ}

/-- The space `ℝᵈ`, for the section variable `d`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `d)))

/-- The maximum version of `exists_isLeast_of_confined`. -/
theorem exists_isGreatest_of_confined {w : ℝ → 𝔼 → ℝ} {x₀ : 𝔼} {a b r ρ Λ : ℝ} (hr : 0 ≤ r)
    (hΛ : 0 ≤ Λ) (hcont : ∀ t ∈ Ioo a b, ContinuousOn (w t) (closedBall x₀ r))
    (hout : ∀ t ∈ Ioo a b, ∀ y, r < ‖y - x₀‖ → w t y < w t x₀)
    (hconf : ∀ t ∈ Ioo a b, ∀ y, ‖y - x₀‖ ≤ r → w t x₀ ≤ w t y → ‖y - x₀‖ ≤ ρ)
    (hlip : ∀ t ∈ Ioo a b, ∀ s ∈ Ioo a b, ∀ y, ‖y - x₀‖ ≤ r → |w t y - w s y| ≤ Λ * |t - s|) :
    ∃ m : ℝ → ℝ, (∀ t ∈ Ioo a b, IsGreatest (range (w t)) (m t)) ∧
      (∀ t ∈ Ioo a b, ∀ y, w t y = m t → ‖y - x₀‖ ≤ ρ) ∧ (∀ t ∈ Ioo a b, w t x₀ ≤ m t) ∧
      ContinuousOn m (Ioo a b) := by
  obtain ⟨m', h1, h2, h3, h4⟩ := exists_isLeast_of_confined (w := fun t y ↦ -w t y) (x₀ := x₀)
    (a := a) (b := b) (ρ := ρ) hr hΛ (fun t ht ↦ (hcont t ht).neg)
    (fun t ht y hy ↦ neg_lt_neg (hout t ht y hy))
    (fun t ht y hy hle ↦ hconf t ht y hy (neg_le_neg_iff.mp hle))
    (fun t ht s hs y hy ↦ by
      rw [neg_sub_neg, abs_sub_comm]
      exact hlip t ht s hs y hy)
  refine ⟨fun t ↦ -m' t, fun t ht ↦ ?_, fun t ht y hy ↦ h2 t ht y ?_, fun t ht ↦ ?_, h4.neg⟩
  · obtain ⟨⟨y, hy⟩, hlb⟩ := h1 t ht
    have hy' : -w t y = m' t := hy
    refine ⟨⟨y, by linarith⟩, ?_⟩
    rintro _ ⟨z, rfl⟩
    have h5 : m' t ≤ -w t z := hlb ⟨z, rfl⟩
    linarith
  · have hy' : w t y = -m' t := hy
    change -w t y = m' t
    linarith
  · have h5 : m' t ≤ -w t x₀ := h3 t ht
    linarith

/-- The gradient of `y ↦ p₀ · (y − x₀) + κ |y − x₀|²`. -/
theorem gradient_inner_add_mul_norm_sq (p₀ x₀ : 𝔼) (κ : ℝ) (y : 𝔼) :
    gradient (fun y : 𝔼 ↦ ⟪p₀, y - x₀⟫_ℝ + κ * ‖y - x₀‖ ^ 2) y = p₀ + (2 * κ) • (y - x₀) := by
  have h0 : HasFDerivAt (fun y : 𝔼 ↦ y - x₀) (ContinuousLinearMap.id ℝ 𝔼) y :=
    (hasFDerivAt_id y).sub_const x₀
  have h1 : HasFDerivAt (fun y : 𝔼 ↦ ⟪p₀, y - x₀⟫_ℝ) (innerSL ℝ p₀) y := by
    have h := ((innerSL ℝ p₀).hasFDerivAt (x := y - x₀)).comp y h0
    rw [ContinuousLinearMap.comp_id] at h
    exact h
  have h2 : HasFDerivAt (fun y : 𝔼 ↦ ‖y - x₀‖ ^ 2) (2 • innerSL ℝ (y - x₀)) y := by
    have h := ((hasStrictFDerivAt_norm_sq (y - x₀)).hasFDerivAt).comp y h0
    rw [ContinuousLinearMap.comp_id] at h
    exact h
  have h3 := h1.add (h2.const_mul κ)
  have h4 : innerSL ℝ p₀ + κ • (2 • innerSL ℝ (y - x₀)) =
      toDual ℝ 𝔼 (p₀ + (2 * κ) • (y - x₀)) := by
    ext v
    simp only [two_nsmul, add_apply, smul_apply, innerSL_apply_apply, toDual_apply_apply,
      inner_add_left, real_inner_smul_left, smul_eq_mul]
    ring
  rw [h4] at h3
  exact (hasGradientAt_iff_hasFDerivAt.mpr h3).gradient

/-- **A subsolution in the sense of Lions–Perthame (9) satisfies the equation at points of
differentiability.** If `u` is differentiable at `(t₀, x₀)` with `∂ₜu = q₀`, `∇ₓu = p₀`, and `I`
is continuous at `t₀`, then `q₀ + H(I(t₀), x₀, p₀) ≤ 0`. -/
theorem add_le_zero_of_isTimeMeasurableHJSubsolution
    {H : ℝ → 𝔼 → 𝔼 → ℝ} {I : ℝ → ℝ} {T : ℝ} {u : ℝ → 𝔼 → ℝ}
    (hH : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ H z.1 z.2.1 z.2.2))
    (hu : LocallyLipschitzOn (Ico 0 T ×ˢ univ) (fun z : ℝ × 𝔼 ↦ u z.1 z.2))
    (hsub : IsTimeMeasurableHJSubsolution (fun t x p ↦ H (I t) x p) T u)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T) (hI : ContinuousAt I t₀) {x₀ p₀ : 𝔼} {q₀ : ℝ}
    (hdiff : HasFDerivAt (fun z : ℝ × 𝔼 ↦ u z.1 z.2)
      (q₀ • ContinuousLinearMap.fst ℝ ℝ 𝔼 +
        (innerSL ℝ p₀).comp (ContinuousLinearMap.snd ℝ ℝ 𝔼)) (t₀, x₀)) :
    q₀ + H (I t₀) x₀ p₀ ≤ 0 := by
  by_contra hneg
  rw [not_le] at hneg
  set H₀ := H (I t₀) x₀ p₀ with hH₀
  set η : ℝ := (q₀ + H₀) / 9 with hη
  have hηpos : 0 < η := by rw [hη]; linarith
  -- continuity of `H` and of `I`
  obtain ⟨ρH, hρH, hHc⟩ : ∃ ρH > 0, ∀ i y p, |i - I t₀| < ρH → ‖y - x₀‖ < ρH →
      ‖p - p₀‖ < ρH → H₀ - η < H i y p := by
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp
      (hH.continuousAt (x := (I t₀, x₀, p₀))) η hηpos
    refine ⟨δ, hδ, fun i y p hi hy hp ↦ ?_⟩
    have h1 := h (x := (i, y, p)) (by
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, dist_eq_norm, dist_eq_norm]
      exact max_lt hi (max_lt hy hp))
    rw [Real.dist_eq] at h1
    linarith [(abs_lt.mp h1).1]
  obtain ⟨hIr, hhIr, hIc⟩ : ∃ hIr > 0, ∀ t, |t - t₀| < hIr → |I t - I t₀| < ρH := by
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hI ρH hρH
    exact ⟨δ, hδ, fun t ht ↦ by
      have := h (x := t) (by rwa [Real.dist_eq])
      rwa [Real.dist_eq] at this⟩
  set ε : ℝ := min η (ρH / 7) with hε
  have hεpos : 0 < ε := lt_min hηpos (by positivity)
  have hεη : ε ≤ η := min_le_left _ _
  have hερ : 7 * ε ≤ ρH := by linarith [min_le_right η (ρH / 7)]
  -- first-order expansion of `u` at `(t₀, x₀)`
  obtain ⟨rA, hrA, hIcc, hexp⟩ : ∃ rA > 0, Icc (t₀ - rA) (t₀ + rA) ⊆ Ioo 0 T ∧
      ∀ t y, |t - t₀| ≤ rA → ‖y - x₀‖ ≤ rA →
        |u t y - u t₀ x₀ - q₀ * (t - t₀) - ⟪p₀, y - x₀⟫_ℝ| ≤ ε * (|t - t₀| + ‖y - x₀‖) := by
    have h1 := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hdiff).def hεpos
    obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.eventually_nhds_iff_ball.mp h1
    obtain ⟨ρ₁, hρ₁, hsubI⟩ := Metric.isOpen_iff.mp isOpen_Ioo t₀ ht₀
    refine ⟨min (ρ₀ / 2) (ρ₁ / 2), lt_min (half_pos hρ₀) (half_pos hρ₁), fun t ht ↦ hsubI ?_,
      fun t y ht hy ↦ ?_⟩
    · rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2, min_le_right (ρ₀ / 2) (ρ₁ / 2)]
    · have hmem : ((t - t₀, y - x₀) : ℝ × 𝔼) ∈ ball (0 : ℝ × 𝔼) ρ₀ := by
        rw [mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
        exact max_lt (by linarith [min_le_left (ρ₀ / 2) (ρ₁ / 2)])
          (by linarith [min_le_left (ρ₀ / 2) (ρ₁ / 2)])
      have h2 := hball _ hmem
      simp only [Prod.mk_add_mk, add_sub_cancel, add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', smul_eq_mul, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd', innerSL_apply_apply, Real.norm_eq_abs, Prod.norm_def] at h2
      have h3 : max |t - t₀| ‖y - x₀‖ ≤ |t - t₀| + ‖y - x₀‖ :=
        max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
      have h4 : u t y - u t₀ x₀ - q₀ * (t - t₀) - ⟪p₀, y - x₀⟫_ℝ =
          u t y - u t₀ x₀ - (q₀ * (t - t₀) + ⟪p₀, y - x₀⟫_ℝ) := by ring
      rw [h4]
      exact h2.trans (mul_le_mul_of_nonneg_left h3 hεpos.le)
  have hIco : Icc (t₀ - rA) (t₀ + rA) ⊆ Ico 0 T := fun t ht ↦ ⟨(hIcc ht).1.le, (hIcc ht).2⟩
  -- bounds on `u`
  have hucont : ContinuousOn (fun z : ℝ × 𝔼 ↦ u z.1 z.2) (Ico 0 T ×ˢ univ) := hu.continuousOn
  have hKsub : ∀ ρ : ℝ, Icc (t₀ - rA) (t₀ + rA) ×ˢ closedBall x₀ ρ ⊆ Ico 0 T ×ˢ (univ : Set 𝔼) :=
    fun ρ z hz ↦ ⟨hIco hz.1, mem_univ _⟩
  obtain ⟨Lu, hLu⟩ := (hu.mono (hKsub rA)).exists_lipschitzOnWith_of_compact
    (isCompact_Icc.prod (isCompact_closedBall x₀ rA))
  have hbdd : ∀ k : ℕ, ∃ M : ℝ, ∀ t ∈ Icc (t₀ - rA) (t₀ + rA), ∀ y : 𝔼, ‖y - x₀‖ ≤ k →
      |u t y| ≤ M := fun k ↦ by
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod
      (isCompact_closedBall x₀ (k : ℝ))).exists_bound_of_continuousOn (hucont.mono (hKsub k))
    exact ⟨M, fun t ht y hy ↦ hM (t, y) ⟨ht, by rwa [mem_closedBall, dist_eq_norm]⟩⟩
  choose Mu hMu using hbdd
  set N : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range (k + 1), |Mu j| with hN
  have hNmono : Monotone N := fun i j hij ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ ↦ abs_nonneg _
  have hMN : ∀ k, Mu k ≤ N k := fun k ↦ (le_abs_self _).trans
    (Finset.single_le_sum (f := fun j ↦ |Mu j|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_self k)))
  have huN : ∀ t ∈ Icc (t₀ - rA) (t₀ + rA), ∀ y : 𝔼, |u t y| ≤ N ⌈‖y - x₀‖⌉₊ := fun t ht y ↦
    (hMu _ t ht y (Nat.le_ceil _)).trans (hMN _)
  -- the dominating function
  set B : 𝔼 → ℝ := fun y ↦ 2 * N ⌈‖y - x₀‖⌉₊ + ‖p₀‖ * ‖y - x₀‖ + 1 with hB
  have hBbdd : ∀ r : ℝ, ∃ M : ℝ, ∀ y, ‖y - x₀‖ ≤ r → B y ≤ M := fun r ↦
    ⟨2 * N ⌈r⌉₊ + ‖p₀‖ * r + 1, fun y hy ↦ by
      have h1 := hNmono (Nat.ceil_mono hy)
      have h2 := mul_le_mul_of_nonneg_left hy (norm_nonneg p₀)
      simp only [hB]
      linarith⟩
  obtain ⟨χ, hχ, hχ0, hχz, hχB⟩ := exists_contDiff_dominating x₀ (half_pos hrA) hBbdd
  have hχx₀ : χ x₀ = 0 := hχz x₀ (by
    rw [sub_self, norm_zero]
    exact (half_pos hrA).le)
  -- the time step and the test function
  set s : ℝ := min (rA / 8) (min (hIr / 3) (ρH / 4)) with hs
  have hspos : 0 < s := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hsrA : 8 * s ≤ rA := by linarith [min_le_left (rA / 8) (min (hIr / 3) (ρH / 4))]
  have hsI : 3 * s ≤ hIr := by
    linarith [(min_le_right (rA / 8) (min (hIr / 3) (ρH / 4))).trans (min_le_left _ _)]
  have hsρ : 4 * s ≤ ρH := by
    linarith [(min_le_right (rA / 8) (min (hIr / 3) (ρH / 4))).trans (min_le_right _ _)]
  set κ : ℝ := ε / s with hκ
  have hκpos : 0 < κ := div_pos hεpos hspos
  have hκs : κ * s = ε := div_mul_cancel₀ ε hspos.ne'
  set ψ : 𝔼 → ℝ := fun y ↦ ⟪p₀, y - x₀⟫_ℝ + κ * ‖y - x₀‖ ^ 2 + χ y with hψdef
  have hψ : ContDiff ℝ 1 ψ :=
    ((contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)).add
      (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ))).add hχ
  have hψx₀ : ψ x₀ = 0 := by simp [hψdef, hχx₀]
  have hwx₀ : ∀ t, u t x₀ - ψ x₀ = u t x₀ := fun t ↦ by rw [hψx₀, sub_zero]
  have hab : ∀ t ∈ Ioo (t₀ - s) (t₀ + 2 * s), |t - t₀| ≤ 2 * s ∧ |t - t₀| ≤ rA ∧
      t ∈ Icc (t₀ - rA) (t₀ + rA) := fun t ht ↦
    ⟨by rw [abs_le]; constructor <;> linarith [ht.1, ht.2],
      by rw [abs_le]; constructor <;> linarith [ht.1, ht.2],
      ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  set w : ℝ → 𝔼 → ℝ := fun t y ↦ u t y - ψ y with hw
  have hwin : ∀ t ∈ Ioo (t₀ - s) (t₀ + 2 * s), ∀ y, ‖y - x₀‖ ≤ rA →
      w t y - w t x₀ ≤ 4 * ε * s + ε * ‖y - x₀‖ - κ * ‖y - x₀‖ ^ 2 := fun t ht y hy ↦ by
    obtain ⟨h1, h2, -⟩ := hab t ht
    have h3 := hexp t y h2 hy
    have h4 := hexp t x₀ h2 (by rw [sub_self, norm_zero]; exact hrA.le)
    rw [sub_self, inner_zero_right, norm_zero] at h4
    have h5 : ε * |t - t₀| ≤ ε * (2 * s) := mul_le_mul_of_nonneg_left h1 hεpos.le
    have hwy : w t y = u t y - (⟪p₀, y - x₀⟫_ℝ + κ * ‖y - x₀‖ ^ 2 + χ y) := rfl
    have hwx : w t x₀ = u t x₀ := hwx₀ t
    rw [hwy, hwx]
    linarith [(abs_le.mp h3).2, (abs_le.mp h4).1, hχ0 y]
  obtain ⟨m, hmg, hmconf, hmge, hmcont⟩ := exists_isGreatest_of_confined (w := w) (x₀ := x₀)
    (a := t₀ - s) (b := t₀ + 2 * s) (r := rA) (ρ := 3 * s) (Λ := Lu) hrA.le Lu.coe_nonneg
    (fun t ht ↦ by
      have h1 : ContinuousOn (fun y : 𝔼 ↦ u t y) (closedBall x₀ rA) :=
        hucont.comp (Continuous.prodMk_right t).continuousOn fun y _ ↦
          ⟨hIco (hab t ht).2.2, mem_univ _⟩
      exact h1.sub hψ.continuous.continuousOn)
    (fun t ht y hy ↦ by
      have h1 := hχB y (by linarith)
      have h2 := huN t (hab t ht).2.2 y
      have h3 := huN t (hab t ht).2.2 x₀
      have h4 : N ⌈‖x₀ - x₀‖⌉₊ ≤ N ⌈‖y - x₀‖⌉₊ := hNmono (Nat.ceil_mono (by simp))
      have h5 : -(‖p₀‖ * ‖y - x₀‖) ≤ ⟪p₀, y - x₀⟫_ℝ :=
        (neg_le_neg (abs_real_inner_le_norm _ _)).trans (neg_abs_le _)
      have h6 : 0 ≤ κ * ‖y - x₀‖ ^ 2 := by positivity
      simp only [hB] at h1
      have hwy : w t y = u t y - (⟪p₀, y - x₀⟫_ℝ + κ * ‖y - x₀‖ ^ 2 + χ y) := rfl
      have hwx : w t x₀ = u t x₀ := hwx₀ t
      rw [hwy, hwx]
      linarith [le_abs_self (u t y), neg_abs_le (u t x₀)])
    (fun t ht y hy hle' ↦ by
      have h1 := hwin t ht y hy
      by_contra hcon
      rw [not_le] at hcon
      have h2 : 0 ≤ 4 * ε * s + ε * ‖y - x₀‖ - κ * ‖y - x₀‖ ^ 2 := by linarith
      have h3 : 0 ≤ (4 * ε * s + ε * ‖y - x₀‖ - κ * ‖y - x₀‖ ^ 2) * s :=
        mul_nonneg h2 hspos.le
      have h4 : (4 * ε * s + ε * ‖y - x₀‖ - κ * ‖y - x₀‖ ^ 2) * s =
          ε * (4 * s ^ 2 + ‖y - x₀‖ * s - ‖y - x₀‖ ^ 2) := by
        rw [← hκs]
        ring
      rw [h4] at h3
      have h5 : 0 ≤ 4 * s ^ 2 + ‖y - x₀‖ * s - ‖y - x₀‖ ^ 2 :=
        nonneg_of_mul_nonneg_right h3 hεpos
      nlinarith)
    (fun t ht s' hs' y hy ↦ by
      have h1 := hLu.dist_le_mul (t, y) ⟨(hab t ht).2.2, by rwa [mem_closedBall, dist_eq_norm]⟩
        (s', y) ⟨(hab s' hs').2.2, by rwa [mem_closedBall, dist_eq_norm]⟩
      rw [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq] at h1
      simp only [hw]
      rw [sub_sub_sub_cancel_right]
      exact h1)
  -- Lions–Perthame (9) on `(t₀ − s, t₀ + 2s)`
  have ha0 : 0 ≤ t₀ - s := (hIcc (show t₀ - s ∈ Icc (t₀ - rA) (t₀ + rA) from
    ⟨by linarith, by linarith⟩)).1.le
  have hbT : t₀ + 2 * s ≤ T := (hIcc (show t₀ + 2 * s ∈ Icc (t₀ - rA) (t₀ + rA) from
    ⟨by linarith, by linarith⟩)).2.le
  have hgc : Continuous (gradient ψ) :=
    (toDual ℝ 𝔼).symm.continuous.comp (hψ.continuous_fderiv one_ne_zero)
  have hgF : ∀ i : ℝ, Continuous fun y : 𝔼 ↦ H i y (gradient ψ y) := fun i ↦
    hH.comp (continuous_const.prodMk (continuous_id.prodMk hgc))
  set S : ℝ → ℝ := fun t ↦
    sInf ((fun y ↦ H (I t) y (gradient ψ y)) '' {y | u t y - ψ y = m t}) with hS
  have hSne : ∀ t ∈ Ioo (t₀ - s) (t₀ + 2 * s),
      ((fun y ↦ H (I t) y (gradient ψ y)) '' {y | u t y - ψ y = m t}).Nonempty := fun t ht ↦ by
    obtain ⟨y, hy⟩ := (hmg t ht).1
    exact ⟨_, y, hy, rfl⟩
  have hSbdd : ∀ t ∈ Ioo (t₀ - s) (t₀ + 2 * s),
      BddBelow ((fun y ↦ H (I t) y (gradient ψ y)) '' {y | u t y - ψ y = m t}) := fun t ht ↦
    ((isCompact_closedBall x₀ (3 * s)).bddBelow_image (hgF (I t)).continuousOn).mono
      (image_mono fun y hy ↦ by
        rw [mem_closedBall, dist_eq_norm]
        exact hmconf t ht y hy)
  obtain ⟨-, hSli, hdist⟩ := hsub (t₀ - s) (t₀ + 2 * s) ha0 (by linarith) hbT ψ
    (‖x₀‖ + 3 * s + 1) m S hψ (fun t ht ↦ hmg t ht)
    (fun t ht y hy ↦ by
      have h1 : w t y ≤ m t := (hmg t ht).2 (mem_range_self y)
      refine lt_of_le_of_ne h1 fun heq ↦ ?_
      have h2 := hmconf t ht y heq
      have h3 := norm_le_insert' y x₀
      linarith)
    (fun t ht ↦ isGLB_csInf (hSne t ht) (hSbdd t ht))
  have h0m : t₀ ∈ Ioo (t₀ - s) (t₀ + 2 * s) := ⟨by linarith, by linarith⟩
  have h1m : t₀ + s ∈ Ioo (t₀ - s) (t₀ + 2 * s) := ⟨by linarith, by linarith⟩
  have hint := sub_le_neg_integral_of_forall_integral_le hmcont hSli hdist h0m h1m (by linarith)
  have hlow : q₀ * s - 7 * ε * s ≤ m (t₀ + s) - m t₀ := by
    obtain ⟨y₀, hy₀⟩ := (hmg t₀ h0m).1
    have hy₀' : w t₀ y₀ = m t₀ := hy₀
    have hr₀ := hmconf t₀ h0m y₀ hy₀'
    have h1 : w (t₀ + s) y₀ ≤ m (t₀ + s) := (hmg _ h1m).2 (mem_range_self y₀)
    have h2 := hexp (t₀ + s) y₀ (by rw [add_sub_cancel_left, abs_of_pos hspos]; linarith)
      (by linarith)
    have h3 := hexp t₀ y₀ (by rw [sub_self, abs_zero]; exact hrA.le) (by linarith)
    rw [add_sub_cancel_left, abs_of_pos hspos] at h2
    rw [sub_self, abs_zero, mul_zero, sub_zero, zero_add] at h3
    have h4 : w (t₀ + s) y₀ - w t₀ y₀ = u (t₀ + s) y₀ - u t₀ y₀ := by
      simp only [hw]
      ring
    have h5 : ε * ‖y₀ - x₀‖ ≤ ε * (3 * s) := mul_le_mul_of_nonneg_left hr₀ hεpos.le
    linarith [(abs_le.mp h2).1, (abs_le.mp h3).2]
  have hSge : ∀ t ∈ Icc t₀ (t₀ + s), H₀ - η ≤ S t := fun t ht ↦ by
    have htm : t ∈ Ioo (t₀ - s) (t₀ + 2 * s) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine le_csInf (hSne t htm) ?_
    rintro _ ⟨y, hy, rfl⟩
    have h1 : ‖y - x₀‖ ≤ 3 * s := hmconf t htm y hy
    have h2 : gradient ψ y = p₀ + (2 * κ) • (y - x₀) := by
      have hev : ψ =ᶠ[𝓝 y] fun y ↦ ⟪p₀, y - x₀⟫_ℝ + κ * ‖y - x₀‖ ^ 2 := by
        have hmem : ball x₀ (rA / 2) ∈ 𝓝 y :=
          isOpen_ball.mem_nhds (by rw [mem_ball, dist_eq_norm]; linarith)
        filter_upwards [hmem] with z hz
        have hz0 : χ z = 0 := hχz z (by rw [← dist_eq_norm]; exact (mem_ball.mp hz).le)
        simp only [hψdef, hz0, add_zero]
      rw [gradient, hev.fderiv_eq]
      exact gradient_inner_add_mul_norm_sq p₀ x₀ κ y
    have h3 : ‖gradient ψ y - p₀‖ < ρH := by
      rw [h2, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have h5 : 2 * κ * ‖y - x₀‖ ≤ 2 * κ * (3 * s) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h6 : 2 * κ * (3 * s) = 6 * ε := by
        rw [← hκs]
        ring
      linarith
    have h4 : |I t - I t₀| < ρH := hIc t (by
      rw [abs_lt]
      constructor <;> linarith [ht.1, ht.2])
    exact (hHc _ _ _ h4 (by linarith) h3).le
  have hSint : IntervalIntegrable S volume t₀ (t₀ + s) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
      (hSli.integrableOn_compact_subset
        (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩) isCompact_Icc)
  have hSlow : ∫ _ in t₀..(t₀ + s), (H₀ - η) ≤ ∫ t in t₀..(t₀ + s), S t :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hSint hSge
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hSlow
  have h9 : (q₀ + H₀) * s = 9 * η * s := by
    rw [hη]
    ring
  linarith [mul_pos hηpos hspos, mul_le_mul_of_nonneg_right hεη hspos.le]

end CalvezLam.Internal
