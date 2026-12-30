/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.Internal.Thm2InfConv
public import ReactionDiffusionLib.Papers.CalvezLam.Internal.Lagrangian
public import ReactionDiffusionLib.Papers.CalvezLam.Internal.ValueBasic
public import ReactionDiffusionLib.Papers.CalvezLam.SatisfiesL3
public import ReactionDiffusionLib.Viscosity.IsTimeMeasurableHJSupersolution
import ReactionDiffusionLib.Papers.CalvezLam.Internal.Remark4
import ReactionDiffusionLib.Papers.CalvezLam.Internal.SubsolutionAE
import ReactionDiffusionLib.Papers.CalvezLam.Internal.DistributionalIntegrated
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Theorem 2: one backward step for the inf-convolution of a supersolution

Calvez–Lam (arXiv:1809.05317v1), Theorem 2 (uniqueness part): `u ≥ V` for a nonnegative
locally Lipschitz supersolution `u` in the sense of Definition 13. The key local estimate
(`exists_step_infConv`): for the spatial inf-convolution `w = infConv u κ` and every
`τ ∈ (0, t₁]`, `|y| ≤ K`, there are a velocity `v` (bounded independently of `κ`, `τ`, `y`) and
`h ∈ (0, τ]` with
`w(τ − h, y − h v) + ∫_{τ−h}^{τ} L(I(s), y − (τ − s) v, v) ds ≤ w(τ, y) + η h`.

Route. Let `y*` be a minimiser of `u(τ, ·) + κ |y − ·|²`, `p = 2κ (y − y*)`, `c = I(τ−)` and
`v = ∇ₚH(c, y, p)`, so that `p · v = H(c, y, p) + L(c, y, v)`.
* semiconcavity: `w(τ − h, x') ≤ u(τ − h, z) + κ |x' − z|²` for all `z`, `x' = y − h v`;
* Definition 13 with the test function `φ(z) = 2κ (x' − y*) · (z − y*) − (κ + 1) |z − y*|²`
  (`eventually_infConv_le_penalized`): the minimum of `u(t, ·) − φ` is
  `min_z (u(t, z) + κ |x' − z|² + |z − y*|²) − κ |x' − y*|²`; the penalisation `|z − y*|²`
  makes `y*` a strict minimum point at `(τ, y)`, so the minimisers for `t` near `τ` stay near
  `y*` and `sup H ≤ H(c, y, p) + η/4`;
* continuity of `L` at `(c, y, v)` (`eventually_integral_lagrangian_le`);
* `κ |x' − y*|² = κ |y − y*|² − h p · v + κ h² |v|²`.
-/

public section

namespace CalvezLam.Internal

open MeasureTheory Filter Set Topology Metric InnerProductSpace ReactionDiffusionLib.Viscosity
open scoped NNReal RealInnerProductSpace

variable {d : ℕ}

/-- The space `ℝᵈ`, for the section variable `d`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `d)))

/-- `M h < c` for small positive `h`. -/
theorem eventually_mul_lt (M : ℝ) {c : ℝ} (hc : 0 < c) : ∀ᶠ h in 𝓝[>] (0 : ℝ), M * h < c := by
  have h1 : Tendsto (fun h : ℝ ↦ M * h) (𝓝 0) (𝓝 0) :=
    (continuous_const.mul continuous_id).tendsto' 0 0 (by simp)
  exact (h1.eventually (eventually_lt_nhds hc)).filter_mono nhdsWithin_le_nhds

/-- The left limit `c = I(τ−)` of a function of bounded variation, with `|c| ≤ J + 1`. -/
theorem exists_left_limit_of_boundedVariationOn {I : ℝ → ℝ} {T J τ : ℝ}
    (hI : BoundedVariationOn I (Ioo 0 T)) (hIJ : ∀ s ∈ Ioo 0 T, I s ∈ Ioo (-J) J)
    (hτ : τ ∈ Ioc 0 T) :
    ∃ c : ℝ, |c| ≤ J + 1 ∧
      ∀ ε > 0, ∃ δ > 0, ∀ s, 0 < s → τ - δ < s → s < τ → |I s - c| < ε := by
  obtain ⟨c, hc⟩ := hI.exists_tendsto_left τ
  have E : ∀ ε > 0, ∃ δ > 0, ∀ s, 0 < s → τ - δ < s → s < τ → |I s - c| < ε := fun ε hε ↦ by
    obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.mp hc ε hε
    refine ⟨δ, hδ, fun s h0 hs1 hs2 ↦ ?_⟩
    have := h (x := s) ⟨⟨h0, hs2.trans_le hτ.2⟩, hs2⟩ (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith)
    rwa [Real.dist_eq] at this
  refine ⟨c, ?_, E⟩
  obtain ⟨δ, hδ, h⟩ := E 1 one_pos
  set s : ℝ := max (τ / 2) (τ - δ / 2) with hs
  have hs0 : 0 < s := lt_max_of_lt_left (half_pos hτ.1)
  have hs1 : τ - δ < s := lt_max_of_lt_right (by linarith)
  have hs2 : s < τ := max_lt (half_lt_self hτ.1) (by linarith)
  have h1 := h s hs0 hs1 hs2
  have h2 := hIJ s ⟨hs0, hs2.trans_le hτ.2⟩
  rw [abs_lt] at h1
  rw [abs_le]
  constructor <;> linarith [h2.1, h2.2]

/-- **Step (e).** `∫_{τ−h}^{τ} L(I(s), y − (τ − s) v, v) ds ≤ h (L(c, y, v) + ε)` for small
`h > 0`, where `c = I(τ−)`. -/
theorem eventually_integral_lagrangian_le {L : ℝ → 𝔼 → 𝔼 → ℝ} {I : ℝ → ℝ} {T τ c ε : ℝ}
    (hL : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ L z.1 z.2.1 z.2.2))
    (hI : BoundedVariationOn I (Ioo 0 T)) (hτ : τ ∈ Ioo 0 T) (hε : 0 < ε)
    (hc : ∀ ε > 0, ∃ δ > 0, ∀ s, 0 < s → τ - δ < s → s < τ → |I s - c| < ε) (y v : 𝔼) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∫ s in (τ - h)..τ, L (I s) (y - (τ - s) • v) v ≤ h * (L c y v + ε) := by
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp (hL.continuousAt (x := (c, y, v))) ε hε
  obtain ⟨δc, hδc, hIc⟩ := hc δ hδ
  have hint : IntervalIntegrable (fun s ↦ L (I s) (y - (τ - s) • v) v) volume 0 τ := by
    refine intervalIntegrable_comp_of_bounded hL hI ⟨hτ.1.le, hτ.2⟩
      ((by fun_prop : Continuous fun s : ℝ ↦ y - (τ - s) • v).aestronglyMeasurable)
      aestronglyMeasurable_const (K := ‖y‖ + τ * ‖v‖) (R := ‖v‖) (fun s hs ↦ ?_)
      (fun _ _ ↦ le_rfl)
    calc ‖y - (τ - s) • v‖ ≤ ‖y‖ + ‖(τ - s) • v‖ := norm_sub_le _ _
      _ = ‖y‖ + (τ - s) * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2])]
      _ ≤ ‖y‖ + τ * ‖v‖ := by
        have := mul_le_mul_of_nonneg_right (by linarith [hs.1] : τ - s ≤ τ) (norm_nonneg v)
        linarith
  filter_upwards [eventually_mem_nhdsWithin, eventually_mul_lt 1 hτ.1, eventually_mul_lt 1 hδc,
    eventually_mul_lt ‖v‖ hδ] with h (h0 : 0 < h) h1 h2 h3
  rw [one_mul] at h1 h2
  have hle : τ - h ≤ τ := by linarith
  have hint' : IntervalIntegrable (fun s ↦ L (I s) (y - (τ - s) • v) v) volume (τ - h) τ :=
    hint.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hτ.1.le]; exact ⟨by linarith, hle⟩)
      right_mem_uIcc)
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hle hint'
    (intervalIntegrable_const (c := L c y v + ε)) (fun s hs ↦ by
      have h4 := hIc s (by linarith [hs.1]) (by linarith [hs.1]) hs.2
      have h5 : dist (I s, y - (τ - s) • v, v) (c, y, v) < δ := by
        rw [Prod.dist_eq, Prod.dist_eq, dist_self, Real.dist_eq, dist_eq_norm,
          sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by linarith [hs.2] : 0 < τ - s)]
        refine max_lt h4 (max_lt ?_ hδ)
        have := mul_le_mul_of_nonneg_right (by linarith [hs.1] : τ - s ≤ h) (norm_nonneg v)
        linarith
      have h6 := hcont h5
      simp only [Real.dist_eq] at h6
      linarith [(abs_lt.mp h6).2])
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at hmono
  exact hmono

/-- **The velocity bound.** Under (L3), `|∇ₚH(c, y, p)| ≤ R₁` for `|c| ≤ J`, `|y| ≤ K`,
`|p| ≤ P`. -/
theorem exists_norm_gradient_le {H : ℝ → 𝔼 → 𝔼 → ℝ}
    (hH : ContDiff ℝ 2 (fun z : ℝ × 𝔼 × 𝔼 ↦ H z.1 z.2.1 z.2.2)) (hH1 : SatisfiesH1 H)
    (hL3 : SatisfiesL3 (lagrangian H)) (J K P : ℝ) :
    ∃ R₁ : ℝ≥0, ∀ c ∈ Icc (-J) J, ∀ y : 𝔼, ‖y‖ ≤ K → ∀ p : 𝔼, ‖p‖ ≤ P →
      ‖gradient (H c y) p‖ ≤ R₁ := by
  obtain ⟨CΘ, -, Θ, hΘ0, hΘs, hLb⟩ := hL3 (|J| + 1) (by positivity)
  obtain ⟨C₀, -, hC₀⟩ := exists_mul_sub_le_of_superlinear hΘ0 hΘs (P + 1)
  have hcQ := (isCompact_Icc (a := -J) (b := J)).prod
    ((isCompact_closedBall (0 : 𝔼) K).prod (isCompact_closedBall (0 : 𝔼) P))
  obtain ⟨CH, hCH⟩ := hcQ.exists_bound_of_continuousOn hH.continuous.continuousOn
  refine ⟨(C₀ + CΘ + CH).toNNReal, fun c hc y hy p hp ↦ ?_⟩
  set v := gradient (H c y) p with hv
  have h1 := (inner_eq_add_lagrangian_iff hH hH1 c y p v).mpr rfl
  have h2 := real_inner_le_norm p v
  have h3 := hLb c ⟨by linarith [hc.1, le_abs_self J], by linarith [hc.2, le_abs_self J]⟩ y v
  have h4 := hC₀ ‖v‖ (norm_nonneg _)
  have h5 : |H c y p| ≤ CH := by
    have := hCH (c, y, p) ⟨hc, by simpa using hy, by simpa using hp⟩
    simpa using this
  have h6 : ‖p‖ * ‖v‖ ≤ P * ‖v‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg _)
  refine le_trans ?_ (Real.le_coe_toNNReal _)
  linarith [neg_abs_le (H c y p)]

variable {H : ℝ → 𝔼 → 𝔼 → ℝ} {T : ℝ} {I : ℝ → ℝ} {u : ℝ → 𝔼 → ℝ}

/-- **Steps (a)–(c).** Definition 13 with the penalised test function
`φ(z) = 2κ (x' − y*) · (z − y*) − (κ + 1) |z − y*|²`, `x' = y − h v`: for small `h > 0`,
`infConv u κ (τ − h) x' ≤ u(τ, y*) + κ |x' − y*|² + h Hval`, provided `y*` is a minimiser at
`(τ, y)` and `H(I(s), z, q) ≤ Hval` whenever `(I(s), z, q)` is close to `(I(τ−), y*, p)`,
`p = 2κ (y − y*)`. -/
theorem eventually_infConv_le_penalized
    (hHc : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ H z.1 z.2.1 z.2.2))
    (hu0 : ∀ t ∈ Ico 0 T, ∀ x, 0 ≤ u t x)
    (hu : LocallyLipschitzOn (Ico 0 T ×ˢ univ) (fun z : ℝ × 𝔼 ↦ u z.1 z.2))
    (hsup : IsTimeMeasurableHJSupersolution (fun t x p ↦ H (I t) x p) T u)
    {t₂ τ κ U Λ R₁ ρ c Hval : ℝ} {y y' v : 𝔼}
    (ht₂ : t₂ < T) (hτ0 : 0 < τ) (hτ₂ : τ < t₂) (hκ : 0 < κ)
    (hU : ∀ t ∈ Icc 0 t₂, u t y' ≤ U)
    (hmin : ∀ z, u τ y' + κ * ‖y - y'‖ ^ 2 ≤ u τ z + κ * ‖y - z‖ ^ 2)
    (hp : κ * ‖y - y'‖ ≤ Λ) (hv : ‖v‖ ≤ R₁) (hρ : 0 < ρ)
    (hc : ∀ ε > 0, ∃ δ > 0, ∀ s, 0 < s → τ - δ < s → s < τ → |I s - c| < ε)
    (hmod : ∀ s, 0 < s → s < T → ∀ z q : 𝔼, ‖z - y'‖ ≤ ρ → ‖q - (2 * κ) • (y - y')‖ ≤ ρ →
      |I s - c| < ρ → H (I s) z q ≤ Hval) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), infConv u κ (τ - h) (y - h • v) ≤
      u τ y' + κ * ‖y - h • v - y'‖ ^ 2 + h * Hval := by
  have hR₁ : 0 ≤ R₁ := (norm_nonneg v).trans hv
  have hΛ : 0 ≤ Λ := (mul_nonneg hκ.le (norm_nonneg _)).trans hp
  have hIco : Icc 0 t₂ ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht₂⟩
  have hτI : τ ∈ Icc 0 t₂ := ⟨hτ0.le, hτ₂.le⟩
  have hU0 : 0 ≤ U := (hu0 τ (hIco hτI) y').trans (hU τ hτI)
  set r : ℝ := 2 * Λ + U + 2 with hr
  have hr1 : 1 ≤ r := by linarith
  obtain ⟨Λ', hΛ'⟩ := (hu.mono (fun z hz ↦ ⟨hIco hz.1, mem_univ _⟩ :
      Icc 0 t₂ ×ˢ closedBall y' r ⊆ Ico 0 T ×ˢ (univ : Set 𝔼))).exists_lipschitzOnWith_of_compact
    (isCompact_Icc.prod (isCompact_closedBall y' r))
  set ρ₂ : ℝ := ρ / (4 * (κ + 2)) with hρ₂
  have hρ₂0 : 0 < ρ₂ := by positivity
  have hρ₂ρ : 2 * (κ + 1) * ρ₂ ≤ ρ / 2 := by
    rw [hρ₂, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  have hρ₂le : ρ₂ ≤ ρ := by
    rw [hρ₂, div_le_iff₀ (by positivity)]
    linarith [mul_pos hκ hρ]
  obtain ⟨δc, hδc, hIc⟩ := hc ρ hρ
  filter_upwards [eventually_mem_nhdsWithin, eventually_mul_lt 3 hτ0,
    eventually_mul_lt 1 (sub_pos.mpr hτ₂),
    eventually_mul_lt (2 * κ * R₁) (lt_min (half_pos hρ₂0) one_pos),
    eventually_mul_lt (2 * κ * R₁) (half_pos hρ),
    eventually_mul_lt (4 * Λ') (by positivity : 0 < ρ₂ ^ 2 / 2), eventually_mul_lt 1 hδc]
    with h (hh0 : 0 < h) hh1 hh2 hh3 hh4 hh5 hh6
  rw [one_mul] at hh2 hh6
  have hh3' : 2 * κ * R₁ * h ≤ ρ₂ / 2 := hh3.le.trans (min_le_left _ _)
  have hh3'' : 2 * κ * R₁ * h ≤ 1 := hh3.le.trans (min_le_right _ _)
  set x' : 𝔼 := y - h • v with hx'
  set a : ℝ := τ - 2 * h with ha
  set b : ℝ := τ + h with hb
  have hab : ∀ t ∈ Ioo a b, t ∈ Icc 0 t₂ ∧ |t - τ| ≤ 2 * h := fun t ht ↦
    ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
      by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]⟩
  set q₀ : 𝔼 := (2 * κ) • (x' - y') with hq₀
  have hxy : x' - y' = (y - y') - h • v := by rw [hx', sub_right_comm]
  have hq₀n : ‖q₀‖ ≤ 2 * Λ + 1 := by
    have h1 : ‖x' - y'‖ ≤ ‖y - y'‖ + h * ‖v‖ := by
      rw [hxy]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh0]
    have h2 : ‖q₀‖ = 2 * κ * ‖x' - y'‖ := by
      rw [hq₀, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h3 : 2 * κ * (h * ‖v‖) ≤ 2 * κ * (h * R₁) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hh0.le) (by positivity)
    have h4 : 2 * κ * ‖x' - y'‖ ≤ 2 * κ * (‖y - y'‖ + h * ‖v‖) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  -- the test function
  set φ : 𝔼 → ℝ := fun z ↦ ⟪q₀, z - y'⟫_ℝ + -(κ + 1) * ‖z - y'‖ ^ 2 with hφdef
  have hφ : ContDiff ℝ 1 φ :=
    (contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)).add
      (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ))
  have hgrad : gradient φ = fun z ↦ q₀ + (2 * -(κ + 1)) • (z - y') :=
    funext fun z ↦ gradient_inner_add_mul_norm_sq q₀ y' (-(κ + 1)) z
  set w : ℝ → 𝔼 → ℝ := fun t z ↦ u t z - φ z with hw
  have hwz : ∀ t z, w t z = u t z - ⟪q₀, z - y'⟫_ℝ + (κ + 1) * ‖z - y'‖ ^ 2 := fun t z ↦ by
    simp only [hw, hφdef]
    ring
  have hwy' : ∀ t, w t y' = u t y' := fun t ↦ by
    rw [hwz]
    simp
  have E1 : ∀ z, ‖y - z‖ ^ 2 = ‖y - y'‖ ^ 2 - 2 * ⟪y - y', z - y'⟫_ℝ + ‖z - y'‖ ^ 2 :=
    fun z ↦ by
      have : y - z = (y - y') - (z - y') := by abel
      rw [this, norm_sub_sq_real]
  have E2 : ∀ z, ⟪q₀, z - y'⟫_ℝ =
      2 * κ * ⟪y - y', z - y'⟫_ℝ - 2 * κ * h * ⟪v, z - y'⟫_ℝ := fun z ↦ by
    rw [hq₀, real_inner_smul_left, hxy, inner_sub_left, real_inner_smul_left]
    ring
  have E3 : ∀ z, ‖x' - z‖ ^ 2 = ‖x' - y'‖ ^ 2 - 2 * ⟪x' - y', z - y'⟫_ℝ + ‖z - y'‖ ^ 2 :=
    fun z ↦ by
      have : x' - z = (x' - y') - (z - y') := by abel
      rw [this, norm_sub_sq_real]
  have E4 : ∀ z, ⟪q₀, z - y'⟫_ℝ = 2 * κ * ⟪x' - y', z - y'⟫_ℝ := fun z ↦ by
    rw [hq₀, real_inner_smul_left]
  have hyb : y' ∈ closedBall y' r := mem_closedBall_self (by linarith)
  -- minimum of `w(t, ·)` on `(a, b)`: the confinement lemma of `Remark4`
  obtain ⟨m, hmleast, hmconf, hmle, hmcont⟩ := exists_isLeast_of_confined (w := w) (x₀ := y')
    (a := a) (b := b) (r := r) (ρ := ρ₂) (Λ := Λ') (by linarith) Λ'.coe_nonneg
    (fun t ht ↦ ((continuous_slice hu (hIco (hab t ht).1)).sub hφ.continuous).continuousOn)
    (fun t ht z hz ↦ by
      rw [hwy', hwz]
      have h1 := hU t (hab t ht).1
      have h2 := hu0 t (hIco (hab t ht).1) z
      have h3 := real_inner_le_norm q₀ (z - y')
      have h4 : ‖q₀‖ * ‖z - y'‖ ≤ (2 * Λ + 1) * ‖z - y'‖ :=
        mul_le_mul_of_nonneg_right hq₀n (norm_nonneg _)
      have h5 : (2 * Λ + 1) * ‖z - y'‖ + (U + 1) * ‖z - y'‖ < ‖z - y'‖ ^ 2 := by
        have : 2 * Λ + 1 + (U + 1) < ‖z - y'‖ := by linarith
        have := mul_lt_mul_of_pos_right this (lt_of_lt_of_le (by linarith) this.le)
        linarith [sq ‖z - y'‖]
      have h6 : U < (U + 1) * ‖z - y'‖ := by
        have := mul_lt_mul_of_pos_left (by linarith : 1 < ‖z - y'‖) (by linarith : 0 < U + 1)
        linarith
      linarith [mul_nonneg hκ.le (sq_nonneg ‖z - y'‖)])
    (fun t ht z hz hle ↦ by
      rw [hwy', hwz, E2 z] at hle
      obtain ⟨htI, htτ⟩ := hab t ht
      have hzb : z ∈ closedBall y' r := by rwa [mem_closedBall, dist_eq_norm]
      have L1 := hΛ'.dist_le_mul (t, z) ⟨htI, hzb⟩ (τ, z) ⟨hτI, hzb⟩
      have L2 := hΛ'.dist_le_mul (t, y') ⟨htI, hyb⟩ (τ, y') ⟨hτI, hyb⟩
      rw [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq] at L1 L2
      have M := hmin z
      rw [E1 z] at M
      have CS : -⟪v, z - y'⟫_ℝ ≤ R₁ * ‖z - y'‖ := by
        have h1 := neg_le_of_abs_le (abs_real_inner_le_norm v (z - y'))
        have h2 := mul_le_mul_of_nonneg_right hv (norm_nonneg (z - y'))
        linarith
      have CS' := mul_le_mul_of_nonneg_left CS (by positivity : 0 ≤ 2 * κ * h)
      have L3 : (Λ' : ℝ) * |t - τ| ≤ Λ' * (2 * h) := mul_le_mul_of_nonneg_left htτ Λ'.coe_nonneg
      have A1 := le_abs_self (u τ z - u t z)
      have A2 := le_abs_self (u t y' - u τ y')
      rw [abs_sub_comm] at A1
      have key : ‖z - y'‖ ^ 2 ≤ 4 * Λ' * h + 2 * κ * R₁ * h * ‖z - y'‖ := by linarith
      by_contra hcon
      have hlt : ρ₂ < ‖z - y'‖ := not_le.mp hcon
      have k1 : 2 * κ * R₁ * h * ‖z - y'‖ ≤ ρ₂ / 2 * ‖z - y'‖ :=
        mul_le_mul_of_nonneg_right hh3' (norm_nonneg _)
      have k2 : ρ₂ * ‖z - y'‖ < ‖z - y'‖ * ‖z - y'‖ := mul_lt_mul_of_pos_right hlt (by linarith)
      have k3 : ρ₂ * ρ₂ < ‖z - y'‖ * ‖z - y'‖ := by
        have := mul_lt_mul_of_pos_left hlt hρ₂0
        linarith
      linarith [sq ‖z - y'‖])
    (fun t ht s hs z hz ↦ by
      have h1 := hΛ'.dist_le_mul (t, z) ⟨(hab t ht).1, by rwa [mem_closedBall, dist_eq_norm]⟩
        (s, z) ⟨(hab s hs).1, by rwa [mem_closedBall, dist_eq_norm]⟩
      rw [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq] at h1
      simp only [hw]
      rw [sub_sub_sub_cancel_right]
      exact h1)
  -- Definition 13 on `(a, b)`
  have hgF : ∀ i : ℝ, Continuous fun z : 𝔼 ↦ H i z (gradient φ z) := fun i ↦ by
    rw [hgrad]
    exact hHc.comp (continuous_const.prodMk (continuous_id.prodMk (by fun_prop)))
  set S : ℝ → ℝ := fun t ↦
    sSup ((fun z ↦ H (I t) z (gradient φ z)) '' {z | u t z - φ z = m t}) with hS
  have hSne : ∀ t ∈ Ioo a b,
      ((fun z ↦ H (I t) z (gradient φ z)) '' {z | u t z - φ z = m t}).Nonempty := fun t ht ↦ by
    obtain ⟨z, hz⟩ := (hmleast t ht).1
    exact ⟨_, z, hz, rfl⟩
  have hSbdd : ∀ t ∈ Ioo a b,
      BddAbove ((fun z ↦ H (I t) z (gradient φ z)) '' {z | u t z - φ z = m t}) := fun t ht ↦
    ((isCompact_closedBall y' ρ₂).bddAbove_image (hgF (I t)).continuousOn).mono
      (image_mono fun z hz ↦ by
        rw [mem_closedBall, dist_eq_norm]
        exact hmconf t ht z hz)
  obtain ⟨-, hSli, hdist⟩ := hsup a b (by linarith) (by linarith) (by linarith)
    φ (‖y'‖ + ρ₂) m S hφ (fun t ht ↦ hmleast t ht)
    (fun t ht z hz ↦ by
      have h1 := hmconf t ht z hz
      have h2 := norm_le_insert' z y'
      linarith)
    (fun t ht ↦ isLUB_csSup (hSne t ht) (hSbdd t ht))
  have h1m : τ - h ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have h0m : τ ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hint := neg_integral_le_sub_of_forall_integral_le hmcont hSli hdist h1m h0m
    (by linarith)
  have hmτ : m τ ≤ u τ y' := by
    have := hmle τ h0m
    rwa [hwy'] at this
  have hm1 : infConv u κ (τ - h) x' - κ * ‖x' - y'‖ ^ 2 ≤ m (τ - h) := by
    obtain ⟨z, hz⟩ := (hmleast _ h1m).1
    have hz' : w (τ - h) z = m (τ - h) := hz
    rw [← hz', hwz, E4 z]
    have h2 := infConv_le_add hu0 hu hκ (hIco (hab _ h1m).1) x' z
    rw [E3 z] at h2
    linarith [sq_nonneg ‖z - y'‖]
  have hsubI : Icc (τ - h) τ ⊆ Ioo a b := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hSle : ∀ s ∈ Ioo (τ - h) τ, S s ≤ Hval := fun s hs ↦ by
    have hsm : s ∈ Ioo a b := hsubI (Ioo_subset_Icc_self hs)
    refine csSup_le (hSne s hsm) ?_
    rintro _ ⟨z, hz, rfl⟩
    have h1 : ‖z - y'‖ ≤ ρ₂ := hmconf s hsm z hz
    have hs0 : 0 < s := by linarith [hs.1]
    refine hmod s hs0 (by linarith [hs.2]) z (gradient φ z) (h1.trans hρ₂le) ?_
      (hIc s hs0 (by linarith [hs.1]) hs.2)
    rw [hgrad]
    have heq : q₀ + (2 * -(κ + 1)) • (z - y') - (2 * κ) • (y - y') =
        (2 * κ) • (-(h • v)) + (2 * -(κ + 1)) • (z - y') := by
      simp only [hq₀, hx', smul_sub, smul_neg]
      abel
    rw [heq]
    have k1 : ‖(2 * κ) • (-(h • v))‖ = 2 * κ * (h * ‖v‖) := by
      rw [norm_smul, norm_neg, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * κ), abs_of_pos hh0]
    have k2 : ‖(2 * -(κ + 1)) • (z - y')‖ = 2 * (κ + 1) * ‖z - y'‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith : 2 * -(κ + 1) < 0)]
      ring
    have k3 := norm_add_le ((2 * κ) • (-(h • v))) ((2 * -(κ + 1)) • (z - y'))
    have k4 : 2 * κ * (h * ‖v‖) ≤ 2 * κ * (h * R₁) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hh0.le) (by positivity)
    have k5 : 2 * (κ + 1) * ‖z - y'‖ ≤ 2 * (κ + 1) * ρ₂ :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have hle : τ - h ≤ τ := by linarith
  have hSint : IntervalIntegrable S volume (τ - h) τ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr
      (hSli.integrableOn_compact_subset hsubI isCompact_Icc)
  have hSup := intervalIntegral.integral_mono_on_of_le_Ioo hle hSint
    (intervalIntegrable_const (c := Hval)) hSle
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at hSup
  linarith

/-- **The one-step lemma for the inf-convolution of a supersolution.** -/
theorem exists_step_infConv {H : ℝ → 𝔼 → 𝔼 → ℝ} {T : ℝ} {I : ℝ → ℝ} {u : ℝ → 𝔼 → ℝ}
    (hH : ContDiff ℝ 2 (fun z : ℝ × 𝔼 × 𝔼 ↦ H z.1 z.2.1 z.2.2)) (hH1 : SatisfiesH1 H)
    (hL3 : SatisfiesL3 (lagrangian H)) (hI : BoundedVariationOn I (Set.Ioo 0 T))
    (hu0 : ∀ t ∈ Set.Ico 0 T, ∀ x, 0 ≤ u t x)
    (hu : LocallyLipschitzOn (Set.Ico 0 T ×ˢ Set.univ) (fun z : ℝ × 𝔼 ↦ u z.1 z.2))
    (hsup : IsTimeMeasurableHJSupersolution (fun t x p ↦ H (I t) x p) T u)
    {t₁ : ℝ} (ht₁ : t₁ < T) (K : ℝ) :
    ∃ R₁ : ℝ≥0, ∀ η > 0, ∃ κ₀ > 0, ∀ κ ≥ κ₀, ∀ τ ∈ Set.Ioc 0 t₁, ∀ y : 𝔼, ‖y‖ ≤ K →
      ∃ v : 𝔼, ‖v‖ ≤ R₁ ∧ ∃ h : ℝ, 0 < h ∧ h ≤ τ ∧
        infConv u κ (τ - h) (y - h • v) +
            ∫ s in (τ - h)..τ, lagrangian H (I s) (y - (τ - s) • v) v ≤
          infConv u κ τ y + η * h := by
  have hHc : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ H z.1 z.2.1 z.2.2) := hH.continuous
  have hLc := continuous_lagrangian hH hH1
  obtain ⟨J, -, hIJ⟩ := exists_mem_Ioo_of_boundedVariationOn hI
  set t₂ : ℝ := (t₁ + T) / 2 with ht₂
  have ht₁₂ : t₁ < t₂ := by linarith
  have ht₂T : t₂ < T := by linarith
  have hIco : Icc 0 t₂ ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht₂T⟩
  have hsub : Icc 0 t₂ ×ˢ closedBall (0 : 𝔼) (K + 1) ⊆ Ico 0 T ×ˢ (univ : Set 𝔼) :=
    fun z hz ↦ ⟨hIco hz.1, mem_univ _⟩
  have hcpt := isCompact_Icc (a := (0 : ℝ)) (b := t₂) |>.prod
    (isCompact_closedBall (0 : 𝔼) (K + 1))
  obtain ⟨U, hU⟩ := hcpt.exists_bound_of_continuousOn (hu.continuousOn.mono hsub)
  obtain ⟨Λ, hΛ⟩ := (hu.mono hsub).exists_lipschitzOnWith_of_compact hcpt
  obtain ⟨R₁, hR₁⟩ := exists_norm_gradient_le hH hH1 hL3 (J + 1) K (2 * Λ)
  refine ⟨R₁, fun η hη ↦ ?_⟩
  set Q : Set (ℝ × 𝔼 × 𝔼) := Icc (-(J + 1)) (J + 1) ×ˢ
    (closedBall (0 : 𝔼) (K + 2) ×ˢ closedBall (0 : 𝔼) (2 * Λ + 1)) with hQ
  have hQc : IsCompact Q :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  obtain ⟨ρH, hρH, hHu⟩ := Metric.uniformContinuousOn_iff.mp
    (hQc.uniformContinuousOn_of_continuous hHc.continuousOn) (η / 4) (by positivity)
  set ρ : ℝ := min ρH 1 / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 / 2 := by
    have := min_le_right ρH 1
    linarith
  have hρρH : 2 * ρ ≤ ρH := by
    have := min_le_left ρH 1
    linarith
  have hΛ0 : (0 : ℝ) ≤ Λ := Λ.coe_nonneg
  refine ⟨|U| + 2 * Λ / ρ + 1, by positivity, fun κ hκ τ hτ y hy ↦ ?_⟩
  have hκ0 : 0 < κ := lt_of_lt_of_le (by positivity) hκ
  have hτI : τ ∈ Icc 0 t₂ := ⟨hτ.1.le, hτ.2.trans ht₁₂.le⟩
  obtain ⟨y', hy'⟩ := exists_eq_infConv hu0 hu hκ0 (hIco hτI) y
  have hm1 := mul_sq_le_of_eq_infConv hu0 hu (hIco hτI) hy' hκ0
  have hyK : y ∈ closedBall (0 : 𝔼) (K + 1) := by
    rw [mem_closedBall, dist_zero_right]
    linarith
  have hUy : u τ y ≤ |U| :=
    (le_abs_self _).trans ((hU (τ, y) ⟨hτI, hyK⟩).trans (le_abs_self _))
  have hyy1 : ‖y - y'‖ ≤ 1 := by
    by_contra hcon
    have h1 : 1 < ‖y - y'‖ ^ 2 := by
      have h0 : 1 < ‖y - y'‖ := not_le.mp hcon
      have := mul_lt_mul h0 h0.le one_pos (by linarith)
      linarith [sq ‖y - y'‖]
    have h2 : κ < κ * ‖y - y'‖ ^ 2 := by
      have := mul_lt_mul_of_pos_left h1 hκ0
      linarith
    have h3 : |U| < κ := by
      have : 0 ≤ 2 * Λ / ρ := by positivity
      linarith
    linarith
  have hy'K : ‖y'‖ ≤ K + 1 := by
    have := norm_le_insert' y' y
    rw [norm_sub_rev] at this
    linarith
  have hy'b : y' ∈ closedBall (0 : 𝔼) (K + 1) := by
    rw [mem_closedBall, dist_zero_right]
    exact hy'K
  have hlip := hΛ.dist_le_mul (τ, y) ⟨hτI, hyK⟩ (τ, y') ⟨hτI, hy'b⟩
  rw [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm] at hlip
  have hmin : ∀ z, u τ y' + κ * ‖y - y'‖ ^ 2 ≤ u τ z + κ * ‖y - z‖ ^ 2 := fun z ↦ by
    rw [hy']
    exact infConv_le_add hu0 hu hκ0 (hIco hτI) y z
  have hle := infConv_le hu0 hu hκ0 (hIco hτI) y
  have hsq : κ * ‖y - y'‖ * ‖y - y'‖ ≤ Λ * ‖y - y'‖ := by
    have := le_abs_self (u τ y - u τ y')
    linarith
  have hp : κ * ‖y - y'‖ ≤ Λ := by
    rcases (norm_nonneg (y - y')).eq_or_lt with he | he
    · rw [← he, mul_zero]
      exact hΛ0
    · exact le_of_mul_le_mul_right hsq he
  have hyy' : ‖y - y'‖ < ρ := by
    have h1 : (Λ : ℝ) < κ * ρ := by
      have h2 : (|U| + 2 * Λ / ρ + 1) * ρ ≤ κ * ρ := mul_le_mul_of_nonneg_right hκ hρ0.le
      have h3 : (|U| + 2 * Λ / ρ + 1) * ρ = |U| * ρ + 2 * Λ + ρ := by
        field_simp
      have h4 : 0 ≤ |U| * ρ := by positivity
      linarith
    by_contra hcon
    have := mul_le_mul_of_nonneg_left (not_lt.mp hcon) hκ0.le
    linarith
  -- the left limit of `I` at `τ`, the momentum and the velocity
  obtain ⟨c, hcJ, hc⟩ :=
    exists_left_limit_of_boundedVariationOn hI hIJ ⟨hτ.1, hτ.2.trans ht₁.le⟩
  set p : 𝔼 := (2 * κ) • (y - y') with hpdef
  have hpn : ‖p‖ ≤ 2 * Λ := by
    rw [hpdef, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  set v : 𝔼 := gradient (H c y) p with hvdef
  have hv : ‖v‖ ≤ R₁ := hR₁ c (abs_le.mp hcJ) y hy p hpn
  refine ⟨v, hv, ?_⟩
  have hFY : ⟪p, v⟫_ℝ = H c y p + lagrangian H c y v :=
    (inner_eq_add_lagrangian_iff hH hH1 c y p v).mpr rfl
  have hmod : ∀ s, 0 < s → s < T → ∀ z q : 𝔼, ‖z - y'‖ ≤ ρ → ‖q - p‖ ≤ ρ →
      |I s - c| < ρ → H (I s) z q ≤ H c y p + η / 4 := by
    intro s hs0 hsT z q hz hq hIs
    have hIsJ := hIJ s ⟨hs0, hsT⟩
    have hzn : ‖z‖ ≤ K + 2 := by
      have := norm_le_insert' z y'
      linarith
    have hqn : ‖q‖ ≤ 2 * Λ + 1 := by
      have := norm_le_insert' q p
      linarith
    have hA : (I s, z, q) ∈ Q := ⟨⟨by linarith [hIsJ.1], by linarith [hIsJ.2]⟩,
      by rwa [mem_closedBall, dist_zero_right], by rwa [mem_closedBall, dist_zero_right]⟩
    have hB : (c, y, p) ∈ Q := ⟨abs_le.mp hcJ,
      by rw [mem_closedBall, dist_zero_right]; linarith,
      by rw [mem_closedBall, dist_zero_right]; linarith⟩
    have hzy : ‖z - y‖ < 2 * ρ := by
      have := norm_sub_le_norm_sub_add_norm_sub z y' y
      rw [norm_sub_rev y' y] at this
      linarith
    have hd : dist (I s, z, q) (c, y, p) < ρH := by
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, dist_eq_norm, dist_eq_norm]
      exact max_lt (by linarith) (max_lt (by linarith) (by linarith))
    have h1 := hHu _ hA _ hB hd
    simp only [Real.dist_eq] at h1
    linarith [(abs_lt.mp h1).2]
  have hτ0 : 0 < τ := hτ.1
  have hτt₂ : τ < t₂ := hτ.2.trans_lt ht₁₂
  have hUy' : ∀ t ∈ Icc 0 t₂, u t y' ≤ |U| := fun t ht ↦
    (le_abs_self _).trans ((hU (t, y') ⟨ht, hy'b⟩).trans (le_abs_self _))
  have E1 := eventually_infConv_le_penalized hHc hu0 hu hsup ht₂T hτ0 hτt₂ hκ0 hUy' hmin hp hv
    hρ0 hc hmod
  have E2 := eventually_integral_lagrangian_le hLc hI ⟨hτ0, hτ.2.trans_lt ht₁⟩
    (by positivity : 0 < η / 4) hc y v
  have E3 := eventually_mul_lt (κ * (R₁ : ℝ) ^ 2) (by positivity : 0 < η / 2)
  have E4 := eventually_mul_lt 1 hτ0
  obtain ⟨h, h0, h1, h2, h3, h4⟩ :=
    (eventually_mem_nhdsWithin.and (E1.and (E2.and (E3.and E4)))).exists
  have h0' : 0 < h := h0
  refine ⟨h, h0', by linarith, ?_⟩
  have N : ‖y - h • v - y'‖ ^ 2 = ‖y - y'‖ ^ 2 - 2 * h * ⟪y - y', v⟫_ℝ + h ^ 2 * ‖v‖ ^ 2 := by
    rw [sub_right_comm, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos h0']
    ring
  have hpv : ⟪p, v⟫_ℝ = 2 * κ * ⟪y - y', v⟫_ℝ := real_inner_smul_left _ _ _
  have hvv : κ * h * ‖v‖ ^ 2 ≤ η / 2 := by
    have k1 : ‖v‖ ^ 2 ≤ (R₁ : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
    have k2 := mul_le_mul_of_nonneg_left k1 (by positivity : 0 ≤ κ * h)
    linarith
  have hvv' := mul_le_mul_of_nonneg_left hvv h0'.le
  have hk : h * (H c y p + lagrangian H c y v) = h * (2 * κ * ⟪y - y', v⟫_ℝ) := by
    rw [← hFY, hpv]
  rw [N] at h1
  linarith

end CalvezLam.Internal
