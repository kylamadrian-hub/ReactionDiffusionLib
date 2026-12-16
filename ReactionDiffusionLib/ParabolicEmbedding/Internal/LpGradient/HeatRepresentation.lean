/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicEmbedding.Internal.LpGradient.HeatOperator
public import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity

/-!
# Representation of compactly supported functions by heat potentials (internal)

Let `w : ℝⁿ × ℝ → ℂ` be of class `C²` with compact support and `f = heatOp w = w_t − Δw`. Then
`w(x, t) = ∫₀^∞ ∫ K_τ(y) f(x − y, t − τ) dy dτ` (`exists_heat_representation`), with `K_τ` the
heat kernel. The proof differentiates `A(τ) = ∫ K_τ(y) w(x − y, t − τ) dy` in `τ > 0`
(`hasDerivAt_heatAvg`; `∂_τ K_τ = ΔK_τ` and `ΔK_τ ⋆ w = K_τ ⋆ Δw`), uses `A(τ) → w(x, t)` as
`τ → 0⁺` (parabolic scaling and dominated convergence) and `A(τ) = 0` for large `τ`.

Consequences (`enorm_le_lintegral_heatKernel`, `enorm_dirD_le_lintegral_fderiv_heatKernel`):
`|w(x, t)| ≤ ∫₀^∞ ∫ K_τ(y) |f(x − y, t − τ)|` and, for `w ∈ C³`,
`|D_i w(x, t)| ≤ ∫₀^∞ ∫ |D_i K_τ(y)| |f(x − y, t − τ)|` (the representation applied to `D_i w`,
`heatOp (D_i w) = D_i f`, and an integration by parts in `y`).

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, §2.3.1.
* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasi-linear Equations
  of Parabolic Type*, AMS, 1968, Ch. IV, §1.
-/

@[expose] public section
noncomputable section

namespace ReactionDiffusionLib.ParabolicEmbedding.LpGradient

open MeasureTheory Set Filter TauCeti InnerProductSpace Laplacian Module
open scoped Convolution Topology ContDiff ENNReal

variable {n : ℕ}

local notation "𝕏" => EuclideanSpace ℝ (Fin n) × ℝ
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-! ### Supports and bounds -/

/-- A compactly supported function on `ℝⁿ × ℝ` vanishes for large `|s|`. -/
theorem exists_eq_zero_of_lt_abs {g : 𝕏 → ℂ} (hc : HasCompactSupport g) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z : 𝕏, R < ‖z‖ → z ∉ tsupport g := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R 0, le_max_right _ _, fun z hz hzs => ?_⟩
  have := hR hzs
  rw [Metric.mem_closedBall, dist_zero_right] at this
  linarith [le_max_left R 0]

theorem dirD_eq_zero_of_notMem {g : 𝕏 → ℂ} {z : 𝕏} (hz : z ∉ tsupport g) (a : 𝕏) :
    dirD a g z = 0 := by
  have : fderiv ℝ g z = 0 := by
    by_contra h
    exact hz (support_fderiv_subset ℝ h)
  simp [dirD, this]

theorem tsupport_dirD_subset (g : 𝕏 → ℂ) (a : 𝕏) : tsupport (dirD a g) ⊆ tsupport g :=
  closure_minimal (fun z hz => by
    by_contra h
    exact hz (dirD_eq_zero_of_notMem h a)) (isClosed_tsupport g)

theorem heatOp_eq_zero_of_notMem {g : 𝕏 → ℂ} {z : 𝕏} (hz : z ∉ tsupport g) : heatOp g z = 0 := by
  have h2 : ∀ a b, dirD a (dirD b g) z = 0 := fun a b =>
    dirD_eq_zero_of_notMem (fun h => hz (tsupport_dirD_subset g b h)) a
  simp [heatOp, lapX, h2, dirD_eq_zero_of_notMem hz]

theorem hasCompactSupport_dirD {g : 𝕏 → ℂ} (hc : HasCompactSupport g) (a : 𝕏) :
    HasCompactSupport (dirD a g) :=
  hc.mono' ((subset_tsupport _).trans (tsupport_dirD_subset g a))

theorem hasCompactSupport_heatOp {g : 𝕏 → ℂ} (hc : HasCompactSupport g) :
    HasCompactSupport (heatOp g) :=
  hc.mono' fun z hz => by
    by_contra h
    exact hz (heatOp_eq_zero_of_notMem h)

theorem lapX_eq_zero_of_notMem {g : 𝕏 → ℂ} {z : 𝕏} (hz : z ∉ tsupport g) : lapX g z = 0 :=
  Finset.sum_eq_zero fun _ _ =>
    dirD_eq_zero_of_notMem (fun h => hz (tsupport_dirD_subset g _ h)) _

theorem hasCompactSupport_lapX {g : 𝕏 → ℂ} (hc : HasCompactSupport g) :
    HasCompactSupport (lapX g) :=
  hc.mono' fun z hz => by
    by_contra h
    exact hz (lapX_eq_zero_of_notMem h)

theorem continuous_lapX {g : 𝕏 → ℂ} (hg : ContDiff ℝ 2 g) : Continuous (lapX g) :=
  continuous_finsetSum _ fun _ _ =>
    (contDiff_dirD (m := 0) (contDiff_dirD (m := 1) hg _) _).continuous

theorem continuous_heatOp {g : 𝕏 → ℂ} (hg : ContDiff ℝ 2 g) : Continuous (heatOp g) :=
  (contDiff_dirD (m := 1) hg eT).continuous.sub (continuous_lapX hg)

/-- Time slices of a compactly supported function have compact support. -/
theorem hasCompactSupport_slice {g : 𝕏 → ℂ} (hc : HasCompactSupport g) (s : ℝ) :
    HasCompactSupport fun y : 𝔼 => g (y, s) := by
  obtain ⟨R, -, hR⟩ := exists_eq_zero_of_lt_abs hc
  refine HasCompactSupport.intro (isCompact_closedBall (0 : 𝔼) R) fun y hy => ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
  exact image_eq_zero_of_notMem_tsupport (hR _ (hy.trans_le (norm_fst_le (y, s))))

/-- `y ↦ k(y) • g(x − y)` is integrable for integrable `k` and bounded continuous `g`. -/
theorem integrable_smul_comp_sub {k : 𝔼 → ℝ} (hk : Integrable k) {g : 𝔼 → ℂ}
    (hg : Continuous g) {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M) (x : 𝔼) :
    Integrable fun y => k y • g (x - y) :=
  (hk.norm.mul_const M).mono' (hk.aestronglyMeasurable.smul
    (hg.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (ae_of_all _ fun y => by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _))

/-! ### Domination of the heat kernel near a fixed time -/

/-- For `s` within a factor two of `τ₀`, `K_s` and `ΔK_s` are dominated by a multiple of
`K_{4τ₀}`. -/
theorem exists_heatKernel_laplacian_dom {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    ∃ B, 0 ≤ B ∧ ∀ s, τ₀ / 2 < s → s < 2 * τ₀ → ∀ y : 𝔼,
      heatKernel s y ≤ B * heatKernel (4 * τ₀) y ∧
        |Δ (heatKernel s : 𝔼 → ℝ) y| ≤ B * heatKernel (4 * τ₀) y := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_rpow_mul_heatKernel_le (E := 𝔼) (α := 2) (by norm_num)
  set d : ℝ := (finrank ℝ 𝔼 : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have h2 : ∀ y : 𝔼, heatKernel (2 * τ₀) y ≤ 2 ^ (d / 2) * heatKernel (4 * τ₀) y := fun y => by
    have := heatKernel_le_mul_heatKernel (E := 𝔼) (by positivity : 0 < 2 * τ₀)
      (by linarith : 2 * τ₀ ≤ 4 * τ₀) y
    rwa [show 4 * τ₀ / (2 * τ₀) = 2 by field_simp; norm_num] at this
  have hs4 : ∀ s, τ₀ / 2 < s → s < 2 * τ₀ → ∀ y : 𝔼,
      heatKernel s y ≤ 4 ^ (d / 2) * heatKernel (2 * τ₀) y := fun s hs hs' y => by
    have hs0 : 0 < s := by linarith
    refine (heatKernel_le_mul_heatKernel hs0 hs'.le y).trans ?_
    gcongr
    · exact (heatKernel_pos (by positivity) y).le
    · rw [div_le_iff₀ hs0]; linarith
  have hy2 : ∀ y : 𝔼, ‖y‖ ^ 2 * heatKernel (2 * τ₀) y ≤
      C * (2 * τ₀) * heatKernel (4 * τ₀) y := fun y => by
    have := hC (2 * τ₀) (by positivity) y
    rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, Real.rpow_two,
      show 2 * (2 * τ₀) = 4 * τ₀ by ring] at this
    exact this
  set B : ℝ := 4 ^ (d / 2) * (2 ^ (d / 2) + C * 2 / τ₀ + d / τ₀ * 2 ^ (d / 2))
  have hB : 0 ≤ B := by positivity
  refine ⟨B, hB, fun s hs hs' y => ⟨?_, ?_⟩⟩
  · have hK4 := (heatKernel_pos (E := 𝔼) (by positivity : 0 < 4 * τ₀) y).le
    calc heatKernel s y ≤ 4 ^ (d / 2) * heatKernel (2 * τ₀) y := hs4 s hs hs' y
      _ ≤ 4 ^ (d / 2) * (2 ^ (d / 2) * heatKernel (4 * τ₀) y) := by gcongr; exact h2 y
      _ ≤ B * heatKernel (4 * τ₀) y := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ hK4
          have : 0 ≤ C * 2 / τ₀ + d / τ₀ * 2 ^ (d / 2) := by positivity
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have hs0 : 0 < s := by linarith
    have hKs := (heatKernel_pos (E := 𝔼) hs0 y).le
    have hK2 := (heatKernel_pos (E := 𝔼) (by positivity : 0 < 2 * τ₀) y).le
    have hK4 := (heatKernel_pos (E := 𝔼) (by positivity : 0 < 4 * τ₀) y).le
    rw [laplacian_heatKernel, abs_mul, abs_of_nonneg hKs]
    have hco : |‖y‖ ^ 2 / (4 * s ^ 2) - finrank ℝ 𝔼 / (2 * s)| ≤ ‖y‖ ^ 2 / τ₀ ^ 2 + d / τ₀ := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      gcongr
      · nlinarith
      · linarith
    calc |‖y‖ ^ 2 / (4 * s ^ 2) - finrank ℝ 𝔼 / (2 * s)| * heatKernel s y
        ≤ (‖y‖ ^ 2 / τ₀ ^ 2 + d / τ₀) * (4 ^ (d / 2) * heatKernel (2 * τ₀) y) :=
          mul_le_mul hco (hs4 s hs hs' y) hKs (by positivity)
      _ = 4 ^ (d / 2) * ((‖y‖ ^ 2 * heatKernel (2 * τ₀) y) / τ₀ ^ 2 +
            d / τ₀ * heatKernel (2 * τ₀) y) := by ring
      _ ≤ 4 ^ (d / 2) * ((C * (2 * τ₀) * heatKernel (4 * τ₀) y) / τ₀ ^ 2 +
            d / τ₀ * (2 ^ (d / 2) * heatKernel (4 * τ₀) y)) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (div_le_div_of_nonneg_right (hy2 y) (by positivity))
            (mul_le_mul_of_nonneg_left (h2 y) (by positivity))) (by positivity)
      _ = 4 ^ (d / 2) * (C * 2 / τ₀ + d / τ₀ * 2 ^ (d / 2)) * heatKernel (4 * τ₀) y := by
          field_simp
      _ ≤ B * heatKernel (4 * τ₀) y := by
          refine mul_le_mul_of_nonneg_right ?_ hK4
          simp only [B]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have : (0 : ℝ) ≤ 2 ^ (d / 2) := by positivity
          linarith

/-! ### The time derivative of the heat average -/

/-- The heat average `A(τ) = ∫ K_τ(y) w(x − y, t − τ) dy`. -/
def heatAvg (w : 𝕏 → ℂ) (x : 𝔼) (t τ : ℝ) : ℂ := ∫ y, heatKernel τ y • w (x - y, t - τ)

theorem continuous_laplacian_heatKernel (τ : ℝ) :
    Continuous (Δ (heatKernel τ : 𝔼 → ℝ)) :=
  (contDiff_heatKernel τ).continuous_laplacian

/-- The time derivative of `τ ↦ w(x − y, t − τ)`. -/
theorem hasDerivAt_comp_time {w : 𝕏 → ℂ} (hw : Differentiable ℝ w) (x y : 𝔼) (t τ : ℝ) :
    HasDerivAt (fun τ => w (x - y, t - τ)) (-dirD eT w (x - y, t - τ)) τ := by
  have hp : HasDerivAt (fun τ : ℝ => ((x - y, t - τ) : 𝕏)) ((0 : 𝔼), (-1 : ℝ)) τ :=
    (hasDerivAt_const τ (x - y)).prodMk ((hasDerivAt_id τ).const_sub t |>.congr_deriv (by simp))
  have h : HasDerivAt (fun τ => w (x - y, t - τ))
      (fderiv ℝ w (x - y, t - τ) ((0 : 𝔼), (-1 : ℝ))) τ :=
    (hw (x - y, t - τ)).hasFDerivAt.comp_hasDerivAt τ hp
  convert h using 1
  rw [show ((0 : 𝔼), (-1 : ℝ)) = -eT by simp [eT], map_neg]
  rfl

/-- `ΔK_τ ⋆ g = K_τ ⋆ Δg` for `g ∈ C²` with compact support, written with integrals. -/
theorem integral_laplacian_heatKernel_smul {g : 𝔼 → ℂ} (hg : ContDiff ℝ 2 g)
    (hc : HasCompactSupport g) {τ : ℝ} (hτ : 0 < τ) (x : 𝔼) :
    ∫ y, Δ (heatKernel τ : 𝔼 → ℝ) y • g (x - y) = ∫ y, heatKernel τ y • Δ g (x - y) := by
  obtain ⟨M, hM⟩ := hg.continuous.bounded_above_of_compact_support hc
  have h1 := laplacian_heatKernel_convolution hτ hg.continuous.aestronglyMeasurable
    (ae_of_all _ hM) x
  rw [hc.laplacian_convolution_right _ (integrable_heatKernel hτ).locallyIntegrable hg] at h1
  simpa only [convolution_def, ContinuousLinearMap.lsmul_apply] using h1.symm

/-- **The time derivative of the heat average.** For `w ∈ C²` with compact support and `τ > 0`,
`A'(τ) = −∫ K_τ(y) (heatOp w)(x − y, t − τ) dy`. -/
theorem hasDerivAt_heatAvg {w : 𝕏 → ℂ} (hw : ContDiff ℝ 2 w) (hc : HasCompactSupport w)
    (x : 𝔼) (t : ℝ) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    HasDerivAt (heatAvg w x t) (-∫ y, heatKernel τ₀ y • heatOp w (x - y, t - τ₀)) τ₀ := by
  have hw1 : Differentiable ℝ w := hw.differentiable (by norm_num)
  obtain ⟨M₀, hM₀⟩ := hw.continuous.bounded_above_of_compact_support hc
  have hTc : Continuous (dirD eT w) := (contDiff_dirD (m := 1) hw eT).continuous
  obtain ⟨M₁, hM₁⟩ := hTc.bounded_above_of_compact_support (hasCompactSupport_dirD hc eT)
  obtain ⟨B, hB0, hB⟩ := exists_heatKernel_laplacian_dom (n := n) hτ₀
  set F' : ℝ → 𝔼 → ℂ := fun τ y => heatKernel τ y • (-dirD eT w (x - y, t - τ)) +
    Δ (heatKernel τ : 𝔼 → ℝ) y • w (x - y, t - τ)
  have hball : ∀ s ∈ Metric.ball τ₀ (τ₀ / 2), τ₀ / 2 < s ∧ s < 2 * τ₀ := fun s hs => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    constructor <;> linarith [hs.1, hs.2]
  have hcont : ∀ τ, Continuous fun y : 𝔼 => w (x - y, t - τ) := fun τ =>
    hw.continuous.comp ((continuous_const.sub continuous_id).prodMk continuous_const)
  have hcontT : Continuous fun y : 𝔼 => dirD eT w (x - y, t - τ₀) :=
    hTc.comp ((continuous_const.sub continuous_id).prodMk continuous_const)
  have hKc : ∀ τ, Continuous (heatKernel τ : 𝔼 → ℝ) := fun τ =>
    (contDiff_heatKernel τ (k := 0)).continuous
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun τ y => heatKernel τ y • w (x - y, t - τ)) (F' := F')
    (bound := fun y => B * heatKernel (4 * τ₀) y * (M₁ + M₀))
    (Metric.ball_mem_nhds τ₀ (half_pos hτ₀))
    (Eventually.of_forall fun τ => ((hKc τ).smul (hcont τ)).aestronglyMeasurable)
    (integrable_smul_comp_sub (g := fun z : 𝔼 => w (z, t - τ₀)) (integrable_heatKernel hτ₀)
      (hw.continuous.comp (continuous_id.prodMk continuous_const)) (fun z => hM₀ _) x)
    (((hKc τ₀).smul hcontT.neg).add
      ((continuous_laplacian_heatKernel τ₀).smul (hcont τ₀))).aestronglyMeasurable
    (ae_of_all _ fun y s hs => by
      obtain ⟨h1, h2⟩ := hB s (hball s hs).1 (hball s hs).2 y
      have hK0 := (heatKernel_pos (E := 𝔼) (t := s) (by linarith [(hball s hs).1]) y).le
      simp only [F']
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg hK0, Real.norm_eq_abs]
      have hBK : 0 ≤ B * heatKernel (4 * τ₀) y :=
        mul_nonneg hB0 (heatKernel_pos (E := 𝔼) (by positivity) y).le
      calc heatKernel s y * ‖dirD eT w (x - y, t - s)‖ +
            |Δ (heatKernel s : 𝔼 → ℝ) y| * ‖w (x - y, t - s)‖
          ≤ B * heatKernel (4 * τ₀) y * M₁ + B * heatKernel (4 * τ₀) y * M₀ :=
            add_le_add (mul_le_mul h1 (hM₁ _) (norm_nonneg _) hBK)
              (mul_le_mul h2 (hM₀ _) (norm_nonneg _) hBK)
          _ = B * heatKernel (4 * τ₀) y * (M₁ + M₀) := by ring)
    (((integrable_heatKernel (by positivity)).const_mul B).mul_const _)
    (ae_of_all _ fun y s hs => by
      have hs0 : 0 < s := by linarith [(hball s hs).1]
      exact (hasDerivAt_heatKernel hs0 y).smul (hasDerivAt_comp_time hw1 x y t s)
        |>.congr_deriv (by simp only [F']))
  refine hmain.2.congr_deriv ?_
  -- compute the integral of the derivative
  have hsl : ContDiff ℝ 2 fun z : 𝔼 => w (z, t - τ₀) :=
    hw.comp (contDiff_id.prodMk contDiff_const)
  have hlap := integral_laplacian_heatKernel_smul hsl (hasCompactSupport_slice hc (t - τ₀)) hτ₀ x
  obtain ⟨M₂, hM₂⟩ := (continuous_lapX hw).bounded_above_of_compact_support
    (hasCompactSupport_lapX hc)
  have hslap : Δ (fun z : 𝔼 => w (z, t - τ₀)) = fun y => lapX w (y, t - τ₀) :=
    funext (laplacian_slice hw _)
  rw [hslap] at hlap
  simp only at hlap
  have hI1 : Integrable fun y => heatKernel τ₀ y • dirD eT w (x - y, t - τ₀) :=
    integrable_smul_comp_sub (g := fun z => dirD eT w (z, t - τ₀)) (integrable_heatKernel hτ₀)
      (hTc.comp (continuous_id.prodMk continuous_const)) (fun z => hM₁ _) x
  have hI2 : Integrable fun y => heatKernel τ₀ y • lapX w (x - y, t - τ₀) :=
    integrable_smul_comp_sub (g := fun z => lapX w (z, t - τ₀)) (integrable_heatKernel hτ₀)
      ((continuous_lapX hw).comp (continuous_id.prodMk continuous_const)) (fun z => hM₂ _) x
  have hI3 : Integrable fun y => Δ (heatKernel τ₀ : 𝔼 → ℝ) y • w (x - y, t - τ₀) := by
    refine (((integrable_heatKernel (by positivity : 0 < 4 * τ₀)).const_mul B).mul_const
      M₀).mono' ((continuous_laplacian_heatKernel τ₀).smul (hcont τ₀)).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    have h2 := (hB τ₀ (by linarith) (by linarith) y).2
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul h2 (hM₀ _) (norm_nonneg _)
      (mul_nonneg hB0 (heatKernel_pos (E := 𝔼) (by positivity) y).le)
  simp only [F', heatOp, smul_sub, smul_neg]
  have hI1' : Integrable fun y => -(heatKernel τ₀ y • dirD eT w (x - y, t - τ₀)) := hI1.neg
  rw [integral_add hI1' hI3, integral_neg, integral_sub hI1 hI2, hlap]
  abel

/-! ### The representation -/

/-- `‖∫ K_τ(y) g(x − y) dy‖ ≤ sup |g|`. -/
theorem norm_integral_heatKernel_smul_le {τ : ℝ} (hτ : 0 < τ) {g : 𝔼 → ℂ} {M : ℝ}
    (hM : ∀ y, ‖g y‖ ≤ M) (x : 𝔼) : ‖∫ y, heatKernel τ y • g (x - y)‖ ≤ M := by
  have := norm_heatKernel_convolution_le hτ (ae_of_all _ hM) x
  simpa only [convolution_def, ContinuousLinearMap.lsmul_apply] using this

/-- The heat average in the parabolically rescaled form `∫ K_1(y) w(x − √τ y, t − τ) dy`. -/
theorem heatAvg_eq_integral_heatKernel_one (w : 𝕏 → ℂ) (x : 𝔼) (t : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    heatAvg w x t τ = ∫ y, heatKernel 1 y • w (x - √τ • y, t - τ) := by
  have h := heatCauchyPotential_eq_convolution (fun z : 𝔼 => w (z, t - τ)) hτ x
  rw [heatCauchyPotential_def, convolution_def] at h
  simpa only [heatAvg, ContinuousLinearMap.lsmul_apply] using h.symm

/-- **The initial value of the heat average.** `A(τ) → w(x, t)` as `τ → 0⁺`. -/
theorem tendsto_heatAvg_zero {w : 𝕏 → ℂ} (hw : Continuous w) (hc : HasCompactSupport w)
    (x : 𝔼) (t : ℝ) : Tendsto (heatAvg w x t) (𝓝[>] 0) (𝓝 (w (x, t))) := by
  obtain ⟨M, hM⟩ := hw.bounded_above_of_compact_support hc
  have hK1 := integrable_heatKernel (E := 𝔼) one_pos
  have hK0 : ∀ y : 𝔼, 0 ≤ heatKernel 1 y := fun y => (heatKernel_pos one_pos y).le
  have hlim : Tendsto (fun τ : ℝ => ∫ y, heatKernel 1 y • w (x - √τ • y, t - τ)) (𝓝[>] 0)
      (𝓝 (∫ y : 𝔼, heatKernel 1 y • w (x, t))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => heatKernel 1 y * M)
      (Eventually.of_forall fun τ => ?_) (Eventually.of_forall fun τ => ae_of_all _ fun y => ?_)
      (hK1.mul_const M) (ae_of_all _ fun y => ?_)
    · exact ((contDiff_heatKernel 1 (k := 0)).continuous.smul (hw.comp
        ((continuous_const.sub (continuous_const_smul _)).prodMk
          continuous_const))).aestronglyMeasurable
    · rw [norm_smul, Real.norm_of_nonneg (hK0 y)]
      exact mul_le_mul_of_nonneg_left (hM _) (hK0 y)
    · have hc' : Continuous fun τ : ℝ => heatKernel 1 y • w (x - √τ • y, t - τ) := by
        fun_prop
      have := hc'.tendsto 0
      simp only [Real.sqrt_zero, zero_smul, sub_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
  rw [integral_smul_const, integral_heatKernel one_pos, one_smul] at hlim
  exact hlim.congr' (eventually_nhdsWithin_of_forall fun τ hτ =>
    (heatAvg_eq_integral_heatKernel_one w x t hτ).symm)

theorem mem_compl_tsupport_of_lt {g : 𝕏 → ℂ} {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ z : 𝕏, R < ‖z‖ → z ∉ tsupport g) (y : 𝔼) {t τ : ℝ} (hτ : |t| + R < τ) :
    ((y, t - τ) : 𝕏) ∉ tsupport g := by
  refine hR _ (lt_of_lt_of_le ?_ (norm_snd_le ((y, t - τ) : 𝕏)))
  simp only
  rw [Real.norm_eq_abs, abs_sub_comm, abs_of_pos (by linarith [le_abs_self t])]
  linarith [le_abs_self t]

/-- **Representation by the heat potential.** For `w ∈ C²` with compact support,
`w(x, t) = ∫₀^L ∫ K_τ(y) (heatOp w)(x − y, t − τ) dy dτ` for some `L > 0` beyond which the
integrand vanishes. -/
theorem exists_heat_representation {w : 𝕏 → ℂ} (hw : ContDiff ℝ 2 w)
    (hc : HasCompactSupport w) (x : 𝔼) (t : ℝ) :
    ∃ L > 0, w (x, t) = ∫ τ in (0)..L, ∫ y, heatKernel τ y • heatOp w (x - y, t - τ) := by
  obtain ⟨R, hR0, hR⟩ := exists_eq_zero_of_lt_abs hc
  set L := |t| + R + 1 with hLdef
  have hL : 0 < L := by positivity
  obtain ⟨M, hM⟩ := (continuous_heatOp hw).bounded_above_of_compact_support
    (hasCompactSupport_heatOp hc)
  set G : ℝ → ℂ := fun τ => ∫ y, heatKernel τ y • heatOp w (x - y, t - τ)
  have hK : Measurable fun q : ℝ × 𝔼 => heatKernel q.1 q.2 := by
    simp only [heatKernel_apply]
    fun_prop
  have hF : StronglyMeasurable (Function.uncurry fun (τ : ℝ) (y : 𝔼) =>
      heatKernel τ y • heatOp w (x - y, t - τ)) :=
    hK.stronglyMeasurable.smul ((continuous_heatOp hw).comp
      ((continuous_const.sub continuous_snd).prodMk
        (continuous_const.sub continuous_fst))).stronglyMeasurable
  have hGm : StronglyMeasurable G := hF.integral_prod_right
  have hint : IntervalIntegrable (fun τ => -G τ) volume 0 L := by
    refine (intervalIntegrable_const (c := M)).mono_fun' hGm.neg.aestronglyMeasurable ?_
    rw [uIoc_of_le hL.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    rw [norm_neg]
    exact norm_integral_heatKernel_smul_le (g := fun z => heatOp w (z, t - τ)) hτ.1
      (fun z => hM _) x
  have hb : Tendsto (heatAvg w x t) (𝓝[<] L) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (eventually_gt_nhds (by linarith : |t| + R < L))] with τ hτ
    have h0 : ∀ y : 𝔼, w (x - y, t - τ) = 0 := fun y =>
      image_eq_zero_of_notMem_tsupport (mem_compl_tsupport_of_lt hR0 hR _ hτ)
    simp [heatAvg, h0]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hL
    (f := heatAvg w x t) (f' := fun τ => -G τ)
    (fun τ hτ => hasDerivAt_heatAvg hw hc x t hτ.1) hint (tendsto_heatAvg_zero hw.continuous hc x t)
    hb
  rw [intervalIntegral.integral_neg, zero_sub, neg_inj] at hftc
  exact ⟨L, hL, hftc.symm⟩

/-- `|w(x, t)| ≤ ∫₀^∞ |∫ K_τ(y) (heatOp w)(x − y, t − τ) dy| dτ`. -/
theorem enorm_le_lintegral_enorm_integral {w : 𝕏 → ℂ} (hw : ContDiff ℝ 2 w)
    (hc : HasCompactSupport w) (x : 𝔼) (t : ℝ) :
    ‖w (x, t)‖ₑ ≤ ∫⁻ τ in Ioi 0, ‖∫ y, heatKernel τ y • heatOp w (x - y, t - τ)‖ₑ := by
  obtain ⟨L, hL, h⟩ := exists_heat_representation hw hc x t
  rw [h, intervalIntegral.integral_of_le hL.le]
  exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_set Ioc_subset_Ioi_self)

/-- **Pointwise bound by the heat potential.**
`|w(x, t)| ≤ ∫₀^∞ ∫ K_τ(y) |(heatOp w)(x − y, t − τ)| dy dτ` for `w ∈ C²` with compact support. -/
theorem enorm_le_lintegral_heatKernel {w : 𝕏 → ℂ} (hw : ContDiff ℝ 2 w)
    (hc : HasCompactSupport w) (x : 𝔼) (t : ℝ) :
    ‖w (x, t)‖ₑ ≤ ∫⁻ τ in Ioi 0, ∫⁻ y, ‖heatKernel τ y‖ₑ * ‖heatOp w (x - y, t - τ)‖ₑ := by
  refine (enorm_le_lintegral_enorm_integral hw hc x t).trans (lintegral_mono fun τ => ?_)
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
  simp_rw [eNorm_smul]

theorem contDiff_heatOp {g : 𝕏 → ℂ} (hg : ContDiff ℝ 3 g) : ContDiff ℝ 1 (heatOp g) :=
  ((contDiff_dirD (m := 2) hg eT).of_le (by norm_num)).sub
    (ContDiff.sum fun _ _ => contDiff_dirD (m := 1) (contDiff_dirD (m := 2) hg _) _)

/-- **Integration by parts against the heat kernel.** For `H ∈ C¹` with compact support,
`∫ K_τ(y) (D_i H)(x − y, σ) dy = ∫ D_i K_τ(y) H(x − y, σ) dy`. -/
theorem integral_heatKernel_smul_dirD {H : 𝕏 → ℂ} (hH : ContDiff ℝ 1 H)
    (hHc : HasCompactSupport H) {τ : ℝ} (hτ : 0 < τ) (i : Fin n) (x : 𝔼) (σ : ℝ) :
    ∫ y, heatKernel τ y • dirD (eX i) H (x - y, σ) =
      ∫ y, fderiv ℝ (heatKernel τ) y (EuclideanSpace.single i 1) • H (x - y, σ) := by
  set e : 𝔼 := EuclideanSpace.single i 1
  set g : 𝔼 → ℂ := fun y => H (x - y, σ)
  have hHd : Differentiable ℝ H := hH.differentiable one_ne_zero
  have hgd : ∀ y, fderiv ℝ g y e = -dirD (eX i) H (x - y, σ) := fun y => by
    have hp : HasFDerivAt (fun y : 𝔼 => ((x - y, σ) : 𝕏))
        ((-ContinuousLinearMap.id ℝ 𝔼).prod 0) y :=
      ((hasFDerivAt_id y).const_sub x).prodMk (hasFDerivAt_const σ y)
    have h := ((hHd (x - y, σ)).hasFDerivAt.comp y hp).fderiv
    simp only [Function.comp_def] at h
    simp only [g, h, dirD, eX, e]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
    rw [show (((-ContinuousLinearMap.id ℝ 𝔼) (EuclideanSpace.single i 1),
      (0 : 𝔼 →L[ℝ] ℝ) (EuclideanSpace.single i 1)) : 𝕏) =
        -((EuclideanSpace.single i 1 : 𝔼), (0 : ℝ)) by simp, map_neg]
  obtain ⟨M₀, hM₀⟩ := hH.continuous.bounded_above_of_compact_support hHc
  have hDc : Continuous (dirD (eX i) H) := (contDiff_dirD (m := 0) hH _).continuous
  obtain ⟨M₁, hM₁⟩ := hDc.bounded_above_of_compact_support (hasCompactSupport_dirD hHc _)
  have hslc : Continuous fun z : 𝔼 => H (z, σ) :=
    hH.continuous.comp (continuous_id.prodMk continuous_const)
  have hKd : Integrable fun y => fderiv ℝ (heatKernel τ) y e := by
    refine (integrable_iteratedFDeriv_heatKernel (E := 𝔼) hτ 1).norm.mono'
      (((contDiff_heatKernel τ (k := 1)).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [norm_iteratedFDeriv_one]
    refine ((fderiv ℝ (heatKernel τ) y).le_opNorm e).trans ?_
    simp [e]
  have h1 : Integrable fun y => fderiv ℝ (heatKernel τ) y e • g y :=
    integrable_smul_comp_sub hKd hslc (fun z => hM₀ _) x
  have h2 : Integrable fun y => heatKernel τ y • fderiv ℝ g y e := by
    simp_rw [hgd]
    exact integrable_smul_comp_sub (g := fun z => -dirD (eX i) H (z, σ))
      (integrable_heatKernel hτ) (hDc.comp (continuous_id.prodMk continuous_const)).neg
      (fun z => by rw [norm_neg]; exact hM₁ _) x
  have h3 : Integrable fun y => heatKernel τ y • g y :=
    integrable_smul_comp_sub (integrable_heatKernel hτ) hslc (fun z => hM₀ _) x
  have hibp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume)
    (f := heatKernel τ) (g := g) (v := e) h1 h2 h3
    (fun y _ => (contDiff_heatKernel τ (k := 1)).differentiable one_ne_zero y)
    (fun y _ => (hHd.comp ((differentiable_const x).sub differentiable_id |>.prodMk
      (differentiable_const σ))) y)
  simp_rw [hgd, smul_neg, integral_neg] at hibp
  exact neg_inj.1 hibp

/-- **Pointwise bound of the gradient by the heat potential.** For `w ∈ C³` with compact support,
`|D_i w(x, t)| ≤ ∫₀^∞ ∫ |D_i K_τ(y)| |(heatOp w)(x − y, t − τ)| dy dτ`. -/
theorem enorm_dirD_le_lintegral_fderiv_heatKernel {w : 𝕏 → ℂ} (hw : ContDiff ℝ 3 w)
    (hc : HasCompactSupport w) (i : Fin n) (x : 𝔼) (t : ℝ) :
    ‖dirD (eX i) w (x, t)‖ₑ ≤ ∫⁻ τ in Ioi 0, ∫⁻ y,
      ‖fderiv ℝ (heatKernel τ) y (EuclideanSpace.single i 1)‖ₑ *
        ‖heatOp w (x - y, t - τ)‖ₑ := by
  have hv : ContDiff ℝ 2 (dirD (eX i) w) := contDiff_dirD (m := 2) hw _
  refine (enorm_le_lintegral_enorm_integral hv (hasCompactSupport_dirD hc _) x t).trans
    (setLIntegral_mono' measurableSet_Ioi fun τ hτ => ?_)
  rw [← dirD_heatOp hw, integral_heatKernel_smul_dirD (contDiff_heatOp hw)
    (hasCompactSupport_heatOp hc) hτ i x (t - τ)]
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
  simp_rw [eNorm_smul]

end ReactionDiffusionLib.ParabolicEmbedding.LpGradient

end

end
