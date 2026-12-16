/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ReactionDiffusionLib.ObliqueProblem.Internal.FlatHarmonicEstimate.Cutoff
import ReactionDiffusionLib.ObliqueProblem.Internal.FlatHarmonicEstimate.FlatPoisson
import ReactionDiffusionLib.ObliqueProblem.Internal.FlatHarmonicEstimate.Transport
import ReactionDiffusionLib.ObliqueProblem.Internal.RemainderBound.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.IteratedFDeriv

/-!
# A `C^{2,α}` estimate near a flat boundary for the oblique derivative problem, uniform in `a`

Let `n = m + 1`, `H = {xₙ > 0}`, `B_r⁺ = B_r(0) ∩ H` and `T_r = B_r(0) ∩ {xₙ = 0}`, with points
of `T_r` written `(x', 0)`. Let `z` be harmonic in `B₁⁺`, continuous on `B₁⁺ ∪ T₁` with
`|z| ≤ M`, and `C¹` up to `T₁` (its derivative `Dz` has a continuous extension `G` to
`B₁⁺ ∪ T₁`). Suppose that `a z + b · Dz = ψ` on `T₁`, where `a ≤ 0`, `|b| = 1`, `bₙ ≥ κ > 0`,
and `ψ ∈ C^{1,α}(T₁)` with `|ψ|, ‖Dψ‖ ≤ K` and `[Dψ]_α ≤ K`, `0 < α < 1`. Then on `B⁺_{1/8}`

`‖Dz‖ ≤ C (M + K)`, `‖D²z‖ ≤ C (M + K)`, `‖D²z(x) - D²z(y)‖ ≤ C (M + K) ‖x - y‖^α`,

with `C = C(n, α, κ)` **independent of `a`**
(`ReactionDiffusionLib.ObliqueProblem.exists_flat_oblique_estimate`). This is the model
estimate behind Gilbarg–Trudinger, Theorem 6.26.

## The argument

1. `V = a z + b · Dz` is harmonic in `B₁⁺` and equals `ψ` on `T₁`.
2. Let `V₁` be the half-space Poisson integral of `g = χ ψ`, where `χ` is a fixed cut-off equal
   to `1` on `T_{3/4}` (`flatCutoff`, `flatPoissonExt`). Its size does not depend on `a`:
   `|V₁| ≤ C K`, `‖DV₁‖ ≤ C K`, `‖D²V₁‖ ≤ C K xₙ^(α-1)`, `‖D³V₁‖ ≤ C K xₙ^(α-2)`.
3. The remainder `V₂ = V - V₁` vanishes on `T_{3/4}`, and `‖D^j V₂‖ ≤ C (|a| M + M + K)` on
   `B⁺_{1/2}` for `j ≤ 3` (`exists_norm_iteratedFDeriv_obliqueRemainder_le`).
4. For `x ∈ B⁺_{1/8}`, `t = 1/4` and `j = 1, 2`, integration along `b` with the weight `e^{as}`
   (`eq_exp_smul_sub_integral`) gives
   `D^j z(x) = e^{at} D^j z(x + t b) - ∫₀ᵗ e^{as} D^j V₁(x + s b) ds`
   `- ∫₀ᵗ e^{as} D^j V₂(x + s b) ds`.
   The first term is bounded by interior estimates, since `x + t b` lies at height `≥ κ / 4`.
   The second term does not involve `a`; its Hölder seminorm is estimated by splitting the
   integral at `s = |x - y|`. In the third term the factor `|a|` is cancelled by the weight:
   `|a| ∫₀ᵗ e^{as} ds ≤ 1`.
-/

public section

open InnerProductSpace Metric Set Filter Topology MeasureTheory intervalIntegral

namespace ReactionDiffusionLib.ObliqueProblem

variable {m : ℕ}

/-- The last coordinate of `x + s b`. -/
private theorem last_add_smul (x b : EuclideanSpace ℝ (Fin (m + 1))) (s : ℝ) :
    (x + s • b) (Fin.last m) = x (Fin.last m) + s * b (Fin.last m) := by
  simp

private theorem abs_last_le (y : EuclideanSpace ℝ (Fin (m + 1))) : |y (Fin.last m)| ≤ ‖y‖ := by
  simpa using PiLp.norm_apply_le y (Fin.last m)

private theorem convex_le_last (c : ℝ) :
    Convex ℝ {y : EuclideanSpace ℝ (Fin (m + 1)) | c ≤ y (Fin.last m)} :=
  convex_halfSpace_ge
    (EuclideanSpace.proj (Fin.last m) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).toLinearMap.isLinear
    c

/-- The segment `x + s b`, `0 ≤ s ≤ 1/4`, from a point `x ∈ B⁺_{1/8}` stays in `B⁺_{3/8}` at
height at least `κ s`. -/
private theorem segment_mem {x b : EuclideanSpace ℝ (Fin (m + 1))} {κ : ℝ} (hb : ‖b‖ = 1)
    (hκb : κ ≤ b (Fin.last m)) (hκ : 0 < κ)
    (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 8)) (hxn : 0 < x (Fin.last m))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 4)) :
    x + s • b ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 8) ∧
      κ * s ≤ (x + s • b) (Fin.last m) ∧ 0 < (x + s • b) (Fin.last m) := by
  have hx' : ‖x‖ < 1 / 8 := mem_ball_zero_iff.1 hx
  rw [last_add_smul, mem_ball_zero_iff]
  refine ⟨?_, by nlinarith [hs.1], by nlinarith [hs.1]⟩
  calc ‖x + s • b‖ ≤ ‖x‖ + ‖s • b‖ := norm_add_le _ _
    _ = ‖x‖ + s := by rw [norm_smul, hb, Real.norm_eq_abs, abs_of_nonneg hs.1, mul_one]
    _ < 3 / 8 := by linarith [hs.2]

/-- The Hölder bound for `D²f` from a bound on `D³f` on a convex set. -/
private theorem norm_iteratedFDeriv_two_sub_le {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hS : Convex ℝ S) (hf : AnalyticOnNhd ℝ f S)
    {Q : ℝ} (hQ : ∀ y ∈ S, ‖iteratedFDeriv ℝ 3 f y‖ ≤ Q) {p p' : EuclideanSpace ℝ (Fin (m + 1))}
    (hp : p ∈ S) (hp' : p' ∈ S) :
    ‖iteratedFDeriv ℝ 2 f p - iteratedFDeriv ℝ 2 f p'‖ ≤ Q * ‖p - p'‖ :=
  hS.norm_image_sub_le_of_norm_fderiv_le
    (fun y hy ↦ ((hf.iteratedFDeriv 2) y hy).differentiableAt)
    (fun y hy ↦ by rw [norm_fderiv_iteratedFDeriv]; exact hQ y hy) hp' hp

/-- **The transport identity for `D^j z`.** If `z`, `V₁`, `V₂` are analytic on an open set `U`
with `a z + b · Dz = V₁ + V₂` there, and the segment `x + s b`, `0 ≤ s ≤ t`, lies in `U`, then
`D^j z(x) = e^{at} D^j z(x + t b) - (∫₀ᵗ e^{as} D^j V₁(x + s b) ds`
`+ ∫₀ᵗ e^{as} D^j V₂(x + s b) ds)`.
-/
private theorem iteratedFDeriv_transport {z V₁ V₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U) (hz : AnalyticOnNhd ℝ z U)
    (hV₁ : AnalyticOnNhd ℝ V₁ U) (hV₂ : AnalyticOnNhd ℝ V₂ U) {a : ℝ}
    {b : EuclideanSpace ℝ (Fin (m + 1))} (hV : ∀ y ∈ U, a * z y + fderiv ℝ z y b = V₁ y + V₂ y)
    (j : ℕ) {x : EuclideanSpace ℝ (Fin (m + 1))} {t : ℝ} (ht : 0 ≤ t)
    (hseg : ∀ s ∈ Icc 0 t, x + s • b ∈ U) :
    iteratedFDeriv ℝ j z x = Real.exp (a * t) • iteratedFDeriv ℝ j z (x + t • b) -
      ((∫ s in 0..t, Real.exp (a * s) • iteratedFDeriv ℝ j V₁ (x + s • b)) +
        ∫ s in 0..t, Real.exp (a * s) • iteratedFDeriv ℝ j V₂ (x + s • b)) := by
  have hc₁ := (hV₁.iteratedFDeriv j).continuousOn
  have hc₂ := (hV₂.iteratedFDeriv j).continuousOn
  rw [← integral_add (intervalIntegrable_exp_smul_comp hc₁ ht hseg)
    (intervalIntegrable_exp_smul_comp hc₂ ht hseg)]
  simp_rw [← smul_add]
  refine eq_exp_smul_sub_integral
    (W := fun y ↦ iteratedFDeriv ℝ j V₁ y + iteratedFDeriv ℝ j V₂ y) ht hseg
    (fun y hy ↦ ((hz.iteratedFDeriv j) y hy).differentiableAt) (hc₁.add hc₂) fun y hy ↦ ?_
  have hev : V₁ + V₂ =ᶠ[𝓝 y] a • z + fun y ↦ fderiv ℝ z y b := by
    filter_upwards [hU.mem_nhds hy] with y' hy'
    simp [← hV y' hy']
  have hzy := hz y hy
  have hDb : AnalyticAt ℝ (fun y ↦ fderiv ℝ z y b) y :=
    ((ContinuousLinearMap.apply ℝ ℝ b).analyticAt _).comp hzy.fderiv
  change _ = iteratedFDeriv ℝ j V₁ y + iteratedFDeriv ℝ j V₂ y
  rw [← iteratedFDeriv_add_apply (hV₁ y hy).contDiffAt (hV₂ y hy).contDiffAt,
    (hev.iteratedFDeriv ℝ j).eq_of_nhds,
    iteratedFDeriv_add_apply (f := a • z) (hzy.contDiffAt.const_smul a) hDb.contDiffAt,
    iteratedFDeriv_const_smul_apply hzy.contDiffAt,
    iteratedFDeriv_fderiv_apply_of_analyticAt hzy]

private theorem convex_lt_last (c : ℝ) :
    Convex ℝ {y : EuclideanSpace ℝ (Fin (m + 1)) | c < y (Fin.last m)} :=
  convex_halfSpace_gt
    (EuclideanSpace.proj (Fin.last m) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).toLinearMap.isLinear
    c

/-- The constant of the interior estimate for `D^j` on balls of radius `κ / 4`. -/
private noncomputable def flatA (m : ℕ) (κ : ℝ) (j : ℕ) : ℝ :=
  (2 ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) + 1) *
    Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) * j / (κ / 4)) ^ j

private theorem flatA_nonneg {κ : ℝ} (hκ : 0 < κ) (j : ℕ) : 0 ≤ flatA m κ j := by
  unfold flatA; positivity

/-- **The core estimate.** Let `U = B₁⁺`, let `z` be harmonic in `U` with `|z| ≤ M`, let `V₁` be
analytic in `H` and `V₂` analytic in `U` with `a z + b · Dz = V₁ + V₂` in `U`, and suppose
`‖DV₁‖ ≤ P₁`, `‖D²V₁‖ ≤ P xₙ^(α-1)`, `‖D³V₁‖ ≤ P xₙ^(α-2)` in `H` and `‖D^j V₂‖ ≤ Q` in
`B⁺_{1/2}` for `j = 1, 2, 3`. Then on `B⁺_{1/8}`, with `L = ∫₀^{1/4} e^{as} ds`, the
derivatives of `z` satisfy the bounds below. -/
private theorem flat_core {α κ a M P₁ P Q : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 < κ)
    (ha : a ≤ 0) {b : EuclideanSpace ℝ (Fin (m + 1))} (hb : ‖b‖ = 1) (hκb : κ ≤ b (Fin.last m))
    {z V₁ V₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hz : HarmonicOnNhd z (ball 0 1 ∩ {y | 0 < y (Fin.last m)}))
    (hzM : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, 0 < y (Fin.last m) → |z y| ≤ M)
    (hV₁ : AnalyticOnNhd ℝ V₁ {y | 0 < y (Fin.last m)})
    (hV₂ : AnalyticOnNhd ℝ V₂ (ball 0 1 ∩ {y | 0 < y (Fin.last m)}))
    (hV : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ∩ {y | 0 < y (Fin.last m)},
      a * z y + fderiv ℝ z y b = V₁ y + V₂ y)
    (hP : 0 ≤ P)
    (hP₁ : ∀ y : EuclideanSpace ℝ (Fin (m + 1)), 0 < y (Fin.last m) → ‖fderiv ℝ V₁ y‖ ≤ P₁)
    (hP₂ : ∀ y : EuclideanSpace ℝ (Fin (m + 1)), 0 < y (Fin.last m) →
      ‖iteratedFDeriv ℝ 2 V₁ y‖ ≤ P * y (Fin.last m) ^ (α - 1))
    (hP₃ : ∀ y : EuclideanSpace ℝ (Fin (m + 1)), 0 < y (Fin.last m) →
      ‖iteratedFDeriv ℝ 3 V₁ y‖ ≤ P * y (Fin.last m) ^ (α - 2))
    (hQ₁ : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 2), 0 < y (Fin.last m) →
      ‖iteratedFDeriv ℝ 1 V₂ y‖ ≤ Q)
    (hQ₂ : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 2), 0 < y (Fin.last m) →
      ‖iteratedFDeriv ℝ 2 V₂ y‖ ≤ Q)
    (hQ₃ : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 2), 0 < y (Fin.last m) →
      ‖iteratedFDeriv ℝ 3 V₂ y‖ ≤ Q) :
    (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 8), 0 < x (Fin.last m) →
      ‖fderiv ℝ z x‖ ≤ flatA m κ 1 * M + (P₁ + Q) * ∫ s in (0 : ℝ)..(1 / 4), Real.exp (a * s)) ∧
    (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 8), 0 < x (Fin.last m) →
      ‖iteratedFDeriv ℝ 2 z x‖ ≤
        flatA m κ 2 * M + P * κ ^ (α - 1) / α + Q * ∫ s in (0 : ℝ)..(1 / 4), Real.exp (a * s)) ∧
    ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 8), 0 < x (Fin.last m) →
      ∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 8), 0 < x' (Fin.last m) →
      ‖iteratedFDeriv ℝ 2 z x - iteratedFDeriv ℝ 2 z x'‖ ≤
        (flatA m κ 3 * M + P * (2 * κ ^ (α - 1) / α + κ ^ (α - 2) / (1 - α)) +
          Q * ∫ s in (0 : ℝ)..(1 / 4), Real.exp (a * s)) * ‖x - x'‖ ^ α := by
  set U := ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ∩ {y | 0 < y (Fin.last m)} with hU_def
  have hUo : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const continuous_apply_last)
  have hza : AnalyticOnNhd ℝ z U := hz.analyticOnNhd
  have hV₁U : AnalyticOnNhd ℝ V₁ U := hV₁.mono inter_subset_right
  set L := ∫ s in (0 : ℝ)..(1 / 4), Real.exp (a * s) with hL_def
  obtain ⟨hL0, -, -⟩ := integral_exp_mul_bounds ha (t := 1 / 4) (by norm_num)
  have hκ1 : κ ≤ 1 := hκb.trans ((le_abs_self _).trans ((abs_last_le b).trans hb.le))
  have hseg : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 8), 0 < x (Fin.last m) →
      ∀ s ∈ Icc (0 : ℝ) (1 / 4), x + s • b ∈ U := fun x hx hxn s hs ↦ by
    obtain ⟨h1, -, h3⟩ := segment_mem hb hκb hκ hx hxn hs
    exact ⟨ball_subset_ball (by norm_num) h1, h3⟩
  set Ω := ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 2) ∩ {y | 0 < y (Fin.last m)}
  have hΩ : Convex ℝ Ω := (convex_ball _ _).inter (convex_lt_last _)
  have hΩU : Ω ⊆ U := inter_subset_inter_left _ (ball_subset_ball (by norm_num))
  have hsegΩ : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 8), 0 < x (Fin.last m) →
      ∀ s ∈ Icc (0 : ℝ) (1 / 4), x + s • b ∈ Ω := fun x hx hxn s hs ↦ by
    obtain ⟨h1, -, h3⟩ := segment_mem hb hκb hκ hx hxn hs
    exact ⟨ball_subset_ball (by norm_num) h1, h3⟩
  -- Interior estimates for `z` at height `≥ κ / 4`.
  set S₀ := ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 2) ∩ {y | κ / 4 ≤ y (Fin.last m)}
  have hS₀ : Convex ℝ S₀ := (convex_ball _ _).inter (convex_le_last _)
  have hS₀U : ∀ q ∈ S₀, ball q (κ / 4) ⊆ U := by
    intro q hq w hw
    have h1 := mem_ball_zero_iff.1 hq.1
    have h2 : κ / 4 ≤ q (Fin.last m) := hq.2
    rw [mem_ball, dist_eq_norm] at hw
    have h3 := abs_last_le (w - q)
    rw [PiLp.sub_apply] at h3
    refine ⟨mem_ball_zero_iff.2 ?_, ?_⟩
    · have := norm_le_norm_add_norm_sub' w q
      linarith
    · change 0 < w (Fin.last m)
      linarith [(abs_lt.1 (h3.trans_lt hw)).1]
  have hint : ∀ j, ∀ q ∈ S₀, ‖iteratedFDeriv ℝ j z q‖ ≤ flatA m κ j * M := fun j q hq ↦
    (hz.mono (hS₀U q hq)).norm_iteratedFDeriv_le_of_norm_le
      (fun y hy ↦ by
        rw [Real.norm_eq_abs]; exact hzM y (hS₀U q hq hy).1 (hS₀U q hq hy).2)
      (by positivity) j
  have hp : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 8), 0 < x (Fin.last m) →
      x + (1 / 4 : ℝ) • b ∈ S₀ := fun x hx hxn ↦ by
    obtain ⟨h1, h2, -⟩ := segment_mem hb hκb hκ hx hxn (s := 1 / 4) ⟨by norm_num, le_rfl⟩
    exact ⟨ball_subset_ball (by norm_num) h1, by change κ / 4 ≤ _; linarith⟩
  have hid := fun j x (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 8))
      (hxn : 0 < x (Fin.last m)) ↦
    iteratedFDeriv_transport hUo hza hV₁U hV₂ hV j (t := 1 / 4) (by norm_num) (hseg x hx hxn)
  -- The pointwise bound for `D²V₁` along the segment.
  have hrp : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 8), 0 < x (Fin.last m) →
      ∀ s ∈ Ioc (0 : ℝ) (1 / 4),
        ‖iteratedFDeriv ℝ 2 V₁ (x + s • b)‖ ≤ P * (κ * s) ^ (α - 1) := fun x hx hxn s hs ↦ by
    obtain ⟨-, h2, h3⟩ := segment_mem hb hκb hκ hx hxn (Ioc_subset_Icc_self hs)
    exact (hP₂ _ h3).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (mul_pos hκ hs.1) h2 (by linarith)) hP)
  refine ⟨fun x hx hxn ↦ ?_, fun x hx hxn ↦ ?_, fun x hx hxn x' hx' hxn' ↦ ?_⟩
  · rw [← norm_iteratedFDeriv_one z, hid 1 x hx hxn]
    have t0 := (norm_exp_smul_le ha (by norm_num : (0 : ℝ) ≤ 1 / 4) _).trans
      (hint 1 _ (hp x hx hxn))
    have t1 : ‖∫ s in (0 : ℝ)..(1 / 4), Real.exp (a * s) • iteratedFDeriv ℝ 1 V₁ (x + s • b)‖ ≤
        P₁ * L :=
      norm_integral_exp_smul_le (by norm_num) fun s hs ↦ by
        rw [norm_iteratedFDeriv_one]; exact hP₁ _ (segment_mem hb hκb hκ hx hxn hs).2.2
    have t2 : ‖∫ s in (0 : ℝ)..(1 / 4), Real.exp (a * s) • iteratedFDeriv ℝ 1 V₂ (x + s • b)‖ ≤
        Q * L :=
      norm_integral_exp_smul_le (by norm_num) fun s hs ↦
        hQ₁ _ (hsegΩ x hx hxn s hs).1 (hsegΩ x hx hxn s hs).2
    refine (norm_sub_le _ _).trans
      ((add_le_add t0 ((norm_add_le _ _).trans (add_le_add t1 t2))).trans ?_)
    have e : (P₁ + Q) * L = P₁ * L + Q * L := add_mul _ _ _
    linarith
  · rw [hid 2 x hx hxn]
    have t0 := (norm_exp_smul_le ha (by norm_num : (0 : ℝ) ≤ 1 / 4) _).trans
      (hint 2 _ (hp x hx hxn))
    have t1 : ‖∫ s in (0 : ℝ)..(1 / 4), Real.exp (a * s) • iteratedFDeriv ℝ 2 V₁ (x + s • b)‖ ≤
        P * κ ^ (α - 1) / α := by
      refine (norm_integral_exp_smul_le_rpow ha (by norm_num) hκ hα0 (hrp x hx hxn)).trans ?_
      have h4 : (1 / 4 : ℝ) ^ α ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) hα0.le
      have h5 : 0 ≤ P * κ ^ (α - 1) := mul_nonneg hP (Real.rpow_nonneg hκ.le _)
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right h5 h4) hα0.le
    have t2 : ‖∫ s in (0 : ℝ)..(1 / 4), Real.exp (a * s) • iteratedFDeriv ℝ 2 V₂ (x + s • b)‖ ≤
        Q * L :=
      norm_integral_exp_smul_le (by norm_num) fun s hs ↦
        hQ₂ _ (hsegΩ x hx hxn s hs).1 (hsegΩ x hx hxn s hs).2
    refine (norm_sub_le _ _).trans
      ((add_le_add t0 ((norm_add_le _ _).trans (add_le_add t1 t2))).trans ?_)
    linarith
  · have hM : 0 ≤ M := (abs_nonneg _).trans
      (hzM x (ball_subset_ball (by norm_num) hx) hxn)
    have hQ : 0 ≤ Q := (norm_nonneg _).trans (hQ₃ x (ball_subset_ball (by norm_num) hx) hxn)
    set δ := ‖x - x'‖ with hδ_def
    have hδ0 : 0 ≤ δ := norm_nonneg _
    rcases eq_or_lt_of_le hδ0 with hδ | hδ
    · have hxx : x = x' := sub_eq_zero.1 (norm_eq_zero.1 hδ.symm)
      rw [← hδ, Real.zero_rpow hα0.ne', mul_zero, hxx, sub_self, norm_zero]
    have hδt : δ ≤ 1 / 4 := by
      have := norm_sub_le x x'
      linarith [mem_ball_zero_iff.1 hx, mem_ball_zero_iff.1 hx']
    have hδα : δ ≤ δ ^ α := Real.self_le_rpow_of_le_one hδ0 (by linarith) hα1.le
    rw [hid 2 x hx hxn, hid 2 x' hx' hxn']
    have hc₁ := (hV₁U.iteratedFDeriv 2).continuousOn
    have hc₂ := (hV₂.iteratedFDeriv 2).continuousOn
    have hi₁ := intervalIntegrable_exp_smul_comp (a := a) hc₁ (by norm_num) (hseg x hx hxn)
    have hi₁' := intervalIntegrable_exp_smul_comp (a := a) hc₁ (by norm_num) (hseg x' hx' hxn')
    have hi₂ := intervalIntegrable_exp_smul_comp (a := a) hc₂ (by norm_num) (hseg x hx hxn)
    have hi₂' := intervalIntegrable_exp_smul_comp (a := a) hc₂ (by norm_num) (hseg x' hx' hxn')
    have key : ∀ (e : ℝ) (A A' B B' D D' : ContinuousMultilinearMap ℝ
        (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin (m + 1))) ℝ),
        e • A - (B + D) - (e • A' - (B' + D')) = e • (A - A') - ((B - B') + (D - D')) := by
      intros; rw [smul_sub]; abel
    rw [key, ← integral_sub hi₁ hi₁', ← integral_sub hi₂ hi₂']
    simp_rw [← smul_sub]
    -- The term at the end of the segment.
    have hS₀a : AnalyticOnNhd ℝ z S₀ :=
      hza.mono fun q hq ↦ hS₀U q hq (mem_ball_self (by positivity))
    have t0 : ‖Real.exp (a * (1 / 4)) • (iteratedFDeriv ℝ 2 z (x + (1 / 4 : ℝ) • b) -
        iteratedFDeriv ℝ 2 z (x' + (1 / 4 : ℝ) • b))‖ ≤ flatA m κ 3 * M * δ := by
      refine (norm_exp_smul_le ha (by norm_num) _).trans ?_
      have := norm_iteratedFDeriv_two_sub_le hS₀ hS₀a (hint 3) (hp x hx hxn) (hp x' hx' hxn')
      rwa [add_sub_add_right_eq_sub] at this
    -- The Poisson part: split at `s = δ`.
    have t1 := norm_integral_exp_smul_sub_le_rpow ha hδ hδt hκ hα0 hα1
      (by simpa only [smul_sub] using hi₁.sub hi₁') (hrp x hx hxn) (hrp x' hx' hxn')
      (fun s hs ↦ by
        have hs0 : 0 < κ * s := mul_pos hκ hs.1
        have hSa : AnalyticOnNhd ℝ V₁ {y | κ * s ≤ y (Fin.last m)} :=
          hV₁.mono fun y hy ↦ hs0.trans_le hy
        have h := norm_iteratedFDeriv_two_sub_le (convex_le_last (κ * s)) hSa
          (Q := P * (κ * s) ^ (α - 2))
          (fun y hy ↦ (hP₃ y (hs0.trans_le hy)).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hs0 hy (by linarith)) hP))
          (segment_mem hb hκb hκ hx hxn (Ioc_subset_Icc_self hs)).2.1
          (segment_mem hb hκb hκ hx' hxn' (Ioc_subset_Icc_self hs)).2.1
        rwa [add_sub_add_right_eq_sub] at h)
    -- The remainder part: the weight absorbs `|a|`.
    have t2 : ‖∫ s in (0 : ℝ)..(1 / 4), Real.exp (a * s) •
        (iteratedFDeriv ℝ 2 V₂ (x + s • b) - iteratedFDeriv ℝ 2 V₂ (x' + s • b))‖ ≤
        Q * δ * L :=
      norm_integral_exp_smul_le (by norm_num) fun s hs ↦ by
        have h := norm_iteratedFDeriv_two_sub_le hΩ (hV₂.mono hΩU)
          (fun y hy ↦ hQ₃ y hy.1 hy.2) (hsegΩ x hx hxn s hs) (hsegΩ x' hx' hxn' s hs)
        rwa [add_sub_add_right_eq_sub] at h
    refine (norm_sub_le _ _).trans
      ((add_le_add t0 ((norm_add_le _ _).trans (add_le_add t1 t2))).trans ?_)
    have f1 : flatA m κ 3 * M * δ ≤ flatA m κ 3 * M * δ ^ α :=
      mul_le_mul_of_nonneg_left hδα (mul_nonneg (flatA_nonneg hκ 3) hM)
    have f2 : Q * δ * L ≤ Q * L * δ ^ α := by
      rw [mul_right_comm]; exact mul_le_mul_of_nonneg_left hδα (mul_nonneg hQ hL0)
    have e : (flatA m κ 3 * M + P * (2 * κ ^ (α - 1) / α + κ ^ (α - 2) / (1 - α)) + Q * L) *
        δ ^ α = flatA m κ 3 * M * δ ^ α +
          P * (2 * κ ^ (α - 1) / α + κ ^ (α - 2) / (1 - α)) * δ ^ α + Q * L * δ ^ α := by ring
    linarith

/-- **A `C^{2,α}` estimate near a flat boundary, uniform in `a`.** Let `n = m + 1`,
`0 < α < 1` and `κ > 0`. There is `C = C(n, α, κ) ≥ 0` with the following property. Let
`a ≤ 0` and `b ∈ ℝⁿ` with `|b| = 1` and `bₙ ≥ κ`. Let `z` be continuous on `B₁⁺ ∪ T₁` with
`|z| ≤ M` on `B₁⁺`, harmonic in `B₁⁺`, with derivative `G` in `B₁⁺` extending continuously to
`B₁⁺ ∪ T₁`. Let `ψ ∈ C¹(T₁)` (as a function of `x' ∈ B₁ ⊆ ℝ^m`) with `|ψ| ≤ K`, `‖Dψ‖ ≤ K` and
`‖Dψ(x') - Dψ(y')‖ ≤ K ‖x' - y'‖^α`, and suppose `a z + b · G = ψ` at `(x', 0)` for
`x' ∈ B₁`. Then on `B⁺_{1/8}`, `‖Dz‖ ≤ C (M + K)`, `‖D²z‖ ≤ C (M + K)` and
`‖D²z(x) - D²z(y)‖ ≤ C (M + K) ‖x - y‖^α`. The constant does not depend on `a`. -/
theorem exists_flat_oblique_estimate (m : ℕ) {α κ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {z : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
      {G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
      {ψ : EuclideanSpace ℝ (Fin m) → ℝ} {a M K : ℝ} {b : EuclideanSpace ℝ (Fin (m + 1))},
      a ≤ 0 → ‖b‖ = 1 → κ ≤ b (Fin.last m) →
      ContinuousOn z (ball 0 1 ∩ {x | 0 ≤ x (Fin.last m)}) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, 0 < x (Fin.last m) → |z x| ≤ M) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, 0 < x (Fin.last m) →
        HasFDerivAt z (G x) x) →
      ContinuousOn G (ball 0 1 ∩ {x | 0 ≤ x (Fin.last m)}) →
      HarmonicOnNhd z (ball 0 1 ∩ {x | 0 < x (Fin.last m)}) →
      ContDiffOn ℝ 1 ψ (ball 0 1) →
      (∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1, |ψ x'| ≤ K) →
      (∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1, ‖fderiv ℝ ψ x'‖ ≤ K) →
      (∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1, ∀ y' ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1,
        ‖fderiv ℝ ψ x' - fderiv ℝ ψ y'‖ ≤ K * ‖x' - y'‖ ^ α) →
      (∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1,
        a * z (WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x'.ofLp 0)) +
          G (WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x'.ofLp 0)) b = ψ x') →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 8), 0 < x (Fin.last m) →
        ‖fderiv ℝ z x‖ ≤ C * (M + K) ∧ ‖iteratedFDeriv ℝ 2 z x‖ ≤ C * (M + K)) ∧
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 8), 0 < x (Fin.last m) →
        ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 8), 0 < y (Fin.last m) →
          ‖iteratedFDeriv ℝ 2 z x - iteratedFDeriv ℝ 2 z y‖ ≤ C * (M + K) * ‖x - y‖ ^ α := by
  obtain ⟨Cχ, hCχ, hχ⟩ := exists_flatCutoff_mul_bounds m hα0 hα1.le
  obtain ⟨CP, hCP, hPb⟩ := exists_flatPoissonExt_bounds m hα0 hα1
  obtain ⟨CR, hCR, hRb⟩ := exists_norm_iteratedFDeriv_obliqueRemainder_le m
  have hk1 : 0 ≤ κ ^ (α - 1) / α := div_nonneg (Real.rpow_nonneg hκ.le _) hα0.le
  have hk2 : 0 ≤ κ ^ (α - 2) / (1 - α) :=
    div_nonneg (Real.rpow_nonneg hκ.le _) (by linarith)
  have hCs : 0 ≤ CR 1 + CR 2 + CR 3 := by linarith [hCR 1, hCR 2, hCR 3]
  have hA : 0 ≤ flatA m κ 1 + flatA m κ 2 + flatA m κ 3 := by
    linarith [flatA_nonneg (m := m) hκ 1, flatA_nonneg (m := m) hκ 2, flatA_nonneg (m := m) hκ 3]
  set W : ℝ := 1 + 3 * (κ ^ (α - 1) / α) + κ ^ (α - 2) / (1 - α) with hW
  have hW1 : 1 ≤ W := by linarith
  refine ⟨(flatA m κ 1 + flatA m κ 2 + flatA m κ 3) + CP * Cχ * W +
    (CR 1 + CR 2 + CR 3) * (2 + Cχ), by positivity, ?_⟩
  intro z G ψ a M K b ha hb hκb hzc hzM hzG hGc hzh hψ hψ0 hψ1 hψα hbc
  have hK : 0 ≤ K := (abs_nonneg _).trans (hψ0 0 (mem_ball_self one_pos))
  obtain ⟨hgC, hg0, hg1, hgα⟩ := hχ ψ K hψ hψ0 hψ1 hψα
  have hV₁b := hPb _ (Cχ * K) hgC hg0 hg1 hgα
  have hV₁h := harmonicOnNhd_flatPoissonExt hgC.continuous hg0
  -- Steps 1-3: the remainder hypotheses and the bound (★).
  have hRH : RemainderHypotheses z (flatPoissonExt fun x' ↦ flatCutoff m x' * ψ x') G a b M
      (Cχ * K) :=
    { continuousOn := hzc
      abs_le := hzM
      hasFDerivAt := hzG
      continuousOn_deriv := hGc
      harmonic := hzh
      harmonic_aux := hV₁h.mono inter_subset_right
      continuousOn_aux := (continuousOn_flatPoissonExt hgC.continuous hg0).mono inter_subset_right
      abs_aux_le := fun y _ hy ↦ (hV₁b y hy).1
      norm_le_one := hb.le
      eq_zero := fun y hy hy0 ↦ by
        have hd : ‖dropLast m y‖ < 3 / 4 :=
          (norm_dropLast_le y).trans_lt (mem_ball_zero_iff.1 hy)
        have h1 := hbc (dropLast m y) (mem_ball_zero_iff.2 (by linarith))
        rw [toLp_snoc_dropLast hy0] at h1
        rw [flatPoissonExt_of_nonpos _ hy0.le, flatCutoff_eq_one hd.le, one_mul, h1, sub_self] }
  have hM : 0 ≤ M := hRH.nonneg_M
  set V₁ := flatPoissonExt fun x' ↦ flatCutoff m x' * ψ x' with hV₁_def
  set V₂ := obliqueRemainder z V₁ G a b with hV₂_def
  have hUo : IsOpen (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ∩ {y | 0 < y (Fin.last m)}) :=
    isOpen_ball.inter (isOpen_lt continuous_const continuous_apply_last)
  have hV₂h : HarmonicOnNhd V₂ (ball 0 1 ∩ {y | 0 < y (Fin.last m)}) := fun y hy ↦ by
    have hev : (a • z + (fun x ↦ fderiv ℝ z x b) - V₁) =ᶠ[𝓝 y] V₂ := by
      filter_upwards [hUo.mem_nhds hy] with x hx
      simp [V₂, obliqueRemainder, (hzG x hx.1 hx.2).fderiv]
    exact (harmonicAt_congr_nhds hev).1
      ((((hzh y hy).const_smul (c := a)).add (hzh.fderiv_apply b y hy)).sub (hV₁h y hy.2))
  have hV : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ∩ {y | 0 < y (Fin.last m)},
      a * z y + fderiv ℝ z y b = V₁ y + V₂ y := fun y hy ↦ by
    simp only [V₂, obliqueRemainder, (hzG y hy.1 hy.2).fderiv]
    ring
  have hΛ : 0 ≤ |a| * M + M + Cχ * K := by positivity
  have hQ : ∀ j : ℕ, j = 1 ∨ j = 2 ∨ j = 3 →
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 2), 0 < y (Fin.last m) →
        ‖iteratedFDeriv ℝ j V₂ y‖ ≤ (CR 1 + CR 2 + CR 3) * (|a| * M + M + Cχ * K) := by
    intro j hj y hy hyn
    refine (hRb hRH j y hy hyn).trans (mul_le_mul_of_nonneg_right ?_ hΛ)
    rcases hj with rfl | rfl | rfl <;> linarith [hCR 1, hCR 2, hCR 3]
  -- Step 4.
  obtain ⟨c1, c2, c3⟩ := flat_core (P₁ := CP * (Cχ * K)) hα0 hα1 hκ ha hb hκb hzh hzM
    hV₁h.analyticOnNhd hV₂h.analyticOnNhd hV (mul_nonneg hCP (mul_nonneg hCχ hK))
    (fun y hy ↦ (hV₁b y hy).2.1) (fun y hy ↦ (hV₁b y hy).2.2.1) (fun y hy ↦ (hV₁b y hy).2.2.2)
    (hQ 1 (by simp)) (hQ 2 (by simp)) (hQ 3 (by simp))
  obtain ⟨hL0, hLt, hLa⟩ := integral_exp_mul_bounds ha (t := 1 / 4) (by norm_num)
  set L := ∫ s in (0 : ℝ)..(1 / 4), Real.exp (a * s) with hL_def
  -- The cancellation: `|a| L ≤ 1`.
  have hQL : (CR 1 + CR 2 + CR 3) * (|a| * M + M + Cχ * K) * L ≤
      (CR 1 + CR 2 + CR 3) * (2 + Cχ) * (M + K) := by
    have h1 : |a| * L ≤ 1 := by rw [abs_of_nonpos ha]; exact hLa
    have h2 : M * (|a| * L) ≤ M := mul_le_of_le_one_right hM h1
    have h3 : (M + Cχ * K) * L ≤ (M + Cχ * K) * (1 / 4) :=
      mul_le_mul_of_nonneg_left hLt (by positivity)
    have h4 : (|a| * M + M + Cχ * K) * L ≤ (2 + Cχ) * (M + K) := by
      have e : (|a| * M + M + Cχ * K) * L = M * (|a| * L) + (M + Cχ * K) * L := by ring
      nlinarith [mul_nonneg hCχ hM]
    calc _ = (CR 1 + CR 2 + CR 3) * ((|a| * M + M + Cχ * K) * L) := by ring
      _ ≤ (CR 1 + CR 2 + CR 3) * ((2 + Cχ) * (M + K)) := mul_le_mul_of_nonneg_left h4 hCs
      _ = _ := by ring
  have hgen : ∀ X, 0 ≤ X → X ≤ W → CP * (Cχ * K) * X ≤ CP * Cχ * W * (M + K) := by
    intro X hX0 hXW
    have : K * X ≤ (M + K) * W := mul_le_mul (by linarith) hXW hX0 (by linarith)
    calc CP * (Cχ * K) * X = CP * Cχ * (K * X) := by ring
      _ ≤ CP * Cχ * ((M + K) * W) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hAj : ∀ j, flatA m κ j ≤ flatA m κ 1 + flatA m κ 2 + flatA m κ 3 →
      flatA m κ j * M ≤ (flatA m κ 1 + flatA m κ 2 + flatA m κ 3) * (M + K) := fun j hj ↦
    mul_le_mul hj (by linarith) hM hA
  have hA1 := hAj 1 (by linarith [flatA_nonneg (m := m) hκ 2, flatA_nonneg (m := m) hκ 3])
  have hA2 := hAj 2 (by linarith [flatA_nonneg (m := m) hκ 1, flatA_nonneg (m := m) hκ 3])
  have hA3 := hAj 3 (by linarith [flatA_nonneg (m := m) hκ 1, flatA_nonneg (m := m) hκ 2])
  have hCe : ((flatA m κ 1 + flatA m κ 2 + flatA m κ 3) + CP * Cχ * W +
      (CR 1 + CR 2 + CR 3) * (2 + Cχ)) * (M + K) =
      (flatA m κ 1 + flatA m κ 2 + flatA m κ 3) * (M + K) + CP * Cχ * W * (M + K) +
        (CR 1 + CR 2 + CR 3) * (2 + Cχ) * (M + K) := by ring
  refine ⟨fun x hx hxn ↦ ⟨?_, ?_⟩, fun x hx hxn y hy hyn ↦ ?_⟩
  · have hP := hgen L hL0 (by linarith)
    have e : (CP * (Cχ * K) + (CR 1 + CR 2 + CR 3) * (|a| * M + M + Cχ * K)) * L =
        CP * (Cχ * K) * L + (CR 1 + CR 2 + CR 3) * (|a| * M + M + Cχ * K) * L := by ring
    linarith [c1 x hx hxn]
  · have hP := hgen (κ ^ (α - 1) / α) hk1 (by linarith)
    have e : CP * (Cχ * K) * κ ^ (α - 1) / α = CP * (Cχ * K) * (κ ^ (α - 1) / α) := by ring
    linarith [c2 x hx hxn]
  · refine (c3 x hx hxn y hy hyn).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hP := hgen (2 * (κ ^ (α - 1) / α) + κ ^ (α - 2) / (1 - α)) (by positivity)
      (by linarith)
    have e : CP * (Cχ * K) * (2 * κ ^ (α - 1) / α + κ ^ (α - 2) / (1 - α)) =
        CP * (Cχ * K) * (2 * (κ ^ (α - 1) / α) + κ ^ (α - 2) / (1 - α)) := by ring
    linarith

end ReactionDiffusionLib.ObliqueProblem
