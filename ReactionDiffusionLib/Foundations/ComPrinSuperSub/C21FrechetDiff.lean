/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.ComPrinSuperSub.GenSuperSubDefs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Order.CompletePartialOrder

/-!
# `C^{2,1}` functions are Fréchet differentiable; Lemma 2(a)

The core lemma `HasC21.hasFDerivAt`: if `w_t` exists at `p` and `w_x`
exists near `p` and is continuous at `p`, then `w` is Fréchet differentiable at `p` with
derivative `(h, k) ↦ w_t(p) h + w_x(p) k`. Proof: mean value theorem in `x`, then the
time derivative at `p`.
-/

public section

namespace ReactionDiffusionLib.Comparison

open Set Filter Topology

theorem HasC21.hasFDerivAt {w wt wx wxx : ℝ × ℝ → ℝ} {O : Set (ℝ × ℝ)}
    (hw : HasC21 w wt wx wxx O) (hO : IsOpen O) {p : ℝ × ℝ} (hp : p ∈ O) :
    HasFDerivAt w
      (wt p • ContinuousLinearMap.fst ℝ ℝ ℝ + wx p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  obtain ⟨t, x⟩ := p
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hwx : ContinuousAt wx (t, x) := hw.continuousOn_x.continuousAt (hO.mem_nhds hp)
  have E1 : ∀ᶠ q in 𝓝 (t, x), q ∈ O ∧ |wx q - wx (t, x)| ≤ ε / 2 := by
    filter_upwards [hO.mem_nhds hp, (Metric.tendsto_nhds.mp hwx) _ hε2] with q hq h2
    exact ⟨hq, by rw [← Real.dist_eq]; exact h2.le⟩
  obtain ⟨δ, hδ, hδO⟩ := Metric.eventually_nhds_iff.mp E1
  have E2 := (hw.hasDerivAt_t (t, x) hp).isLittleO.def hε2
  have E2' := (continuous_fst.tendsto (t, x)).eventually E2
  filter_upwards [Metric.ball_mem_nhds (t, x) hδ, E2'] with q hq hq2
  obtain ⟨s, y⟩ := q
  have hq' : dist (s, y) (t, x) < δ := hq
  rw [Prod.dist_eq] at hq'
  have h1 : dist s t < δ := lt_of_le_of_lt (le_max_left _ _) hq'
  have h2 : dist y x < δ := lt_of_le_of_lt (le_max_right _ _) hq'
  have hball : ∀ z ∈ Metric.ball x δ, (s, z) ∈ O ∧ |wx (s, z) - wx (t, x)| ≤ ε / 2 := by
    intro z hz
    apply hδO
    rw [Prod.dist_eq]
    exact max_lt h1 hz
  -- mean value theorem in the space variable, at time `s`
  have hmvt : ‖(fun z => w (s, z) - wx (t, x) * z) y - (fun z => w (s, z) - wx (t, x) * z) x‖
      ≤ ε / 2 * ‖y - x‖ := by
    refine (convex_ball x δ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun z => w (s, z) - wx (t, x) * z)
      (f' := fun z => wx (s, z) - wx (t, x)) (fun z hz => ?_) (fun z hz => ?_)
      (Metric.mem_ball_self hδ) h2
    · have h' := (hw.hasDerivAt_x (s, z) (hball z hz).1).sub
        ((hasDerivAt_id' z).const_mul (wx (t, x)))
      rw [mul_one] at h'
      exact h'.hasDerivWithinAt
    · rw [Real.norm_eq_abs]; exact (hball z hz).2
  dsimp only at hmvt hq2
  have hL : (wt (t, x) • ContinuousLinearMap.fst ℝ ℝ ℝ + wx (t, x) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((s, y) - (t, x)) = wt (t, x) * (s - t) + wx (t, x) * (y - x) := by
    simp [smul_eq_mul]
  have n1 : |s - t| ≤ ‖(s, y) - (t, x)‖ := norm_fst_le ((s, y) - (t, x))
  have n2 : |y - x| ≤ ‖(s, y) - (t, x)‖ := norm_snd_le ((s, y) - (t, x))
  rw [hL, Real.norm_eq_abs]
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at hq2
  have key : w (s, y) - w (t, x) - (wt (t, x) * (s - t) + wx (t, x) * (y - x)) =
      (w (s, y) - wx (t, x) * y - (w (s, x) - wx (t, x) * x)) +
        (w (s, x) - w (t, x) - (s - t) * wt (t, x)) := by ring
  rw [key]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ ε / 2 * |y - x| + ε / 2 * |s - t| := add_le_add hmvt hq2
    _ ≤ ε / 2 * ‖(s, y) - (t, x)‖ + ε / 2 * ‖(s, y) - (t, x)‖ := by gcongr
    _ = ε * ‖(s, y) - (t, x)‖ := by ring

theorem HasC21.continuousOn {w wt wx wxx : ℝ × ℝ → ℝ} {O : Set (ℝ × ℝ)}
    (hw : HasC21 w wt wx wxx O) (hO : IsOpen O) : ContinuousOn w O := fun _ hp =>
  (hw.hasFDerivAt hO hp).continuousAt.continuousWithinAt

/-! ## Lemma 2(a) -/

theorem isGenSub_of_isClassicalSub {b : ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ → ℝ}
    {u : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hu : IsClassicalSub b f u U) :
    IsGenSub b f u U := by
  obtain ⟨wt, wx, wxx, hc, hop⟩ := hu
  exact ⟨hc.continuousOn hU, fun p hp =>
    ⟨U, hU, hp, subset_rfl, u, wt, wx, wxx, hc, fun _ _ => le_rfl, rfl, hop p hp⟩⟩

theorem isGenSuper_of_isClassicalSuper {b : ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ → ℝ}
    {v : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hv : IsClassicalSuper b f v U) :
    IsGenSuper b f v U := by
  obtain ⟨wt, wx, wxx, hc, hop⟩ := hv
  exact ⟨hc.continuousOn hU, fun p hp =>
    ⟨U, hU, hp, subset_rfl, v, wt, wx, wxx, hc, fun _ _ => le_rfl, rfl, hop p hp⟩⟩

end ReactionDiffusionLib.Comparison

end
