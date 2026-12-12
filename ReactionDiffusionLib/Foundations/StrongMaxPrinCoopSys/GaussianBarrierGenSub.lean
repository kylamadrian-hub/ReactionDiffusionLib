/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.StrongMaxPrinCoopSys.GaussianBarrierSolution
public import ReactionDiffusionLib.Foundations.ComPrinSuperSub.C21FrechetDiff
public import ReactionDiffusionLib.Foundations.ComPrinSuperSub.MinMaxGenSuperSub

/-!
# The Gaussian barrier as a generalized subsolution

For the operator `𝓛[z] = z_t − z_xx − β z_x + K z` of the comparison library (with
`b ≡ β`, `f(p, z) = −K z`), the barrier `gaussBarrier` is a classical solution on `{t > t₁}` when
`s₀ > 0` (`gaussBarrier_isClassicalSub`), so `max(gaussBarrier, 0)` is a generalized subsolution
there (`isGenSub_max_gaussBarrier_zero`). We also record its continuity, the bound
`gaussBarrier ≤ ε` for `t ≥ t₁`, and its sign at `t = t₁`.
-/

public section

namespace ReactionDiffusionLib.MaxPrin

open Set Real Comparison

variable {s₀ ε κ K β t₁ x₁ : ℝ}

theorem continuousAt_gaussBarrier {p : ℝ × ℝ} (hS : 0 < p.1 - t₁ + s₀) :
    ContinuousAt (gaussBarrier s₀ ε κ K β t₁ x₁) p := by
  have h1 : p.1 - t₁ + s₀ ≠ 0 := hS.ne'
  have h4 : 4 * (p.1 - t₁ + s₀) ≠ 0 := by positivity
  unfold gaussBarrier gaussExponent
  fun_prop (disch := assumption)

private theorem gbT_continuousAt {p : ℝ × ℝ} (hS : 0 < p.1 - t₁ + s₀) :
    ContinuousAt (gaussBarrierT s₀ ε κ K β t₁ x₁) p := by
  have h1 : p.1 - t₁ + s₀ ≠ 0 := hS.ne'
  have h2 : 2 * (p.1 - t₁ + s₀) ≠ 0 := by positivity
  have h4 : 4 * (p.1 - t₁ + s₀) ≠ 0 := by positivity
  have h4' : 4 * (p.1 - t₁ + s₀) ^ 2 ≠ 0 := by positivity
  unfold gaussBarrierT gaussExponent
  fun_prop (disch := assumption)

private theorem gbX_continuousAt {p : ℝ × ℝ} (hS : 0 < p.1 - t₁ + s₀) :
    ContinuousAt (gaussBarrierX s₀ ε K β t₁ x₁) p := by
  have h1 : p.1 - t₁ + s₀ ≠ 0 := hS.ne'
  have h2 : 2 * (p.1 - t₁ + s₀) ≠ 0 := by positivity
  have h4 : 4 * (p.1 - t₁ + s₀) ≠ 0 := by positivity
  unfold gaussBarrierX gaussExponent
  fun_prop (disch := assumption)

private theorem gbXX_continuousAt {p : ℝ × ℝ} (hS : 0 < p.1 - t₁ + s₀) :
    ContinuousAt (gaussBarrierXX s₀ ε K β t₁ x₁) p := by
  have h1 : p.1 - t₁ + s₀ ≠ 0 := hS.ne'
  have h2 : 2 * (p.1 - t₁ + s₀) ≠ 0 := by positivity
  have h4 : 4 * (p.1 - t₁ + s₀) ≠ 0 := by positivity
  have h4' : 4 * (p.1 - t₁ + s₀) ^ 2 ≠ 0 := by positivity
  unfold gaussBarrierXX gaussExponent
  fun_prop (disch := assumption)

theorem pos_of_mem {p : ℝ × ℝ} (hs₀ : 0 < s₀) (hp : p ∈ Ici t₁ ×ˢ (univ : Set ℝ)) :
    0 < p.1 - t₁ + s₀ := by
  have : t₁ ≤ p.1 := hp.1
  linarith

/-- `C^{2,1}` on `{t > t₁}`. -/
private theorem gb_hasC21 (hs₀ : 0 < s₀) :
    HasC21 (gaussBarrier s₀ ε κ K β t₁ x₁) (gaussBarrierT s₀ ε κ K β t₁ x₁)
    (gaussBarrierX s₀ ε K β t₁ x₁)
      (gaussBarrierXX s₀ ε K β t₁ x₁) (Ioi t₁ ×ˢ univ) := by
  have hS : ∀ p ∈ Ioi t₁ ×ˢ (univ : Set ℝ), 0 < p.1 - t₁ + s₀ := fun p hp =>
    pos_of_mem hs₀ ⟨le_of_lt hp.1, trivial⟩
  exact ⟨fun p hp => hasDerivAt_gaussBarrier_t (hS p hp), fun p hp =>
      hasDerivAt_gaussBarrier_x (hS p hp), fun p hp => hasDerivAt_gaussBarrierX_x (hS p hp),
    fun p hp => (gbT_continuousAt (hS p hp)).continuousWithinAt,
    fun p hp => (gbX_continuousAt (hS p hp)).continuousWithinAt,
    fun p hp => (gbXX_continuousAt (hS p hp)).continuousWithinAt⟩

/-- The barrier is a classical subsolution (indeed a solution) on `{t > t₁}`. -/
theorem gaussBarrier_isClassicalSub (hs₀ : 0 < s₀) :
    IsClassicalSub (fun _ => β) (fun _ z => -(K * z)) (gaussBarrier s₀ ε κ K β t₁ x₁)
      (Ioi t₁ ×ˢ univ) := by
  refine ⟨_, _, _, gb_hasC21 hs₀, fun p hp => ?_⟩
  unfold parabolicOp
  rw [gaussBarrier_eq p (pos_of_mem hs₀ ⟨le_of_lt hp.1, trivial⟩)]

theorem zero_classicalSub :
    IsClassicalSub (fun _ => β) (fun _ z => -(K * z)) (fun _ => (0 : ℝ))
      (Ioi t₁ ×ˢ univ) := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, ⟨fun p _ => hasDerivAt_const _ _,
    fun p _ => hasDerivAt_const _ _, fun p _ => hasDerivAt_const _ _,
    continuousOn_const, continuousOn_const, continuousOn_const⟩, fun p _ => ?_⟩
  unfold parabolicOp; simp

/-- `max(gaussBarrier, 0)` is a generalized subsolution on `{t > t₁}`. -/
theorem isGenSub_max_gaussBarrier_zero (hs₀ : 0 < s₀) :
    IsGenSub (fun _ => β) (fun _ z => -(K * z)) (fun p => max (gaussBarrier s₀ ε κ K β t₁ x₁ p) 0)
      (Ioi t₁ ×ˢ univ) :=
  isGenSub_max (isGenSub_of_isClassicalSub (isOpen_Ioi.prod isOpen_univ)
      (gaussBarrier_isClassicalSub hs₀))
    (isGenSub_of_isClassicalSub (isOpen_Ioi.prod isOpen_univ) zero_classicalSub)

theorem continuousOn_max_gaussBarrier_zero (hs₀ : 0 < s₀) (T : ℝ) :
    ContinuousOn (fun p => max (gaussBarrier s₀ ε κ K β t₁ x₁ p) 0) (Icc t₁ T ×ˢ univ) := by
  intro p hp
  have hS := pos_of_mem (t₁ := t₁) hs₀ ⟨hp.1.1, trivial⟩
  have h : ContinuousAt (fun p => max (gaussBarrier s₀ ε κ K β t₁ x₁ p) 0) p :=
    Filter.Tendsto.max (continuousAt_gaussBarrier hS) continuousAt_const
  exact h.continuousWithinAt

/-- `gaussBarrier ≤ ε` for `t ≥ t₁`, when `0 ≤ ε`, `0 ≤ K`, `0 ≤ κ`. -/
theorem gaussBarrier_le (hs₀ : 0 < s₀) (hε : 0 ≤ ε) (hK : 0 ≤ K) (hκ : 0 ≤ κ) {p : ℝ × ℝ}
    (hp : t₁ ≤ p.1) : gaussBarrier s₀ ε κ K β t₁ x₁ p ≤ ε := by
  have hS : s₀ ≤ p.1 - t₁ + s₀ := by linarith
  have hS0 : 0 < p.1 - t₁ + s₀ := by linarith
  have hφ : gaussExponent s₀ β t₁ x₁ p ≤ 0 := by
    unfold gaussExponent
    have h1 : 0 ≤ (p.2 - x₁ + β * (p.1 - t₁)) ^ 2 / (4 * (p.1 - t₁ + s₀)) := by positivity
    have h2 : log s₀ ≤ log (p.1 - t₁ + s₀) := log_le_log hs₀ hS
    linarith
  have hE : exp (gaussExponent s₀ β t₁ x₁ p) ≤ 1 := exp_le_one_iff.2 hφ
  have he : exp (-(K * (p.1 - t₁))) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  have he0 := (exp_pos (-(K * (p.1 - t₁)))).le
  unfold gaussBarrier
  calc ε * exp (-(K * (p.1 - t₁))) * (exp (gaussExponent s₀ β t₁ x₁ p) - κ)
      ≤ ε * exp (-(K * (p.1 - t₁))) * 1 := by
        apply mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hε he0)
    _ ≤ ε * 1 * 1 := by gcongr
    _ = ε := by ring

/-- At `t = t₁` the barrier is `≤ 0` where `(x − x₁)² ≥ −4 s₀ log κ`. -/
theorem gaussBarrier_init_nonpos (hs₀ : 0 < s₀) (hε : 0 ≤ ε) (hκ : 0 < κ) {x : ℝ}
    (hx : -(4 * s₀ * log κ) ≤ (x - x₁) ^ 2) : gaussBarrier s₀ ε κ K β t₁ x₁ (t₁, x) ≤ 0 := by
  have hφ : gaussExponent s₀ β t₁ x₁ (t₁, x) = -((x - x₁) ^ 2 / (4 * s₀)) := by
    unfold gaussExponent; simp
  have hle : exp (gaussExponent s₀ β t₁ x₁ (t₁, x)) ≤ κ := by
    rw [hφ, ← exp_log hκ]
    apply exp_le_exp.2
    rw [neg_le, le_div_iff₀ (by positivity)]
    linarith
  unfold gaussBarrier
  apply mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hε (exp_pos _).le)
  linarith

end ReactionDiffusionLib.MaxPrin
