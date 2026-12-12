/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.MildSolutionIsStrongW21
public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.MildClassToIsMildSolution

/-!
# The strong solution class `IsCauchySol`

For `n_t − n_xx = n(g(x − s(t)) − n)`, `n(0) = n₀`:

* `IsCauchySol g s n₀ n`: on every quadrant `{t > t₀ > 0, x > X}`, `n ∈ W^{2,1}_{p,loc}` with
  the equation a.e.; `0 ≤ n ≤ 1` for `t > 0`; and the Duhamel formula;
* `cauchy_continuousOn`: such a solution is continuous on `(0, ∞) × ℝ`;
* `isCauchySol_of_unit`: an `IsShiftSolution` with `0 ≤ g ≤ 1`, `0 ≤ n₀ ≤ 1` and a shift `s`
  that is `C¹` on `t > 0` with derivative Lipschitz on every `(0, b]` is in `IsCauchySol`
  (mild solutions are strong, `cauchy_hasW21pDerivs`);
* `hasDerivAt_shiftS`, `lipschitzOn_shiftS'`, `continuousOn_shiftS`: the shift
  `s(t) = 𝔰t − η ln(1+t)` has this regularity.
-/

public section

namespace ReactionDiffusionLib.Cauchy

open Set Filter Topology MeasureTheory

/-- **The strong solution class** of `n_t − n_xx = n(g(x − s(t)) − n)`, `n(0) = n₀`. -/
structure IsCauchySol (g s n₀ : ℝ → ℝ) (n : ℝ × ℝ → ℝ) : Prop where
  /-- On every quadrant `{t > t₀ > 0, x > X}`, `n ∈ W^{2,1}_{p,loc}` and the equation holds a.e. -/
  strong : ∀ X t₀ : ℝ, 0 < t₀ → ∃ vt vy vyy : ℝ × ℝ → ℝ,
    HasW21pDerivs (fun q => n (q.1, X + q.2)) vt vy vyy t₀ ∧
    ∀ᵐ q ∂(volume.restrict (quadrant t₀)),
      vt q - vyy q = n (q.1, X + q.2) * (g (X + q.2 - s q.1) - n (q.1, X + q.2))
  /-- `0 ≤ n` for `t > 0`. -/
  nonneg : ∀ t x, 0 < t → 0 ≤ n (t, x)
  /-- `n ≤ 1` for `t > 0`. -/
  le_one : ∀ t x, 0 < t → n (t, x) ≤ 1
  /-- The Duhamel formula. -/
  duhamel : ∀ t x, 0 < t →
    n (t, x) = (∫ z, heatKernel t (x - z) * n₀ z) +
      ∫ τ in (0 : ℝ)..t, ∫ z, heatKernel (t - τ) (x - z) * (n (τ, z) * (g (z - s τ) - n (τ, z)))

/-- The derivative of the shift `s(t) = 𝔰t − η ln(1+t)`. -/
@[expose] noncomputable def shiftS' (𝔰 η t : ℝ) : ℝ := 𝔰 - η / (1 + t)

/-- The shift `s(t) = 𝔰t − η ln(1+t)` is differentiable for `t > 0`. -/
theorem hasDerivAt_shiftS (𝔰 η : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (shiftS 𝔰 η) (shiftS' 𝔰 η t) t := by
  have h1 : (0 : ℝ) < 1 + t := by linarith
  have hlog := ((hasDerivAt_id t).const_add 1).log h1.ne'
  have := ((hasDerivAt_id t).const_mul 𝔰).sub (hlog.const_mul η)
  unfold shiftS shiftS'
  convert this using 1
  · funext x; simp
  · simp; ring

/-- The derivative of the shift is Lipschitz on every `(0, b]`. -/
theorem lipschitzOn_shiftS' (𝔰 η b : ℝ) :
    ∃ L : NNReal, LipschitzOnWith L (shiftS' 𝔰 η) (Ioc 0 b) := by
  refine ⟨⟨|η|, abs_nonneg _⟩, LipschitzOnWith.of_dist_le_mul fun t ht t' ht' => ?_⟩
  have h1 : (0 : ℝ) < 1 + t := by linarith [ht.1]
  have h2 : (0 : ℝ) < 1 + t' := by linarith [ht'.1]
  rw [Real.dist_eq, Real.dist_eq]
  change |shiftS' 𝔰 η t - shiftS' 𝔰 η t'| ≤ |η| * |t - t'|
  unfold shiftS'
  have e : 𝔰 - η / (1 + t) - (𝔰 - η / (1 + t')) = η * (t - t') / ((1 + t) * (1 + t')) := by
    field_simp; ring
  rw [e, abs_div, abs_mul, abs_of_pos (mul_pos h1 h2)]
  rw [div_le_iff₀ (mul_pos h1 h2)]
  have hp : 1 ≤ (1 + t) * (1 + t') := by nlinarith [ht.1, ht'.1]
  have := mul_nonneg (abs_nonneg η) (abs_nonneg (t - t'))
  nlinarith

/-- A strong solution is continuous on `(0, ∞) × ℝ` (from `strong`, which gives continuity on
every closed quadrant). -/
theorem cauchy_continuousOn {g s n₀ : ℝ → ℝ} {n : ℝ × ℝ → ℝ}
    (hn : IsCauchySol g s n₀ n) : ContinuousOn n (Ioi 0 ×ˢ univ) := by
  rintro ⟨t, x⟩ ⟨ht, -⟩
  have ht' : (0 : ℝ) < t := ht
  obtain ⟨vt, vy, vyy, hW, -⟩ := hn.strong (x - 1) (t / 2) (by positivity)
  have hmem : Ici (t / 2) ×ˢ Ici (0 : ℝ) ∈ 𝓝 ((t, 1) : ℝ × ℝ) :=
    prod_mem_nhds (Ici_mem_nhds (by linarith)) (Ici_mem_nhds one_pos)
  have hca : ContinuousAt (fun q : ℝ × ℝ => n (q.1, x - 1 + q.2)) (t, 1) :=
    hW.continuousOn.continuousAt hmem
  have hφ : ContinuousAt (fun q : ℝ × ℝ => (q.1, q.2 - (x - 1))) (t, x) := by fun_prop
  have h := hca.comp_of_eq hφ (by simp)
  have heq : (fun q : ℝ × ℝ => n (q.1, x - 1 + q.2)) ∘ (fun q : ℝ × ℝ => (q.1, q.2 - (x - 1)))
      = n := by
    funext q; simp
  rw [heq] at h
  exact h.continuousWithinAt

/-- **The strong class** for environments with `0 ≤ g ≤ 1` and data with `0 ≤ n₀ ≤ 1`, from the
class `IsShiftSolution` alone. -/
theorem isCauchySol_of_unit {g s s' n₀ : ℝ → ℝ} {n : ℝ × ℝ → ℝ} (hg : Measurable g)
    (hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1) (hsm : Measurable s) (hs : ContinuousOn s (Ioi 0))
    (hsd : ∀ t, 0 < t → HasDerivAt s (s' t) t)
    (hsl : ∀ b : ℝ, ∃ L : NNReal, LipschitzOnWith L s' (Ioc 0 b))
    (hn₀ : Measurable n₀) (hn₀01 : ∀ x, 0 ≤ n₀ x ∧ n₀ x ≤ 1)
    (hn : IsShiftSolution g s n₀ n) : IsCauchySol g s n₀ n := by
  have hmild := isMildSolution_of_isMildSolBounded_one (isMildSolBounded_of_shift hg (C := 1)
    (fun y => abs_le.2 ⟨by linarith [(hg01 y).1], (hg01 y).2⟩) hsm hn₀ hn₀01
    (fun y => (hg01 y).2) hn)
  exact ⟨fun X t₀ ht₀ => cauchy_hasW21pDerivs hg hg01 hs hsd hsl hn₀ hn₀01 hmild X t₀ ht₀,
    hmild.nonneg, hmild.le_one, hmild.duhamel⟩

/-- The shift `s(t) = 𝔰t − η ln(1+t)` is continuous on `[0, ∞)`. -/
theorem continuousOn_shiftS (𝔰 η : ℝ) : ContinuousOn (shiftS 𝔰 η) (Ici 0) := by
  intro t ht
  have h1 : (1 + t) ≠ 0 := by have : (0 : ℝ) ≤ t := ht; linarith
  apply ContinuousAt.continuousWithinAt
  unfold shiftS
  exact (continuous_const.mul continuous_id).continuousAt.sub
    (continuousAt_const.mul ((continuous_const.add continuous_id).continuousAt.log h1))

end ReactionDiffusionLib.Cauchy
