/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.SpeedVIBarrier
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.SpeedVISmooth
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmCLowerN
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# The minimum of two classical sub-solutions lies below every super-solution

Internal lemmas for Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a
competition–diffusion model with three species* (arXiv:1910.04217v2), Lemma 3.9 and the
comparisons in the proofs of Propositions 3.13 and 3.16: for two `C¹` functions `f`, `g` with
`f − s f' + d f'² + R* ≤ 0` and `g − s g' + d g'² + R* ≤ 0` on `Ω` (`R*` the upper envelope of `R`),
`min(f, g)` lies below every super-solution, given the order near the end points.

The minimum has concave kinks, so it is not touched from below by `C¹` functions there. It is
replaced by the `C¹` function `smoothMin δ f g = (f + g)/2 − huber δ ((f − g)/2)`, which is a
lower barrier (convexity of `q ↦ d q²`), lies below `min(f, g)` and above `min(f, g) − δ/2`.

* `smoothMin`, `smoothMin_le_min`, `min_sub_le_smoothMin`, `hasDerivAt_smoothMin`,
  `contDiff_smoothMin`;
* `isLowerBarrier_smoothMin`, `isSlopedLowerBarrier_smoothMin`;
* `min_le_of_isSpeedSuper` (bounded interval), `min_le_of_isSpeedSuper_Ioi` (half-line, with
  the growth condition of `le_of_isSlopedLowerBarrier_of_isSpeedSuper_Ioi`);
* `IsLowerBarrier.union`: lower barriers glue over open sets.
-/

public section

namespace LiuLiuLam.Internal

open Filter Topology Set

variable {d : ℝ} {R : ℝ → ℝ} {Ω : Set ℝ} {f g ρ : ℝ → ℝ}

/-- The smoothed minimum `(f + g)/2 − huber δ ((f − g)/2)`. -/
@[expose] noncomputable def smoothMin (δ : ℝ) (f g : ℝ → ℝ) (s : ℝ) : ℝ :=
  (f s + g s) / 2 - huber δ ((f s - g s) / 2)

theorem smoothMin_le_min {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    smoothMin δ f g s ≤ min (f s) (g s) := by
  unfold smoothMin
  have := huber_ge_abs hδ ((f s - g s) / 2)
  rw [min_def]
  split_ifs with h
  · have : |(f s - g s) / 2| = (g s - f s) / 2 := by
      rw [abs_of_nonpos (by linarith)]; ring
    linarith
  · have : |(f s - g s) / 2| = (f s - g s) / 2 := abs_of_nonneg (by push Not at h; linarith)
    linarith

theorem min_sub_le_smoothMin {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    min (f s) (g s) - δ / 2 ≤ smoothMin δ f g s := by
  unfold smoothMin
  have := huber_le_abs_add hδ ((f s - g s) / 2)
  rw [min_def]
  split_ifs with h
  · have : |(f s - g s) / 2| = (g s - f s) / 2 := by
      rw [abs_of_nonpos (by linarith)]; ring
    linarith
  · have : |(f s - g s) / 2| = (f s - g s) / 2 := abs_of_nonneg (by push Not at h; linarith)
    linarith

theorem hasDerivAt_smoothMin {δ s f' g' : ℝ} (hδ : 0 < δ) (hf : HasDerivAt f f' s)
    (hg : HasDerivAt g g' s) :
    HasDerivAt (smoothMin δ f g)
      ((1 - huberDeriv δ ((f s - g s) / 2)) / 2 * f' +
        (1 + huberDeriv δ ((f s - g s) / 2)) / 2 * g') s := by
  have h1 := (hf.add hg).div_const 2
  have h2 := (hasDerivAt_huber hδ ((f s - g s) / 2)).comp s ((hf.sub hg).div_const 2)
  have h := h1.sub h2
  have e : smoothMin δ f g =
      (fun x => (f + g) x / 2) - huber δ ∘ fun x => (f - g) x / 2 := by
    funext x; rfl
  rw [e]
  convert h using 1
  ring

theorem contDiff_smoothMin {δ : ℝ} (hδ : 0 < δ) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (smoothMin δ f g) := by
  have : smoothMin δ f g =
      fun s => (f s + g s) / 2 - huber δ ((f s - g s) / 2) := rfl
  rw [this]
  exact ((hf.add hg).div_const 2).sub ((contDiff_huber hδ).comp ((hf.sub hg).div_const 2))

/-- The residual of `smoothMin` at `s` is at most `0` when both residuals are, and its slope is a
convex combination of the slopes. -/
theorem smoothMin_residual {δ s : ℝ} (hd : 0 ≤ d) (hδ : 0 < δ) (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) {R₀ : ℝ} (hfs : f s - s * deriv f s + d * deriv f s ^ 2 + R₀ ≤ 0)
    (hgs : g s - s * deriv g s + d * deriv g s ^ 2 + R₀ ≤ 0) :
    smoothMin δ f g s - s * deriv (smoothMin δ f g) s + d * deriv (smoothMin δ f g) s ^ 2 +
        R₀ ≤ 0 ∧
      min (deriv f s) (deriv g s) ≤ deriv (smoothMin δ f g) s := by
  have hfd : HasDerivAt f (deriv f s) s := (hf.differentiable one_ne_zero s).hasDerivAt
  have hgd : HasDerivAt g (deriv g s) s := (hg.differentiable one_ne_zero s).hasDerivAt
  rw [(hasDerivAt_smoothMin hδ hfd hgd).deriv]
  set x := (f s - g s) / 2 with hx
  have hmem := huberDeriv_mem hδ x
  have hres := huber_residual_nonneg hδ x
  constructor
  · have key := smooth_residual_le (s := s) (P₁ := f s) (P₂ := g s) (p₁ := deriv f s)
      (p₂ := deriv g s) (R₀ := R₀) hd hmem (by rw [← hx]; exact hres)
    have e : smoothMin δ f g s = (f s + g s) / 2 - huber δ x := rfl
    rw [e]
    have h1 : 0 ≤ (1 - huberDeriv δ x) / 2 := by linarith [hmem.2]
    have h2 : 0 ≤ (1 + huberDeriv δ x) / 2 := by linarith [hmem.1]
    have := mul_nonpos_of_nonneg_of_nonpos h1 hfs
    have := mul_nonpos_of_nonneg_of_nonpos h2 hgs
    linarith
  · have h1 : 0 ≤ (1 - huberDeriv δ x) / 2 := by linarith [hmem.2]
    have h2 : 0 ≤ (1 + huberDeriv δ x) / 2 := by linarith [hmem.1]
    have := mul_le_mul_of_nonneg_left (min_le_left (deriv f s) (deriv g s)) h1
    have := mul_le_mul_of_nonneg_left (min_le_right (deriv f s) (deriv g s)) h2
    nlinarith

/-- **The smoothed minimum of two classical sub-solutions is a lower barrier.** -/
theorem isLowerBarrier_smoothMin {δ : ℝ} (hd : 0 ≤ d) (hδ : 0 < δ) (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g)
    (hfs : ∀ s ∈ Ω, f s - s * deriv f s + d * deriv f s ^ 2 + limsup R (𝓝 s) ≤ 0)
    (hgs : ∀ s ∈ Ω, g s - s * deriv g s + d * deriv g s ^ 2 + limsup R (𝓝 s) ≤ 0) :
    IsLowerBarrier d R Ω (smoothMin δ f g) := by
  have hc := contDiff_smoothMin hδ hf hg
  refine ⟨hc.continuous.continuousOn, fun s₀ hs₀ _ => ⟨smoothMin δ f g, hc, rfl,
    Eventually.of_forall fun _ => le_rfl, ?_⟩⟩
  exact (smoothMin_residual hd hδ hf hg (hfs s₀ hs₀) (hgs s₀ hs₀)).1

/-- **Sloped version**: if both slopes are at least `m`, so is the slope of `smoothMin`. -/
theorem isSlopedLowerBarrier_smoothMin {δ m : ℝ} (hd : 0 ≤ d) (hδ : 0 < δ)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfs : ∀ s ∈ Ω, f s - s * deriv f s + d * deriv f s ^ 2 + limsup R (𝓝 s) ≤ 0)
    (hgs : ∀ s ∈ Ω, g s - s * deriv g s + d * deriv g s ^ 2 + limsup R (𝓝 s) ≤ 0)
    (hfm : ∀ s ∈ Ω, m ≤ deriv f s) (hgm : ∀ s ∈ Ω, m ≤ deriv g s) :
    IsSlopedLowerBarrier d R Ω (smoothMin δ f g) m := by
  have hc := contDiff_smoothMin hδ hf hg
  refine ⟨hc.continuous.continuousOn, fun s₀ hs₀ _ => ⟨smoothMin δ f g, hc, rfl,
    Eventually.of_forall fun _ => le_rfl, ?_, ?_⟩⟩
  · exact (le_min (hfm s₀ hs₀) (hgm s₀ hs₀)).trans
      (smoothMin_residual hd hδ hf hg (hfs s₀ hs₀) (hgs s₀ hs₀)).2
  · exact (smoothMin_residual hd hδ hf hg (hfs s₀ hs₀) (hgs s₀ hs₀)).1

/-- **Comparison of a minimum of two classical sub-solutions with a super-solution** on a
bounded interval, given the order near the end points. -/
theorem min_le_of_isSpeedSuper {a b : ℝ} (hd : 0 ≤ d) (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g)
    (hfs : ∀ s ∈ Ioo a b, f s - s * deriv f s + d * deriv f s ^ 2 + limsup R (𝓝 s) ≤ 0)
    (hgs : ∀ s ∈ Ioo a b, g s - s * deriv g s + d * deriv g s ^ 2 + limsup R (𝓝 s) ≤ 0)
    (hsup : IsSpeedSuper d R (Ioo a b) ρ)
    (ha : ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[>] a, min (f s) (g s) ≤ ρ s + ε)
    (hb : ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[<] b, min (f s) (g s) ≤ ρ s + ε) :
    ∀ s ∈ Ioo a b, min (f s) (g s) ≤ ρ s := by
  intro s hs
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  have h := le_of_isLowerBarrier_of_isSpeedSuper (isLowerBarrier_smoothMin hd hδ hf hg hfs hgs)
    hsup (fun ε hε => (ha ε hε).mono fun t ht => (smoothMin_le_min hδ t).trans ht)
    (fun ε hε => (hb ε hε).mono fun t ht => (smoothMin_le_min hδ t).trans ht) s hs
  have := min_sub_le_smoothMin (f := f) (g := g) hδ s
  linarith

/-- **Half-line version**: slopes at least `m > 0`, growth `min(f, g) − εs ≤ ρ` at infinity. -/
theorem min_le_of_isSpeedSuper_Ioi {a m : ℝ} (hd : 0 < d) (hm : 0 < m) (ha0 : 0 ≤ a)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfs : ∀ s ∈ Ioi a, f s - s * deriv f s + d * deriv f s ^ 2 + limsup R (𝓝 s) ≤ 0)
    (hgs : ∀ s ∈ Ioi a, g s - s * deriv g s + d * deriv g s ^ 2 + limsup R (𝓝 s) ≤ 0)
    (hfm : ∀ s ∈ Ioi a, m ≤ deriv f s) (hgm : ∀ s ∈ Ioi a, m ≤ deriv g s)
    (hsup : IsSpeedSuper d R (Ioi a) ρ)
    (ha : ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[>] a, min (f s) (g s) ≤ ρ s + ε)
    (hgrowth : ∀ ε > (0 : ℝ), ∀ᶠ s in atTop, min (f s) (g s) - ε * s ≤ ρ s) :
    ∀ s ∈ Ioi a, min (f s) (g s) ≤ ρ s := by
  intro s hs
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  have h := le_of_isSlopedLowerBarrier_of_isSpeedSuper_Ioi hd hm
    (isSlopedLowerBarrier_smoothMin hd.le hδ hf hg hfs hgs hfm hgm) hsup ha0
    (fun ε hε => (ha ε hε).mono fun t ht => (smoothMin_le_min hδ t).trans ht)
    (fun ε hε => (hgrowth ε hε).mono fun t ht => by
      have := smoothMin_le_min (f := f) (g := g) hδ t; linarith) s hs
  have := min_sub_le_smoothMin (f := f) (g := g) hδ s
  linarith

/-- **Lower barriers glue over open sets.** -/
theorem IsLowerBarrier.union {Ω₁ Ω₂ : Set ℝ} (h₁ : IsLowerBarrier d R Ω₁ ρ)
    (h₂ : IsLowerBarrier d R Ω₂ ρ) (ho₁ : IsOpen Ω₁) (ho₂ : IsOpen Ω₂) :
    IsLowerBarrier d R (Ω₁ ∪ Ω₂) ρ := by
  refine ⟨?_, fun s₀ hs₀ hpos => hs₀.elim (fun h => h₁.2 s₀ h hpos) (fun h => h₂.2 s₀ h hpos)⟩
  intro s hs
  rcases hs with hs | hs
  · exact ((h₁.1 s hs).continuousAt (ho₁.mem_nhds hs)).continuousWithinAt
  · exact ((h₂.1 s hs).continuousAt (ho₂.mem_nhds hs)).continuousWithinAt

end LiuLiuLam.Internal

end
