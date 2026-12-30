/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Viscosity.IsSpeedVISolution
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The two halves of `IsSpeedVISolution` and the basic testing lemmas

Internal lemmas for Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a
competition–diffusion model with three species* (arXiv:1910.04217v2), Definition 2.1, p. 12.

* `IsSpeedSub`, `IsSpeedSuper`: the sub- and super-solution conjuncts of
  `ReactionDiffusionLib.Viscosity.IsSpeedVISolution`; `isSpeedVISolution_iff` (`Iff.rfl`);
* `IsSpeedSub.test`, `IsSpeedSuper.test`: non-strict local extrema suffice;
* `IsSpeedSub.le_max_add_mul_abs`: the local Lipschitz bound of a sub-solution (coercivity of
  the Hamiltonian, as in Ishii's lecture notes, Proposition 1.14, cited in III, p. 21);
* `le_liminf_of_abs_le`, `liminf_le_of_abs_le`: bounds for `liminf` of a locally bounded `R`.
-/

@[expose] public section

namespace LiuLiuLam.Internal

open Filter Topology Set

/-- The sub-solution conjunct of `IsSpeedVISolution` (Definition 2.1, p. 12). -/
def IsSpeedSub (d : ℝ) (R : ℝ → ℝ) (Ω : Set ℝ) (ρ : ℝ → ℝ) : Prop :=
  UpperSemicontinuousOn ρ Ω ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → ∀ s₀ ∈ Ω,
      (∃ δ > (0 : ℝ), ∀ s ∈ Ω, |s - s₀| < δ → s ≠ s₀ → ρ s - φ s < ρ s₀ - φ s₀) →
      0 < ρ s₀ →
      ρ s₀ - s₀ * deriv φ s₀ + d * deriv φ s₀ ^ 2 + liminf R (𝓝 s₀) ≤ 0

/-- The super-solution conjunct of `IsSpeedVISolution` (Definition 2.1, p. 12). -/
def IsSpeedSuper (d : ℝ) (R : ℝ → ℝ) (Ω : Set ℝ) (ρ : ℝ → ℝ) : Prop :=
  LowerSemicontinuousOn ρ Ω ∧ (∀ s ∈ Ω, 0 ≤ ρ s) ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → ∀ s₀ ∈ Ω,
      (∃ δ > (0 : ℝ), ∀ s ∈ Ω, |s - s₀| < δ → s ≠ s₀ → ρ s₀ - φ s₀ < ρ s - φ s) →
      0 ≤ ρ s₀ - s₀ * deriv φ s₀ + d * deriv φ s₀ ^ 2 + limsup R (𝓝 s₀)

/-- `R` is bounded near every point of `Ω` (first conjunct of `IsSpeedVISolution`). -/
abbrev LocBdd (R : ℝ → ℝ) (Ω : Set ℝ) : Prop :=
  ∀ s₀ ∈ Ω, ∃ M : ℝ, ∀ᶠ s in 𝓝 s₀, |R s| ≤ M

theorem isSpeedVISolution_iff {d : ℝ} {R : ℝ → ℝ} {Ω : Set ℝ} {ρ : ℝ → ℝ} :
    ReactionDiffusionLib.Viscosity.IsSpeedVISolution d R Ω ρ ↔
      LocBdd R Ω ∧ IsSpeedSuper d R Ω ρ ∧ IsSpeedSub d R Ω ρ :=
  Iff.rfl

variable {d : ℝ} {R : ℝ → ℝ} {Ω : Set ℝ} {ρ φ : ℝ → ℝ} {s₀ : ℝ}

/-- Adding `(s - s₀)²` does not change the derivative at `s₀`. -/
theorem deriv_add_sq_sub (hφ : ContDiff ℝ 1 φ) (s₀ : ℝ) (c : ℝ) :
    deriv (fun s => φ s + c * (s - s₀) ^ 2) s₀ = deriv φ s₀ := by
  have h1 : HasDerivAt φ (deriv φ s₀) s₀ :=
    ((hφ.differentiable one_ne_zero) s₀).hasDerivAt
  have h2 : HasDerivAt (fun s => c * (s - s₀) ^ 2) (c * (2 * (s₀ - s₀))) s₀ := by
    have := ((hasDerivAt_id s₀).sub_const s₀).pow 2
    simpa using this.const_mul c
  have h3 : HasDerivAt (fun s => φ s + c * (s - s₀) ^ 2) (deriv φ s₀ + c * (2 * (s₀ - s₀))) s₀ :=
    h1.add h2
  rw [h3.deriv]; ring

theorem contDiff_add_sq_sub (hφ : ContDiff ℝ 1 φ) (s₀ c : ℝ) :
    ContDiff ℝ 1 (fun s => φ s + c * (s - s₀) ^ 2) := by
  fun_prop

/-- **Non-strict local maxima suffice** in the sub-solution test. -/
theorem IsSpeedSub.test (h : IsSpeedSub d R Ω ρ) (hφ : ContDiff ℝ 1 φ)
    (hs₀ : s₀ ∈ Ω) (hmax : ∀ᶠ s in 𝓝 s₀, ρ s - φ s ≤ ρ s₀ - φ s₀) (hpos : 0 < ρ s₀) :
    ρ s₀ - s₀ * deriv φ s₀ + d * deriv φ s₀ ^ 2 + liminf R (𝓝 s₀) ≤ 0 := by
  have key := h.2 (fun s => φ s + 1 * (s - s₀) ^ 2) (contDiff_add_sq_sub hφ s₀ 1) s₀ hs₀ ?_ hpos
  · rw [deriv_add_sq_sub hφ s₀ 1] at key; exact key
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hmax
  refine ⟨δ, hδ, fun s _ hs hne => ?_⟩
  have h1 := hball (by rwa [Real.dist_eq])
  have h2 : 0 < (s - s₀) ^ 2 := by positivity [sub_ne_zero.2 hne]
  simp only [one_mul, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero]
  linarith

/-- **Non-strict local minima suffice** in the super-solution test. -/
theorem IsSpeedSuper.test (h : IsSpeedSuper d R Ω ρ) (hφ : ContDiff ℝ 1 φ)
    (hs₀ : s₀ ∈ Ω) (hmin : ∀ᶠ s in 𝓝 s₀, ρ s₀ - φ s₀ ≤ ρ s - φ s) :
    0 ≤ ρ s₀ - s₀ * deriv φ s₀ + d * deriv φ s₀ ^ 2 + limsup R (𝓝 s₀) := by
  have key := h.2.2 (fun s => φ s + (-1) * (s - s₀) ^ 2) (contDiff_add_sq_sub hφ s₀ (-1)) s₀
    hs₀ ?_
  · rw [deriv_add_sq_sub hφ s₀ (-1)] at key; exact key
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hmin
  refine ⟨δ, hδ, fun s _ hs hne => ?_⟩
  have h1 := hball (by rwa [Real.dist_eq])
  have h2 : 0 < (s - s₀) ^ 2 := by positivity [sub_ne_zero.2 hne]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero]
  linarith

/-- A lower bound for `liminf` from an eventual lower bound and an eventual bound on `|R|`. -/
theorem le_liminf_of_abs_le {l : Filter ℝ} [l.NeBot] {M a : ℝ} (hM : ∀ᶠ s in l, |R s| ≤ M)
    (ha : ∀ᶠ s in l, a ≤ R s) : a ≤ liminf R l :=
  le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le l
    (hM.mono fun _ h => (le_abs_self _).trans h)) ha

/-- An upper bound for `liminf` from an eventual upper bound and an eventual bound on `|R|`. -/
theorem liminf_le_of_abs_le {l : Filter ℝ} [l.NeBot] {M a : ℝ} (hM : ∀ᶠ s in l, |R s| ≤ M)
    (ha : ∀ᶠ s in l, R s ≤ a) : liminf R l ≤ a :=
  liminf_le_of_le (isBoundedUnder_of_eventually_ge
    (hM.mono fun _ h => neg_le_of_abs_le h)) fun _ hb => by
      obtain ⟨s, hs1, hs2⟩ := (hb.and ha).exists
      exact hs1.trans hs2

/-- **Local Lipschitz bound**. If `ρ ≤ S` and `liminf R ≥ -M` on `[x - r, x + r] ⊆ Ω`,
`S ≤ K r` and `d K² > (|x| + r) K + M`, then `ρ s ≤ max (ρ x) 0 + K |s - x|` there. -/
theorem IsSpeedSub.le_max_add_mul_abs (h : IsSpeedSub d R Ω ρ) {x r K M S : ℝ} (hr : 0 ≤ r)
    (hK0 : 0 < K) (hball : Icc (x - r) (x + r) ⊆ Ω) (hS : ∀ s ∈ Icc (x - r) (x + r), ρ s ≤ S)
    (hM : ∀ s ∈ Ioo (x - r) (x + r), -M ≤ liminf R (𝓝 s)) (hKS : S ≤ K * r)
    (hK : (|x| + r) * K + M < d * K ^ 2) :
    ∀ s ∈ Icc (x - r) (x + r), ρ s ≤ max (ρ x) 0 + K * |s - x| := by
  set f : ℝ → ℝ := fun s => max (ρ s) 0 + -(K * |s - x|) with hf
  have hxI : x ∈ Icc (x - r) (x + r) := ⟨by linarith, by linarith⟩
  have husc : UpperSemicontinuousOn f (Icc (x - r) (x + r)) :=
    ((h.1.mono hball).sup upperSemicontinuousOn_const).add
      (by fun_prop : Continuous fun s => -(K * |s - x|)).continuousOn.upperSemicontinuousOn
  obtain ⟨s₁, hs₁, hmax⟩ := husc.exists_isMaxOn ⟨x, hxI⟩ isCompact_Icc
  have hfx : f x = max (ρ x) 0 := by simp [hf]
  suffices hle : f s₁ ≤ max (ρ x) 0 by
    intro s hs
    have := (hmax hs).trans hle
    simp only [hf] at this
    linarith [le_max_left (ρ s) 0]
  by_contra hlt
  push Not at hlt
  have hpos0 : 0 ≤ max (ρ x) 0 := le_max_right _ _
  have habs0 : 0 ≤ K * |s₁ - x| := by positivity
  have hρ₁ : 0 < ρ s₁ := by
    by_contra hn; push Not at hn
    simp only [hf, max_eq_right hn] at hlt
    linarith
  have hfs₁ : f s₁ = ρ s₁ - K * |s₁ - x| := by
    simp only [hf, max_eq_left hρ₁.le]; ring
  have hlt' : K * |s₁ - x| < ρ s₁ := by linarith
  have hin : |s₁ - x| < r := by
    have := (hS s₁ hs₁)
    by_contra hn; push Not at hn
    nlinarith
  have hs₁I : s₁ ∈ Ioo (x - r) (x + r) := by
    rw [abs_lt] at hin; constructor <;> linarith
  have hne : s₁ ≠ x := by
    rintro rfl; rw [hfx] at hlt; exact lt_irrefl _ hlt
  have hMs := hM s₁ hs₁I
  have hs₁abs : |s₁| ≤ |x| + r := by
    have := abs_sub_abs_le_abs_sub s₁ x; linarith
  rcases lt_or_gt_of_ne hne with hlt₁ | hgt₁
  · -- `s₁ < x`: test with `φ s = -K s`
    have hloc : ∀ᶠ s in 𝓝 s₁, ρ s - (-K * s) ≤ ρ s₁ - (-K * s₁) := by
      have hnb : Ioo (x - r) x ∈ 𝓝 s₁ := Ioo_mem_nhds hs₁I.1 hlt₁
      filter_upwards [hnb] with s hs
      have hsI : s ∈ Icc (x - r) (x + r) := ⟨hs.1.le, by linarith [hs.2]⟩
      have h1 := hmax hsI
      simp only [hf, mem_ofPred_eq] at h1
      rw [abs_of_neg (by linarith [hs.2] : s - x < 0)] at h1
      rw [abs_of_neg (by linarith : s₁ - x < 0)] at h1
      have h2 : ρ s ≤ max (ρ s) 0 := le_max_left _ _
      rw [max_eq_left hρ₁.le] at h1
      nlinarith
    have hd : deriv (fun s => -K * s) s₁ = -K := by
      simp
    have key := h.test (by fun_prop) (hball hs₁) hloc hρ₁
    rw [hd] at key
    have : -s₁ ≤ |x| + r := by have := neg_abs_le s₁; linarith
    nlinarith
  · -- `x < s₁`: test with `φ s = K s`
    have hloc : ∀ᶠ s in 𝓝 s₁, ρ s - (K * s) ≤ ρ s₁ - (K * s₁) := by
      have hnb : Ioo x (x + r) ∈ 𝓝 s₁ := Ioo_mem_nhds hgt₁ hs₁I.2
      filter_upwards [hnb] with s hs
      have hsI : s ∈ Icc (x - r) (x + r) := ⟨by linarith [hs.1], hs.2.le⟩
      have h1 := hmax hsI
      simp only [hf, mem_ofPred_eq] at h1
      rw [abs_of_pos (by linarith [hs.1] : 0 < s - x)] at h1
      rw [abs_of_pos (by linarith : 0 < s₁ - x)] at h1
      have h2 : ρ s ≤ max (ρ s) 0 := le_max_left _ _
      rw [max_eq_left hρ₁.le] at h1
      nlinarith
    have hd : deriv (fun s => K * s) s₁ = K := by
      simp
    have key := h.test (by fun_prop) (hball hs₁) hloc hρ₁
    rw [hd] at key
    have : s₁ ≤ |x| + r := (le_abs_self s₁).trans hs₁abs
    nlinarith

end LiuLiuLam.Internal
