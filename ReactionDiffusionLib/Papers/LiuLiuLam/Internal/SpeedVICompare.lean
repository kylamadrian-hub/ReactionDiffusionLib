/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.SpeedVIPunctured
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Envelope bound and comparison against explicit barriers

Internal lemmas for Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a
competition–diffusion model with three species* (arXiv:1910.04217v2), Definition 2.1, p. 12.

* `IsSpeedSub.le_sq_div_sub`: at a point where a sub-solution is positive and `R ≥ m` nearby
  (off the point), `ρ s₀ ≤ s₀² / (4d) - m` (the envelope `s²/(4d) - m` of the Clairaut lines);
* `IsLowerBarrier`, `le_of_isLowerBarrier_of_isSpeedSuper`: a continuous function
  touched from below at its positive points by `C¹` functions satisfying the sub-inequality with
  `R*` lies below every super-solution, given the order near the end points;
* `IsUpperBarrier`, `le_of_isSpeedSub_of_isUpperBarrier`: dually, a nonnegative continuous function
  touched from above by `C¹` functions satisfying the super-inequality with the punctured
  envelope `liminf R (𝓝[≠] s)` lies above every sub-solution;
* `upperSemicontinuousOn_neg`, `exists_interior_max`: auxiliary facts for the comparisons.

All proofs are by testing at an interior maximum (no doubling of variables).
-/

@[expose] public section

namespace LiuLiuLam.Internal

open Filter Topology Set

variable {d : ℝ} {R : ℝ → ℝ} {Ω : Set ℝ} {ρ φ : ℝ → ℝ} {s₀ : ℝ}

/-- **Envelope bound**: if `0 < ρ s₀` and `m ≤ R` on a punctured neighbourhood of
`s₀`, then `ρ s₀ ≤ s₀² / (4d) - m`. -/
theorem IsSpeedSub.le_sq_div_sub (h : IsSpeedSub d R Ω ρ) (hd : 0 < d) (hΩ : IsOpen Ω)
    (hR : LocBdd R Ω) (hs₀ : s₀ ∈ Ω) (hpos : 0 < ρ s₀) {m : ℝ}
    (hm : ∀ᶠ s in 𝓝[≠] s₀, m ≤ R s) : ρ s₀ ≤ s₀ ^ 2 / (4 * d) - m := by
  by_contra hcon
  push Not at hcon
  set γ := ρ s₀ - (s₀ ^ 2 / (4 * d) - m) with hγ
  have hγ0 : 0 < γ := by linarith
  obtain ⟨M, hM⟩ := hR s₀ hs₀
  have hall : ∀ᶠ s in 𝓝 s₀, s ∈ Ω ∧ |R s| ≤ M ∧ (s ≠ s₀ → m ≤ R s) := by
    filter_upwards [hΩ.mem_nhds hs₀, hM, eventually_nhdsWithin_iff.1 hm] with s h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1 hall
  set r := ε / 2 with hr
  have hr0 : 0 < r := by positivity
  have hIcc : ∀ s ∈ Icc (s₀ - r) (s₀ + r), dist s s₀ < ε := by
    intro s hs; rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]
  obtain ⟨S, hS⟩ := (h.1.mono fun s hs => (hεP (hIcc s hs)).1).bddAbove_of_isCompact
    (isCompact_Icc (a := s₀ - r) (b := s₀ + r))
  have hS' : ∀ s ∈ Icc (s₀ - r) (s₀ + r), ρ s ≤ S := fun s hs => hS ⟨s, hs, rfl⟩
  have hs₀I : s₀ ∈ Icc (s₀ - r) (s₀ + r) := ⟨by linarith, by linarith⟩
  have hSρ : ρ s₀ ≤ S := hS' s₀ hs₀I
  set τ := min (r / 2) (min 1 (γ * d / (|s₀| + 1))) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτr : τ ≤ r / 2 := min_le_left _ _
  have hτ1 : τ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hτγ : τ * (|s₀| + 1) ≤ γ * d := by
    have : τ ≤ γ * d / (|s₀| + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  set K := (S - ρ s₀ + 1) / τ ^ 2 with hK
  have hK0 : 0 < K := by positivity
  have hKτ : K * τ ^ 2 = S - ρ s₀ + 1 := by rw [hK]; field_simp
  set f : ℝ → ℝ := fun s => ρ s + -(K * (s - s₀) ^ 2) with hf
  have hfusc : UpperSemicontinuousOn f (Icc (s₀ - r) (s₀ + r)) :=
    (h.1.mono fun s hs => (hεP (hIcc s hs)).1).add
      (by fun_prop : Continuous fun s => -(K * (s - s₀) ^ 2)).continuousOn.upperSemicontinuousOn
  obtain ⟨s₁, hs₁, hmax⟩ := hfusc.exists_isMaxOn ⟨s₀, hs₀I⟩ isCompact_Icc
  have hf₁ : f s₀ ≤ f s₁ := hmax hs₀I
  simp only [hf, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    neg_zero, add_zero] at hf₁
  have hsq : 0 ≤ K * (s₁ - s₀) ^ 2 := by positivity
  have hρ₁ : 0 < ρ s₁ := by linarith
  have hclose : (s₁ - s₀) ^ 2 < τ ^ 2 := by
    have h1 := hS' s₁ hs₁
    by_contra hn; push Not at hn
    have : K * τ ^ 2 ≤ K * (s₁ - s₀) ^ 2 := mul_le_mul_of_nonneg_left hn hK0.le
    linarith
  have habs : |s₁ - s₀| < τ := by
    rw [← sq_lt_sq₀ (abs_nonneg _) hτ0.le, sq_abs]; exact hclose
  have hs₁I : s₁ ∈ Ioo (s₀ - r) (s₀ + r) := by
    rw [abs_lt] at habs; constructor <;> linarith
  -- test at `s₁`
  have hloc : ∀ᶠ s in 𝓝 s₁, ρ s - K * (s - s₀) ^ 2 ≤ ρ s₁ - K * (s₁ - s₀) ^ 2 := by
    filter_upwards [Ioo_mem_nhds hs₁I.1 hs₁I.2] with s hs
    have := hmax (Ioo_subset_Icc_self hs)
    simp only [mem_ofPred_eq, hf] at this
    linarith
  have hφc : ContDiff ℝ 1 (fun s => K * (s - s₀) ^ 2) := by fun_prop
  have hderiv : deriv (fun s => K * (s - s₀) ^ 2) s₁ = 2 * K * (s₁ - s₀) := by
    have : HasDerivAt (fun s => K * (s - s₀) ^ 2) (K * (2 * (s₁ - s₀) ^ 1 * 1)) s₁ :=
      (((hasDerivAt_id s₁).sub_const s₀).fun_pow 2).const_mul K
    rw [this.deriv]; ring
  have htest := h.test_punctured hd hΩ hR hφc (hεP (hIcc s₁ (Ioo_subset_Icc_self hs₁I))).1
    hloc hρ₁
  rw [hderiv] at htest
  -- the punctured envelope at `s₁` is at least `m`
  have hlim : m ≤ liminf R (𝓝[≠] s₁) := by
    have hnb : ∀ᶠ s in 𝓝 s₁, dist s s₀ < ε ∧ (s ≠ s₁ → s ≠ s₀) := by
      have h1 : ∀ᶠ s in 𝓝 s₁, dist s s₀ < ε :=
        (continuous_id.dist continuous_const).continuousAt.eventually
          (eventually_lt_nhds (hIcc s₁ (Ioo_subset_Icc_self hs₁I)))
      rcases eq_or_ne s₁ s₀ with h01 | h01
      · exact h1.mono fun s hs => ⟨hs, fun hne => h01 ▸ hne⟩
      · exact (h1.and (eventually_ne_nhds h01)).mono fun s hs => ⟨hs.1, fun _ => hs.2⟩
    have hnb' : ∀ᶠ s in 𝓝[≠] s₁, dist s s₀ < ε ∧ s ≠ s₀ := by
      filter_upwards [nhdsWithin_le_nhds hnb, self_mem_nhdsWithin] with s hs hne
      exact ⟨hs.1, hs.2 hne⟩
    exact le_liminf_of_abs_le (hnb'.mono fun s hs => (hεP hs.1).2.1)
      (hnb'.mono fun s hs => (hεP hs.1).2.2 hs.2)
  -- algebra
  set p := 2 * K * (s₁ - s₀)
  have hquad : -(s₁ ^ 2 / (4 * d)) ≤ -(s₁ * p) + d * p ^ 2 := by
    have : 0 ≤ d * (p - s₁ / (2 * d)) ^ 2 := by positivity
    have h2 : d * (p - s₁ / (2 * d)) ^ 2 = d * p ^ 2 - s₁ * p + s₁ ^ 2 / (4 * d) := by
      field_simp; ring
    linarith
  have hs₁sq : s₁ ^ 2 ≤ s₀ ^ 2 + τ * (2 * |s₀| + 1) := by
    have h1 : |s₁| ≤ |s₀| + τ := by
      have := abs_sub_abs_le_abs_sub s₁ s₀; linarith
    have h2 : s₁ ^ 2 ≤ (|s₀| + τ) ^ 2 := by
      rw [← sq_abs s₁]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h3 : τ ^ 2 ≤ τ := by nlinarith
    nlinarith [sq_abs s₀]
  have hfin : s₁ ^ 2 / (4 * d) < s₀ ^ 2 / (4 * d) + γ := by
    rw [div_lt_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
    nlinarith
  linarith

/-- `-g` is upper semicontinuous where `g` is lower semicontinuous. -/
theorem upperSemicontinuousOn_neg {g : ℝ → ℝ} {s : Set ℝ} (hg : LowerSemicontinuousOn g s) :
    UpperSemicontinuousOn (fun x => -g x) s := by
  intro x hx y hy
  filter_upwards [hg x hx (-y) (by linarith)] with x' hx'
  linarith

/-- **An interior maximum** of an upper semicontinuous function that is positive somewhere and
`≤ ε` near both end points, for every `ε > 0`. -/
theorem exists_interior_max {f : ℝ → ℝ} {a b s₂ : ℝ} (hf : UpperSemicontinuousOn f (Ioo a b))
    (ha : ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[>] a, f s ≤ ε) (hb : ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[<] b, f s ≤ ε)
    (hs₂ : s₂ ∈ Ioo a b) (hpos : 0 < f s₂) :
    ∃ s₀ ∈ Ioo a b, f s₂ ≤ f s₀ ∧ ∀ᶠ s in 𝓝 s₀, f s ≤ f s₀ := by
  obtain ⟨a₁, ha₁, ha₁'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (ha (f s₂ / 2) (by linarith))
  obtain ⟨b₁, hb₁, hb₁'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (by linarith [hs₂.1, hs₂.2] :
    a < b)).1 (hb (f s₂ / 2) (by linarith))
  simp only [mem_Ioi, mem_Iio] at ha₁ hb₁
  set a' := (a + min a₁ s₂) / 2 with ha'
  set b' := (b + max b₁ s₂) / 2 with hb'
  have hmin1 := min_le_left a₁ s₂
  have hmin2 := min_le_right a₁ s₂
  have hmax1 := le_max_left b₁ s₂
  have hmax2 := le_max_right b₁ s₂
  have hamin : a < min a₁ s₂ := lt_min ha₁ hs₂.1
  have hbmax : max b₁ s₂ < b := max_lt hb₁ hs₂.2
  have haa' : a < a' := by rw [ha']; linarith
  have ha's : a' < min a₁ s₂ := by rw [ha']; linarith
  have hbb' : b' < b := by rw [hb']; linarith
  have hb's : max b₁ s₂ < b' := by rw [hb']; linarith
  have hsub : Icc a' b' ⊆ Ioo a b := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hs₂I : s₂ ∈ Icc a' b' := ⟨by linarith, by linarith⟩
  obtain ⟨s₀, hs₀, hmax⟩ := (hf.mono hsub).exists_isMaxOn ⟨s₂, hs₂I⟩ isCompact_Icc
  have h2 : f s₂ ≤ f s₀ := hmax hs₂I
  have hfa' : f a' ≤ f s₂ / 2 := ha₁' ⟨haa', by linarith⟩
  have hfb' : f b' ≤ f s₂ / 2 := hb₁' ⟨by linarith, hbb'⟩
  have hne1 : s₀ ≠ a' := by rintro rfl; linarith
  have hne2 : s₀ ≠ b' := by rintro rfl; linarith
  have hI : s₀ ∈ Ioo a' b' :=
    ⟨lt_of_le_of_ne hs₀.1 (Ne.symm hne1), lt_of_le_of_ne hs₀.2 hne2⟩
  refine ⟨s₀, hsub hs₀, h2, ?_⟩
  filter_upwards [Ioo_mem_nhds hI.1 hI.2] with s hs
  exact hmax (Ioo_subset_Icc_self hs)

/-- **Lower barrier**: continuous, and at each point of positivity touched from below by a `C¹`
function satisfying the sub-inequality with the upper envelope `R*`. -/
def IsLowerBarrier (d : ℝ) (R : ℝ → ℝ) (Ω : Set ℝ) (ρ : ℝ → ℝ) : Prop :=
  ContinuousOn ρ Ω ∧ ∀ s₀ ∈ Ω, 0 < ρ s₀ → ∃ φ : ℝ → ℝ, ContDiff ℝ 1 φ ∧ φ s₀ = ρ s₀ ∧
    (∀ᶠ s in 𝓝 s₀, φ s ≤ ρ s) ∧
    ρ s₀ - s₀ * deriv φ s₀ + d * deriv φ s₀ ^ 2 + limsup R (𝓝 s₀) ≤ 0

/-- **Upper barrier**: continuous, nonnegative, and at each point touched from above by a `C¹`
function satisfying the super-inequality with the punctured lower envelope. -/
def IsUpperBarrier (d : ℝ) (R : ℝ → ℝ) (Ω : Set ℝ) (ρ : ℝ → ℝ) : Prop :=
  ContinuousOn ρ Ω ∧ (∀ s ∈ Ω, 0 ≤ ρ s) ∧ ∀ s₀ ∈ Ω, ∃ φ : ℝ → ℝ, ContDiff ℝ 1 φ ∧
    φ s₀ = ρ s₀ ∧ (∀ᶠ s in 𝓝 s₀, ρ s ≤ φ s) ∧
    0 ≤ ρ s₀ - s₀ * deriv φ s₀ + d * deriv φ s₀ ^ 2 + liminf R (𝓝[≠] s₀)

/-- **Comparison with a lower barrier**: a lower barrier lies below a super-solution on
`(a, b)`, given `ρl ≤ ρu + ε` near both end points for every `ε > 0`. -/
theorem le_of_isLowerBarrier_of_isSpeedSuper {a b : ℝ} {ρl ρu : ℝ → ℝ}
    (hlow : IsLowerBarrier d R (Ioo a b) ρl) (hsup : IsSpeedSuper d R (Ioo a b) ρu)
    (ha : ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[>] a, ρl s ≤ ρu s + ε)
    (hb : ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[<] b, ρl s ≤ ρu s + ε) :
    ∀ s ∈ Ioo a b, ρl s ≤ ρu s := by
  intro s₂ hs₂
  by_contra hcon
  push Not at hcon
  set f : ℝ → ℝ := fun s => ρl s + -ρu s with hf
  have hfusc : UpperSemicontinuousOn f (Ioo a b) :=
    hlow.1.upperSemicontinuousOn.add (upperSemicontinuousOn_neg hsup.1)
  obtain ⟨s₀, hs₀, h2, hloc⟩ := exists_interior_max hfusc
    (fun ε hε => (ha ε hε).mono fun s hs => by simp only [hf]; linarith)
    (fun ε hε => (hb ε hε).mono fun s hs => by simp only [hf]; linarith) hs₂
    (by simp only [hf]; linarith)
  simp only [hf] at h2 hloc
  have hu0 := hsup.2.1 s₀ hs₀
  obtain ⟨φ, hφ, hφ0, hφle, hineq⟩ := hlow.2 s₀ hs₀ (by linarith)
  have hmin : ∀ᶠ s in 𝓝 s₀, ρu s₀ - φ s₀ ≤ ρu s - φ s := by
    filter_upwards [hloc, hφle] with s h1 h3
    linarith
  have := hsup.test hφ hs₀ hmin
  linarith

/-- **Comparison with an upper barrier**: a sub-solution lies below an upper barrier on
`(a, b)`, given `ρl ≤ ρu + ε` near both end points for every `ε > 0`. -/
theorem le_of_isSpeedSub_of_isUpperBarrier {a b : ℝ} {ρl ρu : ℝ → ℝ} (hd : 0 < d)
    (hR : LocBdd R (Ioo a b)) (hsub : IsSpeedSub d R (Ioo a b) ρl)
    (hup : IsUpperBarrier d R (Ioo a b) ρu)
    (ha : ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[>] a, ρl s ≤ ρu s + ε)
    (hb : ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[<] b, ρl s ≤ ρu s + ε) :
    ∀ s ∈ Ioo a b, ρl s ≤ ρu s := by
  intro s₂ hs₂
  by_contra hcon
  push Not at hcon
  set f : ℝ → ℝ := fun s => ρl s + -ρu s with hf
  have hfusc : UpperSemicontinuousOn f (Ioo a b) :=
    hsub.1.add (hup.1.neg.upperSemicontinuousOn)
  obtain ⟨s₀, hs₀, h2, hloc⟩ := exists_interior_max hfusc
    (fun ε hε => (ha ε hε).mono fun s hs => by simp only [hf]; linarith)
    (fun ε hε => (hb ε hε).mono fun s hs => by simp only [hf]; linarith) hs₂
    (by simp only [hf]; linarith)
  simp only [hf] at h2 hloc
  have hu0 := hup.2.1 s₀ hs₀
  obtain ⟨φ, hφ, hφ0, hφle, hineq⟩ := hup.2.2 s₀ hs₀
  have hmax : ∀ᶠ s in 𝓝 s₀, ρl s - φ s ≤ ρl s₀ - φ s₀ := by
    filter_upwards [hloc, hφle] with s h1 h3
    linarith
  have := hsub.test_punctured hd isOpen_Ioo hR hφ hs₀ hmax (by linarith)
  linarith

end LiuLiuLam.Internal
