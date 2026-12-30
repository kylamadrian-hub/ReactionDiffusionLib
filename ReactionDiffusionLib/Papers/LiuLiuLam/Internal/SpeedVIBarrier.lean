/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.SpeedVICompare
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Comparison at outflow end points and at infinity

Internal lemmas for Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a
competition–diffusion model with three species* (arXiv:1910.04217v2), Definition 2.1, p. 12.

An upper barrier whose touching slopes satisfy `0 ≤ φ' ≤ s/(2d)` ("outflow": the
characteristics `ṡ = 2dφ' - s` leave through the left end point) needs no boundary condition at
the left end point: adding `A exp (-(s - a)/h)` keeps it an upper barrier
(`IsOutflowBarrier.add_exp`). Adding `ε s` keeps it an upper barrier as well, which handles
the growth condition `ρ(s)/s → λ` at infinity. Dually `P - ε s` stays a lower barrier when its
touching slopes are at least `ε/2`.

* `IsSpeedSub.mono`, `IsSpeedSuper.mono`: restriction to open subsets;
* `le_of_isSpeedSub_of_isOutflowBarrier`: on `(a, b)`, order near `b` only;
* `le_of_isSpeedSub_of_isOutflowBarrier_Ioi`: on `(a, ∞)`, `ρ ≤ P + ε s` eventually;
* `le_of_isSlopedLowerBarrier_of_isSpeedSuper_Ioi`: on `(a, ∞)`, `P - ε s ≤ ρ` eventually.
-/

@[expose] public section

namespace LiuLiuLam.Internal

open Filter Topology Set

variable {d : ℝ} {R : ℝ → ℝ} {Ω Ω' : Set ℝ} {ρ φ : ℝ → ℝ}

/-- Restriction of a sub-solution to an open subset. -/
theorem IsSpeedSub.mono (h : IsSpeedSub d R Ω ρ) (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) :
    IsSpeedSub d R Ω' ρ := by
  refine ⟨h.1.mono hsub, fun φ hφ s₀ hs₀ hstrict hpos => h.test hφ (hsub hs₀) ?_ hpos⟩
  obtain ⟨δ, hδ, hδ'⟩ := hstrict
  filter_upwards [hΩ'.mem_nhds hs₀, Metric.ball_mem_nhds s₀ hδ] with s hsΩ hsb
  rcases eq_or_ne s s₀ with rfl | hne
  · exact le_rfl
  · rw [Metric.mem_ball, Real.dist_eq] at hsb
    exact (hδ' s hsΩ hsb hne).le

/-- Restriction of a super-solution to an open subset. -/
theorem IsSpeedSuper.mono (h : IsSpeedSuper d R Ω ρ) (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) :
    IsSpeedSuper d R Ω' ρ := by
  refine ⟨h.1.mono hsub, fun s hs => h.2.1 s (hsub hs),
    fun φ hφ s₀ hs₀ hstrict => h.test hφ (hsub hs₀) ?_⟩
  obtain ⟨δ, hδ, hδ'⟩ := hstrict
  filter_upwards [hΩ'.mem_nhds hs₀, Metric.ball_mem_nhds s₀ hδ] with s hsΩ hsb
  rcases eq_or_ne s s₀ with rfl | hne
  · exact le_rfl
  · rw [Metric.mem_ball, Real.dist_eq] at hsb
    exact (hδ' s hsΩ hsb hne).le

theorem LocBdd.mono (h : LocBdd R Ω) (hsub : Ω' ⊆ Ω) : LocBdd R Ω' :=
  fun s hs => h s (hsub hs)

/-- **Outflow upper barrier**: an upper barrier whose touching functions have slopes
`0 ≤ φ'(s₀) ≤ s₀/(2d)`. -/
def IsOutflowBarrier (d : ℝ) (R : ℝ → ℝ) (Ω : Set ℝ) (P : ℝ → ℝ) : Prop :=
  ContinuousOn P Ω ∧ (∀ s ∈ Ω, 0 ≤ P s) ∧ ∀ s₀ ∈ Ω, ∃ φ : ℝ → ℝ, ContDiff ℝ 1 φ ∧
    φ s₀ = P s₀ ∧ (∀ᶠ s in 𝓝 s₀, P s ≤ φ s) ∧ 0 ≤ deriv φ s₀ ∧ 2 * d * deriv φ s₀ ≤ s₀ ∧
    0 ≤ P s₀ - s₀ * deriv φ s₀ + d * deriv φ s₀ ^ 2 + liminf R (𝓝[≠] s₀)

theorem IsOutflowBarrier.mono {P : ℝ → ℝ} (h : IsOutflowBarrier d R Ω P) (hsub : Ω' ⊆ Ω) :
    IsOutflowBarrier d R Ω' P :=
  ⟨h.1.mono hsub, fun s hs => h.2.1 s (hsub hs), fun s hs => h.2.2 s (hsub hs)⟩

/-- The left blow-up term `A exp (-(s - a)/h)` and its derivative. -/
theorem hasDerivAt_expTerm (A a h s : ℝ) :
    HasDerivAt (fun s => A * Real.exp (-(s - a) / h))
      (-(A * Real.exp (-(s - a) / h)) / h) s := by
  have h1 : HasDerivAt (fun s => -(s - a) / h) (-1 / h) s := by
    simpa using (((hasDerivAt_id s).sub_const a).neg).div_const h
  have := (h1.exp).const_mul A
  convert this using 1
  ring

/-- **Adding the blow-up term and `ε s`** to an outflow barrier gives an upper barrier
(`A ≥ 0`, `h > 0`, `0 ≤ ε ≤ h/(2d)`). -/
theorem IsOutflowBarrier.add_exp {P : ℝ → ℝ} (hd : 0 < d) (hP : IsOutflowBarrier d R Ω P)
    {A a h ε : ℝ} (hA : 0 ≤ A) (hh : 0 < h) (hε : 0 ≤ ε) (hεh : 2 * d * ε ≤ h)
    (hΩ : ∀ s ∈ Ω, 0 ≤ s) :
    IsUpperBarrier d R Ω (fun s => P s + A * Real.exp (-(s - a) / h) + ε * s) := by
  have hc : Continuous fun s => A * Real.exp (-(s - a) / h) := by fun_prop
  refine ⟨(hP.1.add hc.continuousOn).add
      (by fun_prop : Continuous fun s => ε * s).continuousOn, fun s hs => ?_, fun s₀ hs₀ => ?_⟩
  · have := hP.2.1 s hs
    have := hΩ s hs
    positivity
  obtain ⟨φ, hφ, hφ0, hφle, hq0, hqs, hineq⟩ := hP.2.2 s₀ hs₀
  set g : ℝ → ℝ := fun s => A * Real.exp (-(s - a) / h) with hg
  refine ⟨fun s => φ s + g s + ε * s, ?_, ?_, ?_, ?_⟩
  · exact (hφ.add (contDiff_const.mul ((((contDiff_id.sub contDiff_const).neg).div_const
      h).exp))).add (contDiff_const.mul contDiff_id)
  · simp [hg, hφ0]
  · filter_upwards [hφle] with s hs
    linarith
  · set q := deriv φ s₀
    set G := g s₀
    have hG : 0 ≤ G := by positivity
    have hd₁ : HasDerivAt (fun s => φ s + g s + ε * s) (q + -G / h + ε * 1) s₀ := by
      have h1 : HasDerivAt φ q s₀ := ((hφ.differentiable one_ne_zero) s₀).hasDerivAt
      have h2 := hasDerivAt_expTerm A a h s₀
      exact (h1.add h2).add ((hasDerivAt_id s₀).const_mul ε)
    rw [hd₁.deriv]
    have hGh : 0 ≤ G / h := by positivity
    have hkey : (2 * d * ε) * (G / h) ≤ h * (G / h) := mul_le_mul_of_nonneg_right hεh hGh
    have hhG : h * (G / h) = G := by field_simp
    have hφ0' : P s₀ = φ s₀ := hφ0.symm
    have e1 : 0 ≤ (G / h) * (s₀ - 2 * d * q) := mul_nonneg hGh (by linarith)
    have e2 : 0 ≤ d * (G / h) ^ 2 := by positivity
    have e3 : 0 ≤ 2 * d * ε * q := by positivity
    have e4 : 0 ≤ d * ε ^ 2 := by positivity
    have hexp : P s₀ + g s₀ + ε * s₀ - s₀ * (q + -G / h + ε * 1) + d * (q + -G / h + ε * 1) ^ 2 +
        liminf R (𝓝[≠] s₀) = (P s₀ - s₀ * q + d * q ^ 2 + liminf R (𝓝[≠] s₀)) +
        (G - (2 * d * ε) * (G / h)) + (G / h) * (s₀ - 2 * d * q) + d * (G / h) ^ 2 +
        2 * d * ε * q + d * ε ^ 2 := by
      simp only [G]; ring
    change 0 ≤ P s₀ + g s₀ + ε * s₀ - s₀ * (q + -G / h + ε * 1) + d * (q + -G / h + ε * 1) ^ 2 +
        liminf R (𝓝[≠] s₀)
    rw [hexp]
    linarith

/-- `A exp (-(s - a)/h)` is small for small `h > 0`, when `s > a`. -/
theorem exists_expTerm_lt {A a s δ : ℝ} (hs : a < s) (hδ : 0 < δ) :
    ∃ h > (0 : ℝ), A * Real.exp (-(s - a) / h) < δ := by
  set h := δ * (s - a) / (2 * (|A| + 1)) with hh
  have hsa : 0 < s - a := by linarith
  have hh0 : 0 < h := by positivity
  refine ⟨h, hh0, ?_⟩
  set x := (s - a) / h with hx
  have hx0 : 0 < x := by positivity
  have hexp : Real.exp (-(s - a) / h) ≤ 1 / (x + 1) := by
    rw [neg_div, Real.exp_neg, ← hx, one_div]
    exact inv_anti₀ (by positivity) (Real.add_one_le_exp x)
  have h1 : A * Real.exp (-(s - a) / h) ≤ |A| * (1 / (x + 1)) :=
    (le_abs_self A |> fun hA => mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left hexp (abs_nonneg A))
  have h2 : |A| * (1 / (x + 1)) < δ := by
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    have : x = 2 * (|A| + 1) / δ := by
      rw [hx, hh]; field_simp
    rw [this]
    have : δ * (2 * (|A| + 1) / δ + 1) = 2 * (|A| + 1) + δ := by field_simp
    rw [this]
    linarith [abs_nonneg A]
  linarith

/-- Comparison with an outflow barrier plus the blow-up term at `a` and `ε s`. -/
theorem le_add_exp_of_isSpeedSub_of_isOutflowBarrier {a b S A h ε : ℝ} {P : ℝ → ℝ} (hd : 0 < d)
    (hR : LocBdd R (Ioo a b)) (hsub : IsSpeedSub d R (Ioo a b) ρ)
    (hP : IsOutflowBarrier d R (Ioo a b) P) (ha0 : 0 ≤ a) (hS : ∀ᶠ s in 𝓝[>] a, ρ s ≤ S)
    (hSA : S < A) (hA : 0 ≤ A) (hh : 0 < h) (hε : 0 ≤ ε) (hεh : 2 * d * ε ≤ h) (hab : a < b)
    (hb : ∀ ε' > (0 : ℝ), ∀ᶠ s in 𝓝[<] b, ρ s ≤ P s + ε * s + ε') :
    ∀ s ∈ Ioo a b, ρ s ≤ P s + A * Real.exp (-(s - a) / h) + ε * s := by
  have hΩ : ∀ s ∈ Ioo a b, 0 ≤ s := fun s hs => ha0.trans hs.1.le
  refine le_of_isSpeedSub_of_isUpperBarrier hd hR hsub (hP.add_exp hd hA hh hε hεh hΩ)
    (fun ε' hε' => ?_) (fun ε' hε' => ?_)
  · have hc : ContinuousAt (fun s => A * Real.exp (-(s - a) / h)) a := by fun_prop
    have h1 : ∀ᶠ s in 𝓝 a, S < A * Real.exp (-(s - a) / h) :=
      hc.eventually (eventually_gt_nhds (by simpa using hSA))
    filter_upwards [hS, nhdsWithin_le_nhds h1, Ioo_mem_nhdsGT hab] with s hs1 hs2 hs3
    have := hP.2.1 s hs3
    have : 0 ≤ ε * s := mul_nonneg hε (hΩ s hs3)
    linarith
  · filter_upwards [hb ε' hε'] with s hs
    have : 0 ≤ A * Real.exp (-(s - a) / h) := by positivity
    linarith

/-- **Outflow comparison on `(a, b)`**: no condition at the left end point beyond an upper
bound for `ρ` near it. -/
theorem le_of_isSpeedSub_of_isOutflowBarrier {a b S : ℝ} {P : ℝ → ℝ} (hd : 0 < d)
    (hR : LocBdd R (Ioo a b)) (hsub : IsSpeedSub d R (Ioo a b) ρ)
    (hP : IsOutflowBarrier d R (Ioo a b) P) (ha0 : 0 ≤ a) (hS : ∀ᶠ s in 𝓝[>] a, ρ s ≤ S)
    (hb : ∀ ε' > (0 : ℝ), ∀ᶠ s in 𝓝[<] b, ρ s ≤ P s + ε') :
    ∀ s ∈ Ioo a b, ρ s ≤ P s := by
  intro s₁ hs₁
  have hab : a < b := hs₁.1.trans hs₁.2
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  obtain ⟨h, hh, hlt⟩ := exists_expTerm_lt (A := max S 0 + 1) hs₁.1 hδ
  have := le_add_exp_of_isSpeedSub_of_isOutflowBarrier (A := max S 0 + 1) (ε := 0) hd hR hsub
    hP ha0 hS (by linarith [le_max_left S 0]) (by positivity) hh le_rfl (by simp; linarith) hab
    (fun ε' hε' => (hb ε' hε').mono fun s hs => by simpa using hs) s₁ hs₁
  simp only [zero_mul, add_zero] at this
  linarith

/-- **Outflow comparison on `(a, ∞)`** with the growth condition `ρ ≤ P + ε s` eventually. -/
theorem le_of_isSpeedSub_of_isOutflowBarrier_Ioi {a S : ℝ} {P : ℝ → ℝ} (hd : 0 < d)
    (hR : LocBdd R (Ioi a)) (hsub : IsSpeedSub d R (Ioi a) ρ)
    (hP : IsOutflowBarrier d R (Ioi a) P) (ha0 : 0 ≤ a) (hS : ∀ᶠ s in 𝓝[>] a, ρ s ≤ S)
    (hgrowth : ∀ ε > (0 : ℝ), ∀ᶠ s in atTop, ρ s ≤ P s + ε * s) :
    ∀ s ∈ Ioi a, ρ s ≤ P s := by
  intro s₁ hs₁
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  obtain ⟨h, hh, hlt⟩ := exists_expTerm_lt (A := max S 0 + 1) hs₁ (by linarith : 0 < δ / 2)
  set ε := min (h / (2 * d)) (δ / (2 * (|s₁| + 1))) with hεdef
  have hε0 : 0 < ε := by positivity
  have hεh : 2 * d * ε ≤ h := by
    have : ε ≤ h / (2 * d) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hεs : ε * s₁ ≤ δ / 2 := by
    have h1 : ε ≤ δ / (2 * (|s₁| + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : ε * s₁ ≤ ε * |s₁| := mul_le_mul_of_nonneg_left (le_abs_self _) hε0.le
    nlinarith [abs_nonneg s₁]
  obtain ⟨B, hB⟩ := (hgrowth ε hε0).exists_forall_of_atTop
  set b := max B s₁ + 1 with hb
  have hsub' : Ioo a b ⊆ Ioi a := fun s hs => hs.1
  have hs₁b : s₁ ∈ Ioo a b := ⟨hs₁, by rw [hb]; linarith [le_max_right B s₁]⟩
  have := le_add_exp_of_isSpeedSub_of_isOutflowBarrier (A := max S 0 + 1) (ε := ε) hd
    (hR.mono hsub') (hsub.mono isOpen_Ioo hsub') (hP.mono hsub') ha0 hS
    (by linarith [le_max_left S 0]) (by positivity) hh hε0.le hεh (hs₁b.1.trans hs₁b.2)
    (fun ε' hε' => by
      have hBb : B < b := by rw [hb]; linarith [le_max_left B s₁]
      filter_upwards [Ioo_mem_nhdsLT hBb] with s hs
      linarith [hB s hs.1.le]) s₁ hs₁b
  linarith

/-- **Lower barrier with slopes at least `m`** at its positive points. -/
def IsSlopedLowerBarrier (d : ℝ) (R : ℝ → ℝ) (Ω : Set ℝ) (P : ℝ → ℝ) (m : ℝ) : Prop :=
  ContinuousOn P Ω ∧ ∀ s₀ ∈ Ω, 0 < P s₀ → ∃ φ : ℝ → ℝ, ContDiff ℝ 1 φ ∧ φ s₀ = P s₀ ∧
    (∀ᶠ s in 𝓝 s₀, φ s ≤ P s) ∧ m ≤ deriv φ s₀ ∧
    P s₀ - s₀ * deriv φ s₀ + d * deriv φ s₀ ^ 2 + limsup R (𝓝 s₀) ≤ 0

theorem IsSlopedLowerBarrier.mono {P : ℝ → ℝ} {m : ℝ} (h : IsSlopedLowerBarrier d R Ω P m)
    (hsub : Ω' ⊆ Ω) : IsSlopedLowerBarrier d R Ω' P m :=
  ⟨h.1.mono hsub, fun s hs => h.2 s (hsub hs)⟩

/-- `P - ε s` is a lower barrier for `0 ≤ ε ≤ 2m` (on `Ω ⊆ [0, ∞)`). -/
theorem IsSlopedLowerBarrier.sub_mul {P : ℝ → ℝ} {m ε : ℝ} (hd : 0 < d)
    (h : IsSlopedLowerBarrier d R Ω P m) (hε : 0 ≤ ε) (hεm : ε ≤ 2 * m)
    (hΩ : ∀ s ∈ Ω, 0 ≤ s) : IsLowerBarrier d R Ω (fun s => P s - ε * s) := by
  refine ⟨h.1.sub (by fun_prop : Continuous fun s => ε * s).continuousOn, fun s₀ hs₀ hpos => ?_⟩
  have hP : 0 < P s₀ := by
    have := mul_nonneg hε (hΩ s₀ hs₀); simp only at hpos; linarith
  obtain ⟨φ, hφ, hφ0, hφle, hm, hineq⟩ := h.2 s₀ hs₀ hP
  refine ⟨fun s => φ s - ε * s, hφ.sub (contDiff_const.mul contDiff_id), by simp [hφ0], ?_, ?_⟩
  · filter_upwards [hφle] with s hs
    linarith
  · set q := deriv φ s₀
    have hd₁ : HasDerivAt (fun s => φ s - ε * s) (q - ε * 1) s₀ :=
      (((hφ.differentiable one_ne_zero) s₀).hasDerivAt).sub ((hasDerivAt_id s₀).const_mul ε)
    rw [hd₁.deriv]
    have hexp : P s₀ - ε * s₀ - s₀ * (q - ε * 1) + d * (q - ε * 1) ^ 2 + limsup R (𝓝 s₀) =
        (P s₀ - s₀ * q + d * q ^ 2 + limsup R (𝓝 s₀)) + d * ε * (ε - 2 * q) := by ring
    change P s₀ - ε * s₀ - s₀ * (q - ε * 1) + d * (q - ε * 1) ^ 2 + limsup R (𝓝 s₀) ≤ 0
    rw [hexp]
    have : d * ε * (ε - 2 * q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    linarith

/-- **Lower comparison on `(a, ∞)`** with the growth condition `P - ε s ≤ ρ` eventually. -/
theorem le_of_isSlopedLowerBarrier_of_isSpeedSuper_Ioi {a m : ℝ} {P : ℝ → ℝ} (hd : 0 < d)
    (hm : 0 < m) (hlow : IsSlopedLowerBarrier d R (Ioi a) P m)
    (hsup : IsSpeedSuper d R (Ioi a) ρ) (ha0 : 0 ≤ a)
    (ha : ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[>] a, P s ≤ ρ s + ε)
    (hgrowth : ∀ ε > (0 : ℝ), ∀ᶠ s in atTop, P s - ε * s ≤ ρ s) :
    ∀ s ∈ Ioi a, P s ≤ ρ s := by
  intro s₁ hs₁
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  set ε := min (2 * m) (δ / (2 * (|s₁| + 1))) with hεdef
  have hε0 : 0 < ε := by positivity
  have hεs : ε * s₁ ≤ δ / 2 := by
    have h1 : ε ≤ δ / (2 * (|s₁| + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : ε * s₁ ≤ ε * |s₁| := mul_le_mul_of_nonneg_left (le_abs_self _) hε0.le
    nlinarith [abs_nonneg s₁]
  obtain ⟨B, hB⟩ := (hgrowth ε hε0).exists_forall_of_atTop
  set b := max B s₁ + 1 with hb
  have hsub' : Ioo a b ⊆ Ioi a := fun s hs => hs.1
  have hs₁b : s₁ ∈ Ioo a b := ⟨hs₁, by rw [hb]; linarith [le_max_right B s₁]⟩
  have hΩ : ∀ s ∈ Ioo a b, 0 ≤ s := fun s hs => ha0.trans hs.1.le
  have := le_of_isLowerBarrier_of_isSpeedSuper ((hlow.mono hsub').sub_mul hd hε0.le
    (min_le_left _ _) hΩ) (hsup.mono isOpen_Ioo hsub')
    (fun ε' hε' => by
      filter_upwards [ha ε' hε', self_mem_nhdsWithin] with s hs hs'
      have : 0 ≤ ε * s := mul_nonneg hε0.le (ha0.trans (le_of_lt hs'))
      linarith)
    (fun ε' hε' => by
      have hBb : B < b := by rw [hb]; linarith [le_max_left B s₁]
      filter_upwards [Ioo_mem_nhdsLT hBb] with s hs
      linarith [hB s hs.1.le]) s₁ hs₁b
  linarith

end LiuLiuLam.Internal
