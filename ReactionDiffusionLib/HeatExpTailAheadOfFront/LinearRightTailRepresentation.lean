/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.HeatExpTailAheadOfFront.HeatRightTailAsymp
public import ReactionDiffusionLib.Foundations.SharedDefs.HeatKernel
public import ReactionDiffusionLib.KPPTravelingWaves.TravelingWaveDefs

/-!
# Lemma B.1 of Bouin–Lam–Wu: right-tail asymptotics for `ψ_t − ψ_xx = (1−a)ψ`

This file formalizes Lemma B.1 of É. Bouin, K.-Y. Lam, C.-H. Wu, *Logarithmic corrections and
interacting fronts in shifting environments and competition systems*, arXiv:2610.26702; the lemma
and its proof are due to these authors, and it improves K.-Y. Lam, C.-H. Wu, Lemma 2.3
(arXiv:2509.11521).

The solution of `ψ_t − ψ_xx = (1−a)ψ` with bounded data `ψ₀` is taken in its explicit form
`ψ(t,x) = e^{(1−a)t} ∫ G(t, x−z) ψ₀(z) dz` (`hψ`), with the heat kernel `heatKernel`.

* `linearHeat_completeSquare_repr`: completing the square,
  `ψ(t,x) = e^{−λ(x − c_λ t)} ∫ G(t, y − ȳ) ζ(y) dy`, `ȳ = x − 2λt`, `ζ(y) = e^{λy} ψ₀(y)`.
* `linearHeat_rightTail_asymptotics`: for each `δ > 0`,
  `sup_{x ≥ (2λ+δ)t} |(x−2λt)^{−q} e^{λ(x − c_λ t)} ψ(t,x) − 1| → 0` as `t → ∞`, and the
  two-sided bound `C⁻¹ (x−2λt)^q e^{−λ(x − c_λ t)} ≤ ψ ≤ C (x−2λt)^q e^{−λ(x − c_λ t)}` for
  `t ≥ T`, `x ≥ (2λ+δ)t`.

The proof (`heatConv_rightTail_asymptotics`, module `HeatRightTailAsymp`) bounds `|ȳ^{−q} ζ − 1|`
pointwise and integrates the bound against Gaussian moments.
-/

public section

namespace ReactionDiffusionLib.LamWu

open Set Filter Topology MeasureTheory Heat

/-- **Representation** of `ψ` by completing the square in the heat kernel. -/
theorem linearHeat_completeSquare_repr {a lam t x : ℝ} {ψ₀ : ℝ → ℝ} {ψ : ℝ × ℝ → ℝ} (hlam : 0 < lam)
    (ht : 0 < t)
    (hψ : ψ (t, x) = Real.exp ((1 - a) * t) * ∫ z, heatKernel t (x - z) * ψ₀ z) :
    ψ (t, x) = Real.exp (-(lam * (x - cLam a lam * t))) *
      ∫ y, heatKernel t (y - (x - 2 * lam * t)) * (Real.exp (lam * y) * ψ₀ y) := by
  have h := linearHeat_eq_completeSquare a 0 lam x t ψ₀ hlam ht
  simp only [neg_zero, Real.rpow_zero, one_mul] at h
  have e : Real.exp (-(lam * (x - cLam a lam * t))) * Real.exp (lam * (x - cLam a lam * t)) =
      1 := by rw [← Real.exp_add]; simp
  rw [hψ]
  unfold cLam at e ⊢
  have h' : Real.exp (lam * (x - (lam + (1 - a) / lam) * t)) *
      (Real.exp ((1 - a) * t) * ∫ z, heatKernel t (x - z) * ψ₀ z) =
      ∫ y, heatKernel t (y - (x - 2 * lam * t)) * (Real.exp (lam * y) * ψ₀ y) := h
  rw [← h', ← mul_assoc, e, one_mul]

/-- `ȳ^{−q} ȳ^q = 1` and `e^{λu} e^{−λu} = 1`: the normalised quantity times the profile. -/
theorem normalised_mul_profile {yb q E ψ : ℝ} (hyb : 0 < yb) :
    yb ^ (-q) * Real.exp E * ψ * (yb ^ q * Real.exp (-E)) = ψ := by
  have h1 : yb ^ (-q) * yb ^ q = 1 := by
    rw [Real.rpow_neg hyb.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hyb q).ne']
  have h2 : Real.exp E * Real.exp (-E) = 1 := by rw [← Real.exp_add]; simp
  calc yb ^ (-q) * Real.exp E * ψ * (yb ^ q * Real.exp (-E))
      = (yb ^ (-q) * yb ^ q) * (Real.exp E * Real.exp (-E)) * ψ := by ring
    _ = ψ := by rw [h1, h2]; ring

/-- **Lemma B.1** (Bouin–Lam–Wu, arXiv:2610.26702). For `0 < a < 1`, `λ ∈ (0, √(1−a)]`,
`x₀ ≥ 1` and data `0 ≤ ψ₀ ∈ L^∞` with `liminf_{x→−∞} ψ₀ > 0` and `ψ₀(x) = x^q e^{−λx}` for
`x ≥ x₀`,
the solution `ψ` of `ψ_t − ψ_xx = (1−a)ψ` satisfies, for each `δ > 0`,
`sup_{x ≥ (2λ+δ)t} |(x−2λt)^{−q} e^{λ(x − c_λ t)} ψ(t,x) − 1| → 0`, and
`C⁻¹ (x−2λt)^q e^{−λ(x − c_λ t)} ≤ ψ ≤ C (x−2λt)^q e^{−λ(x − c_λ t)}` for `t ≥ T`,
`x ≥ (2λ+δ)t`, some `C > 1`, `T > 0`.

`L^∞` data are taken as bounded measurable functions. The solution is given by its explicit
formula `hψ`. The hypotheses `0 < a < 1`, `λ ≤ √(1−a)` and the left limit are part of the
statement of the lemma; the proof here does not need them. -/
theorem linearHeat_rightTail_asymptotics {a q lam x₀ : ℝ} {ψ₀ : ℝ → ℝ} {ψ : ℝ × ℝ → ℝ}
    (_ha0 : 0 < a) (_ha1 : a < 1)
    (hlam : 0 < lam) (_hlam1 : lam ≤ Real.sqrt (1 - a)) (hx₀ : 1 ≤ x₀)
    (hmeas : Measurable ψ₀) (hnn : ∀ x, 0 ≤ ψ₀ x) (hbdd : BddAbove (Set.range ψ₀))
    (_hleft : ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in atBot, c ≤ ψ₀ x)
    (htail : ∀ x, x₀ ≤ x → ψ₀ x = x ^ q * Real.exp (-(lam * x)))
    (hψ : ∀ t x, 0 < t → ψ (t, x) = Real.exp ((1 - a) * t) * ∫ z, heatKernel t (x - z) * ψ₀ z)
    (δ : ℝ) (hδ : 0 < δ) :
    (∀ ε > 0, ∃ T, ∀ t, T ≤ t → ∀ x, (2 * lam + δ) * t ≤ x →
      |(x - 2 * lam * t) ^ (-q) * Real.exp (lam * (x - cLam a lam * t)) * ψ (t, x) - 1| ≤ ε) ∧
    ∃ C T : ℝ, 1 < C ∧ 0 < T ∧ ∀ t, T ≤ t → ∀ x, (2 * lam + δ) * t ≤ x →
      C⁻¹ * ((x - 2 * lam * t) ^ q * Real.exp (-(lam * (x - cLam a lam * t)))) ≤ ψ (t, x) ∧
      ψ (t, x) ≤ C * ((x - 2 * lam * t) ^ q * Real.exp (-(lam * (x - cLam a lam * t)))) := by
  have main : ∀ ε > 0, ∃ T, 0 < T ∧ ∀ t, T ≤ t → ∀ x, (2 * lam + δ) * t ≤ x →
      |(x - 2 * lam * t) ^ (-q) * Real.exp (lam * (x - cLam a lam * t)) * ψ (t, x) - 1| ≤ ε := by
    intro ε hε
    obtain ⟨T, hT⟩ := eventually_atTop.1
      (heatConv_rightTail_asymptotics a q lam x₀ ψ₀ hlam hx₀ hmeas hnn hbdd htail δ hδ ε hε)
    refine ⟨max T 1, by positivity, fun t ht x hx => ?_⟩
    have ht0 : 0 < t := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) ht)
    have := hT t (le_trans (le_max_left _ _) ht) x hx
    rw [hψ t x ht0]
    unfold cLam
    exact this
  refine ⟨fun ε hε => (main ε hε).elim fun T hT => ⟨T, hT.2⟩, ?_⟩
  obtain ⟨T, hT0, hT⟩ := main (1 / 2) (by norm_num)
  refine ⟨2, T, by norm_num, hT0, fun t ht x hx => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le hT0 ht
  have hyb : 0 < x - 2 * lam * t := by nlinarith
  set E := lam * (x - cLam a lam * t)
  set A := (x - 2 * lam * t) ^ (-q) * Real.exp E * ψ (t, x)
  set B := (x - 2 * lam * t) ^ q * Real.exp (-E)
  have hB : 0 < B := mul_pos (Real.rpow_pos_of_pos hyb q) (Real.exp_pos _)
  have hAB : A * B = ψ (t, x) := normalised_mul_profile hyb
  have hA := abs_le.1 (hT t ht x hx)
  constructor
  · rw [← hAB]; nlinarith
  · rw [← hAB]; nlinarith

end ReactionDiffusionLib.LamWu
