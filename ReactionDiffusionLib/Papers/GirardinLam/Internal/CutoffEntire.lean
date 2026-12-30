/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Time cut-off of a solution on `(0, ∞) × ℝ` (tool)

The library's regularity chain (`classical_lipschitz`, `classical_wx_lipschitz`,
`classical_uniformContinuous`) is stated for classical solutions defined for all times. For a
solution `w` of `w_t = D w_xx + g` on `(0, ∞) × ℝ`, the function `ψ(t)w` with
`ψ(t) = smoothTransition(t − s)`, `s > 0`, is defined on `ℝ²` (it vanishes for `t ≤ s`), solves
`W_t = D W_xx + G` (`W = ψw`) with `G = ψg + ψ'w`, and equals `w` for `t ≥ s + 1`. Since the
library estimates use unit time steps, they give bounds for `w` on `t ≥ s + 2` and beyond.

## Main definitions

* `cutψ`, `cutψ'`: the cut-off and its derivative.

## Main statements

* `continuous_of_eq_zero_left`, `cutψ` facts, `cutoff_hasDerivAt_t`, `cutoff_hasDerivAt_x`,
  `cutoff_eq`, `cutoff_lip_x`.
-/

@[expose] public section

namespace GirardinLam.Internal

/-- The cut-off `ψ(t) = smoothTransition(t − s)`. -/
noncomputable def cutψ (s τ : ℝ) : ℝ := Real.smoothTransition (τ - s)

/-- Its derivative. -/
noncomputable def cutψ' (s τ : ℝ) : ℝ := deriv Real.smoothTransition (τ - s)

end GirardinLam.Internal

end

public section

namespace GirardinLam.Internal

open Set Filter Topology Real

/-- A function vanishing on `{t < s}`, `s > 0`, and continuous on `{t > 0}`, is continuous. -/
theorem continuous_of_eq_zero_left {F : ℝ × ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (h0 : ∀ p : ℝ × ℝ, p.1 < s → F p = 0) (hc : ContinuousOn F (Ioi 0 ×ˢ univ)) :
    Continuous F := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p.1 < s
  · have hev : F =ᶠ[𝓝 p] fun _ => 0 := by
      have : {q : ℝ × ℝ | q.1 < s} ∈ 𝓝 p :=
        (isOpen_lt continuous_fst continuous_const).mem_nhds hp
      filter_upwards [this] with q hq using h0 q hq
    exact (continuousAt_const).congr hev.symm
  · push Not at hp
    exact hc.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨by
      simp only [mem_Ioi]; linarith, trivial⟩)

theorem cutψ_hasDerivAt (s τ : ℝ) : HasDerivAt (cutψ s) (cutψ' s τ) τ := by
  have h : HasDerivAt smoothTransition (deriv smoothTransition (τ - s)) (τ - s) :=
    ((smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _).hasDerivAt
  exact (h.comp τ ((hasDerivAt_id τ).sub_const s)).congr_deriv (by simp [cutψ'])

theorem cutψ_continuous (s : ℝ) : Continuous (cutψ s) := by
  unfold cutψ; fun_prop

theorem cutψ'_continuous (s : ℝ) : Continuous (cutψ' s) := by
  have h : Continuous (deriv smoothTransition) :=
    (smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  unfold cutψ'; fun_prop

theorem cutψ_eq_zero {s τ : ℝ} (h : τ ≤ s) : cutψ s τ = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem cutψ'_eq_zero {s τ : ℝ} (h : τ < s) : cutψ' s τ = 0 := by
  unfold cutψ'
  have hev : smoothTransition =ᶠ[𝓝 (τ - s)] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds (show τ - s < 0 by linarith)] with x hx
    exact smoothTransition.zero_of_nonpos hx.le
  rw [hev.deriv_eq]
  simp

theorem cutψ_eq_one {s τ : ℝ} (h : s + 1 ≤ τ) : cutψ s τ = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem cutψ'_eq_zero_of_gt {s τ : ℝ} (h : s + 1 < τ) : cutψ' s τ = 0 := by
  unfold cutψ'
  have hev : smoothTransition =ᶠ[𝓝 (τ - s)] fun _ => 1 := by
    filter_upwards [Ioi_mem_nhds (show 1 < τ - s by linarith)] with x hx
    exact smoothTransition.one_of_one_le hx.le
  rw [hev.deriv_eq]
  simp

theorem cutψ_mem (s τ : ℝ) : 0 ≤ cutψ s τ ∧ cutψ s τ ≤ 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem exists_cutψ'_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ s τ, |cutψ' s τ| ≤ C := by
  have hc : Continuous (deriv smoothTransition) :=
    (smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    hc.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨C, hC0, fun s τ => ?_⟩
  unfold cutψ'
  set x := τ - s
  rcases lt_or_ge x 0 with h | h
  · have := cutψ'_eq_zero (s := 0) (τ := x) h
    unfold cutψ' at this
    rw [sub_zero] at this
    rw [this, abs_zero]; exact hC0
  rcases le_or_gt x 1 with h1 | h1
  · have := hC x ⟨h, h1⟩
    rwa [Real.norm_eq_abs] at this
  · have := cutψ'_eq_zero_of_gt (s := 0) (τ := x) (by linarith)
    unfold cutψ' at this
    rw [sub_zero] at this
    rw [this, abs_zero]; exact hC0

variable {s D : ℝ} {w wt wx wxx g : ℝ → ℝ → ℝ}

/-- Time derivative of `ψw`. -/
theorem cutoff_hasDerivAt_t (hs : 0 < s)
    (hwt : ∀ τ, 0 < τ → ∀ x, HasDerivAt (fun τ => w τ x) (wt τ x) τ) (τ x : ℝ) :
    HasDerivAt (fun τ => cutψ s τ * w τ x) (cutψ s τ * wt τ x + cutψ' s τ * w τ x) τ := by
  by_cases hτ : τ < s
  · have hev : (fun τ => cutψ s τ * w τ x) =ᶠ[𝓝 τ] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hτ] with σ hσ
      rw [cutψ_eq_zero hσ.le, zero_mul]
    rw [cutψ'_eq_zero hτ, cutψ_eq_zero hτ.le, zero_mul, zero_mul, add_zero]
    exact (hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq hev
  · push Not at hτ
    exact ((cutψ_hasDerivAt s τ).mul (hwt τ (by linarith) x)).congr_deriv (by ring)

/-- Space derivative of `ψw` (for any function `w'` which is the space derivative of `w` for
`t > 0`). -/
theorem cutoff_hasDerivAt_x (hs : 0 < s)
    (hwx : ∀ τ, 0 < τ → ∀ x, HasDerivAt (w τ) (wx τ x) x) (τ x : ℝ) :
    HasDerivAt (fun x => cutψ s τ * w τ x) (cutψ s τ * wx τ x) x := by
  by_cases hτ : 0 < τ
  · exact (hwx τ hτ x).const_mul _
  · push Not at hτ
    rw [cutψ_eq_zero (show τ ≤ s by linarith)]
    simp only [zero_mul]
    exact hasDerivAt_const x (0 : ℝ)

/-- The equation of `ψw`: `(ψw)_t = D (ψw)_xx + (ψg + ψ'w)`. -/
theorem cutoff_eq (heq : ∀ τ, 0 < τ → ∀ x, wt τ x = D * wxx τ x + g τ x) (hs : 0 < s)
    (τ x : ℝ) :
    cutψ s τ * wt τ x + cutψ' s τ * w τ x =
      D * (cutψ s τ * wxx τ x) + 0 * (cutψ s τ * wx τ x) +
        (cutψ s τ * g τ x + cutψ' s τ * w τ x) := by
  by_cases hτ : 0 < τ
  · rw [heq τ hτ x]; ring
  · push Not at hτ
    rw [cutψ_eq_zero (show τ ≤ s by linarith), cutψ'_eq_zero (show τ < s by linarith)]
    ring

/-- Continuity of `(τ, x) ↦ ψ(τ) F(τ, x) + ψ'(τ) G(τ, x)` from continuity of `F`, `G` on
`(0, ∞) × ℝ`. -/
theorem cutoff_continuous (hs : 0 < s) {F G : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Ioi 0 ×ˢ univ))
    (hG : ContinuousOn (Function.uncurry G) (Ioi 0 ×ˢ univ)) :
    Continuous (Function.uncurry fun τ x => cutψ s τ * F τ x + cutψ' s τ * G τ x) := by
  refine continuous_of_eq_zero_left hs (fun p hp => ?_) ?_
  · change cutψ s p.1 * F p.1 p.2 + cutψ' s p.1 * G p.1 p.2 = 0
    rw [cutψ_eq_zero hp.le, cutψ'_eq_zero hp]; ring
  · have h1 : Continuous fun p : ℝ × ℝ => cutψ s p.1 := (cutψ_continuous s).comp continuous_fst
    have h2 : Continuous fun p : ℝ × ℝ => cutψ' s p.1 := (cutψ'_continuous s).comp continuous_fst
    exact (h1.continuousOn.mul hF).add (h2.continuousOn.mul hG)

/-- Lipschitz bound in space for `ψF + ψ'G` from Lipschitz bounds of `F`, `G` for `t > s`. -/
theorem cutoff_lip_x {F G : ℝ → ℝ → ℝ} {LF LG C : ℝ} (hC : ∀ τ, |cutψ' s τ| ≤ C)
    (hLF : 0 ≤ LF) (hLG : 0 ≤ LG)
    (hF : ∀ τ, s ≤ τ → ∀ x y, |F τ x - F τ y| ≤ LF * |x - y|)
    (hG : ∀ τ, s ≤ τ → ∀ x y, |G τ x - G τ y| ≤ LG * |x - y|) (τ x y : ℝ) :
    |(cutψ s τ * F τ x + cutψ' s τ * G τ x) - (cutψ s τ * F τ y + cutψ' s τ * G τ y)| ≤
      (LF + C * LG) * |x - y| := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  by_cases hτ : s ≤ τ
  · have e : (cutψ s τ * F τ x + cutψ' s τ * G τ x) - (cutψ s τ * F τ y + cutψ' s τ * G τ y) =
        cutψ s τ * (F τ x - F τ y) + cutψ' s τ * (G τ x - G τ y) := by ring
    rw [e]
    obtain ⟨h0, h1⟩ := cutψ_mem s τ
    calc _ ≤ |cutψ s τ * (F τ x - F τ y)| + |cutψ' s τ * (G τ x - G τ y)| := abs_add_le _ _
      _ = |cutψ s τ| * |F τ x - F τ y| + |cutψ' s τ| * |G τ x - G τ y| := by
          rw [abs_mul, abs_mul]
      _ ≤ 1 * (LF * |x - y|) + C * (LG * |x - y|) := by
          rw [abs_of_nonneg h0]
          exact add_le_add (mul_le_mul h1 (hF τ hτ x y) (abs_nonneg _) zero_le_one)
            (mul_le_mul (hC τ) (hG τ hτ x y) (abs_nonneg _) hC0)
      _ = (LF + C * LG) * |x - y| := by ring
  · push Not at hτ
    rw [cutψ_eq_zero hτ.le, cutψ'_eq_zero hτ]
    simp only [zero_mul, add_zero, sub_self, abs_zero]
    have := abs_nonneg (x - y)
    have : 0 ≤ LF + C * LG := by positivity
    positivity

/-- Continuity of `(τ, x) ↦ ψ(τ) F(τ, x)`. -/
theorem cutoff_continuous1 (hs : 0 < s) {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Ioi 0 ×ˢ univ)) :
    Continuous (Function.uncurry fun τ x => cutψ s τ * F τ x) := by
  refine continuous_of_eq_zero_left hs (fun p hp => ?_) ?_
  · change cutψ s p.1 * F p.1 p.2 = 0
    rw [cutψ_eq_zero hp.le, zero_mul]
  · have h1 : Continuous fun p : ℝ × ℝ => cutψ s p.1 := (cutψ_continuous s).comp continuous_fst
    exact h1.continuousOn.mul hF

/-- Space derivative of `ψF + ψ'G`. -/
theorem cutoff_hasDerivAt_x2 (hs : 0 < s) {F Fx G Gx : ℝ → ℝ → ℝ}
    (hF : ∀ τ, 0 < τ → ∀ x, HasDerivAt (F τ) (Fx τ x) x)
    (hG : ∀ τ, 0 < τ → ∀ x, HasDerivAt (G τ) (Gx τ x) x) (τ x : ℝ) :
    HasDerivAt (fun x => cutψ s τ * F τ x + cutψ' s τ * G τ x)
      (cutψ s τ * Fx τ x + cutψ' s τ * Gx τ x) x := by
  by_cases hτ : 0 < τ
  · exact ((hF τ hτ x).const_mul _).add ((hG τ hτ x).const_mul _)
  · push Not at hτ
    rw [cutψ_eq_zero (show τ ≤ s by linarith), cutψ'_eq_zero (show τ < s by linarith)]
    simp only [zero_mul, add_zero]
    exact hasDerivAt_const x (0 : ℝ)

/-- Bound for `ψF + ψ'G`. -/
theorem cutoff_abs_le {F G : ℝ → ℝ → ℝ} {A B C : ℝ} (hC : ∀ τ, |cutψ' s τ| ≤ C)
    (hF : ∀ τ, 0 < τ → ∀ x, |F τ x| ≤ A) (hG : ∀ τ, 0 < τ → ∀ x, |G τ x| ≤ B) (hs : 0 < s)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (τ x : ℝ) :
    |cutψ s τ * F τ x + cutψ' s τ * G τ x| ≤ A + C * B := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  by_cases hτ : 0 < τ
  · obtain ⟨h0, h1⟩ := cutψ_mem s τ
    calc _ ≤ |cutψ s τ * F τ x| + |cutψ' s τ * G τ x| := abs_add_le _ _
      _ = |cutψ s τ| * |F τ x| + |cutψ' s τ| * |G τ x| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * A + C * B := by
          rw [abs_of_nonneg h0]
          exact add_le_add (mul_le_mul h1 (hF τ hτ x) (abs_nonneg _) zero_le_one)
            (mul_le_mul (hC τ) (hG τ hτ x) (abs_nonneg _) hC0)
      _ = A + C * B := by ring
  · push Not at hτ
    rw [cutψ_eq_zero (show τ ≤ s by linarith), cutψ'_eq_zero (show τ < s by linarith)]
    simp only [zero_mul, add_zero, abs_zero]
    positivity

/-- Bound for `ψF`. -/
theorem cutoff_abs_le1 {F : ℝ → ℝ → ℝ} {A : ℝ} (hF : ∀ τ, 0 < τ → ∀ x, |F τ x| ≤ A)
    (hs : 0 < s) (hA : 0 ≤ A) (τ x : ℝ) : |cutψ s τ * F τ x| ≤ A := by
  by_cases hτ : 0 < τ
  · obtain ⟨h0, h1⟩ := cutψ_mem s τ
    rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_mul h1 (hF τ hτ x) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  · push Not at hτ
    rw [cutψ_eq_zero (show τ ≤ s by linarith), zero_mul, abs_zero]; exact hA

end GirardinLam.Internal

end
