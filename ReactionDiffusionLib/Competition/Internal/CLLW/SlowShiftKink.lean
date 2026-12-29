/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.Internal.Wave.HalfLineMaxPrinciple
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Kinked differential inequalities for the slow-tail upper function

Generic lemmas used in the proof of Proposition 3.9 of the note "`c_LLW < 2`" (Step 3), for the
inequality `dφ'' + cφ' + g ≤ 0` in the sense of `Wave.IsKinkSuperAt`.

* `IsKinkSuperAt.congr_of_eventuallyEq`: the inequality only depends on the germ of `φ`.
* `isKinkSuperAt_min_of_deriv_neg`: the minimum `min M g` of a constant and a function with
  `g' < 0` at the point; where `g = M` it has a concave kink (slopes `0` and `g' < 0`). This
  covers all switches of the minima in Step 3 (a) without locating them.
* `isKinkSuperAt_slowShift_min`: for `g = w ∘ y + kχ`, where `w` solves `dw'' + cw' + F = 0`,
  `y' = 1 + σ` and `σ` has the right derivative `σ_R`, the right second-derivative expression at
  speed `c − ε` is the shift identity (3.10) of the note,
  `|w'(y)|[(1 + σ)(ε + cσ) − dσ_R] − σ(2 + σ)F + k(dχ'' + (c − ε)χ') + (G − F)`.
* Two real inequalities: the compact estimate of Step 3 (b) and the middle estimate of
  Step 3 (f).
-/

public section

namespace ReactionDiffusionLib.Competition.Internal

open Set Filter Topology Wave

/-- `IsKinkSuperAt` depends only on the germ of the function at the point. -/
theorem IsKinkSuperAt.congr_of_eventuallyEq {d c g x : ℝ} {φ ψ : ℝ → ℝ}
    (h : IsKinkSuperAt d c φ g x) (he : φ =ᶠ[𝓝 x] ψ) : IsKinkSuperAt d c ψ g x := by
  rcases h with ⟨φ1, φ2, h1, h2, h3⟩ | ⟨l, r, hl, hr, hlr⟩
  · refine Or.inl ⟨φ1, φ2, ?_, h2, h3⟩
    filter_upwards [h1, he.eventuallyEq_nhds] with y hy hy' using hy.congr_of_eventuallyEq hy'.symm
  · have hx : ψ x = φ x := he.self_of_nhds.symm
    exact Or.inr ⟨l, r, hl.congr_of_eventuallyEq (he.filter_mono nhdsWithin_le_nhds).symm hx,
      hr.congr_of_eventuallyEq (he.filter_mono nhdsWithin_le_nhds).symm hx, hlr⟩

/-- Near a point where `g' < 0`, `g` is larger on the left and smaller on the right. -/
private theorem eventually_lt_gt_of_hasDerivAt_neg {g : ℝ → ℝ} {g' x : ℝ}
    (hd : HasDerivAt g g' x) (hneg : g' < 0) :
    (∀ᶠ y in 𝓝[≤] x, g x ≤ g y) ∧ ∀ᶠ y in 𝓝[≥] x, g y ≤ g x := by
  have hs : ∀ᶠ y in 𝓝[≠] x, slope g x y < 0 :=
    (hasDerivAt_iff_tendsto_slope.1 hd).eventually (gt_mem_nhds hneg)
  rw [eventually_nhdsWithin_iff] at hs
  constructor
  · rw [eventually_nhdsWithin_iff]
    filter_upwards [hs] with y hy hyx
    rcases eq_or_lt_of_le (mem_Iic.1 hyx) with h | h
    · rw [h]
    · have := hy h.ne
      rw [slope_def_field, div_neg_iff] at this
      rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
      · linarith
      · linarith
  · rw [eventually_nhdsWithin_iff]
    filter_upwards [hs] with y hy hyx
    rcases eq_or_lt_of_le (mem_Ici.1 hyx) with h | h
    · rw [h]
    · have := hy h.ne'
      rw [slope_def_field, div_neg_iff] at this
      rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · linarith

/-- **The minimum of a constant and a decreasing function.** If `g' < 0` at `x`, then
`min M g` satisfies the inequality at `x` provided the smooth inequality holds where `g < M`
and `G ≤ 0` where `M < g`; where `g(x) = M` there is a concave kink. -/
theorem isKinkSuperAt_min_of_deriv_neg {d c M G x g2 : ℝ} {g g1 : ℝ → ℝ}
    (hg : ∀ᶠ y in 𝓝 x, HasDerivAt g (g1 y) y) (hg2 : HasDerivWithinAt g1 g2 (Ici x) x)
    (hneg : g1 x < 0) (hlt : g x < M → d * g2 + c * g1 x + G ≤ 0) (hgt : M < g x → G ≤ 0) :
    IsKinkSuperAt d c (fun ξ ↦ min M (g ξ)) G x := by
  have hd := hg.self_of_nhds
  have hcont : ContinuousAt g x := hd.continuousAt
  rcases lt_trichotomy (g x) M with h | h | h
  · have he : g =ᶠ[𝓝 x] fun ξ ↦ min M (g ξ) := by
      filter_upwards [hcont.eventually (gt_mem_nhds h)] with y hy
      exact (min_eq_right hy.le).symm
    exact IsKinkSuperAt.congr_of_eventuallyEq (φ := g) (Or.inl ⟨g1, g2, hg, hg2, hlt h⟩) he
  · obtain ⟨hl, hr⟩ := eventually_lt_gt_of_hasDerivAt_neg hd hneg
    have hxM : min M (g x) = M := by rw [h, min_self]
    have hL : HasDerivWithinAt (fun ξ ↦ min M (g ξ)) 0 (Iic x) x := by
      refine (hasDerivWithinAt_const x (Iic x) M).congr_of_eventuallyEq ?_ hxM
      filter_upwards [hl] with y hy
      exact min_eq_left (h ▸ hy)
    have hR : HasDerivWithinAt (fun ξ ↦ min M (g ξ)) (g1 x) (Ici x) x := by
      refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by rw [hxM, h])
      filter_upwards [hr] with y hy
      exact min_eq_right (h ▸ hy)
    exact Or.inr ⟨0, g1 x, hL, hR, hneg⟩
  · have he : (fun _ ↦ M) =ᶠ[𝓝 x] fun ξ ↦ min M (g ξ) := by
      filter_upwards [hcont.eventually (lt_mem_nhds h)] with y hy
      exact (min_eq_left hy.le).symm
    exact IsKinkSuperAt.congr_of_eventuallyEq (φ := fun _ ↦ M)
      (Or.inl ⟨fun _ ↦ 0, 0, Eventually.of_forall fun y ↦ hasDerivAt_const y M,
        hasDerivWithinAt_const x _ 0, by simpa using hgt h⟩) he

/-- **The shift identity in kinked form** (note, (3.10), with the cut-off term). Let `w`
solve `dw'' + cw' + F(w) = 0` (`F` given as the function `Fw` of the variable), `y' = 1 + σ`,
`σ` with right derivative `σ_R` at `x`, and `χ` twice differentiable. Then `min M (w ∘ y + kχ)`
satisfies the inequality at speed `c − ε` at `x`, provided `w'(y(x)) < 0`, `1 + σ(x) > 0`,
`k ≥ 0`, `χ'(x) ≤ 0`, the shift-identity expression is `≤ 0` where the minimum is not active,
and `G ≤ 0` where it is. -/
theorem isKinkSuperAt_slowShift_min {d c ε k M G x : ℝ}
    {w w1 w2 Fw y σ σR χ χ1 χ2 : ℝ → ℝ}
    (hw : ∀ z, HasDerivAt w (w1 z) z) (hw1 : ∀ z, HasDerivAt w1 (w2 z) z)
    (hode : ∀ z, d * w2 z + c * w1 z + Fw z = 0)
    (hy : ∀ z, HasDerivAt y (1 + σ z) z) (hσ : HasDerivWithinAt σ (σR x) (Ici x) x)
    (hχ : ∀ z, HasDerivAt χ (χ1 z) z) (hχ1 : ∀ z, HasDerivAt χ1 (χ2 z) z)
    (hw1x : w1 (y x) < 0) (hσx : 0 < 1 + σ x) (hk : 0 ≤ k) (hχ1x : χ1 x ≤ 0)
    (hlt : w (y x) + k * χ x < M →
      |w1 (y x)| * ((1 + σ x) * (ε + c * σ x) - d * σR x) - σ x * (2 + σ x) * Fw (y x) +
        k * (d * χ2 x + (c - ε) * χ1 x) + (G - Fw (y x)) ≤ 0)
    (hgt : M < w (y x) + k * χ x → G ≤ 0) :
    IsKinkSuperAt d (c - ε) (fun ξ ↦ min M (w (y ξ) + k * χ ξ)) G x := by
  refine isKinkSuperAt_min_of_deriv_neg (g1 := fun ξ ↦ w1 (y ξ) * (1 + σ ξ) + k * χ1 ξ)
    (g2 := w2 (y x) * (1 + σ x) * (1 + σ x) + w1 (y x) * σR x + k * χ2 x)
    (Eventually.of_forall fun z ↦ ((hw (y z)).comp z (hy z)).add ((hχ z).const_mul k)) ?_ ?_
    (fun h ↦ ?_) hgt
  · exact (((hw1 (y x)).comp_hasDerivWithinAt x (hy x).hasDerivWithinAt).mul
      (hσ.const_add 1)).add ((hχ1 x).hasDerivWithinAt.const_mul k)
  · have h1 : w1 (y x) * (1 + σ x) < 0 := mul_neg_of_neg_of_pos hw1x hσx
    have h2 : k * χ1 x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk hχ1x
    linarith
  · have e := hlt h
    rw [abs_of_neg hw1x] at e
    have hx := hode (y x)
    linear_combination e + (1 + σ x) ^ 2 * hx

/-- **Note, Step 3 (b): the compact estimate.** With `A = |w'(y)| ≥ m₀ > 0`, `0 ≤ σ ≤ 1`,
`σ_R = K₁(ε + ρ + σ)` and `μK₁ ≥ 2 + 2c + (3C_F + C_X + C_Q)/m₀` (`0 < μ ≤ d₀`), the shift
expression `A[(1 + σ)(ε + cσ) − d₀σ_R] − σ(2 + σ)F + X + E` is `≤ 0` when `|F| ≤ C_F`,
`X ≤ ρC_X` and `E ≤ ρC_Q`. -/
theorem slowShift_compact_nonpos {A m₀ S SR ε ρ c d₀ μ K₁ F CF X CX CQ E : ℝ}
    (hA : m₀ ≤ A) (hm₀ : 0 < m₀) (hS₀ : 0 ≤ S) (hS₁ : S ≤ 1) (hε : 0 ≤ ε) (hρ : 0 ≤ ρ)
    (hc : 0 ≤ c) (hμd : μ ≤ d₀) (hSR : SR = K₁ * (ε + ρ + S)) (hK : 0 ≤ K₁)
    (hK₁ : 2 + 2 * c + (3 * CF + CX + CQ) / m₀ ≤ μ * K₁) (hF : |F| ≤ CF) (hX : X ≤ ρ * CX)
    (hE : E ≤ ρ * CQ) (hCX : 0 ≤ CX) (hCQ : 0 ≤ CQ) :
    A * ((1 + S) * (ε + c * S) - d₀ * SR) - S * (2 + S) * F + X + E ≤ 0 := by
  have hCF : 0 ≤ CF := (abs_nonneg _).trans hF
  have hA0 : 0 < A := hm₀.trans_le hA
  have hSR0 : 0 ≤ SR := hSR ▸ mul_nonneg hK (by linarith)
  set P := (3 * CF + CX + CQ) / m₀ with hP
  have hP0 : 0 ≤ P := div_nonneg (by linarith) hm₀.le
  -- `μσ_R` dominates each positive term
  have hdom : 2 * (ε + c * S) + (3 * S * CF + ρ * CX + ρ * CQ) / m₀ ≤ μ * SR := by
    have e1 : (3 * S * CF + ρ * CX + ρ * CQ) / m₀ ≤ (ε + ρ + S) * P := by
      rw [hP, mul_div_assoc', div_le_div_iff_of_pos_right hm₀]
      nlinarith [mul_nonneg hε hCF, mul_nonneg hε hCX, mul_nonneg hε hCQ, mul_nonneg hρ hCF,
        mul_nonneg hS₀ hCX, mul_nonneg hS₀ hCQ]
    have e2 : 2 * (ε + c * S) ≤ (ε + ρ + S) * (2 + 2 * c) := by
      nlinarith [mul_nonneg hc hε, mul_nonneg hc hρ]
    have e3 : (ε + ρ + S) * (2 + 2 * c + P) ≤ μ * SR := by
      rw [hSR, ← mul_assoc, mul_comm μ K₁]
      nlinarith [mul_le_mul_of_nonneg_left hK₁ (by linarith : (0 : ℝ) ≤ ε + ρ + S)]
    nlinarith
  have h1 : A * ((1 + S) * (ε + c * S) - d₀ * SR) ≤ A * (2 * (ε + c * S) - μ * SR) := by
    apply mul_le_mul_of_nonneg_left _ hA0.le
    have : (1 + S) * (ε + c * S) ≤ 2 * (ε + c * S) := by
      nlinarith [mul_nonneg hc hS₀]
    nlinarith [mul_le_mul_of_nonneg_right hμd hSR0]
  have h2 : -(S * (2 + S) * F) ≤ A * (3 * S * CF / m₀) := by
    have : -(S * (2 + S) * F) ≤ 3 * S * CF := by
      have hF' : -F ≤ CF := by linarith [neg_abs_le F]
      have hq : 0 ≤ S * (2 + S) := mul_nonneg hS₀ (by linarith)
      have e1 : -(S * (2 + S) * F) ≤ S * (2 + S) * CF := by
        nlinarith [mul_le_mul_of_nonneg_left hF' hq]
      have e2 : S * (2 + S) * CF ≤ 3 * S * CF := by
        have : S * (2 + S) ≤ 3 * S := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right this hCF]
      linarith
    have h3 : 3 * S * CF ≤ A * (3 * S * CF / m₀) := by
      rw [mul_div_assoc', le_div_iff₀ hm₀]
      nlinarith [mul_nonneg (mul_nonneg hS₀ hCF) (sub_nonneg.2 hA)]
    linarith
  have h4 : X + E ≤ A * ((ρ * CX + ρ * CQ) / m₀) := by
    have h5 : ρ * CX + ρ * CQ ≤ A * ((ρ * CX + ρ * CQ) / m₀) := by
      rw [mul_div_assoc', le_div_iff₀ hm₀]
      nlinarith [mul_nonneg (add_nonneg (mul_nonneg hρ hCX) (mul_nonneg hρ hCQ)) (sub_nonneg.2 hA)]
    linarith
  have h6 : A * (2 * (ε + c * S) - μ * SR) + A * (3 * S * CF / m₀) +
      A * ((ρ * CX + ρ * CQ) / m₀) ≤ 0 := by
    have : 2 * (ε + c * S) - μ * SR + 3 * S * CF / m₀ + (ρ * CX + ρ * CQ) / m₀ ≤ 0 := by
      have : 3 * S * CF / m₀ + (ρ * CX + ρ * CQ) / m₀ =
          (3 * S * CF + ρ * CX + ρ * CQ) / m₀ := by ring
      linarith
    nlinarith
  linarith

/-- **Note, Step 3 (f), on `[ξ_c + 1, ξ_c + 2)`: the middle estimate.** With `0 ≤ A ≤ M'`,
`|σ| ≤ S ≤ 1`, `|σ_R| ≤ S + τ`, `|F| ≤ C_F`, `E ≤ −m₁` and
`M'(2ε + 2cS + d(S + τ)) + 3SC_F ≤ m₁`, the shift expression is `≤ 0`. -/
theorem slowShift_middle_nonpos {A M' S SR σv ε c d F CF E m₁ τ : ℝ} (hA0 : 0 ≤ A)
    (hA : A ≤ M') (hσ : |σv| ≤ S) (hS1 : S ≤ 1) (hSR : |SR| ≤ S + τ) (hε : 0 ≤ ε)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hF : |F| ≤ CF) (hE : E ≤ -m₁)
    (hmid : M' * (2 * ε + 2 * c * S + d * (S + τ)) + 3 * S * CF ≤ m₁) :
    A * ((1 + σv) * (ε + c * σv) - d * SR) - σv * (2 + σv) * F + E ≤ 0 := by
  obtain ⟨hσl, hσu⟩ := abs_le.1 hσ
  obtain ⟨hSRl, -⟩ := abs_le.1 hSR
  have hS0 : 0 ≤ S := (abs_nonneg _).trans hσ
  have hB0 : 0 ≤ 2 * ε + 2 * c * S + d * (S + τ) := by
    have : 0 ≤ S + τ := (abs_nonneg _).trans hSR
    positivity
  have hbr : (1 + σv) * (ε + c * σv) - d * SR ≤ 2 * ε + 2 * c * S + d * (S + τ) := by
    have e1 : (1 + σv) * (ε + c * σv) ≤ (1 + σv) * (ε + c * S) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    have e2 : (1 + σv) * (ε + c * S) ≤ 2 * (ε + c * S) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith
  have h1 : A * ((1 + σv) * (ε + c * σv) - d * SR) ≤
      M' * (2 * ε + 2 * c * S + d * (S + τ)) :=
    (mul_le_mul_of_nonneg_left hbr hA0).trans (mul_le_mul_of_nonneg_right hA hB0)
  have h2 : -(σv * (2 + σv) * F) ≤ 3 * S * CF := by
    have h3 : |σv * (2 + σv) * F| ≤ 3 * S * CF := by
      rw [abs_mul, abs_mul]
      have : |2 + σv| ≤ 3 := abs_le.2 ⟨by linarith, by linarith⟩
      have hCF : 0 ≤ CF := (abs_nonneg _).trans hF
      calc |σv| * |2 + σv| * |F| ≤ S * 3 * CF := by
            gcongr
      _ = 3 * S * CF := by ring
    linarith [neg_abs_le (σv * (2 + σv) * F)]
  linarith

end ReactionDiffusionLib.Competition.Internal

end
