/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.GirardinLam.Internal.Rescale
public import ReactionDiffusionLib.Competition.Internal.Wave.WaveCompactness
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Rescaling of the `F_δ` wave system on a set

The change of variables of L. Girardin, K.-Y. Lam, *Invasion of open space by two competitors*,
Proc. London Math. Soc. 2019 (arXiv:1803.00454v5), §4.1.4, for solutions of the wave system of
`F_δ : (u, v) ↦ (u(1 + δ − u − av), rv(1 − 2δ − v − bu))` on a set, written as a first-order
system (as `ReactionDiffusionLib.Competition.Internal.Wave.IsLVSolOn`).

## Main definitions

* `GirardinLam.Internal.IsLVDeltaSolOn`
* `GirardinLam.Internal.rescaleP`, `rescaleQ`: the change of variables for the derivatives.

## Main statements

* `GirardinLam.Internal.isLVSolOn_rescale_iff`
-/

@[expose] public section

namespace GirardinLam.Internal

open Set ReactionDiffusionLib.Competition.Internal.Wave

/-- The functions `(U, P, V, Q)` solve the wave system of `F_δ` on the set `S`, written as a
first-order system: `U' = P`, `P' = −cP − U(1 + δ − U − aV)`, `V' = Q`,
`Q' = (−cQ − rV(1 − 2δ − V − bU))/d` at every point of `S`. -/
def IsLVDeltaSolOn (d r a b δ c : ℝ) (S : Set ℝ) (U P V Q : ℝ → ℝ) : Prop :=
  ∀ x ∈ S, HasDerivAt U (P x) x ∧
    HasDerivAt P (-(c * P x) - U x * (1 + δ - U x - a * V x)) x ∧
    HasDerivAt V (Q x) x ∧
    HasDerivAt Q ((-(c * Q x) - r * V x * (1 - 2 * δ - V x - b * U x)) / d) x

/-- The derivative of the first profile in the variables of §4.1.4:
`ξ ↦ P(ξ/√(1 + δ))/((1 + δ)√(1 + δ))`. -/
noncomputable def rescaleP (δ : ℝ) (P : ℝ → ℝ) : ℝ → ℝ :=
  fun ξ => P (ξ / Real.sqrt (1 + δ)) / ((1 + δ) * Real.sqrt (1 + δ))

/-- The derivative of the second profile in the variables of §4.1.4:
`ξ ↦ Q(ξ/√(1 + δ))/((1 − 2δ)√(1 + δ))`. -/
noncomputable def rescaleQ (δ : ℝ) (Q : ℝ → ℝ) : ℝ → ℝ :=
  fun ξ => Q (ξ / Real.sqrt (1 + δ)) / ((1 - 2 * δ) * Real.sqrt (1 + δ))

/-- For `δ = 0` the first-order `F_δ` system is the Lotka–Volterra wave system. -/
theorem isLVDeltaSolOn_zero {d r a b c : ℝ} {S : Set ℝ} {U P V Q : ℝ → ℝ} :
    IsLVDeltaSolOn d r a b 0 c S U P V Q ↔ IsLVSolOn d r a b c S U P V Q := by
  simp [IsLVDeltaSolOn, IsLVSolOn]

/-- `ξ ↦ f(ξ/s)/m` has derivative `D/(ms)` at `ξ` iff `f` has derivative `D` at `ξ/s`. -/
theorem hasDerivAt_comp_div_div_iff {f : ℝ → ℝ} {s m D ξ : ℝ} (hs : s ≠ 0) (hm : m ≠ 0) :
    HasDerivAt (fun ξ => f (ξ / s) / m) (D / (m * s)) ξ ↔ HasDerivAt f D (ξ / s) := by
  constructor
  · intro h
    have hξ : s * (ξ / s) = ξ := by field_simp
    have h' : HasDerivAt (fun ξ => f (ξ / s) / m) (D / (m * s)) (s * (ξ / s)) := by
      rw [hξ]
      exact h
    have h2 := (h'.comp (ξ / s) ((hasDerivAt_id' (ξ / s)).const_mul s)).const_mul m
    have hf : f = fun x => m * ((fun ξ => f (ξ / s) / m) ∘ fun y => s * y) x := by
      funext x
      simp only [Function.comp_apply, mul_div_cancel_left₀ _ hs, mul_div_cancel₀ _ hm]
    have hD : m * (D / (m * s) * (s * 1)) = D := by field_simp
    rw [hD] at h2
    rw [hf]
    exact h2
  · intro h
    have h2 := (h.comp ξ ((hasDerivAt_id' ξ).div_const s)).div_const m
    have hD : D * (1 / s) / m = D / (m * s) := by field_simp
    rw [hD] at h2
    exact h2

private theorem rescale_alg_P (s σ τ a c u v p : ℝ) (hs : s ≠ 0) (hσ : s ^ 2 = σ)
    (hτ : τ ≠ 0) :
    -(c / s * (p / (σ * s))) - u / σ * (1 - u / σ - τ * a / σ * (v / τ)) =
      (-(c * p) - u * (σ - u - a * v)) / (σ * s * s) := by
  subst hσ
  field_simp

private theorem rescale_alg_Q (s σ τ r b c u v q : ℝ) (hs : s ≠ 0) (hσ : s ^ 2 = σ)
    (hτ : τ ≠ 0) :
    -(c / s * (q / (τ * s))) - τ * r / σ * (v / τ) * (1 - v / τ - σ * b / τ * (u / σ)) =
      (-(c * q) - r * v * (τ - v - b * u)) / (τ * s * s) := by
  subst hσ
  field_simp

/-- **Rescaling of the `F_δ` system** (§4.1.4), for the first-order wave system on a set:
`(U, P, V, Q)` solves the `F_δ` wave system at speed `c` on `S` iff the rescaled functions solve
the Lotka–Volterra wave system with parameters `(r_δ, a_δ, b_δ)` at speed `c/√(1 + δ)` on
`{ξ | ξ/√(1 + δ) ∈ S}`. -/
theorem isLVSolOn_rescale_iff {d r a b δ c : ℝ} {S : Set ℝ} {U P V Q : ℝ → ℝ} (hδ₁ : -1 < δ)
    (hδ₂ : δ < 1 / 2) :
    IsLVDeltaSolOn d r a b δ c S U P V Q ↔
      IsLVSolOn d (deltaR r δ) (deltaA a δ) (deltaB b δ) (c / Real.sqrt (1 + δ))
        ((fun ξ => ξ / Real.sqrt (1 + δ)) ⁻¹' S)
        (rescaleU δ U) (rescaleP δ P) (rescaleV δ V) (rescaleQ δ Q) := by
  have hs := (sqrt_one_add_pos hδ₁).ne'
  have h1 : (1 + δ) ≠ 0 := by linarith
  have h2 : (1 - 2 * δ) ≠ 0 := by linarith
  have hss : Real.sqrt (1 + δ) ^ 2 = 1 + δ := Real.sq_sqrt (by linarith)
  have key (ξ : ℝ) :
      (HasDerivAt (rescaleU δ U) (rescaleP δ P ξ) ξ ∧
        HasDerivAt (rescaleP δ P) (-(c / Real.sqrt (1 + δ) * rescaleP δ P ξ) -
          rescaleU δ U ξ * (1 - rescaleU δ U ξ - deltaA a δ * rescaleV δ V ξ)) ξ ∧
        HasDerivAt (rescaleV δ V) (rescaleQ δ Q ξ) ξ ∧
        HasDerivAt (rescaleQ δ Q) ((-(c / Real.sqrt (1 + δ) * rescaleQ δ Q ξ) -
          deltaR r δ * rescaleV δ V ξ *
            (1 - rescaleV δ V ξ - deltaB b δ * rescaleU δ U ξ)) / d) ξ) ↔
      (fun x => HasDerivAt U (P x) x ∧
        HasDerivAt P (-(c * P x) - U x * (1 + δ - U x - a * V x)) x ∧
        HasDerivAt V (Q x) x ∧
        HasDerivAt Q ((-(c * Q x) - r * V x * (1 - 2 * δ - V x - b * U x)) / d) x)
        (ξ / Real.sqrt (1 + δ)) := by
    refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
    · exact hasDerivAt_comp_div_div_iff hs h1
    · have e : -(c / Real.sqrt (1 + δ) * rescaleP δ P ξ) -
          rescaleU δ U ξ * (1 - rescaleU δ U ξ - deltaA a δ * rescaleV δ V ξ) = _ :=
        rescale_alg_P _ _ _ a c _ _ _ hs hss h2
      rw [e]
      exact hasDerivAt_comp_div_div_iff hs (mul_ne_zero h1 hs)
    · exact hasDerivAt_comp_div_div_iff hs h2
    · have e : -(c / Real.sqrt (1 + δ) * rescaleQ δ Q ξ) -
          deltaR r δ * rescaleV δ V ξ * (1 - rescaleV δ V ξ - deltaB b δ * rescaleU δ U ξ) = _ :=
        rescale_alg_Q _ _ _ r b c _ _ _ hs hss h2
      rw [e, div_right_comm]
      exact hasDerivAt_comp_div_div_iff hs (mul_ne_zero h2 hs)
  constructor
  · intro h ξ hξ
    exact (key ξ).2 (h _ hξ)
  · intro h x hx
    have hx' : Real.sqrt (1 + δ) * x / Real.sqrt (1 + δ) = x := mul_div_cancel_left₀ _ hs
    have := (key (Real.sqrt (1 + δ) * x)).1 (h _ (by rw [mem_preimage, hx']; exact hx))
    rw [hx'] at this
    exact this

end GirardinLam.Internal

end
