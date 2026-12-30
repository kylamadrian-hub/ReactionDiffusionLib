/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.SpeedVIBarrier
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Kink calculus and Clairaut pieces

Internal lemmas for Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a
competition–diffusion model with three species* (arXiv:1910.04217v2), Definition 2.1, p. 12, and
the explicit solutions of Appendix C (pp. 42–45), which are built from the lines
`p s - d p² - R₀` and the envelope `s²/(4d) - R₀` of `ρ - s ρ' + d ρ'² + R₀ = 0`.

* `nonneg_of_right_min`, `nonpos_of_left_min`: one-sided first-order conditions;
* `le_deriv_of_isLocalMin_of_le_right` and the three companions: at an extremum of `ρ - φ`, the
  test slope lies between the one-sided slopes of pieces bounding `ρ` on either side;
* `clairautLine`, `envelope` with their derivatives and residuals.
-/

@[expose] public section

namespace LiuLiuLam.Internal

open Filter Topology Set

variable {f : ℝ → ℝ} {f' x : ℝ}

/-- A right local minimum has a nonnegative derivative. -/
theorem nonneg_of_right_min (hf : HasDerivAt f f' x) (h : ∀ᶠ s in 𝓝[>] x, f x ≤ f s) :
    0 ≤ f' := by
  have ht := (hasDerivAt_iff_tendsto_slope_left_right.1 hf).2
  refine ge_of_tendsto ht ?_
  filter_upwards [h, self_mem_nhdsWithin] with s hs hs'
  rw [slope_def_field]
  exact div_nonneg (by linarith) (by linarith [mem_Ioi.1 hs'])

/-- A left local minimum has a nonpositive derivative. -/
theorem nonpos_of_left_min (hf : HasDerivAt f f' x) (h : ∀ᶠ s in 𝓝[<] x, f x ≤ f s) :
    f' ≤ 0 := by
  have ht := (hasDerivAt_iff_tendsto_slope_left_right.1 hf).1
  refine le_of_tendsto ht ?_
  filter_upwards [h, self_mem_nhdsWithin] with s hs hs'
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [mem_Iio.1 hs'])

variable {ρ φ P : ℝ → ℝ} {s₀ q p : ℝ}

/-- At a local minimum of `ρ - φ`, if `ρ ≤ P` to the right with equality at `s₀`, then
`φ'(s₀) ≤ P'(s₀)`. -/
theorem le_deriv_of_isLocalMin_of_le_right (hφ : HasDerivAt φ q s₀) (hP : HasDerivAt P p s₀)
    (hmin : ∀ᶠ s in 𝓝 s₀, ρ s₀ - φ s₀ ≤ ρ s - φ s) (hle : ∀ᶠ s in 𝓝[>] s₀, ρ s ≤ P s)
    (h0 : P s₀ = ρ s₀) : q ≤ p := by
  have := nonneg_of_right_min (hP.sub hφ) (by
    filter_upwards [nhdsWithin_le_nhds hmin, hle] with s h1 h2
    simp only [Pi.sub_apply]
    linarith)
  linarith

/-- At a local minimum of `ρ - φ`, if `ρ ≤ P` to the left with equality at `s₀`, then
`P'(s₀) ≤ φ'(s₀)`. -/
theorem deriv_le_of_isLocalMin_of_le_left (hφ : HasDerivAt φ q s₀) (hP : HasDerivAt P p s₀)
    (hmin : ∀ᶠ s in 𝓝 s₀, ρ s₀ - φ s₀ ≤ ρ s - φ s) (hle : ∀ᶠ s in 𝓝[<] s₀, ρ s ≤ P s)
    (h0 : P s₀ = ρ s₀) : p ≤ q := by
  have := nonpos_of_left_min (hP.sub hφ) (by
    filter_upwards [nhdsWithin_le_nhds hmin, hle] with s h1 h2
    simp only [Pi.sub_apply]
    linarith)
  linarith

/-- At a local maximum of `ρ - φ`, if `P ≤ ρ` to the right with equality at `s₀`, then
`P'(s₀) ≤ φ'(s₀)`. -/
theorem deriv_le_of_isLocalMax_of_ge_right (hφ : HasDerivAt φ q s₀) (hP : HasDerivAt P p s₀)
    (hmax : ∀ᶠ s in 𝓝 s₀, ρ s - φ s ≤ ρ s₀ - φ s₀) (hge : ∀ᶠ s in 𝓝[>] s₀, P s ≤ ρ s)
    (h0 : P s₀ = ρ s₀) : p ≤ q := by
  have := nonneg_of_right_min (hφ.sub hP) (by
    filter_upwards [nhdsWithin_le_nhds hmax, hge] with s h1 h2
    simp only [Pi.sub_apply]
    linarith)
  linarith

/-- At a local maximum of `ρ - φ`, if `P ≤ ρ` to the left with equality at `s₀`, then
`φ'(s₀) ≤ P'(s₀)`. -/
theorem le_deriv_of_isLocalMax_of_ge_left (hφ : HasDerivAt φ q s₀) (hP : HasDerivAt P p s₀)
    (hmax : ∀ᶠ s in 𝓝 s₀, ρ s - φ s ≤ ρ s₀ - φ s₀) (hge : ∀ᶠ s in 𝓝[<] s₀, P s ≤ ρ s)
    (h0 : P s₀ = ρ s₀) : q ≤ p := by
  have := nonpos_of_left_min (hφ.sub hP) (by
    filter_upwards [nhdsWithin_le_nhds hmax, hge] with s h1 h2
    simp only [Pi.sub_apply]
    linarith)
  linarith

/-- The Clairaut line `p s - d p² - R₀`. -/
noncomputable def clairautLine (d R₀ p : ℝ) (s : ℝ) : ℝ := p * s - d * p ^ 2 - R₀

/-- The envelope `s²/(4d) - R₀` of the Clairaut lines. -/
noncomputable def envelope (d R₀ : ℝ) (s : ℝ) : ℝ := s ^ 2 / (4 * d) - R₀

theorem hasDerivAt_clairautLine (d R₀ p s : ℝ) : HasDerivAt (clairautLine d R₀ p) p s := by
  unfold clairautLine
  simpa using (((hasDerivAt_id s).const_mul p).sub_const (d * p ^ 2)).sub_const R₀

theorem hasDerivAt_envelope (d R₀ s : ℝ) (hd : d ≠ 0) :
    HasDerivAt (envelope d R₀) (s / (2 * d)) s := by
  unfold envelope
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * s) s := by
    simpa using hasDerivAt_pow 2 s
  have := (h1.div_const (4 * d)).sub_const R₀
  convert this using 1
  field_simp
  ring

theorem contDiff_clairautLine (d R₀ p : ℝ) : ContDiff ℝ 1 (clairautLine d R₀ p) := by
  unfold clairautLine; fun_prop

theorem contDiff_envelope (d R₀ : ℝ) : ContDiff ℝ 1 (envelope d R₀) := by
  unfold envelope; fun_prop

/-- Residual of the test slope `q` at a point of the Clairaut line `p`, constant `R₀`. -/
theorem clairautLine_residual (d R₀ p q s : ℝ) :
    clairautLine d R₀ p s - s * q + d * q ^ 2 + R₀ = (q - p) * (d * (q + p) - s) := by
  unfold clairautLine; ring

/-- Residual of the test slope `q` at a point of the envelope, constant `R₀`. -/
theorem envelope_residual (d R₀ q s : ℝ) (hd : d ≠ 0) :
    envelope d R₀ s - s * q + d * q ^ 2 + R₀ = d * (q - s / (2 * d)) ^ 2 := by
  unfold envelope; field_simp; ring

/-- The envelope lies above every Clairaut line. -/
theorem clairautLine_le_envelope (d R₀ p s : ℝ) (hd : 0 < d) :
    clairautLine d R₀ p s ≤ envelope d R₀ s := by
  have := envelope_residual d R₀ p s hd.ne'
  have h2 := clairautLine_residual d R₀ p p s
  have : 0 ≤ d * (p - s / (2 * d)) ^ 2 := by positivity
  nlinarith

end LiuLiuLam.Internal
