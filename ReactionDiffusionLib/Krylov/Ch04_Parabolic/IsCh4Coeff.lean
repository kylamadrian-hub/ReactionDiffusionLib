/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Measure.AEMeasurable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The coefficients of the Chapter 4 model operator (Krylov, p. 93)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 4, p. 93: "In this chapter we consider the operator `Lu(t,x) = a^{ij}(t) u_{x^i x^j}(t,x)`
(1) with coefficients depending only on `t ∈ ℝ` and such that `a^{ij} = a^{ji}` and
`κ^{-1}|ξ|² ≥ a^{ij}(t) ξ^i ξ^j ≥ κ|ξ|²` for all `t ∈ ℝ` and `ξ ∈ ℝ^d`, where `κ ∈ (0,1)` is a
fixed constant."

Measurability of `a` is the book's standing convention: Preface, p. xvi ("Generally, speaking
about functions on `ℝ^d`, we mean Lebesgue measurable functions"); Chapter 2, §1, p. 45 ("The
coefficients `a^{ij}` are assumed to depend only on `t` and to be at least measurable");
Definition 1.4.1, p. 14 ("real-valued measurable functions"). Lebesgue measurability of a
function on `ℝ` is encoded as `AEMeasurable` with respect to `volume` (equivalent). The
summation convention is used (Preface, p. xiv).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory

variable {d : ℕ}

/-- **Krylov, p. 93 (with pp. xvi, 45).** The coefficients `a = (a^{ij}(t))` of the Chapter 4
operator: Lebesgue measurable in `t`, symmetric, and `κ|ξ|² ≤ a^{ij}(t) ξ^i ξ^j ≤ κ^{-1}|ξ|²`
for all `t ∈ ℝ`, `ξ ∈ ℝ^d`. (The standing assumption `κ ∈ (0,1)` is a hypothesis of each
theorem.) -/
def IsCh4Coeff (κ : ℝ) (a : ℝ → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ i j, AEMeasurable (fun t => a t i j) volume) ∧ (∀ t i j, a t i j = a t j i) ∧
  ∀ (t : ℝ) (ξ : Fin d → ℝ),
    κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a t i j * ξ i * ξ j ∧
      ∑ i, ∑ j, a t i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2

end ReactionDiffusionLib.Krylov

end
