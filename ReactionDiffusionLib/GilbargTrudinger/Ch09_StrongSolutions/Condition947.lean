/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The standing setting (9.47) of Gilbarg–Trudinger §9.7 (p. 244)

Gilbarg–Trudinger, *Elliptic Partial Differential Equations of Second Order*, 2nd ed., §9.7,
p. 244: "we shall assume throughout the rest of this chapter that the operator `L`, as given by
(9.1), is strictly elliptic with bounded coefficients in the domain `Ω`, and accordingly, we fix
constants `γ` and `ν` such that (9.47) `Λ/λ ≤ γ`, `(|b|/λ)², |c|/λ ≤ ν` in `Ω`."

Conventions (Ch. 3, p. 31; Ch. 9, p. 220): `λ(x)`, `Λ(x)` are the minimum and maximum
eigenvalues of `[aⁱʲ(x)]`, so `λ(x)|ξ|² ≤ aⁱʲ(x)ξᵢξⱼ ≤ Λ(x)|ξ|²`; `L` is strictly elliptic if
`λ ≥ λ₀ > 0` for some constant `λ₀`; `|b| = (Σ bᵢ²)^{1/2}` (p. 9).

Encoding.
* `lam` is a constant `λ₀ > 0` with `lam |ξ|² ≤ aⁱʲ(x)ξᵢξⱼ` in `Ω` (strict ellipticity). It is
  the number written `λ` in the conclusions (9.48), (9.50).
* (9.47) is encoded pointwise: for each `x ∈ Ω` there are `l > 0` and `L` with
  `l|ξ|² ≤ aⁱʲ(x)ξᵢξⱼ ≤ L|ξ|²`, `L/l ≤ γ`, `(|b(x)|/l)² ≤ ν`, `|c(x)|/l ≤ ν`. For symmetric
  `[aⁱʲ(x)]` this is equivalent to (9.47) with the eigenvalues: `(λ(x), Λ(x))` is such a pair,
  and every such pair has `l ≤ λ(x)`, `Λ(x) ≤ L`.
* "Bounded coefficients": one bound `K` for `|aⁱʲ|`, `|b|`, `|c|` on `Ω`.
* Not required (weaker hypotheses): symmetry `aⁱʲ = aʲⁱ` (GT (3.1)); measurability of the
  coefficients (not stated by GT).

## Main definitions

* `ReactionDiffusionLib.GilbargTrudinger.Condition947`
-/

@[expose] public section

namespace ReactionDiffusionLib.GilbargTrudinger

/-- The standing setting of Gilbarg–Trudinger §9.7 (p. 244): `L = aⁱʲDᵢⱼ + bⁱDᵢ + c` is
strictly elliptic in `Ω` with constant `lam` (`lam > 0`, `lam |ξ|² ≤ aⁱʲξᵢξⱼ`), has bounded
coefficients in `Ω`, and satisfies (9.47) `Λ/λ ≤ γ`, `(|b|/λ)², |c|/λ ≤ ν` in `Ω`, encoded with
pointwise ellipticity bounds `l, L` in place of the eigenvalues `λ(x), Λ(x)`. -/
def Condition947 {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → ℝ) (lam γ ν : ℝ) : Prop :=
  0 < lam ∧
    (∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) ∧
    (∃ K : ℝ, ∀ x ∈ Ω, (∀ i j, |a x i j| ≤ K) ∧ ‖b x‖ ≤ K ∧ |c x| ≤ K) ∧
    ∀ x ∈ Ω, ∃ l L : ℝ, 0 < l ∧
      (∀ ξ : EuclideanSpace ℝ (Fin n),
        l * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j ∧
          ∑ i, ∑ j, a x i j * ξ i * ξ j ≤ L * ‖ξ‖ ^ 2) ∧
      L / l ≤ γ ∧ (‖b x‖ / l) ^ 2 ≤ ν ∧ |c x| / l ≤ ν

end ReactionDiffusionLib.GilbargTrudinger

end
