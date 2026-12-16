/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Holder
import ReactionDiffusionLib.Proof.Thm6_26

/-!
# Gilbarg–Trudinger Theorem 6.26: the oblique derivative problem for Poisson's equation

Gilbarg–Trudinger, *Elliptic Partial Differential Equations of Second Order*, §6.7, Theorem 6.26,
p. 123. The space is `ℝⁿ = ℝ^{m+1}` with points `x = (x', xₙ)`, `xₙ = x (Fin.last m)`;
`ℝⁿ₊ = {xₙ > 0}`. Functions on the flat piece `T ⊆ {xₙ = 0}` are functions of `x' ∈ ℝ^m`, and
`ι x' = (x', 0)`. The boundary operator is (6.60) `N u ≡ a u + Σ bᵢ Dᵢ u` with constants `a`,
`b = (b₁, …, bₙ)`. The weighted norms are GT (4.6)′ (p. 53) with `d` replaced by `R`:
`|u|′_{k,α} = Σ_{j ≤ k} R^j |D^j u|₀ + R^{k+α} [D^k u]_α`, where `|D^j u|₀` and `[D^k u]_α` are
maxima over the partial derivatives of order `j`, `k` (GT (4.5)).

## Main statements

* `ReactionDiffusionLib.GilbargTrudinger.gt_thm_6_26`: `u ∈ C^{2,α}(B̄₁⁺)` and the estimate
  (6.65).
-/

public section

namespace ReactionDiffusionLib.GilbargTrudinger

open Set
open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Gilbarg–Trudinger Theorem 6.26** (p. 123). "Let `B₁ = B_R(x₀)`, `B₂ = B_{2R}(x₀)` denote
balls with center `x₀ ∈ ℝ̄ⁿ₊`, and let `B₁⁺ = B₁ ∩ ℝⁿ₊`, `B₂⁺ = B₂ ∩ ℝⁿ₊`,
`T = B₂ ∩ {xₙ = 0}`. Suppose that `u ∈ C²(B₂⁺) ∩ C¹(B₂⁺ ∪ T)` satisfies `Δu = f` in `B₂⁺`,
`f ∈ C^α(B̄₂⁺)`, and the boundary condition (6.60), `Nu = φ` on `T`, with `a ≤ 0`, `bₙ > 0` and
`φ ∈ C^{1,α}(T)`. Then `u ∈ C^{2,α}(B̄₁⁺)` and
(6.65) `|u|′_{2,α;B₁⁺} ≤ C(|u|_{0;B₂⁺} + R|φ|′_{1,α;T} + R²|f|′_{0,α;B₂⁺})`,
where `C = C(n, α, bₙ/|b|)`. (Here `| |′` denotes the weighted norms (4.6)′ defined with
respect to `R`.)"

Encoding.
* `C` is chosen after `n = m + 1`, `α` and `θ = bₙ/|b|`, before `x₀, R, a, b` and the functions.
* `T` is `ι⁻¹(B₂)` in the variable `x'`, so `ι(T) = B₂ ∩ {xₙ = 0}`; it may be empty.
* `u ∈ C¹(B₂⁺ ∪ T)`: `u` is continuous on `B₂⁺ ∪ ι(T)` and `Du` is the continuous extension of
  `fderiv ℝ u` from `B₂⁺` to `B₂⁺ ∪ ι(T)`; `N u = φ` on `T` uses this extension.
* `Δu = Σᵢ Dᵢᵢ u`. `f ∈ C^α(B̄₂⁺)`: `f` is uniformly `α`-Hölder on the bounded set `B₂⁺`.
* `φ ∈ C^{1,α}(T)` (GT p. 52, no bar: Hölder on compact subsets of `T`).
* `u ∈ C^{2,α}(B̄₁⁺)`: `D²u` is uniformly `α`-Hölder on `B₁⁺` (`B₁⁺` is bounded and convex, and
  `u ∈ C²(B₁⁺)`, so this is equivalent).
* (6.65): `M₀, Mφ, Mf` bound each part of `|u|_{0;B₂⁺}`, `|φ|′_{1,α;T}`, `|f|′_{0,α;B₂⁺}`; the
  conclusion bounds each part `R|Du|₀`, `R²|D²u|₀`, `R^{2+α}[D²u]_α` of `|u|′_{2,α;B₁⁺}` (its
  part `|u|_{0;B₁⁺} ≤ |u|_{0;B₂⁺}` is immediate). This is equivalent to (6.65) up to a numerical
  factor in `C`.

* **Normalisation of `b`.** GT normalises `|b| = 1` ((6.61), p. 121, "an inessential
  normalization") and, for `|b| ≠ 1`, replaces `a` by `a/|b|` and `bₙ` by `bₙ/|b|` (p. 123).
  The statement is for the normalised condition `(a/|b|) u + (b/|b|)·Du = φ/|b|`, so the
  `φ`-term on the right carries the factor `1/|b|`.

Recorded deviations: `n ≥ 1` (GT: `n ≥ 2`, p. 9); explicit gradient extension `Du`. -/
theorem gt_thm_6_26
    {m : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {θ : ℝ} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {R a : ℝ} {b : EuclideanSpace ℝ (Fin (m + 1))}
        {u f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
        {Du : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ},
        let ι : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1)) :=
          fun x' ↦ WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x'.ofLp 0)
        let B₁ : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
          Metric.ball x₀ R ∩ {x | 0 < x (Fin.last m)}
        let B₂ : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
          Metric.ball x₀ (2 * R) ∩ {x | 0 < x (Fin.last m)}
        let T : Set (EuclideanSpace ℝ (Fin m)) := ι ⁻¹' Metric.ball x₀ (2 * R)
        0 ≤ x₀ (Fin.last m) → 0 < R →
        a ≤ 0 → 0 < b (Fin.last m) → b (Fin.last m) / ‖b‖ = θ →
        ContDiffOn ℝ 2 u B₂ → ContinuousOn u (B₂ ∪ ι '' T) →
        ContinuousOn Du (B₂ ∪ ι '' T) → EqOn Du (fderiv ℝ u) B₂ →
        (∀ x ∈ B₂, ∑ i, iteratedFDeriv ℝ 2 u x
          ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] = f x) →
        (∃ K : ℝ≥0, HolderOnWith K α f B₂) →
        ContDiffOn ℝ 1 φ T →
        (∀ K ⊆ T, IsCompact K → ∃ K_φ : ℝ≥0, HolderOnWith K_φ α (fderiv ℝ φ) K) →
        (∀ x' ∈ T, a * u (ι x') + Du (ι x') b = φ x') →
        (∃ K_u : ℝ≥0, HolderOnWith K_u α (iteratedFDeriv ℝ 2 u) B₁) ∧
          ∀ M₀ Mφ Mf : ℝ, 0 ≤ M₀ → 0 ≤ Mφ → 0 ≤ Mf →
            (∀ x ∈ B₂, |u x| ≤ M₀) →
            (∀ x' ∈ T, |φ x'| ≤ Mφ) →
            (∀ j, (∀ x' ∈ T, R * |fderiv ℝ φ x' (EuclideanSpace.single j 1)| ≤ Mφ) ∧
              ∀ x' ∈ T, ∀ y' ∈ T,
                R ^ (1 + (α : ℝ)) * |fderiv ℝ φ x' (EuclideanSpace.single j 1)
                    - fderiv ℝ φ y' (EuclideanSpace.single j 1)| ≤
                  Mφ * dist x' y' ^ (α : ℝ)) →
            (∀ x ∈ B₂, |f x| ≤ Mf) →
            (∀ x ∈ B₂, ∀ y ∈ B₂, R ^ (α : ℝ) * |f x - f y| ≤ Mf * dist x y ^ (α : ℝ)) →
            (∀ i, ∀ x ∈ B₁, R * |fderiv ℝ u x (EuclideanSpace.single i 1)| ≤
                C * (M₀ + R * Mφ / ‖b‖ + R ^ 2 * Mf)) ∧
              ∀ i j,
                (∀ x ∈ B₁, R ^ 2 * |iteratedFDeriv ℝ 2 u x
                    ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤
                  C * (M₀ + R * Mφ / ‖b‖ + R ^ 2 * Mf)) ∧
                ∀ x ∈ B₁, ∀ y ∈ B₁,
                  R ^ (2 + (α : ℝ)) *
                      |iteratedFDeriv ℝ 2 u x
                          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
                        - iteratedFDeriv ℝ 2 u y
                          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤
                    C * (M₀ + R * Mφ / ‖b‖ + R ^ 2 * Mf) * dist x y ^ (α : ℝ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.gt_thm_6_26 hα hα1
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.GilbargTrudinger

end
-- FROZEN_ANCHOR_SUFFIX_END
