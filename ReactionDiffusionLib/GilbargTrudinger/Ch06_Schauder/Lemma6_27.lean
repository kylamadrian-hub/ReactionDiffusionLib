/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Holder
import ReactionDiffusionLib.Proof.Lemma6_27

/-!
# Gilbarg–Trudinger Lemma 6.27: oblique estimate for Poisson's equation near a flat portion

Gilbarg–Trudinger, *Elliptic Partial Differential Equations of Second Order*, §6.7, Lemma 6.27,
p. 125. The space is `ℝⁿ = ℝ^{m+1}` with points `x = (x', xₙ)`, `xₙ = x (Fin.last m)`;
`ℝⁿ₊ = {xₙ > 0}`. A boundary portion `T` on `xₙ = 0` is an open set `T ⊆ ℝ^m` (the variable
`x'`) embedded by `ι x' = (x', 0)`, with `ι(T) ⊆ ∂Ω` (GT p. 66: "open boundary portion").
The boundary operator is (6.60) `N u ≡ a u + Σ bᵢ Dᵢ u` with constants `a`, `b`. The partially
interior norm `|u|*_{2,α;Ω∪T}` is GT (4.29) (p. 66), with `d_x = dist (x, ∂Ω - T)` and
`d_{x,y} = min (d_x, d_y)`.

## Main statements

* `ReactionDiffusionLib.GilbargTrudinger.gt_lemma_6_27`: the estimate of Lemma 6.27.
-/

public section

namespace ReactionDiffusionLib.GilbargTrudinger

open Set
open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Gilbarg–Trudinger Lemma 6.27** (p. 125). "Let `Ω` be a bounded open set in `ℝⁿ₊` with
boundary portion `T` on `xₙ = 0`, and let `u ∈ C²(Ω) ∩ C¹(Ω ∪ T)` satisfy `Δu = f` in `Ω`,
`f ∈ C^α(Ω̄)`, and the boundary condition (6.60), `Nu = φ` on `T`, with `a ≤ 0`, `bₙ > 0` and
`φ ∈ C^{1,α}(T)`. Then
`|u|*_{2,α;Ω∪T} ≤ C(|u|_{0;Ω} + |φ|_{1,α;T} + |f|_{0,α;Ω})`,
where `C = C(n, α, bₙ/|b|, diam Ω)`."

Encoding.
* `C` is chosen after `n = m + 1`, `α`, `θ = bₙ/|b|` and `d = diam Ω`, before `Ω`, `T`, `a`, `b`
  and the functions; the hypotheses `bₙ/‖b‖ = θ` and `Metric.diam Ω = d` make `C` depend on `b`
  and `Ω` only through these numbers, as in GT.
* `u ∈ C¹(Ω ∪ T)`: `u` is continuous on `Ω ∪ ι(T)` and `Du` is the continuous extension of
  `fderiv ℝ u` from `Ω` to `Ω ∪ ι(T)`; `N u = φ` on `T` uses this extension. `Δu = Σᵢ Dᵢᵢ u`.
* `M₀, Mφ, Mf` bound each part of `|u|_{0;Ω}`, `|φ|_{1,α;T}`, `|f|_{0,α;Ω}` (GT (4.5)–(4.6):
  maxima over partial derivatives, tangential ones on `T`); these bounds contain
  `f ∈ C^α(Ω̄)` and, with `φ ∈ C¹(T)`, `φ ∈ C^{1,α}(T)`. The conclusion bounds each part
  `[u]*_{1,0}`, `[u]*_{2,0}`, `[u]*_{2,α}` of `|u|*_{2,α;Ω∪T}` (the part
  `[u]*_{0,0} = |u|_{0;Ω}` is `≤ M₀` by hypothesis). This is equivalent to GT's estimate up to a
  numerical factor in `C`.

* **Normalisation of `b`.** GT normalises `|b| = 1` ((6.61), p. 121, "an inessential
  normalization") and, for `|b| ≠ 1`, replaces `a` by `a/|b|` and `bₙ` by `bₙ/|b|` (p. 123).
  The statement is for the normalised condition `(a/|b|) u + (b/|b|)·Du = φ/|b|`, so the
  `φ`-term on the right carries the factor `1/|b|`.

Recorded deviations: `n ≥ 1` (GT: `n ≥ 2`, p. 9); explicit gradient extension `Du`. -/
theorem gt_lemma_6_27
    {m : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {θ d : ℝ} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {T : Set (EuclideanSpace ℝ (Fin m))}
        {a : ℝ} {b : EuclideanSpace ℝ (Fin (m + 1))}
        {u f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
        {Du : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
        {M₀ Mφ Mf : ℝ},
        let ι : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1)) :=
          fun x' ↦ WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x'.ofLp 0)
        let δ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
          fun x ↦ Metric.infDist x (frontier Ω \ ι '' T)
        IsOpen Ω → Bornology.IsBounded Ω → Metric.diam Ω = d →
        Ω ⊆ {x | 0 < x (Fin.last m)} →
        IsOpen T → ι '' T ⊆ frontier Ω →
        a ≤ 0 → 0 < b (Fin.last m) → b (Fin.last m) / ‖b‖ = θ →
        ContDiffOn ℝ 2 u Ω → ContinuousOn u (Ω ∪ ι '' T) →
        ContinuousOn Du (Ω ∪ ι '' T) → EqOn Du (fderiv ℝ u) Ω →
        (∀ x ∈ Ω, ∑ i, iteratedFDeriv ℝ 2 u x
          ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] = f x) →
        ContDiffOn ℝ 1 φ T →
        (∀ x' ∈ T, a * u (ι x') + Du (ι x') b = φ x') →
        0 ≤ M₀ → 0 ≤ Mφ → 0 ≤ Mf →
        (∀ x ∈ Ω, |u x| ≤ M₀) →
        (∀ x' ∈ T, |φ x'| ≤ Mφ) →
        (∀ j, (∀ x' ∈ T, |fderiv ℝ φ x' (EuclideanSpace.single j 1)| ≤ Mφ) ∧
          HolderOnWith Mφ.toNNReal α (fun x' ↦ fderiv ℝ φ x' (EuclideanSpace.single j 1)) T) →
        (∀ x ∈ Ω, |f x| ≤ Mf) → HolderOnWith Mf.toNNReal α f Ω →
        (∀ i, ∀ x ∈ Ω,
          δ x * |fderiv ℝ u x (EuclideanSpace.single i 1)| ≤ C * (M₀ + Mφ / ‖b‖ + Mf)) ∧
          ∀ i j,
            (∀ x ∈ Ω, δ x ^ 2 * |iteratedFDeriv ℝ 2 u x
                ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤
                  C * (M₀ + Mφ / ‖b‖ + Mf)) ∧
              ∀ x ∈ Ω, ∀ y ∈ Ω,
                min (δ x) (δ y) ^ (2 + (α : ℝ)) *
                    |iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
                      - iteratedFDeriv ℝ 2 u y
                        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤
                  C * (M₀ + Mφ / ‖b‖ + Mf) * dist x y ^ (α : ℝ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.gt_lemma_6_27 hα hα1
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.GilbargTrudinger

end
-- FROZEN_ANCHOR_SUFFIX_END
