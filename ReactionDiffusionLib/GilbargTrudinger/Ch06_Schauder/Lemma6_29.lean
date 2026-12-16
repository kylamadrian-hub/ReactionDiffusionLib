/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
import ReactionDiffusionLib.Proof.Lemma6_29

/-!
# Gilbarg–Trudinger Lemma 6.29: oblique estimate near a flat boundary portion

Gilbarg–Trudinger, *Elliptic Partial Differential Equations of Second Order*, §6.7, Lemma 6.29,
p. 126. The space is `ℝⁿ = ℝ^{m+1}` with points `x = (x', xₙ)`, `xₙ = x (Fin.last m)`;
`ℝⁿ₊ = {xₙ > 0}`. A flat boundary portion `T` on `xₙ = 0` is an open set `T ⊆ ℝ^m` (the variable
`x'`) embedded by `ι x' = (x', 0)`, with `ι(T) ⊆ ∂Ω`. The partially interior norm `|u|*_{2,α;Ω∪T}`
is GT (4.29) (p. 66), with `d_x = dist (x, ∂Ω - T)` and `d_{x,y} = min (d_x, d_y)`.

## Main statements

* `ReactionDiffusionLib.GilbargTrudinger.gt_lemma_6_29`: the estimate (6.73).
-/

public section

namespace ReactionDiffusionLib.GilbargTrudinger

open Set TauCeti.PDE
open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Gilbarg–Trudinger Lemma 6.29** (p. 126). Let `Ω` be a bounded open set in `ℝⁿ₊` with a
boundary portion `T` on `xₙ = 0`. Suppose that `u ∈ C^{2,α}(Ω ∪ T)` is a solution in `Ω` of
`L u = f` satisfying (6.72) `N(x') u ≡ γ(x') u + Σ βᵢ(x') Dᵢ u = φ(x')`, `x' ∈ T`, where
`|βₙ| ≥ κ > 0`. Assume (6.2) (`aⁱʲ ξᵢ ξⱼ ≥ λ |ξ|²` in `Ω`), `f ∈ C^α(Ω̄)`, `φ ∈ C^{1,α}(T̄)`,
`aⁱʲ, bⁱ, c ∈ C^α(Ω̄)` and `γ, βᵢ ∈ C^{1,α}(T̄)` with `|aⁱʲ, bⁱ, c|_{0,α;Ω}, |γ, βᵢ|_{1,α;T} ≤ Λ`.
Then (6.73) `|u|*_{2,α;Ω∪T} ≤ C (|u|_{0;Ω} + |φ|_{1,α;T} + |f|_{0,α;Ω})` with
`C = C(n, α, λ, Λ, κ, diam Ω)`.

Encoding: `C` is chosen after `n = m + 1, α, λ, Λ, κ` and `d = diam Ω`, before `Ω`. `M₀, Mφ, Mf`
bound each part of `|u|_{0;Ω}`, `|φ|_{1,α;T}`, `|f|_{0,α;Ω}`; the conclusion bounds each part
`[u]*_{1,0}`, `[u]*_{2,0}`, `[u]*_{2,α}` of `|u|*_{2,α;Ω∪T}` (the part `[u]*_{0,0} = |u|_{0;Ω}` is
`≤ M₀` by hypothesis); this is equivalent to (6.73) up to a numerical factor in `C`. The
coefficient bounds bound the sup and the Hölder seminorm separately by `Λ` (weaker than GT's bound
on their sum). `u ∈ C^{2,α}(Ω ∪ T)`: `u ∈ C(Ω ∪ T) ∩ C²(Ω)`, `Du` the continuous extension of
`fderiv ℝ u` to `Ω ∪ T`, and `D²u` uniformly `α`-Hölder on `K ∩ Ω` for every compact
`K ⊆ Ω ∪ T` (continuity of `D²u` up to `T` is not required).

Recorded deviations: `n ≥ 1` (GT: `n ≥ 2`, p. 9); `aⁱʲ = aʲⁱ` (6.1) is not assumed; explicit
gradient extension `Du`. -/
theorem gt_lemma_6_29
    {m : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {lam Lam κ d : ℝ} (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {T : Set (EuclideanSpace ℝ (Fin m))}
        {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
        {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
        {c u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
        {β : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1))}
        {γ φ : EuclideanSpace ℝ (Fin m) → ℝ}
        {Du : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
        {M₀ Mφ Mf : ℝ},
        let ι : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1)) :=
          fun x' ↦ WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x'.ofLp 0)
        let δ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
          fun x ↦ Metric.infDist x (frontier Ω \ ι '' T)
        IsOpen Ω → Bornology.IsBounded Ω → Metric.diam Ω = d →
        Ω ⊆ {x | 0 < x (Fin.last m)} →
        IsOpen T → ι '' T ⊆ frontier Ω →
        (∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin (m + 1)),
          lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) →
        (∀ i j, (∀ x ∈ Ω, |a x i j| ≤ Lam) ∧ HolderOnWith Lam.toNNReal α (fun x ↦ a x i j) Ω) →
        (∀ i, (∀ x ∈ Ω, |b x i| ≤ Lam) ∧ HolderOnWith Lam.toNNReal α (fun x ↦ b x i) Ω) →
        ((∀ x ∈ Ω, |c x| ≤ Lam) ∧ HolderOnWith Lam.toNNReal α c Ω) →
        ContDiffOn ℝ 1 β T →
        (∀ i, (∀ x' ∈ T, |β x' i| ≤ Lam) ∧
          ∀ j, (∀ x' ∈ T, |fderiv ℝ (fun y ↦ β y i) x' (EuclideanSpace.single j 1)| ≤ Lam) ∧
            HolderOnWith Lam.toNNReal α
              (fun x' ↦ fderiv ℝ (fun y ↦ β y i) x' (EuclideanSpace.single j 1)) T) →
        ContDiffOn ℝ 1 γ T → (∀ x' ∈ T, |γ x'| ≤ Lam) →
        (∀ j, (∀ x' ∈ T, |fderiv ℝ γ x' (EuclideanSpace.single j 1)| ≤ Lam) ∧
          HolderOnWith Lam.toNNReal α (fun x' ↦ fderiv ℝ γ x' (EuclideanSpace.single j 1)) T) →
        (∀ x' ∈ T, κ ≤ |β x' (Fin.last m)|) →
        0 ≤ M₀ → 0 ≤ Mφ → 0 ≤ Mf →
        ContinuousOn u (Ω ∪ ι '' T) → ContDiffOn ℝ 2 u Ω →
        (∀ K ⊆ Ω ∪ ι '' T, IsCompact K →
          ∃ K_u : ℝ≥0, HolderOnWith K_u α (iteratedFDeriv ℝ 2 u) (K ∩ Ω)) →
        ContinuousOn Du (Ω ∪ ι '' T) → EqOn Du (fderiv ℝ u) Ω →
        (∀ x ∈ Ω, |u x| ≤ M₀) →
        ContDiffOn ℝ 1 φ T → (∀ x' ∈ T, |φ x'| ≤ Mφ) →
        (∀ j, (∀ x' ∈ T, |fderiv ℝ φ x' (EuclideanSpace.single j 1)| ≤ Mφ) ∧
          HolderOnWith Mφ.toNNReal α (fun x' ↦ fderiv ℝ φ x' (EuclideanSpace.single j 1)) T) →
        (∀ x' ∈ T, γ x' * u (ι x') + Du (ι x') (β x') = φ x') →
        (∀ x ∈ Ω, |nonDivergenceOp a b c u x| ≤ Mf) →
        HolderOnWith Mf.toNNReal α (nonDivergenceOp a b c u) Ω →
        (∀ i, ∀ x ∈ Ω,
          δ x * |fderiv ℝ u x (EuclideanSpace.single i 1)| ≤ C * (M₀ + Mφ + Mf)) ∧
          ∀ i j,
            (∀ x ∈ Ω, δ x ^ 2 * |iteratedFDeriv ℝ 2 u x
                ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤ C * (M₀ + Mφ + Mf)) ∧
              ∀ x ∈ Ω, ∀ y ∈ Ω,
                min (δ x) (δ y) ^ (2 + (α : ℝ)) *
                    |iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
                      - iteratedFDeriv ℝ 2 u y
                        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤
                  C * (M₀ + Mφ + Mf) * dist x y ^ (α : ℝ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.gt_lemma_6_29 hα hα1 hlam hLam hκ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.GilbargTrudinger

end
-- FROZEN_ANCHOR_SUFFIX_END
