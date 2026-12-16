/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.IsFiltrationOfPartitions
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.IsStoppingTime
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.StopAvg
public import Mathlib.Analysis.Complex.Order
import ReactionDiffusionLib.Proof.Krylov_3_1_6

/-!
# Krylov, Lemma 3.1.6 (pp. 75–76)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
pp. 75–76: "**6. Lemma.** Let `ℂ_n`, `n ∈ ℤ`, be a filtration of partitions of `Ω`.
(i) Let `f ∈ 𝓛_{1,loc}(Ω)`, `f ≥ 0`, and let `τ` be a stopping time. Then
`∫_Ω f|_τ(x) I_{τ<∞} μ(dx) = ∫_Ω f(x) I_{τ<∞} μ(dx)`, (1)
`∫_Ω f|_τ(x) μ(dx) = ∫_Ω f(x) μ(dx)`. (2)
(ii) Let `g ∈ 𝓛₁(Ω)`, `g ≥ 0`, and let `λ > 0` be a constant. Then
`τ(x) := inf{n : g|_n(x) > λ}` (`inf ∅ := ∞`) (3)
is a stopping time. Furthermore, we have
`0 ≤ g|_τ(x) I_{τ<∞} ≤ N₀λ`, `|{x : τ(x) < ∞}| ≤ λ⁻¹ ∫_Ω g(x) I_{τ<∞} μ(dx)`. (4)"

Encoding.
* `f ∈ 𝓛_{1,loc}(Ω)` (p. 73: "`f I_A ∈ 𝓛₁(Ω)` for any `A ∈ 𝓕⁰`"): `f` is integrable on every
  measurable set of finite measure. Functions are complex-valued; `f ≥ 0` is the order of
  `ℂ` (`ComplexOrder`: `f` real and nonnegative).
* In (1), (2) the integrands are nonnegative and the integrals are taken in `[0, ∞]` (they may
  be infinite for `f ∈ 𝓛_{1,loc}`); `∫_Ω F I_{τ<∞} dμ` is the integral over `{τ < ∞}`, and for
  `F ≥ 0`, `F = |F|`.
* (3): `τ` with values in `{∞, 0, ±1, ...}` (`WithTop ℤ`) is the infimum of
  `{n : g|_n(x) > λ}`, i.e. `τ(x) = ∞` if this set is empty and otherwise `τ(x)` is its least
  element. The conclusion asserts that such a `τ` exists (the infimum is never `−∞`) and that it
  is a stopping time satisfying (4); `τ` is determined by (3).
* (4): pointwise, "`0 ≤ g|_τ(x) ≤ N₀λ` where `τ(x) < ∞`" (where `τ(x) = ∞` the product
  vanishes); the second inequality with the integral in `[0, ∞]`.
* Standing assumptions on `(Ω, 𝓕, μ)` (completeness, σ-finiteness, `μ(Ω) = ∞`) are not used.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory
open scoped ENNReal NNReal ComplexOrder

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Krylov, Lemma 3.1.6 (pp. 75–76).** Let `(ℂ_n)` be a filtration of partitions.
(i) For `f ∈ 𝓛_{1,loc}(Ω)`, `f ≥ 0`, and a stopping time `τ`, (1) and (2) hold.
(ii) For `g ∈ 𝓛₁(Ω)`, `g ≥ 0`, and `λ > 0`, `τ(x) := inf{n : g|_n(x) > λ}` is a stopping time
satisfying (4). -/
theorem krylov_lemma_3_1_6 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {L : Set (Ω → ℂ)}
    {C : ℤ → Set (Set Ω)} {N₀ : ℝ≥0} (hC : IsFiltrationOfPartitions μ L C N₀) :
    (∀ f : Ω → ℂ, (∀ A, MeasurableSet A → μ A < ∞ → IntegrableOn f A μ) → 0 ≤ f →
      ∀ τ : Ω → WithTop ℤ, IsStoppingTime C τ →
        ∫⁻ x in {x | τ x ≠ ⊤}, ‖stopAvg μ C f τ x‖ₑ ∂μ =
            ∫⁻ x in {x | τ x ≠ ⊤}, ‖f x‖ₑ ∂μ ∧
          ∫⁻ x, ‖stopAvg μ C f τ x‖ₑ ∂μ = ∫⁻ x, ‖f x‖ₑ ∂μ) ∧
    ∀ g : Ω → ℂ, Integrable g μ → 0 ≤ g → ∀ lam : ℝ, 0 < lam →
      ∃ τ : Ω → WithTop ℤ,
        (∀ x, (τ x = ⊤ ∧ ∀ n : ℤ, ¬ (lam : ℂ) < condAvg μ C g n x) ∨
          ∃ n : ℤ, τ x = n ∧ IsLeast {m : ℤ | (lam : ℂ) < condAvg μ C g m x} n) ∧
        IsStoppingTime C τ ∧
        (∀ x, τ x ≠ ⊤ → 0 ≤ stopAvg μ C g τ x ∧ stopAvg μ C g τ x ≤ ((N₀ * lam : ℝ) : ℂ)) ∧
        μ {x | τ x ≠ ⊤} ≤ (ENNReal.ofReal lam)⁻¹ * ∫⁻ x in {x | τ x ≠ ⊤}, ‖g x‖ₑ ∂μ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.krylov_lemma_3_1_6 hC
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.Krylov

end
-- FROZEN_ANCHOR_SUFFIX_END
