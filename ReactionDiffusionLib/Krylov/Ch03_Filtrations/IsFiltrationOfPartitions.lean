/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.PartCell
public import Mathlib.MeasureTheory.Integral.Average

/-!
# Filtrations of partitions (Krylov, Definition 3.1.1, pp. 73–74)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 3. p. 73: "In this chapter `(Ω, 𝓕, μ)` is a complete measure space with a σ-finite
measure `μ`, such that `μ(Ω) = ∞`. Let `𝓕⁰` be the subset of `𝓕` consisting of all sets `A`
such that `μ(A) < ∞`. By `𝕃` we denote a fixed dense subset of `𝓛₁(Ω) = 𝓛₁(Ω, 𝓕, μ)`. For any
`A ∈ 𝓕` we set `|A| = μ(A)`. For `A ∈ 𝓕⁰` and functions `f` summable on `A` we use the
notation `f_A = ⨍_A f μ(dx) := |A|⁻¹ ∫_A f(x) μ(dx)` for the average value of `f` over `A`."

"**1. Definition.** Let `ℤ = {n : n = 0, ±1, ±2, ...}` and let `(ℂ_n, n ∈ ℤ)` be a sequence of
partitions of `Ω` each consisting of countably many disjoint sets `C ∈ ℂ_n` and such that
`ℂ_n ⊂ 𝓕⁰` for each `n`. [...] We call the sequence `(ℂ_n, n ∈ ℤ)` a *filtration of
partitions* if the following conditions are satisfied.
(i) [...] `inf_{C∈ℂ_n} |C| → ∞` as `n → −∞`, `lim_{n→∞} f_{C_n(x)} = f(x)` (a.e.) `∀ f ∈ 𝕃`.
(ii) The partitions are nested: for each `n` and `C ∈ ℂ_n` there is a (unique) `C' ∈ ℂ_{n−1}`
such that `C ⊂ C'`.
(iii) [...] for any `n`, `C`, and `C'` as in (ii) we have `|C'| ≤ N₀|C|`, where `N₀` is a
constant independent of `n, C, C'`."

Encoding. Functions are complex-valued (Preface, p. xv), so `𝕃 = L` is a set of functions
`Ω → ℂ`; "dense subset of `𝓛₁(Ω)`" is: `L ⊂ 𝓛₁(Ω)` and every `f ∈ 𝓛₁(Ω)` is approximated by
elements of `L` in the seminorm `∫_Ω |f − g| dμ`. The partition `ℂ_n` is a set `C n` of
measurable subsets of finite measure, countable, pairwise disjoint and covering `Ω`. The
average `f_{C_n(x)}` is the Bochner set average. Conditions (ii) and (iii) are imposed on
nonempty cells (for `C = ∅` the set `C'` of (ii) would not be unique). The standing
assumptions on `(Ω, 𝓕, μ)` other than "`𝕃` a fixed dense subset of `𝓛₁(Ω)`" are not part of
the definition; theorems add the ones they use.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

/-- **Krylov, Definition 3.1.1 (pp. 73–74), with the standing assumption on `𝕃` (p. 73).**
`(ℂ_n = C n, n ∈ ℤ)` is a filtration of partitions of `(Ω, μ)` with constant `N₀`, relative
to the dense subset `𝕃 = L` of `𝓛₁(Ω)`. -/
def IsFiltrationOfPartitions {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (L : Set (Ω → ℂ)) (C : ℤ → Set (Set Ω)) (N₀ : ℝ≥0) : Prop :=
  (∀ n, (C n).Countable) ∧ (∀ n, (C n).PairwiseDisjoint id) ∧ (∀ n x, ∃ A ∈ C n, x ∈ A) ∧
  (∀ n, ∀ A ∈ C n, MeasurableSet A ∧ μ A < ∞) ∧
  (∀ f ∈ L, Integrable f μ) ∧
  (∀ f : Ω → ℂ, Integrable f μ → ∀ δ : ℝ≥0∞, δ ≠ 0 →
    ∃ g ∈ L, ∫⁻ x, ‖f x - g x‖ₑ ∂μ < δ) ∧
  Tendsto (fun n => ⨅ A ∈ C n, μ A) atBot (𝓝 ∞) ∧
  (∀ f ∈ L, ∀ᵐ x ∂μ, Tendsto (fun n => ⨍ y in partCell C n x, f y ∂μ) atTop (𝓝 (f x))) ∧
  (∀ n, ∀ A ∈ C n, A.Nonempty → ∃ A' ∈ C (n - 1), A ⊆ A') ∧
  ∀ n, ∀ A ∈ C n, A.Nonempty → ∀ A' ∈ C (n - 1), A ⊆ A' → μ A' ≤ N₀ * μ A

end ReactionDiffusionLib.Krylov

end
