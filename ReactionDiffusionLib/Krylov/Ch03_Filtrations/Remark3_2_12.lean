/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.IsFiltrationOfPartitions
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.DyadicSharp
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.DyadicSharpP
import ReactionDiffusionLib.Proof.Krylov_3_2_12

/-!
# Krylov, Remark 3.2.12, inequality (4) (p. 82)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
p. 82: "**12. Remark.** By Hölder's inequality, for any `p ∈ [1,∞]`
`f^#(x) ≤ sup_{n<∞} (⨍_{C_n(x)} |f(y) − f|_n(y)|^p dy)^{1/p} =: f^#_p(x)`.
Observe that for `1 < p < q < ∞` and `f ∈ 𝓛_q(Ω)`
`‖f^#_p‖_{𝓛_q(Ω)} ≤ N(p, q)‖f^#‖_{𝓛_q(Ω)}` (4)
since `f^#_p ≤ 2(𝓜(|f|^p))^{1/p}` and [...]."

Encoding. Chapter 3 setting: `(ℂ_n)` is a filtration of partitions with constant `N₀`
(Definition 3.1.1), `μ` σ-finite (standing assumption, p. 73; also implied by the filtration).
`f` is complex-valued; `f^#` is `dyadicSharp`, `f^#_p` is `dyadicSharpP`, both `[0, ∞]`-valued.
`p, q ∈ ℝ≥0∞` with `1 < p < q < ∞` as printed.

Quantifiers. The filtration `(Ω, μ, ℂ_n)` with constant `N₀` (Definition 3.1.1) is fixed
throughout §3.2. The constant `N` is chosen after `p`, `q` and `N₀`, and before the space, the
measure, the filtration and `f`: it depends only on `p`, `q` and `N₀`. Krylov's argument (Theorems
3.2.4 and 3.2.10) gives such a constant.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

universe u

open MeasureTheory
open scoped ENNReal NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Krylov, Remark 3.2.12, (4) (p. 82).** For `1 < p < q < ∞` there is a constant `N`,
depending only on `p`, `q` and the constant `N₀` of the filtration (`N₀` is fixed throughout §3.2),
such that `‖f^#_p‖_{𝓛_q(Ω)} ≤ N‖f^#‖_{𝓛_q(Ω)}` for every filtration of partitions `(ℂ_n)` with
constant `N₀` and every `f ∈ 𝓛_q(Ω)`. -/
theorem krylov_remark_3_2_12 {p q : ℝ≥0∞} (hp : 1 < p) (hpq : p < q) (hq : q < ⊤)
    (N₀ : ℝ≥0) :
    ∃ N : ℝ≥0, ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
      (L : Set (Ω → ℂ)) (C : ℤ → Set (Set Ω)), IsFiltrationOfPartitions μ L C N₀ →
      ∀ f : Ω → ℂ, MemLp f q μ →
        eLpNorm (dyadicSharpP μ C p f) q μ ≤ (N : ℝ≥0∞) * eLpNorm (dyadicSharp μ C f) q μ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.krylov_remark_3_2_12 hp hpq hq N₀
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.Krylov

end
-- FROZEN_ANCHOR_SUFFIX_END
