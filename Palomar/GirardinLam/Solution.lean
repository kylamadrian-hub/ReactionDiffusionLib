/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.GirardinLam.Thm1_1_i
public import ReactionDiffusionLib.Papers.GirardinLam.Thm1_1_ii
public import ReactionDiffusionLib.Papers.GirardinLam.Thm1_1_iii
public import ReactionDiffusionLib.Papers.GirardinLam.Thm1_2
public import ReactionDiffusionLib.Papers.GirardinLam.Thm1_3

/-!
# Girardin–Lam, Theorems 1.1–1.3: proofs

Each theorem of `Palomar.GirardinLam.Challenge` is the theorem of the same statement in the
library, `GirardinLam.thm1_1_i`, `GirardinLam.thm1_1_ii`, `GirardinLam.thm1_1_iii`,
`GirardinLam.thm1_2` and `GirardinLam.thm1_3`. `IsC12On`, `IsLVClassicalSolution`, `lvUStar` and
`lvVStar` are imported from the library unchanged; Comparator checks that they are identical to the
Challenge's. The definitions of the namespace `GirardinLam2019` below are the Challenge's, in the
same order; they have the bodies of the library definitions
`ReactionDiffusionLib.IsLVTravelingWave`, `GirardinLam.fSpeed`, `GirardinLam.fSpeedInv`,
`GirardinLam.cNlp` and `GirardinLam.lambdaV`, and the library theorems apply to them by unfolding.
-/

@[expose] public section

namespace GirardinLam2019

open Filter Topology ReactionDiffusionLib ReactionDiffusionLib.Competition

/-- A `C²` travelling wave of speed `c` of the Lotka–Volterra competition system:
`U'' + cU' + U(1 − U − aV) = 0`, `dV'' + cV' + rV(1 − V − bU) = 0`, connecting
`(u⋆, v⋆)` at `−∞` to `(0, 1)` at `+∞`. -/
def IsLVTravelingWave (d r a b c : ℝ) (U V : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 U ∧ ContDiff ℝ 2 V ∧
    (∀ ξ, deriv (deriv U) ξ + c * deriv U ξ + U ξ * (1 - U ξ - a * V ξ) = 0) ∧
    (∀ ξ, d * deriv (deriv V) ξ + c * deriv V ξ + r * V ξ * (1 - V ξ - b * U ξ) = 0) ∧
    Tendsto U atBot (𝓝 (lvUStar a b)) ∧ Tendsto V atBot (𝓝 (lvVStar a b)) ∧
    Tendsto U atTop (𝓝 0) ∧ Tendsto V atTop (𝓝 1)

/-- **The function `f` of (1.3)** (p. 5): `f(c) = c − √(c² − 4(1 − a)) + 2√a`. Total function of
`c`; the paper's domain is `c ≥ 2√(1 − a)` (for smaller `c` the Mathlib square root returns `0`;
every use in the theorems is at `c ≥ c_LLW ≥ 2√(1 − a)`). -/
noncomputable def fSpeed (a c : ℝ) : ℝ :=
  c - Real.sqrt (c ^ 2 - 4 * (1 - a)) + 2 * Real.sqrt a

/-- **The inverse `f⁻¹` of (1.3)** (p. 5), by the printed formula
`f⁻¹(c̃) = c̃/2 − √a + 2(1 − a)/(c̃ − 2√a)`; the paper's domain is `c̃ ∈ (2√a, 2(√(1 − a) + √a)]`
(at `c̃ = 2√a` the Lean division returns `0`; it is used only at `c̃ = 2√(rd) ≥ 2 > 2√a`). -/
noncomputable def fSpeedInv (a c : ℝ) : ℝ :=
  c / 2 - Real.sqrt a + 2 * (1 - a) / (c - 2 * Real.sqrt a)

/-- **`c_nlp = f⁻¹(2√(rd))`** (Theorem 1.1(2), p. 6). The printed closed form is part of the
conclusion of `thm1_1_ii`. -/
noncomputable def cNlp (d r a : ℝ) : ℝ :=
  fSpeedInv a (2 * Real.sqrt (r * d))

/-- **`λ_v(c) = (c − √(c² − 4rd))/(2d)`** (p. 6). Total function of `c`; the paper's domain is
`c ≥ 2√(rd)`, and it is used (Theorem 1.2) only there. -/
noncomputable def lambdaV (d r c : ℝ) : ℝ :=
  (c - Real.sqrt (c ^ 2 - 4 * r * d)) / (2 * d)

theorem thm1_1_i {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 1 < b)
    (hu₀ : Continuous u₀) (hu₀I : ∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1) (hu₀ne : u₀ ≠ 0)
    (hu₀supp : ∃ x₀ : ℝ, tsupport u₀ ⊆ Set.Iic x₀)
    (hv₀ : Continuous v₀) (hv₀I : ∀ x, v₀ x ∈ Set.Icc (0 : ℝ) 1) (hv₀ne : v₀ ≠ 0)
    (hv₀supp : HasCompactSupport v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v)
    (hrd : 2 * Real.sqrt (r * d) < 2) :
    (∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 0 ≤ x → |v t x| ≤ η) ∧
      (∀ ε, 0 < ε → ε < 2 → ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 0 ≤ x → x < (2 - ε) * t →
        |u t x - 1| ≤ η) ∧
      (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (2 + ε) * t < x → |u t x| ≤ η) :=
  GirardinLam.thm1_1_i
    hd hr ha₀ ha₁ hb hu₀ hu₀I hu₀ne hu₀supp hv₀ hv₀I hv₀ne hv₀supp hsol hrd

theorem thm1_1_ii {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 1 < b)
    (hu₀ : Continuous u₀) (hu₀I : ∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1) (hu₀ne : u₀ ≠ 0)
    (hu₀supp : ∃ x₀ : ℝ, tsupport u₀ ⊆ Set.Iic x₀)
    (hv₀ : Continuous v₀) (hv₀I : ∀ x, v₀ x ∈ Set.Icc (0 : ℝ) 1) (hv₀ne : v₀ ≠ 0)
    (hv₀supp : HasCompactSupport v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v)
    (hrd₁ : 2 < 2 * Real.sqrt (r * d))
    (hrd₂ : 2 * Real.sqrt (r * d) < 2 * (Real.sqrt (1 - a) + Real.sqrt a))
    (hNP : ∃ c' < cNlp d r a, ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c' U V ∧
      ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) :
    cNlp d r a = Real.sqrt (r * d) - Real.sqrt a + (1 - a) / (Real.sqrt (r * d) - Real.sqrt a) ∧
      cNlp d r a < 2 ∧
      (∀ ε, 0 < ε → ε < cNlp d r a → ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 0 ≤ x →
        x < (cNlp d r a - ε) * t → |u t x - 1| + |v t x| ≤ η) ∧
      (∀ ε, 0 < ε → ε < (2 * Real.sqrt (r * d) - cNlp d r a) / 2 → ∀ η > (0 : ℝ),
        ∀ᶠ t in atTop, ∀ x, (cNlp d r a + ε) * t < x → x < (2 * Real.sqrt (r * d) - ε) * t →
        |u t x| + |v t x - 1| ≤ η) ∧
      (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (2 * Real.sqrt (r * d) + ε) * t < x →
        |u t x| + |v t x| ≤ η) :=
  GirardinLam.thm1_1_ii
    hd hr ha₀ ha₁ hb hu₀ hu₀I hu₀ne hu₀supp hv₀ hv₀I hv₀ne hv₀supp hsol hrd₁ hrd₂ hNP

theorem thm1_1_iii {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 1 < b)
    (hu₀ : Continuous u₀) (hu₀I : ∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1) (hu₀ne : u₀ ≠ 0)
    (hu₀supp : ∃ x₀ : ℝ, tsupport u₀ ⊆ Set.Iic x₀)
    (hv₀ : Continuous v₀) (hv₀I : ∀ x, v₀ x ∈ Set.Icc (0 : ℝ) 1) (hv₀ne : v₀ ≠ 0)
    (hv₀supp : HasCompactSupport v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v)
    (hrd₁ : 2 ≤ 2 * Real.sqrt (r * d))
    (hrd₂ : 2 * (Real.sqrt (1 - a) + Real.sqrt a) ≤ 2 * Real.sqrt (r * d) ∨
      ∀ (c' : ℝ) (U V : ℝ → ℝ), IsLVTravelingWave d r a b c' U V → (∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) →
        cNlp d r a ≤ c') :
    (∀ c₀ > (0 : ℝ), (∃ c₁ > c₀, ∀ (c' : ℝ) (U V : ℝ → ℝ), IsLVTravelingWave d r a b c' U V →
        (∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) → c₁ ≤ c') →
        ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 0 ≤ x → x < c₀ * t → |u t x - 1| + |v t x| ≤ η) ∧
      (∀ c₀ : ℝ, (∃ c' < c₀, ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c' U V ∧
          ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) →
        ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, c₀ * t < x →
          x < (2 * Real.sqrt (r * d) - ε) * t → |u t x| + |v t x - 1| ≤ η) ∧
      (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (2 * Real.sqrt (r * d) + ε) * t < x →
        |u t x| + |v t x| ≤ η) :=
  GirardinLam.thm1_1_iii
    hd hr ha₀ ha₁ hb hu₀ hu₀I hu₀ne hu₀supp hv₀ hv₀I hv₀ne hv₀supp hsol hrd₁ hrd₂

theorem thm1_2 {d r a b c₁ c₂ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 1 < b)
    (hc₁ : 2 * Real.sqrt (r * d) ≤ c₁) (hc₂₁ : c₂ ≤ c₁)
    (hc₂ : ∀ c'' > c₂, ∃ c' < c'', ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c' U V ∧
      ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ)
    (hu₀ : Continuous u₀) (hu₀I : ∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1)
    (hv₀ : Continuous v₀) (hv₀I : ∀ x, v₀ x ∈ Set.Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v)
    (hspeed : IsLUB {c : ℝ | 0 < c ∧ ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 0 ≤ x → x ≤ c * t →
      |u t x - 1| + |v t x| ≤ η} c₂)
    (hv : (∃ M : ℝ, ∀ x, |v 0 x * Real.exp (lambdaV d r c₁ * x)| ≤ M) ∨
      ∀ c' > c₁, ∃ c : ℝ, (0 < c ∧ ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, c * t ≤ x →
        |v t x| ≤ η) ∧ c < c') :
    fSpeed a c₂ ≤ c₁ :=
  GirardinLam.thm1_2
    hd hr ha₀ ha₁ hb hc₁ hc₂₁ hc₂ hu₀ hu₀I hv₀ hv₀I hsol hspeed hv

theorem thm1_3 {d r a b c₁ c₂ : ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 1 < b)
    (hc₁ : 2 * Real.sqrt (r * d) < c₁) (hc₂₁ : c₂ < c₁)
    (hc₂ : ∃ c' < c₂, ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c' U V ∧ ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ)
    (hf : fSpeed a c₂ < c₁) :
    ∃ u₀ v₀ : ℝ → ℝ, Continuous u₀ ∧ Continuous v₀ ∧
      (∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1 ∧ v₀ x ∈ Set.Icc (0 : ℝ) 1) ∧ u₀ ≠ 0 ∧ v₀ ≠ 0 ∧
      ∀ u v : ℝ → ℝ → ℝ, IsLVClassicalSolution d r a b u₀ v₀ u v →
        (∀ ε, 0 < ε → ε < c₂ → ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, x < (c₂ - ε) * t →
          |u t x - 1| + |v t x| ≤ η) ∧
        (∀ ε, 0 < ε → ε < (c₁ - c₂) / 2 → ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x,
          (c₂ + ε) * t < x → x < (c₁ - ε) * t → |u t x| + |v t x - 1| ≤ η) ∧
        (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (c₁ + ε) * t < x →
          |u t x| + |v t x| ≤ η) :=
  GirardinLam.thm1_3
    hd hr ha₀ ha₁ hb hc₁ hc₂₁ hc₂ hf

end GirardinLam2019

end
