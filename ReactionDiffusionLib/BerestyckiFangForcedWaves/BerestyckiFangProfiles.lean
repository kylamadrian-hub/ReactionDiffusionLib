/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.BerestyckiFangForcedWaves.ProfileContinuum

/-!
# The ordered continuum of forced profiles (Berestycki–Fang)

For an environment `g` (`IsEnvironment a g`: nondecreasing, `g(−∞) = 1 − a`, `g(+∞) = 1`,
`0 < a < 1`) that is moreover `C¹`, the forced profiles of speed `2` (`IsForcedProfile`) form an
ordered one-parameter family (`forcedProfile_orderedContinuum`): there is a maximal profile `Umax`
with `Umax(+∞) = 1`, every profile lies below `Umax`, every other profile tends to `0` at `+∞`,
every `θ ∈ (0, Umax(0))` is the value `U(0)` of some profile, and any two profiles are ordered.

This is the case `c = 2`, reaction `u(g(x) − u)`, of H. Berestycki, J. Fang, *Forced waves of
the Fisher–KPP equation in a shifting environment*, J. Differential Equations 264 (2018),
Theorems 1.1 and 1.4 (with Lemma 5.2(i)), proved here directly. Only the continuity of `g` is
used.

* existence of `Umax`, `Umax(+∞) = 1`: `exists_maximal_forcedProfile` (module
  `MaximalProfileExistence`; sub/supersolutions `1 − a` and `1` for the Green's kernel of
  `−w'' − 2w' + 3w` on the line);
* every profile is below `Umax`: `IsForcedProfile.le_of_tendsto_one`; the others tend to `0`:
  `IsForcedProfile.tendsto_zero_of_ne`; any two profiles are ordered: `IsForcedProfile.le_or_le`
  (module `ProfileOrderingLimits`);
* the continuum: `exists_forcedProfile_apply_zero_eq` (module `ProfileContinuum`; Dirichlet problem
  on a half-line, then the causal kernel of `(d/dx + 1)²`).
-/

public section
namespace ReactionDiffusionLib.ForcedWave

open Set Filter Topology MeasureTheory

/-- **The ordered continuum of forced profiles** (Berestycki–Fang, Theorems 1.1 and 1.4,
Lemma 5.2(i), for speed `2` and a `C¹` environment). -/
theorem forcedProfile_orderedContinuum :
    ∀ (a : ℝ) (g : ℝ → ℝ), IsEnvironment a g → ContDiff ℝ 1 g →
      ∃ Umax Umax' : ℝ → ℝ, IsForcedProfile a g Umax Umax' ∧ Tendsto Umax atTop (𝓝 1) ∧
        (∀ U U' : ℝ → ℝ, IsForcedProfile a g U U' → ∀ y, U y ≤ Umax y) ∧
        (∀ U U' : ℝ → ℝ, IsForcedProfile a g U U' → U ≠ Umax → Tendsto U atTop (𝓝 0)) ∧
        (∀ θ : ℝ, 0 < θ → θ < Umax 0 →
          ∃ U U' : ℝ → ℝ, IsForcedProfile a g U U' ∧ U 0 = θ) ∧
        (∀ U₁ U₁' U₂ U₂' : ℝ → ℝ, IsForcedProfile a g U₁ U₁' → IsForcedProfile a g U₂ U₂' →
          (∀ y, U₁ y ≤ U₂ y) ∨ (∀ y, U₂ y ≤ U₁ y)) := by
  intro a g hg hg1
  have hgc : Continuous g := hg1.continuous
  obtain ⟨Umax, Umax', hmax, hlim, hmax1, hfix⟩ := exists_maximal_forcedProfile hg hgc
  exact ⟨Umax, Umax', hmax, hlim, fun U U' h =>
      IsForcedProfile.le_of_tendsto_one hg hgc hmax hlim h,
    fun U U' h hne => IsForcedProfile.tendsto_zero_of_ne hg hgc hmax hlim h hne,
    fun θ h0 h1 => exists_forcedProfile_apply_zero_eq hg hgc hmax hmax1 hfix h0 h1,
    fun U₁ U₁' U₂ U₂' h₁ h₂ => IsForcedProfile.le_or_le hg hgc h₁ h₂⟩

end ReactionDiffusionLib.ForcedWave
