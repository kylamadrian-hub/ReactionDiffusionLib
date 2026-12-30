/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Viscosity.Semijet

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient


/-!
# Evolutionary First-Order Hamilton–Jacobi Viscosity Solutions

Foundational theory of viscosity subsolutions, supersolutions, and solutions for evolutionary
first-order Hamilton–Jacobi equations $\partial_t u + H(x, \nabla_x u) = 0$ on space-time
domains $I \times \Omega \subseteq \mathbb{R} \times E$:

1. Space-time touching and strict touching predicates (`TouchesEvoFromAboveOn`,
   `TouchesEvoFromBelowOn`, `StrictTouchesEvoFromAboveOn`, `StrictTouchesEvoFromBelowOn`) with
   `_def`, `@[simp, grind =]` `_iff`, punctured-neighborhood characterizations, negation duality,
   subdomain monotonicity, and bridges to `TauCeti.PDE.TouchesFromAboveOn` /
   `TauCeti.PDE.TouchesFromBelowOn`.
2. Evolutionary first-order Hamilton–Jacobi viscosity subsolutions, supersolutions, and solutions
   (`IsEvolutiveHJSubsolutionOn`, `IsEvolutiveHJSupersolutionOn`, `IsEvolutiveHJSolutionOn`) with
   `_def`, `_iff`, open-subdomain monotonicity, function and Hamiltonian congruence, negation
   duality, strict-touching equivalence, and classical $C^1$ equivalence on open space-time
   domains.
3. Space-time Crandall–Lions stability, compact-fiber perturbed test function lemmas for
   homogenization / WKB limits (`exists_localMax_perturbed_of_tendstoLocallyUniformlyOn`,
   `exists_localMin_perturbed_of_tendstoLocallyUniformlyOn`), and stability of evolutionary
   Hamilton–Jacobi viscosity solutions under locally uniform convergence of solutions and
   Hamiltonians (`isEvolutiveHJSolutionOn_of_tendstoLocallyUniformlyOn`).
4. Positive and negative non-vacuity witnesses on `EuclideanSpace ℝ (Fin 1)`.

## Main declarations

* `TauCeti.PDE.TouchesEvoFromAboveOn`, `TauCeti.PDE.TouchesEvoFromBelowOn`,
  `TauCeti.PDE.StrictTouchesEvoFromAboveOn`, `TauCeti.PDE.StrictTouchesEvoFromBelowOn`.
* `TauCeti.PDE.IsEvolutiveHJSubsolutionOn`, `TauCeti.PDE.IsEvolutiveHJSupersolutionOn`,
  `TauCeti.PDE.IsEvolutiveHJSolutionOn`, `TauCeti.PDE.isEvolutiveHJSubsolutionOn_iff_strict`,
  `TauCeti.PDE.isEvolutiveHJSupersolutionOn_iff_strict`,
  `TauCeti.PDE.isEvolutiveHJSolutionOn_iff_classical`.
* `TauCeti.PDE.exists_touchesEvoFromAboveOn_of_tendstoLocallyUniformlyOn`,
  `TauCeti.PDE.exists_touchesEvoFromBelowOn_of_tendstoLocallyUniformlyOn`,
  `TauCeti.PDE.exists_localMax_perturbed_of_tendstoLocallyUniformlyOn`,
  `TauCeti.PDE.exists_localMin_perturbed_of_tendstoLocallyUniformlyOn`,
  `TauCeti.PDE.isEvolutiveHJSolutionOn_of_tendstoLocallyUniformlyOn`.
* `TauCeti.PDE.exists_isEvolutiveHJSolutionOn_fin1`,
  `TauCeti.PDE.not_isEvolutiveHJSolutionOn_zero_fin1`.
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient

namespace TauCeti.PDE

/-! ### Section 1: Space-Time Touching Predicates -/

section EvoTouching

variable {E : Type*} [TopologicalSpace E]

/-- `φ` touches `u` from above at `(t₀, x₀)` relative to `I ×ˢ Ω`. -/
def TouchesEvoFromAboveOn (I : Set ℝ) (Ω : Set E) (u φ : ℝ → E → ℝ) (t₀ : ℝ) (x₀ : E) : Prop :=
  t₀ ∈ I ∧ x₀ ∈ Ω ∧ u t₀ x₀ = φ t₀ x₀ ∧
    ∀ᶠ q : ℝ × E in 𝓝[I ×ˢ Ω] (t₀, x₀), u q.1 q.2 ≤ φ q.1 q.2

/-- `φ` touches `u` from below at `(t₀, x₀)` relative to `I ×ˢ Ω`. -/
def TouchesEvoFromBelowOn (I : Set ℝ) (Ω : Set E) (u φ : ℝ → E → ℝ) (t₀ : ℝ) (x₀ : E) : Prop :=
  t₀ ∈ I ∧ x₀ ∈ Ω ∧ u t₀ x₀ = φ t₀ x₀ ∧
    ∀ᶠ q : ℝ × E in 𝓝[I ×ˢ Ω] (t₀, x₀), φ q.1 q.2 ≤ u q.1 q.2

/-- `φ` strictly touches `u` from above at `(t₀, x₀)` relative to `I ×ˢ Ω`. -/
def StrictTouchesEvoFromAboveOn (I : Set ℝ) (Ω : Set E) (u φ : ℝ → E → ℝ)
    (t₀ : ℝ) (x₀ : E) : Prop :=
  t₀ ∈ I ∧ x₀ ∈ Ω ∧ u t₀ x₀ = φ t₀ x₀ ∧
    ∀ᶠ q : ℝ × E in 𝓝[I ×ˢ Ω] (t₀, x₀), q ≠ (t₀, x₀) → u q.1 q.2 < φ q.1 q.2

/-- `φ` strictly touches `u` from below at `(t₀, x₀)` relative to `I ×ˢ Ω`. -/
def StrictTouchesEvoFromBelowOn (I : Set ℝ) (Ω : Set E) (u φ : ℝ → E → ℝ)
    (t₀ : ℝ) (x₀ : E) : Prop :=
  t₀ ∈ I ∧ x₀ ∈ Ω ∧ u t₀ x₀ = φ t₀ x₀ ∧
    ∀ᶠ q : ℝ × E in 𝓝[I ×ˢ Ω] (t₀, x₀), q ≠ (t₀, x₀) → φ q.1 q.2 < u q.1 q.2

/-- Definitional unfolding of `TouchesEvoFromAboveOn`. -/
theorem touchesEvoFromAboveOn_def (I : Set ℝ) (Ω : Set E) (u φ : ℝ → E → ℝ) (t₀ : ℝ) (x₀ : E) :
    TouchesEvoFromAboveOn I Ω u φ t₀ x₀ =
      (t₀ ∈ I ∧ x₀ ∈ Ω ∧ u t₀ x₀ = φ t₀ x₀ ∧
        ∀ᶠ q : ℝ × E in 𝓝[I ×ˢ Ω] (t₀, x₀), u q.1 q.2 ≤ φ q.1 q.2) := by
  rw [TouchesEvoFromAboveOn]

/-- Definitional unfolding of `TouchesEvoFromBelowOn`. -/
theorem touchesEvoFromBelowOn_def (I : Set ℝ) (Ω : Set E) (u φ : ℝ → E → ℝ) (t₀ : ℝ) (x₀ : E) :
    TouchesEvoFromBelowOn I Ω u φ t₀ x₀ =
      (t₀ ∈ I ∧ x₀ ∈ Ω ∧ u t₀ x₀ = φ t₀ x₀ ∧
        ∀ᶠ q : ℝ × E in 𝓝[I ×ˢ Ω] (t₀, x₀), φ q.1 q.2 ≤ u q.1 q.2) := by
  rw [TouchesEvoFromBelowOn]

/-- Definitional unfolding of `StrictTouchesEvoFromAboveOn`. -/
theorem strictTouchesEvoFromAboveOn_def (I : Set ℝ) (Ω : Set E) (u φ : ℝ → E → ℝ)
    (t₀ : ℝ) (x₀ : E) :
    StrictTouchesEvoFromAboveOn I Ω u φ t₀ x₀ =
      (t₀ ∈ I ∧ x₀ ∈ Ω ∧ u t₀ x₀ = φ t₀ x₀ ∧
        ∀ᶠ q : ℝ × E in 𝓝[I ×ˢ Ω] (t₀, x₀), q ≠ (t₀, x₀) → u q.1 q.2 < φ q.1 q.2) := by
  rw [StrictTouchesEvoFromAboveOn]

/-- Definitional unfolding of `StrictTouchesEvoFromBelowOn`. -/
theorem strictTouchesEvoFromBelowOn_def (I : Set ℝ) (Ω : Set E) (u φ : ℝ → E → ℝ)
    (t₀ : ℝ) (x₀ : E) :
    StrictTouchesEvoFromBelowOn I Ω u φ t₀ x₀ =
      (t₀ ∈ I ∧ x₀ ∈ Ω ∧ u t₀ x₀ = φ t₀ x₀ ∧
        ∀ᶠ q : ℝ × E in 𝓝[I ×ˢ Ω] (t₀, x₀), q ≠ (t₀, x₀) → φ q.1 q.2 < u q.1 q.2) := by
  rw [StrictTouchesEvoFromBelowOn]

@[simp, grind =]
theorem touchesEvoFromAboveOn_iff {I : Set ℝ} {Ω : Set E} {u φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E} :
    TouchesEvoFromAboveOn I Ω u φ t₀ x₀ ↔
      t₀ ∈ I ∧ x₀ ∈ Ω ∧ u t₀ x₀ = φ t₀ x₀ ∧
        ∀ᶠ q : ℝ × E in 𝓝[I ×ˢ Ω] (t₀, x₀), u q.1 q.2 ≤ φ q.1 q.2 := by
  rw [touchesEvoFromAboveOn_def]

@[simp, grind =]
theorem touchesEvoFromBelowOn_iff {I : Set ℝ} {Ω : Set E} {u φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E} :
    TouchesEvoFromBelowOn I Ω u φ t₀ x₀ ↔
      t₀ ∈ I ∧ x₀ ∈ Ω ∧ u t₀ x₀ = φ t₀ x₀ ∧
        ∀ᶠ q : ℝ × E in 𝓝[I ×ˢ Ω] (t₀, x₀), φ q.1 q.2 ≤ u q.1 q.2 := by
  rw [touchesEvoFromBelowOn_def]

@[simp, grind =]
theorem strictTouchesEvoFromAboveOn_iff {I : Set ℝ} {Ω : Set E} {u φ : ℝ → E → ℝ}
    {t₀ : ℝ} {x₀ : E} :
    StrictTouchesEvoFromAboveOn I Ω u φ t₀ x₀ ↔
      t₀ ∈ I ∧ x₀ ∈ Ω ∧ u t₀ x₀ = φ t₀ x₀ ∧
        ∀ᶠ q : ℝ × E in 𝓝[I ×ˢ Ω] (t₀, x₀), q ≠ (t₀, x₀) → u q.1 q.2 < φ q.1 q.2 := by
  rw [strictTouchesEvoFromAboveOn_def]

@[simp, grind =]
theorem strictTouchesEvoFromBelowOn_iff {I : Set ℝ} {Ω : Set E} {u φ : ℝ → E → ℝ}
    {t₀ : ℝ} {x₀ : E} :
    StrictTouchesEvoFromBelowOn I Ω u φ t₀ x₀ ↔
      t₀ ∈ I ∧ x₀ ∈ Ω ∧ u t₀ x₀ = φ t₀ x₀ ∧
        ∀ᶠ q : ℝ × E in 𝓝[I ×ˢ Ω] (t₀, x₀), q ≠ (t₀, x₀) → φ q.1 q.2 < u q.1 q.2 := by
  rw [strictTouchesEvoFromBelowOn_def]

/-- Characterization of `StrictTouchesEvoFromAboveOn` via the punctured filter
`𝓝[(I ×ˢ Ω) \ {(t₀, x₀)}] (t₀, x₀)`. -/
theorem strictTouchesEvoFromAboveOn_iff_nhdsWithin_diff {I : Set ℝ} {Ω : Set E}
    {u φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E} :
    StrictTouchesEvoFromAboveOn I Ω u φ t₀ x₀ ↔
      t₀ ∈ I ∧ x₀ ∈ Ω ∧ u t₀ x₀ = φ t₀ x₀ ∧
        ∀ᶠ q : ℝ × E in 𝓝[(I ×ˢ Ω) \ {(t₀, x₀)}] (t₀, x₀), u q.1 q.2 < φ q.1 q.2 := by
  simp only [strictTouchesEvoFromAboveOn_iff, eventually_nhdsWithin_iff, Set.mem_sdiff,
    Set.mem_singleton_iff, and_imp]

/-- Characterization of `StrictTouchesEvoFromBelowOn` via the punctured filter
`𝓝[(I ×ˢ Ω) \ {(t₀, x₀)}] (t₀, x₀)`. -/
theorem strictTouchesEvoFromBelowOn_iff_nhdsWithin_diff {I : Set ℝ} {Ω : Set E}
    {u φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E} :
    StrictTouchesEvoFromBelowOn I Ω u φ t₀ x₀ ↔
      t₀ ∈ I ∧ x₀ ∈ Ω ∧ u t₀ x₀ = φ t₀ x₀ ∧
        ∀ᶠ q : ℝ × E in 𝓝[(I ×ˢ Ω) \ {(t₀, x₀)}] (t₀, x₀), φ q.1 q.2 < u q.1 q.2 := by
  simp only [strictTouchesEvoFromBelowOn_iff, eventually_nhdsWithin_iff, Set.mem_sdiff,
    Set.mem_singleton_iff, and_imp]

/-- Equivalence between `TouchesEvoFromAboveOn` and `TouchesFromAboveOn` on `I ×ˢ Ω`. -/
theorem touchesEvoFromAboveOn_iff_touchesFromAboveOn {I : Set ℝ} {Ω : Set E}
    {u φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E} :
    TouchesEvoFromAboveOn I Ω u φ t₀ x₀ ↔
      TouchesFromAboveOn (I ×ˢ Ω) (Function.uncurry u) (Function.uncurry φ) (t₀, x₀) := by
  simp only [touchesEvoFromAboveOn_iff, touchesFromAboveOn_iff, Set.mem_prod,
    Function.uncurry_def, and_assoc]

/-- Equivalence between `TouchesEvoFromBelowOn` and `TouchesFromBelowOn` on `I ×ˢ Ω`. -/
theorem touchesEvoFromBelowOn_iff_touchesFromBelowOn {I : Set ℝ} {Ω : Set E}
    {u φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E} :
    TouchesEvoFromBelowOn I Ω u φ t₀ x₀ ↔
      TouchesFromBelowOn (I ×ˢ Ω) (Function.uncurry u) (Function.uncurry φ) (t₀, x₀) := by
  simp only [touchesEvoFromBelowOn_iff, touchesFromBelowOn_iff, Set.mem_prod,
    Function.uncurry_def, and_assoc]

/-- Equivalence between `StrictTouchesEvoFromAboveOn` and `StrictTouchesFromAboveOn` on
`I ×ˢ Ω`. -/
theorem strictTouchesEvoFromAboveOn_iff_strictTouchesFromAboveOn {I : Set ℝ} {Ω : Set E}
    {u φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E} :
    StrictTouchesEvoFromAboveOn I Ω u φ t₀ x₀ ↔
      StrictTouchesFromAboveOn (I ×ˢ Ω) (Function.uncurry u) (Function.uncurry φ) (t₀, x₀) := by
  simp only [strictTouchesEvoFromAboveOn_iff, strictTouchesFromAboveOn_iff, Set.mem_prod,
    Function.uncurry_def, and_assoc]

/-- Equivalence between `StrictTouchesEvoFromBelowOn` and `StrictTouchesFromBelowOn` on
`I ×ˢ Ω`. -/
theorem strictTouchesEvoFromBelowOn_iff_strictTouchesFromBelowOn {I : Set ℝ} {Ω : Set E}
    {u φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E} :
    StrictTouchesEvoFromBelowOn I Ω u φ t₀ x₀ ↔
      StrictTouchesFromBelowOn (I ×ˢ Ω) (Function.uncurry u) (Function.uncurry φ) (t₀, x₀) := by
  simp only [strictTouchesEvoFromBelowOn_iff, strictTouchesFromBelowOn_iff, Set.mem_prod,
    Function.uncurry_def, and_assoc]

/-- Strict space-time touching from above implies non-strict touching from above. -/
theorem StrictTouchesEvoFromAboveOn.touchesEvoFromAboveOn {I : Set ℝ} {Ω : Set E}
    {u φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E}
    (h : StrictTouchesEvoFromAboveOn I Ω u φ t₀ x₀) :
    TouchesEvoFromAboveOn I Ω u φ t₀ x₀ := by
  rw [touchesEvoFromAboveOn_iff_touchesFromAboveOn]
  exact (strictTouchesEvoFromAboveOn_iff_strictTouchesFromAboveOn.mp h).touchesFromAboveOn

/-- Strict space-time touching from below implies non-strict touching from below. -/
theorem StrictTouchesEvoFromBelowOn.touchesEvoFromBelowOn {I : Set ℝ} {Ω : Set E}
    {u φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E}
    (h : StrictTouchesEvoFromBelowOn I Ω u φ t₀ x₀) :
    TouchesEvoFromBelowOn I Ω u φ t₀ x₀ := by
  rw [touchesEvoFromBelowOn_iff_touchesFromBelowOn]
  exact (strictTouchesEvoFromBelowOn_iff_strictTouchesFromBelowOn.mp h).touchesFromBelowOn

/-- Negation duality between `TouchesEvoFromBelowOn` and `TouchesEvoFromAboveOn`. -/
theorem touchesEvoFromBelowOn_iff_neg {I : Set ℝ} {Ω : Set E} {u φ : ℝ → E → ℝ}
    {t₀ : ℝ} {x₀ : E} :
    TouchesEvoFromBelowOn I Ω u φ t₀ x₀ ↔
      TouchesEvoFromAboveOn I Ω (fun t x ↦ -u t x) (fun t x ↦ -φ t x) t₀ x₀ := by
  simp only [touchesEvoFromBelowOn_iff, touchesEvoFromAboveOn_iff, neg_inj, neg_le_neg_iff]

/-- Negation duality between `TouchesEvoFromAboveOn` and `TouchesEvoFromBelowOn`. -/
theorem touchesEvoFromAboveOn_iff_neg {I : Set ℝ} {Ω : Set E} {u φ : ℝ → E → ℝ}
    {t₀ : ℝ} {x₀ : E} :
    TouchesEvoFromAboveOn I Ω u φ t₀ x₀ ↔
      TouchesEvoFromBelowOn I Ω (fun t x ↦ -u t x) (fun t x ↦ -φ t x) t₀ x₀ := by
  simp only [touchesEvoFromAboveOn_iff, touchesEvoFromBelowOn_iff, neg_inj, neg_le_neg_iff]

/-- Negation duality between `StrictTouchesEvoFromBelowOn` and `StrictTouchesEvoFromAboveOn`. -/
theorem strictTouchesEvoFromBelowOn_iff_neg {I : Set ℝ} {Ω : Set E} {u φ : ℝ → E → ℝ}
    {t₀ : ℝ} {x₀ : E} :
    StrictTouchesEvoFromBelowOn I Ω u φ t₀ x₀ ↔
      StrictTouchesEvoFromAboveOn I Ω (fun t x ↦ -u t x) (fun t x ↦ -φ t x) t₀ x₀ := by
  simp only [strictTouchesEvoFromBelowOn_iff, strictTouchesEvoFromAboveOn_iff, neg_inj,
    neg_lt_neg_iff]

/-- Negation duality between `StrictTouchesEvoFromAboveOn` and `StrictTouchesEvoFromBelowOn`. -/
theorem strictTouchesEvoFromAboveOn_iff_neg {I : Set ℝ} {Ω : Set E} {u φ : ℝ → E → ℝ}
    {t₀ : ℝ} {x₀ : E} :
    StrictTouchesEvoFromAboveOn I Ω u φ t₀ x₀ ↔
      StrictTouchesEvoFromBelowOn I Ω (fun t x ↦ -u t x) (fun t x ↦ -φ t x) t₀ x₀ := by
  simp only [strictTouchesEvoFromAboveOn_iff, strictTouchesEvoFromBelowOn_iff, neg_inj,
    neg_lt_neg_iff]

/-- Subdomain monotonicity for `TouchesEvoFromAboveOn`. -/
theorem TouchesEvoFromAboveOn.mono {I I' : Set ℝ} {Ω Ω' : Set E} {u φ : ℝ → E → ℝ}
    {t₀ : ℝ} {x₀ : E} (h : TouchesEvoFromAboveOn I Ω u φ t₀ x₀) (hI : I' ⊆ I) (hΩ : Ω' ⊆ Ω)
    (ht₀ : t₀ ∈ I') (hx₀ : x₀ ∈ Ω') :
    TouchesEvoFromAboveOn I' Ω' u φ t₀ x₀ := by
  rw [touchesEvoFromAboveOn_iff] at h ⊢
  exact ⟨ht₀, hx₀, h.2.2.1, h.2.2.2.filter_mono (nhdsWithin_mono _ (Set.prod_mono hI hΩ))⟩

/-- Subdomain monotonicity for `TouchesEvoFromBelowOn`. -/
theorem TouchesEvoFromBelowOn.mono {I I' : Set ℝ} {Ω Ω' : Set E} {u φ : ℝ → E → ℝ}
    {t₀ : ℝ} {x₀ : E} (h : TouchesEvoFromBelowOn I Ω u φ t₀ x₀) (hI : I' ⊆ I) (hΩ : Ω' ⊆ Ω)
    (ht₀ : t₀ ∈ I') (hx₀ : x₀ ∈ Ω') :
    TouchesEvoFromBelowOn I' Ω' u φ t₀ x₀ := by
  rw [touchesEvoFromBelowOn_iff_neg] at h ⊢
  exact h.mono hI hΩ ht₀ hx₀

/-- Subdomain monotonicity for `StrictTouchesEvoFromAboveOn`. -/
theorem StrictTouchesEvoFromAboveOn.mono {I I' : Set ℝ} {Ω Ω' : Set E} {u φ : ℝ → E → ℝ}
    {t₀ : ℝ} {x₀ : E} (h : StrictTouchesEvoFromAboveOn I Ω u φ t₀ x₀) (hI : I' ⊆ I)
    (hΩ : Ω' ⊆ Ω) (ht₀ : t₀ ∈ I') (hx₀ : x₀ ∈ Ω') :
    StrictTouchesEvoFromAboveOn I' Ω' u φ t₀ x₀ := by
  rw [strictTouchesEvoFromAboveOn_iff] at h ⊢
  exact ⟨ht₀, hx₀, h.2.2.1, h.2.2.2.filter_mono (nhdsWithin_mono _ (Set.prod_mono hI hΩ))⟩

/-- Subdomain monotonicity for `StrictTouchesEvoFromBelowOn`. -/
theorem StrictTouchesEvoFromBelowOn.mono {I I' : Set ℝ} {Ω Ω' : Set E} {u φ : ℝ → E → ℝ}
    {t₀ : ℝ} {x₀ : E} (h : StrictTouchesEvoFromBelowOn I Ω u φ t₀ x₀) (hI : I' ⊆ I)
    (hΩ : Ω' ⊆ Ω) (ht₀ : t₀ ∈ I') (hx₀ : x₀ ∈ Ω') :
    StrictTouchesEvoFromBelowOn I' Ω' u φ t₀ x₀ := by
  rw [strictTouchesEvoFromBelowOn_iff_neg] at h ⊢
  exact h.mono hI hΩ ht₀ hx₀

end EvoTouching

/-! ### Section 2: Evolutionary First-Order Hamilton–Jacobi Viscosity Solutions -/

section EvolutiveHJHelpers

private lemma contDiffAt_uncurry_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀)) :
    ContDiffAt ℝ 1 (Function.uncurry (fun t x ↦ -φ t x)) (t₀, x₀) := by
  change ContDiffAt ℝ 1 (fun q ↦ -Function.uncurry φ q) (t₀, x₀)
  exact hφ.neg

private lemma deriv_add_spaceTimeQuad {E : Type*} [NormedAddCommGroup E]
    (φ : ℝ → E → ℝ) (t₀ : ℝ) (x₀ : E)
    (hφt : DifferentiableAt ℝ (fun t ↦ φ t x₀) t₀) :
    deriv (fun t ↦ φ t x₀ + ((t - t₀) ^ 2 + ‖x₀ - x₀‖ ^ 2)) t₀ =
      deriv (fun t ↦ φ t x₀) t₀ := by
  have hq : HasDerivAt (fun t : ℝ ↦ (t - t₀) ^ 2 + ‖x₀ - x₀‖ ^ 2) 0 t₀ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - t₀) 1 t₀ := (hasDerivAt_id t₀).sub_const t₀
    have h2 : HasDerivAt (fun t : ℝ ↦ (t - t₀) ^ 2) ((2 : ℕ) * (t₀ - t₀) ^ (2 - 1) * 1) t₀ :=
      h1.pow 2
    simpa using h2.add_const (‖x₀ - x₀‖ ^ 2)
  exact (hφt.hasDerivAt.add hq).deriv.trans (add_zero _)

private lemma contDiff_spaceTimeQuad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t₀ : ℝ) (x₀ : E) :
    ContDiff ℝ ⊤ (fun q : ℝ × E ↦ (q.1 - t₀) ^ 2 + ‖q.2 - x₀‖ ^ 2) :=
  ((contDiff_fst.sub contDiff_const).pow 2).add
    ((contDiff_norm_sq ℝ).comp (contDiff_snd.sub contDiff_const))

end EvolutiveHJHelpers

section EvolutiveHJ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `u : ℝ → E → ℝ` is a viscosity **subsolution** of $\partial_t u + H(x, \nabla_x u) = 0$ on
`I ×ˢ Ω` if whenever a $C^1$ test function `φ` touches `u` from above at `(t₀, x₀)` relative to
`I ×ˢ Ω`, we have `deriv (fun t ↦ φ t x₀) t₀ + H x₀ (∇ (φ t₀) x₀) ≤ 0`. -/
def IsEvolutiveHJSubsolutionOn (H : E → E → ℝ) (I : Set ℝ) (Ω : Set E)
    (u : ℝ → E → ℝ) : Prop :=
  ∀ t₀ x₀ (φ : ℝ → E → ℝ),
    ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
    TouchesEvoFromAboveOn I Ω u φ t₀ x₀ →
    deriv (fun t ↦ φ t x₀) t₀ + H x₀ (gradient (φ t₀) x₀) ≤ 0

/-- `u : ℝ → E → ℝ` is a viscosity **supersolution** of $\partial_t u + H(x, \nabla_x u) = 0$ on
`I ×ˢ Ω` if whenever a $C^1$ test function `φ` touches `u` from below at `(t₀, x₀)` relative to
`I ×ˢ Ω`, we have `0 ≤ deriv (fun t ↦ φ t x₀) t₀ + H x₀ (∇ (φ t₀) x₀)`. -/
def IsEvolutiveHJSupersolutionOn (H : E → E → ℝ) (I : Set ℝ) (Ω : Set E)
    (u : ℝ → E → ℝ) : Prop :=
  ∀ t₀ x₀ (φ : ℝ → E → ℝ),
    ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
    TouchesEvoFromBelowOn I Ω u φ t₀ x₀ →
    0 ≤ deriv (fun t ↦ φ t x₀) t₀ + H x₀ (gradient (φ t₀) x₀)

/-- `u : ℝ → E → ℝ` is a viscosity **solution** of $\partial_t u + H(x, \nabla_x u) = 0$ on
`I ×ˢ Ω` if it is both a viscosity subsolution and a viscosity supersolution on `I ×ˢ Ω`. -/
def IsEvolutiveHJSolutionOn (H : E → E → ℝ) (I : Set ℝ) (Ω : Set E) (u : ℝ → E → ℝ) : Prop :=
  IsEvolutiveHJSubsolutionOn H I Ω u ∧ IsEvolutiveHJSupersolutionOn H I Ω u

/-- Definitional unfolding of `IsEvolutiveHJSubsolutionOn`. -/
theorem isEvolutiveHJSubsolutionOn_def (H : E → E → ℝ) (I : Set ℝ) (Ω : Set E) (u : ℝ → E → ℝ) :
    IsEvolutiveHJSubsolutionOn H I Ω u =
      (∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TouchesEvoFromAboveOn I Ω u φ t₀ x₀ →
        deriv (fun t ↦ φ t x₀) t₀ + H x₀ (gradient (φ t₀) x₀) ≤ 0) := by
  rw [IsEvolutiveHJSubsolutionOn]

/-- Definitional unfolding of `IsEvolutiveHJSupersolutionOn`. -/
theorem isEvolutiveHJSupersolutionOn_def (H : E → E → ℝ) (I : Set ℝ) (Ω : Set E)
    (u : ℝ → E → ℝ) :
    IsEvolutiveHJSupersolutionOn H I Ω u =
      (∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TouchesEvoFromBelowOn I Ω u φ t₀ x₀ →
        0 ≤ deriv (fun t ↦ φ t x₀) t₀ + H x₀ (gradient (φ t₀) x₀)) := by
  rw [IsEvolutiveHJSupersolutionOn]

/-- Definitional unfolding of `IsEvolutiveHJSolutionOn`. -/
theorem isEvolutiveHJSolutionOn_def (H : E → E → ℝ) (I : Set ℝ) (Ω : Set E) (u : ℝ → E → ℝ) :
    IsEvolutiveHJSolutionOn H I Ω u =
      (IsEvolutiveHJSubsolutionOn H I Ω u ∧ IsEvolutiveHJSupersolutionOn H I Ω u) := by
  rw [IsEvolutiveHJSolutionOn]

@[simp, grind =]
theorem isEvolutiveHJSubsolutionOn_iff {H : E → E → ℝ} {I : Set ℝ} {Ω : Set E} {u : ℝ → E → ℝ} :
    IsEvolutiveHJSubsolutionOn H I Ω u ↔
      ∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TouchesEvoFromAboveOn I Ω u φ t₀ x₀ →
        deriv (fun t ↦ φ t x₀) t₀ + H x₀ (gradient (φ t₀) x₀) ≤ 0 := by
  rw [isEvolutiveHJSubsolutionOn_def]

@[simp, grind =]
theorem isEvolutiveHJSupersolutionOn_iff {H : E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} :
    IsEvolutiveHJSupersolutionOn H I Ω u ↔
      ∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TouchesEvoFromBelowOn I Ω u φ t₀ x₀ →
        0 ≤ deriv (fun t ↦ φ t x₀) t₀ + H x₀ (gradient (φ t₀) x₀) := by
  rw [isEvolutiveHJSupersolutionOn_def]

@[simp, grind =]
theorem isEvolutiveHJSolutionOn_iff {H : E → E → ℝ} {I : Set ℝ} {Ω : Set E} {u : ℝ → E → ℝ} :
    IsEvolutiveHJSolutionOn H I Ω u ↔
      IsEvolutiveHJSubsolutionOn H I Ω u ∧ IsEvolutiveHJSupersolutionOn H I Ω u := by
  rw [isEvolutiveHJSolutionOn_def]

private lemma deriv_neg_at (g : ℝ → ℝ) (t : ℝ) :
    deriv (fun s ↦ -g s) t = -deriv g t :=
  deriv.neg

private lemma gradient_neg_at (f : E → ℝ) (x : E) :
    gradient (fun y ↦ -f y) x = -gradient f x :=
  TauCeti.gradient_neg

/-- Negation duality: `u` is a viscosity supersolution of $\partial_t u + H(x, \nabla u) = 0$ if
and only if `-u` is a viscosity subsolution of $\partial_t v - H(x, -\nabla v) = 0$. -/
theorem isEvolutiveHJSupersolutionOn_iff_neg {H : E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} :
    IsEvolutiveHJSupersolutionOn H I Ω u ↔
      IsEvolutiveHJSubsolutionOn (fun x p ↦ -H x (-p)) I Ω (fun t x ↦ -u t x) := by
  rw [isEvolutiveHJSupersolutionOn_iff, isEvolutiveHJSubsolutionOn_iff]
  constructor
  · intro h t₀ x₀ φ hφ ht
    have ht' : TouchesEvoFromBelowOn I Ω u (fun t x ↦ -φ t x) t₀ x₀ := by
      rw [touchesEvoFromBelowOn_iff_neg]; simpa only [neg_neg] using ht
    have hneg := h t₀ x₀ (fun t x ↦ -φ t x) (contDiffAt_uncurry_neg hφ) ht'
    rw [deriv_neg_at, gradient_neg_at] at hneg
    linarith
  · intro h t₀ x₀ φ hφ ht
    have hneg := h t₀ x₀ (fun t x ↦ -φ t x) (contDiffAt_uncurry_neg hφ)
      (touchesEvoFromBelowOn_iff_neg.mp ht)
    rw [deriv_neg_at, gradient_neg_at, neg_neg] at hneg
    linarith

/-- Negation duality in the reverse direction. -/
theorem isEvolutiveHJSubsolutionOn_iff_neg {H : E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} :
    IsEvolutiveHJSubsolutionOn H I Ω u ↔
      IsEvolutiveHJSupersolutionOn (fun x p ↦ -H x (-p)) I Ω (fun t x ↦ -u t x) := by
  rw [isEvolutiveHJSupersolutionOn_iff_neg]
  simp only [neg_neg]

/-- Negation duality for evolutionary Hamilton–Jacobi viscosity solutions. -/
theorem IsEvolutiveHJSolutionOn.neg {H : E → E → ℝ} {I : Set ℝ} {Ω : Set E} {u : ℝ → E → ℝ}
    (h : IsEvolutiveHJSolutionOn H I Ω u) :
    IsEvolutiveHJSolutionOn (fun x p ↦ -H x (-p)) I Ω (fun t x ↦ -u t x) :=
  ⟨isEvolutiveHJSupersolutionOn_iff_neg.mp h.2, isEvolutiveHJSubsolutionOn_iff_neg.mp h.1⟩

/-- Open-subdomain monotonicity for `IsEvolutiveHJSubsolutionOn`. -/
theorem IsEvolutiveHJSubsolutionOn.mono {H : E → E → ℝ} {I I' : Set ℝ} {Ω Ω' : Set E}
    {u : ℝ → E → ℝ} (h : IsEvolutiveHJSubsolutionOn H I Ω u) (hIΩ' : IsOpen (I' ×ˢ Ω'))
    (hI : I' ⊆ I) (hΩ : Ω' ⊆ Ω) :
    IsEvolutiveHJSubsolutionOn H I' Ω' u := by
  rw [isEvolutiveHJSubsolutionOn_iff] at h ⊢
  intro t₀ x₀ φ hφ ht
  rw [touchesEvoFromAboveOn_iff] at ht
  refine h t₀ x₀ φ hφ (touchesEvoFromAboveOn_iff.mpr ⟨hI ht.1, hΩ ht.2.1, ht.2.2.1, ?_⟩)
  have hle := ht.2.2.2
  rw [nhdsWithin_eq_nhds.mpr (hIΩ'.mem_nhds ⟨ht.1, ht.2.1⟩)] at hle
  exact hle.filter_mono nhdsWithin_le_nhds

/-- Open-subdomain monotonicity for `IsEvolutiveHJSupersolutionOn`. -/
theorem IsEvolutiveHJSupersolutionOn.mono {H : E → E → ℝ} {I I' : Set ℝ} {Ω Ω' : Set E}
    {u : ℝ → E → ℝ} (h : IsEvolutiveHJSupersolutionOn H I Ω u) (hIΩ' : IsOpen (I' ×ˢ Ω'))
    (hI : I' ⊆ I) (hΩ : Ω' ⊆ Ω) :
    IsEvolutiveHJSupersolutionOn H I' Ω' u :=
  isEvolutiveHJSupersolutionOn_iff_neg.mpr
    ((isEvolutiveHJSupersolutionOn_iff_neg.mp h).mono hIΩ' hI hΩ)

/-- Open-subdomain monotonicity for `IsEvolutiveHJSolutionOn`. -/
theorem IsEvolutiveHJSolutionOn.mono {H : E → E → ℝ} {I I' : Set ℝ} {Ω Ω' : Set E}
    {u : ℝ → E → ℝ} (h : IsEvolutiveHJSolutionOn H I Ω u) (hIΩ' : IsOpen (I' ×ˢ Ω'))
    (hI : I' ⊆ I) (hΩ : Ω' ⊆ Ω) :
    IsEvolutiveHJSolutionOn H I' Ω' u :=
  ⟨h.1.mono hIΩ' hI hΩ, h.2.mono hIΩ' hI hΩ⟩

/-- Congruence of `IsEvolutiveHJSubsolutionOn` under functions agreeing on `I ×ˢ Ω` and
Hamiltonians agreeing on `Ω`. -/
theorem IsEvolutiveHJSubsolutionOn.congr {H₁ H₂ : E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u₁ u₂ : ℝ → E → ℝ} (h : IsEvolutiveHJSubsolutionOn H₁ I Ω u₁)
    (hH : ∀ x ∈ Ω, ∀ p, H₁ x p = H₂ x p) (hu : ∀ t ∈ I, ∀ x ∈ Ω, u₁ t x = u₂ t x) :
    IsEvolutiveHJSubsolutionOn H₂ I Ω u₂ := by
  rw [isEvolutiveHJSubsolutionOn_iff] at h ⊢
  intro t₀ x₀ φ hφ ht
  rw [touchesEvoFromAboveOn_iff] at ht
  have hsub := h t₀ x₀ φ hφ (touchesEvoFromAboveOn_iff.mpr
    ⟨ht.1, ht.2.1, (hu t₀ ht.1 x₀ ht.2.1).trans ht.2.2.1, ?_⟩)
  · rwa [← hH x₀ ht.2.1 (gradient (φ t₀) x₀)]
  · filter_upwards [ht.2.2.2, self_mem_nhdsWithin] with q hq hmem
    rw [hu q.1 hmem.1 q.2 hmem.2]
    exact hq

/-- Congruence of `IsEvolutiveHJSupersolutionOn` under functions agreeing on `I ×ˢ Ω` and
Hamiltonians agreeing on `Ω`. -/
theorem IsEvolutiveHJSupersolutionOn.congr {H₁ H₂ : E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u₁ u₂ : ℝ → E → ℝ} (h : IsEvolutiveHJSupersolutionOn H₁ I Ω u₁)
    (hH : ∀ x ∈ Ω, ∀ p, H₁ x p = H₂ x p) (hu : ∀ t ∈ I, ∀ x ∈ Ω, u₁ t x = u₂ t x) :
    IsEvolutiveHJSupersolutionOn H₂ I Ω u₂ := by
  rw [isEvolutiveHJSupersolutionOn_iff_neg] at h ⊢
  exact h.congr (fun x hx p ↦ by rw [hH x hx (-p)]) fun t ht x hx ↦ by rw [hu t ht x hx]

/-- Congruence of `IsEvolutiveHJSolutionOn` under functions agreeing on `I ×ˢ Ω` and
Hamiltonians agreeing on `Ω`. -/
theorem IsEvolutiveHJSolutionOn.congr {H₁ H₂ : E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u₁ u₂ : ℝ → E → ℝ} (h : IsEvolutiveHJSolutionOn H₁ I Ω u₁)
    (hH : ∀ x ∈ Ω, ∀ p, H₁ x p = H₂ x p) (hu : ∀ t ∈ I, ∀ x ∈ Ω, u₁ t x = u₂ t x) :
    IsEvolutiveHJSolutionOn H₂ I Ω u₂ :=
  ⟨h.1.congr hH hu, h.2.congr hH hu⟩

private lemma gradient_add_spaceTimeQuad (φ : ℝ → E → ℝ) (t₀ : ℝ) (x₀ : E)
    (hφx : DifferentiableAt ℝ (fun x ↦ φ t₀ x) x₀) :
    gradient (fun x ↦ φ t₀ x + ((t₀ - t₀) ^ 2 + ‖x - x₀‖ ^ 2)) x₀ =
      gradient (φ t₀) x₀ := by
  have hsub : HasFDerivAt (fun x : E ↦ x - x₀) (ContinuousLinearMap.id ℝ E) x₀ :=
    (hasFDerivAt_id x₀).sub_const x₀
  have hnorm : HasFDerivAt (fun x : E ↦ ‖x - x₀‖ ^ 2) (0 : E →L[ℝ] ℝ) x₀ := by
    simpa using hsub.norm_sq
  have hq : HasFDerivAt (fun x : E ↦ (t₀ - t₀) ^ 2 + ‖x - x₀‖ ^ 2) (0 : E →L[ℝ] ℝ) x₀ := by
    simpa using hnorm.const_add ((t₀ - t₀) ^ 2)
  have htot : fderiv ℝ (fun x ↦ φ t₀ x + ((t₀ - t₀) ^ 2 + ‖x - x₀‖ ^ 2)) x₀ =
      fderiv ℝ (fun x ↦ φ t₀ x) x₀ :=
    (hφx.hasFDerivAt.add hq).fderiv.trans (add_zero _)
  simp only [gradient, htot]

/-- **Strict-touching equivalence for subsolutions**: testing against `TouchesEvoFromAboveOn` is
equivalent to testing against `StrictTouchesEvoFromAboveOn`. -/
theorem isEvolutiveHJSubsolutionOn_iff_strict {H : E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} :
    IsEvolutiveHJSubsolutionOn H I Ω u ↔
      ∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        StrictTouchesEvoFromAboveOn I Ω u φ t₀ x₀ →
        deriv (fun t ↦ φ t x₀) t₀ + H x₀ (gradient (φ t₀) x₀) ≤ 0 := by
  rw [isEvolutiveHJSubsolutionOn_iff]
  refine ⟨fun h t₀ x₀ φ hφ ht ↦ h t₀ x₀ φ hφ ht.touchesEvoFromAboveOn, fun h t₀ x₀ φ hφ ht ↦ ?_⟩
  let ψ : ℝ → E → ℝ := fun t x ↦ φ t x + ((t - t₀) ^ 2 + ‖x - x₀‖ ^ 2)
  have hψ_cd : ContDiffAt ℝ 1 (Function.uncurry ψ) (t₀, x₀) := by
    change ContDiffAt ℝ 1
      (fun q : ℝ × E ↦ Function.uncurry φ q + ((q.1 - t₀) ^ 2 + ‖q.2 - x₀‖ ^ 2)) (t₀, x₀)
    exact hφ.add ((contDiff_spaceTimeQuad t₀ x₀).contDiffAt.of_le (by simp))
  have hψ_st : StrictTouchesEvoFromAboveOn I Ω u ψ t₀ x₀ := by
    rw [touchesEvoFromAboveOn_iff] at ht
    rw [strictTouchesEvoFromAboveOn_iff]
    refine ⟨ht.1, ht.2.1, by simp [ψ, ht.2.2.1], ht.2.2.2.mono fun q hq hne ↦ ?_⟩
    have hne' : q.1 ≠ t₀ ∨ q.2 ≠ x₀ := by
      by_contra hnot
      push Not at hnot
      exact hne (Prod.ext hnot.1 hnot.2)
    have hpos : 0 < (q.1 - t₀) ^ 2 + ‖q.2 - x₀‖ ^ 2 := by
      rcases hne' with htne | hxne
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr htne)) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
          (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxne)))
    change u q.1 q.2 < φ q.1 q.2 + ((q.1 - t₀) ^ 2 + ‖q.2 - x₀‖ ^ 2)
    linarith
  have hφ_diff : DifferentiableAt ℝ (Function.uncurry φ) (t₀, x₀) :=
    hφ.differentiableAt one_ne_zero
  have hline_t : DifferentiableAt ℝ (fun t : ℝ ↦ (t, x₀)) t₀ :=
    differentiableAt_id.prodMk (differentiableAt_const x₀)
  have hline_x : DifferentiableAt ℝ (fun x : E ↦ (t₀, x)) x₀ :=
    (differentiableAt_const t₀).prodMk differentiableAt_id
  have hφt : DifferentiableAt ℝ (fun t ↦ φ t x₀) t₀ := by
    simpa [Function.comp_def] using hφ_diff.comp t₀ hline_t
  have hφx : DifferentiableAt ℝ (fun x ↦ φ t₀ x) x₀ := by
    simpa [Function.comp_def] using hφ_diff.comp x₀ hline_x
  have hres := h t₀ x₀ ψ hψ_cd hψ_st
  have hd : deriv (fun t ↦ ψ t x₀) t₀ = deriv (fun t ↦ φ t x₀) t₀ :=
    deriv_add_spaceTimeQuad φ t₀ x₀ hφt
  have hg : gradient (ψ t₀) x₀ = gradient (φ t₀) x₀ :=
    gradient_add_spaceTimeQuad φ t₀ x₀ hφx
  rwa [hd, hg] at hres

/-- **Strict-touching equivalence for supersolutions**: testing against `TouchesEvoFromBelowOn`
is equivalent to testing against `StrictTouchesEvoFromBelowOn`. -/
theorem isEvolutiveHJSupersolutionOn_iff_strict {H : E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} :
    IsEvolutiveHJSupersolutionOn H I Ω u ↔
      ∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        StrictTouchesEvoFromBelowOn I Ω u φ t₀ x₀ →
        0 ≤ deriv (fun t ↦ φ t x₀) t₀ + H x₀ (gradient (φ t₀) x₀) := by
  rw [isEvolutiveHJSupersolutionOn_iff_neg, isEvolutiveHJSubsolutionOn_iff_strict]
  constructor
  · intro h t₀ x₀ φ hφ ht
    have hneg := h t₀ x₀ (fun t x ↦ -φ t x) (contDiffAt_uncurry_neg hφ)
      (strictTouchesEvoFromBelowOn_iff_neg.mp ht)
    have hd : deriv (fun t ↦ -φ t x₀) t₀ = -deriv (fun t ↦ φ t x₀) t₀ := deriv.neg
    rw [hd, gradient_neg_at, neg_neg] at hneg
    linarith
  · intro h t₀ x₀ φ hφ ht
    have ht' : StrictTouchesEvoFromBelowOn I Ω u (fun t x ↦ -φ t x) t₀ x₀ := by
      rw [strictTouchesEvoFromBelowOn_iff_neg]
      simpa only [neg_neg] using ht
    have hneg := h t₀ x₀ (fun t x ↦ -φ t x) (contDiffAt_uncurry_neg hφ) ht'
    have hd : deriv (fun t ↦ -φ t x₀) t₀ = -deriv (fun t ↦ φ t x₀) t₀ := deriv.neg
    rw [hd, gradient_neg_at] at hneg
    linarith

private lemma deriv_eq_and_gradient_eq_of_touchesEvoFromAboveOn {I : Set ℝ} {Ω : Set E}
    {u φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E} (hIΩ : IsOpen (I ×ˢ Ω))
    (hu : ContDiffAt ℝ 1 (Function.uncurry u) (t₀, x₀))
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀))
    (ht : TouchesEvoFromAboveOn I Ω u φ t₀ x₀) :
    deriv (fun t ↦ φ t x₀) t₀ = deriv (fun t ↦ u t x₀) t₀ ∧
      gradient (φ t₀) x₀ = gradient (u t₀) x₀ := by
  rw [touchesEvoFromAboveOn_iff] at ht
  rcases ht with ⟨ht₀, hx₀, _, hle⟩
  rw [nhdsWithin_eq_nhds.mpr (hIΩ.mem_nhds ⟨ht₀, hx₀⟩)] at hle
  have hu_diff : DifferentiableAt ℝ (Function.uncurry u) (t₀, x₀) := hu.differentiableAt one_ne_zero
  have hφ_diff : DifferentiableAt ℝ (Function.uncurry φ) (t₀, x₀) := hφ.differentiableAt one_ne_zero
  have hline_t : DifferentiableAt ℝ (fun t : ℝ ↦ (t, x₀)) t₀ :=
    differentiableAt_id.prodMk (differentiableAt_const x₀)
  have hline_x : DifferentiableAt ℝ (fun x : E ↦ (t₀, x)) x₀ :=
    (differentiableAt_const t₀).prodMk differentiableAt_id
  have hut : DifferentiableAt ℝ (fun t ↦ u t x₀) t₀ := by
    simpa [Function.comp_def] using hu_diff.comp t₀ hline_t
  have hφt : DifferentiableAt ℝ (fun t ↦ φ t x₀) t₀ := by
    simpa [Function.comp_def] using hφ_diff.comp t₀ hline_t
  have hux : DifferentiableAt ℝ (fun x ↦ u t₀ x) x₀ := by
    simpa [Function.comp_def] using hu_diff.comp x₀ hline_x
  have hφx : DifferentiableAt ℝ (fun x ↦ φ t₀ x) x₀ := by
    simpa [Function.comp_def] using hφ_diff.comp x₀ hline_x
  have hmax_t : IsLocalMax (fun t ↦ u t x₀ - φ t x₀) t₀ := by
    have hslice : ∀ᶠ t in 𝓝 t₀, u t x₀ ≤ φ t x₀ :=
      ((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually hle
    filter_upwards [hslice] with t ht_le
    linarith
  have hd_eq : deriv (fun t ↦ φ t x₀) t₀ = deriv (fun t ↦ u t x₀) t₀ := by
    have h0 := hmax_t.deriv_eq_zero
    have hsub : deriv (fun t ↦ u t x₀ - φ t x₀) t₀ =
        deriv (fun t ↦ u t x₀) t₀ - deriv (fun t ↦ φ t x₀) t₀ :=
      (hut.hasDerivAt.sub hφt.hasDerivAt).deriv
    linarith
  have hmax_x : IsLocalMax (fun x ↦ u t₀ x - φ t₀ x) x₀ := by
    have hslice : ∀ᶠ x in 𝓝 x₀, u t₀ x ≤ φ t₀ x :=
      ((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually hle
    filter_upwards [hslice] with x hx_le
    linarith
  have hf_eq : fderiv ℝ (fun x ↦ φ t₀ x) x₀ = fderiv ℝ (fun x ↦ u t₀ x) x₀ := by
    have h0 := hmax_x.fderiv_eq_zero
    have hsub : fderiv ℝ (fun x ↦ u t₀ x - φ t₀ x) x₀ =
        fderiv ℝ (fun x ↦ u t₀ x) x₀ - fderiv ℝ (fun x ↦ φ t₀ x) x₀ :=
      fderiv_sub hux hφx
    exact (sub_eq_zero.mp (hsub.symm.trans h0)).symm
  have hg_eq : gradient (φ t₀) x₀ = gradient (u t₀) x₀ := by
    simp only [gradient, hf_eq]
  exact ⟨hd_eq, hg_eq⟩

/-- **Classical $C^1$ equivalence for subsolutions**: on an open set `I ×ˢ Ω`, a $C^1$ function
`u` is an evolutionary Hamilton–Jacobi viscosity subsolution if and only if
`∂ₜ u(t₀, x₀) + H(x₀, ∇ u(t₀, x₀)) ≤ 0` pointwise on `I ×ˢ Ω`. -/
theorem isEvolutiveHJSubsolutionOn_iff_classical {H : E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} (hIΩ : IsOpen (I ×ˢ Ω))
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ Ω)) :
    IsEvolutiveHJSubsolutionOn H I Ω u ↔
      ∀ t₀ ∈ I, ∀ x₀ ∈ Ω, deriv (fun t ↦ u t x₀) t₀ + H x₀ (gradient (u t₀) x₀) ≤ 0 := by
  rw [isEvolutiveHJSubsolutionOn_iff]
  refine ⟨fun h t₀ ht₀ x₀ hx₀ ↦ ?_, fun h t₀ x₀ φ hφ ht ↦ ?_⟩
  · exact h t₀ x₀ u (hu.contDiffAt (hIΩ.mem_nhds ⟨ht₀, hx₀⟩))
      (touchesEvoFromAboveOn_iff.mpr ⟨ht₀, hx₀, rfl, .of_forall fun _ ↦ le_rfl⟩)
  · have ht_mem := touchesEvoFromAboveOn_iff.mp ht
    have hu_at : ContDiffAt ℝ 1 (Function.uncurry u) (t₀, x₀) :=
      hu.contDiffAt (hIΩ.mem_nhds ⟨ht_mem.1, ht_mem.2.1⟩)
    obtain ⟨hd, hg⟩ := deriv_eq_and_gradient_eq_of_touchesEvoFromAboveOn hIΩ hu_at hφ ht
    rw [hd, hg]
    exact h t₀ ht_mem.1 x₀ ht_mem.2.1

/-- **Classical $C^1$ equivalence for supersolutions**: on an open set `I ×ˢ Ω`, a $C^1$ function
`u` is an evolutionary Hamilton–Jacobi viscosity supersolution if and only if
`0 ≤ ∂ₜ u(t₀, x₀) + H(x₀, ∇ u(t₀, x₀))` pointwise on `I ×ˢ Ω`. -/
theorem isEvolutiveHJSupersolutionOn_iff_classical {H : E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} (hIΩ : IsOpen (I ×ˢ Ω))
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ Ω)) :
    IsEvolutiveHJSupersolutionOn H I Ω u ↔
      ∀ t₀ ∈ I, ∀ x₀ ∈ Ω, 0 ≤ deriv (fun t ↦ u t x₀) t₀ + H x₀ (gradient (u t₀) x₀) := by
  have hu_neg : ContDiffOn ℝ 1 (Function.uncurry (fun t x ↦ -u t x)) (I ×ˢ Ω) := by
    change ContDiffOn ℝ 1 (fun q ↦ -Function.uncurry u q) (I ×ˢ Ω)
    exact hu.neg
  rw [isEvolutiveHJSupersolutionOn_iff_neg,
    isEvolutiveHJSubsolutionOn_iff_classical hIΩ hu_neg]
  constructor
  · intro h t₀ ht₀ x₀ hx₀
    have hres := h t₀ ht₀ x₀ hx₀
    have hd : deriv (fun t ↦ -u t x₀) t₀ = -deriv (fun t ↦ u t x₀) t₀ := deriv.neg
    rw [hd, gradient_neg_at, neg_neg] at hres
    linarith
  · intro h t₀ ht₀ x₀ hx₀
    have hres := h t₀ ht₀ x₀ hx₀
    have hd : deriv (fun t ↦ -u t x₀) t₀ = -deriv (fun t ↦ u t x₀) t₀ := deriv.neg
    rw [hd, gradient_neg_at, neg_neg]
    linarith

/-- **Classical $C^1$ equivalence for solutions**: on an open set `I ×ˢ Ω`, a $C^1$ function `u`
is an evolutionary Hamilton–Jacobi viscosity solution if and only if
`∂ₜ u(t₀, x₀) + H(x₀, ∇ u(t₀, x₀)) = 0` pointwise on `I ×ˢ Ω`. -/
theorem isEvolutiveHJSolutionOn_iff_classical {H : E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} (hIΩ : IsOpen (I ×ˢ Ω))
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ Ω)) :
    IsEvolutiveHJSolutionOn H I Ω u ↔
      ∀ t₀ ∈ I, ∀ x₀ ∈ Ω, deriv (fun t ↦ u t x₀) t₀ + H x₀ (gradient (u t₀) x₀) = 0 := by
  rw [isEvolutiveHJSolutionOn_iff, isEvolutiveHJSubsolutionOn_iff_classical hIΩ hu,
    isEvolutiveHJSupersolutionOn_iff_classical hIΩ hu]
  exact ⟨fun ⟨h1, h2⟩ t₀ ht₀ x₀ hx₀ ↦ le_antisymm (h1 t₀ ht₀ x₀ hx₀) (h2 t₀ ht₀ x₀ hx₀),
    fun h ↦ ⟨fun t₀ ht₀ x₀ hx₀ ↦ (h t₀ ht₀ x₀ hx₀).le,
      fun t₀ ht₀ x₀ hx₀ ↦ (h t₀ ht₀ x₀ hx₀).ge⟩⟩

end EvolutiveHJ

/-! ### Section 3: Space-Time Stability and Compact-Fiber Perturbed Test Function Lemmas -/

section Stability

variable {E : Type*} [MetricSpace E] [ProperSpace E]

/-- **Space-time Crandall–Lions stability lemma (touching from above)**: if continuous functions
`us k` on an open space-time domain `I ×ˢ Ω` converge locally uniformly to `u`, and `φ`
(continuous near `(t₀, x₀)`) strictly touches `u` from above at `(t₀, x₀) ∈ I ×ˢ Ω`, then there
exist `N : ℕ`, `ts : ℕ → ℝ`, and `xs : ℕ → E` with `(ts k, xs k) → (t₀, x₀)` such that for all
`k ≥ N`, `(ts k, xs k) ∈ I ×ˢ Ω` and `(t, x) ↦ φ t x + (us k (ts k) (xs k) - φ (ts k) (xs k))`
touches `us k` from above at `(ts k, xs k)`. -/
theorem exists_touchesEvoFromAboveOn_of_tendstoLocallyUniformlyOn {I : Set ℝ} {Ω : Set E}
    {us : ℕ → ℝ → E → ℝ} {u φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E} (hIΩ : IsOpen (I ×ˢ Ω))
    (hus : ∀ k, ContinuousOn (Function.uncurry (us k)) (I ×ˢ Ω))
    (hconv : TendstoLocallyUniformlyOn (fun k ↦ Function.uncurry (us k))
      (Function.uncurry u) atTop (I ×ˢ Ω))
    (hφ : ∀ᶠ q in 𝓝 (t₀, x₀), ContinuousAt (Function.uncurry φ) q)
    (ht : StrictTouchesEvoFromAboveOn I Ω u φ t₀ x₀) :
    ∃ (N : ℕ) (ts : ℕ → ℝ) (xs : ℕ → E),
      Tendsto (fun k ↦ (ts k, xs k)) atTop (𝓝 (t₀, x₀)) ∧
      ∀ k ≥ N, ts k ∈ I ∧ xs k ∈ Ω ∧
        TouchesEvoFromAboveOn I Ω (us k)
          (fun t x ↦ φ t x + (us k (ts k) (xs k) - φ (ts k) (xs k))) (ts k) (xs k) := by
  obtain ⟨N, qs, hlim, htouch⟩ := exists_touchesFromAboveOn_of_tendstoLocallyUniformlyOn
    hIΩ hus hconv hφ (strictTouchesEvoFromAboveOn_iff_strictTouchesFromAboveOn.mp ht)
  refine ⟨N, fun k ↦ (qs k).1, fun k ↦ (qs k).2, hlim, fun k hk ↦ ?_⟩
  obtain ⟨hq_mem, hq_touch⟩ := htouch k hk
  refine ⟨hq_mem.1, hq_mem.2, ?_⟩
  rw [touchesEvoFromAboveOn_iff_touchesFromAboveOn]
  simpa [Function.uncurry] using hq_touch

/-- **Space-time Crandall–Lions stability lemma (touching from below)**: exact dual of
`exists_touchesEvoFromAboveOn_of_tendstoLocallyUniformlyOn` for
`StrictTouchesEvoFromBelowOn`. -/
theorem exists_touchesEvoFromBelowOn_of_tendstoLocallyUniformlyOn {I : Set ℝ} {Ω : Set E}
    {us : ℕ → ℝ → E → ℝ} {u φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E} (hIΩ : IsOpen (I ×ˢ Ω))
    (hus : ∀ k, ContinuousOn (Function.uncurry (us k)) (I ×ˢ Ω))
    (hconv : TendstoLocallyUniformlyOn (fun k ↦ Function.uncurry (us k))
      (Function.uncurry u) atTop (I ×ˢ Ω))
    (hφ : ∀ᶠ q in 𝓝 (t₀, x₀), ContinuousAt (Function.uncurry φ) q)
    (ht : StrictTouchesEvoFromBelowOn I Ω u φ t₀ x₀) :
    ∃ (N : ℕ) (ts : ℕ → ℝ) (xs : ℕ → E),
      Tendsto (fun k ↦ (ts k, xs k)) atTop (𝓝 (t₀, x₀)) ∧
      ∀ k ≥ N, ts k ∈ I ∧ xs k ∈ Ω ∧
        TouchesEvoFromBelowOn I Ω (us k)
          (fun t x ↦ φ t x + (us k (ts k) (xs k) - φ (ts k) (xs k))) (ts k) (xs k) := by
  obtain ⟨N, qs, hlim, htouch⟩ := exists_touchesFromBelowOn_of_tendstoLocallyUniformlyOn
    hIΩ hus hconv hφ (strictTouchesEvoFromBelowOn_iff_strictTouchesFromBelowOn.mp ht)
  refine ⟨N, fun k ↦ (qs k).1, fun k ↦ (qs k).2, hlim, fun k hk ↦ ?_⟩
  obtain ⟨hq_mem, hq_touch⟩ := htouch k hk
  refine ⟨hq_mem.1, hq_mem.2, ?_⟩
  rw [touchesEvoFromBelowOn_iff_touchesFromBelowOn]
  simpa [Function.uncurry] using hq_touch

/-- **Compact-fiber perturbed test function lemma (maximum)**: if `V` is a compact nonempty
topological space, `us k` converge locally uniformly on `(I ×ˢ Ω) ×ˢ univ` to `(t, x, v) ↦ u t x`
on open `I ×ˢ Ω`, `εs k → 0`, `η : V → ℝ` is continuous, and `φ` (continuous near `(t₀, x₀)`)
strictly touches `u` from above at `(t₀, x₀)`, then eventually there exist `(ts k, xs k, vs k)`
with `(ts k, xs k) → (t₀, x₀)` and neighborhoods `U ⊆ I ×ˢ Ω` of `(ts k, xs k)` on which
`(q, w) ↦ us k q.1 q.2 w - (φ q.1 q.2 + εs k * η w)` attains its maximum at
`((ts k, xs k), vs k)`. -/
theorem exists_localMax_perturbed_of_tendstoLocallyUniformlyOn
    {V : Type*} [TopologicalSpace V] [CompactSpace V] [Nonempty V]
    {I : Set ℝ} {Ω : Set E} {us : ℕ → ℝ → E → V → ℝ} {εs : ℕ → ℝ}
    {u φ : ℝ → E → ℝ} {η : V → ℝ} {t₀ : ℝ} {x₀ : E} (hIΩ : IsOpen (I ×ˢ Ω))
    (hus : ∀ k, ContinuousOn (fun q : (ℝ × E) × V ↦ us k q.1.1 q.1.2 q.2)
      ((I ×ˢ Ω) ×ˢ (Set.univ : Set V)))
    (hconv : TendstoLocallyUniformlyOn
      (fun k (q : (ℝ × E) × V) ↦ us k q.1.1 q.1.2 q.2)
      (fun q : (ℝ × E) × V ↦ u q.1.1 q.1.2) atTop ((I ×ˢ Ω) ×ˢ (Set.univ : Set V)))
    (hε : Tendsto εs atTop (𝓝 0))
    (hφ : ∀ᶠ q in 𝓝 (t₀, x₀), ContinuousAt (Function.uncurry φ) q)
    (hη : Continuous η)
    (ht : StrictTouchesEvoFromAboveOn I Ω u φ t₀ x₀) :
    ∃ (N : ℕ) (ts : ℕ → ℝ) (xs : ℕ → E) (vs : ℕ → V),
      Tendsto (fun k ↦ (ts k, xs k)) atTop (𝓝 (t₀, x₀)) ∧
      ∀ k ≥ N, ts k ∈ I ∧ xs k ∈ Ω ∧
        ∃ U ∈ 𝓝 (ts k, xs k), U ⊆ I ×ˢ Ω ∧
          ∀ q ∈ U, ∀ w : V,
            us k q.1 q.2 w - (φ q.1 q.2 + εs k * η w) ≤
              us k (ts k) (xs k) (vs k) - (φ (ts k) (xs k) + εs k * η (vs k)) := by
  rw [strictTouchesEvoFromAboveOn_iff] at ht
  rcases ht with ⟨ht₀, hx₀, heq, hlt⟩
  rw [nhdsWithin_eq_nhds.mpr (hIΩ.mem_nhds ⟨ht₀, hx₀⟩)] at hlt
  have hIΩ_ev : ∀ᶠ q in 𝓝 (t₀, x₀), q ∈ I ×ˢ Ω := hIΩ.mem_nhds ⟨ht₀, hx₀⟩
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.eventually_nhds_iff.mp (hIΩ_ev.and (hφ.and hlt))
  set r : ℝ := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  set K : Set (ℝ × E) := Metric.closedBall (t₀, x₀) r
  have hK_sub : ∀ q ∈ K,
      q ∈ I ×ˢ Ω ∧ ContinuousAt (Function.uncurry φ) q ∧ (q ≠ (t₀, x₀) → u q.1 q.2 < φ q.1 q.2) :=
    fun q hq ↦ hr₀_sub (lt_of_le_of_lt hq (half_lt_self hr₀))
  have hK_IΩ : K ⊆ I ×ˢ Ω := fun q hq ↦ (hK_sub q hq).1
  have hK_compact : IsCompact K := isCompact_closedBall (t₀, x₀) r
  have hKV_compact : IsCompact (K ×ˢ (Set.univ : Set V)) := hK_compact.prod isCompact_univ
  have hKV_sub : K ×ˢ (Set.univ : Set V) ⊆ (I ×ˢ Ω) ×ˢ (Set.univ : Set V) :=
    Set.prod_mono hK_IΩ Subset.rfl
  have hφ_cont : ContinuousOn (Function.uncurry φ) K :=
    fun q hq ↦ (hK_sub q hq).2.1.continuousWithinAt
  have hunif : TendstoUniformlyOn
      (fun k (q : (ℝ × E) × V) ↦ us k q.1.1 q.1.2 q.2)
      (fun q : (ℝ × E) × V ↦ u q.1.1 q.1.2) atTop (K ×ˢ (Set.univ : Set V)) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hKV_compact).mp
      (hconv.mono hKV_sub)
  have hu_flat_cont : ContinuousOn (fun q : (ℝ × E) × V ↦ u q.1.1 q.1.2)
      (K ×ˢ (Set.univ : Set V)) :=
    hunif.continuousOn (.of_forall fun k ↦ (hus k).mono hKV_sub)
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hu_cont : ContinuousOn (Function.uncurry u) K := by
    have hcomp : (fun q : ℝ × E ↦ u q.1 q.2) =
        (fun p : (ℝ × E) × V ↦ u p.1.1 p.1.2) ∘ (fun q : ℝ × E ↦ (q, v₀)) := rfl
    rw [show Function.uncurry u = fun q : ℝ × E ↦ u q.1 q.2 from rfl, hcomp]
    exact hu_flat_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun q hq ↦ ⟨hq, Set.mem_univ v₀⟩
  have hobj_cont : ∀ k, ContinuousOn
      (fun p : (ℝ × E) × V ↦ us k p.1.1 p.1.2 p.2 - (φ p.1.1 p.1.2 + εs k * η p.2))
      (K ×ˢ (Set.univ : Set V)) := fun k ↦ by
    have hc1 : ContinuousOn (fun p : (ℝ × E) × V ↦ φ p.1.1 p.1.2) (K ×ˢ (Set.univ : Set V)) :=
      hφ_cont.comp continuous_fst.continuousOn fun p hp ↦ hp.1
    have hc2 : ContinuousOn (fun p : (ℝ × E) × V ↦ εs k * η p.2) (K ×ˢ (Set.univ : Set V)) :=
      (continuous_const.mul (hη.comp continuous_snd)).continuousOn
    exact ((hus k).mono hKV_sub).sub (hc1.add hc2)
  have hKV_ne : (K ×ˢ (Set.univ : Set V)).Nonempty :=
    ⟨((t₀, x₀), v₀), ⟨Metric.mem_closedBall_self hr.le, Set.mem_univ v₀⟩⟩
  choose ps hps_mem hps_max using fun k : ℕ ↦
    hKV_compact.exists_isMaxOn hKV_ne (hobj_cont k)
  obtain ⟨M, hM_bound⟩ := isCompact_univ.exists_bound_of_continuousOn hη.continuousOn
  let ts : ℕ → ℝ := fun k ↦ (ps k).1.1
  let xs : ℕ → E := fun k ↦ (ps k).1.2
  let vs : ℕ → V := fun k ↦ (ps k).2
  have hps_tendsto : Tendsto (fun k ↦ (ts k, xs k)) atTop (𝓝 (t₀, x₀)) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    set A : Set (ℝ × E) := K \ Metric.ball (t₀, x₀) δ
    by_cases hA : A.Nonempty
    · obtain ⟨q₁, hq₁_A, hq₁_max⟩ := (hK_compact.diff Metric.isOpen_ball).exists_isMaxOn hA
        ((hu_cont.sub hφ_cont).mono Set.sdiff_subset)
      set m : ℝ := φ q₁.1 q₁.2 - u q₁.1 q₁.2
      have hm : 0 < m := sub_pos.mpr
        ((hK_sub q₁ hq₁_A.1).2.2 fun h ↦ hq₁_A.2 (h ▸ mem_ball_self hδ))
      have hconv_ev : ∀ᶠ k in atTop, ∀ p ∈ K ×ˢ (Set.univ : Set V),
          |u p.1.1 p.1.2 - us k p.1.1 p.1.2 p.2| < m / 4 := by
        filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunif) (m / 4) (by positivity)] with k hk
        intro p hp
        simpa [Real.dist_eq] using hk p hp
      have heps_ev : ∀ᶠ k in atTop, |εs k| * (M + 1) < m / 4 := by
        have hmul : Tendsto (fun k ↦ |εs k| * (M + 1)) atTop (𝓝 (|0| * (M + 1))) :=
          hε.abs.mul_const (M + 1)
        rw [abs_zero, zero_mul] at hmul
        exact hmul.eventually (Iio_mem_nhds (by positivity))
      filter_upwards [hconv_ev, heps_ev] with k hk_u hk_eps
      by_contra hnot
      have hmem_k : (ts k, xs k) ∈ K := (hps_mem k).1
      have h1 : |u t₀ x₀ - us k t₀ x₀ v₀| < m / 4 :=
        hk_u ((t₀, x₀), v₀) ⟨Metric.mem_closedBall_self hr.le, Set.mem_univ v₀⟩
      have h2 : |u (ts k) (xs k) - us k (ts k) (xs k) (vs k)| < m / 4 :=
        hk_u (ps k) (hps_mem k)
      have h3 : u (ts k) (xs k) - φ (ts k) (xs k) ≤ u q₁.1 q₁.2 - φ q₁.1 q₁.2 :=
        hq₁_max ⟨hmem_k, hnot⟩
      have h4 : us k t₀ x₀ v₀ - (φ t₀ x₀ + εs k * η v₀) ≤
          us k (ts k) (xs k) (vs k) - (φ (ts k) (xs k) + εs k * η (vs k)) := by
        exact @hps_max k ((t₀, x₀), v₀) ⟨Metric.mem_closedBall_self hr.le, Set.mem_univ v₀⟩
      have heta_v₀ : |εs k * η v₀| < m / 4 := by
        rw [abs_mul]
        have hbd : |η v₀| ≤ M := by
          simpa [Real.norm_eq_abs] using hM_bound v₀ (Set.mem_univ v₀)
        calc |εs k| * |η v₀| ≤ |εs k| * (M + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
          _ < m / 4 := hk_eps
      have heta_vk : |εs k * η (vs k)| < m / 4 := by
        rw [abs_mul]
        have hbd : |η (vs k)| ≤ M := by
          simpa [Real.norm_eq_abs] using hM_bound (vs k) (Set.mem_univ (vs k))
        calc |εs k| * |η (vs k)| ≤ |εs k| * (M + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
          _ < m / 4 := hk_eps
      linarith [(abs_lt.mp h1).2, (abs_lt.mp h2).1, (abs_lt.mp heta_v₀).2,
        (abs_lt.mp heta_vk).1]
    · rw [Set.not_nonempty_iff_eq_empty] at hA
      exact .of_forall fun k ↦ by_contra fun hnot ↦ by
        have : (ts k, xs k) ∈ A := ⟨(hps_mem k).1, hnot⟩
        rwa [hA] at this
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hps_tendsto.eventually (Metric.ball_mem_nhds (t₀, x₀) hr))
  refine ⟨N, ts, xs, vs, hps_tendsto, fun k hk ↦ ?_⟩
  have hball_mem : (ts k, xs k) ∈ Metric.ball (t₀, x₀) r := hN k hk
  have hmem_IΩ : (ts k, xs k) ∈ I ×ˢ Ω := hK_IΩ (Metric.ball_subset_closedBall hball_mem)
  refine ⟨hmem_IΩ.1, hmem_IΩ.2, Metric.ball (t₀, x₀) r, Metric.isOpen_ball.mem_nhds hball_mem,
    Metric.ball_subset_closedBall.trans hK_IΩ, fun q hq w ↦ ?_⟩
  exact @hps_max k (q, w) ⟨Metric.ball_subset_closedBall hq, Set.mem_univ w⟩

/-- **Compact-fiber perturbed test function lemma (minimum)**: exact dual of
`exists_localMax_perturbed_of_tendstoLocallyUniformlyOn` for `StrictTouchesEvoFromBelowOn`. -/
theorem exists_localMin_perturbed_of_tendstoLocallyUniformlyOn
    {V : Type*} [TopologicalSpace V] [CompactSpace V] [Nonempty V]
    {I : Set ℝ} {Ω : Set E} {us : ℕ → ℝ → E → V → ℝ} {εs : ℕ → ℝ}
    {u φ : ℝ → E → ℝ} {η : V → ℝ} {t₀ : ℝ} {x₀ : E} (hIΩ : IsOpen (I ×ˢ Ω))
    (hus : ∀ k, ContinuousOn (fun q : (ℝ × E) × V ↦ us k q.1.1 q.1.2 q.2)
      ((I ×ˢ Ω) ×ˢ (Set.univ : Set V)))
    (hconv : TendstoLocallyUniformlyOn
      (fun k (q : (ℝ × E) × V) ↦ us k q.1.1 q.1.2 q.2)
      (fun q : (ℝ × E) × V ↦ u q.1.1 q.1.2) atTop ((I ×ˢ Ω) ×ˢ (Set.univ : Set V)))
    (hε : Tendsto εs atTop (𝓝 0))
    (hφ : ∀ᶠ q in 𝓝 (t₀, x₀), ContinuousAt (Function.uncurry φ) q)
    (hη : Continuous η)
    (ht : StrictTouchesEvoFromBelowOn I Ω u φ t₀ x₀) :
    ∃ (N : ℕ) (ts : ℕ → ℝ) (xs : ℕ → E) (vs : ℕ → V),
      Tendsto (fun k ↦ (ts k, xs k)) atTop (𝓝 (t₀, x₀)) ∧
      ∀ k ≥ N, ts k ∈ I ∧ xs k ∈ Ω ∧
        ∃ U ∈ 𝓝 (ts k, xs k), U ⊆ I ×ˢ Ω ∧
          ∀ q ∈ U, ∀ w : V,
            us k (ts k) (xs k) (vs k) - (φ (ts k) (xs k) + εs k * η (vs k)) ≤
              us k q.1 q.2 w - (φ q.1 q.2 + εs k * η w) := by
  obtain ⟨N, ts, xs, vs, hlim, hmax⟩ :=
    exists_localMax_perturbed_of_tendstoLocallyUniformlyOn
      (us := fun k t x w ↦ -us k t x w) (u := fun t x ↦ -u t x)
      (φ := fun t x ↦ -φ t x) (η := fun w ↦ -η w) hIΩ
      (fun k ↦ (hus k).neg)
      (uniformContinuous_neg.comp_tendstoLocallyUniformlyOn hconv)
      hε (hφ.mono fun _ hq ↦ hq.neg) hη.neg
      (strictTouchesEvoFromBelowOn_iff_neg.mp ht)
  refine ⟨N, ts, xs, vs, hlim, fun k hk ↦ ?_⟩
  obtain ⟨htk, hxk, U, hU_nhds, hU_sub, hU_max⟩ := hmax k hk
  refine ⟨htk, hxk, U, hU_nhds, hU_sub, fun q hq w ↦ ?_⟩
  have hineq := hU_max q hq w
  linarith

end Stability

/-! ### Section 4: Stability of Evolutionary Hamilton–Jacobi Viscosity Solutions -/

section HJStabilityHelpers

private lemma tendsto_deriv_and_gradient_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E}
    {ts : ℕ → ℝ} {xs : ℕ → E} (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀))
    (hlim : Tendsto (fun k ↦ (ts k, xs k)) atTop (𝓝 (t₀, x₀))) :
    Tendsto (fun k ↦ deriv (fun t ↦ φ t (xs k)) (ts k)) atTop (𝓝 (deriv (fun t ↦ φ t x₀) t₀)) ∧
      Tendsto (fun k ↦ gradient (φ (ts k)) (xs k)) atTop (𝓝 (gradient (φ t₀) x₀)) := by
  let Φ : ℝ × E → ℝ := Function.uncurry φ
  have hΦ_ev : ∀ᶠ q in 𝓝 (t₀, x₀), ContDiffAt ℝ 1 Φ q := hφ.eventually (by simp)
  have hΦ_fderiv_cont : ContinuousAt (fderiv ℝ Φ) (t₀, x₀) :=
    (hφ.fderiv_right (m := 0) le_rfl).continuousAt
  have hd_formula : ∀ q : ℝ × E, ContDiffAt ℝ 1 Φ q →
      deriv (fun t ↦ φ t q.2) q.1 = fderiv ℝ Φ q (1, 0) := fun q hq ↦ by
    have hdiff := (hq.differentiableAt one_ne_zero).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ ↦ (t, q.2)) (1, 0) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    exact (hdiff.comp_hasDerivAt q.1 hline).deriv
  have hg_formula : ∀ q : ℝ × E, ContDiffAt ℝ 1 Φ q →
      gradient (φ q.1) q.2 =
        (InnerProductSpace.toDual ℝ E).symm
          ((fderiv ℝ Φ q).comp (ContinuousLinearMap.inr ℝ ℝ E)) := fun q hq ↦ by
    have hdiff := (hq.differentiableAt one_ne_zero).hasFDerivAt
    have hslice : HasFDerivAt (fun x : E ↦ Φ (q.1, x))
        ((fderiv ℝ Φ q).comp (ContinuousLinearMap.inr ℝ ℝ E)) q.2 := by
      have hinr : HasFDerivAt (fun x : E ↦ (q.1, x)) (ContinuousLinearMap.inr ℝ ℝ E) q.2 :=
        (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
      exact hdiff.comp q.2 hinr
    rw [gradient, show fderiv ℝ (φ q.1) q.2 =
      (fderiv ℝ Φ q).comp (ContinuousLinearMap.inr ℝ ℝ E) from hslice.fderiv]
  have hd_tend : Tendsto (fun k ↦ deriv (fun t ↦ φ t (xs k)) (ts k)) atTop
      (𝓝 (deriv (fun t ↦ φ t x₀) t₀)) := by
    have hlim_ev : Tendsto (fun k ↦ fderiv ℝ Φ (ts k, xs k) (1, 0)) atTop
        (𝓝 (fderiv ℝ Φ (t₀, x₀) (1, 0))) :=
      (((ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.continuousAt.comp
        hΦ_fderiv_cont).tendsto).comp hlim
    rw [hd_formula (t₀, x₀) hφ]
    refine hlim_ev.congr' ?_
    filter_upwards [hlim.eventually hΦ_ev] with k hk
    exact (hd_formula (ts k, xs k) hk).symm
  have hg_tend : Tendsto (fun k ↦ gradient (φ (ts k)) (xs k)) atTop (𝓝 (gradient (φ t₀) x₀)) := by
    let L : (ℝ × E →L[ℝ] ℝ) →L[ℝ] E :=
      ((InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap).comp
        (ContinuousLinearMap.compL ℝ E (ℝ × E) ℝ |>.flip (ContinuousLinearMap.inr ℝ ℝ E))
    have hlim_ev : Tendsto (fun k ↦ L (fderiv ℝ Φ (ts k, xs k))) atTop
        (𝓝 (L (fderiv ℝ Φ (t₀, x₀)))) :=
      (L.continuous.continuousAt.comp hΦ_fderiv_cont).tendsto.comp hlim
    have hL_eq : ∀ q : ℝ × E, ContDiffAt ℝ 1 Φ q → gradient (φ q.1) q.2 = L (fderiv ℝ Φ q) :=
      fun q hq ↦ hg_formula q hq
    rw [hL_eq (t₀, x₀) hφ]
    refine hlim_ev.congr' ?_
    filter_upwards [hlim.eventually hΦ_ev] with k hk
    exact (hL_eq (ts k, xs k) hk).symm
  exact ⟨hd_tend, hg_tend⟩

private lemma tendsto_hamiltonian_eval {E : Type*} [TopologicalSpace E]
    {Hs : ℕ → E → E → ℝ} {H : E → E → ℝ} {Ω : Set E}
    {xs ps : ℕ → E} {x₀ p₀ : E} (hx₀ : Ω ∈ 𝓝 x₀)
    (hH_cont : ContinuousOn (fun q : E × E ↦ H q.1 q.2) (Ω ×ˢ Set.univ))
    (hconv_H : TendstoLocallyUniformlyOn (fun k (q : E × E) ↦ Hs k q.1 q.2)
      (fun q : E × E ↦ H q.1 q.2) atTop (Ω ×ˢ Set.univ))
    (hxs : Tendsto xs atTop (𝓝 x₀)) (hps : Tendsto ps atTop (𝓝 p₀)) :
    Tendsto (fun k ↦ Hs k (xs k) (ps k)) atTop (𝓝 (H x₀ p₀)) := by
  have hmem : Ω ×ˢ (Set.univ : Set E) ∈ 𝓝 (x₀, p₀) :=
    mem_nhds_prod_iff.mpr ⟨Ω, hx₀, Set.univ, univ_mem, Subset.rfl⟩
  have hlim_within : Tendsto (fun k ↦ (xs k, ps k)) atTop (𝓝[Ω ×ˢ Set.univ] (x₀, p₀)) := by
    rw [nhdsWithin_eq_nhds.mpr hmem]
    exact hxs.prodMk_nhds hps
  exact hconv_H.tendsto_comp (hH_cont (x₀, p₀) ⟨mem_of_mem_nhds hx₀, trivial⟩)
    ⟨mem_of_mem_nhds hx₀, trivial⟩ hlim_within

end HJStabilityHelpers

section HJStability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [ProperSpace E]

/-- **Crandall–Lions stability theorem for evolutionary Hamilton–Jacobi subsolutions**: if
continuous functions `us k` converge locally uniformly on open `I ×ˢ Ω` to `u`, Hamiltonians
`Hs k` converge locally uniformly on `Ω ×ˢ univ` to a continuous Hamiltonian `H`, and each
`us k` is an evolutionary Hamilton–Jacobi viscosity subsolution for `Hs k` on `I ×ˢ Ω`, then `u`
is an evolutionary Hamilton–Jacobi viscosity subsolution for `H` on `I ×ˢ Ω`. -/
theorem isEvolutiveHJSubsolutionOn_of_tendstoLocallyUniformlyOn
    {Hs : ℕ → E → E → ℝ} {H : E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {us : ℕ → ℝ → E → ℝ} {u : ℝ → E → ℝ} (hIΩ : IsOpen (I ×ˢ Ω))
    (hus_cont : ∀ k, ContinuousOn (Function.uncurry (us k)) (I ×ˢ Ω))
    (hconv_u : TendstoLocallyUniformlyOn (fun k ↦ Function.uncurry (us k))
      (Function.uncurry u) atTop (I ×ˢ Ω))
    (hH_cont : ContinuousOn (fun q : E × E ↦ H q.1 q.2) (Ω ×ˢ Set.univ))
    (hconv_H : TendstoLocallyUniformlyOn (fun k (q : E × E) ↦ Hs k q.1 q.2)
      (fun q : E × E ↦ H q.1 q.2) atTop (Ω ×ˢ Set.univ))
    (hsub : ∀ k, IsEvolutiveHJSubsolutionOn (Hs k) I Ω (us k)) :
    IsEvolutiveHJSubsolutionOn H I Ω u := by
  rw [isEvolutiveHJSubsolutionOn_iff_strict]
  intro t₀ x₀ φ hφ ht
  obtain ⟨N, ts, xs, hlim, htouch⟩ := exists_touchesEvoFromAboveOn_of_tendstoLocallyUniformlyOn
    hIΩ hus_cont hconv_u (hφ.eventually (by simp) |>.mono fun _ h ↦ h.continuousAt) ht
  have hΦ_ev : ∀ᶠ q in 𝓝 (t₀, x₀), ContDiffAt ℝ 1 (Function.uncurry φ) q :=
    hφ.eventually (by simp)
  have h_ineq : ∀ᶠ k in atTop,
      deriv (fun t ↦ φ t (xs k)) (ts k) + Hs k (xs k) (gradient (φ (ts k)) (xs k)) ≤ 0 := by
    filter_upwards [eventually_ge_atTop N, hlim.eventually hΦ_ev] with k hk_N hk_cd
    obtain ⟨_, _, htk_touch⟩ := htouch k hk_N
    let c : ℝ := us k (ts k) (xs k) - φ (ts k) (xs k)
    have hcd_shift : ContDiffAt ℝ 1 (Function.uncurry fun t x ↦ φ t x + c) (ts k, xs k) := by
      change ContDiffAt ℝ 1 (fun q : ℝ × E ↦ Function.uncurry φ q + c) (ts k, xs k)
      exact hk_cd.add contDiffAt_const
    have hsub_k := (isEvolutiveHJSubsolutionOn_iff.mp (hsub k))
      (ts k) (xs k) (fun t x ↦ φ t x + c) hcd_shift htk_touch
    have hd_shift : deriv (fun t ↦ φ t (xs k) + c) (ts k) =
        deriv (fun t ↦ φ t (xs k)) (ts k) := by
      have hline : DifferentiableAt ℝ (fun t : ℝ ↦ (t, xs k)) (ts k) :=
        differentiableAt_id.prodMk (differentiableAt_const (xs k))
      have hdiff : DifferentiableAt ℝ (fun t ↦ φ t (xs k)) (ts k) := by
        simpa [Function.comp_def] using (hk_cd.differentiableAt one_ne_zero).comp (ts k) hline
      exact (hdiff.hasDerivAt.add_const c).deriv
    have hg_shift : gradient (fun x ↦ φ (ts k) x + c) (xs k) =
        gradient (φ (ts k)) (xs k) := by
      simp only [gradient, fderiv_add_const]
    rwa [hd_shift, hg_shift] at hsub_k
  have ht_mem := (strictTouchesEvoFromAboveOn_iff.mp ht)
  have hΩ_nhds : Ω ∈ 𝓝 x₀ := by
    obtain ⟨U, hU_nhds, V, hV_nhds, hUV_sub⟩ :=
      mem_nhds_prod_iff.mp (hIΩ.mem_nhds ⟨ht_mem.1, ht_mem.2.1⟩)
    exact Filter.mem_of_superset hV_nhds fun x hx ↦
      (@hUV_sub (t₀, x) ⟨mem_of_mem_nhds hU_nhds, hx⟩).2
  obtain ⟨hd_lim, hg_lim⟩ := tendsto_deriv_and_gradient_of_contDiffAt hφ hlim
  have hxs_lim : Tendsto xs atTop (𝓝 x₀) := continuous_snd.continuousAt.tendsto.comp hlim
  have hH_lim : Tendsto (fun k ↦ Hs k (xs k) (gradient (φ (ts k)) (xs k))) atTop
      (𝓝 (H x₀ (gradient (φ t₀) x₀))) :=
    tendsto_hamiltonian_eval hΩ_nhds hH_cont hconv_H hxs_lim hg_lim
  exact le_of_tendsto (hd_lim.add hH_lim) h_ineq

/-- **Crandall–Lions stability theorem for evolutionary Hamilton–Jacobi supersolutions**: exact
dual of `isEvolutiveHJSubsolutionOn_of_tendstoLocallyUniformlyOn`. -/
theorem isEvolutiveHJSupersolutionOn_of_tendstoLocallyUniformlyOn
    {Hs : ℕ → E → E → ℝ} {H : E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {us : ℕ → ℝ → E → ℝ} {u : ℝ → E → ℝ} (hIΩ : IsOpen (I ×ˢ Ω))
    (hus_cont : ∀ k, ContinuousOn (Function.uncurry (us k)) (I ×ˢ Ω))
    (hconv_u : TendstoLocallyUniformlyOn (fun k ↦ Function.uncurry (us k))
      (Function.uncurry u) atTop (I ×ˢ Ω))
    (hH_cont : ContinuousOn (fun q : E × E ↦ H q.1 q.2) (Ω ×ˢ Set.univ))
    (hconv_H : TendstoLocallyUniformlyOn (fun k (q : E × E) ↦ Hs k q.1 q.2)
      (fun q : E × E ↦ H q.1 q.2) atTop (Ω ×ˢ Set.univ))
    (hsup : ∀ k, IsEvolutiveHJSupersolutionOn (Hs k) I Ω (us k)) :
    IsEvolutiveHJSupersolutionOn H I Ω u := by
  rw [isEvolutiveHJSupersolutionOn_iff_neg]
  have hflip : Continuous (fun q : E × E ↦ (q.1, -q.2)) :=
    continuous_fst.prodMk continuous_snd.neg
  have hmaps : MapsTo (fun q : E × E ↦ (q.1, -q.2)) (Ω ×ˢ Set.univ) (Ω ×ˢ Set.univ) :=
    fun q hq ↦ ⟨hq.1, trivial⟩
  have hH_neg_cont : ContinuousOn (fun q : E × E ↦ -H q.1 (-q.2)) (Ω ×ˢ Set.univ) :=
    (hH_cont.comp hflip.continuousOn hmaps).neg
  have hconv_H_neg : TendstoLocallyUniformlyOn (fun k (q : E × E) ↦ -Hs k q.1 (-q.2))
      (fun q : E × E ↦ -H q.1 (-q.2)) atTop (Ω ×ˢ Set.univ) :=
    uniformContinuous_neg.comp_tendstoLocallyUniformlyOn
      (hconv_H.comp (fun q : E × E ↦ (q.1, -q.2)) hmaps hflip.continuousOn)
  have hus_neg_cont : ∀ k, ContinuousOn (Function.uncurry fun t x ↦ -us k t x) (I ×ˢ Ω) :=
    fun k ↦ (hus_cont k).neg
  have hconv_u_neg : TendstoLocallyUniformlyOn (fun k ↦ Function.uncurry fun t x ↦ -us k t x)
      (Function.uncurry fun t x ↦ -u t x) atTop (I ×ˢ Ω) :=
    uniformContinuous_neg.comp_tendstoLocallyUniformlyOn hconv_u
  exact isEvolutiveHJSubsolutionOn_of_tendstoLocallyUniformlyOn hIΩ
    hus_neg_cont hconv_u_neg hH_neg_cont hconv_H_neg
    fun k ↦ isEvolutiveHJSupersolutionOn_iff_neg.mp (hsup k)

/-- **Crandall–Lions stability theorem for evolutionary Hamilton–Jacobi viscosity solutions**: if
continuous functions `us k` converge locally uniformly on open `I ×ˢ Ω` to `u`, Hamiltonians
`Hs k` converge locally uniformly on `Ω ×ˢ univ` to a continuous Hamiltonian `H`, and each
`us k` is an evolutionary Hamilton–Jacobi viscosity solution for `Hs k` on `I ×ˢ Ω`, then `u` is
an evolutionary Hamilton–Jacobi viscosity solution for `H` on `I ×ˢ Ω`. -/
theorem isEvolutiveHJSolutionOn_of_tendstoLocallyUniformlyOn
    {Hs : ℕ → E → E → ℝ} {H : E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {us : ℕ → ℝ → E → ℝ} {u : ℝ → E → ℝ} (hIΩ : IsOpen (I ×ˢ Ω))
    (hus_cont : ∀ k, ContinuousOn (Function.uncurry (us k)) (I ×ˢ Ω))
    (hconv_u : TendstoLocallyUniformlyOn (fun k ↦ Function.uncurry (us k))
      (Function.uncurry u) atTop (I ×ˢ Ω))
    (hH_cont : ContinuousOn (fun q : E × E ↦ H q.1 q.2) (Ω ×ˢ Set.univ))
    (hconv_H : TendstoLocallyUniformlyOn (fun k (q : E × E) ↦ Hs k q.1 q.2)
      (fun q : E × E ↦ H q.1 q.2) atTop (Ω ×ˢ Set.univ))
    (hsol : ∀ k, IsEvolutiveHJSolutionOn (Hs k) I Ω (us k)) :
    IsEvolutiveHJSolutionOn H I Ω u :=
  ⟨isEvolutiveHJSubsolutionOn_of_tendstoLocallyUniformlyOn hIΩ hus_cont hconv_u hH_cont hconv_H
      fun k ↦ (hsol k).1,
    isEvolutiveHJSupersolutionOn_of_tendstoLocallyUniformlyOn hIΩ hus_cont hconv_u hH_cont hconv_H
      fun k ↦ (hsol k).2⟩

end HJStability

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Smooth affine/traveling-wave solution
$u(t, x) = \langle p_0, x \rangle - \frac{1}{2}\|p_0\|^2 t$ is a viscosity solution of
$\partial_t u + \frac{1}{2}\|\nabla_x u\|^2 = 0$ on `univ ×ˢ univ`. -/
theorem isEvolutiveHJSolutionOn_affine {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (p₀ : E) :
    IsEvolutiveHJSolutionOn (fun _ p ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) Set.univ Set.univ
      (fun t x ↦ ⟪p₀, x⟫_ℝ - (1 / 2 : ℝ) * ‖p₀‖ ^ 2 * t) := by
  let u : ℝ → E → ℝ := fun t x ↦ ⟪p₀, x⟫_ℝ - (1 / 2 : ℝ) * ‖p₀‖ ^ 2 * t
  have hu_cd : ContDiffOn ℝ 1 (Function.uncurry u) (Set.univ ×ˢ Set.univ) := by
    have hcont : ContDiff ℝ 1 (fun q : ℝ × E ↦ ⟪p₀, q.2⟫_ℝ - (1 / 2 : ℝ) * ‖p₀‖ ^ 2 * q.1) :=
      ((innerSL ℝ p₀).contDiff.comp contDiff_snd).sub
        (contDiff_const.mul contDiff_fst)
    exact (hcont.contDiffOn : ContDiffOn ℝ 1 (Function.uncurry u) _)
  rw [isEvolutiveHJSolutionOn_iff_classical (isOpen_univ.prod isOpen_univ) hu_cd]
  intro t₀ _ x₀ _
  have hd : deriv (fun t ↦ u t x₀) t₀ = -((1 / 2 : ℝ) * ‖p₀‖ ^ 2) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ ⟪p₀, x₀⟫_ℝ - (1 / 2 : ℝ) * ‖p₀‖ ^ 2 * t)
        (0 - (1 / 2 : ℝ) * ‖p₀‖ ^ 2 * 1) t₀ :=
      (hasDerivAt_const t₀ ⟪p₀, x₀⟫_ℝ).sub ((hasDerivAt_id t₀).const_mul ((1 / 2 : ℝ) * ‖p₀‖ ^ 2))
    rw [show (fun t ↦ u t x₀) = fun t ↦ ⟪p₀, x₀⟫_ℝ - (1 / 2 : ℝ) * ‖p₀‖ ^ 2 * t from rfl,
      h1.deriv]
    ring
  have hg : gradient (u t₀) x₀ = p₀ := by
    have h1 : HasFDerivAt (fun x : E ↦ ⟪p₀, x⟫_ℝ - (1 / 2 : ℝ) * ‖p₀‖ ^ 2 * t₀)
        (InnerProductSpace.toDual ℝ E p₀) x₀ := by
      have hsub := ((innerSL ℝ p₀).hasFDerivAt (x := x₀)).sub_const ((1 / 2 : ℝ) * ‖p₀‖ ^ 2 * t₀)
      refine hsub.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [InnerProductSpace.toDual_apply_apply]
    exact (hasGradientAt_iff_hasFDerivAt.mpr h1).gradient
  rw [hd, hg]
  ring

/-- Domain-authentic positive witness on `EuclideanSpace ℝ (Fin 1)`: a nontrivial traveling-wave
solution of $\partial_t u + \frac{1}{2}\|\nabla_x u\|^2 = 0$ on `univ ×ˢ univ`. -/
theorem exists_isEvolutiveHJSolutionOn_fin1 :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ,
      IsEvolutiveHJSolutionOn (fun _ p ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) Set.univ Set.univ u ∧ u ≠ 0 := by
  let p₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.equiv (Fin 1) ℝ |>.symm (fun _ ↦ 1)
  refine ⟨fun t x ↦ ⟪p₀, x⟫_ℝ - (1 / 2 : ℝ) * ‖p₀‖ ^ 2 * t,
    isEvolutiveHJSolutionOn_affine p₀, fun h ↦ ?_⟩
  have h1 := congrFun (congrFun h 0) p₀
  have hp₀_ne : p₀ ≠ 0 := fun hp ↦ by
    have := congrFun (congrArg (EuclideanSpace.equiv (Fin 1) ℝ) hp) 0
    simp [p₀] at this
  have hpos : 0 < ‖p₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp₀_ne)
  simp only [Pi.zero_apply] at h1
  rw [real_inner_self_eq_norm_sq] at h1
  linarith

/-- Domain-authentic negative witness on `EuclideanSpace ℝ (Fin 1)`: the zero function is not a
viscosity solution of $\partial_t u + (1 + \|\nabla_x u\|^2) = 0$ on `univ ×ˢ univ`. -/
theorem not_isEvolutiveHJSolutionOn_zero_fin1 :
    ¬ IsEvolutiveHJSolutionOn (fun _ p ↦ 1 + ‖p‖ ^ 2)
      Set.univ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) (fun _ _ ↦ 0) := by
  intro h
  have hcl := (isEvolutiveHJSolutionOn_iff_classical (isOpen_univ.prod isOpen_univ)
    (contDiffOn_const : ContDiffOn ℝ 1 (Function.uncurry (fun _ _ ↦ (0 : ℝ))) _)).mp h
    0 trivial 0 trivial
  simp at hcl

end Witnesses

end TauCeti.PDE
