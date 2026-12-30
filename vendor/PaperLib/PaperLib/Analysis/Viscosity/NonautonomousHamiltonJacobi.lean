/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Viscosity.HamiltonJacobi

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Non-Autonomous Forward and Backward Evolutionary Hamilton–Jacobi Viscosity Solutions

Non-autonomous forward evolutionary and backward-in-time first-order viscosity solution
predicates on space-time domains $I \times \Omega \subseteq \mathbb{R} \times E$:

1. Non-autonomous forward evolutionary viscosity subsolutions, supersolutions, and solutions of
   $\partial_t u + F(t, x, u, \nabla_x u) = 0$ (`IsNonautEvolutiveHJSubsolutionOn`,
   `IsNonautEvolutiveHJSupersolutionOn`, `IsNonautEvolutiveHJSolutionOn`), together with
   autonomous bridges to `IsEvolutiveHJSubsolutionOn`, `IsEvolutiveHJSupersolutionOn`, and
   `IsEvolutiveHJSolutionOn`.
2. Non-autonomous backward-in-time viscosity subsolutions, supersolutions, and solutions of
   $\partial_t u + F(t, x, u, \nabla_x u) = 0$ (`IsBackwardHJSubsolutionOn`,
   `IsBackwardHJSupersolutionOn`, `IsBackwardHJSolutionOn`), obeying the terminal-value
   sign convention, with time-reversal equivalences, negation duality, subdomain monotonicity,
   congruence, strict-touching equivalences, and classical $C^1$ equivalences.

## Main declarations

* `TauCeti.PDE.IsNonautEvolutiveHJSubsolutionOn`, `TauCeti.PDE.IsNonautEvolutiveHJSupersolutionOn`,
  `TauCeti.PDE.IsNonautEvolutiveHJSolutionOn`,
  `TauCeti.PDE.isNonautEvolutiveHJSubsolutionOn_iff_autonomous`,
  `TauCeti.PDE.isNonautEvolutiveHJSolutionOn_iff_classical`.
* `TauCeti.PDE.IsBackwardHJSubsolutionOn`, `TauCeti.PDE.IsBackwardHJSupersolutionOn`,
  `TauCeti.PDE.IsBackwardHJSolutionOn`, `TauCeti.PDE.isBackwardHJSubsolutionOn_iff_timeRev`,
  `TauCeti.PDE.isBackwardHJSupersolutionOn_iff_timeRev`,
  `TauCeti.PDE.isBackwardHJSolutionOn_iff_timeRev`,
  `TauCeti.PDE.isBackwardHJSubsolutionOn_iff_strict`,
  `TauCeti.PDE.isBackwardHJSupersolutionOn_iff_strict`,
  `TauCeti.PDE.isBackwardHJSolutionOn_iff_classical`.
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient

namespace TauCeti.PDE

/-! ### Section 1: Non-Autonomous Forward and Backward Viscosity Definitions -/

section HelpersTopo

private lemma touchesEvoFromAboveOn_timeRev {E : Type*} [TopologicalSpace E] {T : ℝ}
    {I : Set ℝ} {Ω : Set E} {u φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E} :
    TouchesEvoFromAboveOn I Ω u φ t₀ x₀ ↔
      TouchesEvoFromAboveOn ((fun t ↦ T - t) '' I) Ω
        (fun s x ↦ u (T - s) x) (fun s x ↦ φ (T - s) x) (T - t₀) x₀ := by
  let g : ℝ × E → ℝ × E := fun q ↦ (T - q.1, q.2)
  have hg_cont : Continuous g := (continuous_const.sub continuous_fst).prodMk continuous_snd
  have hg_inv : ∀ q : ℝ × E, g (g q) = q := fun q ↦ Prod.ext (sub_sub_cancel T q.1) rfl
  have hmem : t₀ ∈ I ↔ T - t₀ ∈ (fun t ↦ T - t) '' I :=
    ⟨fun ht ↦ ⟨t₀, ht, rfl⟩, fun ⟨t, ht, hteq⟩ ↦ by
      have : t = t₀ := by linarith
      exact this ▸ ht⟩
  have hmaps₁ : MapsTo g (I ×ˢ Ω) (((fun t ↦ T - t) '' I) ×ˢ Ω) :=
    fun q hq ↦ ⟨⟨q.1, hq.1, rfl⟩, hq.2⟩
  have hmaps₂ : MapsTo g (((fun t ↦ T - t) '' I) ×ˢ Ω) (I ×ˢ Ω) := by
    rintro ⟨s, x⟩ ⟨⟨t, ht, hst⟩, hx⟩
    have hts : T - s = t := by linarith
    exact ⟨show T - s ∈ I from hts.symm ▸ ht, hx⟩
  rw [touchesEvoFromAboveOn_iff, touchesEvoFromAboveOn_iff]
  simp only [sub_sub_cancel]
  constructor
  · rintro ⟨ht₀, hx₀, heq, hle⟩
    refine ⟨hmem.mp ht₀, hx₀, heq, ?_⟩
    have htend : Tendsto g (𝓝[((fun t ↦ T - t) '' I) ×ˢ Ω] (T - t₀, x₀))
        (𝓝[I ×ˢ Ω] (t₀, x₀)) := by
      have h0 : g (T - t₀, x₀) = (t₀, x₀) := Prod.ext (sub_sub_cancel T t₀) rfl
      have htw := hg_cont.continuousWithinAt (s := ((fun t ↦ T - t) '' I) ×ˢ Ω)
        (x := (T - t₀, x₀)) |>.tendsto_nhdsWithin hmaps₂
      rwa [h0] at htw
    filter_upwards [htend hle] with q hq
    simpa [g] using hq
  · rintro ⟨ht₀, hx₀, heq, hle⟩
    refine ⟨hmem.mpr ht₀, hx₀, heq, ?_⟩
    have htend : Tendsto g (𝓝[I ×ˢ Ω] (t₀, x₀))
        (𝓝[((fun t ↦ T - t) '' I) ×ˢ Ω] (T - t₀, x₀)) :=
      hg_cont.continuousWithinAt.tendsto_nhdsWithin hmaps₁
    filter_upwards [htend hle] with q hq
    simpa [g] using hq

private lemma touchesEvoFromBelowOn_timeRev {E : Type*} [TopologicalSpace E] {T : ℝ}
    {I : Set ℝ} {Ω : Set E} {u φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E} :
    TouchesEvoFromBelowOn I Ω u φ t₀ x₀ ↔
      TouchesEvoFromBelowOn ((fun t ↦ T - t) '' I) Ω
        (fun s x ↦ u (T - s) x) (fun s x ↦ φ (T - s) x) (T - t₀) x₀ := by
  rw [touchesEvoFromBelowOn_iff_neg, touchesEvoFromBelowOn_iff_neg]
  exact touchesEvoFromAboveOn_timeRev

end HelpersTopo

section HelpersNormed

private lemma contDiffAt_timeRev {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) {φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E} :
    ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) ↔
      ContDiffAt ℝ 1 (Function.uncurry fun s x ↦ φ (T - s) x) (T - t₀, x₀) := by
  let g : ℝ × E → ℝ × E := fun q ↦ (T - q.1, q.2)
  have hg : ContDiff ℝ 1 g := (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  constructor
  · intro h
    have hc : Function.uncurry (fun s x ↦ φ (T - s) x) = Function.uncurry φ ∘ g := rfl
    rw [hc]
    exact (by simpa [g] using h : ContDiffAt ℝ 1 (Function.uncurry φ) (g (T - t₀, x₀))).comp
      (T - t₀, x₀) hg.contDiffAt
  · intro h
    have hc : Function.uncurry φ = (Function.uncurry fun s x ↦ φ (T - s) x) ∘ g := by
      ext ⟨t, x⟩; simp [g]
    rw [hc]
    exact (by simpa [g] using h :
      ContDiffAt ℝ 1 (Function.uncurry fun s x ↦ φ (T - s) x) (g (t₀, x₀))).comp
      (t₀, x₀) hg.contDiffAt

private lemma deriv_timeRev (T : ℝ) {φ : ℝ → ℝ} {t₀ : ℝ} (hφ : DifferentiableAt ℝ φ t₀) :
    deriv (fun s ↦ φ (T - s)) (T - t₀) = -deriv φ t₀ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ T - s) (-1) (T - t₀) :=
    (hasDerivAt_id (T - t₀)).const_sub T
  have h2 : HasDerivAt φ (deriv φ t₀) (T - (T - t₀)) := by
    simpa only [sub_sub_cancel] using hφ.hasDerivAt
  exact ((h2.comp (T - t₀) h1).deriv).trans (by ring)

private lemma contDiffAt_uncurry_neg_hj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀)) :
    ContDiffAt ℝ 1 (Function.uncurry fun t x ↦ -φ t x) (t₀, x₀) := by
  change ContDiffAt ℝ 1 (fun q ↦ -Function.uncurry φ q) (t₀, x₀)
  exact hφ.neg

private lemma deriv_add_quad_zero {E : Type*} [NormedAddCommGroup E] (φ : ℝ → E → ℝ) (t₀ : ℝ)
    (x₀ : E) (hφt : DifferentiableAt ℝ (fun t ↦ φ t x₀) t₀) :
    deriv (fun t ↦ φ t x₀ + ((t - t₀) ^ 2 + ‖x₀ - x₀‖ ^ 2)) t₀ = deriv (fun t ↦ φ t x₀) t₀ := by
  have hq : HasDerivAt (fun t : ℝ ↦ (t - t₀) ^ 2 + ‖x₀ - x₀‖ ^ 2) 0 t₀ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - t₀) 1 t₀ := (hasDerivAt_id t₀).sub_const t₀
    simpa using (h1.pow 2).add_const (‖x₀ - x₀‖ ^ 2)
  exact (hφt.hasDerivAt.add hq).deriv.trans (add_zero _)

end HelpersNormed

section NonautHJ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `u : ℝ → E → ℝ` is a non-autonomous forward evolutionary viscosity **subsolution** of
$\partial_t u + F(t, x, u, \nabla_x u) = 0$ on `I ×ˢ Ω`. -/
def IsNonautEvolutiveHJSubsolutionOn (F : ℝ → E → ℝ → E → ℝ) (I : Set ℝ) (Ω : Set E)
    (u : ℝ → E → ℝ) : Prop :=
  ∀ t₀ x₀ (φ : ℝ → E → ℝ),
    ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
    TouchesEvoFromAboveOn I Ω u φ t₀ x₀ →
    deriv (fun t ↦ φ t x₀) t₀ + F t₀ x₀ (u t₀ x₀) (gradient (φ t₀) x₀) ≤ 0

/-- `u : ℝ → E → ℝ` is a non-autonomous forward evolutionary viscosity **supersolution** of
$\partial_t u + F(t, x, u, \nabla_x u) = 0$ on `I ×ˢ Ω`. -/
def IsNonautEvolutiveHJSupersolutionOn (F : ℝ → E → ℝ → E → ℝ) (I : Set ℝ) (Ω : Set E)
    (u : ℝ → E → ℝ) : Prop :=
  ∀ t₀ x₀ (φ : ℝ → E → ℝ),
    ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
    TouchesEvoFromBelowOn I Ω u φ t₀ x₀ →
    0 ≤ deriv (fun t ↦ φ t x₀) t₀ + F t₀ x₀ (u t₀ x₀) (gradient (φ t₀) x₀)

/-- `u : ℝ → E → ℝ` is a non-autonomous forward evolutionary viscosity **solution** of
$\partial_t u + F(t, x, u, \nabla_x u) = 0$ on `I ×ˢ Ω`. -/
def IsNonautEvolutiveHJSolutionOn (F : ℝ → E → ℝ → E → ℝ) (I : Set ℝ) (Ω : Set E)
    (u : ℝ → E → ℝ) : Prop :=
  IsNonautEvolutiveHJSubsolutionOn F I Ω u ∧ IsNonautEvolutiveHJSupersolutionOn F I Ω u

/-- `u : ℝ → E → ℝ` is a backward-in-time viscosity **subsolution** of
$\partial_t u + F(t, x, u, \nabla_x u) = 0$ on `I ×ˢ Ω` (equivalently, $-\partial_t u - F \le 0$
when a $C^1$ test function touches `u` from above). -/
def IsBackwardHJSubsolutionOn (F : ℝ → E → ℝ → E → ℝ) (I : Set ℝ) (Ω : Set E)
    (u : ℝ → E → ℝ) : Prop :=
  ∀ t₀ x₀ (φ : ℝ → E → ℝ),
    ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
    TouchesEvoFromAboveOn I Ω u φ t₀ x₀ →
    0 ≤ deriv (fun t ↦ φ t x₀) t₀ + F t₀ x₀ (u t₀ x₀) (gradient (φ t₀) x₀)

/-- `u : ℝ → E → ℝ` is a backward-in-time viscosity **supersolution** of
$\partial_t u + F(t, x, u, \nabla_x u) = 0$ on `I ×ˢ Ω` (equivalently, $-\partial_t u - F \ge 0$
when a $C^1$ test function touches `u` from below). -/
def IsBackwardHJSupersolutionOn (F : ℝ → E → ℝ → E → ℝ) (I : Set ℝ) (Ω : Set E)
    (u : ℝ → E → ℝ) : Prop :=
  ∀ t₀ x₀ (φ : ℝ → E → ℝ),
    ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
    TouchesEvoFromBelowOn I Ω u φ t₀ x₀ →
    deriv (fun t ↦ φ t x₀) t₀ + F t₀ x₀ (u t₀ x₀) (gradient (φ t₀) x₀) ≤ 0

/-- `u : ℝ → E → ℝ` is a backward-in-time viscosity **solution** of
$\partial_t u + F(t, x, u, \nabla_x u) = 0$ on `I ×ˢ Ω`. -/
def IsBackwardHJSolutionOn (F : ℝ → E → ℝ → E → ℝ) (I : Set ℝ) (Ω : Set E)
    (u : ℝ → E → ℝ) : Prop :=
  IsBackwardHJSubsolutionOn F I Ω u ∧ IsBackwardHJSupersolutionOn F I Ω u

/-- Definitional unfolding of `IsNonautEvolutiveHJSubsolutionOn`. -/
theorem isNonautEvolutiveHJSubsolutionOn_def (F : ℝ → E → ℝ → E → ℝ) (I : Set ℝ) (Ω : Set E)
    (u : ℝ → E → ℝ) :
    IsNonautEvolutiveHJSubsolutionOn F I Ω u =
      (∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TouchesEvoFromAboveOn I Ω u φ t₀ x₀ →
        deriv (fun t ↦ φ t x₀) t₀ + F t₀ x₀ (u t₀ x₀) (gradient (φ t₀) x₀) ≤ 0) := by
  rw [IsNonautEvolutiveHJSubsolutionOn]

/-- Definitional unfolding of `IsNonautEvolutiveHJSupersolutionOn`. -/
theorem isNonautEvolutiveHJSupersolutionOn_def (F : ℝ → E → ℝ → E → ℝ) (I : Set ℝ) (Ω : Set E)
    (u : ℝ → E → ℝ) :
    IsNonautEvolutiveHJSupersolutionOn F I Ω u =
      (∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TouchesEvoFromBelowOn I Ω u φ t₀ x₀ →
        0 ≤ deriv (fun t ↦ φ t x₀) t₀ + F t₀ x₀ (u t₀ x₀) (gradient (φ t₀) x₀)) := by
  rw [IsNonautEvolutiveHJSupersolutionOn]

/-- Definitional unfolding of `IsNonautEvolutiveHJSolutionOn`. -/
theorem isNonautEvolutiveHJSolutionOn_def (F : ℝ → E → ℝ → E → ℝ) (I : Set ℝ) (Ω : Set E)
    (u : ℝ → E → ℝ) :
    IsNonautEvolutiveHJSolutionOn F I Ω u =
      (IsNonautEvolutiveHJSubsolutionOn F I Ω u ∧ IsNonautEvolutiveHJSupersolutionOn F I Ω u) := by
  rw [IsNonautEvolutiveHJSolutionOn]

/-- Definitional unfolding of `IsBackwardHJSubsolutionOn`. -/
theorem isBackwardHJSubsolutionOn_def (F : ℝ → E → ℝ → E → ℝ) (I : Set ℝ) (Ω : Set E)
    (u : ℝ → E → ℝ) :
    IsBackwardHJSubsolutionOn F I Ω u =
      (∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TouchesEvoFromAboveOn I Ω u φ t₀ x₀ →
        0 ≤ deriv (fun t ↦ φ t x₀) t₀ + F t₀ x₀ (u t₀ x₀) (gradient (φ t₀) x₀)) := by
  rw [IsBackwardHJSubsolutionOn]

/-- Definitional unfolding of `IsBackwardHJSupersolutionOn`. -/
theorem isBackwardHJSupersolutionOn_def (F : ℝ → E → ℝ → E → ℝ) (I : Set ℝ) (Ω : Set E)
    (u : ℝ → E → ℝ) :
    IsBackwardHJSupersolutionOn F I Ω u =
      (∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TouchesEvoFromBelowOn I Ω u φ t₀ x₀ →
        deriv (fun t ↦ φ t x₀) t₀ + F t₀ x₀ (u t₀ x₀) (gradient (φ t₀) x₀) ≤ 0) := by
  rw [IsBackwardHJSupersolutionOn]

/-- Definitional unfolding of `IsBackwardHJSolutionOn`. -/
theorem isBackwardHJSolutionOn_def (F : ℝ → E → ℝ → E → ℝ) (I : Set ℝ) (Ω : Set E)
    (u : ℝ → E → ℝ) :
    IsBackwardHJSolutionOn F I Ω u =
      (IsBackwardHJSubsolutionOn F I Ω u ∧ IsBackwardHJSupersolutionOn F I Ω u) := by
  rw [IsBackwardHJSolutionOn]

@[simp, grind =]
theorem isNonautEvolutiveHJSubsolutionOn_iff {F : ℝ → E → ℝ → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} :
    IsNonautEvolutiveHJSubsolutionOn F I Ω u ↔
      ∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TouchesEvoFromAboveOn I Ω u φ t₀ x₀ →
        deriv (fun t ↦ φ t x₀) t₀ + F t₀ x₀ (u t₀ x₀) (gradient (φ t₀) x₀) ≤ 0 := by
  rw [isNonautEvolutiveHJSubsolutionOn_def]

@[simp, grind =]
theorem isNonautEvolutiveHJSupersolutionOn_iff {F : ℝ → E → ℝ → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} :
    IsNonautEvolutiveHJSupersolutionOn F I Ω u ↔
      ∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TouchesEvoFromBelowOn I Ω u φ t₀ x₀ →
        0 ≤ deriv (fun t ↦ φ t x₀) t₀ + F t₀ x₀ (u t₀ x₀) (gradient (φ t₀) x₀) := by
  rw [isNonautEvolutiveHJSupersolutionOn_def]

@[simp, grind =]
theorem isNonautEvolutiveHJSolutionOn_iff {F : ℝ → E → ℝ → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} :
    IsNonautEvolutiveHJSolutionOn F I Ω u ↔
      IsNonautEvolutiveHJSubsolutionOn F I Ω u ∧ IsNonautEvolutiveHJSupersolutionOn F I Ω u := by
  rw [isNonautEvolutiveHJSolutionOn_def]

@[simp, grind =]
theorem isBackwardHJSubsolutionOn_iff {F : ℝ → E → ℝ → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} :
    IsBackwardHJSubsolutionOn F I Ω u ↔
      ∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TouchesEvoFromAboveOn I Ω u φ t₀ x₀ →
        0 ≤ deriv (fun t ↦ φ t x₀) t₀ + F t₀ x₀ (u t₀ x₀) (gradient (φ t₀) x₀) := by
  rw [isBackwardHJSubsolutionOn_def]

@[simp, grind =]
theorem isBackwardHJSupersolutionOn_iff {F : ℝ → E → ℝ → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} :
    IsBackwardHJSupersolutionOn F I Ω u ↔
      ∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TouchesEvoFromBelowOn I Ω u φ t₀ x₀ →
        deriv (fun t ↦ φ t x₀) t₀ + F t₀ x₀ (u t₀ x₀) (gradient (φ t₀) x₀) ≤ 0 := by
  rw [isBackwardHJSupersolutionOn_def]

@[simp, grind =]
theorem isBackwardHJSolutionOn_iff {F : ℝ → E → ℝ → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} :
    IsBackwardHJSolutionOn F I Ω u ↔
      IsBackwardHJSubsolutionOn F I Ω u ∧ IsBackwardHJSupersolutionOn F I Ω u := by
  rw [isBackwardHJSolutionOn_def]

/-- An autonomous Hamiltonian `H : E → E → ℝ` embeds into `IsNonautEvolutiveHJSubsolutionOn`. -/
theorem isNonautEvolutiveHJSubsolutionOn_iff_autonomous {H : E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} :
    IsNonautEvolutiveHJSubsolutionOn (fun _ x _ p ↦ H x p) I Ω u ↔
      IsEvolutiveHJSubsolutionOn H I Ω u := by
  rw [isNonautEvolutiveHJSubsolutionOn_iff, isEvolutiveHJSubsolutionOn_iff]

/-- An autonomous Hamiltonian `H : E → E → ℝ` embeds into `IsNonautEvolutiveHJSupersolutionOn`. -/
theorem isNonautEvolutiveHJSupersolutionOn_iff_autonomous {H : E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} :
    IsNonautEvolutiveHJSupersolutionOn (fun _ x _ p ↦ H x p) I Ω u ↔
      IsEvolutiveHJSupersolutionOn H I Ω u := by
  rw [isNonautEvolutiveHJSupersolutionOn_iff, isEvolutiveHJSupersolutionOn_iff]

/-- An autonomous Hamiltonian `H : E → E → ℝ` embeds into `IsNonautEvolutiveHJSolutionOn`. -/
theorem isNonautEvolutiveHJSolutionOn_iff_autonomous {H : E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} :
    IsNonautEvolutiveHJSolutionOn (fun _ x _ p ↦ H x p) I Ω u ↔
      IsEvolutiveHJSolutionOn H I Ω u := by
  rw [isNonautEvolutiveHJSolutionOn_iff, isEvolutiveHJSolutionOn_iff,
    isNonautEvolutiveHJSubsolutionOn_iff_autonomous,
    isNonautEvolutiveHJSupersolutionOn_iff_autonomous]

/-- Time reversal equivalence: `u` is a backward viscosity subsolution for `F` on `I ×ˢ Ω` if
and only if `(s, x) ↦ u (T - s) x` is a forward evolutionary viscosity subsolution for
`-F (T - s) x r p` on `((T - ·) '' I) ×ˢ Ω`. -/
theorem isBackwardHJSubsolutionOn_iff_timeRev (T : ℝ) {F : ℝ → E → ℝ → E → ℝ} {I : Set ℝ}
    {Ω : Set E} {u : ℝ → E → ℝ} :
    IsBackwardHJSubsolutionOn F I Ω u ↔
      IsNonautEvolutiveHJSubsolutionOn (fun s x r p ↦ -F (T - s) x r p)
        ((fun t ↦ T - t) '' I) Ω (fun s x ↦ u (T - s) x) := by
  rw [isBackwardHJSubsolutionOn_iff, isNonautEvolutiveHJSubsolutionOn_iff]
  constructor
  · intro h s₀ x₀ ψ hψ ht
    let φ : ℝ → E → ℝ := fun t x ↦ ψ (T - t) x
    have hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (T - s₀, x₀) :=
      (contDiffAt_timeRev T).mp (by simpa [sub_sub_cancel] using hψ)
    have ht' : TouchesEvoFromAboveOn I Ω u φ (T - s₀) x₀ := by
      rw [touchesEvoFromAboveOn_timeRev (T := T)]
      simpa [φ, sub_sub_cancel] using ht
    have hsub := h (T - s₀) x₀ φ hφ ht'
    have hψt : DifferentiableAt ℝ (fun s ↦ ψ s x₀) s₀ := by
      simpa [Function.comp_def] using
        (hψ.differentiableAt one_ne_zero).comp s₀
          ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const x₀))
    have hderiv : deriv (fun t ↦ φ t x₀) (T - s₀) = -deriv (fun s ↦ ψ s x₀) s₀ := by
      simpa [φ] using deriv_timeRev T hψt
    have hgrad : gradient (φ (T - s₀)) x₀ = gradient (ψ s₀) x₀ := by simp [φ]
    rw [hderiv, hgrad] at hsub
    linarith
  · intro h t₀ x₀ φ hφ ht
    have hsub := h (T - t₀) x₀ (fun s x ↦ φ (T - s) x)
      ((contDiffAt_timeRev T).mp hφ) (touchesEvoFromAboveOn_timeRev.mp ht)
    have hφt : DifferentiableAt ℝ (fun t ↦ φ t x₀) t₀ := by
      simpa [Function.comp_def] using
        (hφ.differentiableAt one_ne_zero).comp t₀
          ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const x₀))
    rw [deriv_timeRev T hφt] at hsub
    simp only [sub_sub_cancel] at hsub
    linarith

/-- Time reversal equivalence for backward viscosity supersolutions. -/
theorem isBackwardHJSupersolutionOn_iff_timeRev (T : ℝ) {F : ℝ → E → ℝ → E → ℝ} {I : Set ℝ}
    {Ω : Set E} {u : ℝ → E → ℝ} :
    IsBackwardHJSupersolutionOn F I Ω u ↔
      IsNonautEvolutiveHJSupersolutionOn (fun s x r p ↦ -F (T - s) x r p)
        ((fun t ↦ T - t) '' I) Ω (fun s x ↦ u (T - s) x) := by
  rw [isBackwardHJSupersolutionOn_iff, isNonautEvolutiveHJSupersolutionOn_iff]
  constructor
  · intro h s₀ x₀ ψ hψ ht
    let φ : ℝ → E → ℝ := fun t x ↦ ψ (T - t) x
    have hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (T - s₀, x₀) :=
      (contDiffAt_timeRev T).mp (by simpa [sub_sub_cancel] using hψ)
    have ht' : TouchesEvoFromBelowOn I Ω u φ (T - s₀) x₀ := by
      rw [touchesEvoFromBelowOn_timeRev (T := T)]
      simpa [φ, sub_sub_cancel] using ht
    have hsup := h (T - s₀) x₀ φ hφ ht'
    have hψt : DifferentiableAt ℝ (fun s ↦ ψ s x₀) s₀ := by
      simpa [Function.comp_def] using
        (hψ.differentiableAt one_ne_zero).comp s₀
          ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const x₀))
    have hderiv : deriv (fun t ↦ φ t x₀) (T - s₀) = -deriv (fun s ↦ ψ s x₀) s₀ := by
      simpa [φ] using deriv_timeRev T hψt
    have hgrad : gradient (φ (T - s₀)) x₀ = gradient (ψ s₀) x₀ := by simp [φ]
    rw [hderiv, hgrad] at hsup
    linarith
  · intro h t₀ x₀ φ hφ ht
    have hsup := h (T - t₀) x₀ (fun s x ↦ φ (T - s) x)
      ((contDiffAt_timeRev T).mp hφ) (touchesEvoFromBelowOn_timeRev.mp ht)
    have hφt : DifferentiableAt ℝ (fun t ↦ φ t x₀) t₀ := by
      simpa [Function.comp_def] using
        (hφ.differentiableAt one_ne_zero).comp t₀
          ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const x₀))
    rw [deriv_timeRev T hφt] at hsup
    simp only [sub_sub_cancel] at hsup
    linarith

/-- Time reversal equivalence for backward viscosity solutions. -/
theorem isBackwardHJSolutionOn_iff_timeRev (T : ℝ) {F : ℝ → E → ℝ → E → ℝ} {I : Set ℝ}
    {Ω : Set E} {u : ℝ → E → ℝ} :
    IsBackwardHJSolutionOn F I Ω u ↔
      IsNonautEvolutiveHJSolutionOn (fun s x r p ↦ -F (T - s) x r p)
        ((fun t ↦ T - t) '' I) Ω (fun s x ↦ u (T - s) x) := by
  rw [isBackwardHJSolutionOn_iff, isNonautEvolutiveHJSolutionOn_iff,
    isBackwardHJSubsolutionOn_iff_timeRev T, isBackwardHJSupersolutionOn_iff_timeRev T]

/-- Negation duality for backward viscosity supersolutions. -/
theorem isBackwardHJSupersolutionOn_iff_neg {F : ℝ → E → ℝ → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} :
    IsBackwardHJSupersolutionOn F I Ω u ↔
      IsBackwardHJSubsolutionOn (fun t x r p ↦ -F t x (-r) (-p)) I Ω (fun t x ↦ -u t x) := by
  rw [isBackwardHJSupersolutionOn_iff, isBackwardHJSubsolutionOn_iff]
  constructor
  · intro h t₀ x₀ φ hφ ht
    have ht' : TouchesEvoFromBelowOn I Ω u (fun t x ↦ -φ t x) t₀ x₀ := by
      rw [touchesEvoFromBelowOn_iff_neg]; simpa only [neg_neg] using ht
    have hneg := h t₀ x₀ (fun t x ↦ -φ t x) (contDiffAt_uncurry_neg_hj hφ) ht'
    have hd : deriv (fun t ↦ -φ t x₀) t₀ = -deriv (fun t ↦ φ t x₀) t₀ := deriv.neg
    have hg : gradient (fun x ↦ -φ t₀ x) x₀ = -gradient (φ t₀) x₀ := TauCeti.gradient_neg
    rw [hd, hg] at hneg
    simp only [neg_neg]
    linarith
  · intro h t₀ x₀ φ hφ ht
    have hneg := h t₀ x₀ (fun t x ↦ -φ t x) (contDiffAt_uncurry_neg_hj hφ)
      (touchesEvoFromBelowOn_iff_neg.mp ht)
    have hd : deriv (fun t ↦ -φ t x₀) t₀ = -deriv (fun t ↦ φ t x₀) t₀ := deriv.neg
    have hg : gradient (fun x ↦ -φ t₀ x) x₀ = -gradient (φ t₀) x₀ := TauCeti.gradient_neg
    rw [hd, hg, neg_neg, neg_neg] at hneg
    linarith

/-- Negation duality for backward viscosity subsolutions. -/
theorem isBackwardHJSubsolutionOn_iff_neg {F : ℝ → E → ℝ → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} :
    IsBackwardHJSubsolutionOn F I Ω u ↔
      IsBackwardHJSupersolutionOn (fun t x r p ↦ -F t x (-r) (-p)) I Ω (fun t x ↦ -u t x) := by
  rw [isBackwardHJSupersolutionOn_iff_neg]
  simp only [neg_neg]

/-- Open-subdomain monotonicity for `IsBackwardHJSubsolutionOn`. -/
theorem IsBackwardHJSubsolutionOn.mono {F : ℝ → E → ℝ → E → ℝ} {I I' : Set ℝ} {Ω Ω' : Set E}
    {u : ℝ → E → ℝ} (h : IsBackwardHJSubsolutionOn F I Ω u) (hIΩ' : IsOpen (I' ×ˢ Ω'))
    (hI : I' ⊆ I) (hΩ : Ω' ⊆ Ω) :
    IsBackwardHJSubsolutionOn F I' Ω' u := by
  rw [isBackwardHJSubsolutionOn_iff] at h ⊢
  intro t₀ x₀ φ hφ ht
  rw [touchesEvoFromAboveOn_iff] at ht
  refine h t₀ x₀ φ hφ (touchesEvoFromAboveOn_iff.mpr ⟨hI ht.1, hΩ ht.2.1, ht.2.2.1, ?_⟩)
  have hle := ht.2.2.2
  rw [nhdsWithin_eq_nhds.mpr (hIΩ'.mem_nhds ⟨ht.1, ht.2.1⟩)] at hle
  exact hle.filter_mono nhdsWithin_le_nhds

/-- Open-subdomain monotonicity for `IsBackwardHJSupersolutionOn`. -/
theorem IsBackwardHJSupersolutionOn.mono {F : ℝ → E → ℝ → E → ℝ} {I I' : Set ℝ} {Ω Ω' : Set E}
    {u : ℝ → E → ℝ} (h : IsBackwardHJSupersolutionOn F I Ω u) (hIΩ' : IsOpen (I' ×ˢ Ω'))
    (hI : I' ⊆ I) (hΩ : Ω' ⊆ Ω) :
    IsBackwardHJSupersolutionOn F I' Ω' u :=
  isBackwardHJSupersolutionOn_iff_neg.mpr
    ((isBackwardHJSupersolutionOn_iff_neg.mp h).mono hIΩ' hI hΩ)

/-- Open-subdomain monotonicity for `IsBackwardHJSolutionOn`. -/
theorem IsBackwardHJSolutionOn.mono {F : ℝ → E → ℝ → E → ℝ} {I I' : Set ℝ} {Ω Ω' : Set E}
    {u : ℝ → E → ℝ} (h : IsBackwardHJSolutionOn F I Ω u) (hIΩ' : IsOpen (I' ×ˢ Ω'))
    (hI : I' ⊆ I) (hΩ : Ω' ⊆ Ω) :
    IsBackwardHJSolutionOn F I' Ω' u :=
  ⟨h.1.mono hIΩ' hI hΩ, h.2.mono hIΩ' hI hΩ⟩

/-- Congruence of `IsBackwardHJSubsolutionOn` under agreeing functions and Hamiltonians. -/
theorem IsBackwardHJSubsolutionOn.congr {F₁ F₂ : ℝ → E → ℝ → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u₁ u₂ : ℝ → E → ℝ} (h : IsBackwardHJSubsolutionOn F₁ I Ω u₁)
    (hF : ∀ t ∈ I, ∀ x ∈ Ω, ∀ r p, F₁ t x r p = F₂ t x r p)
    (hu : ∀ t ∈ I, ∀ x ∈ Ω, u₁ t x = u₂ t x) :
    IsBackwardHJSubsolutionOn F₂ I Ω u₂ := by
  rw [isBackwardHJSubsolutionOn_iff] at h ⊢
  intro t₀ x₀ φ hφ ht
  rw [touchesEvoFromAboveOn_iff] at ht
  have hsub := h t₀ x₀ φ hφ (touchesEvoFromAboveOn_iff.mpr
    ⟨ht.1, ht.2.1, (hu t₀ ht.1 x₀ ht.2.1).trans ht.2.2.1, ?_⟩)
  · rw [← hu t₀ ht.1 x₀ ht.2.1, ← hF t₀ ht.1 x₀ ht.2.1 (u₁ t₀ x₀) (gradient (φ t₀) x₀)]
    exact hsub
  · filter_upwards [ht.2.2.2, self_mem_nhdsWithin] with q hq hmem
    rw [hu q.1 hmem.1 q.2 hmem.2]
    exact hq

/-- Congruence of `IsBackwardHJSupersolutionOn` under agreeing functions and Hamiltonians. -/
theorem IsBackwardHJSupersolutionOn.congr {F₁ F₂ : ℝ → E → ℝ → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u₁ u₂ : ℝ → E → ℝ} (h : IsBackwardHJSupersolutionOn F₁ I Ω u₁)
    (hF : ∀ t ∈ I, ∀ x ∈ Ω, ∀ r p, F₁ t x r p = F₂ t x r p)
    (hu : ∀ t ∈ I, ∀ x ∈ Ω, u₁ t x = u₂ t x) :
    IsBackwardHJSupersolutionOn F₂ I Ω u₂ := by
  rw [isBackwardHJSupersolutionOn_iff_neg] at h ⊢
  exact h.congr (fun t ht x hx r p ↦ by rw [hF t ht x hx (-r) (-p)])
    fun t ht x hx ↦ by rw [hu t ht x hx]

/-- Congruence of `IsBackwardHJSolutionOn` under agreeing functions and Hamiltonians. -/
theorem IsBackwardHJSolutionOn.congr {F₁ F₂ : ℝ → E → ℝ → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u₁ u₂ : ℝ → E → ℝ} (h : IsBackwardHJSolutionOn F₁ I Ω u₁)
    (hF : ∀ t ∈ I, ∀ x ∈ Ω, ∀ r p, F₁ t x r p = F₂ t x r p)
    (hu : ∀ t ∈ I, ∀ x ∈ Ω, u₁ t x = u₂ t x) :
    IsBackwardHJSolutionOn F₂ I Ω u₂ :=
  ⟨h.1.congr hF hu, h.2.congr hF hu⟩

private lemma gradient_add_quad_zero (φ : ℝ → E → ℝ) (t₀ : ℝ) (x₀ : E)
    (hφx : DifferentiableAt ℝ (fun x ↦ φ t₀ x) x₀) :
    gradient (fun x ↦ φ t₀ x + ((t₀ - t₀) ^ 2 + ‖x - x₀‖ ^ 2)) x₀ = gradient (φ t₀) x₀ := by
  have hnorm : HasFDerivAt (fun x : E ↦ ‖x - x₀‖ ^ 2) (0 : E →L[ℝ] ℝ) x₀ := by
    simpa using ((hasFDerivAt_id x₀).sub_const x₀).norm_sq
  have hq : HasFDerivAt (fun x : E ↦ (t₀ - t₀) ^ 2 + ‖x - x₀‖ ^ 2) (0 : E →L[ℝ] ℝ) x₀ := by
    simpa using hnorm.const_add ((t₀ - t₀) ^ 2)
  have htot : fderiv ℝ (fun x ↦ φ t₀ x + ((t₀ - t₀) ^ 2 + ‖x - x₀‖ ^ 2)) x₀ =
      fderiv ℝ (fun x ↦ φ t₀ x) x₀ := by
    change fderiv ℝ ((fun x ↦ φ t₀ x) + fun x ↦ (t₀ - t₀) ^ 2 + ‖x - x₀‖ ^ 2) x₀ = _
    exact (hφx.hasFDerivAt.add hq).fderiv.trans (add_zero _)
  simp only [gradient, htot]

/-- Strict-touching equivalence for `IsBackwardHJSubsolutionOn`. -/
theorem isBackwardHJSubsolutionOn_iff_strict {F : ℝ → E → ℝ → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} :
    IsBackwardHJSubsolutionOn F I Ω u ↔
      ∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        StrictTouchesEvoFromAboveOn I Ω u φ t₀ x₀ →
        0 ≤ deriv (fun t ↦ φ t x₀) t₀ + F t₀ x₀ (u t₀ x₀) (gradient (φ t₀) x₀) := by
  rw [isBackwardHJSubsolutionOn_iff]
  refine ⟨fun h t₀ x₀ φ hφ ht ↦ h t₀ x₀ φ hφ ht.touchesEvoFromAboveOn, fun h t₀ x₀ φ hφ ht ↦ ?_⟩
  let ψ : ℝ → E → ℝ := fun t x ↦ φ t x + ((t - t₀) ^ 2 + ‖x - x₀‖ ^ 2)
  have hq_cd : ContDiff ℝ ⊤ (fun q : ℝ × E ↦ (q.1 - t₀) ^ 2 + ‖q.2 - x₀‖ ^ 2) :=
    ((contDiff_fst.sub contDiff_const).pow 2).add
      ((contDiff_norm_sq ℝ).comp (contDiff_snd.sub contDiff_const))
  have hψ_cd : ContDiffAt ℝ 1 (Function.uncurry ψ) (t₀, x₀) := by
    change ContDiffAt ℝ 1
      (fun q : ℝ × E ↦ Function.uncurry φ q + ((q.1 - t₀) ^ 2 + ‖q.2 - x₀‖ ^ 2)) (t₀, x₀)
    exact hφ.add (hq_cd.contDiffAt.of_le (by simp))
  have hψ_st : StrictTouchesEvoFromAboveOn I Ω u ψ t₀ x₀ := by
    rw [touchesEvoFromAboveOn_iff] at ht
    rw [strictTouchesEvoFromAboveOn_iff]
    refine ⟨ht.1, ht.2.1, by simp [ψ, ht.2.2.1], ht.2.2.2.mono fun q hq hne ↦ ?_⟩
    have hne' : q.1 ≠ t₀ ∨ q.2 ≠ x₀ := by
      by_contra hnot; push Not at hnot; exact hne (Prod.ext hnot.1 hnot.2)
    have hpos : 0 < (q.1 - t₀) ^ 2 + ‖q.2 - x₀‖ ^ 2 := by
      rcases hne' with htne | hxne
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr htne)) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
          (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxne)))
    change u q.1 q.2 < φ q.1 q.2 + ((q.1 - t₀) ^ 2 + ‖q.2 - x₀‖ ^ 2)
    linarith
  have hφ_diff := hφ.differentiableAt one_ne_zero
  have hline_t : DifferentiableAt ℝ (fun t : ℝ ↦ (t, x₀)) t₀ :=
    (differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const x₀)
  have hline_x : DifferentiableAt ℝ (fun x : E ↦ (t₀, x)) x₀ :=
    (differentiableAt_const t₀).prodMk differentiableAt_id
  have hφt : DifferentiableAt ℝ (fun t ↦ φ t x₀) t₀ := by
    simpa [Function.comp_def] using hφ_diff.comp t₀ hline_t
  have hφx : DifferentiableAt ℝ (fun x ↦ φ t₀ x) x₀ := by
    simpa [Function.comp_def] using hφ_diff.comp x₀ hline_x
  have hres := h t₀ x₀ ψ hψ_cd hψ_st
  rwa [deriv_add_quad_zero φ t₀ x₀ hφt, gradient_add_quad_zero φ t₀ x₀ hφx] at hres

/-- Strict-touching equivalence for `IsBackwardHJSupersolutionOn`. -/
theorem isBackwardHJSupersolutionOn_iff_strict {F : ℝ → E → ℝ → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} :
    IsBackwardHJSupersolutionOn F I Ω u ↔
      ∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        StrictTouchesEvoFromBelowOn I Ω u φ t₀ x₀ →
        deriv (fun t ↦ φ t x₀) t₀ + F t₀ x₀ (u t₀ x₀) (gradient (φ t₀) x₀) ≤ 0 := by
  rw [isBackwardHJSupersolutionOn_iff_neg, isBackwardHJSubsolutionOn_iff_strict]
  constructor
  · intro h t₀ x₀ φ hφ ht
    have hneg := h t₀ x₀ (fun t x ↦ -φ t x) (contDiffAt_uncurry_neg_hj hφ)
      (strictTouchesEvoFromBelowOn_iff_neg.mp ht)
    have hd : deriv (fun t ↦ -φ t x₀) t₀ = -deriv (fun t ↦ φ t x₀) t₀ := deriv.neg
    have hg : gradient (fun x ↦ -φ t₀ x) x₀ = -gradient (φ t₀) x₀ := TauCeti.gradient_neg
    rw [hd, hg, neg_neg, neg_neg] at hneg
    linarith
  · intro h t₀ x₀ φ hφ ht
    have ht' : StrictTouchesEvoFromBelowOn I Ω u (fun t x ↦ -φ t x) t₀ x₀ := by
      rw [strictTouchesEvoFromBelowOn_iff_neg]; simpa only [neg_neg] using ht
    have hneg := h t₀ x₀ (fun t x ↦ -φ t x) (contDiffAt_uncurry_neg_hj hφ) ht'
    have hd : deriv (fun t ↦ -φ t x₀) t₀ = -deriv (fun t ↦ φ t x₀) t₀ := deriv.neg
    have hg : gradient (fun x ↦ -φ t₀ x) x₀ = -gradient (φ t₀) x₀ := TauCeti.gradient_neg
    rw [hd, hg] at hneg
    simp only [neg_neg]
    linarith

private lemma deriv_eq_and_gradient_eq_of_touchesEvo {I : Set ℝ} {Ω : Set E} {u φ : ℝ → E → ℝ}
    {t₀ : ℝ} {x₀ : E} (hIΩ : IsOpen (I ×ˢ Ω))
    (hu : ContDiffAt ℝ 1 (Function.uncurry u) (t₀, x₀))
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀))
    (ht : TouchesEvoFromAboveOn I Ω u φ t₀ x₀) :
    deriv (fun t ↦ φ t x₀) t₀ = deriv (fun t ↦ u t x₀) t₀ ∧
      gradient (φ t₀) x₀ = gradient (u t₀) x₀ := by
  rw [touchesEvoFromAboveOn_iff] at ht
  rcases ht with ⟨ht₀, hx₀, _, hle⟩
  rw [nhdsWithin_eq_nhds.mpr (hIΩ.mem_nhds ⟨ht₀, hx₀⟩)] at hle
  have hu_diff := hu.differentiableAt one_ne_zero
  have hφ_diff := hφ.differentiableAt one_ne_zero
  have hline_t : DifferentiableAt ℝ (fun t : ℝ ↦ (t, x₀)) t₀ :=
    (differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const x₀)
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
    have h0 := IsLocalMax.deriv_eq_zero hmax_t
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
    have h0 := IsLocalMax.fderiv_eq_zero hmax_x
    have hsub := fderiv_sub hux hφx
    exact (sub_eq_zero.mp (hsub.symm.trans h0)).symm
  exact ⟨hd_eq, by simp only [gradient, hf_eq]⟩

/-- Classical $C^1$ equivalence for `IsBackwardHJSubsolutionOn` on open `I ×ˢ Ω`. -/
theorem isBackwardHJSubsolutionOn_iff_classical {F : ℝ → E → ℝ → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} (hIΩ : IsOpen (I ×ˢ Ω))
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ Ω)) :
    IsBackwardHJSubsolutionOn F I Ω u ↔
      ∀ t₀ ∈ I, ∀ x₀ ∈ Ω,
        0 ≤ deriv (fun t ↦ u t x₀) t₀ + F t₀ x₀ (u t₀ x₀) (gradient (u t₀) x₀) := by
  rw [isBackwardHJSubsolutionOn_iff]
  refine ⟨fun h t₀ ht₀ x₀ hx₀ ↦ ?_, fun h t₀ x₀ φ hφ ht ↦ ?_⟩
  · exact h t₀ x₀ u (hu.contDiffAt (hIΩ.mem_nhds ⟨ht₀, hx₀⟩))
      (touchesEvoFromAboveOn_iff.mpr ⟨ht₀, hx₀, rfl, .of_forall fun _ ↦ le_rfl⟩)
  · have ht_mem := touchesEvoFromAboveOn_iff.mp ht
    have hu_at : ContDiffAt ℝ 1 (Function.uncurry u) (t₀, x₀) :=
      hu.contDiffAt (hIΩ.mem_nhds ⟨ht_mem.1, ht_mem.2.1⟩)
    obtain ⟨hd, hg⟩ := deriv_eq_and_gradient_eq_of_touchesEvo hIΩ hu_at hφ ht
    rw [hd, hg]
    exact h t₀ ht_mem.1 x₀ ht_mem.2.1

/-- Classical $C^1$ equivalence for `IsBackwardHJSupersolutionOn` on open `I ×ˢ Ω`. -/
theorem isBackwardHJSupersolutionOn_iff_classical {F : ℝ → E → ℝ → E → ℝ} {I : Set ℝ}
    {Ω : Set E} {u : ℝ → E → ℝ} (hIΩ : IsOpen (I ×ˢ Ω))
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ Ω)) :
    IsBackwardHJSupersolutionOn F I Ω u ↔
      ∀ t₀ ∈ I, ∀ x₀ ∈ Ω,
        deriv (fun t ↦ u t x₀) t₀ + F t₀ x₀ (u t₀ x₀) (gradient (u t₀) x₀) ≤ 0 := by
  have hu_neg : ContDiffOn ℝ 1 (Function.uncurry (fun t x ↦ -u t x)) (I ×ˢ Ω) := by
    change ContDiffOn ℝ 1 (fun q ↦ -Function.uncurry u q) (I ×ˢ Ω)
    exact hu.neg
  rw [isBackwardHJSupersolutionOn_iff_neg, isBackwardHJSubsolutionOn_iff_classical hIΩ hu_neg]
  constructor
  · intro h t₀ ht₀ x₀ hx₀
    have hres := h t₀ ht₀ x₀ hx₀
    have hd : deriv (fun t ↦ -u t x₀) t₀ = -deriv (fun t ↦ u t x₀) t₀ := deriv.neg
    have hg : gradient (fun x ↦ -u t₀ x) x₀ = -gradient (u t₀) x₀ := TauCeti.gradient_neg
    rw [hd, hg, neg_neg, neg_neg] at hres
    linarith
  · intro h t₀ ht₀ x₀ hx₀
    have hres := h t₀ ht₀ x₀ hx₀
    have hd : deriv (fun t ↦ -u t x₀) t₀ = -deriv (fun t ↦ u t x₀) t₀ := deriv.neg
    have hg : gradient (fun x ↦ -u t₀ x) x₀ = -gradient (u t₀) x₀ := TauCeti.gradient_neg
    rw [hd, hg]
    simp only [neg_neg]
    linarith

/-- Classical $C^1$ equivalence for `IsBackwardHJSolutionOn` on open `I ×ˢ Ω`. -/
theorem isBackwardHJSolutionOn_iff_classical {F : ℝ → E → ℝ → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} (hIΩ : IsOpen (I ×ˢ Ω))
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ Ω)) :
    IsBackwardHJSolutionOn F I Ω u ↔
      ∀ t₀ ∈ I, ∀ x₀ ∈ Ω,
        deriv (fun t ↦ u t x₀) t₀ + F t₀ x₀ (u t₀ x₀) (gradient (u t₀) x₀) = 0 := by
  rw [isBackwardHJSolutionOn_iff, isBackwardHJSubsolutionOn_iff_classical hIΩ hu,
    isBackwardHJSupersolutionOn_iff_classical hIΩ hu]
  exact ⟨fun ⟨h1, h2⟩ t₀ ht₀ x₀ hx₀ ↦ le_antisymm (h2 t₀ ht₀ x₀ hx₀) (h1 t₀ ht₀ x₀ hx₀),
    fun h ↦ ⟨fun t₀ ht₀ x₀ hx₀ ↦ (h t₀ ht₀ x₀ hx₀).ge,
      fun t₀ ht₀ x₀ hx₀ ↦ (h t₀ ht₀ x₀ hx₀).le⟩⟩

/-- Classical $C^1$ equivalence for `IsNonautEvolutiveHJSolutionOn` on open `I ×ˢ Ω`. -/
theorem isNonautEvolutiveHJSolutionOn_iff_classical {F : ℝ → E → ℝ → E → ℝ} {I : Set ℝ}
    {Ω : Set E} {u : ℝ → E → ℝ} (hIΩ : IsOpen (I ×ˢ Ω))
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ Ω)) :
    IsNonautEvolutiveHJSolutionOn F I Ω u ↔
      ∀ t₀ ∈ I, ∀ x₀ ∈ Ω,
        deriv (fun t ↦ u t x₀) t₀ + F t₀ x₀ (u t₀ x₀) (gradient (u t₀) x₀) = 0 := by
  rw [isNonautEvolutiveHJSolutionOn_iff, isNonautEvolutiveHJSubsolutionOn_iff,
    isNonautEvolutiveHJSupersolutionOn_iff]
  constructor
  · intro ⟨hsub, hsup⟩ t₀ ht₀ x₀ hx₀
    have h1 := hsub t₀ x₀ u (hu.contDiffAt (hIΩ.mem_nhds ⟨ht₀, hx₀⟩))
      (touchesEvoFromAboveOn_iff.mpr ⟨ht₀, hx₀, rfl, .of_forall fun _ ↦ le_rfl⟩)
    have h2 := hsup t₀ x₀ u (hu.contDiffAt (hIΩ.mem_nhds ⟨ht₀, hx₀⟩))
      (touchesEvoFromBelowOn_iff.mpr ⟨ht₀, hx₀, rfl, .of_forall fun _ ↦ le_rfl⟩)
    linarith
  · intro h
    refine ⟨fun t₀ x₀ φ hφ ht ↦ ?_, fun t₀ x₀ φ hφ ht ↦ ?_⟩
    · have ht_mem := touchesEvoFromAboveOn_iff.mp ht
      have hu_at : ContDiffAt ℝ 1 (Function.uncurry u) (t₀, x₀) :=
        hu.contDiffAt (hIΩ.mem_nhds ⟨ht_mem.1, ht_mem.2.1⟩)
      obtain ⟨hd, hg⟩ := deriv_eq_and_gradient_eq_of_touchesEvo hIΩ hu_at hφ ht
      rw [hd, hg]
      exact (h t₀ ht_mem.1 x₀ ht_mem.2.1).le
    · have ht_mem := touchesEvoFromBelowOn_iff.mp ht
      have ht' : TouchesEvoFromAboveOn I Ω (fun t x ↦ -u t x) (fun t x ↦ -φ t x) t₀ x₀ :=
        touchesEvoFromBelowOn_iff_neg.mp ht
      have hu_neg : ContDiffAt ℝ 1 (Function.uncurry fun t x ↦ -u t x) (t₀, x₀) :=
        contDiffAt_uncurry_neg_hj (hu.contDiffAt (hIΩ.mem_nhds ⟨ht_mem.1, ht_mem.2.1⟩))
      obtain ⟨hd, hg⟩ :=
        deriv_eq_and_gradient_eq_of_touchesEvo hIΩ hu_neg (contDiffAt_uncurry_neg_hj hφ) ht'
      have hd' : deriv (fun t ↦ φ t x₀) t₀ = deriv (fun t ↦ u t x₀) t₀ := by
        have h1 : deriv (fun t ↦ -φ t x₀) t₀ = -deriv (fun t ↦ φ t x₀) t₀ := deriv.neg
        have h2 : deriv (fun t ↦ -u t x₀) t₀ = -deriv (fun t ↦ u t x₀) t₀ := deriv.neg
        linarith
      have hg' : gradient (φ t₀) x₀ = gradient (u t₀) x₀ := by
        have h1 : gradient (fun x ↦ -φ t₀ x) x₀ = -gradient (φ t₀) x₀ := TauCeti.gradient_neg
        have h2 : gradient (fun x ↦ -u t₀ x) x₀ = -gradient (u t₀) x₀ := TauCeti.gradient_neg
        rw [h1, h2] at hg
        exact neg_inj.mp hg
      rw [hd', hg']
      exact (h t₀ ht_mem.1 x₀ ht_mem.2.1).ge

end NonautHJ

end TauCeti.PDE
