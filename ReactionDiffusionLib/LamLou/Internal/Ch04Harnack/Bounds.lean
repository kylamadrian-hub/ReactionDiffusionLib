/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch04Entropy.SliceIdentity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# From slice Harnack inequalities to two-sided bounds (Lam–Lou, Theorem 4.2.2(1))

Book (p. 83): the Harnack inequality `sup φ(·, t) ≤ C inf φ(·, t)` (Theorem 1.2.6), uniform in
`t`, together with `∫_Ω φ(x, t) dx = 1` gives `1/(C|Ω|) ≤ φ ≤ C/|Ω|`; then `∫_Ω φψ = 1` and
the Harnack inequality for `ψ` give `1/C ≤ ψ ≤ C`.

* `bounds_of_harnack`: this reduction, conditional on the two slice Harnack inequalities (an
  internal lemma). The slice Harnack inequalities for `φ` and `ψ` with a constant independent of
  `t` are proved separately (`phi_harnack`, `psi_harnack`) and combined with it in the proof of
  `lamlou_thm_4_2_2_harnack`.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch04Harnack

open MeasureTheory Set TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch04Entropy

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- **Harnack inequalities in `x`, uniform in `t`, imply the bounds of Theorem 4.2.2(1).** -/
theorem bounds_of_harnack {Ω : Set E} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : E × ℝ → E} {c p0 φ ψ : E × ℝ → ℝ} {H : ℝ → ℝ}
    (hΩ : IsSmoothConnectedDomain Ω)
    (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H)
    (h419 : IsDivAdjointBundle Ω a b c p0 φ H ψ) {C : ℝ} (hC : 0 < C)
    (hφH : ∀ t, ∀ x ∈ Ω, ∀ y ∈ Ω, φ (x, t) ≤ C * φ (y, t))
    (hψH : ∀ t, ∀ x ∈ Ω, ∀ y ∈ Ω, ψ (x, t) ≤ C * ψ (y, t)) :
    ∃ C1 : ℝ, 1 < C1 ∧ ∀ X ∈ Ω ×ˢ (univ : Set ℝ),
      (1 / C1 ≤ φ X ∧ φ X ≤ C1) ∧ (1 / C1 ≤ ψ X ∧ ψ X ≤ C1) := by
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  have hΩb : Bornology.IsBounded Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isBounded
  have hΩne : Ω.Nonempty := (isSmoothConnectedDomain_iff.mp hΩ).2.nonempty
  set V : ℝ := volume.real Ω with hV
  have hVpos : 0 < V := by
    rw [hV, measureReal_def]
    exact ENNReal.toReal_pos (hΩo.measure_pos volume hΩne).ne' hΩb.measure_lt_top.ne
  have hφpos := h418.2.2.2.2.1
  have hψpos := h419.2.2.2.2
  have hφint := h418.2.2.2.2.2
  have hφψ := h419.2.2.2.1
  have hφi : ∀ t, IntegrableOn (fun y => φ (y, t)) Ω := fun t =>
    integrableOn_of_continuousOn_closure hΩb (continuousOn_slice h418.1.2.1 (mem_univ t))
  have hφψi : ∀ t, IntegrableOn (fun y => φ (y, t) * ψ (y, t)) Ω := fun t =>
    integrableOn_of_continuousOn_closure hΩb
      ((continuousOn_slice h418.1.2.1 (mem_univ t)).mul
        (continuousOn_slice h419.1.2.1 (mem_univ t)))
  have hconst : ∀ r : ℝ, (∫ _y in Ω, r) = V * r := fun r => by
    rw [setIntegral_const, smul_eq_mul]
  -- `φ(x,t) V ≤ C`
  have hφup : ∀ t, ∀ x ∈ Ω, φ (x, t) * V ≤ C := fun t x hx => by
    have := setIntegral_mono_on (integrableOn_const hΩb.measure_lt_top.ne)
      ((hφi t).const_mul C) hΩo.measurableSet fun y hy => hφH t x hx y hy
    rw [hconst, integral_const_mul, hφint t] at this
    linarith
  -- `1 ≤ C φ(y,t) V`
  have hφlo : ∀ t, ∀ y ∈ Ω, 1 ≤ C * φ (y, t) * V := fun t y hy => by
    have := setIntegral_mono_on (hφi t) (integrableOn_const hΩb.measure_lt_top.ne)
      hΩo.measurableSet fun x hx => hφH t x hx y hy
    rw [hconst, hφint t] at this
    linarith
  -- `ψ(x,t) ≤ C`
  have hψup : ∀ t, ∀ x ∈ Ω, ψ (x, t) ≤ C := fun t x hx => by
    have := setIntegral_mono_on ((hφi t).const_mul (ψ (x, t))) ((hφψi t).const_mul C)
      hΩo.measurableSet fun y hy => by
        have h1 := hφpos (y, t) ⟨subset_closure hy, mem_univ _⟩
        have h2 := hψH t x hx y hy
        nlinarith
    rw [integral_const_mul, integral_const_mul, hφint t, hφψ t] at this
    linarith
  -- `1 ≤ C ψ(y,t)`
  have hψlo : ∀ t, ∀ y ∈ Ω, 1 ≤ C * ψ (y, t) := fun t y hy => by
    have := setIntegral_mono_on (hφψi t) ((hφi t).const_mul (C * ψ (y, t)))
      hΩo.measurableSet fun x hx => by
        have h1 := hφpos (x, t) ⟨subset_closure hx, mem_univ _⟩
        have h2 := hψH t x hx y hy
        nlinarith
    rw [integral_const_mul, hφint t, hφψ t] at this
    linarith
  refine ⟨C / V + C * V + C + 1, by
    have : 0 < C / V + C * V + C := by positivity
    linarith, fun X hX => ?_⟩
  obtain ⟨x, t⟩ := X
  have hx : x ∈ Ω := hX.1
  have hC1 : 0 < C / V + C * V + C + 1 := by positivity
  have hφx := hφpos (x, t) ⟨subset_closure hx, mem_univ _⟩
  have hψx := hψpos (x, t) ⟨subset_closure hx, mem_univ _⟩
  have e1 := hφup t x hx
  have e2 := hφlo t x hx
  have e3 := hψup t x hx
  have e4 := hψlo t x hx
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [div_le_iff₀ hC1]
    have : 0 ≤ C / V := by positivity
    nlinarith
  · have : φ (x, t) ≤ C / V := by rw [le_div_iff₀ hVpos]; exact e1
    have : 0 ≤ C * V := by positivity
    linarith
  · rw [div_le_iff₀ hC1]
    have : 0 ≤ C / V := by positivity
    have : 0 ≤ C * V := by positivity
    nlinarith
  · have : 0 ≤ C / V := by positivity
    have : 0 ≤ C * V := by positivity
    linarith

end ReactionDiffusionLib.LamLou.Internal.Ch04Harnack

end
