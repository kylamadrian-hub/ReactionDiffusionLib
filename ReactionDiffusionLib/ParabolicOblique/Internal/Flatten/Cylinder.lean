/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.CutoffFlat
public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.Chart
public import ReactionDiffusionLib.ParabolicOblique.ParabolicCyl

/-!
# Flattening on the parabolic cylinder of a `C^{1,1}` domain

Flattening layer of the bounded-domain assembly. For a `C^{1,1}` domain `Ω` and a boundary
point `x₀`, the global chart of `exists_flat_chart` flattens the cylinder
`parabolicCyl Ω ⊥ = ℝ × Ω` on `ℝ × B_r(y₀)` (`flat_parabolicCyl`). Hence, for
`u ∈ W^{1,2}_p(ℝ × Ω)` and a smooth cut-off `φ` whose support lies over the neighbourhood
`W` of `x₀`, the product `u φ` transported by the chart lies in `W^{1,2}_p` of the half-space
`{y_0 > 0}` (`exists_flatten_parabolicCyl`).

## References

- D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Section 6.2 and Lemma 7.5.
- N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, AMS GSM 96,
  2008, Definition 2.2.1.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Flatten

open MeasureTheory Filter Topology Set Function Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Outside the support of a cut-off, its derivatives up to second order vanish. -/
theorem cutoff_derivs_eq_zero {φ : ℝ × (Fin d → ℝ) → ℝ} {z : ℝ × (Fin d → ℝ)}
    (hz : z ∉ tsupport φ) :
    φ z = 0 ∧ dT φ z = 0 ∧ (∀ i, dX φ i z = 0) ∧ ∀ i j, dXX φ i j z = 0 := by
  have h1 : fderiv ℝ φ z = 0 := fderiv_of_notMem_tsupport ℝ hz
  refine ⟨image_eq_zero_of_notMem_tsupport hz, by simp [dT, h1], fun i => by simp [dX, h1],
    fun i j => ?_⟩
  have hsub : tsupport (dX φ i) ⊆ tsupport φ := by
    refine (closure_mono fun w hw => ?_).trans (tsupport_fderiv_subset ℝ)
    by_contra h
    exact hw (by simp [dX, notMem_support.1 h])
  simp [dXX, fderiv_of_notMem_tsupport ℝ (fun h => hz (hsub h))]

theorem isOpen_parabolicCyl_bot {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) :
    IsOpen (parabolicCyl Ω ⊥) := by
  have h : parabolicCyl Ω ⊥ = {z : ℝ × (Fin d → ℝ) | WithLp.toLp 2 z.2 ∈ Ω} := by
    ext z
    simp [parabolicCyl, halfSpace]
  rw [h]
  exact hΩ.preimage ((PiLp.continuous_toLp 2 _).comp continuous_snd)

/-- The global chart flattens `ℝ × Ω` on `ℝ × B_r(y₀)`. -/
theorem flat_parabolicCyl (hd : 0 < d) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Ψ : (Fin d → ℝ) → Fin d → ℝ} {y₀ : Fin d → ℝ} {r : ℝ}
    (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y ⟨0, hd⟩) :
    ∀ t, ∀ y ∈ ball y₀ r, (t, Ψ y) ∈ parabolicCyl Ω ⊥ ↔ 0 < y ⟨0, hd⟩ := by
  intro t y hy
  rw [← hflat y hy]
  simp [parabolicCyl, halfSpace]

/-- **Flattening near a boundary point of a `C^{1,1}` domain.** For `x₀ ∈ ∂Ω` there are a
global `C^{1,1}` antilipschitz chart `Ψ` and a neighbourhood `W` of `x₀` such that for every
`u ∈ W^{1,2}_p(ℝ × Ω)` and every smooth cut-off `φ` supported over `W`, the transported product
`(u φ) ∘ Ψ` (cut to `ℝ × B_r(y₀)`) is in `W^{1,2}_p({y_0 > 0})`. -/
theorem exists_flatten_parabolicCyl {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsC11Domain hd Ω)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ frontier Ω) :
    ∃ (Ψ : (Fin d → ℝ) → Fin d → ℝ) (DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
      (K L : ℝ≥0) (M : ℝ) (y₀ : Fin d → ℝ) (r : ℝ) (W : Set (EuclideanSpace ℝ (Fin d))),
      0 < r ∧ (∀ y, HasFDerivAt Ψ (DΨ y) y) ∧ LipschitzWith K DΨ ∧ (∀ y, ‖DΨ y‖ ≤ M) ∧
      AntilipschitzWith L Ψ ∧ WithLp.toLp 2 (Ψ y₀) = x₀ ∧
      (∀ t, ∀ y ∈ ball y₀ r, (t, Ψ y) ∈ parabolicCyl Ω ⊥ ↔ 0 < y ⟨0, hd⟩) ∧
      IsOpen W ∧ x₀ ∈ W ∧ (∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (r / 4)) ∧
      ∀ {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
        {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ},
        IsW12pSobolev p (parabolicCyl Ω ⊥) u ut ux uxx →
        ∀ {φ : ℝ × (Fin d → ℝ) → ℝ}, IsC2Bdd φ →
          tsupport φ ⊆ {z | WithLp.toLp 2 z.2 ∈ W} →
          IsW12pSobolev p (halfCyl ⟨0, hd⟩)
            (cut ⟨0, hd⟩ y₀ r fun z => u (spaceMap Ψ z) * φ (spaceMap Ψ z))
            (cut ⟨0, hd⟩ y₀ r (chainDT (fun z => ut z * φ z + u z * dT φ z) Ψ))
            (fun i => cut ⟨0, hd⟩ y₀ r
              (chainDX (fun i z => ux i z * φ z + u z * dX φ i z) Ψ DΨ i))
            (fun i j => cut ⟨0, hd⟩ y₀ r (chainDXX (fun i z => ux i z * φ z + u z * dX φ i z)
              (fun i j z => uxx i j z * φ z + ux i z * dX φ j z + (ux j z * dX φ i z +
                u z * dXX φ i j z)) Ψ DΨ i j)) := by
  obtain ⟨Ψ, DΨ, K, L, M, y₀, r, W, hr, hΨ, hDΨ, hM, hanti, hy₀, hflat, hWo, hx₀W, hWsub⟩ :=
    exists_flat_chart hd hΩ hx₀
  have hflat' := flat_parabolicCyl hd hflat
  refine ⟨Ψ, DΨ, K, L, M, y₀, r, W, hr, hΨ, hDΨ, hM, hanti, hy₀, hflat', hWo, hx₀W, hWsub,
    fun {u ut ux uxx} hu {φ} hφ hφW => ?_⟩
  refine IsW12pSobolev.comp_cut_mul hp1 hp (isOpen_parabolicCyl_bot hΩ.isOpen) hΨ hDΨ hM hanti
    (ρ := r / 2) (by linarith) hflat' hu hφ fun t y _ hyd => ?_
  refine cutoff_derivs_eq_zero fun hmem => ?_
  have h1 := hWsub y (hφW hmem)
  rw [mem_ball] at h1
  linarith

end ReactionDiffusionLib.ParabolicOblique.Flatten

end
