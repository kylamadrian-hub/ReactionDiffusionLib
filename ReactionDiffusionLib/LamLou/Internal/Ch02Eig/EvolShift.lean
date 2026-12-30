/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.EvolClass
public import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Coeff
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation
import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.NoMax
import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.Cylinder

/-!
# Time translation of strong solutions and of the evolution class (internal)

* `strongSol_shift`: if `u` is a strong solution on `Q + h` and the coefficients are invariant
  under `X ↦ X + h` on `Q`, then `u(· + h)` is a strong solution on `Q`.
* `IsEvolSol.shift`: a class solution on `[τ, τ + T']` translated by `τ` in time is a class
  solution on `[0, T']`, for coefficients invariant under the translation (`a, b, c` on
  `Ω × ℝ`, `p, p⁰` on `∂Ω × ℝ`).
* `strongSol_of_symmT`: the converse of `strongSol_symmT` (the weak Hessian is symmetric).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Eig

open MeasureTheory Set Filter Topology TauCeti ReactionDiffusionLib.ParabolicEmbedding
  ReactionDiffusionLib.LamLou.Internal.Ch02Evol
open scoped ENNReal

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- **Translation of a strong solution.** -/
theorem strongSol_shift {q : ℝ} {Q : Set (EuclideanSpace ℝ (Fin N) × ℝ)} (hQ : MeasurableSet Q)
    (h : EuclideanSpace ℝ (Fin N) × ℝ) {f u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hco : ∀ X ∈ Q, a (X + h) = a X ∧ b (X + h) = b X ∧ c (X + h) = c X)
    (hu : LamLou.IsParabolicStrongSolution q ((· + -h) ⁻¹' Q) a b c f u) :
    LamLou.IsParabolicStrongSolution q Q a b c (fun X => f (X + h)) (fun X => u (X + h)) := by
  obtain ⟨ut, ux, uxx, ⟨h1, h2, h3, h4, h5, h6, h7⟩, hpde⟩ := hu
  have hQ''m : MeasurableSet ((· + -h) ⁻¹' Q) := hQ.preimage (measurable_add_const _)
  have hpre : (· + h) ⁻¹' ((· + -h) ⁻¹' Q) = Q := by ext X; simp
  have hmp : MeasurePreserving (· + h) (volume.restrict Q)
      (volume.restrict ((· + -h) ⁻¹' Q)) := by
    have := (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin N) × ℝ))
      h).restrict_preimage hQ''m
    rwa [hpre] at this
  have hML : ∀ {g : EuclideanSpace ℝ (Fin N) × ℝ → ℂ},
      MemLp g (ENNReal.ofReal q) (volume.restrict ((· + -h) ⁻¹' Q)) →
      MemLp (fun X => g (X + h)) (ENNReal.ofReal q) (volume.restrict Q) := fun hg =>
    hg.comp_measurePreserving hmp
  have hmaps : MapsTo (· + h) (interior Q) (interior ((· + -h) ⁻¹' Q)) := fun X hX =>
    preimage_interior_subset_interior_preimage (continuous_id.add continuous_const)
      (by simpa using hX)
  refine ⟨fun X => ut (X + h), fun i X => ux i (X + h), fun i j X => uxx i j (X + h),
    ⟨hML h1, fun i => hML (h2 i), fun i j => hML (h3 i j), hML h4,
      fun i => (h5 i).comp_add_right hmaps, fun i j => (h6 i j).comp_add_right hmaps,
      h7.comp_add_right hmaps⟩, ?_⟩
  have := hmp.quasiMeasurePreserving.ae hpde
  filter_upwards [this, ae_restrict_mem hQ] with X hX hXQ
  obtain ⟨ha, hb, hc⟩ := hco X hXQ
  rw [ha, hb, hc] at hX
  exact hX

/-- **Time translation of the evolution class.** -/
theorem IsEvolSol.shift {τ T' : ℝ}
    (hco : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), a (X + ((0 : EuclideanSpace ℝ (Fin N)), τ)) = a X ∧
      b (X + ((0 : EuclideanSpace ℝ (Fin N)), τ)) = b X ∧
      c (X + ((0 : EuclideanSpace ℝ (Fin N)), τ)) = c X)
    (hpb : ∀ X ∈ frontier Ω ×ˢ (univ : Set ℝ),
      p (X + ((0 : EuclideanSpace ℝ (Fin N)), τ)) = p X ∧
      p0 (X + ((0 : EuclideanSpace ℝ (Fin N)), τ)) = p0 X)
    {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu : IsEvolSol Ω a b p c p0 τ (τ + T') u) :
    IsEvolSol Ω a b p c p0 0 T' (fun X => u (X + ((0 : EuclideanSpace ℝ (Fin N)), τ))) := by
  set h : EuclideanSpace ℝ (Fin N) × ℝ := ((0 : EuclideanSpace ℝ (Fin N)), τ) with hh
  have hmapsI : ∀ {I J : Set ℝ}, (∀ t ∈ I, t + τ ∈ J) → ∀ {A : Set (EuclideanSpace ℝ (Fin N))},
      MapsTo (· + h) (A ×ˢ I) (A ×ˢ J) := fun hIJ A X hX =>
    ⟨by simpa [hh] using hX.1, by simpa [hh] using hIJ _ hX.2⟩
  obtain ⟨Du, hDc, hDd, hBc⟩ := hu.grad
  have hIoc : ∀ t ∈ Ioc (0 : ℝ) T', t + τ ∈ Ioc τ (τ + T') := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨hu.cont.comp (continuous_id.add continuous_const).continuousOn
    (hmapsI (I := Icc 0 T') (J := Icc τ (τ + T')) fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩), fun Q' h1 h2 h3 => ?_,
    ⟨fun X => Du (X + h), hDc.comp (continuous_id.add continuous_const).continuousOn (hmapsI hIoc),
      fun X hX => ?_, fun X hX => ?_⟩⟩
  · have hcl : closure ((· + -h) ⁻¹' Q') = (· + -h) ⁻¹' closure Q' :=
      ((Homeomorph.addRight (-h)).preimage_closure Q').symm
    have hs := hu.strong ((· + -h) ⁻¹' Q') (h1.preimage (continuous_id.add continuous_const))
      (by rw [hcl]; exact (Homeomorph.addRight (-h)).isCompact_preimage.2 h2)
      (by
        rw [hcl]
        intro Y hY
        have hY' := h3 hY
        refine ⟨by simpa [hh] using hY'.1, ?_, ?_⟩
        · have := hY'.2.1; simp only [hh, Prod.snd_add, Prod.snd_neg] at this
          linarith
        · have := hY'.2.2; simp only [hh, Prod.snd_add, Prod.snd_neg] at this
          linarith)
    exact strongSol_shift h1.measurableSet h (fun X hX => hco X
      ⟨(h3 (subset_closure hX)).1, mem_univ _⟩) hs
  · have h1 := hDd (X + h) (hmapsI hIoc hX)
    simpa [hh] using h1
  · have h1 := hBc (X + h) (hmapsI hIoc hX)
    obtain ⟨hp1, hp2⟩ := hpb X ⟨hX.1, mem_univ _⟩
    rw [hp1, hp2] at h1
    exact h1

/-- **From `symmT a` back to `a`** (the weak Hessian is symmetric). -/
theorem strongSol_of_symmT {q : ℝ} {Q : Set (EuclideanSpace ℝ (Fin N) × ℝ)}
    (hQ : volume.restrict (interior Q) = volume.restrict Q)
    {f u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (h : LamLou.IsParabolicStrongSolution q Q (symmT a) b c f u) :
    LamLou.IsParabolicStrongSolution q Q a b c f u := by
  obtain ⟨ut, ux, uxx, hW, heq⟩ := h
  refine ⟨ut, ux, uxx, hW, ?_⟩
  have hs : ∀ᵐ X ∂(volume.restrict Q), ∀ i j, uxx i j X = uxx j i X := by
    rw [← hQ]
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    filter_upwards [hW.uxx_symm_interior i j] with X hX
    simpa using hX
  filter_upwards [heq, hs] with X hX hsX
  rw [sum_symmT_mul a X (M := fun i j => uxx i j X) hsX] at hX
  exact hX

end ReactionDiffusionLib.LamLou.Internal.Ch02Eig

end
