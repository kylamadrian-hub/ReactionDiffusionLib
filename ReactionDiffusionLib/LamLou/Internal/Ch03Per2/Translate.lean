/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SrcClass
public import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.EvolShift
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation

/-!
# Time translation with translated coefficients (internal)

The versions of `Ch02Eig.strongSol_shift` and `Ch03Per.IsSrcSol.shift` in which the coefficients
are not assumed invariant: if `u` solves the problem with coefficients `a, b, c, p, p⁰` on
`[s, t]`, then `u(· + (0, τ))` solves the problem with the translated coefficients
`a' = a(· + (0, τ))` (etc.) on `[s − τ, t − τ]` (`IsSrcSol.translate`). Same proofs.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Per2.strongSol_translate`
* `ReactionDiffusionLib.LamLou.Internal.Ch03Per2.IsSrcSol.translate`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Per2

open MeasureTheory Set Filter Topology TauCeti
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch03Per
open scoped ENNReal

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a a' : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b b' p p' : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {c c' p0 p0' : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- **Translation of strong solutions with translated coefficients.** -/
theorem strongSol_translate {q : ℝ} {Q : Set (EuclideanSpace ℝ (Fin N) × ℝ)}
    (hQ : MeasurableSet Q) (h : EuclideanSpace ℝ (Fin N) × ℝ)
    {f u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hco : ∀ X ∈ Q, a' X = a (X + h) ∧ b' X = b (X + h) ∧ c' X = c (X + h))
    (hu : LamLou.IsParabolicStrongSolution q ((· + -h) ⁻¹' Q) a b c f u) :
    LamLou.IsParabolicStrongSolution q Q a' b' c' (fun X => f (X + h)) (fun X => u (X + h)) := by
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
  rw [ha, hb, hc]
  exact hX

/-- **Time translation of the source class with translated coefficients.** -/
theorem IsSrcSol.translate (τ : ℝ) {s t : ℝ}
    (hco : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), a' X = a (X + ((0 : EuclideanSpace ℝ (Fin N)), τ)) ∧
      b' X = b (X + ((0 : EuclideanSpace ℝ (Fin N)), τ)) ∧
      c' X = c (X + ((0 : EuclideanSpace ℝ (Fin N)), τ)))
    (hpb : ∀ X ∈ frontier Ω ×ˢ (univ : Set ℝ),
      p' X = p (X + ((0 : EuclideanSpace ℝ (Fin N)), τ)) ∧
      p0' X = p0 (X + ((0 : EuclideanSpace ℝ (Fin N)), τ)))
    {F u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu : IsSrcSol Ω a b p c p0 s t F u) :
    IsSrcSol Ω a' b' p' c' p0' (s - τ) (t - τ)
      (fun X => F (X + ((0 : EuclideanSpace ℝ (Fin N)), τ)))
      (fun X => u (X + ((0 : EuclideanSpace ℝ (Fin N)), τ))) := by
  set h : EuclideanSpace ℝ (Fin N) × ℝ := ((0 : EuclideanSpace ℝ (Fin N)), τ) with hh
  have hmapsI : ∀ {I J : Set ℝ}, (∀ t ∈ I, t + τ ∈ J) → ∀ {A : Set (EuclideanSpace ℝ (Fin N))},
      MapsTo (· + h) (A ×ˢ I) (A ×ˢ J) := fun hIJ A X hX =>
    ⟨by simpa [hh] using hX.1, by simpa [hh] using hIJ _ hX.2⟩
  obtain ⟨Du, hDc, hDd, hBc⟩ := hu.grad
  have hIoc : ∀ t' ∈ Ioc (s - τ) (t - τ), t' + τ ∈ Ioc s t := fun t' ht' =>
    ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  refine ⟨hu.cont.comp (continuous_id.add continuous_const).continuousOn
    (hmapsI (I := Icc (s - τ) (t - τ)) (J := Icc s t) fun t' ht' =>
    ⟨by linarith [ht'.1], by linarith [ht'.2]⟩), fun Q' h1 h2 h3 => ?_,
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
    exact strongSol_translate h1.measurableSet h (fun X hX => hco X
      ⟨(h3 (subset_closure hX)).1, mem_univ _⟩) hs
  · have h1 := hDd (X + h) (hmapsI hIoc hX)
    simpa [hh] using h1
  · have h1 := hBc (X + h) (hmapsI hIoc hX)
    obtain ⟨hp1, hp2⟩ := hpb X ⟨hX.1, mem_univ _⟩
    rw [hp1, hp2]
    exact h1

end ReactionDiffusionLib.LamLou.Internal.Ch03Per2

end
