/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SrcClass
public import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.EvolShift
public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.KrylovToStrong
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.SmoothAux
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.Shift
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.StrongAux
import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.Cylinder
import ReactionDiffusionLib.Krylov.Internal.Ch04b.Half
import ReactionDiffusionLib.Krylov.Internal.Ch02.Translation
import ReactionDiffusionLib.Krylov.Internal.Ch02.W12pUnique

/-!
# Time translation: source class and Krylov solutions on the second period (internal)

* `IsSrcSol.shift`: the time translation `u(· + τ)` of a source solution on `[τ, τ + T']` is a
  source solution on `[0, T']` with the translated source (coefficients invariant under the
  translation); the source version of `Ch02Eig.IsEvolSol.shift`, same proof.
* `strong_shift_of_krylov`: a Krylov solution `u` on `(0, 2T)` with source `f`, translated by
  `T`, gives a strong solution in `W^{2,1}_q(Ω × (0, T])` of the equation with source
  `Re f(· + T)` (the regularity step of `Ch02Eig.exists_eigenpair`, with a source).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.IsSrcSol.shift`
* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.strong_shift_of_krylov`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Per

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique ReactionDiffusionLib.ParabolicEmbedding
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch02Eig
open scoped ENNReal

attribute [local instance] ReactionDiffusionLib.Krylov.volume_isAddRightInvariant_prod

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- **Time translation of the source class.** -/
theorem IsSrcSol.shift {τ T' : ℝ}
    (hco : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), a (X + ((0 : EuclideanSpace ℝ (Fin N)), τ)) = a X ∧
      b (X + ((0 : EuclideanSpace ℝ (Fin N)), τ)) = b X ∧
      c (X + ((0 : EuclideanSpace ℝ (Fin N)), τ)) = c X)
    (hpb : ∀ X ∈ frontier Ω ×ˢ (univ : Set ℝ),
      p (X + ((0 : EuclideanSpace ℝ (Fin N)), τ)) = p X ∧
      p0 (X + ((0 : EuclideanSpace ℝ (Fin N)), τ)) = p0 X)
    {F u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu : IsSrcSol Ω a b p c p0 τ (τ + T') F u) :
    IsSrcSol Ω a b p c p0 0 T' (fun X => F (X + ((0 : EuclideanSpace ℝ (Fin N)), τ)))
      (fun X => u (X + ((0 : EuclideanSpace ℝ (Fin N)), τ))) := by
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

/-- **Krylov solutions on `(0, 2T)`, translated by `T`, are strong solutions on
`Ω × (0, T]`.** -/
theorem strong_shift_of_krylov (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {q T : ℝ}
    (hq : 1 ≤ q) (hT : 0 < T) {aK : ℝ × (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    {bK : Fin N → ℝ × (Fin N → ℝ) → ℝ} {cK : ℝ × (Fin N → ℝ) → ℝ}
    (ha : ∀ X ∈ Ω ×ˢ Ioo 0 (2 * T), ∀ i j, aK (toTimeFirst X) i j = a X i j)
    (hb : ∀ X ∈ Ω ×ˢ Ioo 0 (2 * T), ∀ i, bK i (toTimeFirst X) = b X i)
    (hc : ∀ X ∈ Ω ×ˢ Ioo 0 (2 * T), cK (toTimeFirst X) = c X)
    (hco : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), a (X + ((0 : EuclideanSpace ℝ (Fin N)), T)) = a X ∧
      b (X + ((0 : EuclideanSpace ℝ (Fin N)), T)) = b X ∧
      c (X + ((0 : EuclideanSpace ℝ (Fin N)), T)) = c X)
    {u ut : ℝ × (Fin N → ℝ) → ℂ} {ux : Fin N → ℝ × (Fin N → ℝ) → ℂ}
    {uxx : Fin N → Fin N → ℝ × (Fin N → ℝ) → ℂ} {f : ℝ × (Fin N → ℝ) → ℂ}
    (hu : IsW12pSobolev (ENNReal.ofReal q) (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < 2 * T})
      u ut ux uxx)
    (hpde : ∀ᵐ z ∂(volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < 2 * T})),
      ut z = ∑ i, ∑ j, (aK z i j : ℂ) * uxx i j z + ∑ i, (bK i z : ℂ) * ux i z +
        (cK z : ℂ) * u z + f z)
    {V : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hV : (fun X => ((u (toTimeFirst X)).re : ℂ)) =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 (2 * T))]
      fun X => (V X : ℂ)) :
    LamLou.IsParabolicStrongSolution q (Ω ×ˢ Ioc 0 T) a b c
      (fun X => (f (toTimeFirst (X + ((0 : EuclideanSpace ℝ (Fin N)), T)))).re)
      (fun X => V (X + ((0 : EuclideanSpace ℝ (Fin N)), T))) := by
  set h : EuclideanSpace ℝ (Fin N) × ℝ := ((0 : EuclideanSpace ℝ (Fin N)), T) with hh
  set w : ℝ × (Fin N → ℝ) := ((T : ℝ), (0 : Fin N → ℝ)) with hw
  set Qc := parabolicCyl Ω (0 : ℝ) ∩ {z : ℝ × (Fin N → ℝ) | z.1 < T}
  have hsub : Qc ⊆ (· + w) ⁻¹' (parabolicCyl Ω (0 : ℝ) ∩
      {z : ℝ × (Fin N → ℝ) | z.1 < 2 * T}) := fun z hz => by
    refine ⟨⟨?_, by simpa [hw] using hz.1.2⟩, ?_⟩
    · change ((0 : ℝ) : WithBot ℝ) < ((z.1 + T : ℝ) : WithBot ℝ)
      exact WithBot.coe_lt_coe.2 (by have := WithBot.coe_lt_coe.1 hz.1.1; linarith)
    · change z.1 + T < 2 * T
      have := hz.2; simp only [mem_ofPred_eq] at this; linarith
  have hsh := IsW12pSobolev.mono (IsW12pSobolev.comp_add hu w) (Ω' := Qc) hsub
  have hQ2m := measurableSet_cyl hΩo (2 * T)
  have hpdesh : ∀ᵐ z ∂(volume.restrict Qc), ut (z + w) =
      ∑ i, ∑ j, (aK (z + w) i j : ℂ) * uxx i j (z + w) +
        ∑ i, (bK i (z + w) : ℂ) * ux i (z + w) + (cK (z + w) : ℂ) * u (z + w) + f (z + w) := by
    have hmp := (measurePreserving_add_right (volume : Measure (ℝ × (Fin N → ℝ))) w
      ).restrict_preimage hQ2m
    exact ae_restrict_of_ae_restrict_of_subset hsub (hmp.quasiMeasurePreserving.ae hpde)
  have hmapsO : ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) T, X + h ∈ Ω ×ˢ Ioo 0 (2 * T) := fun X hX =>
    ⟨by simpa [hh] using hX.1, by simp only [hh, Prod.snd_add]; linarith [hX.2.1],
      by simp only [hh, Prod.snd_add]; linarith [hX.2.2]⟩
  have hK := isParabolicStrongSolution_of_krylov (F := fun z => f (z + w)) hΩo hΩb hq
    (aK := fun z => aK (z + w)) (bK := fun i z => bK i (z + w))
    (cK := fun z => cK (z + w)) (a := a) (b := b) (c := c)
    (fun X hX i j => by
      rw [← toTimeFirst_add_time, ha (X + h) (hmapsO X hX) i j,
        (hco X ⟨hX.1, mem_univ _⟩).1])
    (fun X hX i => by
      rw [← toTimeFirst_add_time, hb (X + h) (hmapsO X hX) i,
        (hco X ⟨hX.1, mem_univ _⟩).2.1])
    (fun X hX => by
      rw [← toTimeFirst_add_time, hc (X + h) (hmapsO X hX),
        (hco X ⟨hX.1, mem_univ _⟩).2.2])
    hsh hpdesh
  have hint := Bounded.restrict_interior_prod_Ioc hΩo T
  rw [Bounded.interior_prod_Ioc hΩo] at hint
  have hae : (fun X => (u (toTimeFirst X + w)).re) =ᵐ[volume.restrict (Ω ×ˢ Ioc 0 T)]
      fun X => V (X + h) := by
    rw [← hint]
    have := ae_shift hΩo (I := Ioo 0 (2 * T)) (fun t ht => ⟨by linarith [ht.1], ht.2⟩) hV
    filter_upwards [this] with X hX
    rw [← toTimeFirst_add_time]
    exact_mod_cast hX
  have h1 := Ch02Evol.strongSol_congr_ae hK hae
  have e : (fun X : EuclideanSpace ℝ (Fin N) × ℝ => ((fun z => f (z + w)) (toTimeFirst X)).re) =
      fun X => (f (toTimeFirst (X + h))).re := by
    funext X; rw [toTimeFirst_add_time]
  rwa [e] at h1

end ReactionDiffusionLib.LamLou.Internal.Ch03Per

end
