/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.Shift
import ReactionDiffusionLib.Krylov.Internal.Ch02.Translation
import ReactionDiffusionLib.Krylov.Internal.Ch04b.Half

/-!
# Time translates of Krylov tuples are lifts (internal)

A generic form of the argument of `Ch02Evol.liftOp_mem`: if
`u ∈ W^{1,2}_q((0, 2T) × Ω)` (Krylov) has a continuous representative `U` on `Ω̄ × [0, 2T]` and
its boundary expression `β · D u + γ u` agrees a.e. with a function `G` continuous on
`Ω̄ × [0, 2T]` vanishing on `∂Ω × (0, 2T]`, and `β, γ` are `T`-periodic in time, then the time-`T`
translate of `u` is a lift on `(0, T)` (`IsLift`) with initial value `U(·, T)`
(`isLift_shift`); hence the real part of `U(·, T)` is liftable when `U(·, T)` is real
(`mem_liftSet_of_shift`). No equation is needed: this applies to solutions with a source (the
zero-initial solution of the periodic resolvent) as well as to homogeneous ones.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.isLift_shift`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.mem_liftSet_of_shift`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Param

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique ReactionDiffusionLib.LamLou.Internal.Ch02Evol
open scoped ENNReal NNReal

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {β : Fin N → ℝ × (Fin N → ℝ) → ℝ}
  {γ : ℝ × (Fin N → ℝ) → ℝ}

/-- **The time-`T` translate is a lift.** See the module docstring. -/
theorem isLift_shift (hΩ : IsOpen Ω) {q T : ℝ} (hT : 0 < T)
    (hβper : ∀ i (s : ℝ) (y : Fin N → ℝ), β i (s + T, y) = β i (s, y))
    (hγper : ∀ (s : ℝ) (y : Fin N → ℝ), γ (s + T, y) = γ (s, y))
    {u ut : ℝ × (Fin N → ℝ) → ℂ} {ux : Fin N → ℝ × (Fin N → ℝ) → ℂ}
    {uxx : Fin N → Fin N → ℝ × (Fin N → ℝ) → ℂ}
    (hu : IsW12pSobolev (ENNReal.ofReal q) (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < 2 * T})
      u ut ux uxx)
    {U : EuclideanSpace ℝ (Fin N) × ℝ → ℂ} (hUc : ContinuousOn U (closure Ω ×ˢ Icc 0 (2 * T)))
    (hUae : U =ᵐ[volume.restrict (Ω ×ˢ Ioc 0 (2 * T))] u ∘ toTimeFirst)
    {G : EuclideanSpace ℝ (Fin N) × ℝ → ℂ} (hGc : ContinuousOn G (closure Ω ×ˢ Icc 0 (2 * T)))
    (hG0 : ∀ X ∈ frontier Ω ×ˢ Ioc 0 (2 * T), G X = 0)
    (hGae : (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z) ∘ toTimeFirst
      =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 (2 * T))] G) :
    IsLift Ω β γ q T (fun z => u (z + ((T : ℝ), (0 : Fin N → ℝ))))
      (fun z => ut (z + ((T : ℝ), (0 : Fin N → ℝ))))
      (fun i z => ux i (z + ((T : ℝ), (0 : Fin N → ℝ))))
      (fun i j z => uxx i j (z + ((T : ℝ), (0 : Fin N → ℝ))))
      (fun X => U (X + ((0 : EuclideanSpace ℝ (Fin N)), T))) := by
  set w : ℝ × (Fin N → ℝ) := ((T : ℝ), (0 : Fin N → ℝ)) with hw
  set h : EuclideanSpace ℝ (Fin N) × ℝ := ((0 : EuclideanSpace ℝ (Fin N)), T) with hh
  have hsob := (hu.comp_add w).mono (Ω' := parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})
    (fun z hz => by
      refine ⟨⟨?_, by simpa [hw] using hz.1.2⟩, ?_⟩
      · change ((0 : ℝ) : WithBot ℝ) < ((z.1 + T : ℝ) : WithBot ℝ)
        exact WithBot.coe_lt_coe.2 (by
          have := WithBot.coe_lt_coe.1 hz.1.1; linarith)
      · change z.1 + T < 2 * T
        have := hz.2; simp only [mem_ofPred_eq] at this; linarith)
  have hpre : (· + h) ⁻¹' (Ω ×ˢ Ioo T (2 * T)) = Ω ×ˢ Ioo 0 T := by
    ext X
    simp only [hh, mem_preimage, mem_prod, Prod.fst_add, Prod.snd_add, add_zero, mem_Ioo]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, ?_, ?_⟩ <;> linarith
  have hmp := (measurePreserving_add_right
    (volume : Measure (EuclideanSpace ℝ (Fin N) × ℝ)) h).restrict_preimage
    (hΩ.measurableSet.prod measurableSet_Ioo : MeasurableSet (Ω ×ˢ Ioo T (2 * T)))
  rw [hpre] at hmp
  have hsub : Ω ×ˢ Ioo T (2 * T) ⊆ Ω ×ˢ Ioo 0 (2 * T) :=
    prod_mono subset_rfl fun t ht => ⟨by linarith [ht.1], ht.2⟩
  have hUae' := hmp.quasiMeasurePreserving.ae_eq_comp
    (ae_restrict_of_ae_restrict_of_subset (hsub.trans (prod_mono subset_rfl
      Ioo_subset_Ioc_self)) hUae)
  have hGae' := hmp.quasiMeasurePreserving.ae_eq_comp
    (ae_restrict_of_ae_restrict_of_subset hsub hGae)
  have hmaps : ∀ X ∈ closure Ω ×ˢ Icc 0 T, X + h ∈ closure Ω ×ˢ Icc 0 (2 * T) :=
    fun X hX => ⟨by simpa [hh] using hX.1, by simp only [hh, Prod.snd_add]; linarith [hX.2.1],
      by simp only [hh, Prod.snd_add]; linarith [hX.2.2]⟩
  refine ⟨hsob, hUc.comp (continuous_id.add continuous_const).continuousOn hmaps, ?_,
    fun X => G (X + h), ?_, ?_, ?_⟩
  · filter_upwards [hUae'] with X hX
    simp only [Function.comp_apply] at hX ⊢
    rw [hX, toTimeFirst_add_time]
  · exact hGc.comp (continuous_id.add continuous_const).continuousOn fun X hX =>
      hmaps X ⟨hX.1, hX.2.1.le, hX.2.2.le⟩
  · intro X hX
    exact hG0 _ ⟨by simpa [hh] using hX.1, by simp only [hh, Prod.snd_add]; linarith [hX.2.1],
      by simp only [hh, Prod.snd_add]; linarith [hX.2.2]⟩
  · filter_upwards [hGae'] with X hX
    simp only [Function.comp_apply] at hX ⊢
    rw [← hX, toTimeFirst_add_time]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [show toTimeFirst X + w = ((toTimeFirst X).1 + T, (toTimeFirst X).2) by
        ext <;> simp [hw], hβper]
    · rw [show toTimeFirst X + w = ((toTimeFirst X).1 + T, (toTimeFirst X).2) by
        ext <;> simp [hw], hγper]

/-- **The time-`T` value is liftable** (real case of `isLift_shift`): if `U(·, T)` is real on
`Ω̄`, then `Re U(·, T) ∈ liftSet Ω β γ q T`. -/
theorem mem_liftSet_of_shift (hΩ : IsOpen Ω) {q T : ℝ} (hT : 0 < T)
    (hβper : ∀ i (s : ℝ) (y : Fin N → ℝ), β i (s + T, y) = β i (s, y))
    (hγper : ∀ (s : ℝ) (y : Fin N → ℝ), γ (s + T, y) = γ (s, y))
    {u ut : ℝ × (Fin N → ℝ) → ℂ} {ux : Fin N → ℝ × (Fin N → ℝ) → ℂ}
    {uxx : Fin N → Fin N → ℝ × (Fin N → ℝ) → ℂ}
    (hu : IsW12pSobolev (ENNReal.ofReal q) (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < 2 * T})
      u ut ux uxx)
    {U : EuclideanSpace ℝ (Fin N) × ℝ → ℂ} (hUc : ContinuousOn U (closure Ω ×ˢ Icc 0 (2 * T)))
    (hUae : U =ᵐ[volume.restrict (Ω ×ˢ Ioc 0 (2 * T))] u ∘ toTimeFirst)
    {G : EuclideanSpace ℝ (Fin N) × ℝ → ℂ} (hGc : ContinuousOn G (closure Ω ×ˢ Icc 0 (2 * T)))
    (hG0 : ∀ X ∈ frontier Ω ×ˢ Ioc 0 (2 * T), G X = 0)
    (hGae : (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z) ∘ toTimeFirst
      =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 (2 * T))] G)
    {y : C(closure Ω, ℝ)} (hy : ∀ x : closure Ω, U ((x : EuclideanSpace ℝ (Fin N)), T) = y x) :
    y ∈ liftSet Ω β γ q T := by
  refine mem_liftSet.2 ⟨_, _, _, _, _, isLift_shift hΩ hT hβper hγper hu hUc hUae hGc hG0 hGae,
    fun x => ?_⟩
  have hx : ((x : EuclideanSpace ℝ (Fin N)), (0 : ℝ)) + ((0 : EuclideanSpace ℝ (Fin N)), T) =
      ((x : EuclideanSpace ℝ (Fin N)), T) := by
    ext <;> simp
  beta_reduce
  rw [hx, hy x]

end ReactionDiffusionLib.LamLou.Internal.Ch02Param

end
