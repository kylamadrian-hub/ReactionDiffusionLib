/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Param.WitnessUnique
public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.KrylovToStrong
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.SmoothAux
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.GradBound
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.Shift
import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.Cylinder
import ReactionDiffusionLib.Krylov.Internal.Ch02.Translation
import ReactionDiffusionLib.Krylov.Internal.Ch04b.Half

/-!
# The `W^{2,1}_q` derivatives of a time-translated Krylov solution (internal)

Let `u` be a Krylov `W^{1,2}_q` tuple on
`(0, 2T) × Ω` and let `V` be a real function equal a.e. to `Re u` (in space-first coordinates).
Every `W^{2,1}_q(Ω × (0, T])` tuple `(ut', ux', uxx')` of the time-`T` translate
`X ↦ V(X + (0, T))` has derivatives bounded in `L_q(Ω × (0, T])` by the `L_q((0, T) × Ω)` norms
of the translated Krylov derivatives `ut(· + (T, 0))`, `ux i (· + (T, 0))`, `uxx i j (· + (T, 0))`
(`eLpNorm_witness_le_shift`). The derivatives are identified by uniqueness of weak derivatives
(`isW21pSobolev_ae_eq`), so the bound holds for every choice of the witnesses.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.eLpNorm_witness_le_shift`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Param

open MeasureTheory Set Filter TauCeti TauCeti.PDE ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicEmbedding ReactionDiffusionLib.ParabolicOblique
  ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch02Eig
open scoped ENNReal

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}

/-- The `L_q(Ω × (0, T])` norm of a real function bounded by that of a complex function whose
real part agrees with it a.e., transported to Krylov's coordinates. -/
theorem eLpNorm_re_shift_le (hΩo : IsOpen Ω) {q T : ℝ} {g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {G : ℝ × (Fin N → ℝ) → ℂ} (hgm : AEStronglyMeasurable g (volume.restrict (Ω ×ˢ Ioc 0 T)))
    (hG : AEStronglyMeasurable (fun z => G (z + ((T : ℝ), (0 : Fin N → ℝ))))
      (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})))
    (hg : (fun X => (g X : ℂ)) =ᵐ[volume.restrict (Ω ×ˢ Ioc 0 T)]
      fun X => ((G (toTimeFirst X + ((T : ℝ), (0 : Fin N → ℝ)))).re : ℂ)) :
    eLpNorm g (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 T)) ≤
      eLpNorm (fun z => G (z + ((T : ℝ), (0 : Fin N → ℝ)))) (ENNReal.ofReal q)
        (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) := by
  have h1 : eLpNorm g (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 T)) ≤
      eLpNorm ((fun z => G (z + ((T : ℝ), (0 : Fin N → ℝ)))) ∘ toTimeFirst) (ENNReal.ofReal q)
        (volume.restrict (Ω ×ˢ Ioc 0 T)) := by
    refine eLpNorm_mono_ae hgm ?_
    filter_upwards [hg] with X hX
    have h2 : ‖(g X : ℂ)‖ = ‖g X‖ := Complex.norm_real _
    rw [← h2, hX, Complex.norm_real, Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _
  exact h1.trans_eq (eLpNorm_comp_toTimeFirst_Ioc hΩo hG)

/-- **The derivatives of the translate are bounded by the translated Krylov derivatives.** See
the module docstring. -/
theorem eLpNorm_witness_le_shift (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {q T : ℝ}
    (hq : 1 ≤ q) {u ut : ℝ × (Fin N → ℝ) → ℂ} {ux : Fin N → ℝ × (Fin N → ℝ) → ℂ}
    {uxx : Fin N → Fin N → ℝ × (Fin N → ℝ) → ℂ}
    (hu : IsW12pSobolev (ENNReal.ofReal q) (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < 2 * T})
      u ut ux uxx)
    {V : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hV : (fun X => ((u (toTimeFirst X)).re : ℂ)) =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 (2 * T))]
      fun X => (V X : ℂ))
    {q' : ℝ} {vt : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {vx : Fin N → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {vxx : Fin N → Fin N → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hw : IsW21pSobolev q' (Ω ×ˢ Ioc 0 T)
      (fun X => (V (X + ((0 : EuclideanSpace ℝ (Fin N)), T)) : ℂ)) (fun X => (vt X : ℂ))
      (fun i X => (vx i X : ℂ)) (fun i j X => (vxx i j X : ℂ))) :
    eLpNorm vt (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 T)) ≤
        eLpNorm (fun z => ut (z + ((T : ℝ), (0 : Fin N → ℝ)))) (ENNReal.ofReal q)
          (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) ∧
      (∀ i, eLpNorm (vx i) (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 T)) ≤
        eLpNorm (fun z => ux i (z + ((T : ℝ), (0 : Fin N → ℝ)))) (ENNReal.ofReal q)
          (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}))) ∧
      ∀ i j, eLpNorm (vxx i j) (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 T)) ≤
        eLpNorm (fun z => uxx i j (z + ((T : ℝ), (0 : Fin N → ℝ)))) (ENNReal.ofReal q)
          (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) := by
  set h : EuclideanSpace ℝ (Fin N) × ℝ := ((0 : EuclideanSpace ℝ (Fin N)), T) with hh
  set w : ℝ × (Fin N → ℝ) := ((T : ℝ), (0 : Fin N → ℝ)) with hw'
  set Qc := parabolicCyl Ω (0 : ℝ) ∩ {z : ℝ × (Fin N → ℝ) | z.1 < T}
  have hsub : Qc ⊆ (· + w) ⁻¹' (parabolicCyl Ω (0 : ℝ) ∩
      {z : ℝ × (Fin N → ℝ) | z.1 < 2 * T}) := fun z hz => by
    refine ⟨⟨?_, by simpa [hw'] using hz.1.2⟩, ?_⟩
    · change ((0 : ℝ) : WithBot ℝ) < ((z.1 + T : ℝ) : WithBot ℝ)
      have h0 := WithBot.coe_lt_coe.1 hz.1.1
      have hT : 0 < T := h0.trans (by simpa using hz.2)
      exact WithBot.coe_lt_coe.2 (by linarith)
    · change z.1 + T < 2 * T
      have := hz.2; simp only [mem_ofPred_eq] at this; linarith
  have hsh := IsW12pSobolev.mono (IsW12pSobolev.comp_add hu w) (Ω' := Qc) hsub
  have hW := (isW21pSobolev_of_isW12pSobolev_cyl hΩo hΩb hq hsh).re
  have hae : (fun X => ((((fun z => u (z + w)) ∘ toTimeFirst) X).re : ℂ))
      =ᵐ[volume.restrict (interior (Ω ×ˢ Ioc 0 T))] fun X => (V (X + h) : ℂ) := by
    rw [Bounded.interior_prod_Ioc hΩo]
    have := ae_shift hΩo (I := Ioo 0 (2 * T)) (fun t ht => ⟨by
      linarith [ht.1, ht.2], ht.2⟩) hV
    filter_upwards [this] with X hX
    rw [toTimeFirst_add_time] at hX
    exact hX
  obtain ⟨ht, hx, hxx⟩ := isW21pSobolev_ae_eq hW hw hae
  rw [Bounded.restrict_interior_prod_Ioc hΩo T] at ht hx hxx
  have hre : ∀ {g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ},
      MemLp (fun X => (g X : ℂ)) (ENNReal.ofReal q') (volume.restrict (Ω ×ˢ Ioc 0 T)) →
      AEStronglyMeasurable g (volume.restrict (Ω ×ˢ Ioc 0 T)) := fun hg => by
    simpa using Complex.continuous_re.comp_aestronglyMeasurable hg.aestronglyMeasurable
  obtain ⟨-, hwx, hwxx, hwt, -⟩ := hw
  exact ⟨eLpNorm_re_shift_le hΩo (hre hwt) hsh.2.1.aestronglyMeasurable ht.symm,
    fun i => eLpNorm_re_shift_le hΩo (hre (hwx i)) (hsh.2.2.1 i).aestronglyMeasurable (hx i).symm,
    fun i j => eLpNorm_re_shift_le hΩo (hre (hwxx i j)) (hsh.2.2.2.1 i j).aestronglyMeasurable
      (hxx i j).symm⟩

end ReactionDiffusionLib.LamLou.Internal.Ch02Param

end
