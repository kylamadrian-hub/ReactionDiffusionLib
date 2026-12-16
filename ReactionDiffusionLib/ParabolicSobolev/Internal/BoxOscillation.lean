/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicSobolev.Internal.Box
public import ReactionDiffusionLib.ParabolicSobolev.Internal.CubePoincare
public import ReactionDiffusionLib.ParabolicSobolev.Internal.PoincareStep
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Double oscillation on parabolic boxes

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Lemma 4.2.2 (p. 99), inequality (4) for `p = 1`, in double-oscillation form: for `f` with
continuous derivatives `∂_t f`, `D_i f` (along the coordinate lines) on an open `Ω ⊇ B(c, r)`,
`∫_B ∫_B ‖f − f'‖ ≤ |B| (r² ∫_B ‖∂_t f‖ + 2 |B_1| r Σ_i ∫_B ‖D_i f‖)`.

The box is the product `[c₀, c₀ + r²] × P` of a time interval and a cube; the double
oscillation splits into a time part (one-dimensional fundamental theorem of calculus) and a
space part (Poincaré inequality on the cube, `CubePoincare.lean`).

The functions are assumed (Borel) measurable on the whole space; for functions given only on
`Ω` one first extends them by `0` off `Ω`.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicSobolev

open MeasureTheory Set Metric
open scoped ENNReal

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

theorem pbox_eq_prod (c : ℝ × (Fin d → ℝ)) (r : ℝ) :
    pbox c r = Icc c.1 (c.1 + r ^ 2) ×ˢ cube c.2 r := rfl

theorem volume_restrict_pbox (c : ℝ × (Fin d → ℝ)) (r : ℝ) :
    volume.restrict (pbox c r) =
      (volume.restrict (Icc c.1 (c.1 + r ^ 2))).prod (volume.restrict (cube c.2 r)) := by
  rw [pbox_eq_prod, Measure.volume_eq_prod, Measure.prod_restrict]

omit [SecondCountableTopology F] in
/-- Double oscillation on a cube:
`∫_P ∫_P ‖g x − g x'‖ ≤ 2 |P| · |B_1| r Σ_i ∫_P ‖∂_i g‖`. -/
theorem lintegral_lintegral_cube_le {g : (Fin d → ℝ) → F} {g' : Fin d → (Fin d → ℝ) → F}
    {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (hg : ∀ i, ∀ y ∈ U, HasDerivAt (fun s => g (Function.update y i s)) (g' i y) (y i))
    (hc : ∀ i, ContinuousOn (g' i) U) (hgm : Measurable g) {c : Fin d → ℝ} {r : ℝ}
    (hr : 0 < r) (hP : cube c r ⊆ U) :
    ∫⁻ x in cube c r, ∫⁻ x' in cube c r, ‖g x - g x'‖ₑ ≤
      2 * volume (cube c r) * (ENNReal.ofReal (volume.real (ball (0 : Fin d → ℝ) 1) * r) *
        ∑ i, ∫⁻ x in cube c r, ‖g' i x‖ₑ) := by
  set a := ⨍ y in cube c r, g y
  set L := ∫⁻ x in cube c r, ‖g x - a‖ₑ
  have hm : Measurable fun x => ‖g x - a‖ₑ := (hgm.sub_const a).eNorm
  have htri : ∀ x x', ‖g x - g x'‖ₑ ≤ ‖g x - a‖ₑ + ‖g x' - a‖ₑ := fun x x' => by
    rw [show g x - g x' = (g x - a) + (a - g x') by abel]
    refine (eNorm_add_le _ _).trans_eq ?_
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, norm_sub_rev a]
  calc ∫⁻ x in cube c r, ∫⁻ x' in cube c r, ‖g x - g x'‖ₑ
      ≤ ∫⁻ x in cube c r, ∫⁻ x' in cube c r, (‖g x - a‖ₑ + ‖g x' - a‖ₑ) :=
        lintegral_mono fun x => lintegral_mono fun x' => htri x x'
    _ = ∫⁻ x in cube c r, (‖g x - a‖ₑ * volume (cube c r) + L) := by
        refine lintegral_congr fun x => ?_
        rw [lintegral_add_right _ hm, setLIntegral_const]
    _ = 2 * volume (cube c r) * L := by
        rw [lintegral_add_right _ measurable_const, lintegral_mul_const _ hm, setLIntegral_const]
        ring
    _ ≤ _ := by
        gcongr
        exact lintegral_enorm_sub_setAverage_cube_le hU hg hc hr hP

/-- **Double oscillation on a parabolic box** (Krylov, Lemma 4.2.2 (4), `p = 1`):
`∫_B ∫_B ‖f − f'‖ ≤ |B| (r² ∫_B ‖∂_t f‖ + 2 |B_1| r Σ_i ∫_B ‖D_i f‖)`, `|B| = r^{d+2}`. -/
theorem lintegral_lintegral_pbox_le {f ft : ℝ × (Fin d → ℝ) → F}
    {fx : Fin d → ℝ × (Fin d → ℝ) → F} {Ω : Set (ℝ × (Fin d → ℝ))} (hΩ : IsOpen Ω)
    (hft : ∀ z ∈ Ω, HasDerivAt (fun s => f (s, z.2)) (ft z) z.1)
    (hfx : ∀ i, ∀ z ∈ Ω, HasDerivAt (fun s => f (z.1, Function.update z.2 i s)) (fx i z) (z.2 i))
    (hct : ContinuousOn ft Ω) (hcx : ∀ i, ContinuousOn (fx i) Ω)
    (hfm : Measurable f) (hftm : Measurable ft) (hfxm : ∀ i, Measurable (fx i))
    {c : ℝ × (Fin d → ℝ)} {r : ℝ} (hr : 0 < r) (hB : pbox c r ⊆ Ω) :
    ∫⁻ p in pbox c r, ∫⁻ q in pbox c r, ‖f p - f q‖ₑ ≤
      ENNReal.ofReal (r ^ d) * (ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (r ^ 2) *
          ∫⁻ z in pbox c r, ‖ft z‖ₑ) +
        ENNReal.ofReal (r ^ 2) * (2 * ENNReal.ofReal (r ^ d) *
          (ENNReal.ofReal (volume.real (ball (0 : Fin d → ℝ) 1) * r) *
            ∑ i, ∫⁻ z in pbox c r, ‖fx i z‖ₑ)) := by
  set I := Icc c.1 (c.1 + r ^ 2) with hI
  set P := cube c.2 r with hP
  have hmemB : ∀ t ∈ I, ∀ x ∈ P, (t, x) ∈ Ω := fun t ht x hx => hB ⟨ht, hx⟩
  rw [volume_restrict_pbox]
  refine (lintegral_prod_enorm_sub_le hfm).trans ?_
  rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ, volume_cube c.2 hr.le,
    Real.volume_Icc, add_sub_cancel_left]
  refine add_le_add (mul_le_mul_right ?_ _) (mul_le_mul_right ?_ _)
  · -- time part
    have hstep : ∀ x ∈ P, ∫⁻ t in I, ∫⁻ t' in I, ‖f (t, x) - f (t', x)‖ₑ ≤
        ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (r ^ 2) * ∫⁻ t in I, ‖ft (t, x)‖ₑ := by
      intro x hx
      have hd : ∀ t ∈ I, HasDerivAt (fun s => f (s, x)) (ft (t, x)) t := fun t ht =>
        hft (t, x) (hmemB t ht x hx)
      have hcont : ContinuousOn (fun t => ft (t, x)) I :=
        hct.comp (Continuous.prodMk_left x).continuousOn fun t ht => hmemB t ht x hx
      have h1 := lintegral_lintegral_enorm_sub_le_of_deriv hd hcont
      rw [add_sub_cancel_left, ofReal_integral_norm_eq_lintegral_eNorm
        (hcont.integrableOn_compact isCompact_Icc)] at h1
      refine h1.trans_eq ?_
      ring
    calc ∫⁻ x in P, ∫⁻ t in I, ∫⁻ t' in I, ‖f (t, x) - f (t', x)‖ₑ
        ≤ ∫⁻ x in P, ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (r ^ 2) *
            ∫⁻ t in I, ‖ft (t, x)‖ₑ :=
          setLIntegral_mono' (measurableSet_cube _ _) hstep
      _ = ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (r ^ 2) *
            ∫⁻ x in P, ∫⁻ t in I, ‖ft (t, x)‖ₑ := by
          rw [lintegral_const_mul]
          exact (((hftm.comp (measurable_snd.prodMk measurable_fst)).eNorm :
            Measurable fun xt : (Fin d → ℝ) × ℝ => ‖ft (xt.2, xt.1)‖ₑ)).lintegral_prod_right'
      _ = _ := by
          rw [lintegral_prod _ (hftm.eNorm.aemeasurable)]
          exact congrArg _ (lintegral_lintegral_swap
            (f := fun t x => ‖ft (t, x)‖ₑ) hftm.eNorm.aemeasurable).symm
  · -- space part
    have hstep : ∀ t ∈ I, ∫⁻ x in P, ∫⁻ x' in P, ‖f (t, x) - f (t, x')‖ₑ ≤
        2 * ENNReal.ofReal (r ^ d) * (ENNReal.ofReal (volume.real (ball (0 : Fin d → ℝ) 1) * r) *
          ∑ i, ∫⁻ x in P, ‖fx i (t, x)‖ₑ) := by
      intro t ht
      have hU : IsOpen {x : Fin d → ℝ | (t, x) ∈ Ω} :=
        hΩ.preimage (Continuous.prodMk_right t)
      have h1 := lintegral_lintegral_cube_le (g := fun x => f (t, x))
        (g' := fun i x => fx i (t, x)) hU (fun i y hy => hfx i (t, y) hy)
        (fun i => (hcx i).comp (Continuous.prodMk_right t).continuousOn fun y hy => hy)
        (hfm.comp (Continuous.prodMk_right t).measurable) hr
        (fun x hx => hmemB t ht x hx)
      rwa [volume_cube c.2 hr.le] at h1
    calc ∫⁻ t in I, ∫⁻ x in P, ∫⁻ x' in P, ‖f (t, x) - f (t, x')‖ₑ
        ≤ ∫⁻ t in I, 2 * ENNReal.ofReal (r ^ d) *
            (ENNReal.ofReal (volume.real (ball (0 : Fin d → ℝ) 1) * r) *
              ∑ i, ∫⁻ x in P, ‖fx i (t, x)‖ₑ) :=
          setLIntegral_mono' measurableSet_Icc hstep
      _ = 2 * ENNReal.ofReal (r ^ d) *
            (ENNReal.ofReal (volume.real (ball (0 : Fin d → ℝ) 1) * r) *
              ∑ i, ∫⁻ t in I, ∫⁻ x in P, ‖fx i (t, x)‖ₑ) := by
          have hmeas : ∀ i, Measurable fun t => ∫⁻ x in P, ‖fx i (t, x)‖ₑ := fun i =>
            ((hfxm i).eNorm :
              Measurable fun z : ℝ × (Fin d → ℝ) => ‖fx i z‖ₑ).lintegral_prod_right'
          rw [lintegral_const_mul _ ((Finset.measurable_sum _ fun i _ => hmeas i).const_mul _),
            lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hmeas i),
            lintegral_finsetSum _ fun i _ => hmeas i]
      _ = _ := by
          have hprod : ∀ i, ∫⁻ z, ‖fx i z‖ₑ ∂((volume.restrict (Icc c.1 (c.1 + r ^ 2))).prod
              (volume.restrict (cube c.2 r))) = ∫⁻ t in I, ∫⁻ x in P, ‖fx i (t, x)‖ₑ := fun i =>
            lintegral_prod _ (hfxm i).eNorm.aemeasurable
          simp only [hprod]

end ReactionDiffusionLib.ParabolicSobolev

end
