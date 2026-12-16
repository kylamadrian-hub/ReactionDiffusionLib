/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicSobolev.Internal.GradOscillation
public import ReactionDiffusionLib.ParabolicSobolev.Internal.HolderValue
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Double oscillation of `D_j v` on a parabolic box (whole space)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Lemma 4.2.2 (3), `p = 1`, double-oscillation form. For `g = D_j v` (derivatives along the
coordinate lines, continuous on `ℝ × ℝ^d`), `B = B(c, r) = I × P`, `B' = I × P'`, `P'` the cube of
side `2r` with the same lower corner:
`∫_B ∫_B ‖g − g'‖ ≤ r^d (2 r² · r ∫_{B'} ‖D_j g‖ + r² r² r⁻¹ · 2 ∫_{B'} ‖∂_t v‖)
  + r² · 2 r^d |B_1| r Σ_i ∫_B ‖D_i g‖`.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicSobolev

open MeasureTheory Set Metric
open scoped ENNReal

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

/-- **Double oscillation of a spatial derivative on a box** (Krylov, Lemma 4.2.2 (3), `p = 1`). -/
theorem lintegral_lintegral_pbox_grad_le {v vt g : ℝ × (Fin d → ℝ) → F}
    {gx : Fin d → ℝ × (Fin d → ℝ) → F} {j : Fin d}
    (hvt : ∀ z : ℝ × (Fin d → ℝ), HasDerivAt (fun s => v (s, z.2)) (vt z) z.1)
    (hv : ∀ z : ℝ × (Fin d → ℝ),
      HasDerivAt (fun s => v (z.1, Function.update z.2 j s)) (g z) (z.2 j))
    (hgx : ∀ i, ∀ z : ℝ × (Fin d → ℝ),
      HasDerivAt (fun s => g (z.1, Function.update z.2 i s)) (gx i z) (z.2 i))
    (hcvt : Continuous vt) (hcg : Continuous g) (hcgx : ∀ i, Continuous (gx i))
    {c : ℝ × (Fin d → ℝ)} {r : ℝ} (hr : 0 < r) :
    ∫⁻ p in pbox c r, ∫⁻ q in pbox c r, ‖g p - g q‖ₑ ≤
      ENNReal.ofReal (r ^ d) * (2 * (ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal r *
          ∫⁻ z in Icc c.1 (c.1 + r ^ 2) ×ˢ cube c.2 (2 * r), ‖gx j z‖ₑ)) +
        ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal r⁻¹ *
          (2 * ∫⁻ z in Icc c.1 (c.1 + r ^ 2) ×ˢ cube c.2 (2 * r), ‖vt z‖ₑ))) +
      ENNReal.ofReal (r ^ 2) * (2 * ENNReal.ofReal (r ^ d) *
        (ENNReal.ofReal (unitBallVol d * r) * ∑ i, ∫⁻ z in pbox c r, ‖gx i z‖ₑ)) := by
  set I := Icc c.1 (c.1 + r ^ 2) with hI
  set P := cube c.2 r with hP
  set e : Fin d → ℝ := Pi.single j (1 : ℝ) with he
  have hcgxj := hcgx j
  rw [volume_restrict_pbox]
  refine (lintegral_prod_enorm_sub_le hcg.measurable).trans ?_
  rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ, volume_cube c.2 hr.le,
    Real.volume_Icc, add_sub_cancel_left]
  refine add_le_add (mul_le_mul_right ?_ _) (mul_le_mul_right ?_ _)
  · -- time part
    have hpt : ∀ x, ∀ t ∈ I, ∀ t' ∈ I, ‖g (t, x) - g (t', x)‖ₑ ≤
        (∫⁻ σ in Icc 0 r, ‖gx j (t, x + σ • e)‖ₑ) + (∫⁻ σ in Icc 0 r, ‖gx j (t', x + σ • e)‖ₑ) +
          ENNReal.ofReal r⁻¹ * ((∫⁻ s in I, ‖vt (s, x + r • e)‖ₑ) + ∫⁻ s in I, ‖vt (s, x)‖ₑ) := by
      intro x t ht t' ht'
      have h := norm_grad_time_osc_le hvt hv (hgx j) hcvt hcg hcgxj ht ht' x hr
      have c1 : ENNReal.ofReal (∫ σ in Icc 0 r, ‖gx j (t, x + σ • e)‖) =
          ∫⁻ σ in Icc 0 r, ‖gx j (t, x + σ • e)‖ₑ :=
        ofReal_integral_norm_eq_lintegral_eNorm
          ((by fun_prop : Continuous fun σ : ℝ => gx j (t, x + σ • e)).continuousOn
            |>.integrableOn_compact isCompact_Icc)
      have c2 : ENNReal.ofReal (∫ σ in Icc 0 r, ‖gx j (t', x + σ • e)‖) =
          ∫⁻ σ in Icc 0 r, ‖gx j (t', x + σ • e)‖ₑ :=
        ofReal_integral_norm_eq_lintegral_eNorm
          ((by fun_prop : Continuous fun σ : ℝ => gx j (t', x + σ • e)).continuousOn
            |>.integrableOn_compact isCompact_Icc)
      have c3 : ∀ y : Fin d → ℝ, ENNReal.ofReal (∫ s in I, ‖vt (s, y)‖) =
          ∫⁻ s in I, ‖vt (s, y)‖ₑ := fun y =>
        ofReal_integral_norm_eq_lintegral_eNorm
          ((by fun_prop : Continuous fun s : ℝ => vt (s, y)).continuousOn.integrableOn_compact
            isCompact_Icc)
      have n1 : 0 ≤ ∫ σ in Icc 0 r, ‖gx j (t, x + σ • e)‖ := integral_nonneg fun _ => norm_nonneg _
      have n2 : 0 ≤ ∫ σ in Icc 0 r, ‖gx j (t', x + σ • e)‖ :=
        integral_nonneg fun _ => norm_nonneg _
      have n3 : ∀ y : Fin d → ℝ, 0 ≤ ∫ s in I, ‖vt (s, y)‖ := fun y =>
        integral_nonneg fun _ => norm_nonneg _
      rw [← ofReal_norm]
      refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
      rw [ENNReal.ofReal_add (add_nonneg n1 n2)
          (mul_nonneg (inv_nonneg.2 hr.le) (add_nonneg (n3 _) (n3 _))),
        ENNReal.ofReal_add n1 n2, ENNReal.ofReal_mul (inv_nonneg.2 hr.le),
        ENNReal.ofReal_add (n3 _) (n3 _), c1, c2, c3, c3]
    have mA : Measurable fun p : ℝ × (Fin d → ℝ) =>
        ∫⁻ σ in Icc 0 r, ‖gx j (p.1, p.2 + σ • e)‖ₑ :=
      ((hcgxj.comp (by fun_prop : Continuous fun q : (ℝ × (Fin d → ℝ)) × ℝ =>
        (q.1.1, q.1.2 + q.2 • e))).measurable.eNorm).lintegral_prod_right'
    have mβ : Measurable fun y : Fin d → ℝ => ∫⁻ s in I, ‖vt (s, y)‖ₑ :=
      ((hcvt.comp (by fun_prop : Continuous fun q : (Fin d → ℝ) × ℝ =>
        (q.2, q.1))).measurable.eNorm).lintegral_prod_right'
    have m1 : Measurable fun x : Fin d → ℝ =>
        ∫⁻ t in I, ∫⁻ σ in Icc 0 r, ‖gx j (t, x + σ • e)‖ₑ :=
      Measurable.lintegral_prod_right'
        (f := fun p : (Fin d → ℝ) × ℝ => ∫⁻ σ in Icc 0 r, ‖gx j (p.2, p.1 + σ • e)‖ₑ)
        (mA.comp measurable_swap)
    have m2 : Measurable fun x : Fin d → ℝ => ∫⁻ s in I, ‖vt (s, x + r • e)‖ₑ :=
      mβ.comp (measurable_id.add_const _)
    have hA := lintegral_cube_lintegral_line_le (H := fun z => ‖gx j z‖ₑ) hcgxj.measurable.eNorm
      j c.1 (c.1 + r ^ 2) c.2 r
    have hB1 := lintegral_cube_lintegral_time_le (H := fun z => ‖vt z‖ₑ) hcvt.measurable.eNorm
      c.1 (c.1 + r ^ 2) (c := c.2) (r := r) (w := r • e)
      (fun x hx => add_smul_single_mem_cube_two j hx ⟨hr.le, le_rfl⟩)
    have hB2 := lintegral_cube_lintegral_time_le (H := fun z => ‖vt z‖ₑ) hcvt.measurable.eNorm
      c.1 (c.1 + r ^ 2) (c := c.2) (r := r) (w := 0)
      (fun x hx => by simpa using add_smul_single_mem_cube_two j hx ⟨le_rfl, hr.le⟩)
    simp only [add_zero] at hB2
    calc ∫⁻ x in P, ∫⁻ t in I, ∫⁻ t' in I, ‖g (t, x) - g (t', x)‖ₑ
        ≤ ∫⁻ x in P, ∫⁻ t in I, ∫⁻ t' in I,
            ((∫⁻ σ in Icc 0 r, ‖gx j (t, x + σ • e)‖ₑ) +
              (∫⁻ σ in Icc 0 r, ‖gx j (t', x + σ • e)‖ₑ) +
              ENNReal.ofReal r⁻¹ * ((∫⁻ s in I, ‖vt (s, x + r • e)‖ₑ) +
                ∫⁻ s in I, ‖vt (s, x)‖ₑ)) :=
          lintegral_mono fun x => setLIntegral_mono' measurableSet_Icc fun t ht =>
            setLIntegral_mono' measurableSet_Icc fun t' ht' => hpt x t ht t' ht'
      _ = ∫⁻ x in P, (2 * (ENNReal.ofReal (r ^ 2) *
            ∫⁻ t in I, ∫⁻ σ in Icc 0 r, ‖gx j (t, x + σ • e)‖ₑ) +
            ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (r ^ 2) *
              (ENNReal.ofReal r⁻¹ * ((∫⁻ s in I, ‖vt (s, x + r • e)‖ₑ) +
                ∫⁻ s in I, ‖vt (s, x)‖ₑ))) := by
          refine lintegral_congr fun x => ?_
          rw [lintegral_lintegral_add_add_const
            (fun t => ∫⁻ σ in Icc 0 r, ‖gx j (t, x + σ • e)‖ₑ)
            (mA.comp (measurable_id.prodMk measurable_const)), Real.volume_Icc,
            add_sub_cancel_left]
      _ = 2 * (ENNReal.ofReal (r ^ 2) *
            ∫⁻ x in P, ∫⁻ t in I, ∫⁻ σ in Icc 0 r, ‖gx j (t, x + σ • e)‖ₑ) +
          ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (r ^ 2) *
            (ENNReal.ofReal r⁻¹ * ((∫⁻ x in P, ∫⁻ s in I, ‖vt (s, x + r • e)‖ₑ) +
              ∫⁻ x in P, ∫⁻ s in I, ‖vt (s, x)‖ₑ)) := by
          have m3 : Measurable fun x : Fin d → ℝ =>
              (∫⁻ s in I, ‖vt (s, x + r • e)‖ₑ) + ∫⁻ s in I, ‖vt (s, x)‖ₑ := m2.add mβ
          rw [lintegral_add_left ((m1.const_mul _).const_mul _), lintegral_const_mul _
            (m1.const_mul _), lintegral_const_mul _ m1, lintegral_const_mul _
            (m3.const_mul _), lintegral_const_mul _ m3, lintegral_add_left m2]
      _ ≤ _ := by
          refine add_le_add (mul_le_mul_right (mul_le_mul_right hA _) _)
            (mul_le_mul_right (mul_le_mul_right ((add_le_add hB1 hB2).trans_eq
              (two_mul _).symm) _) _)
  · -- space part
    have hstep : ∀ t ∈ I, ∫⁻ x in P, ∫⁻ x' in P, ‖g (t, x) - g (t, x')‖ₑ ≤
        2 * ENNReal.ofReal (r ^ d) * (ENNReal.ofReal (unitBallVol d * r) *
          ∑ i, ∫⁻ x in P, ‖gx i (t, x)‖ₑ) := by
      intro t _
      have h1 := lintegral_lintegral_cube_le (g := fun x => g (t, x))
        (g' := fun i x => gx i (t, x)) isOpen_univ (fun i y _ => hgx i (t, y))
        (fun i => ((hcgx i).comp (Continuous.prodMk_right t)).continuousOn)
        (hcg.comp (Continuous.prodMk_right t)).measurable (c := c.2) hr (subset_univ _)
      rw [volume_cube c.2 hr.le] at h1
      exact h1
    calc ∫⁻ t in I, ∫⁻ x in P, ∫⁻ x' in P, ‖g (t, x) - g (t, x')‖ₑ
        ≤ ∫⁻ t in I, 2 * ENNReal.ofReal (r ^ d) * (ENNReal.ofReal (unitBallVol d * r) *
              ∑ i, ∫⁻ x in P, ‖gx i (t, x)‖ₑ) :=
          setLIntegral_mono' measurableSet_Icc hstep
      _ = 2 * ENNReal.ofReal (r ^ d) * (ENNReal.ofReal (unitBallVol d * r) *
              ∑ i, ∫⁻ t in I, ∫⁻ x in P, ‖gx i (t, x)‖ₑ) := by
          have hmeas : ∀ i, Measurable fun t => ∫⁻ x in P, ‖gx i (t, x)‖ₑ := fun i =>
            ((hcgx i).measurable.eNorm :
              Measurable fun z : ℝ × (Fin d → ℝ) => ‖gx i z‖ₑ).lintegral_prod_right'
          rw [lintegral_const_mul _ ((Finset.measurable_sum _ fun i _ => hmeas i).const_mul _),
            lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hmeas i),
            lintegral_finsetSum _ fun i _ => hmeas i]
      _ = _ := by
          have hprod : ∀ i, ∫⁻ z, ‖gx i z‖ₑ ∂((volume.restrict (Icc c.1 (c.1 + r ^ 2))).prod
              (volume.restrict (cube c.2 r))) = ∫⁻ t in I, ∫⁻ x in P, ‖gx i (t, x)‖ₑ := fun i =>
            lintegral_prod _ (hcgx i).measurable.eNorm.aemeasurable
          simp only [hprod]

end ReactionDiffusionLib.ParabolicSobolev

end
