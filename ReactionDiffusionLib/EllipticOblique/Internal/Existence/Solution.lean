/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.EllipticOblique.Internal.Existence.Witness

/-!
# The averaged solution: `W^2_p(Ω)` membership and the equation

Steps (i).3–(i).4 of the derivation (existence part of `elliptic_obliqueRobin_W2p`): if
`w ∈ W^{1,2}_p(Q₀)`, then `u = tavg w ∈ W^2_p(Ω)` with `Du = tavg (D w)`, `D²u = tavg (D² w)`
(`isW2pSobolevOn_tavg`); if moreover `w_t = −w` and `w_t + Lw − λ'w = e^{−t}f(x)` a.e. in `Q₀`,
then `Lu − (λ' + 1)u = f` a.e. in `Ω` (`tavg_equation`).

## Main statements

* `memLp_tavg`, `isW2pSobolevOn_tavg`, `tavg_equation`.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Definitions 1.3.1–1.3.2, Exercise 5.2.3.
-/

@[expose] public section

namespace ReactionDiffusionLib.EllipticOblique.Existence

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique
open scoped ENNReal

variable {d : ℕ}

theorem memLp_tavg {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) {h : ℝ × (Fin d → ℝ) → ℂ}
    (hh : MemLp h p (volume.restrict (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ)))) :
    MemLp (tavg h) p (volume.restrict Ω) :=
  lt_of_le_of_lt (eLpNorm_tavg_le hp1 hp hΩm hh.aestronglyMeasurable)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh)

/-- `L_p` convergence passes to time averages. -/
theorem tendsto_tavg {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩ : volume Ω ≠ ∞) {v : ℕ → ℝ × (Fin d → ℝ) → ℂ}
    {w : ℝ × (Fin d → ℝ) → ℂ}
    (hv : ∀ n, MemLp (v n) p (volume.restrict (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ))))
    (hw : MemLp w p (volume.restrict (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ))))
    (h : Tendsto (fun n => eLpNorm (v n - w) p
      (volume.restrict (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ)))) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (tavg (v n) - tavg w) p (volume.restrict Ω)) atTop (𝓝 0) := by
  have hb : Tendsto (fun n => ENNReal.ofReal (Real.exp 1) * eLpNorm (v n - w) p
      (volume.restrict (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ)))) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => zero_le)
    fun n => ?_
  rw [← eLpNorm_congr_ae (tavg_sub_ae hp1 hΩm hΩ (hv n) hw)]
  exact eLpNorm_tavg_le hp1 hp hΩm ((hv n).sub hw).aestronglyMeasurable

/-- **Averages of `W^{1,2}_p(Q₀)` functions are in `W^2_p(Ω)`.** -/
theorem isW2pSobolevOn_tavg {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {w wt : ℝ × (Fin d → ℝ) → ℂ} {wx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {wxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hw : IsW12pSobolev p (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ)) w wt wx wxx) :
    IsW2pSobolevOn p Ω (tavg w) (fun i => tavg (wx i)) (fun i j => tavg (wxx i j)) := by
  have hΩm := hΩ.measurableSet
  have hΩv : volume Ω ≠ ∞ := hΩb.measure_lt_top.ne
  obtain ⟨h1, -, h3, h4, v, vt, vx, vxx, hv, hvL, c1, -, c3, c4⟩ := hw
  exact ⟨memLp_tavg hp1 hp hΩm h1, fun i => memLp_tavg hp1 hp hΩm (h3 i),
    fun i j => memLp_tavg hp1 hp hΩm (h4 i j), fun n => tavg (v n),
    fun n i => tavg (vx n i), fun n i j => tavg (vxx n i j),
    fun n => isC2BarWitnessOn_tavg hΩ hΩb (hv n),
    fun n => ⟨memLp_tavg hp1 hp hΩm (hvL n).1,
      fun i => memLp_tavg hp1 hp hΩm ((hvL n).2.2.1 i),
      fun i j => memLp_tavg hp1 hp hΩm ((hvL n).2.2.2 i j)⟩,
    tendsto_tavg hp1 hp hΩm hΩv (fun n => (hvL n).1) h1 c1,
    fun i => tendsto_tavg hp1 hp hΩm hΩv (fun n => (hvL n).2.2.1 i) (h3 i) (c3 i),
    fun i j => tendsto_tavg hp1 hp hΩm hΩv (fun n => (hvL n).2.2.2 i j) (h4 i j) (c4 i j)⟩

/-- A.e. statements on `Q₀` give, for a.e. `x ∈ Ω`, statements for a.e. `t ∈ (0, 1)`. -/
theorem ae_ae_of_ae_Q0 {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩm : MeasurableSet Ω)
    {P : ℝ × (Fin d → ℝ) → Prop}
    (hP : ∀ᵐ z ∂(volume.restrict (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ))), P z) :
    ∀ᵐ x ∂(volume.restrict Ω), ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      P (t, WithLp.ofLp x) := by
  set Ω' : Set (Fin d → ℝ) := (WithLp.toLp 2) ⁻¹' Ω
  have hΩ' : MeasurableSet Ω' := (PiLp.volume_preserving_toLp (Fin d)).measurable hΩm
  have h1 : ∀ᵐ z ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict Ω'), P z := by
    rw [← volume_restrict_Ioo_prod]
    exact ae_restrict_of_ae_restrict_of_subset (Ioo_prod_subset_Q0 Ω) hP
  have h2 : ∀ᵐ z ∂(volume.restrict Ω').prod (volume.restrict (Ioo (0 : ℝ) 1)), P z.swap :=
    (Measure.measurePreserving_swap.quasiMeasurePreserving).ae h1
  exact ((PiLp.volume_preserving_ofLp (Fin d)).restrict_preimage hΩ').quasiMeasurePreserving.ae
    (Measure.ae_ae_of_ae_prod h2)

theorem integral_Ioo01_exp_mul_expLift (f : (Fin d → ℝ) → ℂ) (y : Fin d → ℝ) :
    ∫ t in Ioo (0 : ℝ) 1, (Real.exp t : ℂ) * expLift f (t, y) = f y := by
  have h : ∀ t : ℝ, (Real.exp t : ℂ) * expLift f (t, y) = f y := fun t => by
    simp only [expLift]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      Complex.ofReal_one, one_mul]
  calc ∫ t in Ioo (0 : ℝ) 1, (Real.exp t : ℂ) * expLift f (t, y)
      = ∫ _ in Ioo (0 : ℝ) 1, f y := by
        congr 1
        funext t
        exact h t
    _ = f y := by simp

/-- **The averaged equation.** If `w ∈ W^{1,2}_p(Q₀)`, `w_t = −w` and
`w_t + a^{ij}D_{ij}w + b^iD_iw + cw − λ'w = e^{−t}f(x)` a.e. in `Q₀` (coefficients depending on
`x` only), then `u = tavg w` satisfies `a^{ij}D_{ij}u + b^iD_iu + cu − (λ' + 1)u = f` a.e.
in `Ω`. -/
theorem tavg_equation {p : ℝ≥0∞} (hp1 : 1 ≤ p) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩ : volume Ω ≠ ∞)
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) {w wt : ℝ × (Fin d → ℝ) → ℂ}
    {wx : Fin d → ℝ × (Fin d → ℝ) → ℂ} {wxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hw : IsW12pSobolev p (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ)) w wt wx wxx)
    (hwt : wt =ᵐ[volume.restrict (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ))] -w)
    (heq : ∀ᵐ z ∂(volume.restrict (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ))),
      opP (fun y => a (WithLp.toLp 2 y)) (fun i y => b i (WithLp.toLp 2 y))
        (fun y => c (WithLp.toLp 2 y)) (lam - 1) w wt wx wxx z =
        expLift (fun y => f (WithLp.toLp 2 y)) z) :
    ∀ᵐ x ∂(volume.restrict Ω),
      ∑ i, ∑ j, (a x i j : ℂ) * tavg (wxx i j) x + ∑ i, (b i x : ℂ) * tavg (wx i) x +
        (c x : ℂ) * tavg w x - (lam : ℂ) * tavg w x = f x := by
  have hpt := ae_ae_of_ae_Q0 hΩm (hwt.and heq)
  have iw := ae_integrable_slice hp1 hΩm hΩ hw.1
  have iwx := fun i => ae_integrable_slice hp1 hΩm hΩ (hw.2.2.1 i)
  have iwxx := fun i j => ae_integrable_slice hp1 hΩm hΩ (hw.2.2.2.1 i j)
  filter_upwards [hpt, iw, ae_all_iff.2 iwx, ae_all_iff.2 fun i => ae_all_iff.2 (iwxx i)]
    with x hx hiw hiwx hiwxx
  set y := WithLp.ofLp x
  have hy : WithLp.toLp 2 y = x := rfl
  clear_value y
  set E : ℝ → ℂ := fun t => (Real.exp t : ℂ) with hE
  clear_value E
  have hiw' : Integrable (fun t => E t * w (t, y)) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [hE]; exact hiw
  have hiwx' : ∀ i, Integrable (fun t => E t * wx i (t, y))
      (volume.restrict (Ioo (0 : ℝ) 1)) := fun i => by
    rw [hE]; exact hiwx i
  have hiwxx' : ∀ i j, Integrable (fun t => E t * wxx i j (t, y))
      (volume.restrict (Ioo (0 : ℝ) 1)) := fun i j => by
    rw [hE]; exact hiwxx i j
  -- the pointwise identity, a.e. in `t`
  have hpt' : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ∑ i, ∑ j, (a x i j : ℂ) * (E t * wxx i j (t, y)) +
        ∑ i, (b i x : ℂ) * (E t * wx i (t, y)) + (c x : ℂ) * (E t * w (t, y)) -
        (lam : ℂ) * (E t * w (t, y)) = E t * expLift (fun y => f (WithLp.toLp 2 y)) (t, y) := by
    filter_upwards [hx] with t ⟨ht1, ht2⟩
    simp only [opP, Pi.neg_apply, hy] at ht1 ht2
    rw [ht1] at ht2
    have s1 : ∑ i, ∑ j, (a x i j : ℂ) * (E t * wxx i j (t, y)) =
        E t * ∑ i, ∑ j, (a x i j : ℂ) * wxx i j (t, y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have s2 : ∑ i, (b i x : ℂ) * (E t * wx i (t, y)) =
        E t * ∑ i, (b i x : ℂ) * wx i (t, y) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [s1, s2, ← ht2]
    push_cast
    ring
  have hI := integral_congr_ae hpt'
  have hf : ∫ t in Ioo (0 : ℝ) 1, E t * expLift (fun y => f (WithLp.toLp 2 y)) (t, y) = f x := by
    simp only [hE]
    rw [← hy]
    exact integral_Ioo01_exp_mul_expLift (fun y => f (WithLp.toLp 2 y)) y
  rw [hf] at hI
  rw [← hI]
  symm
  -- linearity of the integral
  have iA : ∀ i j, Integrable (fun t => (a x i j : ℂ) * (E t * wxx i j (t, y)))
      (volume.restrict (Ioo (0 : ℝ) 1)) := fun i j => (hiwxx' i j).const_mul _
  have iB : ∀ i, Integrable (fun t => (b i x : ℂ) * (E t * wx i (t, y)))
      (volume.restrict (Ioo (0 : ℝ) 1)) := fun i => (hiwx' i).const_mul _
  set μ := volume.restrict (Ioo (0 : ℝ) 1)
  have iS1 : Integrable (fun t => ∑ i, ∑ j, (a x i j : ℂ) * (E t * wxx i j (t, y))) μ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iA i j
  have iS2 : Integrable (fun t => ∑ i, (b i x : ℂ) * (E t * wx i (t, y))) μ :=
    integrable_finsetSum _ fun i _ => iB i
  have iC : Integrable (fun t => (c x : ℂ) * (E t * w (t, y))) μ := hiw'.const_mul _
  have iL : Integrable (fun t => (lam : ℂ) * (E t * w (t, y))) μ := hiw'.const_mul _
  have i12 : Integrable (fun t => ∑ i, ∑ j, (a x i j : ℂ) * (E t * wxx i j (t, y)) +
      ∑ i, (b i x : ℂ) * (E t * wx i (t, y))) μ := iS1.add iS2
  have i123 : Integrable (fun t => ∑ i, ∑ j, (a x i j : ℂ) * (E t * wxx i j (t, y)) +
      ∑ i, (b i x : ℂ) * (E t * wx i (t, y)) + (c x : ℂ) * (E t * w (t, y))) μ := i12.add iC
  rw [integral_sub i123 iL, integral_add i12 iC, integral_add iS1 iS2,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iA i j,
    integral_finsetSum _ fun i _ => iB i, integral_const_mul, integral_const_mul]
  have hin : ∀ i, ∫ t, ∑ j, (a x i j : ℂ) * (E t * wxx i j (t, y)) ∂μ =
      ∑ j, (a x i j : ℂ) * ∫ t, E t * wxx i j (t, y) ∂μ := fun i => by
    rw [integral_finsetSum _ fun j _ => iA i j]
    simp only [integral_const_mul]
  simp only [hin, integral_const_mul]
  simp only [tavg, hE, ← hy]
  rfl

end ReactionDiffusionLib.EllipticOblique.Existence

end
