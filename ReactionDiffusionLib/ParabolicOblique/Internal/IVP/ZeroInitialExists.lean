/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.IVP.Backward

/-!
# Existence for the forward problem with zero initial value

Krylov's construction (GSM 96, §2.5, proof of Theorem 2.5.3), on `(0, T) × Ω` with the
oblique/Robin condition: extend `f` and `g` by zero to `t ≤ 0`, reverse time and gauge by `m`
(`m(s) = e^{μs}` for `|s| < T + 1`), solve the backward problem on `(−T, ∞) × Ω` with shift `μ`,
show by uniqueness on `(0, ∞) × Ω` that the solution `v` and its Sobolev derivatives vanish
there, and set `u(t, x) = e^{μt} v(−t, x)`.

## Main statements

* `exists_zeroInitial`

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS 2008, §2.5, Definition 2.5.1 and Theorem 2.5.3, pp. 67–70.
-/

public section

namespace ReactionDiffusionLib.ParabolicOblique.IVP

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The hyperplane `{t = 0}` is a null set. -/
theorem volume_fst_eq_zero : volume {z : ℝ × (Fin d → ℝ) | z.1 = 0} = 0 := by
  have e : {z : ℝ × (Fin d → ℝ) | z.1 = 0} = ({0} : Set ℝ) ×ˢ (univ : Set (Fin d → ℝ)) := by
    ext z
    simp
  rw [e, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

section Exists

variable {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}

local notation "H₀" => halfSpace d ((0 : ℝ) : WithBot ℝ)
local notation "QR" => parabolicCyl Ω ((-T : ℝ) : WithBot ℝ)
local notation "QP" => parabolicCyl Ω ((0 : ℝ) : WithBot ℝ)

/-- **Existence for the forward problem with zero initial value**, from unique solvability of
the reversed backward problem on `(−T, ∞) × Ω` and on `(0, ∞) × Ω`. -/
theorem exists_zeroInitial (hp1 : 1 ≤ p) (hpt : p ≠ ∞) (hΩ : IsOpen Ω) (hT : 0 < T)
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    {μ : ℝ} (hμ : 0 < μ) {m : ℝ → ℝ} (hm : ContDiff ℝ (⊤ : ℕ∞) m) {C : ℝ}
    (hC : ∀ s, |m s| ≤ C ∧ |deriv m s| ≤ C)
    (hmR : ∀ s, |s| < T + 1 → m s = Real.exp (μ * s) ∧ deriv m s = μ * Real.exp (μ * s))
    (hS : BackwardSolvable p Ω (fun z => a (timeRev z)) (fun i z => b i (timeRev z))
      (fun z => c (timeRev z)) (fun i z => β i (timeRev z)) (fun z => γ (timeRev z)) μ
      ((-T : ℝ) : WithBot ℝ))
    (hS0 : BackwardSolvable p Ω (fun z => a (timeRev z)) (fun i z => b i (timeRev z))
      (fun z => c (timeRev z)) (fun i z => β i (timeRev z)) (fun z => γ (timeRev z)) μ
      ((0 : ℝ) : WithBot ℝ))
    {f : ℝ × (Fin d → ℝ) → ℂ} (hf : MemLp f p (volume.restrict (cylIoo Ω 0 T)))
    {g gt : ℝ × (Fin d → ℝ) → ℂ} {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hg : IsLiftClassG p (cylIio Ω T) ((H₀).indicator g) ((H₀).indicator gt)
      (fun i => (H₀).indicator (gx i))) :
    ∃ u ut ux uxx, IsW12pZeroInitial p Ω T u ut ux uxx ∧
      (∀ᵐ z ∂(volume.restrict (cylIoo Ω 0 T)),
        ut z = ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z + ∑ i, (b i z : ℂ) * ux i z +
          (c z : ℂ) * u z + f z) ∧
      IsW01pZero p (cylIoo Ω 0 T)
        (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) := by
  have hRo : IsOpen QR := isOpen_parabolicCyl_coe' hΩ _
  have hPo : IsOpen QP := isOpen_parabolicCyl_coe' hΩ _
  have hTo : IsOpen (cylIoo Ω 0 T) := isOpen_cylIoo hΩ 0 T
  have hIo : IsOpen (cylIio Ω T) := isOpen_cylIio hΩ T
  have hPR : QP ⊆ QR := fun z hz => by
    rw [mem_parabolicCyl_coe] at hz ⊢
    exact ⟨by linarith [hz.1], hz.2⟩
  have hnotH : ∀ z ∈ QP, timeRev z ∉ H₀ := fun z hz h' => by
    have h1 := mem_halfSpace_zero.1 h'
    have h2 := (mem_parabolicCyl_coe.1 hz).1
    simp only [timeRev_fst] at h1
    linarith
  -- the reversed data
  set F : ℝ × (Fin d → ℝ) → ℂ := fun z => -((m z.1 : ℂ) * (H₀).indicator f (timeRev z))
    with hFdef
  have hF : MemLp F p (volume.restrict QR) :=
    (memLp_timeMul hRo.measurableSet hm.continuous (fun z _ => (hC z.1).1)
      (memLp_comp_timeRev_neg (memLp_halfSpace_indicator hΩ hf))).neg
  have hG0 := IsLiftClassG.comp_timeRev hg
  rw [preimage_timeRev_cylIio] at hG0
  have hG := IsLiftClassG.timeMul hRo.measurableSet hm (fun z _ => hC z.1) hG0
  obtain ⟨v, vt, vx, vxx, hv, hveq, hvbc, -⟩ := hS F hF _ _ _ hG
  -- `v` vanishes on `(0, ∞) × Ω`
  have hF0 : ∀ z ∈ QP, F z = 0 := fun z hz => by
    simp only [hFdef, indicator_of_notMem (hnotH z hz)]
    simp
  obtain ⟨w, wt, wx, wxx, -, -, -, hwu⟩ :=
    hS0 F (hF.mono_measure (Measure.restrict_mono hPR le_rfl)) _ _ _
    (IsLiftClassG.restrict_subset hG hPR)
  have hbc0 := hvbc.restrict_time hp1 hpt 0
  rw [parabolicCyl_neg_inter_pos Ω hT.le] at hbc0
  have hvw := hwu v vt vx vxx (hv.mono hPR) (ae_restrict_of_ae_restrict_of_subset hPR hveq) hbc0
  have h0w : (0 : ℝ × (Fin d → ℝ) → ℂ) =ᵐ[volume.restrict QP] w := by
    refine hwu 0 0 0 0 (IsW12pSobolev.zero p _) ?_ ?_
    · refine (ae_restrict_iff' hPo.measurableSet).2 (Eventually.of_forall fun z hz => ?_)
      simp [hF0 z hz]
    · refine IsW01pZero.congr_on hPo.measurableSet (isW01pZero_zero' p _) fun z hz => ?_
      simp only [indicator_of_notMem (hnotH z hz)]
      simp
  have hv00 : v =ᵐ[volume.restrict QP] 0 := hvw.trans h0w.symm
  have hv0' : IsW12pSobolev p QP 0 vt vx vxx :=
    (hv.mono hPR).congr_ae hv00 (ae_eq_refl _) (fun _ => ae_eq_refl _)
      (fun _ _ => ae_eq_refl _)
  obtain ⟨hvt0, hvx0, hvxx0⟩ := hv0'.ae_eq hp1 hPo (IsW12pSobolev.zero p _)
  have hP : ∀ᵐ z ∂(volume.restrict QP), v z = 0 ∧ vt z = 0 ∧ (∀ i, vx i z = 0) ∧
      ∀ i j, vxx i j z = 0 := by
    filter_upwards [hv00, hvt0, ae_all_iff.2 hvx0, ae_all_iff.2 fun i => ae_all_iff.2 (hvxx0 i)]
      with z h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  -- the forward solution
  have hvR := IsW12pSobolev.comp_timeRev hv
  rw [preimage_timeRev_parabolicCyl_neg] at hvR
  have hCe : ∀ z ∈ cylIio Ω T, |Real.exp (μ * z.1)| ≤ (1 + μ) * Real.exp (μ * T) ∧
      |deriv (fun t : ℝ => Real.exp (μ * t)) z.1| ≤ (1 + μ) * Real.exp (μ * T) := by
    intro z hz
    have hzT := (mem_cylIio.1 hz).1
    have hle : Real.exp (μ * z.1) ≤ Real.exp (μ * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hzT.le hμ.le)
    have hpos := Real.exp_pos (μ * z.1)
    rw [deriv_expGauge, abs_of_pos hpos, abs_of_pos (by positivity)]
    constructor <;> nlinarith
  have hU : IsW12pSobolev p (cylIio Ω T) (fun z => (Real.exp (μ * z.1) : ℂ) * v (timeRev z))
      (fun z => (Real.exp (μ * z.1) : ℂ) * -vt (timeRev z) +
        ((μ * Real.exp (μ * z.1) : ℝ) : ℂ) * v (timeRev z))
      (fun i z => (Real.exp (μ * z.1) : ℂ) * vx i (timeRev z))
      (fun i j z => (Real.exp (μ * z.1) : ℂ) * vxx i j (timeRev z)) := by
    have h := IsW12pSobolev.timeMul hIo.measurableSet (contDiff_expGauge μ) hCe hvR
    simpa only [deriv_expGauge] using h
  have hPR' := ae_comp_timeRev hP
  rw [ae_restrict_iff' (hPo.measurableSet.preimage measurable_timeRev)] at hPR'
  have hnull : ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))), z ∉ {z : ℝ × (Fin d → ℝ) | z.1 = 0} :=
    measure_eq_zero_iff_ae_notMem.1 volume_fst_eq_zero
  have hvan : ∀ᵐ z ∂(volume.restrict (cylIio Ω T)), z ∉ H₀ →
      (Real.exp (μ * z.1) : ℂ) * v (timeRev z) = 0 ∧
      (Real.exp (μ * z.1) : ℂ) * -vt (timeRev z) +
        ((μ * Real.exp (μ * z.1) : ℝ) : ℂ) * v (timeRev z) = 0 ∧
      (∀ i, (Real.exp (μ * z.1) : ℂ) * vx i (timeRev z) = 0) ∧
      ∀ i j, (Real.exp (μ * z.1) : ℂ) * vxx i j (timeRev z) = 0 := by
    refine (ae_restrict_iff' hIo.measurableSet).2 ?_
    filter_upwards [hPR', hnull] with z hz hz0 hzI hzH
    have h1 : z.1 ≤ 0 := not_lt.1 fun h' => hzH (mem_halfSpace_zero.2 h')
    have h2 : z.1 ≠ 0 := hz0
    have hmem : timeRev z ∈ QP := by
      rw [mem_parabolicCyl_coe]
      exact ⟨by simp only [timeRev_fst]; exact neg_pos.2 (lt_of_le_of_ne h1 h2),
        (mem_cylIio.1 hzI).2⟩
    obtain ⟨e1, e2, e3, e4⟩ := hz hmem
    exact ⟨by simp [e1], by simp [e1, e2], fun i => by simp [e3 i], fun i j => by simp [e4 i j]⟩
  have hInd := IsW12pSobolev.indicator_of_ae_zero hU hvan
  have hHT : cylIoo Ω 0 T ⊆ H₀ := fun z hz => mem_halfSpace_zero.2 (mem_cylIoo.1 hz).1
  refine ⟨_, _, _, _, And.intro (IsW12pSobolev.of_indicator hTo.measurableSet
    (cylIoo_subset_cylIio Ω 0 T) hHT hInd) hInd, ?_, ?_⟩
  · -- the equation
    have heqR := ae_comp_timeRev hveq
    rw [preimage_timeRev_parabolicCyl_neg] at heqR
    have heqT := ae_restrict_of_ae_restrict_of_subset (cylIoo_subset_cylIio Ω 0 T) heqR
    filter_upwards [heqT, ae_restrict_mem hTo.measurableSet] with z hz hzQ
    obtain ⟨hz1, hz2, -⟩ := mem_cylIoo.1 hzQ
    have habs : |-z.1| < T + 1 := by
      rw [abs_neg, abs_of_pos hz1]
      linarith
    obtain ⟨hm1, -⟩ := hmR _ habs
    simp only [timeRev_timeRev, hFdef, timeRev_fst, indicator_of_mem (hHT hzQ), hm1] at hz
    have hE : (Real.exp (μ * z.1) : ℂ) * (Real.exp (μ * -z.1) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      simp
    simp only [sum_mul_left_eq]
    simp only [← Finset.mul_sum, Complex.ofReal_mul]
    linear_combination (-(Real.exp (μ * z.1) : ℂ)) * hz + f z * hE
  · -- the boundary condition
    have hb1 := IsW01pZero.comp_timeRev (IsW01pZero.restrict_lt hp1 hpt 0 hvbc)
    rw [preimage_timeRev_parabolicCyl_neg_inter] at hb1
    have hR : ∀ z ∈ cylIoo Ω 0 T, |z.1| ≤ T := fun z hz => by
      obtain ⟨h1, h2, -⟩ := mem_cylIoo.1 hz
      rw [abs_of_pos h1]
      exact h2.le
    have hb2 := IsW01pZero.expGauge hTo.measurableSet hR μ hb1
    refine IsW01pZero.congr_on hTo.measurableSet hb2 fun z hzQ => ?_
    obtain ⟨hz1, hz2, -⟩ := mem_cylIoo.1 hzQ
    have habs : |-z.1| < T + 1 := by
      rw [abs_neg, abs_of_pos hz1]
      linarith
    obtain ⟨hm1, -⟩ := hmR _ habs
    have hE : (Real.exp (μ * z.1) : ℂ) * (Real.exp (μ * -z.1) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      simp
    simp only [timeRev_timeRev, timeRev_fst, indicator_of_mem (hHT hzQ), hm1,
      sum_mul_left_eq]
    linear_combination (-(g z)) * hE

end Exists

end ReactionDiffusionLib.ParabolicOblique.IVP

end
