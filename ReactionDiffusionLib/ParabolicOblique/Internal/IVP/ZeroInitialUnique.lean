/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.IVP.Backward

/-!
# Uniqueness for the forward problem with zero initial value

A forward solution with zero initial value, zero right-hand side and zero boundary datum
vanishes: extended by zero to `t ≤ 0`, reversed in time and gauged, it solves the homogeneous
backward problem on `(−T, ∞) × Ω`, whose solution is unique (Krylov, GSM 96, §2.5, proof of
Theorem 2.5.3).

## Main statements

* `zeroInitial_eq_zero`

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS 2008, §2.5, Definition 2.5.1 and Theorem 2.5.3, pp. 67–70.
-/

public section

namespace ReactionDiffusionLib.ParabolicOblique.IVP

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ} {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}

local notation "H₀" => halfSpace d ((0 : ℝ) : WithBot ℝ)
local notation "QR" => parabolicCyl Ω ((-T : ℝ) : WithBot ℝ)

theorem mem_parabolicCyl_neg_iff {z : ℝ × (Fin d → ℝ)} : z ∈ QR ↔ timeRev z ∈ cylIio Ω T := by
  rw [← preimage_timeRev_cylIio]
  rfl

theorem preimage_timeRev_cylIoo_subset : timeRev ⁻¹' cylIoo Ω 0 T ⊆ QR := by
  rw [preimage_timeRev_cylIoo_zero]
  intro z hz
  rw [mem_cylIoo] at hz
  exact mem_parabolicCyl_coe.2 ⟨hz.1, hz.2.2⟩

/-- The zero extension of `Φ` at `ρz` vanishes a.e. on `(−T, ∞) × Ω` when `Φ = 0` a.e. on
`(0, T) × Ω`. -/
theorem ae_indicator_timeRev_eq_zero (hΩ : IsOpen Ω) {Φ : ℝ × (Fin d → ℝ) → ℂ}
    (h : ∀ᵐ z ∂(volume.restrict (cylIoo Ω 0 T)), Φ z = 0) :
    ∀ᵐ z ∂(volume.restrict QR), (H₀).indicator Φ (timeRev z) = 0 := by
  have h1 := ae_comp_timeRev h
  rw [ae_restrict_iff' ((isOpen_cylIoo hΩ 0 T).measurableSet.preimage measurable_timeRev)]
    at h1
  refine (ae_restrict_iff' (isOpen_parabolicCyl_coe' hΩ _).measurableSet).2 ?_
  filter_upwards [h1] with z hz hzR
  by_cases hH : timeRev z ∈ H₀
  · rw [indicator_of_mem hH]
    exact hz (show timeRev z ∈ cylIoo Ω 0 T by
      rw [← halfSpace_inter_cylIio]
      exact ⟨hH, mem_parabolicCyl_neg_iff.1 hzR⟩)
  · rw [indicator_of_notMem hH]

/-- **Uniqueness for the forward problem with zero initial value.** If `w` has zero initial
value, `w_t = Aw` a.e. in `(0, T) × Ω` and `Bw ∈ W̊^{0,1}_p((0, T) × Ω)`, then `w = 0` a.e. in
`(0, T) × Ω`; from unique solvability of the reversed backward problem on `(−T, ∞) × Ω`. -/
theorem zeroInitial_eq_zero (hΩ : IsOpen Ω)
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    {μ : ℝ} {m : ℝ → ℝ} (hm : ContDiff ℝ (⊤ : ℕ∞) m) {C : ℝ}
    (hC : ∀ s, |m s| ≤ C ∧ |deriv m s| ≤ C)
    (hmR : ∀ s, |s| < T + 1 → m s = Real.exp (μ * s) ∧ deriv m s = μ * Real.exp (μ * s))
    (hS : BackwardSolvable p Ω (fun z => a (timeRev z)) (fun i z => b i (timeRev z))
      (fun z => c (timeRev z)) (fun i z => β i (timeRev z)) (fun z => γ (timeRev z)) μ
      ((-T : ℝ) : WithBot ℝ))
    {w wt : ℝ × (Fin d → ℝ) → ℂ} {wx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {wxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hw : IsW12pZeroInitial p Ω T w wt wx wxx)
    (heq : ∀ᵐ z ∂(volume.restrict (cylIoo Ω 0 T)),
      wt z = ∑ i, ∑ j, (a z i j : ℂ) * wxx i j z + ∑ i, (b i z : ℂ) * wx i z + (c z : ℂ) * w z)
    (hbc : IsW01pZero p (cylIoo Ω 0 T)
      (fun z => ∑ i, (β i z : ℂ) * wx i z + (γ z : ℂ) * w z)) :
    w =ᵐ[volume.restrict (cylIoo Ω 0 T)] 0 := by
  have hRo : IsOpen QR := isOpen_parabolicCyl_coe' hΩ _
  have hTo : IsOpen (cylIoo Ω 0 T) := isOpen_cylIoo hΩ 0 T
  have hv := IsW12pZeroInitial.reverse hΩ hm hC hw
  have hbc0 : IsW01pZero p (cylIoo Ω 0 T)
      (fun z => ∑ i, (β i z : ℂ) * wx i z + (γ z : ℂ) * w z -
        (0 : ℝ × (Fin d → ℝ) → ℂ) z) :=
    IsW01pZero.congr_on hTo.measurableSet hbc fun z _ => by simp
  have hbcR := IsW01pZero.reverse_bc hΩ hm hC β γ hbc0
  have hΦ : ∀ᵐ z ∂(volume.restrict (cylIoo Ω 0 T)),
      (fun y => wt y - (∑ i, ∑ j, (a y i j : ℂ) * wxx i j y + ∑ i, (b i y : ℂ) * wx i y +
        (c y : ℂ) * w y)) z = 0 := by
    filter_upwards [heq] with z hz
    simp [hz]
  have hΦR := ae_indicator_timeRev_eq_zero hΩ hΦ
  obtain ⟨v0, -, -, -, -, -, -, hu0⟩ := hS 0 MemLp.zero 0 0 0 (isLiftClassG_zero' p _)
  have h1 := hu0 _ _ _ _ hv (by
    filter_upwards [hΦR, ae_restrict_mem hRo.measurableSet] with z hz hzR
    have hz1 : -T < z.1 := (mem_parabolicCyl_coe.1 hzR).1
    refine (reverse_op_eq (by linarith) hmR a b c hz1).trans ?_
    rw [hz, mul_zero, neg_zero]
    rfl) (IsW01pZero.congr_on hRo.measurableSet hbcR fun z _ => by simp)
  have h2 := hu0 0 0 0 0 (IsW12pSobolev.zero p _) (by
    refine Eventually.of_forall fun z => ?_
    simp) (IsW01pZero.congr_on hRo.measurableSet (isW01pZero_zero' p _) fun z _ => by simp)
  have hv0 := h1.trans h2.symm
  have h3 := ae_comp_timeRev (ae_restrict_of_ae_restrict_of_subset
    preimage_timeRev_cylIoo_subset hv0)
  rw [preimage_timeRev_preimage_timeRev] at h3
  filter_upwards [h3, ae_restrict_mem hTo.measurableSet] with z hz hzQ
  obtain ⟨hz1, hz2, -⟩ := mem_cylIoo.1 hzQ
  have habs : |-z.1| < T + 1 := by
    rw [abs_neg, abs_of_pos hz1]
    linarith
  obtain ⟨hm1, -⟩ := hmR _ habs
  have hH : z ∈ H₀ := mem_halfSpace_zero.2 hz1
  simp only [timeRev_timeRev, timeRev_fst, indicator_of_mem hH, hm1, Pi.zero_apply] at hz
  exact (mul_eq_zero.1 hz).resolve_left (by exact_mod_cast (Real.exp_pos _).ne')

end ReactionDiffusionLib.ParabolicOblique.IVP

end
