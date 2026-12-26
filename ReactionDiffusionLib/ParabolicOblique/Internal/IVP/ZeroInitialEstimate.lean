/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.IVP.ZeroInitialUnique

/-!
# The estimate for the forward problem with zero initial value

The `λ`-weighted estimate of the backward problem on `(−T, ∞) × Ω` (shift `μ ≥ 1`), applied to
the reversed and gauged tuple, gives the unweighted estimate on `(0, T) × Ω` with a constant
depending on `T` through `e^{μT}` (Krylov, GSM 96, §2.5, proof of Theorem 2.5.3).

## Main statements

* `zeroInitial_estimate`

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS 2008, §2.5, Definition 2.5.1 and Theorem 2.5.3, pp. 67–70.
-/

public section

namespace ReactionDiffusionLib.ParabolicOblique.IVP

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ} {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin d))} {T μ C : ℝ}

local notation "H₀" => halfSpace d ((0 : ℝ) : WithBot ℝ)
local notation "QR" => parabolicCyl Ω ((-T : ℝ) : WithBot ℝ)
local notation "νR" => volume.restrict (parabolicCyl Ω ((-T : ℝ) : WithBot ℝ))
local notation "νT" => volume.restrict (cylIoo Ω 0 T)
local notation "oE" => ENNReal.ofReal (Real.exp (μ * T))
local notation "oS" => ENNReal.ofReal (Real.sqrt μ)
local notation "oL" => ENNReal.ofReal μ
local notation "oC" => ENNReal.ofReal C

/-- A pointwise bound on `(−T, ∞) × Ω` by the reversed zero extension of `F` gives an `L_p`
bound by the norm of `F` on `(0, T) × Ω`. -/
theorem eLpNorm_le_of_le_indicator_timeRev (hΩ : IsOpen Ω) {E E' : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup E'] {G : ℝ × (Fin d → ℝ) → E}
    (hG : AEStronglyMeasurable G νR) {F : ℝ × (Fin d → ℝ) → E'} {k : ℝ}
    (h : ∀ z, ‖G z‖ ≤ k * ‖(H₀).indicator F (timeRev z)‖) :
    eLpNorm G p νR ≤ ENNReal.ofReal k * eLpNorm F p νT := by
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fun z => (H₀).indicator F (timeRev z)) hG
    (Eventually.of_forall h) p).trans (le_of_eq ?_)
  rw [eLpNorm_comp_timeRev_neg, eLpNorm_halfSpace_indicator hΩ]

/-- **The estimate for the forward problem with zero initial value**, from the `λ`-weighted
estimate of the reversed backward problem on `(−T, ∞) × Ω` with shift `μ ≥ 1`. -/
theorem zeroInitial_estimate (hp1 : 1 ≤ p) (hΩ : IsOpen Ω)
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    (hμ : 1 ≤ μ) {m : ℝ → ℝ} (hm : ContDiff ℝ (⊤ : ℕ∞) m)
    (hC : ∀ s, |m s| ≤ C ∧ |deriv m s| ≤ C)
    (hmR : ∀ s, |s| < T + 1 → m s = Real.exp (μ * s) ∧ deriv m s = μ * Real.exp (μ * s))
    {N₀ : ℝ≥0}
    (hE : BackwardEstimate p Ω (fun z => a (timeRev z)) (fun i z => b i (timeRev z))
      (fun z => c (timeRev z)) (fun i z => β i (timeRev z)) (fun z => γ (timeRev z)) μ
      ((-T : ℝ) : WithBot ℝ) N₀)
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hu : IsW12pZeroInitial p Ω T u ut ux uxx)
    {g gt : ℝ × (Fin d → ℝ) → ℂ} {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hg : IsLiftClassG p (cylIio Ω T) ((H₀).indicator g) ((H₀).indicator gt)
      (fun i => (H₀).indicator (gx i)))
    (hbc : IsW01pZero p (cylIoo Ω 0 T)
      (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z)) :
    eLpNorm ut p νT + eLpNorm (hessNorm uxx) p νT + eLpNorm (gradNorm ux) p νT +
        eLpNorm u p νT ≤
      ((2 * (Real.exp (μ * T)).toNNReal * N₀ * C.toNNReal * (1 + (Real.sqrt μ).toNNReal) + 1 :
          ℝ≥0) : ℝ≥0∞) *
        (eLpNorm (fun z => ut z - (∑ i, ∑ j, (a z i j : ℂ) * uxx i j z +
            ∑ i, (b i z : ℂ) * ux i z + (c z : ℂ) * u z)) p νT +
          eLpNorm (gradNorm gx) p νT + eLpNorm g p νT + eLpNorm gt p νT) := by
  set Φ : ℝ × (Fin d → ℝ) → ℂ := fun z => ut z - (∑ i, ∑ j, (a z i j : ℂ) * uxx i j z +
    ∑ i, (b i z : ℂ) * ux i z + (c z : ℂ) * u z) with hΦdef
  have hK : (((2 * (Real.exp (μ * T)).toNNReal * N₀ * C.toNNReal *
      (1 + (Real.sqrt μ).toNNReal) + 1 : ℝ≥0)) : ℝ≥0∞) = 2 * oE * N₀ * oC * (1 + oS) + 1 := by
    push_cast
    rfl
  rw [hK]
  -- the infinite case
  by_cases hΦinf : eLpNorm Φ p νT = ∞
  · rw [hΦinf, top_add, top_add, top_add,
      ENNReal.mul_top (by simp)]
    exact le_top
  have hΦL : MemLp Φ p νT := lt_top_iff_ne_top.2 hΦinf
  have hRo : IsOpen QR := isOpen_parabolicCyl_coe' hΩ _
  have hRm := hRo.measurableSet
  have hμ0 : 0 < μ := lt_of_lt_of_le one_pos hμ
  -- the reversed tuple and data
  have hv := IsW12pZeroInitial.reverse hΩ hm hC hu
  have hG0 := IsLiftClassG.comp_timeRev hg
  rw [preimage_timeRev_cylIio] at hG0
  have hG := IsLiftClassG.timeMul hRm hm (fun z _ => hC z.1) hG0
  have hbcR := IsW01pZero.reverse_bc hΩ hm hC β γ hbc
  -- names for the norms
  set X1 := eLpNorm (fun z => (m z.1 : ℂ) * -(H₀).indicator ut (timeRev z) +
    ((deriv m z.1 : ℝ) : ℂ) * (H₀).indicator u (timeRev z)) p νR with hX1
  set X2 := eLpNorm (hessNorm fun i j z => (m z.1 : ℂ) * (H₀).indicator (uxx i j) (timeRev z)) p
    νR with hX2
  set X3 := eLpNorm (gradNorm fun i z => (m z.1 : ℂ) * (H₀).indicator (ux i) (timeRev z)) p
    νR with hX3
  set X4 := eLpNorm (fun z => (m z.1 : ℂ) * (H₀).indicator u (timeRev z)) p νR with hX4
  set Y1 := eLpNorm (fun z => ((m z.1 : ℂ) * -(H₀).indicator ut (timeRev z) +
      ((deriv m z.1 : ℝ) : ℂ) * (H₀).indicator u (timeRev z)) +
      ∑ i, ∑ j, (a (timeRev z) i j : ℂ) * ((m z.1 : ℂ) * (H₀).indicator (uxx i j) (timeRev z)) +
      ∑ i, (b i (timeRev z) : ℂ) * ((m z.1 : ℂ) * (H₀).indicator (ux i) (timeRev z)) +
      (c (timeRev z) : ℂ) * ((m z.1 : ℂ) * (H₀).indicator u (timeRev z)) -
      (μ : ℂ) * ((m z.1 : ℂ) * (H₀).indicator u (timeRev z))) p νR with hY1
  set Y2 := eLpNorm (gradNorm fun i z => (m z.1 : ℂ) * (H₀).indicator (gx i) (timeRev z)) p νR
    with hY2
  set Y3 := eLpNorm (fun z => (m z.1 : ℂ) * (H₀).indicator g (timeRev z)) p νR with hY3
  set Y4 := eLpNorm (fun z => (m z.1 : ℂ) * -(H₀).indicator gt (timeRev z) +
    ((deriv m z.1 : ℝ) : ℂ) * (H₀).indicator g (timeRev z)) p νR with hY4
  have hest : X1 + X2 + oS * X3 + oL * X4 ≤
      (N₀ : ℝ≥0∞) * (Y1 + Y2 + oS * Y3 + ENNReal.ofReal (Real.sqrt μ)⁻¹ * Y4) :=
    hE _ _ _ _ hv _ _ _ hG hbcR
  have hs1 : 1 ≤ oS := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_sqrt.2 hμ)
  have hl1 : 1 ≤ oL := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hμ
  have hsinv : ENNReal.ofReal (Real.sqrt μ)⁻¹ ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hμ))
  -- pointwise relations on `(0, T) × Ω`
  have hrel : ∀ z ∈ cylIoo Ω 0 T,
      Real.exp (μ * z.1) ≤ Real.exp (μ * T) ∧
      (Real.exp (μ * z.1) : ℂ) * (Real.exp (μ * -z.1) : ℂ) = 1 ∧
      m (-z.1) = Real.exp (μ * -z.1) ∧
      deriv m (-z.1) = μ * Real.exp (μ * -z.1) ∧ z ∈ H₀ := by
    intro z hzQ
    obtain ⟨hz1, hz2, -⟩ := mem_cylIoo.1 hzQ
    have habs : |-z.1| < T + 1 := by
      rw [abs_neg, abs_of_pos hz1]
      linarith
    obtain ⟨hm1, hm2⟩ := hmR _ habs
    refine ⟨Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hz2.le hμ0.le), ?_, hm1, hm2,
      mem_halfSpace_zero.2 hz1⟩
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    simp
  have hrel' : ∀ z ∈ cylIoo Ω 0 T, ∀ r : ℝ, 0 ≤ r →
      r ≤ Real.exp (μ * T) * (Real.exp (μ * -z.1) * r) := by
    intro z hz r hr
    obtain ⟨hle, hE1, -⟩ := hrel z hz
    have h1 : Real.exp (μ * z.1) * Real.exp (μ * -z.1) = 1 := by exact_mod_cast hE1
    calc r = Real.exp (μ * z.1) * (Real.exp (μ * -z.1) * r) := by
          rw [← mul_assoc, h1, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hle (by positivity)
  have hu1 := hu.1
  have hTm := (isOpen_cylIoo hΩ 0 T).measurableSet
  -- (L4) `‖u‖`
  have hL4 : eLpNorm u p νT ≤ oE * X4 := by
    refine eLpNorm_le_of_timeRev (k := Real.exp (μ * T))
      (G := fun z => (m z.1 : ℂ) * (H₀).indicator u (timeRev z)) hΩ
      hu1.1.aestronglyMeasurable fun z hzQ => ?_
    obtain ⟨-, -, hm1, -, hH⟩ := hrel z hzQ
    simp only [timeRev_timeRev, timeRev_fst, indicator_of_mem hH, hm1, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
    exact hrel' z hzQ _ (norm_nonneg _)
  -- (L2) `‖D²u‖`
  have hL2 : eLpNorm (hessNorm uxx) p νT ≤ oE * X2 := by
    refine eLpNorm_le_of_timeRev (k := Real.exp (μ * T))
      (G := hessNorm fun i j z => (m z.1 : ℂ) * (H₀).indicator (uxx i j) (timeRev z)) hΩ
      (Assembly.aestronglyMeasurable_hessNorm fun i j => (hu1.2.2.2.1 i j).aestronglyMeasurable)
      fun z hzQ => ?_
    obtain ⟨-, -, hm1, -, hH⟩ := hrel z hzQ
    rw [hessNorm_timeMul]
    have e : hessNorm (fun i j z => (H₀).indicator (uxx i j) (timeRev z)) (timeRev z) =
        hessNorm uxx z := by
      simp only [hessNorm, timeRev_timeRev, indicator_of_mem hH]
    rw [e, timeRev_fst, hm1, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp,
      abs_of_nonneg (Assembly.hessNorm_nonneg _ _), abs_mul, Real.abs_exp,
      abs_of_nonneg (Assembly.hessNorm_nonneg _ _)]
    exact hrel' z hzQ _ (Assembly.hessNorm_nonneg _ _)
  -- (L3) `‖Du‖`
  have hL3 : eLpNorm (gradNorm ux) p νT ≤ oE * X3 := by
    refine eLpNorm_le_of_timeRev (k := Real.exp (μ * T))
      (G := gradNorm fun i z => (m z.1 : ℂ) * (H₀).indicator (ux i) (timeRev z)) hΩ
      (Assembly.aestronglyMeasurable_gradNorm fun i => (hu1.2.2.1 i).aestronglyMeasurable)
      fun z hzQ => ?_
    obtain ⟨-, -, hm1, -, hH⟩ := hrel z hzQ
    rw [gradNorm_timeMul]
    have e : gradNorm (fun i z => (H₀).indicator (ux i) (timeRev z)) (timeRev z) =
        gradNorm ux z := by
      simp only [gradNorm, timeRev_timeRev, indicator_of_mem hH]
    rw [e, timeRev_fst, hm1, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp,
      abs_of_nonneg (Assembly.gradNorm_nonneg _ _), abs_mul, Real.abs_exp,
      abs_of_nonneg (Assembly.gradNorm_nonneg _ _)]
    exact hrel' z hzQ _ (Assembly.gradNorm_nonneg _ _)
  -- (L1) `‖u_t‖`
  have hvL := hv.1
  have hvtL := hv.2.1
  have hL1 : eLpNorm ut p νT ≤ oE * (oL * X4 + X1) := by
    refine (eLpNorm_le_of_timeRev (k := Real.exp (μ * T))
      (G := fun y => μ * ‖(m y.1 : ℂ) * (H₀).indicator u (timeRev y)‖ +
        ‖(m y.1 : ℂ) * -(H₀).indicator ut (timeRev y) +
          ((deriv m y.1 : ℝ) : ℂ) * (H₀).indicator u (timeRev y)‖) hΩ
      hu1.2.1.aestronglyMeasurable fun z hzQ => ?_).trans ?_
    · obtain ⟨hle, hE1, hm1, hm2, hH⟩ := hrel z hzQ
      simp only [timeRev_timeRev, timeRev_fst, indicator_of_mem hH, hm1, hm2]
      have hut : ut z = (μ : ℂ) * ((Real.exp (μ * z.1) : ℂ) *
          ((Real.exp (μ * -z.1) : ℂ) * u z)) -
          (Real.exp (μ * z.1) : ℂ) * ((Real.exp (μ * -z.1) : ℂ) * -ut z +
            ((μ * Real.exp (μ * -z.1) : ℝ) : ℂ) * u z) := by
        simp only [Complex.ofReal_mul]
        linear_combination (-(ut z)) * hE1
      have hnn : 0 ≤ μ * ‖(Real.exp (μ * -z.1) : ℂ) * u z‖ +
          ‖(Real.exp (μ * -z.1) : ℂ) * -ut z + ((μ * Real.exp (μ * -z.1) : ℝ) : ℂ) * u z‖ :=
        add_nonneg (mul_nonneg hμ0.le (norm_nonneg _)) (norm_nonneg _)
      have hnorm : ‖ut z‖ ≤ Real.exp (μ * z.1) * (μ * ‖(Real.exp (μ * -z.1) : ℂ) * u z‖ +
          ‖(Real.exp (μ * -z.1) : ℂ) * -ut z + ((μ * Real.exp (μ * -z.1) : ℝ) : ℂ) * u z‖) := by
        conv_lhs => rw [hut]
        refine (norm_sub_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp,
          abs_of_pos hμ0]
        ring
      refine hnorm.trans ?_
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_right hle hnn
    · gcongr
      refine (eLpNorm_add_le
        (f := fun y => μ * ‖(m y.1 : ℂ) * (H₀).indicator u (timeRev y)‖)
        (g := fun y => ‖(m y.1 : ℂ) * -(H₀).indicator ut (timeRev y) +
          ((deriv m y.1 : ℝ) : ℂ) * (H₀).indicator u (timeRev y)‖) hp1).trans ?_
      refine add_le_add ?_ (le_of_eq (eLpNorm_norm _ hvtL.aestronglyMeasurable))
      · refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
          (g := fun z => (m z.1 : ℂ) * (H₀).indicator u (timeRev z))
          (hvL.aestronglyMeasurable.norm.const_mul μ) (Eventually.of_forall fun y => ?_)
          p).trans (le_of_eq rfl)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hμ0, abs_norm]
  -- the left-hand side
  have hLHS : eLpNorm ut p νT + eLpNorm (hessNorm uxx) p νT + eLpNorm (gradNorm ux) p νT +
      eLpNorm u p νT ≤ oE * (2 * (X1 + X2 + oS * X3 + oL * X4)) := by
    calc _ ≤ oE * (oL * X4 + X1) + oE * X2 + oE * X3 + oE * X4 := by gcongr
      _ ≤ oE * (oL * X4 + X1) + oE * X2 + oE * (oS * X3) + oE * (oL * X4) := by
          gcongr
          · exact le_mul_of_one_le_left (by positivity) hs1
          · exact le_mul_of_one_le_left (by positivity) hl1
      _ = oE * ((X1 + X2 + oS * X3 + oL * X4) + oL * X4) := by ring
      _ ≤ oE * ((X1 + X2 + oS * X3 + oL * X4) + (X1 + X2 + oS * X3 + oL * X4)) := by
          gcongr
          exact le_add_self
      _ = oE * (2 * (X1 + X2 + oS * X3 + oL * X4)) := by ring
  -- the right-hand side
  have hmc := hm.continuous
  have hdc : Continuous (deriv m) := hm.continuous_deriv (by simp)
  have hgR := memLp_comp_timeRev_neg hg.1
  have hgtR := memLp_comp_timeRev_neg hg.2.1
  have hΦR := memLp_comp_timeRev_neg (memLp_halfSpace_indicator hΩ hΦL)
  -- (R1) the operator
  have hY1eq : Y1 = eLpNorm (fun z => -((m z.1 : ℂ) * (H₀).indicator Φ (timeRev z))) p νR :=
    eLpNorm_congr_ae ((ae_restrict_iff' hRm).2 (Eventually.of_forall fun z hz =>
      reverse_op_eq (by linarith) hmR a b c (mem_parabolicCyl_coe.1 hz).1))
  have hR1 : Y1 ≤ oC * eLpNorm Φ p νT := by
    rw [hY1eq]
    refine eLpNorm_le_of_le_indicator_timeRev hΩ
      (memLp_timeMul hRm hmc (fun z _ => (hC z.1).1) hΦR).aestronglyMeasurable.neg
      fun z => ?_
    rw [Pi.neg_apply, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC z.1).1 (norm_nonneg _)
  -- (R2) the gradient of the datum
  have hR2 : Y2 ≤ oC * eLpNorm (gradNorm gx) p νT := by
    rw [hY2]
    refine eLpNorm_le_of_le_indicator_timeRev hΩ
      (Assembly.aestronglyMeasurable_gradNorm fun i => (hG.2.2.1 i).aestronglyMeasurable)
      fun z => ?_
    have e : gradNorm (fun i z => (H₀).indicator (gx i) (timeRev z)) z =
        (H₀).indicator (gradNorm gx) (timeRev z) := gradNorm_indicator H₀ gx (timeRev z)
    rw [gradNorm_timeMul, e, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_abs]
    exact mul_le_mul_of_nonneg_right (hC z.1).1 (abs_nonneg _)
  -- (R3) the datum
  have hR3 : Y3 ≤ oC * eLpNorm g p νT := by
    rw [hY3]
    refine eLpNorm_le_of_le_indicator_timeRev hΩ
      (memLp_timeMul hRm hmc (fun z _ => (hC z.1).1) hgR).aestronglyMeasurable fun z => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC z.1).1 (norm_nonneg _)
  -- (R4) the time derivative of the datum
  have hR4 : Y4 ≤ oC * eLpNorm gt p νT + oC * eLpNorm g p νT := by
    rw [hY4]
    refine (eLpNorm_add_le (f := fun z => (m z.1 : ℂ) * -(H₀).indicator gt (timeRev z))
      (g := fun z => ((deriv m z.1 : ℝ) : ℂ) * (H₀).indicator g (timeRev z)) hp1).trans ?_
    gcongr
    · refine eLpNorm_le_of_le_indicator_timeRev hΩ
        (memLp_timeMul hRm hmc (fun z _ => (hC z.1).1) hgtR.neg).aestronglyMeasurable
        fun z => ?_
      rw [norm_mul, Pi.neg_apply, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hC z.1).1 (norm_nonneg _)
    · refine eLpNorm_le_of_le_indicator_timeRev hΩ
        (memLp_timeMul hRm hdc (fun z _ => (hC z.1).2) hgR).aestronglyMeasurable fun z => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hC z.1).2 (norm_nonneg _)
  -- assembly
  set R := eLpNorm Φ p νT + eLpNorm (gradNorm gx) p νT + eLpNorm g p νT + eLpNorm gt p νT
    with hRdef
  have hSR : Y1 + Y2 + oS * Y3 + ENNReal.ofReal (Real.sqrt μ)⁻¹ * Y4 ≤ oC * (1 + oS) * R := by
    calc _ ≤ oC * eLpNorm Φ p νT + oC * eLpNorm (gradNorm gx) p νT +
          oS * (oC * eLpNorm g p νT) + 1 * (oC * eLpNorm gt p νT + oC * eLpNorm g p νT) := by
          gcongr
      _ ≤ (oC * eLpNorm Φ p νT + oC * eLpNorm (gradNorm gx) p νT +
            oS * (oC * eLpNorm g p νT) + 1 * (oC * eLpNorm gt p νT + oC * eLpNorm g p νT)) +
          (oS * oC * eLpNorm Φ p νT + oS * oC * eLpNorm (gradNorm gx) p νT +
            oS * oC * eLpNorm gt p νT) := le_self_add
      _ = oC * (1 + oS) * R := by
          rw [hRdef]
          ring
  calc _ ≤ oE * (2 * (X1 + X2 + oS * X3 + oL * X4)) := hLHS
    _ ≤ oE * (2 * ((N₀ : ℝ≥0∞) * (oC * (1 + oS) * R))) := by
        gcongr
        exact hest.trans (mul_le_mul_of_nonneg_left hSR (by positivity))
    _ = (2 * oE * N₀ * oC * (1 + oS)) * R := by ring
    _ ≤ (2 * oE * N₀ * oC * (1 + oS) + 1) * R := by
        gcongr
        exact le_self_add

end ReactionDiffusionLib.ParabolicOblique.IVP

end
