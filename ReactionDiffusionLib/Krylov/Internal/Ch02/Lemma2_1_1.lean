/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.Lemma2_1_1Aux

/-!
# Krylov, Lemma 2.1.1 (p. 46)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 2, §1, p. 46:

"**1. Lemma.** Let `k ≥ 0`, `u ∈ C_0^{1,k+2}(ℝ^{d+1}_T)` satisfy (1) in `ℝ^{d+1}_T`. Then for any
`n ∈ {0, 1, ..., k}`
`‖D^n u_t‖_{L_2(ℝ^{d+1}_T)} + ‖D^n u_xx‖_{L_2(ℝ^{d+1}_T)} + √λ ‖D^n u_x‖_{L_2(ℝ^{d+1}_T)}`
`+ λ ‖D^n u‖_{L_2(ℝ^{d+1}_T)} ≤ N(d, κ, k) ‖D^n f‖_{L_2(ℝ^{d+1}_T)}`."

Here (1) is `u_t + Lu − λu = f` with `L = a^{ij}(t) D_{ij}`, `a` measurable in `t`, symmetric and
`κ`-elliptic (§1, p. 45; Definition 1.4.1), and `λ > 0`. The case `k = 0` (so `n = 0`) is
proved: `u ∈ C_0^{1,2}(ℝ^{d+1}_T)` is bounded and continuous in `ℝ^{d+1}_T` together with
`u_t, u_x, u_xx`, and vanishes for large `|t| + |x|` (p. 46; `IsC12Witness` with a vanishing
condition), and `f = u_t + Lu − λu`.

The proof follows Krylov: Fourier transform in `x`, an estimate for each `ξ`, Parseval's identity.
The estimate for each `ξ` is obtained from the energy identity (`energy_estimate`) instead of the
representation (4).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Real

variable {d : ℕ}

/-- A real time `a₀` below which `ℝ^{d+1}_T` contains only times with `|t| > R`. -/
theorem exists_lower_time (T : WithBot ℝ) (R : ℝ) :
    ∃ a0 : ℝ, Ioi a0 ⊆ halfLine T ∧ ∀ t ∈ halfLine T, t ≤ a0 → R < |t| := by
  induction T with
  | bot =>
    refine ⟨-|R| - 1, fun t _ => by simp [halfLine], fun t _ ht => ?_⟩
    rw [abs_of_neg (by linarith [abs_nonneg R])]
    linarith [le_abs_self R]
  | coe T0 =>
    refine ⟨T0, fun t ht => by simpa [halfLine] using ht, fun t ht h => ?_⟩
    have ht' : T0 < t := by simpa [halfLine] using ht
    exact absurd ht' (not_lt.2 h)

/-- Measurability of `u_t + Lu − λu` on `ℝ^{d+1}_T`. -/
theorem aestronglyMeasurable_parabolic {T : WithBot ℝ} {R κ lam : ℝ}
    {a : ℝ → Matrix (Fin d) (Fin d) ℝ} (ha : IsCh4Coeff κ a) {u ut : ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hu : IsC0On (halfSpace d T) R u)
    (hut : IsC0On (halfSpace d T) R ut) (huxx : ∀ i j, IsC0On (halfSpace d T) R (uxx i j)) :
    AEStronglyMeasurable (modelOp a uxx) (volume.restrict (halfSpace d T)) ∧
    AEStronglyMeasurable (fun z => ut z + modelOp a uxx z - (lam : ℂ) * u z)
      (volume.restrict (halfSpace d T)) := by
  have hms := (isOpen_halfSpace d T).measurableSet
  have haz : ∀ i j, AEMeasurable (fun z : ℝ × (Fin d → ℝ) => a z.1 i j)
      (volume.restrict (halfSpace d T)) := by
    intro i j
    rw [volume_restrict_halfSpace]
    exact ((ha.1 i j).mono_measure Measure.restrict_le_self).comp_fst
  have hL : AEStronglyMeasurable (modelOp a uxx) (volume.restrict (halfSpace d T)) := by
    unfold modelOp
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
    exact (Complex.measurable_ofReal.comp_aemeasurable (haz i j)).aestronglyMeasurable.mul
      ((huxx i j).1.aestronglyMeasurable hms)
  exact ⟨hL, ((hut.1.aestronglyMeasurable hms).add hL).sub
    (aestronglyMeasurable_const.mul (hu.1.aestronglyMeasurable hms))⟩

/-- **The Fourier-side estimate** in the proof of Krylov, Lemma 2.1.1:
`∫ (λ + 4π² κ |ξ|²)² |ũ|² ≤ ‖u_t + Lu − λu‖²_{L_2(ℝ^{d+1}_T)}`. -/
theorem lintegral_symbol_le {κ : ℝ} (hκ : 0 < κ) {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) {lam : ℝ} (hlam : 0 < lam) {T : WithBot ℝ} {R : ℝ}
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hw : IsC12Witness (halfSpace d T) u ut ux uxx)
    (hR : ∀ z ∈ halfSpace d T, R < |z.1| + ‖z.2‖ → u z = 0) :
    ∫⁻ z in halfSpace d T, ENNReal.ofReal ((lam + 4 * π ^ 2 * κ * ∑ i, z.2 i ^ 2) ^ 2) *
        ‖fxs u z‖ₑ ^ 2 ≤
      ∫⁻ z in halfSpace d T, ‖ut z + modelOp a uxx z - (lam : ℂ) * u z‖ₑ ^ 2 := by
  obtain ⟨hu, hut, hux, huxx⟩ := hw.isC0On hR
  have hms := (isOpen_halfSpace d T).measurableSet
  set f : ℝ × (Fin d → ℝ) → ℂ := fun z => ut z + modelOp a uxx z - (lam : ℂ) * u z with hf
  set μ : ℝ × (Fin d → ℝ) → ℝ :=
    fun z => lam + 4 * π ^ 2 * ∑ i, ∑ j, a z.1 i j * z.2 i * z.2 j with hμdef
  -- the time slices of `f`
  have hfs : ∀ t ∈ halfLine T, Continuous (fun x => f (t, x)) ∧
      HasCompactSupport (fun x => f (t, x)) := by
    intro t ht
    refine ⟨?_, HasCompactSupport.intro (isCompact_closedBall 0 R) fun x hx => ?_⟩
    · simp only [f, modelOp]
      exact ((hut.slice_continuous ht).add (continuous_finsetSum _ fun i _ =>
        continuous_finsetSum _ fun j _ => continuous_const.mul
          ((huxx i j).slice_continuous ht))).sub (continuous_const.mul (hu.slice_continuous ht))
    · simp [f, modelOp, hut.slice_eq_zero_of_notMem ht hx,
        fun i j => (huxx i j).slice_eq_zero_of_notMem ht hx, hu.slice_eq_zero_of_notMem ht hx]
  have hint : ∀ {g : ℝ × (Fin d → ℝ) → ℂ}, IsC0On (halfSpace d T) R g →
      ∀ z ∈ halfSpace d T, Integrable (fun x => g (z.1, x) * fourierPhase z.2 x) :=
    fun hg z hz => Continuous.integrable_of_hasCompactSupport
      ((hg.slice_continuous hz).mul (continuous_fourierPhase _))
      (hg.slice_hasCompactSupport hz).mul_right
  -- the Fourier transform of `f`
  have hfx : ∀ z ∈ halfSpace d T, fxs f z = fxs ut z - (μ z : ℂ) * fxs u z := by
    intro z hz
    have hsym : ∀ i j, fxs (uxx i j) z = -((4 * π ^ 2 * z.2 i * z.2 j : ℝ) : ℂ) * fxs u z := by
      intro i j
      rw [fxs_lineDeriv (hux i) (huxx i j) j (hw.2.2.1 i j) hz,
        fxs_lineDeriv hu (hux i) i (hw.2.1 i) hz]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    have hlin : fxs f z = fxs ut z + ∑ i, ∑ j, (a z.1 i j : ℂ) * fxs (uxx i j) z -
        (lam : ℂ) * fxs u z := by
      have e : (fun x => f (z.1, x) * fourierPhase z.2 x) = fun x =>
          (ut (z.1, x) * fourierPhase z.2 x + ∑ i, ∑ j, (a z.1 i j : ℂ) *
            (uxx i j (z.1, x) * fourierPhase z.2 x)) -
          (lam : ℂ) * (u (z.1, x) * fourierPhase z.2 x) := by
        funext x
        simp only [f, modelOp, add_mul, sub_mul, Finset.sum_mul, mul_assoc]
      have hI : Integrable fun x => ∑ i, ∑ j, (a z.1 i j : ℂ) *
          (uxx i j (z.1, x) * fourierPhase z.2 x) :=
        integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
          (hint (huxx i j) z hz).const_mul _
      have h1 : Integrable fun x => ut (z.1, x) * fourierPhase z.2 x + ∑ i, ∑ j,
          (a z.1 i j : ℂ) * (uxx i j (z.1, x) * fourierPhase z.2 x) := (hint hut z hz).add hI
      have h2 : Integrable fun x => (lam : ℂ) * (u (z.1, x) * fourierPhase z.2 x) :=
        (hint hu z hz).const_mul _
      simp only [fxs, fourierX]
      rw [e, integral_sub h1 h2,
        integral_add (hint hut z hz) hI, integral_const_mul, integral_finsetSum _ fun i _ =>
          integrable_finsetSum _ fun j _ => (hint (huxx i j) z hz).const_mul _]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => (hint (huxx i j) z hz).const_mul _]
      exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    have hS : ∑ i, ∑ j, (a z.1 i j : ℂ) * (-((4 * π ^ 2 * z.2 i * z.2 j : ℝ) : ℂ) * fxs u z) =
        -((4 * π ^ 2 * ∑ i, ∑ j, a z.1 i j * z.2 i * z.2 j : ℝ) : ℂ) * fxs u z := by
      have hij : ∀ i j, (a z.1 i j : ℂ) * (-((4 * π ^ 2 * z.2 i * z.2 j : ℝ) : ℂ) * fxs u z) =
          -((4 * π ^ 2 * (a z.1 i j * z.2 i * z.2 j) : ℝ) : ℂ) * fxs u z := by
        intro i j
        push_cast
        ring
      simp_rw [hij, ← Finset.sum_mul, Finset.sum_neg_distrib, ← Complex.ofReal_sum,
        ← Finset.mul_sum]
    rw [hlin]
    simp_rw [hsym]
    rw [hS]
    simp only [μ]
    push_cast
    ring
  -- measurability
  obtain ⟨-, hfm⟩ := aestronglyMeasurable_parabolic (lam := lam) ha hu hut huxx
  have haz : ∀ i j, AEMeasurable (fun z : ℝ × (Fin d → ℝ) => a z.1 i j)
      (volume.restrict (halfSpace d T)) := by
    intro i j
    rw [volume_restrict_halfSpace]
    exact ((ha.1 i j).mono_measure Measure.restrict_le_self).comp_fst
  have hμm : AEMeasurable μ (volume.restrict (halfSpace d T)) := by
    refine aemeasurable_const.add (aemeasurable_const.mul ?_)
    exact Finset.aemeasurable_fun_sum _ fun i _ => Finset.aemeasurable_fun_sum _ fun j _ =>
      ((haz i j).mul (measurable_pi_apply i |>.comp measurable_snd).aemeasurable).mul
        (measurable_pi_apply j |>.comp measurable_snd).aemeasurable
  have hfxm : AEStronglyMeasurable (fxs f) (volume.restrict (halfSpace d T)) := by
    refine AEStronglyMeasurable.congr ?_
      (ae_restrict_of_forall_mem hms fun z hz => (hfx z hz).symm)
    exact (hut.continuousOn_fxs.aestronglyMeasurable hms).sub
      ((Complex.measurable_ofReal.comp_aemeasurable hμm).aestronglyMeasurable.mul
        (hu.continuousOn_fxs.aestronglyMeasurable hms))
  -- the estimate for each `ξ`
  obtain ⟨a0, ha0I, ha0R⟩ := exists_lower_time T R
  set m : (Fin d → ℝ) → ℝ := fun ξ => lam + 4 * π ^ 2 * κ * ∑ i, ξ i ^ 2 with hmdef
  have hmpos : ∀ ξ, 0 < m ξ := fun ξ => by simp only [m]; positivity
  have hmμ : ∀ z : ℝ × (Fin d → ℝ), m z.2 ≤ μ z := fun z => by
    have h := (ha.2.2 z.1 z.2).1
    simp only [m, μ]
    have hp : 0 ≤ 4 * π ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h hp]
  have hU0 : ∀ t ∈ halfLine T, R < |t| → ∀ ξ, fxs u (t, ξ) = 0 := by
    intro t ht htR ξ
    have : ∀ x, u (t, x) = 0 := fun x => hu.2.2 (t, x) ht (by linarith [norm_nonneg x])
    simp [fxs, fourierX, this]
  have hξ : ∀ ξ, ENNReal.ofReal (m ξ ^ 2) * ∫⁻ t in halfLine T, ‖fxs u (t, ξ)‖ₑ ^ 2 ≤
      ∫⁻ t in halfLine T, ‖fxs f (t, ξ)‖ₑ ^ 2 := by
    intro ξ
    have hUb : ∀ t, max (R + 1) (a0 + 1) ≤ t → fxs u (t, ξ) = 0 := by
      intro t ht
      have h1 := le_max_left (R + 1) (a0 + 1)
      have h2 := le_max_right (R + 1) (a0 + 1)
      exact hU0 t (ha0I (show a0 < t by linarith))
        (lt_of_lt_of_le (by linarith) (le_abs_self t)) ξ
    have hE := energy_estimate (a := a0) (b := max (R + 1) (a0 + 1)) (hmpos ξ)
      (U := fun t => fxs u (t, ξ)) (U' := fun t => fxs ut (t, ξ)) (μ := fun t => μ (t, ξ))
      (fun t ht => hasDerivAt_fxs_time hu hut hw.1 (ha0I ht) ξ)
      (hut.continuousOn_fxs.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht => ha0I ht)
      hUb
      (fun t _ => hmμ (t, ξ)) ?_
    · have hR' : ∫⁻ t in Ioi a0, ‖fxs ut (t, ξ) - (μ (t, ξ) : ℂ) * fxs u (t, ξ)‖ₑ ^ 2 ≤
          ∫⁻ t in halfLine T, ‖fxs f (t, ξ)‖ₑ ^ 2 := by
        rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun t => ‖fxs f (t, ξ)‖ₑ ^ 2)
          (fun t ht => by simp only [hfx (t, ξ) (ha0I ht)])]
        exact lintegral_mono_set ha0I
      have hL' : ∫⁻ t in halfLine T, ‖fxs u (t, ξ)‖ₑ ^ 2 ≤
          ∫⁻ t in Ioi a0, ‖fxs u (t, ξ)‖ₑ ^ 2 := by
        rw [← lintegral_indicator (isOpen_halfLine T).measurableSet,
          ← lintegral_indicator measurableSet_Ioi]
        refine lintegral_mono fun t => ?_
        by_cases h2 : t ∈ halfLine T
        · by_cases h1 : t ∈ Ioi a0
          · simp [indicator_of_mem h2, indicator_of_mem h1]
          · simp [indicator_of_mem h2, indicator_of_notMem h1,
              hU0 t h2 (ha0R t h2 (not_lt.1 h1)) ξ]
        · simp [indicator_of_notMem h2]
      calc ENNReal.ofReal (m ξ ^ 2) * ∫⁻ t in halfLine T, ‖fxs u (t, ξ)‖ₑ ^ 2
          ≤ ENNReal.ofReal (m ξ ^ 2) * ∫⁻ t in Ioi a0, ‖fxs u (t, ξ)‖ₑ ^ 2 := by gcongr
        _ ≤ _ := hE.trans hR'
    · refine aemeasurable_const.add (aemeasurable_const.mul ?_)
      exact Finset.aemeasurable_fun_sum _ fun i _ => Finset.aemeasurable_fun_sum _ fun j _ =>
        (((ha.1 i j).mono_measure Measure.restrict_le_self).mul_const _).mul_const _
  -- integrate over `ξ`
  have hm1 : AEMeasurable (fun z : ℝ × (Fin d → ℝ) => ENNReal.ofReal (m z.2 ^ 2) *
      ‖fxs u z‖ₑ ^ 2) (volume.restrict (halfSpace d T)) :=
    (ENNReal.measurable_ofReal.comp (show Continuous fun z : ℝ × (Fin d → ℝ) => m z.2 ^ 2 by
      simp only [m]; fun_prop).measurable).aemeasurable.mul
      hu.aemeasurable_fxs_sq
  have hm2 : AEMeasurable (fun z => ‖fxs f z‖ₑ ^ 2) (volume.restrict (halfSpace d T)) :=
    hfxm.eNorm.pow_const 2
  calc ∫⁻ z in halfSpace d T, ENNReal.ofReal (m z.2 ^ 2) * ‖fxs u z‖ₑ ^ 2
      = ∫⁻ ξ, ∫⁻ t in halfLine T, ENNReal.ofReal (m ξ ^ 2) * ‖fxs u (t, ξ)‖ₑ ^ 2 := by
        rw [volume_restrict_halfSpace] at hm1 ⊢
        exact lintegral_prod_symm _ hm1
    _ ≤ ∫⁻ ξ, ∫⁻ t in halfLine T, ‖fxs f (t, ξ)‖ₑ ^ 2 := lintegral_mono fun ξ => by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact hξ ξ
    _ = ∫⁻ z in halfSpace d T, ‖fxs f z‖ₑ ^ 2 := by
        rw [volume_restrict_halfSpace] at hm2 ⊢
        exact (lintegral_prod_symm _ hm2).symm
    _ = ∫⁻ z in halfSpace d T, ‖f z‖ₑ ^ 2 :=
        lintegral_fxs_sq_eq (hfm.eNorm.pow_const 2) hm2 hfs

/-- The `L_2` estimate of `u`, `u_x`, `u_xx` in Krylov's proof of Lemma 2.1.1 (p. 47):
`λ²‖u‖² ≤ ‖f‖²`, `2κλ Σ_i ‖u_{x^i}‖² ≤ ‖f‖²`, `κ² Σ_{i,j} ‖u_{x^i x^j}‖² ≤ ‖f‖²` (each
dominated by the left-hand side of Krylov's last display on p. 47, up to `4π²` factors absorbed
in the Fourier normalisation). -/
theorem lemma_2_1_1_sq {κ : ℝ} (hκ : 0 < κ) {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) {lam : ℝ} (hlam : 0 < lam) {T : WithBot ℝ} {R : ℝ}
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hw : IsC12Witness (halfSpace d T) u ut ux uxx)
    (hR : ∀ z ∈ halfSpace d T, R < |z.1| + ‖z.2‖ → u z = 0) :
    ENNReal.ofReal (lam ^ 2) * ∫⁻ z in halfSpace d T, ‖u z‖ₑ ^ 2 ≤
        ∫⁻ z in halfSpace d T, ‖ut z + modelOp a uxx z - (lam : ℂ) * u z‖ₑ ^ 2 ∧
      ENNReal.ofReal (2 * lam * κ) * ∑ i, ∫⁻ z in halfSpace d T, ‖ux i z‖ₑ ^ 2 ≤
        ∫⁻ z in halfSpace d T, ‖ut z + modelOp a uxx z - (lam : ℂ) * u z‖ₑ ^ 2 ∧
      ENNReal.ofReal (κ ^ 2) * ∑ p : Fin d × Fin d, ∫⁻ z in halfSpace d T, ‖uxx p.1 p.2 z‖ₑ ^ 2 ≤
        ∫⁻ z in halfSpace d T, ‖ut z + modelOp a uxx z - (lam : ℂ) * u z‖ₑ ^ 2 := by
  obtain ⟨hu, -, hux, huxx⟩ := hw.isC0On hR
  have hkey := lintegral_symbol_le hκ ha hlam hw hR
  have hS0 : ∀ ξ : Fin d → ℝ, 0 ≤ ∑ i, ξ i ^ 2 := fun ξ => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hn : ∀ x : ℝ, ‖(2 * π * Complex.I * x : ℂ)‖ ^ 2 = 4 * π ^ 2 * x ^ 2 := by
    intro x
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    simp only [Complex.norm_ofNat, mul_one, mul_pow, sq_abs]
    ring
  have hsx : ∀ i, ∀ z ∈ halfSpace d T,
      fxs (ux i) z = (2 * π * Complex.I * z.2 i) * fxs u z :=
    fun i z hz => fxs_lineDeriv hu (hux i) i (hw.2.1 i) hz
  have hX : ∀ ξ : Fin d → ℝ, 0 ≤ 4 * π ^ 2 * κ * ∑ i, ξ i ^ 2 := fun ξ => by
    have := hS0 ξ
    positivity
  set M : (Fin d → ℝ) → ℝ := fun ξ => (lam + 4 * π ^ 2 * κ * ∑ i, ξ i ^ 2) ^ 2 with hM
  -- the family `u`
  have hA := family_bound (ι := Unit) (g := fun _ => u) (u := u) (c := lam ^ 2) (M := M)
    (fun _ => hu) (sq_nonneg lam) (fun _ _ => 1) (fun _ z _ => (one_mul _).symm) (fun ξ => by
      simp only [norm_one, one_pow, Finset.univ_unique, Finset.sum_const, Finset.card_singleton,
        one_smul, mul_one, M]
      nlinarith [hX ξ, hlam])
  -- the family `D_i u`
  have hcB : ∀ ξ : Fin d → ℝ, 2 * lam * κ * ∑ i, ‖(2 * π * Complex.I * ξ i : ℂ)‖ ^ 2 ≤ M ξ := by
    intro ξ
    simp only [hn, ← Finset.mul_sum, M]
    nlinarith [hX ξ, hlam, sq_nonneg lam, sq_nonneg (4 * π ^ 2 * κ * ∑ i, ξ i ^ 2)]
  have hB := family_bound (ι := Fin d) (g := ux) (u := u) (c := 2 * lam * κ) (M := M) hux
    (by positivity) (fun i ξ => 2 * π * Complex.I * ξ i) hsx hcB
  -- the family `D_j D_i u`
  have hσC : ∀ p : Fin d × Fin d, ∀ z ∈ halfSpace d T, fxs (uxx p.1 p.2) z =
      ((2 * π * Complex.I * z.2 p.2) * (2 * π * Complex.I * z.2 p.1)) * fxs u z := by
    intro p z hz
    rw [fxs_lineDeriv (hux p.1) (huxx p.1 p.2) p.2 (hw.2.2.1 p.1 p.2) hz, hsx p.1 z hz]
    ring
  have hcC : ∀ ξ : Fin d → ℝ, κ ^ 2 * ∑ p : Fin d × Fin d,
      ‖(2 * π * Complex.I * ξ p.2 : ℂ) * (2 * π * Complex.I * ξ p.1)‖ ^ 2 ≤ M ξ := by
    intro ξ
    have hn2 : ∀ p : Fin d × Fin d,
        ‖(2 * π * Complex.I * ξ p.2 : ℂ) * (2 * π * Complex.I * ξ p.1)‖ ^ 2 =
          (4 * π ^ 2 * ξ p.1 ^ 2) * (4 * π ^ 2 * ξ p.2 ^ 2) := fun p => by
      rw [norm_mul, mul_pow, hn, hn]
      ring
    have h4 : ∑ p : Fin d × Fin d,
        ‖(2 * π * Complex.I * ξ p.2 : ℂ) * (2 * π * Complex.I * ξ p.1)‖ ^ 2 =
          (4 * π ^ 2 * ∑ i, ξ i ^ 2) ^ 2 := by
      rw [Fintype.sum_prod_type, sq, Finset.mul_sum, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hn2 (i, j)
    rw [h4]
    simp only [M]
    nlinarith [hX ξ, hlam, sq_nonneg lam, sq_nonneg (4 * π ^ 2 * κ * ∑ i, ξ i ^ 2)]
  have hC := family_bound (ι := Fin d × Fin d) (g := fun p => uxx p.1 p.2) (u := u)
    (c := κ ^ 2) (M := M) (fun p => huxx p.1 p.2) (sq_nonneg κ)
    (fun p ξ => (2 * π * Complex.I * ξ p.2) * (2 * π * Complex.I * ξ p.1)) hσC hcC
  refine ⟨le_trans ?_ hkey, hB.trans hkey, hC.trans hkey⟩
  simpa using hA

/-- **Krylov, Lemma 2.1.1 (p. 46), case `k = 0`.** Let `κ > 0`. There is `N = N(d, κ)` such that
for every coefficient `a` as in §2.1 (measurable in `t`, symmetric, `κ`-elliptic), every
`λ > 0` and `T ∈ [−∞, ∞)`: if `u ∈ C_0^{1,2}(ℝ^{d+1}_T)` (`u, u_t, u_x, u_xx` bounded and
continuous in `ℝ^{d+1}_T`, `u` vanishing for large `|t| + |x|`) and `f = u_t + Lu − λu`, then
`‖u_t‖ + ‖u_xx‖ + √λ ‖u_x‖ + λ ‖u‖ ≤ N ‖f‖` in `L_2(ℝ^{d+1}_T)`. -/
theorem krylov_lemma_2_1_1_c12 (d : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ N : ℝ≥0, ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a → ∀ lam : ℝ, 0 < lam →
      ∀ (T : WithBot ℝ) (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
        (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
        IsC12Witness (halfSpace d T) u ut ux uxx →
        (∃ R : ℝ, ∀ z ∈ halfSpace d T, R < |z.1| + ‖z.2‖ → u z = 0) →
        eLpNorm ut 2 (volume.restrict (halfSpace d T)) +
            eLpNorm (hessNorm uxx) 2 (volume.restrict (halfSpace d T)) +
            ENNReal.ofReal (Real.sqrt lam) *
              eLpNorm (gradNorm ux) 2 (volume.restrict (halfSpace d T)) +
            ENNReal.ofReal lam * eLpNorm u 2 (volume.restrict (halfSpace d T)) ≤
          (N : ℝ≥0∞) * eLpNorm (fun z => ut z + modelOp a uxx z - (lam : ℂ) * u z) 2
            (volume.restrict (halfSpace d T)) := by
  refine ⟨(3 + κ⁻¹ * d ^ 2 * κ⁻¹ + κ⁻¹ + (Real.sqrt (2 * κ))⁻¹).toNNReal, ?_⟩
  intro a ha lam hlam T u ut ux uxx hw ⟨R, hR⟩
  obtain ⟨h1, h2, h3⟩ := lemma_2_1_1_sq hκ ha hlam hw hR
  obtain ⟨hu, hut, hux, huxx⟩ := hw.isC0On hR
  obtain ⟨hLm, hfm⟩ := aestronglyMeasurable_parabolic (lam := lam) ha hu hut huxx
  have hms := (isOpen_halfSpace d T).measurableSet
  set ν := volume.restrict (halfSpace d T)
  set f : ℝ × (Fin d → ℝ) → ℂ := fun z => ut z + modelOp a uxx z - (lam : ℂ) * u z
  set F := eLpNorm f 2 ν
  have hum : AEStronglyMeasurable u ν := hu.1.aestronglyMeasurable hms
  have hgm : AEStronglyMeasurable (gradNorm ux) ν := by
    refine ContinuousOn.aestronglyMeasurable ?_ hms
    exact Real.continuous_sqrt.comp_continuousOn
      (continuousOn_finsetSum _ fun i _ => (hux i).1.norm.pow 2)
  have hhm : AEStronglyMeasurable (hessNorm uxx) ν := by
    refine ContinuousOn.aestronglyMeasurable ?_ hms
    exact Real.continuous_sqrt.comp_continuousOn (continuousOn_finsetSum _ fun i _ =>
      continuousOn_finsetSum _ fun j _ => (huxx i j).1.norm.pow 2)
  have eg : eLpNorm (gradNorm ux) 2 ν ^ 2 = ∑ i, ∫⁻ z in halfSpace d T, ‖ux i z‖ₑ ^ 2 := by
    rw [eLpNorm_two_sq hgm, ← lintegral_finsetSum' _ fun i _ => (hux i).aemeasurable_sq]
    refine lintegral_congr fun z => ?_
    rw [gradNorm, eNorm_sq_eq_ofReal, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    simp_rw [eNorm_sq_eq_ofReal]
  have eh : eLpNorm (hessNorm uxx) 2 ν ^ 2 =
      ∑ p : Fin d × Fin d, ∫⁻ z in halfSpace d T, ‖uxx p.1 p.2 z‖ₑ ^ 2 := by
    rw [eLpNorm_two_sq hhm, ← lintegral_finsetSum' _ fun p _ => (huxx p.1 p.2).aemeasurable_sq]
    refine lintegral_congr fun z => ?_
    rw [hessNorm, ← Fintype.sum_prod_type', eNorm_sq_eq_ofReal, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    simp_rw [eNorm_sq_eq_ofReal]
  have bu : ENNReal.ofReal lam * eLpNorm u 2 ν ≤ F :=
    ofReal_mul_le_of_sq_le hlam.le (by rw [eLpNorm_two_sq hum, eLpNorm_two_sq hfm]; exact h1)
  have bg : ENNReal.ofReal (Real.sqrt (2 * lam * κ)) * eLpNorm (gradNorm ux) 2 ν ≤ F :=
    ofReal_mul_le_of_sq_le (Real.sqrt_nonneg _) (by
      rw [Real.sq_sqrt (by positivity), eg, eLpNorm_two_sq hfm]; exact h2)
  have bh : ENNReal.ofReal κ * eLpNorm (hessNorm uxx) 2 ν ≤ F :=
    ofReal_mul_le_of_sq_le hκ.le (by rw [eh, eLpNorm_two_sq hfm]; exact h3)
  have bg' : ENNReal.ofReal (Real.sqrt lam) * eLpNorm (gradNorm ux) 2 ν ≤
      ENNReal.ofReal (Real.sqrt (2 * κ))⁻¹ * F := by
    calc ENNReal.ofReal (Real.sqrt lam) * eLpNorm (gradNorm ux) 2 ν
        = ENNReal.ofReal (Real.sqrt (2 * κ))⁻¹ * (ENNReal.ofReal (Real.sqrt (2 * lam * κ)) *
            eLpNorm (gradNorm ux) 2 ν) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [show 2 * lam * κ = lam * (2 * κ) by ring, Real.sqrt_mul hlam.le]
          field_simp
      _ ≤ _ := by gcongr
  have bh' : eLpNorm (hessNorm uxx) 2 ν ≤ ENNReal.ofReal κ⁻¹ * F := by
    calc eLpNorm (hessNorm uxx) 2 ν
        = ENNReal.ofReal κ⁻¹ * (ENNReal.ofReal κ * eLpNorm (hessNorm uxx) 2 ν) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hκ.le), inv_mul_cancel₀ hκ.ne',
            ENNReal.ofReal_one, one_mul]
      _ ≤ _ := by gcongr
  have bL : eLpNorm (modelOp a uxx) 2 ν ≤
      ENNReal.ofReal (κ⁻¹ * d ^ 2) * eLpNorm (hessNorm uxx) 2 ν :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul hLm (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (show 0 ≤ hessNorm uxx z from Real.sqrt_nonneg _)]
      exact norm_modelOp_le ha hκ uxx z) 2
  have hut_eq : ut = (f - modelOp a uxx) + (lam : ℂ) • u := by
    funext z
    simp only [f, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have but : eLpNorm ut 2 ν ≤ F + eLpNorm (modelOp a uxx) 2 ν + ENNReal.ofReal lam *
      eLpNorm u 2 ν := by
    rw [hut_eq]
    refine (eLpNorm_add_le (by norm_num)).trans ?_
    rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hlam.le]
    gcongr
    exact eLpNorm_sub_le (by norm_num)
  have hN : ((3 + κ⁻¹ * d ^ 2 * κ⁻¹ + κ⁻¹ + (Real.sqrt (2 * κ))⁻¹).toNNReal : ℝ≥0∞) =
      3 + ENNReal.ofReal (κ⁻¹ * d ^ 2) * ENNReal.ofReal κ⁻¹ + ENNReal.ofReal κ⁻¹ +
        ENNReal.ofReal (Real.sqrt (2 * κ))⁻¹ := by
    have hk : 0 ≤ κ⁻¹ := inv_nonneg.2 hκ.le
    rw [← ENNReal.ofReal.eq_def, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) hk, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity)]
    simp
  rw [hN]
  calc eLpNorm ut 2 ν + eLpNorm (hessNorm uxx) 2 ν +
        ENNReal.ofReal (Real.sqrt lam) * eLpNorm (gradNorm ux) 2 ν +
        ENNReal.ofReal lam * eLpNorm u 2 ν
      ≤ (F + ENNReal.ofReal (κ⁻¹ * d ^ 2) * (ENNReal.ofReal κ⁻¹ * F) + F) +
          ENNReal.ofReal κ⁻¹ * F + ENNReal.ofReal (Real.sqrt (2 * κ))⁻¹ * F + F := by
        gcongr
        exact but.trans (by gcongr; exact bL.trans (by gcongr))
    _ = _ := by ring

end ReactionDiffusionLib.Krylov

end
