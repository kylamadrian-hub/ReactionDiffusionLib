/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.W12pBasic
public import ReactionDiffusionLib.ParabolicOblique.IsW01pZero
public import ReactionDiffusionLib.ParabolicOblique.IsLiftClassG
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Multiplication by a function of time; the gauge `e^{μt}` on time-bounded sets

On a finite time interval the shift `λ` of Krylov's operator `L − λ` can be removed by the gauge
`u = e^{λt} w` (Krylov, GSM 96, proof of Theorem 2.5.3: "`u(t, x) = e^{λ₀t} w(t, x)`"). For a
smooth `m : ℝ → ℝ` with `|m|, |m'| ≤ C` on the time projection of `Q` (`Q` measurable):

* `u ∈ W^{1,2}_p(Q)` implies `m(t) u ∈ W^{1,2}_p(Q)` with `∂_t(mu) = m u_t + m' u`,
  `D_i(mu) = m D_iu`, `D_jD_i(mu) = m D_jD_iu` (`IsW12pSobolev.timeMul`);
* `h ∈ W̊^{0,1}_p(Q)` implies `m(t) h ∈ W̊^{0,1}_p(Q)` (`IsW01pZero.timeMul`);
* `g ∈ G(Q)` implies `m(t) g ∈ G(Q)` with `∂_t(mg) = m g_t + m' g` (`IsLiftClassG.timeMul`).

For `m(t) = e^{μt}` and `|t| ≤ R` on `Q` the bound is `C = (1 + |μ|) e^{|μ|R}`
(`IsW12pSobolev.expGauge`, `IsW01pZero.expGauge`, `IsLiftClassG.expGauge`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.IVP

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal

variable {d : ℕ}

/-! ### `L_p` bounds for a bounded factor depending on time -/

section Lp

variable {Q : Set (ℝ × (Fin d → ℝ))} {m : ℝ → ℝ} {C : ℝ} {p : ℝ≥0∞}

theorem eLpNorm_timeMul_le (hQ : MeasurableSet Q) (hm : Continuous m)
    (hC : ∀ z ∈ Q, |m z.1| ≤ C) {f : ℝ × (Fin d → ℝ) → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict Q)) :
    eLpNorm (fun z => (m z.1 : ℂ) * f z) p (volume.restrict Q) ≤
      ENNReal.ofReal C * eLpNorm f p (volume.restrict Q) := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (((Complex.continuous_ofReal.comp (hm.comp continuous_fst)).aestronglyMeasurable).mul hf)
    ?_ p
  refine (ae_restrict_iff' hQ).2 (Eventually.of_forall fun z hz => ?_)
  change ‖(m z.1 : ℂ) * f z‖ ≤ C * ‖f z‖
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC z hz) (norm_nonneg _)

theorem memLp_timeMul (hQ : MeasurableSet Q) (hm : Continuous m) (hC : ∀ z ∈ Q, |m z.1| ≤ C)
    {f : ℝ × (Fin d → ℝ) → ℂ} (hf : MemLp f p (volume.restrict Q)) :
    MemLp (fun z => (m z.1 : ℂ) * f z) p (volume.restrict Q) :=
  (eLpNorm_timeMul_le hQ hm hC hf.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)

theorem tendsto_timeMul (hQ : MeasurableSet Q) (hm : Continuous m) (hC : ∀ z ∈ Q, |m z.1| ≤ C)
    {f : ℕ → ℝ × (Fin d → ℝ) → ℂ} {F : ℝ × (Fin d → ℝ) → ℂ}
    (h : Tendsto (fun n => eLpNorm (f n - F) p (volume.restrict Q)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm ((fun z => (m z.1 : ℂ) * f n z) - fun z => (m z.1 : ℂ) * F z)
      p (volume.restrict Q)) atTop (𝓝 0) := by
  have hup : Tendsto (fun n => ENNReal.ofReal C * eLpNorm (f n - F) p (volume.restrict Q))
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top)
  have hfin : ∀ᶠ n in atTop, eLpNorm (f n - F) p (volume.restrict Q) < ∞ :=
    h.eventually (gt_mem_nhds ENNReal.zero_lt_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hfin] with n hn
  have he : ((fun z => (m z.1 : ℂ) * f n z) - fun z => (m z.1 : ℂ) * F z) =
      fun z => (m z.1 : ℂ) * (f n - F) z := by
    ext z
    simp [mul_sub]
  rw [he]
  exact eLpNorm_timeMul_le hQ hm hC (aestronglyMeasurable_of_eLpNorm_ne_top hn.ne)

end Lp

/-! ### Classical classes -/

theorem IsBddContExtendsToClosure.timeMul {Ω : Set (ℝ × (Fin d → ℝ))} {m : ℝ → ℝ} {C : ℝ}
    (hm : Continuous m) (hC : ∀ z ∈ Ω, |m z.1| ≤ C) {g : ℝ × (Fin d → ℝ) → ℂ}
    (hg : IsBddContExtendsToClosure Ω g) :
    IsBddContExtendsToClosure Ω (fun z => (m z.1 : ℂ) * g z) := by
  obtain ⟨⟨D, hD⟩, hgc, G, hGc, hGe⟩ := hg
  have hmc : Continuous fun z : ℝ × (Fin d → ℝ) => (m z.1 : ℂ) :=
    Complex.continuous_ofReal.comp (hm.comp continuous_fst)
  refine ⟨⟨C * D, fun z hz => ?_⟩, hmc.continuousOn.mul hgc, fun z => (m z.1 : ℂ) * G z,
    hmc.continuousOn.mul hGc, fun z hz => by simp [hGe hz]⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (hC z hz) (hD z hz) (norm_nonneg _) ((abs_nonneg _).trans (hC z hz))

/-- `C^{1,2}(Ω̄)` is preserved by a smooth factor `m(t)` with `m`, `m'` bounded on `Ω`. -/
theorem IsC12BarWitness.timeMul {Ω : Set (ℝ × (Fin d → ℝ))} {m : ℝ → ℝ} {C : ℝ}
    (hm : ContDiff ℝ (⊤ : ℕ∞) m) (hC : ∀ z ∈ Ω, |m z.1| ≤ C ∧ |deriv m z.1| ≤ C)
    {v vt : ℝ × (Fin d → ℝ) → ℂ} {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hv : IsC12BarWitness Ω v vt vx vxx) :
    IsC12BarWitness Ω (fun z => (m z.1 : ℂ) * v z)
      (fun z => (m z.1 : ℂ) * vt z + ((deriv m z.1 : ℝ) : ℂ) * v z)
      (fun i z => (m z.1 : ℂ) * vx i z) (fun i j z => (m z.1 : ℂ) * vxx i j z) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hv
  have hdiff : Differentiable ℝ m := hm.differentiable (by simp)
  have hdc : Continuous (deriv m) := hm.continuous_deriv (by simp)
  have hC1 : ∀ z ∈ Ω, |m z.1| ≤ C := fun z hz => (hC z hz).1
  have hC2 : ∀ z ∈ Ω, |deriv m z.1| ≤ C := fun z hz => (hC z hz).2
  refine ⟨fun z hz => ?_, fun i z hz => (h2 i z hz).const_mul (m z.1 : ℂ),
    fun i j z hz => (h3 i j z hz).const_mul (m z.1 : ℂ),
    IsBddContExtendsToClosure.timeMul hm.continuous hC1 h4, ?_,
    fun i => IsBddContExtendsToClosure.timeMul hm.continuous hC1 (h6 i),
    fun i j => IsBddContExtendsToClosure.timeMul hm.continuous hC1 (h7 i j)⟩
  · have hmt : HasDerivAt (fun s : ℝ => (m s : ℂ)) ((deriv m z.1 : ℝ) : ℂ) z.1 :=
      (hdiff z.1).hasDerivAt.ofReal_comp
    have h := hmt.mul (h1 z hz)
    convert h using 1
    simp only [Prod.mk.eta]
    ring
  · exact (IsBddContExtendsToClosure.timeMul hm.continuous hC1 h5).add
      (IsBddContExtendsToClosure.timeMul hdc hC2 h4)

/-- **Multiplication by a function of time in `W^{1,2}_p`.** -/
theorem IsW12pSobolev.timeMul {p : ℝ≥0∞} {Q : Set (ℝ × (Fin d → ℝ))} (hQ : MeasurableSet Q)
    {m : ℝ → ℝ} {C : ℝ} (hm : ContDiff ℝ (⊤ : ℕ∞) m)
    (hC : ∀ z ∈ Q, |m z.1| ≤ C ∧ |deriv m z.1| ≤ C)
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hu : IsW12pSobolev p Q u ut ux uxx) :
    IsW12pSobolev p Q (fun z => (m z.1 : ℂ) * u z)
      (fun z => (m z.1 : ℂ) * ut z + ((deriv m z.1 : ℝ) : ℂ) * u z)
      (fun i z => (m z.1 : ℂ) * ux i z) (fun i j z => (m z.1 : ℂ) * uxx i j z) := by
  obtain ⟨hu1, hu2, hu3, hu4, v, vt, vx, vxx, hv, hvL, hc1, hc2, hc3, hc4⟩ := hu
  have hmc := hm.continuous
  have hdc : Continuous (deriv m) := hm.continuous_deriv (by simp)
  have hC1 : ∀ z ∈ Q, |m z.1| ≤ C := fun z hz => (hC z hz).1
  have hC2 : ∀ z ∈ Q, |deriv m z.1| ≤ C := fun z hz => (hC z hz).2
  have M1 := fun {f : ℝ × (Fin d → ℝ) → ℂ} (hf : MemLp f p (volume.restrict Q)) =>
    memLp_timeMul hQ hmc hC1 hf
  have M2 := fun {f : ℝ × (Fin d → ℝ) → ℂ} (hf : MemLp f p (volume.restrict Q)) =>
    memLp_timeMul hQ hdc hC2 hf
  exact ⟨M1 hu1, (M1 hu2).add (M2 hu1), fun i => M1 (hu3 i), fun i j => M1 (hu4 i j),
    fun n z => (m z.1 : ℂ) * v n z,
    fun n z => (m z.1 : ℂ) * vt n z + ((deriv m z.1 : ℝ) : ℂ) * v n z,
    fun n i z => (m z.1 : ℂ) * vx n i z, fun n i j z => (m z.1 : ℂ) * vxx n i j z,
    fun n => IsC12BarWitness.timeMul hm (fun z hz => hC z hz) (hv n),
    fun n => ⟨M1 (hvL n).1, (M1 (hvL n).2.1).add (M2 (hvL n).1), fun i => M1 ((hvL n).2.2.1 i),
      fun i j => M1 ((hvL n).2.2.2 i j)⟩,
    tendsto_timeMul hQ hmc hC1 hc1,
    tendsto_eLpNorm_add_sub_add (tendsto_timeMul hQ hmc hC1 hc2)
      (tendsto_timeMul hQ hdc hC2 hc1),
    fun i => tendsto_timeMul hQ hmc hC1 (hc3 i),
    fun i j => tendsto_timeMul hQ hmc hC1 (hc4 i j)⟩

/-! ### Smooth approximants -/

theorem contDiff_timeMul {m : ℝ → ℝ} (hm : ContDiff ℝ (⊤ : ℕ∞) m)
    {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => (m z.1 : ℂ) * φ z) :=
  (Complex.ofRealCLM.contDiff.comp (hm.comp contDiff_fst)).mul hφ

/-- Leibniz rule for `m(t) φ(t, x)`. -/
theorem fderiv_timeMul {m : ℝ → ℝ} (hm : Differentiable ℝ m) {φ : ℝ × (Fin d → ℝ) → ℂ}
    (hφ : Differentiable ℝ φ) (z w : ℝ × (Fin d → ℝ)) :
    fderiv ℝ (fun y => (m y.1 : ℂ) * φ y) z w =
      (m z.1 : ℂ) * fderiv ℝ φ z w + ((w.1 * deriv m z.1 : ℝ) : ℂ) * φ z := by
  have hr : HasFDerivAt (fun y : ℝ × (Fin d → ℝ) => m y.1)
      (deriv m z.1 • ContinuousLinearMap.fst ℝ ℝ (Fin d → ℝ)) z :=
    (hm z.1).hasDerivAt.comp_hasFDerivAt z hasFDerivAt_fst
  have ha := Complex.ofRealCLM.hasFDerivAt.comp z hr
  have hprod : HasFDerivAt (fun y : ℝ × (Fin d → ℝ) => (m y.1 : ℂ) * φ y)
      (((m z.1 : ℝ) : ℂ) • fderiv ℝ φ z +
        φ z • (Complex.ofRealCLM.comp (deriv m z.1 • ContinuousLinearMap.fst ℝ ℝ
          (Fin d → ℝ)))) z :=
    ha.mul (hφ z).hasFDerivAt
  rw [hprod.fderiv]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

theorem fderiv_timeMul_dirX {m : ℝ → ℝ} (hm : Differentiable ℝ m) {φ : ℝ × (Fin d → ℝ) → ℂ}
    (hφ : Differentiable ℝ φ) (z : ℝ × (Fin d → ℝ)) (i : Fin d) :
    fderiv ℝ (fun y => (m y.1 : ℂ) * φ y) z (0, Pi.single i 1) =
      (m z.1 : ℂ) * fderiv ℝ φ z (0, Pi.single i 1) := by
  rw [fderiv_timeMul hm hφ]
  simp

theorem fderiv_timeMul_dirT {m : ℝ → ℝ} (hm : Differentiable ℝ m) {φ : ℝ × (Fin d → ℝ) → ℂ}
    (hφ : Differentiable ℝ φ) (z : ℝ × (Fin d → ℝ)) :
    fderiv ℝ (fun y => (m y.1 : ℂ) * φ y) z (1, 0) =
      (m z.1 : ℂ) * fderiv ℝ φ z (1, 0) + ((deriv m z.1 : ℝ) : ℂ) * φ z := by
  rw [fderiv_timeMul hm hφ]
  simp

/-- **Multiplication by a function of time in `W̊^{0,1}_p`.** -/
theorem IsW01pZero.timeMul {p : ℝ≥0∞} {Q : Set (ℝ × (Fin d → ℝ))} (hQ : MeasurableSet Q)
    {m : ℝ → ℝ} {C : ℝ} (hm : ContDiff ℝ (⊤ : ℕ∞) m) (hC : ∀ z ∈ Q, |m z.1| ≤ C)
    {h : ℝ × (Fin d → ℝ) → ℂ} (hh : IsW01pZero p Q h) :
    IsW01pZero p Q (fun z => (m z.1 : ℂ) * h z) := by
  obtain ⟨hL, hx, φ, hxL, hφ, hc, hcx⟩ := hh
  have hmc := hm.continuous
  have hmd : Differentiable ℝ m := hm.differentiable (by simp)
  refine ⟨memLp_timeMul hQ hmc hC hL, fun i z => (m z.1 : ℂ) * hx i z,
    fun n z => (m z.1 : ℂ) * φ n z, fun i => memLp_timeMul hQ hmc hC (hxL i),
    fun n => ⟨contDiff_timeMul hm (hφ n).1, (hφ n).2.1.mul_left,
      tsupport_mul_subset_right.trans (hφ n).2.2⟩, tendsto_timeMul hQ hmc hC hc,
    fun i => ?_⟩
  refine (tendsto_timeMul (f := fun n z => fderiv ℝ (φ n) z (0, Pi.single i 1)) hQ hmc hC
    (hcx i)).congr fun n => ?_
  congr 1
  ext z
  simp only [Pi.sub_apply]
  rw [fderiv_timeMul_dirX hmd ((hφ n).1.differentiable (by simp))]

/-- **Multiplication by a function of time in the lift class `G`**, with
`∂_t(mg) = m g_t + m' g`. -/
theorem IsLiftClassG.timeMul {p : ℝ≥0∞} {Q : Set (ℝ × (Fin d → ℝ))} (hQ : MeasurableSet Q)
    {m : ℝ → ℝ} {C : ℝ} (hm : ContDiff ℝ (⊤ : ℕ∞) m)
    (hC : ∀ z ∈ Q, |m z.1| ≤ C ∧ |deriv m z.1| ≤ C)
    {g gt : ℝ × (Fin d → ℝ) → ℂ} {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hg : IsLiftClassG p Q g gt gx) :
    IsLiftClassG p Q (fun z => (m z.1 : ℂ) * g z)
      (fun z => (m z.1 : ℂ) * gt z + ((deriv m z.1 : ℝ) : ℂ) * g z)
      (fun i z => (m z.1 : ℂ) * gx i z) := by
  obtain ⟨hL, htL, hxL, ψ, hψ, hc, hct, hcx⟩ := hg
  have hmc := hm.continuous
  have hmd : Differentiable ℝ m := hm.differentiable (by simp)
  have hdc : Continuous (deriv m) := hm.continuous_deriv (by simp)
  have hC1 : ∀ z ∈ Q, |m z.1| ≤ C := fun z hz => (hC z hz).1
  have hC2 : ∀ z ∈ Q, |deriv m z.1| ≤ C := fun z hz => (hC z hz).2
  refine ⟨memLp_timeMul hQ hmc hC1 hL,
    (memLp_timeMul hQ hmc hC1 htL).add (memLp_timeMul hQ hdc hC2 hL),
    fun i => memLp_timeMul hQ hmc hC1 (hxL i), fun n z => (m z.1 : ℂ) * ψ n z,
    fun n => contDiff_timeMul hm (hψ n), tendsto_timeMul hQ hmc hC1 hc, ?_, fun i => ?_⟩
  · refine (tendsto_eLpNorm_add_sub_add
      (tendsto_timeMul (f := fun n z => fderiv ℝ (ψ n) z (1, 0)) hQ hmc hC1 hct)
      (tendsto_timeMul hQ hdc hC2 hc)).congr fun n => ?_
    congr 1
    ext z
    simp only [Pi.sub_apply, Pi.add_apply]
    rw [fderiv_timeMul_dirT hmd ((hψ n).differentiable (by simp))]
  · refine (tendsto_timeMul (f := fun n z => fderiv ℝ (ψ n) z (0, Pi.single i 1)) hQ hmc hC1
      (hcx i)).congr fun n => ?_
    congr 1
    ext z
    simp only [Pi.sub_apply]
    rw [fderiv_timeMul_dirX hmd ((hψ n).differentiable (by simp))]

/-! ### The gauge `e^{μt}` -/

theorem contDiff_expGauge (μ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.exp (μ * t)) :=
  Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)

theorem deriv_expGauge (μ t : ℝ) :
    deriv (fun t : ℝ => Real.exp (μ * t)) t = μ * Real.exp (μ * t) := by
  have h : HasDerivAt (fun t : ℝ => Real.exp (μ * t)) (Real.exp (μ * t) * (μ * 1)) t :=
    (Real.hasDerivAt_exp (μ * t)).comp t ((hasDerivAt_id t).const_mul μ)
  rw [h.deriv]
  ring

/-- `|e^{μt}|, |μe^{μt}| ≤ (1 + |μ|) e^{|μ|R}` for `|t| ≤ R`. -/
theorem expGauge_bound (μ : ℝ) {R t : ℝ} (ht : |t| ≤ R) :
    |Real.exp (μ * t)| ≤ (1 + |μ|) * Real.exp (|μ| * R) ∧
      |deriv (fun t : ℝ => Real.exp (μ * t)) t| ≤ (1 + |μ|) * Real.exp (|μ| * R) := by
  have he : Real.exp (μ * t) ≤ Real.exp (|μ| * R) := by
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
  have hpos := Real.exp_pos (μ * t)
  rw [deriv_expGauge, abs_mul, abs_of_pos hpos]
  constructor
  · nlinarith [abs_nonneg μ]
  · nlinarith [abs_nonneg μ]

theorem IsW12pSobolev.expGauge {p : ℝ≥0∞} {Q : Set (ℝ × (Fin d → ℝ))} (hQ : MeasurableSet Q)
    {R : ℝ} (hR : ∀ z ∈ Q, |z.1| ≤ R) (μ : ℝ)
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hu : IsW12pSobolev p Q u ut ux uxx) :
    IsW12pSobolev p Q (fun z => (Real.exp (μ * z.1) : ℂ) * u z)
      (fun z => (Real.exp (μ * z.1) : ℂ) * ut z + ((μ * Real.exp (μ * z.1) : ℝ) : ℂ) * u z)
      (fun i z => (Real.exp (μ * z.1) : ℂ) * ux i z)
      (fun i j z => (Real.exp (μ * z.1) : ℂ) * uxx i j z) := by
  have h := IsW12pSobolev.timeMul hQ (contDiff_expGauge μ)
    (fun z hz => expGauge_bound μ (hR z hz)) hu
  simpa only [deriv_expGauge] using h

theorem IsW01pZero.expGauge {p : ℝ≥0∞} {Q : Set (ℝ × (Fin d → ℝ))} (hQ : MeasurableSet Q)
    {R : ℝ} (hR : ∀ z ∈ Q, |z.1| ≤ R) (μ : ℝ) {h : ℝ × (Fin d → ℝ) → ℂ}
    (hh : IsW01pZero p Q h) :
    IsW01pZero p Q (fun z => (Real.exp (μ * z.1) : ℂ) * h z) :=
  IsW01pZero.timeMul hQ (contDiff_expGauge μ) (fun z hz => (expGauge_bound μ (hR z hz)).1) hh

theorem IsLiftClassG.expGauge {p : ℝ≥0∞} {Q : Set (ℝ × (Fin d → ℝ))} (hQ : MeasurableSet Q)
    {R : ℝ} (hR : ∀ z ∈ Q, |z.1| ≤ R) (μ : ℝ)
    {g gt : ℝ × (Fin d → ℝ) → ℂ} {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hg : IsLiftClassG p Q g gt gx) :
    IsLiftClassG p Q (fun z => (Real.exp (μ * z.1) : ℂ) * g z)
      (fun z => (Real.exp (μ * z.1) : ℂ) * gt z + ((μ * Real.exp (μ * z.1) : ℝ) : ℂ) * g z)
      (fun i z => (Real.exp (μ * z.1) : ℂ) * gx i z) := by
  have h := IsLiftClassG.timeMul hQ (contDiff_expGauge μ)
    (fun z hz => expGauge_bound μ (hR z hz)) hg
  simpa only [deriv_expGauge] using h

end ReactionDiffusionLib.ParabolicOblique.IVP

end
