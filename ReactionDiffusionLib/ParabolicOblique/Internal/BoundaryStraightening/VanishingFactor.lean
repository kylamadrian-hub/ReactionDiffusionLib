/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.W01pZero
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Lemma W, first half: functions vanishing like `x_k` at the boundary lie in `W̊^{0,1}_p`

Boundary-straightening argument, Lemma W (part W1). On the half-cylinder
`Q = {z = (t, x) : x_k > 0}` (`halfCyl k`) let `F ∈ L_p(Q)` with `L_p(Q)`-limits `F = lim φ_n`,
`Fx i = lim D_i φ_n` of smooth compactly supported `φ_n`, and assume `|F| ≤ x_k G` on `Q` with
`G ∈ L_p(Q)`. Then `F ∈ W̊^{0,1}_p(Q)` (`isW01pZero_of_vanishing`, `1 ≤ p < ∞`).

Proof: the approximants `ζ(x_k/ε) φ_n`, with `ζ(s) = smoothTransition (s − 1)` (`0` for
`s ≤ 1`, `1` for `s ≥ 2`), have compact support in `Q`. The cut-off error `(ζ_ε − 1)F`,
`(ζ_ε − 1) Fx i` tends to `0` in `L_p` by dominated convergence, and the commutator
`ε⁻¹ ζ'(x_k/ε) F` is bounded by `2 sup|ζ'| · 1_{x_k ≤ 2ε} G` because `|F| ≤ x_k G`; then `n` is
chosen after `ε`.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory Filter Topology Set
open scoped ENNReal

variable {d : ℕ}

/-- The half-cylinder `{(t, x) : x_k > 0}`. -/
def halfCyl (k : Fin d) : Set (ℝ × (Fin d → ℝ)) := {z | 0 < z.2 k}

theorem isOpen_halfCyl (k : Fin d) : IsOpen (halfCyl k) :=
  isOpen_lt continuous_const ((continuous_apply k).comp continuous_snd)

/-- The cut-off profile `ζ(s) = smoothTransition (s − 1)`. -/
noncomputable def cutProfile (s : ℝ) : ℝ := Real.smoothTransition (s - 1)

theorem contDiff_cutProfile : ContDiff ℝ (⊤ : ℕ∞) cutProfile :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem cutProfile_nonneg (s : ℝ) : 0 ≤ cutProfile s := Real.smoothTransition.nonneg _

theorem cutProfile_le_one (s : ℝ) : cutProfile s ≤ 1 := Real.smoothTransition.le_one _

theorem cutProfile_of_le_one {s : ℝ} (hs : s ≤ 1) : cutProfile s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem cutProfile_of_two_le {s : ℝ} (hs : 2 ≤ s) : cutProfile s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem deriv_cutProfile_eq_zero {s : ℝ} (hs : s < 1 ∨ 2 < s) : deriv cutProfile s = 0 := by
  rcases hs with hs | hs
  · have : cutProfile =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hs] with r hr using cutProfile_of_le_one (le_of_lt hr)
    rw [this.deriv_eq, deriv_const]
  · have : cutProfile =ᶠ[𝓝 s] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds hs] with r hr using cutProfile_of_two_le (le_of_lt hr)
    rw [this.deriv_eq, deriv_const]

theorem exists_abs_deriv_cutProfile_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |deriv cutProfile s| ≤ C := by
  have hc : Continuous (deriv cutProfile) :=
    contDiff_cutProfile.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun s => ?_⟩
  by_cases hs : s ∈ Icc (1 : ℝ) 2
  · have h := hC s hs
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  · rw [mem_Icc, not_and_or, not_le, not_le] at hs
    rw [deriv_cutProfile_eq_zero hs, abs_zero]
    exact le_max_right _ _

/-- The cut-off `ζ(x_k/ε)` times a function, and its spatial derivatives. -/
theorem fderiv_cut_mul (k : Fin d) {ε : ℝ} {φ : ℝ × (Fin d → ℝ) → ℂ}
    (hφ : Differentiable ℝ φ) (z : ℝ × (Fin d → ℝ)) (i : Fin d) :
    fderiv ℝ (fun z : ℝ × (Fin d → ℝ) => (cutProfile (z.2 k * ε⁻¹) : ℂ) * φ z) z
        (0, Pi.single i 1) =
      (cutProfile (z.2 k * ε⁻¹) : ℂ) * fderiv ℝ φ z (0, Pi.single i 1) +
        φ z * ((deriv cutProfile (z.2 k * ε⁻¹) *
          (ε⁻¹ * (Pi.single i (1 : ℝ) : Fin d → ℝ) k) : ℝ) : ℂ) := by
  set L : ℝ × (Fin d → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ ℝ (Fin d → ℝ))
  have hL : HasFDerivAt (fun z : ℝ × (Fin d → ℝ) => z.2 k * ε⁻¹) (ε⁻¹ • L) z :=
    L.hasFDerivAt.mul_const ε⁻¹
  have hζ : HasDerivAt cutProfile (deriv cutProfile (z.2 k * ε⁻¹)) (z.2 k * ε⁻¹) :=
    ((contDiff_cutProfile.differentiable (by norm_num)) _).hasDerivAt
  have hg := hζ.comp_hasFDerivAt z hL
  have hgc := (Complex.ofRealCLM.hasFDerivAt (x := cutProfile (z.2 k * ε⁻¹))).comp z hg
  have hprod := hgc.mul (hφ z).hasFDerivAt
  rw [show (fun z : ℝ × (Fin d → ℝ) => (cutProfile (z.2 k * ε⁻¹) : ℂ) * φ z) =
    (Complex.ofRealCLM ∘ (cutProfile ∘ fun z : ℝ × (Fin d → ℝ) => z.2 k * ε⁻¹)) * φ
      from rfl, hprod.fderiv]
  simp [L, smul_eq_mul]

/-- Approximation within `4/n` for every `n` gives `W̊^{0,1}_p(Q)`. -/
theorem isW01pZero_of_approx_four {p : ℝ≥0∞} {Q : Set (ℝ × (Fin d → ℝ))}
    {h : ℝ × (Fin d → ℝ) → ℂ} {hx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hh : MemLp h p (volume.restrict Q)) (hhx : ∀ i, MemLp (hx i) p (volume.restrict Q))
    (happrox : ∀ n : ℕ, ∃ ψ : ℝ × (Fin d → ℝ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧
      HasCompactSupport ψ ∧ tsupport ψ ⊆ Q ∧
      eLpNorm (ψ - h) p (volume.restrict Q) ≤ 4 * (n : ℝ≥0∞)⁻¹ ∧
      ∀ i, eLpNorm (fun z => fderiv ℝ ψ z (0, Pi.single i 1) - hx i z) p
        (volume.restrict Q) ≤ 4 * (n : ℝ≥0∞)⁻¹) :
    IsW01pZero p Q h := by
  choose ψ hψs hψc hψQ hψ0 hψ1 using happrox
  have hlim : Tendsto (fun n : ℕ => 4 * (n : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
      (Or.inr ENNReal.ofNat_ne_top)
  refine ⟨hh, hx, ψ, hhx, fun n => ⟨hψs n, hψc n, hψQ n⟩, ?_, fun i => ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => bot_le) hψ0
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => bot_le) (fun n => hψ1 n i)

/-- **Lemma W1.** On `Q = {x_k > 0}`, let `F ∈ L_p(Q)` be the `L_p(Q)`-limit of smooth compactly
supported `φ_n` whose spatial derivatives converge in `L_p(Q)` to `Fx i`, and let
`|F| ≤ x_k |G|` on `Q` with `G ∈ L_p(Q)`. Then `F ∈ W̊^{0,1}_p(Q)` (`1 ≤ p < ∞`). -/
theorem isW01pZero_of_vanishing (k : Fin d) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {F G : ℝ × (Fin d → ℝ) → ℂ} {Fx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hF : MemLp F p (volume.restrict (halfCyl k)))
    (hFx : ∀ i, MemLp (Fx i) p (volume.restrict (halfCyl k)))
    (hG : MemLp G p (volume.restrict (halfCyl k)))
    (hFG : ∀ᵐ z ∂(volume.restrict (halfCyl k)), ‖F z‖ ≤ z.2 k * ‖G z‖)
    {φ : ℕ → ℝ × (Fin d → ℝ) → ℂ} (hφs : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n))
    (hφc : ∀ n, HasCompactSupport (φ n))
    (hφF : Tendsto (fun n => eLpNorm (φ n - F) p (volume.restrict (halfCyl k))) atTop (𝓝 0))
    (hφFx : ∀ i, Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (φ n) z (0, Pi.single i 1) -
      Fx i z) p (volume.restrict (halfCyl k))) atTop (𝓝 0)) :
    IsW01pZero p (halfCyl k) F := by
  set μ := volume.restrict (halfCyl k) with hμ
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  obtain ⟨C, hC0, hC⟩ := exists_abs_deriv_cutProfile_le
  have hQ : ∀ᵐ z ∂μ, z ∈ halfCyl k := ae_restrict_mem (isOpen_halfCyl k).measurableSet
  have hx : Continuous fun z : ℝ × (Fin d → ℝ) => z.2 k :=
    (continuous_apply k).comp continuous_snd
  -- the scales `ε_m = 1/(m + 1)`
  set eps : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1) with heps
  have heps_pos : ∀ m, 0 < eps m := fun m => by positivity
  have heps_lim : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set cut : ℕ → ℝ × (Fin d → ℝ) → ℝ := fun m z => cutProfile (z.2 k * (eps m)⁻¹) with hcut
  have hcutc : ∀ m, Continuous (cut m) := fun m =>
    contDiff_cutProfile.continuous.comp (hx.mul continuous_const)
  -- eventually `2 ε_m < x_k` at a point of `Q`
  have hsmall : ∀ z ∈ halfCyl k, ∀ᶠ m in atTop, 2 * eps m < z.2 k := by
    intro z hz
    have : Tendsto (fun m => 2 * eps m) atTop (𝓝 0) := by simpa using heps_lim.const_mul 2
    exact this.eventually (gt_mem_nhds hz)
  have hcut_one : ∀ m z, 2 * eps m ≤ z.2 k → cut m z = 1 := by
    intro m z h
    refine cutProfile_of_two_le ?_
    rw [← div_eq_mul_inv, le_div_iff₀ (heps_pos m)]
    linarith
  -- dominated convergence for the cut-off errors
  have hlim1 : ∀ᵐ z ∂μ, Tendsto (fun m => cut m z - 1) atTop (𝓝 0) := by
    filter_upwards [hQ] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hsmall z hz] with m hm
    rw [hcut_one m z hm.le, sub_self]
  have hbd1 : ∀ m z, |cut m z - 1| ≤ 1 := by
    intro m z
    have h0 := cutProfile_nonneg (z.2 k * (eps m)⁻¹)
    have h1 := cutProfile_le_one (z.2 k * (eps m)⁻¹)
    rw [abs_le]; constructor <;> simp only [hcut] <;> linarith
  have hm1 : ∀ m, AEStronglyMeasurable (fun z => cut m z - 1) μ := fun m =>
    ((hcutc m).sub continuous_const).aestronglyMeasurable
  have hA := tendsto_eLpNorm_mul_of_tendsto_zero hp0 hp hF hm1 hbd1 hlim1
  have hB := fun i => tendsto_eLpNorm_mul_of_tendsto_zero hp0 hp (hFx i) hm1 hbd1 hlim1
  set ind : ℕ → ℝ × (Fin d → ℝ) → ℝ :=
    fun m => {z : ℝ × (Fin d → ℝ) | z.2 k ≤ 2 * eps m}.indicator 1 with hind
  have hindm : ∀ m, AEStronglyMeasurable (ind m) μ := fun m =>
    (measurable_const.indicator
      (isClosed_le hx continuous_const).measurableSet).aestronglyMeasurable
  have hindb : ∀ m z, |ind m z| ≤ 1 := by
    intro m z
    simp only [hind, Set.indicator]
    split_ifs <;> simp
  have hindl : ∀ᵐ z ∂μ, Tendsto (fun m => ind m z) atTop (𝓝 0) := by
    filter_upwards [hQ] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hsmall z hz] with m hm
    simp [hind, not_le.2 hm]
  have hD := tendsto_eLpNorm_mul_of_tendsto_zero hp0 hp hG hindm hindb hindl
  have hD' : Tendsto (fun m => ENNReal.ofReal (2 * C) *
      eLpNorm (fun z => (ind m z : ℂ) * G z) p μ) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul hD (Or.inr (ENNReal.ofReal_ne_top (r := 2 * C)))
    rw [mul_zero] at h
    exact h
  refine isW01pZero_of_approx_four hF hFx fun N => ?_
  set q : ℝ≥0∞ := (N : ℝ≥0∞)⁻¹ with hq_def
  have hq : q ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top N)
  -- choose the scale
  obtain ⟨m, hmA, hmB, hmD⟩ := ((ENNReal.tendsto_nhds_zero.1 hA q (pos_iff_ne_zero.2 hq)).and
    ((eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (hB i) q (pos_iff_ne_zero.2 hq)).and
      (ENNReal.tendsto_nhds_zero.1 hD' q (pos_iff_ne_zero.2 hq)))).exists
  set ε := eps m with hε_def
  have hε : 0 < ε := heps_pos m
  -- choose the approximant
  have hφF' : Tendsto (fun n => ENNReal.ofReal (C * ε⁻¹) * eLpNorm (φ n - F) p μ) atTop
      (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul hφF (Or.inr (ENNReal.ofReal_ne_top (r := C * ε⁻¹)))
    rw [mul_zero] at h
    exact h
  obtain ⟨n, hn1, hn2, hn3⟩ := ((ENNReal.tendsto_nhds_zero.1 hφF q (pos_iff_ne_zero.2 hq)).and
    ((ENNReal.tendsto_nhds_zero.1 hφF' q (pos_iff_ne_zero.2 hq)).and
      (eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (hφFx i) q
        (pos_iff_ne_zero.2 hq)))).exists
  have hφd : Differentiable ℝ (φ n) := (hφs n).differentiable (by simp)
  have hcd : ContDiff ℝ (⊤ : ℕ∞) fun z : ℝ × (Fin d → ℝ) => z.2 k * ε⁻¹ := by fun_prop
  have hcutb : ∀ z, ‖(cut m z : ℂ)‖ ≤ 1 := by
    intro z
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (cutProfile_nonneg _)]
    exact cutProfile_le_one _
  have hcutC : Continuous fun z => (cut m z : ℂ) := Complex.continuous_ofReal.comp (hcutc m)
  set c' : Fin d → ℝ × (Fin d → ℝ) → ℂ := fun i z =>
    ((deriv cutProfile (z.2 k * ε⁻¹) * (ε⁻¹ * (Pi.single i (1 : ℝ) : Fin d → ℝ) k) : ℝ) : ℂ)
    with hc'_def
  have hc'c : ∀ i, Continuous (c' i) := fun i => Complex.continuous_ofReal.comp
    (((contDiff_cutProfile.continuous_deriv (by simp)).comp (hx.mul continuous_const)).mul
      continuous_const)
  have hc'b : ∀ i z, ‖c' i z‖ ≤ C * ε⁻¹ := by
    intro i z
    rw [hc'_def, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (inv_pos.2 hε)]
    have h2 : |(Pi.single i (1 : ℝ) : Fin d → ℝ) k| ≤ 1 := by
      by_cases hik : k = i
      · subst hik; simp
      · simp [hik]
    calc |deriv cutProfile (z.2 k * ε⁻¹)| * (ε⁻¹ * |(Pi.single i (1 : ℝ) : Fin d → ℝ) k|)
        ≤ C * (ε⁻¹ * 1) :=
          mul_le_mul (hC _) (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hε.le))
            (by positivity) hC0
      _ = C * ε⁻¹ := by ring
  have hdφc : ∀ i, Continuous fun z => fderiv ℝ (φ n) z (0, Pi.single i 1) := fun i =>
    ((hφs n).continuous_fderiv (by simp)).clm_apply continuous_const
  -- the four error terms
  have e1 : ∀ i, eLpNorm (fun z => (cut m z : ℂ) * (fderiv ℝ (φ n) z (0, Pi.single i 1) -
      Fx i z)) p μ ≤ q := fun i =>
    (eLpNorm_mono (hcutC.aestronglyMeasurable.mul
      ((hdφc i).aestronglyMeasurable.sub (hFx i).aestronglyMeasurable)) fun z => by
        change ‖(cut m z : ℂ) * (fderiv ℝ (φ n) z (0, Pi.single i 1) - Fx i z)‖ ≤ _
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hcutb z)).trans (hn3 i)
  have e3 : ∀ i, eLpNorm (fun z => c' i z * (φ n z - F z)) p μ ≤ q := by
    intro i
    refine le_trans ?_ hn2
    calc eLpNorm (fun z => c' i z * (φ n z - F z)) p μ
        ≤ eLpNorm (((C * ε⁻¹ : ℝ) : ℂ) • (φ n - F)) p μ := by
          refine eLpNorm_mono ((hc'c i).aestronglyMeasurable.mul
            ((hφs n).continuous.aestronglyMeasurable.sub hF.aestronglyMeasurable)) fun z => ?_
          change ‖c' i z * (φ n z - F z)‖ ≤ ‖((C * ε⁻¹ : ℝ) : ℂ) * (φ n z - F z)‖
          have hCe : ‖((C * ε⁻¹ : ℝ) : ℂ)‖ = C * ε⁻¹ := by
            rw [Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg hC0 (inv_nonneg.2 hε.le))]
          rw [norm_mul, norm_mul, hCe]
          exact mul_le_mul_of_nonneg_right (hc'b i z) (norm_nonneg _)
      _ = ENNReal.ofReal (C * ε⁻¹) * eLpNorm (φ n - F) p μ := by
          rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg hC0 (inv_nonneg.2 hε.le))]
  have e4 : ∀ i, eLpNorm (fun z => c' i z * F z) p μ ≤ q := by
    intro i
    refine le_trans ?_ hmD
    calc eLpNorm (fun z => c' i z * F z) p μ
        ≤ eLpNorm (((2 * C : ℝ) : ℂ) • fun z => (ind m z : ℂ) * G z) p μ := by
          refine eLpNorm_mono_ae ((hc'c i).aestronglyMeasurable.mul hF.aestronglyMeasurable) ?_
          filter_upwards [hQ, hFG] with z hz hzF
          rw [Pi.smul_apply, smul_eq_mul]
          by_cases hd : deriv cutProfile (z.2 k * ε⁻¹) = 0
          · have : c' i z = 0 := by simp [hc'_def, hd]
            rw [this, zero_mul, norm_zero]
            exact norm_nonneg _
          · have hs := mt deriv_cutProfile_eq_zero hd
            rw [not_or, not_lt, not_lt] at hs
            have hx2 : z.2 k ≤ 2 * ε := by
              have h := hs.2
              rw [← div_eq_mul_inv, div_le_iff₀ hε] at h
              linarith
            have hx2' : z.2 k ≤ 2 * eps m := hx2
            have hind1 : ind m z = 1 := by simp [hind, hx2']
            have hR : ‖((2 * C : ℝ) : ℂ) * (((1 : ℝ) : ℂ) * G z)‖ = 2 * C * ‖G z‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
                Real.norm_eq_abs, abs_one, one_mul, abs_of_nonneg (by linarith)]
            rw [hind1, hR, norm_mul]
            calc ‖c' i z‖ * ‖F z‖ ≤ (C * ε⁻¹) * (z.2 k * ‖G z‖) :=
                  mul_le_mul (hc'b i z) hzF (norm_nonneg _)
                    (mul_nonneg hC0 (inv_nonneg.2 hε.le))
              _ ≤ (C * ε⁻¹) * (2 * ε * ‖G z‖) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hx2 (norm_nonneg _))
                    (mul_nonneg hC0 (inv_nonneg.2 hε.le))
              _ = 2 * C * ‖G z‖ := by field_simp
      _ = ENNReal.ofReal (2 * C) * eLpNorm (fun z => (ind m z : ℂ) * G z) p μ := by
          rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * C)]
  -- the approximant `ζ(x_k/ε) φ_n`
  refine ⟨fun z => (cut m z : ℂ) * φ n z, ?_, (hφc n).mul_left, ?_, ?_, fun i => ?_⟩
  · exact (Complex.ofRealCLM.contDiff.comp (contDiff_cutProfile.comp hcd)).mul (hφs n)
  · have hsub : Function.support (fun z => (cut m z : ℂ)) ⊆
        {z : ℝ × (Fin d → ℝ) | ε ≤ z.2 k} := by
      intro z hz
      have h0 : cut m z ≠ 0 := fun h => hz (by simp [h])
      have h1 : ¬ z.2 k * ε⁻¹ ≤ 1 := fun h => h0 (cutProfile_of_le_one h)
      rw [not_le, ← div_eq_mul_inv, one_lt_div hε] at h1
      exact h1.le
    have hcl : IsClosed {z : ℝ × (Fin d → ℝ) | ε ≤ z.2 k} := isClosed_le continuous_const hx
    intro z hz
    exact lt_of_lt_of_le hε (closure_minimal hsub hcl (tsupport_mul_subset_left hz))
  · have hsplit : (fun z => (cut m z : ℂ) * φ n z) - F =
        (fun z => (cut m z : ℂ) * (φ n z - F z)) +
          fun z => ((cut m z - 1 : ℝ) : ℂ) * F z := by
      funext z; simp only [Pi.sub_apply, Pi.add_apply]; push_cast; ring
    rw [hsplit]
    refine (eLpNorm_add_le hp1).trans ?_
    have h1 : eLpNorm (fun z => (cut m z : ℂ) * (φ n z - F z)) p μ ≤ q :=
      (eLpNorm_mono (hcutC.aestronglyMeasurable.mul
        ((hφs n).continuous.aestronglyMeasurable.sub hF.aestronglyMeasurable)) fun z => by
          change ‖(cut m z : ℂ) * (φ n z - F z)‖ ≤ _
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (hcutb z)).trans hn1
    calc _ ≤ q + q := add_le_add h1 hmA
      _ ≤ 4 * q := by
          rw [← two_mul]
          exact mul_le_mul_of_nonneg_right (by norm_num) (zero_le)
  · have hfd : ∀ z, fderiv ℝ (fun z => (cut m z : ℂ) * φ n z) z (0, Pi.single i 1) =
        (cut m z : ℂ) * fderiv ℝ (φ n) z (0, Pi.single i 1) + φ n z * c' i z :=
      fun z => fderiv_cut_mul k hφd z i
    have hsplit : (fun z => fderiv ℝ (fun z => (cut m z : ℂ) * φ n z) z (0, Pi.single i 1) -
        Fx i z) =
        (fun z => (cut m z : ℂ) * (fderiv ℝ (φ n) z (0, Pi.single i 1) - Fx i z)) +
          (fun z => ((cut m z - 1 : ℝ) : ℂ) * Fx i z) +
          (fun z => c' i z * (φ n z - F z)) + fun z => c' i z * F z := by
      funext z; simp only [Pi.add_apply, hfd]; push_cast; ring
    rw [hsplit]
    calc _ ≤ eLpNorm ((fun z => (cut m z : ℂ) * (fderiv ℝ (φ n) z (0, Pi.single i 1) -
            Fx i z)) + (fun z => ((cut m z - 1 : ℝ) : ℂ) * Fx i z) +
            fun z => c' i z * (φ n z - F z)) p μ + eLpNorm (fun z => c' i z * F z) p μ :=
          eLpNorm_add_le hp1
      _ ≤ q + q + q + q := by
          gcongr
          · refine (eLpNorm_add_le hp1).trans (add_le_add ?_ (e3 i))
            exact (eLpNorm_add_le hp1).trans (add_le_add (e1 i) (hmB i))
          · exact e4 i
      _ = 4 * q := by ring

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
