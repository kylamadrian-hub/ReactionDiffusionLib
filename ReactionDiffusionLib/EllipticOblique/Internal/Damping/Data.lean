/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.EllipticOblique.Internal.Damping.Lift
public import ReactionDiffusionLib.EllipticOblique.IsW1pSobolevOn
public import ReactionDiffusionLib.EllipticOblique.IsW1pZeroOn
public import ReactionDiffusionLib.ParabolicOblique.IsLiftClassG
public import ReactionDiffusionLib.ParabolicOblique.IsW01pZero
public import ReactionDiffusionLib.Krylov.Internal.Ch02.Density
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Lifted boundary data on the cylinder `(0, ∞) × Ω`

For the derivation of the elliptic oblique/Robin estimate from the parabolic one (Krylov, GSM 96,
Exercise 5.2.3), the boundary data are lifted by the weight `e^{−εt}`:

* `isLiftClassG_liftE`: `g ∈ W^1_p(Ω)` (`IsW1pSobolevOn`) gives `ζ(t) g(x)` in the class `G` on
  `(T, ∞) × Ω`, with time derivative `ζ'(t) g(x)`; the approximants are `ζ(t) ψ_n(x)`;
* `isW01pZero_liftE`: `h ∈ W̊^1_p(Ω)` (`IsW1pZeroOn`) gives `e^{−εt} h(x) ∈ W̊^{0,1}_p((0, ∞) × Ω)`;
  the approximants are `χ_n(t) e^{−εt} φ_n(x)` with smooth cut-offs `χ_n ∈ C_c^∞((0, ∞))`,
  `χ_n → 1`.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Exercise 5.2.3 (pp. 121–122).
-/

@[expose] public section

namespace ReactionDiffusionLib.EllipticOblique.Internal

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.ParabolicOblique
open ReactionDiffusionLib.Krylov hiding gradNorm
open scoped ENNReal NNReal

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-! ### Derivatives of lifts -/

theorem contDiff_liftE {ζ : ℝ → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    {ψ : EuclideanSpace ℝ (Fin d) → ℂ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (liftE ζ ψ) := by
  unfold liftE
  exact (Complex.ofRealCLM.contDiff.comp (hζ.comp contDiff_fst)).mul
    (hψ.comp ((PiLp.contDiff_toLp).comp contDiff_snd))

theorem differentiable_liftE {ζ : ℝ → ℝ} (hζ : Differentiable ℝ ζ)
    {ψ : EuclideanSpace ℝ (Fin d) → ℂ} (hψ : Differentiable ℝ ψ) :
    Differentiable ℝ (liftE ζ ψ) := by
  unfold liftE
  exact (Complex.ofRealCLM.differentiable.comp (hζ.comp differentiable_fst)).mul
    (hψ.comp ((PiLp.contDiff_toLp (n := 1)).differentiable one_ne_zero |>.comp
      differentiable_snd))

/-- The time derivative of `ζ(t) ψ(x)`. -/
theorem fderiv_liftE_dirT {ζ ζ' : ℝ → ℝ} (hζ : ∀ t, HasDerivAt ζ (ζ' t) t)
    {ψ : EuclideanSpace ℝ (Fin d) → ℂ} (hψ : Differentiable ℝ ψ) (z : ℝ × (Fin d → ℝ)) :
    fderiv ℝ (liftE ζ ψ) z (1, 0) = liftE ζ' ψ z := by
  have hd : Differentiable ℝ ζ := fun t => (hζ t).differentiableAt
  have hL : HasLineDerivAt ℝ (liftE ζ ψ) (liftE ζ' ψ z) z (1, 0) := by
    have e : (fun t : ℝ => liftE ζ ψ (z + t • ((1 : ℝ), (0 : Fin d → ℝ)))) =
        fun t => (ζ (z.1 + t) : ℂ) * ψ (WithLp.toLp 2 z.2) := by
      funext t
      simp [liftE]
    have h1 : HasDerivAt (fun t => ζ (z.1 + t)) (ζ' z.1) 0 := by
      have := (hζ (z.1 + 0)).comp_const_add z.1 0
      simpa using this
    change HasDerivAt (fun t : ℝ => liftE ζ ψ (z + t • ((1 : ℝ), (0 : Fin d → ℝ)))) _ 0
    rw [e]
    exact h1.ofReal_comp.mul_const _
  exact ((differentiable_liftE hd hψ z).hasFDerivAt.hasLineDerivAt _).unique hL

/-- The spatial derivatives of `ζ(t) ψ(x)`. -/
theorem fderiv_liftE_dirX {ζ : ℝ → ℝ} (hζ : Differentiable ℝ ζ)
    {ψ : EuclideanSpace ℝ (Fin d) → ℂ} (hψ : Differentiable ℝ ψ) (i : Fin d)
    (z : ℝ × (Fin d → ℝ)) :
    fderiv ℝ (liftE ζ ψ) z (0, Pi.single i 1) =
      liftE ζ (fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1)) z := by
  have hL : HasLineDerivAt ℝ (liftE ζ ψ)
      (liftE ζ (fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1)) z) z (0, Pi.single i 1) := by
    have e : (fun t : ℝ => liftE ζ ψ (z + t • ((0 : ℝ), (Pi.single i 1 : Fin d → ℝ)))) =
        fun t => (ζ z.1 : ℂ) *
          ψ (WithLp.toLp 2 z.2 + t • EuclideanSpace.single i (1 : ℝ)) := by
      funext t
      simp [liftE, ← PiLp.toLp_single]
    have h1 : HasDerivAt (fun t : ℝ => ψ (WithLp.toLp 2 z.2 + t • EuclideanSpace.single i 1))
        (fderiv ℝ ψ (WithLp.toLp 2 z.2) (EuclideanSpace.single i 1)) 0 :=
      (hψ _).hasFDerivAt.hasLineDerivAt _
    change HasDerivAt (fun t : ℝ => liftE ζ ψ (z + t • ((0 : ℝ), (Pi.single i 1 : Fin d → ℝ))))
      _ 0
    rw [e]
    exact h1.const_mul _
  exact ((differentiable_liftE hζ hψ z).hasFDerivAt.hasLineDerivAt _).unique hL

/-! ### The class `G` -/

/-- **The lift of `g ∈ W^1_p(Ω)` by a smooth admissible weight is in the class `G`.** -/
theorem isLiftClassG_liftE {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞) (hΩ : MeasurableSet Ω)
    {T : WithBot ℝ} {ζ ζ' : ℝ → ℝ} (hw : Ch04c.IsWeight p T ζ ζ')
    (hs : ContDiff ℝ (⊤ : ℕ∞) ζ) {g : EuclideanSpace ℝ (Fin d) → ℂ}
    {Dg : Fin d → EuclideanSpace ℝ (Fin d) → ℂ} (hg : IsW1pSobolevOn p Ω g Dg) :
    IsLiftClassG p (parabolicCyl Ω T) (liftE ζ g) (liftE ζ' g) (fun i => liftE ζ (Dg i)) := by
  obtain ⟨hg0, hg1, ψ, hψ, c0, c1⟩ := hg
  have hc := hw.continuous
  have hc' := hw.continuous'
  have hdψ : ∀ n, Differentiable ℝ (ψ n) := fun n =>
    (hψ n).differentiable (by simp)
  have hζd : Differentiable ℝ ζ := fun t => (hw.hasDerivAt t).differentiableAt
  have mψ : ∀ n, AEStronglyMeasurable (ψ n) (volume.restrict Ω) := fun n =>
    (hψ n).continuous.aestronglyMeasurable
  refine ⟨memLp_liftE hp0 hpt hΩ hc hw.memLp hg0, memLp_liftE hp0 hpt hΩ hc' hw.memLp' hg0,
    fun i => memLp_liftE hp0 hpt hΩ hc hw.memLp (hg1 i), fun n => liftE ζ (ψ n),
    fun n => contDiff_liftE hs (hψ n), ?_, ?_, fun i => ?_⟩
  · exact tendsto_liftE hp0 hpt hΩ hc hw.memLp mψ hg0.aestronglyMeasurable c0
  · have e : ∀ n, (fun z => fderiv ℝ (liftE ζ (ψ n)) z (1, 0) - liftE ζ' g z) =
        liftE ζ' (ψ n) - liftE ζ' g := fun n => by
      funext z
      rw [fderiv_liftE_dirT hw.hasDerivAt (hdψ n)]
      rfl
    simp_rw [e]
    exact tendsto_liftE hp0 hpt hΩ hc' hw.memLp' mψ hg0.aestronglyMeasurable c0
  · have e : ∀ n, (fun z => fderiv ℝ (liftE ζ (ψ n)) z (0, Pi.single i 1) - liftE ζ (Dg i) z) =
        liftE ζ (fun x => fderiv ℝ (ψ n) x (EuclideanSpace.single i 1)) - liftE ζ (Dg i) :=
      fun n => by
        funext z
        rw [fderiv_liftE_dirX hζd (hdψ n)]
        rfl
    simp_rw [e]
    refine tendsto_liftE hp0 hpt hΩ hc hw.memLp (fun n => ?_) (hg1 i).aestronglyMeasurable (c1 i)
    exact ((hψ n).continuous_fderiv (by simp)).clm_apply continuous_const
      |>.aestronglyMeasurable

/-! ### Time cut-offs -/

/-- Smooth cut-offs `χ_n ∈ C_c^∞((0, ∞))`, equal to `1` on `[1/(n+2), 2n + 2 − 1/(n+2)]`. -/
noncomputable def tCut (n : ℕ) : ContDiffBump ((n : ℝ) + 1) :=
  ⟨(n : ℝ) + 1 - 1 / ((n : ℝ) + 2), (n : ℝ) + 1 - 1 / (2 * ((n : ℝ) + 2)), by
    have h : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
      gcongr
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)], by
    have h : 1 / (2 * ((n : ℝ) + 2)) < 1 / ((n : ℝ) + 2) := by
      gcongr
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith⟩

theorem pos_of_mem_tsupport_tCut {n : ℕ} {t : ℝ} (ht : t ∈ tsupport (tCut n)) : 0 < t := by
  rw [ContDiffBump.tsupport_eq, mem_closedBall, Real.dist_eq] at ht
  have h := (abs_le.1 ht).1
  have hpos : 0 < 1 / (2 * ((n : ℝ) + 2)) := by positivity
  change -((n : ℝ) + 1 - 1 / (2 * ((n : ℝ) + 2))) ≤ t - ((n : ℝ) + 1) at h
  linarith

theorem eventually_tCut_eq_one {t : ℝ} (ht : 0 < t) : ∀ᶠ n in atTop, tCut n t = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / t + t)
  refine eventually_atTop.2 ⟨N, fun n hn => (tCut n).one_of_mem_closedBall ?_⟩
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 / t < (n : ℝ) + 2 := by linarith [one_div_pos.2 ht]
  have h2 : 1 / ((n : ℝ) + 2) < t := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ ht] at h1
    linarith
  have h3 : t < n := by linarith [one_div_pos.2 ht]
  have h4 : 0 < 1 / ((n : ℝ) + 2) := by positivity
  rw [mem_closedBall, Real.dist_eq, abs_le]
  change -((n : ℝ) + 1 - 1 / ((n : ℝ) + 2)) ≤ t - ((n : ℝ) + 1) ∧
    t - ((n : ℝ) + 1) ≤ (n : ℝ) + 1 - 1 / ((n : ℝ) + 2)
  constructor <;> nlinarith

/-- The cut-off weights `χ_n(t) e^{−εt}`. -/
noncomputable def cutW (ε : ℝ) (n : ℕ) (t : ℝ) : ℝ := tCut n t * Ch04c.expW ε t

theorem contDiff_expW (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (Ch04c.expW ε) := by
  unfold Ch04c.expW
  fun_prop

theorem contDiff_cutW (ε : ℝ) (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (cutW ε n) :=
  (tCut n).contDiff.mul (contDiff_expW ε)

theorem abs_cutW_le (ε : ℝ) (n : ℕ) (t : ℝ) : |cutW ε n t| ≤ |Ch04c.expW ε t| := by
  rw [cutW, abs_mul, abs_of_nonneg (tCut n).nonneg]
  exact mul_le_of_le_one_left (abs_nonneg _) (tCut n).le_one

theorem tendsto_eLpNorm_cutW_sub {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => eLpNorm (cutW ε n - Ch04c.expW ε) p
      (volume.restrict (halfLine ((0 : ℝ) : WithBot ℝ)))) atTop (𝓝 0) := by
  set H : ℕ → ℝ → ℂ := fun n => (Ioi (0 : ℝ)).indicator
    fun t => (((tCut n t - 1) * Ch04c.expW ε t : ℝ) : ℂ)
  have hHm : ∀ n, AEStronglyMeasurable (H n) (volume.restrict (halfLine ((0 : ℝ) : WithBot ℝ))) :=
    fun n => by
      refine (Continuous.aestronglyMeasurable ?_).indicator measurableSet_Ioi
      exact Complex.continuous_ofReal.comp (((tCut n).continuous.sub continuous_const).mul
        (Ch04c.continuous_expW ε))
  have e : ∀ n, eLpNorm (cutW ε n - Ch04c.expW ε) p
      (volume.restrict (halfLine ((0 : ℝ) : WithBot ℝ))) =
      eLpNorm (H n) p (volume.restrict (halfLine ((0 : ℝ) : WithBot ℝ))) := fun n => by
    refine eLpNorm_congr_norm_ae (((contDiff_cutW ε n).continuous.sub
      (Ch04c.continuous_expW ε)).aestronglyMeasurable) (hHm n) ?_
    rw [Ch04c.halfLine_coe]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [H, indicator_of_mem ht, Complex.norm_real, Pi.sub_apply, cutW]
    congr 1
    ring
  simp_rw [e]
  refine tendsto_eLpNorm_zero_of_dominated hp0 hpt (f := fun t => (Ch04c.expW ε t : ℂ))
    (Ch04c.memLp_expW hε hp0 hpt).ofReal hHm (fun n t => ?_) (fun t => ?_)
  · by_cases ht : t ∈ Ioi (0 : ℝ)
    · simp only [H, indicator_of_mem ht, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      refine mul_le_of_le_one_left (abs_nonneg _) ?_
      rw [abs_le]
      constructor <;> linarith [(tCut n).nonneg (x := t), (tCut n).le_one (x := t)]
    · simp [H, indicator_of_notMem ht]
  · by_cases ht : t ∈ Ioi (0 : ℝ)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_tCut_eq_one ht] with n hn
      simp [H, indicator_of_mem ht, hn]
    · simp [H, indicator_of_notMem ht]

/-! ### `W̊^{0,1}_p` -/

theorem tendsto_liftE_cut {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ∞) (hΩ : MeasurableSet Ω)
    {T : WithBot ℝ} {ζn : ℕ → ℝ → ℝ} {ζ : ℝ → ℝ} (hζn : ∀ n, Continuous (ζn n))
    (hζ : Continuous ζ) (hle : ∀ n t, |ζn n t| ≤ |ζ t|)
    (hm : MemLp ζ p (volume.restrict (halfLine T)))
    (hcut : Tendsto (fun n => eLpNorm (ζn n - ζ) p (volume.restrict (halfLine T))) atTop (𝓝 0))
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℂ} {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : ∀ n, AEStronglyMeasurable (f n) (volume.restrict Ω)) (hg : MemLp g p (volume.restrict Ω))
    (h : Tendsto (fun n => eLpNorm (f n - g) p (volume.restrict Ω)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (liftE (ζn n) (f n) - liftE ζ g) p
      (volume.restrict (parabolicCyl Ω T))) atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hgm := hg.aestronglyMeasurable
  have split : ∀ n, liftE (ζn n) (f n) - liftE ζ g =
      liftE (ζn n) (f n - g) + liftE (ζn n - ζ) g := fun n => by
    funext z
    simp only [liftE, Pi.sub_apply, Pi.add_apply, Complex.ofReal_sub]
    ring
  have hb : ∀ n, eLpNorm (liftE (ζn n) (f n) - liftE ζ g) p
      (volume.restrict (parabolicCyl Ω T)) ≤
      eLpNorm ζ p (volume.restrict (halfLine T)) * eLpNorm (f n - g) p (volume.restrict Ω) +
        eLpNorm (ζn n - ζ) p (volume.restrict (halfLine T)) * eLpNorm g p (volume.restrict Ω) :=
    fun n => by
      rw [split]
      refine (eLpNorm_add_le hp1).trans ?_
      rw [eLpNorm_liftE hp0 hpt hΩ T (hζn n) ((hf n).sub hgm),
        eLpNorm_liftE hp0 hpt hΩ T ((hζn n).sub hζ) hgm]
      gcongr
      exact eLpNorm_mono (hζn n).aestronglyMeasurable fun t => by
        simpa [Real.norm_eq_abs] using hle n t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => zero_le) hb
  have := (ENNReal.Tendsto.const_mul h (Or.inr hm.eLpNorm_lt_top.ne)).add
    (ENNReal.Tendsto.mul_const hcut (Or.inr hg.eLpNorm_lt_top.ne))
  simpa using this

/-- **The lift of `h ∈ W̊^1_p(Ω)` by `e^{−εt}` is in `W̊^{0,1}_p((0, ∞) × Ω)`.** -/
theorem isW01pZero_liftE {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ∞) (hΩ : IsOpen Ω) {ε : ℝ}
    (hε : 0 < ε) {h : EuclideanSpace ℝ (Fin d) → ℂ} (hh : IsW1pZeroOn p Ω h) :
    IsW01pZero p (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ)) (liftE (Ch04c.expW ε) h) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hΩm := hΩ.measurableSet
  obtain ⟨hh0, Dh, φ, hDh, hφ, c0, c1⟩ := hh
  have hc := Ch04c.continuous_expW ε
  have hm := Ch04c.memLp_expW hε hp0 hpt
  have hcn : ∀ n, Continuous (cutW ε n) := fun n => (contDiff_cutW ε n).continuous
  have hdφ : ∀ n, Differentiable ℝ (φ n) := fun n => (hφ n).1.differentiable (by simp)
  have hcut := tendsto_eLpNorm_cutW_sub hp0 hpt hε
  refine ⟨memLp_liftE hp0 hpt hΩm hc hm hh0, fun i => liftE (Ch04c.expW ε) (Dh i),
    fun n => liftE (cutW ε n) (φ n), fun i => memLp_liftE hp0 hpt hΩm hc hm (hDh i),
    fun n => ⟨contDiff_liftE (contDiff_cutW ε n) (hφ n).1, ?_, ?_⟩, ?_, fun i => ?_⟩
  · -- compact support
    have hK : IsCompact (closedBall ((n : ℝ) + 1) (tCut n).rOut ×ˢ
        (WithLp.toLp 2 ⁻¹' tsupport (φ n))) :=
      (isCompact_closedBall _ _).prod
        ((PiLp.homeomorph 2 fun _ : Fin d => ℝ).symm.isCompact_preimage.2 (hφ n).2.1)
    refine HasCompactSupport.intro hK fun z hz => ?_
    simp only [liftE, cutW]
    rw [mem_prod, not_and_or] at hz
    rcases hz with hz | hz
    · rw [← ContDiffBump.tsupport_eq] at hz
      simp [image_eq_zero_of_notMem_tsupport hz]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  · -- support inside the cylinder
    have hsub : Function.support (liftE (cutW ε n) (φ n)) ⊆
        tsupport (tCut n) ×ˢ (WithLp.toLp 2 ⁻¹' tsupport (φ n)) := by
      intro z hz
      refine ⟨subset_tsupport _ fun h0 => hz ?_, subset_tsupport _ fun h0 => hz ?_⟩
      · simp [liftE, cutW, h0]
      · simp [liftE, cutW, h0]
    have hcl : IsClosed (tsupport (tCut n) ×ˢ (WithLp.toLp 2 ⁻¹' tsupport (φ n))) :=
      (isClosed_tsupport _).prod ((isClosed_tsupport _).preimage (PiLp.continuous_toLp 2 _))
    refine (closure_minimal hsub hcl).trans fun z hz => ?_
    rw [parabolicCyl_eq_prod, Ch04c.halfLine_coe]
    exact ⟨pos_of_mem_tsupport_tCut hz.1, (hφ n).2.2 hz.2⟩
  · exact tendsto_liftE_cut hp1 hpt hΩm hcn hc (abs_cutW_le ε) hm hcut
      (fun n => (hφ n).1.continuous.aestronglyMeasurable) hh0 c0
  · have e : ∀ n, (fun z => fderiv ℝ (liftE (cutW ε n) (φ n)) z (0, Pi.single i 1) -
        liftE (Ch04c.expW ε) (Dh i) z) =
        liftE (cutW ε n) (fun x => fderiv ℝ (φ n) x (EuclideanSpace.single i 1)) -
          liftE (Ch04c.expW ε) (Dh i) := fun n => by
      funext z
      rw [fderiv_liftE_dirX ((contDiff_cutW ε n).differentiable (by simp)) (hdφ n)]
      rfl
    simp_rw [e]
    refine tendsto_liftE_cut hp1 hpt hΩm hcn hc (abs_cutW_le ε) hm hcut (fun n => ?_) (hDh i)
      (c1 i)
    exact (((hφ n).1.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable

end ReactionDiffusionLib.EllipticOblique.Internal

end
