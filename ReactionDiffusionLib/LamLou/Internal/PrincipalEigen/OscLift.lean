/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.EllipticOblique.Internal.Damping.Data
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Oscillating time weights for the parabolic cylinder `(0, ∞) × Ω`

For the bound on the imaginary parts of the eigenvalues in the proof of Lam–Lou, Theorem 1.3.6
(item 2), an eigenfunction `φ` is lifted to `ζ(t) e^{iτt} φ(x)` on `(0, ∞) × Ω`, with a fixed
smooth bump `ζ` supported in `[1, 3]`. In real terms the weights are `ζ(t) cos τt` and
`ζ(t) sin τt` (`oscC`, `oscS`), with derivatives `oscC'`, `oscS'`.

* `isWeight_of_hasCompactSupport`: a `C¹` weight with compact support is admissible
  (`Ch04c.IsWeight`).
* `isW01pZero_liftE_of_tsupport`: for `h ∈ W̊^1_p(Ω)` and a smooth weight `ω` with compact support
  in `(0, ∞)`, `ω(t) h(x) ∈ W̊^{0,1}_p((0, ∞) × Ω)`.
* `isW01pZero_const_smul`.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Definition 8.1.1, Exercise 5.2.3.
* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, proof of
  Theorem 1.3.6.
-/

public section

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.ParabolicOblique
open ReactionDiffusionLib.Krylov hiding gradNorm
open ReactionDiffusionLib.EllipticOblique ReactionDiffusionLib.EllipticOblique.Internal
open scoped ENNReal NNReal

namespace ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

variable {d : ℕ}

/-- `W̊^{0,1}_p(Q)` is closed under multiplication by complex constants. -/
theorem isW01pZero_const_smul {p : ℝ≥0∞} {Q : Set (ℝ × (Fin d → ℝ))}
    {h : ℝ × (Fin d → ℝ) → ℂ} (hh : IsW01pZero p Q h) (c : ℂ) : IsW01pZero p Q (c • h) := by
  obtain ⟨m, hx, φ, hxL, hφ, c0, c1⟩ := hh
  refine ⟨m.const_smul c, fun i => c • hx i, fun n => c • φ n, fun i => (hxL i).const_smul c,
    fun n => ⟨(hφ n).1.const_smul c, ?_, ?_⟩, tendsto_eLpNorm_smul_sub_smul c0 c, fun i => ?_⟩
  · change HasCompactSupport ((fun y => c • y) ∘ φ n)
    exact (hφ n).2.1.comp_left (smul_zero c)
  · change tsupport ((fun y => c • y) ∘ φ n) ⊆ Q
    exact (tsupport_comp_subset (smul_zero c) _).trans (hφ n).2.2
  · have e : ∀ n, (fun z => fderiv ℝ (c • φ n) z (0, Pi.single i 1) - (c • hx i) z) =
        c • (fun z => fderiv ℝ (φ n) z (0, Pi.single i 1)) - c • hx i := fun n => by
      funext z
      rw [fderiv_const_smul ((hφ n).1.differentiable (by simp) z)]
      rfl
    simp_rw [e]
    exact tendsto_eLpNorm_smul_sub_smul (c1 i) c

/-- A `C¹` weight with compact support is admissible. -/
theorem isWeight_of_hasCompactSupport {p : ℝ≥0∞} {T : WithBot ℝ} {ζ ζ' : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt ζ (ζ' t) t) (hc' : Continuous ζ') (hs : HasCompactSupport ζ)
    (hs' : HasCompactSupport ζ') : Ch04c.IsWeight p T ζ ζ' := by
  have hc : Continuous ζ := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  obtain ⟨C', hC'⟩ := hc'.bounded_above_of_compact_support hs'
  exact ⟨hd, hc', ⟨C, fun t _ => by simpa using hC t⟩, ⟨C', fun t _ => by simpa using hC' t⟩,
    (hc.memLp_of_hasCompactSupport hs).restrict _, (hc'.memLp_of_hasCompactSupport hs').restrict _⟩

variable {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- **The lift of `h ∈ W̊^1_p(Ω)` by a smooth weight with compact support in `(0, ∞)` is in
`W̊^{0,1}_p((0, ∞) × Ω)`.** The approximants are `ω(t) φ_n(x)`. -/
theorem isW01pZero_liftE_of_tsupport {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ∞) (hΩ : IsOpen Ω)
    {ω : ℝ → ℝ} (hω : ContDiff ℝ (⊤ : ℕ∞) ω) (hωc : HasCompactSupport ω)
    (hωs : tsupport ω ⊆ Ioi 0) {h : EuclideanSpace ℝ (Fin d) → ℂ} (hh : IsW1pZeroOn p Ω h) :
    IsW01pZero p (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ)) (liftE ω h) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hΩm := hΩ.measurableSet
  obtain ⟨hh0, Dh, φ, hDh, hφ, c0, c1⟩ := hh
  have hc : Continuous ω := hω.continuous
  have hm : MemLp ω p (volume.restrict (halfLine ((0 : ℝ) : WithBot ℝ))) :=
    (hc.memLp_of_hasCompactSupport hωc).restrict _
  have hdφ : ∀ n, Differentiable ℝ (φ n) := fun n => (hφ n).1.differentiable (by simp)
  have hdω : Differentiable ℝ ω := hω.differentiable (by simp)
  refine ⟨memLp_liftE hp0 hpt hΩm hc hm hh0, fun i => liftE ω (Dh i),
    fun n => liftE ω (φ n), fun i => memLp_liftE hp0 hpt hΩm hc hm (hDh i),
    fun n => ⟨contDiff_liftE hω (hφ n).1, ?_, ?_⟩, ?_, fun i => ?_⟩
  · have hK : IsCompact (tsupport ω ×ˢ (WithLp.toLp 2 ⁻¹' tsupport (φ n))) :=
      hωc.prod ((PiLp.homeomorph 2 fun _ : Fin d => ℝ).symm.isCompact_preimage.2 (hφ n).2.1)
    refine HasCompactSupport.intro hK fun z hz => ?_
    simp only [liftE]
    rw [mem_prod, not_and_or] at hz
    rcases hz with hz | hz
    · simp [image_eq_zero_of_notMem_tsupport hz]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  · have hsub : Function.support (liftE ω (φ n)) ⊆
        tsupport ω ×ˢ (WithLp.toLp 2 ⁻¹' tsupport (φ n)) := by
      intro z hz
      refine ⟨subset_tsupport _ fun h0 => hz ?_, subset_tsupport _ fun h0 => hz ?_⟩
      · simp [liftE, h0]
      · simp [liftE, h0]
    have hcl : IsClosed (tsupport ω ×ˢ (WithLp.toLp 2 ⁻¹' tsupport (φ n))) :=
      (isClosed_tsupport _).prod ((isClosed_tsupport _).preimage (PiLp.continuous_toLp 2 _))
    refine (closure_minimal hsub hcl).trans fun z hz => ?_
    rw [parabolicCyl_eq_prod, Ch04c.halfLine_coe]
    exact ⟨hωs hz.1, (hφ n).2.2 hz.2⟩
  · exact tendsto_liftE hp0 hpt hΩm hc hm (fun n => (hφ n).1.continuous.aestronglyMeasurable)
      hh0.aestronglyMeasurable c0
  · have e : ∀ n, (fun z => fderiv ℝ (liftE ω (φ n)) z (0, Pi.single i 1) -
        liftE ω (Dh i) z) =
        liftE ω (fun x => fderiv ℝ (φ n) x (EuclideanSpace.single i 1)) - liftE ω (Dh i) :=
      fun n => by
        funext z
        rw [fderiv_liftE_dirX hdω (hdφ n)]
        rfl
    simp_rw [e]
    refine tendsto_liftE hp0 hpt hΩm hc hm (fun n => ?_) (hDh i).aestronglyMeasurable (c1 i)
    exact (((hφ n).1.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable

/-- The fixed bump `ζ` of the oscillating weights, supported in `[1, 3]`. -/
noncomputable def oscBump : ContDiffBump (2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

theorem contDiff_oscBump : ContDiff ℝ (⊤ : ℕ∞) (oscBump : ℝ → ℝ) := oscBump.contDiff

theorem tsupport_oscBump : tsupport (oscBump : ℝ → ℝ) ⊆ Ioi 0 := by
  rw [oscBump.tsupport_eq]
  intro t ht
  have := (Real.dist_eq t 2 ▸ mem_closedBall.1 ht : |t - 2| ≤ oscBump.rOut)
  have h1 : oscBump.rOut = 1 := rfl
  rw [h1, abs_le] at this
  exact mem_Ioi.2 (by linarith [this.1])

/-- `ζ(t) cos τt`. -/
@[expose] noncomputable def oscC (τ : ℝ) (t : ℝ) : ℝ := oscBump t * Real.cos (τ * t)

/-- `ζ(t) sin τt`. -/
@[expose] noncomputable def oscS (τ : ℝ) (t : ℝ) : ℝ := oscBump t * Real.sin (τ * t)

/-- The derivative of `oscC τ`. -/
@[expose] noncomputable def oscC' (τ : ℝ) (t : ℝ) : ℝ :=
  deriv (oscBump : ℝ → ℝ) t * Real.cos (τ * t) - τ * (oscBump t * Real.sin (τ * t))

/-- The derivative of `oscS τ`. -/
@[expose] noncomputable def oscS' (τ : ℝ) (t : ℝ) : ℝ :=
  deriv (oscBump : ℝ → ℝ) t * Real.sin (τ * t) + τ * (oscBump t * Real.cos (τ * t))

theorem hasDerivAt_oscC (τ t : ℝ) : HasDerivAt (oscC τ) (oscC' τ t) t := by
  have h1 := (contDiff_oscBump.differentiable (by simp) t).hasDerivAt
  have h2 := (Real.hasDerivAt_cos (τ * t)).comp t ((hasDerivAt_id t).const_mul τ)
  refine (h1.mul h2).congr_deriv ?_
  simp only [oscC', Function.comp_apply, mul_one]
  ring

theorem hasDerivAt_oscS (τ t : ℝ) : HasDerivAt (oscS τ) (oscS' τ t) t := by
  have h1 := (contDiff_oscBump.differentiable (by simp) t).hasDerivAt
  have h2 := (Real.hasDerivAt_sin (τ * t)).comp t ((hasDerivAt_id t).const_mul τ)
  refine (h1.mul h2).congr_deriv ?_
  simp only [oscS', Function.comp_apply, mul_one]
  ring

theorem contDiff_oscC (τ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (oscC τ) :=
  contDiff_oscBump.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

theorem contDiff_oscS (τ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (oscS τ) :=
  contDiff_oscBump.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

/-- `ζ` and `ζ'` vanish off `tsupport ζ`. -/
theorem oscBump_eq_zero {t : ℝ} (ht : t ∉ tsupport (oscBump : ℝ → ℝ)) :
    oscBump t = 0 ∧ deriv (oscBump : ℝ → ℝ) t = 0 :=
  ⟨image_eq_zero_of_notMem_tsupport ht,
    image_eq_zero_of_notMem_tsupport fun h => ht (tsupport_deriv_subset h)⟩

theorem tsupport_oscC_subset (τ : ℝ) : tsupport (oscC τ) ⊆ tsupport (oscBump : ℝ → ℝ) :=
  closure_minimal (fun t ht => subset_tsupport _ fun h0 => ht (by simp [oscC, h0]))
    (isClosed_tsupport _)

theorem tsupport_oscS_subset (τ : ℝ) : tsupport (oscS τ) ⊆ tsupport (oscBump : ℝ → ℝ) :=
  closure_minimal (fun t ht => subset_tsupport _ fun h0 => ht (by simp [oscS, h0]))
    (isClosed_tsupport _)

theorem hasCompactSupport_oscC (τ : ℝ) : HasCompactSupport (oscC τ) :=
  oscBump.hasCompactSupport.mono' ((subset_tsupport _).trans (tsupport_oscC_subset τ))

theorem hasCompactSupport_oscS (τ : ℝ) : HasCompactSupport (oscS τ) :=
  oscBump.hasCompactSupport.mono' ((subset_tsupport _).trans (tsupport_oscS_subset τ))

theorem hasCompactSupport_oscC' (τ : ℝ) : HasCompactSupport (oscC' τ) := by
  refine oscBump.hasCompactSupport.mono' fun t ht => ?_
  by_contra h
  obtain ⟨h1, h2⟩ := oscBump_eq_zero h
  exact ht (by simp [oscC', h1, h2])

theorem hasCompactSupport_oscS' (τ : ℝ) : HasCompactSupport (oscS' τ) := by
  refine oscBump.hasCompactSupport.mono' fun t ht => ?_
  by_contra h
  obtain ⟨h1, h2⟩ := oscBump_eq_zero h
  exact ht (by simp [oscS', h1, h2])

theorem continuous_oscC' (τ : ℝ) : Continuous (oscC' τ) :=
  ((contDiff_oscBump.continuous_deriv (by simp)).mul
    (Real.continuous_cos.comp (continuous_const.mul continuous_id))).sub
    (continuous_const.mul (contDiff_oscBump.continuous.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))))

theorem continuous_oscS' (τ : ℝ) : Continuous (oscS' τ) :=
  ((contDiff_oscBump.continuous_deriv (by simp)).mul
    (Real.continuous_sin.comp (continuous_const.mul continuous_id))).add
    (continuous_const.mul (contDiff_oscBump.continuous.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))))

theorem isWeight_oscC {p : ℝ≥0∞} {T : WithBot ℝ} (τ : ℝ) :
    Ch04c.IsWeight p T (oscC τ) (oscC' τ) :=
  isWeight_of_hasCompactSupport (hasDerivAt_oscC τ) (continuous_oscC' τ)
    (hasCompactSupport_oscC τ) (hasCompactSupport_oscC' τ)

theorem isWeight_oscS {p : ℝ≥0∞} {T : WithBot ℝ} (τ : ℝ) :
    Ch04c.IsWeight p T (oscS τ) (oscS' τ) :=
  isWeight_of_hasCompactSupport (hasDerivAt_oscS τ) (continuous_oscS' τ)
    (hasCompactSupport_oscS τ) (hasCompactSupport_oscS' τ)

end ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

end
