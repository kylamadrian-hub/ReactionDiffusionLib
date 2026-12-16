/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.EllipticOblique.Internal.Existence.Solution
public import ReactionDiffusionLib.EllipticOblique.IsW1pZeroOn
public import TauCeti.Analysis.Calculus.ParametricIntegral.CompactSupport

/-!
# Time averages of `W̊^{0,1}_p(Q₀)` functions

Step (i).5 of the derivation (existence part of `elliptic_obliqueRobin_W2p`): if
`h ∈ W̊^{0,1}_p(Q₀)`, then `tavg h ∈ W̊^1_p(Ω)` (`isW1pZeroOn_tavg`). The approximants are the
averages of those of `h`: an average `x ↦ ∫_0^1 e^t φ(t, x) dt` of a smooth `φ` with compact
support in `Q₀` is smooth (`contDiff_avgE`, differentiation under the integral sign with a fixed
compact support, TauCeti), has compact support in `Ω` (the projection of `tsupport φ`), and its
spatial derivatives are the averages of those of `φ`.

## Main statements

* `contDiff_avgE`, `fderiv_tavg_single`, `isW1pZeroOn_tavg`, `IsW1pZeroOn.congr_ae`.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Definition 8.1.1.
-/

@[expose] public section

namespace ReactionDiffusionLib.EllipticOblique.Existence

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique
open scoped ENNReal ContDiff

variable {d : ℕ}

/-- The vector-valued weighted time average `x ↦ ∫_0^1 e^t φ(t, x) dt`. -/
noncomputable def avgE {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : ℝ × (Fin d → ℝ) → E) (x : EuclideanSpace ℝ (Fin d)) : E :=
  ∫ t in Ioo (0 : ℝ) 1, Real.exp t • φ (t, WithLp.ofLp x)

/-- `x ↦ (0, x)` from `EuclideanSpace` to `ℝ × (Fin d → ℝ)`. -/
noncomputable def embX : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ × (Fin d → ℝ) :=
  (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ)).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ) :
      EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ))

theorem embX_apply (x : EuclideanSpace ℝ (Fin d)) : embX x = (0, WithLp.ofLp x) := rfl

theorem hasFDerivAt_avgE {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {φ : ℝ × (Fin d → ℝ) → E} (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (avgE φ) (avgE (fun z => (fderiv ℝ φ z).comp embX) x) x := by
  set K : Set ℝ := Prod.fst '' tsupport φ
  have hK : IsCompact K := hφs.isCompact.image continuous_fst
  have hcf : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by norm_num)
  have key := TauCeti.hasFDerivAt_integral_of_compact_support
    (μ := volume.restrict (Ioo (0 : ℝ) 1)) (U := univ) (t₀ := x) (K := K)
    (D := fun x t => Real.exp t • φ (t, WithLp.ofLp x))
    (D₁ := fun x t => Real.exp t • (fderiv ℝ φ (t, WithLp.ofLp x)).comp embX)
    univ_mem hK ?_ ?_ ?_ ?_
  · exact key
  · intro x _
    exact Real.continuous_exp.smul (hφ.continuous.comp
      (continuous_id.prodMk continuous_const))
  · refine Continuous.continuousOn ?_
    exact (Real.continuous_exp.comp continuous_snd).smul
      ((hcf.comp (continuous_snd.prodMk ((PiLp.continuous_ofLp 2 _).comp
        continuous_fst))).clm_comp continuous_const)
  · intro x _ t
    have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) => ((t, WithLp.ofLp x) :
        ℝ × (Fin d → ℝ))) embX x := by
      have := (embX (d := d)).hasFDerivAt (x := x) |>.const_add ((t, 0) : ℝ × (Fin d → ℝ))
      convert this using 1
      funext y
      simp [embX_apply]
    exact ((hφ.differentiable (by norm_num) _).hasFDerivAt.comp x h1).const_smul
      (Real.exp t)
  · intro x _ t ht
    have : φ (t, WithLp.ofLp x) = 0 := by
      by_contra hne
      exact ht ⟨(t, WithLp.ofLp x), subset_tsupport _ hne, rfl⟩
    simp [this]

theorem contDiff_avgE (n : ℕ) : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {φ : ℝ × (Fin d → ℝ) → E}, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ContDiff ℝ n (avgE φ) := by
  induction n with
  | zero =>
    intro E _ _ _ φ hφ hφs
    have h1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun x =>
      (hasFDerivAt_avgE h1 hφs x).continuousAt)
  | succ n ih =>
    intro E _ _ _ φ hφ hφs
    have h1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
    refine contDiff_succ_iff_hasFDerivAt.2 ⟨_, ?_, fun x => hasFDerivAt_avgE h1 hφs x⟩
    refine ih ((hφ.fderiv_right (m := ∞) le_rfl).clm_comp contDiff_const) ?_
    exact (hφs.fderiv (𝕜 := ℝ)).comp_left (g := fun L => L.comp embX) (by simp)

theorem tavg_eq_avgE (φ : ℝ × (Fin d → ℝ) → ℂ) : tavg φ = avgE φ := by
  funext x
  simp only [tavg, avgE, Complex.real_smul]

theorem contDiff_tavg {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφs : HasCompactSupport φ) : ContDiff ℝ (⊤ : ℕ∞) (tavg φ) := by
  rw [tavg_eq_avgE]
  exact contDiff_infty.2 fun n => contDiff_avgE n hφ hφs

theorem fderiv_tavg_single {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφs : HasCompactSupport φ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    fderiv ℝ (tavg φ) x (EuclideanSpace.single i 1) =
      tavg (fun z => fderiv ℝ φ z (0, Pi.single i 1)) x := by
  have h1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  rw [tavg_eq_avgE, (hasFDerivAt_avgE h1 hφs x).fderiv, avgE,
    ContinuousLinearMap.integral_apply]
  · simp only [tavg, FunLike.coe_smul, ContinuousLinearMap.coe_comp,
      Pi.smul_apply, Function.comp_apply, embX_apply, Complex.real_smul]
    simp
  · have hc : Continuous fun t : ℝ =>
        Real.exp t • (fderiv ℝ φ (t, WithLp.ofLp x)).comp (embX (d := d)) :=
      Real.continuous_exp.smul (((h1.continuous_fderiv (by norm_num)).comp
        (continuous_id.prodMk continuous_const)).clm_comp continuous_const)
    exact (hc.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self

theorem tsupport_tavg_subset {Ω : Set (EuclideanSpace ℝ (Fin d))} {φ : ℝ × (Fin d → ℝ) → ℂ}
    (hφs : HasCompactSupport φ) (hφQ : tsupport φ ⊆ parabolicCyl Ω ((0 : ℝ) : WithBot ℝ)) :
    tsupport (tavg φ) ⊆ (fun z : ℝ × (Fin d → ℝ) => WithLp.toLp 2 z.2) '' tsupport φ ∧
      (fun z : ℝ × (Fin d → ℝ) => WithLp.toLp 2 z.2) '' tsupport φ ⊆ Ω := by
  set π := fun z : ℝ × (Fin d → ℝ) => WithLp.toLp 2 z.2
  have hπ : Continuous π := (PiLp.continuous_toLp 2 _).comp continuous_snd
  have hK : IsCompact (π '' tsupport φ) := hφs.isCompact.image hπ
  refine ⟨closure_minimal (fun x hx => ?_) hK.isClosed, ?_⟩
  · by_contra hxK
    apply hx
    refine setIntegral_eq_zero_of_forall_eq_zero fun t _ => ?_
    have : φ (t, WithLp.ofLp x) = 0 := by
      by_contra hne
      exact hxK ⟨(t, WithLp.ofLp x), subset_tsupport _ hne, by simp [π]⟩
    simp [this]
  · rintro _ ⟨z, hz, rfl⟩
    exact (mem_Q0.1 (hφQ hz)).2

/-- `W̊^1_p(Ω)` depends only on the class of `h` in `L^0(Ω)`. -/
theorem IsW1pZeroOn.congr_ae {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {h h' : EuclideanSpace ℝ (Fin d) → ℂ} (H : IsW1pZeroOn p Ω h)
    (he : h =ᵐ[volume.restrict Ω] h') : IsW1pZeroOn p Ω h' := by
  obtain ⟨hh, Dh, φ, hDh, hφ, hc, hcx⟩ := H
  refine ⟨(memLp_congr_ae he).1 hh, Dh, φ, hDh, hφ, hc.congr fun n => ?_, hcx⟩
  exact eLpNorm_congr_ae (EventuallyEq.rfl.sub he)

/-- **Averages of `W̊^{0,1}_p(Q₀)` functions are in `W̊^1_p(Ω)`.** -/
theorem isW1pZeroOn_tavg {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {h : ℝ × (Fin d → ℝ) → ℂ} (H : IsW01pZero p (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ)) h) :
    IsW1pZeroOn p Ω (tavg h) := by
  have hΩm := hΩ.measurableSet
  have hΩv : volume Ω ≠ ⊤ := hΩb.measure_lt_top.ne
  obtain ⟨hh, hx, φ, hxL, hφ, hc, hcx⟩ := H
  have hφL : ∀ n, MemLp (φ n) p (volume.restrict (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ))) :=
    fun n => ((hφ n).1.continuous.memLp_of_hasCompactSupport (μ := volume) (hφ n).2.1).restrict _
  have hdφL : ∀ n i, MemLp (fun z => fderiv ℝ (φ n) z (0, Pi.single i 1)) p
      (volume.restrict (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ))) := fun n i =>
    ((((hφ n).1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (μ := volume) (((hφ n).2.1.fderiv (𝕜 := ℝ)).comp_left
        (g := fun L => L (0, Pi.single i 1)) (by simp))).restrict _
  refine ⟨memLp_tavg hp1 hp hΩm hh, fun i => tavg (hx i), fun n => tavg (φ n),
    fun i => memLp_tavg hp1 hp hΩm (hxL i), fun n => ⟨contDiff_tavg (hφ n).1 (hφ n).2.1, ?_, ?_⟩,
    tendsto_tavg hp1 hp hΩm hΩv hφL hh hc, fun i => ?_⟩
  · obtain ⟨h1, h2⟩ := tsupport_tavg_subset (hφ n).2.1 (hφ n).2.2
    exact (((hφ n).2.1.isCompact.image ((PiLp.continuous_toLp 2 _).comp
      continuous_snd)).of_isClosed_subset (isClosed_tsupport _) h1)
  · obtain ⟨h1, h2⟩ := tsupport_tavg_subset (hφ n).2.1 (hφ n).2.2
    exact h1.trans h2
  · have e : ∀ n, (fun x => fderiv ℝ (tavg (φ n)) x (EuclideanSpace.single i 1) - tavg (hx i) x)
        = tavg (fun z => fderiv ℝ (φ n) z (0, Pi.single i 1)) - tavg (hx i) := fun n => by
      funext x
      rw [Pi.sub_apply, fderiv_tavg_single (hφ n).1 (hφ n).2.1]
    simp only [e]
    exact tendsto_tavg hp1 hp hΩm hΩv (fun n => hdφL n i) (hxL i) (hcx i)

end ReactionDiffusionLib.EllipticOblique.Existence

end
