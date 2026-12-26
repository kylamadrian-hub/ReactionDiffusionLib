/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.SolvEst
public import ReactionDiffusionLib.ParabolicOblique.Internal.IVP.Restriction
public import ReactionDiffusionLib.ParabolicOblique.IsW01pZero
public import Mathlib.Analysis.Calculus.FDeriv.Const

/-!
# Extension by zero: zero initial data (Krylov, Definition 2.5.1)

Krylov, GSM 96, Definition 2.5.1: for `u ∈ W^{1,2}_p((0, T) × ℝ^d)`,
`u ∈ W̊^{1,2}_p` ("`u(0) = 0`")
means that `u` extended by zero for `t ≤ 0` belongs to `W^{1,2}_p((−∞, T) × ℝ^d)`. Here, for a
measurable `H` (in the application `H = {t > 0}`):

* `IsW12pSobolev.indicator_of_ae_zero`: if `u ∈ W^{1,2}_p(Ω)` and `u` and its derivatives
  vanish a.e. in `Ω \ H`, then the zero extensions `1_H u, 1_H u_t, …` are a `W^{1,2}_p(Ω)`
  tuple (this is how the solution of the backward problem, which vanishes for `s > 0` by
  uniqueness, yields a solution with zero data);
* `IsW12pSobolev.of_indicator`: conversely, if the zero extension is in `W^{1,2}_p(Ω')` and
  `Ω ⊆ Ω' ∩ H`, then `u ∈ W^{1,2}_p(Ω)` (restriction back to `(0, T)`);
* `IsW01pZero.indicator`: `h ∈ W̊^{0,1}_p(Q₁)` and `Q₁ ⊆ Q₂` give `1_{Q₁} h ∈ W̊^{0,1}_p(Q₂)`.
  This overlaps the existing `IsW01pZero.of_subset_of_eq_zero`
  (`Assembly/Regulariser/InteriorPieces.lean`), which takes `h = 0` on `Q₂ \ Q₁` instead of the
  indicator. It is kept here because that module imports the whole assembly (solvability,
  partitions of unity, finite-time machinery), far more than this leaf needs;
* `eLpNorm_indicator_restrict`, `memLp_indicator_restrict`: `L_p` norms of zero extensions.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.IVP

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal

variable {d : ℕ}

/-- `‖1_{Q₁} f‖_{L_p(Q₂)} = ‖f‖_{L_p(Q₁)}` for `Q₁ ⊆ Q₂`, `Q₁` measurable. -/
theorem eLpNorm_indicator_restrict {Q₁ Q₂ : Set (ℝ × (Fin d → ℝ))} (hQ₁ : MeasurableSet Q₁)
    (hsub : Q₁ ⊆ Q₂) (f : ℝ × (Fin d → ℝ) → ℂ) (p : ℝ≥0∞) :
    eLpNorm (Q₁.indicator f) p (volume.restrict Q₂) = eLpNorm f p (volume.restrict Q₁) := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hQ₁.nullMeasurableSet, Measure.restrict_restrict hQ₁,
    inter_eq_left.2 hsub]

theorem memLp_indicator_restrict {Q₁ Q₂ : Set (ℝ × (Fin d → ℝ))} (hQ₁ : MeasurableSet Q₁)
    (hsub : Q₁ ⊆ Q₂) {f : ℝ × (Fin d → ℝ) → ℂ} {p : ℝ≥0∞} (hf : MemLp f p (volume.restrict Q₁)) :
    MemLp (Q₁.indicator f) p (volume.restrict Q₂) := by
  rw [MemLp, eLpNorm_indicator_restrict hQ₁ hsub]
  exact hf

theorem indicator_ae_eq_of_ae_zero {Ω H : Set (ℝ × (Fin d → ℝ))} {f : ℝ × (Fin d → ℝ) → ℂ}
    (h : ∀ᵐ z ∂(volume.restrict Ω), z ∉ H → f z = 0) :
    f =ᵐ[volume.restrict Ω] H.indicator f := by
  filter_upwards [h] with z hz
  by_cases hzH : z ∈ H
  · rw [indicator_of_mem hzH]
  · rw [indicator_of_notMem hzH, hz hzH]

/-- **Extension by zero in `W^{1,2}_p`.** If `u` and its Sobolev derivatives vanish a.e. in
`Ω \ H`, the zero extensions from `H` form the same `W^{1,2}_p(Ω)` tuple. -/
theorem IsW12pSobolev.indicator_of_ae_zero {p : ℝ≥0∞} {Ω H : Set (ℝ × (Fin d → ℝ))}
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hu : IsW12pSobolev p Ω u ut ux uxx)
    (h0 : ∀ᵐ z ∂(volume.restrict Ω), z ∉ H →
      u z = 0 ∧ ut z = 0 ∧ (∀ i, ux i z = 0) ∧ ∀ i j, uxx i j z = 0) :
    IsW12pSobolev p Ω (H.indicator u) (H.indicator ut) (fun i => H.indicator (ux i))
      (fun i j => H.indicator (uxx i j)) :=
  Krylov.IsW12pSobolev.congr_ae hu
    (indicator_ae_eq_of_ae_zero (h0.mono fun _ h hz => (h hz).1))
    (indicator_ae_eq_of_ae_zero (h0.mono fun _ h hz => (h hz).2.1))
    (fun i => indicator_ae_eq_of_ae_zero (h0.mono fun _ h hz => (h hz).2.2.1 i))
    (fun i j => indicator_ae_eq_of_ae_zero (h0.mono fun _ h hz => (h hz).2.2.2 i j))

theorem indicator_ae_eq_self_of_subset {Ω H : Set (ℝ × (Fin d → ℝ))} (hΩ : MeasurableSet Ω)
    (hsub : Ω ⊆ H) (f : ℝ × (Fin d → ℝ) → ℂ) :
    H.indicator f =ᵐ[volume.restrict Ω] f :=
  (ae_restrict_iff' hΩ).2 (Eventually.of_forall fun _ hz => indicator_of_mem (hsub hz) _)

/-- **Restriction of a zero extension.** If the zero extension from `H` is in `W^{1,2}_p(Ω')`
and `Ω ⊆ Ω' ∩ H` is measurable, then `u ∈ W^{1,2}_p(Ω)` (`IsW12pSobolev.mono` is Krylov's
restriction). -/
theorem IsW12pSobolev.of_indicator {p : ℝ≥0∞} {Ω Ω' H : Set (ℝ × (Fin d → ℝ))}
    (hΩ : MeasurableSet Ω) (hΩ' : Ω ⊆ Ω') (hH : Ω ⊆ H)
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p Ω' (H.indicator u) (H.indicator ut) (fun i => H.indicator (ux i))
      (fun i j => H.indicator (uxx i j))) :
    IsW12pSobolev p Ω u ut ux uxx :=
  Krylov.IsW12pSobolev.congr_ae (Krylov.IsW12pSobolev.mono hu hΩ')
    (indicator_ae_eq_self_of_subset hΩ hH u) (indicator_ae_eq_self_of_subset hΩ hH ut)
    (fun i => indicator_ae_eq_self_of_subset hΩ hH (ux i))
    (fun i j => indicator_ae_eq_self_of_subset hΩ hH (uxx i j))

theorem fderiv_apply_eq_zero_of_notMem_tsupport {φ : ℝ × (Fin d → ℝ) → ℂ}
    {z : ℝ × (Fin d → ℝ)} (hz : z ∉ tsupport φ) (w : ℝ × (Fin d → ℝ)) :
    fderiv ℝ φ z w = 0 := by
  have h : fderiv ℝ φ z = 0 := by
    by_contra hne
    exact hz (support_fderiv_subset ℝ hne)
  simp [h]

/-- **Extension by zero in `W̊^{0,1}_p`**: `h ∈ W̊^{0,1}_p(Q₁)`, `Q₁ ⊆ Q₂` measurable, give
`1_{Q₁} h ∈ W̊^{0,1}_p(Q₂)` (the same approximants, supported in `Q₁`). -/
theorem IsW01pZero.indicator {p : ℝ≥0∞} {Q₁ Q₂ : Set (ℝ × (Fin d → ℝ))}
    (hQ₁ : MeasurableSet Q₁) (hsub : Q₁ ⊆ Q₂) {h : ℝ × (Fin d → ℝ) → ℂ}
    (hh : IsW01pZero p Q₁ h) : IsW01pZero p Q₂ (Q₁.indicator h) := by
  obtain ⟨hL, hx, φ, hxL, hφ, hc, hcx⟩ := hh
  refine ⟨memLp_indicator_restrict hQ₁ hsub hL, fun i => Q₁.indicator (hx i), φ,
    fun i => memLp_indicator_restrict hQ₁ hsub (hxL i),
    fun n => ⟨(hφ n).1, (hφ n).2.1, (hφ n).2.2.trans hsub⟩, ?_, fun i => ?_⟩
  · refine hc.congr fun n => ?_
    rw [← eLpNorm_indicator_restrict hQ₁ hsub]
    congr 1
    ext z
    by_cases hz : z ∈ Q₁
    · simp [indicator_of_mem hz]
    · have hzt : z ∉ tsupport (φ n) := fun h' => hz ((hφ n).2.2 h')
      simp [indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport hzt]
  · refine (hcx i).congr fun n => ?_
    rw [← eLpNorm_indicator_restrict hQ₁ hsub]
    congr 1
    ext z
    by_cases hz : z ∈ Q₁
    · simp [indicator_of_mem hz]
    · have hzt : z ∉ tsupport (φ n) := fun h' => hz ((hφ n).2.2 h')
      simp [indicator_of_notMem hz, fderiv_apply_eq_zero_of_notMem_tsupport hzt]

end ReactionDiffusionLib.ParabolicOblique.IVP

end
