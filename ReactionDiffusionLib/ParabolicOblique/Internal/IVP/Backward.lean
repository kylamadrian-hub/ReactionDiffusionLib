/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.HessianNorm
public import ReactionDiffusionLib.ParabolicOblique.GradNorm
public import ReactionDiffusionLib.ParabolicOblique.Internal.IVP.Reversal

/-!
# The backward problem: solvability and estimate predicates, and `L_p` transfer lemmas

`BackwardSolvable` and `BackwardEstimate` are parts (i) and (ii) of
`ReactionDiffusionLib.ParabolicOblique.parabolic_obliqueRobin_W12p` for one cylinder
`(T', ∞) × Ω` and one shift `λ`, written out as predicates. The `L_p` lemmas transfer norms
between `(0, T) × Ω`, its zero extension to `(−∞, T) × Ω` and the reversed cylinder
`(−T, ∞) × Ω`.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS 2008, §2.5, pp. 67–70.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.IVP

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Part (i) of the backward oblique/Robin theorem on `(T', ∞) × Ω` with shift `λ`. -/
def BackwardSolvable (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    (lam : ℝ) (T : WithBot ℝ) : Prop :=
  ∀ f : ℝ × (Fin d → ℝ) → ℂ, MemLp f p (volume.restrict (parabolicCyl Ω T)) →
    ∀ g gt gx, IsLiftClassG p (parabolicCyl Ω T) g gt gx →
      ∃ u ut ux uxx, IsW12pSobolev p (parabolicCyl Ω T) u ut ux uxx ∧
        (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)),
          ut z + ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z + ∑ i, (b i z : ℂ) * ux i z +
            (c z : ℂ) * u z - (lam : ℂ) * u z = f z) ∧
        IsW01pZero p (parabolicCyl Ω T)
          (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) ∧
        ∀ u' ut' ux' uxx', IsW12pSobolev p (parabolicCyl Ω T) u' ut' ux' uxx' →
          (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)),
            ut' z + ∑ i, ∑ j, (a z i j : ℂ) * uxx' i j z + ∑ i, (b i z : ℂ) * ux' i z +
              (c z : ℂ) * u' z - (lam : ℂ) * u' z = f z) →
          IsW01pZero p (parabolicCyl Ω T)
            (fun z => ∑ i, (β i z : ℂ) * ux' i z + (γ z : ℂ) * u' z - g z) →
          u' =ᵐ[volume.restrict (parabolicCyl Ω T)] u

/-- Part (ii) of the backward oblique/Robin theorem on `(T', ∞) × Ω` with shift `λ`. -/
def BackwardEstimate (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    (lam : ℝ) (T : WithBot ℝ) (N : ℝ≥0) : Prop :=
  ∀ u ut ux uxx, IsW12pSobolev p (parabolicCyl Ω T) u ut ux uxx →
    ∀ g gt gx, IsLiftClassG p (parabolicCyl Ω T) g gt gx →
      IsW01pZero p (parabolicCyl Ω T)
        (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) →
      eLpNorm ut p (volume.restrict (parabolicCyl Ω T)) +
          eLpNorm (hessNorm uxx) p (volume.restrict (parabolicCyl Ω T)) +
          ENNReal.ofReal (Real.sqrt lam) *
            eLpNorm (gradNorm ux) p (volume.restrict (parabolicCyl Ω T)) +
          ENNReal.ofReal lam * eLpNorm u p (volume.restrict (parabolicCyl Ω T)) ≤
        (N : ℝ≥0∞) *
          (eLpNorm (fun z => ut z + ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z +
              ∑ i, (b i z : ℂ) * ux i z + (c z : ℂ) * u z - (lam : ℂ) * u z) p
              (volume.restrict (parabolicCyl Ω T)) +
            eLpNorm (gradNorm gx) p (volume.restrict (parabolicCyl Ω T)) +
            ENNReal.ofReal (Real.sqrt lam) *
              eLpNorm g p (volume.restrict (parabolicCyl Ω T)) +
            ENNReal.ofReal (Real.sqrt lam)⁻¹ *
              eLpNorm gt p (volume.restrict (parabolicCyl Ω T)))

/-! ### `L_p` transfer -/

section Transfer

variable {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ} {p : ℝ≥0∞}

local notation "H₀" => halfSpace d ((0 : ℝ) : WithBot ℝ)

theorem halfSpace_indicator_eq_on {E : Type*} [Zero E] (F : ℝ × (Fin d → ℝ) → E) :
    ∀ z ∈ cylIio Ω T, (H₀).indicator F z = (cylIoo Ω 0 T).indicator F z := by
  intro z hz
  by_cases hH : z ∈ H₀
  · have hQ : z ∈ cylIoo Ω 0 T := by
      rw [← halfSpace_inter_cylIio]
      exact ⟨hH, hz⟩
    rw [indicator_of_mem hH, indicator_of_mem hQ]
  · have hQ : z ∉ cylIoo Ω 0 T := fun h' =>
      hH (by rw [← halfSpace_inter_cylIio] at h'; exact h'.1)
    rw [indicator_of_notMem hH, indicator_of_notMem hQ]

/-- `‖1_{t>0} F‖_{L_p((−∞, T) × Ω)} = ‖F‖_{L_p((0, T) × Ω)}`. -/
theorem eLpNorm_halfSpace_indicator (hΩ : IsOpen Ω) {E : Type*} [NormedAddCommGroup E]
    (F : ℝ × (Fin d → ℝ) → E) :
    eLpNorm ((H₀).indicator F) p (volume.restrict (cylIio Ω T)) =
      eLpNorm F p (volume.restrict (cylIoo Ω 0 T)) := by
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict
      (isOpen_cylIoo hΩ 0 T).measurableSet.nullMeasurableSet,
    ← eLpNorm_indicator_eq_eLpNorm_restrict
      (isOpen_cylIio hΩ T).measurableSet.nullMeasurableSet]
  congr 1
  ext z
  by_cases hz : z ∈ cylIio Ω T
  · rw [indicator_of_mem hz, halfSpace_indicator_eq_on F z hz]
  · have hz' : z ∉ cylIoo Ω 0 T := fun h' => hz (cylIoo_subset_cylIio Ω 0 T h')
    rw [indicator_of_notMem hz, indicator_of_notMem hz']

theorem memLp_halfSpace_indicator (hΩ : IsOpen Ω)
    {F : ℝ × (Fin d → ℝ) → ℂ} (hF : MemLp F p (volume.restrict (cylIoo Ω 0 T))) :
    MemLp ((H₀).indicator F) p (volume.restrict (cylIio Ω T)) := by
  refine (memLp_indicator_restrict (isOpen_cylIoo hΩ 0 T).measurableSet
    (cylIoo_subset_cylIio Ω 0 T) hF).ae_eq ?_
  exact (ae_restrict_iff' (isOpen_cylIio hΩ T).measurableSet).2
    (Eventually.of_forall fun z hz => (halfSpace_indicator_eq_on F z hz).symm)

/-- `‖F ∘ ρ‖_{L_p((−T, ∞) × Ω)} = ‖F‖_{L_p((−∞, T) × Ω)}`. -/
theorem eLpNorm_comp_timeRev_neg {E : Type*} [NormedAddCommGroup E]
    (F : ℝ × (Fin d → ℝ) → E) :
    eLpNorm (fun z => F (timeRev z)) p
        (volume.restrict (parabolicCyl Ω ((-T : ℝ) : WithBot ℝ))) =
      eLpNorm F p (volume.restrict (cylIio Ω T)) := by
  rw [← preimage_timeRev_cylIio, eLpNorm_comp_timeRev]

theorem memLp_comp_timeRev_neg {E : Type*} [NormedAddCommGroup E]
    {F : ℝ × (Fin d → ℝ) → E} (hF : MemLp F p (volume.restrict (cylIio Ω T))) :
    MemLp (fun z => F (timeRev z)) p
      (volume.restrict (parabolicCyl Ω ((-T : ℝ) : WithBot ℝ))) := by
  rw [← preimage_timeRev_cylIio]
  exact memLp_comp_timeRev hF

/-- A pointwise bound on `(0, T) × Ω` by a reversed function gives an `L_p` bound by its norm
on `(−T, ∞) × Ω`. -/
theorem eLpNorm_le_of_timeRev (hΩ : IsOpen Ω) {E E' : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup E'] {F : ℝ × (Fin d → ℝ) → E} {G : ℝ × (Fin d → ℝ) → E'} {k : ℝ}
    (hF : AEStronglyMeasurable F (volume.restrict (cylIoo Ω 0 T)))
    (h : ∀ z ∈ cylIoo Ω 0 T, ‖F z‖ ≤ k * ‖G (timeRev z)‖) :
    eLpNorm F p (volume.restrict (cylIoo Ω 0 T)) ≤
      ENNReal.ofReal k * eLpNorm G p (volume.restrict (parabolicCyl Ω ((-T : ℝ) : WithBot ℝ))) := by
  have hQ := (isOpen_cylIoo hΩ 0 T).measurableSet
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hF
    ((ae_restrict_iff' hQ).2 (Eventually.of_forall h)) p).trans ?_
  gcongr
  have e : eLpNorm (fun z => G (timeRev z)) p (volume.restrict (cylIoo Ω 0 T)) =
      eLpNorm G p (volume.restrict (timeRev ⁻¹' cylIoo Ω 0 T)) := by
    rw [← eLpNorm_comp_timeRev (timeRev ⁻¹' cylIoo Ω 0 T), preimage_timeRev_preimage_timeRev]
  rw [e]
  refine eLpNorm_mono_measure _ (Measure.restrict_mono ?_ le_rfl)
  rw [preimage_timeRev_cylIoo_zero]
  intro z hz
  rw [mem_cylIoo] at hz
  exact mem_parabolicCyl_coe.2 ⟨hz.1, hz.2.2⟩

end Transfer

/-! ### Pointwise norms -/

theorem gradNorm_timeMul {X : Type*} (v : Fin d → X → ℂ) (c : X → ℝ) (z : X) :
    gradNorm (fun i z => (c z : ℂ) * v i z) z = |c z| * gradNorm v z := by
  have e : ∑ i, ‖(c z : ℂ) * v i z‖ ^ 2 = (∑ i, ‖v i z‖ ^ 2) * c z ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [gradNorm, gradNorm, e, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.sqrt_sq_eq_abs, mul_comm]

theorem hessNorm_timeMul {X : Type*} (v : Fin d → Fin d → X → ℂ) (c : X → ℝ) (z : X) :
    hessNorm (fun i j z => (c z : ℂ) * v i j z) z = |c z| * hessNorm v z := by
  have e : ∑ i, ∑ j, ‖(c z : ℂ) * v i j z‖ ^ 2 = (∑ i, ∑ j, ‖v i j z‖ ^ 2) * c z ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hessNorm, hessNorm, e, Real.sqrt_mul (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _), Real.sqrt_sq_eq_abs, mul_comm]

theorem gradNorm_indicator {X : Type*} (S : Set X) (v : Fin d → X → ℂ) (z : X) :
    gradNorm (fun i => S.indicator (v i)) z = S.indicator (gradNorm v) z := by
  by_cases hz : z ∈ S
  · simp [gradNorm, indicator_of_mem hz]
  · simp [gradNorm, indicator_of_notMem hz]

theorem hessNorm_indicator {X : Type*} (S : Set X) (v : Fin d → Fin d → X → ℂ) (z : X) :
    hessNorm (fun i j => S.indicator (v i j)) z = S.indicator (hessNorm v) z := by
  by_cases hz : z ∈ S
  · simp [hessNorm, indicator_of_mem hz]
  · simp [hessNorm, indicator_of_notMem hz]

end ReactionDiffusionLib.ParabolicOblique.IVP

end
