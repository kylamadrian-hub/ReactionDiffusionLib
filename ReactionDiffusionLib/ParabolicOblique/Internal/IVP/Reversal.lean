/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.IsW12pZeroInitial
public import ReactionDiffusionLib.ParabolicOblique.Internal.IVP.Gauge
public import ReactionDiffusionLib.ParabolicOblique.Internal.IVP.ZeroExtension
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Reversal of the forward problem with zero initial value

Bookkeeping for Krylov's reduction (GSM 96, §2.5, proof of Theorem 2.5.3) of the forward problem
on `Q_T = (0, T) × Ω` to the backward problem on `Q' = (−T, ∞) × Ω`: a forward tuple `u` with
zero initial value (`IsW12pZeroInitial`) is extended by zero to `t ≤ 0`, reversed in time
(`ρ(t, x) = (−t, x)`) and multiplied by a smooth bounded gauge `m`, equal to `e^{μs}` for
`|s| < R`. The result is a backward `W^{1,2}_p(Q')` tuple; its backward operator and its
boundary operator are computed pointwise.

## Main statements

* `exists_bumpGauge`: the gauge `m`.
* `IsW12pZeroInitial.reverse`: the reversed tuple is in `W^{1,2}_p(Q')`.
* `reverse_op_eq`: the backward operator of the reversed tuple.
* `IsW01pZero.reverse_bc`: the boundary condition of the reversed tuple.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS 2008, §2.5, Definition 2.5.1 and Theorem 2.5.3, pp. 67–70.
-/

public section

namespace ReactionDiffusionLib.ParabolicOblique.IVP

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-! ### Sets -/

theorem isOpen_parabolicCyl_coe' {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (T : ℝ) :
    IsOpen (parabolicCyl Ω (T : WithBot ℝ)) := by
  have e : parabolicCyl Ω (T : WithBot ℝ) =
      {z : ℝ × (Fin d → ℝ) | T < z.1} ∩ (fun z : ℝ × (Fin d → ℝ) => WithLp.toLp 2 z.2) ⁻¹' Ω := by
    ext z
    simp [mem_parabolicCyl_coe]
  rw [e]
  exact (isOpen_lt continuous_const continuous_fst).inter
    (hΩ.preimage ((PiLp.continuous_toLp 2 _).comp continuous_snd))

theorem isOpen_parabolicCyl_bot' {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) :
    IsOpen (parabolicCyl Ω ⊥) := by
  have e : parabolicCyl Ω ⊥ = (fun z : ℝ × (Fin d → ℝ) => WithLp.toLp 2 z.2) ⁻¹' Ω := by
    ext z
    simp [mem_parabolicCyl_bot]
  rw [e]
  exact hΩ.preimage ((PiLp.continuous_toLp 2 _).comp continuous_snd)

theorem isOpen_cylIio {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (T : ℝ) :
    IsOpen (cylIio Ω T) :=
  (isOpen_parabolicCyl_bot' hΩ).inter (isOpen_lt continuous_fst continuous_const)

theorem isOpen_cylIoo {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (T₀ T₁ : ℝ) :
    IsOpen (cylIoo Ω T₀ T₁) :=
  (isOpen_parabolicCyl_coe' hΩ T₀).inter (isOpen_lt continuous_fst continuous_const)

theorem preimage_timeRev_parabolicCyl_bot (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    timeRev ⁻¹' parabolicCyl Ω ⊥ = parabolicCyl Ω ⊥ := by
  ext z
  simp [mem_parabolicCyl_bot]

/-- `ρ⁻¹((−T, ∞) × Ω) = (−∞, T) × Ω`. -/
theorem preimage_timeRev_parabolicCyl_neg (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ) :
    timeRev ⁻¹' parabolicCyl Ω ((-T : ℝ) : WithBot ℝ) = cylIio Ω T := by
  rw [← preimage_timeRev_cylIio, preimage_timeRev_preimage_timeRev]

/-- `{t > 0} ∩ (−∞, T) × Ω = (0, T) × Ω`. -/
theorem halfSpace_inter_cylIio (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ) :
    halfSpace d ((0 : ℝ) : WithBot ℝ) ∩ cylIio Ω T = cylIoo Ω 0 T := by
  ext z
  simp only [mem_inter_iff, mem_cylIio, mem_cylIoo, halfSpace, mem_ofPred_eq,
    WithBot.coe_lt_coe]

theorem mem_halfSpace_zero {z : ℝ × (Fin d → ℝ)} :
    z ∈ halfSpace d ((0 : ℝ) : WithBot ℝ) ↔ 0 < z.1 := WithBot.coe_lt_coe

/-- `ρ⁻¹((0, T) × Ω) = (−T, 0) × Ω`. -/
theorem preimage_timeRev_cylIoo_zero (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ) :
    timeRev ⁻¹' cylIoo Ω 0 T = cylIoo Ω (-T) 0 := by
  rw [preimage_timeRev_cylIoo, neg_zero]

/-- `ρ⁻¹((−T, ∞) × Ω ∩ {s < 0}) = (0, T) × Ω`. -/
theorem preimage_timeRev_parabolicCyl_neg_inter (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ) :
    timeRev ⁻¹' (parabolicCyl Ω ((-T : ℝ) : WithBot ℝ) ∩ {z | z.1 < 0}) = cylIoo Ω 0 T := by
  ext z
  simp only [mem_preimage, mem_inter_iff, mem_parabolicCyl_coe, mem_cylIoo, timeRev_fst,
    timeRev_snd, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨by linarith, by linarith, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨by linarith, h3⟩, by linarith⟩

/-- `(−T, ∞) × Ω ∩ {s > 0} = (0, ∞) × Ω` for `T ≥ 0`. -/
theorem parabolicCyl_neg_inter_pos (Ω : Set (EuclideanSpace ℝ (Fin d))) {T : ℝ} (hT : 0 ≤ T) :
    parabolicCyl Ω ((-T : ℝ) : WithBot ℝ) ∩ {z | 0 < z.1} =
      parabolicCyl Ω ((0 : ℝ) : WithBot ℝ) := by
  ext z
  simp only [mem_inter_iff, mem_parabolicCyl_coe, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨_, h2⟩, h3⟩
    exact ⟨h3, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨by linarith, h2⟩, h1⟩

/-! ### The gauge -/

/-- A smooth gauge `m`, bounded with bounded derivative, equal to `e^{μs}` (with derivative
`μe^{μs}`) for `|s| < R`. -/
theorem exists_bumpGauge (μ R : ℝ) :
    ∃ m : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) m ∧ (∃ C : ℝ, 0 ≤ C ∧ ∀ s, |m s| ≤ C ∧ |deriv m s| ≤ C) ∧
      ∀ s, |s| < R → m s = Real.exp (μ * s) ∧ deriv m s = μ * Real.exp (μ * s) := by
  set R' := max R 1
  have hR' : 0 < R' := lt_of_lt_of_le one_pos (le_max_right _ _)
  let φ : ContDiffBump (0 : ℝ) := ⟨R', R' + 1, hR', by linarith⟩
  set m : ℝ → ℝ := fun s => Real.exp (μ * s) * φ s with hm
  have hmc : ContDiff ℝ (⊤ : ℕ∞) m := (contDiff_expGauge μ).mul φ.contDiff
  have hms : HasCompactSupport m := φ.hasCompactSupport.mul_left
  obtain ⟨C1, hC1⟩ := hmc.continuous.bounded_above_of_compact_support hms
  obtain ⟨C2, hC2⟩ := (hmc.continuous_deriv (by simp)).bounded_above_of_compact_support
    hms.deriv
  refine ⟨m, hmc, ⟨max C1 C2, (abs_nonneg _).trans ((hC1 0).trans (le_max_left _ _)),
    fun s => ⟨(hC1 s).trans (le_max_left _ _), (hC2 s).trans (le_max_right _ _)⟩⟩, ?_⟩
  intro s hs
  have hs' : |s| < R' := lt_of_lt_of_le hs (le_max_left _ _)
  have hev : m =ᶠ[𝓝 s] fun t => Real.exp (μ * t) := by
    have hopen : IsOpen (Metric.ball (0 : ℝ) R') := Metric.isOpen_ball
    have hmem : s ∈ Metric.ball (0 : ℝ) R' := by simpa [Real.dist_eq] using hs'
    filter_upwards [hopen.mem_nhds hmem] with t ht
    rw [hm]
    simp only
    rw [φ.one_of_mem_closedBall (Metric.ball_subset_closedBall ht), mul_one]
  refine ⟨hev.eq_of_nhds, ?_⟩
  rw [hev.deriv_eq, deriv_expGauge]

/-! ### `W̊^{0,1}_p` and `G`: small closure properties -/

/-- `W̊^{0,1}_p(Q)` depends only on the values on `Q`. -/
theorem IsW01pZero.congr_on {p : ℝ≥0∞} {Q : Set (ℝ × (Fin d → ℝ))} (hQ : MeasurableSet Q)
    {h h' : ℝ × (Fin d → ℝ) → ℂ} (hh : IsW01pZero p Q h) (he : ∀ z ∈ Q, h z = h' z) :
    IsW01pZero p Q h' := by
  obtain ⟨hL, hx, φ, hxL, hφ, hc, hcx⟩ := hh
  have hae : h =ᵐ[volume.restrict Q] h' := (ae_restrict_iff' hQ).2 (Eventually.of_forall he)
  refine ⟨hL.ae_eq hae, hx, φ, hxL, hφ, hc.congr fun n => ?_, hcx⟩
  exact eLpNorm_congr_ae (hae.mono fun z hz => by simp [hz])

theorem isW01pZero_zero' (p : ℝ≥0∞) (Q : Set (ℝ × (Fin d → ℝ))) : IsW01pZero p Q 0 :=
  ⟨MemLp.zero, fun _ => 0, fun _ => 0, fun _ => MemLp.zero,
    fun _ => ⟨contDiff_const, HasCompactSupport.zero, by simp⟩, by simp, fun _ => by simp⟩

theorem isLiftClassG_zero' (p : ℝ≥0∞) (Q : Set (ℝ × (Fin d → ℝ))) :
    IsLiftClassG p Q 0 0 0 := by
  refine ⟨MemLp.zero, MemLp.zero, fun _ => MemLp.zero, fun _ => 0, fun _ => contDiff_const,
    ?_, ?_, fun i => ?_⟩ <;> simp

/-! ### Sums -/

theorem sum_mul_left_eq {ι : Type*} (s : Finset ι) (E : ℂ) (A X : ι → ℂ) :
    ∑ i ∈ s, A i * (E * X i) = E * ∑ i ∈ s, A i * X i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem sum_sum_mul_left_eq (E : ℂ) (A X : Fin d → Fin d → ℂ) :
    ∑ i, ∑ j, A i j * (E * X i j) = E * ∑ i, ∑ j, A i j * X i j := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => sum_mul_left_eq _ E (A i) (X i)

/-! ### The reversed tuple -/

section Reverse

variable {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ} {m : ℝ → ℝ} {C : ℝ}

/-- The zero extension `H.indicator`, `H = {t > 0}`. -/
local notation "H₀" => halfSpace d ((0 : ℝ) : WithBot ℝ)

/-- **The reversed tuple is a backward `W^{1,2}_p` tuple.** For `u` with zero initial value on
`(0, T) × Ω`, `ṽ(s, x) = m(s) ū(−s, x)` (`ū` the zero extension) is in `W^{1,2}_p((−T, ∞) × Ω)`
with `∂_sṽ = −m ū_t∘ρ + m′ ū∘ρ`. -/
theorem IsW12pZeroInitial.reverse (hΩ : IsOpen Ω) (hm : ContDiff ℝ (⊤ : ℕ∞) m)
    (hC : ∀ s, |m s| ≤ C ∧ |deriv m s| ≤ C)
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hu : IsW12pZeroInitial p Ω T u ut ux uxx) :
    IsW12pSobolev p (parabolicCyl Ω ((-T : ℝ) : WithBot ℝ))
      (fun z => (m z.1 : ℂ) * (H₀).indicator u (timeRev z))
      (fun z => (m z.1 : ℂ) * -(H₀).indicator ut (timeRev z) +
        ((deriv m z.1 : ℝ) : ℂ) * (H₀).indicator u (timeRev z))
      (fun i z => (m z.1 : ℂ) * (H₀).indicator (ux i) (timeRev z))
      (fun i j z => (m z.1 : ℂ) * (H₀).indicator (uxx i j) (timeRev z)) := by
  have h1 := IsW12pSobolev.comp_timeRev hu.2
  have e : timeRev ⁻¹' (parabolicCyl Ω ⊥ ∩ {z : ℝ × (Fin d → ℝ) | z.1 < T}) =
      parabolicCyl Ω ((-T : ℝ) : WithBot ℝ) := preimage_timeRev_cylIio Ω T
  rw [e] at h1
  exact IsW12pSobolev.timeMul (isOpen_parabolicCyl_coe' hΩ _).measurableSet hm
    (fun z _ => hC z.1) h1

/-- **The backward operator of the reversed tuple** (pointwise on `(−R, ∞) × Ω`, where the
gauge is `e^{μs}` on `(−R, R)` and `T ≤ R`): it is `−m(s)` times the zero extension of
`u_t − Au` at `(−s, x)`. -/
theorem reverse_op_eq {μ R : ℝ} (hT : T ≤ R)
    (hmR : ∀ s, |s| < R → m s = Real.exp (μ * s) ∧ deriv m s = μ * Real.exp (μ * s))
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ)
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} {z : ℝ × (Fin d → ℝ)} (hz : -T < z.1) :
    ((m z.1 : ℂ) * -(H₀).indicator ut (timeRev z) +
        ((deriv m z.1 : ℝ) : ℂ) * (H₀).indicator u (timeRev z)) +
      ∑ i, ∑ j, (a (timeRev z) i j : ℂ) * ((m z.1 : ℂ) * (H₀).indicator (uxx i j) (timeRev z)) +
      ∑ i, (b i (timeRev z) : ℂ) * ((m z.1 : ℂ) * (H₀).indicator (ux i) (timeRev z)) +
      (c (timeRev z) : ℂ) * ((m z.1 : ℂ) * (H₀).indicator u (timeRev z)) -
      (μ : ℂ) * ((m z.1 : ℂ) * (H₀).indicator u (timeRev z)) =
    -((m z.1 : ℂ) * (H₀).indicator (fun y => ut y - (∑ i, ∑ j, (a y i j : ℂ) * uxx i j y +
      ∑ i, (b i y : ℂ) * ux i y + (c y : ℂ) * u y)) (timeRev z)) := by
  by_cases hH : timeRev z ∈ H₀
  · have hneg : z.1 < 0 := by
      have := mem_halfSpace_zero.1 hH
      simpa using this
    have habs : |z.1| < R := by
      rw [abs_lt]
      constructor <;> linarith
    obtain ⟨hm1, hm2⟩ := hmR z.1 habs
    simp only [indicator_of_mem hH, sum_mul_left_eq]
    simp only [← Finset.mul_sum]
    rw [hm2, hm1]
    push_cast
    ring
  · simp only [indicator_of_notMem hH]
    simp

/-- **The boundary condition of the reversed tuple.** If `Bu − g ∈ W̊^{0,1}_p((0, T) × Ω)`,
then `B̃ṽ − m ḡ∘ρ ∈ W̊^{0,1}_p((−T, ∞) × Ω)` (reversed coefficients `β∘ρ`, `γ∘ρ`). -/
theorem IsW01pZero.reverse_bc (hΩ : IsOpen Ω) (hm : ContDiff ℝ (⊤ : ℕ∞) m)
    (hC : ∀ s, |m s| ≤ C ∧ |deriv m s| ≤ C)
    (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    {u g : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hbc : IsW01pZero p (cylIoo Ω 0 T)
      (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z)) :
    IsW01pZero p (parabolicCyl Ω ((-T : ℝ) : WithBot ℝ))
      (fun z => ∑ i, (β i (timeRev z) : ℂ) * ((m z.1 : ℂ) * (H₀).indicator (ux i) (timeRev z)) +
        (γ (timeRev z) : ℂ) * ((m z.1 : ℂ) * (H₀).indicator u (timeRev z)) -
        (m z.1 : ℂ) * (H₀).indicator g (timeRev z)) := by
  have hQT := (isOpen_cylIoo hΩ 0 T).measurableSet
  have h1 := IsW01pZero.comp_timeRev
    (IsW01pZero.indicator hQT (cylIoo_subset_cylIio Ω 0 T) hbc)
  rw [preimage_timeRev_cylIio] at h1
  have hQ' := (isOpen_parabolicCyl_coe' hΩ (-T)).measurableSet
  have h2 := IsW01pZero.timeMul hQ' hm (fun z _ => (hC z.1).1) h1
  refine IsW01pZero.congr_on hQ' h2 fun z hz => ?_
  have hz' : timeRev z ∈ cylIio Ω T := by
    rw [← preimage_timeRev_cylIio] at hz
    exact hz
  by_cases hH : timeRev z ∈ H₀
  · have hQ : timeRev z ∈ cylIoo Ω 0 T := by
      rw [← halfSpace_inter_cylIio]
      exact ⟨hH, hz'⟩
    simp only [indicator_of_mem hH, indicator_of_mem hQ, sum_mul_left_eq]
    ring
  · have hQ : timeRev z ∉ cylIoo Ω 0 T := fun h' =>
      hH (by rw [← halfSpace_inter_cylIio] at h'; exact h'.1)
    simp only [indicator_of_notMem hH, indicator_of_notMem hQ]
    simp

end Reverse

end ReactionDiffusionLib.ParabolicOblique.IVP

end
