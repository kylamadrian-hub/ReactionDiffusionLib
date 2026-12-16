/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceTrace.EvenTrace
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.FunctionSpaces
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.TimeCut
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.OddExt

/-!
# Even functions satisfy the Neumann condition in trace form (every `T`)

If `U ∈ W^{1,2}_p(ℝ^{d+1}_T)`, `T ∈ [−∞, ∞)`, `1 ≤ p < ∞`, is even in `x_k`, then
`D_k U ∈ W̊^{0,1}_p(Q_T)`, `Q_T = {t > T, x_k > 0}`, with spatial derivatives `D_i D_k U`
(`isW01pZeroWith_dK_of_even_neumannCyl`).

Proof for finite `T`. With the time cut-off `ζ_ε` (`timeCut T ε`, `0` for `t ≤ T + ε`), `ζ_ε U`
extended by zero lies in `W^{1,2}_p(ℝ × ℝ^d)` (`isW12pSobolev_tcut`) and is even, so
`ζ_ε D_k U ∈ W̊^{0,1}_p({x_k > 0})` (`isW01pZeroWith_dK_of_even`), hence in `W̊^{0,1}_p(Q_T)`
(`IsW01pZeroWith.restrict_neumannCyl`). As `ε → 0`, `ζ_ε D_k U → D_k U` and
`ζ_ε D_i D_k U → D_i D_k U` in `L_p(Q_T)` by dominated convergence; closedness concludes.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008 (Definition 2.2.1).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceTrace

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique
  ReactionDiffusionLib.ParabolicOblique.Assembly
open scoped ENNReal

variable {d : ℕ}

/-- `ζ_ε f → f` in `L_p(Q_T)` as `ε = 1/(j+1) → 0`. -/
theorem tendsto_timeCut_mul {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (k : Fin d) (T : ℝ)
    {f : ℝ × (Fin d → ℝ) → ℂ} (hf : MemLp f p (volume.restrict (neumannCyl k (T : WithBot ℝ)))) :
    Tendsto (fun j : ℕ => eLpNorm (fun z => (timeCut T (1 / ((j : ℝ) + 1)) z.1 : ℂ) * f z - f z)
      p (volume.restrict (neumannCyl k (T : WithBot ℝ)))) atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  set c : ℕ → ℝ × (Fin d → ℝ) → ℝ := fun j z => timeCut T (1 / ((j : ℝ) + 1)) z.1 - 1
  have hc1 : ∀ j z, |c j z| ≤ 1 := fun j z => by
    have h0 : 0 ≤ timeCut T (1 / ((j : ℝ) + 1)) z.1 := by
      unfold timeCut cutη; exact Real.smoothTransition.nonneg _
    have h1 := abs_timeCut_le T (1 / ((j : ℝ) + 1)) z.1
    rw [abs_le] at h1 ⊢; constructor <;> simp only [c] <;> linarith
  have hlim : ∀ᵐ z ∂volume.restrict (neumannCyl k (T : WithBot ℝ)),
      Tendsto (fun j => c j z) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem (measurableSet_neumannCyl k (T : WithBot ℝ))] with z hz
    have hzT : T < z.1 := mem_halfSpace_coe.1 hz.1
    refine tendsto_const_nhds.congr' ?_
    have h0 : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun j : ℕ => 2 * (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using h0.const_mul (2 : ℝ)
    filter_upwards [h2.eventually (gt_mem_nhds (sub_pos.2 hzT))] with j hj
    simp only [c]
    rw [timeCut_of_ge (by positivity) (by linarith), sub_self]
  have h := BoundaryStraightening.tendsto_eLpNorm_mul_of_tendsto_zero hp0 hp hf
    (fun j => (((continuous_timeCut T _).comp continuous_fst).sub
      continuous_const).aestronglyMeasurable) hc1 hlim
  refine h.congr fun j => eLpNorm_congr_ae (Eventually.of_forall fun z => ?_)
  simp [sub_mul]

/-- **Even functions satisfy the Neumann condition in trace form** on `Q_T`. -/
theorem isW01pZeroWith_dK_of_even_neumannCyl {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (k : Fin d)
    (T : WithBot ℝ) {U ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hU : IsW12pSobolev p (halfSpace d T) U ut ux uxx)
    (heven : (fun z => U (reflZ k z)) =ᵐ[volume.restrict (halfSpace d T)] U) :
    IsW01pZeroWith p (neumannCyl k T) (ux k) (fun i => uxx k i) := by
  induction T using WithBot.recBotCoe with
  | bot =>
    rw [HalfSpaceOblique.halfSpace_bot] at hU heven
    rw [Measure.restrict_univ] at heven
    rw [neumannCyl_bot]
    exact isW01pZeroWith_dK_of_even hp1 hp k hU heven
  | coe T =>
    set H := halfSpace d (T : WithBot ℝ)
    set Q := neumannCyl k (T : WithBot ℝ)
    have hHm : MeasurableSet H := measurableSet_halfSpace' (T : WithBot ℝ)
    set ε : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
    have hε : ∀ j, 0 < ε j := fun j => by positivity
    have hA : ∀ j, IsW01pZeroWith p Q (fun z => (timeCut T (ε j) z.1 : ℂ) * ux k z)
        (fun i z => (timeCut T (ε j) z.1 : ℂ) * uxx k i z) := by
      intro j
      have hV := isW12pSobolev_tcut (hε j) hU
      have hVe : (fun z => tcut T (timeCut T (ε j)) U (reflZ k z)) =ᵐ[volume]
          tcut T (timeCut T (ε j)) U := by
        have := (ae_restrict_iff' hHm).1 heven
        filter_upwards [this] with z hz
        by_cases hzT : T < z.1
        · have hz' : T < (reflZ k z).1 := hzT
          rw [tcut_of_mem hz', tcut_of_mem hzT, hz (mem_halfSpace_coe.2 hzT)]
          rfl
        · have hz' : (reflZ k z).1 ≤ T := not_lt.1 hzT
          rw [tcut_of_not hz', tcut_of_not (not_lt.1 hzT)]
      have hW := isW01pZeroWith_dK_of_even hp1 hp k hV hVe
      have hW' : IsW01pZeroWith p ({z : ℝ × (Fin d → ℝ) | 0 < z.2 k} ∩ univ)
          (tcut T (timeCut T (ε j)) (ux k)) fun i => tcut T (timeCut T (ε j)) (uxx k i) := by
        rw [inter_univ]; exact hW
      have hQ := hW'.restrict_neumannCyl hp1 hp (T : WithBot ℝ)
      rw [inter_univ] at hQ
      refine hQ.congr_ae ?_ fun i => ?_
      · filter_upwards [ae_restrict_mem (measurableSet_neumannCyl k (T : WithBot ℝ))] with z hz
        exact tcut_of_mem (mem_halfSpace_coe.1 hz.1)
      · filter_upwards [ae_restrict_mem (measurableSet_neumannCyl k (T : WithBot ℝ))] with z hz
        exact tcut_of_mem (mem_halfSpace_coe.1 hz.1)
    have hsub : Q ⊆ H := inter_subset_left
    have hL1 : MemLp (ux k) p (volume.restrict Q) := (hU.2.2.1 k).mono_measure
      (Measure.restrict_mono hsub le_rfl)
    have hL2 : ∀ i, MemLp (uxx k i) p (volume.restrict Q) := fun i =>
      (hU.2.2.2.1 k i).mono_measure (Measure.restrict_mono hsub le_rfl)
    exact IsW01pZeroWith.of_tendsto hp1 hA hL1 hL2 (tendsto_timeCut_mul hp1 hp k T hL1)
      fun i => tendsto_timeCut_mul hp1 hp k T (hL2 i)

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceTrace

end
