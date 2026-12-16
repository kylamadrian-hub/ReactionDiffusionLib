/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.WitnessTransport

/-!
# Flattening a `W^{1,2}_p` function on a curved cylinder

Flattening layer of the bounded-domain assembly. Let `u ∈ W^{1,2}_p(Q)`
(Krylov's space on an open `Q ⊆ ℝ × ℝ^d`) be the limit of `C^{1,2}(Q̄)` witnesses `v_n` that
vanish on the image of the annulus `ρ ≤ |y − y₀| < r` under the chart `Ψ` (and for large
`|t|`). If `Ψ` is a global `C^{1,1}` antilipschitz map flattening `Q` on `B_r(y₀)`, then
`cut k y₀ r (u ∘ Ψ) ∈ W^{1,2}_p({y_k > 0})` with the chain-rule derivatives
(`IsW12pSobolev.comp_cut`).

Each witness is transported by `isW12pSobolev_cut_witness`; the limit is taken with the
closedness of `W^{1,2}_p` (`BoundaryStraightening.IsW12pSobolev.of_tendsto_p`). The `L_p` norms on
the flat
side are controlled by the norms on the preimage of `Q` (`eLpNorm_cut_le`), hence by the norms
on `Q` (`ChangeOfVariables.eLpNorm_comp_mul_le`, no Jacobian needed).

## References

- N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, AMS GSM 96,
  2008, Definition 2.2.1.
- D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Lemma 7.5.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Flatten

open MeasureTheory Filter Topology Set Function Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
open scoped ENNReal NNReal

variable {d : ℕ}

theorem cut_sub (k : Fin d) (y₀ : Fin d → ℝ) (r : ℝ) (F G : ℝ × (Fin d → ℝ) → ℂ) :
    cut k y₀ r F - cut k y₀ r G = cut k y₀ r (F - G) :=
  (indicator_sub _ F G).symm

theorem cut_add (k : Fin d) (y₀ : Fin d → ℝ) (r : ℝ) (F G : ℝ × (Fin d → ℝ) → ℂ) :
    cut k y₀ r (F + G) = cut k y₀ r F + cut k y₀ r G :=
  indicator_add _ F G

theorem cut_sum (k : Fin d) (y₀ : Fin d → ℝ) (r : ℝ) {ι : Type*} (s : Finset ι)
    (F : ι → ℝ × (Fin d → ℝ) → ℂ) :
    cut k y₀ r (∑ i ∈ s, F i) = ∑ i ∈ s, cut k y₀ r (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => funext z; simp [cut]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cut_add, ih]

section Norms

variable {k : Fin d} {Q : Set (ℝ × (Fin d → ℝ))} {Ψ : (Fin d → ℝ) → Fin d → ℝ}
  {y₀ : Fin d → ℝ} {r : ℝ}

/-- The `L_p` norm on the flat side is at most the norm on the preimage of `Q`. -/
theorem eLpNorm_cut_le (hflat : ∀ t, ∀ y ∈ ball y₀ r, (t, Ψ y) ∈ Q ↔ 0 < y k)
    (F : ℝ × (Fin d → ℝ) → ℂ) (p : ℝ≥0∞) :
    eLpNorm (cut k y₀ r F) p (volume.restrict (halfCyl k)) ≤
      eLpNorm F p (volume.restrict (spaceMap Ψ ⁻¹' Q)) := by
  rw [cut, eLpNorm_indicator_eq_eLpNorm_restrict
    (measurableSet_cutSet k y₀ r).nullMeasurableSet,
    Measure.restrict_restrict (measurableSet_cutSet k y₀ r)]
  refine eLpNorm_mono_measure _ (Measure.restrict_mono ?_ le_rfl)
  intro z hz
  exact (hflat z.1 z.2 hz.1.1).2 hz.2

/-- Convergence on the flat side from convergence on `Q`. -/
theorem tendsto_eLpNorm_cut_comp_mul {L : ℝ≥0} (hΨm : Measurable Ψ)
    (hanti : AntilipschitzWith L Ψ) (hQm : MeasurableSet Q) {p : ℝ≥0∞} (hp : p ≠ ∞)
    (hflat : ∀ t, ∀ y ∈ ball y₀ r, (t, Ψ y) ∈ Q ↔ 0 < y k) {f : ℕ → ℝ × (Fin d → ℝ) → ℂ}
    (hf : ∀ n, AEStronglyMeasurable (f n) (volume.restrict Q))
    (hl : Tendsto (fun n => eLpNorm (f n) p (volume.restrict Q)) atTop (𝓝 0))
    {c : ℝ × (Fin d → ℝ) → ℝ} (hc : Measurable c) {B : ℝ≥0} (hcB : ∀ z, |c z| ≤ B) :
    Tendsto (fun n => eLpNorm (cut k y₀ r fun z => f n (spaceMap Ψ z) * c z) p
      (volume.restrict (halfCyl k))) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_eLpNorm_comp_mul hΨm hanti hQm hp hf hl hc hcB) (fun _ => zero_le)
    fun _ => eLpNorm_cut_le hflat _ p

end Norms

/-- **Flattening of `W^{1,2}_p`.** If `u ∈ W^{1,2}_p(Q)` is the `W^{1,2}_p(Q)` limit of
`C^{1,2}(Q̄)` witnesses vanishing on the image of the annulus `ρ ≤ |y − y₀| < r` and for large
`|t|`, and `Ψ` is a global `C^{1,1}` antilipschitz map flattening `Q` on `B_r(y₀)`, then
`cut k y₀ r (u ∘ Ψ) ∈ W^{1,2}_p({y_k > 0})` with the chain-rule derivatives. -/
theorem IsW12pSobolev.comp_cut {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {k : Fin d}
    {Q : Set (ℝ × (Fin d → ℝ))} (hQ : IsOpen Q) {Ψ : (Fin d → ℝ) → Fin d → ℝ}
    {DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y)
    {K L : ℝ≥0} (hDΨ : LipschitzWith K DΨ) {M : ℝ} (hM : ∀ y, ‖DΨ y‖ ≤ M)
    (hanti : AntilipschitzWith L Ψ) {y₀ : Fin d → ℝ} {r ρ : ℝ} (hρ : ρ < r)
    (hflat : ∀ t, ∀ y ∈ ball y₀ r, (t, Ψ y) ∈ Q ↔ 0 < y k)
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hu : IsW12pSobolev p Q u ut ux uxx)
    {v vt : ℕ → ℝ × (Fin d → ℝ) → ℂ} {vx : ℕ → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {vxx : ℕ → Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hv : ∀ n, IsC12BarWitness Q (v n) (vt n) (vx n) (vxx n))
    (hv0 : ∀ n, ∃ T₀ : ℝ, ∀ t, ∀ y ∈ ball y₀ r, 0 < y k → (ρ ≤ dist y y₀ ∨ T₀ ≤ |t|) →
      v n (t, Ψ y) = 0 ∧ vt n (t, Ψ y) = 0 ∧ (∀ i, vx n i (t, Ψ y) = 0) ∧
        ∀ i j, vxx n i j (t, Ψ y) = 0)
    (hvL : ∀ n, MemLp (v n) p (volume.restrict Q) ∧ MemLp (vt n) p (volume.restrict Q) ∧
      (∀ i, MemLp (vx n i) p (volume.restrict Q)) ∧
      ∀ i j, MemLp (vxx n i j) p (volume.restrict Q))
    (hlim : Tendsto (fun n => w12pNorm p Q (v n - u) (vt n - ut) (vx n - ux) (vxx n - uxx))
      atTop (𝓝 0)) :
    IsW12pSobolev p (halfCyl k) (cut k y₀ r fun z => u (spaceMap Ψ z))
      (cut k y₀ r (chainDT ut Ψ)) (fun i => cut k y₀ r (chainDX ux Ψ DΨ i))
      (fun i j => cut k y₀ r (chainDXX ux uxx Ψ DΨ i j)) := by
  choose T₀ hT₀ using hv0
  have hn := fun n => isW12pSobolev_cut_witness hp1 hp hQ hΨ hDΨ hM hρ hflat (hv n) (hT₀ n)
  have hΨc : Continuous Ψ := continuous_iff_continuousAt.2 fun y => (hΨ y).continuousAt
  have hΨm : Measurable Ψ := hΨc.measurable
  have hDΨc : Continuous DΨ := hDΨ.continuous
  have hQm : MeasurableSet Q := hQ.measurableSet
  obtain ⟨hu1, hu2, hu3, hu4, -⟩ := hu
  -- the squeeze from `hlim`
  have sq : ∀ {e : ℕ → ℝ≥0∞}, (∀ n, e n ≤ w12pNorm p Q (v n - u) (vt n - ut) (vx n - ux)
      (vxx n - uxx)) → Tendsto e atTop (𝓝 0) := fun he =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) he
  have l1 := sq fun n => (le_w12pNorm (u := v n - u) (ut := vt n - ut) (ux := vx n - ux)
    (uxx := vxx n - uxx)).1
  have l2 := sq fun n => (le_w12pNorm (u := v n - u) (ut := vt n - ut) (ux := vx n - ux)
    (uxx := vxx n - uxx)).2.1
  have l3 := fun i => sq fun n => (le_w12pNorm (u := v n - u) (ut := vt n - ut)
    (ux := vx n - ux) (uxx := vxx n - uxx)).2.2.1 i
  have l4 := fun i j => sq fun n => (le_w12pNorm (u := v n - u) (ut := vt n - ut)
    (ux := vx n - ux) (uxx := vxx n - uxx)).2.2.2 i j
  have m1 : ∀ n, AEStronglyMeasurable (v n - u) (volume.restrict Q) := fun n =>
    ((hvL n).1.sub hu1).aestronglyMeasurable
  have m2 : ∀ n, AEStronglyMeasurable (vt n - ut) (volume.restrict Q) := fun n =>
    ((hvL n).2.1.sub hu2).aestronglyMeasurable
  have m3 : ∀ l n, AEStronglyMeasurable (vx n l - ux l) (volume.restrict Q) := fun l n =>
    (((hvL n).2.2.1 l).sub (hu3 l)).aestronglyMeasurable
  have m4 : ∀ l m n, AEStronglyMeasurable (vxx n l m - uxx l m) (volume.restrict Q) :=
    fun l m n => (((hvL n).2.2.2 l m).sub (hu4 l m)).aestronglyMeasurable
  -- constants
  set B : ℝ≥0 := M.toNNReal with hBdef
  have hdP : ∀ i l y, |dPhi DΨ i l y| ≤ B := fun i l y =>
    (abs_dPhi_le hM i l y).trans (Real.le_coe_toNNReal M)
  have hdPm : ∀ i l, Measurable fun z : ℝ × (Fin d → ℝ) => dPhi DΨ i l z.2 := fun i l =>
    (continuous_dPhi hDΨc i l).measurable
  have hone : ∀ z : ℝ × (Fin d → ℝ), |(fun _ => (1 : ℝ)) z| ≤ (1 : ℝ≥0) := fun z => by simp
  -- the four differences
  have e1 : ∀ n, (cut k y₀ r fun z => v n (spaceMap Ψ z)) - (cut k y₀ r fun z => u (spaceMap Ψ z))
      = cut k y₀ r fun z => (v n - u) (spaceMap Ψ z) * ((1 : ℝ) : ℂ) := fun n => by
    rw [cut_sub]
    congr 1
    funext z
    simp
  have e2 : ∀ n, cut k y₀ r (chainDT (vt n) Ψ) - cut k y₀ r (chainDT ut Ψ)
      = cut k y₀ r fun z => (vt n - ut) (spaceMap Ψ z) * ((1 : ℝ) : ℂ) := fun n => by
    rw [cut_sub]
    congr 1
    funext z
    simp [chainDT]
  have e3 : ∀ n i, cut k y₀ r (chainDX (vx n) Ψ DΨ i) - cut k y₀ r (chainDX ux Ψ DΨ i)
      = ∑ l, cut k y₀ r fun z => (vx n l - ux l) (spaceMap Ψ z) * dPhi DΨ i l z.2 :=
    fun n i => by
      rw [cut_sub, ← cut_sum]
      congr 1
      have := chainDX_sub (vx n) ux Ψ DΨ i
      simpa only [Pi.sub_apply] using this
  have e4 : ∀ n i j, cut k y₀ r (chainDXX (vx n) (vxx n) Ψ DΨ i j) -
      cut k y₀ r (chainDXX ux uxx Ψ DΨ i j)
      = (∑ l, ∑ m, cut k y₀ r fun z => (vxx n l m - uxx l m) (spaceMap Ψ z) *
          (dPhi DΨ i l z.2 * dPhi DΨ j m z.2 : ℝ)) +
        ∑ l, cut k y₀ r fun z => (vx n l - ux l) (spaceMap Ψ z) * d2Phi DΨ i j l z.2 :=
    fun n i j => by
      have h := chainDXX_sub (vx n) ux (vxx n) uxx Ψ DΨ i j
      simp only [Pi.sub_apply] at h
      rw [cut_sub, h]
      simp only [cut_add, cut_sum, Pi.sub_apply]
  -- convergence of each term
  have T1 : Tendsto (fun n => eLpNorm ((cut k y₀ r fun z => v n (spaceMap Ψ z)) -
      (cut k y₀ r fun z => u (spaceMap Ψ z))) p (volume.restrict (halfCyl k))) atTop (𝓝 0) := by
    simp only [e1]
    exact tendsto_eLpNorm_cut_comp_mul hΨm hanti hQm hp hflat m1 l1 measurable_const hone
  have T2 : Tendsto (fun n => eLpNorm (cut k y₀ r (chainDT (vt n) Ψ) -
      cut k y₀ r (chainDT ut Ψ)) p (volume.restrict (halfCyl k))) atTop (𝓝 0) := by
    simp only [e2]
    exact tendsto_eLpNorm_cut_comp_mul hΨm hanti hQm hp hflat m2 l2 measurable_const hone
  have T3 : ∀ i, Tendsto (fun n => eLpNorm (cut k y₀ r (chainDX (vx n) Ψ DΨ i) -
      cut k y₀ r (chainDX ux Ψ DΨ i)) p (volume.restrict (halfCyl k))) atTop (𝓝 0) := by
    intro i
    simp only [e3]
    exact tendsto_eLpNorm_finset_sum hp1 _ fun l _ =>
      tendsto_eLpNorm_cut_comp_mul hΨm hanti hQm hp hflat (m3 l) (l3 l) (hdPm i l)
        fun z => hdP i l z.2
  have T4 : ∀ i j, Tendsto (fun n => eLpNorm (cut k y₀ r (chainDXX (vx n) (vxx n) Ψ DΨ i j) -
      cut k y₀ r (chainDXX ux uxx Ψ DΨ i j)) p (volume.restrict (halfCyl k))) atTop
        (𝓝 0) := by
    intro i j
    simp only [e4]
    have hA := tendsto_eLpNorm_finset_sum hp1 Finset.univ fun l _ =>
      tendsto_eLpNorm_finset_sum hp1 Finset.univ fun m _ =>
        tendsto_eLpNorm_cut_comp_mul hΨm hanti hQm hp hflat (m4 l m) (l4 l m)
          ((hdPm i l).mul (hdPm j m)) (B := B * B) fun z => by
            simp only [Pi.mul_apply]
            rw [abs_mul, NNReal.coe_mul]
            exact mul_le_mul (hdP i l z.2) (hdP j m z.2) (abs_nonneg _) B.2
    have hB := tendsto_eLpNorm_finset_sum hp1 Finset.univ fun l _ =>
      tendsto_eLpNorm_cut_comp_mul hΨm hanti hQm hp hflat (m3 l) (l3 l)
        (measurable_d2Phi i j l) (B := K) fun z => abs_d2Phi_le hDΨ i j l z.2
    have h := hA.add hB
    rw [add_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun n => eLpNorm_add_le hp1
  -- membership of the limits
  have h01 : (0 : ℝ≥0∞) < 1 := zero_lt_one
  obtain ⟨N, hN1, hN2, hN3, hN4⟩ := ((T1.eventually (gt_mem_nhds h01)).and
    ((T2.eventually (gt_mem_nhds h01)).and
      ((eventually_all.2 fun i => (T3 i).eventually (gt_mem_nhds h01)).and
        (eventually_all.2 fun i => eventually_all.2 fun j =>
          (T4 i j).eventually (gt_mem_nhds h01))))).exists
  refine IsW12pSobolev.of_tendsto_p hp1 hp hn
    (memLp_of_eLpNorm_sub_lt (hn N).1 (hN1.trans ENNReal.one_lt_top))
    (memLp_of_eLpNorm_sub_lt (hn N).2.1 (hN2.trans ENNReal.one_lt_top))
    (fun i => memLp_of_eLpNorm_sub_lt ((hn N).2.2.1 i) ((hN3 i).trans ENNReal.one_lt_top))
    (fun i j => memLp_of_eLpNorm_sub_lt ((hn N).2.2.2.1 i j)
      ((hN4 i j).trans ENNReal.one_lt_top)) ?_
  have h3 : Tendsto (fun n => ∑ i, eLpNorm (cut k y₀ r (chainDX (vx n) Ψ DΨ i) -
      cut k y₀ r (chainDX ux Ψ DΨ i)) p (volume.restrict (halfCyl k))) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => T3 i
  have h4 : Tendsto (fun n => ∑ i, ∑ j, eLpNorm (cut k y₀ r (chainDXX (vx n) (vxx n) Ψ DΨ i j) -
      cut k y₀ r (chainDXX ux uxx Ψ DΨ i j)) p (volume.restrict (halfCyl k))) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_finsetSum Finset.univ fun j _ => T4 i j
  simpa [w12pNorm] using ((T1.add T2).add h3).add h4

end ReactionDiffusionLib.ParabolicOblique.Flatten

end
