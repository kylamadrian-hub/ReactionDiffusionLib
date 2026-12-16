/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.Witness
public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.TimeCutS
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.FiniteTime

/-!
# Flattening on the finite cylinder `(T, ∞) × Ω`

Flattening layer of the bounded-domain assembly, finite `T`. The flattening results for
`ℝ × Ω` (`IsFlatNbhd`) transfer to `Q_T = (T, ∞) × Ω` for every `T ∈ ℝ`: for
`u ∈ W^{1,2}_p(Q_T)` and a cut-off `φ` supported over the chart, the transported product
`(u φ) ∘ Ψ` lies in `W^{1,2}_p({t > T, y_0 > 0})` with the chain-rule derivatives
(`isFlatTransport_finiteT`, `IsFlatNbhd.toT`, `exists_finite_flat_cover_T`).

Proof. For `s > 0` the time translate `u(· + s e_t)` is in `W^{1,2}_p(Q_{T−s})`; cut off in time
on `(T − s, T − s/3)` it is in `W^{1,2}_p(ℝ × Ω)` (`isW12pSobolev_tcut_set`), so the result for
`ℝ × Ω` applies, and on `{t > T}` the flattened function is the time translate of the flattened
`u φ`. The flattened functions are in `L_p({t > T, y_0 > 0})` (change of variables,
`ChangeOfVariables.eLpNorm_comp_mul_le`); time translations are continuous in `L_p`, and
`W^{1,2}_p` is closed (`BoundaryStraightening.IsW12pSobolev.of_tendsto_p`).

## References

- N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, AMS GSM 96,
  2008, Definition 2.2.1.
- D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Lemma 7.5 and Section 7.6.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Flatten

open MeasureTheory Filter Topology Set Function Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The flattening property of a chart `Ψ` from the set `Q` to the set `N`, for cut-offs
supported over `W`: for every `u ∈ W^{1,2}_p(Q)` and every `IsC2Bdd` cut-off `φ` with
`tsupport φ ⊆ ℝ × W`, the transported product `(u φ) ∘ Ψ` (cut to `ℝ × B_r(y₀)`) is in
`W^{1,2}_p(N)` with the Leibniz and chain-rule derivatives. -/
def IsFlatTransport (p : ℝ≥0∞) (Q N : Set (ℝ × (Fin d → ℝ))) (k : Fin d) (y₀ : Fin d → ℝ)
    (r : ℝ) (Ψ : (Fin d → ℝ) → Fin d → ℝ)
    (DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (W : Set (EuclideanSpace ℝ (Fin d))) :
    Prop :=
  ∀ {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ},
    IsW12pSobolev p Q u ut ux uxx →
    ∀ {φ : ℝ × (Fin d → ℝ) → ℝ}, IsC2Bdd φ →
      tsupport φ ⊆ {z | WithLp.toLp 2 z.2 ∈ W} →
      IsW12pSobolev p N
        (cut k y₀ r fun z => u (spaceMap Ψ z) * φ (spaceMap Ψ z))
        (cut k y₀ r (chainDT (fun z => ut z * φ z + u z * dT φ z) Ψ))
        (fun i => cut k y₀ r (chainDX (fun i z => ux i z * φ z + u z * dX φ i z) Ψ DΨ i))
        (fun i j => cut k y₀ r (chainDXX (fun i z => ux i z * φ z + u z * dX φ i z)
          (fun i j z => uxx i j z * φ z + ux i z * dX φ j z + (ux j z * dX φ i z +
            u z * dXX φ i j z)) Ψ DΨ i j))

/-! ### Translates of cut-offs -/

section Translate

variable {φ : ℝ × (Fin d → ℝ) → ℝ} (w : ℝ × (Fin d → ℝ))

theorem dT_comp_add (z : ℝ × (Fin d → ℝ)) : dT (fun z => φ (z + w)) z = dT φ (z + w) := by
  simp only [dT, fderiv_comp_add_right]

theorem dX_comp_add (i : Fin d) (z : ℝ × (Fin d → ℝ)) :
    dX (fun z => φ (z + w)) i z = dX φ i (z + w) := by
  simp only [dX, fderiv_comp_add_right]

theorem dXX_comp_add (i j : Fin d) (z : ℝ × (Fin d → ℝ)) :
    dXX (fun z => φ (z + w)) i j z = dXX φ i j (z + w) := by
  have e : dX (fun z => φ (z + w)) i = fun z => dX φ i (z + w) :=
    funext fun z => dX_comp_add w i z
  simp only [dXX, e, fderiv_comp_add_right]

theorem IsC2Bdd.comp_add (hφ : IsC2Bdd φ) : IsC2Bdd fun z => φ (z + w) := by
  obtain ⟨h1, ⟨C0, h0⟩, ⟨Ct, ht⟩, hx, hxx⟩ := hφ
  refine ⟨h1.comp (contDiff_id.add contDiff_const), ⟨C0, fun z => h0 _⟩,
    ⟨Ct, fun z => by rw [dT_comp_add]; exact ht _⟩, fun i => ?_, fun i j => ?_⟩
  · obtain ⟨C, hC⟩ := hx i
    exact ⟨C, fun z => by rw [dX_comp_add]; exact hC _⟩
  · obtain ⟨C, hC⟩ := hxx i j
    exact ⟨C, fun z => by rw [dXX_comp_add]; exact hC _⟩

end Translate

theorem snd_add_dirT (z : ℝ × (Fin d → ℝ)) (s : ℝ) :
    (z + s • (dirT : ℝ × (Fin d → ℝ))).2 = z.2 := by
  simp [dirT]

theorem fst_add_dirT (z : ℝ × (Fin d → ℝ)) (s : ℝ) :
    (z + s • (dirT : ℝ × (Fin d → ℝ))).1 = z.1 + s := by
  simp [dirT]

theorem tsupport_comp_add_dirT_subset {φ : ℝ × (Fin d → ℝ) → ℝ}
    {W : Set (EuclideanSpace ℝ (Fin d))} (h : tsupport φ ⊆ {z | WithLp.toLp 2 z.2 ∈ W})
    (s : ℝ) :
    tsupport (fun z => φ (z + s • (dirT : ℝ × (Fin d → ℝ)))) ⊆ {z | WithLp.toLp 2 z.2 ∈ W} := by
  intro z hz
  have e := tsupport_comp_eq_preimage φ (Homeomorph.addRight (s • (dirT : ℝ × (Fin d → ℝ))))
  have hz' : z ∈ (Homeomorph.addRight (s • (dirT : ℝ × (Fin d → ℝ)))) ⁻¹' tsupport φ := by
    rw [← e]; exact hz
  have h2 : z + s • dirT ∈ {z : ℝ × (Fin d → ℝ) | WithLp.toLp 2 z.2 ∈ W} := h hz'
  change WithLp.toLp 2 (z + s • (dirT : ℝ × (Fin d → ℝ))).2 ∈ W at h2
  rwa [snd_add_dirT] at h2

theorem spaceMap_add_dirT (Ψ : (Fin d → ℝ) → Fin d → ℝ) (z : ℝ × (Fin d → ℝ)) (s : ℝ) :
    spaceMap Ψ (z + s • (dirT : ℝ × (Fin d → ℝ))) = spaceMap Ψ z + s • dirT := by
  ext <;> simp [spaceMap, dirT]

theorem cut_add_dirT (k : Fin d) (y₀ : Fin d → ℝ) (r : ℝ) (F : ℝ × (Fin d → ℝ) → ℂ)
    (z : ℝ × (Fin d → ℝ)) (s : ℝ) :
    cut k y₀ r F (z + s • (dirT : ℝ × (Fin d → ℝ))) =
      cut k y₀ r (fun z => F (z + s • (dirT : ℝ × (Fin d → ℝ)))) z := by
  unfold cut
  by_cases hz : z.2 ∈ ball y₀ r ∧ 0 ≤ z.2 k
  · rw [indicator_of_mem (show z ∈ {z : ℝ × (Fin d → ℝ) | z.2 ∈ ball y₀ r ∧ 0 ≤ z.2 k} from hz),
      indicator_of_mem (show z + s • (dirT : ℝ × (Fin d → ℝ)) ∈
        {z : ℝ × (Fin d → ℝ) | z.2 ∈ ball y₀ r ∧ 0 ≤ z.2 k} by
          change (z + s • (dirT : ℝ × (Fin d → ℝ))).2 ∈ ball y₀ r ∧ _
          rw [snd_add_dirT]; exact hz)]
  · rw [indicator_of_notMem (show z ∉ {z : ℝ × (Fin d → ℝ) | z.2 ∈ ball y₀ r ∧ 0 ≤ z.2 k}
        from hz), indicator_of_notMem (show z + s • (dirT : ℝ × (Fin d → ℝ)) ∉
        {z : ℝ × (Fin d → ℝ) | z.2 ∈ ball y₀ r ∧ 0 ≤ z.2 k} by
          change ¬ ((z + s • (dirT : ℝ × (Fin d → ℝ))).2 ∈ ball y₀ r ∧ _)
          rw [snd_add_dirT]; exact hz)]

theorem cut_congr_pt {k : Fin d} {y₀ : Fin d → ℝ} {r : ℝ} {F G : ℝ × (Fin d → ℝ) → ℂ}
    {z : ℝ × (Fin d → ℝ)} (h : F z = G z) : cut k y₀ r F z = cut k y₀ r G z := by
  unfold cut
  by_cases hz : z ∈ {z : ℝ × (Fin d → ℝ) | z.2 ∈ ball y₀ r ∧ 0 ≤ z.2 k}
  · rw [indicator_of_mem hz, indicator_of_mem hz, h]
  · rw [indicator_of_notMem hz, indicator_of_notMem hz]

/-! ### Sets -/

theorem parabolicCyl_bot_eq (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    parabolicCyl Ω ⊥ = {z : ℝ × (Fin d → ℝ) | WithLp.toLp 2 z.2 ∈ Ω} := by
  ext z; simp [parabolicCyl, halfSpace]

theorem measurableSet_parabolicCyl {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (T : WithBot ℝ) : MeasurableSet (parabolicCyl Ω T) :=
  (isOpen_halfSpace d T).measurableSet.inter
    (hΩ.preimage ((PiLp.continuous_toLp 2 _).comp continuous_snd).measurable)

theorem preimage_add_dirT_parabolicCyl (Ω : Set (EuclideanSpace ℝ (Fin d))) (T s : ℝ) :
    (· + s • (dirT : ℝ × (Fin d → ℝ))) ⁻¹' parabolicCyl Ω (T : WithBot ℝ) =
      parabolicCyl Ω ((T - s : ℝ) : WithBot ℝ) := by
  ext z
  simp only [parabolicCyl, mem_preimage, mem_inter_iff, mem_halfSpace_coe, mem_ofPred_eq,
    fst_add_dirT, snd_add_dirT]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩

/-! ### `L_p` bounds on the flat side -/

section Lp

variable {k : Fin d} {y₀ : Fin d → ℝ} {r : ℝ} {Ψ : (Fin d → ℝ) → Fin d → ℝ} {L : ℝ≥0}
  {Q N : Set (ℝ × (Fin d → ℝ))} {p : ℝ≥0∞}

theorem memLp_cut_comp_mul (hΨm : Measurable Ψ) (hanti : AntilipschitzWith L Ψ)
    (hQm : MeasurableSet Q) (hp : p ≠ ∞)
    (hsub : {z : ℝ × (Fin d → ℝ) | z.2 ∈ ball y₀ r ∧ 0 ≤ z.2 k} ∩ N ⊆ spaceMap Ψ ⁻¹' Q)
    {f : ℝ × (Fin d → ℝ) → ℂ} (hf : MemLp f p (volume.restrict Q)) {c : ℝ × (Fin d → ℝ) → ℝ}
    (hc : Measurable c) {B : ℝ≥0} (hcB : ∀ z, |c z| ≤ B) :
    MemLp (cut k y₀ r fun z => f (spaceMap Ψ z) * c z) p (volume.restrict N) := by
  have hC : ((L : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
      (ENNReal.rpow_ne_top_of_nonneg (Nat.cast_nonneg _) ENNReal.coe_ne_top)
  have hlt := (eLpNorm_comp_mul_le hΨm hanti hQm hp hf.aestronglyMeasurable hc hcB).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.mul_lt_top hC.lt_top hf.eLpNorm_lt_top))
  have h1 : MemLp (fun z => f (spaceMap Ψ z) * c z) p (volume.restrict (spaceMap Ψ ⁻¹' Q)) :=
    hlt
  rw [cut, memLp_indicator_iff_restrict (measurableSet_cutSet k y₀ r).nullMeasurableSet,
    Measure.restrict_restrict (measurableSet_cutSet k y₀ r)]
  exact h1.mono_measure (Measure.restrict_mono hsub le_rfl)

theorem memLp_cut_comp (hΨm : Measurable Ψ) (hanti : AntilipschitzWith L Ψ)
    (hQm : MeasurableSet Q) (hp : p ≠ ∞)
    (hsub : {z : ℝ × (Fin d → ℝ) | z.2 ∈ ball y₀ r ∧ 0 ≤ z.2 k} ∩ N ⊆ spaceMap Ψ ⁻¹' Q)
    {f : ℝ × (Fin d → ℝ) → ℂ} (hf : MemLp f p (volume.restrict Q)) :
    MemLp (cut k y₀ r fun z => f (spaceMap Ψ z)) p (volume.restrict N) := by
  have h := memLp_cut_comp_mul hΨm hanti hQm hp hsub hf (c := fun _ => 1) measurable_const
    (B := 1) (fun _ => by simp)
  simpa using h

theorem memLp_cut_chainDX (hΨm : Measurable Ψ) (hanti : AntilipschitzWith L Ψ)
    (hQm : MeasurableSet Q) (hp : p ≠ ∞)
    (hsub : {z : ℝ × (Fin d → ℝ) | z.2 ∈ ball y₀ r ∧ 0 ≤ z.2 k} ∩ N ⊆ spaceMap Ψ ⁻¹' Q)
    {DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K : ℝ≥0} (hDΨ : LipschitzWith K DΨ)
    {M : ℝ} (hM : ∀ y, ‖DΨ y‖ ≤ M) {fx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hf : ∀ i, MemLp (fx i) p (volume.restrict Q)) (i : Fin d) :
    MemLp (cut k y₀ r (chainDX fx Ψ DΨ i)) p (volume.restrict N) := by
  have e : chainDX fx Ψ DΨ i = ∑ l, fun z => fx l (spaceMap Ψ z) * dPhi DΨ i l z.2 := by
    funext z; simp [chainDX]
  rw [e, cut_sum]
  exact memLp_finsetSum' _ fun l _ => memLp_cut_comp_mul hΨm hanti hQm hp hsub (hf l)
    (continuous_dPhi hDΨ.continuous i l).measurable (B := M.toNNReal)
    fun z => (abs_dPhi_le hM i l z.2).trans (Real.le_coe_toNNReal _)

theorem memLp_cut_chainDXX (hΨm : Measurable Ψ) (hanti : AntilipschitzWith L Ψ)
    (hQm : MeasurableSet Q) (hp : p ≠ ∞)
    (hsub : {z : ℝ × (Fin d → ℝ) | z.2 ∈ ball y₀ r ∧ 0 ≤ z.2 k} ∩ N ⊆ spaceMap Ψ ⁻¹' Q)
    {DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K : ℝ≥0} (hDΨ : LipschitzWith K DΨ)
    {M : ℝ} (hM : ∀ y, ‖DΨ y‖ ≤ M) {fx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {fxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hf : ∀ i, MemLp (fx i) p (volume.restrict Q))
    (hff : ∀ i j, MemLp (fxx i j) p (volume.restrict Q)) (i j : Fin d) :
    MemLp (cut k y₀ r (chainDXX fx fxx Ψ DΨ i j)) p (volume.restrict N) := by
  have e : chainDXX fx fxx Ψ DΨ i j = (∑ m, ∑ n, fun z => fxx m n (spaceMap Ψ z) *
      (dPhi DΨ i m z.2 * dPhi DΨ j n z.2 : ℝ)) +
      ∑ m, fun z => fx m (spaceMap Ψ z) * d2Phi DΨ i j m z.2 := by
    funext z; simp [chainDXX]
  have hM0 : ∀ a b : Fin d, ∀ z : ℝ × (Fin d → ℝ),
      |dPhi DΨ i a z.2 * dPhi DΨ j b z.2| ≤ ((M.toNNReal * M.toNNReal : ℝ≥0) : ℝ) := by
    intro a b z
    rw [abs_mul, NNReal.coe_mul]
    exact mul_le_mul ((abs_dPhi_le hM i a z.2).trans (Real.le_coe_toNNReal _))
      ((abs_dPhi_le hM j b z.2).trans (Real.le_coe_toNNReal _)) (abs_nonneg _) (by positivity)
  rw [e, cut_add, cut_sum, cut_sum]
  refine (memLp_finsetSum' _ fun m _ => ?_).add (memLp_finsetSum' _ fun m _ => ?_)
  · rw [cut_sum]
    exact memLp_finsetSum' _ fun n _ => memLp_cut_comp_mul hΨm hanti hQm hp hsub (hff m n)
      ((continuous_dPhi hDΨ.continuous i m).mul (continuous_dPhi hDΨ.continuous j n)).measurable
      (hM0 m n)
  · exact memLp_cut_comp_mul hΨm hanti hQm hp hsub (hf m) (measurable_d2Phi i j m)
      (abs_d2Phi_le hDΨ i j m ·.2)

end Lp

/-! ### The translated statement -/

theorem tcut_timeCut_eq {T s : ℝ} (hs : 0 < s) (f : ℝ × (Fin d → ℝ) → ℂ)
    {z : ℝ × (Fin d → ℝ)} (hz : T < z.1) :
    tcut (T - s) (timeCut (T - s) (s / 3)) f z = f z := by
  rw [tcut_of_mem (by linarith), timeCut_of_ge (by positivity) (by linarith)]
  simp

theorem tcut_timeCut'_eq {T s : ℝ} (hs : 0 < s) (f : ℝ × (Fin d → ℝ) → ℂ)
    {z : ℝ × (Fin d → ℝ)} (hz : T < z.1) :
    tcut (T - s) (timeCut' (T - s) (s / 3)) f z = 0 := by
  rw [tcut_of_mem (by linarith), Assembly.timeCut'_of_gt (by positivity) (by linarith)]
  simp

/-- For `s > 0` the time translate by `s` of the flattened product is in
`W^{1,2}_p({t > T, y_k > 0})`. -/
theorem isW12pSobolev_translate_finiteT {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {k : Fin d} {y₀ : Fin d → ℝ} {r : ℝ} {Ψ : (Fin d → ℝ) → Fin d → ℝ}
    {DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {W : Set (EuclideanSpace ℝ (Fin d))}
    (hfl : IsFlatTransport p (parabolicCyl Ω ⊥) (halfCyl k) k y₀ r Ψ DΨ W) {T s : ℝ}
    (hs : 0 < s) {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (parabolicCyl Ω (T : WithBot ℝ)) u ut ux uxx)
    {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : IsC2Bdd φ) (hφW : tsupport φ ⊆ {z | WithLp.toLp 2 z.2 ∈ W}) :
    IsW12pSobolev p (neumannCyl k (T : WithBot ℝ))
      (fun z => (cut k y₀ r fun z => u (spaceMap Ψ z) * φ (spaceMap Ψ z)) (z + s • dirT))
      (fun z => cut k y₀ r (chainDT (fun z => ut z * φ z + u z * dT φ z) Ψ) (z + s • dirT))
      (fun i z => cut k y₀ r (chainDX (fun i z => ux i z * φ z + u z * dX φ i z) Ψ DΨ i)
        (z + s • dirT))
      (fun i j z => cut k y₀ r (chainDXX (fun i z => ux i z * φ z + u z * dX φ i z)
          (fun i j z => uxx i j z * φ z + ux i z * dX φ j z + (ux j z * dX φ i z +
            u z * dXX φ i j z)) Ψ DΨ i j) (z + s • dirT)) := by
  have hT := IsW12pSobolev.comp_add hu (s • dirT)
  rw [preimage_add_dirT_parabolicCyl] at hT
  have hV := isW12pSobolev_tcut_set (S := {z : ℝ × (Fin d → ℝ) | WithLp.toLp 2 z.2 ∈ Ω})
    (T := T - s) (ε := s / 3) (by positivity) hT
  rw [← parabolicCyl_bot_eq] at hV
  have H := (hfl hV (IsC2Bdd.comp_add (s • dirT) hφ) (tsupport_comp_add_dirT_subset hφW s)).mono
    (inter_subset_right : neumannCyl k (T : WithBot ℝ) ⊆ halfCyl k)
  have hU := fun {z : ℝ × (Fin d → ℝ)} (hz : T < z.1) (f : ℝ × (Fin d → ℝ) → ℂ) =>
    tcut_timeCut_eq hs f hz
  have hU' := fun {z : ℝ × (Fin d → ℝ)} (hz : T < z.1) (f : ℝ × (Fin d → ℝ) → ℂ) =>
    tcut_timeCut'_eq hs f hz
  have hae := ae_restrict_mem (μ := volume) (measurableSet_neumannCyl k (T : WithBot ℝ))
  refine H.congr_ae ?_ ?_ (fun i => ?_) fun i j => ?_ <;>
  · filter_upwards [hae] with z hz
    have hz1 : T < (spaceMap Ψ z).1 := mem_halfSpace_coe.1 hz.1
    rw [cut_add_dirT]
    refine cut_congr_pt ?_
    simp only [chainDT, chainDX, chainDXX, Pi.add_apply, hU hz1, hU' hz1, dT_comp_add,
      dX_comp_add, dXX_comp_add, spaceMap_add_dirT, snd_add_dirT, add_zero]

/-! ### Finite `T` -/

/-- **Flattening on `(T, ∞) × Ω`.** A chart with the flattening property on `ℝ × Ω` has it on
`(T, ∞) × Ω`, with target `{t > T, y_k > 0}`, for every `T ∈ ℝ`. -/
theorem isFlatTransport_finiteT {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩm : MeasurableSet Ω) {k : Fin d}
    {y₀ : Fin d → ℝ} {r : ℝ} {Ψ : (Fin d → ℝ) → Fin d → ℝ}
    {DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M : ℝ}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y)
    (hDΨ : LipschitzWith K DΨ) (hM : ∀ y, ‖DΨ y‖ ≤ M) (hanti : AntilipschitzWith L Ψ)
    (hflat : ∀ t, ∀ y ∈ ball y₀ r, (t, Ψ y) ∈ parabolicCyl Ω ⊥ ↔ 0 < y k)
    (hfl : IsFlatTransport p (parabolicCyl Ω ⊥) (halfCyl k) k y₀ r Ψ DΨ W) (T : ℝ) :
    IsFlatTransport p (parabolicCyl Ω (T : WithBot ℝ)) (neumannCyl k (T : WithBot ℝ)) k y₀ r
      Ψ DΨ W := by
  intro u ut ux uxx hu φ hφ hφW
  set Q := parabolicCyl Ω (T : WithBot ℝ)
  set N := neumannCyl k (T : WithBot ℝ)
  have hΨm : Measurable Ψ :=
    (continuous_iff_continuousAt.2 fun y => (hΨ y).continuousAt).measurable
  have hQm : MeasurableSet Q := measurableSet_parabolicCyl hΩm _
  have hsub : {z : ℝ × (Fin d → ℝ) | z.2 ∈ ball y₀ r ∧ 0 ≤ z.2 k} ∩ N ⊆ spaceMap Ψ ⁻¹' Q := by
    rintro z ⟨⟨hzB, -⟩, hzT, hzk⟩
    have h := (hflat z.1 z.2 hzB).2 hzk
    rw [parabolicCyl_bot_eq] at h
    exact ⟨hzT, h⟩
  -- the Leibniz expressions are in `L_p(Q)`
  obtain ⟨hu1, hu2, hu3, hu4, -⟩ := id hu
  obtain ⟨hφc, ⟨B0, hB0⟩, ⟨Bt, hBt⟩, hBx, hBxx⟩ := hφ
  choose Bx hBx using hBx
  choose Bxx hBxx using hBxx
  have hφ' : IsC2Bdd φ := ⟨hφc, ⟨B0, hB0⟩, ⟨Bt, hBt⟩, fun i => ⟨Bx i, hBx i⟩,
    fun i j => ⟨Bxx i j, hBxx i j⟩⟩
  have mφ : Measurable φ := hφc.continuous.measurable
  have mt : Measurable (dT φ) := hφ'.continuous_dT.measurable
  have mx : ∀ i, Measurable (dX φ i) := fun i => (hφ'.differentiable_dX i).continuous.measurable
  have mxx : ∀ i j, Measurable (dXX φ i j) := fun i j => (hφ'.continuous_dXX i j).measurable
  have mL : ∀ {g : ℝ × (Fin d → ℝ) → ℂ} {c : ℝ × (Fin d → ℝ) → ℝ} {C : ℝ},
      MemLp g p (volume.restrict Q) → Measurable c → (∀ z, |c z| ≤ C) →
      MemLp (fun z => g z * c z) p (volume.restrict Q) := fun hg hc hC =>
    memLp_mul_ofReal hg hc.aestronglyMeasurable (Eventually.of_forall hC)
  have L0 : MemLp (cut k y₀ r fun z => u (spaceMap Ψ z) * φ (spaceMap Ψ z)) p
      (volume.restrict N) :=
    memLp_cut_comp hΨm hanti hQm hp hsub (f := fun z => u z * φ z) (mL hu1 mφ hB0)
  have Lt : MemLp (cut k y₀ r (chainDT (fun z => ut z * φ z + u z * dT φ z) Ψ)) p
      (volume.restrict N) :=
    memLp_cut_comp hΨm hanti hQm hp hsub ((mL hu2 mφ hB0).add (mL hu1 mt hBt))
  have hfx : ∀ i, MemLp (fun z => ux i z * φ z + u z * dX φ i z) p (volume.restrict Q) :=
    fun i => (mL (hu3 i) mφ hB0).add (mL hu1 (mx i) (hBx i))
  have Lx := memLp_cut_chainDX (k := k) (y₀ := y₀) (r := r) hΨm hanti hQm hp hsub hDΨ hM hfx
  have Lxx := memLp_cut_chainDXX (k := k) (y₀ := y₀) (r := r) hΨm hanti hQm hp hsub hDΨ hM hfx
    (fxx := fun i j z => uxx i j z * φ z + ux i z * dX φ j z + (ux j z * dX φ i z +
      u z * dXX φ i j z))
    fun i j => ((mL (hu4 i j) mφ hB0).add (mL (hu3 i) (mx j) (hBx j))).add
      ((mL (hu3 j) (mx i) (hBx i)).add (mL hu1 (mxx i j) (hBxx i j)))
  -- the translates and their convergence
  have hn := fun j : ℕ => isW12pSobolev_translate_finiteT hfl (s := 1 / ((j : ℝ) + 1))
    (by positivity) hu hφ' hφW
  have tr := fun {f : ℝ × (Fin d → ℝ) → ℂ} (hf : MemLp f p (volume.restrict N)) =>
    Assembly.tendsto_eLpNorm_translate_neumannCyl hp1 hp k T hf
  refine BoundaryStraightening.IsW12pSobolev.of_tendsto_p hp1 hp hn L0 Lt Lx Lxx ?_
  unfold w12pNorm
  have h3 := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) => tr (Lx i)
  have h4 := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
    tendsto_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) => tr (Lxx i j)
  simp only [Finset.sum_const_zero] at h3 h4
  have h := (((tr L0).add (tr Lt)).add h3).add h4
  simp only [add_zero] at h
  exact h

/-- `W` carries a global flattening chart of `ℝ × Ω` that also flattens every finite cylinder
`(T, ∞) × Ω` onto `{t > T, y_0 > 0}`. -/
def IsFlatNbhdT (p : ℝ≥0∞) (hd : 0 < d) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (W : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (Ψ : (Fin d → ℝ) → Fin d → ℝ) (DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (K L : ℝ≥0) (M : ℝ) (y₀ : Fin d → ℝ) (r : ℝ),
    0 < r ∧ (∀ y, HasFDerivAt Ψ (DΨ y) y) ∧ LipschitzWith K DΨ ∧ (∀ y, ‖DΨ y‖ ≤ M) ∧
    AntilipschitzWith L Ψ ∧
    (∀ t, ∀ y ∈ ball y₀ r, (t, Ψ y) ∈ parabolicCyl Ω ⊥ ↔ 0 < y ⟨0, hd⟩) ∧
    (∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (r / 4)) ∧
    IsFlatTransport p (parabolicCyl Ω ⊥) (halfCyl ⟨0, hd⟩) ⟨0, hd⟩ y₀ r Ψ DΨ W ∧
    ∀ T : ℝ, IsFlatTransport p (parabolicCyl Ω (T : WithBot ℝ))
      (neumannCyl ⟨0, hd⟩ (T : WithBot ℝ)) ⟨0, hd⟩ y₀ r Ψ DΨ W

theorem IsFlatNbhd.toT {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {hd : 0 < d}
    {Ω W : Set (EuclideanSpace ℝ (Fin d))} (hΩm : MeasurableSet Ω) (h : IsFlatNbhd p hd Ω W) :
    IsFlatNbhdT p hd Ω W := by
  obtain ⟨Ψ, DΨ, K, L, M, y₀, r, hr, hΨ, hDΨ, hM, hanti, hflat, hWb, hfl⟩ := h
  exact ⟨Ψ, DΨ, K, L, M, y₀, r, hr, hΨ, hDΨ, hM, hanti, hflat, hWb, hfl,
    isFlatTransport_finiteT hp1 hp hΩm hΨ hDΨ hM hanti hflat hfl⟩

/-- **Finite flattening cover of the boundary, every `T`.** -/
theorem exists_finite_flat_cover_T {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsC11Domain hd Ω) :
    ∃ (s : Finset (EuclideanSpace ℝ (Fin d))) (W : EuclideanSpace ℝ (Fin d) →
        Set (EuclideanSpace ℝ (Fin d))),
      (∀ x ∈ s, x ∈ frontier Ω ∧ IsOpen (W x) ∧ Bornology.IsBounded (W x) ∧
        IsFlatNbhdT p hd Ω (W x)) ∧ frontier Ω ⊆ ⋃ x ∈ s, W x := by
  obtain ⟨s, W, hW, hcov⟩ := exists_finite_flat_cover hp1 hp hd hΩ
  exact ⟨s, W, fun x hx => ⟨(hW x hx).1, (hW x hx).2.1, (hW x hx).2.2.1,
    (hW x hx).2.2.2.toT hp1 hp hΩ.isOpen.measurableSet⟩, hcov⟩

/-- Non-vacuity: the boundary of the unit ball has a finite cover by neighbourhoods carrying
charts that flatten every finite cylinder (`p = 2`); the cover is nonempty since the sphere
is. -/
theorem exists_flat_cover_ball_T (hd : 0 < d) :
    ∃ (s : Finset (EuclideanSpace ℝ (Fin d))) (W : EuclideanSpace ℝ (Fin d) →
        Set (EuclideanSpace ℝ (Fin d))),
      s.Nonempty ∧
      (∀ x ∈ s, x ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ∧ IsOpen (W x) ∧
        Bornology.IsBounded (W x) ∧ IsFlatNbhdT 2 hd (ball 0 1) (W x)) ∧
      frontier (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ⊆ ⋃ x ∈ s, W x := by
  obtain ⟨s, W, hW, hcov⟩ := exists_finite_flat_cover_T (p := 2) (by norm_num) (by norm_num) hd
    (TauCeti.PDE.isC11Domain_ball hd 0 one_pos)
  refine ⟨s, W, ?_, hW, hcov⟩
  obtain ⟨x, hx, -⟩ := mem_iUnion₂.1 (hcov (single_mem_frontier_ball hd))
  exact ⟨x, hx⟩

end ReactionDiffusionLib.ParabolicOblique.Flatten

end
