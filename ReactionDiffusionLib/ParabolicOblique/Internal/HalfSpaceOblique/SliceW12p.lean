/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.SliceAe
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsW12pSobolev

/-!
# Slices of `W^{1,2}_p` functions on the half-space cylinder

Parabolic analogue of Krylov, GSM 96, Exercise 1.3.20 (Sobolev functions on slices), for the
slices `{x^k = s}` of `Q = {t > T, x^k > 0} ⊆ ℝ × ℝ^{d+1}`: if `u ∈ W^{1,2}_p(Q)` (Krylov,
Definition 2.2.1), `1 ≤ p < ∞`, then for a.e. `s > 0` the slice `(t, y) ↦ u(t, x)` with
`x^k = s`, `x′ = y` is in `W^{1,2}_p(ℝ^{d+1}_T)` (dimension `d`), with Sobolev derivatives the
slices of `u_t`, `D_{k′(i)} u`, `D_{k′(i)} D_{k′(j)} u`, `k′ = k.succAbove`
(`IsW12pSobolev.slice`).

Proof: `C^{1,2}(Q̄)` witnesses restrict to `C^{1,2}` witnesses on every slice `s > 0`
(`IsC12BarWitness.slice`), and a common subsequence of the defining sequence converges in
`L_p` on almost every slice (`exists_subseq_ae_slice`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal

variable {d : ℕ}

theorem IsBddContExtendsToClosure.slice {k : Fin (d + 1)} {T : WithBot ℝ}
    {g : ℝ × (Fin (d + 1) → ℝ) → ℂ} (hg : IsBddContExtendsToClosure (neumannCyl k T) g)
    {s : ℝ} (hs : 0 < s) :
    IsBddContExtendsToClosure (halfSpace d T) (fun w => g (sliceIncl k s w)) := by
  obtain ⟨⟨C, hC⟩, hgc, G, hGc, hGe⟩ := hg
  have hmap : MapsTo (sliceIncl k s) (halfSpace d T) (neumannCyl k T) :=
    fun w hw => sliceIncl_mem hs hw
  have hc := continuous_sliceIncl k s
  refine ⟨⟨C, fun w hw => hC _ (hmap hw)⟩, hgc.comp hc.continuousOn hmap,
    fun w => G (sliceIncl k s w), hGc.comp hc.continuousOn fun w hw => map_mem_closure hc hw hmap,
    fun w hw => hGe (hmap hw)⟩

theorem sliceIncl_update {k : Fin (d + 1)} (s : ℝ) (w : ℝ × (Fin d → ℝ)) (i : Fin d) (σ : ℝ) :
    sliceIncl k s (w.1, Function.update w.2 i σ) =
      ((sliceIncl k s w).1, Function.update (sliceIncl k s w).2 (k.succAbove i) σ) := by
  simp [sliceIncl, Fin.insertNth_update]

theorem sliceIncl_snd_succAbove {k : Fin (d + 1)} (s : ℝ) (w : ℝ × (Fin d → ℝ)) (i : Fin d) :
    (sliceIncl k s w).2 (k.succAbove i) = w.2 i := by
  simp [sliceIncl]

/-- `C^{1,2}(Q̄)` witnesses restrict to slices `s > 0`. -/
theorem IsC12BarWitness.slice {k : Fin (d + 1)} {T : WithBot ℝ}
    {v vt : ℝ × (Fin (d + 1) → ℝ) → ℂ} {vx : Fin (d + 1) → ℝ × (Fin (d + 1) → ℝ) → ℂ}
    {vxx : Fin (d + 1) → Fin (d + 1) → ℝ × (Fin (d + 1) → ℝ) → ℂ}
    (hv : IsC12BarWitness (neumannCyl k T) v vt vx vxx) {s : ℝ} (hs : 0 < s) :
    IsC12BarWitness (halfSpace d T) (fun w => v (sliceIncl k s w))
      (fun w => vt (sliceIncl k s w)) (fun i w => vx (k.succAbove i) (sliceIncl k s w))
      (fun i j w => vxx (k.succAbove i) (k.succAbove j) (sliceIncl k s w)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hv
  refine ⟨fun w hw => h1 _ (sliceIncl_mem hs hw), fun i w hw => ?_, fun i j w hw => ?_,
    IsBddContExtendsToClosure.slice h4 hs, IsBddContExtendsToClosure.slice h5 hs,
    fun i => IsBddContExtendsToClosure.slice (h6 _) hs,
    fun i j => IsBddContExtendsToClosure.slice (h7 _ _) hs⟩
  · have h := h2 (k.succAbove i) _ (sliceIncl_mem (k := k) hs hw)
    rw [sliceIncl_snd_succAbove] at h
    simp only [sliceIncl_update]
    exact h
  · have h := h3 (k.succAbove i) (k.succAbove j) _ (sliceIncl_mem (k := k) hs hw)
    rw [sliceIncl_snd_succAbove] at h
    simp only [sliceIncl_update]
    exact h

/-- **Slices of `W^{1,2}_p(Q)`** (parabolic Krylov Exercise 1.3.20). -/
theorem IsW12pSobolev.slice {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ∞) {k : Fin (d + 1)}
    {T : WithBot ℝ} {u ut : ℝ × (Fin (d + 1) → ℝ) → ℂ}
    {ux : Fin (d + 1) → ℝ × (Fin (d + 1) → ℝ) → ℂ}
    {uxx : Fin (d + 1) → Fin (d + 1) → ℝ × (Fin (d + 1) → ℝ) → ℂ}
    (hu : IsW12pSobolev p (neumannCyl k T) u ut ux uxx) :
    ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioi 0),
      IsW12pSobolev p (halfSpace d T) (fun w => u (sliceIncl k s w))
        (fun w => ut (sliceIncl k s w)) (fun i w => ux (k.succAbove i) (sliceIncl k s w))
        (fun i j w => uxx (k.succAbove i) (k.succAbove j) (sliceIncl k s w)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  obtain ⟨hu1, hu2, hu3, hu4, v, vt, vx, vxx, hv, hvL, hc1, hc2, hc3, hc4⟩ := hu
  let f : ℕ → (Unit ⊕ Unit ⊕ Fin d ⊕ (Fin d × Fin d)) → ℝ × (Fin (d + 1) → ℝ) → ℂ :=
    fun n => Sum.elim (fun _ => v n) (Sum.elim (fun _ => vt n)
      (Sum.elim (fun i => vx n (k.succAbove i))
        (fun ij => vxx n (k.succAbove ij.1) (k.succAbove ij.2))))
  let F : (Unit ⊕ Unit ⊕ Fin d ⊕ (Fin d × Fin d)) → ℝ × (Fin (d + 1) → ℝ) → ℂ :=
    Sum.elim (fun _ => u) (Sum.elim (fun _ => ut)
      (Sum.elim (fun i => ux (k.succAbove i))
        (fun ij => uxx (k.succAbove ij.1) (k.succAbove ij.2))))
  have hfm : ∀ n c, AEStronglyMeasurable (f n c) (volume.restrict (neumannCyl k T)) := by
    intro n c
    rcases c with _ | _ | i | ⟨i, j⟩
    · exact (hvL n).1.aestronglyMeasurable
    · exact (hvL n).2.1.aestronglyMeasurable
    · exact ((hvL n).2.2.1 _).aestronglyMeasurable
    · exact ((hvL n).2.2.2 _ _).aestronglyMeasurable
  have hFm : ∀ c, AEStronglyMeasurable (F c) (volume.restrict (neumannCyl k T)) := by
    intro c
    rcases c with _ | _ | i | ⟨i, j⟩
    · exact hu1.aestronglyMeasurable
    · exact hu2.aestronglyMeasurable
    · exact (hu3 _).aestronglyMeasurable
    · exact (hu4 _ _).aestronglyMeasurable
  have hlim : ∀ c, Tendsto (fun n => eLpNorm (f n c - F c) p
      (volume.restrict (neumannCyl k T))) atTop (𝓝 0) := by
    intro c
    rcases c with _ | _ | i | ⟨i, j⟩
    · exact hc1
    · exact hc2
    · exact hc3 _
    · exact hc4 _ _
  obtain ⟨φ, hφ⟩ := exists_subseq_ae_slice k T hp0 hpt hfm hFm hlim
  have A1 := memLp_slice k T hp0 hpt hu1
  have A2 := memLp_slice k T hp0 hpt hu2
  have A3 := ae_all_iff.2 fun i => memLp_slice k T hp0 hpt (hu3 (k.succAbove i))
  have A4 := ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
    memLp_slice k T hp0 hpt (hu4 (k.succAbove i) (k.succAbove j))
  have B1 := ae_all_iff.2 fun n => memLp_slice k T hp0 hpt (hvL n).1
  have B2 := ae_all_iff.2 fun n => memLp_slice k T hp0 hpt (hvL n).2.1
  have B3 := ae_all_iff.2 fun n => ae_all_iff.2 fun i =>
    memLp_slice k T hp0 hpt ((hvL n).2.2.1 (k.succAbove i))
  have B4 := ae_all_iff.2 fun n => ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
    memLp_slice k T hp0 hpt ((hvL n).2.2.2 (k.succAbove i) (k.succAbove j))
  filter_upwards [hφ, A1, A2, A3, A4, B1, B2, B3, B4,
    ae_restrict_mem measurableSet_Ioi] with s hs a1 a2 a3 a4 b1 b2 b3 b4 hpos
  exact ⟨a1, a2, a3, a4, fun j w => v (φ j) (sliceIncl k s w),
    fun j w => vt (φ j) (sliceIncl k s w),
    fun j i w => vx (φ j) (k.succAbove i) (sliceIncl k s w),
    fun j i i' w => vxx (φ j) (k.succAbove i) (k.succAbove i') (sliceIncl k s w),
    fun j => IsC12BarWitness.slice (hv (φ j)) hpos,
    fun j => ⟨b1 (φ j), b2 (φ j), fun i => b3 (φ j) i, fun i i' => b4 (φ j) i i'⟩,
    hs (Sum.inl ()), hs (Sum.inr (Sum.inl ())), fun i => hs (Sum.inr (Sum.inr (Sum.inl i))),
    fun i i' => hs (Sum.inr (Sum.inr (Sum.inr (i, i'))))⟩

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
