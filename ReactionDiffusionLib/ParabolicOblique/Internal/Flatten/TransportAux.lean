/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.Transport

/-!
# Auxiliary facts for the transport of witnesses

Flattening layer of the bounded-domain assembly. Elementary facts used by
`Flatten.WitnessTransport`:
- bounds and zeros of continuous extensions pass from `Q` to `Q̄` along the chart
  (`norm_le_on_closure_of`, `ext_eq_zero_flat`);
- the cut transported chain derivatives split into sums of cut compositions times
  coefficients of `DΨ` (`cut_chainDX_eq`, `cut_chainDXX_eq`);
- measurability and bounds of cut compositions (`measurable_cut_comp`, `norm_cut_le`);
- the line derivatives of `D_iΨ^m` exist almost everywhere and equal `D_lD_iΨ^m`
  (`ae_hasDerivAt_dPhi`, Rademacher), and `D_iΨ^m` is Lipschitz along lines
  (`abs_dPhi_sub_le`).

## References

- See also L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*,
  revised ed., CRC Press, 2015.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Flatten

open MeasureTheory Filter Topology Set Function Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
open scoped ENNReal NNReal

variable {d : ℕ}

/-- A bound on `Q` passes to `Q̄` for a continuous extension. -/
theorem norm_le_on_closure_of {Q : Set (ℝ × (Fin d → ℝ))} {G g : ℝ × (Fin d → ℝ) → ℂ}
    {C : ℝ} (hG : ContinuousOn G (closure Q)) (hGg : EqOn G g Q) (hC : ∀ z ∈ Q, ‖g z‖ ≤ C)
    {z : ℝ × (Fin d → ℝ)} (hz : z ∈ closure Q) : ‖G z‖ ≤ C := by
  have hne : (𝓝[Q] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz
  have h := ((hG z hz).mono subset_closure).tendsto.norm
  exact le_of_tendsto h (eventually_nhdsWithin_of_forall fun y hy => by
    rw [hGg hy]; exact hC y hy)

section Flat

variable {k : Fin d} {Q : Set (ℝ × (Fin d → ℝ))} {Ψ : (Fin d → ℝ) → Fin d → ℝ}
  {y₀ : Fin d → ℝ} {r : ℝ}

theorem tendsto_spaceMap_path (hΨc : Continuous Ψ) (z : ℝ × (Fin d → ℝ)) :
    Tendsto (fun s : ℝ => spaceMap Ψ (z + s • dirX k)) (𝓝[>] 0) (𝓝 (spaceMap Ψ z)) := by
  have hsm : Continuous (spaceMap Ψ) := continuous_fst.prodMk (hΨc.comp continuous_snd)
  have hc : Continuous fun s : ℝ => spaceMap Ψ (z + s • dirX k) :=
    hsm.comp (continuous_const.add (continuous_id.smul continuous_const))
  have h0 : spaceMap Ψ (z + (0 : ℝ) • dirX k) = spaceMap Ψ z := by simp
  rw [← h0]
  exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds

theorem eventually_path_mem_ball {z : ℝ × (Fin d → ℝ)} (hzB : z.2 ∈ ball y₀ r) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), (z + s • dirX k).2 ∈ ball y₀ r := by
  have hc2 : Continuous fun s : ℝ => (z + s • dirX k).2 := by fun_prop
  refine nhdsWithin_le_nhds ((hc2.tendsto 0).eventually (isOpen_ball.mem_nhds ?_))
  simpa using hzB

theorem path_snd_pos {z : ℝ × (Fin d → ℝ)} (hzk : 0 ≤ z.2 k) {s : ℝ} (hs : 0 < s) :
    0 < (z + s • dirX k).2 k := by
  rw [add_smul_dirX_snd]; simp only [ite_true]; exact add_pos_of_nonneg_of_pos hzk hs

theorem eventually_spaceMap_path_mem
    (hflat : ∀ t, ∀ y ∈ ball y₀ r, (t, Ψ y) ∈ Q ↔ 0 < y k) {z : ℝ × (Fin d → ℝ)}
    (hzB : z.2 ∈ ball y₀ r) (hzk : 0 ≤ z.2 k) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), spaceMap Ψ (z + s • dirX k) ∈ Q := by
  filter_upwards [eventually_path_mem_ball hzB, self_mem_nhdsWithin] with s hs hs0
  exact (hflat (z + s • dirX k).1 _ hs).2 (path_snd_pos hzk hs0)

/-- Zeros pass from `Q` to the flat boundary: if `g` vanishes at the images of the points
`z + s e_k`, `s ↓ 0`, then the continuous extension `G` vanishes at the image of `z`. -/
theorem ext_eq_zero_flat (hΨc : Continuous Ψ)
    (hflat : ∀ t, ∀ y ∈ ball y₀ r, (t, Ψ y) ∈ Q ↔ 0 < y k) {G g : ℝ × (Fin d → ℝ) → ℂ}
    (hG : ContinuousOn G (closure Q)) (hGg : EqOn G g Q) {z : ℝ × (Fin d → ℝ)}
    (hzB : z.2 ∈ ball y₀ r) (hzk : 0 ≤ z.2 k)
    (h0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), g (spaceMap Ψ (z + s • dirX k)) = 0) :
    G (spaceMap Ψ z) = 0 := by
  have hmem := eventually_spaceMap_path_mem hflat hzB hzk
  have hcl : spaceMap Ψ z ∈ closure Q := spaceMap_mem_closure hΨc hflat hzB hzk
  have ht : Tendsto (fun s : ℝ => spaceMap Ψ (z + s • dirX k)) (𝓝[>] 0)
      (𝓝[closure Q] (spaceMap Ψ z)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_spaceMap_path hΨc z,
      hmem.mono fun s hs => subset_closure hs⟩
  have h1 := (hG _ hcl).tendsto.comp ht
  have h2 : Tendsto (fun s : ℝ => G (spaceMap Ψ (z + s • dirX k))) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [hmem, h0] with s hs hs0
      rw [hGg hs, hs0])
  exact tendsto_nhds_unique h1 h2

/-- Bound of a cut function. -/
theorem norm_cut_le {F : ℝ × (Fin d → ℝ) → ℂ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ z, z.2 ∈ ball y₀ r → 0 ≤ z.2 k → ‖F z‖ ≤ C) (z : ℝ × (Fin d → ℝ)) :
    ‖cut k y₀ r F z‖ ≤ C := by
  by_cases hzB : z.2 ∈ ball y₀ r
  · by_cases hzk : 0 ≤ z.2 k
    · rw [cut_of_mem hzB hzk]; exact hC z hzB hzk
    · rw [cut_of_neg (not_le.1 hzk), norm_zero]; exact hC0
  · rw [cut_of_not_mem hzB, norm_zero]; exact hC0

/-- Measurability of a cut composition with a function continuous on `Q̄`. -/
theorem measurable_cut_comp (hΨc : Continuous Ψ)
    (hflat : ∀ t, ∀ y ∈ ball y₀ r, (t, Ψ y) ∈ Q ↔ 0 < y k) {G : ℝ × (Fin d → ℝ) → ℂ}
    (hG : ContinuousOn G (closure Q)) :
    Measurable (cut k y₀ r fun z => G (spaceMap Ψ z)) := by
  classical
  have hsm : Continuous (spaceMap Ψ) := continuous_fst.prodMk (hΨc.comp continuous_snd)
  have hc : ContinuousOn (fun z => G (spaceMap Ψ z))
      {z : ℝ × (Fin d → ℝ) | z.2 ∈ ball y₀ r ∧ 0 ≤ z.2 k} :=
    hG.comp hsm.continuousOn fun z hz => spaceMap_mem_closure hΨc hflat hz.1 hz.2
  have h := hc.measurable_piecewise (continuousOn_const (c := (0 : ℂ)))
    (measurableSet_cutSet k y₀ r)
  convert h using 1
  funext z
  simp only [cut, Set.indicator_apply, Set.piecewise]

end Flat

/-- The cut chain derivative splits into cut compositions. -/
theorem cut_chainDX_eq (k : Fin d) (y₀ : Fin d → ℝ) (r : ℝ)
    (GX : Fin d → ℝ × (Fin d → ℝ) → ℂ) (Ψ : (Fin d → ℝ) → Fin d → ℝ)
    (DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (i : Fin d) (z : ℝ × (Fin d → ℝ)) :
    cut k y₀ r (chainDX GX Ψ DΨ i) z =
      ∑ l, cut k y₀ r (fun z => GX l (spaceMap Ψ z)) z * dPhi DΨ i l z.2 := by
  by_cases h : z.2 ∈ ball y₀ r ∧ 0 ≤ z.2 k
  · simp only [cut_of_mem h.1 h.2, chainDX]
  · have h0 : ∀ F : ℝ × (Fin d → ℝ) → ℂ, cut k y₀ r F z = 0 := fun F =>
      indicator_of_notMem (s := {z : ℝ × (Fin d → ℝ) | z.2 ∈ ball y₀ r ∧ 0 ≤ z.2 k}) h F
    simp only [h0, zero_mul, Finset.sum_const_zero]

theorem cut_chainDXX_eq (k : Fin d) (y₀ : Fin d → ℝ) (r : ℝ)
    (GX : Fin d → ℝ × (Fin d → ℝ) → ℂ) (GXX : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (Ψ : (Fin d → ℝ) → Fin d → ℝ) (DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (i j : Fin d) (z : ℝ × (Fin d → ℝ)) :
    cut k y₀ r (chainDXX GX GXX Ψ DΨ i j) z =
      (∑ m, ∑ n, cut k y₀ r (fun z => GXX m n (spaceMap Ψ z)) z *
        (dPhi DΨ i m z.2 * dPhi DΨ j n z.2 : ℝ)) +
      ∑ m, cut k y₀ r (fun z => GX m (spaceMap Ψ z)) z * d2Phi DΨ i j m z.2 := by
  by_cases h : z.2 ∈ ball y₀ r ∧ 0 ≤ z.2 k
  · simp only [cut_of_mem h.1 h.2, chainDXX]
  · have h0 : ∀ F : ℝ × (Fin d → ℝ) → ℂ, cut k y₀ r F z = 0 := fun F =>
      indicator_of_notMem (s := {z : ℝ × (Fin d → ℝ) | z.2 ∈ ball y₀ r ∧ 0 ≤ z.2 k}) h F
    simp only [h0, zero_mul, Finset.sum_const_zero, add_zero]

/-- `D_iΨ^m` is `K`-Lipschitz. -/
theorem abs_dPhi_sub_le {DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K : ℝ≥0}
    (hDΨ : LipschitzWith K DΨ) (i m : Fin d) (y y' : Fin d → ℝ) :
    |dPhi DΨ i m y - dPhi DΨ i m y'| ≤ K * ‖y - y'‖ := by
  rw [dPhi, dPhi, ← Real.norm_eq_abs]
  have e : DΨ y (Pi.single i 1) m - DΨ y' (Pi.single i 1) m =
      (DΨ y - DΨ y') (Pi.single i 1) m := by simp
  rw [e]
  refine (norm_le_pi_norm _ m).trans (((DΨ y - DΨ y').le_opNorm _).trans ?_)
  refine (mul_le_of_le_one_right (norm_nonneg _) (norm_single_le i)).trans ?_
  rw [← dist_eq_norm, ← dist_eq_norm]
  exact hDΨ.dist_le_mul y y'

/-- **Line derivatives of `D_iΨ^m` (Rademacher).** For a.e. `z`, the derivative of
`h ↦ D_iΨ^m(x + h e_l)` at `0` is `D_lD_iΨ^m(x)`. -/
theorem ae_hasDerivAt_dPhi {DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K : ℝ≥0}
    (hDΨ : LipschitzWith K DΨ) (i l m : Fin d) :
    ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
      HasDerivAt (fun h : ℝ => ((dPhi DΨ i m (z + h • dirX l).2 : ℝ) : ℂ))
        ((d2Phi DΨ i l m z.2 : ℝ) : ℂ) 0 := by
  have hrad : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), DifferentiableAt ℝ DΨ x :=
    hDΨ.ae_differentiableAt
  have hrad' : ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))), DifferentiableAt ℝ DΨ z.2 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae hrad
  filter_upwards [hrad'] with z hz
  have hline : HasDerivAt (fun h : ℝ => z.2 + h • (Pi.single l (1 : ℝ) : Fin d → ℝ))
      (Pi.single l 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single l (1 : ℝ) : Fin d → ℝ)).const_add
      z.2
  have hz' : HasFDerivAt DΨ (fderiv ℝ DΨ z.2) (z.2 + (0 : ℝ) • (Pi.single l (1 : ℝ) : Fin d → ℝ))
      := by simpa using hz.hasFDerivAt
  have h1 := hz'.comp_hasDerivAt (0 : ℝ) hline
  set E : ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp ((ContinuousLinearMap.proj m).comp
      (ContinuousLinearMap.apply ℝ (Fin d → ℝ) (Pi.single i (1 : ℝ))))
  have h2 := E.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have e : ∀ h : ℝ, (z + h • dirX l).2 = z.2 + h • (Pi.single l (1 : ℝ) : Fin d → ℝ) :=
    fun h => by simp [dirX]
  have e1 : (fun h : ℝ => ((dPhi DΨ i m (z + h • dirX l).2 : ℝ) : ℂ)) =
      ⇑E ∘ (DΨ ∘ fun h : ℝ => z.2 + h • (Pi.single l (1 : ℝ) : Fin d → ℝ)) := by
    funext h
    simp [E, dPhi, e]
  rw [e1]
  convert h2 using 1
  simp [E, d2Phi]

end ReactionDiffusionLib.ParabolicOblique.Flatten

end
