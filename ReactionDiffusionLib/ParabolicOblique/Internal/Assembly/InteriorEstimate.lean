/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsW12pSobolev
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.Theorem4_3_8
public import ReactionDiffusionLib.Krylov.Internal.Ch02.Cutoff
public import ReactionDiffusionLib.Krylov.Internal.Ch02.SliceFourier
public import ReactionDiffusionLib.Krylov.Internal.Ch04d.Prod
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.FunctionSpaces
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceTrace.Interp

/-!
# The interior estimate

Zero extension of cut-off `W^{1,2}_p` functions and the interior estimate with frozen
coefficients.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* Zero extension of `W^{1,2}_p` functions cut off away from the lateral boundary
* The interior estimate for a cut-off solution with frozen coefficients
* The interior estimate with the full four-term norm

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
-/

/-!
## Zero extension of `W^{1,2}_p` functions cut off away from the lateral boundary

Let `H ⊆ ℝ^{d+1}` be open (in the application `H = ℝ^{d+1}_T`), `U ⊆ ℝ^d` open and
`Q = H ∩ (ℝ × U)`. If `φ` is a `C²` cut-off with bounded derivatives and compact support in
space-time whose spatial support lies in a compact `K ⊆ U`, then for `u ∈ W^{1,2}_p(Q)` the
function `u φ`, extended by zero outside `ℝ × U`, lies in `W^{1,2}_p(H)`, with the Leibniz
derivatives extended by zero (`isW12pSobolev_zext_mul`). The extension by zero is
`zext U f = 1_{ℝ × U} f` (`zext`).
* `IsBddContExtendsToClosure.zext`, `IsC12BarWitness.zext`: the corresponding facts for the
  class `C^{1,2}(Ω̄)` (a function vanishing for `x ∉ K`);
* `eLpNorm_zext`: `‖zext U f‖_{L_p(H)} = ‖f‖_{L_p(Q)}`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Definition 2.2.1 and §2.4 (multiplication by smooth functions).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Function ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.Krylov.Ch04d
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The cylinder `ℝ × U`. -/
def spCyl (U : Set (Fin d → ℝ)) : Set (ℝ × (Fin d → ℝ)) := {z | z.2 ∈ U}

/-- Extension by zero outside `ℝ × U`. -/
noncomputable def zext (U : Set (Fin d → ℝ)) (f : ℝ × (Fin d → ℝ) → ℂ) :
    ℝ × (Fin d → ℝ) → ℂ :=
  (spCyl U).indicator f

theorem zext_of_mem {U : Set (Fin d → ℝ)} {f : ℝ × (Fin d → ℝ) → ℂ} {z : ℝ × (Fin d → ℝ)}
    (hz : z.2 ∈ U) : zext U f z = f z :=
  indicator_of_mem (s := spCyl U) hz f

theorem zext_of_notMem {U : Set (Fin d → ℝ)} {f : ℝ × (Fin d → ℝ) → ℂ}
    {z : ℝ × (Fin d → ℝ)} (hz : z.2 ∉ U) : zext U f z = 0 :=
  indicator_of_notMem (s := spCyl U) hz f

theorem isOpen_spCyl {U : Set (Fin d → ℝ)} (hU : IsOpen U) : IsOpen (spCyl U) :=
  hU.preimage continuous_snd

theorem isOpen_compl_spCyl {K : Set (Fin d → ℝ)} (hK : IsCompact K) :
    IsOpen {z : ℝ × (Fin d → ℝ) | z.2 ∉ K} :=
  hK.isClosed.isOpen_compl.preimage continuous_snd

variable {H : Set (ℝ × (Fin d → ℝ))} {U K : Set (Fin d → ℝ)}

/-- On `ℝ × U`, the closure of `H` lies in the closure of `Q = H ∩ (ℝ × U)`. -/
theorem mem_closure_inter {z : ℝ × (Fin d → ℝ)} (hU : IsOpen U) (hz : z ∈ closure H)
    (hzU : z.2 ∈ U) : z ∈ closure (H ∩ spCyl U) := by
  have := (isOpen_spCyl hU).inter_closure (t := H) ⟨hzU, hz⟩
  rwa [inter_comm] at this

/-- A function in `C(Q̄)` vanishing for `x ∉ K` vanishes on `Q̄` for `x ∉ K`. -/
theorem eq_zero_of_mem_closure {g G : ℝ × (Fin d → ℝ) → ℂ} {Q : Set (ℝ × (Fin d → ℝ))}
    (hK : IsCompact K) (hG : ContinuousOn G (closure Q)) (hGg : EqOn G g Q)
    (hg0 : ∀ z, z.2 ∉ K → g z = 0) {z : ℝ × (Fin d → ℝ)} (hz : z ∈ closure Q)
    (hzK : z.2 ∉ K) : G z = 0 := by
  have hzQ : z ∈ closure (Q ∩ {w | w.2 ∉ K}) := by
    have := (isOpen_compl_spCyl hK).inter_closure (t := Q) ⟨hzK, hz⟩
    rwa [inter_comm] at this
  have hsub : Q ∩ {w | w.2 ∉ K} ⊆ closure Q := fun w hw => subset_closure hw.1
  have hc : ContinuousWithinAt G (Q ∩ {w | w.2 ∉ K}) z := (hG z hz).mono hsub
  have hne : (𝓝[Q ∩ {w | w.2 ∉ K}] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hzQ
  have h1 : Tendsto G (𝓝[Q ∩ {w | w.2 ∉ K}] z) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun w hw => by
      rw [hGg hw.1, hg0 w hw.2])
  exact tendsto_nhds_unique hc h1

/-- Zero extension preserves `IsBddContExtendsToClosure`. -/
theorem IsBddContExtendsToClosure.zext (hH : IsOpen H) (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {g : ℝ × (Fin d → ℝ) → ℂ}
    (hg : IsBddContExtendsToClosure (H ∩ spCyl U) g) (hg0 : ∀ z, z.2 ∉ K → g z = 0) :
    IsBddContExtendsToClosure H (Assembly.zext U g) := by
  obtain ⟨⟨C, hC⟩, hcont, G, hG, hGg⟩ := hg
  have hQo : IsOpen (H ∩ spCyl U) := hH.inter (isOpen_spCyl hU)
  -- the extension vanishes near points with `x ∉ K`
  have hloc0 : ∀ z, z.2 ∉ K → Assembly.zext U g =ᶠ[𝓝 z] fun _ => 0 := fun z hz => by
    filter_upwards [(isOpen_compl_spCyl hK).mem_nhds hz] with w (hw : w.2 ∉ K)
    by_cases hwU : w.2 ∈ U
    · rw [zext_of_mem hwU, hg0 w hw]
    · rw [zext_of_notMem hwU]
  refine ⟨⟨max C 0, fun z hz => ?_⟩, fun z hz => ?_, (spCyl U).indicator G,
    fun z hz => ?_, fun z hz => ?_⟩
  · by_cases hzU : z.2 ∈ U
    · rw [zext_of_mem hzU]; exact (hC z ⟨hz, hzU⟩).trans (le_max_left _ _)
    · rw [zext_of_notMem hzU, norm_zero]; exact le_max_right _ _
  · by_cases hzU : z.2 ∈ U
    · have hev : Assembly.zext U g =ᶠ[𝓝 z] g := by
        filter_upwards [(isOpen_spCyl hU).mem_nhds hzU] with w hw using zext_of_mem hw
      have hca : ContinuousAt g z := (hcont z ⟨hz, hzU⟩).continuousAt (hQo.mem_nhds ⟨hz, hzU⟩)
      exact (hca.congr hev.symm).continuousWithinAt
    · have hzK : z.2 ∉ K := fun h => hzU (hKU h)
      exact (continuousAt_const.congr (hloc0 z hzK).symm).continuousWithinAt
  · by_cases hzU : z.2 ∈ U
    · -- near `z`, the extension is `G`, continuous on `closure Q ⊇ closure H ∩ (ℝ × U)`
      have hzQ := mem_closure_inter hU hz hzU
      have hc : ContinuousWithinAt G (closure H ∩ spCyl U) z :=
        (hG z hzQ).mono fun w hw => mem_closure_inter hU hw.1 hw.2
      have hc' : ContinuousWithinAt ((spCyl U).indicator G) (closure H ∩ spCyl U) z :=
        hc.congr (fun w hw => indicator_of_mem (s := spCyl U) hw.2 G)
          (indicator_of_mem (s := spCyl U) hzU G)
      exact (continuousWithinAt_inter ((isOpen_spCyl hU).mem_nhds hzU)).1 hc'
    · have hzK : z.2 ∉ K := fun h => hzU (hKU h)
      have h0 : ∀ w ∈ closure H ∩ {w | w.2 ∉ K}, (spCyl U).indicator G w = 0 := by
        rintro w ⟨hw, hwK⟩
        by_cases hwU : w.2 ∈ U
        · rw [indicator_of_mem (s := spCyl U) hwU]
          exact eq_zero_of_mem_closure hK hG hGg hg0 (mem_closure_inter hU hw hwU) hwK
        · exact indicator_of_notMem (s := spCyl U) hwU G
      have hc : ContinuousWithinAt ((spCyl U).indicator G) (closure H ∩ {w | w.2 ∉ K}) z :=
        continuousWithinAt_const.congr (fun w hw => h0 w hw)
          (indicator_of_notMem (s := spCyl U) hzU G)
      exact (continuousWithinAt_inter ((isOpen_compl_spCyl hK).mem_nhds hzK)).1 hc
  · by_cases hzU : z.2 ∈ U
    · rw [indicator_of_mem (s := spCyl U) hzU, zext_of_mem hzU]; exact hGg ⟨hz, hzU⟩
    · rw [indicator_of_notMem (s := spCyl U) hzU, zext_of_notMem hzU]

theorem zext_eq_zero_of_notMem {g : ℝ × (Fin d → ℝ) → ℂ} (hg0 : ∀ z, z.2 ∉ K → g z = 0)
    {w : ℝ × (Fin d → ℝ)} (hw : w.2 ∉ K) : Assembly.zext U g w = 0 := by
  by_cases hwU : w.2 ∈ U
  · rw [zext_of_mem hwU, hg0 w hw]
  · rw [zext_of_notMem hwU]

/-- Along a spatial line through a point with `x ∉ U`, the zero extension of a function
vanishing for `x ∉ K` is locally zero. -/
theorem zext_spaceLine_eventually_zero (hK : IsCompact K) (hKU : K ⊆ U)
    {g : ℝ × (Fin d → ℝ) → ℂ} (hg0 : ∀ z, z.2 ∉ K → g z = 0) {z : ℝ × (Fin d → ℝ)}
    (hzU : z.2 ∉ U) (i : Fin d) :
    (fun s : ℝ => Assembly.zext U g (z.1, update z.2 i s)) =ᶠ[𝓝 (z.2 i)] fun _ => 0 := by
  have hzK : z.2 ∉ K := fun h => hzU (hKU h)
  have hc : Continuous fun s : ℝ => update z.2 i s := continuous_const.update i continuous_id
  have hmem : (fun s : ℝ => update z.2 i s) ⁻¹' Kᶜ ∈ 𝓝 (z.2 i) :=
    hc.continuousAt.preimage_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds (by simpa using hzK))
  filter_upwards [hmem] with s hs
  exact zext_eq_zero_of_notMem hg0 hs

/-- Along a spatial line through a point with `x ∈ U`, the zero extension agrees with the
function near the point. -/
theorem zext_spaceLine_eventually_eq (hU : IsOpen U) {g : ℝ × (Fin d → ℝ) → ℂ}
    {z : ℝ × (Fin d → ℝ)} (hzU : z.2 ∈ U) (i : Fin d) :
    (fun s : ℝ => Assembly.zext U g (z.1, update z.2 i s)) =ᶠ[𝓝 (z.2 i)]
      fun s => g (z.1, update z.2 i s) := by
  have hc : Continuous fun s : ℝ => update z.2 i s := continuous_const.update i continuous_id
  have hmem : (fun s : ℝ => update z.2 i s) ⁻¹' U ∈ 𝓝 (z.2 i) :=
    hc.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simpa using hzU))
  filter_upwards [hmem] with s hs
  exact zext_of_mem hs

/-- **Zero extension in `C^{1,2}(Ω̄)`.** -/
theorem IsC12BarWitness.zext (hH : IsOpen H) (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {w wt : ℝ × (Fin d → ℝ) → ℂ} {wx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {wxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hw : IsC12BarWitness (H ∩ spCyl U) w wt wx wxx)
    (h0 : ∀ z, z.2 ∉ K → w z = 0 ∧ wt z = 0 ∧ (∀ i, wx i z = 0) ∧ ∀ i j, wxx i j z = 0) :
    IsC12BarWitness H (Assembly.zext U w) (Assembly.zext U wt)
      (fun i => Assembly.zext U (wx i)) (fun i j => Assembly.zext U (wxx i j)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hw
  refine ⟨fun z hz => ?_, fun i z hz => ?_, fun i j z hz => ?_,
    IsBddContExtendsToClosure.zext hH hU hK hKU h4 fun z hz => (h0 z hz).1,
    IsBddContExtendsToClosure.zext hH hU hK hKU h5 fun z hz => (h0 z hz).2.1,
    fun i => IsBddContExtendsToClosure.zext hH hU hK hKU (h6 i) fun z hz => (h0 z hz).2.2.1 i,
    fun i j => IsBddContExtendsToClosure.zext hH hU hK hKU (h7 i j)
      fun z hz => (h0 z hz).2.2.2 i j⟩
  · by_cases hzU : z.2 ∈ U
    · have hf : (fun s : ℝ => Assembly.zext U w (s, z.2)) = fun s => w (s, z.2) :=
        funext fun s => zext_of_mem (f := w) (z := (s, z.2)) hzU
      rw [hf, zext_of_mem hzU]
      exact h1 z ⟨hz, hzU⟩
    · have hf : (fun s : ℝ => Assembly.zext U w (s, z.2)) = fun _ => 0 :=
        funext fun s => zext_of_notMem (f := w) (z := (s, z.2)) hzU
      rw [hf, zext_of_notMem hzU]
      exact hasDerivAt_const _ _
  · change HasDerivAt _ (Assembly.zext U (wx i) z) _
    by_cases hzU : z.2 ∈ U
    · rw [zext_of_mem hzU]
      exact (h2 i z ⟨hz, hzU⟩).congr_of_eventuallyEq (zext_spaceLine_eventually_eq hU hzU i)
    · rw [zext_of_notMem hzU]
      exact (hasDerivAt_const _ _).congr_of_eventuallyEq
        (zext_spaceLine_eventually_zero hK hKU (fun z hz => (h0 z hz).1) hzU i)
  · change HasDerivAt _ (Assembly.zext U (wxx i j) z) _
    by_cases hzU : z.2 ∈ U
    · rw [zext_of_mem hzU]
      exact (h3 i j z ⟨hz, hzU⟩).congr_of_eventuallyEq (zext_spaceLine_eventually_eq hU hzU j)
    · rw [zext_of_notMem hzU]
      exact (hasDerivAt_const _ _).congr_of_eventuallyEq
        (zext_spaceLine_eventually_zero hK hKU (fun z hz => (h0 z hz).2.2.1 i) hzU j)

theorem measurableSet_spCyl {U : Set (Fin d → ℝ)} (hU : MeasurableSet U) :
    MeasurableSet (spCyl U) :=
  measurable_snd hU

/-- `‖zext U f‖_{L_p(H)} = ‖f‖_{L_p(H ∩ (ℝ × U))}`. -/
theorem eLpNorm_zext (hU : MeasurableSet U) (f : ℝ × (Fin d → ℝ) → ℂ) (p : ℝ≥0∞) :
    eLpNorm (Assembly.zext U f) p (volume.restrict H) =
      eLpNorm f p (volume.restrict (H ∩ spCyl U)) := by
  rw [Assembly.zext,
    eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_spCyl hU).nullMeasurableSet,
    Measure.restrict_restrict (measurableSet_spCyl hU), inter_comm]

theorem memLp_zext_iff (hU : MeasurableSet U) (f : ℝ × (Fin d → ℝ) → ℂ) (p : ℝ≥0∞) :
    MemLp (Assembly.zext U f) p (volume.restrict H) ↔
      MemLp f p (volume.restrict (H ∩ spCyl U)) := by
  rw [Assembly.zext, memLp_indicator_iff_restrict (measurableSet_spCyl hU).nullMeasurableSet,
    Measure.restrict_restrict (measurableSet_spCyl hU), inter_comm]

theorem zext_sub (f g : ℝ × (Fin d → ℝ) → ℂ) :
    Assembly.zext U f - Assembly.zext U g = Assembly.zext U (f - g) :=
  (indicator_sub _ _ _).symm

/-- A cut-off vanishing for `x ∉ K` has vanishing derivatives there. -/
theorem derivs_eq_zero_of_notMem (hK : IsCompact K) {φ : ℝ × (Fin d → ℝ) → ℝ}
    (hφK : ∀ z, z.2 ∉ K → φ z = 0) {z : ℝ × (Fin d → ℝ)} (hz : z.2 ∉ K) :
    dT φ z = 0 ∧ (∀ i, dX φ i z = 0) ∧ ∀ i j, dXX φ i j z = 0 := by
  have hO := isOpen_compl_spCyl (d := d) hK
  have hfd : ∀ w, w.2 ∉ K → fderiv ℝ φ w = 0 := fun w hw => by
    have hev : φ =ᶠ[𝓝 w] fun _ => 0 := by
      filter_upwards [hO.mem_nhds hw] with v hv using hφK v hv
    rw [hev.fderiv_eq]; simp
  refine ⟨by simp [dT, hfd z hz], fun i => by simp [dX, hfd z hz], fun i j => ?_⟩
  have hev : dX φ i =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [hO.mem_nhds hz] with v hv
    simp [dX, hfd v hv]
  simp [dXX, hev.fderiv_eq]

/-- **Zero extension of a cut-off `W^{1,2}_p` function.** For `u ∈ W^{1,2}_p(H ∩ (ℝ × U))` and
a `C²` cut-off `φ` with compact support whose spatial support lies in a compact `K ⊆ U`,
`u φ` extended by zero lies in `W^{1,2}_p(H)`, with the Leibniz derivatives extended by zero. -/
theorem isW12pSobolev_zext_mul {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ∞) (hH : IsOpen H)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {u ut : ℝ × (Fin d → ℝ) → ℂ}
    {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (H ∩ spCyl U) u ut ux uxx) {φ : ℝ × (Fin d → ℝ) → ℝ}
    (hφ : IsC2Bdd φ) {R : ℝ} (l0 : IsLoc R φ) (l1 : IsLoc R (dT φ))
    (l2 : ∀ i, IsLoc R (dX φ i)) (l3 : ∀ i j, IsLoc R (dXX φ i j))
    (hφK : ∀ z, z.2 ∉ K → φ z = 0) :
    IsW12pSobolev p H (Assembly.zext U fun z => u z * φ z)
      (Assembly.zext U fun z => ut z * φ z + u z * dT φ z)
      (fun i => Assembly.zext U fun z => ux i z * φ z + u z * dX φ i z)
      (fun i j => Assembly.zext U fun z => uxx i j z * φ z + ux i z * dX φ j z +
        (ux j z * dX φ i z + u z * dXX φ i j z)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hUm : MeasurableSet U := hU.measurableSet
  obtain ⟨m1, m2, m3, m4, -⟩ := Krylov.Ch04d.isW12pSobolev_mul_loc hp1 le_rfl hpt hu hφ l0 l1 l2 l3
  obtain ⟨hu1, hu2, hu3, hu4, v, vt, vx, vxx, hv, hvL, c1, c2, c3, c4⟩ := hu
  have M : ∀ {g : ℝ × (Fin d → ℝ) → ℂ}, MemLp g p (volume.restrict (H ∩ spCyl U)) →
      ∀ {ψ : ℝ × (Fin d → ℝ) → ℝ}, IsLoc R ψ →
        MemLp (fun z => g z * ψ z) p (volume.restrict (H ∩ spCyl U)) :=
    fun hg _ hψ => hψ.memLp_mul hp0 le_rfl hpt hg
  have T : ∀ {f : ℕ → ℝ × (Fin d → ℝ) → ℂ} {g : ℝ × (Fin d → ℝ) → ℂ},
      (∀ n, MemLp (f n) p (volume.restrict (H ∩ spCyl U))) →
      MemLp g p (volume.restrict (H ∩ spCyl U)) →
      Tendsto (fun n => eLpNorm (f n - g) p (volume.restrict (H ∩ spCyl U))) atTop (𝓝 0) →
      ∀ {ψ : ℝ × (Fin d → ℝ) → ℝ}, IsLoc R ψ →
        Tendsto (fun n => eLpNorm ((fun z => f n z * ψ z) - fun z => g z * ψ z) p
          (volume.restrict (H ∩ spCyl U))) atTop (𝓝 0) :=
    fun hf hg h _ hψ => hψ.tendsto_mul hp0 le_rfl hpt (fun n => (hf n).aestronglyMeasurable)
      hg.aestronglyMeasurable h
  have hZ : ∀ {f : ℕ → ℝ × (Fin d → ℝ) → ℂ} {g : ℝ × (Fin d → ℝ) → ℂ},
      Tendsto (fun n => eLpNorm (f n - g) p (volume.restrict (H ∩ spCyl U))) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (Assembly.zext U (f n) - Assembly.zext U g) p
        (volume.restrict H)) atTop (𝓝 0) := fun h => by
    simpa only [zext_sub, eLpNorm_zext hUm] using h
  have Z : ∀ {g : ℝ × (Fin d → ℝ) → ℂ}, MemLp g p (volume.restrict (H ∩ spCyl U)) →
      MemLp (Assembly.zext U g) p (volume.restrict H) := fun h => (memLp_zext_iff hUm _ _).2 h
  refine ⟨Z m1, Z m2, fun i => Z (m3 i), fun i j => Z (m4 i j),
    fun n => Assembly.zext U (fun z => v n z * φ z),
    fun n => Assembly.zext U (fun z => vt n z * φ z + v n z * dT φ z),
    fun n i => Assembly.zext U (fun z => vx n i z * φ z + v n z * dX φ i z),
    fun n i j => Assembly.zext U (fun z => vxx n i j z * φ z + vx n i z * dX φ j z +
      (vx n j z * dX φ i z + v n z * dXX φ i j z)),
    fun n => IsC12BarWitness.zext hH hU hK hKU ((hv n).mul_smooth hφ) (fun z hz => ?_),
    fun n => ?_, hZ (T (fun n => (hvL n).1) hu1 c1 l0), hZ ?_, fun i => hZ ?_,
    fun i j => hZ ?_⟩
  · obtain ⟨e1, e2, e3⟩ := derivs_eq_zero_of_notMem hK hφK hz
    simp [hφK z hz, e1, e2, e3]
  · obtain ⟨l1', l2', l3', l4'⟩ := hvL n
    exact ⟨Z (M l1' l0), Z ((M l2' l0).add (M l1' l1)), fun i => Z ((M (l3' i) l0).add
      (M l1' (l2 i))), fun i j => Z (((M (l4' i j) l0).add (M (l3' i) (l2 j))).add
        ((M (l3' j) (l2 i)).add (M l1' (l3 i j))))⟩
  · exact tendsto_eLpNorm_add_sub_add (T (fun n => (hvL n).2.1) hu2 c2 l0)
      (T (fun n => (hvL n).1) hu1 c1 l1)
  · exact tendsto_eLpNorm_add_sub_add (T (fun n => (hvL n).2.2.1 i) (hu3 i) (c3 i) l0)
      (T (fun n => (hvL n).1) hu1 c1 (l2 i))
  · exact tendsto_eLpNorm_add_sub_add (tendsto_eLpNorm_add_sub_add
      (T (fun n => (hvL n).2.2.2 i j) (hu4 i j) (c4 i j) l0)
      (T (fun n => (hvL n).2.2.1 i) (hu3 i) (c3 i) (l2 j)))
      (tendsto_eLpNorm_add_sub_add (T (fun n => (hvL n).2.2.1 j) (hu3 j) (c3 j) (l2 i))
        (T (fun n => (hvL n).1) hu1 c1 (l3 i j)))

end ReactionDiffusionLib.ParabolicOblique.Assembly
end

/-!
## The interior estimate for a cut-off solution with frozen coefficients

Let `Q = ℝ^{d+1}_T ∩ (ℝ × U)` with `U ⊆ ℝ^d` open, and let `φ` be a `C²` cut-off with compact
support in space-time whose spatial support lies in a compact `K ⊆ U`. For `u ∈ W^{1,2}_p(Q)`
put `w = u φ`, with the Leibniz derivatives `w_t`, `D_{ij} w`. Extending `w` by zero
(`isW12pSobolev_zext_mul`) and applying Krylov's Theorem 4.3.8 (i) on `ℝ^{d+1}_T` with a
constant matrix `A` gives (`interior_estimate`), with `N = N(d, κ, p)`:
`‖w_t‖_{L_p(Q)} + ‖D²w‖_{L_p(Q)} + λ‖w‖_{L_p(Q)} ≤ N ‖A^{ij} D_{ij} w + w_t − λ w‖_{L_p(Q)}`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Theorem 4.3.8.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Function ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.Krylov.Ch04d
open scoped ENNReal NNReal

variable {d : ℕ}

theorem hessNorm_zext (U : Set (Fin d → ℝ)) (w : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) :
    hessNorm (fun i j => Assembly.zext U (w i j)) = (spCyl U).indicator (hessNorm w) := by
  funext z
  by_cases hz : z.2 ∈ U
  · rw [indicator_of_mem (s := spCyl U) hz]
    simp only [hessNorm, zext_of_mem hz]
  · rw [indicator_of_notMem (s := spCyl U) hz]
    simp [hessNorm, zext_of_notMem hz]

theorem modelOp_zext (U : Set (Fin d → ℝ)) (a : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (w wt : ℝ × (Fin d → ℝ) → ℂ) (wxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) (lam : ℝ) :
    (fun z => modelOp a (fun i j => Assembly.zext U (wxx i j)) z + Assembly.zext U wt z -
        (lam : ℂ) * Assembly.zext U w z) =
      Assembly.zext U (fun z => modelOp a wxx z + wt z - (lam : ℂ) * w z) := by
  funext z
  by_cases hz : z.2 ∈ U
  · simp only [modelOp, zext_of_mem hz]
  · simp [modelOp, zext_of_notMem hz]

/-- **Interior estimate with frozen coefficients.** -/
theorem interior_estimate (d : ℕ) {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) :
    ∃ N : ℝ≥0, ∀ A : Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ (fun _ => A) →
      ∀ lam : ℝ, 0 < lam → ∀ (T : WithBot ℝ) (U K : Set (Fin d → ℝ)), IsOpen U →
        IsCompact K → K ⊆ U → ∀ (u ut : ℝ × (Fin d → ℝ) → ℂ)
          (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
          IsW12pSobolev p (halfSpace d T ∩ spCyl U) u ut ux uxx →
          ∀ (φ : ℝ × (Fin d → ℝ) → ℝ) (R : ℝ), IsC2Bdd φ → IsLoc R φ → IsLoc R (dT φ) →
            (∀ i, IsLoc R (dX φ i)) → (∀ i j, IsLoc R (dXX φ i j)) →
            (∀ z, z.2 ∉ K → φ z = 0) →
            eLpNorm (fun z => ut z * φ z + u z * dT φ z) p
                (volume.restrict (halfSpace d T ∩ spCyl U)) +
              eLpNorm (hessNorm fun i j z => uxx i j z * φ z + ux i z * dX φ j z +
                (ux j z * dX φ i z + u z * dXX φ i j z)) p
                (volume.restrict (halfSpace d T ∩ spCyl U)) +
              ENNReal.ofReal lam * eLpNorm (fun z => u z * φ z) p
                (volume.restrict (halfSpace d T ∩ spCyl U)) ≤
            (N : ℝ≥0∞) * eLpNorm (fun z => modelOp (fun _ => A)
                (fun i j z => uxx i j z * φ z + ux i z * dX φ j z +
                  (ux j z * dX φ i z + u z * dXX φ i j z)) z +
                (ut z * φ z + u z * dT φ z) - (lam : ℂ) * (u z * φ z)) p
                (volume.restrict (halfSpace d T ∩ spCyl U)) := by
  obtain ⟨N, hN⟩ := (krylov_thm_4_3_8 d hκ hp hp').1
  refine ⟨N, fun A hA lam hlam T U K hU hK hKU u ut ux uxx hu φ R hφ l0 l1 l2 l3 hφK => ?_⟩
  have hUm : MeasurableSet U := hU.measurableSet
  have hext := isW12pSobolev_zext_mul hp.le hp'.ne (isOpen_halfSpace d T) hU hK hKU hu hφ l0
    l1 l2 l3 hφK
  have h := (hN (fun _ => A) hA lam hlam T).2 _ _ _ _ hext
  rw [modelOp_zext, hessNorm_zext, eLpNorm_zext hUm, eLpNorm_zext hUm, eLpNorm_zext hUm,
    eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_spCyl hUm).nullMeasurableSet,
    Measure.restrict_restrict (measurableSet_spCyl hUm), inter_comm (spCyl U)] at h
  exact h

end ReactionDiffusionLib.ParabolicOblique.Assembly
end

/-!
## The interior estimate with the full four-term norm

For a domain `Ω ⊆ ℝ^{d+1}` that is invariant under the spatial translations `z ↦ z + r e_i`,
`r ≥ 0`, the scaled interpolation inequality gives `√λ ‖Du‖ ≤ 2d (‖D²u‖ + λ‖u‖)` on `Ω`
(`sqrt_mul_eLpNorm_gradNorm_le_of_invariant`); `ℝ^{d+1}_T` is such a domain
(`halfSpace_add_mem`). Applied to the zero extension of `w = u φ` this adds the term
`√λ ‖Dw‖` to the interior estimate (`interior_estimate_wNormH`):
`‖w_t‖ + ‖D²w‖ + √λ‖Dw‖ + λ‖w‖ ≤ N ‖w_t + A^{ij} D_{ij} w − λ w‖` in `L_p(Q)`,
`Q = ℝ^{d+1}_T ∩ (ℝ × U)`, with the operator written in the order of the target equation
(time derivative first).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Theorem 4.3.8; interpolation inequalities, Chapter 1.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Function ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.Krylov.Ch04d
open scoped ENNReal NNReal

variable {d : ℕ}

/-- `√λ ‖Du‖ ≤ 2d (‖D²u‖ + λ‖u‖)` on a domain invariant under forward spatial translations
(`λ > 0`, `1 < p < ∞`). -/
theorem sqrt_mul_eLpNorm_gradNorm_le_of_invariant {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ∞)
    {Ω : Set (ℝ × (Fin d → ℝ))} (hΩm : MeasurableSet Ω)
    (hΩ : ∀ i : Fin d, ∀ z ∈ Ω, ∀ r : ℝ, 0 ≤ r →
      z + r • ((0 : ℝ), (Pi.single i 1 : Fin d → ℝ)) ∈ Ω)
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p Ω u ut ux uxx) {lam : ℝ} (hlam : 0 < lam) :
    ENNReal.ofReal (Real.sqrt lam) * eLpNorm (gradNorm ux) p (volume.restrict Ω) ≤
      2 * (d : ℝ≥0∞) * (eLpNorm (hessNorm uxx) p (volume.restrict Ω) +
        ENNReal.ofReal lam * eLpNorm u p (volume.restrict Ω)) := by
  set μ := volume.restrict Ω
  have hm : ∀ i, AEStronglyMeasurable (ux i) μ := fun i => (hu.2.2.1 i).aestronglyMeasurable
  have hmm : ∀ i j, AEStronglyMeasurable (uxx i j) μ := fun i j =>
    (hu.2.2.2.1 i j).aestronglyMeasurable
  calc ENNReal.ofReal (Real.sqrt lam) * eLpNorm (gradNorm ux) p μ
      ≤ ENNReal.ofReal (Real.sqrt lam) * ∑ i, eLpNorm (ux i) p μ := by
        gcongr; exact eLpNorm_gradNorm_le hp.le hm
    _ = ∑ i, ENNReal.ofReal (Real.sqrt lam) * eLpNorm (ux i) p μ := Finset.mul_sum _ _ _
    _ ≤ ∑ _i : Fin d, (2 * ENNReal.ofReal lam * eLpNorm u p μ + eLpNorm (hessNorm uxx) p μ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine (HalfSpaceTrace.sqrt_mul_eLpNorm_ux_le hp hpt hΩm i (hΩ i) hu hlam).trans ?_
        gcongr
        exact eLpNorm_entry_le_hessNorm hmm i i
    _ = (d : ℝ≥0∞) * (2 * ENNReal.ofReal lam * eLpNorm u p μ + eLpNorm (hessNorm uxx) p μ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (d : ℝ≥0∞) * (2 * ENNReal.ofReal lam * eLpNorm u p μ +
          2 * eLpNorm (hessNorm uxx) p μ) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (le_mul_of_one_le_left zero_le one_le_two)) zero_le
    _ = _ := by ring

/-- `ℝ^{d+1}_T` is invariant under spatial translations. -/
theorem halfSpace_add_mem (T : WithBot ℝ) (i : Fin d) {z : ℝ × (Fin d → ℝ)}
    (hz : z ∈ halfSpace d T) (r : ℝ) :
    z + r • ((0 : ℝ), (Pi.single i 1 : Fin d → ℝ)) ∈ halfSpace d T := by
  have h : T < (z.1 : WithBot ℝ) := hz
  change T < ((z + r • ((0 : ℝ), (Pi.single i 1 : Fin d → ℝ))).1 : WithBot ℝ)
  simpa using h

theorem gradNorm_zext (U : Set (Fin d → ℝ)) (w : Fin d → ℝ × (Fin d → ℝ) → ℂ) :
    gradNorm (fun i => Assembly.zext U (w i)) = (spCyl U).indicator (gradNorm w) := by
  funext z
  by_cases hz : z.2 ∈ U
  · rw [indicator_of_mem (s := spCyl U) hz]
    simp only [gradNorm, zext_of_mem hz]
  · rw [indicator_of_notMem (s := spCyl U) hz]
    simp [gradNorm, zext_of_notMem hz]

/-- **Interior estimate with frozen coefficients and the full four-term norm.** For
`w = u φ` (Leibniz derivatives), with the operator in the order of the target equation:
`‖w_t‖ + ‖D²w‖ + √λ‖Dw‖ + λ‖w‖ ≤ N ‖w_t + A^{ij} D_{ij} w − λ w‖` in `L_p(Q)`. -/
theorem interior_estimate_wNormH (d : ℕ) {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) :
    ∃ N : ℝ≥0, ∀ A : Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ (fun _ => A) →
      ∀ lam : ℝ, 0 < lam → ∀ (T : WithBot ℝ) (U K : Set (Fin d → ℝ)), IsOpen U →
        IsCompact K → K ⊆ U → ∀ (u ut : ℝ × (Fin d → ℝ) → ℂ)
          (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
          IsW12pSobolev p (halfSpace d T ∩ spCyl U) u ut ux uxx →
          ∀ (φ : ℝ × (Fin d → ℝ) → ℝ) (R : ℝ), IsC2Bdd φ → IsLoc R φ → IsLoc R (dT φ) →
            (∀ i, IsLoc R (dX φ i)) → (∀ i j, IsLoc R (dXX φ i j)) →
            (∀ z, z.2 ∉ K → φ z = 0) →
            wNormH p (halfSpace d T ∩ spCyl U) lam (fun z => u z * φ z)
                (fun z => ut z * φ z + u z * dT φ z)
                (fun i z => ux i z * φ z + u z * dX φ i z)
                (fun i j z => uxx i j z * φ z + ux i z * dX φ j z +
                  (ux j z * dX φ i z + u z * dXX φ i j z)) ≤
            (N : ℝ≥0∞) * eLpNorm (fun z => (ut z * φ z + u z * dT φ z) +
                ∑ i, ∑ j, (A i j : ℂ) * (uxx i j z * φ z + ux i z * dX φ j z +
                  (ux j z * dX φ i z + u z * dXX φ i j z)) - (lam : ℂ) * (u z * φ z)) p
                (volume.restrict (halfSpace d T ∩ spCyl U)) := by
  obtain ⟨N, hN⟩ := interior_estimate d hκ hp hp'
  refine ⟨(1 + 2 * (d : ℝ≥0)) * N, fun A hA lam hlam T U K hU hK hKU u ut ux uxx hu φ R hφ
    l0 l1 l2 l3 hφK => ?_⟩
  have hX := hN A hA lam hlam T U K hU hK hKU u ut ux uxx hu φ R hφ l0 l1 l2 l3 hφK
  have hUm : MeasurableSet U := hU.measurableSet
  have hext := isW12pSobolev_zext_mul hp.le hp'.ne (isOpen_halfSpace d T) hU hK hKU hu hφ l0
    l1 l2 l3 hφK
  have hG := sqrt_mul_eLpNorm_gradNorm_le_of_invariant hp hp'.ne
    (isOpen_halfSpace d T).measurableSet (fun i z hz r _ => halfSpace_add_mem T i hz r) hext
    hlam
  rw [gradNorm_zext, hessNorm_zext, eLpNorm_zext hUm,
    eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_spCyl hUm).nullMeasurableSet,
    eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_spCyl hUm).nullMeasurableSet,
    Measure.restrict_restrict (measurableSet_spCyl hUm), inter_comm (spCyl U)] at hG
  set μ := volume.restrict (halfSpace d T ∩ spCyl U)
  set a := eLpNorm (fun z => ut z * φ z + u z * dT φ z) p μ
  set b := eLpNorm (hessNorm fun i j z => uxx i j z * φ z + ux i z * dX φ j z +
    (ux j z * dX φ i z + u z * dXX φ i j z)) p μ
  set c := ENNReal.ofReal (Real.sqrt lam) *
    eLpNorm (gradNorm fun i z => ux i z * φ z + u z * dX φ i z) p μ
  set e := ENNReal.ofReal lam * eLpNorm (fun z => u z * φ z) p μ
  have hc : c ≤ 2 * (d : ℝ≥0∞) * (a + b + e) :=
    hG.trans (mul_le_mul_of_nonneg_left (by rw [add_assoc]; exact le_add_self) zero_le)
  have hR : (fun z => modelOp (fun _ => A)
      (fun i j z => uxx i j z * φ z + ux i z * dX φ j z +
        (ux j z * dX φ i z + u z * dXX φ i j z)) z +
      (ut z * φ z + u z * dT φ z) - (lam : ℂ) * (u z * φ z)) =
      fun z => (ut z * φ z + u z * dT φ z) +
        ∑ i, ∑ j, (A i j : ℂ) * (uxx i j z * φ z + ux i z * dX φ j z +
          (ux j z * dX φ i z + u z * dXX φ i j z)) - (lam : ℂ) * (u z * φ z) := by
    funext z; simp only [modelOp]; ring
  rw [hR] at hX
  calc wNormH p (halfSpace d T ∩ spCyl U) lam _ _ _ _ = (a + b + e) + c := by
        simp only [wNormH, a, b, c, e, μ]; ring
    _ ≤ (a + b + e) + 2 * (d : ℝ≥0∞) * (a + b + e) := add_le_add le_rfl hc
    _ = (1 + 2 * (d : ℝ≥0∞)) * (a + b + e) := by ring
    _ ≤ (1 + 2 * (d : ℝ≥0∞)) * ((N : ℝ≥0∞) * _) := mul_le_mul_of_nonneg_left hX zero_le
    _ = _ := by push_cast; ring

end ReactionDiffusionLib.ParabolicOblique.Assembly
end
