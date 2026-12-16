/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.Translation
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.FunctionSpaces
public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.HalfSpace
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceTrace.EvenTraceT
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.DensityW1
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.LipschitzApprox
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.TimeCutQ
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.VanishingFactor
public import ReactionDiffusionLib.ParabolicOblique.Internal.GlobalStraightening.StraightenTransport
public import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Cylinders `Q_T = {t > T, x_k > 0}` with finite initial time

Folding time at `t = T`, vanishing factors, smooth approximation and time-dependent changes
of variables on `Q_T` for finite `T`.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* Folding time at `t = T`
* Vanishing factors and `W̊^{0,1}_p(Q_T)` for finite `T`
* First-order smooth approximation on `Q_T` for finite `T`
* Smooth approximation in `W^{1,2}_p(Q_T)` for finite `T`
* Time-dependent changes of variables on `Q_T` for finite `T`

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
-/

/-!
## Folding time at `t = T`

For `T ∈ ℝ` let `σ_T(t, x) = (2T − t, x)` (`treflT`) and `F_T(t, x) = (T + |t − T|, x)` (`tfold`),
so `F_T = id` on `{t ≥ T}` and `F_T = σ_T` on `{t ≤ T}`. Composition with `F_T` is the even
reflection in time at `t = T`. With `Q_T = {t > T, x_k > 0}` and `Q = {x_k > 0}`:

* `comp_tfold_ae_eq`: `g ∘ F_T = 1_{Q_T} g + 1_{σ_T Q_T} (g ∘ σ_T)` a.e. in `Q`;
* `memLp_comp_tfold`, `eLpNorm_comp_tfold_le`: `g ∈ L_p(Q_T) ⇒ g ∘ F_T ∈ L_p(Q)` with
  `‖g ∘ F_T‖_{L_p(Q)} ≤ 2 ‖g‖_{L_p(Q_T)}` (`1 ≤ p`);
* `comp_tfold_eq_add`, `contDiff_comp_tfold`, `fderiv_comp_tfold_dirX`: for a smooth `φ` vanishing
  on `{t < T + δ}`, `φ ∘ F_T = φ + φ ∘ σ_T` is smooth, with spatial derivatives `(D_i φ) ∘ F_T`;
* `exists_approx_vanishing`: smooth approximants (with their spatial derivatives) of a function on
  `Q_T` can be chosen to vanish on `{t < T + δ}`.

These reduce statements about `W̊^{0,1}_p(Q_T)` to statements on `Q`: the even reflection of the
data satisfies the hypotheses on `Q`, and the conclusion restricts back to `Q_T`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008 (the spaces `W̊`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal

variable {d : ℕ}

/-- The reflection `σ_T(t, x) = (2T − t, x)`. -/
def treflT (T : ℝ) (z : ℝ × (Fin d → ℝ)) : ℝ × (Fin d → ℝ) := (2 * T - z.1, z.2)

/-- The fold `F_T(t, x) = (T + |t − T|, x)`. -/
noncomputable def tfold (T : ℝ) (z : ℝ × (Fin d → ℝ)) : ℝ × (Fin d → ℝ) := (T + |z.1 - T|, z.2)

theorem tfold_of_le {T : ℝ} {z : ℝ × (Fin d → ℝ)} (h : T ≤ z.1) : tfold T z = z := by
  simp [tfold, abs_of_nonneg (sub_nonneg.2 h)]

theorem tfold_of_ge {T : ℝ} {z : ℝ × (Fin d → ℝ)} (h : z.1 ≤ T) : tfold T z = treflT T z := by
  simp only [tfold, treflT, abs_of_nonpos (sub_nonpos.2 h), Prod.mk.injEq, and_true]
  ring

theorem continuous_tfold (T : ℝ) : Continuous (tfold (d := d) T) :=
  (continuous_const.add ((continuous_fst.sub continuous_const).abs)).prodMk continuous_snd

/-- `σ_T` as a homeomorphism. -/
noncomputable def treflTHomeo (T : ℝ) : ℝ × (Fin d → ℝ) ≃ₜ ℝ × (Fin d → ℝ) :=
  (Homeomorph.subLeft (2 * T)).prodCongr (Homeomorph.refl _)

theorem treflTHomeo_apply (T : ℝ) (z : ℝ × (Fin d → ℝ)) : treflTHomeo T z = treflT T z := rfl

theorem measurableEmbedding_treflT (T : ℝ) : MeasurableEmbedding (treflT (d := d) T) :=
  (treflTHomeo T).toMeasurableEquiv.measurableEmbedding

theorem measurePreserving_treflT (T : ℝ) :
    MeasurePreserving (treflT (d := d) T) volume volume :=
  ((volume : Measure ℝ).measurePreserving_sub_left (2 * T)).prod
    (MeasurePreserving.id (volume : Measure (Fin d → ℝ)))

/-- The mirror image `σ_T Q_T = {t < T, x_k > 0}`. -/
def mirrorCyl (k : Fin d) (T : ℝ) : Set (ℝ × (Fin d → ℝ)) := {z | z.1 < T ∧ 0 < z.2 k}

theorem preimage_treflT_neumannCyl (k : Fin d) (T : ℝ) :
    treflT T ⁻¹' neumannCyl k (T : WithBot ℝ) = mirrorCyl k T := by
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : (T : WithBot ℝ) < ((2 * T - z.1 : ℝ) : WithBot ℝ) := h1
    exact ⟨by have := WithBot.coe_lt_coe.1 h1'; linarith, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨show (T : WithBot ℝ) < ((2 * T - z.1 : ℝ) : WithBot ℝ) from
      WithBot.coe_lt_coe.2 (by linarith), h2⟩

theorem measurableSet_mirrorCyl (k : Fin d) (T : ℝ) : MeasurableSet (mirrorCyl k T) :=
  (measurableSet_lt measurable_fst measurable_const).inter
    (measurableSet_lt measurable_const ((measurable_pi_apply k).comp measurable_snd))

theorem halfCyl_inter_lt (k : Fin d) (T : ℝ) :
    BoundaryStraightening.halfCyl k ∩ {z | T < z.1} = neumannCyl k (T : WithBot ℝ) := by
  ext z
  simp only [BoundaryStraightening.halfCyl, neumannCyl, halfSpace, mem_inter_iff,
      WithBot.coe_lt_coe]
  tauto

theorem volume_time_slice (T : ℝ) : volume {z : ℝ × (Fin d → ℝ) | z.1 = T} = 0 := by
  have : {z : ℝ × (Fin d → ℝ) | z.1 = T} = {T} ×ˢ univ := by ext z; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

/-- `g ∘ F_T = 1_{Q_T} g + 1_{σ_T Q_T} (g ∘ σ_T)` a.e. in `{x_k > 0}`. -/
theorem comp_tfold_ae_eq (k : Fin d) (T : ℝ) {E : Type*} [AddZeroClass E]
    (g : ℝ × (Fin d → ℝ) → E) :
    (fun z => g (tfold T z)) =ᵐ[volume.restrict (BoundaryStraightening.halfCyl k)]
      (neumannCyl k (T : WithBot ℝ)).indicator g +
        (mirrorCyl k T).indicator fun z => g (treflT T z) := by
  have hT : ∀ᵐ z ∂volume.restrict (BoundaryStraightening.halfCyl k), z.1 ≠ T :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (volume_time_slice T))
  filter_upwards [hT, ae_restrict_mem (BoundaryStraightening.isOpen_halfCyl k).measurableSet] with z
      hz hzQ
  have hk : 0 < z.2 k := hzQ
  rcases lt_or_gt_of_ne hz with h | h
  · have h1 : z ∉ neumannCyl k (T : WithBot ℝ) := fun hm => by
      have : T < z.1 := by simpa [halfSpace] using hm.1
      linarith
    have h2 : z ∈ mirrorCyl k T := ⟨h, hk⟩
    simp [indicator_of_notMem h1, indicator_of_mem h2, tfold_of_ge h.le]
  · have h1 : z ∈ neumannCyl k (T : WithBot ℝ) := ⟨by simpa [halfSpace] using h, hk⟩
    have h2 : z ∉ mirrorCyl k T := fun hm => by linarith [hm.1]
    simp [indicator_of_mem h1, indicator_of_notMem h2, tfold_of_le h.le]

section Lp

variable {k : Fin d} {T : ℝ} {g : ℝ × (Fin d → ℝ) → ℂ}

theorem eLpNorm_indicator_neumannCyl (p : ℝ≥0∞) :
    eLpNorm ((neumannCyl k (T : WithBot ℝ)).indicator g) p (volume.restrict
        (BoundaryStraightening.halfCyl k)) =
      eLpNorm g p (volume.restrict (neumannCyl k (T : WithBot ℝ))) := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict
    (measurableSet_neumannCyl k (T : WithBot ℝ)).nullMeasurableSet,
    Measure.restrict_restrict (measurableSet_neumannCyl k (T : WithBot ℝ))]
  congr 2
  exact inter_eq_left.2 inter_subset_right

theorem eLpNorm_indicator_mirrorCyl (p : ℝ≥0∞) :
    eLpNorm ((mirrorCyl k T).indicator fun z => g (treflT T z)) p
        (volume.restrict (BoundaryStraightening.halfCyl k)) =
      eLpNorm g p (volume.restrict (neumannCyl k (T : WithBot ℝ))) := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_mirrorCyl k T).nullMeasurableSet,
    Measure.restrict_restrict (measurableSet_mirrorCyl k T)]
  have hsub : mirrorCyl k T ∩ BoundaryStraightening.halfCyl k = mirrorCyl k T :=
    inter_eq_left.2 fun z hz => hz.2
  rw [hsub, ← preimage_treflT_neumannCyl k T]
  have he := measurableEmbedding_treflT (d := d) T
  have hp := MeasurePreserving.restrict_preimage_emb (measurePreserving_treflT (d := d) T) he
    (neumannCyl k (T : WithBot ℝ))
  rw [← hp.map_eq, he.eLpNorm_map_measure]
  rfl

theorem aestronglyMeasurable_comp_tfold
    (hg : AEStronglyMeasurable g (volume.restrict (neumannCyl k (T : WithBot ℝ)))) :
    AEStronglyMeasurable (fun z => g (tfold T z)) (volume.restrict (BoundaryStraightening.halfCyl
        k)) := by
  refine AEStronglyMeasurable.congr ?_ (comp_tfold_ae_eq k T g).symm
  refine AEStronglyMeasurable.add ?_ ?_
  · exact ((aestronglyMeasurable_indicator_iff
      (measurableSet_neumannCyl k (T : WithBot ℝ))).2 hg).restrict
  · refine ((aestronglyMeasurable_indicator_iff (measurableSet_mirrorCyl k T)).2 ?_).restrict
    have he := measurableEmbedding_treflT (d := d) T
    have hp := MeasurePreserving.restrict_preimage_emb (measurePreserving_treflT (d := d) T) he
      (neumannCyl k (T : WithBot ℝ))
    rw [preimage_treflT_neumannCyl] at hp
    rw [← hp.map_eq] at hg
    exact (he.aestronglyMeasurable_map_iff).1 hg

theorem eLpNorm_comp_tfold_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) :
    eLpNorm (fun z => g (tfold T z)) p (volume.restrict (BoundaryStraightening.halfCyl k)) ≤
      2 * eLpNorm g p (volume.restrict (neumannCyl k (T : WithBot ℝ))) := by
  rw [eLpNorm_congr_ae (comp_tfold_ae_eq k T g), two_mul]
  refine (eLpNorm_add_le hp1).trans (le_of_eq ?_)
  rw [eLpNorm_indicator_neumannCyl, eLpNorm_indicator_mirrorCyl]

theorem memLp_comp_tfold {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hg : MemLp g p (volume.restrict (neumannCyl k (T : WithBot ℝ)))) :
    MemLp (fun z => g (tfold T z)) p (volume.restrict (BoundaryStraightening.halfCyl k)) :=
  lt_of_le_of_lt (eLpNorm_comp_tfold_le hp1)
    (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hg.eLpNorm_lt_top)

end Lp

/-! ### Smooth functions vanishing near `t = T` -/

section Smooth

variable {T δ : ℝ} {φ : ℝ × (Fin d → ℝ) → ℂ}

theorem comp_tfold_eq_add (hδ : 0 < δ) (hφ0 : ∀ z, z.1 < T + δ → φ z = 0)
    (z : ℝ × (Fin d → ℝ)) : φ (tfold T z) = φ z + φ (treflT T z) := by
  rcases le_total T z.1 with h | h
  · rw [tfold_of_le h, hφ0 (treflT T z) (by simp only [treflT]; linarith), add_zero]
  · rw [tfold_of_ge h, hφ0 z (by linarith), zero_add]

theorem contDiff_comp_tfold (hδ : 0 < δ) (hφ0 : ∀ z, z.1 < T + δ → φ z = 0)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) : ContDiff ℝ (⊤ : ℕ∞) fun z => φ (tfold T z) := by
  have e : (fun z => φ (tfold T z)) = fun z => φ z + φ (treflTHomeo T z) := by
    funext z; rw [comp_tfold_eq_add hδ hφ0]; rfl
  rw [e]
  have hL : ContDiff ℝ (⊤ : ℕ∞) (treflT (d := d) T) :=
    ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
  exact hφ.add (hφ.comp hL)

theorem hasCompactSupport_comp_tfold (hφc : HasCompactSupport φ) :
    HasCompactSupport fun z => φ (tfold T z) := by
  obtain ⟨R, hR⟩ := hφc.isCompact.isBounded.subset_closedBall 0
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × (Fin d → ℝ)) (R + 2 * |T|))
    fun z hz => image_eq_zero_of_notMem_tsupport fun hm => hz ?_
  have h1 := hR hm
  rw [Metric.mem_closedBall, dist_zero_right] at h1
  rw [Metric.mem_closedBall, dist_zero_right]
  set a := |z.1 - T| with ha
  have hf1 : |T + a| ≤ R := by
    have := (norm_fst_le (tfold T z)).trans h1
    simpa [tfold, Real.norm_eq_abs, ← ha] using this
  have hf2 : ‖z.2‖ ≤ R := by
    have := (norm_snd_le (tfold T z)).trans h1
    simpa [tfold] using this
  have hT : -|T| ≤ T := neg_abs_le T
  have h3 : a ≤ R + |T| := by
    have := (le_abs_self (T + a)).trans hf1
    linarith
  have h4 : |z.1| ≤ a + |T| := by
    calc |z.1| = |(z.1 - T) + T| := by ring_nf
      _ ≤ |z.1 - T| + |T| := abs_add_le _ _
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hf2
  rw [Prod.norm_def, Real.norm_eq_abs]
  refine max_le (by linarith) (by linarith [abs_nonneg T])

theorem fderiv_eq_zero_of_vanishing (hφ0 : ∀ z, z.1 < T + δ → φ z = 0)
    {z : ℝ × (Fin d → ℝ)} (hz : z.1 < T + δ) : fderiv ℝ φ z = 0 := by
  have hev : φ =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hz] with y hy
    exact hφ0 y hy
  rw [hev.fderiv_eq, fderiv_const_apply]

/-- The spatial derivatives of `φ ∘ F_T` are `(D_i φ) ∘ F_T`. -/
theorem fderiv_comp_tfold_dirX (hδ : 0 < δ) (hφ0 : ∀ z, z.1 < T + δ → φ z = 0)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (z : ℝ × (Fin d → ℝ)) (i : Fin d) :
    fderiv ℝ (fun z => φ (tfold T z)) z ((0 : ℝ), (Pi.single i 1 : Fin d → ℝ)) =
      fderiv ℝ φ (tfold T z) ((0 : ℝ), (Pi.single i 1 : Fin d → ℝ)) := by
  have hd : Differentiable ℝ φ := hφ.differentiable (by simp)
  set L : ℝ × (Fin d → ℝ) →L[ℝ] ℝ × (Fin d → ℝ) :=
    (-(ContinuousLinearMap.fst ℝ ℝ (Fin d → ℝ))).prod (ContinuousLinearMap.snd ℝ ℝ (Fin d → ℝ))
  have hR : HasFDerivAt (treflT (d := d) T) L z := by
    have : treflT (d := d) T = fun w => ((2 * T, 0) : ℝ × (Fin d → ℝ)) + L w := by
      funext w; simp [treflT, L, sub_eq_add_neg]
    rw [this]
    exact L.hasFDerivAt.const_add _
  have h2 := (hd (treflT T z)).hasFDerivAt.comp z hR
  have e : (fun z => φ (tfold T z)) = fun z => φ z + φ (treflT T z) := by
    funext z; rw [comp_tfold_eq_add hδ hφ0]
  have hsum : HasFDerivAt (fun z => φ z + φ (treflT T z))
      (fderiv ℝ φ z + (fderiv ℝ φ (treflT T z)).comp L) z := (hd z).hasFDerivAt.add h2
  rw [e, hsum.fderiv]
  have hLv : L ((0 : ℝ), (Pi.single i 1 : Fin d → ℝ)) = ((0 : ℝ), (Pi.single i 1 : Fin d → ℝ)) := by
    simp [L]
  simp only [add_apply, ContinuousLinearMap.comp_apply, hLv]
  rcases le_total T z.1 with h | h
  · rw [tfold_of_le h, fderiv_eq_zero_of_vanishing hφ0 (z := treflT T z)
      (by simp only [treflT]; linarith)]
    simp
  · rw [tfold_of_ge h, fderiv_eq_zero_of_vanishing hφ0 (z := z) (by linarith)]
    simp

end Smooth

/-! ### Approximants vanishing near `t = T` -/

/-- If smooth compactly supported `φ_n` approximate `h` and their spatial derivatives approximate
`hx` in `L_p(Q_T)` (`1 ≤ p < ∞`), then so do smooth compactly supported functions vanishing on
`{t < T + δ}` for some `δ > 0` (`ζ_j(t) φ_n`). -/
theorem exists_approx_vanishing {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (k : Fin d) (T : ℝ)
    {h : ℝ × (Fin d → ℝ) → ℂ} {hx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hh : MemLp h p (volume.restrict (neumannCyl k (T : WithBot ℝ))))
    (hhx : ∀ i, MemLp (hx i) p (volume.restrict (neumannCyl k (T : WithBot ℝ))))
    {φ : ℕ → ℝ × (Fin d → ℝ) → ℂ} (hφs : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n))
    (hφc : ∀ n, HasCompactSupport (φ n))
    (hφh : Tendsto (fun n => eLpNorm (φ n - h) p
      (volume.restrict (neumannCyl k (T : WithBot ℝ)))) atTop (𝓝 0))
    (hφhx : ∀ i, Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (φ n) z (0, Pi.single i 1) -
      hx i z) p (volume.restrict (neumannCyl k (T : WithBot ℝ)))) atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℝ × (Fin d → ℝ) → ℂ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ n) ∧ HasCompactSupport (ψ n) ∧
      ∃ δ > 0, ∀ z, z.1 < T + δ → ψ n z = 0) ∧
      Tendsto (fun n => eLpNorm (ψ n - h) p
        (volume.restrict (neumannCyl k (T : WithBot ℝ)))) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (ψ n) z (0, Pi.single i 1) - hx i z) p
        (volume.restrict (neumannCyl k (T : WithBot ℝ)))) atTop (𝓝 0) := by
  -- the conclusion of `restrict_time`, applied on `Q_T` itself, gives the approximants
  set Q := neumannCyl k (T : WithBot ℝ)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  set c : ℕ → ℝ × (Fin d → ℝ) → ℝ := fun j z => timeCutJ T j z.1 - 1
  have hcc : ∀ j, Continuous (c j) := fun j =>
    ((contDiff_timeCutJ T j).continuous.comp continuous_fst).sub continuous_const
  have hc1 : ∀ j z, |c j z| ≤ 1 := fun j z => by
    have h0 := timeCutJ_nonneg T j z.1
    have h1 := timeCutJ_le_one T j z.1
    rw [abs_le]; constructor <;> simp only [c] <;> linarith
  have hlim : ∀ᵐ z ∂volume.restrict Q, Tendsto (fun j => c j z) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem (measurableSet_neumannCyl k (T : WithBot ℝ))] with z hz
    have hzT : T < z.1 := by simpa [halfSpace] using hz.1
    simpa [c] using (tendsto_timeCutJ hzT).sub_const 1
  have hA := BoundaryStraightening.tendsto_eLpNorm_mul_of_tendsto_zero hp0 hp hh
    (fun j => (hcc j).aestronglyMeasurable) hc1 hlim
  have hB := fun i => BoundaryStraightening.tendsto_eLpNorm_mul_of_tendsto_zero hp0 hp (hhx i)
    (fun j => (hcc j).aestronglyMeasurable) hc1 hlim
  have happ : ∀ N : ℕ, ∃ ψ : ℝ × (Fin d → ℝ) → ℂ, (ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      ∃ δ > 0, ∀ z, z.1 < T + δ → ψ z = 0) ∧
      eLpNorm (ψ - h) p (volume.restrict Q) ≤ ((N : ℝ≥0∞) + 1)⁻¹ ∧
      ∀ i, eLpNorm (fun z => fderiv ℝ ψ z (0, Pi.single i 1) - hx i z) p (volume.restrict Q) ≤
        ((N : ℝ≥0∞) + 1)⁻¹ := by
    intro N
    set ε : ℝ≥0∞ := ((N : ℝ≥0∞) + 1)⁻¹
    have hε : 0 < ε / 2 := ENNReal.half_pos (ENNReal.inv_ne_zero.2 (by simp))
    obtain ⟨j, hj0, hj1⟩ := ((ENNReal.tendsto_nhds_zero.1 hA _ hε).and
      (eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (hB i) _ hε)).exists
    obtain ⟨m, hm0, hm1⟩ := ((ENNReal.tendsto_nhds_zero.1 hφh _ hε).and
      (eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (hφhx i) _ hε)).exists
    set ζ := timeCutJ T j
    have hζd : Differentiable ℝ ζ := (contDiff_timeCutJ T j).differentiable (by simp)
    have hφd : Differentiable ℝ (φ m) := (hφs m).differentiable (by simp)
    have hζ1 : ∀ z : ℝ × (Fin d → ℝ), |ζ z.1| ≤ 1 := fun z => by
      rw [abs_le]; exact ⟨by linarith [timeCutJ_nonneg T j z.1], timeCutJ_le_one T j z.1⟩
    have hζm : AEStronglyMeasurable (fun z : ℝ × (Fin d → ℝ) => ζ z.1) (volume.restrict Q) :=
      ((contDiff_timeCutJ T j).continuous.comp continuous_fst).aestronglyMeasurable
    refine ⟨fun z => (ζ z.1 : ℂ) * φ m z, ⟨(Complex.ofRealCLM.contDiff.comp
      ((contDiff_timeCutJ T j).comp contDiff_fst)).mul (hφs m), (hφc m).mul_left,
      1 / ((j : ℝ) + 1), by positivity, fun z hz => ?_⟩, ?_, fun i => ?_⟩
    · simp [ζ, timeCutJ_eq_zero hz.le]
    · have hsplit : (fun z => (ζ z.1 : ℂ) * φ m z) - h =
          (fun z => (ζ z.1 : ℂ) * (φ m - h) z) + fun z => (c j z : ℂ) * h z := by
        funext z; simp only [Pi.sub_apply, Pi.add_apply, c, ζ]; push_cast; ring
      rw [hsplit]
      refine (eLpNorm_add_le hp1).trans ?_
      have e1 : eLpNorm (fun z => (ζ z.1 : ℂ) * (φ m - h) z) p (volume.restrict Q) ≤ ε / 2 :=
        (eLpNorm_ofReal_mul_le_of_abs_le_one hζm
          ((hφs m).continuous.aestronglyMeasurable.sub hh.aestronglyMeasurable) hζ1).trans hm0
      calc _ ≤ ε / 2 + ε / 2 := add_le_add e1 hj0
        _ = ε := ENNReal.add_halves ε
    · have hsplit : (fun z => fderiv ℝ (fun z => (ζ z.1 : ℂ) * φ m z) z (0, Pi.single i 1) -
          hx i z) = (fun z => (ζ z.1 : ℂ) * (fderiv ℝ (φ m) z (0, Pi.single i 1) - hx i z)) +
            fun z => (c j z : ℂ) * hx i z := by
        funext z
        simp only [fderiv_timeMul_dirX hζd hφd, Pi.add_apply, c, ζ]
        push_cast; ring
      rw [hsplit]
      refine (eLpNorm_add_le hp1).trans ?_
      have e1 : eLpNorm (fun z => (ζ z.1 : ℂ) * (fderiv ℝ (φ m) z (0, Pi.single i 1) - hx i z))
          p (volume.restrict Q) ≤ ε / 2 :=
        (eLpNorm_ofReal_mul_le_of_abs_le_one hζm
          ((continuous_fderiv_dirX (hφs m) i).aestronglyMeasurable.sub
            (hhx i).aestronglyMeasurable) hζ1).trans (hm1 i)
      calc _ ≤ ε / 2 + ε / 2 := add_le_add e1 (hj1 i)
        _ = ε := ENNReal.add_halves ε
  choose ψ hψ hψ0 hψ1 using happ
  have hl : Tendsto (fun N : ℕ => ((N : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using this
  exact ⟨ψ, hψ, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun _ => bot_le) hψ0, fun i => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      hl (fun _ => bot_le) fun N => hψ1 N i⟩

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## Vanishing factors and `W̊^{0,1}_p(Q_T)` for finite `T`

On `Q_T = {t > T, x_k > 0}`, `T ∈ ℝ`, `1 ≤ p < ∞`:

* `isW01pZero_lipschitz_mul_neumannCyl`: if `h, D h ∈ L_p(Q_T)` are limits of smooth compactly
  supported functions with their spatial derivatives, and `m` is continuous, bounded, Lipschitz
  in `x` uniformly in `t` and zero on `{x_k = 0}`, then `m h ∈ W̊^{0,1}_p(Q_T)`;
* `isW01pZero_of_vanishing_neumannCyl`: if `F` and its spatial derivatives `F_x` are such limits
  and `|F| ≤ x_k |G|` with `G ∈ L_p(Q_T)`, then `F ∈ W̊^{0,1}_p(Q_T)`.

Proof: the even reflection in time at `t = T` (`tfold`) of the data satisfies the hypotheses of
the corresponding statements on `{x_k > 0}` (`BoundaryStraightening.isW01pZero_lipschitz_mul`,
`BoundaryStraightening.isW01pZero_of_vanishing`), after the approximants have been made to vanish
near
`t = T`; the conclusion restricts back to `Q_T` (`IsW01pZero.restrict_time`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008 (the spaces `W̊`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal

variable {d : ℕ}

theorem _root_.ReactionDiffusionLib.ParabolicOblique.IsW01pZero.congr_ae {p : ℝ≥0∞}
    {Q : Set (ℝ × (Fin d → ℝ))} {h h' : ℝ × (Fin d → ℝ) → ℂ} (H : IsW01pZero p Q h)
    (he : h =ᵐ[volume.restrict Q] h') : IsW01pZero p Q h' := by
  obtain ⟨hx, Hw⟩ := H.exists_with
  exact (Hw.congr_ae he fun _ => EventuallyEq.rfl).isW01pZero

/-- From `{x_k > 0}` to `Q_T` for the reflected function: `W̊^{0,1}_p({x_k > 0})` of `f ∘ F_T`
gives `W̊^{0,1}_p(Q_T)` of `f`. -/
theorem isW01pZero_of_comp_tfold {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (k : Fin d) (T : ℝ)
    {f : ℝ × (Fin d → ℝ) → ℂ} (H : IsW01pZero p (BoundaryStraightening.halfCyl k) fun z => f (tfold
        T z)) :
    IsW01pZero p (neumannCyl k (T : WithBot ℝ)) f := by
  have h := H.restrict_time hp1 hp T
  rw [halfCyl_inter_lt] at h
  refine h.congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_neumannCyl k (T : WithBot ℝ))] with z hz
  have hzT : T < z.1 := by simpa [halfSpace] using hz.1
  rw [tfold_of_le hzT.le]

/-- Reflection of approximants that vanish near `t = T`. -/
theorem tendsto_comp_tfold {p : ℝ≥0∞} (hp1 : 1 ≤ p) (k : Fin d) (T : ℝ)
    {h : ℝ × (Fin d → ℝ) → ℂ} {hx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {ψ : ℕ → ℝ × (Fin d → ℝ) → ℂ} (hψ : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ n) ∧
      HasCompactSupport (ψ n) ∧ ∃ δ > 0, ∀ z, z.1 < T + δ → ψ n z = 0)
    (hψh : Tendsto (fun n => eLpNorm (ψ n - h) p
      (volume.restrict (neumannCyl k (T : WithBot ℝ)))) atTop (𝓝 0))
    (hψhx : ∀ i, Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (ψ n) z (0, Pi.single i 1) -
      hx i z) p (volume.restrict (neumannCyl k (T : WithBot ℝ)))) atTop (𝓝 0)) :
    (∀ n, ContDiff ℝ (⊤ : ℕ∞) (fun z => ψ n (tfold T z)) ∧
      HasCompactSupport (fun z => ψ n (tfold T z))) ∧
    Tendsto (fun n => eLpNorm ((fun z => ψ n (tfold T z)) - fun z => h (tfold T z)) p
      (volume.restrict (BoundaryStraightening.halfCyl k))) atTop (𝓝 0) ∧
    ∀ i, Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (fun z => ψ n (tfold T z)) z
      (0, Pi.single i 1) - hx i (tfold T z)) p (volume.restrict (BoundaryStraightening.halfCyl k)))
          atTop
      (𝓝 0) := by
  have h2 : ∀ {e : ℕ → ℝ≥0∞}, Tendsto e atTop (𝓝 0) → Tendsto (fun n => 2 * e n) atTop (𝓝 0) :=
    fun he => by simpa using ENNReal.Tendsto.const_mul he (Or.inr ENNReal.ofNat_ne_top)
  refine ⟨fun n => ?_, ?_, fun i => ?_⟩
  · obtain ⟨hs, hc, δ, hδ, h0⟩ := hψ n
    exact ⟨contDiff_comp_tfold hδ h0 hs, hasCompactSupport_comp_tfold hc⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h2 hψh)
      (fun _ => bot_le) fun n => ?_
    exact eLpNorm_comp_tfold_le (g := ψ n - h) hp1
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h2 (hψhx i))
      (fun _ => bot_le) fun n => ?_
    obtain ⟨hs, hc, δ, hδ, h0⟩ := hψ n
    have e : (fun z => fderiv ℝ (fun z => ψ n (tfold T z)) z (0, Pi.single i 1) -
        hx i (tfold T z)) = fun z => (fun z => fderiv ℝ (ψ n) z (0, Pi.single i 1) - hx i z)
          (tfold T z) := by
      funext z; rw [fderiv_comp_tfold_dirX hδ h0 hs]
    rw [e]
    exact eLpNorm_comp_tfold_le
      (g := fun z => fderiv ℝ (ψ n) z ((0 : ℝ), (Pi.single i 1 : Fin d → ℝ)) - hx i z) hp1

/-- **Lipschitz factors vanishing on `{x_k = 0}`, finite `T`.** -/
theorem isW01pZero_lipschitz_mul_neumannCyl (k : Fin d) (T : ℝ) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p ≠ ∞) {h : ℝ × (Fin d → ℝ) → ℂ} {hx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hh : MemLp h p (volume.restrict (neumannCyl k (T : WithBot ℝ))))
    (hhx : ∀ i, MemLp (hx i) p (volume.restrict (neumannCyl k (T : WithBot ℝ))))
    {φ : ℕ → ℝ × (Fin d → ℝ) → ℂ} (hφs : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n))
    (hφc : ∀ n, HasCompactSupport (φ n))
    (hφh : Tendsto (fun n => eLpNorm (φ n - h) p
      (volume.restrict (neumannCyl k (T : WithBot ℝ)))) atTop (𝓝 0))
    (hφhx : ∀ i, Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (φ n) z (0, Pi.single i 1) -
      hx i z) p (volume.restrict (neumannCyl k (T : WithBot ℝ)))) atTop (𝓝 0))
    {m : ℝ × (Fin d → ℝ) → ℝ} (hm : Continuous m) {K L : ℝ} (hK : ∀ z, |m z| ≤ K)
    (hL0 : 0 ≤ L) (hL : ∀ t (x y : Fin d → ℝ), |m (t, x) - m (t, y)| ≤ L * ‖x - y‖)
    (hzero : ∀ t (x : Fin d → ℝ), x k = 0 → m (t, x) = 0) :
    IsW01pZero p (neumannCyl k (T : WithBot ℝ)) fun z => (m z : ℂ) * h z := by
  obtain ⟨ψ, hψ, hψh, hψhx⟩ := exists_approx_vanishing hp1 hp k T hh hhx hφs hφc hφh hφhx
  obtain ⟨hψ', h1, h2⟩ := tendsto_comp_tfold hp1 k T hψ hψh hψhx
  have H := BoundaryStraightening.isW01pZero_lipschitz_mul k hp1 hp (memLp_comp_tfold hp1 hh)
    (fun i => memLp_comp_tfold hp1 (hhx i)) (fun n => (hψ' n).1) (fun n => (hψ' n).2) h1 h2
    (hm.comp (continuous_tfold T)) (fun z => hK _) hL0
    (fun t x y => by simpa [tfold] using hL (T + |t - T|) x y)
    (fun t x hx => by simpa [tfold] using hzero (T + |t - T|) x hx)
  exact isW01pZero_of_comp_tfold hp1 hp k T (f := fun z => (m z : ℂ) * h z) H

/-- **Lemma W, finite `T`.** -/
theorem isW01pZero_of_vanishing_neumannCyl (k : Fin d) (T : ℝ) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p ≠ ∞) {F G : ℝ × (Fin d → ℝ) → ℂ} {Fx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hF : MemLp F p (volume.restrict (neumannCyl k (T : WithBot ℝ))))
    (hFx : ∀ i, MemLp (Fx i) p (volume.restrict (neumannCyl k (T : WithBot ℝ))))
    (hG : MemLp G p (volume.restrict (neumannCyl k (T : WithBot ℝ))))
    (hFG : ∀ᵐ z ∂(volume.restrict (neumannCyl k (T : WithBot ℝ))), ‖F z‖ ≤ z.2 k * ‖G z‖)
    {φ : ℕ → ℝ × (Fin d → ℝ) → ℂ} (hφs : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n))
    (hφc : ∀ n, HasCompactSupport (φ n))
    (hφF : Tendsto (fun n => eLpNorm (φ n - F) p
      (volume.restrict (neumannCyl k (T : WithBot ℝ)))) atTop (𝓝 0))
    (hφFx : ∀ i, Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (φ n) z (0, Pi.single i 1) -
      Fx i z) p (volume.restrict (neumannCyl k (T : WithBot ℝ)))) atTop (𝓝 0)) :
    IsW01pZero p (neumannCyl k (T : WithBot ℝ)) F := by
  obtain ⟨ψ, hψ, hψh, hψhx⟩ := exists_approx_vanishing hp1 hp k T hF hFx hφs hφc hφF hφFx
  obtain ⟨hψ', h1, h2⟩ := tendsto_comp_tfold hp1 k T hψ hψh hψhx
  have hFG' : ∀ᵐ z ∂(volume.restrict (BoundaryStraightening.halfCyl k)),
      ‖F (tfold T z)‖ ≤ z.2 k * ‖G (tfold T z)‖ := by
    have hQ := (ae_restrict_iff' (measurableSet_neumannCyl k (T : WithBot ℝ))).1 hFG
    have hpre := (measurePreserving_treflT (d := d) T).quasiMeasurePreserving.ae hQ
    have hT : ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))), z.1 ≠ T :=
      measure_eq_zero_iff_ae_notMem.1 (volume_time_slice T)
    filter_upwards [ae_restrict_of_ae hQ, ae_restrict_of_ae hpre, ae_restrict_of_ae hT,
      ae_restrict_mem (BoundaryStraightening.isOpen_halfCyl k).measurableSet] with z hz hz' hzT hzQ
    have hk : 0 < z.2 k := hzQ
    rcases lt_or_gt_of_ne hzT with h | h
    · rw [tfold_of_ge h.le]
      exact hz' ⟨show (T : WithBot ℝ) < ((2 * T - z.1 : ℝ) : WithBot ℝ) from
        WithBot.coe_lt_coe.2 (by linarith), hk⟩
    · rw [tfold_of_le h.le]
      exact hz ⟨by simpa [halfSpace] using h, hk⟩
  have H := BoundaryStraightening.isW01pZero_of_vanishing k hp1 hp (memLp_comp_tfold hp1 hF)
    (fun i => memLp_comp_tfold hp1 (hFx i)) (memLp_comp_tfold hp1 hG) hFG'
    (fun n => (hψ' n).1) (fun n => (hψ' n).2) h1 h2
  exact isW01pZero_of_comp_tfold hp1 hp k T H

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## First-order smooth approximation on `Q_T` for finite `T`

For `u ∈ W^{1,2}_p(Q_T)`, `Q_T = {t > T, x_k > 0}`, `T ∈ ℝ`, `1 ≤ p < ∞`, there are smooth
compactly supported `φ_n` with `φ_n → u` and `D_i φ_n → D_i u` in `L_p(Q_T)`
(`IsW12pSobolev.exists_smooth_seq_neumannCyl`), and likewise for `D_j u` with the derivatives
`D_i D_j u` (`IsW12pSobolev.exists_smooth_seq_dx_neumannCyl`). These are the `Q_T` analogues of
`BoundaryStraightening.IsW12pSobolev.exists_smooth_seq` and `…_dx`.

Proof: `ζ_ε u` (time cut-off, extended by zero) lies in `W^{1,2}_p({x_k > 0})`
(`BoundaryStraightening.isW12pSobolev_tcut_halfCyl`), whose smooth approximants approximate `ζ_ε u`
on `Q_T`;
`ζ_ε u → u` with spatial derivatives as `ε → 0` (`HalfSpaceTrace.tendsto_timeCut_mul`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008 (Definition 2.2.1).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique
open scoped ENNReal

variable {d : ℕ}

/-- **From approximants of the time cut-offs to approximants on `Q_T`.** -/
theorem exists_smooth_approx_of_tcut {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (k : Fin d) (T : ℝ)
    {F : ℝ × (Fin d → ℝ) → ℂ} {Fx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hF : MemLp F p (volume.restrict (neumannCyl k (T : WithBot ℝ))))
    (hFx : ∀ i, MemLp (Fx i) p (volume.restrict (neumannCyl k (T : WithBot ℝ))))
    (hcut : ∀ j : ℕ, ∃ φ : ℕ → ℝ × (Fin d → ℝ) → ℂ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n) ∧ HasCompactSupport (φ n)) ∧
      Tendsto (fun n => eLpNorm (φ n - tcut T (timeCut T (1 / ((j : ℝ) + 1))) F) p
        (volume.restrict (BoundaryStraightening.halfCyl k))) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (φ n) z (0, Pi.single i 1) -
        tcut T (timeCut T (1 / ((j : ℝ) + 1))) (Fx i) z) p
        (volume.restrict (BoundaryStraightening.halfCyl k))) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℝ × (Fin d → ℝ) → ℂ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n) ∧ HasCompactSupport (φ n)) ∧
      Tendsto (fun n => eLpNorm (φ n - F) p
        (volume.restrict (neumannCyl k (T : WithBot ℝ)))) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (φ n) z (0, Pi.single i 1) - Fx i z) p
        (volume.restrict (neumannCyl k (T : WithBot ℝ)))) atTop (𝓝 0) := by
  set Q := neumannCyl k (T : WithBot ℝ)
  have hQ : volume.restrict Q ≤ volume.restrict (BoundaryStraightening.halfCyl k) :=
    Measure.restrict_mono (inter_subset_right : Q ⊆ BoundaryStraightening.halfCyl k) le_rfl
  have hA := HalfSpaceTrace.tendsto_timeCut_mul hp1 hp k T hF
  have hB := fun i => HalfSpaceTrace.tendsto_timeCut_mul hp1 hp k T (hFx i)
  have heq : ∀ (j : ℕ) (f : ℝ × (Fin d → ℝ) → ℂ),
      tcut T (timeCut T (1 / ((j : ℝ) + 1))) f =ᵐ[volume.restrict Q]
        fun z => (timeCut T (1 / ((j : ℝ) + 1)) z.1 : ℂ) * f z := fun j f => by
    filter_upwards [ae_restrict_mem (measurableSet_neumannCyl k (T : WithBot ℝ))] with z hz
    have hz' : z ∈ neumannCyl k (T : WithBot ℝ) := hz
    exact tcut_of_mem (mem_halfSpace_coe.1 hz'.1)
  have happ : ∀ N : ℕ, ∃ ψ : ℝ × (Fin d → ℝ) → ℂ, (ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ) ∧
      eLpNorm (ψ - F) p (volume.restrict Q) ≤ ((N : ℝ≥0∞) + 1)⁻¹ ∧
      ∀ i, eLpNorm (fun z => fderiv ℝ ψ z (0, Pi.single i 1) - Fx i z) p (volume.restrict Q) ≤
        ((N : ℝ≥0∞) + 1)⁻¹ := by
    intro N
    set ε : ℝ≥0∞ := ((N : ℝ≥0∞) + 1)⁻¹
    have hε : 0 < ε / 2 := ENNReal.half_pos (ENNReal.inv_ne_zero.2 (by simp))
    obtain ⟨j, hj0, hj1⟩ := ((ENNReal.tendsto_nhds_zero.1 hA _ hε).and
      (eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (hB i) _ hε)).exists
    obtain ⟨φ, hφ, hφ0, hφ1⟩ := hcut j
    obtain ⟨m, hm0, hm1⟩ := ((ENNReal.tendsto_nhds_zero.1 hφ0 _ hε).and
      (eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (hφ1 i) _ hε)).exists
    set ζ := timeCut T (1 / ((j : ℝ) + 1))
    refine ⟨φ m, hφ m, ?_, fun i => ?_⟩
    · have hsplit : φ m - F = (φ m - tcut T ζ F) + (tcut T ζ F - F) := by abel
      rw [hsplit]
      refine (eLpNorm_add_le hp1).trans ?_
      have e2 : eLpNorm (tcut T ζ F - F) p (volume.restrict Q) ≤ ε / 2 := by
        refine le_of_eq_of_le (eLpNorm_congr_ae ?_) hj0
        filter_upwards [heq j F] with z hz
        exact congrArg (· - F z) hz
      calc _ ≤ ε / 2 + ε / 2 := add_le_add ((eLpNorm_mono_measure _ hQ).trans hm0) e2
        _ = ε := ENNReal.add_halves ε
    · have hsplit : (fun z => fderiv ℝ (φ m) z (0, Pi.single i 1) - Fx i z) =
          (fun z => fderiv ℝ (φ m) z (0, Pi.single i 1) - tcut T ζ (Fx i) z) +
            (tcut T ζ (Fx i) - Fx i) := by
        funext z; simp only [Pi.add_apply, Pi.sub_apply]; abel
      rw [hsplit]
      refine (eLpNorm_add_le hp1).trans ?_
      have e2 : eLpNorm (tcut T ζ (Fx i) - Fx i) p (volume.restrict Q) ≤ ε / 2 := by
        refine le_of_eq_of_le (eLpNorm_congr_ae ?_) (hj1 i)
        filter_upwards [heq j (Fx i)] with z hz
        exact congrArg (· - Fx i z) hz
      calc _ ≤ ε / 2 + ε / 2 := add_le_add ((eLpNorm_mono_measure _ hQ).trans (hm1 i)) e2
        _ = ε := ENNReal.add_halves ε
  choose ψ hψ hψ0 hψ1 using happ
  have hl : Tendsto (fun N : ℕ => ((N : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using this
  exact ⟨ψ, hψ, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun _ => bot_le) hψ0, fun i => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      hl (fun _ => bot_le) fun N => hψ1 N i⟩

/-- **First-order smooth approximation of `u` on `Q_T`.** -/
theorem IsW12pSobolev.exists_smooth_seq_neumannCyl {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {k : Fin d} (T : ℝ) {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (neumannCyl k (T : WithBot ℝ)) u ut ux uxx) :
    ∃ φ : ℕ → ℝ × (Fin d → ℝ) → ℂ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n) ∧ HasCompactSupport (φ n)) ∧
      Tendsto (fun n => eLpNorm (φ n - u) p
        (volume.restrict (neumannCyl k (T : WithBot ℝ)))) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (φ n) z (0, Pi.single i 1) - ux i z) p
        (volume.restrict (neumannCyl k (T : WithBot ℝ)))) atTop (𝓝 0) :=
  exists_smooth_approx_of_tcut hp1 hp k T hu.1 hu.2.2.1 fun j =>
    BoundaryStraightening.IsW12pSobolev.exists_smooth_seq hp1 hp
      (BoundaryStraightening.isW12pSobolev_tcut_halfCyl (by positivity) hu)

/-- **First-order smooth approximation of `D_j u` on `Q_T`.** -/
theorem IsW12pSobolev.exists_smooth_seq_dx_neumannCyl {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {k : Fin d} (T : ℝ) {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (neumannCyl k (T : WithBot ℝ)) u ut ux uxx) (j : Fin d) :
    ∃ φ : ℕ → ℝ × (Fin d → ℝ) → ℂ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n) ∧ HasCompactSupport (φ n)) ∧
      Tendsto (fun n => eLpNorm (φ n - ux j) p
        (volume.restrict (neumannCyl k (T : WithBot ℝ)))) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (φ n) z (0, Pi.single i 1) -
        uxx j i z) p (volume.restrict (neumannCyl k (T : WithBot ℝ)))) atTop (𝓝 0) :=
  exists_smooth_approx_of_tcut hp1 hp k T (hu.2.2.1 j) (fun i => hu.2.2.2.1 j i) fun l =>
    BoundaryStraightening.IsW12pSobolev.exists_smooth_seq_dx hp1 hp
      (BoundaryStraightening.isW12pSobolev_tcut_halfCyl (by positivity) hu) j

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## Smooth approximation in `W^{1,2}_p(Q_T)` for finite `T`

Every `u ∈ W^{1,2}_p(Q_T)`, `Q_T = {t > T, x_k > 0}`, `T ∈ ℝ`, `1 ≤ p < ∞`, is the limit in the
norm of `W^{1,2}_p(Q_T)` (all derivatives, including `u_t` and `D²u`) of `C²` functions vanishing
outside a ball (`hasSmoothW12pApprox_neumannCyl`, the hypothesis of the change of variables
`ChangeOfVariables.IsW12pSobolev.comp_timeMap`).

Proof. For `s > 0` the time translate `u_s = u(· + s e_t)` lies in `W^{1,2}_p(Q_{T−s})`; cut off
in time on `(T − s, T − s/3)` it lies in `W^{1,2}_p({x_k > 0})` and coincides with `u_s`, with all
derivatives, on `Q_T`. The half-cylinder approximation (`hasSmoothW12pApprox_halfCyl`) applies,
and `u_s → u` in `W^{1,2}_p(Q_T)` as `s ↓ 0` by continuity of translations in `L_p`
(Tau Ceti `MemLp.tendsto_eLpNorm_comp_add_sub`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008 (Definition 2.2.1).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
open scoped ENNReal

variable {d : ℕ}

attribute [local instance] volume_isAddRightInvariant_prod volume_isAddHaarMeasure_prod

theorem timeCut'_of_gt {T ε t : ℝ} (hε : 0 < ε) (ht : T + 2 * ε < t) : timeCut' T ε t = 0 := by
  unfold timeCut'
  rw [deriv_cutη_eq_zero (Or.inr (by rw [lt_div_iff₀ hε]; linarith)), zero_mul]

theorem preimage_add_dirT_neumannCyl (k : Fin d) (T s : ℝ) :
    (· + s • (dirT : ℝ × (Fin d → ℝ))) ⁻¹' neumannCyl k (T : WithBot ℝ) =
      neumannCyl k ((T - s : ℝ) : WithBot ℝ) := by
  ext z
  have e1 : (z + s • (dirT : ℝ × (Fin d → ℝ))).1 = z.1 + s := by simp [dirT]
  have e2 : (z + s • (dirT : ℝ × (Fin d → ℝ))).2 = z.2 := by simp [dirT]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : (T : WithBot ℝ) < ((z + s • (dirT : ℝ × (Fin d → ℝ))).1 : WithBot ℝ) := h1
    have h2' : 0 < (z + s • (dirT : ℝ × (Fin d → ℝ))).2 k := h2
    rw [e1, WithBot.coe_lt_coe] at h1'
    rw [e2] at h2'
    exact ⟨show ((T - s : ℝ) : WithBot ℝ) < (z.1 : WithBot ℝ) from
      WithBot.coe_lt_coe.2 (by linarith), h2'⟩
  · rintro ⟨h1, h2⟩
    have h1' : ((T - s : ℝ) : WithBot ℝ) < (z.1 : WithBot ℝ) := h1
    have h2' : 0 < z.2 k := h2
    rw [WithBot.coe_lt_coe] at h1'
    refine ⟨show (T : WithBot ℝ) < ((z + s • (dirT : ℝ × (Fin d → ℝ))).1 : WithBot ℝ) from ?_,
      show 0 < (z + s • (dirT : ℝ × (Fin d → ℝ))).2 k from ?_⟩
    · rw [e1, WithBot.coe_lt_coe]; linarith
    · rw [e2]; exact h2'

theorem add_dirT_mem_neumannCyl {k : Fin d} {T s : ℝ} (hs : 0 ≤ s) {z : ℝ × (Fin d → ℝ)}
    (hz : z ∈ neumannCyl k (T : WithBot ℝ)) :
    z + s • (dirT : ℝ × (Fin d → ℝ)) ∈ neumannCyl k (T : WithBot ℝ) := by
  have h1 : T < z.1 := mem_halfSpace_coe.1 hz.1
  refine ⟨mem_halfSpace_coe.2 ?_, ?_⟩
  · simp [dirT]; linarith
  · simpa [dirT] using hz.2

/-- **Continuity of time translations in `L_p(Q_T)`** (`s ↓ 0` along `s_j = 1/(j+1)`). -/
theorem tendsto_eLpNorm_translate_neumannCyl {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (k : Fin d)
    (T : ℝ) {f : ℝ × (Fin d → ℝ) → ℂ}
    (hf : MemLp f p (volume.restrict (neumannCyl k (T : WithBot ℝ)))) :
    Tendsto (fun j : ℕ => eLpNorm (fun z => f (z + (1 / ((j : ℝ) + 1)) • dirT) - f z) p
      (volume.restrict (neumannCyl k (T : WithBot ℝ)))) atTop (𝓝 0) := by
  set Q := neumannCyl k (T : WithBot ℝ)
  set F := Q.indicator f
  have hF : MemLp F p volume :=
    (memLp_indicator_iff_restrict
      (measurableSet_neumannCyl k (T : WithBot ℝ)).nullMeasurableSet).2 hf
  have h0 := hF.tendsto_eLpNorm_comp_add_sub hp1 hp
  have hs : Tendsto (fun j : ℕ => (1 / ((j : ℝ) + 1)) • (dirT : ℝ × (Fin d → ℝ))) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const
      (dirT : ℝ × (Fin d → ℝ))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h0.comp hs)
    (fun _ => bot_le) fun j => ?_
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hs' : (0 : ℝ) ≤ 1 / ((j : ℝ) + 1) := by positivity
  filter_upwards [ae_restrict_mem (measurableSet_neumannCyl k (T : WithBot ℝ))] with z hz
  have hz2 : z + (1 / ((j : ℝ) + 1)) • (dirT : ℝ × (Fin d → ℝ)) ∈ Q :=
    add_dirT_mem_neumannCyl hs' hz
  simp only [F, indicator_of_mem hz2, indicator_of_mem hz]

theorem w12pNorm_mono_measure {p : ℝ≥0∞} {Ω Ω' : Set (ℝ × (Fin d → ℝ))} (h : Ω' ⊆ Ω)
    (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) :
    w12pNorm p Ω' u ut ux uxx ≤ w12pNorm p Ω u ut ux uxx := by
  have hμ := Measure.restrict_mono h (le_refl (volume : Measure (ℝ × (Fin d → ℝ))))
  unfold w12pNorm
  gcongr

theorem w12pNorm_congr_ae {p : ℝ≥0∞} {Ω : Set (ℝ × (Fin d → ℝ))}
    {u ut u' ut' : ℝ × (Fin d → ℝ) → ℂ} {ux ux' : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx uxx' : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (h : ∀ᵐ z ∂volume.restrict Ω, u z = u' z ∧ ut z = ut' z ∧ (∀ i, ux i z = ux' i z) ∧
      ∀ i j, uxx i j z = uxx' i j z) :
    w12pNorm p Ω u ut ux uxx = w12pNorm p Ω u' ut' ux' uxx' := by
  unfold w12pNorm
  congr 1
  · congr 1
    · congr 1
      · exact eLpNorm_congr_ae (h.mono fun z hz => hz.1)
      · exact eLpNorm_congr_ae (h.mono fun z hz => hz.2.1)
    · exact Finset.sum_congr rfl fun i _ => eLpNorm_congr_ae (h.mono fun z hz => hz.2.2.1 i)
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      eLpNorm_congr_ae (h.mono fun z hz => hz.2.2.2 i j)

/-- **Smooth approximation in `W^{1,2}_p(Q_T)`**, `T ∈ ℝ`. -/
theorem hasSmoothW12pApprox_neumannCyl {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {k : Fin d}
    (T : ℝ) {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (neumannCyl k (T : WithBot ℝ)) u ut ux uxx) :
    HasSmoothW12pApprox p (neumannCyl k (T : WithBot ℝ)) u ut ux uxx := by
  set Q := neumannCyl k (T : WithBot ℝ)
  set s : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hs0 : ∀ j, 0 < s j := fun j => by positivity
  -- the translates converge
  have tr := fun {f : ℝ × (Fin d → ℝ) → ℂ} (hf : MemLp f p (volume.restrict Q)) =>
    tendsto_eLpNorm_translate_neumannCyl hp1 hp k T hf
  have hconv : Tendsto (fun j => w12pNorm p Q (fun z => u (z + s j • dirT) - u z)
      (fun z => ut (z + s j • dirT) - ut z) (fun i z => ux i (z + s j • dirT) - ux i z)
      (fun i l z => uxx i l (z + s j • dirT) - uxx i l z)) atTop (𝓝 0) := by
    unfold w12pNorm
    have h3 : Tendsto (fun j => ∑ i, eLpNorm (fun z => ux i (z + s j • dirT) - ux i z) p
        (volume.restrict Q)) atTop (𝓝 0) := by
      have := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) => tr (hu.2.2.1 i)
      rwa [Finset.sum_const_zero] at this
    have h4 : Tendsto (fun j => ∑ i, ∑ l, eLpNorm (fun z => uxx i l (z + s j • dirT) -
        uxx i l z) p (volume.restrict Q)) atTop (𝓝 0) := by
      have := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
        tendsto_finsetSum Finset.univ fun l (_ : l ∈ Finset.univ) => tr (hu.2.2.2.1 i l)
      simp only [Finset.sum_const_zero] at this
      exact this
    have := (((tr hu.1).add (tr hu.2.1)).add h3).add h4
    rw [add_zero, add_zero, add_zero] at this
    exact this
  -- for each `j`, the cut-off translate is in `W^{1,2}_p({x_k > 0})`
  have hcut : ∀ j, HasSmoothW12pApprox p Q (fun z => u (z + s j • dirT))
      (fun z => ut (z + s j • dirT)) (fun i z => ux i (z + s j • dirT))
      (fun i l z => uxx i l (z + s j • dirT)) := by
    intro j
    have hT := IsW12pSobolev.comp_add hu (s j • dirT)
    rw [preimage_add_dirT_neumannCyl] at hT
    have hε : 0 < s j / 3 := by have := hs0 j; positivity
    have hV := BoundaryStraightening.isW12pSobolev_tcut_halfCyl hε hT
    obtain ⟨φ, hφ, hφc⟩ := hasSmoothW12pApprox_halfCyl hp1 hp hV
    refine ⟨φ, hφ, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hφc
      (fun _ => bot_le) fun n => le_trans (le_of_eq (w12pNorm_congr_ae ?_))
        (w12pNorm_mono_measure (inter_subset_right : Q ⊆ BoundaryStraightening.halfCyl k) _ _ _ _)⟩
    filter_upwards [ae_restrict_mem (measurableSet_neumannCyl k (T : WithBot ℝ))] with z hz
    have hz' : z ∈ neumannCyl k (T : WithBot ℝ) := hz
    have hzT : T < z.1 := mem_halfSpace_coe.1 hz'.1
    have hz1 : T - s j < z.1 := by linarith [hs0 j]
    have hζ : timeCut (T - s j) (s j / 3) z.1 = 1 :=
      timeCut_of_ge hε (by linarith [hs0 j])
    have hζ' : timeCut' (T - s j) (s j / 3) z.1 = 0 :=
      timeCut'_of_gt hε (by linarith [hs0 j])
    simp only [Pi.sub_apply, Pi.add_apply, tcut_of_mem hz1, hζ, hζ', Complex.ofReal_one,
      Complex.ofReal_zero, one_mul, zero_mul, add_zero]
    exact ⟨trivial, trivial, fun i => trivial, fun i l => trivial⟩
  -- diagonal
  have happ : ∀ N : ℕ, ∃ φ : ℝ × (Fin d → ℝ) → ℂ,
      (ContDiff ℝ 2 φ ∧ ∃ R : ℝ, ∀ y, R < ‖y‖ → φ y = 0) ∧
      w12pNorm p Q (φ - u) (cDT φ - ut) (cDX φ - ux) (cDXX φ - uxx) ≤ ((N : ℝ≥0∞) + 1)⁻¹ := by
    intro N
    set ε : ℝ≥0∞ := ((N : ℝ≥0∞) + 1)⁻¹
    have hε : 0 < ε / 2 := ENNReal.half_pos (ENNReal.inv_ne_zero.2 (by simp))
    obtain ⟨j, hj⟩ := (ENNReal.tendsto_nhds_zero.1 hconv _ hε).exists
    obtain ⟨φ, hφ, hφc⟩ := hcut j
    obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.1 hφc _ hε).exists
    refine ⟨φ n, hφ n, ?_⟩
    calc _ ≤ w12pNorm p Q (φ n - fun z => u (z + s j • dirT))
          (cDT (φ n) - fun z => ut (z + s j • dirT)) (cDX (φ n) - fun i z => ux i (z + s j • dirT))
          (cDXX (φ n) - fun i l z => uxx i l (z + s j • dirT)) +
        w12pNorm p Q ((fun z => u (z + s j • dirT)) - u) ((fun z => ut (z + s j • dirT)) - ut)
          ((fun i z => ux i (z + s j • dirT)) - ux)
          ((fun i l z => uxx i l (z + s j • dirT)) - uxx) := w12pNorm_sub_le hp1 Q _ _ _ _ _ _ _ _
            _ _ _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add hn hj
      _ = ε := ENNReal.add_halves ε
  choose φ hφ hφ0 using happ
  have hl : Tendsto (fun N : ℕ => ((N : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using this
  exact ⟨φ, hφ, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun _ => bot_le) hφ0⟩

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## Time-dependent changes of variables on `Q_T` for finite `T`

Let `Ψ(t, x) = (t, Φ(t, x))` with `IsC11Family Φ DΦ Φt K L M H` and `Φ(t, ·)` preserving the sign
of `x_k`. Then `Ψ⁻¹(Q_T) = Q_T` for `Q_T = {t > T, x_k > 0}` and every `T ∈ [−∞, ∞)`
(`preimage_timeMap_neumannCyl`), and (`1 ≤ p < ∞`):

* `IsW12pSobolev.comp_timeMap_neumannCyl`: `u ∈ W^{1,2}_p(Q_T) ⇒ u ∘ Ψ ∈ W^{1,2}_p(Q_T)` with the
  chain-rule derivatives;
* `IsW01pZero.comp_timeMap_neumannCyl`: `W̊^{0,1}_p(Q_T)` is preserved;
* `IsLiftClassG.comp_timeMap_neumannCyl`: the class `G(Q_T)` is preserved.

These are the `Q_T` versions of `ChangeOfVariables.…comp_timeMap_halfCyl`; the smooth
approximation hypothesis of the chain rule is discharged by `hasSmoothW12pApprox_neumannCyl`
(finite `T`) and `hasSmoothW12pApprox_halfCyl` (`T = −∞`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Definition 2.2.1.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
open scoped ENNReal NNReal

variable {d : ℕ} {Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
  {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M H : ℝ}

theorem preimage_timeMap_neumannCyl {k : Fin d} (hΦk : ∀ t x, 0 < Φ t x k ↔ 0 < x k)
    (T : WithBot ℝ) : timeMap Φ ⁻¹' neumannCyl k T = neumannCyl k T := by
  ext z
  simp [neumannCyl, halfSpace, timeMap, hΦk]

theorem hasSmoothW12pApprox_neumannCyl_all {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {k : Fin d}
    (T : WithBot ℝ) {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (neumannCyl k T) u ut ux uxx) :
    HasSmoothW12pApprox p (neumannCyl k T) u ut ux uxx := by
  induction T using WithBot.recBotCoe with
  | bot =>
    rw [neumannCyl_bot] at hu ⊢
    exact hasSmoothW12pApprox_halfCyl hp1 hp hu
  | coe T => exact hasSmoothW12pApprox_neumannCyl hp1 hp T hu

/-- `W^{1,2}_p(Q_T)` is preserved, every `T`. -/
theorem IsW12pSobolev.comp_timeMap_neumannCyl {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {k : Fin d} {T : WithBot ℝ} {u ut : ℝ × (Fin d → ℝ) → ℂ}
    {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (neumannCyl k T) u ut ux uxx) (hfam : IsC11Family Φ DΦ Φt K L M H)
    (hΦk : ∀ t x, 0 < Φ t x k ↔ 0 < x k) :
    IsW12pSobolev p (neumannCyl k T) (fun z => u (timeMap Φ z)) (chainDTT ut ux Φ Φt)
      (chainDXT ux Φ DΦ) (chainDXXT ux uxx Φ DΦ) := by
  have h := ChangeOfVariables.IsW12pSobolev.comp_timeMap hp1 hp
    (measurableSet_neumannCyl k T) hu (hasSmoothW12pApprox_neumannCyl_all hp1 hp T hu) hfam
  rwa [preimage_timeMap_neumannCyl hΦk] at h

/-- `W̊^{0,1}_p(Q_T)` is preserved, every `T`. -/
theorem IsW01pZero.comp_timeMap_neumannCyl {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {k : Fin d}
    {T : WithBot ℝ} {h : ℝ × (Fin d → ℝ) → ℂ}
    (hh : ParabolicOblique.IsW01pZero p (neumannCyl k T) h)
    (hfam : IsC11Family Φ DΦ Φt K L M H) (hΦk : ∀ t x, 0 < Φ t x k ↔ 0 < x k) :
    ParabolicOblique.IsW01pZero p (neumannCyl k T) (fun z => h (timeMap Φ z)) := by
  have h1 := ChangeOfVariables.IsW01pZero.comp_timeMap hp1 hp (isOpen_neumannCyl k T) hh hfam
  rwa [preimage_timeMap_neumannCyl hΦk] at h1

/-- `G(Q_T)` is preserved, every `T`. -/
theorem IsLiftClassG.comp_timeMap_neumannCyl {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {k : Fin d}
    {T : WithBot ℝ} {g gt : ℝ × (Fin d → ℝ) → ℂ} {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hg : ParabolicOblique.IsLiftClassG p (neumannCyl k T) g gt gx)
    (hfam : IsC11Family Φ DΦ Φt K L M H) (hΦk : ∀ t x, 0 < Φ t x k ↔ 0 < x k) :
    ParabolicOblique.IsLiftClassG p (neumannCyl k T) (fun z => g (timeMap Φ z))
      (chainDTT gt gx Φ Φt) (chainDXT gx Φ DΦ) := by
  have h1 := ChangeOfVariables.IsLiftClassG.comp_timeMap hp1 hp
    (measurableSet_neumannCyl k T) hg hfam
  rwa [preimage_timeMap_neumannCyl hΦk] at h1

end ReactionDiffusionLib.ParabolicOblique.Assembly

end
