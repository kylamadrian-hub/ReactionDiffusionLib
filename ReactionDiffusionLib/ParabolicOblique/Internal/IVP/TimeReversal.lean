/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.W12pBasic
public import ReactionDiffusionLib.ParabolicOblique.ParabolicCyl
public import ReactionDiffusionLib.ParabolicOblique.IsW01pZero
public import ReactionDiffusionLib.ParabolicOblique.IsLiftClassG
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Time reversal `(t, x) ↦ (−t, x)` in parabolic Sobolev spaces

The forward problem `u_t = Lu + f` is turned into Krylov's backward form `v_s + Lv = −f` by
`v(s, x) = u(−s, x)` (Krylov, GSM 96, Theorem 2.5.2: "obtained from Theorem 3.1 just by changing
`t` to `−t`"). With `ρ(t, x) = (−t, x)` (`timeRev`):

* `ρ` is a measure-preserving involution of `ℝ × ℝ^d`; `L_p` norms and a.e. statements transfer
  (`eLpNorm_comp_timeRev`, `memLp_comp_timeRev`, `ae_comp_timeRev`);
* `u ∈ W^{1,2}_p(Ω)` implies `u ∘ ρ ∈ W^{1,2}_p(ρ⁻¹Ω)` with `∂_t(u ∘ ρ) = −(∂_t u) ∘ ρ` and the
  spatial derivatives composed with `ρ` (`IsW12pSobolev.comp_timeRev`);
* the same for `W̊^{0,1}_p` (`IsW01pZero.comp_timeRev`) and the lift class `G`
  (`IsLiftClassG.comp_timeRev`, `∂_t(g ∘ ρ) = −(∂_t g) ∘ ρ`);
* `ρ⁻¹((T₀, T₁) × Ω) = (−T₁, −T₀) × Ω` (`preimage_timeRev_cylIoo`) and
  `ρ⁻¹((−∞, T₁) × Ω) = (−T₁, ∞) × Ω` (`preimage_timeRev_cylIio`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.IVP

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal

variable {d : ℕ}

/-- Time reversal `ρ(t, x) = (−t, x)`. -/
def timeRev (z : ℝ × (Fin d → ℝ)) : ℝ × (Fin d → ℝ) := (-z.1, z.2)

@[simp] theorem timeRev_fst (z : ℝ × (Fin d → ℝ)) : (timeRev z).1 = -z.1 := rfl

@[simp] theorem timeRev_snd (z : ℝ × (Fin d → ℝ)) : (timeRev z).2 = z.2 := rfl

@[simp] theorem timeRev_timeRev (z : ℝ × (Fin d → ℝ)) : timeRev (timeRev z) = z := by
  simp [timeRev]

/-- `ρ` as a continuous linear equivalence. -/
noncomputable def timeRevCLE : (ℝ × (Fin d → ℝ)) ≃L[ℝ] (ℝ × (Fin d → ℝ)) :=
  (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ (Fin d → ℝ))

@[simp] theorem timeRevCLE_apply (z : ℝ × (Fin d → ℝ)) : timeRevCLE z = timeRev z := rfl

theorem continuous_timeRev : Continuous (timeRev (d := d)) := timeRevCLE.continuous

theorem measurable_timeRev : Measurable (timeRev (d := d)) := continuous_timeRev.measurable

theorem measurableEmbedding_timeRev : MeasurableEmbedding (timeRev (d := d)) :=
  timeRevCLE.toHomeomorph.measurableEmbedding

theorem measurePreserving_timeRev :
    MeasurePreserving (timeRev (d := d)) volume volume := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
    (MeasurePreserving.id (volume : Measure (Fin d → ℝ)))
  exact h

theorem preimage_timeRev_preimage_timeRev (Ω : Set (ℝ × (Fin d → ℝ))) :
    timeRev ⁻¹' (timeRev ⁻¹' Ω) = Ω := by
  ext z
  simp

/-- `ρ` preserves `L_p` norms: `‖g ∘ ρ‖_{L_p(ρ⁻¹Ω)} = ‖g‖_{L_p(Ω)}`. -/
theorem eLpNorm_comp_timeRev (Ω : Set (ℝ × (Fin d → ℝ))) {E : Type*} [NormedAddCommGroup E]
    (g : ℝ × (Fin d → ℝ) → E) (p : ℝ≥0∞) :
    eLpNorm (fun z => g (timeRev z)) p (volume.restrict (timeRev ⁻¹' Ω)) =
      eLpNorm g p (volume.restrict Ω) := by
  have hp := measurePreserving_timeRev.restrict_preimage_emb measurableEmbedding_timeRev Ω
  rw [← hp.map_eq, measurableEmbedding_timeRev.eLpNorm_map_measure]
  rfl

theorem memLp_comp_timeRev {Ω : Set (ℝ × (Fin d → ℝ))} {E : Type*} [NormedAddCommGroup E]
    {g : ℝ × (Fin d → ℝ) → E} {p : ℝ≥0∞} (hg : MemLp g p (volume.restrict Ω)) :
    MemLp (fun z => g (timeRev z)) p (volume.restrict (timeRev ⁻¹' Ω)) := by
  have hp := measurePreserving_timeRev.restrict_preimage_emb measurableEmbedding_timeRev Ω
  exact hg.comp_measurePreserving hp

/-- A.e. statements transfer along `ρ`. -/
theorem ae_comp_timeRev {Ω : Set (ℝ × (Fin d → ℝ))} {P : ℝ × (Fin d → ℝ) → Prop}
    (h : ∀ᵐ z ∂(volume.restrict Ω), P z) :
    ∀ᵐ z ∂(volume.restrict (timeRev ⁻¹' Ω)), P (timeRev z) := by
  have hp := measurePreserving_timeRev.restrict_preimage_emb measurableEmbedding_timeRev Ω
  exact hp.quasiMeasurePreserving.ae h

theorem tendsto_comp_timeRev {Ω : Set (ℝ × (Fin d → ℝ))} {p : ℝ≥0∞}
    {f : ℕ → ℝ × (Fin d → ℝ) → ℂ} {F : ℝ × (Fin d → ℝ) → ℂ}
    (h : Tendsto (fun n => eLpNorm (f n - F) p (volume.restrict Ω)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm ((fun z => f n (timeRev z)) - fun z => F (timeRev z)) p
      (volume.restrict (timeRev ⁻¹' Ω))) atTop (𝓝 0) :=
  h.congr fun n => (eLpNorm_comp_timeRev Ω (f n - F) p).symm

theorem tendsto_neg_comp_timeRev {Ω : Set (ℝ × (Fin d → ℝ))} {p : ℝ≥0∞}
    {f : ℕ → ℝ × (Fin d → ℝ) → ℂ} {F : ℝ × (Fin d → ℝ) → ℂ}
    (h : Tendsto (fun n => eLpNorm (f n - F) p (volume.restrict Ω)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm ((fun z => -f n (timeRev z)) - fun z => -F (timeRev z)) p
      (volume.restrict (timeRev ⁻¹' Ω))) atTop (𝓝 0) := by
  refine (tendsto_comp_timeRev h).congr fun n => ?_
  rw [← eLpNorm_neg]
  congr 1
  ext z
  simp only [Pi.sub_apply, Pi.neg_apply]
  ring

/-! ### Classical classes -/

theorem closure_preimage_timeRev (Ω : Set (ℝ × (Fin d → ℝ))) :
    closure (timeRev ⁻¹' Ω) = timeRev ⁻¹' closure Ω :=
  (timeRevCLE.toHomeomorph.preimage_closure Ω).symm

theorem IsBddContExtendsToClosure.comp_timeRev {Ω : Set (ℝ × (Fin d → ℝ))}
    {g : ℝ × (Fin d → ℝ) → ℂ} (hg : IsBddContExtendsToClosure Ω g) :
    IsBddContExtendsToClosure (timeRev ⁻¹' Ω) (fun z => g (timeRev z)) := by
  obtain ⟨⟨C, hC⟩, hgc, G, hGc, hGe⟩ := hg
  refine ⟨⟨C, fun z hz => hC _ hz⟩, hgc.comp continuous_timeRev.continuousOn fun z hz => hz,
    fun z => G (timeRev z), ?_, fun z hz => hGe hz⟩
  rw [closure_preimage_timeRev]
  exact hGc.comp continuous_timeRev.continuousOn fun z hz => hz

theorem IsBddContExtendsToClosure.neg_comp_timeRev {Ω : Set (ℝ × (Fin d → ℝ))}
    {g : ℝ × (Fin d → ℝ) → ℂ} (hg : IsBddContExtendsToClosure Ω g) :
    IsBddContExtendsToClosure (timeRev ⁻¹' Ω) (fun z => -g (timeRev z)) := by
  have h := (IsBddContExtendsToClosure.comp_timeRev hg).const_smul (-1 : ℂ)
  convert h using 1
  ext z
  simp

/-- `C^{1,2}(Ω̄)` is preserved by `ρ`, with `∂_t(v ∘ ρ) = −(∂_t v) ∘ ρ`. -/
theorem IsC12BarWitness.comp_timeRev {Ω : Set (ℝ × (Fin d → ℝ))} {v vt : ℝ × (Fin d → ℝ) → ℂ}
    {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ} {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hv : IsC12BarWitness Ω v vt vx vxx) :
    IsC12BarWitness (timeRev ⁻¹' Ω) (fun z => v (timeRev z)) (fun z => -vt (timeRev z))
      (fun i z => vx i (timeRev z)) (fun i j z => vxx i j (timeRev z)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hv
  refine ⟨fun z hz => ?_, fun i z hz => h2 i _ hz, fun i j z hz => h3 i j _ hz,
    IsBddContExtendsToClosure.comp_timeRev h4, IsBddContExtendsToClosure.neg_comp_timeRev h5,
    fun i => IsBddContExtendsToClosure.comp_timeRev (h6 i),
    fun i j => IsBddContExtendsToClosure.comp_timeRev (h7 i j)⟩
  have h := HasDerivAt.scomp z.1 (h1 (timeRev z) hz) (hasDerivAt_neg z.1)
  have he : (-1 : ℝ) • vt (timeRev z) = -vt (timeRev z) := by simp
  rw [he] at h
  exact h

/-- **Time reversal in `W^{1,2}_p`**: `u ∘ ρ ∈ W^{1,2}_p(ρ⁻¹Ω)` with
`∂_t(u ∘ ρ) = −(∂_t u) ∘ ρ`, `D_i(u ∘ ρ) = (D_i u) ∘ ρ`, `D_jD_i(u ∘ ρ) = (D_jD_i u) ∘ ρ`. -/
theorem IsW12pSobolev.comp_timeRev {p : ℝ≥0∞} {Ω : Set (ℝ × (Fin d → ℝ))}
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hu : IsW12pSobolev p Ω u ut ux uxx) :
    IsW12pSobolev p (timeRev ⁻¹' Ω) (fun z => u (timeRev z)) (fun z => -ut (timeRev z))
      (fun i z => ux i (timeRev z)) (fun i j z => uxx i j (timeRev z)) := by
  obtain ⟨hu1, hu2, hu3, hu4, v, vt, vx, vxx, hv, hvL, hc1, hc2, hc3, hc4⟩ := hu
  exact ⟨memLp_comp_timeRev hu1, (memLp_comp_timeRev hu2).neg,
    fun i => memLp_comp_timeRev (hu3 i), fun i j => memLp_comp_timeRev (hu4 i j),
    fun n z => v n (timeRev z), fun n z => -vt n (timeRev z),
    fun n i z => vx n i (timeRev z), fun n i j z => vxx n i j (timeRev z),
    fun n => IsC12BarWitness.comp_timeRev (hv n),
    fun n => ⟨memLp_comp_timeRev (hvL n).1, (memLp_comp_timeRev (hvL n).2.1).neg,
      fun i => memLp_comp_timeRev ((hvL n).2.2.1 i),
      fun i j => memLp_comp_timeRev ((hvL n).2.2.2 i j)⟩,
    tendsto_comp_timeRev hc1, tendsto_neg_comp_timeRev hc2,
    fun i => tendsto_comp_timeRev (hc3 i), fun i j => tendsto_comp_timeRev (hc4 i j)⟩

/-! ### Smooth approximants: `W̊^{0,1}_p` and the lift class `G` -/

theorem contDiff_comp_timeRev {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => φ (timeRev z)) := by
  have hL : ContDiff ℝ (⊤ : ℕ∞) (timeRev (d := d)) :=
    timeRevCLE.toContinuousLinearMap.contDiff
  exact hφ.comp hL

theorem fderiv_comp_timeRev (φ : ℝ × (Fin d → ℝ) → ℂ) (z w : ℝ × (Fin d → ℝ)) :
    fderiv ℝ (fun y => φ (timeRev y)) z w = fderiv ℝ φ (timeRev z) (timeRev w) := by
  have h : (fun y => φ (timeRev y)) = φ ∘ timeRevCLE := rfl
  rw [h, timeRevCLE.comp_right_fderiv]
  rfl

theorem fderiv_comp_timeRev_dirX (φ : ℝ × (Fin d → ℝ) → ℂ) (z : ℝ × (Fin d → ℝ))
    (i : Fin d) :
    fderiv ℝ (fun y => φ (timeRev y)) z (0, Pi.single i 1) =
      fderiv ℝ φ (timeRev z) (0, Pi.single i 1) := by
  rw [fderiv_comp_timeRev]
  simp [timeRev]

theorem fderiv_comp_timeRev_dirT (φ : ℝ × (Fin d → ℝ) → ℂ) (z : ℝ × (Fin d → ℝ)) :
    fderiv ℝ (fun y => φ (timeRev y)) z (1, 0) = -fderiv ℝ φ (timeRev z) (1, 0) := by
  rw [fderiv_comp_timeRev, ← map_neg]
  simp [timeRev]

theorem tsupport_comp_timeRev (φ : ℝ × (Fin d → ℝ) → ℂ) :
    tsupport (fun z => φ (timeRev z)) = timeRev ⁻¹' tsupport φ :=
  tsupport_comp_eq_preimage φ timeRevCLE.toHomeomorph

/-- **Time reversal in `W̊^{0,1}_p`.** -/
theorem IsW01pZero.comp_timeRev {p : ℝ≥0∞} {Q : Set (ℝ × (Fin d → ℝ))}
    {h : ℝ × (Fin d → ℝ) → ℂ} (hh : IsW01pZero p Q h) :
    IsW01pZero p (timeRev ⁻¹' Q) (fun z => h (timeRev z)) := by
  obtain ⟨hL, hx, φ, hxL, hφ, hc, hcx⟩ := hh
  refine ⟨memLp_comp_timeRev hL, fun i z => hx i (timeRev z), fun n z => φ n (timeRev z),
    fun i => memLp_comp_timeRev (hxL i), fun n => ⟨contDiff_comp_timeRev (hφ n).1,
      (hφ n).2.1.comp_homeomorph timeRevCLE.toHomeomorph, ?_⟩,
    tendsto_comp_timeRev hc, fun i => ?_⟩
  · rw [tsupport_comp_timeRev]
    exact preimage_mono (hφ n).2.2
  · refine (tendsto_comp_timeRev (f := fun n z => fderiv ℝ (φ n) z (0, Pi.single i 1))
      (hcx i)).congr fun n => ?_
    congr 1
    ext z
    simp only [Pi.sub_apply]
    rw [fderiv_comp_timeRev_dirX]

/-- **Time reversal in the lift class `G`**, with `∂_t(g ∘ ρ) = −(∂_t g) ∘ ρ`. -/
theorem IsLiftClassG.comp_timeRev {p : ℝ≥0∞} {Q : Set (ℝ × (Fin d → ℝ))}
    {g gt : ℝ × (Fin d → ℝ) → ℂ} {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hg : IsLiftClassG p Q g gt gx) :
    IsLiftClassG p (timeRev ⁻¹' Q) (fun z => g (timeRev z)) (fun z => -gt (timeRev z))
      (fun i z => gx i (timeRev z)) := by
  obtain ⟨hL, htL, hxL, ψ, hψ, hc, hct, hcx⟩ := hg
  refine ⟨memLp_comp_timeRev hL, (memLp_comp_timeRev htL).neg,
    fun i => memLp_comp_timeRev (hxL i), fun n z => ψ n (timeRev z),
    fun n => contDiff_comp_timeRev (hψ n), tendsto_comp_timeRev hc, ?_, fun i => ?_⟩
  · refine (tendsto_neg_comp_timeRev (f := fun n z => fderiv ℝ (ψ n) z (1, 0))
      hct).congr fun n => ?_
    congr 1
    ext z
    simp only [Pi.sub_apply]
    rw [fderiv_comp_timeRev_dirT]
  · refine (tendsto_comp_timeRev (f := fun n z => fderiv ℝ (ψ n) z (0, Pi.single i 1))
      (hcx i)).congr fun n => ?_
    congr 1
    ext z
    simp only [Pi.sub_apply]
    rw [fderiv_comp_timeRev_dirX]

/-! ### Cylinders -/

/-- The finite cylinder `(T₀, T₁) × Ω`. -/
def cylIoo (Ω : Set (EuclideanSpace ℝ (Fin d))) (T₀ T₁ : ℝ) : Set (ℝ × (Fin d → ℝ)) :=
  parabolicCyl Ω (T₀ : WithBot ℝ) ∩ {z | z.1 < T₁}

/-- The cylinder `(−∞, T₁) × Ω`. -/
def cylIio (Ω : Set (EuclideanSpace ℝ (Fin d))) (T₁ : ℝ) : Set (ℝ × (Fin d → ℝ)) :=
  parabolicCyl Ω ⊥ ∩ {z | z.1 < T₁}

theorem mem_parabolicCyl_coe {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {z : ℝ × (Fin d → ℝ)} :
    z ∈ parabolicCyl Ω (T : WithBot ℝ) ↔ T < z.1 ∧ WithLp.toLp 2 z.2 ∈ Ω := by
  simp [parabolicCyl, halfSpace]

theorem mem_parabolicCyl_bot {Ω : Set (EuclideanSpace ℝ (Fin d))} {z : ℝ × (Fin d → ℝ)} :
    z ∈ parabolicCyl Ω ⊥ ↔ WithLp.toLp 2 z.2 ∈ Ω := by
  simp [parabolicCyl, halfSpace]

theorem mem_cylIoo {Ω : Set (EuclideanSpace ℝ (Fin d))} {T₀ T₁ : ℝ} {z : ℝ × (Fin d → ℝ)} :
    z ∈ cylIoo Ω T₀ T₁ ↔ T₀ < z.1 ∧ z.1 < T₁ ∧ WithLp.toLp 2 z.2 ∈ Ω := by
  simp only [cylIoo, mem_inter_iff, mem_parabolicCyl_coe, mem_ofPred_eq]
  tauto

theorem mem_cylIio {Ω : Set (EuclideanSpace ℝ (Fin d))} {T₁ : ℝ} {z : ℝ × (Fin d → ℝ)} :
    z ∈ cylIio Ω T₁ ↔ z.1 < T₁ ∧ WithLp.toLp 2 z.2 ∈ Ω := by
  simp only [cylIio, mem_inter_iff, mem_parabolicCyl_bot, mem_ofPred_eq]
  tauto

/-- `ρ⁻¹((T₀, T₁) × Ω) = (−T₁, −T₀) × Ω`. -/
theorem preimage_timeRev_cylIoo (Ω : Set (EuclideanSpace ℝ (Fin d))) (T₀ T₁ : ℝ) :
    timeRev ⁻¹' cylIoo Ω T₀ T₁ = cylIoo Ω (-T₁) (-T₀) := by
  ext z
  simp only [mem_preimage, mem_cylIoo, timeRev_fst, timeRev_snd]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, h3⟩

/-- `ρ⁻¹((−∞, T₁) × Ω) = (−T₁, ∞) × Ω`. -/
theorem preimage_timeRev_cylIio (Ω : Set (EuclideanSpace ℝ (Fin d))) (T₁ : ℝ) :
    timeRev ⁻¹' cylIio Ω T₁ = parabolicCyl Ω ((-T₁ : ℝ) : WithBot ℝ) := by
  ext z
  simp only [mem_preimage, mem_cylIio, mem_parabolicCyl_coe, timeRev_fst, timeRev_snd]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩

theorem cylIoo_subset_parabolicCyl (Ω : Set (EuclideanSpace ℝ (Fin d))) (T₀ T₁ : ℝ) :
    cylIoo Ω T₀ T₁ ⊆ parabolicCyl Ω (T₀ : WithBot ℝ) :=
  inter_subset_left

theorem cylIoo_subset_cylIio (Ω : Set (EuclideanSpace ℝ (Fin d))) (T₀ T₁ : ℝ) :
    cylIoo Ω T₀ T₁ ⊆ cylIio Ω T₁ := fun z hz => by
  rw [mem_cylIoo] at hz
  exact mem_cylIio.2 ⟨hz.2.1, hz.2.2⟩

end ReactionDiffusionLib.ParabolicOblique.IVP

end
