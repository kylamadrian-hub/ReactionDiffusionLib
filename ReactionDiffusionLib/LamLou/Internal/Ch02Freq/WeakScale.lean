/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicEmbedding.Defs.IsW21pSobolev
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Weak derivatives under a time dilation (internal)

For `κ > 0` the time dilation
`tscale κ : (x, s) ↦ (x, κ s)` of `ℝᴺ × ℝ` is a continuous linear equivalence that carries
Lebesgue measure to `κ⁻¹ •` Lebesgue measure (`measurePreserving_tscale`). Weak line derivatives
pass through such a linear change of variables (`hasWeakLineDerivOn_comp_clmEquiv`, the
line-derivative form of TauCeti's `HasWeakFDerivOn.comp_continuousLinearEquiv`, proved directly
from the definition), so a `W^{2,1}_p(Q)` tuple `(u, u_t, D_i u, D_{ij} u)` gives the
`W^{2,1}_p((tscale κ)⁻¹ Q)` tuple `(u ∘ tscale κ, κ u_t ∘ tscale κ, D_i u ∘ tscale κ,
D_{ij} u ∘ tscale κ)` (`isW21pSobolev_tscale`).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Freq

open MeasureTheory Set TopologicalSpace TauCeti ReactionDiffusionLib.ParabolicEmbedding
open scoped Distributions ENNReal

section General

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] [FiniteDimensional ℝ E'] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

omit [NormedSpace ℝ F] in
/-- Local integrability through a measure-preserving linear equivalence. -/
theorem locallyIntegrableOn_comp_clmEquiv {μ : Measure E} {ν : Measure E'} {U : Opens E}
    {V : Opens E'} {g : E' → F} (e : E ≃L[ℝ] E') (he : MeasurePreserving e μ ν)
    (hUV : MapsTo e U V) (hg : LocallyIntegrableOn g V ν) :
    LocallyIntegrableOn (fun x => g (e x)) U μ := by
  have hme : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  rw [locallyIntegrableOn_iff V.isOpen.isLocallyClosed] at hg
  rw [locallyIntegrableOn_iff U.isOpen.isLocallyClosed]
  intro k hk hkc
  have h1 := hg (e '' k) (image_subset_iff.2 fun x hx => hUV (hk hx))
    (hkc.image e.continuous)
  have h2 := (he.integrableOn_comp_preimage hme).2 h1
  rwa [e.injective.preimage_image] at h2

/-- **Weak line derivatives through a linear change of variables.** If `u` has weak derivative
`u'` in the direction `e w` on `V`, and `e` carries `μ` to `ν` and maps `U` into `V`, then
`u ∘ e` has weak derivative `u' ∘ e` in the direction `w` on `U`. -/
theorem hasWeakLineDerivOn_comp_clmEquiv {μ : Measure E} {ν : Measure E'} {U : Opens E}
    {V : Opens E'} {u u' : E' → F} {w : E} (e : E ≃L[ℝ] E') (he : MeasurePreserving e μ ν)
    (hUV : MapsTo e U V) (h : HasWeakLineDerivOn ν V u u' (e w)) :
    HasWeakLineDerivOn μ U (fun x => u (e x)) (fun x => u' (e x)) w := by
  obtain ⟨hcs, hui, hu'i, hint⟩ := hasWeakLineDerivOn_iff_testFunction.1 h
  have hme : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨hcs,
    locallyIntegrableOn_comp_clmEquiv e he hUV hui,
    locallyIntegrableOn_comp_clmEquiv e he hUV hu'i, fun φ => ?_⟩
  have hts : tsupport (fun y => φ (e.symm y)) ⊆ V := by
    have h1 : tsupport (fun y => φ (e.symm y)) = e.symm ⁻¹' tsupport φ :=
      tsupport_comp_eq_preimage (φ : E → ℝ) e.symm.toHomeomorph
    rw [h1]
    intro y hy
    have h2 := hUV (φ.tsupport_subset hy)
    simpa using h2
  let ψ : 𝓓(V, ℝ) := ⟨fun y => φ (e.symm y), φ.contDiff.comp e.symm.contDiff,
    φ.hasCompactSupport.comp_homeomorph e.symm.toHomeomorph, hts⟩
  have hψ : ∀ x, (ψ : E' → ℝ) (e x) = φ x := fun x => by
    change φ (e.symm (e x)) = φ x
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have hld : ∀ x, lineDeriv ℝ (ψ : E' → ℝ) (e x) (e w) = lineDeriv ℝ (φ : E → ℝ) x w :=
    fun x => by
      simp only [lineDeriv]
      congr 1
      funext t
      rw [← map_smul, ← map_add, hψ]
  have h1 : ∫ x, lineDeriv ℝ (φ : E → ℝ) x w • u (e x) ∂μ =
      ∫ y, lineDeriv ℝ (ψ : E' → ℝ) y (e w) • u y ∂ν := by
    rw [← he.integral_comp hme (fun y => lineDeriv ℝ (ψ : E' → ℝ) y (e w) • u y)]
    simp only [hld]
  have h2 : ∫ x, (φ : E → ℝ) x • u' (e x) ∂μ = ∫ y, (ψ : E' → ℝ) y • u' y ∂ν := by
    rw [← he.integral_comp hme (fun y => (ψ : E' → ℝ) y • u' y)]
    simp only [hψ]
  rw [h1, h2, hint ψ]

omit [BorelSpace E] [FiniteDimensional ℝ E] in
/-- Scaling the measure by a finite constant preserves weak line derivatives. -/
theorem hasWeakLineDerivOn_smul_measure {μ : Measure E} {V : Opens E} {u u' : E → F} {v : E}
    (h : HasWeakLineDerivOn μ V u u' v) {a : ℝ≥0∞} (hatop : a ≠ ∞) :
    HasWeakLineDerivOn (a • μ) V u u' v := by
  obtain ⟨hcs, hgi, hDi, hint⟩ := hasWeakLineDerivOn_iff_testFunction.1 h
  have hsmul {g : E → F} (hh : LocallyIntegrableOn g V μ) :
      LocallyIntegrableOn g V (a • μ) := fun x hx => by
    obtain ⟨t, ht, hti⟩ := hh x hx
    exact ⟨t, ht, by simpa [IntegrableOn] using hti.smul_measure hatop⟩
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨hcs, hsmul hgi, hsmul hDi, fun φ => ?_⟩
  rw [integral_smul_measure, integral_smul_measure, hint φ, smul_neg]

end General

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- The time dilation `(x, s) ↦ (x, κ s)`, `κ ≠ 0`. -/
@[expose] def tscale (κ : ℝ) (hκ : κ ≠ 0) : (E × ℝ) ≃L[ℝ] (E × ℝ) :=
  (ContinuousLinearEquiv.refl ℝ E).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 κ hκ))

@[simp] theorem tscale_apply (κ : ℝ) (hκ : κ ≠ 0) (X : E × ℝ) :
    tscale κ hκ X = (X.1, κ * X.2) := rfl

/-- `tscale κ` carries Lebesgue measure to `|κ|⁻¹ •` Lebesgue measure. -/
theorem measurePreserving_tscale (κ : ℝ) (hκ : κ ≠ 0) :
    MeasurePreserving (tscale (N := N) κ hκ) volume (ENNReal.ofReal |κ⁻¹| • volume) := by
  refine ⟨(tscale κ hκ).continuous.measurable, ?_⟩
  have h1 : (tscale (N := N) κ hκ : E × ℝ → E × ℝ) = Prod.map id (fun s => κ * s) := by
    funext X
    rfl
  rw [h1, Measure.volume_eq_prod, ← Measure.map_prod_map _ _ measurable_id
    (measurable_const_mul κ), Measure.map_id, Real.map_volume_mul_left hκ,
    Measure.prod_smul_right]

/-- **`W^{2,1}_p` under a time dilation**: `(u, u_t, D_i u, D_{ij} u)` on `Q` gives
`(u ∘ e, κ u_t ∘ e, D_i u ∘ e, D_{ij} u ∘ e)` on `e⁻¹ Q`, `e = tscale κ`. -/
theorem isW21pSobolev_tscale {p : ℝ} {Q : Set (E × ℝ)} (hQ : MeasurableSet Q) {κ : ℝ}
    (hκ : 0 < κ) {u ut : E × ℝ → ℂ} {ux : Fin N → E × ℝ → ℂ}
    {uxx : Fin N → Fin N → E × ℝ → ℂ} (h : IsW21pSobolev p Q u ut ux uxx) :
    IsW21pSobolev p (tscale κ hκ.ne' ⁻¹' Q) (fun X => u (tscale κ hκ.ne' X))
      (fun X => (κ : ℂ) * ut (tscale κ hκ.ne' X)) (fun i X => ux i (tscale κ hκ.ne' X))
      (fun i j X => uxx i j (tscale κ hκ.ne' X)) := by
  set e := tscale (N := N) κ hκ.ne' with he_def
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  set a : ℝ≥0∞ := ENNReal.ofReal |κ⁻¹| with ha_def
  have ha : a ≠ ∞ := ENNReal.ofReal_ne_top
  have he : MeasurePreserving e volume (a • volume) := measurePreserving_tscale κ hκ.ne'
  have heQ : MeasurePreserving e (volume.restrict (e ⁻¹' Q)) ((a • volume).restrict Q) :=
    he.restrict_preimage hQ
  have hmem : ∀ g : E × ℝ → ℂ, MemLp g (ENNReal.ofReal p) (volume.restrict Q) →
      MemLp (fun X => g (e X)) (ENNReal.ofReal p) (volume.restrict (e ⁻¹' Q)) := by
    intro g hg
    have hg' : MemLp g (ENNReal.ofReal p) ((a • volume).restrict Q) := by
      rw [Measure.restrict_smul]
      exact hg.smul_measure ha
    exact hg'.comp_measurePreserving heQ
  have hUV : MapsTo e (interior (e ⁻¹' Q)) (interior Q) := fun X hX => by
    have h0 : e.toHomeomorph ⁻¹' interior Q = interior (e.toHomeomorph ⁻¹' Q) :=
      e.toHomeomorph.preimage_interior Q
    have hX' : X ∈ e.toHomeomorph ⁻¹' interior Q := by
      rw [h0]
      exact hX
    exact hX'
  have hsp : ∀ i : Fin N, e (EuclideanSpace.single i 1, (0 : ℝ)) =
      (EuclideanSpace.single i 1, (0 : ℝ)) := fun i => by simp [he_def]
  have htm : e ((0 : E), (1 : ℝ)) = κ • ((0 : E), (1 : ℝ)) := by simp [he_def]
  refine ⟨hmem u h1, fun i => hmem _ (h2 i), fun i j => hmem _ (h3 i j),
    (hmem ut h4).const_mul (κ : ℂ), fun i => ?_, fun i j => ?_, ?_⟩
  · have hh := hasWeakLineDerivOn_smul_measure (h5 i) ha
    rw [← hsp i] at hh
    exact hasWeakLineDerivOn_comp_clmEquiv e he hUV hh
  · have hh := hasWeakLineDerivOn_smul_measure (h6 i j) ha
    rw [← hsp j] at hh
    exact hasWeakLineDerivOn_comp_clmEquiv e he hUV hh
  · have hh := hasWeakLineDerivOn_smul_measure (h7.smul_direction κ) ha
    rw [← htm] at hh
    have hh' := hasWeakLineDerivOn_comp_clmEquiv
      (U := ⟨interior (e ⁻¹' Q), isOpen_interior⟩) e he hUV hh
    have hfun : (fun X => (κ • ut) (e X)) = fun X => (κ : ℂ) * ut (e X) := by
      funext X
      simp [Complex.real_smul]
    rw [hfun] at hh'
    exact hh'

end ReactionDiffusionLib.LamLou.Internal.Ch02Freq

end
