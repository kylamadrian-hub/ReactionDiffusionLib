/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.LineDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import TauCeti.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.Fourier.Continuous

/-!
# The Fourier transform in `x ∈ ℝ^d` (Krylov, proof of Lemma 2.1.1, p. 47)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96, proof of
Lemma 2.1.1 (p. 47): "we use the Fourier transform with respect to `x`. [...] Integrating with
respect to `ξ` and using Parseval's identity".

On `ℝ^d = Fin d → ℝ` (the carrier of the definitions of Chapter 2) the Fourier transform
`fourierX g ξ = ∫ g(x) e^{-2πi x·ξ} dx` is introduced, with:
* Parseval's identity for continuous compactly supported `g`, transferred from Mathlib's Fourier
  transform on `EuclideanSpace ℝ (Fin d)` and TauCeti's Plancherel theorem on `L¹ ∩ L²`
  (`MeasureTheory.Integrable.eLpNorm_fourier_two_eq`);
* the symbol of a partial derivative, `fourierX (D_k g) ξ = 2πi ξ_k fourierX g ξ`, for `g`
  with compact support and a continuous derivative along the `k`-th coordinate lines.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Topology Set Complex
open scoped ENNReal FourierTransform Real

variable {d : ℕ}

/-- The phase `x ↦ e^{-2πi x·ξ}` on `ℝ^d`. -/
noncomputable def fourierPhase (ξ x : Fin d → ℝ) : ℂ :=
  cexp (-(2 * π * I) * ((∑ j, x j * ξ j : ℝ) : ℂ))

/-- The Fourier transform in `x ∈ ℝ^d`: `fourierX g ξ = ∫ g(x) e^{-2πi x·ξ} dx`. -/
noncomputable def fourierX (g : (Fin d → ℝ) → ℂ) (ξ : Fin d → ℝ) : ℂ :=
  ∫ x, g x * fourierPhase ξ x

theorem continuous_fourierPhase (ξ : Fin d → ℝ) : Continuous (fourierPhase ξ) := by
  unfold fourierPhase
  fun_prop

theorem norm_fourierPhase (ξ x : Fin d → ℝ) : ‖fourierPhase ξ x‖ = 1 := by
  rw [fourierPhase, norm_exp]
  simp

theorem hasDerivAt_fourierPhase (ξ x : Fin d → ℝ) (k : Fin d) :
    HasDerivAt (fun s : ℝ => fourierPhase ξ (x + s • (Pi.single k 1 : Fin d → ℝ)))
      (fourierPhase ξ x * (-(2 * π * I) * (ξ k : ℂ))) 0 := by
  have hsum : ∀ s : ℝ, (∑ j, (x + s • (Pi.single k 1 : Fin d → ℝ)) j * ξ j) =
      (∑ j, x j * ξ j) + s * ξ k := by
    intro s
    simp [add_mul, Finset.sum_add_distrib, Pi.single_apply]
  have h1 : HasDerivAt (fun s : ℝ => -(2 * π * I) * (((∑ j, x j * ξ j : ℝ) : ℂ) + s * ξ k))
      (-(2 * π * I) * (ξ k : ℂ)) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (ξ k : ℂ)).const_add
      ((∑ j, x j * ξ j : ℝ) : ℂ)).const_mul (-(2 * π * I))
  have h2 := h1.cexp
  convert h2 using 1
  · funext s
    simp only [fourierPhase, hsum]
    push_cast
    ring_nf
  · simp [fourierPhase]

/-- If `F` vanishes on an open set `U ∋ x`, its derivative along a line through `x` is zero. -/
theorem hasDerivAt_line_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℂ} {c : ℂ} {x e : E} {U : Set E} (hU : IsOpen U) (hx : x ∈ U)
    (hFU : ∀ y ∈ U, F y = 0) (h : HasDerivAt (fun s : ℝ => F (x + s • e)) c 0) : c = 0 := by
  have hc : Continuous fun s : ℝ => x + s • e := by fun_prop
  have hev : (fun s : ℝ => F (x + s • e)) =ᶠ[𝓝 0] fun _ => 0 := by
    have : (fun s : ℝ => x + s • e) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
      hc.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hx)
    filter_upwards [this] with s hs
    exact hFU _ hs
  exact h.unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq hev)

/-- **The symbol of a partial derivative.** If `g` vanishes outside a compact set and has the
continuous derivative `g'` along the `k`-th coordinate lines, then
`fourierX g' ξ = 2πi ξ_k fourierX g ξ`. -/
theorem fourierX_lineDeriv {g g' : (Fin d → ℝ) → ℂ} {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    (hgK : ∀ x ∉ K, g x = 0) (k : Fin d)
    (hg : ∀ x, HasDerivAt (fun s : ℝ => g (x + s • (Pi.single k 1 : Fin d → ℝ))) (g' x) 0)
    (hgc : Continuous g) (hg'c : Continuous g') (ξ : Fin d → ℝ) :
    fourierX g' ξ = (2 * π * I * ξ k) * fourierX g ξ := by
  have hg'K : ∀ x ∉ K, g' x = 0 := fun x hx =>
    hasDerivAt_line_eq_zero hK.isClosed.isOpen_compl hx (fun y hy => hgK y hy) (hg x)
  have h := integral_lineDeriv_mul_eq_neg volume isOpen_univ hK (subset_univ K)
    (fun x _ => hg x) (fun x _ => hasDerivAt_fourierPhase ξ x k) hgc.continuousOn
    hg'c.continuousOn (continuous_fourierPhase ξ).continuousOn
    ((continuous_fourierPhase ξ).mul continuous_const).continuousOn
    (fun x hx => by simp [hgK x hx, hg'K x hx])
  simp only [Measure.restrict_univ] at h
  rw [fourierX, h, fourierX, ← integral_const_mul, ← integral_neg]
  congr 1
  funext x
  ring

/-- The Fourier transform on `ℝ^d` is Mathlib's Fourier transform on `EuclideanSpace ℝ (Fin d)`
of the transported function. -/
theorem fourierX_eq_fourier (g : (Fin d → ℝ) → ℂ) (ξ : Fin d → ℝ) :
    fourierX g ξ =
      𝓕 (fun y : EuclideanSpace ℝ (Fin d) => g (WithLp.ofLp y)) (WithLp.toLp 2 ξ) := by
  rw [Real.fourier_eq, ← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  unfold fourierX
  congr 1
  funext x
  simp only [fourierPhase, Circle.smul_def,
    Real.fourierChar_apply, PiLp.inner_apply, smul_eq_mul]
  rw [mul_comm]
  congr 2
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
  ring_nf
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Parseval's identity** for continuous compactly supported functions on `ℝ^d`. -/
theorem eLpNorm_fourierX {g : (Fin d → ℝ) → ℂ} (hg : Continuous g) (hgs : HasCompactSupport g) :
    eLpNorm (fourierX g) 2 volume = eLpNorm g 2 volume := by
  set G : EuclideanSpace ℝ (Fin d) → ℂ := fun y => g (WithLp.ofLp y)
  have hpres := PiLp.volume_preserving_ofLp (Fin d)
  have hpres' := PiLp.volume_preserving_toLp (Fin d)
  have hGi : Integrable G :=
    memLp_one_iff_integrable.1 ((hg.memLp_of_hasCompactSupport hgs).comp_measurePreserving hpres)
  have hG2 : MemLp G 2 := (hg.memLp_of_hasCompactSupport hgs).comp_measurePreserving hpres
  have hfx : fourierX g = 𝓕 G ∘ WithLp.toLp 2 := funext fun ξ => fourierX_eq_fourier g ξ
  rw [hfx, eLpNorm_comp_measurePreserving hGi.continuous_fourier.aestronglyMeasurable hpres',
    hGi.eLpNorm_fourier_two_eq hG2]
  exact eLpNorm_comp_measurePreserving hg.aestronglyMeasurable hpres

/-- `‖f‖_{L_2}² = ∫ |f|²`. -/
theorem eLpNorm_two_sq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {f : α → E}
    (hf : AEStronglyMeasurable f μ) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf
  simpa [ENNReal.rpow_two] using h

/-- The Fourier transform of a continuous compactly supported function is continuous. -/
theorem continuous_fourierX {g : (Fin d → ℝ) → ℂ} (hg : Continuous g) (hgs : HasCompactSupport g) :
    Continuous (fourierX g) := by
  have hGi : Integrable (fun y : EuclideanSpace ℝ (Fin d) => g (WithLp.ofLp y)) :=
    memLp_one_iff_integrable.1 ((hg.memLp_of_hasCompactSupport hgs).comp_measurePreserving
      (PiLp.volume_preserving_ofLp (Fin d)))
  have hfx : fourierX g = 𝓕 (fun y : EuclideanSpace ℝ (Fin d) => g (WithLp.ofLp y)) ∘
      WithLp.toLp 2 := funext fun ξ => fourierX_eq_fourier g ξ
  rw [hfx]
  exact hGi.continuous_fourier.comp (PiLp.continuous_toLp 2 _)

/-- **Parseval's identity**, squared form: `∫ |fourierX g|² = ∫ |g|²`. -/
theorem lintegral_fourierX_sq {g : (Fin d → ℝ) → ℂ} (hg : Continuous g)
    (hgs : HasCompactSupport g) :
    ∫⁻ ξ, ‖fourierX g ξ‖ₑ ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 := by
  rw [← eLpNorm_two_sq (continuous_fourierX hg hgs).aestronglyMeasurable,
    ← eLpNorm_two_sq hg.aestronglyMeasurable, eLpNorm_fourierX hg hgs]

theorem continuous_fourierPhase_left (x : Fin d → ℝ) : Continuous fun ξ => fourierPhase ξ x := by
  unfold fourierPhase
  fun_prop

end ReactionDiffusionLib.Krylov

end
