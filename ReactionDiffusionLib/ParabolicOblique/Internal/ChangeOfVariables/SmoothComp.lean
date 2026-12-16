/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.W2InftyApprox
public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.LpComp
public import Mathlib.Analysis.Calculus.Rademacher

/-!
# Chain rule for `φ ∘ Ψ`, `φ ∈ C_c²(ℝ^{d+1})`, `Ψ(t, x) = (t, Φ(x))` of class `C^{1,1}`

Let `Φ : ℝ^d → ℝ^d` have derivative `DΦ` everywhere, with `‖DΦ‖ ≤ M` and `DΦ` Lipschitz with
constant `K`, and let `Φ` be antilipschitz. For a real `C²` function `φ` vanishing outside a
ball, `g = φ ∘ Ψ` is in `W^{1,2}_p(Ω)` for every `Ω` and `1 ≤ p < ∞`
(`isW12pSobolev_comp_spaceMap_of_contDiff`), with

* `∂_t g = (∂_t φ) ∘ Ψ` (`compDT`),
* `D_i g = Dφ(Ψ)(0, DΦ e_i) = Σ_k (D_k φ ∘ Ψ) D_iΦ^k` (`compDX`),
* `D_j D_i g = D²φ(Ψ)((0, DΦ e_j), (0, DΦ e_i)) + Dφ(Ψ)(0, D²Φ(e_j, e_i))` (`compDXX`),

where `D²Φ = fderiv DΦ` exists almost everywhere (Rademacher's theorem) and is bounded by `K`.
Proof: `g` satisfies the hypotheses of `isW12pSobolev_of_lineLip` (all functions are
Lipschitz along the axes; `D_i g` has line derivative `D_j D_i g` wherever `DΦ` is
differentiable).

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Definition 2.2.1.
* See also L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*,
  revised ed., CRC Press, 2015.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables

open MeasureTheory Filter Topology Set Function ContinuousLinearMap Metric
  ReactionDiffusionLib.Krylov ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open scoped ENNReal NNReal

variable {d : ℕ}

/-- `∂_t (φ ∘ Ψ) = (∂_t φ) ∘ Ψ`. -/
noncomputable def compDT (φ : ℝ × (Fin d → ℝ) → ℝ) (Φ : (Fin d → ℝ) → Fin d → ℝ)
    (z : ℝ × (Fin d → ℝ)) : ℝ :=
  fderiv ℝ φ (spaceMap Φ z) dirT

/-- `D_i (φ ∘ Ψ) = Dφ(Ψ)(0, DΦ e_i)`. -/
noncomputable def compDX (φ : ℝ × (Fin d → ℝ) → ℝ) (Φ : (Fin d → ℝ) → Fin d → ℝ)
    (DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (i : Fin d)
    (z : ℝ × (Fin d → ℝ)) : ℝ :=
  fderiv ℝ φ (spaceMap Φ z) ((0 : ℝ), DΦ z.2 (Pi.single i 1))

/-- `D_j D_i (φ ∘ Ψ) = D²φ(Ψ)((0, DΦ e_j), (0, DΦ e_i)) + Dφ(Ψ)(0, D²Φ(e_j, e_i))`, with
`D²Φ = fderiv DΦ`. -/
noncomputable def compDXX (φ : ℝ × (Fin d → ℝ) → ℝ) (Φ : (Fin d → ℝ) → Fin d → ℝ)
    (DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (i j : Fin d)
    (z : ℝ × (Fin d → ℝ)) : ℝ :=
  fderiv ℝ (fderiv ℝ φ) (spaceMap Φ z) ((0 : ℝ), DΦ z.2 (Pi.single j 1))
      ((0 : ℝ), DΦ z.2 (Pi.single i 1)) +
    fderiv ℝ φ (spaceMap Φ z) ((0 : ℝ), fderiv ℝ DΦ z.2 (Pi.single j 1) (Pi.single i 1))

theorem norm_single_le (i : Fin d) : ‖(Pi.single i (1 : ℝ) : Fin d → ℝ)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun l => ?_
  by_cases hl : l = i
  · subst hl; simp
  · simp [hl]

theorem norm_zero_prod (v : Fin d → ℝ) : ‖(((0 : ℝ), v) : ℝ × (Fin d → ℝ))‖ = ‖v‖ := by
  rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]

theorem spaceMap_add_dirT (Φ : (Fin d → ℝ) → Fin d → ℝ) (z : ℝ × (Fin d → ℝ)) (h : ℝ) :
    spaceMap Φ (z + h • dirT) = spaceMap Φ z + h • dirT := by
  simp [spaceMap, dirT]

theorem spaceMap_add_dirX (Φ : (Fin d → ℝ) → Fin d → ℝ) (z : ℝ × (Fin d → ℝ)) (j : Fin d)
    (h : ℝ) : spaceMap Φ (z + h • dirX j) = (z.1, Φ (z.2 + h • Pi.single j 1)) := by
  simp [spaceMap, dirX]

theorem snd_add_dirX (z : ℝ × (Fin d → ℝ)) (j : Fin d) (h : ℝ) :
    (z + h • dirX j).2 = z.2 + h • Pi.single j 1 := by
  simp [dirX]

/-- A function vanishing outside a ball has vanishing derivative outside the ball. -/
theorem fderiv_eq_zero_of_far' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × (Fin d → ℝ) → F} {R : ℝ} (hf : ∀ y, R < ‖y‖ → f y = 0) {y : ℝ × (Fin d → ℝ)}
    (hy : R < ‖y‖) : fderiv ℝ f y = 0 := by
  have : f =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds hy] with w hw
    exact hf w hw
  rw [this.fderiv_eq]
  simp

/-- The line `h ↦ Φ(x + h e)` has derivative `DΦ(x) e` at `0`. -/
theorem hasDerivAt_line_Phi {Φ : (Fin d → ℝ) → Fin d → ℝ}
    {DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x)
    (x e : Fin d → ℝ) : HasDerivAt (fun h : ℝ => Φ (x + h • e)) (DΦ x e) 0 := by
  have hline : HasDerivAt (fun h : ℝ => x + h • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  exact (hΦ (x + (0 : ℝ) • e)).comp_hasDerivAt_of_eq 0 hline (by simp) |>.congr_deriv
    (by simp)

/-- **Chain rule for `φ ∘ Ψ`.** For `φ` real, `C²`, vanishing outside a ball, and
`Ψ = (t, Φ)` with `Φ` differentiable, `‖DΦ‖ ≤ M`, `DΦ` `K`-Lipschitz and `Φ` antilipschitz:
`φ ∘ Ψ ∈ W^{1,2}_p(Ω)` for every `Ω` (`1 ≤ p < ∞`), with the chain-rule derivatives. -/
theorem isW12pSobolev_comp_spaceMap_of_contDiff {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    (Ω : Set (ℝ × (Fin d → ℝ))) {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ) {R₀ : ℝ}
    (hφR : ∀ y, R₀ < ‖y‖ → φ y = 0) {Φ : (Fin d → ℝ) → Fin d → ℝ}
    {DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M : ℝ}
    (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x) (hDΦ : LipschitzWith K DΦ) (hM : ∀ x, ‖DΦ x‖ ≤ M)
    (hanti : AntilipschitzWith L Φ) :
    IsW12pSobolev p Ω (fun z => (φ (spaceMap Φ z) : ℂ)) (fun z => (compDT φ Φ z : ℂ))
      (fun i z => (compDX φ Φ DΦ i z : ℂ)) (fun i j z => (compDXX φ Φ DΦ i j z : ℂ)) := by
  have := isAddHaarMeasure_volume_prod (d := d)
  -- regularity and bounds for `φ`
  have hφd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφ1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (m := 1) (by norm_num)
  have hφ1d : Differentiable ℝ (fderiv ℝ φ) := hφ1.differentiable one_ne_zero
  have hφ2c : Continuous (fderiv ℝ (fderiv ℝ φ)) := hφ1.continuous_fderiv one_ne_zero
  have hcs : HasCompactSupport φ := HasCompactSupport.intro (isCompact_closedBall 0 R₀)
    fun z hz => hφR z (by rw [mem_closedBall, dist_zero_right, not_le] at hz; exact hz)
  obtain ⟨M₀, hM₀⟩ := hφd.continuous.bounded_above_of_compact_support hcs
  obtain ⟨M₁, hM₁⟩ := hφ1.continuous.bounded_above_of_compact_support (hcs.fderiv (𝕜 := ℝ))
  obtain ⟨M₂, hM₂⟩ := hφ2c.bounded_above_of_compact_support
    ((hcs.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ))
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0)
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hφlip : ∀ a b, |φ a - φ b| ≤ M₁ * ‖a - b‖ := fun a b => by
    rw [← Real.norm_eq_abs]
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hφd x)
      (fun x _ => hM₁ x) (mem_univ _) (mem_univ _)
  have hφ1lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M₂ * ‖a - b‖ := fun a b =>
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hφ1d x)
      (fun x _ => hM₂ x) (mem_univ _) (mem_univ _)
  have hΦlip : ∀ a b, ‖Φ a - Φ b‖ ≤ M * ‖a - b‖ := fun a b =>
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ => (hΦ x).differentiableAt)
      (fun x _ => by rw [(hΦ x).fderiv]; exact hM x) (mem_univ _) (mem_univ _)
  have hDΦc : Continuous DΦ := hDΦ.continuous
  have hΦc : Continuous Φ := continuous_iff_continuousAt.2 fun x => (hΦ x).continuousAt
  have hΨc : Continuous (spaceMap Φ) := continuous_fst.prodMk (hΦc.comp continuous_snd)
  have hD2b : ∀ x, ‖fderiv ℝ DΦ x‖ ≤ K := fun x => norm_fderiv_le_of_lipschitz ℝ hDΦ
  -- vectors
  have hV : ∀ x i, ‖(((0 : ℝ), DΦ x (Pi.single i 1)) : ℝ × (Fin d → ℝ))‖ ≤ M := fun x i => by
    rw [norm_zero_prod]
    exact ((DΦ x).le_opNorm _).trans ((mul_le_mul (hM x) (norm_single_le i) (norm_nonneg _)
      hM0).trans (le_of_eq (mul_one M)))
  have hW : ∀ x i j, ‖(((0 : ℝ), fderiv ℝ DΦ x (Pi.single j 1) (Pi.single i 1)) :
      ℝ × (Fin d → ℝ))‖ ≤ K := fun x i j => by
    rw [norm_zero_prod]
    refine ((fderiv ℝ DΦ x (Pi.single j 1)).le_opNorm _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) (norm_single_le i)).trans ?_
    exact ((fderiv ℝ DΦ x).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (norm_single_le j)).trans (hD2b x))
  -- the support
  set R : ℝ := max R₀ (L * (R₀ + ‖Φ 0‖)) with hR
  have hfar : ∀ z : ℝ × (Fin d → ℝ), R < ‖z‖ → R₀ < ‖spaceMap Φ z‖ := by
    intro z hz
    rw [Prod.norm_def] at hz
    rw [spaceMap, Prod.norm_def]
    rcases lt_max_iff.1 hz with h1 | h2
    · exact lt_max_of_lt_left ((le_max_left _ _).trans_lt h1)
    · refine lt_max_of_lt_right ?_
      by_contra hle
      rw [not_lt] at hle
      have h3 := hanti.le_mul_dist z.2 0
      rw [dist_zero_right, dist_eq_norm] at h3
      have h4 : ‖Φ z.2 - Φ 0‖ ≤ R₀ + ‖Φ 0‖ := (norm_sub_le _ _).trans (by linarith)
      have h5 : (L : ℝ) * ‖Φ z.2 - Φ 0‖ ≤ L * (R₀ + ‖Φ 0‖) :=
        mul_le_mul_of_nonneg_left h4 L.coe_nonneg
      have : ‖z.2‖ ≤ R := h3.trans (h5.trans (le_max_right _ _))
      linarith
  have hd1far : ∀ y, R₀ < ‖y‖ → fderiv ℝ φ y = 0 := fun y hy => fderiv_eq_zero_of_far' hφR hy
  have hd2far : ∀ y, R₀ < ‖y‖ → fderiv ℝ (fderiv ℝ φ) y = 0 := fun y hy =>
    fderiv_eq_zero_of_far' hd1far hy
  -- the a.e. differentiability of `DΦ` (Rademacher)
  have hrad : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), DifferentiableAt ℝ DΦ x :=
    hDΦ.ae_differentiableAt
  have hrad' : ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))), DifferentiableAt ℝ DΦ z.2 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae hrad
  -- the common bound
  set B : ℝ := max (max (max M₀ (M₁ * M)) (M₁ * max M 1)) (M₂ * M * M + M₁ * K) with hB_def
  have hB1 : M₀ ≤ B := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hB2 : M₁ * M ≤ B := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hB3 : M₁ * max M 1 ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hB4 : M₂ * M * M + M₁ * K ≤ B := le_max_right _ _
  have hB0 : 0 ≤ B := (mul_nonneg hM₁0 hM0).trans hB2
  have hM1' : M₁ ≤ B := (le_mul_of_one_le_right hM₁0 (le_max_right _ _)).trans hB3
  have happ : ∀ (A : ℝ × (Fin d → ℝ) →L[ℝ] ℝ) (v : ℝ × (Fin d → ℝ)) (c₁ c₂ : ℝ),
      ‖A‖ ≤ c₁ → ‖v‖ ≤ c₂ → 0 ≤ c₁ → |A v| ≤ c₁ * c₂ := fun A v c₁ c₂ hA hv hc₁ => by
    rw [← Real.norm_eq_abs]
    exact (A.le_opNorm v).trans (mul_le_mul hA hv (norm_nonneg _) hc₁)
  refine isW12pSobolev_of_lineLip hp1 hp Ω (B := B) (R := R) hB0
    (hφd.continuous.comp hΨc) (fun i => ?_) ?_ (fun i j => ?_) (fun z => ?_) (fun z => ?_)
    (fun i z => ?_) (fun i j z => ?_) (fun z hz => hφR _ (hfar z hz))
    (fun z hz => by simp [compDT, hd1far _ (hfar z hz)])
    (fun i z hz => by simp [compDX, hd1far _ (hfar z hz)])
    (fun i j z hz => by simp [compDXX, hd1far _ (hfar z hz), hd2far _ (hfar z hz)])
    (fun z h h' => ?_) (Eventually.of_forall fun z => ?_) (fun i z h h' => ?_)
    (fun i => Eventually.of_forall fun z => ?_) (fun i j z h h' => ?_) (fun i j => ?_)
  · -- continuity of `D_i g`
    exact (isBoundedBilinearMap_apply.continuous.comp
      ((hφ1.continuous.comp hΨc).prodMk (continuous_const.prodMk
        ((hDΦc.comp continuous_snd).clm_apply continuous_const))) :)
  · -- measurability of `∂_t g`
    exact ((hφ1.continuous.comp hΨc).clm_apply continuous_const).measurable
  · -- measurability of `D_j D_i g`
    have h1 : Measurable fun z : ℝ × (Fin d → ℝ) =>
        fderiv ℝ (fderiv ℝ φ) (spaceMap Φ z) ((0 : ℝ), DΦ z.2 (Pi.single j 1))
          ((0 : ℝ), DΦ z.2 (Pi.single i 1)) :=
      (((hφ2c.comp hΨc).clm_apply (continuous_const.prodMk
        ((hDΦc.comp continuous_snd).clm_apply continuous_const))).clm_apply
        (continuous_const.prodMk
          ((hDΦc.comp continuous_snd).clm_apply continuous_const))).measurable
    have hm2 : Measurable fun z : ℝ × (Fin d → ℝ) =>
        fderiv ℝ DΦ z.2 (Pi.single j 1) (Pi.single i 1) := by
      have hA : Measurable fun z : ℝ × (Fin d → ℝ) => fderiv ℝ DΦ z.2 :=
        (measurable_fderiv ℝ DΦ).comp measurable_snd
      have e1 : Measurable fun A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) =>
          A (Pi.single j 1) (Pi.single i 1) :=
        ((continuous_id.clm_apply continuous_const).clm_apply continuous_const).measurable
      exact e1.comp hA
    have h2 : Measurable fun z : ℝ × (Fin d → ℝ) => fderiv ℝ φ (spaceMap Φ z)
        ((0 : ℝ), fderiv ℝ DΦ z.2 (Pi.single j 1) (Pi.single i 1)) :=
      (isBoundedBilinearMap_apply.continuous.measurable).comp
        ((hφ1.continuous.comp hΨc).measurable.prodMk (measurable_const.prodMk hm2))
    exact h1.add h2
  · -- bound on `g`
    simpa [Real.norm_eq_abs] using (hM₀ (spaceMap Φ z)).trans hB1
  · -- bound on `∂_t g`
    refine (happ _ _ M₁ 1 (hM₁ _) norm_dirT_le hM₁0).trans ?_
    rw [mul_one]; exact hM1'
  · -- bound on `D_i g`
    exact (happ _ _ M₁ M (hM₁ _) (hV z.2 i) hM₁0).trans hB2
  · -- bound on `D_j D_i g`
    refine (abs_add_le _ _).trans ((add_le_add ?_ (happ _ _ M₁ K (hM₁ _) (hW z.2 i j) hM₁0)
      ).trans hB4)
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ (fderiv ℝ φ) (spaceMap Φ z) _).le_opNorm _).trans ?_
    refine mul_le_mul ?_ (hV z.2 i) (norm_nonneg _) (mul_nonneg hM₂0 hM0)
    exact ((fderiv ℝ (fderiv ℝ φ) (spaceMap Φ z)).le_opNorm _).trans
      (mul_le_mul (hM₂ _) (hV z.2 j) (norm_nonneg _) hM₂0)
  · -- `g` Lipschitz along `t`
    rw [spaceMap_add_dirT, spaceMap_add_dirT]
    refine (hφlip _ _).trans ?_
    rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) norm_dirT_le)
      hM₁0).trans ?_
    exact mul_le_mul_of_nonneg_right hM1' (abs_nonneg _)
  · -- `∂_t g`
    have h := hasDerivAt_line_of_differentiableAt (hφd (spaceMap Φ z)) dirT
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun h => ?_)
    simp only [spaceMap_add_dirT]
  · -- `g` Lipschitz along `e_i`
    rw [spaceMap_add_dirX, spaceMap_add_dirX]
    refine (hφlip _ _).trans ?_
    have e : (((z.1, Φ (z.2 + h • Pi.single i 1)) : ℝ × (Fin d → ℝ)) -
        (z.1, Φ (z.2 + h' • Pi.single i 1))) =
        ((0 : ℝ), Φ (z.2 + h • Pi.single i 1) - Φ (z.2 + h' • Pi.single i 1)) := by
      simp
    rw [e, norm_zero_prod]
    refine (mul_le_mul_of_nonneg_left (hΦlip _ _) hM₁0).trans ?_
    rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _)
      (norm_single_le i)) (mul_nonneg hM₁0 hM0)).trans ?_
    exact mul_le_mul_of_nonneg_right hB2 (abs_nonneg _)
  · -- `D_i g`
    have hc : HasDerivAt (fun h : ℝ => spaceMap Φ (z + h • dirX i))
        ((0 : ℝ), DΦ z.2 (Pi.single i 1)) 0 := by
      simp only [spaceMap_add_dirX]
      exact (hasDerivAt_const _ _).prodMk (hasDerivAt_line_Phi hΦ z.2 _)
    have h := (hφd (spaceMap Φ (z + (0 : ℝ) • dirX i))).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hc
    rw [zero_smul, add_zero] at h
    exact h
  · -- `D_i g` Lipschitz along `e_j`
    simp only [compDX, spaceMap_add_dirX, snd_add_dirX]
    set a := (((z.1, Φ (z.2 + h • Pi.single j 1))) : ℝ × (Fin d → ℝ))
    set a' := (((z.1, Φ (z.2 + h' • Pi.single j 1))) : ℝ × (Fin d → ℝ))
    set v := (((0 : ℝ), DΦ (z.2 + h • Pi.single j 1) (Pi.single i 1)) : ℝ × (Fin d → ℝ))
    set v' := (((0 : ℝ), DΦ (z.2 + h' • Pi.single j 1) (Pi.single i 1)) :
      ℝ × (Fin d → ℝ))
    have hsplit : fderiv ℝ φ a v - fderiv ℝ φ a' v' =
        (fderiv ℝ φ a - fderiv ℝ φ a') v + fderiv ℝ φ a' (v - v') := by
      simp only [sub_apply, map_sub]; ring
    have hhh : ‖(h - h') • (Pi.single j 1 : Fin d → ℝ)‖ ≤ |h - h'| := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (norm_single_le j)
    have haa : ‖a - a'‖ ≤ M * |h - h'| := by
      have e : a - a' = ((0 : ℝ), Φ (z.2 + h • Pi.single j 1) -
          Φ (z.2 + h' • Pi.single j 1)) := by simp [a, a']
      rw [e, norm_zero_prod]
      refine (hΦlip _ _).trans (mul_le_mul_of_nonneg_left ?_ hM0)
      rw [add_sub_add_left_eq_sub, ← sub_smul]
      exact hhh
    have hvv : ‖v - v'‖ ≤ K * |h - h'| := by
      have e : v - v' = ((0 : ℝ), (DΦ (z.2 + h • Pi.single j 1) -
          DΦ (z.2 + h' • Pi.single j 1)) (Pi.single i 1)) := by simp [v, v']
      rw [e, norm_zero_prod]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      refine (mul_le_of_le_one_right (norm_nonneg _) (norm_single_le i)).trans ?_
      refine (hDΦ.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
      rw [add_sub_add_left_eq_sub, ← sub_smul]
      exact hhh
    rw [hsplit, ← Real.norm_eq_abs]
    refine (norm_add_le _ _).trans ?_
    have t1 : ‖(fderiv ℝ φ a - fderiv ℝ φ a') v‖ ≤ M₂ * M * M * |h - h'| := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      refine (mul_le_mul ((hφ1lip a a').trans (mul_le_mul_of_nonneg_left haa hM₂0))
        (hV _ i) (norm_nonneg _) (mul_nonneg hM₂0 (mul_nonneg hM0 (abs_nonneg _)))).trans ?_
      exact le_of_eq (by ring)
    have t2 : ‖fderiv ℝ φ a' (v - v')‖ ≤ M₁ * K * |h - h'| := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      refine (mul_le_mul (hM₁ a') hvv (norm_nonneg _) hM₁0).trans (le_of_eq (by ring))
    refine (add_le_add t1 t2).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hB4 (abs_nonneg _)
  · -- `D_j D_i g`, wherever `DΦ` is differentiable
    filter_upwards [hrad'] with z hz
    simp only [compDX, spaceMap_add_dirX, snd_add_dirX]
    have hc : HasDerivAt (fun h : ℝ => (((z.1, Φ (z.2 + h • Pi.single j 1))) :
        ℝ × (Fin d → ℝ))) ((0 : ℝ), DΦ z.2 (Pi.single j 1)) 0 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_line_Phi hΦ z.2 _)
    have hA := (hφ1d (z.1, Φ (z.2 + (0 : ℝ) • Pi.single j 1))).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hc
    have hline : HasDerivAt (fun h : ℝ => z.2 + h • (Pi.single j 1 : Fin d → ℝ))
        (Pi.single j 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j 1 : Fin d → ℝ)).const_add
        z.2
    have hD : HasDerivAt (fun h : ℝ => DΦ (z.2 + h • Pi.single j 1))
        (fderiv ℝ DΦ z.2 (Pi.single j 1)) 0 :=
      (hz.hasFDerivAt).comp_hasDerivAt_of_eq 0 hline (by simp)
    have hv : HasDerivAt (fun h : ℝ => (((0 : ℝ), DΦ (z.2 + h • Pi.single j 1)
        (Pi.single i 1)) : ℝ × (Fin d → ℝ)))
        ((0 : ℝ), fderiv ℝ DΦ z.2 (Pi.single j 1) (Pi.single i 1)) 0 := by
      refine (hasDerivAt_const _ _).prodMk ?_
      simpa using hD.clm_apply (hasDerivAt_const (0 : ℝ) (Pi.single i 1 : Fin d → ℝ))
    have h := hA.clm_apply hv
    simp only [zero_smul, add_zero] at h
    refine h.congr_deriv ?_
    simp only [Function.comp_apply, zero_smul, add_zero]
    rfl

end ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
