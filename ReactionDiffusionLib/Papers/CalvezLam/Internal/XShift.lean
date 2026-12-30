/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.Internal.Confinement
public import ReactionDiffusionLib.Papers.CalvezLam.SatisfiesL4
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Translating a curve in space: the role of (L4)

Calvez–Lam (arXiv:1809.05317v1), (L4) (p. 4): "`|dₓL(I, x, v)| ≤ α_K + β_K L(I, x, v)`".
Integrating this differential inequality along a segment gives

* `add_div_le_exp_mul_add_div`: `L(I, x + h, v) + α/β ≤ e^{β|h|} (L(I, x, v) + α/β)`;
* `sub_le_norm_mul`: `L(I, x + h, v) − L(I, x, v) ≤ |h| β e^{β H₀} (L(I, x, v) + α/β)` for
  `|h| ≤ H₀`;
* `integral_shift_le`: the action of the translated curve `γ + h` exceeds that of `γ` by at most
  `|h| β e^{β H₀} (∫₀ᵗ L(I, γ, γ̇) + (α/β) t)`;
* `exists_toReal_variationalSolution_le_add_mul`: hence `V(t, ·)` is Lipschitz on every ball,
  uniformly in `t ∈ [0, T)` (the space half of "`V ∈ W^{1,∞}_loc`").

No minimising curve is used.
-/

public section

namespace CalvezLam.Internal

open MeasureTheory Set Filter

variable {d : ℕ}

/-- The space `ℝᵈ`, for the section variable `d`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `d)))

variable {L : ℝ → 𝔼 → 𝔼 → ℝ} {I : ℝ → ℝ} {g : 𝔼 → ℝ} {T t : ℝ}

/-! ### The pointwise estimate -/

/-- Gronwall form of (L4): `L(i, x + h, v) + α/β ≤ e^{β|h|} (L(i, x, v) + α/β)` when the segment
`[x, x + h]` lies in the ball where (L4) holds. -/
theorem add_div_le_exp_mul_add_div {i α β K : ℝ} {x h v : 𝔼}
    (hd : Differentiable ℝ (fun y ↦ L i y v))
    (hL4 : ∀ y ∈ Metric.ball (0 : 𝔼) K, ‖fderiv ℝ (fun y ↦ L i y v) y‖ ≤ α + β * L i y v)
    (hβ : 0 < β) (hseg : ∀ θ ∈ Icc (0 : ℝ) 1, x + θ • h ∈ Metric.ball (0 : 𝔼) K) :
    L i (x + h) v + α / β ≤ Real.exp (β * ‖h‖) * (L i x v + α / β) := by
  set u : ℝ → ℝ := fun θ ↦ L i (x + θ • h) v + α / β with hu
  have hu' : ∀ θ, HasDerivAt u (fderiv ℝ (fun y ↦ L i y v) (x + θ • h) h) θ := fun θ ↦ by
    have h1 : HasDerivAt (fun θ : ℝ ↦ x + θ • h) h θ := by
      simpa using ((hasDerivAt_id θ).smul_const h).const_add x
    exact ((hd (x + θ • h)).hasFDerivAt.comp_hasDerivAt θ h1).add_const (α / β)
  set w : ℝ → ℝ := fun θ ↦ u θ * Real.exp (-(β * ‖h‖) * θ) with hw
  have hw' : ∀ θ, HasDerivAt w (fderiv ℝ (fun y ↦ L i y v) (x + θ • h) h *
      Real.exp (-(β * ‖h‖) * θ) + u θ * (Real.exp (-(β * ‖h‖) * θ) * (-(β * ‖h‖)))) θ :=
    fun θ ↦ (hu' θ).mul (by simpa using ((hasDerivAt_id θ).const_mul (-(β * ‖h‖))).exp)
  have hanti : AntitoneOn w (Icc 0 1) := antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    (fun θ _ ↦ (hw' θ).continuousAt.continuousWithinAt)
    (fun θ _ ↦ (hw' θ).differentiableAt.differentiableWithinAt) fun θ hθ ↦ by
      rw [interior_Icc] at hθ
      rw [(hw' θ).deriv]
      have hmem := hseg θ ⟨hθ.1.le, hθ.2.le⟩
      have h1 : fderiv ℝ (fun y ↦ L i y v) (x + θ • h) h ≤ β * ‖h‖ * u θ := by
        have h2 := (fderiv ℝ (fun y ↦ L i y v) (x + θ • h)).le_opNorm h
        rw [Real.norm_eq_abs] at h2
        have h3 := mul_le_mul_of_nonneg_right (hL4 _ hmem) (norm_nonneg h)
        have h4 : (α + β * L i (x + θ • h) v) * ‖h‖ = β * ‖h‖ * u θ := by
          simp only [hu]
          field_simp
          ring
        linarith [le_abs_self (fderiv ℝ (fun y ↦ L i y v) (x + θ • h) h)]
      have h5 : fderiv ℝ (fun y ↦ L i y v) (x + θ • h) h * Real.exp (-(β * ‖h‖) * θ) +
          u θ * (Real.exp (-(β * ‖h‖) * θ) * (-(β * ‖h‖))) =
          -(Real.exp (-(β * ‖h‖) * θ) *
            (β * ‖h‖ * u θ - fderiv ℝ (fun y ↦ L i y v) (x + θ • h) h)) := by ring
      rw [h5]
      exact neg_nonpos.mpr (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr h1))
  have h01 := hanti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [hw, hu, one_smul, zero_smul, add_zero, mul_one, mul_zero, Real.exp_zero] at h01
  have h4 : Real.exp (β * ‖h‖) * Real.exp (-(β * ‖h‖)) = 1 := by
    rw [← Real.exp_add]
    simp
  have h6 := mul_le_mul_of_nonneg_left h01 (Real.exp_pos (β * ‖h‖)).le
  refine le_of_eq_of_le ?_ h6
  linear_combination (-(L i (x + h) v + α / β)) * h4

/-- (L4) along a segment, in difference form. -/
theorem sub_le_norm_mul {i α β K H₀ : ℝ} {x h v : 𝔼}
    (hd : Differentiable ℝ (fun y ↦ L i y v))
    (hL4 : ∀ y ∈ Metric.ball (0 : 𝔼) K, ‖fderiv ℝ (fun y ↦ L i y v) y‖ ≤ α + β * L i y v)
    (hβ : 0 < β) (hseg : ∀ θ ∈ Icc (0 : ℝ) 1, x + θ • h ∈ Metric.ball (0 : 𝔼) K)
    (hH : ‖h‖ ≤ H₀) :
    L i (x + h) v - L i x v ≤ ‖h‖ * (β * Real.exp (β * H₀) * (L i x v + α / β)) := by
  have h0 : 0 ≤ L i x v + α / β := by
    have h1 := (norm_nonneg _).trans (hL4 x (by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩))
    have h2 : L i x v + α / β = (α + β * L i x v) / β := by
      field_simp
      ring
    rw [h2]
    positivity
  have h1 := add_div_le_exp_mul_add_div hd hL4 hβ hseg
  have ha : 0 ≤ β * ‖h‖ := by positivity
  have h2 : Real.exp (β * ‖h‖) - 1 ≤ β * ‖h‖ * Real.exp (β * ‖h‖) := by
    have h3 := Real.add_one_le_exp (-(β * ‖h‖))
    have h4 : Real.exp (β * ‖h‖) * Real.exp (-(β * ‖h‖)) = 1 := by
      rw [← Real.exp_add]
      simp
    nlinarith [Real.exp_pos (β * ‖h‖)]
  have h3 : Real.exp (β * ‖h‖) ≤ Real.exp (β * H₀) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hH hβ.le)
  have h4 : β * ‖h‖ * Real.exp (β * ‖h‖) ≤ β * ‖h‖ * Real.exp (β * H₀) :=
    mul_le_mul_of_nonneg_left h3 ha
  have h5 := mul_le_mul_of_nonneg_right (h2.trans h4) h0
  linarith

/-! ### Translated curves -/

/-- The action integrand of the translated curve `γ + h` is integrable, and its integral exceeds
that of `γ` by at most `|h| β e^{β H₀} (∫₀ᵗ L(I, γ, γ̇) + (α/β) t)`. -/
theorem integral_shift_le (hL : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ L z.1 z.2.1 z.2.2))
    (hLx : ∀ i v, Differentiable ℝ (fun y ↦ L i y v)) (hI : BoundedVariationOn I (Ioo 0 T))
    {J CΘ α β K' H₀ : ℝ} (hIJ : ∀ s ∈ Ioo 0 T, I s ∈ Ioo (-J) J)
    (hlow : ∀ i ∈ Ioo (-J) J, ∀ x v : 𝔼, -CΘ ≤ L i x v) (hβ : 0 < β)
    (hL4 : ∀ i ∈ Ioo (-J) J, ∀ y ∈ Metric.ball (0 : 𝔼) (K' + H₀ + 1), ∀ v : 𝔼,
      ‖fderiv ℝ (fun y ↦ L i y v) y‖ ≤ α + β * L i y v)
    (ht : t ∈ Ico 0 T) {γ : ℝ → 𝔼} (hγ : AbsolutelyContinuousOnInterval γ 0 t)
    (hint : IntervalIntegrable (fun s ↦ L (I s) (γ s) (deriv γ s)) volume 0 t)
    (hK' : ∀ r ∈ Icc 0 t, ‖γ r‖ ≤ K') {h : 𝔼} (hh : ‖h‖ ≤ H₀) :
    IntervalIntegrable (fun s ↦ L (I s) (γ s + h) (deriv γ s)) volume 0 t ∧
      (∫ s in (0 : ℝ)..t, L (I s) (γ s + h) (deriv γ s)) ≤
        (∫ s in (0 : ℝ)..t, L (I s) (γ s) (deriv γ s)) + ‖h‖ * (β * Real.exp (β * H₀) *
          ((∫ s in (0 : ℝ)..t, L (I s) (γ s) (deriv γ s)) + α / β * t)) := by
  set c : ℝ := ‖h‖ * (β * Real.exp (β * H₀)) with hc
  have hsub : Ioc 0 t ⊆ Ioo 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hpt : ∀ s ∈ Ioc 0 t, L (I s) (γ s + h) (deriv γ s) ≤
      L (I s) (γ s) (deriv γ s) + c * (L (I s) (γ s) (deriv γ s) + α / β) := fun s hs ↦ by
    have h1 := sub_le_norm_mul (hLx (I s) (deriv γ s))
      (fun y hy ↦ hL4 (I s) (hIJ s (hsub hs)) y hy (deriv γ s)) hβ (x := γ s) (h := h)
      (fun θ hθ ↦ by
        rw [mem_ball_zero_iff]
        have h2 : ‖θ • h‖ ≤ H₀ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
          exact (mul_le_of_le_one_left (norm_nonneg h) hθ.2).trans hh
        linarith [norm_add_le (γ s) (θ • h), hK' s ⟨hs.1.le, hs.2⟩]) hh
    rw [hc]
    linarith
  have hF : IntervalIntegrable (fun s ↦ L (I s) (γ s) (deriv γ s) +
      c * (L (I s) (γ s) (deriv γ s) + α / β)) volume 0 t :=
    hint.add ((hint.add intervalIntegrable_const).const_mul c)
  have hmeas : AEStronglyMeasurable (fun s ↦ L (I s) (γ s + h) (deriv γ s))
      (volume.restrict (Ioc 0 t)) := by
    have hIm : AEMeasurable I (volume.restrict (Ioc 0 t)) :=
      (aemeasurable_of_boundedVariationOn hI).mono_measure (Measure.restrict_mono hsub le_rfl)
    have hγm : AEStronglyMeasurable γ (volume.restrict (Ioc 0 t)) :=
      (hγ.continuousOn.mono
        (by rw [uIcc_of_le ht.1]; exact Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc
    exact hL.comp_aestronglyMeasurable (hIm.aestronglyMeasurable.prodMk
      ((hγm.add_const h).prodMk (measurable_deriv γ).aestronglyMeasurable))
  have hint' : IntervalIntegrable (fun s ↦ L (I s) (γ s + h) (deriv γ s)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1] at hF ⊢
    refine Integrable.mono' (hF.norm.add (integrable_const |CΘ|)) hmeas
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs ↦ ?_))
    rw [Real.norm_eq_abs, abs_le]
    have h1 := hlow (I s) (hIJ s (hsub hs)) (γ s + h) (deriv γ s)
    have h2 := hpt s hs
    have h3 := le_abs_self (L (I s) (γ s) (deriv γ s) +
      c * (L (I s) (γ s) (deriv γ s) + α / β))
    simp only [Real.norm_eq_abs, Pi.add_apply]
    constructor <;> linarith [abs_nonneg (L (I s) (γ s) (deriv γ s) +
      c * (L (I s) (γ s) (deriv γ s) + α / β)), neg_abs_le CΘ, le_abs_self CΘ]
  refine ⟨hint', ?_⟩
  have h1 := intervalIntegral.integral_mono_on_of_le_Ioo ht.1 hint' hF
    fun s hs ↦ hpt s ⟨hs.1, hs.2.le⟩
  rw [intervalIntegral.integral_add hint ((hint.add intervalIntegrable_const).const_mul c),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  refine h1.trans (le_of_eq ?_)
  rw [hc]
  ring

/-! ### `V(t, ·)` is locally Lipschitz, uniformly in `t` -/

/-- An admissible curve of action less than `c`, when `V(t, x) < c`. -/
theorem exists_action_lt {x : 𝔼} {c : ℝ} (h : variationalSolution L I g t x < (c : EReal)) :
    ∃ γ : ℝ → 𝔼, AbsolutelyContinuousOnInterval γ 0 t ∧ γ t = x ∧
      IntervalIntegrable (fun s ↦ L (I s) (γ s) (deriv γ s)) volume 0 t ∧
      (∫ s in (0 : ℝ)..t, L (I s) (γ s) (deriv γ s)) + g (γ 0) < c := by
  simp only [variationalSolution, iInf_lt_iff] at h
  obtain ⟨γ, hγ, hlt⟩ := h
  exact ⟨γ, hγ.1, hγ.2.1, hγ.2.2, EReal.coe_lt_coe_iff.mp hlt⟩

/-- **`V(t, ·)` is Lipschitz on balls, uniformly in `t ∈ [0, T)`.** Translate a curve of nearly
minimal action ending at `x` so that it ends at `y`; by (L4) the action increases by at most a
multiple of `|y − x|`. -/
theorem exists_toReal_variationalSolution_le_add_mul
    (hL : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ L z.1 z.2.1 z.2.2))
    (hLx : ∀ i v, Differentiable ℝ (fun y ↦ L i y v)) (hL3 : SatisfiesL3 L)
    (hL4 : SatisfiesL4 L) (hgL : LocallyLipschitz g) (hg0 : ∀ x, 0 ≤ g x)
    (hI : BoundedVariationOn I (Ioo 0 T)) (K : ℝ) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ t ∈ Ico 0 T, ∀ x y : 𝔼, ‖x‖ ≤ K → ‖y‖ ≤ K →
      (variationalSolution L I g t y).toReal ≤
        (variationalSolution L I g t x).toReal + Λ * ‖y - x‖ := by
  obtain ⟨J, hJ, hIJ⟩ := exists_mem_Ioo_of_boundedVariationOn hI
  obtain ⟨CΘ, -, Θ, hΘ, -, hLb⟩ := hL3 J hJ
  obtain ⟨C₀, hC₀, hup⟩ := variationalSolution_le_add_mul hL hI K
  obtain ⟨G, hG⟩ := (isCompact_closedBall (0 : 𝔼) K).exists_bound_of_continuousOn
    hgL.continuous.continuousOn
  set M : ℝ := |G| + C₀ * |T| + 1 with hM
  obtain ⟨K', hK'⟩ := exists_bound_of_action_le hL3 hI hg0 K M
  set H₀ : ℝ := 2 * |K| with hH₀
  obtain ⟨α, hα, β, hβ, hαβ⟩ := hL4 J hJ (|K'| + H₀ + 1) (by positivity)
  obtain ⟨Kg, hKg⟩ := hgL.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : 𝔼) (|K'| + H₀))
  have hM0 : 0 ≤ M + α / β * |T| := by positivity
  refine ⟨β * Real.exp (β * H₀) * (M + α / β * |T|) + Kg, by positivity,
    fun t ht x y hx hy ↦ ?_⟩
  have hfx := coe_toReal_variationalSolution hL hL3 hg0 hI ht x
  have hfy := coe_toReal_variationalSolution hL hL3 hg0 hI ht y
  set vx := (variationalSolution L I g t x).toReal with hvx
  set vy := (variationalSolution L I g t y).toReal with hvy
  by_contra hcon
  rw [not_le] at hcon
  set Λ : ℝ := β * Real.exp (β * H₀) * (M + α / β * |T|) + Kg with hΛ
  set ε : ℝ := min 1 (vy - (vx + Λ * ‖y - x‖)) with hε
  have hεpos : 0 < ε := lt_min one_pos (sub_pos.mpr hcon)
  obtain ⟨γ, hγ, hγx, hint, hlt⟩ := exists_action_lt (L := L) (I := I) (g := g) (t := t) (x := x)
    (c := vx + ε) (by rw [← hfx, EReal.coe_lt_coe_iff]; linarith)
  have htT : t ≤ |T| := ht.2.le.trans (le_abs_self T)
  have hvxM : vx + ε ≤ M := by
    have h1 := hup g t ht x hx
    rw [← hfx, EReal.coe_le_coe_iff] at h1
    have h2 : g x ≤ |G| := by
      have := hG x (by simpa using hx)
      rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans (this.trans (le_abs_self G))
    have h3 : C₀ * t ≤ C₀ * |T| := mul_le_mul_of_nonneg_left htT hC₀
    linarith [min_le_left 1 (vy - (vx + Λ * ‖y - x‖))]
  obtain ⟨-, hsup⟩ := hK' t ht γ hγ hint (by rw [hγx]; exact hx) (by linarith)
  have hsup' : ∀ r ∈ Icc 0 t, ‖γ r‖ ≤ |K'| := fun r hr ↦ (hsup r hr).trans (le_abs_self K')
  have hh : ‖y - x‖ ≤ H₀ := by
    have := norm_sub_le y x
    linarith [le_abs_self K]
  obtain ⟨hint', hshift⟩ := integral_shift_le (CΘ := CΘ) hL hLx hI hIJ
    (fun i hi x v ↦ by linarith [hLb i hi x v, hΘ _ (norm_nonneg v)]) hβ
    (fun i hi y hy v ↦ hαβ i hi y hy v) ht hγ hint hsup' hh
  have hac : AbsolutelyContinuousOnInterval (fun s ↦ γ s + (y - x)) 0 t :=
    hγ.add (LipschitzWith.const (y - x)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hV := variationalSolution_le (L := L) (I := I) (g := g) hac
    (show γ t + (y - x) = y by rw [hγx]; abel) (by simpa only [deriv_add_const'] using hint')
  rw [← hfy, EReal.coe_le_coe_iff] at hV
  simp only [deriv_add_const'] at hV
  have hg1 : g (γ 0 + (y - x)) ≤ g (γ 0) + Kg * ‖y - x‖ := by
    have h0 : ‖γ 0‖ ≤ |K'| := hsup' 0 ⟨le_rfl, ht.1⟩
    have h1 := hKg.dist_le_mul (γ 0 + (y - x)) (by
      rw [mem_closedBall_zero_iff]
      linarith [norm_add_le (γ 0) (y - x)]) (γ 0) (by
      rw [mem_closedBall_zero_iff]
      linarith [abs_nonneg K])
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at h1
    linarith [le_abs_self (g (γ 0 + (y - x)) - g (γ 0))]
  have hLint : (∫ s in (0 : ℝ)..t, L (I s) (γ s) (deriv γ s)) + α / β * t ≤
      M + α / β * |T| := by
    have h1 : α / β * t ≤ α / β * |T| := mul_le_mul_of_nonneg_left htT (by positivity)
    linarith [hg0 (γ 0)]
  have h7 := mul_le_mul_of_nonneg_left hLint
    (show 0 ≤ ‖y - x‖ * (β * Real.exp (β * H₀)) by positivity)
  have h8 : vy - (vx + Λ * ‖y - x‖) ≥ ε := min_le_right _ _
  rw [hΛ] at h8
  nlinarith

end CalvezLam.Internal
