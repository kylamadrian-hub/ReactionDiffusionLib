/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.Internal.ConstrainedMin
public import ReactionDiffusionLib.Papers.CalvezLam.Internal.DuBoisReymond
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

/-!
# The Euler–Lagrange equation of a Lipschitz minimising curve

Calvez–Lam (arXiv:1809.05317v1), (2.4) (p. 8): "Since `γ` is a minimizing curve, it satisfies
the following Euler-Lagrange condition in the distributional sense:
`−d/ds (dᵥL(I(s), γ(s), γ̇(s))) + dₓL(I(s), γ(s), γ̇(s)) = 0`."

Let `γ` be `R₀`-Lipschitz and minimise `∫₀ᵗ L(I(s), γ(s), γ̇(s)) ds` among the `R`-Lipschitz curves
with the same endpoints, for some `R > R₀`. Write `q = ∇ₓL`, `p = ∇ᵥL` (assumed continuous).

* `integral_firstVariation_eq_zero`: the first variation vanishes,
  `∫₀ᵗ (q(I, γ, γ̇) · ζ + p(I, γ, γ̇) · ρ) ds = 0` for `ζ(s) = ∫₀ˢ ρ`, `ρ` bounded with `∫₀ᵗ ρ = 0`
  (differentiation under the integral sign along `γ + ε ζ`);
* `exists_eq_const_add_integral_of_minimizer`: the integral form of (2.4),
  `p(I(s), γ(s), γ̇(s)) = c + ∫₀ˢ q(I(r), γ(r), γ̇(r)) dr` for a.e. `s ∈ (0, t)`.

The joint differentiability of `L` in `(x, v)` enters through the hypothesis `hD` on the
derivative along lines.
-/

public section

namespace CalvezLam.Internal

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped NNReal RealInnerProductSpace Interval

variable {d : ℕ}

/-- The space `ℝᵈ`, for the section variable `d`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `d)))

variable {L : ℝ → 𝔼 → 𝔼 → ℝ} {I : ℝ → ℝ} {T t : ℝ} {q p : ℝ → 𝔼 → 𝔼 → 𝔼}

/-- The derivative of `ε ↦ L(i, y + ε a, v + ε b)` at any `ε₀`, from the derivative at `0` at
every base point. -/
theorem hasDerivAt_line
    (hD : ∀ i y v a b, HasDerivAt (fun ε : ℝ ↦ L i (y + ε • a) (v + ε • b))
      (⟪q i y v, a⟫_ℝ + ⟪p i y v, b⟫_ℝ) 0) (i : ℝ) (y v a b : 𝔼) (ε₀ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ L i (y + ε • a) (v + ε • b))
      (⟪q i (y + ε₀ • a) (v + ε₀ • b), a⟫_ℝ + ⟪p i (y + ε₀ • a) (v + ε₀ • b), b⟫_ℝ) ε₀ := by
  have h := hD i (y + ε₀ • a) (v + ε₀ • b) a b
  have h3 := HasDerivAt.comp_sub_const ε₀ ε₀ (by rw [sub_self]; exact h)
  have hsm : ∀ (w c : 𝔼) (ε : ℝ), w + ε₀ • c + (ε - ε₀) • c = w + ε • c := fun w c ε ↦ by
    rw [sub_smul]
    abel
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun ε ↦ ?_)
  simp only [hsm]

/-- Measurability of `s ↦ F(I(s), γ(s), w(s))` on `(0, t]` for a.e. measurable `w`. -/
theorem aestronglyMeasurable_comp_curve_of_ae {β : Type*} [TopologicalSpace β]
    {F : ℝ × 𝔼 × 𝔼 → β} (hF : Continuous F) (hI : BoundedVariationOn I (Ioo 0 T))
    (ht : t ∈ Ico 0 T) {γ w : ℝ → 𝔼} (hγ : Continuous γ)
    (hw : AEStronglyMeasurable w (volume.restrict (Ioc 0 t))) :
    AEStronglyMeasurable (fun s ↦ F (I s, γ s, w s)) (volume.restrict (Ioc 0 t)) := by
  have hsub : Ioc 0 t ⊆ Ioo 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hIm : AEMeasurable I (volume.restrict (Ioc 0 t)) :=
    (aemeasurable_of_boundedVariationOn hI).mono_measure (Measure.restrict_mono hsub le_rfl)
  exact hF.comp_aestronglyMeasurable (hIm.aestronglyMeasurable.prodMk
    (hγ.aestronglyMeasurable.prodMk hw))

/-- **The first variation vanishes** at a Lipschitz curve that minimises the action among the
`R`-Lipschitz curves with the same endpoints, when its own Lipschitz constant is `R₀ < R`. -/
theorem integral_firstVariation_eq_zero
    (hL : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ L z.1 z.2.1 z.2.2))
    (hq : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ q z.1 z.2.1 z.2.2))
    (hp : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ p z.1 z.2.1 z.2.2))
    (hD : ∀ i y v a b, HasDerivAt (fun ε : ℝ ↦ L i (y + ε • a) (v + ε • b))
      (⟪q i y v, a⟫_ℝ + ⟪p i y v, b⟫_ℝ) 0)
    (hI : BoundedVariationOn I (Ioo 0 T)) (ht : t ∈ Ico 0 T) {R₀ R : ℝ≥0} (hR : R₀ < R)
    {γ : ℝ → 𝔼} (hγ : LipschitzWith R₀ γ)
    (hmin : ∀ η : ℝ → 𝔼, LipschitzWith R η → η 0 = γ 0 → η t = γ t →
      (∫ s in (0 : ℝ)..t, L (I s) (γ s) (deriv γ s)) ≤
        ∫ s in (0 : ℝ)..t, L (I s) (η s) (deriv η s))
    {ρ : ℝ → 𝔼} {M : ℝ} (hρm : AEStronglyMeasurable ρ volume) (hρ : ∀ s, ‖ρ s‖ ≤ M)
    (hρ0 : (∫ s in (0 : ℝ)..t, ρ s) = 0) :
    ∫ s in (0 : ℝ)..t, (⟪q (I s) (γ s) (deriv γ s), ∫ r in (0 : ℝ)..s, ρ r⟫_ℝ +
      ⟪p (I s) (γ s) (deriv γ s), ρ s⟫_ℝ) = 0 := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hρ 0)
  obtain ⟨J, -, hIJ⟩ := exists_mem_Ioo_of_boundedVariationOn hI
  have hsI : ∀ s ∈ Ioc 0 t, I s ∈ Ioo (-J) J := fun s hs ↦ hIJ s ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hIt : Ι (0 : ℝ) t = Ioc 0 t := uIoc_of_le ht.1
  set ζ : ℝ → 𝔼 := fun s ↦ ∫ r in (0 : ℝ)..s, ρ r with hζ
  have hζlip := lipschitzWith_integral hρm hρ
  have hζb : ∀ s ∈ Ioc 0 t, ‖ζ s‖ ≤ M * t := fun s hs ↦
    (norm_integral_le_mul_abs hρ s).trans
      (mul_le_mul_of_nonneg_left (by rw [abs_of_pos hs.1]; exact hs.2) hM)
  have hζ0 : ζ 0 = 0 := intervalIntegral.integral_same
  set K : ℝ := ‖γ t‖ + R₀ * t + M * t with hK
  obtain ⟨CL, hCL⟩ := exists_norm_le_of_continuous hL J K (R₀ + M)
  obtain ⟨Cq, hCq⟩ := exists_norm_le_of_continuous hq J K (R₀ + M)
  obtain ⟨Cp, hCp⟩ := exists_norm_le_of_continuous hp J K (R₀ + M)
  have harg : ∀ s ∈ Ioc 0 t, ∀ ε ∈ Metric.ball (0 : ℝ) 1,
      ‖γ s + ε • ζ s‖ ≤ K ∧ ‖deriv γ s + ε • ρ s‖ ≤ R₀ + M := fun s hs ε hε ↦ by
    have hε' : |ε| ≤ 1 := by
      have : dist ε 0 < 1 := hε
      rw [Real.dist_eq, sub_zero] at this
      exact this.le
    have h1 := norm_le_of_lipschitzWith_of_eq hγ rfl (s := s) ⟨hs.1.le, hs.2⟩
    have h2 : ‖ε • ζ s‖ ≤ M * t := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hε').trans (hζb s hs)
    have h3 : ‖ε • ρ s‖ ≤ M := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hε').trans (hρ s)
    have h4 : ‖deriv γ s‖ ≤ R₀ := norm_deriv_le_of_lipschitz hγ
    exact ⟨(norm_add_le _ _).trans (by rw [hK]; linarith),
      (norm_add_le _ _).trans (add_le_add h4 h3)⟩
  set F : ℝ → ℝ → ℝ := fun ε s ↦ L (I s) (γ s + ε • ζ s) (deriv γ s + ε • ρ s) with hF
  set F' : ℝ → ℝ → ℝ := fun ε s ↦
    ⟪q (I s) (γ s + ε • ζ s) (deriv γ s + ε • ρ s), ζ s⟫_ℝ +
      ⟪p (I s) (γ s + ε • ζ s) (deriv γ s + ε • ρ s), ρ s⟫_ℝ with hF'
  have hcont : ∀ ε : ℝ, Continuous fun s ↦ γ s + ε • ζ s := fun ε ↦
    hγ.continuous.add (hζlip.continuous.const_smul ε)
  have hwm : ∀ ε : ℝ, AEStronglyMeasurable (fun s ↦ deriv γ s + ε • ρ s)
      (volume.restrict (Ioc 0 t)) := fun ε ↦
    (measurable_deriv γ).aestronglyMeasurable.add (hρm.restrict.const_smul ε)
  have h0 : (0 : ℝ) ∈ Metric.ball (0 : ℝ) 1 := Metric.mem_ball_self one_pos
  have hderiv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := 0) (b := t) (F := F) (F' := F') (x₀ := 0) (s := Metric.ball 0 1)
    (bound := fun _ ↦ Cq * (M * t) + Cp * M) (Metric.ball_mem_nhds 0 one_pos)
    (Eventually.of_forall fun ε ↦ by
      rw [hIt]
      exact aestronglyMeasurable_comp_curve_of_ae hL hI ht (hcont ε) (hwm ε))
    ((intervalIntegrable_const (c := CL)).mono_fun'
      (by rw [hIt]; exact aestronglyMeasurable_comp_curve_of_ae hL hI ht (hcont 0) (hwm 0))
      (by
        rw [hIt]
        exact (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs ↦
          hCL (I s) (hsI s hs) _ _ (harg s hs 0 h0).1 (harg s hs 0 h0).2)))
    (by
      rw [hIt]
      exact ((aestronglyMeasurable_comp_curve_of_ae hq hI ht (hcont 0) (hwm 0)).inner
        hζlip.continuous.aestronglyMeasurable).add
        ((aestronglyMeasurable_comp_curve_of_ae hp hI ht (hcont 0) (hwm 0)).inner hρm.restrict))
    (Eventually.of_forall fun s hs ε hε ↦ by
      rw [hIt] at hs
      have h1 := hCq (I s) (hsI s hs) _ _ (harg s hs ε hε).1 (harg s hs ε hε).2
      have h2 := hCp (I s) (hsI s hs) _ _ (harg s hs ε hε).1 (harg s hs ε hε).2
      have h3 := (abs_real_inner_le_norm (q (I s) (γ s + ε • ζ s) (deriv γ s + ε • ρ s))
        (ζ s)).trans (mul_le_mul h1 (hζb s hs) (norm_nonneg _) ((norm_nonneg _).trans h1))
      have h4 := (abs_real_inner_le_norm (p (I s) (γ s + ε • ζ s) (deriv γ s + ε • ρ s))
        (ρ s)).trans (mul_le_mul h2 (hρ s) (norm_nonneg _) ((norm_nonneg _).trans h2))
      rw [Real.norm_eq_abs]
      exact (abs_add_le _ _).trans (add_le_add h3 h4))
    intervalIntegrable_const
    (Eventually.of_forall fun s _ ε _ ↦
      hasDerivAt_line hD (I s) (γ s) (deriv γ s) (ζ s) (ρ s) ε)
  -- `ε = 0` is a local minimum
  have hδ : 0 < ((R : ℝ) - R₀) / (M + 1) := div_pos (sub_pos.mpr (by exact_mod_cast hR))
    (by positivity)
  have hloc : IsLocalMin (fun ε ↦ ∫ s in (0 : ℝ)..t, F ε s) 0 := by
    refine Metric.eventually_nhds_iff.mpr ⟨_, hδ, fun ε hε ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, lt_div_iff₀ (by positivity)] at hε
    have hεM : |ε| * M ≤ R - R₀ := by nlinarith [abs_nonneg ε]
    have hηlip : LipschitzWith R (fun s ↦ γ s + ε • ζ s) := by
      refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
      have h1 := hγ.dist_le_mul a b
      have h2 := hζlip.dist_le_mul a b
      rw [Real.coe_toNNReal _ hM] at h2
      have h3 : dist (ε • ζ a) (ε • ζ b) = |ε| * dist (ζ a) (ζ b) := by
        rw [dist_smul₀, Real.norm_eq_abs]
      have h4 := mul_le_mul_of_nonneg_left h2 (abs_nonneg ε)
      have h5 := mul_le_mul_of_nonneg_right hεM (dist_nonneg (x := a) (y := b))
      refine (dist_add_add_le _ _ _ _).trans ?_
      rw [h3]
      nlinarith
    have h1 := hmin _ hηlip (by simp [hζ0]) (by
      rw [show ζ t = 0 from hρ0, smul_zero, add_zero])
    have h2 : (∫ s in (0 : ℝ)..t, F 0 s) = ∫ s in (0 : ℝ)..t, L (I s) (γ s) (deriv γ s) := by
      simp [hF]
    have h3 : (∫ s in (0 : ℝ)..t, L (I s) (γ s + ε • ζ s) (deriv (fun s ↦ γ s + ε • ζ s) s)) =
        ∫ s in (0 : ℝ)..t, F ε s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hγ.ae_differentiableAt_real,
        ae_hasDerivAt_integral_of_norm_le hρm hρ] with s h4 h5 _
      have h6 : HasDerivAt (fun s ↦ γ s + ε • ζ s) (deriv γ s + ε • ρ s) s :=
        h4.hasDerivAt.add (h5.const_smul ε)
      rw [h6.deriv]
    change (∫ s in (0 : ℝ)..t, F 0 s) ≤ ∫ s in (0 : ℝ)..t, F ε s
    rw [h2, ← h3]
    exact h1
  have hzero := hloc.hasDerivAt_eq_zero hderiv.2
  simpa [hF'] using hzero

/-- **Euler–Lagrange equation in integral form** for a Lipschitz curve that minimises the action
among the `R`-Lipschitz curves with the same endpoints (its own Lipschitz constant being
`R₀ < R`): `∇ᵥL(I(s), γ(s), γ̇(s)) = c + ∫₀ˢ ∇ₓL(I(r), γ(r), γ̇(r)) dr` for a.e. `s ∈ (0, t)`. -/
theorem exists_eq_const_add_integral_of_minimizer
    (hL : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ L z.1 z.2.1 z.2.2))
    (hq : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ q z.1 z.2.1 z.2.2))
    (hp : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ p z.1 z.2.1 z.2.2))
    (hD : ∀ i y v a b, HasDerivAt (fun ε : ℝ ↦ L i (y + ε • a) (v + ε • b))
      (⟪q i y v, a⟫_ℝ + ⟪p i y v, b⟫_ℝ) 0)
    (hI : BoundedVariationOn I (Ioo 0 T)) (ht : t ∈ Ioo 0 T) {R₀ R : ℝ≥0} (hR : R₀ < R)
    {γ : ℝ → 𝔼} (hγ : LipschitzWith R₀ γ)
    (hmin : ∀ η : ℝ → 𝔼, LipschitzWith R η → η 0 = γ 0 → η t = γ t →
      (∫ s in (0 : ℝ)..t, L (I s) (γ s) (deriv γ s)) ≤
        ∫ s in (0 : ℝ)..t, L (I s) (η s) (deriv η s)) :
    ∃ c : 𝔼, ∀ᵐ s ∂volume.restrict (Ioc 0 t),
      p (I s) (γ s) (deriv γ s) = c + ∫ r in (0 : ℝ)..s, q (I r) (γ r) (deriv γ r) := by
  have ht' : t ∈ Ico 0 T := ⟨ht.1.le, ht.2⟩
  obtain ⟨J, -, hIJ⟩ := exists_mem_Ioo_of_boundedVariationOn hI
  have hsI : ∀ s ∈ Ioc 0 t, I s ∈ Ioo (-J) J := fun s hs ↦ hIJ s ⟨hs.1, hs.2.trans_lt ht.2⟩
  obtain ⟨Cq, hCq⟩ := exists_norm_le_of_continuous hq J (‖γ t‖ + R₀ * t) R₀
  obtain ⟨Cp, hCp⟩ := exists_norm_le_of_continuous hp J (‖γ t‖ + R₀ * t) R₀
  have hb : ∀ s ∈ Ioc 0 t, ‖γ s‖ ≤ ‖γ t‖ + R₀ * t := fun s hs ↦
    norm_le_of_lipschitzWith_of_eq hγ rfl ⟨hs.1.le, hs.2⟩
  exact exists_eq_const_add_integral ht.1
    (aestronglyMeasurable_comp_curve hp hI ht' hγ.continuous (measurable_deriv γ))
    (aestronglyMeasurable_comp_curve hq hI ht' hγ.continuous (measurable_deriv γ))
    (fun s hs ↦ hCp (I s) (hsI s hs) _ _ (hb s hs) (norm_deriv_le_of_lipschitz hγ))
    (fun s hs ↦ hCq (I s) (hsI s hs) _ _ (hb s hs) (norm_deriv_le_of_lipschitz hγ))
    fun ρ hρm ⟨_, hM⟩ hρ0 ↦
      integral_firstVariation_eq_zero hL hq hp hD hI ht' hR hγ hmin hρm hM hρ0

end CalvezLam.Internal
