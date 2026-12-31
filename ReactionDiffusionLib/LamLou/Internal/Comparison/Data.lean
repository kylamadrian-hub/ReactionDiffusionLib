/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Comparison.Core
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueClassicalSolution
import ReactionDiffusionLib.LamLou.Internal.StrongMax.Lemma135Main
import ReactionDiffusionLib.LamLou.Internal.StrongMax.Hopf
import ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.Cor924Setup

/-!
# Local super- and subsolution data

The local data `IsSuperDatumAt`, `IsSubDatumAt` of
`ReactionDiffusionLib.LamLou.Internal.Comparison` are provided by
* generalized super- and subsolutions in the sense of Lam–Lou, Definition 1.2.2
  (`isSuperDatumAt_of_gen`, `isSubDatumAt_of_gen`): a `C²` touching function `θ` is cut off to a
  `C²` function on `ℝⁿ`, and `L θ` is continuous at the touching point;
* classical solutions of `L w = μ w`, `B w = 0` (`isDatumAt_of_classical`);
* strong solutions of `L' w = μ w`, `B w = 0` for an operator `L'` with zeroth-order coefficient
  `c' ≥ c`, as supersolutions for `L` (`isSuperDatumAt_of_strong`; the situation of Lemma
  1.3.14).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Comparison

open MeasureTheory Metric Set Filter Topology TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
open scoped ENNReal RealInnerProductSpace ContDiff NNReal

variable {n : ℕ}

/-- `L θ` is continuous where the coefficients are, for `θ ∈ C²(ℝⁿ)`. -/
theorem continuousOn_nonDivergenceOp {s : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} (ha : ContinuousOn a s) (hb : ContinuousOn b s)
    (hc : ContinuousOn c s) {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g) :
    ContinuousOn (nonDivergenceOp a b c g) s := by
  rw [nonDivergenceOp_def]
  have hf1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have h2 : Continuous (fderiv ℝ (fderiv ℝ g)) := hf1.continuous_fderiv (by norm_num)
  refine ((continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_).add
    ?_).add ?_
  · exact ((continuous_id.matrix_elem i j).comp_continuousOn ha).mul
      ((h2.clm_apply continuous_const).clm_apply continuous_const).continuousOn
  · exact (hg.continuous_fderiv (by norm_num)).continuousOn.clm_apply hb
  · exact hc.mul hg.continuous.continuousOn

/-- A neighbourhood of an interior point in the closure. -/
theorem closure_mem_nhds {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) : closure Ω ∈ 𝓝 x₀ :=
  mem_of_superset (hΩo.mem_nhds hx₀) subset_closure

/-- **Generalized supersolutions give local supersolution data** (Lam–Lou, Definition 1.2.2). -/
theorem isSuperDatumAt_of_gen {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c p0 : EuclideanSpace ℝ (Fin n) → ℝ} (ha : ContinuousOn a (closure Ω))
    (hb : ContinuousOn b (closure Ω)) (hc : ContinuousOn c (closure Ω)) {μ : ℝ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : IsObliqueGenSupersolution Ω Ω a b c p p0 μ w)
    (x₀ : EuclideanSpace ℝ (Fin n)) : IsSuperDatumAt Ω a b c p p0 μ w x₀ := by
  have hq1 : (1 : ℝ≥0∞) ≤ ((n + 2 : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega : 1 ≤ n + 2)
  constructor
  · intro hx₀Ω η hη
    obtain ⟨V, hV, hx₀V, θ, hθ2, hwθ, hθ0, hL, -⟩ := hw x₀ (Or.inl hx₀Ω)
    obtain ⟨r, hr, hrV, θ', hθ'2, heq⟩ := exists_contDiff_eventuallyEq hV hx₀V hθ2
    have hcont : ContinuousAt (nonDivergenceOp a b c θ') x₀ :=
      (continuousOn_nonDivergenceOp ha hb hc hθ'2).continuousAt (closure_mem_nhds hΩo hx₀Ω)
    obtain ⟨r2, hr2, hr2'⟩ := Metric.continuousAt_iff.1 hcont η hη
    obtain ⟨r3, hr3, hr3Ω⟩ := Metric.isOpen_iff.1 hΩo x₀ hx₀Ω
    have hρ : 0 < min r (min r2 r3) := lt_min hr (lt_min hr2 hr3)
    have hρr : ball x₀ (min r (min r2 r3)) ⊆ ball x₀ r := ball_subset_ball (min_le_left _ _)
    have hρ2 : ∀ x ∈ ball x₀ (min r (min r2 r3)), dist x x₀ < r2 := fun x hx =>
      lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_left _ _))
    have hρΩ : ball x₀ (min r (min r2 r3)) ⊆ Ω := (ball_subset_ball
      ((min_le_right _ _).trans (min_le_right _ _))).trans hr3Ω
    have hθx₀ : θ' x₀ = θ x₀ := (heq x₀ (mem_ball_self hr)).eq_of_nhds
    refine ⟨_, hρ, hρΩ, θ', classD θ', classD2 θ',
      hasW2pWeakDerivs_of_contDiff isBounded_ball hq1 hθ'2, hθ'2.continuous.continuousOn,
      fun x hx => ?_, hθx₀.trans hθ0, ae_restrict_of_forall_mem measurableSet_ball fun x hx => ?_⟩
    · rw [(heq x (hρr hx)).eq_of_nhds]
      exact hwθ x ⟨hrV (hρr hx), subset_closure (hρΩ hx)⟩
    · rw [strongOp_classD]
      have h1 := hr2' (hρ2 x hx)
      rw [Real.dist_eq] at h1
      have h2 := hL hx₀Ω
      rw [← nonDivergenceOp_congr a b c (heq x₀ (mem_ball_self hr)), ← hθx₀] at h2
      linarith [(abs_lt.1 h1).2]
  · intro hfr
    obtain ⟨V, hV, hx₀V, θ, hθ2, hwθ, hθ0, -, hB⟩ := hw x₀ (Or.inr ⟨hfr, hfr⟩)
    obtain ⟨r, hr, hrV, θ', hθ'2, heq⟩ := exists_contDiff_eventuallyEq hV hx₀V hθ2
    have hθx₀ : θ' x₀ = θ x₀ := (heq x₀ (mem_ball_self hr)).eq_of_nhds
    refine ⟨r, hr, θ', classD θ', hθ'2.continuous.continuousOn,
      fun i => (continuous_classD hθ'2 i).continuousOn, fun x _ => hasFDerivAt_classD hθ'2 x,
      fun x hx => ?_, hθx₀.trans hθ0, ?_⟩
    · rw [(heq x hx.2).eq_of_nhds]
      exact hwθ x ⟨hrV hx.2, hx.1⟩
    · simp only [classD]
      rw [sum_mul_apply_single, (heq x₀ (mem_ball_self hr)).fderiv_eq, hθx₀]
      exact hB ⟨hfr, hfr⟩

/-- **Generalized subsolutions give local subsolution data** (Lam–Lou, Definition 1.2.2). -/
theorem isSubDatumAt_of_gen {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c p0 : EuclideanSpace ℝ (Fin n) → ℝ} (ha : ContinuousOn a (closure Ω))
    (hb : ContinuousOn b (closure Ω)) (hc : ContinuousOn c (closure Ω)) {μ : ℝ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : IsObliqueGenSubsolution Ω Ω a b c p p0 μ w)
    (x₀ : EuclideanSpace ℝ (Fin n)) : IsSubDatumAt Ω a b c p p0 μ w x₀ := by
  have hq1 : (1 : ℝ≥0∞) ≤ ((n + 2 : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega : 1 ≤ n + 2)
  constructor
  · intro hx₀Ω η hη
    obtain ⟨V, hV, hx₀V, θ, hθ2, hwθ, hθ0, hL, -⟩ := hw x₀ (Or.inl hx₀Ω)
    obtain ⟨r, hr, hrV, θ', hθ'2, heq⟩ := exists_contDiff_eventuallyEq hV hx₀V hθ2
    have hcont : ContinuousAt (nonDivergenceOp a b c θ') x₀ :=
      (continuousOn_nonDivergenceOp ha hb hc hθ'2).continuousAt (closure_mem_nhds hΩo hx₀Ω)
    obtain ⟨r2, hr2, hr2'⟩ := Metric.continuousAt_iff.1 hcont η hη
    obtain ⟨r3, hr3, hr3Ω⟩ := Metric.isOpen_iff.1 hΩo x₀ hx₀Ω
    have hρ : 0 < min r (min r2 r3) := lt_min hr (lt_min hr2 hr3)
    have hρr : ball x₀ (min r (min r2 r3)) ⊆ ball x₀ r := ball_subset_ball (min_le_left _ _)
    have hρ2 : ∀ x ∈ ball x₀ (min r (min r2 r3)), dist x x₀ < r2 := fun x hx =>
      lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_left _ _))
    have hρΩ : ball x₀ (min r (min r2 r3)) ⊆ Ω := (ball_subset_ball
      ((min_le_right _ _).trans (min_le_right _ _))).trans hr3Ω
    have hθx₀ : θ' x₀ = θ x₀ := (heq x₀ (mem_ball_self hr)).eq_of_nhds
    refine ⟨_, hρ, hρΩ, θ', classD θ', classD2 θ',
      hasW2pWeakDerivs_of_contDiff isBounded_ball hq1 hθ'2, hθ'2.continuous.continuousOn,
      fun x hx => ?_, hθx₀.trans hθ0, ae_restrict_of_forall_mem measurableSet_ball fun x hx => ?_⟩
    · rw [(heq x (hρr hx)).eq_of_nhds]
      exact hwθ x ⟨hrV (hρr hx), subset_closure (hρΩ hx)⟩
    · rw [strongOp_classD]
      have h1 := hr2' (hρ2 x hx)
      rw [Real.dist_eq] at h1
      have h2 := hL hx₀Ω
      rw [← nonDivergenceOp_congr a b c (heq x₀ (mem_ball_self hr)), ← hθx₀] at h2
      linarith [(abs_lt.1 h1).1]
  · intro hfr
    obtain ⟨V, hV, hx₀V, θ, hθ2, hwθ, hθ0, -, hB⟩ := hw x₀ (Or.inr ⟨hfr, hfr⟩)
    obtain ⟨r, hr, hrV, θ', hθ'2, heq⟩ := exists_contDiff_eventuallyEq hV hx₀V hθ2
    have hθx₀ : θ' x₀ = θ x₀ := (heq x₀ (mem_ball_self hr)).eq_of_nhds
    refine ⟨r, hr, θ', classD θ', hθ'2.continuous.continuousOn,
      fun i => (continuous_classD hθ'2 i).continuousOn, fun x _ => hasFDerivAt_classD hθ'2 x,
      fun x hx => ?_, hθx₀.trans hθ0, ?_⟩
    · rw [(heq x hx.2).eq_of_nhds]
      exact hwθ x ⟨hrV hx.2, hx.1⟩
    · simp only [classD]
      rw [sum_mul_apply_single, (heq x₀ (mem_ball_self hr)).fderiv_eq, hθx₀]
      exact hB ⟨hfr, hfr⟩

/-- **Classical solutions give local super- and subsolution data**: a solution of `L w = μ w`
in `Ω`, `B w = 0` on `∂Ω`, with `w ∈ C²(Ω) ∩ C¹(Ω̄)`. -/
theorem isDatumAt_of_classical {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c p0 : EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : IsObliqueClassicalSolution Ω a b c p p0 μ w) (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsSuperDatumAt Ω a b c p p0 μ w x₀ ∧ IsSubDatumAt Ω a b c p p0 μ w x₀ := by
  obtain ⟨hC2, hwc, Dw, hDwc, hDweq, hL, hB⟩ := hw
  have hq1 : (1 : ℝ≥0∞) ≤ ((n + 2 : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega : 1 ≤ n + 2)
  -- interior data
  have hint : x₀ ∈ Ω → ∀ η > 0, ∃ r > 0, ball x₀ r ⊆ Ω ∧ ∃ θ' : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 2 θ' ∧ (∀ x ∈ ball x₀ r, θ' x = w x) ∧
      ∀ x ∈ ball x₀ r, |-strongOp a b c θ' (classD θ') (classD2 θ') x - μ * θ' x₀| < η := by
    intro hx₀Ω η hη
    obtain ⟨r, hr, hrΩ, θ', hθ'2, heq⟩ := exists_contDiff_eventuallyEq hΩo hx₀Ω hC2
    have hcont : ContinuousAt w x₀ := hwc.continuousAt (closure_mem_nhds hΩo hx₀Ω)
    obtain ⟨r2, hr2, hr2'⟩ := Metric.continuousAt_iff.1 hcont (η / (|μ| + 1)) (by positivity)
    refine ⟨min r r2, lt_min hr hr2, (ball_subset_ball (min_le_left _ _)).trans hrΩ, θ', hθ'2,
      fun x hx => (heq x (ball_subset_ball (min_le_left _ _) hx)).eq_of_nhds, fun x hx => ?_⟩
    have hxr : x ∈ ball x₀ r := ball_subset_ball (min_le_left _ _) hx
    rw [strongOp_classD, nonDivergenceOp_congr a b c (heq x hxr), hL x (hrΩ hxr),
      (heq x₀ (mem_ball_self hr)).eq_of_nhds, ← mul_sub, abs_mul]
    have h1 := hr2' (lt_of_lt_of_le hx (min_le_right _ _))
    rw [Real.dist_eq] at h1
    calc |μ| * |w x - w x₀| ≤ |μ| * (η / (|μ| + 1)) :=
          mul_le_mul_of_nonneg_left h1.le (abs_nonneg _)
      _ < η := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith [abs_nonneg μ]
  -- boundary data
  have hfd : ∀ x ∈ Ω, HasFDerivAt w
      (∑ i, Dw x (EuclideanSpace.single i 1) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
    intro x hx
    refine ((hC2.differentiableOn (by norm_num) x hx).differentiableAt
      (hΩo.mem_nhds hx)).hasFDerivAt.congr_fderiv ?_
    rw [← hDweq hx]
    exact eq_sum_smul_proj _
  have hBx : x₀ ∈ frontier Ω →
      ∑ i, p x₀ i * Dw x₀ (EuclideanSpace.single i 1) + p0 x₀ * w x₀ = 0 := fun hfr => by
    rw [sum_mul_apply_single]
    exact hB x₀ hfr
  have hDc : ∀ i, ContinuousOn (fun x => Dw x (EuclideanSpace.single i 1))
      (closure Ω ∩ ball x₀ 1) := fun i =>
    (hDwc.clm_apply continuousOn_const).mono inter_subset_left
  refine ⟨⟨fun hx₀Ω η hη => ?_, fun hfr => ⟨1, one_pos, w, fun i x => Dw x
      (EuclideanSpace.single i 1), hwc.mono inter_subset_left, hDc, fun x hx => hfd x hx.1,
      fun _ _ => le_rfl, rfl, (hBx hfr).ge⟩⟩,
    ⟨fun hx₀Ω η hη => ?_, fun hfr => ⟨1, one_pos, w, fun i x => Dw x
      (EuclideanSpace.single i 1), hwc.mono inter_subset_left, hDc, fun x hx => hfd x hx.1,
      fun _ _ => le_rfl, rfl, (hBx hfr).le⟩⟩⟩
  · obtain ⟨r, hr, hrΩ, θ', hθ'2, heq, hest⟩ := hint hx₀Ω η hη
    refine ⟨r, hr, hrΩ, θ', classD θ', classD2 θ',
      hasW2pWeakDerivs_of_contDiff isBounded_ball hq1 hθ'2, hθ'2.continuous.continuousOn,
      fun x hx => (heq x hx).ge, heq x₀ (mem_ball_self hr),
      ae_restrict_of_forall_mem measurableSet_ball fun x hx => ?_⟩
    linarith [(abs_lt.1 (hest x hx)).1]
  · obtain ⟨r, hr, hrΩ, θ', hθ'2, heq, hest⟩ := hint hx₀Ω η hη
    refine ⟨r, hr, hrΩ, θ', classD θ', classD2 θ',
      hasW2pWeakDerivs_of_contDiff isBounded_ball hq1 hθ'2, hθ'2.continuous.continuousOn,
      fun x hx => (heq x hx).le, heq x₀ (mem_ball_self hr),
      ae_restrict_of_forall_mem measurableSet_ball fun x hx => ?_⟩
    linarith [(abs_lt.1 (hest x hx)).2]

/-- **Strong solutions for a larger zeroth-order coefficient are supersolutions.** If `w > 0`
on `Ω̄` is a strong solution of `L' w = μ w`, `B w = 0`, where `L'` has zeroth-order coefficient
`c' ≥ c` in `Ω`, then `w` has local supersolution data for `L w ≥ μ w`, `B w ≥ 0`. -/
theorem isSuperDatumAt_of_strong {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c c' p0 : EuclideanSpace ℝ (Fin n) → ℝ} (hcc' : ∀ x ∈ Ω, c x ≤ c' x) {μ : ℝ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : IsObliqueStrongSolution Ω a b c' p p0 w (fun x => μ * w x))
    (hwpos : ∀ x ∈ closure Ω, 0 < w x) (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsSuperDatumAt Ω a b c p p0 μ w x₀ := by
  obtain ⟨hwc, Dw, D2w, hwW, hDwc, hwL, hwB⟩ := hw
  have hWq : HasW2pWeakDerivs Ω ((n + 2 : ℕ) : ℝ≥0∞) w Dw D2w :=
    hwW _ (by exact_mod_cast (by omega : 1 < n + 2)) (ENNReal.natCast_lt_top _)
  constructor
  · intro hx₀Ω η hη
    have hcont : ContinuousAt w x₀ := hwc.continuousAt (closure_mem_nhds hΩo hx₀Ω)
    obtain ⟨r2, hr2, hr2'⟩ := Metric.continuousAt_iff.1 hcont (η / (|μ| + 1)) (by positivity)
    obtain ⟨r3, hr3, hr3Ω⟩ := Metric.isOpen_iff.1 hΩo x₀ hx₀Ω
    have hρΩ : ball x₀ (min r2 r3) ⊆ Ω := (ball_subset_ball (min_le_right _ _)).trans hr3Ω
    refine ⟨min r2 r3, lt_min hr2 hr3, hρΩ, w, Dw, D2w,
      ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.HasW2pWeakDerivs.mono' hWq hρΩ,
      hwc.mono (hρΩ.trans subset_closure), fun _ _ => le_rfl, rfl, ?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hρΩ hwL,
      ae_restrict_mem measurableSet_ball] with x hx hxb
    rw [StrongMax.strongOp_change_c a b c c'] at hx
    have h1 := hr2' (lt_of_lt_of_le hxb (min_le_left _ _))
    rw [Real.dist_eq] at h1
    have h2 : (c' x - c x) * w x ≥ 0 :=
      mul_nonneg (by linarith [hcc' x (hρΩ hxb)]) (hwpos x (subset_closure (hρΩ hxb))).le
    have h3 : μ * (w x₀ - w x) ≤ η := by
      calc μ * (w x₀ - w x) ≤ |μ| * |w x₀ - w x| := by
            rw [← abs_mul]
            exact le_abs_self _
        _ ≤ |μ| * (η / (|μ| + 1)) :=
            mul_le_mul_of_nonneg_left ((abs_sub_comm _ _).trans_le h1.le) (abs_nonneg _)
        _ ≤ η := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith [abs_nonneg μ]
    nlinarith
  · intro hfr
    have hfd := Internal.hasFDerivAt_of_hasW2pWeakDerivs hΩo hWq (hwc.mono subset_closure)
      fun i => (hDwc i).mono subset_closure
    exact ⟨1, one_pos, w, Dw, hwc.mono inter_subset_left,
      fun i => (hDwc i).mono inter_subset_left, fun x hx => hfd x hx.1, fun _ _ => le_rfl, rfl,
      (hwB x₀ hfr).ge⟩

end ReactionDiffusionLib.LamLou.Internal.Comparison

end
