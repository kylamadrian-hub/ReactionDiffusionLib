/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.IndexE15.InhomogeneousEquation
public import ReactionDiffusionLib.LamLou.AppE.Internal.TrivialFixedPoint
public import ReactionDiffusionLib.LamLou.AppE.Internal.LeslieGower
public import ReactionDiffusionLib.LamLou.Internal.FixedPointIndex.Basic
public import ReactionDiffusionLib.LamLou.Internal.DancerHess.MonotoneIteration
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The index of `E₀` vanishes (Lam–Lou, Lemma E.1.5, second assertion)

Lam–Lou, Lemma E.1.5: under (H2) there is `δ > 0` such that `E₀ = (0, 0)` is the only fixed
point of `S` in `B_δ(E₀) = {x ∈ I : ‖x‖ ≤ δ}` and `i(S, B_δ(E₀), I) = 0`.
The first assertion is `AppE.exists_forall_fixed_eq_zero`. This file
proves the second, in the form used by hypothesis (ii) of Lemma D.1.3 for `θ = E₀`:
`i(S, I ∩ B_δ(0), I) = 0` for all small `δ > 0`.

Proof (the book's): for `y ∈ I \ {0}` and the homotopy `h(τ, x) = τ S(x) + (1 − τ) y`, there is
`δ₀ > 0` with `h(τ, x) ≠ x` for `τ ∈ [0, 1]`, `x ∈ C`, `0 < ‖x‖ < δ₀`
(`exists_affine_ne_of_tendsto`). Otherwise normalising a sequence of such points gives
`p ∈ C`, `‖p‖ = 1`, `α ≥ 0` with `p − F(p) = α y` (`F = (f₁, f₂)` from (H2)); a nonzero
component `p_i` with `p_i − f_i(p_i) = α y_i ∈ C_i` contradicts `r̃_{C_i}(f_i) > 1` by
Lemma B.4.8 (`IndexE15.bonsallConeSpectralRadius_le_of_smul_sub_mem`, the case `λ = 1`). Homotopy
invariance and the solution property of the index then give `i(S, B_δ(E₀), I) =
i(y, B_δ(E₀), I) = 0` since `y ∉ B_δ(E₀)`.

Readings and route differences.
* The book prints the closed ball `B_δ(E₀) = {x ∈ I : ‖x‖ ≤ δ}`; the index `i(f, U, K)` of
  Theorem A.2.4 is defined for `U` open relative to `K`, so the set here is the relatively open
  ball `I ∩ ball 0 δ`. The statement is given for every `δ ∈ (0, δ₀)` (the form of D.1.3(ii)).
* The index needs `S : Ū → I` compact; under (H1) this is `S(I)` with compact closure in `I`,
  supplied here as the two hypotheses `IsCompact (closure (S '' I))`,
  `closure (S '' I) ⊆ I` (as in Lemma D.1.3).
* The book takes `y = (y₁, y₂) ∈ I` with `y₁ ≠ 0 ≠ y₂`; any `y ∈ I \ {0}` works, and here
  `y = E₁ = (x̂₁, 0)` (`x̂₁ ≠ 0` because `r̃_{C₁}(f₁) > 1` forces `C₁ ≠ {0}`).
* Lemma B.4.8 is used only for `λ = 1 < r̃_{C_i}(f_i)`; both cases `α = 0` and `α > 0` of the
  book's argument are covered by `bonsallConeSpectralRadius_le_of_smul_sub_mem`.
* Completeness of `X_i` is not used.

## Main results

* `ReactionDiffusionLib.LamLou.IndexE15.exists_affine_ne_of_tendsto`
* `ReactionDiffusionLib.LamLou.IndexE15.isolated_and_index_inter_ball_eq_zero`: the
  isolation of `E₀` in `I` and `i(S, I ∩ B_δ(0), I) = 0` for small `δ`.
* `ReactionDiffusionLib.LamLou.IndexE15.leslieGower_index_inter_ball_eq_zero`: non-vacuity
  (the Leslie–Gower competition map).

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix E, hypothesis (H2) and Lemma E.1.5; Appendix B, Lemma B.4.8; Appendix A,
  Theorem A.2.4 and Corollary A.2.5; Appendix D, Lemma D.1.3.
-/

public section

namespace ReactionDiffusionLib.LamLou.IndexE15

open Set Filter Topology Metric
open ReactionDiffusionLib.LamLou.AppC ReactionDiffusionLib.LamLou.FixedPointIndex
open ReactionDiffusionLib.LamLou.DancerHess
open scoped Pointwise

section Product

variable {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] {C₁ : Set X₁} {C₂ : Set X₂}
  {S : X₁ × X₂ → X₁ × X₂} {f₁ : X₁ → X₁} {f₂ : X₂ → X₂}

/-- **The key estimate in the proof of Lam–Lou, Lemma E.1.5.** Under (H2), for every
`y ∈ C \ {0}` there is `δ₀ > 0` such that `τ S(x) + (1 − τ) y ≠ x` for all `τ ∈ [0, 1]` and all
`x ∈ C` with `0 < ‖x‖ < δ₀`. -/
theorem exists_affine_ne_of_tendsto (hC₁ : IsCone C₁) (hC₂ : IsCone C₂)
    (hSC : MapsTo S (C₁ ×ˢ C₂) (C₁ ×ˢ C₂)) (hScont : ContinuousOn S (C₁ ×ˢ C₂))
    (hf₁ : MapsTo f₁ C₁ C₁ ∧ IsCompactMapOn C₁ f₁ ∧
      (∀ x ∈ C₁, ∀ t : ℝ, 0 ≤ t → f₁ (t • x) = t • f₁ x) ∧
      (∀ x ∈ C₁, ∀ y ∈ C₁, y - x ∈ C₁ \ {0} → f₁ y - f₁ x ∈ interior C₁) ∧
      1 < bonsallConeSpectralRadius C₁ f₁)
    (hf₂ : MapsTo f₂ C₂ C₂ ∧ IsCompactMapOn C₂ f₂ ∧
      (∀ x ∈ C₂, ∀ t : ℝ, 0 ≤ t → f₂ (t • x) = t • f₂ x) ∧
      (∀ x ∈ C₂, ∀ y ∈ C₂, y - x ∈ C₂ \ {0} → f₂ y - f₂ x ∈ interior C₂) ∧
      1 < bonsallConeSpectralRadius C₂ f₂)
    (hL : Tendsto (fun x : X₁ × X₂ => ‖S x - (f₁ x.1, f₂ x.2)‖ / ‖x‖)
      (𝓝[C₁ ×ˢ C₂ \ {0}] 0) (𝓝 0))
    {y : X₁ × X₂} (hyC : y ∈ C₁ ×ˢ C₂) (hy0 : y ≠ 0) :
    ∃ δ₀ > (0 : ℝ), ∀ x ∈ C₁ ×ˢ C₂, x ≠ 0 → ‖x‖ < δ₀ →
      ∀ τ ∈ Icc (0 : ℝ) 1, τ • S x + (1 - τ) • y ≠ x := by
  obtain ⟨hf₁C, hf₁c, hom₁, hsm₁, hr₁⟩ := hf₁
  obtain ⟨hf₂C, hf₂c, hom₂, hsm₂, hr₂⟩ := hf₂
  set F : X₁ × X₂ → X₁ × X₂ := fun x => (f₁ x.1, f₂ x.2) with hFdef
  have hCsmul : ∀ x ∈ C₁ ×ˢ C₂, ∀ t : ℝ, 0 ≤ t → t • x ∈ C₁ ×ˢ C₂ :=
    fun x hx t ht => AppE.prod_smul_mem hC₁ hC₂ hx ht
  have hhom : ∀ x ∈ C₁ ×ˢ C₂, ∀ t : ℝ, 0 ≤ t → F (t • x) = t • F x :=
    fun x hx t ht => AppE.prod_map_smul hom₁ hom₂ hx ht
  have hS0 : S 0 = 0 :=
    AppE.map_zero_of_tendsto (F := F) (AppE.prod_zero_mem hC₁ hC₂) hCsmul hSC hScont hhom hL
  have hF0 : F 0 = 0 := by
    simpa using hhom 0 (AppE.prod_zero_mem hC₁ hC₂) 0 le_rfl
  by_contra hcon
  push Not at hcon
  choose x hxC hx0 hxδ τ hτ hfix using
    fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hd : ∀ n, 0 < ‖x n‖ := fun n => norm_pos_iff.2 (hx0 n)
  obtain ⟨z, hz⟩ : ∃ z : ℕ → X₁ × X₂, ∀ n, z n = ‖x n‖⁻¹ • x n := ⟨_, fun _ => rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℝ, ∀ n, β n = (1 - τ n) / ‖x n‖ := ⟨_, fun _ => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ → X₁ × X₂, ∀ n, e n = ‖x n‖⁻¹ • (S (x n) - F (x n)) :=
    ⟨_, fun _ => rfl⟩
  have hzC : ∀ n, z n ∈ C₁ ×ˢ C₂ := fun n => by
    rw [hz n]
    exact hCsmul _ (hxC n) _ (inv_nonneg.2 (hd n).le)
  have hz1 : ∀ n, ‖z n‖ = 1 := fun n => by
    rw [hz n, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hd n).le),
      inv_mul_cancel₀ (hd n).ne']
  have hβ0 : ∀ n, 0 ≤ β n := fun n => by
    rw [hβ n]
    exact div_nonneg (sub_nonneg.2 (hτ n).2) (hd n).le
  have hxlim0 : Tendsto x atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (hxδ n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hxlim : Tendsto x atTop (𝓝[C₁ ×ˢ C₂ \ {0}] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hxlim0, Eventually.of_forall fun n => ⟨hxC n, hx0 n⟩⟩
  -- the error term `e n = (S(x n) − F(x n)) / ‖x n‖` tends to `0`
  have hen : Tendsto (fun n => ‖e n‖) atTop (𝓝 0) := by
    refine (hL.comp hxlim).congr fun n => ?_
    simp only [Function.comp_apply]
    rw [he n, norm_smul, norm_inv, norm_norm, div_eq_inv_mul]
  have he0 : Tendsto e atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 hen
  -- the normalised equation `z n = τ n (F(z n) + e n) + β n y`
  have hid : ∀ n, z n = τ n • (F (z n) + e n) + β n • y := fun n => by
    have hFz : F (z n) = ‖x n‖⁻¹ • F (x n) := by
      rw [hz n]
      exact hhom _ (hxC n) _ (inv_nonneg.2 (hd n).le)
    have h1 : ‖x n‖⁻¹ • x n = ‖x n‖⁻¹ • (τ n • S (x n) + (1 - τ n) • y) := by
      rw [hfix n]
    rw [hFz, he n, hβ n, hz n, h1, div_eq_inv_mul]
    module
  -- compactness of `F` on the unit ball of `C`
  set Q := closure (f₁ '' (C₁ ∩ closedBall 0 1)) ×ˢ closure (f₂ '' (C₂ ∩ closedBall 0 1))
    with hQdef
  have hQ : IsCompact Q :=
    (hf₁c _ inter_subset_left (isBounded_closedBall.subset inter_subset_right)).prod
      (hf₂c _ inter_subset_left (isBounded_closedBall.subset inter_subset_right))
  have hFzQ : ∀ n, F (z n) ∈ Q := by
    intro n
    refine ⟨subset_closure ⟨(z n).1, ⟨(hzC n).1, ?_⟩, rfl⟩,
      subset_closure ⟨(z n).2, ⟨(hzC n).2, ?_⟩, rfl⟩⟩
    · rw [mem_closedBall, dist_zero_right]
      exact (norm_fst_le (z n)).trans (hz1 n).le
    · rw [mem_closedBall, dist_zero_right]
      exact (norm_snd_le (z n)).trans (hz1 n).le
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hQ.isBounded
  obtain ⟨E, hE⟩ := hen.bddAbove_range
  have hEn : ∀ n, ‖e n‖ ≤ E := fun n => hE ⟨n, rfl⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (hFzQ 0))
  have hE0 : 0 ≤ E := (norm_nonneg _).trans (hEn 0)
  have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy0
  -- boundedness of `β n`
  set Bβ : ℝ := (1 + M + E) / ‖y‖ with hBβ
  have hβB : ∀ n, β n ≤ Bβ := fun n => by
    rw [hBβ, le_div_iff₀ hyn]
    have h1 : β n • y = z n - τ n • (F (z n) + e n) := by
      rw [eq_sub_iff_add_eq, add_comm]
      exact (hid n).symm
    have h2 : ‖β n • y‖ = β n * ‖y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (hβ0 n)]
    have h3 : ‖τ n • (F (z n) + e n)‖ ≤ M + E := by
      rw [norm_smul, Real.norm_of_nonneg (hτ n).1]
      have h4 : ‖F (z n) + e n‖ ≤ M + E :=
        (norm_add_le _ _).trans (add_le_add (hM _ (hFzQ n)) (hEn n))
      calc τ n * ‖F (z n) + e n‖ ≤ 1 * (M + E) :=
            mul_le_mul (hτ n).2 h4 (norm_nonneg _) zero_le_one
        _ = M + E := one_mul _
    have h5 := norm_sub_le (z n) (τ n • (F (z n) + e n))
    rw [← h1, h2, hz1 n] at h5
    linarith
  -- `τ n → 1`
  have hτlim : Tendsto τ atTop (𝓝 1) := by
    have h1 : Tendsto (fun n => 1 - τ n) atTop (𝓝 0) := by
      have hB : Tendsto (fun n : ℕ => Bβ * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul Bβ
        rwa [mul_zero] at this
      refine squeeze_zero (fun n => sub_nonneg.2 (hτ n).2) (fun n => ?_) hB
      have h2 : 1 - τ n = β n * ‖x n‖ := by
        rw [hβ n, div_mul_cancel₀ _ (hd n).ne']
      rw [h2]
      exact mul_le_mul (hβB n) (hxδ n).le (norm_nonneg _) ((hβ0 n).trans (hβB n))
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  -- extraction
  obtain ⟨⟨w, α⟩, hwα, φ, hφ, hlim⟩ := (hQ.prod isCompact_Icc).tendsto_subseq
    (x := fun n => (F (z n), β n)) fun n => ⟨hFzQ n, hβ0 n, hβB n⟩
  have hα0 : 0 ≤ α := hwα.2.1
  have hw : Tendsto (fun n => F (z (φ n))) atTop (𝓝 w) :=
    (continuous_fst.tendsto _).comp hlim
  have hα : Tendsto (fun n => β (φ n)) atTop (𝓝 α) :=
    (continuous_snd.tendsto _).comp hlim
  have hzlim : Tendsto (fun n => z (φ n)) atTop (𝓝 (w + α • y)) := by
    have h := ((hτlim.comp hφ.tendsto_atTop).smul
      (hw.add (he0.comp hφ.tendsto_atTop))).add (hα.smul_const y)
    rw [one_smul, add_zero] at h
    exact h.congr fun n => (hid (φ n)).symm
  set p := w + α • y with hp
  have hpC : p ∈ C₁ ×ˢ C₂ :=
    ((AppC.isClosed hC₁).prod (AppC.isClosed hC₂)).mem_of_tendsto hzlim
      (Eventually.of_forall fun n => hzC (φ n))
  have hp1 : ‖p‖ = 1 :=
    tendsto_nhds_unique hzlim.norm (tendsto_const_nhds.congr fun n => (hz1 (φ n)).symm)
  have hFcont := AppE.continuousWithinAt_of_tendsto (F := F) hCsmul hScont hhom hS0 hF0 hL hpC
  have hFp : F p = w := by
    have h1 : Tendsto (fun n => F (z (φ n))) atTop (𝓝 (F p)) :=
      hFcont.tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hzlim, Eventually.of_forall fun n => hzC (φ n)⟩)
    exact tendsto_nhds_unique h1 hw
  have hpF : p - F p = α • y := by
    rw [hFp, hp]
    abel
  have hc₁ : (1 : ℝ) • p.1 - f₁ p.1 ∈ C₁ := by
    have := congrArg Prod.fst hpF
    simp only [Prod.fst_sub, Prod.smul_fst, hFdef] at this
    rw [one_smul, this]
    exact smul_mem hC₁ hα0 hyC.1
  have hc₂ : (1 : ℝ) • p.2 - f₂ p.2 ∈ C₂ := by
    have := congrArg Prod.snd hpF
    simp only [Prod.snd_sub, Prod.smul_snd, hFdef] at this
    rw [one_smul, this]
    exact smul_mem hC₂ hα0 hyC.2
  by_cases hp₁ : p.1 = 0
  · have hp₂ : p.2 ≠ 0 := by
      intro hp₂
      have : p = 0 := Prod.ext hp₁ hp₂
      rw [this, norm_zero] at hp1
      exact zero_ne_one hp1
    have := bonsallConeSpectralRadius_le_of_smul_sub_mem hC₂ hf₂C hf₂c hom₂ hsm₂ zero_le_one
      hpC.2 hp₂ hc₂
    rw [ENNReal.ofReal_one] at this
    exact absurd hr₂ (not_lt.2 this)
  · have := bonsallConeSpectralRadius_le_of_smul_sub_mem hC₁ hf₁C hf₁c hom₁ hsm₁ zero_le_one
      hpC.1 hp₁ hc₁
    rw [ENNReal.ofReal_one] at this
    exact absurd hr₁ (not_lt.2 this)

end Product

section Interval

variable {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  {P₁ C₁ : Set X₁} {P₂ C₂ : Set X₂} {S : X₁ × X₂ → X₁ × X₂} {xhat₁ : X₁} {xhat₂ : X₂}

omit [NormedSpace ℝ X₁] [NormedSpace ℝ X₂] in
/-- The relative boundary of `I ∩ B_δ(0)` lies on the sphere `‖x‖ = δ`. -/
theorem norm_eq_of_mem_relBoundary {I : Set (X₁ × X₂)} {x : X₁ × X₂} {δ : ℝ}
    (hx : x ∈ I ∩ closure (I ∩ ball 0 δ)) (hxU : x ∉ I ∩ ball 0 δ) : ‖x‖ = δ := by
  have h1 : x ∈ closedBall (0 : X₁ × X₂) δ :=
    closure_ball_subset_closedBall (closure_mono inter_subset_right hx.2)
  rw [mem_closedBall, dist_zero_right] at h1
  refine le_antisymm h1 (not_lt.mp fun h => hxU ⟨hx.1, ?_⟩)
  rwa [mem_ball, dist_zero_right]

/-- **Lam–Lou, Lemma E.1.5, both assertions in the form of hypothesis (ii) of Lemma D.1.3 for
`θ = E₀`.** Under the standing setting of Section E.1 and (H2), with `x̂_i ∈ Int C_i`, and with
`S(I)` relatively compact in `I = [E₂, E₁]_K` (from (H1)):
`E₀ = 0` is a fixed point of `S`, isolated among the fixed points in `I`, and
`i(S, I ∩ B_δ(0), I) = 0` for every sufficiently small `δ > 0`.

Here `I` is written `orderInterval K C E₂ E₁` with `K = P₁ ×ˢ (-P₂)`, `C = C₁ ×ˢ C₂`; it is the
same set as `orderIntervalK P₁ P₂ C₁ C₂ E₂ E₁` (both unfold to
`{z ∈ C | z - E₂ ∈ K ∧ E₁ - z ∈ K}`). `B_δ(E₀)` is the relatively open ball (see the module
docstring). -/
theorem isolated_and_index_inter_ball_eq_zero
    (hP₁ : IsSolidCone P₁) (hP₂ : IsSolidCone P₂) (hC₁ : IsSolidCone C₁) (hC₂ : IsSolidCone C₂)
    (hC₁P : C₁ ⊆ P₁) (hC₂P : C₂ ⊆ P₂) (hSC : MapsTo S (C₁ ×ˢ C₂) (C₁ ×ˢ C₂))
    (hScont : ContinuousOn S (C₁ ×ˢ C₂))
    (hS2 : ∃ f₁ : X₁ → X₁, ∃ f₂ : X₂ → X₂,
      (MapsTo f₁ C₁ C₁ ∧ IsCompactMapOn C₁ f₁ ∧
        (∀ x ∈ C₁, ∀ t : ℝ, 0 ≤ t → f₁ (t • x) = t • f₁ x) ∧
        (∀ x ∈ C₁, ∀ y ∈ C₁, y - x ∈ C₁ \ {0} → f₁ y - f₁ x ∈ interior C₁) ∧
        1 < bonsallConeSpectralRadius C₁ f₁) ∧
      (MapsTo f₂ C₂ C₂ ∧ IsCompactMapOn C₂ f₂ ∧
        (∀ x ∈ C₂, ∀ t : ℝ, 0 ≤ t → f₂ (t • x) = t • f₂ x) ∧
        (∀ x ∈ C₂, ∀ y ∈ C₂, y - x ∈ C₂ \ {0} → f₂ y - f₂ x ∈ interior C₂) ∧
        1 < bonsallConeSpectralRadius C₂ f₂) ∧
      Tendsto (fun x : X₁ × X₂ => ‖S x - (f₁ x.1, f₂ x.2)‖ / ‖x‖) (𝓝[C₁ ×ˢ C₂ \ {0}] 0) (𝓝 0))
    (hxhat : xhat₁ ∈ interior C₁ ∧ xhat₂ ∈ interior C₂)
    (hc : IsCompact (closure (S '' orderInterval (P₁ ×ˢ (-P₂)) (C₁ ×ˢ C₂)
      ((0 : X₁), xhat₂) (xhat₁, (0 : X₂)))))
    (hcl : closure (S '' orderInterval (P₁ ×ˢ (-P₂)) (C₁ ×ˢ C₂)
      ((0 : X₁), xhat₂) (xhat₁, (0 : X₂))) ⊆
      orderInterval (P₁ ×ˢ (-P₂)) (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) (xhat₁, (0 : X₂))) :
    (S 0 = 0 ∧ ∃ δ > (0 : ℝ), ∀ x ∈ orderInterval (P₁ ×ˢ (-P₂)) (C₁ ×ˢ C₂)
      ((0 : X₁), xhat₂) (xhat₁, (0 : X₂)), S x = x → ‖x - 0‖ < δ → x = 0) ∧
    ∃ δ₀ > (0 : ℝ), ∀ δ, 0 < δ → δ < δ₀ →
      index S (orderInterval (P₁ ×ˢ (-P₂)) (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) (xhat₁, (0 : X₂)) ∩
        ball 0 δ) (orderInterval (P₁ ×ˢ (-P₂)) (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) (xhat₁, (0 : X₂)))
        = 0 := by
  set I := orderInterval (P₁ ×ˢ (-P₂)) (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) (xhat₁, (0 : X₂))
    with hIdef
  obtain ⟨f₁, f₂, hf₁, hf₂, hL⟩ := hS2
  have hS0 : S 0 = 0 :=
    AppE.map_zero_of_tendsto (F := fun x : X₁ × X₂ => (f₁ x.1, f₂ x.2))
      (AppE.prod_zero_mem hC₁.1 hC₂.1) (fun x hx t ht => AppE.prod_smul_mem hC₁.1 hC₂.1 hx ht)
      hSC hScont (fun x hx t ht => AppE.prod_map_smul hf₁.2.2.1 hf₂.2.2.1 hx ht) hL
  have hxhat₁0 : xhat₁ ≠ 0 := by
    obtain ⟨e, -, he0⟩ := exists_mem_ne_zero_of_one_lt hf₁.1 hf₁.2.2.2.2
    intro h
    exact zero_notMem_interior hC₁.1 he0 (h ▸ hxhat.1)
  set y : X₁ × X₂ := (xhat₁, 0) with hydef
  have hy0 : y ≠ 0 := fun h => hxhat₁0 (congrArg Prod.fst h)
  have hyC : y ∈ C₁ ×ˢ C₂ := ⟨interior_subset hxhat.1, zero_mem hC₂.1⟩
  have hyI : y ∈ I := by
    refine ⟨hyC, ?_, ?_⟩
    · refine ⟨by simpa [hydef] using hC₁P (interior_subset hxhat.1), ?_⟩
      simpa [hydef] using hC₂P (interior_subset hxhat.2)
    · simp only [hydef, sub_self]
      exact ⟨AppC.zero_mem hP₁.1, by simpa using AppC.zero_mem hP₂.1⟩
  obtain ⟨δ₁, hδ₁, hcore⟩ :=
    exists_affine_ne_of_tendsto hC₁.1 hC₂.1 hSC hScont hf₁ hf₂ hL hyC hy0
  refine ⟨⟨hS0, δ₁, hδ₁, fun x hx hSx hxδ => ?_⟩, ?_⟩
  · by_contra hx0
    exact hcore x hx.1 hx0 (by simpa using hxδ) 1 ⟨zero_le_one, le_rfl⟩ (by simpa using hSx)
  have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy0
  refine ⟨min δ₁ ‖y‖, lt_min hδ₁ hyn, fun δ hδ hδlt => ?_⟩
  have hIconv : Convex ℝ I := by
    have hK : Convex ℝ (P₁ ×ˢ (-P₂)) := hP₁.1.1.2.prod hP₂.1.1.2.neg
    have hC : Convex ℝ (C₁ ×ˢ C₂) := hC₁.1.1.2.prod hC₂.1.1.2
    intro a ha b hb s t hs ht hst
    obtain rfl : t = 1 - s := by linarith
    refine ⟨hC ha.1 hb.1 hs ht hst, ?_, ?_⟩
    · have h : s • a + (1 - s) • b - ((0 : X₁), xhat₂) =
          s • (a - ((0 : X₁), xhat₂)) + (1 - s) • (b - ((0 : X₁), xhat₂)) := by module
      rw [h]
      exact hK ha.2.1 hb.2.1 hs ht hst
    · have h : (xhat₁, (0 : X₂)) - (s • a + (1 - s) • b) =
          s • ((xhat₁, (0 : X₂)) - a) + (1 - s) • ((xhat₁, (0 : X₂)) - b) := by module
      rw [h]
      exact hK ha.2.2 hb.2.2 hs ht hst
  have hb : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ I ∩ closure (I ∩ ball 0 δ), x ∉ I ∩ ball 0 δ →
      τ • S x + (1 - τ) • y ≠ x := by
    intro τ hτ x hx hxU
    have hxn := norm_eq_of_mem_relBoundary hx hxU
    refine hcore x hx.1.1 (fun h => ?_) ?_ τ hτ
    · rw [h, norm_zero] at hxn
      linarith
    · rw [hxn]
      exact lt_of_lt_of_le hδlt (min_le_left _ _)
  have hadm : Admissible S (I ∩ ball 0 δ) I :=
    Admissible.of_selfMap (isRelOpen_inter isOpen_ball) (hScont.mono fun x hx => hx.1) hc hcl
      (fun x hx => subset_closure (mem_image_of_mem S hx)) fun x hx hxU => by
        simpa using hb 1 ⟨zero_le_one, le_rfl⟩ x hx hxU
  refine index_eq_zero_of_affine_const hIconv hadm hyI (fun h => ?_) hb
  have h2 := h.2
  rw [mem_ball, dist_zero_right] at h2
  have := min_le_right δ₁ ‖y‖
  linarith

end Interval

/-! ### Non-vacuity: the Leslie–Gower competition map -/

private theorem leslieGower_mem_Icc {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    leslieGower p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  obtain ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩ := hp
  have hd₁ : 0 < 1 + p.1 + p.2 / 2 := by positivity
  have hd₂ : 0 < 1 + p.1 / 2 + p.2 := by positivity
  refine ⟨⟨by unfold leslieGower; positivity, ?_⟩, ⟨by unfold leslieGower; positivity, ?_⟩⟩
  · change 2 * p.1 / (1 + p.1 + p.2 / 2) ≤ 1
    rw [div_le_one hd₁]
    linarith
  · change 2 * p.2 / (1 + p.1 / 2 + p.2) ≤ 1
    rw [div_le_one hd₂]
    linarith

private theorem orderInterval_leslieGower :
    orderInterval (Ici (0 : ℝ) ×ˢ (-Ici (0 : ℝ))) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))
      ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ)) = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  ext ⟨u, v⟩
  simp only [orderInterval, mem_ofPred_eq, mem_prod, mem_Ici, Prod.mk_sub_mk, Set.mem_neg,
    mem_Icc]
  constructor
  · rintro ⟨⟨hu, hv⟩, ⟨-, h1⟩, ⟨h2, -⟩⟩
    exact ⟨⟨hu, by linarith⟩, ⟨hv, by linarith⟩⟩
  · rintro ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩
    refine ⟨⟨hu0, hv0⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- **Non-vacuity** of `isolated_and_index_inter_ball_eq_zero`: for the Leslie–Gower map
`(x, y) ↦ (2x / (1 + x + y/2), 2y / (1 + x/2 + y))` on `[0, ∞)²` (`x̂₁ = x̂₂ = 1`,
`I = [0, 1]²`) all hypotheses hold, so `E₀` is isolated in `I` and
`i(S, I ∩ B_δ(0), I) = 0` for small `δ > 0`. -/
theorem leslieGower_index_inter_ball_eq_zero :
    ∃ δ₀ > (0 : ℝ), ∀ δ, 0 < δ → δ < δ₀ →
      index leslieGower
        (orderInterval (Ici (0 : ℝ) ×ˢ (-Ici (0 : ℝ))) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))
          ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ)) ∩ ball 0 δ)
        (orderInterval (Ici (0 : ℝ) ×ˢ (-Ici (0 : ℝ))) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))
          ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ))) = 0 := by
  have hS := leslieGower_isCompetitionSystem
  have hsub : closure (leslieGower '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) ⊆
      Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    closure_minimal (image_subset_iff.2 fun p hp => leslieGower_mem_Icc hp)
      (isClosed_Icc.prod isClosed_Icc)
  refine (isolated_and_index_inter_ball_eq_zero hS.solid_P₁ hS.solid_P₂ hS.solid_C₁
    hS.solid_C₂ hS.C₁_subset hS.C₂_subset hS.mapsTo hS.continuousOn hS.h2
    ⟨hS.h3_mem₁, hS.h3_mem₂⟩ ?_ ?_).2
  · rw [orderInterval_leslieGower]
    exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_closure hsub
  · rw [orderInterval_leslieGower]
    exact hsub

end ReactionDiffusionLib.LamLou.IndexE15

end
