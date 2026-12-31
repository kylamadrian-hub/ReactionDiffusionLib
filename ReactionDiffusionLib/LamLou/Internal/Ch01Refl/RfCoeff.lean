/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Refl.RfEquation
import Mathlib.Topology.Instances.Matrix

/-!
# Coefficients of the reflected equation: ellipticity, bounds, measurability (internal)

On `B_{ρ₁} × (0, T)` (`ρ₁ < ρ`, `F` a Neumann chart on `B_ρ`), with the bound `K` of
`exists_chart_bounds`: `cA` is uniformly elliptic with constant `1/(n² K² + 1)` and bounded by
`n K²`; `‖cB‖ ≤ n² (n³ K³ + Λ) K` and `|cC| ≤ Λ` when `‖b‖, |c| ≤ Λ` on `Ω × (0, T]`; all
coefficients are a.e. strongly measurable (`cA` and `cB` jump across `{z₀ = 0}`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Refl.rf_coeff`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Refl

open MeasureTheory Set Filter TopologicalSpace Metric Matrix
open ReactionDiffusionLib.ParabolicEmbedding.Bounded
open scoped ENNReal NNReal Topology

variable {n : ℕ}

local notation "𝕏" => EuclideanSpace ℝ (Fin n) × ℝ
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

theorem norm_le_of_abs_le {x : 𝔼} {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, |x i| ≤ B) :
    ‖x‖ ≤ n * B := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin n, B ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [Real.norm_eq_abs, ← sq_abs (|x i|), abs_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = n * B ^ 2 := by simp
    _ ≤ (n * B) ^ 2 := by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · simp [h0]
        · have : (1 : ℝ) ≤ n := by exact_mod_cast h0
          nlinarith [sq_nonneg B]

theorem continuousOn_Mf (hn : 0 < n) {Ω : Set 𝔼} {x₀ : 𝔼} {ρ : ℝ} {F : 𝔼 → 𝔼}
    (hF : IsNeumannChart hn Ω x₀ ρ F) : ContinuousOn (Mf F) (ball 0 ρ) :=
  continuousOn_pi.2 fun k => continuousOn_pi.2 fun i =>
    (contDiffOn_sd isOpen_ball (contDiffOn_component hF.contDiffOn i) k).continuousOn

theorem continuousOn_Mf_inv (hn : 0 < n) {Ω : Set 𝔼} {x₀ : 𝔼} {ρ : ℝ} {F : 𝔼 → 𝔼}
    (hF : IsNeumannChart hn Ω x₀ ρ F) : ContinuousOn (fun z => (Mf F z)⁻¹) (ball 0 ρ) := by
  intro z hz
  have hFd : DifferentiableAt ℝ F z :=
    (hF.contDiffOn.differentiableOn (by norm_num) z hz).differentiableAt (isOpen_ball.mem_nhds hz)
  have hdet : (Mf F z).det ≠ 0 := by rw [det_Mf hFd]; exact hF.det_ne z hz
  refine ((continuousAt_matrix_inv _ ?_).comp_continuousWithinAt (continuousOn_Mf hn hF z hz))
  rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet

theorem continuousOn_Hf (hn : 0 < n) {Ω : Set 𝔼} {x₀ : 𝔼} {ρ : ℝ} {F : 𝔼 → 𝔼}
    (hF : IsNeumannChart hn Ω x₀ ρ F) (k l i : Fin n) :
    ContinuousOn (fun z => Hf F z k l i) (ball 0 ρ) :=
  ((contDiffOn_sd isOpen_ball (contDiffOn_component hF.contDiffOn i) k)
    |>.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_apply continuousOn_const

theorem mem_ball_fold (hn : 0 < n) {ρ : ℝ} {z : 𝔼} (hz : z ∈ ball (0 : 𝔼) ρ) :
    fold hn z ∈ ball (0 : 𝔼) ρ := by
  simpa [mem_ball, dist_zero_right, norm_fold] using hz

theorem continuousOn_fold_comp {ρ ρ₁ : ℝ} (hn : 0 < n) (hρ₁ : ρ₁ ≤ ρ) {T : Set ℝ}
    {g : 𝔼 → ℝ} (hg : ContinuousOn g (ball 0 ρ)) :
    ContinuousOn (fun Z : 𝕏 => g (fold hn Z.1)) (ball 0 ρ₁ ×ˢ T) :=
  hg.comp ((continuous_fold hn).comp continuous_fst).continuousOn fun _ hZ =>
    ball_subset_ball hρ₁ (mem_ball_fold hn hZ.1)

/-- **Properties of the coefficients of the reflected equation.** -/
theorem rf_coeff (hn : 0 < n) {Ω : Set 𝔼} {x₀ : 𝔼} {ρ ρ₁ : ℝ} {F : 𝔼 → 𝔼}
    (hF : IsNeumannChart hn Ω x₀ ρ F) (hρ₁ : ρ₁ < ρ) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ z ∈ closedBall (0 : 𝔼) ρ₁, (∀ k i, |jac F k i z| ≤ K) ∧
      (∀ k l i, |Hf F z k l i| ≤ K) ∧ (∀ i k, |(Mf F z)⁻¹ i k| ≤ K) ∧ IsUnit (Mf F z).det)
    {T Λ : ℝ} {b : 𝕏 → 𝔼} {c : 𝕏 → ℝ}
    (hbc : ContinuousOn b (closure Ω ×ˢ Icc 0 T)) (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 T))
    (hbd : ∀ X ∈ Ω ×ˢ Ioc 0 T, ‖b X‖ ≤ Λ ∧ |c X| ≤ Λ) :
    (∀ X ∈ ball (0 : 𝔼) ρ₁ ×ˢ Ioo 0 T, ∀ ξ : 𝔼,
      1 / ((n : ℝ) ^ 2 * K ^ 2 + 1) * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, cA hn F X i k * ξ i * ξ k) ∧
    (∀ X ∈ ball (0 : 𝔼) ρ₁ ×ˢ Ioo 0 T,
      (∀ i k, |cA hn F X i k| ≤ n * K ^ 2 + n ^ 2 * ((n ^ 3 * K ^ 3 + |Λ|) * K) + |Λ|) ∧
      ‖cB hn F b X‖ ≤ n * K ^ 2 + n ^ 2 * ((n ^ 3 * K ^ 3 + |Λ|) * K) + |Λ| ∧
      |cC hn F c X| ≤ n * K ^ 2 + n ^ 2 * ((n ^ 3 * K ^ 3 + |Λ|) * K) + |Λ|) ∧
    (∀ i k, AEStronglyMeasurable (fun X => cA hn F X i k)
      (volume.restrict (ball (0 : 𝔼) ρ₁ ×ˢ Ioo 0 T))) ∧
    (∀ i, AEStronglyMeasurable (fun X => cB hn F b X i)
      (volume.restrict (ball (0 : 𝔼) ρ₁ ×ˢ Ioo 0 T))) ∧
    AEStronglyMeasurable (cC hn F c) (volume.restrict (ball (0 : 𝔼) ρ₁ ×ˢ Ioo 0 T)) := by
  set Q : Set 𝕏 := ball (0 : 𝔼) ρ₁ ×ˢ Ioo 0 T with hQ
  have hQm : MeasurableSet Q := measurableSet_ball.prod measurableSet_Ioo
  set L : ℝ := n * K ^ 2 + n ^ 2 * ((n ^ 3 * K ^ 3 + |Λ|) * K) + |Λ| with hL
  have hfK : ∀ X ∈ Q, fold hn X.1 ∈ closedBall (0 : 𝔼) ρ₁ := fun X hX =>
    ball_subset_closedBall (mem_ball_fold hn hX.1)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  -- bounds on `coefA`, `coefH`, `coefB`
  have hAb : ∀ X ∈ Q, ∀ k l, |coefA (Mf F (fold hn X.1)) k l| ≤ n * K ^ 2 := by
    intro X hX k l
    obtain ⟨-, -, hP, -⟩ := hK _ (hfK X hX)
    unfold coefA
    calc |∑ i, (Mf F (fold hn X.1))⁻¹ i k * (Mf F (fold hn X.1))⁻¹ i l|
        ≤ ∑ i, |(Mf F (fold hn X.1))⁻¹ i k * (Mf F (fold hn X.1))⁻¹ i l| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, K ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [abs_mul, sq]; exact mul_le_mul (hP i k) (hP i l) (abs_nonneg _) hK0
      _ = n * K ^ 2 := by simp
  have hHb : ∀ X ∈ Q, ∀ i, |coefH (Mf F (fold hn X.1)) (Hf F (fold hn X.1)) i| ≤
      n ^ 3 * K ^ 3 := by
    intro X hX i
    obtain ⟨-, hH, -, -⟩ := hK _ (hfK X hX)
    unfold coefH
    calc |∑ k, ∑ l, coefA (Mf F (fold hn X.1)) k l * Hf F (fold hn X.1) k l i|
        ≤ ∑ k, ∑ l, |coefA (Mf F (fold hn X.1)) k l * Hf F (fold hn X.1) k l i| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
            Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _k : Fin n, ∑ _l : Fin n, n * K ^ 2 * K := Finset.sum_le_sum fun k _ =>
          Finset.sum_le_sum fun l _ => by
            rw [abs_mul]; exact mul_le_mul (hAb X hX k l) (hH k l i) (abs_nonneg _) (by positivity)
      _ = n ^ 3 * K ^ 3 := by simp; ring
  have hBb : ∀ X ∈ Q, X.1 ⟨0, hn⟩ ≠ 0 → ∀ m,
      |cB0 hn F b X m| ≤ n * ((n ^ 3 * K ^ 3 + |Λ|) * K) := by
    intro X hX hX0 m
    obtain ⟨-, -, hP, -⟩ := hK _ (hfK X hX)
    have hFΩ : F (fold hn X.1) ∈ Ω := hF.mem_of_pos _
      (ball_subset_ball hρ₁.le (mem_ball_fold hn hX.1))
      (by rw [fold_apply_zero]; exact abs_pos.2 hX0)
    have hbX := (hbd (F (fold hn X.1), X.2) ⟨hFΩ, Ioo_subset_Ioc_self hX.2⟩).1
    unfold cB0 coefB
    rw [abs_neg]
    calc |∑ i, (coefH (Mf F (fold hn X.1)) (Hf F (fold hn X.1)) i +
            b (F (fold hn X.1), X.2) i) * (Mf F (fold hn X.1))⁻¹ i m|
        ≤ ∑ i, |(coefH (Mf F (fold hn X.1)) (Hf F (fold hn X.1)) i +
            b (F (fold hn X.1), X.2) i) * (Mf F (fold hn X.1))⁻¹ i m| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, (n ^ 3 * K ^ 3 + |Λ|) * K := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          refine mul_le_mul ((abs_add_le _ _).trans (add_le_add (hHb X hX i) ?_)) (hP i m)
            (abs_nonneg _) (by positivity)
          rw [← Real.norm_eq_abs]
          exact (PiLp.norm_apply_le _ i).trans (hbX.trans (le_abs_self _))
      _ = n * ((n ^ 3 * K ^ 3 + |Λ|) * K) := by simp
  have hp1 : 0 ≤ (n : ℝ) ^ 2 * ((n ^ 3 * K ^ 3 + |Λ|) * K) := by positivity
  have hp2 : 0 ≤ (n : ℝ) * K ^ 2 := by positivity
  have hL1 : n * K ^ 2 ≤ L := by rw [hL]; linarith [abs_nonneg Λ]
  have hL3 : |Λ| ≤ L := by rw [hL]; linarith
  refine ⟨fun X hX ξ => ?_, fun X hX => ⟨fun i k => ?_, ?_, ?_⟩, fun i k => ?_, fun i => ?_, ?_⟩
  · -- ellipticity
    obtain ⟨hJ, -, -, hU⟩ := hK _ (hfK X hX)
    set ξ' : 𝔼 := WithLp.toLp 2 fun k => sg hn k X.1 * ξ k with hξ'
    have hnorm : ‖ξ'‖ = ‖ξ‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hξ', PiLp.toLp_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_sg, one_mul]
    have h := coefA_elliptic (Mf F (fold hn X.1)) hU (K := K) (fun k i => hJ k i) ξ'
    rw [hnorm] at h
    refine h.trans (le_of_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_))
    simp only [cA, of_apply, hξ', PiLp.toLp_apply]
    ring
  · simp only [cA, of_apply, abs_mul, abs_sg, one_mul]
    exact (hAb X hX i k).trans hL1
  · refine (norm_le_of_abs_le (B := n * ((n ^ 3 * K ^ 3 + |Λ|) * K)) (by positivity)
      fun m => ?_).trans ?_
    · rw [cB_apply]
      by_cases hX0 : X.1 ⟨0, hn⟩ = 0
      · rw [indicator_of_notMem (by simpa using hX0)]; simp only [abs_zero]; positivity
      · rw [indicator_of_mem (show X ∈ {Z : 𝕏 | Z.1 ⟨0, hn⟩ ≠ 0} from hX0), abs_mul, abs_sg,
          one_mul]
        exact hBb X hX hX0 m
    · rw [hL]; nlinarith [abs_nonneg Λ]
  · unfold cC
    by_cases hX0 : X.1 ⟨0, hn⟩ = 0
    · rw [indicator_of_notMem (by simpa using hX0)]; simp only [abs_zero]; positivity
    · rw [indicator_of_mem (show X ∈ {Z : 𝕏 | Z.1 ⟨0, hn⟩ ≠ 0} from hX0), abs_neg]
      have hFΩ : F (fold hn X.1) ∈ Ω := hF.mem_of_pos _
        (ball_subset_ball hρ₁.le (mem_ball_fold hn hX.1))
        (by rw [fold_apply_zero]; exact abs_pos.2 hX0)
      exact (hbd (F (fold hn X.1), X.2) ⟨hFΩ, Ioo_subset_Ioc_self hX.2⟩).2.trans
        ((le_abs_self _).trans hL3)
  · -- measurability of `cA`
    have hsg : ∀ j, AEStronglyMeasurable (fun X : 𝕏 => sg hn j X.1) (volume.restrict Q) :=
      fun j => ((measurable_sg hn j).comp measurable_fst).aestronglyMeasurable
    have hc : ContinuousOn (fun X : 𝕏 => coefA (Mf F (fold hn X.1)) i k) Q := by
      unfold coefA
      refine continuousOn_finsetSum _ fun j _ => ?_
      exact (continuousOn_fold_comp hn hρ₁.le (g := fun z => (Mf F z)⁻¹ j i)
        ((continuous_apply_apply j i).comp_continuousOn (continuousOn_Mf_inv hn hF))).mul
        (continuousOn_fold_comp hn hρ₁.le (g := fun z => (Mf F z)⁻¹ j k)
        ((continuous_apply_apply j k).comp_continuousOn (continuousOn_Mf_inv hn hF)))
    exact ((hsg i).mul (hsg k)).mul (hc.aestronglyMeasurable hQm)
  · -- measurability of `cB`
    have hmapc : ContinuousOn (fun X : 𝕏 => (F (fold hn X.1), X.2)) Q := by
      refine ContinuousOn.prodMk ?_ continuous_snd.continuousOn
      exact hF.contDiffOn.continuousOn.comp ((continuous_fold hn).comp continuous_fst).continuousOn
        fun X hX => ball_subset_ball hρ₁.le (mem_ball_fold hn hX.1)
    have hmaps : MapsTo (fun X : 𝕏 => (F (fold hn X.1), X.2)) Q (closure Ω ×ˢ Icc 0 T) :=
      fun X hX => ⟨mem_closure_F_fold hn hF (ball_subset_ball hρ₁.le hX.1),
        Ioo_subset_Icc_self hX.2⟩
    have hbQ : ∀ j, ContinuousOn (fun X : 𝕏 => b (F (fold hn X.1), X.2) j) Q := fun j =>
      ((PiLp.continuous_apply 2 _ j).comp_continuousOn (hbc.comp hmapc hmaps))
    have hc : ContinuousOn (fun X : 𝕏 => cB0 hn F b X i) Q := by
      unfold cB0 coefB coefH coefA
      refine ContinuousOn.neg (continuousOn_finsetSum _ fun j _ => ?_)
      refine ContinuousOn.mul (ContinuousOn.add (continuousOn_finsetSum _ fun k _ =>
        continuousOn_finsetSum _ fun l _ => ?_) (hbQ j)) ?_
      · refine ContinuousOn.mul (continuousOn_finsetSum _ fun a _ => ?_)
          (continuousOn_fold_comp hn hρ₁.le (continuousOn_Hf hn hF k l j))
        exact (continuousOn_fold_comp hn hρ₁.le (g := fun z => (Mf F z)⁻¹ a k)
          ((continuous_apply_apply a k).comp_continuousOn (continuousOn_Mf_inv hn hF))).mul
          (continuousOn_fold_comp hn hρ₁.le (g := fun z => (Mf F z)⁻¹ a l)
          ((continuous_apply_apply a l).comp_continuousOn (continuousOn_Mf_inv hn hF)))
      · exact continuousOn_fold_comp hn hρ₁.le (g := fun z => (Mf F z)⁻¹ j i)
          ((continuous_apply_apply j i).comp_continuousOn (continuousOn_Mf_inv hn hF))
    have hset : MeasurableSet {Z : 𝕏 | Z.1 ⟨0, hn⟩ ≠ 0} :=
      (measurableSet_eq_fun ((EuclideanSpace.proj (⟨0, hn⟩ : Fin n) : 𝔼 →L[ℝ] ℝ)
        |>.continuous.measurable.comp measurable_fst) measurable_const).compl
    simp only [cB_apply]
    exact ((((measurable_sg hn i).comp measurable_fst).aestronglyMeasurable).mul
      (hc.aestronglyMeasurable hQm)).indicator hset
  · -- measurability of `cC`
    have hmapc : ContinuousOn (fun X : 𝕏 => (F (fold hn X.1), X.2)) Q := by
      refine ContinuousOn.prodMk ?_ continuous_snd.continuousOn
      exact hF.contDiffOn.continuousOn.comp ((continuous_fold hn).comp continuous_fst).continuousOn
        fun X hX => ball_subset_ball hρ₁.le (mem_ball_fold hn hX.1)
    have hmaps : MapsTo (fun X : 𝕏 => (F (fold hn X.1), X.2)) Q (closure Ω ×ˢ Icc 0 T) :=
      fun X hX => ⟨mem_closure_F_fold hn hF (ball_subset_ball hρ₁.le hX.1),
        Ioo_subset_Icc_self hX.2⟩
    have hset : MeasurableSet {Z : 𝕏 | Z.1 ⟨0, hn⟩ ≠ 0} :=
      (measurableSet_eq_fun ((EuclideanSpace.proj (⟨0, hn⟩ : Fin n) : 𝔼 →L[ℝ] ℝ)
        |>.continuous.measurable.comp measurable_fst) measurable_const).compl
    exact (((hcc.comp hmapc hmaps).neg).aestronglyMeasurable hQm).indicator hset

end ReactionDiffusionLib.LamLou.Internal.Ch01Refl

end
