/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.HeatKernelDuhamel.ExpWeightedHeatBounds
public import ReactionDiffusionLib.Foundations.HeatKernelDuhamel.CutoffRemovalBounds

/-!
# Weighted equicontinuity

Let `u` satisfy the Duhamel representation

    u(t, z) = ∫ G(D(t−s), z + c(t−s) − x) u(s, x) dx
              + ∫_s^t ∫ G(D(t−τ), z + c(t−τ) − x) g(τ, x) dx dτ

with `|u| ≤ A decayWeight`, `|g| ≤ B decayWeight` (and global bounds, for integrability). Then

* `weighted_equicontinuous_space`: `|u(τ, a) − u(τ, b)| ≤ ε decayWeight a` once `|a − b| < η`,
  uniformly in `τ`;
* `weighted_equicontinuous_char`: `|u(τ + δ, y − cδ) − u(τ, y)| ≤ ε decayWeight y` once
  `0 ≤ δ ≤ δ₀`.

The constants depend only on `D, c, λ, r, A, B`, so the bounds are uniform over families of
solutions with common constants.
-/

public section

namespace ReactionDiffusionLib.Heat

open Set MeasureTheory Real Filter Topology Function

variable {lam : ℝ} {r : ℕ}

/-- **Weighted Lipschitz bound for heat convolutions.** For `|a − b| ≤ 1` and `|φ| ≤ A decayWeight`,
with weighted moments `M₀`, `M₁` of `G(2T)`. -/
theorem abs_conv_sub_conv_decayWeight_le (hlam : 0 ≤ lam) {T M₀ M₁ : ℝ} (hT : 0 < T)
    (hM₀ : (∫ z, heatKernel (2 * T) z * growthWeight lam r z) ≤ M₀)
    (hM₁ : (∫ z, |z| * (heatKernel (2 * T) z * growthWeight lam r z)) ≤ M₁)
    {φ : ℝ → ℝ} {A : ℝ} (hφ : AEStronglyMeasurable φ volume)
    (hA : ∀ x, |φ x| ≤ A * decayWeight lam r x) {a b : ℝ} (hab : |a - b| ≤ 1) :
    |(∫ x, heatKernel T (a - x) * φ x) - ∫ x, heatKernel T (b - x) * φ x| ≤
      |a - b| * (A * decayWeight lam r a) * (√2 * exp (1 / (4 * T)) / (2 * T) * (M₁ + M₀)) := by
  have hA0 : 0 ≤ A := by
    have := (abs_nonneg _).trans (hA 0)
    exact nonneg_of_mul_nonneg_left this (decayWeight_pos 0)
  set K := √2 * exp (1 / (4 * T)) / (2 * T)
  have hK : 0 ≤ K := by positivity
  set E : ℝ → ℝ := fun u => (|u| * (heatKernel (2 * T) u * growthWeight lam r u) +
    heatKernel (2 * T) u * growthWeight lam r u)
  have hEi : Integrable E :=
      (integrable_abs_hk_growthWeight (lam := lam) (r := r) (by positivity)).add
    (integrable_hk_growthWeight (lam := lam) (r := r) (by positivity))
  have hEint : ∫ u, E u ≤ M₁ + M₀ := by
    simp only [E]
    rw [integral_add (integrable_abs_hk_growthWeight
        (by positivity)) (integrable_hk_growthWeight (by positivity))]
    linarith
  rw [← integral_sub (integrable_conv_decayWeight hlam hT hφ hA a)
      (integrable_conv_decayWeight hlam hT hφ hA b)]
  have hpt : ∀ x, |heatKernel T (a - x) * φ x - heatKernel T (b - x) * φ x| ≤
      |a - b| * (A * decayWeight lam r a) * K * E (a - x) := by
    intro x
    rw [← sub_mul, abs_mul]
    have h1 := abs_hk_sub_le hT hab x
    have h2 : |φ x| ≤ A * decayWeight lam r a * growthWeight lam r (a - x) := by
      have := decayWeight_le (r := r) hlam x a
      have h3 : growthWeight lam r (x - a) = growthWeight lam r
          (a - x) := by rw [← growthWeight_neg, neg_sub]
      rw [h3] at this
      calc |φ x| ≤ A * decayWeight lam r x := hA x
        _ ≤ A * (decayWeight lam r a * growthWeight lam r (a - x)) :=
            mul_le_mul_of_nonneg_left this hA0
        _ = _ := by ring
    have hEge : (|a - x| + 1) * (heatKernel (2 * T) (a - x) * growthWeight lam r (a - x)) =
        E (a - x) := by
      simp only [E]; ring
    calc |heatKernel T (a - x) - heatKernel T (b - x)| * |φ x|
        ≤ (|a - b| * ((|a - x| + 1) / (2 * T) * √2 * exp (1 / (4 * T)) *
            heatKernel (2 * T) (a - x))) * (A * decayWeight lam r a * growthWeight lam r (a - x)) :=
          mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (abs_nonneg _)
            (mul_nonneg (by positivity : (0 : ℝ) ≤ (|a - x| + 1) / (2 * T) * √2 *
              exp (1 / (4 * T))) (heatKernel_nonneg _ _)))
      _ = |a - b| * (A * decayWeight lam r a) * K *
            ((|a - x| + 1) * (heatKernel (2 * T) (a - x) * growthWeight lam r (a - x))) := by
          simp only [K]; field_simp
      _ = _ := by rw [hEge]
  calc |∫ x, (heatKernel T (a - x) * φ x - heatKernel T (b - x) * φ x)|
      ≤ ∫ x, |heatKernel T (a - x) * φ x - heatKernel T (b - x) * φ x| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x, |a - b| * (A * decayWeight lam r a) * K * E (a - x) :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
          ((hEi.comp_sub_left a).const_mul _) (Eventually.of_forall hpt)
    _ = |a - b| * (A * decayWeight lam r a) * K * ∫ u, E u := by
        rw [integral_const_mul]
        congr 1
        exact integral_sub_left_eq_self E volume a
    _ ≤ |a - b| * (A * decayWeight lam r a) * K * (M₁ + M₀) :=
        mul_le_mul_of_nonneg_left hEint
          (mul_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg hA0 (decayWeight_pos a).le)) hK)
    _ = _ := by simp only [K]; ring

/-- `decayWeight (a + w) ≤ decayWeight a · growthWeight w`. -/
theorem decayWeight_add_le (hlam : 0 ≤ lam) (a w : ℝ) : decayWeight lam r
    (a + w) ≤ decayWeight lam r a * growthWeight lam r w := by
  have := decayWeight_le (r := r) hlam (a + w) a
  rwa [add_sub_cancel_left] at this

theorem nonneg_of_abs_le_mul_decayWeight {φ : ℝ → ℝ} {A : ℝ}
    (hA : ∀ x, |φ x| ≤ A * decayWeight lam r x) :
    0 ≤ A :=
  nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hA 0)) (decayWeight_pos 0)

/-- The inner Duhamel integral is bounded by `B M₀ decayWeight` of its center. -/
theorem abs_inner_le (hlam : 0 ≤ lam) {D c B M₀ t τ z : ℝ} (hD : 0 < D) (hτ : τ ≤ t)
    (hM₀ : 0 < t - τ → (∫ w, heatKernel (D * (t - τ)) w * growthWeight lam r w) ≤ M₀)
    (hM₀0 : 0 ≤ M₀)
    {g : ℝ → ℝ → ℝ} (hgB : ∀ τ x, |g τ x| ≤ B * decayWeight lam r x) :
    |∫ x, heatKernel (D * (t - τ)) (z + c * (t - τ) - x) * g τ x| ≤
      B * M₀ * decayWeight lam r (z + c * (t - τ)) := by
  have hB0 : 0 ≤ B := nonneg_of_abs_le_mul_decayWeight (hgB 0)
  rcases hτ.lt_or_eq with hlt | heq
  · have hs : 0 < t - τ := sub_pos.2 hlt
    exact abs_conv_decayWeight_le hlam (by positivity) (hM₀ hs) (hgB τ) _
  · subst heq
    simp only [sub_self, mul_zero, heatKernel_zero, zero_mul, integral_zero, abs_zero]
    exact mul_nonneg (mul_nonneg hB0 hM₀0) (decayWeight_pos _).le

/-- `κ(T) = √2 e^{1/(4T)}/(2T) (M₁ √(2D) + M₀)`. -/
@[expose] noncomputable def equiConst (D M₀ M₁ T : ℝ) : ℝ :=
  √2 * exp (1 / (4 * T)) / (2 * T) * (M₁ * √(2 * D) + M₀)

theorem equiConst_nonneg {D M₀ M₁ T : ℝ} (hT : 0 < T) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) :
    0 ≤ equiConst D M₀ M₁ T := by unfold equiConst; positivity

theorem equiConst_anti {D M₀ M₁ T T' : ℝ} (hT : 0 < T) (hTT : T ≤ T') (hM₀ : 0 ≤ M₀)
    (hM₁ : 0 ≤ M₁) : equiConst D M₀ M₁ T' ≤ equiConst D M₀ M₁ T := by
  unfold equiConst
  have hT' : 0 < T' := lt_of_lt_of_le hT hTT
  have e1 : exp (1 / (4 * T')) ≤ exp (1 / (4 * T)) := exp_le_exp.2 (by gcongr)
  have e2 : 1 / (2 * T') ≤ 1 / (2 * T) := by gcongr
  have e3 : 0 ≤ M₁ * √(2 * D) + M₀ := by positivity
  calc √2 * exp (1 / (4 * T')) / (2 * T') * (M₁ * √(2 * D) + M₀)
      = √2 * exp (1 / (4 * T')) * (1 / (2 * T')) * (M₁ * √(2 * D) + M₀) := by ring
    _ ≤ √2 * exp (1 / (4 * T)) * (1 / (2 * T)) * (M₁ * √(2 * D) + M₀) := by gcongr
    _ = _ := by ring

/-- Weighted moments up to `2D`, in the form used below. -/
@[expose] def MomentsUpTo (lam : ℝ) (r : ℕ) (D M₀ M₁ : ℝ) : Prop :=
  ∀ T, 0 < T → T ≤ 2 * D → (∫ z, heatKernel T z * growthWeight lam r z) ≤ M₀ ∧
    (∫ z, |z| * (heatKernel T z * growthWeight lam r z)) ≤ M₁ * √T

/-- Spatial difference of a heat convolution at time step `T ∈ (0, D]`. -/
theorem conv_diff_le (hlam : 0 ≤ lam) {D M₀ M₁ T c A : ℝ} (hD : 0 < D) (hT : 0 < T)
    (hTD : T ≤ D) (hM₁ : 0 ≤ M₁) (hmom : MomentsUpTo lam r D M₀ M₁) {φ : ℝ → ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hA : ∀ x, |φ x| ≤ A * decayWeight lam r x) {a b w : ℝ}
    (hab : |a - b| ≤ 1) (hw : |w| ≤ |c|) :
    |(∫ x, heatKernel T (a + w - x) * φ x) - ∫ x, heatKernel T (b + w - x) * φ x| ≤
      |a - b| * A * growthWeight lam r c * equiConst D M₀ M₁ T * decayWeight lam r a := by
  have hA0 : 0 ≤ A := nonneg_of_abs_le_mul_decayWeight hA
  obtain ⟨hm0, hm1⟩ := hmom (2 * T) (by positivity) (by linarith)
  have hm1' : (∫ z, |z| * (heatKernel (2 * T) z * growthWeight lam r z)) ≤ M₁ * √(2 * D) :=
    hm1.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith)) hM₁)
  have h := abs_conv_sub_conv_decayWeight_le (T := T) hlam hT hm0 hm1' hφ hA
      (a := a + w) (b := b + w)
    (by rwa [show a + w - (b + w) = a - b by ring])
  rw [show a + w - (b + w) = a - b by ring] at h
  have hρ : decayWeight lam r (a + w) ≤ decayWeight lam r a * growthWeight lam r c :=
    (decayWeight_add_le hlam a w).trans (mul_le_mul_of_nonneg_left (growthWeight_mono hlam hw)
        (decayWeight_pos a).le)
  have hk0 : 0 ≤ √2 * exp (1 / (4 * T)) / (2 * T) * (M₁ * √(2 * D) + M₀) := by
    have : 0 ≤ M₀ := (integral_nonneg fun z => mul_nonneg (heatKernel_nonneg _ _)
      (growthWeight_pos z).le).trans hm0
    positivity
  calc _ ≤ _ := h
    _ ≤ |a - b| * (A * (decayWeight lam r a * growthWeight lam r c)) *
          (√2 * exp (1 / (4 * T)) / (2 * T) * (M₁ * √(2 * D) + M₀)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hρ hA0) (abs_nonneg _)) hk0
    _ = _ := by unfold equiConst; ring

/-- The far part of the Duhamel difference (`s₀ ≤ τ − τ' ≤ 1`). -/
private theorem inner_diff_far (hlam : 0 ≤ lam) {D M₀ M₁ c B s₀ τ τ' : ℝ}
    (hD : 0 < D) (hs₀ : 0 < s₀)
    (hσ : s₀ ≤ τ - τ') (hσ1 : τ - τ' ≤ 1) (hM₁ : 0 ≤ M₁) (hmom : MomentsUpTo lam r D M₀ M₁)
    {g : ℝ → ℝ → ℝ} (hgm : Measurable (uncurry g)) (hgB : ∀ τ x, |g τ x| ≤ B * decayWeight lam r x)
    {a b : ℝ} (hab : |a - b| ≤ 1) :
    |(∫ x, heatKernel (D * (τ - τ')) (a + c * (τ - τ') - x) * g τ' x) -
      ∫ x, heatKernel (D * (τ - τ')) (b + c * (τ - τ') - x) * g τ' x| ≤
      |a - b| * B * growthWeight lam r c * equiConst D M₀ M₁ (D * s₀) * decayWeight lam r a := by
  have hσ0 : 0 < τ - τ' := lt_of_lt_of_le hs₀ hσ
  have hB0 : 0 ≤ B := nonneg_of_abs_le_mul_decayWeight (hgB 0)
  have hM₀ : 0 ≤ M₀ := (integral_nonneg fun z => mul_nonneg (heatKernel_nonneg _ _)
    (growthWeight_pos z).le).trans (hmom D hD (by linarith)).1
  have h := conv_diff_le (T := D * (τ - τ')) (c := c) hlam hD (by positivity) (by nlinarith) hM₁
    hmom ((hgm.comp measurable_prodMk_left).aestronglyMeasurable) (hgB τ') hab
    (w := c * (τ - τ')) (by rw [abs_mul, abs_of_pos hσ0]; nlinarith [abs_nonneg c])
  have hk := equiConst_anti (D := D) (T := D * s₀) (T' := D * (τ - τ')) (by positivity)
    (by nlinarith) hM₀ hM₁
  have h0 : 0 ≤ |a - b| * B * growthWeight lam r c := by
    have := (growthWeight_pos (lam := lam) (r := r) c).le
    positivity
  calc _ ≤ _ := h
    _ ≤ |a - b| * B * growthWeight lam r c * equiConst D M₀ M₁ (D * s₀) * decayWeight lam r a :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk h0) (decayWeight_pos a).le

/-- The near part of the Duhamel difference (`0 ≤ τ − τ' ≤ 1`). -/
private theorem inner_diff_near (hlam : 0 ≤ lam) {D M₀ M₁ c B τ τ' : ℝ} (hD : 0 < D)
    (hσ0 : 0 ≤ τ - τ') (hσ1 : τ - τ' ≤ 1) (hmom : MomentsUpTo lam r D M₀ M₁) (hM₀ : 0 ≤ M₀)
    {g : ℝ → ℝ → ℝ} (hgB : ∀ τ x, |g τ x| ≤ B * decayWeight lam r x) {a b : ℝ} (hab : |a - b| ≤ 1) :
    |(∫ x, heatKernel (D * (τ - τ')) (a + c * (τ - τ') - x) * g τ' x) -
      ∫ x, heatKernel (D * (τ - τ')) (b + c * (τ - τ') - x) * g τ' x| ≤
      2 * B * M₀ * growthWeight lam r (1 + |c|) * decayWeight lam r a := by
  have hB0 : 0 ≤ B := nonneg_of_abs_le_mul_decayWeight (hgB 0)
  have hmom' : 0 < τ - τ' → (∫ w, heatKernel (D * (τ - τ')) w * growthWeight lam r w) ≤ M₀ :=
    fun hs => (hmom (D * (τ - τ')) (by positivity) (by nlinarith)).1
  have ha := abs_inner_le (r := r) (c := c) (z := a) hlam hD (by linarith : τ' ≤ τ) hmom' hM₀ hgB
  have hb := abs_inner_le (r := r) (c := c) (z := b) hlam hD (by linarith : τ' ≤ τ) hmom' hM₀ hgB
  have h1c : (0 : ℝ) ≤ 1 + |c| := by positivity
  have hρa : decayWeight lam r (a + c * (τ - τ')) ≤ decayWeight lam r a * growthWeight lam r
      (1 + |c|) := by
    refine (decayWeight_add_le hlam a _).trans (mul_le_mul_of_nonneg_left
        (growthWeight_mono hlam ?_)
      (decayWeight_pos a).le)
    rw [abs_mul, abs_of_nonneg hσ0, abs_of_nonneg h1c]
    nlinarith [abs_nonneg c]
  have hρb : decayWeight lam r (b + c * (τ - τ')) ≤ decayWeight lam r a * growthWeight lam r
      (1 + |c|) := by
    have e : b + c * (τ - τ') = a + ((b - a) + c * (τ - τ')) := by ring
    rw [e]
    refine (decayWeight_add_le hlam a _).trans (mul_le_mul_of_nonneg_left
        (growthWeight_mono hlam ?_)
      (decayWeight_pos a).le)
    rw [abs_of_nonneg h1c]
    have := abs_add_le (b - a) (c * (τ - τ'))
    rw [abs_mul, abs_of_nonneg hσ0, abs_sub_comm] at this
    nlinarith [abs_nonneg c]
  have hBM : 0 ≤ B * M₀ := mul_nonneg hB0 hM₀
  calc _ ≤ _ := abs_sub _ _
    _ ≤ B * M₀ * (decayWeight lam r a * growthWeight lam r (1 + |c|)) +
          B * M₀ * (decayWeight lam r a * growthWeight lam r (1 + |c|)) :=
        add_le_add (ha.trans (mul_le_mul_of_nonneg_left hρa hBM))
          (hb.trans (mul_le_mul_of_nonneg_left hρb hBM))
    _ = _ := by ring

private theorem exists_moments {D : ℝ} (hD : 0 < D) :
    ∃ M₀ M₁, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ MomentsUpTo lam r D M₀ M₁ := by
  obtain ⟨M₀, M₁, h0, h1, h⟩ := exists_hk_growthWeight_moments (lam := lam) (r := r)
    (by positivity : (0 : ℝ) < 2 * D)
  exact ⟨M₀, M₁, h0, h1, h⟩

/-- The Duhamel difference over a unit step. -/
private theorem duh_diff_le (hlam : 0 ≤ lam) {D M₀ M₁ c B F s₀ τ : ℝ} (hD : 0 < D) (hs₀ : 0 < s₀)
    (hs₀1 : s₀ ≤ 1) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hmom : MomentsUpTo lam r D M₀ M₁)
    {g : ℝ → ℝ → ℝ} (hgm : Measurable (uncurry g)) (hgF : ∀ τ x, |g τ x| ≤ F)
    (hgB : ∀ τ x, |g τ x| ≤ B * decayWeight lam r x) {a b : ℝ} (hab : |a - b| ≤ 1) :
    |(∫ τ' in (τ - 1)..τ, ∫ x, heatKernel (D * (τ - τ')) (a + c * (τ - τ') - x) * g τ' x) -
      ∫ τ' in (τ - 1)..τ, ∫ x, heatKernel (D * (τ - τ')) (b + c * (τ - τ') - x) * g τ' x| ≤
      |a - b| * B * growthWeight lam r c * equiConst D M₀ M₁ (D * s₀) * decayWeight lam r a +
        s₀ * (2 * B * M₀ * growthWeight lam r (1 + |c|)) * decayWeight lam r a := by
  set Ia : ℝ → ℝ := fun τ' => ∫ x, heatKernel (D * (τ - τ')) (a + c * (τ - τ') - x) * g τ' x
  set Ib : ℝ → ℝ := fun τ' => ∫ x, heatKernel (D * (τ - τ')) (b + c * (τ - τ') - x) * g τ' x
  have iA := intervalIntegrable_kernelInner (c := c) (z := a) hD (by linarith : τ - 1 ≤ τ) hgm hgF
  have iB := intervalIntegrable_kernelInner (c := c) (z := b) hD (by linarith : τ - 1 ≤ τ) hgm hgF
  have iAB : IntervalIntegrable (fun τ' => Ia τ' - Ib τ') volume (τ - 1) τ := iA.sub iB
  rw [← intervalIntegral.integral_sub iA iB,
    ← intervalIntegral.integral_add_adjacent_intervals (b := τ - s₀)
      (iAB.mono_set (by
        rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
        exact Icc_subset_Icc le_rfl (by linarith)))
      (iAB.mono_set (by
        rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
        exact Icc_subset_Icc (by linarith) le_rfl))]
  have hP1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := τ - 1) (b := τ - s₀)
    (f := fun τ' => Ia τ' - Ib τ')
    (C := |a - b| * B * growthWeight lam r c * equiConst D M₀ M₁ (D * s₀) * decayWeight lam r a)
        fun τ' hτ' => by
      rw [uIoc_of_le (by linarith)] at hτ'
      rw [Real.norm_eq_abs]
      exact inner_diff_far hlam hD hs₀ (by linarith [hτ'.2]) (by linarith [hτ'.1]) hM₁ hmom hgm
        hgB hab
  have hP2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := τ - s₀) (b := τ)
    (f := fun τ' => Ia τ' - Ib τ') (C := 2 * B * M₀ * growthWeight lam r (1 + |c|) *
        decayWeight lam r a)
    fun τ' hτ' => by
      rw [uIoc_of_le (by linarith)] at hτ'
      rw [Real.norm_eq_abs]
      exact inner_diff_near hlam hD (by linarith [hτ'.2]) (by linarith [hτ'.1]) hmom hM₀ hgB hab
  rw [Real.norm_eq_abs] at hP1 hP2
  rw [show |τ - s₀ - (τ - 1)| = 1 - s₀ by
    rw [show τ - s₀ - (τ - 1) = 1 - s₀ by ring, abs_of_nonneg (by linarith)]] at hP1
  rw [show |τ - (τ - s₀)| = s₀ by rw [sub_sub_cancel, abs_of_pos hs₀]] at hP2
  have hB0 : 0 ≤ B := nonneg_of_abs_le_mul_decayWeight (hgB 0)
  have hK0 : 0 ≤ |a - b| * B * growthWeight lam r c * equiConst D M₀ M₁ (D * s₀) *
      decayWeight lam r a := by
    have := (growthWeight_pos (lam := lam) (r := r) c).le
    have := equiConst_nonneg (D := D) (T := D * s₀) (by positivity) hM₀ hM₁
    have := (decayWeight_pos (lam := lam) (r := r) a).le
    positivity
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ |a - b| * B * growthWeight lam r c * equiConst D M₀ M₁ (D * s₀) *
        decayWeight lam r a * (1 - s₀) +
          2 * B * M₀ * growthWeight lam r (1 + |c|) * decayWeight lam r a * s₀ := add_le_add hP1 hP2
    _ ≤ _ := by nlinarith

/-- **Weighted equicontinuity in space.** -/
theorem weighted_equicontinuous_space {D c A B F : ℝ} (hD : 0 < D) (hlam : 0 ≤ lam)
    {u g : ℝ → ℝ → ℝ}
    (hum : Measurable (uncurry u)) (hgm : Measurable (uncurry g)) (hgF : ∀ τ x, |g τ x| ≤ F)
    (huA : ∀ τ x, |u τ x| ≤ A * decayWeight lam r x)
    (hgB : ∀ τ x, |g τ x| ≤ B * decayWeight lam r x)
    (hrep : ∀ s t z, s < t → u t z =
      (∫ x, heatKernel (D * (t - s)) (z + c * (t - s) - x) * u s x) +
        ∫ τ in s..t, ∫ x, heatKernel (D * (t - τ)) (z + c * (t - τ) - x) * g τ x) :
    ∀ ε > 0, ∃ η > 0, ∀ τ a b, |a - b| < η → |u τ a - u τ b| ≤ ε * decayWeight lam r a := by
  intro ε hε
  have hA0 : 0 ≤ A := nonneg_of_abs_le_mul_decayWeight (huA 0)
  have hB0 : 0 ≤ B := nonneg_of_abs_le_mul_decayWeight (hgB 0)
  obtain ⟨M₀, M₁, hM₀, hM₁, hmom⟩ := exists_moments (lam := lam) (r := r) hD
  set ω₁ := growthWeight lam r (1 + |c|)
  set ωc := growthWeight lam r c
  have hω₁ : 0 < ω₁ := growthWeight_pos _
  have hωc : 0 < ωc := growthWeight_pos _
  set s₀ := min 1 (ε / (4 * B * M₀ * ω₁ + 1))
  have hs₀ : 0 < s₀ := lt_min one_pos (by positivity)
  have hs₀1 : s₀ ≤ 1 := min_le_left _ _
  have hs₀ε : s₀ * (2 * B * M₀ * ω₁) ≤ ε / 2 := by
    have h1 : s₀ ≤ ε / (4 * B * M₀ * ω₁ + 1) := min_le_right _ _
    have h2 : 0 ≤ 2 * B * M₀ * ω₁ := by positivity
    calc s₀ * (2 * B * M₀ * ω₁) ≤ ε / (4 * B * M₀ * ω₁ + 1) * (2 * B * M₀ * ω₁) :=
          mul_le_mul_of_nonneg_right h1 h2
      _ ≤ ε / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  set κD := equiConst D M₀ M₁ D
  set κs := equiConst D M₀ M₁ (D * s₀)
  have hκD : 0 ≤ κD := equiConst_nonneg hD hM₀ hM₁
  have hκs : 0 ≤ κs := equiConst_nonneg (by positivity) hM₀ hM₁
  set Λ := A * ωc * κD + B * ωc * κs + 1
  have hΛ : 0 < Λ := by positivity
  refine ⟨min 1 (ε / (2 * Λ)), lt_min one_pos (by positivity), fun τ a b hab => ?_⟩
  have hab1 : |a - b| ≤ 1 := (hab.trans_le (min_le_left _ _)).le
  have habΛ : |a - b| * Λ ≤ ε / 2 := by
    have h := (hab.trans_le (min_le_right _ _)).le
    calc |a - b| * Λ ≤ ε / (2 * Λ) * Λ := mul_le_mul_of_nonneg_right h hΛ.le
      _ = ε / 2 := by field_simp
  rw [hrep (τ - 1) τ a (by linarith), hrep (τ - 1) τ b (by linarith)]
  simp only [show τ - (τ - 1) = 1 by ring, mul_one]
  have h1 := conv_diff_le (T := D) (c := c) hlam hD hD le_rfl hM₁ hmom
    ((hum.comp measurable_prodMk_left).aestronglyMeasurable) (huA (τ - 1)) hab1 (w := c)
    le_rfl
  have h2 := duh_diff_le (c := c) (τ := τ) hlam hD hs₀ hs₀1 hM₀ hM₁ hmom hgm hgF hgB hab1
  have hρ := (decayWeight_pos (lam := lam) (r := r) a).le
  have e : ((∫ x, heatKernel D (a + c - x) * u (τ - 1) x) +
      ∫ τ' in (τ - 1)..τ, ∫ x, heatKernel (D * (τ - τ')) (a + c * (τ - τ') - x) * g τ' x) -
      ((∫ x, heatKernel D (b + c - x) * u (τ - 1) x) +
      ∫ τ' in (τ - 1)..τ, ∫ x, heatKernel (D * (τ - τ')) (b + c * (τ - τ') - x) * g τ' x) =
      ((∫ x, heatKernel D (a + c - x) * u (τ - 1) x) -
        ∫ x, heatKernel D (b + c - x) * u (τ - 1) x) +
      ((∫ τ' in (τ - 1)..τ, ∫ x, heatKernel (D * (τ - τ')) (a + c * (τ - τ') - x) * g τ' x) -
        ∫ τ' in (τ - 1)..τ, ∫ x, heatKernel (D * (τ - τ')) (b + c * (τ - τ') - x) * g τ' x) := by
    ring
  rw [e]
  have hsum : |a - b| * A * ωc * κD * decayWeight lam r a +
      (|a - b| * B * ωc * κs * decayWeight lam r a + s₀ * (2 * B * M₀ * ω₁) * decayWeight lam r a) ≤
      ε * decayWeight lam r a := by
    have k1 : |a - b| * (A * ωc * κD + B * ωc * κs) ≤ ε / 2 := by
      have := habΛ; simp only [Λ] at this; nlinarith [abs_nonneg (a - b)]
    nlinarith
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add h1 h2
    _ ≤ _ := hsum

/-- The first term of the characteristic step: `|∫ G(T, y−x)(u(x) − u(y)) dx|`. -/
private theorem conv_sub_self_rho_le (hlam : 0 ≤ lam) {D M₀ M₁ T A ε η : ℝ} (hT : 0 < T)
    (hTD : T ≤ 2 * D) (hmom : MomentsUpTo lam r D M₀ M₁) (hη : 0 < η) {φ : ℝ → ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hA : ∀ x, |φ x| ≤ A * decayWeight lam r x) {y : ℝ}
    (hnear : ∀ x, |y - x| < η → |φ y - φ x| ≤ ε * decayWeight lam r y) (hε : 0 ≤ ε) :
    |(∫ x, heatKernel T (y - x) * φ x) - φ y| ≤
      (ε + 2 * A / η * (M₁ * √T)) * decayWeight lam r y := by
  have hA0 : 0 ≤ A := nonneg_of_abs_le_mul_decayWeight hA
  have hρ := (decayWeight_pos (lam := lam) (r := r) y).le
  have hI1 := integrable_conv_decayWeight hlam hT hφ hA y
  have hI2 : Integrable fun x => heatKernel T (y - x) * φ y :=
    (integrable_heatKernel_sub hT y).mul_const _
  have e1 : φ y = ∫ x, heatKernel T (y - x) * φ y := by
    rw [integral_mul_const, integral_heatKernel_sub hT, one_mul]
  have hJ : Integrable fun x => |y - x| * (heatKernel T (y - x) * growthWeight lam r (y - x)) :=
    (integrable_abs_hk_growthWeight (lam := lam) (r := r) hT).comp_sub_left y
  have hpt : ∀ x, |heatKernel T (y - x) * φ x - heatKernel T (y - x) * φ y| ≤
      ε * decayWeight lam r y * heatKernel T (y - x) +
        2 * A / η * decayWeight lam r y *
            (|y - x| * (heatKernel T (y - x) * growthWeight lam r (y - x))) := by
    intro x
    rw [← mul_sub, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
    have hG := heatKernel_nonneg T (y - x)
    by_cases hx : |y - x| < η
    · have h := hnear x hx
      rw [abs_sub_comm] at h
      have : 0 ≤ 2 * A / η * decayWeight lam r y * (|y - x| * (heatKernel T (y - x) *
          growthWeight lam r (y - x))) := by
        have := (growthWeight_pos (lam := lam) (r := r) (y - x)).le
        positivity
      nlinarith
    · replace hx := not_lt.mp hx
      have h1 : |φ x - φ y| ≤ A * decayWeight lam r x + A * decayWeight lam r y :=
        (abs_sub _ _).trans (add_le_add (hA x) (hA y))
      have h2 : decayWeight lam r x ≤ decayWeight lam r y * growthWeight lam r (y - x) := by
        have := decayWeight_le (r := r) hlam x y
        rwa [show x - y = -(y - x) by ring, growthWeight_neg] at this
      have h3 : 1 ≤ growthWeight lam r (y - x) := one_le_growthWeight hlam _
      have h4 : 1 ≤ |y - x| / η := by rw [le_div_iff₀ hη]; linarith
      have h5 : |φ x - φ y| ≤ 2 * A / η * decayWeight lam r y *
          (|y - x| * growthWeight lam r (y - x)) := by
        calc |φ x - φ y| ≤ A * (decayWeight lam r y *
            growthWeight lam r (y - x)) + A * decayWeight lam r y * 1 := by
              nlinarith [mul_le_mul_of_nonneg_left h2 hA0]
          _ ≤ A * (decayWeight lam r y * growthWeight lam r (y - x)) + A * decayWeight lam r y *
              growthWeight lam r (y - x) := by
              gcongr
          _ = 2 * A * decayWeight lam r y * growthWeight lam r (y - x) * 1 := by ring
          _ ≤ 2 * A * decayWeight lam r y * growthWeight lam r (y - x) * (|y - x| / η) := by
              have := (growthWeight_pos (lam := lam) (r := r) (y - x)).le
              exact mul_le_mul_of_nonneg_left h4 (by positivity)
          _ = _ := by field_simp
      have : 0 ≤ ε * decayWeight lam r y * heatKernel T (y - x) := by positivity
      calc heatKernel T (y - x) * |φ x - φ y|
          ≤ heatKernel T (y - x) * (2 * A / η * decayWeight lam r y *
              (|y - x| * growthWeight lam r (y - x))) :=
            mul_le_mul_of_nonneg_left h5 hG
        _ = 2 * A / η * decayWeight lam r y *
            (|y - x| * (heatKernel T (y - x) * growthWeight lam r (y - x))) := by
            ring
        _ ≤ _ := by linarith
  obtain ⟨-, hm1⟩ := hmom T hT hTD
  have hJint : ∫ x, |y - x| * (heatKernel T (y - x) * growthWeight lam r (y - x)) ≤ M₁ * √T := by
    rw [integral_sub_left_eq_self (fun z => |z| * (heatKernel T z * growthWeight lam r z)) volume y]
    exact hm1
  rw [e1, ← integral_sub hI1 hI2]
  calc |∫ x, (heatKernel T (y - x) * φ x - heatKernel T (y - x) * φ y)|
      ≤ ∫ x, |heatKernel T (y - x) * φ x - heatKernel T (y - x) * φ y| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x, (ε * decayWeight lam r y * heatKernel T (y - x) +
          2 * A / η * decayWeight lam r y *
              (|y - x| * (heatKernel T (y - x) * growthWeight lam r (y - x)))) :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
          (((integrable_heatKernel_sub hT y).const_mul _).add (hJ.const_mul _))
          (Eventually.of_forall hpt)
    _ = ε * decayWeight lam r y * 1 + 2 * A / η * decayWeight lam r y *
          ∫ x, |y - x| * (heatKernel T (y - x) * growthWeight lam r (y - x)) := by
        rw [integral_add ((integrable_heatKernel_sub hT y).const_mul _) (hJ.const_mul _),
          integral_const_mul, integral_const_mul, integral_heatKernel_sub hT]
    _ ≤ ε * decayWeight lam r y * 1 + 2 * A / η * decayWeight lam r y * (M₁ * √T) := by
        gcongr
    _ = _ := by ring

/-- The Duhamel term over `[τ, τ + δ]`, at the point `y − cδ`. -/
private theorem duh_char_le (hlam : 0 ≤ lam) {D M₀ M₁ c B τ δ y : ℝ} (hD : 0 < D) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hmom : MomentsUpTo lam r D M₀ M₁) (hM₀ : 0 ≤ M₀) {g : ℝ → ℝ → ℝ}
    (hgB : ∀ τ x, |g τ x| ≤ B * decayWeight lam r x) :
    |∫ τ' in τ..(τ + δ), ∫ x, heatKernel (D * (τ + δ - τ'))
        (y - c * δ + c * (τ + δ - τ') - x) * g τ' x| ≤
      B * M₀ * growthWeight lam r c * decayWeight lam r y * δ := by
  have hB0 : 0 ≤ B := nonneg_of_abs_le_mul_decayWeight (hgB 0)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := τ) (b := τ + δ)
    (f := fun τ' => ∫ x, heatKernel (D * (τ + δ - τ')) (y - c * δ + c * (τ + δ - τ') - x) *
      g τ' x) (C := B * M₀ * growthWeight lam r c * decayWeight lam r y) fun τ' hτ' => by
      rw [uIoc_of_le (by linarith)] at hτ'
      obtain ⟨hl, hr⟩ := hτ'
      have hmom' : 0 < τ + δ - τ' →
          (∫ w, heatKernel (D * (τ + δ - τ')) w * growthWeight lam r w) ≤ M₀ :=
        fun hs => (hmom _ (by positivity) (by nlinarith)).1
      have ha := abs_inner_le (r := r) (c := c) (z := y - c * δ) hlam hD hr hmom' hM₀ hgB
      have hρ : decayWeight lam r (y - c * δ + c * (τ + δ - τ')) ≤ decayWeight lam r y *
          growthWeight lam r c := by
        have e : y - c * δ + c * (τ + δ - τ') = y + c * (τ - τ') := by ring
        rw [e]
        refine (decayWeight_add_le hlam y _).trans (mul_le_mul_of_nonneg_left
            (growthWeight_mono hlam ?_)
          (decayWeight_pos y).le)
        rw [abs_mul]
        have : |τ - τ'| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        nlinarith [abs_nonneg c, abs_nonneg (τ - τ')]
      rw [Real.norm_eq_abs]
      calc _ ≤ _ := ha
        _ ≤ B * M₀ * (decayWeight lam r y * growthWeight lam r c) :=
            mul_le_mul_of_nonneg_left hρ (mul_nonneg hB0 hM₀)
        _ = _ := by ring
  rw [Real.norm_eq_abs, show |τ + δ - τ| = δ by rw [add_sub_cancel_left, abs_of_pos hδ]] at h
  exact h

/-- **Weighted equicontinuity along characteristics.** -/
theorem weighted_equicontinuous_char {D c A B F : ℝ} (hD : 0 < D) (hlam : 0 ≤ lam) {u g : ℝ → ℝ → ℝ}
    (hum : Measurable (uncurry u)) (hgm : Measurable (uncurry g)) (hgF : ∀ τ x, |g τ x| ≤ F)
    (huA : ∀ τ x, |u τ x| ≤ A * decayWeight lam r x)
    (hgB : ∀ τ x, |g τ x| ≤ B * decayWeight lam r x)
    (hrep : ∀ s t z, s < t → u t z =
      (∫ x, heatKernel (D * (t - s)) (z + c * (t - s) - x) * u s x) +
        ∫ τ in s..t, ∫ x, heatKernel (D * (t - τ)) (z + c * (t - τ) - x) * g τ x) :
    ∀ ε > 0, ∃ δ₀ > 0, ∀ τ y δ, 0 ≤ δ → δ ≤ δ₀ →
      |u (τ + δ) (y - c * δ) - u τ y| ≤ ε * decayWeight lam r y := by
  intro ε hε
  have hA0 : 0 ≤ A := nonneg_of_abs_le_mul_decayWeight (huA 0)
  have hB0 : 0 ≤ B := nonneg_of_abs_le_mul_decayWeight (hgB 0)
  obtain ⟨η, hη, hsp⟩ :=
      weighted_equicontinuous_space hD hlam hum hgm hgF huA hgB hrep (ε / 2) (by positivity)
  obtain ⟨M₀, M₁, hM₀, hM₁, hmom⟩ := exists_moments (lam := lam) (r := r) hD
  set K₁ := 2 * A / η * (M₁ * √D)
  set K₂ := B * M₀ * growthWeight lam r c
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₂ : 0 ≤ K₂ := by have := (growthWeight_pos (lam := lam) (r := r) c).le; positivity
  set δ₀ := min 1 (min ((ε / (4 * (K₁ + 1))) ^ 2) (ε / (4 * (K₂ + 1))))
  have hδ₀ : 0 < δ₀ := lt_min one_pos (lt_min (by positivity) (by positivity))
  refine ⟨δ₀, hδ₀, fun τ y δ hδ hδδ => ?_⟩
  rcases hδ.lt_or_eq with hδp | hδz
  swap
  · subst hδz; simp only [add_zero, mul_zero, sub_zero, sub_self, abs_zero]
    exact mul_nonneg hε.le (decayWeight_pos y).le
  have hδ1 : δ ≤ 1 := hδδ.trans (min_le_left _ _)
  rw [hrep τ (τ + δ) (y - c * δ) (by linarith)]
  simp only [show τ + δ - τ = δ by ring, show y - c * δ + c * δ = y by ring]
  have h1 := conv_sub_self_rho_le (T := D * δ) (ε := ε / 2) hlam (by positivity)
    (by nlinarith) hmom hη ((hum.comp measurable_prodMk_left).aestronglyMeasurable) (huA τ)
    (fun x hx => hsp τ y x hx) (by positivity)
  have h2 := duh_char_le (c := c) (τ := τ) (y := y) hlam hD hδp hδ1 hmom hM₀ hgB
  have hsq : √(D * δ) = √D * √δ := sqrt_mul hD.le δ
  have hsδ : √δ ≤ ε / (4 * (K₁ + 1)) := by
    have : δ ≤ (ε / (4 * (K₁ + 1))) ^ 2 := hδδ.trans ((min_le_right _ _).trans (min_le_left _ _))
    calc √δ ≤ √((ε / (4 * (K₁ + 1))) ^ 2) := sqrt_le_sqrt this
      _ = ε / (4 * (K₁ + 1)) := sqrt_sq (by positivity)
  have hδK : δ ≤ ε / (4 * (K₂ + 1)) := hδδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρ := (decayWeight_pos (lam := lam) (r := r) y).le
  have k1 : 2 * A / η * (M₁ * √(D * δ)) ≤ ε / 4 := by
    rw [hsq]
    have e : 2 * A / η * (M₁ * (√D * √δ)) = K₁ * √δ := by simp only [K₁]; ring
    rw [e]
    calc K₁ * √δ ≤ K₁ * (ε / (4 * (K₁ + 1))) := mul_le_mul_of_nonneg_left hsδ hK₁
      _ ≤ ε / 4 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  have k2 : K₂ * δ ≤ ε / 4 := by
    calc K₂ * δ ≤ K₂ * (ε / (4 * (K₂ + 1))) := mul_le_mul_of_nonneg_left hδK hK₂
      _ ≤ ε / 4 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  have e : (∫ x, heatKernel (D * δ) (y - x) * u τ x) +
      (∫ τ' in τ..(τ + δ), ∫ x, heatKernel (D * (τ + δ - τ'))
        (y - c * δ + c * (τ + δ - τ') - x) * g τ' x) - u τ y =
      ((∫ x, heatKernel (D * δ) (y - x) * u τ x) - u τ y) +
      ∫ τ' in τ..(τ + δ), ∫ x, heatKernel (D * (τ + δ - τ'))
        (y - c * δ + c * (τ + δ - τ') - x) * g τ' x := by ring
  rw [e]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ (ε / 2 + 2 * A / η * (M₁ * √(D * δ))) * decayWeight lam r y + K₂ *
        decayWeight lam r y * δ := by
        refine add_le_add h1 (le_of_eq_of_le rfl ?_)
        calc _ ≤ _ := h2
          _ = K₂ * decayWeight lam r y * δ := by simp only [K₂]
    _ ≤ (ε / 2 + ε / 4) * decayWeight lam r y + ε / 4 * decayWeight lam r y := by
        nlinarith [mul_le_mul_of_nonneg_right k1 hρ, mul_le_mul_of_nonneg_right k2 hρ]
    _ = ε * decayWeight lam r y := by ring

end ReactionDiffusionLib.Heat
