/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.StrongABP
public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.Barrier
public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.ClassicalW21

/-!
# Expansion of positivity (internal)

Chen, Ch. 7, Lemma 3.2, for the operator `L₀ = ∂_t − aⁱʲ D_{ij} − bⁱ D_i`, towards Lam–Lou,
Theorem 1.2.5: if `u ≥ 0` is a continuous strong supersolution `L₀ u ≥ 0` near
`B̄_R(x₀) × [t₀, t₀ + R²(1 − ε²)/N]` and `u(·, t₀) ≥ k` on `B_{εR}(x₀)`, then
`u ≥ γ k` on `B̄_{R/2}(x₀) × [t₀ + R²(1/2 − ε²)/N, t₀ + R²(1 − ε²)/N]`, with `N`, `γ` depending
only on `n`, `λ`, `Λ`, `R₀`, `ε`.

Proof: compare `u` with `k ε^{2m} φ`, where `φ` is the barrier of `Barrier.lean`
(`L₀ φ ≤ 0`), by the strong ABP estimate `strong_abp` (with right side `0`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01KS.expansion_of_positivity`

## References

* Y.-Z. Chen, *Second Order Parabolic Partial Differential Equations* (in Chinese), Peking
  University Press, 2003, Ch. 7, Lemma 3.2, p. 165.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01KS

open MeasureTheory Set Filter TauCeti Metric ReactionDiffusionLib.ParabolicEmbedding
open scoped ENNReal Topology RealInnerProductSpace

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

theorem continuous_pp (k : ℕ) : Continuous (pp k) :=
  (continuous_id.max continuous_const).pow k

/-- The barrier and its derivatives are continuous where `E > 0`. -/
theorem continuousOn_barrier_family (x₀ : 𝔼) {R t₀ N ε : ℝ} (hR : R ≠ 0) (m : ℕ)
    {K : Set (𝔼 × ℝ)}
    (hK : ∀ X ∈ K, 0 < bE R t₀ N ε X.2) :
    ContinuousOn (fun X : 𝔼 × ℝ => barrier x₀ R t₀ N ε m X.1 X.2) K ∧
      ContinuousOn (fun X : 𝔼 × ℝ => barrierT x₀ R t₀ N ε m X.1 X.2) K ∧
      (∀ i, ContinuousOn (fun X : 𝔼 × ℝ => barrierX x₀ R t₀ N ε m i X.1 X.2) K) ∧
      ∀ i l, ContinuousOn (fun X : 𝔼 × ℝ => barrierXX x₀ R t₀ N ε m i l X.1 X.2) K := by
  have hEc : Continuous fun X : 𝔼 × ℝ => bE R t₀ N ε X.2 := by
    unfold bE; fun_prop
  have hEi : ContinuousOn (fun X : 𝔼 × ℝ => (bE R t₀ N ε X.2)⁻¹) K :=
    hEc.continuousOn.inv₀ fun X hX => (hK X hX).ne'
  have hS : ContinuousOn (fun X : 𝔼 × ℝ => bS x₀ R t₀ N ε X.1 X.2) K := by
    have h1 : Continuous fun X : 𝔼 × ℝ => ‖X.1 - x₀‖ ^ 2 := by fun_prop
    have : (fun X : 𝔼 × ℝ => bS x₀ R t₀ N ε X.1 X.2) =
        fun X => ‖X.1 - x₀‖ ^ 2 / R ^ 2 * (bE R t₀ N ε X.2)⁻¹ := by
      funext X; simp only [bS]; field_simp
    rw [this]
    exact (h1.continuousOn.div_const _).mul hEi
  have hP : ∀ k, ContinuousOn (fun X : 𝔼 × ℝ => pp k (1 - bS x₀ R t₀ N ε X.1 X.2)) K :=
    fun k => (continuous_pp k).comp_continuousOn (continuousOn_const.sub hS)
  have hc : ∀ i, Continuous fun X : 𝔼 × ℝ => (X.1 - x₀) i := fun i => by fun_prop
  refine ⟨(hEi.pow m).mul (hP 4), ?_, fun i => ?_, fun i l => ?_⟩
  · simp only [barrierT]
    exact (continuousOn_const.mul (hEi.pow _)).mul
      ((continuousOn_const.mul (hP 4)).sub ((continuousOn_const.mul hS).mul (hP 3)))
  · simp only [barrierX]
    exact (((continuousOn_const.mul (hEi.pow _)).mul (hP 3)).mul (hc i).continuousOn).div_const _
  · simp only [barrierXX]
    have hden : ContinuousOn (fun X : 𝔼 × ℝ => R ^ 2 * bE R t₀ N ε X.2) K :=
      continuousOn_const.mul hEc.continuousOn
    have hne : ∀ X ∈ K, R ^ 2 * bE R t₀ N ε X.2 ≠ 0 := fun X hX =>
      mul_ne_zero (pow_ne_zero 2 hR) (hK X hX).ne'
    refine ((hEi.pow _).div_const _).mul (ContinuousOn.sub ?_ ?_)
    · exact ((((continuousOn_const.mul (hP 2)).mul (hc i).continuousOn).mul
        (hc l).continuousOn).div hden hne)
    · exact (continuousOn_const.mul (hP 3)).mul continuousOn_const

/-- **Expansion of positivity.** -/
theorem expansion_of_positivity (hn : 0 < n) {lam Λ R₀ ε : ℝ} (hlam : 0 < lam) (hΛ : 0 ≤ Λ)
    (hR₀ : 0 < R₀) (hε : 0 < ε) (hε1 : ε ^ 2 < 1 / 2) :
    ∃ N : ℝ, 0 < N ∧ ∃ γ : ℝ, 0 < γ ∧ ∀ (R t₀ k : ℝ) (x₀ : 𝔼) (Q : Set (𝔼 × ℝ))
      (a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ) (b : 𝔼 × ℝ → 𝔼) (u ut : 𝔼 × ℝ → ℝ)
      (ux : Fin n → 𝔼 × ℝ → ℝ) (uxx : Fin n → Fin n → 𝔼 × ℝ → ℝ),
      0 < R → R ≤ R₀ → 0 ≤ k → IsOpen Q →
      ball x₀ (2 * R) ×ˢ Ioo (t₀ - ε ^ 2 * R ^ 2 / (2 * N)) (t₀ + R ^ 2 * (2 - ε ^ 2) / N) ⊆ Q →
      (∀ X ∈ Q, ∀ ξ : 𝔼, lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, a X i k * ξ i * ξ k) →
      (∀ X ∈ Q, (∀ i k, |a X i k| ≤ Λ) ∧ ‖b X‖ ≤ Λ) →
      (∀ i k, AEStronglyMeasurable (fun X => a X i k) (volume.restrict Q)) →
      (∀ i, AEStronglyMeasurable (fun X => b X i) (volume.restrict Q)) →
      IsW21pSobolev ((n : ℝ) + 1) Q (fun X => (u X : ℂ)) (fun X => (ut X : ℂ))
        (fun i X => (ux i X : ℂ)) (fun i j X => (uxx i j X : ℂ)) →
      (∀ᵐ X ∂(volume.restrict Q),
        0 ≤ ut X - ∑ i, ∑ l, a X i l * uxx i l X - ∑ i, b X i * ux i X) →
      ContinuousOn u Q → (∀ X ∈ Q, 0 ≤ u X) →
      (∀ x ∈ ball x₀ (ε * R), k ≤ u (x, t₀)) →
      ∀ x ∈ closedBall x₀ (R / 2),
        ∀ t ∈ Icc (t₀ + R ^ 2 * (1 / 2 - ε ^ 2) / N) (t₀ + R ^ 2 * (1 - ε ^ 2) / N),
          γ * k ≤ u (x, t) := by
  set A₀ : ℝ := 8 * (n * Λ + 2 * Λ * R₀) with hA₀
  have hA₀0 : 0 ≤ A₀ := by positivity
  set D₀ : ℝ := (2 : ℝ) ^ n / (((n + 1 : ℕ) : ℝ) ^ (n + 1) * lam ^ n) * Λ ^ (n + 1) *
    R₀ ^ (n + 1) with hD₀
  set N : ℝ := max (A₀ + 1) D₀ with hNdef
  have hN1 : A₀ + 1 ≤ N := le_max_left _ _
  have hN0 : 0 < N := by linarith
  set σ : ℝ := min (1 / 2) (24 * lam / (4 * N + A₀)) with hσ
  have hσ0 : 0 < σ := lt_min (by norm_num) (by positivity)
  set m : ℕ := ⌈5 / σ⌉₊ with hm
  have hmσ : 5 ≤ (m : ℝ) * σ := by
    have := Nat.le_ceil (5 / σ)
    rw [div_le_iff₀ hσ0] at this
    exact this
  refine ⟨N, hN0, ε ^ (2 * m) / 16, by positivity, ?_⟩
  intro R t₀ k x₀ Q a b u ut ux uxx hR hRR₀ hk hQ hQ'Q hell hbd ham hbm hW hsup huc hpos hk0
  set Q' : Set (𝔼 × ℝ) :=
    ball x₀ (2 * R) ×ˢ Ioo (t₀ - ε ^ 2 * R ^ 2 / (2 * N)) (t₀ + R ^ 2 * (2 - ε ^ 2) / N) with hQ'
  set K : Set (𝔼 × ℝ) := closedBall x₀ (2 * R) ×ˢ
    Icc (t₀ - ε ^ 2 * R ^ 2 / (2 * N)) (t₀ + R ^ 2 * (2 - ε ^ 2) / N) with hKdef
  have hQ'o : IsOpen Q' := isOpen_ball.prod isOpen_Ioo
  have hQ'K : Q' ⊆ K := prod_mono ball_subset_closedBall Ioo_subset_Icc_self
  have hKc : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hR0 : R ≠ 0 := hR.ne'
  -- `E > 0` on `K` and `E < 2` on `Q'`
  have hEK : ∀ X ∈ K, 0 < bE R t₀ N ε X.2 := by
    intro X hX
    have h1 := hX.2.1
    simp only [bE]
    have : N * (X.2 - t₀) / R ^ 2 ≥ -(ε ^ 2 / 2) := by
      rw [ge_iff_le, le_div_iff₀ (by positivity)]
      have : X.2 - t₀ ≥ -(ε ^ 2 * R ^ 2 / (2 * N)) := by linarith
      have h2 : N * (X.2 - t₀) ≥ N * -(ε ^ 2 * R ^ 2 / (2 * N)) :=
        mul_le_mul_of_nonneg_left this hN0.le
      have h3 : N * -(ε ^ 2 * R ^ 2 / (2 * N)) = -(ε ^ 2 / 2) * R ^ 2 := by field_simp
      linarith
    nlinarith [sq_pos_of_pos hε]
  have hEQ' : ∀ X ∈ Q', bE R t₀ N ε X.2 < 2 := by
    intro X hX
    have h1 := hX.2.2
    simp only [bE]
    have : N * (X.2 - t₀) / R ^ 2 < 2 - ε ^ 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have : X.2 - t₀ < R ^ 2 * (2 - ε ^ 2) / N := by linarith
      rw [lt_div_iff₀ hN0] at this
      linarith
    linarith
  obtain ⟨hcF, hcT, hcX, hcXX⟩ := continuousOn_barrier_family x₀ hR0 m hEK
  -- the barrier is in `W^{2,1}_{n+1}(Q')`
  have hWφ : IsW21pSobolev ((n : ℝ) + 1) Q'
      (fun X => (barrier x₀ R t₀ N ε m X.1 X.2 : ℂ)) (fun X => (barrierT x₀ R t₀ N ε m X.1 X.2 : ℂ))
      (fun i X => (barrierX x₀ R t₀ N ε m i X.1 X.2 : ℂ))
      (fun i j X => (barrierXX x₀ R t₀ N ε m i j X.1 X.2 : ℂ)) := by
    refine isW21pSobolev_of_classical hQ'o hKc hQ'K hcF hcT hcX hcXX ?_ ?_ ?_
    · intro X hX
      have h1 : HasDerivAt (fun τ => barrier x₀ R t₀ N ε m X.1 τ)
          (barrierT x₀ R t₀ N ε m X.1 X.2) (X.2 + 0) := by
        simpa using hasDerivAt_barrier_time x₀ hR0 m X.1 (hEK X (hQ'K hX))
      have h2 : HasDerivAt (fun τ : ℝ => X.2 + τ) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add X.2
      have h := h1.comp (0 : ℝ) h2
      simp only [mul_one] at h
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_) |>.congr_deriv rfl
      simp [Function.comp]
    · intro X hX i
      have h := hasDerivAt_barrier_space x₀ hR0 m X.1 (EuclideanSpace.single i 1)
        (hEK X (hQ'K hX))
      have hin : ⟪X.1 - x₀, EuclideanSpace.single i (1 : ℝ)⟫ = (X.1 - x₀) i := by
        simp [EuclideanSpace.inner_single_right]
      rw [hin] at h
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_) |>.congr_deriv ?_
      · simp
      · simp [barrierX]
    · intro X hX i l
      have h := hasDerivAt_barrierX_space x₀ hR0 m i l X.1 (hEK X (hQ'K hX))
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_) |>.congr_deriv rfl
      simp
  set c : ℝ := k * ε ^ (2 * m) with hc
  have hc0 : 0 ≤ c := by positivity
  have hWw := isW21pSobolev_comb c hWφ (isW21pSobolev_mono hQ'Q hW)
  set t₂ : ℝ := t₀ + R ^ 2 * (1 - ε ^ 2) / N with ht₂
  have ht02 : t₀ < t₂ := by
    rw [ht₂]; have : 0 < R ^ 2 * (1 - ε ^ 2) / N := by
      apply div_pos (mul_pos (by positivity) (by linarith)) hN0
    linarith
  have hres : volume.restrict Q' ≤ volume.restrict Q := Measure.restrict_mono hQ'Q le_rfl
  have hCylQ' : closedBall x₀ R ×ˢ Icc t₀ t₂ ⊆ Q' := by
    intro X hX
    refine ⟨?_, ?_, ?_⟩
    · have := mem_closedBall.mp hX.1
      rw [mem_ball]; linarith
    · have : 0 < ε ^ 2 * R ^ 2 / (2 * N) := by positivity
      linarith [hX.2.1]
    · have h2 := hX.2.2
      have : R ^ 2 * (1 - ε ^ 2) / N < R ^ 2 * (2 - ε ^ 2) / N := by
        apply div_lt_div_of_pos_right _ hN0; nlinarith
      linarith
  -- `L₀ w ≤ 0`
  have hineq : ∀ᵐ X ∂(volume.restrict Q'),
      (c * barrierT x₀ R t₀ N ε m X.1 X.2 - ut X) -
        ∑ i, ∑ l, a X i l * (c * barrierXX x₀ R t₀ N ε m i l X.1 X.2 - uxx i l X) -
        ∑ i, b X i * (c * barrierX x₀ R t₀ N ε m i X.1 X.2 - ux i X) ≤ 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hQ'Q hsup,
      ae_restrict_mem hQ'o.measurableSet] with X hX hXQ'
    have hXQ := hQ'Q hXQ'
    have hop := barrier_op_nonpos (x₀ := x₀) (x := X.1) (t := X.2) (A := a X) (bv := b X)
      (m := m) hlam hR hRR₀ hΛ (hEK X (hQ'K hXQ')) (hEQ' X hXQ').le (hell X hXQ)
      (fun i => (hbd X hXQ).1 i i) (hbd X hXQ).2 hN1 hmσ
    have e : (c * barrierT x₀ R t₀ N ε m X.1 X.2 - ut X) -
        ∑ i, ∑ l, a X i l * (c * barrierXX x₀ R t₀ N ε m i l X.1 X.2 - uxx i l X) -
        ∑ i, b X i * (c * barrierX x₀ R t₀ N ε m i X.1 X.2 - ux i X) =
        c * (barrierT x₀ R t₀ N ε m X.1 X.2 -
          ∑ i, ∑ l, a X i l * barrierXX x₀ R t₀ N ε m i l X.1 X.2 -
          ∑ i, b X i * barrierX x₀ R t₀ N ε m i X.1 X.2) -
        (ut X - ∑ i, ∑ l, a X i l * uxx i l X - ∑ i, b X i * ux i X) := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      ring_nf
    rw [e]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hc0 hop]
  -- boundary values
  have hφ0 : ∀ x : 𝔼, ∀ t : ℝ, 1 ≤ bS x₀ R t₀ N ε x t → barrier x₀ R t₀ N ε m x t = 0 :=
    fun x t h => by simp [barrier, pp_eq_zero (by norm_num : (4 : ℕ) ≠ 0) (by linarith : 1 -
      bS x₀ R t₀ N ε x t ≤ 0)]
  have hbot : ∀ x ∈ closedBall x₀ R, c * barrier x₀ R t₀ N ε m x t₀ - u (x, t₀) ≤ 0 := by
    intro x hx
    have hEt : bE R t₀ N ε t₀ = ε ^ 2 := by simp [bE]
    have hxQ : (x, t₀) ∈ Q := hQ'Q (hCylQ' ⟨hx, le_rfl, ht02.le⟩)
    by_cases hxe : x ∈ ball x₀ (ε * R)
    · have hs0 : 0 ≤ bS x₀ R t₀ N ε x t₀ := by simp only [bS, hEt]; positivity
      have hpp : pp 4 (1 - bS x₀ R t₀ N ε x t₀) ≤ 1 := by
        simp only [pp]
        have h1 : max (1 - bS x₀ R t₀ N ε x t₀) 0 ≤ 1 := max_le (by linarith) zero_le_one
        exact pow_le_one₀ (le_max_right _ _) h1
      have hb : c * barrier x₀ R t₀ N ε m x t₀ ≤ k := by
        simp only [barrier, hEt, hc]
        have hε2 : (ε ^ 2)⁻¹ ^ m * ε ^ (2 * m) = 1 := by
          rw [inv_pow, ← pow_mul, inv_mul_cancel₀ (by positivity)]
        calc k * ε ^ (2 * m) * ((ε ^ 2)⁻¹ ^ m * pp 4 (1 - bS x₀ R t₀ N ε x t₀))
            ≤ k * ε ^ (2 * m) * ((ε ^ 2)⁻¹ ^ m * 1) := by gcongr
          _ = k := by rw [mul_one, mul_assoc, mul_comm (ε ^ (2 * m)), hε2, mul_one]
      linarith [hk0 x hxe]
    · have hs : 1 ≤ bS x₀ R t₀ N ε x t₀ := by
        simp only [bS, hEt]
        rw [le_div_iff₀ (by positivity), one_mul]
        have : ε * R ≤ ‖x - x₀‖ := by
          simpa [mem_ball, dist_eq_norm] using hxe
        nlinarith [mul_pos hε hR]
      rw [hφ0 x t₀ hs, mul_zero]
      linarith [hpos _ hxQ]
  have hlat : ∀ x ∈ sphere x₀ R, ∀ t ∈ Icc t₀ t₂,
      c * barrier x₀ R t₀ N ε m x t - u (x, t) ≤ 0 := by
    intro x hx t ht
    have hxQ : (x, t) ∈ Q := hQ'Q (hCylQ' ⟨sphere_subset_closedBall hx, ht⟩)
    have hE0 := hEK (x, t) (hQ'K (hCylQ' ⟨sphere_subset_closedBall hx, ht⟩))
    have hE1 : bE R t₀ N ε t ≤ 1 := by
      simp only [bE]
      have : N * (t - t₀) / R ^ 2 ≤ 1 - ε ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have h2 := ht.2
        rw [ht₂] at h2
        have : t - t₀ ≤ R ^ 2 * (1 - ε ^ 2) / N := by linarith
        rw [le_div_iff₀ hN0] at this
        linarith
      linarith
    have hs : 1 ≤ bS x₀ R t₀ N ε x t := by
      simp only [bS]
      rw [le_div_iff₀ (by positivity), one_mul, mem_sphere_iff_norm.mp hx]
      nlinarith [sq_nonneg R]
    rw [hφ0 x t hs, mul_zero]
    linarith [hpos _ hxQ]
  -- the drift condition
  have hdrift : (2 : ℝ) ^ n / (((n + 1 : ℕ) : ℝ) ^ (n + 1) * lam ^ n) *
      Λ ^ (n + 1) * R ^ (n - 1) * (t₂ - t₀) ≤ 1 := by
    have h1 : t₂ - t₀ ≤ R ^ 2 / N := by
      rw [ht₂]
      have : R ^ 2 * (1 - ε ^ 2) / N ≤ R ^ 2 / N :=
        div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ε]) hN0.le
      linarith
    have h2 : R ^ (n - 1) * R ^ 2 = R ^ (n + 1) := by
      rw [← pow_add]; congr 1; omega
    have h3 : R ^ (n + 1) ≤ R₀ ^ (n + 1) := pow_le_pow_left₀ hR.le hRR₀ _
    have hC : 0 ≤ (2 : ℝ) ^ n / (((n + 1 : ℕ) : ℝ) ^ (n + 1) * lam ^ n) * Λ ^ (n + 1) := by
      positivity
    calc (2 : ℝ) ^ n / (((n + 1 : ℕ) : ℝ) ^ (n + 1) * lam ^ n) * Λ ^ (n + 1) * R ^ (n - 1) *
          (t₂ - t₀)
        ≤ (2 : ℝ) ^ n / (((n + 1 : ℕ) : ℝ) ^ (n + 1) * lam ^ n) * Λ ^ (n + 1) * R ^ (n - 1) *
          (R ^ 2 / N) := by gcongr
      _ = (2 : ℝ) ^ n / (((n + 1 : ℕ) : ℝ) ^ (n + 1) * lam ^ n) * Λ ^ (n + 1) *
          (R ^ (n - 1) * R ^ 2) / N := by ring
      _ ≤ D₀ / N := by
          rw [h2, hD₀]; gcongr
      _ ≤ 1 := by rw [div_le_one hN0]; exact le_max_right _ _
  -- the ABP comparison
  have habp := strong_abp hn hlam hΛ hR ht02 hdrift hQ'o hCylQ'
    (fun X hX ξ => hell X (hQ'Q hX) ξ) (fun X hX => hbd X (hQ'Q hX))
    (fun i k => (ham i k).mono_measure hres) (fun i => (hbm i).mono_measure hres) hWw
    (g := fun _ => 0) hineq
    ((continuousOn_const.mul (hcF.mono hQ'K)).sub (huc.mono hQ'Q)) hbot hlat
  intro x hx t ht
  have hX : ((x, t) : 𝔼 × ℝ) ∈ ball x₀ R ×ˢ Ioc t₀ t₂ := by
    refine ⟨?_, ?_, ht.2⟩
    · have := mem_closedBall.mp hx
      rw [mem_ball]; linarith
    · have : 0 < R ^ 2 * (1 / 2 - ε ^ 2) / N :=
        div_pos (mul_pos (by positivity) (by linarith)) hN0
      linarith [ht.1]
  have hw := habp (x, t) hX
  simp only [max_self, eLpNorm_fun_zero, mul_zero] at hw
  have hw' : c * barrier x₀ R t₀ N ε m x t - u (x, t) ≤ 0 := by
    have := (ENNReal.ofReal_eq_zero.mp (le_antisymm hw zero_le))
    exact this
  -- `φ ≥ 1/16` at `(x, t)`
  have hE := hEK (x, t) (hQ'K (hCylQ' ⟨ball_subset_closedBall hX.1, Ioc_subset_Icc_self hX.2⟩))
  have hEge : 1 / 2 ≤ bE R t₀ N ε t := by
    simp only [bE]
    have : 1 / 2 - ε ^ 2 ≤ N * (t - t₀) / R ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have h1 := ht.1
      have : R ^ 2 * (1 / 2 - ε ^ 2) / N ≤ t - t₀ := by linarith
      rw [div_le_iff₀ hN0] at this
      linarith
    linarith
  have hEle : bE R t₀ N ε t ≤ 1 := by
    simp only [bE]
    have : N * (t - t₀) / R ^ 2 ≤ 1 - ε ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h2 := ht.2
      have : t - t₀ ≤ R ^ 2 * (1 - ε ^ 2) / N := by linarith
      rw [le_div_iff₀ hN0] at this
      linarith
    linarith
  have hsle : bS x₀ R t₀ N ε x t ≤ 1 / 2 := by
    simp only [bS]
    rw [div_le_iff₀ (by positivity)]
    have := mem_closedBall.mp hx
    rw [dist_eq_norm] at this
    have h1 : ‖x - x₀‖ ^ 2 ≤ (R / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    nlinarith
  have hφ : 1 / 16 ≤ barrier x₀ R t₀ N ε m x t := by
    simp only [barrier]
    rw [pp_eq_pow (by linarith)]
    have h1 : 1 ≤ (bE R t₀ N ε t)⁻¹ ^ m := one_le_pow₀ (by rw [one_le_inv₀ hE]; exact hEle)
    have h2 : (1 / 2 : ℝ) ^ 4 ≤ (1 - bS x₀ R t₀ N ε x t) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 4
    calc (1 / 16 : ℝ) = 1 * (1 / 2) ^ 4 := by norm_num
      _ ≤ (bE R t₀ N ε t)⁻¹ ^ m * (1 - bS x₀ R t₀ N ε x t) ^ 4 :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
  have : ε ^ (2 * m) / 16 * k ≤ c * barrier x₀ R t₀ N ε m x t := by
    rw [hc]
    have := mul_le_mul_of_nonneg_left hφ (show 0 ≤ k * ε ^ (2 * m) by positivity)
    calc ε ^ (2 * m) / 16 * k = k * ε ^ (2 * m) * (1 / 16) := by ring
      _ ≤ _ := this
  linarith

end ReactionDiffusionLib.LamLou.Internal.Ch01KS

end
