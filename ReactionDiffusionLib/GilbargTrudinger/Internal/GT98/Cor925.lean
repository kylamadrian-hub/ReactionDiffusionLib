/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.Condition947
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.HasW2pWeakDerivs
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.StrongOp
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import ReactionDiffusionLib.GilbargTrudinger.Internal.Ch09.Thm920

/-!
# Gilbarg–Trudinger Corollary 9.25 from Theorem 9.22

Gilbarg–Trudinger, *Elliptic Partial Differential Equations of Second Order*, 2nd ed., §9.8,
Corollary 9.25, p. 250: "by combining Theorem 9.22 with the subsolution estimate
(Theorem 9.20), we obtain the full Harnack inequality."

Here the weak Harnack inequality (9.52) enters as a hypothesis, `WeakHarnack922 n γ K` (the
statement of `ReactionDiffusionLib.GilbargTrudinger.gt_thm_9_22`). For a ball
`B_{2ρ}(a) ⊂ Ω`, Theorem 9.20 on `B_{ρ/2}(a)` with exponent the `p` of (9.52), followed by (9.52)
on `B_ρ(a)`, gives `sup_{B_{ρ/2}(a)} u ≤ C inf_{B_ρ(a)} u`. With `ρ = R/2` and centres in
`B_R(y)` (so that `B_R(a) ⊂ B_{2R}(y)`), a chain of nine such balls joins any two points of
`B_R(y)`, and countably many balls `B_{R/4}(a)` cover `B_R(y)`.

## Main statements

* `ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.WeakHarnack922`: the statement (9.52).
* `ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.ae_ae_le_pow_mul_of_local`: the chaining
  argument.
* `ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.gt_cor_9_25_of_thm_9_22`: the statement of
  `ReactionDiffusionLib.GilbargTrudinger.gt_cor_9_25`, given (9.52).
-/

public section

namespace ReactionDiffusionLib.GilbargTrudinger.Internal.GT98

open MeasureTheory Metric
open scoped ENNReal

variable {n : ℕ}

/-- The weak Harnack inequality (9.52) of Gilbarg–Trudinger Theorem 9.22 (p. 246), exactly as in
the statement `ReactionDiffusionLib.GilbargTrudinger.gt_thm_9_22` (after `hn`, `γ`, `K`). -/
@[expose] def WeakHarnack922 (n : ℕ) (γ K : ℝ) : Prop :=
  ∃ p C : ℝ, 0 < p ∧ 0 < C ∧
    ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}
      {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
      {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
      {c u f : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
      {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {lam ν R : ℝ}
      {y : EuclideanSpace ℝ (Fin n)},
      IsOpen Ω → Condition947 Ω a b c lam γ ν →
      HasW2pWeakDerivs Ω n u Du D2u →
      (∀ᵐ x ∂(volume.restrict Ω), strongOp a b c u Du D2u x ≤ f x) →
      MemLp f n (volume.restrict Ω) →
      ball y (2 * R) ⊆ Ω → (∀ᵐ x ∂(volume.restrict (ball y (2 * R))), 0 ≤ u x) →
      ν * R ^ 2 ≤ K →
      ∀ᵐ x' ∂(volume.restrict (ball y R)),
        ((volume (ball y R))⁻¹ * ∫⁻ z in ball y R, ENNReal.ofReal (u z) ^ p) ^ p⁻¹ ≤
          ENNReal.ofReal C *
            (ENNReal.ofReal (u x') +
              ENNReal.ofReal (R / lam) * eLpNorm f n (volume.restrict (ball y (2 * R))))

/-- Composition of two Harnack-type bounds through a set of positive measure. -/
theorem ae_ae_le_mul_trans {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {s t v : Set (EuclideanSpace ℝ (Fin n))} (ht : volume t ≠ 0) {M M' : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ᵐ z' ∂(volume.restrict t), ∀ᵐ z ∂(volume.restrict s), u z ≤ M * u z')
    (h2 : ∀ᵐ z'' ∂(volume.restrict v), ∀ᵐ z' ∂(volume.restrict t), u z' ≤ M' * u z'') :
    ∀ᵐ z'' ∂(volume.restrict v), ∀ᵐ z ∂(volume.restrict s), u z ≤ (M * M') * u z'' := by
  filter_upwards [h2] with z'' hz''
  have hne : (ae (volume.restrict t)).NeBot := ae_neBot.2 (by rwa [Ne, Measure.restrict_eq_zero])
  obtain ⟨w, hw1, hw2⟩ := (hz''.and h1).exists
  filter_upwards [hw2] with z hz
  calc u z ≤ M * u w := hz
    _ ≤ M * (M' * u z'') := mul_le_mul_of_nonneg_left hw1 hM
    _ = M * M' * u z'' := by ring

/-- **Harnack chain.** A local Harnack bound `sup_{B_{R/4}(a)} u ≤ M inf_{B_{R/2}(a)} u` for all
centres `a ∈ B_R(y)` gives `sup_{B_R(y)} u ≤ M⁸ inf_{B_R(y)} u`. -/
theorem ae_ae_le_pow_mul_of_local {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hloc : ∀ a ∈ ball y R, ∀ᵐ z' ∂(volume.restrict (ball a (R / 2))),
      ∀ᵐ z ∂(volume.restrict (ball a (R / 4))), u z ≤ M * u z') :
    ∀ᵐ z' ∂(volume.restrict (ball y R)), ∀ᵐ z ∂(volume.restrict (ball y R)),
      u z ≤ M ^ 8 * u z' := by
  -- `Rel a b M`: `sup_{B_{R/4}(a)} u ≤ M inf_{B_{R/4}(b)} u`.
  let Rel : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → Prop := fun a b M =>
    ∀ᵐ z' ∂(volume.restrict (ball b (R / 4))), ∀ᵐ z ∂(volume.restrict (ball a (R / 4))),
      u z ≤ M * u z'
  have hR4 : 0 < R / 4 := by positivity
  have hvol : ∀ b : EuclideanSpace ℝ (Fin n), volume (ball b (R / 4)) ≠ 0 :=
    fun b => (measure_ball_pos volume b hR4).ne'
  have step : ∀ a ∈ ball y R, ∀ b, dist a b ≤ R / 4 → Rel a b M := by
    intro a ha b hab
    refine ae_restrict_of_ae_restrict_of_subset (ball_subset_ball' ?_) (hloc a ha)
    rw [dist_comm]; linarith
  -- Chain along the segment from `a` to `b`.
  have chain : ∀ a ∈ ball y R, ∀ b ∈ ball y R, Rel a b (M ^ 8) := by
    intro a ha b hb
    let p : ℕ → EuclideanSpace ℝ (Fin n) := fun j => AffineMap.lineMap a b ((j : ℝ) / 8)
    have hp_mem : ∀ j ≤ 8, p j ∈ ball y R := by
      intro j hj
      refine (convex_ball y R).lineMap_mem ha hb ⟨by positivity, ?_⟩
      rw [div_le_one (by norm_num)]
      exact_mod_cast hj
    have hab : dist a b < 2 * R := by
      have := dist_triangle_right a b y
      rw [mem_ball] at ha hb
      linarith
    have hp_dist : ∀ j, dist (p j) (p (j + 1)) ≤ R / 4 := by
      intro j
      simp only [p, dist_lineMap_lineMap]
      rw [Real.dist_eq]
      push_cast
      rw [show (j : ℝ) / 8 - (j + 1) / 8 = -(1 / 8) by ring, abs_neg, abs_of_pos (by norm_num)]
      linarith
    have hp0 : p 0 = a := by simp [p]
    have hp8 : p 8 = b := by
      simp only [p]
      norm_num
    have hind : ∀ j, 1 ≤ j → j ≤ 8 → Rel a (p j) (M ^ j) := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base =>
        intro _
        rw [pow_one]
        exact step a ha (p 1) (by simpa [hp0] using hp_dist 0)
      | succ j hj ih =>
        intro hj8
        have h1 := ih (by omega)
        have h2 := step (p j) (hp_mem j (by omega)) (p (j + 1)) (hp_dist j)
        have := ae_ae_le_mul_trans (hvol (p j)) (pow_nonneg hM j) h1 h2
        rwa [← pow_succ] at this
    simpa [hp8] using hind 8 (by norm_num) le_rfl
  -- Countably many balls `B_{R/4}(x)`, `x ∈ D ⊆ B_R(y)`, cover `B_R(y)`.
  obtain ⟨D, hDsub, hDc, hDd⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace (ball y R)).exists_countable_dense_subset
  have hcov : ball y R ⊆ ⋃ x ∈ D, ball x (R / 4) := by
    intro z hz
    obtain ⟨x, hxD, hzx⟩ := Metric.mem_closure_iff.1 (hDd hz) (R / 4) hR4
    exact Set.mem_biUnion hxD (by rw [mem_ball]; exact hzx)
  have hae : ∀ {P : EuclideanSpace ℝ (Fin n) → Prop},
      (∀ x ∈ D, ∀ᵐ z ∂(volume.restrict (ball x (R / 4))), P z) →
        ∀ᵐ z ∂(volume.restrict (ball y R)), P z := fun h =>
    ae_restrict_of_ae_restrict_of_subset hcov ((ae_restrict_biUnion_iff _ hDc _).2 h)
  refine hae fun x' hx' => ?_
  have hall : ∀ᵐ z' ∂(volume.restrict (ball x' (R / 4))), ∀ x ∈ D,
      ∀ᵐ z ∂(volume.restrict (ball x (R / 4))), u z ≤ M ^ 8 * u z' :=
    (eventually_countable_ball hDc).2 fun x hx =>
      chain x (hDsub hx) x' (hDsub hx')
  filter_upwards [hall] with z' hz'
  exact hae hz'

/-- The local Harnack bound from Theorems 9.20 and 9.22: for `B_{2ρ}(a) ⊂ Ω`,
`sup_{B_{ρ/2}(a)} u ≤ C₂₀ C₂₂ inf_{B_ρ(a)} u`. -/
theorem local_harnack {γ K p C₂₂ C₂₀ : ℝ} (hC₂₂ : 0 < C₂₂) (hC₂₀ : 0 < C₂₀)
    (H22 : ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}
      {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
      {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
      {c u f : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
      {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {lam ν R : ℝ}
      {y : EuclideanSpace ℝ (Fin n)},
      IsOpen Ω → Condition947 Ω a b c lam γ ν →
      HasW2pWeakDerivs Ω n u Du D2u →
      (∀ᵐ x ∂(volume.restrict Ω), strongOp a b c u Du D2u x ≤ f x) →
      MemLp f n (volume.restrict Ω) →
      ball y (2 * R) ⊆ Ω → (∀ᵐ x ∂(volume.restrict (ball y (2 * R))), 0 ≤ u x) →
      ν * R ^ 2 ≤ K →
      ∀ᵐ x' ∂(volume.restrict (ball y R)),
        ((volume (ball y R))⁻¹ * ∫⁻ z in ball y R, ENNReal.ofReal (u z) ^ p) ^ p⁻¹ ≤
          ENNReal.ofReal C₂₂ *
            (ENNReal.ofReal (u x') +
              ENNReal.ofReal (R / lam) * eLpNorm f n (volume.restrict (ball y (2 * R)))))
    (H20 : ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}
      {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
      {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
      {c u f : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
      {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {lam ν R : ℝ}
      {y : EuclideanSpace ℝ (Fin n)},
      IsOpen Ω → Condition947 Ω a b c lam γ ν →
      HasW2pWeakDerivs Ω n u Du D2u →
      (∀ᵐ x ∂(volume.restrict Ω), f x ≤ strongOp a b c u Du D2u x) →
      MemLp f n (volume.restrict Ω) →
      ball y (2 * R) ⊆ Ω → ν * R ^ 2 ≤ K →
      ∀ᵐ x ∂(volume.restrict (ball y R)),
        ENNReal.ofReal (u x) ≤ ENNReal.ofReal C₂₀ *
          (((volume (ball y (2 * R)))⁻¹ *
              ∫⁻ z in ball y (2 * R), ENNReal.ofReal (u z) ^ p) ^ p⁻¹ +
            ENNReal.ofReal (R / lam) * eLpNorm f n (volume.restrict (ball y (2 * R)))))
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c u : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {lam ν ρ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hΩ : IsOpen Ω) (hcond : Condition947 Ω a b c lam γ ν) (hu : HasW2pWeakDerivs Ω n u Du D2u)
    (hLu : ∀ᵐ x ∂(volume.restrict Ω), strongOp a b c u Du D2u x = 0)
    (hu0 : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ u x) (hν : 0 ≤ ν)
    (hB : ball x₀ (2 * ρ) ⊆ Ω) (hK : ν * ρ ^ 2 ≤ K) :
    ∀ᵐ z' ∂(volume.restrict (ball x₀ ρ)), ∀ᵐ z ∂(volume.restrict (ball x₀ (ρ / 2))),
      u z ≤ (C₂₀ * C₂₂) * u z' := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · simp [ball_eq_empty.2 hρ]
  have hf0 : MemLp (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) n (volume.restrict Ω) :=
    MemLp.zero'
  have hLe : ∀ᵐ x ∂(volume.restrict Ω), strongOp a b c u Du D2u x ≤ 0 := by
    filter_upwards [hLu] with x hx using hx.le
  have hGe : ∀ᵐ x ∂(volume.restrict Ω), (0 : ℝ) ≤ strongOp a b c u Du D2u x := by
    filter_upwards [hLu] with x hx using hx.ge
  have hu02 : ∀ᵐ x ∂(volume.restrict (ball x₀ (2 * ρ))), 0 ≤ u x :=
    ae_restrict_of_ae_restrict_of_subset hB hu0
  have h22 := H22 (f := fun _ => 0) hΩ hcond hu hLe hf0 hB hu02 hK
  have hρ2 : 2 * (ρ / 2) = ρ := by ring
  have hBρ : ball x₀ (2 * (ρ / 2)) ⊆ Ω := by
    rw [hρ2]
    exact (ball_subset_ball (by linarith)).trans hB
  have hK2 : ν * (ρ / 2) ^ 2 ≤ K := by nlinarith
  have h20 := H20 (f := fun _ => 0) hΩ hcond hu hGe hf0 hBρ hK2
  rw [hρ2] at h20
  have hu0ρ : ∀ᵐ x ∂(volume.restrict (ball x₀ ρ)), 0 ≤ u x :=
    ae_restrict_of_ae_restrict_of_subset ((ball_subset_ball (by linarith)).trans hB) hu0
  simp only [eLpNorm_fun_zero, mul_zero, add_zero] at h20 h22
  filter_upwards [h22, hu0ρ] with z' hz' hz'0
  filter_upwards [h20] with z hz
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  calc ENNReal.ofReal (u z) ≤ ENNReal.ofReal C₂₀ *
        ((volume (ball x₀ ρ))⁻¹ * ∫⁻ w in ball x₀ ρ, ENNReal.ofReal (u w) ^ p) ^ p⁻¹ := hz
    _ ≤ ENNReal.ofReal C₂₀ * (ENNReal.ofReal C₂₂ * ENNReal.ofReal (u z')) := by gcongr
    _ = ENNReal.ofReal (C₂₀ * C₂₂ * u z') := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hC₂₀.le, mul_assoc]

/-- **Gilbarg–Trudinger Corollary 9.25** (p. 250) given the weak Harnack inequality (9.52): the
statement of `ReactionDiffusionLib.GilbargTrudinger.gt_cor_9_25`. -/
theorem gt_cor_9_25_of_thm_9_22 {n : ℕ} (hn : 0 < n) (γ K : ℝ) (h922 : WeakHarnack922 n γ K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}
        {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c u : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
        {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {lam ν R : ℝ}
        {y : EuclideanSpace ℝ (Fin n)},
        IsOpen Ω → Condition947 Ω a b c lam γ ν →
        HasW2pWeakDerivs Ω n u Du D2u →
        (∀ᵐ x ∂(volume.restrict Ω), strongOp a b c u Du D2u x = 0) →
        (∀ᵐ x ∂(volume.restrict Ω), 0 ≤ u x) →
        ball y (2 * R) ⊆ Ω → ν * R ^ 2 ≤ K →
        ∀ᵐ x' ∂(volume.restrict (ball y R)), ∀ᵐ x ∂(volume.restrict (ball y R)),
          u x ≤ C * u x' := by
  obtain ⟨p, C₂₂, hp, hC₂₂, H22⟩ := h922
  obtain ⟨C₂₀, hC₂₀, H20⟩ := ReactionDiffusionLib.GilbargTrudinger.gt_thm_9_20_core hn γ K p hp
  refine ⟨(C₂₀ * C₂₂) ^ 8, by positivity, ?_⟩
  intro Ω a b c u Du D2u lam ν R y hΩ hcond hu hLu hu0 hB hK
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.2 hR]
  -- `ν ≥ 0`, from (9.47) at the centre.
  have hν : 0 ≤ ν := by
    obtain ⟨l, L, hl, -, -, hb, -⟩ := hcond.2.2.2 y (hB (mem_ball_self (by linarith)))
    exact (sq_nonneg _).trans hb
  have hloc : ∀ x₀ ∈ ball y R, ∀ᵐ z' ∂(volume.restrict (ball x₀ (R / 2))),
      ∀ᵐ z ∂(volume.restrict (ball x₀ (R / 4))), u z ≤ (C₂₀ * C₂₂) * u z' := by
    intro x₀ hx₀
    have hB' : ball x₀ (2 * (R / 2)) ⊆ Ω := by
      refine (ball_subset_ball' ?_).trans hB
      rw [mem_ball] at hx₀
      linarith
    have hK' : ν * (R / 2) ^ 2 ≤ K := by nlinarith
    have := local_harnack hC₂₂ hC₂₀ H22 H20 hΩ hcond hu hLu hu0 hν hB' hK'
    rwa [show R / 2 / 2 = R / 4 by ring] at this
  exact ae_ae_le_pow_mul_of_local hR (by positivity) hloc

end ReactionDiffusionLib.GilbargTrudinger.Internal.GT98

end
