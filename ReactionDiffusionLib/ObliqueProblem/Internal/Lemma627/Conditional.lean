/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Holder
import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma627.Geometry
import TauCeti.Topology.MetricSpace.Holder
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Gilbarg–Trudinger Lemma 6.27 from Theorem 6.26

GT p. 125 derives Lemma 6.27 from Theorem 6.26 by the covering argument of Theorem 4.8. For
`x ∈ Ω` with `δ = d_x = dist (x, ∂Ω - T) > 0` take either the ball `B_{δ/16}(x)` (if
`xₙ ≥ δ/8`) or the half-ball of radius `δ/4` centred at `(x', 0)` (if `xₙ < δ/8`); its doubled
half-ball lies in `Ω` and its doubled flat part in `T`
(`ReactionDiffusionLib.ObliqueProblem.Lemma627.exists_center_radius`). Theorem 6.26 on it,
with `R ≤ δ ≤ diam Ω`, bounds `R |Du(x)|`, `R² |D²u(x)|` and the `R^{2+α}`-weighted Hölder
quotient of `D²u` near `x`; since `δ ≤ 16 R` this gives the weighted bounds of (4.29). For the
Hölder part with `δ_x ≤ δ_y`: if `|x - y| < δ_x/16` both points lie in the half-ball at `x`;
otherwise `δ_x ≤ 16 |x - y|` and the bound follows from the bounds on `D²u` at `x` and `y`.
No interpolation is needed, since (6.65) has only `|u|₀` on the right.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.lemma_6_27_of_thm_6_26`: the statement of
  `gt_lemma_6_27`, assuming the statement of `gt_thm_6_26` (both copied verbatim).
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem

open Set Metric
open scoped NNReal

/-- An operator on `ℝ^m` is bounded in norm by the sum of its values on the unit vectors. -/
theorem norm_le_sum_abs_apply_single {m : ℕ} (L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :
    ‖L‖ ≤ ∑ j, |L (EuclideanSpace.single j 1)| := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun v ↦ ?_
  have hv : v = ∑ j, v j • EuclideanSpace.single j (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr v]
    simp [EuclideanSpace.basisFun_apply]
  calc ‖L v‖ = |∑ j, v j * L (EuclideanSpace.single j 1)| := by
        rw [Real.norm_eq_abs]
        conv_lhs => rw [hv]
        simp [map_sum]
    _ ≤ ∑ j, |v j| * |L (EuclideanSpace.single j 1)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_mul])
    _ ≤ ∑ j, ‖v‖ * |L (EuclideanSpace.single j 1)| :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
          (by simpa using PiLp.norm_apply_le v j) (abs_nonneg _)
    _ = (∑ j, |L (EuclideanSpace.single j 1)|) * ‖v‖ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- **GT Lemma 6.27 from GT Theorem 6.26.** The hypothesis `h626` is the statement of
`gt_thm_6_26` and the conclusion is the statement of `gt_lemma_6_27`, both copied verbatim (in
`h626` the leading binders of `gt_thm_6_26` become a `∀`, with `hα`, `hα1` renamed `_hα`, `_hα1`
since they are not referenced). -/
theorem lemma_6_27_of_thm_6_26
    (h626 : ∀ {m : ℕ} {α : ℝ≥0} (_hα : 0 < α) (_hα1 : α < 1) {θ : ℝ},
    ∃ C : ℝ, 0 < C ∧
      ∀ {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {R a : ℝ} {b : EuclideanSpace ℝ (Fin (m + 1))}
        {u f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
        {Du : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ},
        let ι : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1)) :=
          fun x' ↦ WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x'.ofLp 0)
        let B₁ : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
          Metric.ball x₀ R ∩ {x | 0 < x (Fin.last m)}
        let B₂ : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
          Metric.ball x₀ (2 * R) ∩ {x | 0 < x (Fin.last m)}
        let T : Set (EuclideanSpace ℝ (Fin m)) := ι ⁻¹' Metric.ball x₀ (2 * R)
        0 ≤ x₀ (Fin.last m) → 0 < R →
        a ≤ 0 → 0 < b (Fin.last m) → b (Fin.last m) / ‖b‖ = θ →
        ContDiffOn ℝ 2 u B₂ → ContinuousOn u (B₂ ∪ ι '' T) →
        ContinuousOn Du (B₂ ∪ ι '' T) → EqOn Du (fderiv ℝ u) B₂ →
        (∀ x ∈ B₂, ∑ i, iteratedFDeriv ℝ 2 u x
          ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] = f x) →
        (∃ K : ℝ≥0, HolderOnWith K α f B₂) →
        ContDiffOn ℝ 1 φ T →
        (∀ K ⊆ T, IsCompact K → ∃ K_φ : ℝ≥0, HolderOnWith K_φ α (fderiv ℝ φ) K) →
        (∀ x' ∈ T, a * u (ι x') + Du (ι x') b = φ x') →
        (∃ K_u : ℝ≥0, HolderOnWith K_u α (iteratedFDeriv ℝ 2 u) B₁) ∧
          ∀ M₀ Mφ Mf : ℝ, 0 ≤ M₀ → 0 ≤ Mφ → 0 ≤ Mf →
            (∀ x ∈ B₂, |u x| ≤ M₀) →
            (∀ x' ∈ T, |φ x'| ≤ Mφ) →
            (∀ j, (∀ x' ∈ T, R * |fderiv ℝ φ x' (EuclideanSpace.single j 1)| ≤ Mφ) ∧
              ∀ x' ∈ T, ∀ y' ∈ T,
                R ^ (1 + (α : ℝ)) * |fderiv ℝ φ x' (EuclideanSpace.single j 1)
                    - fderiv ℝ φ y' (EuclideanSpace.single j 1)| ≤
                  Mφ * dist x' y' ^ (α : ℝ)) →
            (∀ x ∈ B₂, |f x| ≤ Mf) →
            (∀ x ∈ B₂, ∀ y ∈ B₂, R ^ (α : ℝ) * |f x - f y| ≤ Mf * dist x y ^ (α : ℝ)) →
            (∀ i, ∀ x ∈ B₁, R * |fderiv ℝ u x (EuclideanSpace.single i 1)| ≤
                C * (M₀ + R * Mφ / ‖b‖ + R ^ 2 * Mf)) ∧
              ∀ i j,
                (∀ x ∈ B₁, R ^ 2 * |iteratedFDeriv ℝ 2 u x
                    ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤
                  C * (M₀ + R * Mφ / ‖b‖ + R ^ 2 * Mf)) ∧
                ∀ x ∈ B₁, ∀ y ∈ B₁,
                  R ^ (2 + (α : ℝ)) *
                      |iteratedFDeriv ℝ 2 u x
                          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
                        - iteratedFDeriv ℝ 2 u y
                          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤
                    C * (M₀ + R * Mφ / ‖b‖ + R ^ 2 * Mf) * dist x y ^ (α : ℝ))
    {m : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {θ d : ℝ} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {T : Set (EuclideanSpace ℝ (Fin m))}
        {a : ℝ} {b : EuclideanSpace ℝ (Fin (m + 1))}
        {u f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
        {Du : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
        {M₀ Mφ Mf : ℝ},
        let ι : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1)) :=
          fun x' ↦ WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x'.ofLp 0)
        let δ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
          fun x ↦ Metric.infDist x (frontier Ω \ ι '' T)
        IsOpen Ω → Bornology.IsBounded Ω → Metric.diam Ω = d →
        Ω ⊆ {x | 0 < x (Fin.last m)} →
        IsOpen T → ι '' T ⊆ frontier Ω →
        a ≤ 0 → 0 < b (Fin.last m) → b (Fin.last m) / ‖b‖ = θ →
        ContDiffOn ℝ 2 u Ω → ContinuousOn u (Ω ∪ ι '' T) →
        ContinuousOn Du (Ω ∪ ι '' T) → EqOn Du (fderiv ℝ u) Ω →
        (∀ x ∈ Ω, ∑ i, iteratedFDeriv ℝ 2 u x
          ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] = f x) →
        ContDiffOn ℝ 1 φ T →
        (∀ x' ∈ T, a * u (ι x') + Du (ι x') b = φ x') →
        0 ≤ M₀ → 0 ≤ Mφ → 0 ≤ Mf →
        (∀ x ∈ Ω, |u x| ≤ M₀) →
        (∀ x' ∈ T, |φ x'| ≤ Mφ) →
        (∀ j, (∀ x' ∈ T, |fderiv ℝ φ x' (EuclideanSpace.single j 1)| ≤ Mφ) ∧
          HolderOnWith Mφ.toNNReal α (fun x' ↦ fderiv ℝ φ x' (EuclideanSpace.single j 1)) T) →
        (∀ x ∈ Ω, |f x| ≤ Mf) → HolderOnWith Mf.toNNReal α f Ω →
        (∀ i, ∀ x ∈ Ω,
          δ x * |fderiv ℝ u x (EuclideanSpace.single i 1)| ≤ C * (M₀ + Mφ / ‖b‖ + Mf)) ∧
          ∀ i j,
            (∀ x ∈ Ω, δ x ^ 2 * |iteratedFDeriv ℝ 2 u x
                ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤
                  C * (M₀ + Mφ / ‖b‖ + Mf)) ∧
              ∀ x ∈ Ω, ∀ y ∈ Ω,
                min (δ x) (δ y) ^ (2 + (α : ℝ)) *
                    |iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
                      - iteratedFDeriv ℝ 2 u y
                        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤
                  C * (M₀ + Mφ / ‖b‖ + Mf) * dist x y ^ (α : ℝ) := by
  obtain ⟨C₀, hC₀, H⟩ := h626 (m := m) hα hα1 (θ := θ)
  set D : ℝ := 1 + |d| with hD
  have hD1 : 1 ≤ D := by have := abs_nonneg d; linarith
  have hD0 : 0 < D := by linarith
  have hα1' : (α : ℝ) < 1 := by exact_mod_cast hα1
  refine ⟨8192 * C₀ * D ^ 3, by positivity, ?_⟩
  intro Ω T a b u f φ Du M₀ Mφ Mf ι δ hΩo hΩb hdiam hΩH hTo hTf ha hb hθ hu hcu hcDu hDu hlap
    hφ hbc hM₀ hMφ hMf hu0 hφ0 hφ1 hf0 hfH
  set A := M₀ + Mφ / ‖b‖ + Mf with hA_def
  have hP : 0 ≤ Mφ / ‖b‖ := div_nonneg hMφ (norm_nonneg _)
  have hA : 0 ≤ A := by positivity
  have hKA : 0 ≤ C₀ * D ^ 3 * A := by positivity
  have hδdef : ∀ x, δ x = infDist x (frontier Ω \ ι '' T) := fun _ ↦ rfl
  have hδ0 : ∀ x, 0 ≤ δ x := fun x ↦ infDist_nonneg
  have hδD : ∀ x ∈ Ω, δ x ≤ D := by
    intro x hx
    rw [hδdef]
    rcases (frontier Ω \ ι '' T).eq_empty_or_nonempty with he | ⟨z, hz⟩
    · rw [he, infDist_empty]
      linarith
    · refine (infDist_le_dist_of_mem hz).trans ?_
      have h1 : dist x z ≤ diam (closure Ω) :=
        dist_le_diam_of_mem hΩb.closure (subset_closure hx) (frontier_subset_closure hz.1)
      rw [diam_closure, hdiam] at h1
      have := le_abs_self d
      linarith
  have hφH : HolderOnWith ((m : ℝ) * Mφ).toNNReal α (fderiv ℝ φ) T := by
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm]
    refine (norm_le_sum_abs_apply_single _).trans ?_
    calc ∑ j, |(fderiv ℝ φ x - fderiv ℝ φ y) (EuclideanSpace.single j 1)|
        ≤ ∑ _j : Fin m, Mφ * dist x y ^ (α : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          have := (hφ1 j).2.dist_le hx hy
          rw [Real.coe_toNNReal _ hMφ, Real.dist_eq] at this
          simpa using this
      _ = (m : ℝ) * Mφ * dist x y ^ (α : ℝ) := by simp [Finset.sum_const]; ring
  have key : ∀ x ∈ Ω, 0 < δ x → ∃ R : ℝ, 0 < R ∧ δ x ≤ 16 * R ∧
      ∀ y ∈ Ω, dist y x < δ x / 16 → ∀ z ∈ Ω, dist z x < δ x / 16 → ∀ i j,
        R * |fderiv ℝ u y (EuclideanSpace.single i 1)| ≤ C₀ * D ^ 3 * A ∧
        R ^ 2 * |iteratedFDeriv ℝ 2 u y
            ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤ C₀ * D ^ 3 * A ∧
        R ^ (2 + (α : ℝ)) *
            |iteratedFDeriv ℝ 2 u y ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
              - iteratedFDeriv ℝ 2 u z
                ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤
          C₀ * D ^ 3 * A * dist y z ^ (α : ℝ) := by
    intro x hx hδx
    have hfr : ∀ z ∈ frontier Ω, dist x z < δ x → z ∈ Lemma627.flatEmbed m '' T := by
      intro z hz hzx
      by_contra hn
      have := infDist_le_dist_of_mem (x := x) (s := frontier Ω \ ι '' T) ⟨hz, hn⟩
      rw [← hδdef] at this
      linarith
    obtain ⟨x₀, R, hx₀, hR, h16, hRδ, hB₂, hT₂, hB₁⟩ :=
      Lemma627.exists_center_radius hΩo hΩH hx hδx hfr
    have hRD : R ≤ D := hRδ.trans (hδD x hx)
    have hU : ball x₀ (2 * R) ∩ {x | 0 < x (Fin.last m)} ∪
        Lemma627.flatEmbed m '' (Lemma627.flatEmbed m ⁻¹' ball x₀ (2 * R)) ⊆
        Ω ∪ ι '' T := union_subset_union hB₂ (image_mono hT₂)
    have hH := (H (x₀ := x₀) (R := R) (a := a) (b := b) (u := u) (f := f) (φ := φ) (Du := Du)
      hx₀ hR ha hb hθ (hu.mono hB₂) (hcu.mono hU) (hcDu.mono hU) (hDu.mono hB₂)
      (fun y hy ↦ hlap y (hB₂ hy)) ⟨_, hfH.mono hB₂⟩ (hφ.mono hT₂)
      (fun K hK _ ↦ ⟨_, hφH.mono (hK.trans hT₂)⟩) (fun y' hy' ↦ hbc y' (hT₂ hy'))).2
    have hR1α : R ^ (1 + (α : ℝ)) ≤ D ^ 2 := by
      calc R ^ (1 + (α : ℝ)) ≤ D ^ (1 + (α : ℝ)) :=
            Real.rpow_le_rpow hR.le hRD (by positivity)
        _ ≤ D ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1 (by linarith)
        _ = D ^ 2 := Real.rpow_two D
    have hRα : R ^ (α : ℝ) ≤ D := by
      calc R ^ (α : ℝ) ≤ D ^ (α : ℝ) := Real.rpow_le_rpow hR.le hRD (by positivity)
        _ ≤ D ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1 hα1'.le
        _ = D := Real.rpow_one D
    have hD2 : 1 ≤ D ^ 2 := one_le_pow₀ hD1
    obtain ⟨h1, h2⟩ := hH M₀ (D ^ 2 * Mφ) (D * Mf) hM₀ (by positivity) (by positivity)
      (fun y hy ↦ hu0 y (hB₂ hy))
      (fun y' hy' ↦ (hφ0 y' (hT₂ hy')).trans (le_mul_of_one_le_left hMφ hD2))
      (fun j ↦ ⟨fun y' hy' ↦ by
          have h := (hφ1 j).1 y' (hT₂ hy')
          have hg := abs_nonneg (fderiv ℝ φ y' (EuclideanSpace.single j 1))
          nlinarith [mul_le_mul hRD h hg hD0.le,
            mul_le_mul_of_nonneg_right (le_self_pow₀ hD1 two_ne_zero) hMφ],
        fun y' hy' z' hz' ↦ by
          have h := (hφ1 j).2.dist_le (hT₂ hy') (hT₂ hz')
          rw [Real.coe_toNNReal _ hMφ, Real.dist_eq] at h
          have hd := Real.rpow_nonneg (dist_nonneg (x := y') (y := z')) (α : ℝ)
          calc R ^ (1 + (α : ℝ)) * |fderiv ℝ φ y' (EuclideanSpace.single j 1)
                - fderiv ℝ φ z' (EuclideanSpace.single j 1)|
              ≤ D ^ 2 * (Mφ * dist y' z' ^ (α : ℝ)) :=
                mul_le_mul hR1α h (abs_nonneg _) (by positivity)
            _ = D ^ 2 * Mφ * dist y' z' ^ (α : ℝ) := by ring⟩)
      (fun y hy ↦ (hf0 y (hB₂ hy)).trans (le_mul_of_one_le_left hMf hD1))
      (fun y hy z hz ↦ by
        have h := hfH.dist_le (hB₂ hy) (hB₂ hz)
        rw [Real.coe_toNNReal _ hMf, Real.dist_eq] at h
        have hd := Real.rpow_nonneg (dist_nonneg (x := y) (y := z)) (α : ℝ)
        calc R ^ (α : ℝ) * |f y - f z| ≤ D * (Mf * dist y z ^ (α : ℝ)) :=
              mul_le_mul hRα h (abs_nonneg _) hD0.le
          _ = D * Mf * dist y z ^ (α : ℝ) := by ring)
    have hQ : M₀ + R * (D ^ 2 * Mφ) / ‖b‖ + R ^ 2 * (D * Mf) ≤ D ^ 3 * A := by
      have e1 : R * (D ^ 2 * Mφ) / ‖b‖ = R * D ^ 2 * (Mφ / ‖b‖) := by ring
      have k1 : 0 ≤ (D ^ 3 - 1) * M₀ :=
        mul_nonneg (by have := one_le_pow₀ (n := 3) hD1; linarith) hM₀
      have k2 : 0 ≤ D ^ 2 * (D - R) * (Mφ / ‖b‖) :=
        mul_nonneg (mul_nonneg (by positivity) (by linarith)) hP
      have k3 : 0 ≤ D * (D - R) * (D + R) * Mf :=
        mul_nonneg (mul_nonneg (mul_nonneg hD0.le (by linarith)) (by linarith)) hMf
      rw [e1, hA_def]
      nlinarith
    have hQK : C₀ * (M₀ + R * (D ^ 2 * Mφ) / ‖b‖ + R ^ 2 * (D * Mf)) ≤ C₀ * D ^ 3 * A := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hQ hC₀.le
    refine ⟨R, hR, h16, fun y hy hyx z hz hzx i j ↦ ⟨(h1 i y (hB₁ y hy hyx)).trans hQK,
      ((h2 i j).1 y (hB₁ y hy hyx)).trans hQK, ((h2 i j).2 y (hB₁ y hy hyx) z
        (hB₁ z hz hzx)).trans (mul_le_mul_of_nonneg_right hQK (by positivity))⟩⟩
  have hself : ∀ x, 0 < δ x → dist x x < δ x / 16 := fun x hx ↦ by
    rw [dist_self]
    positivity
  have P1 : ∀ i, ∀ x ∈ Ω, δ x * |fderiv ℝ u x (EuclideanSpace.single i 1)| ≤
      16 * (C₀ * D ^ 3 * A) := by
    intro i x hx
    rcases (hδ0 x).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
      positivity
    obtain ⟨R, hR, h16, hk⟩ := key x hx hpos
    have h := (hk x hx (hself x hpos) x hx (hself x hpos) i i).1
    have hab := abs_nonneg (fderiv ℝ u x (EuclideanSpace.single i 1))
    nlinarith [mul_le_mul_of_nonneg_right h16 hab]
  have P2 : ∀ i j, ∀ x ∈ Ω, δ x ^ 2 * |iteratedFDeriv ℝ 2 u x
      ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤ 256 * (C₀ * D ^ 3 * A) := by
    intro i j x hx
    rcases (hδ0 x).eq_or_lt with h0 | hpos
    · rw [← h0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      positivity
    obtain ⟨R, hR, h16, hk⟩ := key x hx hpos
    have h := (hk x hx (hself x hpos) x hx (hself x hpos) i j).2.1
    have hab := abs_nonneg (iteratedFDeriv ℝ 2 u x
      ![EuclideanSpace.single i 1, EuclideanSpace.single j 1])
    have hsq : δ x ^ 2 ≤ (16 * R) ^ 2 := pow_le_pow_left₀ (hδ0 x) h16 2
    nlinarith [mul_le_mul_of_nonneg_right hsq hab]
  have P3 : ∀ i j, ∀ x ∈ Ω, ∀ y ∈ Ω, min (δ x) (δ y) ^ (2 + (α : ℝ)) *
      |iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
        - iteratedFDeriv ℝ 2 u y ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤
      8192 * (C₀ * D ^ 3 * A) * dist x y ^ (α : ℝ) := by
    intro i j x hx y hy
    wlog hxy : δ x ≤ δ y generalizing x y
    · have := this y hy x hx (le_of_not_ge hxy)
      rwa [min_comm, abs_sub_comm, dist_comm] at this
    rw [min_eq_left hxy]
    have hd := Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) (α : ℝ)
    have hab := abs_nonneg
      (iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
        - iteratedFDeriv ℝ 2 u y ![EuclideanSpace.single i 1, EuclideanSpace.single j 1])
    rcases (hδ0 x).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (by positivity), zero_mul]
      positivity
    by_cases hnear : dist y x < δ x / 16
    · obtain ⟨R, hR, h16, hk⟩ := key x hx hpos
      have h3 := (hk x hx (hself x hpos) y hy hnear i j).2.2
      have hpow : δ x ^ (2 + (α : ℝ)) ≤ 4096 * R ^ (2 + (α : ℝ)) := by
        calc δ x ^ (2 + (α : ℝ)) ≤ (16 * R) ^ (2 + (α : ℝ)) :=
              Real.rpow_le_rpow (hδ0 x) h16 (by positivity)
          _ = 16 ^ (2 + (α : ℝ)) * R ^ (2 + (α : ℝ)) := Real.mul_rpow (by norm_num) hR.le
          _ ≤ 4096 * R ^ (2 + (α : ℝ)) := by
            gcongr
            calc (16 : ℝ) ^ (2 + (α : ℝ)) ≤ 16 ^ (3 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = 4096 := by norm_num
      nlinarith [mul_le_mul_of_nonneg_right hpow hab]
    · push Not at hnear
      have htri := abs_sub (iteratedFDeriv ℝ 2 u x
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1])
        (iteratedFDeriv ℝ 2 u y ![EuclideanSpace.single i 1, EuclideanSpace.single j 1])
      have hy2 : δ x ^ 2 * |iteratedFDeriv ℝ 2 u y
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤
          256 * (C₀ * D ^ 3 * A) :=
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hδ0 x) hxy 2) (abs_nonneg _)).trans
          (P2 i j y hy)
      have hsum : δ x ^ 2 *
          |iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
            - iteratedFDeriv ℝ 2 u y ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]|
          ≤ 512 * (C₀ * D ^ 3 * A) := by
        nlinarith [mul_le_mul_of_nonneg_left htri (sq_nonneg (δ x)), P2 i j x hx]
      have hαle : δ x ^ (α : ℝ) ≤ 16 * dist x y ^ (α : ℝ) := by
        calc δ x ^ (α : ℝ) ≤ (16 * dist x y) ^ (α : ℝ) :=
              Real.rpow_le_rpow (hδ0 x) (by rw [dist_comm]; linarith) (by positivity)
          _ = 16 ^ (α : ℝ) * dist x y ^ (α : ℝ) := Real.mul_rpow (by norm_num) dist_nonneg
          _ ≤ 16 * dist x y ^ (α : ℝ) := by
            gcongr
            exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1'.le).trans_eq
              (Real.rpow_one _)
      rw [Real.rpow_add hpos, Real.rpow_two]
      calc δ x ^ 2 * δ x ^ (α : ℝ) *
            |iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
              - iteratedFDeriv ℝ 2 u y ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]|
          = δ x ^ (α : ℝ) * (δ x ^ 2 *
            |iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
              - iteratedFDeriv ℝ 2 u y
                ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]|) := by ring
        _ ≤ (16 * dist x y ^ (α : ℝ)) * (512 * (C₀ * D ^ 3 * A)) :=
            mul_le_mul hαle hsum (by positivity) (by positivity)
        _ = 8192 * (C₀ * D ^ 3 * A) * dist x y ^ (α : ℝ) := by ring
  have hC : 8192 * C₀ * D ^ 3 * A = 8192 * (C₀ * D ^ 3 * A) := by ring
  refine ⟨fun i x hx ↦ ?_, fun i j ↦ ⟨fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩⟩
  · rw [hC]
    linarith [P1 i x hx]
  · rw [hC]
    linarith [P2 i j x hx]
  · rw [hC]
    exact P3 i j x hx y hy

/-- Shape check: `lemma_6_27_of_thm_6_26`, applied to a proof of the statement of `gt_thm_6_26`,
proves the statement of `gt_lemma_6_27`, with the binders of `gt_lemma_6_27` (local copies of the
statement texts). -/
example
    {m : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {θ d : ℝ}
    (gt_thm_6_26 : ∀ {m : ℕ} {α : ℝ≥0} (_hα : 0 < α) (_hα1 : α < 1) {θ : ℝ},
    ∃ C : ℝ, 0 < C ∧
      ∀ {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {R a : ℝ} {b : EuclideanSpace ℝ (Fin (m + 1))}
        {u f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
        {Du : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ},
        let ι : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1)) :=
          fun x' ↦ WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x'.ofLp 0)
        let B₁ : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
          Metric.ball x₀ R ∩ {x | 0 < x (Fin.last m)}
        let B₂ : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
          Metric.ball x₀ (2 * R) ∩ {x | 0 < x (Fin.last m)}
        let T : Set (EuclideanSpace ℝ (Fin m)) := ι ⁻¹' Metric.ball x₀ (2 * R)
        0 ≤ x₀ (Fin.last m) → 0 < R →
        a ≤ 0 → 0 < b (Fin.last m) → b (Fin.last m) / ‖b‖ = θ →
        ContDiffOn ℝ 2 u B₂ → ContinuousOn u (B₂ ∪ ι '' T) →
        ContinuousOn Du (B₂ ∪ ι '' T) → EqOn Du (fderiv ℝ u) B₂ →
        (∀ x ∈ B₂, ∑ i, iteratedFDeriv ℝ 2 u x
          ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] = f x) →
        (∃ K : ℝ≥0, HolderOnWith K α f B₂) →
        ContDiffOn ℝ 1 φ T →
        (∀ K ⊆ T, IsCompact K → ∃ K_φ : ℝ≥0, HolderOnWith K_φ α (fderiv ℝ φ) K) →
        (∀ x' ∈ T, a * u (ι x') + Du (ι x') b = φ x') →
        (∃ K_u : ℝ≥0, HolderOnWith K_u α (iteratedFDeriv ℝ 2 u) B₁) ∧
          ∀ M₀ Mφ Mf : ℝ, 0 ≤ M₀ → 0 ≤ Mφ → 0 ≤ Mf →
            (∀ x ∈ B₂, |u x| ≤ M₀) →
            (∀ x' ∈ T, |φ x'| ≤ Mφ) →
            (∀ j, (∀ x' ∈ T, R * |fderiv ℝ φ x' (EuclideanSpace.single j 1)| ≤ Mφ) ∧
              ∀ x' ∈ T, ∀ y' ∈ T,
                R ^ (1 + (α : ℝ)) * |fderiv ℝ φ x' (EuclideanSpace.single j 1)
                    - fderiv ℝ φ y' (EuclideanSpace.single j 1)| ≤
                  Mφ * dist x' y' ^ (α : ℝ)) →
            (∀ x ∈ B₂, |f x| ≤ Mf) →
            (∀ x ∈ B₂, ∀ y ∈ B₂, R ^ (α : ℝ) * |f x - f y| ≤ Mf * dist x y ^ (α : ℝ)) →
            (∀ i, ∀ x ∈ B₁, R * |fderiv ℝ u x (EuclideanSpace.single i 1)| ≤
                C * (M₀ + R * Mφ / ‖b‖ + R ^ 2 * Mf)) ∧
              ∀ i j,
                (∀ x ∈ B₁, R ^ 2 * |iteratedFDeriv ℝ 2 u x
                    ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤
                  C * (M₀ + R * Mφ / ‖b‖ + R ^ 2 * Mf)) ∧
                ∀ x ∈ B₁, ∀ y ∈ B₁,
                  R ^ (2 + (α : ℝ)) *
                      |iteratedFDeriv ℝ 2 u x
                          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
                        - iteratedFDeriv ℝ 2 u y
                          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤
                    C * (M₀ + R * Mφ / ‖b‖ + R ^ 2 * Mf) * dist x y ^ (α : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {T : Set (EuclideanSpace ℝ (Fin m))}
        {a : ℝ} {b : EuclideanSpace ℝ (Fin (m + 1))}
        {u f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
        {Du : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
        {M₀ Mφ Mf : ℝ},
        let ι : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1)) :=
          fun x' ↦ WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x'.ofLp 0)
        let δ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
          fun x ↦ Metric.infDist x (frontier Ω \ ι '' T)
        IsOpen Ω → Bornology.IsBounded Ω → Metric.diam Ω = d →
        Ω ⊆ {x | 0 < x (Fin.last m)} →
        IsOpen T → ι '' T ⊆ frontier Ω →
        a ≤ 0 → 0 < b (Fin.last m) → b (Fin.last m) / ‖b‖ = θ →
        ContDiffOn ℝ 2 u Ω → ContinuousOn u (Ω ∪ ι '' T) →
        ContinuousOn Du (Ω ∪ ι '' T) → EqOn Du (fderiv ℝ u) Ω →
        (∀ x ∈ Ω, ∑ i, iteratedFDeriv ℝ 2 u x
          ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] = f x) →
        ContDiffOn ℝ 1 φ T →
        (∀ x' ∈ T, a * u (ι x') + Du (ι x') b = φ x') →
        0 ≤ M₀ → 0 ≤ Mφ → 0 ≤ Mf →
        (∀ x ∈ Ω, |u x| ≤ M₀) →
        (∀ x' ∈ T, |φ x'| ≤ Mφ) →
        (∀ j, (∀ x' ∈ T, |fderiv ℝ φ x' (EuclideanSpace.single j 1)| ≤ Mφ) ∧
          HolderOnWith Mφ.toNNReal α (fun x' ↦ fderiv ℝ φ x' (EuclideanSpace.single j 1)) T) →
        (∀ x ∈ Ω, |f x| ≤ Mf) → HolderOnWith Mf.toNNReal α f Ω →
        (∀ i, ∀ x ∈ Ω,
          δ x * |fderiv ℝ u x (EuclideanSpace.single i 1)| ≤ C * (M₀ + Mφ / ‖b‖ + Mf)) ∧
          ∀ i j,
            (∀ x ∈ Ω, δ x ^ 2 * |iteratedFDeriv ℝ 2 u x
                ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤
                  C * (M₀ + Mφ / ‖b‖ + Mf)) ∧
              ∀ x ∈ Ω, ∀ y ∈ Ω,
                min (δ x) (δ y) ^ (2 + (α : ℝ)) *
                    |iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
                      - iteratedFDeriv ℝ 2 u y
                        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤
                  C * (M₀ + Mφ / ‖b‖ + Mf) * dist x y ^ (α : ℝ) :=
  lemma_6_27_of_thm_6_26 gt_thm_6_26 hα hα1

end ReactionDiffusionLib.ObliqueProblem

end
