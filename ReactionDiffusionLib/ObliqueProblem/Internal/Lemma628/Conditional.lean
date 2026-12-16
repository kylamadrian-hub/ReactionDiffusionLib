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
public import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma628.Lift
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma628.Calc
import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma628.Convert
import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma628.Factor
import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma628.Scale

/-!
# Gilbarg–Trudinger Lemma 6.28 from Lemma 6.27

GT p. 125: "The same argument as in Lemma 6.1 provides the following extension", namely a linear
change of variables reducing `L₀ = Aⁱʲ Dᵢⱼ` to the Laplacian. Since `C` in Lemma 6.27 depends
on `b` and `Ω` through the exact values of `bₙ/|b|` and `diam Ω`, the reduction is set up so
that these values are prescribed after the change of variables. GT's proof of Lemma 6.1 uses
a rotation followed by a dilation of `ℝⁿ`; here `u` is instead composed with a non-square
linear map `G : ℝ^{m+3} → ℝ^{m+1}`, so that `bₙ/|b|` and `diam Ω` can be prescribed exactly:

* `Aₛ = (A + Aᵀ)/2 = Σₖ gₖ gₖᵀ` with vectors `gₖ ∈ ℝ^{m+1}`, `k < m + 3`, one of which is `0`
  and all but one of which lie on `xₙ = 0` (`Lemma628.exists_factor`); with `G y = Σₖ yₖ gₖ`,
  `ũ = u ∘ G` satisfies `Δũ = (L₀ u) ∘ G` in two dimensions more (`ℝ^{m+3}`);
* the lifted domain `Ω̃ = {y : G y ∈ Ω, |y - V G y| < ρ}` (`V` a right inverse of `G`) is a
  bounded open subset of the half-space with boundary portion `T̃` on `y_{m+3} = 0`;
  a dilation gives `diam Ω̃ = (w₁ + 2) d` exactly (`Lemma628.liftDomain_smul`);
* the oblique vector `b' = V b + t e₀` (`e₀` the direction with `G e₀ = 0`) has
  `G b' = b` and `b'_{m+3}/|b'| = θ₀ = θ / ((Λ + 1) w₁)` exactly
  (`Lemma628.Adapted.exists_oblique`);
* Lemma 6.27 for `ũ` on `Ω̃ ∪ T̃` gives the estimate for `u` on `Ω ∪ T`
  (`Lemma628.Adapted.estimates_of_lift`).

Here `w₁ = 1 + λ⁻¹` bounds `‖V‖` and `g₁ = (m + 3)((m + 1)Λ + 1)` bounds `‖G‖`.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.lemma_6_28_of_lemma_6_27`: the statement of
  `gt_lemma_6_28`, assuming the statement of `gt_lemma_6_27` (both copied verbatim).
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem

open Set Metric
open scoped NNReal Pointwise
open ReactionDiffusionLib.ObliqueProblem.Thm626 (flatEmb)
open ReactionDiffusionLib.ObliqueProblem.Lemma628

/-- **The lifted problem.** For `A` with `λ|ξ|² ≤ ξᵀAξ ≤ Λ|ξ|²`, a bounded open nonempty `Ω` with
`diam Ω = d` and `b` with `bₙ > 0`, `bₙ/|b| = θ`: there are an adapted pair `(G, V)` (with
`‖G‖ ≤ s⁻¹ g₁`, `‖V‖ ≤ s w₁`, `s ≥ 1`), and `b'`, such that `Σₖ gₖ gₖᵀ = s⁻² Aₛ`, the lifted
domain of radius `s d` has diameter `(w₁ + 2) d`, `G b' = b` and `b'_{m+3}/|b'| = θ / ((Λ + 1) w₁)`;
here `w₁ = 1 + λ⁻¹` and `g₁ = (m + 3)((m + 1)Λ + 1)`. -/
theorem exists_lift {m : ℕ} {lam Lam θ d : ℝ} (hlam : 0 < lam) (hLam : 0 < Lam)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {b : EuclideanSpace ℝ (Fin (m + 1))} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hdiam : diam Ω = d) (hne : Ω.Nonempty) (hbn : 0 < b (Fin.last m))
    (hθ : b (Fin.last m) / ‖b‖ = θ)
    (hA : ∀ ξ : EuclideanSpace ℝ (Fin (m + 1)),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A i j * ξ i * ξ j ∧ ∑ i, ∑ j, A i j * ξ i * ξ j ≤ Lam * ‖ξ‖ ^ 2) :
    ∃ (G : EuclideanSpace ℝ (Fin (m + 2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
      (V : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 2 + 1)))
      (s c : ℝ) (b' : EuclideanSpace ℝ (Fin (m + 2 + 1))),
      1 ≤ s ∧ 0 < d ∧
      Adapted G V c (s⁻¹ * ((m + 3) * ((m + 1) * Lam + 1))) (s * (1 + lam⁻¹)) ∧
      diam (liftDomain G V (s * d) Ω) = (1 + lam⁻¹ + 2) * d ∧
      G b' = b ∧ 0 < b' (Fin.last (m + 2)) ∧
      b' (Fin.last (m + 2)) / ‖b'‖ = θ / ((Lam + 1) * (1 + lam⁻¹)) ∧
      ∀ i j, ∑ k, G (EuclideanSpace.single k 1) i * G (EuclideanSpace.single k 1) j =
        s⁻¹ ^ 2 * ((A i j + A j i) / 2) := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hw₁0 : 0 < 1 + lam⁻¹ := by positivity
  have hg₁0 : 0 < ((m : ℝ) + 3) * ((m + 1) * Lam + 1) := by positivity
  obtain ⟨G₁, V₁, c₁, hc₁, hc₁L, hcol, hlast, hzero, hgv, hv0, hnG, hnV⟩ :=
    exists_factor A hlam hA
  have h₁ : Adapted G₁ V₁ c₁ ((m + 3) * ((m + 1) * Lam + 1)) (1 + lam⁻¹) :=
    ⟨hgv, hlast, hzero, hv0, hc₁, hg₁0, hw₁0.le, hnG, hnV⟩
  -- `d > 0`.
  have hd : 0 < d := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ x₀ hx₀
    have he : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := by simp
    have hnorm : ‖(ε / 2) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (m + 1)))‖ =
        ε / 2 := by
      rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]
    have hmem : x₀ + (ε / 2) • EuclideanSpace.single 0 1 ∈ Ω := hball (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hnorm]; linarith)
    have := dist_le_diam_of_mem hb hx₀ hmem
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, hnorm, hdiam] at this
    linarith
  -- The lifted domain at scale `1`, then rescaled.
  have hX0 := h₁.diam_liftDomain_pos (ρ := d) hd hb hx₀
  have hXD : diam (liftDomain G₁ V₁ d Ω) ≤ (1 + lam⁻¹ + 2) * d := by
    have := h₁.diam_liftDomain_le (ρ := d) hd.le hb
    rw [hdiam] at this; linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (1 + lam⁻¹ + 2) * d / diam (liftDomain G₁ V₁ d Ω) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs1 : 1 ≤ s := by rw [hs, le_div_iff₀ hX0]; linarith
  have h := h₁.smul hs0
  have hdiamX : diam (liftDomain (s⁻¹ • G₁) (s • V₁) (s * d) Ω) = (1 + lam⁻¹ + 2) * d := by
    rw [liftDomain_smul hs0, diam_smul₀, Real.norm_of_nonneg hs0.le, hs]
    field_simp
  -- The oblique vector.
  have hbnorm : 0 < ‖b‖ := norm_pos_iff.2 fun h0 ↦ by simp [h0] at hbn
  have hθb : b (Fin.last m) = θ * ‖b‖ := by rw [← hθ]; field_simp
  have hθ0 : 0 < θ := by rw [← hθ]; positivity
  have hθ₀ : 0 < θ / ((Lam + 1) * (1 + lam⁻¹)) := by positivity
  obtain ⟨b', hGb', hb'n, hb'θ⟩ := h.exists_oblique hbn hθ₀ (by
    rw [smul_apply, norm_smul, Real.norm_of_nonneg hs0.le]
    calc θ / ((Lam + 1) * (1 + lam⁻¹)) * (s⁻¹ * c₁) * (s * ‖V₁ b‖)
        = θ / ((Lam + 1) * (1 + lam⁻¹)) * (c₁ * ‖V₁ b‖) := by field_simp
      _ ≤ θ / ((Lam + 1) * (1 + lam⁻¹)) * ((Lam + 1) * ((1 + lam⁻¹) * ‖b‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hc₁L (hnV b) (norm_nonneg _) (by positivity))
            hθ₀.le
      _ = b (Fin.last m) := by rw [hθb]; field_simp)
  refine ⟨s⁻¹ • G₁, s • V₁, s, s⁻¹ * c₁, b', hs1, hd, h, hdiamX, hGb', hb'n, hb'θ, ?_⟩
  intro i j
  rw [← hcol i j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [smul_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Enlarging the constant in the weighted estimates. -/
theorem estimates_mono {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u δ : EuclideanSpace ℝ (Fin n) → ℝ} {K K' : ℝ} (hK : K ≤ K')
    (h : (∀ i, ∀ x ∈ Ω, δ x * |fderiv ℝ u x (EuclideanSpace.single i 1)| ≤ K) ∧
      ∀ i j,
        (∀ x ∈ Ω, δ x ^ 2 *
          |iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤ K) ∧
        ∀ x ∈ Ω, ∀ y ∈ Ω, min (δ x) (δ y) ^ (2 + (α : ℝ)) *
            |iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
              - iteratedFDeriv ℝ 2 u y ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤
          K * dist x y ^ (α : ℝ)) :
    (∀ i, ∀ x ∈ Ω, δ x * |fderiv ℝ u x (EuclideanSpace.single i 1)| ≤ K') ∧
      ∀ i j,
        (∀ x ∈ Ω, δ x ^ 2 *
          |iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤ K') ∧
        ∀ x ∈ Ω, ∀ y ∈ Ω, min (δ x) (δ y) ^ (2 + (α : ℝ)) *
            |iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
              - iteratedFDeriv ℝ 2 u y ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤
          K' * dist x y ^ (α : ℝ) :=
  ⟨fun i x hx ↦ (h.1 i x hx).trans hK, fun i j ↦ ⟨fun x hx ↦ ((h.2 i j).1 x hx).trans hK,
    fun x hx y hy ↦ ((h.2 i j).2 x hx y hy).trans
      (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg dist_nonneg _))⟩⟩

/-- The right-hand side of the lifted estimate. -/
theorem rhs_bound (m : ℕ) {C₀ Kr g₁ s M₀ Mφ Mf nb nb' : ℝ} (hC₀ : 0 ≤ C₀)
    (hKr : Kr = 1 + (m + 1) * (1 + g₁) ^ 2 * g₁ + (1 + g₁)) (hg₁0 : 0 < g₁) (hs0 : 0 < s)
    (hsinv : s⁻¹ ≤ 1) (hγ1 : s⁻¹ * g₁ ≤ g₁) (hM₀ : 0 ≤ M₀) (hMφ : 0 ≤ Mφ) (hMf : 0 ≤ Mf)
    (hnb : 0 < nb) (hnb' : 0 < nb') (hbb : nb ≤ s⁻¹ * g₁ * nb') :
    C₀ * (M₀ + Mφ * ((m + 1) * (1 + s⁻¹ * g₁) ^ 2) / nb' + s⁻¹ ^ 2 * Mf * (1 + s⁻¹ * g₁)) ≤
      C₀ * Kr * (M₀ + Mφ / nb + Mf) := by
  have hγ0 : 0 ≤ s⁻¹ * g₁ := by positivity
  have hX : 0 ≤ Mφ / nb := by positivity
  have hφr : Mφ * ((m + 1) * (1 + s⁻¹ * g₁) ^ 2) / nb' ≤
      (m + 1) * (1 + g₁) ^ 2 * g₁ * (Mφ / nb) := by
    rw [div_le_iff₀ hnb']
    calc Mφ * ((m + 1) * (1 + s⁻¹ * g₁) ^ 2) ≤ Mφ * ((m + 1) * (1 + g₁) ^ 2) :=
          mul_le_mul_of_nonneg_left (by gcongr) hMφ
      _ = (m + 1) * (1 + g₁) ^ 2 * (Mφ / nb) * nb := by field_simp
      _ ≤ (m + 1) * (1 + g₁) ^ 2 * (Mφ / nb) * (g₁ * nb') :=
          mul_le_mul_of_nonneg_left (hbb.trans (mul_le_mul_of_nonneg_right hγ1 hnb'.le))
            (by positivity)
      _ = _ := by ring
  have hfr : s⁻¹ ^ 2 * Mf * (1 + s⁻¹ * g₁) ≤ (1 + g₁) * Mf := by
    have : s⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hsinv
    calc s⁻¹ ^ 2 * Mf * (1 + s⁻¹ * g₁) ≤ 1 * Mf * (1 + g₁) :=
          mul_le_mul (mul_le_mul_of_nonneg_right this hMf) (by linarith) (by positivity)
            (by positivity)
      _ = (1 + g₁) * Mf := by ring
  rw [mul_assoc C₀ Kr]
  refine mul_le_mul_of_nonneg_left ?_ hC₀
  have hdiff : Kr * (M₀ + Mφ / nb + Mf) - (M₀ + (m + 1) * (1 + g₁) ^ 2 * g₁ * (Mφ / nb) +
      (1 + g₁) * Mf) = ((m + 1) * (1 + g₁) ^ 2 * g₁ + (1 + g₁)) * M₀ + (2 + g₁) * (Mφ / nb) +
      (1 + (m + 1) * (1 + g₁) ^ 2 * g₁) * Mf := by rw [hKr]; ring
  have hpos : 0 ≤ ((m + 1) * (1 + g₁) ^ 2 * g₁ + (1 + g₁)) * M₀ + (2 + g₁) * (Mφ / nb) +
      (1 + (m + 1) * (1 + g₁) ^ 2 * g₁) * Mf := by positivity
  linarith

/-- **GT Lemma 6.28 from GT Lemma 6.27.** The hypothesis `h627` is the statement of
`gt_lemma_6_27` and the conclusion is the statement of `gt_lemma_6_28`, both copied verbatim (in
`h627` the leading binders of `gt_lemma_6_27` become a `∀`, with `hα`, `hα1` renamed `_hα`,
`_hα1` since they are not referenced). Lemma 6.27 is used in dimension `m + 3`. -/
theorem lemma_6_28_of_lemma_6_27
    (h627 : ∀ {m : ℕ} {α : ℝ≥0} (_hα : 0 < α) (_hα1 : α < 1) {θ d : ℝ},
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
                  C * (M₀ + Mφ / ‖b‖ + Mf) * dist x y ^ (α : ℝ))
    {m : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {lam Lam θ d : ℝ} (hlam : 0 < lam)
    (hLam : 0 < Lam) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {T : Set (EuclideanSpace ℝ (Fin m))}
        {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {a : ℝ} {b : EuclideanSpace ℝ (Fin (m + 1))}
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
        (∀ ξ : EuclideanSpace ℝ (Fin (m + 1)),
          lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A i j * ξ i * ξ j ∧
            ∑ i, ∑ j, A i j * ξ i * ξ j ≤ Lam * ‖ξ‖ ^ 2) →
        ContDiffOn ℝ 2 u Ω → ContinuousOn u (Ω ∪ ι '' T) →
        ContinuousOn Du (Ω ∪ ι '' T) → EqOn Du (fderiv ℝ u) Ω →
        (∀ x ∈ Ω, ∑ i, ∑ j, A i j * iteratedFDeriv ℝ 2 u x
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] = f x) →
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
  obtain ⟨C₀, hC₀, hC₀'⟩ := h627 (m := m + 2) hα hα1 (θ := θ / ((Lam + 1) * (1 + lam⁻¹)))
    (d := (1 + lam⁻¹ + 2) * d)
  clear h627
  have hg₁0 : 0 < ((m : ℝ) + 3) * ((m + 1) * Lam + 1) := by positivity
  obtain ⟨g₁, hg₁⟩ : ∃ g₁ : ℝ, g₁ = (m + 3) * ((m + 1) * Lam + 1) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (m + 3) * (1 + (g₁ * (1 + lam⁻¹) + (1 + lam⁻¹) *
      (1 + (1 + lam⁻¹) * g₁))) := ⟨_, rfl⟩
  obtain ⟨Kr, hKr⟩ : ∃ Kr : ℝ, Kr = 1 + (m + 1) * (1 + g₁) ^ 2 * g₁ + (1 + g₁) := ⟨_, rfl⟩
  rw [← hg₁] at hg₁0
  have hP0 : 0 < P := by rw [hP]; positivity
  have hKr0 : 0 < Kr := by rw [hKr]; positivity
  refine ⟨C₀ * P ^ 3 * Kr, by positivity, ?_⟩
  intro Ω T A a b u f φ Du M₀ Mφ Mf ι δ hΩ hb hdiam hhalf hT hTf ha hbn hθ hA hu hu0 hDu
    hDuEq hLap hφ hbc hM₀ hMφ hMf hub hφb hφ' hfb hfh
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨G, V, s, c, b', hs1, hd, h, hdiamX, hGb', hb'n, hb'θ, hcolG⟩ :=
    exists_lift hlam hLam hΩ hb hdiam hne hbn hθ hA
  rw [← hg₁] at h
  have hs0 : 0 < s := zero_lt_one.trans_le hs1
  have hsinv : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
  have hγ0 : 0 ≤ s⁻¹ * g₁ := by positivity
  have hγ1 : s⁻¹ * g₁ ≤ g₁ := mul_le_of_le_one_left hg₁0.le hsinv
  have hmaps : MapsTo G (liftDomain G V (s * d) Ω ∪ flatEmb (m + 2) '' liftPortion G V (s * d) T)
      (Ω ∪ ι '' T) := by
    rintro y (hy | ⟨z, hz, rfl⟩)
    · exact Or.inl hy.1
    · exact Or.inr ⟨tangMap G z, hz.1, (h.G_flatEmb z).symm⟩
  have hφ'' := fderiv_comp_bounds (T' := liftPortion G V (s * d) T) hα1.le (tangMap G) hγ0 hMφ
    h.norm_tangMap_le hT hφ (fun z hz ↦ hz.1) hφ'
  have hf'' := comp_clm_bounds (Ω' := liftDomain G V (s * d) Ω) hα1.le G hγ0
    (by positivity : 0 ≤ s⁻¹ ^ 2) hMf h.normG (fun y hy ↦ hy.1) hfb hfh
  obtain ⟨E1, E2⟩ := hC₀' (Ω := liftDomain G V (s * d) Ω) (T := liftPortion G V (s * d) T)
    (a := a) (b := b') (u := u ∘ G) (f := fun y ↦ s⁻¹ ^ 2 * f (G y)) (φ := φ ∘ tangMap G)
    (Du := fun y ↦ (Du (G y)).comp G) (M₀ := M₀) (Mφ := Mφ * ((m + 1) * (1 + s⁻¹ * g₁) ^ 2))
    (Mf := s⁻¹ ^ 2 * Mf * (1 + s⁻¹ * g₁))
    (isOpen_liftDomain hΩ) (h.isBounded_liftDomain hb) hdiamX (h.liftDomain_subset hhalf)
    (isOpen_liftPortion hT) (h.flatEmb_image_subset_frontier hΩ hTf) ha hb'n hb'θ
    (hu.comp G.contDiff.contDiffOn fun y hy ↦ hy.1)
    (hu0.comp G.continuous.continuousOn hmaps)
    ((hDu.comp G.continuous.continuousOn hmaps).clm_comp continuousOn_const)
    (fun y hy ↦ by
      change (Du (G y)).comp G = _
      rw [fderiv_comp_clm G hu hΩ hy.1, hDuEq hy.1])
    (fun y hy ↦ by
      rw [laplacian_comp_clm A G _ hcolG hu hΩ hy.1, hLap _ hy.1])
    (hφ.comp (tangMap G).contDiff.contDiffOn fun z hz ↦ hz.1)
    (fun z hz ↦ by
      change a * u (G (flatEmb (m + 2) z)) + Du (G (flatEmb (m + 2) z)) (G b') =
        φ (tangMap G z)
      rw [h.G_flatEmb, hGb']
      exact hbc _ hz.1)
    hM₀ (by positivity) (by positivity) (fun y hy ↦ hub _ hy.1)
    (fun z hz ↦ (hφb _ hz.1).trans (le_mul_of_one_le_right hMφ (by nlinarith)))
    hφ'' hf''.1 hf''.2
  have hconv := h.estimates_of_lift (T := T) (by positivity : 0 < s * d) hΩ hb hα1.le hu
    (K := C₀ * (M₀ + Mφ * ((m + 1) * (1 + s⁻¹ * g₁) ^ 2) / ‖b'‖ +
      s⁻¹ ^ 2 * Mf * (1 + s⁻¹ * g₁))) (by positivity) E1 E2
  have hPeq : ((m : ℝ) + 3) * (1 + (s⁻¹ * g₁ + diam Ω * (1 + s * (1 + lam⁻¹) * (s⁻¹ * g₁)) /
      (s * d)) * (s * (1 + lam⁻¹))) = P := by
    rw [hdiam, hP]; field_simp
  rw [hPeq] at hconv
  have hb'0 : 0 < ‖b'‖ := norm_pos_iff.2 fun h0 ↦ by simp [h0] at hb'n
  have hb0 : 0 < ‖b‖ := norm_pos_iff.2 fun h0 ↦ by simp [h0] at hbn
  have hbb : ‖b‖ ≤ s⁻¹ * g₁ * ‖b'‖ := by rw [← hGb']; exact h.normG b'
  exact estimates_mono ((mul_le_mul_of_nonneg_left (rhs_bound m hC₀.le hKr hg₁0 hs0 hsinv hγ1
    hM₀ hMφ hMf hb0 hb'0 hbb) (by positivity)).trans_eq (by ring)) hconv

/-- Shape check: `lemma_6_28_of_lemma_6_27`, applied to a proof of the statement of
`gt_lemma_6_27`, proves the statement of `gt_lemma_6_28`, with the binders of `gt_lemma_6_28`
(local copies of the statement texts). -/
example
    {m : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {lam Lam θ d : ℝ} (hlam : 0 < lam)
    (hLam : 0 < Lam)
    (gt_lemma_6_27 : ∀ {m : ℕ} {α : ℝ≥0} (_hα : 0 < α) (_hα1 : α < 1) {θ d : ℝ},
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
                  C * (M₀ + Mφ / ‖b‖ + Mf) * dist x y ^ (α : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {T : Set (EuclideanSpace ℝ (Fin m))}
        {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {a : ℝ} {b : EuclideanSpace ℝ (Fin (m + 1))}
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
        (∀ ξ : EuclideanSpace ℝ (Fin (m + 1)),
          lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A i j * ξ i * ξ j ∧
            ∑ i, ∑ j, A i j * ξ i * ξ j ≤ Lam * ‖ξ‖ ^ 2) →
        ContDiffOn ℝ 2 u Ω → ContinuousOn u (Ω ∪ ι '' T) →
        ContinuousOn Du (Ω ∪ ι '' T) → EqOn Du (fderiv ℝ u) Ω →
        (∀ x ∈ Ω, ∑ i, ∑ j, A i j * iteratedFDeriv ℝ 2 u x
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] = f x) →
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
  lemma_6_28_of_lemma_6_27 gt_lemma_6_27 hα hα1 hlam hLam

end ReactionDiffusionLib.ObliqueProblem

end
