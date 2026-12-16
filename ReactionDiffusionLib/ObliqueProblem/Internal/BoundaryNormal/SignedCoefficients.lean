/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.BoundaryNormal.SignExtension
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Topology.MetricSpace.Holder

/-!
# Multiplying oblique boundary data by a smooth sign function

Boundary data `g ∈ C^{1,α}(∂Ω)` are encoded by an extension `g'` with `g' = g` on `∂Ω`,
`g' ∈ C(Ω̄) ∩ C¹(Ω)`, `g'` and `Dg'` bounded in `Ω`, and `Dg'` uniformly `α`-Hölder in `Ω`. Let
`σ : E → [-1, 1]` be `C¹` with `σ`, `Dσ` globally Lipschitz, `Dσ` bounded, and such that
`Dσ x ≠ 0` at `x ∈ Ω` forces `B_δ(x) ⊆ Ω`. Then `σ g'` is an extension of the same kind for
`σ g`. The last condition gives `‖g'(x) - g'(y)‖ ≤ K |x - y|` whenever `Dσ(y) ≠ 0` and
`|x - y| < δ` (mean value inequality on `B_δ(y)`), which is the only place where the geometry of
`Ω` enters.

For a `C^{2,α}` domain and the sign function of
`ReactionDiffusionLib.ObliqueProblem.exists_contDiff_sign_inner_inwardUnitNormal`, this turns the
boundary operator `γ u + β · Du` into `σγ u + σβ · Du` with `⟪σβ, -ν⟫ > 0` on `∂Ω`, and right-hand
side `σφ`; on `∂Ω`, `σ = ±1`, so both boundary conditions are equivalent.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.holderOnWith_smul_fderiv_add_smulRight`.
* `ReactionDiffusionLib.ObliqueProblem.exists_extension_smul_of_sign`.
* `ReactionDiffusionLib.ObliqueProblem.exists_extension_mul_of_sign`.
* `ReactionDiffusionLib.ObliqueProblem.exists_sign_normalization`.
* `ReactionDiffusionLib.ObliqueProblem.boundaryCondition_smul_iff`.
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem

open Set Metric TauCeti.PDE
open scoped InnerProductSpace NNReal ContDiff

section General

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

private lemma le_rpow_mul_rpow {d D a : ℝ} (hd : 0 ≤ d) (hdD : d ≤ D) (ha1 : a ≤ 1) :
    d ≤ D ^ (1 - a) * d ^ a := by
  rcases hd.eq_or_lt with rfl | hd
  · exact mul_nonneg (Real.rpow_nonneg hdD _) (Real.rpow_nonneg le_rfl _)
  calc d = d ^ (1 - a) * d ^ a := by rw [← Real.rpow_add hd]; simp
    _ ≤ D ^ (1 - a) * d ^ a :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd.le hdD (by linarith))
          (Real.rpow_nonneg hd.le _)

private lemma one_le_inv_rpow_mul_rpow {d δ a : ℝ} (hδ : 0 < δ) (hδd : δ ≤ d) (ha0 : 0 ≤ a) :
    1 ≤ (δ ^ a)⁻¹ * d ^ a := by
  rw [le_inv_mul_iff₀ (Real.rpow_pos_of_pos hδ a), mul_one]
  exact Real.rpow_le_rpow hδ.le hδd ha0

/-- **Hölder bound for `D(σ g)`.** With `σ`, `Dσ` globally `C`-Lipschitz, `|σ| ≤ 1`,
`‖Dσ‖ ≤ C`, `Dσ x ≠ 0 → B_δ(x) ⊆ Ω` on `Ω`, and `g` `C¹` on the bounded open set `Ω` with
`‖g‖, ‖Dg‖ ≤ K` and `Dg` `(K, α)`-Hölder there, the map `x ↦ σ x • Dg x + Dσ x ⊗ g x` is
`α`-Hölder on `Ω` with constant `K + 3 C K (diam Ω)^{1-α} + 2 C K δ^{-α}`. -/
theorem holderOnWith_smul_fderiv_add_smulRight {Ω : Set E} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {α : ℝ≥0} (hα1 : α ≤ 1) {σ : E → ℝ} {C : ℝ≥0}
    (hσ1 : ∀ x, |σ x| ≤ 1) (hσL : LipschitzWith C σ) (hDσL : LipschitzWith C (fderiv ℝ σ))
    (hDσ : ∀ x, ‖fderiv ℝ σ x‖ ≤ C) {δ : ℝ} (hδ : 0 < δ)
    (hσδ : ∀ x ∈ Ω, fderiv ℝ σ x ≠ 0 → ball x δ ⊆ Ω) {g : E → F} {K : ℝ≥0}
    (hgd : ContDiffOn ℝ 1 g Ω) (hgb : ∀ x ∈ Ω, ‖g x‖ ≤ K ∧ ‖fderiv ℝ g x‖ ≤ K)
    (hgH : HolderOnWith K α (fderiv ℝ g) Ω) :
    HolderOnWith (K + 3 * C * K * diam Ω ^ (1 - (α : ℝ)) + 2 * C * K * (δ ^ (α : ℝ))⁻¹).toNNReal α
      (fun x ↦ σ x • fderiv ℝ g x + (fderiv ℝ σ x).smulRight (g x)) Ω := by
  set D' : ℝ := diam Ω ^ (1 - (α : ℝ))
  set δ' : ℝ := (δ ^ (α : ℝ))⁻¹
  set G := fderiv ℝ g
  set S := fderiv ℝ σ
  have ha0 : 0 ≤ (α : ℝ) := α.2
  have ha1 : (α : ℝ) ≤ 1 := by exact_mod_cast hα1
  have hD' : 0 ≤ D' := Real.rpow_nonneg diam_nonneg _
  have hδ' : 0 ≤ δ' := inv_nonneg.2 (Real.rpow_nonneg hδ.le _)
  have hC : (0 : ℝ) ≤ C := C.2
  have hK : (0 : ℝ) ≤ K := K.2
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm]
  set d := dist x y
  have hd0 : 0 ≤ d := dist_nonneg
  have hda : 0 ≤ d ^ (α : ℝ) := Real.rpow_nonneg hd0 _
  have hdd : d ≤ D' * d ^ (α : ℝ) := le_rpow_mul_rpow hd0 (dist_le_diam_of_mem hΩb hx hy) ha1
  have hCKd : (C : ℝ) * d * K ≤ C * K * (D' * d ^ (α : ℝ)) := by
    calc (C : ℝ) * d * K = C * K * d := by ring
      _ ≤ C * K * (D' * d ^ (α : ℝ)) := mul_le_mul_of_nonneg_left hdd (by positivity)
  have hsplit : (σ x • G x + (S x).smulRight (g x)) - (σ y • G y + (S y).smulRight (g y)) =
      σ x • (G x - G y) + (σ x - σ y) • G y +
        ((S x - S y).smulRight (g x) + (S y).smulRight (g x - g y)) := by
    ext v
    simp only [sub_apply, add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_sub, sub_smul]
    abel
  have hT1 : ‖σ x • (G x - G y)‖ ≤ K * d ^ (α : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs]
    have hG : ‖G x - G y‖ ≤ K * d ^ (α : ℝ) := by
      have h := hgH.dist_le hx hy
      rwa [dist_eq_norm (G x)] at h
    calc |σ x| * ‖G x - G y‖ ≤ 1 * (K * d ^ (α : ℝ)) :=
          mul_le_mul (hσ1 x) hG (norm_nonneg _) zero_le_one
      _ = K * d ^ (α : ℝ) := one_mul _
  have hT2 : ‖(σ x - σ y) • G y‖ ≤ C * K * (D' * d ^ (α : ℝ)) := by
    rw [norm_smul, Real.norm_eq_abs]
    have h : |σ x - σ y| ≤ C * d := by
      have h := hσL.dist_le_mul x y
      rwa [Real.dist_eq (σ x)] at h
    exact (mul_le_mul h (hgb y hy).2 (norm_nonneg _) (by positivity)).trans hCKd
  have hT3 : ‖(S x - S y).smulRight (g x)‖ ≤ C * K * (D' * d ^ (α : ℝ)) := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    have h : ‖S x - S y‖ ≤ C * d := by
      have h := hDσL.dist_le_mul x y
      rwa [dist_eq_norm (S x)] at h
    exact (mul_le_mul h (hgb x hx).1 (norm_nonneg _) (by positivity)).trans hCKd
  have hT4 : ‖(S y).smulRight (g x - g y)‖ ≤
      C * K * (D' * d ^ (α : ℝ)) + 2 * C * K * (δ' * d ^ (α : ℝ)) := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    by_cases h0 : S y = 0
    · rw [h0, norm_zero, zero_mul]
      positivity
    have hball := hσδ y hy h0
    by_cases hdδ : d < δ
    · have hmv : ‖g x - g y‖ ≤ K * ‖x - y‖ :=
        (convex_ball y δ).norm_image_sub_le_of_norm_fderiv_le
          (fun z hz ↦ (hgd.differentiableOn one_ne_zero).differentiableAt
            (hΩo.mem_nhds (hball hz)))
          (fun z hz ↦ (hgb z (hball hz)).2) (mem_ball_self hδ) hdδ
      rw [← dist_eq_norm x y] at hmv
      calc ‖S y‖ * ‖g x - g y‖ ≤ C * (K * d) := mul_le_mul (hDσ y) hmv (norm_nonneg _) hC
        _ = C * d * K := by ring
        _ ≤ C * K * (D' * d ^ (α : ℝ)) := hCKd
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · have h1 := one_le_inv_rpow_mul_rpow hδ (not_lt.1 hdδ) ha0
      have h2 : ‖g x - g y‖ ≤ 2 * K :=
        (norm_sub_le _ _).trans (by linarith [(hgb x hx).1, (hgb y hy).1])
      calc ‖S y‖ * ‖g x - g y‖ ≤ C * (2 * K) := mul_le_mul (hDσ y) h2 (norm_nonneg _) hC
        _ = 2 * C * K * 1 := by ring
        _ ≤ 2 * C * K * (δ' * d ^ (α : ℝ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  rw [hsplit]
  calc ‖σ x • (G x - G y) + (σ x - σ y) • G y +
        ((S x - S y).smulRight (g x) + (S y).smulRight (g x - g y))‖
      ≤ ‖σ x • (G x - G y)‖ + ‖(σ x - σ y) • G y‖ +
          (‖(S x - S y).smulRight (g x)‖ + ‖(S y).smulRight (g x - g y)‖) :=
        (norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ (K + 3 * C * K * D' + 2 * C * K * δ') * d ^ (α : ℝ) := by
        nlinarith [hT1, hT2, hT3, hT4]

/-- **Sign normalisation of boundary data.** If `g ∈ C^{1,α}(∂Ω)` is encoded by an extension
`g'` (as in Gilbarg–Trudinger Theorem 6.31) and `σ` is as in
`ReactionDiffusionLib.ObliqueProblem.holderOnWith_smul_fderiv_add_smulRight`, then `σ g` is
encoded by the extension `σ g'`. -/
theorem exists_extension_smul_of_sign {Ω : Set E} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {α : ℝ≥0} (hα1 : α ≤ 1) {σ : E → ℝ} {C : ℝ≥0}
    (hσ : ContDiff ℝ 1 σ) (hσ1 : ∀ x, |σ x| ≤ 1) (hσL : LipschitzWith C σ)
    (hDσL : LipschitzWith C (fderiv ℝ σ)) (hDσ : ∀ x, ‖fderiv ℝ σ x‖ ≤ C) {δ : ℝ} (hδ : 0 < δ)
    (hσδ : ∀ x ∈ Ω, fderiv ℝ σ x ≠ 0 → ball x δ ⊆ Ω) {g : E → F}
    (hg : ∃ (g' : E → F) (K : ℝ≥0), EqOn g' g (frontier Ω) ∧ ContinuousOn g' (closure Ω) ∧
      ContDiffOn ℝ 1 g' Ω ∧ (∀ x ∈ Ω, ‖g' x‖ ≤ K ∧ ‖fderiv ℝ g' x‖ ≤ K) ∧
        HolderOnWith K α (fderiv ℝ g') Ω) :
    ∃ (h' : E → F) (K : ℝ≥0), EqOn h' (fun x ↦ σ x • g x) (frontier Ω) ∧
      ContinuousOn h' (closure Ω) ∧ ContDiffOn ℝ 1 h' Ω ∧
        (∀ x ∈ Ω, ‖h' x‖ ≤ K ∧ ‖fderiv ℝ h' x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ h') Ω := by
  obtain ⟨g', K, hEq, hc, hd, hb, hH⟩ := hg
  have hfd : ∀ x ∈ Ω, fderiv ℝ (fun y ↦ σ y • g' y) x =
      σ x • fderiv ℝ g' x + (fderiv ℝ σ x).smulRight (g' x) := fun x hx ↦
    fderiv_smul (hσ.differentiable one_ne_zero x)
      ((hd.differentiableOn one_ne_zero).differentiableAt (hΩo.mem_nhds hx))
  have hHol := holderOnWith_smul_fderiv_add_smulRight hΩo hΩb hα1 hσ1 hσL hDσL hDσ hδ hσδ hd
    hb hH
  set M : ℝ := K + 3 * C * K * diam Ω ^ (1 - (α : ℝ)) + 2 * C * K * (δ ^ (α : ℝ))⁻¹
  have hC : (0 : ℝ) ≤ C := C.2
  have hK : (0 : ℝ) ≤ K := K.2
  have hM : 0 ≤ M := by
    have : 0 ≤ diam Ω ^ (1 - (α : ℝ)) := Real.rpow_nonneg diam_nonneg _
    have : 0 ≤ (δ ^ (α : ℝ))⁻¹ := inv_nonneg.2 (Real.rpow_nonneg hδ.le _)
    positivity
  refine ⟨fun x ↦ σ x • g' x, (K + C * K + M).toNNReal, fun z hz ↦ ?_,
    hσ.continuous.continuousOn.smul hc, hσ.contDiffOn.smul hd, fun x hx ↦ ⟨?_, ?_⟩, ?_⟩
  · simp only [hEq hz]
  · rw [Real.coe_toNNReal _ (by positivity), norm_smul, Real.norm_eq_abs]
    nlinarith [hσ1 x, (hb x hx).1, abs_nonneg (σ x), norm_nonneg (g' x)]
  · rw [Real.coe_toNNReal _ (by positivity), hfd x hx]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_smulRight_apply]
    have h1 := mul_le_mul (hσ1 x) (hb x hx).2 (norm_nonneg _) zero_le_one
    have h2 := mul_le_mul (hDσ x) (hb x hx).1 (norm_nonneg _) hC
    linarith
  · refine fun x hx y hy ↦ ?_
    rw [hfd x hx, hfd y hy]
    exact (hHol.mono_const (Real.toNNReal_le_toNNReal (by nlinarith))) x hx y hy

/-- Real-valued version of `ReactionDiffusionLib.ObliqueProblem.exists_extension_smul_of_sign`,
with absolute values and products, in the form used for `γ` and `φ`. -/
theorem exists_extension_mul_of_sign {Ω : Set E} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {α : ℝ≥0} (hα1 : α ≤ 1) {σ : E → ℝ} {C : ℝ≥0}
    (hσ : ContDiff ℝ 1 σ) (hσ1 : ∀ x, |σ x| ≤ 1) (hσL : LipschitzWith C σ)
    (hDσL : LipschitzWith C (fderiv ℝ σ)) (hDσ : ∀ x, ‖fderiv ℝ σ x‖ ≤ C) {δ : ℝ} (hδ : 0 < δ)
    (hσδ : ∀ x ∈ Ω, fderiv ℝ σ x ≠ 0 → ball x δ ⊆ Ω) {g : E → ℝ}
    (hg : ∃ (g' : E → ℝ) (K : ℝ≥0), EqOn g' g (frontier Ω) ∧ ContinuousOn g' (closure Ω) ∧
      ContDiffOn ℝ 1 g' Ω ∧ (∀ x ∈ Ω, |g' x| ≤ K ∧ ‖fderiv ℝ g' x‖ ≤ K) ∧
        HolderOnWith K α (fderiv ℝ g') Ω) :
    ∃ (h' : E → ℝ) (K : ℝ≥0), EqOn h' (fun x ↦ σ x * g x) (frontier Ω) ∧
      ContinuousOn h' (closure Ω) ∧ ContDiffOn ℝ 1 h' Ω ∧
        (∀ x ∈ Ω, |h' x| ≤ K ∧ ‖fderiv ℝ h' x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ h') Ω := by
  simp only [← Real.norm_eq_abs] at hg ⊢
  simpa only [smul_eq_mul] using
    exists_extension_smul_of_sign hΩo hΩb hα1 hσ hσ1 hσL hDσL hDσ hδ hσδ hg

end General

/-- Multiplying the boundary condition `γ u + Du β = φ` at a point by a nonzero scalar `s`
gives an equivalent condition `(s γ) u + Du (s β) = s φ`. -/
theorem boundaryCondition_smul_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s γ u φ : ℝ} {β : E} (Du : E →L[ℝ] ℝ) (hs : s ≠ 0) :
    s * γ * u + Du (s • β) = s * φ ↔ γ * u + Du β = φ := by
  rw [map_smul, smul_eq_mul, mul_assoc, ← mul_add]
  exact mul_right_inj' hs

variable {n : ℕ}

/-- **Sign normalisation for the oblique derivative problem.** Let `Ω` be a `C^{2,α}` domain
(`α ≤ 1`), and let `β`, `γ`, `φ` be `C^{1,α}(∂Ω)` data encoded by extensions as in
Gilbarg–Trudinger Theorem 6.31, with `⟪β, -ν⟫ ≠ 0` on `∂Ω`. There is `σ : ℝⁿ → ℝ` with
`σ = ±1` and `⟪σ β, -ν⟫ > 0` on `∂Ω`, such that `σ β`, `σ γ`, `σ φ` are again encoded by
extensions of the same kind. -/
theorem exists_sign_normalization {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {α : ℝ≥0} (hΩ : IsC2AlphaDomain hn Ω α) (hα1 : α ≤ 1)
    {β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {γ φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hβ : ∃ (β' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (K : ℝ≥0),
      EqOn β' β (frontier Ω) ∧ ContinuousOn β' (closure Ω) ∧ ContDiffOn ℝ 1 β' Ω ∧
        (∀ x ∈ Ω, ‖β' x‖ ≤ K ∧ ‖fderiv ℝ β' x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ β') Ω)
    (hγ : ∃ (γ' : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ≥0),
      EqOn γ' γ (frontier Ω) ∧ ContinuousOn γ' (closure Ω) ∧ ContDiffOn ℝ 1 γ' Ω ∧
        (∀ x ∈ Ω, |γ' x| ≤ K ∧ ‖fderiv ℝ γ' x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ γ') Ω)
    (hφ : ∃ (φ' : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ≥0),
      EqOn φ' φ (frontier Ω) ∧ ContinuousOn φ' (closure Ω) ∧ ContDiffOn ℝ 1 φ' Ω ∧
        (∀ x ∈ Ω, |φ' x| ≤ K ∧ ‖fderiv ℝ φ' x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ φ') Ω)
    (hobl : ∀ z ∈ frontier Ω, ⟪β z, -inwardUnitNormal Ω z⟫_ℝ ≠ 0) :
    ∃ σ : EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ z ∈ frontier Ω, (σ z = 1 ∨ σ z = -1) ∧
        0 < ⟪σ z • β z, -inwardUnitNormal Ω z⟫_ℝ) ∧
      (∃ (β' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (K : ℝ≥0),
        EqOn β' (fun x ↦ σ x • β x) (frontier Ω) ∧ ContinuousOn β' (closure Ω) ∧
          ContDiffOn ℝ 1 β' Ω ∧ (∀ x ∈ Ω, ‖β' x‖ ≤ K ∧ ‖fderiv ℝ β' x‖ ≤ K) ∧
          HolderOnWith K α (fderiv ℝ β') Ω) ∧
      (∃ (γ' : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ≥0),
        EqOn γ' (fun x ↦ σ x * γ x) (frontier Ω) ∧ ContinuousOn γ' (closure Ω) ∧
          ContDiffOn ℝ 1 γ' Ω ∧ (∀ x ∈ Ω, |γ' x| ≤ K ∧ ‖fderiv ℝ γ' x‖ ≤ K) ∧
          HolderOnWith K α (fderiv ℝ γ') Ω) ∧
      (∃ (φ' : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ≥0),
        EqOn φ' (fun x ↦ σ x * φ x) (frontier Ω) ∧ ContinuousOn φ' (closure Ω) ∧
          ContDiffOn ℝ 1 φ' Ω ∧ (∀ x ∈ Ω, |φ' x| ≤ K ∧ ‖fderiv ℝ φ' x‖ ≤ K) ∧
          HolderOnWith K α (fderiv ℝ φ') Ω) := by
  have hβc : ContinuousOn β (frontier Ω) := by
    obtain ⟨β', K, hEq, hc, -⟩ := hβ
    exact continuousOn_frontier_of_extension hEq hc
  obtain ⟨σ, C, δ, hσ, hσ1, hσz, hL, hDL, hDb, hδ, hσδ⟩ :=
    exists_contDiff_sign_inner_inwardUnitNormal hΩ hβc hobl
  have hσ' : ContDiff ℝ 1 σ := hσ.of_le (by simp)
  have hσδ' : ∀ x ∈ Ω, fderiv ℝ σ x ≠ 0 → ball x δ ⊆ Ω := fun x hx ↦
    hσδ x (subset_closure hx)
  refine ⟨σ, fun z hz ↦ ⟨(hσz z hz).1, ?_⟩,
    exists_extension_smul_of_sign hΩ.isOpen hΩ.isBounded hα1 hσ' hσ1 hL hDL hDb hδ hσδ' hβ,
    exists_extension_mul_of_sign hΩ.isOpen hΩ.isBounded hα1 hσ' hσ1 hL hDL hDb hδ hσδ' hγ,
    exists_extension_mul_of_sign hΩ.isOpen hΩ.isBounded hα1 hσ' hσ1 hL hDL hDb hδ hσδ' hφ⟩
  rw [real_inner_smul_left]
  exact (hσz z hz).2

/-- Under `γ ⟪β, -ν⟫ > 0` on `∂Ω`, a sign `σ` with `σ ⟪β, -ν⟫ > 0` also has `σ γ > 0`. -/
theorem mul_pos_of_mul_inner_pos {s γ b : ℝ} (hsb : 0 < s * b) (hγb : 0 < γ * b) :
    0 < s * γ := by
  have h := mul_pos hsb hγb
  have hb : b ≠ 0 := by rintro rfl; simp at hsb
  have hb2 : 0 < b * b := mul_self_pos.2 hb
  by_contra hneg
  replace hneg := not_lt.1 hneg
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hneg hb2.le]

end ReactionDiffusionLib.ObliqueProblem
