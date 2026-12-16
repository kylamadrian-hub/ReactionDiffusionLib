/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma627.Geometry

/-!
# Hypotheses of Gilbarg–Trudinger Lemma 6.29 and the local estimate

The hypotheses of GT Lemma 6.29 (p. 126) are bundled in `Lemma629.Hyp`. The local estimate
`Lemma629.LocalEst` is the half-ball form of (6.73) obtained by freezing the coefficients:
for every `ε₀ > 0` there are `K` and `r₀` such that on `G_R = B_R(x₀) ∩ ℝⁿ₊`, `R ≤ r₀`, with
`G_{2R} ⊆ Ω` and flat part in `T`,
`R |Du| + R² |D²u| + R^{2+α} [D²u]_{α;G_R} ≤ K (M₀ + Mφ + Mf) + ε₀ R^{2+α} [D²u]_{α;G_{2R}}`.
The weighted assembly (`Lemma629.Assembly`) turns it into (6.73).

## Main definitions

* `ReactionDiffusionLib.ObliqueProblem.Lemma629.Hyp`: the hypotheses of `gt_lemma_6_29`.
* `ReactionDiffusionLib.ObliqueProblem.Lemma629.LocalEstAt`,
  `ReactionDiffusionLib.ObliqueProblem.Lemma629.LocalEst`: the local estimate.
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem.Lemma629

open Set Metric TauCeti.PDE
open scoped NNReal

/-- The open upper half-space `{xₙ > 0}`. -/
abbrev upper (m : ℕ) : Set (EuclideanSpace ℝ (Fin (m + 1))) := {x | 0 < x (Fin.last m)}

/-- The coordinate second derivative `D²u(x)(eᵢ, eⱼ)`. -/
noncomputable abbrev d2 {m : ℕ} (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) (i j : Fin (m + 1)) : ℝ :=
  iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]

/-- The hypotheses of GT Lemma 6.29 (those of `gt_lemma_6_29` after the choice of `C`,
except `diam Ω = d`). -/
structure Hyp {m : ℕ} (α : ℝ≥0) (lam Lam κ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin (m + 1))))
    (T : Set (EuclideanSpace ℝ (Fin m)))
    (a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (c u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (β : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1)))
    (γ φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (Du : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
    (M₀ Mφ Mf : ℝ) : Prop where
  isOpen : IsOpen Ω
  isBounded : Bornology.IsBounded Ω
  sub_upper : Ω ⊆ upper m
  isOpen_T : IsOpen T
  flat_sub : Lemma627.flatEmbed m '' T ⊆ frontier Ω
  ellip : ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin (m + 1)),
    lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j
  ha : ∀ i j, (∀ x ∈ Ω, |a x i j| ≤ Lam) ∧ HolderOnWith Lam.toNNReal α (fun x ↦ a x i j) Ω
  hb : ∀ i, (∀ x ∈ Ω, |b x i| ≤ Lam) ∧ HolderOnWith Lam.toNNReal α (fun x ↦ b x i) Ω
  hc : (∀ x ∈ Ω, |c x| ≤ Lam) ∧ HolderOnWith Lam.toNNReal α c Ω
  hβ1 : ContDiffOn ℝ 1 β T
  hβ : ∀ i, (∀ x' ∈ T, |β x' i| ≤ Lam) ∧
    ∀ j, (∀ x' ∈ T, |fderiv ℝ (fun y ↦ β y i) x' (EuclideanSpace.single j 1)| ≤ Lam) ∧
      HolderOnWith Lam.toNNReal α
        (fun x' ↦ fderiv ℝ (fun y ↦ β y i) x' (EuclideanSpace.single j 1)) T
  hγ1 : ContDiffOn ℝ 1 γ T
  hγ0 : ∀ x' ∈ T, |γ x'| ≤ Lam
  hγ : ∀ j, (∀ x' ∈ T, |fderiv ℝ γ x' (EuclideanSpace.single j 1)| ≤ Lam) ∧
    HolderOnWith Lam.toNNReal α (fun x' ↦ fderiv ℝ γ x' (EuclideanSpace.single j 1)) T
  hκ : ∀ x' ∈ T, κ ≤ |β x' (Fin.last m)|
  hM₀ : 0 ≤ M₀
  hMφ : 0 ≤ Mφ
  hMf : 0 ≤ Mf
  hcu : ContinuousOn u (Ω ∪ Lemma627.flatEmbed m '' T)
  hu : ContDiffOn ℝ 2 u Ω
  hD2 : ∀ K ⊆ Ω ∪ Lemma627.flatEmbed m '' T, IsCompact K →
    ∃ K_u : ℝ≥0, HolderOnWith K_u α (iteratedFDeriv ℝ 2 u) (K ∩ Ω)
  hcDu : ContinuousOn Du (Ω ∪ Lemma627.flatEmbed m '' T)
  hDu : EqOn Du (fderiv ℝ u) Ω
  hu0 : ∀ x ∈ Ω, |u x| ≤ M₀
  hφ1 : ContDiffOn ℝ 1 φ T
  hφ0 : ∀ x' ∈ T, |φ x'| ≤ Mφ
  hφ : ∀ j, (∀ x' ∈ T, |fderiv ℝ φ x' (EuclideanSpace.single j 1)| ≤ Mφ) ∧
    HolderOnWith Mφ.toNNReal α (fun x' ↦ fderiv ℝ φ x' (EuclideanSpace.single j 1)) T
  hbc : ∀ x' ∈ T, γ x' * u (Lemma627.flatEmbed m x') +
    Du (Lemma627.flatEmbed m x') (β x') = φ x'
  hf0 : ∀ x ∈ Ω, |nonDivergenceOp a b c u x| ≤ Mf
  hfH : HolderOnWith Mf.toNNReal α (nonDivergenceOp a b c u) Ω

/-- **Local estimate near a flat portion** at given `ε₀`, `K`, `r₀`: for `G_ρ = B_ρ(x₀) ∩ ℝⁿ₊`
with `x₀ₙ = 0` or `2R ≤ x₀ₙ`, `R ≤ r₀`, `G_{2R} ⊆ Ω`, `ι⁻¹ B_{2R}(x₀) ⊆ T`, and `H₂` a Hölder
constant of the second derivatives on `G_{2R}`, the scaled first and second derivatives and the
scaled Hölder quotient of the second derivatives on `G_R` are bounded by
`K (M₀ + Mφ + Mf) + ε₀ R^{2+α} H₂`. -/
@[expose] def LocalEstAt (m : ℕ) (α : ℝ≥0) (lam Lam κ ε₀ K r₀ : ℝ) : Prop :=
  ∀ {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {T : Set (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {c u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {β : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1))}
    {γ φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {Du : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
    {M₀ Mφ Mf : ℝ}, Hyp α lam Lam κ Ω T a b c u β γ φ Du M₀ Mφ Mf →
  ∀ (x₀ : EuclideanSpace ℝ (Fin (m + 1))) (R H₂ : ℝ), 0 < R → R ≤ r₀ →
    (x₀ (Fin.last m) = 0 ∨ 2 * R ≤ x₀ (Fin.last m)) →
    ball x₀ (2 * R) ∩ upper m ⊆ Ω → Lemma627.flatEmbed m ⁻¹' ball x₀ (2 * R) ⊆ T →
    0 ≤ H₂ →
    (∀ i j, ∀ y ∈ ball x₀ (2 * R) ∩ upper m, ∀ z ∈ ball x₀ (2 * R) ∩ upper m,
      |d2 u y i j - d2 u z i j| ≤ H₂ * dist y z ^ (α : ℝ)) →
    ∀ y ∈ ball x₀ R ∩ upper m, ∀ i j,
      R * |fderiv ℝ u y (EuclideanSpace.single i 1)| ≤
        K * (M₀ + Mφ + Mf) + ε₀ * (R ^ (2 + (α : ℝ)) * H₂) ∧
      R ^ 2 * |d2 u y i j| ≤ K * (M₀ + Mφ + Mf) + ε₀ * (R ^ (2 + (α : ℝ)) * H₂) ∧
      ∀ z ∈ ball x₀ R ∩ upper m, R ^ (2 + (α : ℝ)) * |d2 u y i j - d2 u z i j| ≤
        (K * (M₀ + Mφ + Mf) + ε₀ * (R ^ (2 + (α : ℝ)) * H₂)) * dist y z ^ (α : ℝ)

/-- **Local estimate near a flat portion** (frozen coefficients and absorption, GT p. 126):
`LocalEstAt` holds for every `ε₀ > 0` with suitable `K > 0` and `0 < r₀ ≤ 1`. -/
@[expose] def LocalEst (m : ℕ) (α : ℝ≥0) (lam Lam κ : ℝ) : Prop :=
  ∀ ε₀ : ℝ, 0 < ε₀ → ∃ K r₀ : ℝ, 0 < K ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧ LocalEstAt m α lam Lam κ ε₀ K r₀

end ReactionDiffusionLib.ObliqueProblem.Lemma629

end
