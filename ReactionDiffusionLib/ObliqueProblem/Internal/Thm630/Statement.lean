/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary

/-!
# The statement of Gilbarg–Trudinger Lemma 6.29 as a proposition

`Lemma629` is the type of the statement `gt_lemma_6_29` (Gilbarg–Trudinger, §6.7,
Lemma 6.29, p. 126), with its leading binders written as `∀`. It is the hypothesis of the
conditional proof of Theorem 6.30 in this folder. `Hyps630` bundles the hypotheses of the
statement `gt_thm_6_30` on the data `a, b, β, c, γ, u, φ, Du, M₀, Mφ, Mf` (GT §6.7, Theorem 6.30,
p. 127), in the order and form of the statement.
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem.Thm630

open Set TauCeti.PDE
open scoped NNReal InnerProductSpace

/-- The statement of Gilbarg–Trudinger Lemma 6.29 (the type of `gt_lemma_6_29`). -/
@[expose] def Lemma629 : Prop :=
  ∀ {m : ℕ} {α : ℝ≥0}, 0 < α → α < 1 → ∀ {lam Lam κ d : ℝ}, 0 < lam → 0 ≤ Lam → 0 < κ →
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {T : Set (EuclideanSpace ℝ (Fin m))}
        {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
        {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
        {c u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
        {β : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1))}
        {γ φ : EuclideanSpace ℝ (Fin m) → ℝ}
        {Du : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
        {M₀ Mφ Mf : ℝ},
        let ι : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1)) :=
          fun x' ↦ WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x'.ofLp 0)
        let δ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
          fun x ↦ Metric.infDist x (frontier Ω \ ι '' T)
        IsOpen Ω → Bornology.IsBounded Ω → Metric.diam Ω = d →
        Ω ⊆ {x | 0 < x (Fin.last m)} →
        IsOpen T → ι '' T ⊆ frontier Ω →
        (∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin (m + 1)),
          lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) →
        (∀ i j, (∀ x ∈ Ω, |a x i j| ≤ Lam) ∧ HolderOnWith Lam.toNNReal α (fun x ↦ a x i j) Ω) →
        (∀ i, (∀ x ∈ Ω, |b x i| ≤ Lam) ∧ HolderOnWith Lam.toNNReal α (fun x ↦ b x i) Ω) →
        ((∀ x ∈ Ω, |c x| ≤ Lam) ∧ HolderOnWith Lam.toNNReal α c Ω) →
        ContDiffOn ℝ 1 β T →
        (∀ i, (∀ x' ∈ T, |β x' i| ≤ Lam) ∧
          ∀ j, (∀ x' ∈ T, |fderiv ℝ (fun y ↦ β y i) x' (EuclideanSpace.single j 1)| ≤ Lam) ∧
            HolderOnWith Lam.toNNReal α
              (fun x' ↦ fderiv ℝ (fun y ↦ β y i) x' (EuclideanSpace.single j 1)) T) →
        ContDiffOn ℝ 1 γ T → (∀ x' ∈ T, |γ x'| ≤ Lam) →
        (∀ j, (∀ x' ∈ T, |fderiv ℝ γ x' (EuclideanSpace.single j 1)| ≤ Lam) ∧
          HolderOnWith Lam.toNNReal α (fun x' ↦ fderiv ℝ γ x' (EuclideanSpace.single j 1)) T) →
        (∀ x' ∈ T, κ ≤ |β x' (Fin.last m)|) →
        0 ≤ M₀ → 0 ≤ Mφ → 0 ≤ Mf →
        ContinuousOn u (Ω ∪ ι '' T) → ContDiffOn ℝ 2 u Ω →
        (∀ K ⊆ Ω ∪ ι '' T, IsCompact K →
          ∃ K_u : ℝ≥0, HolderOnWith K_u α (iteratedFDeriv ℝ 2 u) (K ∩ Ω)) →
        ContinuousOn Du (Ω ∪ ι '' T) → EqOn Du (fderiv ℝ u) Ω →
        (∀ x ∈ Ω, |u x| ≤ M₀) →
        ContDiffOn ℝ 1 φ T → (∀ x' ∈ T, |φ x'| ≤ Mφ) →
        (∀ j, (∀ x' ∈ T, |fderiv ℝ φ x' (EuclideanSpace.single j 1)| ≤ Mφ) ∧
          HolderOnWith Mφ.toNNReal α (fun x' ↦ fderiv ℝ φ x' (EuclideanSpace.single j 1)) T) →
        (∀ x' ∈ T, γ x' * u (ι x') + Du (ι x') (β x') = φ x') →
        (∀ x ∈ Ω, |nonDivergenceOp a b c u x| ≤ Mf) →
        HolderOnWith Mf.toNNReal α (nonDivergenceOp a b c u) Ω →
        (∀ i, ∀ x ∈ Ω,
          δ x * |fderiv ℝ u x (EuclideanSpace.single i 1)| ≤ C * (M₀ + Mφ + Mf)) ∧
          ∀ i j,
            (∀ x ∈ Ω, δ x ^ 2 * |iteratedFDeriv ℝ 2 u x
                ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤ C * (M₀ + Mφ + Mf)) ∧
              ∀ x ∈ Ω, ∀ y ∈ Ω,
                min (δ x) (δ y) ^ (2 + (α : ℝ)) *
                    |iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
                      - iteratedFDeriv ℝ 2 u y
                        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤
                  C * (M₀ + Mφ + Mf) * dist x y ^ (α : ℝ)

/-- The hypotheses of Gilbarg–Trudinger Theorem 6.30 on the data, as in `gt_thm_6_30`. -/
structure Hyps630 {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ≥0) (lam Lam κ : ℝ)
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c γ u φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (M₀ Mφ Mf : ℝ) :
    Prop where
  hell : ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j
  ha : ∀ i j, (∀ x ∈ Ω, |a x i j| ≤ Lam) ∧ HolderOnWith Lam.toNNReal α (fun x ↦ a x i j) Ω
  hb : ∀ i, (∀ x ∈ Ω, |b x i| ≤ Lam) ∧ HolderOnWith Lam.toNNReal α (fun x ↦ b x i) Ω
  hc : (∀ x ∈ Ω, |c x| ≤ Lam) ∧ HolderOnWith Lam.toNNReal α c Ω
  hβc : ContinuousOn β (closure Ω)
  hβ1 : ContDiffOn ℝ 1 β Ω
  hβ : ∀ i, (∀ x ∈ Ω, |β x i| ≤ Lam) ∧
    ∀ j, (∀ x ∈ Ω, |fderiv ℝ (fun y ↦ β y i) x (EuclideanSpace.single j 1)| ≤ Lam) ∧
      HolderOnWith Lam.toNNReal α
        (fun x ↦ fderiv ℝ (fun y ↦ β y i) x (EuclideanSpace.single j 1)) Ω
  hγc : ContinuousOn γ (closure Ω)
  hγ1 : ContDiffOn ℝ 1 γ Ω
  hγ0 : ∀ x ∈ Ω, |γ x| ≤ Lam
  hγd : ∀ j, (∀ x ∈ Ω, |fderiv ℝ γ x (EuclideanSpace.single j 1)| ≤ Lam) ∧
    HolderOnWith Lam.toNNReal α (fun x ↦ fderiv ℝ γ x (EuclideanSpace.single j 1)) Ω
  hobl : ∀ z ∈ frontier Ω, κ ≤ |⟪β z, -inwardUnitNormal Ω z⟫_ℝ|
  hM₀ : 0 ≤ M₀
  hMφ : 0 ≤ Mφ
  hMf : 0 ≤ Mf
  huc : ContinuousOn u (closure Ω)
  hu2 : ContDiffOn ℝ 2 u Ω
  huh : ∃ K_u : ℝ≥0, HolderOnWith K_u α (iteratedFDeriv ℝ 2 u) Ω
  hDuc : ContinuousOn Du (closure Ω)
  hDu : EqOn Du (fderiv ℝ u) Ω
  hu0 : ∀ x ∈ Ω, |u x| ≤ M₀
  hφc : ContinuousOn φ (closure Ω)
  hφ1 : ContDiffOn ℝ 1 φ Ω
  hφ0 : ∀ x ∈ Ω, |φ x| ≤ Mφ
  hφd : ∀ j, (∀ x ∈ Ω, |fderiv ℝ φ x (EuclideanSpace.single j 1)| ≤ Mφ) ∧
    HolderOnWith Mφ.toNNReal α (fun x ↦ fderiv ℝ φ x (EuclideanSpace.single j 1)) Ω
  hbc : ∀ z ∈ frontier Ω, γ z * u z + Du z (β z) = φ z
  hf0 : ∀ x ∈ Ω, |nonDivergenceOp a b c u x| ≤ Mf
  hfh : HolderOnWith Mf.toNNReal α (nonDivergenceOp a b c u) Ω

end ReactionDiffusionLib.ObliqueProblem.Thm630
