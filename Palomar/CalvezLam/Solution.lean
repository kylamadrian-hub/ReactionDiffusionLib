/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.Thm1
public import ReactionDiffusionLib.Papers.CalvezLam.Thm2_v2
public import ReactionDiffusionLib.Papers.CalvezLam.Thm5

/-!
# Calvez–Lam: uniqueness for a constrained Hamilton–Jacobi equation (Solution)

Each theorem of `Palomar.CalvezLam.Challenge` is the library theorem `CalvezLam.thm1`,
`CalvezLam.thm2_v2` or `CalvezLam.thm5` (arXiv:1809.05317v1, Theorems 1, 2 and 9), applied to its
binders. The definitions of the namespaces `ReactionDiffusionLib.Viscosity` and `CalvezLam` are
imported from the library unchanged; Comparator checks that they are identical to the Challenge's.
The definitions of the namespace `CalvezLam2018` below are the Challenge's, in the same order; they
have the bodies of the library definitions `CalvezLam.SatisfiesH1`, `CalvezLam.SatisfiesL1` and
`CalvezLam.IsSolutionPair`, and the library theorems apply to them by unfolding.
-/

@[expose] public section

namespace CalvezLam2018

open ReactionDiffusionLib.Viscosity Filter MeasureTheory

/-- Assumption (H1) of Calvez–Lam (p. 3): `d²_{p,p} H(I, x, p)` is positive definite for all
`(I, x, p)`, and `H(I, x, p) / |p| → +∞` as `|p| → ∞`, for all `(I, x)`. -/
def SatisfiesH1 {d : ℕ} (H : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ (I : ℝ) (x p w : EuclideanSpace ℝ (Fin d)), w ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (H I x)) p w w) ∧
    ∀ (I : ℝ) (x : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun p => H I x p / ‖p‖) (cocompact (EuclideanSpace ℝ (Fin d))) atTop

/-- Assumption (L1) of Calvez–Lam (p. 4): `d²_{v,v} L(I, x, v)` is positive definite for all
`(I, x, v)`. -/
def SatisfiesL1 {d : ℕ} (L : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (I : ℝ) (x v w : EuclideanSpace ℝ (Fin d)), w ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (L I x)) v w w

/-- `(u, I)` is a solution pair of the constrained problem (1.1) of Calvez–Lam on `[0, T)`: `u` is
a locally Lipschitz viscosity solution of `∂ₜu + H(I(t), x, dₓu) = 0` with `u(0, ·) = g` and
`min_x u(t, x) = 0` for `t ∈ (0, T)`, and `I` has bounded variation on `(0, T)`. -/
def IsSolutionPair {d : ℕ} (H : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (I : ℝ → ℝ) : Prop :=
  LocallyLipschitzOn (Set.Ico 0 T ×ˢ Set.univ) (fun z : ℝ × EuclideanSpace ℝ (Fin d) => u z.1 z.2) ∧
    IsTimeMeasurableHJSubsolution (fun t x p => H (I t) x p) T u ∧
    IsTimeMeasurableHJSupersolution (fun t x p => H (I t) x p) T u ∧
    (∀ x, u 0 x = g x) ∧
    (∀ t ∈ Set.Ioo 0 T, (∀ x, 0 ≤ u t x) ∧ ∃ x, u t x = 0) ∧
    BoundedVariationOn I (Set.Ioo 0 T)

end CalvezLam2018

namespace CalvezLamHJ

open CalvezLam2018 ReactionDiffusionLib.Viscosity MeasureTheory
open CalvezLam (lagrangian SatisfiesL2 SatisfiesL3 SatisfiesL4 SatisfiesL5 SatisfiesG
  variationalSolution)

/-- **Calvez–Lam, Theorem 1.** Under (H1), (L1)–(L4) and (G), if `I₁, I₂` have bounded variation
on `(0, T)` and their variational solutions satisfy the constraint
`min_x Vⱼ(t, x) = 0` for `t ∈ (0, T)`, then `I₁ = I₂` a.e. on `(0, T)` and `V₁ = V₂` on
`(0, T) × ℝᵈ`. -/
theorem thm1 {d : ℕ} (H : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ) (I₁ I₂ : ℝ → ℝ)
    (hH : ContDiff ℝ 2
      (fun z : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => H z.1 z.2.1 z.2.2))
    (hH1 : SatisfiesH1 H)
    (hL1 : SatisfiesL1 (lagrangian H)) (hL2 : SatisfiesL2 (lagrangian H))
    (hL3 : SatisfiesL3 (lagrangian H)) (hL4 : SatisfiesL4 (lagrangian H))
    (hg : SatisfiesG g)
    (hI₁ : BoundedVariationOn I₁ (Set.Ioo 0 T)) (hI₂ : BoundedVariationOn I₂ (Set.Ioo 0 T))
    (hV₁ : ∀ t ∈ Set.Ioo 0 T, (∀ x, 0 ≤ variationalSolution (lagrangian H) I₁ g t x) ∧
      ∃ x, variationalSolution (lagrangian H) I₁ g t x = 0)
    (hV₂ : ∀ t ∈ Set.Ioo 0 T, (∀ x, 0 ≤ variationalSolution (lagrangian H) I₂ g t x) ∧
      ∃ x, variationalSolution (lagrangian H) I₂ g t x = 0) :
    I₁ =ᵐ[volume.restrict (Set.Ioo 0 T)] I₂ ∧
      ∀ t ∈ Set.Ioo 0 T, ∀ x,
        variationalSolution (lagrangian H) I₁ g t x =
          variationalSolution (lagrangian H) I₂ g t x :=
  CalvezLam.thm1 H g T I₁ I₂ hH hH1 hL1 hL2 hL3 hL4 hg hI₁ hI₂ hV₁ hV₂

/-- **Calvez–Lam, Theorem 2.** Under (H1), (L1)–(L4), for `g` satisfying (G) and `I` of bounded
variation on `(0, T)`, the variational solution `V` is a locally Lipschitz viscosity solution of
`∂ₜu + H(I(t), x, dₓu) = 0`, `u(0, ·) = g` on `[0, T) × ℝᵈ`, and every non-negative locally
Lipschitz viscosity solution of this problem equals `V` there (non-negativity as in (1.1): "the
solution is nonnegative by definition", p. 5). -/
theorem thm2_v2 {d : ℕ} (H : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ) (I : ℝ → ℝ)
    (hH : ContDiff ℝ 2
      (fun z : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => H z.1 z.2.1 z.2.2))
    (hH1 : SatisfiesH1 H)
    (hL1 : SatisfiesL1 (lagrangian H)) (hL2 : SatisfiesL2 (lagrangian H))
    (hL3 : SatisfiesL3 (lagrangian H)) (hL4 : SatisfiesL4 (lagrangian H))
    (hg : SatisfiesG g)
    (hI : BoundedVariationOn I (Set.Ioo 0 T)) :
    (∃ v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ t ∈ Set.Ico 0 T, ∀ x, variationalSolution (lagrangian H) I g t x = v t x) ∧
      LocallyLipschitzOn (Set.Ico 0 T ×ˢ Set.univ)
        (fun z : ℝ × EuclideanSpace ℝ (Fin d) => v z.1 z.2) ∧
      IsTimeMeasurableHJSubsolution (fun t x p => H (I t) x p) T v ∧
      IsTimeMeasurableHJSupersolution (fun t x p => H (I t) x p) T v ∧
      ∀ x, v 0 x = g x) ∧
    ∀ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ t ∈ Set.Ico 0 T, ∀ x, 0 ≤ u t x) →
      LocallyLipschitzOn (Set.Ico 0 T ×ˢ Set.univ)
        (fun z : ℝ × EuclideanSpace ℝ (Fin d) => u z.1 z.2) →
      IsTimeMeasurableHJSubsolution (fun t x p => H (I t) x p) T u →
      IsTimeMeasurableHJSupersolution (fun t x p => H (I t) x p) T u →
      (∀ x, u 0 x = g x) →
      ∀ t ∈ Set.Ico 0 T, ∀ x, variationalSolution (lagrangian H) I g t x = u t x :=
  CalvezLam.thm2_v2 H g T I hH hH1 hL1 hL2 hL3 hL4 hg hI

/-- **Calvez–Lam, Theorem 9 (pessimization principle).** Under (H1), (L1)–(L5) and (G), for every
solution pair `(u, I)` of (1.1), `I` coincides a.e. on `(0, T)` with a non-decreasing function. -/
theorem thm5 {d : ℕ} (H : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (I : ℝ → ℝ)
    (hH : ContDiff ℝ 2
      (fun z : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => H z.1 z.2.1 z.2.2))
    (hH1 : SatisfiesH1 H)
    (hL1 : SatisfiesL1 (lagrangian H)) (hL2 : SatisfiesL2 (lagrangian H))
    (hL3 : SatisfiesL3 (lagrangian H)) (hL4 : SatisfiesL4 (lagrangian H))
    (hL5 : SatisfiesL5 (lagrangian H))
    (hg : SatisfiesG g)
    (h : IsSolutionPair H g T u I) :
    ∃ J : ℝ → ℝ, MonotoneOn J (Set.Ioo 0 T) ∧ I =ᵐ[volume.restrict (Set.Ioo 0 T)] J :=
  CalvezLam.thm5 H g T u I hH hH1 hL1 hL2 hL3 hL4 hL5 hg h

end CalvezLamHJ

end
