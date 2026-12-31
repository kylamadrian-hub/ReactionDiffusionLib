/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import ReactionDiffusionLib.LamLou.Internal.ParamDependence.SimpleBranch
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# The implicit function step with an explicit eigen-equation map

Lam–Lou, proof of Proposition 1.3.15 (pp. 21–22): the smooth dependence of `(μ_1, φ_1)` on the
parameter comes from the implicit function theorem applied to the eigen-equation map
`F(s, (λ, φ)) = (φ − T((λ + k)φ + s Mφ), ℓ φ − 1)`, whose partial derivative in `(λ, φ)` is the
bordered operator of `ParamDependence.bijective_bordered`. This file restates
`ParamDependence.exists_smooth_branch` with the map exposed (`eigenMap`), so that the branch
equations can be read off in other modules.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.DiffusionDependence.exists_smooth_branch'`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.DiffusionDependence

open Module End ParamDependence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

open scoped ContDiff Topology

/-- The eigen-equation map `F(s, (λ, φ)) = (φ − T((λ + k)φ + s Mφ), ℓ φ − 1)` (an exposed copy
of `ParamDependence.branchMap`). -/
@[expose] noncomputable def eigenMap (T M : X →L[ℝ] X) (ℓ : X →L[ℝ] ℝ) (k : ℝ) :
    ℝ × (ℝ × X) → X × ℝ :=
  fun p => (p.2.2 - T ((p.2.1 + k) • p.2.2 + p.1 • M p.2.2), ℓ p.2.2 - 1)

omit [CompleteSpace X] in
theorem contDiff_eigenMap (T M : X →L[ℝ] X) (ℓ : X →L[ℝ] ℝ) (k : ℝ) :
    ContDiff ℝ ∞ (eigenMap T M ℓ k) := by
  unfold eigenMap
  fun_prop

omit [CompleteSpace X] in
/-- The derivative of `eigenMap` at `(s₀, (λ₀, φ₀))`. -/
theorem hasFDerivAt_eigenMap (T M : X →L[ℝ] X) (ℓ : X →L[ℝ] ℝ) (k s0 lam0 : ℝ) (φ0 : X) :
    HasFDerivAt (eigenMap T M ℓ k)
      ((((ContinuousLinearMap.snd ℝ ℝ X).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × X))) -
        T.comp (((lam0 + k) • ((ContinuousLinearMap.snd ℝ ℝ X).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × X))) +
          (((ContinuousLinearMap.fst ℝ ℝ X).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × X))).smulRight φ0)) +
          (s0 • M.comp ((ContinuousLinearMap.snd ℝ ℝ X).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × X))) +
          (ContinuousLinearMap.fst ℝ ℝ (ℝ × X)).smulRight (M φ0)))).prod
        (ℓ.comp ((ContinuousLinearMap.snd ℝ ℝ X).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × X)))))
      (s0, (lam0, φ0)) := by
  set P2 : ℝ × (ℝ × X) →L[ℝ] X :=
    (ContinuousLinearMap.snd ℝ ℝ X).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × X))
  set P1 : ℝ × (ℝ × X) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ X).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × X))
  set P0 : ℝ × (ℝ × X) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × X)
  have h2 : HasFDerivAt (fun p : ℝ × (ℝ × X) => p.2.2) P2 (s0, (lam0, φ0)) := P2.hasFDerivAt
  have h1 : HasFDerivAt (fun p : ℝ × (ℝ × X) => p.2.1 + k) P1 (s0, (lam0, φ0)) :=
    P1.hasFDerivAt.add_const k
  have h0 : HasFDerivAt (fun p : ℝ × (ℝ × X) => p.1) P0 (s0, (lam0, φ0)) := P0.hasFDerivAt
  have hM : HasFDerivAt (fun p : ℝ × (ℝ × X) => M p.2.2) (M.comp P2) (s0, (lam0, φ0)) :=
    (M.comp P2).hasFDerivAt
  have ha := h1.smul h2
  have hb := h0.smul hM
  have hc := (T.hasFDerivAt.comp (s0, (lam0, φ0)) (ha.add hb))
  have hd := h2.sub hc
  have he : HasFDerivAt (fun p : ℝ × (ℝ × X) => ℓ p.2.2 - 1) (ℓ.comp P2) (s0, (lam0, φ0)) :=
    (ℓ.comp P2).hasFDerivAt.sub_const 1
  have := hd.prodMk he
  convert this using 1
  funext p
  rfl

/-- **Smooth branch of a simple eigenvalue** (the implicit function theorem step of the proof of
Lam–Lou, Proposition 1.3.15). Let `T` be compact. If `φ₀ = T((λ₀ + k)φ₀ + s₀ Mφ₀)`,
`ℓ φ₀ = 1`, the kernel of `w ↦ w − T((λ₀ + k)w + s₀ Mw)` is spanned by `φ₀` and `Tφ₀` is not in
its range, then there is a `C^∞` curve `s ↦ (λ(s), φ(s))` through `(λ₀, φ₀)` at `s₀` with
`φ(s) = T((λ(s) + k)φ(s) + s Mφ(s))` and `ℓ φ(s) = 1` for `s` near `s₀`. -/
theorem exists_smooth_branch' {T M : X →L[ℝ] X} (hT : IsCompactOperator T) {ℓ : X →L[ℝ] ℝ}
    {k s0 lam0 : ℝ} {φ0 : X} (heq : φ0 - T ((lam0 + k) • φ0 + s0 • M φ0) = 0)
    (hnorm : ℓ φ0 = 1)
    (hker : ∀ w, w - T ((lam0 + k) • w + s0 • M w) = 0 → ∃ t : ℝ, w = t • φ0)
    (hv : ∀ w, w - T ((lam0 + k) • w + s0 • M w) ≠ T φ0) :
    ∃ Ψ : ℝ → ℝ × X, ContDiffAt ℝ ∞ Ψ s0 ∧ Ψ s0 = (lam0, φ0) ∧
      ∀ᶠ s in 𝓝 s0, eigenMap T M ℓ k (s, Ψ s) = 0 := by
  set u : ℝ × (ℝ × X) := (s0, (lam0, φ0))
  have cdf : ContDiffAt ℝ ∞ (eigenMap T M ℓ k) u := (contDiff_eigenMap T M ℓ k).contDiffAt
  have hfu : eigenMap T M ℓ k u = 0 := by
    simp only [eigenMap, u, hnorm, sub_self, heq]
    rfl
  set B : X →L[ℝ] X := (lam0 + k) • ContinuousLinearMap.id ℝ X + s0 • M with hB
  set K : X →L[ℝ] X := T.comp B with hK
  have hKc : IsCompactOperator K := hT.comp_clm B
  have hKapp : ∀ w, K w = T ((lam0 + k) • w + s0 • M w) := fun w => by
    simp [hK, hB]
  have hbij := bijective_bordered hKc (φ0 := φ0) (v := T φ0) (ℓ := ℓ)
    (by rw [hKapp]; exact heq) (fun w hw => hker w (by rw [← hKapp]; exact hw))
    (fun w => by rw [hKapp]; exact hv w) (by rw [hnorm]; exact one_ne_zero)
  set D := fderiv ℝ (eigenMap T M ℓ k) u ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × X)
  have hD : ∀ p : ℝ × X, D p = (p.2 - K p.2 - p.1 • T φ0, ℓ p.2) := by
    intro p
    simp only [D, u, (hasFDerivAt_eigenMap T M ℓ k s0 lam0 φ0).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.prod_apply, hKapp]
    simp [map_add, map_smul]
    module
  have hDb : Function.Bijective D := by
    convert hbij using 1
    funext p
    exact hD p
  have if₂ : D.IsInvertible :=
    ⟨ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.2 hDb.1)
      (LinearMap.range_eq_top.2 hDb.2), ContinuousLinearMap.ext fun p => rfl⟩
  have pn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨cdf.implicitFunction pn if₂, cdf.contDiffAt_implicitFunction pn if₂,
    cdf.implicitFunction_apply_self pn if₂, ?_⟩
  filter_upwards [cdf.eventually_apply_implicitFunction pn if₂] with s hs
  rw [hs, hfu]

end ReactionDiffusionLib.LamLou.Internal.DiffusionDependence

end
