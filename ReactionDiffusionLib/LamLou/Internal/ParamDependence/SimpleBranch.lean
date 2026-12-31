/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# The bordered operator of a simple eigenvalue (towards Lam–Lou, Proposition 1.3.15)

Lam–Lou, proof of Proposition 1.3.15 (pp. 21–22): the smooth dependence of `(μ_1, φ_1)` on `d` is
obtained from the implicit function theorem, once the linearization
`(h̄, w) ↦ (dΔw + cw + μ_1 w + h̄ φ_1, ∫ φ_1 w)` is shown to be invertible, by the Fredholm
alternative and the simplicity of `μ_1`. This file proves the abstract form on a Banach space:
for a compact `K` such that `ker (I − K) = span φ₀` and `v ∉ range (I − K)`, and a functional `ℓ`
with `ℓ φ₀ ≠ 0`, the bordered map `(h, w) ↦ (w − K w − h v, ℓ w)` is bijective. Injectivity is
elementary; surjectivity comes from Mathlib's Fredholm alternative applied to the compact
operator `K − ℓ(·) v`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.ParamDependence.bijective_bordered`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.ParamDependence

open Module End

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **The bordered operator is bijective.** -/
theorem bijective_bordered {K : X →L[ℝ] X} (hK : IsCompactOperator K) {φ0 v : X}
    {ℓ : X →L[ℝ] ℝ} (hφ0 : φ0 - K φ0 = 0) (hker : ∀ w, w - K w = 0 → ∃ t : ℝ, w = t • φ0)
    (hv : ∀ w, w - K w ≠ v) (hℓ : ℓ φ0 ≠ 0) :
    Function.Bijective (fun p : ℝ × X => (p.2 - K p.2 - p.1 • v, ℓ p.2)) := by
  -- the key fact: `w − K w ∈ span v` forces the coefficient to vanish
  have hspan : ∀ (w : X) (a : ℝ), w - K w = a • v → a = 0 := by
    intro w a h
    by_contra ha
    apply hv (a⁻¹ • w)
    rw [map_smul, ← smul_sub, h, smul_smul, inv_mul_cancel₀ ha, one_smul]
  constructor
  · intro p q hpq
    simp only [Prod.mk.injEq] at hpq
    obtain ⟨h1, h2⟩ := hpq
    have e : (p.2 - q.2) - K (p.2 - q.2) = (p.1 - q.1) • v := by
      rw [map_sub, sub_smul]
      linear_combination (norm := module) h1
    have ha := hspan _ _ e
    rw [ha, zero_smul] at e
    obtain ⟨t, ht⟩ := hker _ e
    have hℓw : ℓ (p.2 - q.2) = 0 := by rw [map_sub, h2, sub_self]
    rw [ht, map_smul, smul_eq_mul] at hℓw
    have ht0 : t = 0 := by
      rcases mul_eq_zero.1 hℓw with h | h
      · exact h
      · exact absurd h hℓ
    rw [ht0, zero_smul, sub_eq_zero] at ht
    exact Prod.ext (sub_eq_zero.1 ha) ht
  · -- `K̃ = K − ℓ(·) v` is compact and `1` is not an eigenvalue of it
    set R : X →L[ℝ] X := ((ContinuousLinearMap.id ℝ ℝ).smulRight v).comp ℓ with hR
    have hRapp : ∀ w, R w = ℓ w • v := fun w => by simp [hR]
    have hRc : IsCompactOperator R :=
      (isCompactOperator_of_locallyCompactSpace_rng
        ((ContinuousLinearMap.id ℝ ℝ).smulRight v)).comp_clm ℓ
    set Kt : X →L[ℝ] X := K - R with hKt
    have hKtc : IsCompactOperator Kt := hK.sub hRc
    have hinj : ∀ w, w - Kt w = 0 → w = 0 := by
      intro w hw
      have e : w - K w = (-ℓ w) • v := by
        rw [hKt, sub_apply, hRapp] at hw
        rw [neg_smul]
        linear_combination (norm := module) hw
      have ha := hspan _ _ e
      rw [ha, zero_smul] at e
      obtain ⟨t, ht⟩ := hker _ e
      have hℓw : ℓ w = 0 := neg_eq_zero.1 ha
      rw [ht, map_smul, smul_eq_mul] at hℓw
      have ht0 : t = 0 := by
        rcases mul_eq_zero.1 hℓw with h | h
        · exact h
        · exact absurd h hℓ
      rw [ht, ht0, zero_smul]
    have hres : (1 : ℝ) ∈ resolventSet ℝ Kt := by
      rcases hKtc.hasEigenvalue_or_mem_resolventSet one_ne_zero with h | h
      · exfalso
        obtain ⟨w, hw⟩ := h.exists_hasEigenvector
        have h1 : w - Kt w = 0 := by
          have := hw.apply_eq_smul
          simp only [one_smul] at this
          rw [show (Kt : End ℝ X) w = Kt w from rfl] at this
          rw [this, sub_self]
        exact hw.2 (hinj w h1)
      · exact h
    have hbij : Function.Bijective (fun w => w - Kt w) := by
      have hu := spectrum.mem_resolventSet_iff.1 hres
      rw [ContinuousLinearMap.isUnit_iff_bijective] at hu
      convert hu using 1
      ext w
      simp
    intro fg
    obtain ⟨f, g⟩ := fg
    obtain ⟨w1, hw1⟩ := hbij.2 f
    simp only at hw1
    set t := (g - ℓ w1) / ℓ φ0
    refine ⟨(-ℓ w1, w1 + t • φ0), ?_⟩
    have hK0 : K φ0 = φ0 := (sub_eq_zero.1 hφ0).symm
    simp only [Prod.mk.injEq]
    constructor
    · rw [← hw1, hKt, sub_apply, hRapp, map_add, map_smul, hK0]
      module
    · rw [map_add, map_smul, smul_eq_mul]
      simp only [t]
      field_simp
      ring

open scoped ContDiff Topology

/-- The eigen-equation map `F(s, (λ, φ)) = (φ − T((λ + k)φ + s Mφ), ℓ φ − 1)`. -/
noncomputable def branchMap (T M : X →L[ℝ] X) (ℓ : X →L[ℝ] ℝ) (k : ℝ) :
    ℝ × (ℝ × X) → X × ℝ :=
  fun p => (p.2.2 - T ((p.2.1 + k) • p.2.2 + p.1 • M p.2.2), ℓ p.2.2 - 1)

omit [CompleteSpace X] in
theorem contDiff_branchMap (T M : X →L[ℝ] X) (ℓ : X →L[ℝ] ℝ) (k : ℝ) :
    ContDiff ℝ ∞ (branchMap T M ℓ k) := by
  unfold branchMap
  fun_prop

omit [CompleteSpace X] in
/-- The derivative of `branchMap` at `(s₀, (λ₀, φ₀))`. -/
theorem hasFDerivAt_branchMap (T M : X →L[ℝ] X) (ℓ : X →L[ℝ] ℝ) (k s0 lam0 : ℝ) (φ0 : X) :
    HasFDerivAt (branchMap T M ℓ k)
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
theorem exists_smooth_branch {T M : X →L[ℝ] X} (hT : IsCompactOperator T) {ℓ : X →L[ℝ] ℝ}
    {k s0 lam0 : ℝ} {φ0 : X} (heq : φ0 - T ((lam0 + k) • φ0 + s0 • M φ0) = 0)
    (hnorm : ℓ φ0 = 1)
    (hker : ∀ w, w - T ((lam0 + k) • w + s0 • M w) = 0 → ∃ t : ℝ, w = t • φ0)
    (hv : ∀ w, w - T ((lam0 + k) • w + s0 • M w) ≠ T φ0) :
    ∃ Ψ : ℝ → ℝ × X, ContDiffAt ℝ ∞ Ψ s0 ∧ Ψ s0 = (lam0, φ0) ∧
      ∀ᶠ s in 𝓝 s0, branchMap T M ℓ k (s, Ψ s) = 0 := by
  set u : ℝ × (ℝ × X) := (s0, (lam0, φ0))
  have cdf : ContDiffAt ℝ ∞ (branchMap T M ℓ k) u := (contDiff_branchMap T M ℓ k).contDiffAt
  have hfu : branchMap T M ℓ k u = 0 := by
    simp only [branchMap, u, hnorm, sub_self, heq]
    rfl
  set B : X →L[ℝ] X := (lam0 + k) • ContinuousLinearMap.id ℝ X + s0 • M with hB
  set K : X →L[ℝ] X := T.comp B with hK
  have hKc : IsCompactOperator K := hT.comp_clm B
  have hKapp : ∀ w, K w = T ((lam0 + k) • w + s0 • M w) := fun w => by
    simp [hK, hB]
  have hbij := bijective_bordered hKc (φ0 := φ0) (v := T φ0) (ℓ := ℓ)
    (by rw [hKapp]; exact heq) (fun w hw => hker w (by rw [← hKapp]; exact hw))
    (fun w => by rw [hKapp]; exact hv w) (by rw [hnorm]; exact one_ne_zero)
  set D := fderiv ℝ (branchMap T M ℓ k) u ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × X)
  have hD : ∀ p : ℝ × X, D p = (p.2 - K p.2 - p.1 • T φ0, ℓ p.2) := by
    intro p
    simp only [D, u, (hasFDerivAt_branchMap T M ℓ k s0 lam0 φ0).fderiv]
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

end ReactionDiffusionLib.LamLou.Internal.ParamDependence

end
