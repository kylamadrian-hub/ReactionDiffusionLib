/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import ReactionDiffusionLib.LamLou.Internal.ParamDependence.SimpleBranch

/-!
# Branch of a simple eigenvalue for a parameter-dependent resolvent (internal)

Abstract step of the parameter dependence of the periodic principal eigenvalue (Lam–Lou,
Corollary 2.2.11, Remark 2.2.12, Theorem 2.2.13). For the periodic problem
`φ_t − dΔφ − cφ = λφ` the parameter `d` multiplies an unbounded operator, so the resolvent
`R(d) = (∂_t − dΔ + k)⁻¹` itself depends on the parameter. Here the eigen-equation is written as
`φ = R(s)((λ + k)φ + A(s)φ)` with `s ↦ R(s)`, `s ↦ A(s)` of class `C^n` in operator norm
(`s` in a Banach space `S`), and the implicit function theorem gives a `C^n` branch
`s ↦ (λ(s), φ(s))` (`exists_branch`), as `ParamDependence.exists_smooth_branch` does for a fixed
resolvent. The derivative of the eigenvalue along the branch is computed with a functional `ψ`
annihilating the range of `I − K`, `K = R(s₀)((λ₀ + k) + A(s₀))` (`branch_deriv_eq`):
`λ'(s₀) h · ψ(R(s₀)φ₀) = −ψ(R'(s₀) h ((λ₀ + k)φ₀ + A(s₀)φ₀) + R(s₀)(A'(s₀) h φ₀))`.
For `R(d) = (∂_t − dΔ + k)⁻¹`, `R' = R Δ R`, and `ψ = ∫∫ v (∂_t − d₀Δ + k)(·)` with the adjoint
eigenfunction `v`, this is the formula `∂_d λ = ∫∫ ∇φ·∇v / ∫∫ φ v`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.famMap`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.exists_branch`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.branch_deriv_eq`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Param

open ParamDependence
open scoped ContDiff Topology

variable {S X : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The eigen-equation map `F(s, (λ, φ)) = (φ − R(s)((λ + k)φ + A(s)φ), ℓ φ − 1)`. -/
@[expose] def famMap (R A : S → X →L[ℝ] X) (ℓ : X →L[ℝ] ℝ) (k : ℝ) : S × (ℝ × X) → X × ℝ :=
  fun p => (p.2.2 - R p.1 ((p.2.1 + k) • p.2.2 + A p.1 p.2.2), ℓ p.2.2 - 1)

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem famMap_apply (R A : S → X →L[ℝ] X) (ℓ : X →L[ℝ] ℝ) (k : ℝ) (s : S) (lam : ℝ)
    (φ : X) : famMap R A ℓ k (s, (lam, φ)) =
      (φ - R s ((lam + k) • φ + A s φ), ℓ φ - 1) := rfl

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- `famMap R A ℓ k (s, (λ, φ)) = 0` is the eigen-equation with the normalisation `ℓ φ = 1`. -/
theorem famMap_eq_zero_iff {R A : S → X →L[ℝ] X} {ℓ : X →L[ℝ] ℝ} {k : ℝ} {s : S} {lam : ℝ}
    {φ : X} : famMap R A ℓ k (s, (lam, φ)) = 0 ↔
      φ = R s ((lam + k) • φ + A s φ) ∧ ℓ φ = 1 := by
  rw [famMap_apply, Prod.mk_eq_zero, sub_eq_zero, sub_eq_zero]

theorem contDiffAt_famMap {R A : S → X →L[ℝ] X} {ℓ : X →L[ℝ] ℝ} {k : ℝ} {n : WithTop ℕ∞}
    {u : S × (ℝ × X)} (hR : ContDiffAt ℝ n R u.1) (hA : ContDiffAt ℝ n A u.1) :
    ContDiffAt ℝ n (famMap R A ℓ k) u := by
  have h1 : ContDiffAt ℝ n (fun p : S × (ℝ × X) => R p.1) u := hR.comp u contDiffAt_fst
  have h2 : ContDiffAt ℝ n (fun p : S × (ℝ × X) => A p.1) u := hA.comp u contDiffAt_fst
  have h3 : ContDiffAt ℝ n (fun p : S × (ℝ × X) => p.2.2) u := by fun_prop
  have h4 : ContDiffAt ℝ n (fun p : S × (ℝ × X) => p.2.1 + k) u := by fun_prop
  have h5 : ContDiffAt ℝ n (fun p : S × (ℝ × X) => (p.2.1 + k) • p.2.2 + A p.1 p.2.2) u :=
    (h4.smul h3).add (h2.clm_apply h3)
  exact (h3.sub (h1.clm_apply h5)).prodMk ((ℓ.contDiff.contDiffAt.comp u h3).sub contDiffAt_const)

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- The partial derivative in `(λ, φ)` at `(s₀, (λ₀, φ₀))`: the bordered operator
`(h, w) ↦ (w − R(s₀)((λ₀ + k)w + A(s₀)w) − h R(s₀)φ₀, ℓ w)`. -/
theorem hasFDerivAt_famMap_slice (R A : S → X →L[ℝ] X) (ℓ : X →L[ℝ] ℝ) (k : ℝ) (s0 : S)
    (lam0 : ℝ) (φ0 : X) :
    HasFDerivAt (fun q : ℝ × X => famMap R A ℓ k (s0, q))
      (((ContinuousLinearMap.snd ℝ ℝ X) -
        (R s0).comp ((lam0 + k) • ContinuousLinearMap.snd ℝ ℝ X +
          (ContinuousLinearMap.fst ℝ ℝ X).smulRight φ0 +
          (A s0).comp (ContinuousLinearMap.snd ℝ ℝ X))).prod
        (ℓ.comp (ContinuousLinearMap.snd ℝ ℝ X))) (lam0, φ0) := by
  set P2 := ContinuousLinearMap.snd ℝ ℝ X
  set P1 := ContinuousLinearMap.fst ℝ ℝ X
  have h2 : HasFDerivAt (fun q : ℝ × X => q.2) P2 (lam0, φ0) := P2.hasFDerivAt
  have h1 : HasFDerivAt (fun q : ℝ × X => q.1 + k) P1 (lam0, φ0) := P1.hasFDerivAt.add_const k
  have ha := h1.smul h2
  have hA : HasFDerivAt (fun q : ℝ × X => A s0 q.2) ((A s0).comp P2) (lam0, φ0) :=
    ((A s0).comp P2).hasFDerivAt
  have hc := (R s0).hasFDerivAt.comp (lam0, φ0) (ha.add hA)
  have hd := h2.sub hc
  have he : HasFDerivAt (fun q : ℝ × X => ℓ q.2 - 1) (ℓ.comp P2) (lam0, φ0) :=
    (ℓ.comp P2).hasFDerivAt.sub_const 1
  have := hd.prodMk he
  convert this using 1
  funext q
  rfl

variable [CompleteSpace S] [CompleteSpace X]

/-- **Branch of a simple eigenvalue, parameter-dependent resolvent.** Let `R, A : S → L(X)` be
`C^n` at `s₀` (`n ≠ 0`) with `R(s₀)` compact. If `φ₀ = R(s₀)((λ₀ + k)φ₀ + A(s₀)φ₀)`, `ℓ φ₀ = 1`,
the kernel of `w ↦ w − R(s₀)((λ₀ + k)w + A(s₀)w)` is spanned by `φ₀` (geometric simplicity) and
`R(s₀)φ₀` is not in its range (algebraic simplicity), then there is a `C^n` map
`s ↦ (λ(s), φ(s))` through `(λ₀, φ₀)` at `s₀` solving the normalised eigen-equation near `s₀`;
near `(s₀, (λ₀, φ₀))` it is the only solution. -/
theorem exists_branch {R A : S → X →L[ℝ] X} {s0 : S} {n : WithTop ℕ∞} (hn : n ≠ 0)
    (hR : ContDiffAt ℝ n R s0) (hA : ContDiffAt ℝ n A s0) (hT : IsCompactOperator (R s0))
    {ℓ : X →L[ℝ] ℝ} {k lam0 : ℝ} {φ0 : X}
    (heq : φ0 - R s0 ((lam0 + k) • φ0 + A s0 φ0) = 0) (hnorm : ℓ φ0 = 1)
    (hker : ∀ w, w - R s0 ((lam0 + k) • w + A s0 w) = 0 → ∃ t : ℝ, w = t • φ0)
    (hv : ∀ w, w - R s0 ((lam0 + k) • w + A s0 w) ≠ R s0 φ0) :
    ∃ Ψ : S → ℝ × X, ContDiffAt ℝ n Ψ s0 ∧ Ψ s0 = (lam0, φ0) ∧
      (∀ᶠ s in 𝓝 s0, famMap R A ℓ k (s, Ψ s) = 0) ∧
      ∀ᶠ v in 𝓝 (s0, (lam0, φ0)), famMap R A ℓ k v = 0 → Ψ v.1 = v.2 := by
  set u : S × (ℝ × X) := (s0, (lam0, φ0))
  have cdf : ContDiffAt ℝ n (famMap R A ℓ k) u := contDiffAt_famMap hR hA
  have hfu : famMap R A ℓ k u = 0 := by
    simp only [u, famMap_apply, hnorm, sub_self, heq]
    rfl
  set B : X →L[ℝ] X := (lam0 + k) • ContinuousLinearMap.id ℝ X + A s0 with hB
  set K : X →L[ℝ] X := (R s0).comp B with hK
  have hKc : IsCompactOperator K := hT.comp_clm B
  have hKapp : ∀ w, K w = R s0 ((lam0 + k) • w + A s0 w) := fun w => by
    simp [hK, hB]
  have hbij := bijective_bordered hKc (φ0 := φ0) (v := R s0 φ0) (ℓ := ℓ)
    (by rw [hKapp]; exact heq) (fun w hw => hker w (by rw [← hKapp]; exact hw))
    (fun w => by rw [hKapp]; exact hv w) (by rw [hnorm]; exact one_ne_zero)
  set D := fderiv ℝ (famMap R A ℓ k) u ∘L ContinuousLinearMap.inr ℝ S (ℝ × X)
  have hslice : HasFDerivAt (fun q : ℝ × X => famMap R A ℓ k (s0, q)) D (lam0, φ0) := by
    have hF := (cdf.differentiableAt (by simpa using hn)).hasFDerivAt
    have hi : HasFDerivAt (fun q : ℝ × X => ((s0, q) : S × (ℝ × X)))
        (ContinuousLinearMap.inr ℝ S (ℝ × X)) (lam0, φ0) := hasFDerivAt_prodMk_right s0 _
    exact hF.comp (lam0, φ0) hi
  have hDeq := hslice.unique (hasFDerivAt_famMap_slice R A ℓ k s0 lam0 φ0)
  have hD : ∀ p : ℝ × X, D p = (p.2 - K p.2 - p.1 • R s0 φ0, ℓ p.2) := by
    intro p
    rw [hDeq]
    simp only [ContinuousLinearMap.prod_apply, sub_apply,
      ContinuousLinearMap.comp_apply, add_apply, hKapp]
    simp [map_add, map_smul]
    module
  have hDb : Function.Bijective D := by
    convert hbij using 1
    funext p
    exact hD p
  have if₂ : D.IsInvertible :=
    ⟨ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.2 hDb.1)
      (LinearMap.range_eq_top.2 hDb.2), ContinuousLinearMap.ext fun p => rfl⟩
  refine ⟨cdf.implicitFunction hn if₂, cdf.contDiffAt_implicitFunction hn if₂,
    cdf.implicitFunction_apply_self hn if₂, ?_, ?_⟩
  · filter_upwards [cdf.eventually_apply_implicitFunction hn if₂] with s hs
    rw [hs, hfu]
  · filter_upwards [cdf.eventually_apply_eq_iff_implicitFunction hn if₂] with v hv hv0
    exact hv.1 (hv0.trans hfu.symm)

omit [CompleteSpace S] [CompleteSpace X] in
/-- **Derivative of the eigenvalue along a branch.** If `s ↦ (λ(s), φ(s))` solves the
eigen-equation `φ(s) = R(s)((λ(s) + k)φ(s) + A(s)φ(s))` near `s₀`, all maps are differentiable at
`s₀`, and `ψ` annihilates the range of `w ↦ w − R(s₀)((λ₀ + k)w + A(s₀)w)`, then
`λ'(s₀) h · ψ(R(s₀)φ₀) = −ψ(R'(s₀) h ((λ₀ + k)φ₀ + A(s₀)φ₀) + R(s₀)(A'(s₀) h φ₀))`. -/
theorem branch_deriv_eq {R A : S → X →L[ℝ] X} {R' A' : S →L[ℝ] X →L[ℝ] X} {s0 : S}
    (hR : HasFDerivAt R R' s0) (hA : HasFDerivAt A A' s0) {Ψ : S → ℝ × X}
    {Ψ' : S →L[ℝ] ℝ × X} (hΨ : HasFDerivAt Ψ Ψ' s0) {k : ℝ}
    (hbr : ∀ᶠ s in 𝓝 s0, (Ψ s).2 = R s (((Ψ s).1 + k) • (Ψ s).2 + A s (Ψ s).2))
    {ψ : X →L[ℝ] ℝ}
    (hψ : ∀ w, ψ (w - R s0 (((Ψ s0).1 + k) • w + A s0 w)) = 0) (h : S) :
    (Ψ' h).1 * ψ (R s0 (Ψ s0).2) =
      -ψ (R' h (((Ψ s0).1 + k) • (Ψ s0).2 + A s0 (Ψ s0).2) + R s0 (A' h (Ψ s0).2)) := by
  set L1 : S →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ X).comp Ψ'
  set L2 : S →L[ℝ] X := (ContinuousLinearMap.snd ℝ ℝ X).comp Ψ'
  have h1 : HasFDerivAt (fun s => (Ψ s).1 + k) L1 s0 := (hasFDerivAt_fst.comp s0 hΨ).add_const k
  have h2 : HasFDerivAt (fun s => (Ψ s).2) L2 s0 := hasFDerivAt_snd.comp s0 hΨ
  have hAp := hA.clm_apply h2
  have hin := (h1.smul h2).add hAp
  have hG := h2.sub (hR.clm_apply hin)
  have hG0 : HasFDerivAt
      (fun s => (Ψ s).2 - R s (((Ψ s).1 + k) • (Ψ s).2 + A s (Ψ s).2)) 0 s0 :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : X) s0).congr_of_eventuallyEq
      (hbr.mono fun s hs => by simp only [← hs, sub_self])
  have hz := congrArg (fun F : S →L[ℝ] X => ψ (F h)) (hG.unique hG0)
  have hk := hψ (L2 h)
  simp only [zero_apply, map_zero, sub_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.smulRight_apply, L1, L2, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', map_sub, map_add, map_smul, smul_eq_mul, Pi.add_apply,
    Pi.smul_apply', FunLike.coe_smul, Pi.smul_apply] at hz hk ⊢
  linear_combination hk - hz

end ReactionDiffusionLib.LamLou.Internal.Ch02Param

end
