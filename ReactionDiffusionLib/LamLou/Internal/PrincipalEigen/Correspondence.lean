/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEigenvalue
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Abstract
public import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.ResolventOp
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.MaxPrinciple
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Shift
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Setting

/-!
# Strong solutions of `L φ = g` and the resolvent `T = (L + k)⁻¹`

Lam–Lou, proof of Theorem 1.3.6 (pp. 16–17): "By the definition of `T`, we deduce that the
problem (1.23) has the principal eigenvalue `μ₁` …". With `T f` the strong solution of
`L v + k v = f`, `B v = 0` (`c − k < 0` in `Ω`):
* a strong solution `φ` of `L φ = g`, `B φ = 0` satisfies `φ = T(g + k φ)` on `Ω̄`;
* conversely `T F` is a strong solution of `L v = F − k v`.
In particular `μ ∈ ℂ` is an eigenvalue of (1.23) (`IsObliqueEigenvalue`) iff it is a resolvent
eigenvalue `IsResolventEigen T k μ` (Abstract.lean).

## Main statements

* `apply_eq_of_isObliqueStrongSolution`, `isObliqueStrongSolution_sol`
* `isObliqueEigenvalue_iff_exists_isResolventEigen`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, proof of
  Theorem 1.3.6, pp. 16–17.
-/

public section

open Set

namespace ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} {k : ℝ}
  {T : C(closure Ω, ℝ) → C(closure Ω, ℝ)}
  {sol : C(closure Ω, ℝ) → EuclideanSpace ℝ (Fin N) → ℝ}

/-- A strong solution `φ` of `L φ = g`, `B φ = 0` satisfies `φ = T(g + k φ)` on `Ω̄`, for any
`F ∈ C(Ω̄)` equal to `g + k φ` in `Ω`. -/
theorem apply_eq_of_isObliqueStrongSolution (hset : IsObliqueEllipticSetting Ω a b c p p0)
    (hk : ∀ x ∈ Ω, c x - k < 0)
    (hsol : ∀ f, IsObliqueStrongSolution Ω a b (fun x => c x - k) p p0 (sol f)
      (extendClosure Ω f))
    (hT : ∀ f (x : closure Ω), T f x = sol f x) {φ g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : IsObliqueStrongSolution Ω a b c p p0 φ g) (F : C(closure Ω, ℝ))
    (hF : ∀ x (hx : x ∈ Ω), F ⟨x, subset_closure hx⟩ = g x + k * φ x) (x : closure Ω) :
    T F x = φ x := by
  have hΩo := setting_isOpen hset
  have h1 := (isObliqueStrongSolution_sub_const_iff k).1 hφ
  have h2 := IsObliqueStrongSolution.congr_source hΩo h1 (f' := extendClosure Ω F)
    fun y hy => by rw [extendClosure_of_mem _ (subset_closure hy), hF y hy]
  rw [hT]
  exact (eqOn_closure_of_isObliqueStrongSolution (setting_sub_const hset k) hk h2 (hsol F)
    x.2).symm

/-- `T F` is a strong solution of `L v = F − k v`, `B v = 0`. -/
theorem isObliqueStrongSolution_sol (hset : IsObliqueEllipticSetting Ω a b c p p0)
    (hsol : ∀ f, IsObliqueStrongSolution Ω a b (fun x => c x - k) p p0 (sol f)
      (extendClosure Ω f)) (F : C(closure Ω, ℝ)) :
    IsObliqueStrongSolution Ω a b c p p0 (sol F) (fun x => extendClosure Ω F x - k * sol F x) :=
  (isObliqueStrongSolution_sub_const_iff k).2
    (IsObliqueStrongSolution.congr_source (setting_isOpen hset) (hsol F) fun _ _ => by ring)

/-- **Eigenvalues of (1.23) are the resolvent eigenvalues** (Lam–Lou, proof of Theorem 1.3.6):
`μ ∈ ℂ` is an eigenvalue of `L φ = μ φ`, `B φ = 0` iff `(L + k)(u + iv) = (μ + k)(u + iv)` for
some `u + iv ≠ 0` in `C(Ω̄)`, written through `T = (L + k)⁻¹` (`IsResolventEigen`). -/
theorem isObliqueEigenvalue_iff_exists_isResolventEigen [CompactSpace (closure Ω)]
    (hset : IsObliqueEllipticSetting Ω a b c p p0) (hk : ∀ x ∈ Ω, c x - k < 0)
    {T : C(closure Ω, ℝ) →L[ℝ] C(closure Ω, ℝ)}
    (hsol : ∀ f, IsObliqueStrongSolution Ω a b (fun x => c x - k) p p0 (sol f)
      (extendClosure Ω f))
    (hT : ∀ f (x : closure Ω), T f x = sol f x) (μ : ℂ) :
    IsObliqueEigenvalue Ω a b c p p0 μ ↔
      ∃ u v : C(closure Ω, ℝ), IsResolventEigen T k μ u v := by
  have hΩo := setting_isOpen hset
  constructor
  · rintro ⟨u, v, ⟨x₀, hx₀, hne⟩, hu, hv⟩
    let U : C(closure Ω, ℝ) := ⟨fun x => u x, hu.1.domRestrict⟩
    let V : C(closure Ω, ℝ) := ⟨fun x => v x, hv.1.domRestrict⟩
    refine ⟨U, V, ?_, ?_, ?_⟩
    · rcases hne with h | h
      · refine Or.inl fun hU => h ?_
        exact congrArg (fun F : C(closure Ω, ℝ) => F ⟨x₀, subset_closure hx₀⟩) hU
      · refine Or.inr fun hV => h ?_
        exact congrArg (fun F : C(closure Ω, ℝ) => F ⟨x₀, subset_closure hx₀⟩) hV
    · ext x
      rw [apply_eq_of_isObliqueStrongSolution hset hk hsol hT hu _ (fun y hy => ?_) x]
      · rfl
      · change (μ.re + k) * u y - μ.im * v y = μ.re * u y - μ.im * v y + k * u y
        ring
    · ext x
      rw [apply_eq_of_isObliqueStrongSolution hset hk hsol hT hv _ (fun y hy => ?_) x]
      · rfl
      · change μ.im * u y + (μ.re + k) * v y = μ.im * u y + μ.re * v y + k * v y
        ring
  · rintro ⟨u, v, hne, hu, hv⟩
    set Fu := (μ.re + k) • u - μ.im • v with hFu
    set Fv := μ.im • u + (μ.re + k) • v with hFv
    have hUu : ∀ x : closure Ω, sol Fu x = u x := fun x => by
      rw [← hT, ← hu]
    have hVv : ∀ x : closure Ω, sol Fv x = v x := fun x => by
      rw [← hT, ← hv]
    have hnz : ∀ (w : C(closure Ω, ℝ)) (F : C(closure Ω, ℝ)), (∀ x : closure Ω, sol F x = w x) →
        w ≠ 0 → ∃ x ∈ Ω, sol F x ≠ 0 := by
      intro w F hw hw0
      obtain ⟨x₀, hx₀⟩ : ∃ x₀, w x₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hw0 (ContinuousMap.ext h)
      exact exists_mem_ne_zero_of_continuousOn_closure (hsol F).1 x₀.2 (by rw [hw]; exact hx₀)
    refine ⟨sol Fu, sol Fv, ?_, ?_, ?_⟩
    · rcases hne with h | h
      · obtain ⟨x, hx, hx0⟩ := hnz u Fu hUu h
        exact ⟨x, hx, Or.inl hx0⟩
      · obtain ⟨x, hx, hx0⟩ := hnz v Fv hVv h
        exact ⟨x, hx, Or.inr hx0⟩
    · refine IsObliqueStrongSolution.congr_source hΩo (isObliqueStrongSolution_sol hset hsol Fu)
        fun x hx => ?_
      have e1 : u ⟨x, subset_closure hx⟩ = sol Fu x := (hUu _).symm
      have e2 : v ⟨x, subset_closure hx⟩ = sol Fv x := (hVv _).symm
      rw [extendClosure_of_mem _ (subset_closure hx)]
      simp only [hFu, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul]
      rw [e1, e2]
      ring
    · refine IsObliqueStrongSolution.congr_source hΩo (isObliqueStrongSolution_sol hset hsol Fv)
        fun x hx => ?_
      have e1 : u ⟨x, subset_closure hx⟩ = sol Fu x := (hUu _).symm
      have e2 : v ⟨x, subset_closure hx⟩ = sol Fv x := (hVv _).symm
      rw [extendClosure_of_mem _ (subset_closure hx)]
      simp only [hFv, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
      rw [e1, e2]
      ring

end ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

end
