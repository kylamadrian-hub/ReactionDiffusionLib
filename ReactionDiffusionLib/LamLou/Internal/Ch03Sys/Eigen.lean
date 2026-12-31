/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Complex.Basic
public import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Abstract
public import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.Resolvent

/-!
# Eigenvalues of the cooperative system (3.11) and the coupled resolvent

Lam–Lou, §3.2, (3.11): `μ ∈ ℂ` is an eigenvalue if `L_j φ_j = ∑_l c_{jl} φ_l + μ φ_j`,
`B_j φ_j = 0` has a complex eigenfunction `φ = u + i v ≢ 0` with strong components. With
`T k = (𝓛 + k)⁻¹` (`SysResolvent`), this holds iff `(μ + k)⁻¹` is an eigenvalue of `T k` in the
real/imaginary form `IsResolventEigen` (Abstract.lean), for every `k ≥ k₀`.

`IsSysEigenvalue` and `IsSysWeakPrincipal` have, by definition, the bodies of
`IsObliqueSystemEigenvalue` and `IsObliqueSystemWeakPrincipalEigenvalue`, so that the results
transfer by `Iff.rfl`.

## Main definitions

* `IsSysEigenPair`, `IsSysEigenvalue`, `IsSysWeakPrincipal`

## Main statements

* `SysResolvent.isResolventEigen_of_pair`, `SysResolvent.exists_pair_of_isResolventEigen`
* `SysResolvent.isSysEigenvalue_iff`, `SysResolvent.transfer`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, (3.11),
  Theorems 3.2.4–3.2.5, pp. 63–64.
-/

public section

open Set

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Sys

open ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

/-- The equations of (3.11) for `φ = u + i v` and `μ ∈ ℂ`, in real and imaginary parts:
`L_j u_j = ∑_l c_{jl} u_l + (Re μ) u_j − (Im μ) v_j`,
`L_j v_j = ∑_l c_{jl} v_l + (Im μ) u_j + (Re μ) v_j`, `B_j u_j = B_j v_j = 0` (strong sense). -/
@[expose] def IsSysEigenPair {N K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (a : Fin K → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (b : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (C : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ)
    (p : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (p0 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ) (μ : ℂ)
    (u v : Fin K → EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∀ k, IsObliqueStrongSolution Ω (a k) (b k) (fun _ => 0) (p k) (p0 k) (u k)
      (fun x => ∑ l, C x k l * u l x + (μ.re * u k x - μ.im * v k x)) ∧
    IsObliqueStrongSolution Ω (a k) (b k) (fun _ => 0) (p k) (p0 k) (v k)
      (fun x => ∑ l, C x k l * v l x + (μ.im * u k x + μ.re * v k x))

/-- `μ ∈ ℂ` is an eigenvalue of (3.11) (the body of `IsObliqueSystemEigenvalue`). -/
@[expose] def IsSysEigenvalue {N K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (a : Fin K → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (b : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (C : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ)
    (p : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (p0 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ) (μ : ℂ) : Prop :=
  ∃ u v : Fin K → EuclideanSpace ℝ (Fin N) → ℝ, (∃ k, ∃ x ∈ Ω, u k x ≠ 0 ∨ v k x ≠ 0) ∧
    IsSysEigenPair Ω a b C p p0 μ u v

/-- `λ₁ ∈ ℝ` is a principal eigenvalue of (3.11) in the sense of Theorem 3.2.4: a componentwise
nonnegative nontrivial eigenfunction, and `λ₁ ≤ Re μ` for every eigenvalue `μ` (the body of
`IsObliqueSystemWeakPrincipalEigenvalue`). -/
@[expose] def IsSysWeakPrincipal {N K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (a : Fin K → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (b : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (C : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ)
    (p : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (p0 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ) (lam1 : ℝ) : Prop :=
  (∃ φ : Fin K → EuclideanSpace ℝ (Fin N) → ℝ,
    (∃ k, ∃ x ∈ Ω, φ k x ≠ 0) ∧ (∀ k, ∀ x ∈ closure Ω, 0 ≤ φ k x) ∧
    ∀ k, IsObliqueStrongSolution Ω (a k) (b k) (fun _ => 0) (p k) (p0 k) (φ k)
      (fun x => ∑ l, C x k l * φ l x + lam1 * φ k x)) ∧
  ∀ μ : ℂ, IsSysEigenvalue Ω a b C p p0 μ → lam1 ≤ μ.re

namespace SysResolvent

variable {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} [CompactSpace (closure Ω)]
  {a : Fin K → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
  {b p : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {p0 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ}
  {C : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ}

/-- A strong eigenpair `(u, v)` gives a resolvent eigenpair of `T k` (restrictions to `Ω̄`). -/
theorem isResolventEigen_of_pair (R : SysResolvent Ω a b C p p0) {k : ℝ} (hk : k ≥ R.k₀)
    {μ : ℂ} {u v : Fin K → EuclideanSpace ℝ (Fin N) → ℝ} (h : IsSysEigenPair Ω a b C p p0 μ u v)
    {U V : Fin K → C(closure Ω, ℝ)} (hU : ∀ j (x : closure Ω), U j x = u j x)
    (hV : ∀ j (x : closure Ω), V j x = v j x) (hne : U ≠ 0 ∨ V ≠ 0) :
    IsResolventEigen (R.T k) k μ U V := by
  refine ⟨hne, ?_, ?_⟩
  · funext j
    ext x
    rw [hU, R.apply_eq k hk u (fun j x => μ.re * u j x - μ.im * v j x) (fun j => (h j).1) _
      (fun j y hy => ?_) j x]
    simp only [Pi.sub_apply, Pi.smul_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      smul_eq_mul, hU, hV]
    ring
  · funext j
    ext x
    rw [hV, R.apply_eq k hk v (fun j x => μ.im * u j x + μ.re * v j x) (fun j => (h j).2) _
      (fun j y hy => ?_) j x]
    simp only [Pi.add_apply, Pi.smul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      smul_eq_mul, hU, hV]
    ring

/-- A resolvent eigenpair of `T k` is the restriction of a strong eigenpair. -/
theorem exists_pair_of_isResolventEigen (R : SysResolvent Ω a b C p p0) (hΩ : IsOpen Ω)
    {k : ℝ} (hk : k ≥ R.k₀) {μ : ℂ} {U V : Fin K → C(closure Ω, ℝ)}
    (h : IsResolventEigen (R.T k) k μ U V) :
    ∃ u v : Fin K → EuclideanSpace ℝ (Fin N) → ℝ, IsSysEigenPair Ω a b C p p0 μ u v ∧
      (∀ j (x : closure Ω), u j x = U j x) ∧ ∀ j (x : closure Ω), v j x = V j x := by
  obtain ⟨-, hu, hv⟩ := h
  obtain ⟨wu, hwu, hsu⟩ := R.exists_sol k hk ((μ.re + k) • U - μ.im • V)
  obtain ⟨wv, hwv, hsv⟩ := R.exists_sol k hk (μ.im • U + (μ.re + k) • V)
  have eu : ∀ j (x : closure Ω), wu j x = U j x := fun j x => by rw [hwu, ← hu]
  have ev : ∀ j (x : closure Ω), wv j x = V j x := fun j x => by rw [hwv, ← hv]
  refine ⟨wu, wv, fun j => ⟨?_, ?_⟩, eu, ev⟩
  · refine IsObliqueStrongSolution.congr_source hΩ (hsu j) fun y hy => ?_
    have hy' := subset_closure hy
    rw [extendClosure_of_mem _ hy']
    simp only [Pi.sub_apply, Pi.smul_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      smul_eq_mul, ← eu j ⟨y, hy'⟩, ← ev j ⟨y, hy'⟩]
    ring
  · refine IsObliqueStrongSolution.congr_source hΩ (hsv j) fun y hy => ?_
    have hy' := subset_closure hy
    rw [extendClosure_of_mem _ hy']
    simp only [Pi.add_apply, Pi.smul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      smul_eq_mul, ← eu j ⟨y, hy'⟩, ← ev j ⟨y, hy'⟩]
    ring

omit [CompactSpace (closure Ω)] in
/-- A nonzero vector of `C(Ω̄)^K` that is the restriction of functions continuous on `Ω̄` is
nonzero at a point of `Ω`. -/
theorem exists_mem_ne_zero {U : Fin K → C(closure Ω, ℝ)} (hU0 : U ≠ 0)
    {u : Fin K → EuclideanSpace ℝ (Fin N) → ℝ} (hu : ∀ j, ContinuousOn (u j) (closure Ω))
    (hUu : ∀ j (x : closure Ω), u j x = U j x) : ∃ j, ∃ x ∈ Ω, u j x ≠ 0 := by
  obtain ⟨j, hj⟩ : ∃ j, U j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hU0 (funext hc)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, U j x₀ ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hj (ContinuousMap.ext hc)
  obtain ⟨x, hx, hx0⟩ := exists_mem_ne_zero_of_continuousOn_closure (hu j) x₀.2
    (by rw [hUu j x₀]; exact hx₀)
  exact ⟨j, x, hx, hx0⟩

/-- The restriction of functions continuous on `Ω̄` to `C(Ω̄)^K`. -/
@[expose] noncomputable def restrictSys (u : Fin K → EuclideanSpace ℝ (Fin N) → ℝ)
    (hu : ∀ j, ContinuousOn (u j) (closure Ω)) : Fin K → C(closure Ω, ℝ) :=
  fun j => ⟨fun x => u j x, (hu j).domRestrict⟩

omit [CompactSpace (closure Ω)] in
theorem restrictSys_apply (u : Fin K → EuclideanSpace ℝ (Fin N) → ℝ)
    (hu : ∀ j, ContinuousOn (u j) (closure Ω)) (j : Fin K) (x : closure Ω) :
    restrictSys u hu j x = u j x := rfl

omit [CompactSpace (closure Ω)] in
/-- If `u` is nonzero at a point of `Ω`, its restriction is nonzero. -/
theorem restrictSys_ne_zero {u : Fin K → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ∀ j, ContinuousOn (u j) (closure Ω)) {j : Fin K} {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Ω) (h0 : u j x ≠ 0) : restrictSys u hu ≠ 0 := fun h =>
  h0 (congrArg (fun F : Fin K → C(closure Ω, ℝ) => F j ⟨x, subset_closure hx⟩) h)

/-- **Eigenvalues of (3.11) are the resolvent eigenvalues of `T k`** (any `k ≥ k₀`). -/
theorem isSysEigenvalue_iff (R : SysResolvent Ω a b C p p0) (hΩ : IsOpen Ω) {k : ℝ}
    (hk : k ≥ R.k₀) (μ : ℂ) :
    IsSysEigenvalue Ω a b C p p0 μ ↔ ∃ U V, IsResolventEigen (R.T k) k μ U V := by
  constructor
  · rintro ⟨u, v, ⟨j, x, hx, hne⟩, h⟩
    have hu : ∀ j, ContinuousOn (u j) (closure Ω) := fun j => (h j).1.1
    have hv : ∀ j, ContinuousOn (v j) (closure Ω) := fun j => (h j).2.1
    refine ⟨restrictSys u hu, restrictSys v hv, R.isResolventEigen_of_pair hk h
      (fun _ _ => rfl) (fun _ _ => rfl) ?_⟩
    rcases hne with h0 | h0
    · exact Or.inl (restrictSys_ne_zero hu hx h0)
    · exact Or.inr (restrictSys_ne_zero hv hx h0)
  · rintro ⟨U, V, h⟩
    obtain ⟨u, v, hp, hu, hv⟩ := R.exists_pair_of_isResolventEigen hΩ hk h
    refine ⟨u, v, ?_, hp⟩
    rcases h.1 with h0 | h0
    · obtain ⟨j, x, hx, hx0⟩ := exists_mem_ne_zero h0 (fun j => (hp j).1.1) hu
      exact ⟨j, x, hx, Or.inl hx0⟩
    · obtain ⟨j, x, hx, hx0⟩ := exists_mem_ne_zero h0 (fun j => (hp j).2.1) hv
      exact ⟨j, x, hx, Or.inr hx0⟩

/-- **Resolvent eigenpairs do not depend on the shift.** -/
theorem transfer (R : SysResolvent Ω a b C p p0) (hΩ : IsOpen Ω) {k : ℝ} (hk : k ≥ R.k₀)
    {k' : ℝ} (hk' : k' ≥ R.k₀) {μ : ℂ} {U V : Fin K → C(closure Ω, ℝ)}
    (h : IsResolventEigen (R.T k) k μ U V) : IsResolventEigen (R.T k') k' μ U V := by
  obtain ⟨u, v, hp, hu, hv⟩ := R.exists_pair_of_isResolventEigen hΩ hk h
  exact R.isResolventEigen_of_pair hk' hp (fun j x => (hu j x).symm) (fun j x => (hv j x).symm)
    h.1

end SysResolvent

end ReactionDiffusionLib.LamLou.Internal.Ch03Sys

end
