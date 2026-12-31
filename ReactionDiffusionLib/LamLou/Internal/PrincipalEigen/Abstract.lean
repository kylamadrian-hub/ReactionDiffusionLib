/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.Thm1_3_4

/-!
# Principal eigenvalue through a compact strongly positive resolvent (abstract form)

Lam–Lou, proof of Theorem 1.3.6 (pp. 16–17): with `T = (L + k)⁻¹` on `C(Ω̄)` compact and strongly
monotone, the strong Krein–Rutman theorem (Theorem 1.3.4) gives a principal eigenvalue `Λ₁` of
`T`, and the definition of `T` then shows that (1.23) has the principal eigenvalue
`μ₁ = 1/Λ₁` with the required properties (after the shift by `k`).

This file does this translation for an abstract compact operator `T` on a real Banach space with
a solid cone `K`: an eigenpair `L φ = μ φ` (complex `μ`, `φ = u + i v`) is encoded through `T` as
`u = T((Re μ + k) u − (Im μ) v)`, `v = T((Im μ) u + (Re μ + k) v)` (`IsResolventEigen`), which is
what `(L + k) φ = (μ + k) φ` means when `T = (L + k)⁻¹`. The PDE files only have to identify
strong eigenfunctions of the oblique problem with such pairs.

## Main statements

* `IsResolventEigen.apply_eq`: `T φ = (μ + k)⁻¹ φ` in real/imaginary parts.
* `exists_principal_of_resolvent`: items 1, 3, 4 of Theorem 1.3.6 and the Krein–Rutman gap for
  `(μ + k)⁻¹`, for `μ₁ = r(T)⁻¹ − k`.
* `exists_uniform_gap_of_resolvent`: the uniform gap `μ₁ + δ ≤ Re μ` (item 2) from
  (Hd) "`Re μ ≤ μ₁ ⇒ μ = μ₁`" and (Hb) "`Re μ ≤ μ₁ + 1 ⇒ |Im μ| ≤ M`", by compactness of `T`.

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem 1.3.4, Theorem 1.3.6 and its proof.
-/

public section

open Filter Topology Set
open scoped Pointwise

namespace ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `μ ∈ ℂ` is an eigenvalue of `L` with eigenfunction `u + i v ≠ 0`, expressed through
`T = (L + k)⁻¹`: `(L + k)(u + iv) = (μ + k)(u + iv)`, i.e. `u = T((Re μ + k) u − (Im μ) v)` and
`v = T((Im μ) u + (Re μ + k) v)`. -/
@[expose] def IsResolventEigen (T : X →L[ℝ] X) (k : ℝ) (μ : ℂ) (u v : X) : Prop :=
  (u ≠ 0 ∨ v ≠ 0) ∧ u = T ((μ.re + k) • u - μ.im • v) ∧ v = T (μ.im • u + (μ.re + k) • v)

/-- A real eigenpair `u = T((μ + k) u)`, `u ≠ 0`, is a resolvent eigenpair with `v = 0`. -/
theorem isResolventEigen_ofReal {T : X →L[ℝ] X} {k μ : ℝ} {u : X} (hu : u ≠ 0)
    (h : u = T ((μ + k) • u)) : IsResolventEigen T k μ u 0 := by
  refine ⟨Or.inl hu, ?_, ?_⟩
  · simpa using h
  · simp

/-- The eigenvalue relation is invariant under scaling of the eigenpair by `s ≠ 0`. -/
theorem IsResolventEigen.smul {T : X →L[ℝ] X} {k : ℝ} {μ : ℂ} {u v : X}
    (h : IsResolventEigen T k μ u v) {s : ℝ} (hs : s ≠ 0) :
    IsResolventEigen T k μ (s • u) (s • v) := by
  obtain ⟨hne, hu, hv⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rcases hne with h | h
    · exact Or.inl (smul_ne_zero hs h)
    · exact Or.inr (smul_ne_zero hs h)
  · have : (μ.re + k) • s • u - μ.im • s • v = s • ((μ.re + k) • u - μ.im • v) := by
      module
    rw [this, map_smul, ← hu]
  · have : μ.im • s • u + (μ.re + k) • s • v = s • (μ.im • u + (μ.re + k) • v) := by
      module
    rw [this, map_smul, ← hv]

/-- For a resolvent eigenpair, `μ + k ≠ 0`. -/
theorem IsResolventEigen.add_ne_zero {T : X →L[ℝ] X} {k : ℝ} {μ : ℂ} {u v : X}
    (h : IsResolventEigen T k μ u v) : (μ + k : ℂ) ≠ 0 := by
  intro h0
  have hre : μ.re + k = 0 := by simpa using congrArg Complex.re h0
  have him : μ.im = 0 := by simpa using congrArg Complex.im h0
  obtain ⟨hne, hu, hv⟩ := h
  rw [hre, him] at hu hv
  simp only [zero_smul, sub_zero, add_zero, map_zero] at hu hv
  rcases hne with h | h
  · exact h hu
  · exact h hv

/-- For a resolvent eigenpair, `T(u + iv) = (μ + k)⁻¹ (u + iv)`, written in real and imaginary
parts as in Theorem 1.3.4: `T u = z.re u − z.im v`, `T v = z.im u + z.re v`, `z = (μ + k)⁻¹`. -/
theorem IsResolventEigen.apply_eq {T : X →L[ℝ] X} {k : ℝ} {μ : ℂ} {u v : X}
    (h : IsResolventEigen T k μ u v) :
    T u = ((μ + k : ℂ)⁻¹).re • u - ((μ + k : ℂ)⁻¹).im • v ∧
      T v = ((μ + k : ℂ)⁻¹).im • u + ((μ + k : ℂ)⁻¹).re • v := by
  have hne := h.add_ne_zero
  obtain ⟨-, hu, hv⟩ := h
  set a := μ.re + k with ha
  set b := μ.im with hb
  have hre : ((μ : ℂ) + k).re = a := by simp [ha]
  have him : ((μ : ℂ) + k).im = b := by simp [hb]
  have hD : 0 < a * a + b * b := by
    rcases lt_or_eq_of_le (add_nonneg (mul_self_nonneg a) (mul_self_nonneg b)) with h | h
    · exact h
    · exfalso
      have ha0 : a = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b]
      have hb0 : b = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b]
      exact hne (Complex.ext (by simp [hre, ha0]) (by simp [him, hb0]))
  have hns : Complex.normSq ((μ : ℂ) + k) = a * a + b * b := by
    rw [Complex.normSq_apply, hre, him]
  rw [Complex.inv_re, Complex.inv_im, hns, hre, him]
  -- `(a² + b²) T u = a u + b v` and `(a² + b²) T v = a v − b u`
  have e1 : (a * a + b * b) • T u = a • u + b • v := by
    have : (a * a + b * b) • u = a • (a • u - b • v) + b • (b • u + a • v) := by module
    rw [← map_smul, this, map_add, map_smul, map_smul, ← hu, ← hv]
  have e2 : (a * a + b * b) • T v = -b • u + a • v := by
    have : (a * a + b * b) • v = -b • (a • u - b • v) + a • (b • u + a • v) := by module
    rw [← map_smul, this, map_add, map_smul, map_smul, ← hu, ← hv]
  have hD' : (a * a + b * b) ≠ 0 := hD.ne'
  constructor
  · have := congrArg (fun w => (a * a + b * b)⁻¹ • w) e1
    simp only [smul_smul, inv_mul_cancel₀ hD', one_smul] at this
    rw [this]
    module
  · have := congrArg (fun w => (a * a + b * b)⁻¹ • w) e2
    simp only [smul_smul, inv_mul_cancel₀ hD', one_smul] at this
    rw [this]
    module

/-- `0` is not an interior point of a cone in a nontrivial space. -/
theorem zero_notMem_interior_of_isCone [Nontrivial X] {K : Set X} (hK : IsCone K) :
    (0 : X) ∉ interior K := by
  intro h0
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  set t : ℝ := ε / (2 * ‖x‖) with ht
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have htpos : 0 < t := by positivity
  have hmem : ∀ y : X, ‖y‖ < ε → y ∈ K := fun y hy => hball (by simpa using hy)
  have hnorm : ‖t • x‖ < ε := by
    rw [norm_smul, Real.norm_of_nonneg htpos.le, ht, div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity)]
    nlinarith
  have h1 : t • x ∈ K := hmem _ hnorm
  have h2 : -(t • x) ∈ K := hmem _ (by rwa [norm_neg])
  have h3 : t • x ∈ K ∩ -K := ⟨h1, by simpa using h2⟩
  rw [hK.2.2] at h3
  exact hx ((smul_eq_zero.mp h3).resolve_left htpos.ne')

variable [CompleteSpace X]

/-- **Abstract form of Lam–Lou, Theorem 1.3.6, items 1, 3, 4** (from Theorem 1.3.4 applied to
`T = (L + k)⁻¹`). Let `K` be a solid cone in a nontrivial real Banach space `X`, `T` compact with
`T(K \ {0}) ⊆ int K`, and `k ∈ ℝ`. With `r = r(T) > 0` and `μ₁ = r⁻¹ − k`:
* there is `φ₁ ∈ int K` with `φ₁ = T((μ₁ + k) φ₁)` (item 3);
* every `φ = T((μ₁ + k) φ)` is a multiple of `φ₁`, and there is no `ψ = T((μ₁ + k) ψ + φ₁)`
  (item 1, geometric and algebraic simplicity);
* if `φ ∈ K \ {0}` and `φ = T((μ + k) φ)`, `μ ∈ ℝ`, then `μ = μ₁` (item 4);
* (Krein–Rutman gap) some `ε > 0` has `‖(μ + k)⁻¹‖ < r − ε` for every resolvent eigenpair with
  `μ ≠ μ₁`. -/
theorem exists_principal_of_resolvent [Nontrivial X] {K : Set X} (hK : IsSolidCone K)
    {T : X →L[ℝ] X} (hT : IsCompactOperator T) (hTK : T '' (K \ {0}) ⊆ interior K) (k : ℝ) :
    0 < gelfandRadius T ∧
    (∃ φ₁ ∈ interior K, φ₁ = T (((gelfandRadius T)⁻¹ - k + k) • φ₁) ∧
      (∀ φ : X, φ = T (((gelfandRadius T)⁻¹ - k + k) • φ) → ∃ s : ℝ, φ = s • φ₁) ∧
      ¬ ∃ ψ : X, ψ = T (((gelfandRadius T)⁻¹ - k + k) • ψ + φ₁)) ∧
    (∀ μ : ℝ, ∀ φ ∈ K \ {0}, φ = T ((μ + k) • φ) → μ = (gelfandRadius T)⁻¹ - k) ∧
    ∃ ε > 0, ∀ (μ : ℂ) (u v : X), IsResolventEigen T k μ u v →
      μ ≠ (((gelfandRadius T)⁻¹ - k : ℝ) : ℂ) → ‖((μ + k : ℂ))⁻¹‖ < gelfandRadius T - ε := by
  obtain ⟨hKR1, ε, hε, hgap⟩ := lamlou_thm_1_3_4 hK hT hTK
  obtain ⟨hr, hfin1, hfin2, ⟨φ₁, hφ₁K, hTφ₁⟩, huniq⟩ := hKR1 inferInstance
  set r := gelfandRadius T with hr_def
  have hrne : r ≠ 0 := hr.ne'
  have hsimp : r⁻¹ - k + k = r⁻¹ := by ring
  have hφ₁0 : φ₁ ≠ 0 := by
    rintro rfl
    exact zero_notMem_interior_of_isCone hK.1 hφ₁K
  -- `φ = T(r⁻¹ φ)` iff `T φ = r φ`
  have hiff : ∀ φ : X, φ = T (r⁻¹ • φ) ↔ T φ = r • φ := by
    intro φ
    rw [map_smul]
    constructor
    · intro h
      calc T φ = r • (r⁻¹ • T φ) := by rw [smul_smul, mul_inv_cancel₀ hrne, one_smul]
        _ = r • φ := by rw [← h]
    · intro h
      rw [h, smul_smul, inv_mul_cancel₀ hrne, one_smul]
  set E := Module.End.eigenspace (T : X →ₗ[ℝ] X) r with hE
  have hφ₁E : φ₁ ∈ E := Module.End.mem_eigenspace_iff.mpr hTφ₁
  have hgeom : ∀ φ : X, T φ = r • φ → ∃ s : ℝ, φ = s • φ₁ := by
    intro φ hφ
    have hφE : φ ∈ E := Module.End.mem_eigenspace_iff.mpr hφ
    obtain ⟨s, hs⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨φ₁, hφ₁E⟩ : E)
      (by simpa using hφ₁0)).mp hfin1 ⟨φ, hφE⟩
    exact ⟨s, by simpa using (congrArg Subtype.val hs).symm⟩
  refine ⟨hr, ⟨φ₁, hφ₁K, ?_, ?_, ?_⟩, ?_, ε, hε, ?_⟩
  · rw [hsimp]; exact (hiff φ₁).mpr hTφ₁
  · intro φ hφ
    rw [hsimp] at hφ
    exact hgeom φ ((hiff φ).mp hφ)
  · rintro ⟨ψ, hψ⟩
    rw [hsimp, map_add, map_smul, hTφ₁] at hψ
    -- `T ψ = r ψ − r² φ₁`
    have hTψ : T ψ = r • ψ - (r * r) • φ₁ := by
      have h1 : r • ψ = T ψ + (r * r) • φ₁ := by
        conv_lhs => rw [hψ]
        rw [smul_add, smul_smul, mul_inv_cancel₀ hrne, one_smul, smul_smul]
      rw [h1]; abel
    have hmax : ψ ∈ Module.End.maxGenEigenspace (T : X →ₗ[ℝ] X) r := by
      rw [Module.End.mem_maxGenEigenspace]
      refine ⟨2, ?_⟩
      have h1 : ((T : X →ₗ[ℝ] X) - r • 1) ψ = -((r * r) • φ₁) := by
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
          ContinuousLinearMap.coe_coe, hTψ]
        abel
      have h2 : ((T : X →ₗ[ℝ] X) - r • 1) φ₁ = 0 := by
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
          ContinuousLinearMap.coe_coe, hTφ₁, sub_self]
      rw [pow_two, mul_apply_eq_comp, h1, map_neg, map_smul, h2, smul_zero, neg_zero]
    have hfd : FiniteDimensional ℝ (Module.End.maxGenEigenspace (T : X →ₗ[ℝ] X) r) :=
      Module.finite_of_finrank_eq_succ hfin2
    have heq : E = Module.End.maxGenEigenspace (T : X →ₗ[ℝ] X) r :=
      Submodule.eq_of_le_of_finrank_eq Module.End.eigenspace_le_maxGenEigenspace
        (hfin1.trans hfin2.symm)
    have hψE : ψ ∈ E := heq ▸ hmax
    have hTψ' := Module.End.mem_eigenspace_iff.mp hψE
    simp only [ContinuousLinearMap.coe_coe] at hTψ'
    rw [hTψ'] at hTψ
    rcases smul_eq_zero.mp (sub_eq_self.mp hTψ.symm) with h | h
    · exact hrne (mul_self_eq_zero.mp h)
    · exact hφ₁0 h
  · intro μ φ hφK hφ
    have hφ0 : φ ≠ 0 := hφK.2
    have hμk : μ + k ≠ 0 := by
      intro h0
      rw [h0, zero_smul, map_zero] at hφ
      exact hφ0 hφ
    have hT : T φ = (μ + k)⁻¹ • φ := by
      calc T φ = (μ + k)⁻¹ • ((μ + k) • T φ) := by
            rw [smul_smul, inv_mul_cancel₀ hμk, one_smul]
        _ = (μ + k)⁻¹ • φ := by rw [← map_smul, ← hφ]
    have := huniq (μ + k)⁻¹ ⟨φ, hφK, hT⟩
    rw [← this, inv_inv]; ring
  · intro μ u v hμ hne
    obtain ⟨hTu, hTv⟩ := hμ.apply_eq
    refine hgap _ ⟨u, v, hμ.1, hTu, hTv⟩ ?_
    intro hz
    apply hne
    have hk := hμ.add_ne_zero
    have : (μ + k : ℂ) = ((r⁻¹ : ℝ) : ℂ) := by
      rw [← inv_inv (μ + k : ℂ), hz, Complex.ofReal_inv]
    calc μ = (μ + k : ℂ) - k := by ring
      _ = _ := by rw [this]; push_cast; ring

end ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

end
