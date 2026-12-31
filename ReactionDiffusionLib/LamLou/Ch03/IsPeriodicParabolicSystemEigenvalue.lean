/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Complex.Basic
public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicStrongSolution

/-!
# Eigenvalues of the cooperative periodic-parabolic system (3.9) (Lam–Lou, §3.2.1)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem
3.2.1 (p. 62): the periodic-parabolic eigenvalue problem (3.9)
`(φ_k)_t + L_k φ_k = c_{kℓ} φ_ℓ + λ φ_k` in `Ω_T`, `B_k φ_k = 0` on `SΩ_T`,
`φ_k(x, 0) = φ_k(x, T)` for `x ∈ Ω` (`k = 1, …, K`, summation over `ℓ`), where (§3.1, p. 59)
`∂_t + L_k = ∂_t − a_k^{ij} D_{ij} − b_k^j D_j` and `B_k = p_k^i D_i + p_k^0`.

## Main definitions

* `ReactionDiffusionLib.LamLou.IsPeriodicParabolicSystemEigenvalue`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §3.1,
  p. 59; (3.9), Theorems 3.2.1–3.2.2, pp. 62–63.
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

/-- **Lam–Lou, (3.9) (p. 62).** `μ ∈ ℂ` is an eigenvalue of the system
`(φ_k)_t + L_k φ_k = ∑_ℓ c_{kℓ} φ_ℓ + μ φ_k` in `Ω_T`, `B_k φ_k = 0` on `SΩ_T`,
`φ_k(x, 0) = φ_k(x, T)`, `k = 1, …, K` (components indexed by `Fin K`; `C X k ℓ = c_{kℓ}(X)`):
there is a complex eigenfunction `φ = u + i v ≢ 0` (`u k X ≠ 0` or `v k X ≠ 0` for some `k`
and some `X ∈ Ω_T`) whose components solve, in the strong sense of §2.1
(`IsPeriodicParabolicStrongSolution` with the operator `L_k`, which has no zero-order term,
`c = 0`), `(u_k)_t + L_k u_k = ∑_ℓ c_{kℓ} u_ℓ + (Re μ) u_k − (Im μ) v_k` and
`(v_k)_t + L_k v_k = ∑_ℓ c_{kℓ} v_ℓ + (Im μ) u_k + (Re μ) v_k`. -/
def IsPeriodicParabolicSystemEigenvalue {N K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (T : ℝ) (a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin K) (Fin K) ℝ)
    (p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (μ : ℂ) : Prop :=
  ∃ u v : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
    (∃ k, ∃ X ∈ Ω ×ˢ Set.Ioc 0 T, u k X ≠ 0 ∨ v k X ≠ 0) ∧
    ∀ k, IsPeriodicParabolicStrongSolution Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k) (u k)
        (fun X => ∑ l, C X k l * u l X + (μ.re * u k X - μ.im * v k X)) ∧
      IsPeriodicParabolicStrongSolution Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k) (v k)
        (fun X => ∑ l, C X k l * v l X + (μ.im * u k X + μ.re * v k X))

end ReactionDiffusionLib.LamLou

end
