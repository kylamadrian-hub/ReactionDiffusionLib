/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.ResolventOp
public import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.Cone
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# The coupled resolvent `(𝓛 + k)⁻¹` of a cooperative oblique elliptic system on `C(Ω̄)^K`

Lam–Lou, §3.2, problem (3.11): `L_j φ_j = ∑_l c_{jl} φ_l + λ φ_j` in `Ω`, `B_j φ_j = 0` on `∂Ω`,
`L_j = −a_j^{ik} D_{ik} − b_j^i D_i` (no zero-order term), `c_{jl} ≥ 0` for `j ≠ l`. For `k` large,
`(𝓛 + k) φ = f` (i.e. `L_j φ_j + k φ_j − ∑_l c_{jl} φ_l = f_j`) is solved on `C(Ω̄)^K` by the
Neumann series `T_k = ∑ₙ (D P)ⁿ D`, with `D = diag((L_j + k + M)⁻¹)` (scalar resolvents,
`setting_exists_resolvent_family`) and `P = (c_{jl} + M δ_{jl}) ≥ 0`, `M ≥ max |c_{jj}|`.

`SysResolvent` packages, for `k ≥ k₀`: `T k` compact and positive; strong solutions of the
system give `φ = T k (g + k φ)`; every `T k F` is the restriction of a strong solution of
`L_j w_j = ∑_l c_{jl} w_l + F_j − k w_j`; `r(T k) > 0`; strong positivity if the coupling is
irreducible.

## Main definitions

* `SysResolvent`

## Main statements

* `exists_sysResolvent`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §3.1,
  §3.2, Theorems 3.2.4–3.2.5, pp. 59–64.
-/

public section

open Set Filter Topology

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Sys

open ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

/-- **The coupled resolvent family** of the cooperative system (3.11) (strong solutions,
components indexed by `Fin K`, `C x j l = c_{jl}(x)`): operators `T k` on `C(Ω̄)^K`, `k ≥ k₀`,
with `T k = (𝓛 + k)⁻¹` in the sense of the fields `apply_eq` and `exists_sol`. -/
structure SysResolvent {N K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    [CompactSpace (closure Ω)]
    (a : Fin K → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (b : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (C : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ)
    (p : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (p0 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ) where
  /-- The threshold for the shift. -/
  k₀ : ℝ
  /-- The resolvent `T k = (𝓛 + k)⁻¹` (meaningful for `k ≥ k₀`). -/
  T : ℝ → (Fin K → C(closure Ω, ℝ)) →L[ℝ] (Fin K → C(closure Ω, ℝ))
  /-- `T k` is compact. -/
  compact : ∀ k ≥ k₀, IsCompactOperator (T k)
  /-- `T k` is positive. -/
  pos : ∀ k ≥ k₀, ∀ f ∈ sysCone (closure Ω) K, T k f ∈ sysCone (closure Ω) K
  /-- A strong solution of `L_j w_j = ∑_l c_{jl} w_l + g_j` satisfies `w = T k (g + k w)`. -/
  apply_eq : ∀ k ≥ k₀, ∀ (w g : Fin K → EuclideanSpace ℝ (Fin N) → ℝ),
    (∀ j, IsObliqueStrongSolution Ω (a j) (b j) (fun _ => 0) (p j) (p0 j) (w j)
      (fun x => ∑ l, C x j l * w l x + g j x)) →
    ∀ F : Fin K → C(closure Ω, ℝ), (∀ j x (hx : x ∈ Ω), F j ⟨x, subset_closure hx⟩ =
      g j x + k * w j x) → ∀ j (x : closure Ω), T k F j x = w j x
  /-- `T k F` is the restriction of a strong solution of
  `L_j w_j = ∑_l c_{jl} w_l + F_j − k w_j`. -/
  exists_sol : ∀ k ≥ k₀, ∀ F : Fin K → C(closure Ω, ℝ),
    ∃ w : Fin K → EuclideanSpace ℝ (Fin N) → ℝ, (∀ j (x : closure Ω), w j x = T k F j x) ∧
      ∀ j, IsObliqueStrongSolution Ω (a j) (b j) (fun _ => 0) (p j) (p0 j) (w j)
        (fun x => ∑ l, C x j l * w l x + (extendClosure Ω (F j) x - k * w j x))
  /-- `r(T k) > 0` (for `K ≥ 1`). -/
  gelfandRadius_pos : 0 < K → ∀ k ≥ k₀, 0 < gelfandRadius (T k)
  /-- Strong positivity under irreducibility of the coupling `{(j, l) : j ≠ l, c_{jl} ≢ 0}`. -/
  strongly_pos : (∀ J : Set (Fin K), J.Nonempty →
      (∀ j l, l ∈ J → j ≠ l → (∃ x ∈ Ω, 0 < C x j l) → j ∈ J) → J = univ) →
    ∀ k ≥ k₀, T k '' (sysCone (closure Ω) K \ {0}) ⊆ interior (sysCone (closure Ω) K)

/-- A function continuous on `Ω̄` and nonnegative on `Ω` is nonnegative on `Ω̄`. -/
theorem nonneg_on_closure {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : ContinuousOn g (closure Ω))
    (h : ∀ x ∈ Ω, 0 ≤ g x) : ∀ x ∈ closure Ω, 0 ≤ g x := by
  intro x hx
  have := mem_closure_iff_nhdsWithin_neBot.1 hx
  exact ge_of_tendsto ((hg x hx).mono subset_closure) (eventually_nhdsWithin_of_forall h)

/-- An upper bound `∑ |t_j|` for finitely many reals. -/
theorem le_sum_abs {K : ℕ} (t : Fin K → ℝ) (j : Fin K) : t j ≤ ∑ i, |t i| :=
  (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |t i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j))

end ReactionDiffusionLib.LamLou.Internal.Ch03Sys

end
