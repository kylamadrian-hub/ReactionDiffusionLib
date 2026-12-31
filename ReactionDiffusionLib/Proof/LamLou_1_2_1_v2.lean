/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenBoundarySubsolution
import ReactionDiffusionLib.LamLou.Internal.Ch01Cmp.Cond121
import ReactionDiffusionLib.LamLou.Internal.Ch01Cmp.Sattinger

/-!
# Provider of Lam–Lou, Corollary 1.2.1

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_cor_1_2_1_v2`. Exports
`ReactionDiffusionLib.Proof.lamlou_cor_1_2_1_v2` with exactly the type of that statement.

Proof: `Internal.Ch01Cmp.le_of_genSub_genSuper_of_bdd`. Its gradient hypothesis follows from
`v ∈ C^{1,0}(Ω̄ × (0, T])`: a `C^{2,1}` function `θ ≥ v` touching `v` at `X₀ ∈ Ω_T` has
`Dθ(X₀) = Dv(X₀)` (`θ(·, t₀) − v(·, t₀)` has a local minimum at `x₀`, `Ω` open), and `Dv` is
bounded on the compact set `Ω̄ × [t₁, T]`, `t₁ > 0`. The continuity of `D_{(s,p)} f` is not used.

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Corollary 1.2.1, p. 10.
-/

public section

namespace ReactionDiffusionLib.Proof

open Set Filter Topology ReactionDiffusionLib.LamLou ReactionDiffusionLib.LamLou.Internal.Ch01Gen
open ReactionDiffusionLib.LamLou.Internal.Ch01Cmp TauCeti.PDE

/-- At a point where `θ ≥ v` touches `v` from above on `V ∩ (Ω × I)`, with `Ω` open and
`v(·, t₀)` differentiable at `x₀` with derivative `D`, the space derivative of `θ` is `D`. -/
theorem fderiv_slice_eq_of_touch_above {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsOpen Ω) {I : Set ℝ} {V : Set (EuclideanSpace ℝ (Fin N) × ℝ)}
    {θ v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hθ : IsC21On V θ)
    {X₀ : EuclideanSpace ℝ (Fin N) × ℝ} (hX₀V : X₀ ∈ V) (hX₀ : X₀ ∈ Ω ×ˢ I)
    (hle : ∀ X ∈ V ∩ (Ω ×ˢ I), v X ≤ θ X) (heq : θ X₀ = v X₀)
    {D : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ} (hD : HasFDerivAt (fun y => v (y, X₀.2)) D X₀.1) :
    fderiv ℝ (fun y => θ (y, X₀.2)) X₀.1 = D := by
  have hθd := (IsC21On.differentiableAt_slice hθ hX₀V).hasFDerivAt
  have hmin : IsLocalMin (fun y => θ (y, X₀.2) - v (y, X₀.2)) X₀.1 := by
    filter_upwards [slice_mem_nhds (IsC21On.isOpen hθ) (by simpa using hX₀V),
      hΩ.mem_nhds hX₀.1] with y hy hyΩ
    have h1 := hle (y, X₀.2) ⟨hy, hyΩ, hX₀.2⟩
    have h2 : θ (X₀.1, X₀.2) = v (X₀.1, X₀.2) := heq
    simp only [h2, sub_self]
    linarith
  have := hmin.hasFDerivAt_eq_zero (hθd.sub hD)
  exact sub_eq_zero.1 this

/-- **Lam–Lou, Corollary 1.2.1** (provider): comparison for a generalized
subsolution `u` and a generalized supersolution `v ∈ C^{1,0}(Ω̄ × (0, T])`. -/
theorem lamlou_cor_1_2_1_v2 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hset : IsParabolicObliqueSetting Ω T a b c p p0)
    {f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_cont : ContinuousOn
      (fun z : (EuclideanSpace ℝ (Fin N) × ℝ) × ℝ × EuclideanSpace ℝ (Fin N) => f z.1 z.2.1 z.2.2)
      ((closure Ω ×ˢ Icc 0 T) ×ˢ univ))
    (hf_diff : ∀ X ∈ (closure Ω ×ˢ Icc 0 T),
      Differentiable ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin N) => f X q.1 q.2))
    (_hf_C1 : ContinuousOn
      (fun z : (EuclideanSpace ℝ (Fin N) × ℝ) × ℝ × EuclideanSpace ℝ (Fin N) =>
        fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin N) => f z.1 q.1 q.2) z.2)
      ((closure Ω ×ˢ Icc 0 T) ×ˢ univ))
    (hf_s : ∀ M : ℝ, ∃ K : ℝ, ∀ X ∈ (closure Ω ×ˢ Icc 0 T), ∀ s ∈ Icc (-M) M,
      ∀ ξ : EuclideanSpace ℝ (Fin N), deriv (fun σ => f X σ ξ) s ≤ K)
    {u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu_cont : ContinuousOn u (closure Ω ×ˢ Icc 0 T))
    (hv_cont : ContinuousOn v (closure Ω ×ˢ Icc 0 T))
    (hv_C10 : ∃ Dv : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ,
      ContinuousOn Dv (closure Ω ×ˢ Ioc 0 T) ∧
        ∀ X ∈ (Ω ×ˢ Ioc 0 T), HasFDerivAt (fun y => v (y, X.2)) (Dv X) X.1)
    (hu : IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) a b c f u)
    (hv : IsParabolicGenSupersolution (Ω ×ˢ Ioc 0 T) a b c f v)
    (hB : IsParabolicGenBoundarySubsolution (frontier Ω ×ˢ Ioc 0 T) (closure Ω ×ˢ Icc 0 T) p p0
      (fun _ => 0) (fun X => u X - v X))
    (h0 : ∀ x ∈ Ω, u (x, 0) ≤ v (x, 0)) :
    ∀ X ∈ (Ω ×ˢ Ioc 0 T), u X ≤ v X := by
  obtain ⟨Dv, hDvc, hDv⟩ := hv_C10
  have hΩ := hset.1.1
  have hΩo := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  have key := le_of_genSub_genSuper_of_bdd hset hf_cont hf_diff hf_s hu_cont hv_cont hu
    (fun t₁ ht₁ => ?_) hB h0
  · exact fun X hX => key X ⟨subset_closure hX.1, Ioc_subset_Icc_self hX.2⟩
  obtain ⟨R, hR⟩ := exists_norm_le_of_continuousOn hΩ hDvc ht₁
  refine ⟨R, fun X₀ hX₀ ht => ?_⟩
  obtain ⟨V, hX₀V, θ, hθ, hle, heq, hineq⟩ := hv X₀ hX₀
  refine ⟨V, hX₀V, θ, hθ, hle, heq, hineq, fun _ => ?_⟩
  rw [gradient, fderiv_slice_eq_of_touch_above hΩo hθ hX₀V hX₀ hle heq (hDv X₀ hX₀),
    LinearIsometryEquiv.norm_map]
  exact hR X₀ ⟨subset_closure hX₀.1, ht, hX₀.2.2⟩

end ReactionDiffusionLib.Proof

end
