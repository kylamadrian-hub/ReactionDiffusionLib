/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Monotone iteration with a compact positive operator

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, proof of
Proposition 5.2.1 (p. 101): "Since `εφ_1` and `M` are respectively a sub- and a superequilibrium
… there is an equilibrium `θ` with `εφ_1 ≤ θ ≤ M`." This file proves the abstract form of the
monotone iteration behind this step, on `C(S)` for a compact space `S`: if `T` is a compact
positive linear operator, `F` is continuous, monotone and bounded on the order interval
`[ψ, Φ]`, `ψ ≤ T(Fψ)` and `T(FΦ) ≤ Φ`, then `T ∘ F` has a fixed point in `[ψ, Φ]`. The iterates
`u_0 = Φ`, `u_{j+1} = T(F u_j)` decrease; a subsequence converges uniformly by compactness of
`T`, and monotonicity squeezes the next iterate to the same limit.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch05.exists_fixedPoint_of_monotone_iteration`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch05

open Filter Topology Metric

variable {S : Type*} [TopologicalSpace S] [CompactSpace S]

/-- **Monotone iteration.** Let `T` be a compact linear operator on `C(S)` (`S` compact) that maps
nonnegative functions to nonnegative functions, and `F : C(S) → C(S)` continuous, monotone and
bounded on the order interval `[ψ, Φ]`. If `ψ ≤ T(Fψ)` and `T(FΦ) ≤ Φ`, then `T(Fw) = w` for some
`w ∈ [ψ, Φ]`. -/
theorem exists_fixedPoint_of_monotone_iteration {T : C(S, ℝ) →L[ℝ] C(S, ℝ)}
    (hTc : IsCompactOperator T) (hTpos : ∀ f : C(S, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ T f x)
    {F : C(S, ℝ) → C(S, ℝ)} (hFc : Continuous F) {ψ Φ : C(S, ℝ)}
    (hmono : ∀ u v : C(S, ℝ), (∀ x, ψ x ≤ u x) → (∀ x, u x ≤ v x) → (∀ x, v x ≤ Φ x) →
      ∀ x, F u x ≤ F v x)
    {R : ℝ} (hR : ∀ u : C(S, ℝ), (∀ x, ψ x ≤ u x) → (∀ x, u x ≤ Φ x) → ‖F u‖ ≤ R)
    (hψΦ : ∀ x, ψ x ≤ Φ x) (hsub : ∀ x, ψ x ≤ T (F ψ) x) (hsup : ∀ x, T (F Φ) x ≤ Φ x) :
    ∃ w : C(S, ℝ), (∀ x, ψ x ≤ w x) ∧ (∀ x, w x ≤ Φ x) ∧ T (F w) = w := by
  have hTmono : ∀ f g : C(S, ℝ), (∀ x, f x ≤ g x) → ∀ x, T f x ≤ T g x := by
    intro f g hfg x
    have h := hTpos (g - f) (fun y => by simp [hfg y]) x
    rw [map_sub, ContinuousMap.sub_apply] at h
    linarith
  let u : ℕ → C(S, ℝ) := fun j => Nat.rec Φ (fun _ v => T (F v)) j
  have hu0 : u 0 = Φ := rfl
  have hus : ∀ j, u (j + 1) = T (F (u j)) := fun _ => rfl
  have hinv : ∀ j, (∀ x, ψ x ≤ u (j + 1) x) ∧ (∀ x, u (j + 1) x ≤ u j x) ∧
      ∀ x, u j x ≤ Φ x := by
    intro j
    induction j with
    | zero =>
      refine ⟨fun x => ?_, fun x => ?_, fun x => le_rfl⟩
      · rw [hus, hu0]
        exact (hsub x).trans
          (hTmono _ _ (hmono ψ Φ (fun _ => le_rfl) hψΦ (fun _ => le_rfl)) x)
      · rw [hus, hu0]
        exact hsup x
    | succ j ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨fun x => ?_, fun x => ?_, fun x => (h2 x).trans (h3 x)⟩
      · change ψ x ≤ T (F (u (j + 1))) x
        exact (hsub x).trans (hTmono _ _ (hmono ψ (u (j + 1)) (fun _ => le_rfl) h1
          (fun y => (h2 y).trans (h3 y))) x)
      · change T (F (u (j + 1))) x ≤ T (F (u j)) x
        exact hTmono _ _ (hmono _ _ h1 h2 h3) x
  have hanti : ∀ x, Antitone fun j => u j x := fun x =>
    antitone_nat_of_succ_le fun j => (hinv j).2.1 x
  have hψu : ∀ j x, ψ x ≤ u j x := by
    intro j x
    cases j with
    | zero => exact hψΦ x
    | succ j => exact (hinv j).1 x
  have hmem : ∀ j, u (j + 1) ∈ closure (T '' closedBall 0 R) := by
    intro j
    refine subset_closure ⟨F (u j), ?_, (hus j).symm⟩
    rw [mem_closedBall_zero_iff]
    exact hR _ (hψu j) (hinv j).2.2
  obtain ⟨w, -, φ, hφ, hlim⟩ := (hTc.isCompact_closure_image_closedBall R).tendsto_subseq hmem
  have hlim' : Tendsto (fun k => u (φ k + 1)) atTop (𝓝 w) := hlim
  have hlimx : ∀ x, Tendsto (fun k => u (φ k + 1) x) atTop (𝓝 (w x)) := fun x =>
    ((continuous_eval_const x).tendsto w).comp hlim'
  have hwu : ∀ j x, w x ≤ u j x := by
    intro j x
    refine le_of_tendsto (hlimx x) ?_
    filter_upwards [eventually_ge_atTop j] with k hk
    exact hanti x (hk.trans ((hφ.id_le k).trans (Nat.le_succ _)))
  have hψw : ∀ x, ψ x ≤ w x := fun x => ge_of_tendsto' (hlimx x) fun k => hψu (φ k + 1) x
  have h1 : Tendsto (fun k => u (φ k + 1 + 1)) atTop (𝓝 (T (F w))) := by
    have hc : Continuous fun v => T (F v) := T.continuous.comp hFc
    exact (hc.tendsto w).comp hlim'
  have h2 : Tendsto (fun k => u (φ k + 1 + 1)) atTop (𝓝 w) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
      (tendsto_iff_norm_sub_tendsto_zero.1 hlim')
    rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    intro x
    have a1 := hwu (φ k + 1 + 1) x
    have a2 := (hinv (φ k + 1)).2.1 x
    have a3 := ContinuousMap.norm_coe_le_norm (u (φ k + 1) - w) x
    simp only [ContinuousMap.sub_apply, Real.norm_eq_abs] at a3 ⊢
    rw [abs_of_nonneg (by linarith)]
    rw [abs_of_nonneg (by linarith)] at a3
    linarith
  exact ⟨w, hψw, fun x => hu0 ▸ hwu 0 x, tendsto_nhds_unique h1 h2⟩

end ReactionDiffusionLib.LamLou.Internal.Ch05

end
