/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.AppE.IsLocallyAsymptoticallyStableRelativeTo
public import ReactionDiffusionLib.LamLou.Internal.AppC.ConeOrder

/-!
# Local asymptotic stability from an order squeeze

A criterion for `IsLocallyAsymptoticallyStableRelativeTo S D p` (Lam–Lou, Appendix E.1:
Lyapunov stable and locally attractive within `D`) for a map `S` whose iterates are squeezed in
the order of a cone `K` (Definition B.2.1(1)). Suppose that

* `S` maps `D` into itself, is continuous on `D`, and `S(D)` has compact closure;
* `p ∈ D` is a fixed point;
* there are sequences `aₙ → p`, `bₙ → p` such that `aₙ ≤_K Sⁿ(x) ≤_K bₙ` for all `n` and all
  `x ∈ D` with `‖x − p‖ < r`.

Then `p` is locally asymptotically stable relative to `D`. No normality of `K` is used: the
iterates `Sⁿ(x)`, `n ≥ 1`, lie in the compact set `closure (S(D))`, and every limit of
`S^{nₖ}(xₖ)` with `nₖ → ∞` is squeezed to `p` because `K` is closed and `K ∩ (−K) = {0}`. This
gives `Sⁿ(x) → p` uniformly for `‖x − p‖ < r`; the finitely many remaining iterates are handled
by continuity of `Sⁿ` at `p`.

In Lam–Lou, Corollary E.1.8, the criterion is applied at `E₁` (resp. `E₂`) under alternative 1
(resp. 2) of Theorem E.1.7, with `D = I = [E₂, E₁]_K` and `K = X₁⁺ × (−X₂⁺)`.

## Main results

* `ReactionDiffusionLib.LamLou.AppE.CorE18.exists_forall_ge_norm_iterate_sub_lt`
* `ReactionDiffusionLib.LamLou.AppE.CorE18.isLocallyAsymptoticallyStableRelativeTo_of_squeeze`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Definition B.2.1 and Appendix E, Corollary E.1.8.
-/

public section

namespace ReactionDiffusionLib.LamLou.AppE.CorE18

open Set Filter Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K D : Set X} {S : X → X}
  {p : X} {a b : ℕ → X} {r : ℝ}

/-- **Uniform convergence under an order squeeze.** If `aₙ ≤_K Sⁿ(x) ≤_K bₙ` for all `n` and all
`x ∈ D` with `‖x − p‖ < r`, `aₙ, bₙ → p` and `S(D) ⊆ D` has compact closure, then
`Sⁿ(x) → p` uniformly in these `x`. -/
theorem exists_forall_ge_norm_iterate_sub_lt (hK : IsCone K) (hmaps : MapsTo S D D)
    (hcpt : IsCompact (closure (S '' D))) (ha : Tendsto a atTop (𝓝 p))
    (hb : Tendsto b atTop (𝓝 p))
    (hsq : ∀ x ∈ D, ‖x - p‖ < r → ∀ n, S^[n] x - a n ∈ K ∧ b n - S^[n] x ∈ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ x ∈ D, ‖x - p‖ < r → ∀ n, N ≤ n → ‖S^[n] x - p‖ < ε := by
  by_contra h
  push Not at h
  choose x hxD hxr n hn hxε using h
  set z : ℕ → X := fun k => S^[n (k + 1)] (x (k + 1)) with hz
  have hzs : ∀ k, z k ∈ closure (S '' D) := by
    intro k
    apply subset_closure
    obtain ⟨m, hm⟩ : ∃ m, n (k + 1) = m + 1 := ⟨n (k + 1) - 1, by have := hn (k + 1); omega⟩
    refine ⟨S^[m] (x (k + 1)), hmaps.iterate m (hxD (k + 1)), ?_⟩
    simp only [hz, hm, Function.iterate_succ_apply']
  obtain ⟨w, -, φ, hφ, hw⟩ := hcpt.tendsto_subseq hzs
  have hnφ : Tendsto (fun k => n (φ k + 1)) atTop atTop :=
    tendsto_atTop_mono (fun k => (hφ.id_le k).trans ((Nat.le_succ _).trans (hn _))) tendsto_id
  have h1 : w - p ∈ K := AppC.sub_mem_of_tendsto hK (ha.comp hnφ) hw
    (fun k => (hsq _ (hxD _) (hxr _) _).1)
  have h2 : p - w ∈ K := AppC.sub_mem_of_tendsto hK hw (hb.comp hnφ)
    (fun k => (hsq _ (hxD _) (hxr _) _).2)
  have hwp : w = p := sub_eq_zero.1 (AppC.eq_zero_of_neg_mem hK h1 (by rwa [neg_sub]))
  have hlim : Tendsto (fun k => ‖z (φ k) - p‖) atTop (𝓝 ‖w - p‖) :=
    (hw.sub tendsto_const_nhds).norm
  have hle : ε ≤ ‖w - p‖ := ge_of_tendsto hlim (Eventually.of_forall fun k => hxε _)
  rw [hwp, sub_self, norm_zero] at hle
  linarith

/-- **Local asymptotic stability from an order squeeze.** Let `S` map `D` into itself, be
continuous on `D`, with `S(D)` of compact closure, and let `p ∈ D` be a fixed point. If
`aₙ ≤_K Sⁿ(x) ≤_K bₙ` for all `n` and all `x ∈ D` with `‖x − p‖ < r`, where `r > 0` and
`aₙ, bₙ → p`, then `p` is locally asymptotically stable relative to `D`. -/
theorem isLocallyAsymptoticallyStableRelativeTo_of_squeeze (hK : IsCone K)
    (hmaps : MapsTo S D D) (hcont : ContinuousOn S D) (hcpt : IsCompact (closure (S '' D)))
    (hpD : p ∈ D) (hfix : S p = p) (hr : 0 < r) (ha : Tendsto a atTop (𝓝 p))
    (hb : Tendsto b atTop (𝓝 p))
    (hsq : ∀ x ∈ D, ‖x - p‖ < r → ∀ n, S^[n] x - a n ∈ K ∧ b n - S^[n] x ∈ K) :
    IsLocallyAsymptoticallyStableRelativeTo S D p := by
  have hU : ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ x ∈ D, ‖x - p‖ < r → ∀ n, N ≤ n → ‖S^[n] x - p‖ < ε :=
    fun ε hε => exists_forall_ge_norm_iterate_sub_lt hK hmaps hcpt ha hb hsq hε
  refine ⟨fun ε hε => ?_, r, hr, fun x hxD hxr => ?_⟩
  · obtain ⟨N, hN⟩ := hU ε hε
    have hev : ∀ᶠ y in 𝓝[D] p, ∀ n ∈ Finset.range N, ‖S^[n] y - p‖ < ε := by
      rw [eventually_all_finset]
      intro n _
      have hc : Tendsto (S^[n]) (𝓝[D] p) (𝓝 p) := by
        have := (hcont.iterate hmaps n p hpD).tendsto
        rwa [Function.iterate_fixed hfix] at this
      filter_upwards [Metric.tendsto_nhds.1 hc ε hε] with y hy
      rwa [dist_eq_norm] at hy
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hδ'⟩ := hev
    refine ⟨min δ r, lt_min hδ hr, fun y hyD hy n => ?_⟩
    rcases lt_or_ge n N with hn | hn
    · exact hδ' (by rw [dist_eq_norm]; exact hy.trans_le (min_le_left _ _)) hyD n
        (Finset.mem_range.2 hn)
    · exact hN y hyD (hy.trans_le (min_le_right _ _)) n hn
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hU ε hε
    exact ⟨N, fun n hn => by rw [dist_eq_norm]; exact hN x hxD hxr n hn⟩

end ReactionDiffusionLib.LamLou.AppE.CorE18

end
