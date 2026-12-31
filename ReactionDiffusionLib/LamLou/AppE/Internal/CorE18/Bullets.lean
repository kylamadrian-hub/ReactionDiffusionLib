/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.AppE.ThmE_1_7
public import ReactionDiffusionLib.LamLou.AppE.IsLocallyAsymptoticallyStableRelativeTo
import ReactionDiffusionLib.LamLou.AppE.Internal.ThmE17.Convergence
import ReactionDiffusionLib.LamLou.AppE.Internal.CorE18.SqueezeStability
import ReactionDiffusionLib.LamLou.Internal.AppC.ConeOrder

/-!
# The three conditions of Lam–Lou, Corollary E.1.8

Lam–Lou, proof of Corollary E.1.8, in outline: if `S` has no positive fixed point, Theorem E.1.7
gives an orbit connecting `E₁` and `E₂`, and `ω(x) ⊂ {E₁, E₂}` for every `x ∈ C \ {0}`; this is
incompatible with each of the three conditions of the corollary.

Here `I = [E₂, E₁]_K`. If `S` has no fixed points in `I \ {E₀, E₁, E₂}`, Theorem E.1.7 (the
theorem `lamlou_thm_E_1_7`) gives exactly one of the alternatives

1. `Sⁿ(x) → E₁` for every `x ∈ I` with `x₁ ≠ 0`, `x₂ ≠ 0`;
2. `Sⁿ(x) → E₂` for every such `x`.

* First condition: under alternative 1, the points `(t x̂₁, x̂₂) ∈ I`, `0 < t < 1`, lie arbitrarily
  close to `E₂` and their orbits converge to `E₁ ≠ E₂`, so `E₂` is not locally attractive
  relative to `I`; symmetrically under alternative 2 with `(x̂₁, t x̂₂)` and `E₁`.
* Second condition: under alternative 1, `E₁` is locally asymptotically stable relative to `I`
  (`isLocallyAsymptoticallyStableRelativeTo_E₁_of_alternative₁`); under alternative 2, `E₂` is.
  Attraction is alternative 1 together with (H3) on the axes; Lyapunov stability (left implicit
  in the book's proof) follows from the order squeeze `Sⁿ(m) ≤_K Sⁿ(x) ≤_K E₁` for `x ∈ I` near
  `E₁`, `m = (x̂₁/2, x̂₂/2)`, and the compactness in (H1)
  (`isLocallyAsymptoticallyStableRelativeTo_of_squeeze`).

## Main results

All in the namespace `ReactionDiffusionLib.LamLou.AppE.CorE18`:

* `isLocallyAsymptoticallyStableRelativeTo_E₁_of_alternative₁`
* `isLocallyAsymptoticallyStableRelativeTo_E₂_of_alternative₂`
* `false_of_first_condition`
* `false_of_second_condition`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix E, Theorem E.1.7 and Corollary E.1.8.
-/

public section

namespace ReactionDiffusionLib.LamLou.AppE.CorE18

open Set Filter Topology
open scoped Pointwise

variable {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  {P₁ C₁ : Set X₁} {P₂ C₂ : Set X₂} {S : X₁ × X₂ → X₁ × X₂} {xhat₁ : X₁} {xhat₂ : X₂}

/-- `E₁ ∈ I`. -/
theorem E₁_mem_I (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂) :
    (xhat₁, (0 : X₂)) ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0) := by
  rw [ThmE17.mem_I_iff]
  refine ⟨ThmE17.E₁_mem hS, ⟨hS.C₁_subset (interior_subset hS.h3_mem₁), ?_⟩,
    ⟨?_, AppC.zero_mem hS.solid_P₂.1⟩⟩
  · simpa using hS.C₂_subset (interior_subset hS.h3_mem₂)
  · simpa using AppC.zero_mem hS.solid_P₁.1

/-- `E₂ ∈ I`. -/
theorem E₂_mem_I (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂) :
    ((0 : X₁), xhat₂) ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0) := by
  rw [ThmE17.mem_I_iff]
  refine ⟨ThmE17.E₂_mem hS, ⟨AppC.zero_mem hS.solid_P₁.1, ?_⟩,
    ⟨?_, hS.C₂_subset (interior_subset hS.h3_mem₂)⟩⟩
  · simpa using AppC.zero_mem hS.solid_P₂.1
  · simpa using hS.C₁_subset (interior_subset hS.h3_mem₁)

/-- `m = (x̂₁/2, x̂₂/2) ∈ I`. -/
theorem half_mem_I (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂) :
    ((1 / 2 : ℝ) • xhat₁, (1 / 2 : ℝ) • xhat₂) ∈
      orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0) := by
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp₁ : (1 / 2 : ℝ) • xhat₁ ∈ P₁ :=
    AppC.smul_mem hS.solid_P₁.1 hhalf (hS.C₁_subset (interior_subset hS.h3_mem₁))
  have hp₂ : (1 / 2 : ℝ) • xhat₂ ∈ P₂ :=
    AppC.smul_mem hS.solid_P₂.1 hhalf (hS.C₂_subset (interior_subset hS.h3_mem₂))
  have hx₁ : xhat₁ - (1 / 2 : ℝ) • xhat₁ = (1 / 2 : ℝ) • xhat₁ := by module
  have hx₂ : xhat₂ - (1 / 2 : ℝ) • xhat₂ = (1 / 2 : ℝ) • xhat₂ := by module
  rw [ThmE17.mem_I_iff]
  refine ⟨⟨AppC.smul_mem hS.solid_C₁.1 hhalf (interior_subset hS.h3_mem₁),
    AppC.smul_mem hS.solid_C₂.1 hhalf (interior_subset hS.h3_mem₂)⟩, ⟨hp₁, ?_⟩, ⟨?_, hp₂⟩⟩
  · rw [hx₂]; exact hp₂
  · rw [hx₁]; exact hp₁

/-- `m = (x̂₁/2, x̂₂/2)` has nonzero components. -/
theorem half_ne_zero (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂) :
    (1 / 2 : ℝ) • xhat₁ ≠ 0 ∧ (1 / 2 : ℝ) • xhat₂ ≠ 0 :=
  ⟨smul_ne_zero (by norm_num) (ThmE17.xhat₁_ne_zero hS),
    smul_ne_zero (by norm_num) (ThmE17.xhat₂_ne_zero hS)⟩

/-- `S(I)` has compact closure ((H1) at `(x̂₁, x̂₂)`). -/
theorem isCompact_closure_image_I (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂) :
    IsCompact (closure (S '' orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0))) :=
  hS.h1_orderCompact (xhat₁, xhat₂) ⟨interior_subset hS.h3_mem₁, interior_subset hS.h3_mem₂⟩

/-- **Second condition, alternative 1.** If `Sⁿ(x) → E₁` for every `x ∈ I` with `x₁ ≠ 0`,
`x₂ ≠ 0`, then `E₁` is locally asymptotically stable relative to `I`. -/
theorem isLocallyAsymptoticallyStableRelativeTo_E₁_of_alternative₁
    (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hA : ∀ x ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0), x.1 ≠ 0 → x.2 ≠ 0 →
      Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 (xhat₁, (0 : X₂)))) :
    IsLocallyAsymptoticallyStableRelativeTo S
      (orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0)) (xhat₁, (0 : X₂)) := by
  have hmI := half_mem_I hS
  have hm0 := half_ne_zero hS
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hp₁ : (1 / 2 : ℝ) • xhat₁ ∈ interior P₁ :=
    AppC.smul_mem_interior hS.solid_P₁.1 hhalf (interior_mono hS.C₁_subset hS.h3_mem₁)
  have hp₂ : (1 / 2 : ℝ) • xhat₂ ∈ interior P₂ :=
    AppC.smul_mem_interior hS.solid_P₂.1 hhalf (interior_mono hS.C₂_subset hS.h3_mem₂)
  have hev₁ : ∀ᶠ y in 𝓝 ((xhat₁, (0 : X₂)) : X₁ × X₂),
      y.1 - (1 / 2 : ℝ) • xhat₁ ∈ interior P₁ := by
    refine ((continuous_fst.sub continuous_const).continuousAt).eventually_mem
      (isOpen_interior.mem_nhds ?_)
    have hx₁ : xhat₁ - (1 / 2 : ℝ) • xhat₁ = (1 / 2 : ℝ) • xhat₁ := by module
    change xhat₁ - (1 / 2 : ℝ) • xhat₁ ∈ interior P₁
    rw [hx₁]
    exact hp₁
  have hev₂ : ∀ᶠ y in 𝓝 ((xhat₁, (0 : X₂)) : X₁ × X₂),
      (1 / 2 : ℝ) • xhat₂ - y.2 ∈ interior P₂ := by
    refine ((continuous_const.sub continuous_snd).continuousAt).eventually_mem
      (isOpen_interior.mem_nhds ?_)
    simpa using hp₂
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hev₁.and hev₂)
  refine isLocallyAsymptoticallyStableRelativeTo_of_squeeze (isCone_K hS) (ThmE17.mapsTo_I hS)
    (hS.continuousOn.mono fun x hx => hx.1) (isCompact_closure_image_I hS) (E₁_mem_I hS)
    hS.h3_fixed₁ hr (hA _ hmI hm0.1 hm0.2) tendsto_const_nhds fun x hx hxr n => ?_
  have hxm : x - ((1 / 2 : ℝ) • xhat₁, (1 / 2 : ℝ) • xhat₂) ∈ P₁ ×ˢ (-P₂) := by
    obtain ⟨h₁, h₂⟩ := hball (by rwa [dist_eq_norm])
    rw [sub_mem_K_iff]
    exact ⟨interior_subset h₁, interior_subset h₂⟩
  exact ⟨iterate_sub_mem_of_sub_mem hS hmI.1 hx.1 hxm n,
    ((ThmE17.mapsTo_I hS).iterate n hx).2.2⟩

/-- **Second condition, alternative 2.** If `Sⁿ(x) → E₂` for every `x ∈ I` with `x₁ ≠ 0`,
`x₂ ≠ 0`, then `E₂` is locally asymptotically stable relative to `I`. -/
theorem isLocallyAsymptoticallyStableRelativeTo_E₂_of_alternative₂
    (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hB : ∀ x ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0), x.1 ≠ 0 → x.2 ≠ 0 →
      Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 ((0 : X₁), xhat₂))) :
    IsLocallyAsymptoticallyStableRelativeTo S
      (orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0)) ((0 : X₁), xhat₂) := by
  have hmI := half_mem_I hS
  have hm0 := half_ne_zero hS
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hp₁ : (1 / 2 : ℝ) • xhat₁ ∈ interior P₁ :=
    AppC.smul_mem_interior hS.solid_P₁.1 hhalf (interior_mono hS.C₁_subset hS.h3_mem₁)
  have hp₂ : (1 / 2 : ℝ) • xhat₂ ∈ interior P₂ :=
    AppC.smul_mem_interior hS.solid_P₂.1 hhalf (interior_mono hS.C₂_subset hS.h3_mem₂)
  have hev₁ : ∀ᶠ y in 𝓝 (((0 : X₁), xhat₂) : X₁ × X₂),
      (1 / 2 : ℝ) • xhat₁ - y.1 ∈ interior P₁ := by
    refine ((continuous_const.sub continuous_fst).continuousAt).eventually_mem
      (isOpen_interior.mem_nhds ?_)
    simpa using hp₁
  have hev₂ : ∀ᶠ y in 𝓝 (((0 : X₁), xhat₂) : X₁ × X₂),
      y.2 - (1 / 2 : ℝ) • xhat₂ ∈ interior P₂ := by
    refine ((continuous_snd.sub continuous_const).continuousAt).eventually_mem
      (isOpen_interior.mem_nhds ?_)
    have hx₂ : xhat₂ - (1 / 2 : ℝ) • xhat₂ = (1 / 2 : ℝ) • xhat₂ := by module
    change xhat₂ - (1 / 2 : ℝ) • xhat₂ ∈ interior P₂
    rw [hx₂]
    exact hp₂
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hev₁.and hev₂)
  refine isLocallyAsymptoticallyStableRelativeTo_of_squeeze (isCone_K hS) (ThmE17.mapsTo_I hS)
    (hS.continuousOn.mono fun x hx => hx.1) (isCompact_closure_image_I hS) (E₂_mem_I hS)
    hS.h3_fixed₂ hr tendsto_const_nhds (hB _ hmI hm0.1 hm0.2) fun x hx hxr n => ?_
  have hmx : ((1 / 2 : ℝ) • xhat₁, (1 / 2 : ℝ) • xhat₂) - x ∈ P₁ ×ˢ (-P₂) := by
    obtain ⟨h₁, h₂⟩ := hball (by rwa [dist_eq_norm])
    rw [sub_mem_K_iff]
    exact ⟨interior_subset h₁, interior_subset h₂⟩
  exact ⟨((ThmE17.mapsTo_I hS).iterate n hx).2.1,
    iterate_sub_mem_of_sub_mem hS hx.1 hmI.1 hmx n⟩

/-- Every neighbourhood of `E₂` contains a point `(t x̂₁, x̂₂)` of `I` with nonzero components. -/
theorem exists_mem_I_near_E₂ (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂) {δ : ℝ}
    (hδ : 0 < δ) : ∃ x ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0),
      x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ ‖x - ((0 : X₁), xhat₂)‖ < δ := by
  have hT : Tendsto (fun t : ℝ => (t • xhat₁, xhat₂)) (𝓝[>] 0) (𝓝 ((0 : X₁), xhat₂)) := by
    have hc : Continuous fun t : ℝ => (t • xhat₁, xhat₂) :=
      (continuous_id.smul continuous_const).prodMk continuous_const
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖(t • xhat₁, xhat₂) - ((0 : X₁), xhat₂)‖ < δ ∧ t < 1 ∧ 0 < t := by
    refine ((tendsto_iff_norm_sub_tendsto_zero.1 hT).eventually (gt_mem_nhds hδ)).and
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1))
        fun t ht => ⟨ht.2, ht.1⟩)
  obtain ⟨t, hδt, ht1, ht0⟩ := hev.exists
  have hP₁ : xhat₁ ∈ P₁ := hS.C₁_subset (interior_subset hS.h3_mem₁)
  have hx₁ : xhat₁ - t • xhat₁ = (1 - t) • xhat₁ := by module
  refine ⟨(t • xhat₁, xhat₂), ?_, smul_ne_zero ht0.ne' (ThmE17.xhat₁_ne_zero hS),
    ThmE17.xhat₂_ne_zero hS, hδt⟩
  rw [ThmE17.mem_I_iff]
  refine ⟨⟨AppC.smul_mem hS.solid_C₁.1 ht0.le (interior_subset hS.h3_mem₁),
    interior_subset hS.h3_mem₂⟩, ⟨AppC.smul_mem hS.solid_P₁.1 ht0.le hP₁, ?_⟩,
    ⟨?_, hS.C₂_subset (interior_subset hS.h3_mem₂)⟩⟩
  · simpa using AppC.zero_mem hS.solid_P₂.1
  · change xhat₁ - t • xhat₁ ∈ P₁
    rw [hx₁]
    exact AppC.smul_mem hS.solid_P₁.1 (by linarith) hP₁

/-- Every neighbourhood of `E₁` contains a point `(x̂₁, t x̂₂)` of `I` with nonzero components. -/
theorem exists_mem_I_near_E₁ (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂) {δ : ℝ}
    (hδ : 0 < δ) : ∃ x ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0),
      x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ ‖x - (xhat₁, (0 : X₂))‖ < δ := by
  have hT : Tendsto (fun t : ℝ => (xhat₁, t • xhat₂)) (𝓝[>] 0) (𝓝 (xhat₁, (0 : X₂))) := by
    have hc : Continuous fun t : ℝ => (xhat₁, t • xhat₂) :=
      continuous_const.prodMk (continuous_id.smul continuous_const)
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖(xhat₁, t • xhat₂) - (xhat₁, (0 : X₂))‖ < δ ∧ t < 1 ∧ 0 < t := by
    refine ((tendsto_iff_norm_sub_tendsto_zero.1 hT).eventually (gt_mem_nhds hδ)).and
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1))
        fun t ht => ⟨ht.2, ht.1⟩)
  obtain ⟨t, hδt, ht1, ht0⟩ := hev.exists
  have hP₂ : xhat₂ ∈ P₂ := hS.C₂_subset (interior_subset hS.h3_mem₂)
  have hx₂ : xhat₂ - t • xhat₂ = (1 - t) • xhat₂ := by module
  refine ⟨(xhat₁, t • xhat₂), ?_, ThmE17.xhat₁_ne_zero hS,
    smul_ne_zero ht0.ne' (ThmE17.xhat₂_ne_zero hS), hδt⟩
  rw [ThmE17.mem_I_iff]
  refine ⟨⟨interior_subset hS.h3_mem₁,
    AppC.smul_mem hS.solid_C₂.1 ht0.le (interior_subset hS.h3_mem₂)⟩,
    ⟨hS.C₁_subset (interior_subset hS.h3_mem₁), ?_⟩,
    ⟨?_, AppC.smul_mem hS.solid_P₂.1 ht0.le hP₂⟩⟩
  · change xhat₂ - t • xhat₂ ∈ P₂
    rw [hx₂]
    exact AppC.smul_mem hS.solid_P₂.1 (by linarith) hP₂
  · simpa using AppC.zero_mem hS.solid_P₁.1

/-- **First condition of Corollary E.1.8.** If `S` has no fixed points in `I \ {E₀, E₁, E₂}`,
then `E₁` and `E₂` are not both locally asymptotically stable relative to `I`. -/
theorem false_of_first_condition [CompleteSpace X₁] [CompleteSpace X₂]
    (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hfix : ∀ x ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0),
      S x = x → x = 0 ∨ x = (xhat₁, 0) ∨ x = (0, xhat₂))
    (h₁ : IsLocallyAsymptoticallyStableRelativeTo S
      (orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0)) (xhat₁, (0 : X₂)))
    (h₂ : IsLocallyAsymptoticallyStableRelativeTo S
      (orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0)) ((0 : X₁), xhat₂)) : False := by
  have hE : (xhat₁, (0 : X₂)) ≠ ((0 : X₁), xhat₂) := fun h =>
    ThmE17.xhat₁_ne_zero hS (congrArg Prod.fst h)
  rcases ((lamlou_thm_E_1_7 hS).2 hfix).2 with ⟨hA, -⟩ | ⟨hB, -⟩
  · obtain ⟨δ, hδ, hatt⟩ := h₂.2
    obtain ⟨x, hxI, hx1, hx2, hxδ⟩ := exists_mem_I_near_E₂ hS hδ
    exact hE (tendsto_nhds_unique (hA x hxI hx1 hx2) (hatt x hxI hxδ))
  · obtain ⟨δ, hδ, hatt⟩ := h₁.2
    obtain ⟨x, hxI, hx1, hx2, hxδ⟩ := exists_mem_I_near_E₁ hS hδ
    exact hE (tendsto_nhds_unique (hatt x hxI hxδ) (hB x hxI hx1 hx2))

/-- **Second condition of Corollary E.1.8.** If `S` has no fixed points in `I \ {E₀, E₁, E₂}`,
then `E₁` or `E₂` is locally asymptotically stable relative to `I`. -/
theorem false_of_second_condition [CompleteSpace X₁] [CompleteSpace X₂]
    (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hfix : ∀ x ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0),
      S x = x → x = 0 ∨ x = (xhat₁, 0) ∨ x = (0, xhat₂))
    (h₁ : ¬ IsLocallyAsymptoticallyStableRelativeTo S
      (orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0)) (xhat₁, (0 : X₂)))
    (h₂ : ¬ IsLocallyAsymptoticallyStableRelativeTo S
      (orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0)) ((0 : X₁), xhat₂)) : False := by
  rcases ((lamlou_thm_E_1_7 hS).2 hfix).2 with ⟨hA, -⟩ | ⟨hB, -⟩
  · exact h₁ (isLocallyAsymptoticallyStableRelativeTo_E₁_of_alternative₁ hS hA)
  · exact h₂ (isLocallyAsymptoticallyStableRelativeTo_E₂_of_alternative₂ hS hB)

end ReactionDiffusionLib.LamLou.AppE.CorE18

end
