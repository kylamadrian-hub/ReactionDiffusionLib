/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.DancerHess.MonotoneIteration
public import ReactionDiffusionLib.LamLou.Internal.FixedPointIndex.Basic

/-!
# The index step of the Dancer–Hess lemma (Lam–Lou, Lemma D.1.3, Steps 1–3)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
Appendix D, Lemma D.1.3 (pp. 283–285):

Lemma D.1.3 (existence of a connecting orbit), in the book: let `S : C → C` be continuous and
strictly monotone, with isolated fixed points `u₁ <_K u₂`, and put
`Ĩ := [u₁, u₂]_K = {x ∈ C : u₁ ≤_K x ≤_K u₂}`. Assume that `S(Ĩ)` has compact closure in `Ĩ`
and that there is a finite (possibly empty) set `Θ ⊂ Ĩ \ {u₁, u₂}` of fixed points, each
`θ ∈ Θ` satisfying
(i) `Sⁿ(x) ↛ θ` as `n → ∞` for every `x ∈ Ĩ` with `x <_K θ` or `x >_K θ`;
(ii) `θ` is an isolated fixed point of `S` and `i(S, B_δ(θ), Ĩ) = 0` for all small `δ > 0`.
Then (a), (b) or (c) holds:
(a) `S` has a fixed point in `Ĩ \ ({u₁, u₂} ∪ Θ)`;
(b) some entire orbit `{zₙ}_{n ∈ ℤ}` of `S` goes from `u₁` to `u₂`:
`u₁ <_K zₙ <_K zₙ₊₁ <_K u₂` for `n ∈ ℤ`, `lim_{n→∞} zₙ = u₂`, `lim_{n→−∞} zₙ = u₁`;
(c) some entire orbit `{yₙ}_{n ∈ ℤ}` of `S` goes from `u₂` to `u₁`:
`u₁ <_K yₙ₊₁ <_K yₙ <_K u₂` for `n ∈ ℤ`, `lim_{n→∞} yₙ = u₁`, `lim_{n→−∞} yₙ = u₂`.

This file proves Steps 1–3 of the book's proof for a finite set `Θ`, and the lemma itself
(`lem_D_1_3_of_step4`) relative to one explicitly stated remaining statement,
`ConnectingOrbitStep4` (Step 4: construction of the entire orbit, decreasing case). The
increasing case (b) is the decreasing case for the reversed cone `−K`, with `u₁` and `u₂`
exchanged (`IsDecreasingConnectingOrbit.increasing_of_neg`), so a single remaining statement
suffices.

## Encoding

* Order, cones and intervals as in `MonotoneIteration` (Lemma D.1.2): `IsCone K`,
  `orderInterval K C u₁ u₂` for `Ĩ`, `IsStrictlyMonotoneOn K C S`. `C` is convex (setting of
  Definition D.1.1); completeness of `X` is not used.
* The index `i(S, U, Ĩ)` is `FixedPointIndex.index S U Ĩ` (Appendix A, through PaperLib's
  `Dynamics.anrFixedPointIndex`), and `B_δ(a) = {x ∈ Ĩ : ‖x − a‖ < δ}` is `Ĩ ∩ ball a δ`.
* "`S(Ĩ)` has compact closure in `Ĩ`": `IsCompact (closure (S '' Ĩ))` and
  `closure (S '' Ĩ) ⊆ Ĩ` (closure in `X`), as in the core forms of Lemma D.1.2.
* "isolated fixed point": `IsIsolatedFixedPointIn S Ĩ a` (fixed, and no other fixed point of `S`
  in `Ĩ` within some positive distance). Isolation relative to `Ĩ` is the weaker of the two
  readings (relative to `Ĩ` or to `C`).
* "for all small `δ > 0`" in (ii): `∃ δ₀ > 0, ∀ δ ∈ (0, δ₀)`; "for each `ε > 0` sufficiently
  small" in Step 2: `∀ᶠ ε in 𝓝[>] 0`.
* Entire orbits: `z : ℤ → X` with `S (z n) = z (n + 1)` and `z n ∈ Ĩ`
  (`IsIncreasingConnectingOrbit`, `IsDecreasingConnectingOrbit`).

## Transcription points

* (ii) prints `B_δ(E₀)`; the ball is `B_δ(θ)` (as in Lemma D.2.1(ii)).
* The proof is written for `Θ = {θ}` ("The general case follows by a similar argument"); here
  `Θ` is an arbitrary finite set, handled by finite additivity of the index.
* Step 1, second part, excludes only `u₁, u₂`; as in the first part `v` must not be a fixed point
  (here: `S v ≠ v`, which holds when `v ∉ {u₁, u₂} ∪ Θ` and (a) fails).
* Step 1 uses only `w ≤_K u₂`, `w ≠ u₂` and `S w ≠ w`.
* Step 2 identifies `∂_Ĩ B_ε(a)` with `{x ∈ Ĩ : ‖x − a‖ = ε}`; only the inclusion of the relative
  boundary in this sphere is used (`norm_sub_eq_of_mem_relBoundary`). "Closures of the balls
  disjoint" is used only through disjointness of the balls (`2ε ≤ ‖a − b‖`).
* Steps 1–3 use neither the monotonicity of `S`, nor the isolation hypotheses, nor
  `S(C) ⊆ C`: if (a) fails, the fixed points of `S` in `Ĩ` form the finite set `{u₁, u₂} ∪ Θ`.
  The index hypothesis (ii) is meaningful because `θ` is isolated: for small `δ`, `S` has no
  fixed point on `∂_Ĩ B_δ(θ)` and the triple `(S, B_δ(θ), Ĩ)` is admissible
  (`admissible_inter_ball`).
* `S : C → C` (`MapsTo S C C`) is not assumed in `lem_D_1_3_of_step4`: the proof uses only that
  `S` maps `Ĩ` into `closure (S(Ĩ)) ⊆ Ĩ` (weaker hypotheses, stronger statement).
* The last line of the proof cites "the hypothesis (iii)"; the hypothesis meant is (i). It is
  used in Step 4 (`ConnectingOrbitStep4`).

## Main definitions

* `ReactionDiffusionLib.LamLou.DancerHess.IsIsolatedFixedPointIn`
* `ReactionDiffusionLib.LamLou.DancerHess.IsIncreasingConnectingOrbit`
* `ReactionDiffusionLib.LamLou.DancerHess.IsDecreasingConnectingOrbit`
* `ReactionDiffusionLib.LamLou.DancerHess.ConnectingOrbitStep4` (the remaining Step 4)

## Main results

* `ReactionDiffusionLib.LamLou.DancerHess.strictSuper_of_affine_fixed` (Step 1)
* `ReactionDiffusionLib.LamLou.DancerHess.strictSub_of_affine_fixed` (Step 1)
* `ReactionDiffusionLib.LamLou.DancerHess.admissible_inter_ball`
* `ReactionDiffusionLib.LamLou.DancerHess.index_inter_ball_eq_one`
* `ReactionDiffusionLib.LamLou.DancerHess.affine_fixed_on_sphere_of_index` (Step 2, fixed `ε`)
* `ReactionDiffusionLib.LamLou.DancerHess.eventually_affine_fixed_on_sphere` (Step 2)
* `ReactionDiffusionLib.LamLou.DancerHess.exists_strictSuper_near_or_strictSub_near` (Step 3)
* `ReactionDiffusionLib.LamLou.DancerHess.lem_D_1_3_of_step4`
* `ReactionDiffusionLib.LamLou.DancerHess.exists_strictSuper_near_or_strictSub_near_nonvacuous`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix D, Lemma D.1.3 and its proof; Appendix A, Theorem A.2.4.
-/

public section

universe u

namespace ReactionDiffusionLib.LamLou.DancerHess

open Set Filter Topology Metric FixedPointIndex
open scoped Pointwise

section Order

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K C : Set X}

/-! ### Order intervals and the reversed cone -/

/-- An order interval of a convex set for a convex cone is convex. -/
theorem convex_orderInterval (hK : Convex ℝ K) (hC : Convex ℝ C) (x y : X) :
    Convex ℝ (orderInterval K C x y) := by
  intro a ha b hb s t hs ht hst
  obtain rfl : t = 1 - s := by linarith
  refine ⟨hC ha.1 hb.1 hs ht hst, ?_, ?_⟩
  · have h : s • a + (1 - s) • b - x = s • (a - x) + (1 - s) • (b - x) := by module
    rw [h]
    exact hK ha.2.1 hb.2.1 hs ht hst
  · have h : y - (s • a + (1 - s) • b) = s • (y - a) + (1 - s) • (y - b) := by module
    rw [h]
    exact hK ha.2.2 hb.2.2 hs ht hst

omit [NormedSpace ℝ X] in
/-- The order interval `[y, x]` for the reversed cone `−K` is the order interval `[x, y]`
for `K`. -/
theorem orderInterval_neg (x y : X) : orderInterval (-K) C y x = orderInterval K C x y := by
  ext z
  simp only [mem_orderInterval_iff, Set.mem_neg, neg_sub]
  tauto

omit [NormedSpace ℝ X] in
/-- `b <_{−K} a` if and only if `a <_K b`. -/
theorem sub_mem_neg_diff_zero_iff {a b : X} : a - b ∈ (-K) \ {0} ↔ b - a ∈ K \ {0} := by
  rw [Set.mem_sdiff, Set.mem_sdiff, Set.mem_neg, neg_sub, mem_singleton_iff, mem_singleton_iff,
    sub_eq_zero, sub_eq_zero, eq_comm]

omit [NormedSpace ℝ X] in
/-- A strictly monotone map for `K` is strictly monotone for `−K`. -/
theorem IsStrictlyMonotoneOn.neg {S : X → X} (hS : IsStrictlyMonotoneOn K C S) :
    IsStrictlyMonotoneOn (-K) C S := by
  intro x hx y hy hxy
  rw [sub_mem_neg_diff_zero_iff] at hxy ⊢
  exact hS y hy x hx hxy

/-- The reversed cone `−K` of a cone is a cone. -/
theorem isCone_neg_of_isCone (hK : IsCone K) : IsCone (-K) := by
  refine ⟨⟨(AppC.isClosed hK).neg, hK.1.2.neg⟩, ?_, ?_⟩
  · rintro μ hμ _ ⟨x, hx, rfl⟩
    rw [Set.mem_neg, ← smul_neg]
    exact AppC.smul_mem hK hμ hx
  · ext x
    simp only [mem_inter_iff, Set.mem_neg, neg_neg, mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact AppC.eq_zero_of_neg_mem hK h2 h1
    · rintro rfl
      simpa using AppC.zero_mem hK

/-! ### Step 1 -/

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- The algebra of Step 1: if `w = τ f(w) + (1 − τ) u` with `τ > 0`, then
`w − f(w) = ((1 − τ)/τ) (u − w)`. -/
theorem sub_eq_smul_of_affine_fixed {Y : Type*} [AddCommGroup Y] [Module ℝ Y] {f : Y → Y}
    {u w : Y} {τ : ℝ} (hτ : 0 < τ) (hfix : τ • f w + (1 - τ) • u = w) :
    w - f w = ((1 - τ) / τ) • (u - w) := by
  have key : τ • (w - f w) = (1 - τ) • (u - w) := by
    linear_combination (norm := module) -hfix
  rw [div_eq_inv_mul, mul_smul, ← key, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul]

/-- **Lam–Lou, Lemma D.1.3, proof, Step 1 (first part).** "If `S_λ(w) = w` for some
`λ ∈ [0, 1]` and `w ∈ Ĩ \ {u₁, u₂, θ}`, then `w` is a strict superequilibrium", where
`S_λ(x) = λS(x) + (1 − λ)u₂`. Only `w ≤_K u₂`, `w ≠ u₂` and `S(w) ≠ w` are used. -/
theorem strictSuper_of_affine_fixed (hK : IsCone K) {S : X → X} {u₂ w : X} {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hw : u₂ - w ∈ K) (hwu : w ≠ u₂) (hSw : S w ≠ w)
    (hfix : τ • S w + (1 - τ) • u₂ = w) : w - S w ∈ K \ {0} := by
  have hτ0 : 0 < τ := by
    refine lt_of_le_of_ne hτ.1 fun h => hwu ?_
    rw [← hfix, ← h]
    simp
  refine ⟨?_, fun h => hSw (sub_eq_zero.mp h).symm⟩
  rw [sub_eq_smul_of_affine_fixed hτ0 hfix]
  exact AppC.smul_mem hK (div_nonneg (sub_nonneg.mpr hτ.2) hτ0.le) hw

/-- **Lam–Lou, Lemma D.1.3, proof, Step 1 (second part).** If `S̃_λ(v) = v` for some
`λ ∈ [0, 1]`, where `S̃_λ(x) = λS(x) + (1 − λ)u₁`, and `u₁ ≤_K v`, `v ≠ u₁`, `S(v) ≠ v`, then
`v` is a strict subequilibrium. -/
theorem strictSub_of_affine_fixed (hK : IsCone K) {S : X → X} {u₁ v : X} {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hv : v - u₁ ∈ K) (hvu : v ≠ u₁) (hSv : S v ≠ v)
    (hfix : τ • S v + (1 - τ) • u₁ = v) : S v - v ∈ K \ {0} := by
  have hτ0 : 0 < τ := by
    refine lt_of_le_of_ne hτ.1 fun h => hvu ?_
    rw [← hfix, ← h]
    simp
  refine ⟨?_, fun h => hSv (sub_eq_zero.mp h)⟩
  rw [← neg_sub, sub_eq_smul_of_affine_fixed hτ0 hfix, ← smul_neg, neg_sub]
  exact AppC.smul_mem hK (div_nonneg (sub_nonneg.mpr hτ.2) hτ0.le) hv

end Order

/-! ### Relative balls -/

section Ball

variable {X : Type*} [NormedAddCommGroup X]

/-- A point of the relative boundary of `B_ε(a) = I ∩ ball a ε` in `I` lies on the sphere
`‖x − a‖ = ε`. -/
theorem norm_sub_eq_of_mem_relBoundary {I : Set X} {a x : X} {ε : ℝ}
    (hx : x ∈ I ∩ closure (I ∩ ball a ε)) (hxU : x ∉ I ∩ ball a ε) : ‖x - a‖ = ε := by
  have h1 : x ∈ closedBall a ε :=
    closure_ball_subset_closedBall (closure_mono inter_subset_right hx.2)
  rw [mem_closedBall, dist_eq_norm] at h1
  refine le_antisymm h1 (not_lt.mp fun h => hxU ⟨hx.1, ?_⟩)
  rwa [mem_ball, dist_eq_norm]

/-- A continuous map of `I` into a compact subset of `I` without fixed points on the sphere
`‖x − a‖ = ε` is admissible on `B_ε(a) = I ∩ ball a ε`. -/
theorem admissible_inter_ball {f : X → X} {I L : Set X} (hfc : ContinuousOn f I)
    (hL : IsCompact L) (hLI : L ⊆ I) (hfL : MapsTo f I L) {a : X} {ε : ℝ}
    (hb : ∀ x ∈ I, ‖x - a‖ = ε → f x ≠ x) : Admissible f (I ∩ ball a ε) I :=
  Admissible.of_selfMap (isRelOpen_inter isOpen_ball) hfc hL hLI hfL fun x hx hxU =>
    hb x hx.1 (norm_sub_eq_of_mem_relBoundary hx hxU)

variable [NormedSpace ℝ X]

/-- The index computation of Step 2 of the proof of Lemma D.1.3: if `a ∈ I`, `ε > 0` and
`τ f(x) + (1 − τ) a ≠ x` for `τ ∈ [0, 1]` and `‖x − a‖ = ε`, then `i(f, B_ε(a), I) = 1`
(homotopy invariance and normalization). -/
theorem index_inter_ball_eq_one {f : X → X} {I L : Set X} (hI : Convex ℝ I)
    (hfc : ContinuousOn f I) (hL : IsCompact L) (hLI : L ⊆ I) (hfL : MapsTo f I L) {a : X}
    (ha : a ∈ I) {ε : ℝ} (hε : 0 < ε)
    (hb : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ I, ‖x - a‖ = ε → τ • f x + (1 - τ) • a ≠ x) :
    index f (I ∩ ball a ε) I = 1 := by
  have hb' : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ I ∩ closure (I ∩ ball a ε), x ∉ I ∩ ball a ε →
      τ • f x + (1 - τ) • a ≠ x := fun τ hτ x hx hxU =>
    hb τ hτ x hx.1 (norm_sub_eq_of_mem_relBoundary hx hxU)
  have hf : Admissible f (I ∩ ball a ε) I :=
    admissible_inter_ball hfc hL hLI hfL fun x hx hxa => by
      simpa using hb 1 ⟨zero_le_one, le_rfl⟩ x hx hxa
  exact index_eq_one_of_affine_const hI hf ⟨ha, mem_ball_self hε⟩ hb'

end Ball

/-! ### Step 2 -/

section Step2

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [DecidableEq X] {K C : Set X}
  {S : X → X}

/-- **Lam–Lou, Lemma D.1.3, proof, Step 2, for a fixed radius `ε`.** Suppose that every fixed
point of `S` in `Ĩ = [u₁, u₂]` lies in `{u₁, u₂} ∪ Θ`, that the balls of radius `ε` around these
points are pairwise disjoint, and that `i(S, B_ε(θ), Ĩ) = 0` for `θ ∈ Θ`. Then
(i') `S_λ(w) = w` for some `λ ∈ [0, 1]` and `w ∈ Ĩ` with `‖w − u₂‖ = ε`, or
(ii') `S̃_λ(v) = v` for some `λ ∈ [0, 1]` and `v ∈ Ĩ` with `‖v − u₁‖ = ε`.

Otherwise `i(S, B_ε(u₁), Ĩ) = i(S, B_ε(u₂), Ĩ) = 1` and additivity gives
`1 = i(S, Ĩ, Ĩ) = 1 + 1 + 0`. -/
theorem affine_fixed_on_sphere_of_index (hK : IsCone K) (hC : Convex ℝ C) {u₁ u₂ : X}
    (hu₁ : u₁ ∈ C) (hu₂ : u₂ ∈ C) (h₁₂ : u₂ - u₁ ∈ K)
    (hcont : ContinuousOn S (orderInterval K C u₁ u₂))
    (hc : IsCompact (closure (S '' orderInterval K C u₁ u₂)))
    (hcl : closure (S '' orderInterval K C u₁ u₂) ⊆ orderInterval K C u₁ u₂)
    {Θ : Finset X} (hu₁Θ : u₁ ∉ insert u₂ Θ) (hu₂Θ : u₂ ∉ Θ)
    (hfix : ∀ x ∈ orderInterval K C u₁ u₂, S x = x → x ∈ insert u₁ (insert u₂ Θ))
    {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ a ∈ insert u₁ (insert u₂ Θ), ∀ b ∈ insert u₁ (insert u₂ Θ), a ≠ b →
      2 * ε ≤ ‖a - b‖)
    (hΘ : ∀ θ ∈ Θ,
      index S (orderInterval K C u₁ u₂ ∩ ball θ ε) (orderInterval K C u₁ u₂) = 0) :
    (∃ τ ∈ Icc (0 : ℝ) 1, ∃ w ∈ orderInterval K C u₁ u₂, ‖w - u₂‖ = ε ∧
      τ • S w + (1 - τ) • u₂ = w) ∨
    (∃ τ ∈ Icc (0 : ℝ) 1, ∃ v ∈ orderInterval K C u₁ u₂, ‖v - u₁‖ = ε ∧
      τ • S v + (1 - τ) • u₁ = v) := by
  set I := orderInterval K C u₁ u₂ with hIdef
  have hIc : Convex ℝ I := convex_orderInterval hK.1.2 hC u₁ u₂
  have hu₁I : u₁ ∈ I := ⟨hu₁, by simpa using AppC.zero_mem hK, h₁₂⟩
  have hu₂I : u₂ ∈ I := ⟨hu₂, h₁₂, by simpa using AppC.zero_mem hK⟩
  have hSL : MapsTo S I (closure (S '' I)) := fun x hx => subset_closure (mem_image_of_mem S hx)
  by_contra hcon
  push Not at hcon
  obtain ⟨h₂, h₁⟩ := hcon
  have hi₂ : index S (I ∩ ball u₂ ε) I = 1 :=
    index_inter_ball_eq_one hIc hcont hc hcl hSL hu₂I hε h₂
  have hi₁ : index S (I ∩ ball u₁ ε) I = 1 :=
    index_inter_ball_eq_one hIc hcont hc hcl hSL hu₁I hε h₁
  have hiI : index S I I = 1 := index_self_eq_one hIc ⟨u₁, hu₁I⟩ hcont hc hcl hSL
  have hadm : Admissible S I I :=
    Admissible.of_selfMap (isRelOpen_self I) hcont hc hcl hSL fun x hx hxI => (hxI hx.1).elim
  have hsum := index_eq_sum (insert u₁ (insert u₂ Θ)) (V := fun a => I ∩ ball a ε) hIc hadm
    (fun a _ => isRelOpen_inter isOpen_ball) (fun a _ => inter_subset_left)
    (fun a ha b hb hab => by
      change Disjoint (I ∩ ball a ε) (I ∩ ball b ε)
      refine (ball_disjoint_ball ?_).mono inter_subset_right inter_subset_right
      rw [dist_eq_norm]
      linarith [hsep a ha b hb hab])
    (fun x hx hSx => ⟨x, hfix x hx hSx, hx, mem_ball_self hε⟩)
  rw [Finset.sum_insert hu₁Θ, Finset.sum_insert hu₂Θ, Finset.sum_eq_zero hΘ, hi₁, hi₂,
    hiI] at hsum
  omega

omit [NormedSpace ℝ X] [DecidableEq X] in
/-- For a finite set `s`, the balls of radius `ε` around the points of `s` are pairwise
disjoint for all small `ε > 0`. -/
theorem eventually_two_mul_le_norm_sub (s : Finset X) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a ∈ s, ∀ b ∈ s, a ≠ b → 2 * ε ≤ ‖a - b‖ := by
  refine (eventually_all_finset s).2 fun a _ => (eventually_all_finset s).2 fun b _ => ?_
  by_cases hab : a = b
  · exact Eventually.of_forall fun _ h => (h hab).elim
  · have hpos : 0 < ‖a - b‖ / 2 := by
      have := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
      positivity
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hpos)] with ε hε _
    have : ε < ‖a - b‖ / 2 := hε
    linarith

/-- **Lam–Lou, Lemma D.1.3, proof, Step 2.** For every sufficiently small `ε > 0`, (i') some
`λ ∈ [0, 1]` and `w ∈ ∂B_ε(u₂)` satisfy `S_λ(w) = w`, or (ii') some `λ ∈ [0, 1]` and
`v ∈ ∂B_ε(u₁)` satisfy `S̃_λ(v) = v`.
Here the standing assumption of the proof (no fixed point of `S` in `Ĩ` outside
`{u₁, u₂} ∪ Θ`) is `hfix`, and the index part of hypothesis (ii) is `hΘ`. The conclusion also
records the separation of the balls used in Step 3. -/
theorem eventually_affine_fixed_on_sphere (hK : IsCone K) (hC : Convex ℝ C) {u₁ u₂ : X}
    (hu₁ : u₁ ∈ C) (hu₂ : u₂ ∈ C) (h₁₂ : u₂ - u₁ ∈ K)
    (hcont : ContinuousOn S (orderInterval K C u₁ u₂))
    (hc : IsCompact (closure (S '' orderInterval K C u₁ u₂)))
    (hcl : closure (S '' orderInterval K C u₁ u₂) ⊆ orderInterval K C u₁ u₂)
    {Θ : Finset X} (hu₁Θ : u₁ ∉ insert u₂ Θ) (hu₂Θ : u₂ ∉ Θ)
    (hfix : ∀ x ∈ orderInterval K C u₁ u₂, S x = x → x ∈ insert u₁ (insert u₂ Θ))
    (hΘ : ∀ θ ∈ Θ, ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
      index S (orderInterval K C u₁ u₂ ∩ ball θ δ) (orderInterval K C u₁ u₂) = 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧
      (∀ a ∈ insert u₁ (insert u₂ Θ), ∀ b ∈ insert u₁ (insert u₂ Θ), a ≠ b →
        2 * ε ≤ ‖a - b‖) ∧
      ((∃ τ ∈ Icc (0 : ℝ) 1, ∃ w ∈ orderInterval K C u₁ u₂, ‖w - u₂‖ = ε ∧
        τ • S w + (1 - τ) • u₂ = w) ∨
      (∃ τ ∈ Icc (0 : ℝ) 1, ∃ v ∈ orderInterval K C u₁ u₂, ‖v - u₁‖ = ε ∧
        τ • S v + (1 - τ) • u₁ = v)) := by
  have hidx : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ θ ∈ Θ,
      index S (orderInterval K C u₁ u₂ ∩ ball θ ε) (orderInterval K C u₁ u₂) = 0 := by
    refine (eventually_all_finset Θ).2 fun θ hθ => ?_
    obtain ⟨δ₀, hδ₀, h⟩ := hΘ θ hθ
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ₀)] with ε h0 h1
    exact h ε h0 h1
  filter_upwards [self_mem_nhdsWithin, eventually_two_mul_le_norm_sub (insert u₁ (insert u₂ Θ)),
    hidx] with ε hε hsep hΘε
  exact ⟨hε, hsep, affine_fixed_on_sphere_of_index hK hC hu₁ hu₂ h₁₂ hcont hc hcl hu₁Θ hu₂Θ
    hfix hε hsep hΘε⟩

/-! ### Step 3 -/

/-- **Lam–Lou, Lemma D.1.3, proof, Step 3.** For a sequence `εₙ → 0`, one of the two
alternatives of Step 2 holds for infinitely many `εₙ`. In the first case there are
strict superequilibria `w ∈ Ĩ \ {u₂}` arbitrarily close to `u₂`; in the second, strict
subequilibria `v ∈ Ĩ \ {u₁}` arbitrarily close to `u₁` (Step 1). This is the input of Step 4. -/
theorem exists_strictSuper_near_or_strictSub_near (hK : IsCone K) (hC : Convex ℝ C)
    {u₁ u₂ : X} (hu₁ : u₁ ∈ C) (hu₂ : u₂ ∈ C) (h₁₂ : u₂ - u₁ ∈ K)
    (hcont : ContinuousOn S (orderInterval K C u₁ u₂))
    (hc : IsCompact (closure (S '' orderInterval K C u₁ u₂)))
    (hcl : closure (S '' orderInterval K C u₁ u₂) ⊆ orderInterval K C u₁ u₂)
    {Θ : Finset X} (hu₁Θ : u₁ ∉ insert u₂ Θ) (hu₂Θ : u₂ ∉ Θ)
    (hfix : ∀ x ∈ orderInterval K C u₁ u₂, S x = x → x ∈ insert u₁ (insert u₂ Θ))
    (hΘ : ∀ θ ∈ Θ, ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
      index S (orderInterval K C u₁ u₂ ∩ ball θ δ) (orderInterval K C u₁ u₂) = 0) :
    (∀ δ > 0, ∃ w ∈ orderInterval K C u₁ u₂, w ≠ u₂ ∧ ‖w - u₂‖ < δ ∧ w - S w ∈ K \ {0}) ∨
    (∀ δ > 0, ∃ v ∈ orderInterval K C u₁ u₂, v ≠ u₁ ∧ ‖v - u₁‖ < δ ∧ S v - v ∈ K \ {0}) := by
  set I := orderInterval K C u₁ u₂ with hIdef
  set s := insert u₁ (insert u₂ Θ) with hsdef
  have hev := eventually_affine_fixed_on_sphere hK hC hu₁ hu₂ h₁₂ hcont hc hcl hu₁Θ hu₂Θ hfix hΘ
  have hu₁s : u₁ ∈ s := Finset.mem_insert_self _ _
  have hu₂s : u₂ ∈ s := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hsmall : ∀ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < δ := fun δ hδ =>
    nhdsWithin_le_nhds (Iio_mem_nhds hδ)
  by_cases hA : ∃ᶠ ε in 𝓝[>] (0 : ℝ), ∃ τ ∈ Icc (0 : ℝ) 1, ∃ w ∈ I, ‖w - u₂‖ = ε ∧
      τ • S w + (1 - τ) • u₂ = w
  · left
    intro δ hδ
    obtain ⟨ε, ⟨τ, hτ, w, hwI, hnorm, hfx⟩, ⟨hε, hsep, -⟩, hεδ⟩ :=
      (hA.and_eventually (hev.and (hsmall δ hδ))).exists
    have hwu : w ≠ u₂ := fun h => by
      rw [h, sub_self, norm_zero] at hnorm
      exact hε.ne hnorm
    have hSw : S w ≠ w := fun h => by
      have := hsep w (hfix w hwI h) u₂ hu₂s hwu
      linarith
    exact ⟨w, hwI, hwu, hnorm ▸ hεδ, strictSuper_of_affine_fixed hK hτ hwI.2.2 hwu hSw hfx⟩
  · right
    intro δ hδ
    rw [not_frequently] at hA
    obtain ⟨ε, ⟨⟨hε, hsep, hAB⟩, hnA⟩, hεδ⟩ := ((hev.and hA).and (hsmall δ hδ)).exists
    obtain ⟨τ, hτ, v, hvI, hnorm, hfx⟩ := hAB.resolve_left hnA
    have hvu : v ≠ u₁ := fun h => by
      rw [h, sub_self, norm_zero] at hnorm
      exact hε.ne hnorm
    have hSv : S v ≠ v := fun h => by
      have := hsep v (hfix v hvI h) u₁ hu₁s hvu
      linarith
    exact ⟨v, hvI, hvu, hnorm ▸ hεδ, strictSub_of_affine_fixed hK hτ hvI.2.1 hvu hSv hfx⟩

end Step2

/-! ### Entire orbits, the remaining Step 4, and Lemma D.1.3 -/

section Lemma

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `a` is an isolated fixed point of `S` in `I`: `S a = a`, and no other fixed point of `S` in
`I` lies within some positive distance of `a`. -/
@[expose] def IsIsolatedFixedPointIn (S : X → X) (I : Set X) (a : X) : Prop :=
  S a = a ∧ ∃ δ > 0, ∀ x ∈ I, S x = x → ‖x - a‖ < δ → x = a

/-- Alternative (b) of Lemma D.1.3: an entire orbit `{zₙ}_{n ∈ ℤ}` of `S` in `Ĩ = [u₁, u₂]`
with `u₁ <_K zₙ <_K zₙ₊₁ <_K u₂`, `zₙ → u₂` as `n → ∞` and `zₙ → u₁` as `n → −∞`. -/
@[expose] def IsIncreasingConnectingOrbit (K C : Set X) (S : X → X) (u₁ u₂ : X) (z : ℤ → X) :
    Prop :=
  (∀ n, z n ∈ orderInterval K C u₁ u₂) ∧ (∀ n, S (z n) = z (n + 1)) ∧
    (∀ n, z n - u₁ ∈ K \ {0} ∧ z (n + 1) - z n ∈ K \ {0} ∧ u₂ - z (n + 1) ∈ K \ {0}) ∧
    Tendsto z atTop (𝓝 u₂) ∧ Tendsto z atBot (𝓝 u₁)

/-- Alternative (c) of Lemma D.1.3: an entire orbit `{yₙ}_{n ∈ ℤ}` of `S` in `Ĩ = [u₁, u₂]`
with `u₁ <_K yₙ₊₁ <_K yₙ <_K u₂`, `yₙ → u₁` as `n → ∞` and `yₙ → u₂` as `n → −∞`. -/
@[expose] def IsDecreasingConnectingOrbit (K C : Set X) (S : X → X) (u₁ u₂ : X) (y : ℤ → X) :
    Prop :=
  (∀ n, y n ∈ orderInterval K C u₁ u₂) ∧ (∀ n, S (y n) = y (n + 1)) ∧
    (∀ n, y (n + 1) - u₁ ∈ K \ {0} ∧ y n - y (n + 1) ∈ K \ {0} ∧ u₂ - y n ∈ K \ {0}) ∧
    Tendsto y atTop (𝓝 u₁) ∧ Tendsto y atBot (𝓝 u₂)

omit [NormedSpace ℝ X] in
/-- A decreasing connecting orbit for the reversed cone `−K` from `u₁` to `u₂` is an increasing
connecting orbit for `K` from `u₁` to `u₂`. -/
theorem IsDecreasingConnectingOrbit.increasing_of_neg {K C : Set X} {S : X → X} {u₁ u₂ : X}
    {z : ℤ → X} (h : IsDecreasingConnectingOrbit (-K) C S u₂ u₁ z) :
    IsIncreasingConnectingOrbit K C S u₁ u₂ z := by
  obtain ⟨hmem, horb, hord, htop, hbot⟩ := h
  refine ⟨fun n => ?_, horb, fun n => ?_, htop, hbot⟩
  · rw [← orderInterval_neg]
    exact hmem n
  · obtain ⟨h1, h2, h3⟩ := hord n
    rw [sub_mem_neg_diff_zero_iff] at h1 h2 h3
    exact ⟨h3, h2, h1⟩

end Lemma

/-- **Step 4 of the proof of Lemma D.1.3 (decreasing case).**
Let `S` be strictly monotone and continuous on `C`, `u₁ <_K u₂` fixed points, `Ĩ = [u₁, u₂]`,
`S(Ĩ)` with compact closure in `Ĩ`, and `Θ` a finite set satisfying hypothesis (i) of
Lemma D.1.3. Suppose that every fixed point of `S` in `Ĩ` lies in `{u₁, u₂} ∪ Θ` (alternative
(a) fails) and that there are strict superequilibria `w ∈ Ĩ \ {u₂}` arbitrarily close to `u₂`
(Step 3). Then alternative (c) holds: there is a strictly decreasing entire orbit of `S` in `Ĩ`
from `u₂` to `u₁`.

The book's argument: exit times `n(k) ≥ k` of the orbits of strict superequilibria `w_k → u₂`
from `B_{δ₁}(u₂)`, a backward orbit by compactness of `closure (S(Ĩ))` and a diagonal
extraction, the limits at `±∞` by Lemma D.1.2 and hypothesis (i) (printed "(iii)").
It is proved as `connectingOrbitStep4` in `DancerHess/ConnectingOrbit`, which also gives the
unconditional `lem_D_1_3`. -/
@[expose] def ConnectingOrbitStep4 : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] (K C : Set X) (S : X → X)
    (u₁ u₂ : X) (Θ : Finset X),
    IsCone K → IsStrictlyMonotoneOn K C S → ContinuousOn S C →
    u₁ ∈ C → u₂ ∈ C → u₂ - u₁ ∈ K \ {0} → S u₁ = u₁ → S u₂ = u₂ →
    IsCompact (closure (S '' orderInterval K C u₁ u₂)) →
    closure (S '' orderInterval K C u₁ u₂) ⊆ orderInterval K C u₁ u₂ →
    (∀ θ ∈ Θ, ∀ x ∈ orderInterval K C u₁ u₂, (θ - x ∈ K \ {0} ∨ x - θ ∈ K \ {0}) →
      ¬ Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 θ)) →
    (∀ x ∈ orderInterval K C u₁ u₂, S x = x → x = u₁ ∨ x = u₂ ∨ x ∈ Θ) →
    (∀ δ > 0, ∃ w ∈ orderInterval K C u₁ u₂, w ≠ u₂ ∧ ‖w - u₂‖ < δ ∧ w - S w ∈ K \ {0}) →
    ∃ y : ℤ → X, IsDecreasingConnectingOrbit K C S u₁ u₂ y

/-- **Lam–Lou, Lemma D.1.3 (Existence of a connecting orbit), relative to Step 4.** With the
hypotheses of the book (see the module docstring for the readings), at least one of (a), (b),
(c) holds, provided the remaining Step 4 (`ConnectingOrbitStep4`) holds. Steps 1–3 are
`strictSuper_of_affine_fixed`, `strictSub_of_affine_fixed`,
`eventually_affine_fixed_on_sphere` and `exists_strictSuper_near_or_strictSub_near`;
alternative (b) is alternative (c) for the reversed cone `−K`.

Hypothesis (ii) is `hii`, with the ball `B_δ(θ)` (printed `B_δ(E₀)`). -/
theorem lem_D_1_3_of_step4 (h4 : ConnectingOrbitStep4.{u}) {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {K C : Set X} {S : X → X} (hK : IsCone K) (hC : Convex ℝ C)
    (hS : IsStrictlyMonotoneOn K C S) (hcont : ContinuousOn S C)
    {u₁ u₂ : X} (hu₁ : u₁ ∈ C) (hu₂ : u₂ ∈ C)
    (hiso₁ : IsIsolatedFixedPointIn S (orderInterval K C u₁ u₂) u₁)
    (hiso₂ : IsIsolatedFixedPointIn S (orderInterval K C u₁ u₂) u₂)
    (h₁₂ : u₂ - u₁ ∈ K \ {0})
    (hc : IsCompact (closure (S '' orderInterval K C u₁ u₂)))
    (hcl : closure (S '' orderInterval K C u₁ u₂) ⊆ orderInterval K C u₁ u₂)
    (Θ : Finset X)
    (hΘ : ∀ θ ∈ Θ, θ ∈ orderInterval K C u₁ u₂ \ {u₁, u₂} ∧ S θ = θ)
    (hi : ∀ θ ∈ Θ, ∀ x ∈ orderInterval K C u₁ u₂, (θ - x ∈ K \ {0} ∨ x - θ ∈ K \ {0}) →
      ¬ Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 θ))
    (hii : ∀ θ ∈ Θ, IsIsolatedFixedPointIn S (orderInterval K C u₁ u₂) θ ∧
      ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
        index S (orderInterval K C u₁ u₂ ∩ ball θ δ) (orderInterval K C u₁ u₂) = 0) :
    (∃ x ∈ orderInterval K C u₁ u₂, S x = x ∧ x ≠ u₁ ∧ x ≠ u₂ ∧ x ∉ Θ) ∨
    (∃ z : ℤ → X, IsIncreasingConnectingOrbit K C S u₁ u₂ z) ∨
    (∃ y : ℤ → X, IsDecreasingConnectingOrbit K C S u₁ u₂ y) := by
  classical
  set I := orderInterval K C u₁ u₂ with hIdef
  by_cases ha : ∃ x ∈ I, S x = x ∧ x ≠ u₁ ∧ x ≠ u₂ ∧ x ∉ Θ
  · exact Or.inl ha
  right
  push Not at ha
  have hnoa : ∀ x ∈ I, S x = x → x = u₁ ∨ x = u₂ ∨ x ∈ Θ := fun x hx hSx => by
    by_cases h1 : x = u₁
    · exact Or.inl h1
    by_cases h2 : x = u₂
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (ha x hx hSx h1 h2))
  have hne : u₁ ≠ u₂ := fun h => h₁₂.2 (by simp [h])
  have hu₂Θ : u₂ ∉ Θ := fun h => (hΘ u₂ h).1.2 (by simp)
  have hu₁Θ : u₁ ∉ insert u₂ Θ := by
    rw [Finset.mem_insert, not_or]
    exact ⟨hne, fun h => (hΘ u₁ h).1.2 (by simp)⟩
  have hfix : ∀ x ∈ I, S x = x → x ∈ insert u₁ (insert u₂ Θ) := fun x hx hSx => by
    rcases hnoa x hx hSx with h | h | h <;> simp [h]
  rcases exists_strictSuper_near_or_strictSub_near hK hC hu₁ hu₂ h₁₂.1
      (hcont.mono (orderInterval_subset _ _)) hc hcl hu₁Θ hu₂Θ hfix
      (fun θ hθ => (hii θ hθ).2) with hsup | hsub
  · exact Or.inr (h4 K C S u₁ u₂ Θ hK hS hcont hu₁ hu₂ h₁₂ hiso₁.1 hiso₂.1 hc hcl hi hnoa hsup)
  · left
    have hI' : orderInterval (-K) C u₂ u₁ = I := orderInterval_neg u₁ u₂
    have hc' : IsCompact (closure (S '' orderInterval (-K) C u₂ u₁)) := by rwa [hI']
    have hcl' : closure (S '' orderInterval (-K) C u₂ u₁) ⊆ orderInterval (-K) C u₂ u₁ := by
      rwa [hI']
    have hi' : ∀ θ ∈ Θ, ∀ x ∈ orderInterval (-K) C u₂ u₁,
        (θ - x ∈ (-K) \ {0} ∨ x - θ ∈ (-K) \ {0}) →
        ¬ Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 θ) := fun θ hθ x hx hx' => by
      rw [hI'] at hx
      rw [sub_mem_neg_diff_zero_iff, sub_mem_neg_diff_zero_iff] at hx'
      exact hi θ hθ x hx hx'.symm
    have hnoa' : ∀ x ∈ orderInterval (-K) C u₂ u₁, S x = x → x = u₂ ∨ x = u₁ ∨ x ∈ Θ :=
      fun x hx hSx => by
        rw [hI'] at hx
        rcases hnoa x hx hSx with h | h | h <;> simp [h]
    have hsub' : ∀ δ > 0, ∃ v ∈ orderInterval (-K) C u₂ u₁, v ≠ u₁ ∧ ‖v - u₁‖ < δ ∧
        v - S v ∈ (-K) \ {0} := fun δ hδ => by
      obtain ⟨v, hv, hvu, hn, hSv⟩ := hsub δ hδ
      exact ⟨v, hI' ▸ hv, hvu, hn, sub_mem_neg_diff_zero_iff.2 hSv⟩
    obtain ⟨y, hy⟩ := h4 (-K) C S u₂ u₁ Θ (isCone_neg_of_isCone hK) hS.neg hcont hu₂ hu₁
      (sub_mem_neg_diff_zero_iff.2 h₁₂) hiso₂.1 hiso₁.1 hc' hcl' hi' hnoa' hsub'
    exact ⟨y, hy.increasing_of_neg⟩

/-! ### Non-vacuity -/

private theorem isCone_Ici_zero' : IsCone (Ici (0 : ℝ)) := by
  refine ⟨⟨isClosed_Ici, convex_Ici 0⟩, ?_, ?_⟩
  · rintro μ hμ _ ⟨x, hx, rfl⟩
    exact mul_nonneg hμ hx
  · ext x
    simp only [mem_inter_iff, mem_Ici, Set.mem_neg, mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      linarith
    · rintro rfl
      simp

/-- **Non-vacuity of Steps 1–3.** On `X = ℝ` with `K = C = [0, ∞)`, the map `S(x) = x²` and
`u₁ = 0`, `u₂ = 1`, `Θ = ∅` satisfy all hypotheses of
`exists_strictSuper_near_or_strictSub_near` (the only fixed points in `[0, 1]` are `0` and
`1`); its conclusion holds. -/
theorem exists_strictSuper_near_or_strictSub_near_nonvacuous :
    let S : ℝ → ℝ := fun x => x ^ 2
    (∀ δ > 0, ∃ w ∈ orderInterval (Ici 0) (Ici 0) 0 1, w ≠ 1 ∧ ‖w - 1‖ < δ ∧
      w - S w ∈ Ici 0 \ {0}) ∨
    (∀ δ > 0, ∃ v ∈ orderInterval (Ici 0) (Ici 0) 0 1, v ≠ 0 ∧ ‖v - 0‖ < δ ∧
      S v - v ∈ Ici 0 \ {0}) := by
  intro S
  have hIeq : orderInterval (Ici 0) (Ici 0) (0 : ℝ) 1 = Icc 0 1 := by
    ext x
    simp only [mem_orderInterval_iff, mem_Ici, sub_zero, sub_nonneg, mem_Icc]
    tauto
  have hSI : S '' orderInterval (Ici 0) (Ici 0) (0 : ℝ) 1 ⊆ Icc 0 1 := by
    rw [hIeq]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨by positivity, by simp only [S]; nlinarith [hx.1, hx.2]⟩
  refine exists_strictSuper_near_or_strictSub_near (Θ := ∅) isCone_Ici_zero' (convex_Ici 0)
    (mem_Ici.2 le_rfl) (mem_Ici.2 zero_le_one) (by simp) (by fun_prop)
    ((Metric.isBounded_Icc (0 : ℝ) 1).subset hSI).isCompact_closure
    (by rw [hIeq]; exact closure_minimal (hIeq ▸ hSI) isClosed_Icc) (by simp) (by simp)
    (fun x _ hx => ?_) (by simp)
  have h : x * (x - 1) = 0 := by
    simp only [S] at hx
    linear_combination hx
  rcases mul_eq_zero.mp h with h | h
  · simp [h]
  · simp [sub_eq_zero.mp h]

end ReactionDiffusionLib.LamLou.DancerHess

end
