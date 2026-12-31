/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.AppE.Internal.OmegaLimitInterval
import ReactionDiffusionLib.LamLou.Internal.AppC.Eigen

/-!
# Condition (E.4) makes `E₂` repelling (Step 2 of Lam–Lou, Proposition E.1.9)

Under (H1)–(H4) of Lam–Lou, Section E.1, condition (E.4) — there are `δ > 0` and
`u₁ ∈ C₁ \ {0}` with `S₁(t u₁, x₂) ≥ t u₁` for `0 ≤ t ≤ 1` and `(0, x₂) ∈ B_δ(E₂)` — implies
that no orbit starting at `x = (x₁, x₂) ∈ C` with `x_i ≠ 0` converges to `E₂`. The symmetric
condition at `E₁` makes `E₁` repelling.

Proof (Step 2 of the book's proof). Let `zₙ = Sⁿ(0, x₂) → E₂` (by (H3)); from some `N` on,
`zₙ ∈ B_δ(E₂)`. With `y = S^{N+1}(x) ∈ Int C` (by (H4)) and `t ∈ (0, 1]` such that
`y₁ ≥ t u₁`, induction with (H1) and (E.4) gives `S^k(y) ≥_K (t u₁, (z_{k+N+1})₂)` for all `k`.
If `Sⁿ(x) → E₂`, the first components give `0 ≥ t u₁`, so `u₁ = 0`. (The book first reduces to
`‖Sⁿ(0, x₂) − E₂‖ < δ` for all `n`; comparing with the tail of the orbit `zₙ` avoids that
reduction.)

## Main results

* `ReactionDiffusionLib.LamLou.AppE.not_tendsto_E₂_of_E4`
* `ReactionDiffusionLib.LamLou.AppE.not_tendsto_E₁_of_E4`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix E, Proposition E.1.9 (condition (E.4) and Step 2 of the proof).
-/

public section

namespace ReactionDiffusionLib.LamLou.AppE

open Set Filter Topology
open scoped Pointwise

variable {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  {P₁ C₁ : Set X₁} {P₂ C₂ : Set X₂} {S : X₁ × X₂ → X₁ × X₂} {xhat₁ : X₁} {xhat₂ : X₂}

/-- Under (H4), orbits of points with both components nonzero enter `Int C` and stay there. -/
theorem iterate_succ_mem_interior (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    {x : X₁ × X₂} (hx : x ∈ C₁ ×ˢ C₂) (hx1 : x.1 ≠ 0) (hx2 : x.2 ≠ 0) (n : ℕ) :
    S^[n + 1] x ∈ interior (C₁ ×ˢ C₂) := by
  induction n with
  | zero => simpa using hS.h4_interior x hx hx1 hx2
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rw [interior_prod_eq] at ih
    have h1 : (S^[n + 1] x).1 ≠ 0 := fun h =>
      AppC.zero_notMem_interior hS.solid_C₁.1 hx1 (h ▸ ih.1)
    have h2 : (S^[n + 1] x).2 ≠ 0 := fun h =>
      AppC.zero_notMem_interior hS.solid_C₂.1 hx2 (h ▸ ih.2)
    exact hS.h4_interior _ (interior_subset (s := C₁ ×ˢ C₂) (by rw [interior_prod_eq]; exact ih))
      h1 h2

/-- **(E.4) ⇒ `E₂` is repelling** (Step 2 of Lam–Lou, Proposition E.1.9). -/
theorem not_tendsto_E₂_of_E4 (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hE4 : ∃ δ > 0, ∃ u₁ ∈ C₁ \ {0}, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₂ ∈ C₂,
      ‖((0 : X₁), x₂) - ((0 : X₁), xhat₂)‖ ≤ δ → (S (t • u₁, x₂)).1 - t • u₁ ∈ P₁) :
    ∀ x ∈ C₁ ×ˢ C₂, x.1 ≠ 0 → x.2 ≠ 0 →
      ¬ Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 ((0 : X₁), xhat₂)) := by
  intro x hx hx1 hx2 hlim
  obtain ⟨δ, hδ, u₁, ⟨hu₁, hu₁0⟩, hE4⟩ := hE4
  have hK := isCone_K hS
  have hnP₂ := isCone_neg hS.solid_P₂.1
  -- the orbit `zₙ = Sⁿ(0, x₂)` on the second axis
  have ha : ((0 : X₁), x.2) ∈ C₁ ×ˢ C₂ := ⟨AppC.zero_mem hS.solid_C₁.1, hx.2⟩
  have hz : Tendsto (fun n : ℕ => S^[n] ((0 : X₁), x.2)) atTop (𝓝 ((0 : X₁), xhat₂)) :=
    hS.h3_tendsto₂ x.2 ⟨hx.2, hx2⟩
  have hzax : ∀ n, S^[n] ((0 : X₁), x.2) ∈ ({(0 : X₁)} ×ˢ C₂) := fun n =>
    hS.h3_mapsTo₂.iterate n ⟨mem_singleton _, hx.2⟩
  have hzeq : ∀ n, S^[n] ((0 : X₁), x.2) = ((0 : X₁), (S^[n] ((0 : X₁), x.2)).2) := fun n =>
    Prod.ext (hzax n).1 rfl
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hz δ hδ
  set M := N + 1 with hM
  set y := S^[M] x with hy
  have hyint : y ∈ interior (C₁ ×ˢ C₂) := iterate_succ_mem_interior hS hx hx1 hx2 N
  have hyC : y ∈ C₁ ×ˢ C₂ := interior_subset hyint
  have hy1 : y.1 ∈ interior P₁ := by
    rw [interior_prod_eq] at hyint
    exact interior_mono hS.C₁_subset hyint.1
  obtain ⟨s, hs, hsy⟩ := AppC.exists_sub_smul_mem_of_mem_interior hy1 u₁
  set t := min s 1 with ht
  have ht0 : 0 < t := lt_min hs one_pos
  have htu : t • u₁ ∈ C₁ := AppC.smul_mem hS.solid_C₁.1 ht0.le hu₁
  -- comparison: `S^k(y) ≥_K (t u₁, (z_{k+M})₂)`
  have hcomp : ∀ k : ℕ, S^[k] y - (t • u₁, (S^[k + M] ((0 : X₁), x.2)).2) ∈ P₁ ×ˢ (-P₂) := by
    intro k
    induction k with
    | zero =>
      have hlow := iterate_sub_mem_of_sub_mem hS ha hx (y := x) (by
        refine ⟨?_, ?_⟩
        · change x.1 - 0 ∈ P₁
          rw [sub_zero]
          exact hS.C₁_subset hx.1
        · change x.2 - x.2 ∈ -P₂
          rw [sub_self]
          exact AppC.zero_mem hnP₂) M
      refine ⟨?_, ?_⟩
      · change (S^[0] y).1 - t • u₁ ∈ P₁
        exact hsy t ht0.le (min_le_left _ _)
      · change y.2 - (S^[0 + M] ((0 : X₁), x.2)).2 ∈ -P₂
        rw [zero_add]
        exact hlow.2
    | succ k ih =>
      set w := S^[k + M] ((0 : X₁), x.2) with hw
      have hwC : w.2 ∈ C₂ := (hzax (k + M)).2
      have hq : (t • u₁, w.2) ∈ C₁ ×ˢ C₂ := ⟨htu, hwC⟩
      have hpC : S^[k] y ∈ C₁ ×ˢ C₂ := hS.mapsTo.iterate k hyC
      have h1 := sub_mem_of_sub_mem hS hq hpC ih
      have hwδ : ‖((0 : X₁), w.2) - ((0 : X₁), xhat₂)‖ ≤ δ := by
        rw [← hzeq (k + M), ← dist_eq_norm]
        exact (hN (k + M) (by omega)).le
      have hfirst := hE4 t ⟨ht0.le, min_le_right _ _⟩ w.2 hwC hwδ
      have hw0C : ((0 : X₁), w.2) ∈ C₁ ×ˢ C₂ := ⟨AppC.zero_mem hS.solid_C₁.1, hwC⟩
      have hsecond := sub_mem_of_sub_mem hS hw0C hq (by
        refine ⟨?_, ?_⟩
        · change t • u₁ - 0 ∈ P₁
          rw [sub_zero]
          exact hS.C₁_subset htu
        · change w.2 - w.2 ∈ -P₂
          rw [sub_self]
          exact AppC.zero_mem hnP₂)
      have hSw : S ((0 : X₁), w.2) = S^[k + 1 + M] ((0 : X₁), x.2) := by
        rw [hw, ← hzeq (k + M), show k + 1 + M = (k + M) + 1 by omega,
          Function.iterate_succ_apply']
      rw [hSw] at hsecond
      have h2 : S (t • u₁, w.2) - (t • u₁, (S^[k + 1 + M] ((0 : X₁), x.2)).2) ∈
          P₁ ×ˢ (-P₂) := ⟨hfirst, hsecond.2⟩
      have := AppC.add_mem hK h1 h2
      rw [Function.iterate_succ_apply']
      convert this using 1
      abel
  -- pass to the limit in the first components
  have hylim : Tendsto (fun k : ℕ => S^[k] y) atTop (𝓝 ((0 : X₁), xhat₂)) := by
    have := (tendsto_add_atTop_iff_nat M).2 hlim
    refine this.congr fun k => ?_
    rw [hy, ← Function.iterate_add_apply]
  have hlim1 : Tendsto (fun k : ℕ => (S^[k] y).1 - t • u₁) atTop (𝓝 ((0 : X₁) - t • u₁)) :=
    ((continuous_fst.tendsto _).comp hylim).sub tendsto_const_nhds
  have hmem : (0 : X₁) - t • u₁ ∈ P₁ :=
    (AppC.isClosed hS.solid_P₁.1).mem_of_tendsto hlim1
      (Eventually.of_forall fun k => (hcomp k).1)
  rw [zero_sub] at hmem
  have h0 := AppC.eq_zero_of_neg_mem hS.solid_P₁.1 (hS.C₁_subset htu) hmem
  exact hu₁0 ((smul_eq_zero.1 h0).resolve_left ht0.ne')

/-- **The symmetric condition at `E₁` makes `E₁` repelling** (Lam–Lou, Proposition E.1.9 with
the roles of the components exchanged, as used in Corollary E.1.10). -/
theorem not_tendsto_E₁_of_E4 (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hE4 : ∃ δ > 0, ∃ u₂ ∈ C₂ \ {0}, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₁ ∈ C₁,
      ‖(x₁, (0 : X₂)) - (xhat₁, (0 : X₂))‖ ≤ δ → (S (x₁, t • u₂)).2 - t • u₂ ∈ P₂) :
    ∀ x ∈ C₁ ×ˢ C₂, x.1 ≠ 0 → x.2 ≠ 0 →
      ¬ Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 (xhat₁, (0 : X₂))) := by
  intro x hx hx1 hx2 hlim
  obtain ⟨δ, hδ, u₂, ⟨hu₂, hu₂0⟩, hE4⟩ := hE4
  have hK := isCone_K hS
  have hnP₂ := isCone_neg hS.solid_P₂.1
  -- the orbit `zₙ = Sⁿ(x₁, 0)` on the first axis
  have hb : (x.1, (0 : X₂)) ∈ C₁ ×ˢ C₂ := ⟨hx.1, AppC.zero_mem hS.solid_C₂.1⟩
  have hz : Tendsto (fun n : ℕ => S^[n] (x.1, (0 : X₂))) atTop (𝓝 (xhat₁, (0 : X₂))) :=
    hS.h3_tendsto₁ x.1 ⟨hx.1, hx1⟩
  have hzax : ∀ n, S^[n] (x.1, (0 : X₂)) ∈ (C₁ ×ˢ {(0 : X₂)}) := fun n =>
    hS.h3_mapsTo₁.iterate n ⟨hx.1, mem_singleton _⟩
  have hzeq : ∀ n, S^[n] (x.1, (0 : X₂)) = ((S^[n] (x.1, (0 : X₂))).1, (0 : X₂)) := fun n =>
    Prod.ext rfl (hzax n).2
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hz δ hδ
  set M := N + 1 with hM
  set y := S^[M] x with hy
  have hyint : y ∈ interior (C₁ ×ˢ C₂) := iterate_succ_mem_interior hS hx hx1 hx2 N
  have hyC : y ∈ C₁ ×ˢ C₂ := interior_subset hyint
  have hy2 : y.2 ∈ interior P₂ := by
    rw [interior_prod_eq] at hyint
    exact interior_mono hS.C₂_subset hyint.2
  obtain ⟨s, hs, hsy⟩ := AppC.exists_sub_smul_mem_of_mem_interior hy2 u₂
  set t := min s 1 with ht
  have ht0 : 0 < t := lt_min hs one_pos
  have htu : t • u₂ ∈ C₂ := AppC.smul_mem hS.solid_C₂.1 ht0.le hu₂
  -- comparison: `S^k(y) ≤_K ((z_{k+M})₁, t u₂)`
  have hcomp : ∀ k : ℕ, ((S^[k + M] (x.1, (0 : X₂))).1, t • u₂) - S^[k] y ∈ P₁ ×ˢ (-P₂) := by
    intro k
    induction k with
    | zero =>
      have hup := iterate_sub_mem_of_sub_mem hS hx hb (by
        refine ⟨?_, ?_⟩
        · change x.1 - x.1 ∈ P₁
          rw [sub_self]
          exact AppC.zero_mem hS.solid_P₁.1
        · change (0 : X₂) - x.2 ∈ -P₂
          rw [Set.mem_neg, zero_sub, neg_neg]
          exact hS.C₂_subset hx.2) M
      refine ⟨?_, ?_⟩
      · change (S^[0 + M] (x.1, (0 : X₂))).1 - y.1 ∈ P₁
        rw [zero_add]
        exact hup.1
      · change t • u₂ - (S^[0] y).2 ∈ -P₂
        rw [Set.mem_neg, neg_sub]
        exact hsy t ht0.le (min_le_left _ _)
    | succ k ih =>
      set w := S^[k + M] (x.1, (0 : X₂)) with hw
      have hwC : w.1 ∈ C₁ := (hzax (k + M)).1
      have hq : (w.1, t • u₂) ∈ C₁ ×ˢ C₂ := ⟨hwC, htu⟩
      have hpC : S^[k] y ∈ C₁ ×ˢ C₂ := hS.mapsTo.iterate k hyC
      have h1 := sub_mem_of_sub_mem hS hpC hq ih
      have hwδ : ‖(w.1, (0 : X₂)) - (xhat₁, (0 : X₂))‖ ≤ δ := by
        rw [← hzeq (k + M), ← dist_eq_norm]
        exact (hN (k + M) (by omega)).le
      have hsecond := hE4 t ⟨ht0.le, min_le_right _ _⟩ w.1 hwC hwδ
      have hw0C : (w.1, (0 : X₂)) ∈ C₁ ×ˢ C₂ := ⟨hwC, AppC.zero_mem hS.solid_C₂.1⟩
      have hfirst := sub_mem_of_sub_mem hS hq hw0C (by
        refine ⟨?_, ?_⟩
        · change w.1 - w.1 ∈ P₁
          rw [sub_self]
          exact AppC.zero_mem hS.solid_P₁.1
        · change (0 : X₂) - t • u₂ ∈ -P₂
          rw [Set.mem_neg, zero_sub, neg_neg]
          exact hS.C₂_subset htu)
      have hSw : S (w.1, (0 : X₂)) = S^[k + 1 + M] (x.1, (0 : X₂)) := by
        rw [hw, ← hzeq (k + M), show k + 1 + M = (k + M) + 1 by omega,
          Function.iterate_succ_apply']
      rw [hSw] at hfirst
      have h2 : ((S^[k + 1 + M] (x.1, (0 : X₂))).1, t • u₂) - S (w.1, t • u₂) ∈
          P₁ ×ˢ (-P₂) := by
        refine ⟨hfirst.1, ?_⟩
        change t • u₂ - (S (w.1, t • u₂)).2 ∈ -P₂
        rw [Set.mem_neg, neg_sub]
        exact hsecond
      have := AppC.add_mem hK h2 h1
      rw [Function.iterate_succ_apply']
      convert this using 1
      abel
  -- pass to the limit in the second components
  have hylim : Tendsto (fun k : ℕ => S^[k] y) atTop (𝓝 (xhat₁, (0 : X₂))) := by
    have := (tendsto_add_atTop_iff_nat M).2 hlim
    refine this.congr fun k => ?_
    rw [hy, ← Function.iterate_add_apply]
  have hlim2 : Tendsto (fun k : ℕ => (S^[k] y).2 - t • u₂) atTop (𝓝 ((0 : X₂) - t • u₂)) :=
    ((continuous_snd.tendsto _).comp hylim).sub tendsto_const_nhds
  have hmem : (0 : X₂) - t • u₂ ∈ P₂ :=
    (AppC.isClosed hS.solid_P₂.1).mem_of_tendsto hlim2
      (Eventually.of_forall fun k => by
        have : -(t • u₂ - (S^[k] y).2) ∈ P₂ := (hcomp k).2
        rw [neg_sub] at this
        exact this)
  rw [zero_sub] at hmem
  have h0 := AppC.eq_zero_of_neg_mem hS.solid_P₂.1 (hS.C₂_subset htu) hmem
  exact hu₂0 ((smul_eq_zero.1 h0).resolve_left ht0.ne')

end ReactionDiffusionLib.LamLou.AppE

end
