/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.AppC.ConeOrder
import Mathlib.Order.Zorn
import Mathlib.Topology.Compactness.Compact

/-!
# Maximal elements of compact sets (Lam–Lou, Lemma D.1.7)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
Appendix D, Lemma D.1.7 (p. 286): "Let `P` be a compact subset of `X`, then `P` contains a
maximal (minimal) element."

## Encoding

* The order is `x ≤_K y ⟺ y − x ∈ K` for a cone `K` (Definition B.2.1(1), `IsCone`).
* "maximal element of `P`": `m ∈ P` such that `a ∈ P` and `m ≤_K a` imply `a = m`; minimal
  elements are maximal elements for the reversed cone `−K`.
* `P` is assumed nonempty (the empty set has no element).

## Proof

As in the book, by Zorn's lemma: a chain `Q ⊆ P` has an upper bound in `P`. Here the upper
bound is found as a point of `⋂_{q ∈ Q} {p ∈ P : q ≤_K p}`: these sets are closed subsets of the
compact set `P` (`K` is closed), and finitely many of them contain the largest of the finitely
many indices (`Q` is a chain). This replaces the book's `ε`-nets.

## Main results

* `ReactionDiffusionLib.LamLou.DancerHess.lem_D_1_7_max`
* `ReactionDiffusionLib.LamLou.DancerHess.lem_D_1_7_min`
* `ReactionDiffusionLib.LamLou.DancerHess.lem_D_1_7_nonvacuous`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix D, Lemma D.1.7 and its proof.
-/

public section

namespace ReactionDiffusionLib.LamLou.DancerHess

open Set
open scoped Pointwise

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}

/-- A finite part of a nonempty chain has an upper bound in the chain. -/
private theorem exists_ub_finset (hK : IsCone K) {P : Set X} {c : Set P}
    (hc : IsChain (fun a b : P => (b : X) - a ∈ K) c) (hcne : c.Nonempty) (u : Finset c) :
    ∃ m ∈ c, ∀ q ∈ u, ((m : X) - ((q : P) : X)) ∈ K := by
  classical
  induction u using Finset.induction_on with
  | empty => exact ⟨hcne.some, hcne.some_mem, fun q hq => absurd hq (Finset.notMem_empty q)⟩
  | insert a s _ ih =>
    obtain ⟨m, hmc, hm⟩ := ih
    by_cases hma : (a : P) = m
    · refine ⟨m, hmc, fun q hq => ?_⟩
      rcases Finset.mem_insert.1 hq with rfl | hq
      · rw [hma, sub_self]
        exact AppC.zero_mem hK
      · exact hm q hq
    · rcases hc a.2 hmc hma with h | h
      · refine ⟨m, hmc, fun q hq => ?_⟩
        rcases Finset.mem_insert.1 hq with rfl | hq
        · exact h
        · exact hm q hq
      · refine ⟨a, a.2, fun q hq => ?_⟩
        rcases Finset.mem_insert.1 hq with rfl | hq
        · rw [sub_self]
          exact AppC.zero_mem hK
        · exact AppC.sub_mem_trans hK (hm q hq) h

/-- **Lam–Lou, Lemma D.1.7 (maximal element).** A nonempty compact set `P` contains an element
`m` that is maximal for `≤_K`: `a ∈ P` and `m ≤_K a` imply `a = m`. -/
theorem lem_D_1_7_max (hK : IsCone K) {P : Set X} (hP : IsCompact P) (hne : P.Nonempty) :
    ∃ m ∈ P, ∀ a ∈ P, a - m ∈ K → a = m := by
  have : Nonempty P := hne.to_subtype
  have hch : ∀ c : Set P, IsChain (fun a b : P => (b : X) - a ∈ K) c → c.Nonempty →
      ∃ ub : P, ∀ a ∈ c, (ub : X) - a ∈ K := by
    intro c hc hcne
    have key : (P ∩ ⋂ q : c, {p : X | p - ((q : P) : X) ∈ K}).Nonempty := by
      refine hP.inter_iInter_nonempty _ (fun q => ?_) (fun u => ?_)
      · exact (AppC.isClosed hK).preimage (continuous_id.sub continuous_const)
      · obtain ⟨m, hmc, hmu⟩ := exists_ub_finset hK hc hcne u
        exact ⟨m, m.2, mem_iInter₂.2 fun q hq => hmu q hq⟩
    obtain ⟨p, hpP, hp⟩ := key
    exact ⟨⟨p, hpP⟩, fun a ha => mem_iInter.1 hp ⟨a, ha⟩⟩
  obtain ⟨m, hm⟩ := exists_maximal_of_nonempty_chains_bounded
    (r := fun a b : P => (b : X) - a ∈ K) hch
    (fun {a b c} hab hbc => AppC.sub_mem_trans hK hab hbc)
  exact ⟨m, m.2, fun a ha h => AppC.eq_of_sub_mem_of_sub_mem hK (hm ⟨a, ha⟩ h) h⟩

/-- **Lam–Lou, Lemma D.1.7 (minimal element).** A nonempty compact set `P` contains an element
`m` that is minimal for `≤_K`: `a ∈ P` and `a ≤_K m` imply `a = m`. -/
theorem lem_D_1_7_min (hK : IsCone K) {P : Set X} (hP : IsCompact P) (hne : P.Nonempty) :
    ∃ m ∈ P, ∀ a ∈ P, m - a ∈ K → a = m := by
  have hK' : IsCone (-K) := by
    refine ⟨⟨(AppC.isClosed hK).neg, hK.1.2.neg⟩, fun μ hμ => ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      simpa [smul_neg] using AppC.smul_mem hK hμ hx
    · rw [neg_neg, inter_comm]
      exact hK.2.2
  obtain ⟨m, hmP, hm⟩ := lem_D_1_7_max hK' hP hne
  exact ⟨m, hmP, fun a ha h => hm a ha (by simpa [neg_sub] using h)⟩

/-- Non-vacuity of `lem_D_1_7_max`: in `ℝ` with the cone `[0, ∞)`, the maximal element of
`[0, 1]` is `1`. -/
theorem lem_D_1_7_nonvacuous :
    ∃ m ∈ Icc (0 : ℝ) 1, ∀ a ∈ Icc (0 : ℝ) 1, a - m ∈ Ici (0 : ℝ) → a = m := by
  have hK : IsCone (Ici (0 : ℝ)) := by
    refine ⟨⟨isClosed_Ici, convex_Ici 0⟩, fun μ hμ => ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact mul_nonneg hμ hx
    · ext x
      simp only [mem_inter_iff, mem_Ici, mem_neg, mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2⟩
        linarith
      · rintro rfl
        simp
  exact lem_D_1_7_max hK isCompact_Icc ⟨0, by simp⟩

end ReactionDiffusionLib.LamLou.DancerHess

end
