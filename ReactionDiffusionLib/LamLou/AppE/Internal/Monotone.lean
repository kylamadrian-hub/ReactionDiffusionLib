/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.AppE.Internal.OmegaLimitInterval
import ReactionDiffusionLib.LamLou.AppE.Internal.RepellingBoundary
import ReactionDiffusionLib.LamLou.Internal.AppC.Eigen

/-!
# Monotone iteration for competition systems (Lam–Lou, Appendix E.1)

Under (H1)–(H4) of Lam–Lou, Section E.1, orbits are precompact, and an orbit that starts at a
sub-equilibrium (`y ≤_K S(y)`) increases for `≤_K` and converges to a fixed point.

Under condition 1 of Proposition E.1.9 at `E₂` ((E.4)), the points `y_τ = (τ u₁, x̂₂)`,
`0 ≤ τ ≤ 1`, are sub-equilibria. The limit `E_lo` of `Sⁿ(y₁)` is a fixed point with nonzero
first component lying below every positive fixed point, and every subsequential limit of an
orbit `Sⁿ(x)`, `x_i ≠ 0`, lies above `E_lo`: as in Step 2 of the book's proof of
Proposition E.1.9, `Sⁿ(x) ≥_K (τ u₁, (Sⁿ(0, x₂))₂)` for large `n`, so every subsequential limit
lies above `Sʲ(y_τ)` for every `j`, hence above `lim Sʲ(y_τ)`, which lies above `E_lo`.

These give Proposition E.1.9 and Corollary E.1.10 under condition 1, without the fixed point
index used for Theorem E.1.7.

## Main results

* `ReactionDiffusionLib.LamLou.AppE.isCompact_closure_range_iterate`
* `ReactionDiffusionLib.LamLou.AppE.exists_tendsto_iterate_of_sub_mem`
* `ReactionDiffusionLib.LamLou.AppE.exists_lowerFixed_of_E4`
* `ReactionDiffusionLib.LamLou.AppE.prop_E_1_9_of_E4`
* `ReactionDiffusionLib.LamLou.AppE.cor_E_1_10_of_E4`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix E, Section E.1 ((H1)–(H4), Proposition E.1.9, Corollary E.1.10).
-/

public section

namespace ReactionDiffusionLib.LamLou.AppE

open Set Filter Topology
open scoped Pointwise

variable {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  {P₁ C₁ : Set X₁} {P₂ C₂ : Set X₂} {S : X₁ × X₂ → X₁ × X₂} {xhat₁ : X₁} {xhat₂ : X₂}

omit [NormedSpace ℝ X₁] [NormedSpace ℝ X₂] in
/-- `x ≤_K y` in components: `y₁ − x₁ ∈ X₁⁺` and `x₂ − y₂ ∈ X₂⁺`. -/
theorem sub_mem_K_iff {x y : X₁ × X₂} :
    y - x ∈ P₁ ×ˢ (-P₂) ↔ y.1 - x.1 ∈ P₁ ∧ x.2 - y.2 ∈ P₂ := by
  simp [Set.mem_prod, Set.mem_neg, neg_sub]

omit [NormedSpace ℝ X₁] [NormedSpace ℝ X₂] in
/-- A sequence that eventually lies in a compact set has a precompact range. -/
private theorem isCompact_closure_range_of_eventually {X : Type*} [TopologicalSpace X] [T2Space X]
    {u : ℕ → X} {Q : Set X} (hQ : IsCompact Q) (h : ∀ᶠ n in atTop, u n ∈ Q) :
    IsCompact (closure (range u)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have hsub : range u ⊆ Q ∪ u '' Iio N := by
    rintro _ ⟨n, rfl⟩
    rcases lt_or_ge n N with hn | hn
    · exact Or.inr ⟨n, hn, rfl⟩
    · exact Or.inl (hN n hn)
  exact (hQ.union ((finite_Iio N).image u).isCompact).closure_of_subset hsub

/-- `C = C₁ × C₂` is closed. -/
theorem isClosed_prod_of_isCompetitionSystem
    (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂) :
    IsClosed (C₁ ×ˢ C₂) :=
  (AppC.isClosed hS.solid_C₁.1).prod (AppC.isClosed hS.solid_C₂.1)

/-- If `v → L` with `L ≤ a` and `a` interior, then eventually `v ≤ a + a`. -/
private theorem eventually_sub_mem_of_tendsto {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : Set X} (hP : IsCone P) {v : ℕ → X} {L a : X} (hv : Tendsto v atTop (𝓝 L))
    (ha : a ∈ interior P) (hLa : a - L ∈ P) : ∀ᶠ n in atTop, (a + a) - v n ∈ P := by
  have hmem : (a + a) - L ∈ interior P := by
    have := AppC.add_mem_interior hP hLa ha
    convert this using 1
    abel
  have ht : Tendsto (fun n => (a + a) - v n) atTop (𝓝 ((a + a) - L)) :=
    tendsto_const_nhds.sub hv
  exact (ht.eventually (isOpen_interior.mem_nhds hmem)).mono fun n hn => interior_subset hn

/-- **Precompact orbits** (from (H1) order compactness and (H3)). -/
theorem isCompact_closure_range_iterate (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    {x : X₁ × X₂} (hx : x ∈ C₁ ×ˢ C₂) :
    IsCompact (closure (range fun n : ℕ => S^[n] x)) := by
  have hK := isCone_K hS
  set a : X₁ × X₂ := (xhat₁ + xhat₁, xhat₂ + xhat₂) with ha
  have haC : a ∈ C₁ ×ˢ C₂ :=
    ⟨AppC.add_mem hS.solid_C₁.1 (interior_subset hS.h3_mem₁) (interior_subset hS.h3_mem₁),
      AppC.add_mem hS.solid_C₂.1 (interior_subset hS.h3_mem₂) (interior_subset hS.h3_mem₂)⟩
  set I := orderIntervalK P₁ P₂ C₁ C₂ ((0 : X₁), a.2) (a.1, (0 : X₂)) with hI
  have hQ := hS.h1_orderCompact a haC
  refine isCompact_closure_range_of_eventually (u := fun n : ℕ => S^[n] x) hQ ?_
  -- lower and upper comparison orbits
  have ha0 : ((0 : X₁), x.2) ∈ C₁ ×ˢ C₂ := ⟨AppC.zero_mem hS.solid_C₁.1, hx.2⟩
  have hb0 : (x.1, (0 : X₂)) ∈ C₁ ×ˢ C₂ := ⟨hx.1, AppC.zero_mem hS.solid_C₂.1⟩
  have hax : x - ((0 : X₁), x.2) ∈ P₁ ×ˢ (-P₂) := by
    rw [sub_mem_K_iff]
    exact ⟨by simpa using hS.C₁_subset hx.1, by simpa using AppC.zero_mem hS.solid_P₂.1⟩
  have hxb : (x.1, (0 : X₂)) - x ∈ P₁ ×ˢ (-P₂) := by
    rw [sub_mem_K_iff]
    exact ⟨by simpa using AppC.zero_mem hS.solid_P₁.1, by simpa using hS.C₂_subset hx.2⟩
  obtain ⟨L, hL, hLE⟩ := exists_tendsto_axis₂ hS hx.2
  obtain ⟨U, hU, hUE⟩ := exists_tendsto_axis₁ hS hx.1
  rw [sub_mem_K_iff] at hLE hUE
  have hint₁ : xhat₁ ∈ interior P₁ := interior_mono hS.C₁_subset hS.h3_mem₁
  have hint₂ : xhat₂ ∈ interior P₂ := interior_mono hS.C₂_subset hS.h3_mem₂
  have hev₁ := eventually_sub_mem_of_tendsto hS.solid_P₁.1
    ((continuous_fst.tendsto _).comp hU) hint₁ (by simpa using hUE.1)
  have hev₂ := eventually_sub_mem_of_tendsto hS.solid_P₂.1
    ((continuous_snd.tendsto _).comp hL) hint₂ (by simpa using hLE.2)
  have hevI : ∀ᶠ n in atTop, S^[n] x ∈ I := by
    filter_upwards [hev₁, hev₂] with n h₁ h₂
    have hw := hS.mapsTo.iterate n hx
    have hlo := iterate_sub_mem_of_sub_mem hS ha0 hx hax n
    have hhi := iterate_sub_mem_of_sub_mem hS hx hb0 hxb n
    rw [sub_mem_K_iff] at hlo hhi
    refine ⟨hw, ?_, ?_⟩
    · rw [sub_mem_K_iff]
      refine ⟨by simpa using hS.C₁_subset hw.1, ?_⟩
      have := AppC.add_mem hS.solid_P₂.1 h₂ hlo.2
      simpa [Function.comp, sub_add_sub_cancel] using this
    · rw [sub_mem_K_iff]
      refine ⟨?_, by simpa using hS.C₂_subset hw.2⟩
      have := AppC.add_mem hS.solid_P₁.1 h₁ hhi.1
      simpa [Function.comp, sub_add_sub_cancel] using this
  obtain ⟨N, hN⟩ := eventually_atTop.1 hevI
  refine eventually_atTop.2 ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine subset_closure ⟨S^[m] x, hN m (by omega), ?_⟩
  simp only [Function.iterate_succ_apply']

/-- **Monotone iteration.** The orbit of a sub-equilibrium `y ≤_K S(y)` in `C` converges to a
fixed point `L ∈ C` that lies above the orbit and below every fixed point above `y`. -/
theorem exists_tendsto_iterate_of_sub_mem (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    {y : X₁ × X₂} (hy : y ∈ C₁ ×ˢ C₂) (hsub : S y - y ∈ P₁ ×ˢ (-P₂)) :
    ∃ L ∈ C₁ ×ˢ C₂, Tendsto (fun n : ℕ => S^[n] y) atTop (𝓝 L) ∧ S L = L ∧
      (∀ n : ℕ, L - S^[n] y ∈ P₁ ×ˢ (-P₂)) ∧
      ∀ p ∈ C₁ ×ˢ C₂, S p = p → p - y ∈ P₁ ×ˢ (-P₂) → p - L ∈ P₁ ×ˢ (-P₂) := by
  have hK := isCone_K hS
  have hinc : ∀ n : ℕ, S^[n + 1] y - S^[n] y ∈ P₁ ×ˢ (-P₂) := by
    intro n
    have := iterate_sub_mem_of_sub_mem hS hy (hS.mapsTo hy) hsub n
    rwa [← Function.iterate_succ_apply] at this
  obtain ⟨L, hL, hub⟩ := AppC.exists_tendsto_of_monotone hK hinc
    (isCompact_closure_range_iterate hS hy)
  have hLC : L ∈ C₁ ×ˢ C₂ :=
    (isClosed_prod_of_isCompetitionSystem hS).mem_of_tendsto hL
      (Eventually.of_forall fun n => hS.mapsTo.iterate n hy)
  refine ⟨L, hLC, hL, ?_, hub, ?_⟩
  · have h1 : Tendsto (fun n : ℕ => S (S^[n] y)) atTop (𝓝 (S L)) :=
      ((hS.continuousOn L hLC).tendsto).comp (tendsto_nhdsWithin_iff.2
        ⟨hL, Eventually.of_forall fun n => hS.mapsTo.iterate n hy⟩)
    have h2 : Tendsto (fun n : ℕ => S (S^[n] y)) atTop (𝓝 L) := by
      have := (tendsto_add_atTop_iff_nat 1).2 hL
      refine this.congr fun n => ?_
      rw [Function.iterate_succ_apply']
    exact tendsto_nhds_unique h1 h2
  · intro p hp hfix hpy
    have hn : ∀ n : ℕ, p - S^[n] y ∈ P₁ ×ˢ (-P₂) := fun n => by
      have := iterate_sub_mem_of_sub_mem hS hy hp hpy n
      rwa [Function.iterate_fixed hfix] at this
    exact AppC.sub_mem_of_tendsto hK hL tendsto_const_nhds hn

/-- A fixed point in `C` lies in `I = [E₂, E₁]_K` (its omega limit set is itself). -/
theorem mem_orderIntervalK_of_fixed (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    {p : X₁ × X₂} (hp : p ∈ C₁ ×ˢ C₂) (hfix : S p = p) :
    p ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0) := by
  refine omegaLimit_subset_orderIntervalK hS p hp ?_
  rw [mem_omegaLimit_singleton_iff_mapClusterPt]
  have h : Tendsto (fun n : ℕ => S^[n] p) atTop (𝓝 p) := by
    simp only [Function.iterate_fixed hfix]
    exact tendsto_const_nhds
  exact h.mapClusterPt

omit [NormedSpace ℝ X₁] [NormedSpace ℝ X₂] in
/-- A subsequential limit of an orbit lies in its omega limit set. -/
private theorem mem_omegaLimit_of_tendsto_subseq {x c : X₁ × X₂} {ψ : ℕ → ℕ}
    (hψ : Tendsto ψ atTop atTop) (hc : Tendsto (fun k => S^[ψ k] x) atTop (𝓝 c)) :
    c ∈ omegaLimit atTop (fun n : ℕ => S^[n]) {x} := by
  rw [mem_omegaLimit_singleton_iff_mapClusterPt]
  exact MapClusterPt.of_comp hψ hc.mapClusterPt

/-- If `L₁ ≥ τ u₁` with `τ > 0` and `u₁ ∈ X₁⁺ \ {0}`, then `L₁ ≠ 0`. -/
private theorem ne_zero_of_sub_smul_mem {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : Set X} (hP : IsCone P) {u L : X} (hu : u ∈ P) (hu0 : u ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    (h : L - τ • u ∈ P) : L ≠ 0 := by
  intro hL
  rw [hL, zero_sub] at h
  have := AppC.eq_zero_of_neg_mem hP (AppC.smul_mem hP hτ.le hu) h
  exact hu0 ((smul_eq_zero.1 this).resolve_left hτ.ne')

section E4

variable {δ : ℝ} {u₁ : X₁}

/-- Under (E.4), `y_τ = (τ u₁, x̂₂)` is a sub-equilibrium for `0 ≤ τ ≤ 1`. -/
private theorem sub_mem_map_of_E4 (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hδ : 0 < δ) (hu₁ : u₁ ∈ C₁)
    (hE4 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₂ ∈ C₂,
      ‖((0 : X₁), x₂) - ((0 : X₁), xhat₂)‖ ≤ δ → (S (t • u₁, x₂)).1 - t • u₁ ∈ P₁)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (τ • u₁, xhat₂) ∈ C₁ ×ˢ C₂ ∧ S (τ • u₁, xhat₂) - (τ • u₁, xhat₂) ∈ P₁ ×ˢ (-P₂) := by
  have hxC : xhat₂ ∈ C₂ := interior_subset hS.h3_mem₂
  have hyC : (τ • u₁, xhat₂) ∈ C₁ ×ˢ C₂ := ⟨AppC.smul_mem hS.solid_C₁.1 hτ.1 hu₁, hxC⟩
  refine ⟨hyC, ?_⟩
  have hE₂C : ((0 : X₁), xhat₂) ∈ C₁ ×ˢ C₂ := ⟨AppC.zero_mem hS.solid_C₁.1, hxC⟩
  have hle : (τ • u₁, xhat₂) - ((0 : X₁), xhat₂) ∈ P₁ ×ˢ (-P₂) := by
    rw [sub_mem_K_iff]
    exact ⟨by simpa using hS.C₁_subset hyC.1, by simpa using AppC.zero_mem hS.solid_P₂.1⟩
  have h2 := sub_mem_of_sub_mem hS hE₂C hyC hle
  rw [hS.h3_fixed₂, sub_mem_K_iff] at h2
  rw [sub_mem_K_iff]
  exact ⟨hE4 τ hτ xhat₂ hxC (by simpa using hδ.le), h2.2⟩

/-- **Comparison with the second axis** (Step 2 of the book's proof of Proposition E.1.9):
for `x ∈ C` with `x_i ≠ 0`, `S^{k+M}(x) ≥_K (τ u₁, (S^{k+M}(0, x₂))₂)` for some `τ ∈ (0, 1]`,
`M` and all `k`. -/
private theorem exists_iterate_sub_mem_of_E4 (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hδ : 0 < δ) (hu₁ : u₁ ∈ C₁)
    (hE4 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₂ ∈ C₂,
      ‖((0 : X₁), x₂) - ((0 : X₁), xhat₂)‖ ≤ δ → (S (t • u₁, x₂)).1 - t • u₁ ∈ P₁)
    {x : X₁ × X₂} (hx : x ∈ C₁ ×ˢ C₂) (hx1 : x.1 ≠ 0) (hx2 : x.2 ≠ 0) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ ∃ M : ℕ, ∀ k : ℕ,
      S^[k + M] x - (τ • u₁, (S^[k + M] ((0 : X₁), x.2)).2) ∈ P₁ ×ˢ (-P₂) := by
  have hK := isCone_K hS
  have hnP₂ := isCone_neg hS.solid_P₂.1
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
  refine ⟨t, ht0, min_le_right _ _, M, fun k => ?_⟩
  rw [Function.iterate_add_apply]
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

/-- Every subsequential limit `c` of an orbit `Sⁿ(x)`, `x_i ≠ 0`, lies above `Sʲ(y_τ)` for all
`j`, for some `τ ∈ (0, 1]`. -/
private theorem exists_sub_iterate_mem_of_E4 (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hδ : 0 < δ) (hu₁ : u₁ ∈ C₁)
    (hE4 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₂ ∈ C₂,
      ‖((0 : X₁), x₂) - ((0 : X₁), xhat₂)‖ ≤ δ → (S (t • u₁, x₂)).1 - t • u₁ ∈ P₁)
    {x : X₁ × X₂} (hx : x ∈ C₁ ×ˢ C₂) (hx1 : x.1 ≠ 0) (hx2 : x.2 ≠ 0) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ ∀ ψ : ℕ → ℕ, Tendsto ψ atTop atTop → ∀ c : X₁ × X₂,
      Tendsto (fun k => S^[ψ k] x) atTop (𝓝 c) →
        ∀ j : ℕ, c - S^[j] (τ • u₁, xhat₂) ∈ P₁ ×ˢ (-P₂) := by
  obtain ⟨τ, hτ, hτ1, M, hcomp⟩ := exists_iterate_sub_mem_of_E4 hS hδ hu₁ hE4 hx hx1 hx2
  refine ⟨τ, hτ, hτ1, fun ψ hψ c hc j => ?_⟩
  have hK := isCone_K hS
  set z : ℕ → X₂ := fun m => (S^[m] ((0 : X₁), x.2)).2 with hzdef
  have hzC : ∀ m, z m ∈ C₂ := fun m =>
    (hS.h3_mapsTo₂.iterate m (x := ((0 : X₁), x.2)) ⟨mem_singleton _, hx.2⟩).2
  have hz : Tendsto z atTop (𝓝 xhat₂) :=
    (continuous_snd.tendsto _).comp (hS.h3_tendsto₂ x.2 ⟨hx.2, hx2⟩)
  have htu : τ • u₁ ∈ C₁ := AppC.smul_mem hS.solid_C₁.1 hτ.le hu₁
  have hyC : (τ • u₁, xhat₂) ∈ C₁ ×ˢ C₂ := ⟨htu, interior_subset hS.h3_mem₂⟩
  have hψj : Tendsto (fun k => ψ k - j) atTop atTop := (tendsto_sub_atTop_nat j).comp hψ
  have harg : Tendsto (fun k => (τ • u₁, z (ψ k - j))) atTop (𝓝[C₁ ×ˢ C₂] (τ • u₁, xhat₂)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.prodMk_nhds (hz.comp hψj),
      Eventually.of_forall fun k => ⟨htu, hzC _⟩⟩
  have hg : Tendsto (fun k => S^[j] (τ • u₁, z (ψ k - j))) atTop
      (𝓝 (S^[j] (τ • u₁, xhat₂))) :=
    ((hS.continuousOn.iterate hS.mapsTo j) _ hyC).tendsto.comp harg
  refine (AppC.isClosed hK).mem_of_tendsto (hc.sub hg) ?_
  filter_upwards [hψ.eventually_ge_atTop (j + M)] with k hk
  have hm := hcomp (ψ k - j - M)
  rw [show ψ k - j - M + M = ψ k - j by omega] at hm
  have hxm : S^[ψ k - j] x ∈ C₁ ×ˢ C₂ := hS.mapsTo.iterate _ hx
  have hqC : (τ • u₁, z (ψ k - j)) ∈ C₁ ×ˢ C₂ := ⟨htu, hzC _⟩
  have := iterate_sub_mem_of_sub_mem hS hqC hxm hm j
  rwa [← Function.iterate_add_apply, show j + (ψ k - j) = ψ k by omega] at this

/-- A positive fixed point above some `y_τ`, `0 < τ ≤ 1`, lies above `y₁ = (u₁, x̂₂)`
(a supremum argument with (H4) and (E.4)). -/
private theorem sub_mem_of_fixed_of_E4 (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hδ : 0 < δ) (hu₁ : u₁ ∈ C₁) (hu₁0 : u₁ ≠ 0)
    (hE4 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₂ ∈ C₂,
      ‖((0 : X₁), x₂) - ((0 : X₁), xhat₂)‖ ≤ δ → (S (t • u₁, x₂)).1 - t • u₁ ∈ P₁)
    {e : X₂} (he : e ≠ 0) {p : X₁ × X₂} (hp : p ∈ interior (C₁ ×ˢ C₂)) (hfix : S p = p)
    {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hpτ : p - (τ • u₁, xhat₂) ∈ P₁ ×ˢ (-P₂)) :
    p - (u₁, xhat₂) ∈ P₁ ×ˢ (-P₂) := by
  have hpC : p ∈ C₁ ×ˢ C₂ := interior_subset hp
  have hxC : xhat₂ ∈ C₂ := interior_subset hS.h3_mem₂
  rw [sub_mem_K_iff] at hpτ ⊢
  refine ⟨?_, hpτ.2⟩
  -- the interior step
  have step : ∀ σ : ℝ, 0 < σ → σ ≤ 1 → p.1 - σ • u₁ ∈ P₁ → p.1 - σ • u₁ ∈ interior P₁ := by
    intro σ hσ hσ1 hσp
    have hwC : (σ • u₁, xhat₂) ∈ C₁ ×ˢ C₂ := ⟨AppC.smul_mem hS.solid_C₁.1 hσ.le hu₁, hxC⟩
    have hpw : p - (σ • u₁, xhat₂) ∈ P₁ ×ˢ (-P₂) := sub_mem_K_iff.2 ⟨hσp, hpτ.2⟩
    by_cases hpw0 : p - (σ • u₁, xhat₂) = 0
    · exfalso
      have hpe : p = (σ • u₁, xhat₂) := sub_eq_zero.1 hpw0
      have hE₂C : ((0 : X₁), xhat₂) ∈ C₁ ×ˢ C₂ := ⟨AppC.zero_mem hS.solid_C₁.1, hxC⟩
      have hd : p - ((0 : X₁), xhat₂) ∈ P₁ ×ˢ (-P₂) \ {0} := by
        refine ⟨sub_mem_K_iff.2 ⟨?_, ?_⟩, ?_⟩
        · rw [hpe]
          simpa using AppC.smul_mem hS.solid_P₁.1 hσ.le (hS.C₁_subset hu₁)
        · rw [hpe]
          simpa using AppC.zero_mem hS.solid_P₂.1
        · intro h0
          have h0' : p - ((0 : X₁), xhat₂) = 0 := h0
          rw [hpe] at h0'
          have := congrArg Prod.fst h0'
          simp only [Prod.fst_sub, Prod.fst_zero, sub_zero] at this
          exact hu₁0 ((smul_eq_zero.1 this).resolve_left hσ.ne')
      have := hS.h4_strong _ hE₂C p hpC hd (Or.inr hp)
      rw [hfix, hS.h3_fixed₂, interior_prod_eq] at this
      have h2 := this.2
      rw [hpe] at h2
      simp only [Prod.snd_sub, sub_self] at h2
      exact AppC.zero_notMem_interior (isCone_neg hS.solid_P₂.1) he h2
    · have := hS.h4_strong _ hwC p hpC ⟨hpw, hpw0⟩ (Or.inr hp)
      rw [hfix, interior_prod_eq] at this
      have h4 := hE4 σ ⟨hσ.le, hσ1⟩ xhat₂ hxC (by simpa using hδ.le)
      have := AppC.add_mem_interior hS.solid_P₁.1 h4 this.1
      convert this using 1
      simp only [Prod.fst_sub]
      abel
  -- the supremum argument
  set A : Set ℝ := {s | s ∈ Icc τ 1 ∧ p.1 - s • u₁ ∈ P₁} with hA
  have hAc : IsClosed A :=
    isClosed_Icc.inter ((AppC.isClosed hS.solid_P₁.1).preimage
      (continuous_const.sub (continuous_id.smul continuous_const)))
  have hAne : A.Nonempty := ⟨τ, ⟨le_rfl, hτ1⟩, hpτ.1⟩
  have hAbdd : BddAbove A := ⟨1, fun s hs => hs.1.2⟩
  have hσA := hAc.csSup_mem hAne hAbdd
  set σ := sSup A with hσ
  rcases eq_or_lt_of_le hσA.1.2 with h1 | h1
  · simpa [h1] using hσA.2
  · exfalso
    have hσ0 : 0 < σ := lt_of_lt_of_le hτ hσA.1.1
    obtain ⟨ε, hε, hεmem⟩ := AppC.exists_sub_smul_mem_of_mem_interior
      (step σ hσ0 h1.le hσA.2) u₁
    set r := min ε (1 - σ) with hr
    have hr0 : 0 < r := lt_min hε (by linarith)
    have hrA : σ + r ∈ A := by
      refine ⟨⟨by linarith [hσA.1.1], by linarith [min_le_right ε (1 - σ)]⟩, ?_⟩
      have := hεmem r hr0.le (min_le_left _ _)
      rwa [sub_sub, ← add_smul] at this
    have := le_csSup hAbdd hrA
    linarith

end E4

/-- **The lower fixed point under (E.4)**: `E_lo = lim Sⁿ(u₁, x̂₂)` is a fixed point in `C`
with `E_lo ≥_K E₂` and nonzero first component, and every subsequential limit of an orbit
`Sⁿ(x)`, `x_i ≠ 0`, lies above `E_lo`. (`X₂ ≠ 0` is used to exclude a degenerate case.) -/
theorem exists_lowerFixed_of_E4 (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hE4 : ∃ δ > 0, ∃ u₁ ∈ C₁ \ {0}, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₂ ∈ C₂,
      ‖((0 : X₁), x₂) - ((0 : X₁), xhat₂)‖ ≤ δ → (S (t • u₁, x₂)).1 - t • u₁ ∈ P₁)
    {e : X₂} (he : e ≠ 0) :
    ∃ Elo ∈ C₁ ×ˢ C₂, S Elo = Elo ∧ Elo.1 ≠ 0 ∧ Elo - ((0 : X₁), xhat₂) ∈ P₁ ×ˢ (-P₂) ∧
      (∃ y ∈ C₁ ×ˢ C₂, y.1 ≠ 0 ∧ y.2 ≠ 0 ∧ Tendsto (fun n : ℕ => S^[n] y) atTop (𝓝 Elo)) ∧
      ∀ x ∈ C₁ ×ˢ C₂, x.1 ≠ 0 → x.2 ≠ 0 → ∀ ψ : ℕ → ℕ, Tendsto ψ atTop atTop →
        ∀ c : X₁ × X₂, Tendsto (fun k => S^[ψ k] x) atTop (𝓝 c) →
          c - Elo ∈ P₁ ×ˢ (-P₂) := by
  obtain ⟨δ, hδ, u₁, ⟨hu₁, hu₁0⟩, hE4⟩ := hE4
  have hu₁0' : u₁ ≠ 0 := hu₁0
  have hK := isCone_K hS
  have hx₂0 : xhat₂ ≠ 0 := fun h =>
    AppC.zero_notMem_interior hS.solid_C₂.1 he (h ▸ hS.h3_mem₂)
  obtain ⟨hyC, hsub⟩ := sub_mem_map_of_E4 hS hδ hu₁ hE4 (τ := 1) ⟨zero_le_one, le_rfl⟩
  rw [one_smul] at hyC hsub
  obtain ⟨Elo, hEC, hlim, hfix, hub, hmin⟩ := exists_tendsto_iterate_of_sub_mem hS hyC hsub
  have hEy : Elo - (u₁, xhat₂) ∈ P₁ ×ˢ (-P₂) := by simpa using hub 0
  have hE1 : Elo.1 ≠ 0 := by
    refine ne_zero_of_sub_smul_mem hS.solid_P₁.1 (hS.C₁_subset hu₁) hu₁0' one_pos ?_
    simpa using (sub_mem_K_iff.1 hEy).1
  have hyE₂ : (u₁, xhat₂) - ((0 : X₁), xhat₂) ∈ P₁ ×ˢ (-P₂) := by
    rw [sub_mem_K_iff]
    exact ⟨by simpa using hS.C₁_subset hu₁, by simpa using AppC.zero_mem hS.solid_P₂.1⟩
  refine ⟨Elo, hEC, hfix, hE1, AppC.sub_mem_trans hK hyE₂ hEy,
    ⟨(u₁, xhat₂), hyC, hu₁0', hx₂0, hlim⟩, ?_⟩
  intro x hx hx1 hx2 ψ hψ c hc
  obtain ⟨τ, hτ, hτ1, hbound⟩ := exists_sub_iterate_mem_of_E4 hS hδ hu₁ hE4 hx hx1 hx2
  obtain ⟨hyτC, hsubτ⟩ := sub_mem_map_of_E4 hS hδ hu₁ hE4 (τ := τ) ⟨hτ.le, hτ1⟩
  obtain ⟨L, hLC, hLlim, hLfix, hLub, -⟩ := exists_tendsto_iterate_of_sub_mem hS hyτC hsubτ
  have hcL : c - L ∈ P₁ ×ˢ (-P₂) :=
    AppC.sub_mem_of_tendsto hK hLlim tendsto_const_nhds fun j => hbound ψ hψ c hc j
  have hLτ : L - (τ • u₁, xhat₂) ∈ P₁ ×ˢ (-P₂) := by simpa using hLub 0
  have hL1 : L.1 ≠ 0 :=
    ne_zero_of_sub_smul_mem hS.solid_P₁.1 (hS.C₁_subset hu₁) hu₁0' hτ (sub_mem_K_iff.1 hLτ).1
  rcases fixed_mem_orderIntervalK_cases hS hLC hLfix with h | h | h | h
  · exact absurd (by rw [h]; rfl) hL1
  · -- `L = E₁`, and `E_lo ≤_K E₁`
    have hEI := mem_orderIntervalK_of_fixed hS hEC hfix
    rw [h] at hcL
    exact AppC.sub_mem_trans hK hEI.2.2 hcL
  · exact absurd (by rw [h]) hL1
  · have := hmin L hLC hLfix
      (sub_mem_of_fixed_of_E4 hS hδ hu₁ hu₁0' hE4 he h hLfix hτ hτ1 hLτ)
    exact AppC.sub_mem_trans hK this hcL

/-- **Lam–Lou, Proposition E.1.9 under condition 1 ((E.4))**, proved by monotone iteration
(without Theorem E.1.7). -/
theorem prop_E_1_9_of_E4 (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hnofix : ∀ x ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0),
      S x = x → x = 0 ∨ x = (xhat₁, 0) ∨ x = (0, xhat₂))
    (hE4 : ∃ δ > 0, ∃ u₁ ∈ C₁ \ {0}, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₂ ∈ C₂,
      ‖((0 : X₁), x₂) - ((0 : X₁), xhat₂)‖ ≤ δ → (S (t • u₁, x₂)).1 - t • u₁ ∈ P₁) :
    ∀ x ∈ C₁ ×ˢ C₂, x.1 ≠ 0 → x.2 ≠ 0 →
      Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 (xhat₁, (0 : X₂))) := by
  intro x hx hx1 hx2
  have hK := isCone_K hS
  obtain ⟨Elo, hEC, hfix, hE1, -, -, hbound⟩ := exists_lowerFixed_of_E4 hS hE4 hx2
  have hEeq : Elo = (xhat₁, 0) := by
    rcases hnofix Elo (mem_orderIntervalK_of_fixed hS hEC hfix) hfix with h | h | h
    · exact absurd (by rw [h]; rfl) hE1
    · exact h
    · exact absurd (by rw [h]) hE1
  refine AppC.tendsto_of_isCompact_of_unique (isCompact_closure_range_iterate hS hx)
    (fun n => subset_closure (mem_range_self n)) _ fun ψ hψ w hw => ?_
  have h1 : w - (xhat₁, 0) ∈ P₁ ×ˢ (-P₂) := hEeq ▸ hbound x hx hx1 hx2 ψ hψ w hw
  have h2 := (omegaLimit_subset_orderIntervalK hS x hx
    (mem_omegaLimit_of_tendsto_subseq hψ hw)).2.2
  exact AppC.eq_of_sub_mem_of_sub_mem hK h2 h1

/-- **Lam–Lou, Corollary E.1.10 when condition 1 holds at `E₂` and at `E₁`**, proved by monotone
iteration (without Theorem E.1.7). -/
theorem cor_E_1_10_of_E4 (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hE₂ : ∃ δ > 0, ∃ u₁ ∈ C₁ \ {0}, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₂ ∈ C₂,
      ‖((0 : X₁), x₂) - ((0 : X₁), xhat₂)‖ ≤ δ → (S (t • u₁, x₂)).1 - t • u₁ ∈ P₁)
    (hE₁ : ∃ δ > 0, ∃ u₂ ∈ C₂ \ {0}, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₁ ∈ C₁,
      ‖(x₁, (0 : X₂)) - (xhat₁, (0 : X₂))‖ ≤ δ → (S (x₁, t • u₂)).2 - t • u₂ ∈ P₂) :
    ∃ Es ∈ interior (C₁ ×ˢ C₂), S Es = Es := by
  obtain ⟨-, -, u₂, ⟨-, hu₂0⟩, -⟩ := id hE₁
  obtain ⟨Elo, hEC, hfix, hE1, -, ⟨y, hyC, hy1, hy2, hylim⟩, -⟩ :=
    exists_lowerFixed_of_E4 hS hE₂ (e := u₂) hu₂0
  rcases fixed_mem_orderIntervalK_cases hS hEC hfix with h | h | h | h
  · exact absurd (by rw [h]; rfl) hE1
  · exact absurd (h ▸ hylim) (not_tendsto_E₁_of_E4 hS hE₁ y hyC hy1 hy2)
  · exact absurd (by rw [h]) hE1
  · exact ⟨Elo, h, hfix⟩

end ReactionDiffusionLib.LamLou.AppE

end
