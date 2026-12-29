/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Connected.Clopen
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Chains of short steps in a connected open set (internal)

A *Harnack chain* joins two points of a compact subset `K` of a connected open set `Ω` by
finitely many short steps that stay in a fixed compact subset of `Ω`. This is the spatial part of
the passage from a local Harnack inequality to Lam–Lou, Theorem 1.2.5, (1.17) ("For each compact
set `K ⊂ Ω` and `δ > 0`, there exists a `C_1 = C_1(K)` such that ...").

* `ChainIn C r L x y`: a sequence `w : ℕ → E` in `C` with `w 0 = x`, `w k = y` for `k ≥ L`
  and steps of length at most `r`.
* `exists_uniform_chainIn`: for `Ω` open and preconnected in a proper real normed space and
  `K ⊆ Ω` compact, there are a compact `C` with `K ⊆ C ⊆ Ω` and constants `ℓ`, `S` such that, for
  every `r > 0`, any two points of `K` are joined by an `r`-chain in `C` with at most `ℓ / r + S`
  steps. The bound linear in `1 / r` is what the time stepping needs: `ℓ / r` steps of time
  length `≈ r²` take time `≈ ℓ r → 0`.

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem
  1.2.5, (1.17), pp. 11–12.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01KS

open Set Metric

variable {E : Type*} [NormedAddCommGroup E]

/-- An `r`-chain in `C` from `x` to `y` that has reached `y` by step `L`: `w 0 = x`,
`w k = y` for `k ≥ L`, every `w k ∈ C` and `dist (w (k + 1)) (w k) ≤ r`. -/
@[expose] def ChainIn (C : Set E) (r : ℝ) (L : ℕ) (x y : E) : Prop :=
  ∃ w : ℕ → E, w 0 = x ∧ (∀ k, L ≤ k → w k = y) ∧ (∀ k, w k ∈ C) ∧
    ∀ k, dist (w (k + 1)) (w k) ≤ r

namespace ChainIn

variable {C C' : Set E} {r : ℝ} {L L' : ℕ} {x y z : E}

theorem mono (hC : C ⊆ C') (hL : L ≤ L') (h : ChainIn C r L x y) : ChainIn C' r L' x y := by
  obtain ⟨w, h0, hw, hwC, hd⟩ := h
  exact ⟨w, h0, fun k hk => hw k (hL.trans hk), fun k => hC (hwC k), hd⟩

theorem symm (h : ChainIn C r L x y) : ChainIn C r L y x := by
  obtain ⟨w, h0, hw, hwC, hd⟩ := h
  refine ⟨fun k => w (L - k), by simpa using hw L le_rfl, fun k hk => ?_, fun k => hwC _,
    fun k => ?_⟩
  · simp only [Nat.sub_eq_zero_of_le hk, h0]
  · rcases lt_or_ge k L with hk | hk
    · have h1 : L - k = L - (k + 1) + 1 := by omega
      simp only
      rw [h1, dist_comm]
      exact hd _
    · have h1 : L - (k + 1) = 0 := by omega
      have h2 : L - k = 0 := by omega
      simp only
      rw [h1, h2, dist_self]
      exact dist_nonneg.trans (hd 0)

theorem trans {L₁ L₂ : ℕ} (h₁ : ChainIn C r L₁ x y) (h₂ : ChainIn C r L₂ y z) :
    ChainIn C r (L₁ + L₂) x z := by
  obtain ⟨w₁, h0₁, hw₁, hC₁, hd₁⟩ := h₁
  obtain ⟨w₂, h0₂, hw₂, hC₂, hd₂⟩ := h₂
  refine ⟨fun k => if k ≤ L₁ then w₁ k else w₂ (k - L₁), by simp [h0₁], fun k hk => ?_,
    fun k => ?_, fun k => ?_⟩
  · by_cases hk1 : k ≤ L₁
    · have hk' : k = L₁ := by omega
      simp only [hk1, ↓reduceIte]
      rw [hk', hw₁ L₁ le_rfl, ← h0₂]
      exact hw₂ 0 (by omega)
    · simp only [hk1, ↓reduceIte]
      exact hw₂ _ (by omega)
  · simp only
    split_ifs
    exacts [hC₁ k, hC₂ _]
  · by_cases h1 : k + 1 ≤ L₁
    · have h2 : k ≤ L₁ := by omega
      simp only [h1, h2, ↓reduceIte]
      exact hd₁ k
    · by_cases h2 : k ≤ L₁
      · have hk : k = L₁ := by omega
        simp only [h1, h2, ↓reduceIte]
        rw [hk, hw₁ L₁ le_rfl, ← h0₂, show L₁ + 1 - L₁ = 0 + 1 by omega]
        exact hd₂ 0
      · simp only [h1, h2, ↓reduceIte]
        rw [show k + 1 - L₁ = k - L₁ + 1 by omega]
        exact hd₂ _

end ChainIn

variable [NormedSpace ℝ E]

/-- A segment contained in `C` gives an `r`-chain with `⌈dist x y / r⌉₊` steps. -/
theorem chainIn_segment {C : Set E} {r : ℝ} (hr : 0 < r) {x y : E} (hseg : segment ℝ x y ⊆ C) :
    ChainIn C r ⌈dist x y / r⌉₊ x y := by
  set N := ⌈dist x y / r⌉₊ with hNdef
  have hdist : dist x y ≤ N * r := by
    have := Nat.le_ceil (dist x y / r)
    rwa [div_le_iff₀ hr] at this
  refine ⟨fun k => x + (((min k N : ℕ) : ℝ) / (N : ℝ)) • (y - x), by simp, fun k hk => ?_,
    fun k => ?_, fun k => ?_⟩
  · rcases Nat.eq_zero_or_pos N with hN | hN
    · have hxy : x = y := by
        rw [hN, Nat.cast_zero, zero_mul] at hdist
        exact dist_le_zero.mp hdist
      simp [hxy]
    · have hmin : min k N = N := min_eq_right hk
      have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      simp [hmin, hN']
  · apply hseg
    rw [segment_eq_image']
    refine ⟨((min k N : ℕ) : ℝ) / (N : ℝ), ⟨by positivity, ?_⟩, rfl⟩
    exact div_le_one_of_le₀ (Nat.cast_le.mpr (min_le_right _ _)) (Nat.cast_nonneg _)
  · simp only
    rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, ← dist_eq_norm']
    have key : |((min (k + 1) N : ℕ) : ℝ) / N - ((min k N : ℕ) : ℝ) / N| ≤ 1 / N := by
      rcases le_or_gt N k with h | h
      · rw [min_eq_right (by omega), min_eq_right h, sub_self, abs_zero]
        positivity
      · rw [min_eq_left (by omega : k + 1 ≤ N), min_eq_left h.le, ← sub_div]
        push_cast
        rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
    calc |((min (k + 1) N : ℕ) : ℝ) / N - ((min k N : ℕ) : ℝ) / N| * dist x y
        ≤ 1 / N * (N * r) := mul_le_mul key hdist dist_nonneg (by positivity)
      _ ≤ r := by
        rcases eq_or_ne (N : ℝ) 0 with h | h
        · simp [h, hr.le]
        · rw [one_div, inv_mul_cancel_left₀ h]

/-- `x` and `y` are joined inside `Ω`: there are a compact `C ⊆ Ω` and constants `ℓ`, `S` such
that for every `r > 0` some `r`-chain in `C` from `x` to `y` has at most `ℓ / r + S` steps. -/
@[expose] def Joinable (Ω : Set E) (x y : E) : Prop :=
  ∃ C : Set E, IsCompact C ∧ C ⊆ Ω ∧ ∃ ℓ S : ℝ, ∀ r > 0, ∃ L : ℕ,
    (L : ℝ) ≤ ℓ / r + S ∧ ChainIn C r L x y

namespace Joinable

variable {Ω : Set E} {x y z : E}

omit [NormedSpace ℝ E] in
theorem symm (h : Joinable Ω x y) : Joinable Ω y x := by
  obtain ⟨C, hC, hCΩ, ℓ, S, h⟩ := h
  refine ⟨C, hC, hCΩ, ℓ, S, fun r hr => ?_⟩
  obtain ⟨L, hL, hch⟩ := h r hr
  exact ⟨L, hL, hch.symm⟩

omit [NormedSpace ℝ E] in
theorem trans (h₁ : Joinable Ω x y) (h₂ : Joinable Ω y z) : Joinable Ω x z := by
  obtain ⟨C₁, hC₁, hC₁Ω, ℓ₁, S₁, h₁⟩ := h₁
  obtain ⟨C₂, hC₂, hC₂Ω, ℓ₂, S₂, h₂⟩ := h₂
  refine ⟨C₁ ∪ C₂, hC₁.union hC₂, union_subset hC₁Ω hC₂Ω, ℓ₁ + ℓ₂, S₁ + S₂, fun r hr => ?_⟩
  obtain ⟨L₁, hL₁, hch₁⟩ := h₁ r hr
  obtain ⟨L₂, hL₂, hch₂⟩ := h₂ r hr
  refine ⟨L₁ + L₂, ?_, (hch₁.mono subset_union_left le_rfl).trans
    (hch₂.mono subset_union_right le_rfl)⟩
  push_cast
  rw [add_div]
  linarith

theorem of_mem_ball [ProperSpace E] {ε : ℝ} (hε : closedBall x ε ⊆ Ω)
    (hy : y ∈ closedBall x ε) : Joinable Ω x y := by
  refine ⟨closedBall x ε, isCompact_closedBall x ε, hε, dist x y, 1, fun r hr => ?_⟩
  refine ⟨⌈dist x y / r⌉₊, (Nat.ceil_lt_add_one (by positivity)).le, chainIn_segment hr ?_⟩
  exact (convex_closedBall x ε).segment_subset (mem_closedBall_self
    (dist_nonneg.trans (mem_closedBall'.mp hy))) hy

end Joinable

/-- In a preconnected open subset of a proper real normed space any two points are joinable. -/
theorem joinable_of_isPreconnected [ProperSpace E] {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩc : IsPreconnected Ω) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) : Joinable Ω x y := by
  refine hΩc.induction₂ (Joinable Ω) (fun z hz => ?_) (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂)
    (fun _ _ _ _ h => h.symm) hx hy
  obtain ⟨ε, hε, hεΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hz)
  filter_upwards [nhdsWithin_le_nhds (closedBall_mem_nhds z hε)] with w hw
  exact Joinable.of_mem_ball hεΩ hw

/-- **Uniform chains.** For `Ω` open and preconnected in a proper real normed space and `K ⊆ Ω`
compact, there are a compact `C` with `K ⊆ C ⊆ Ω` and constants `ℓ`, `S` such that for every
`r > 0` any two points of `K` are joined by an `r`-chain in `C` with at most `ℓ / r + S` steps. -/
theorem exists_uniform_chainIn [ProperSpace E] {Ω K : Set E} (hΩ : IsOpen Ω)
    (hΩc : IsPreconnected Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : Set E, IsCompact C ∧ K ⊆ C ∧ C ⊆ Ω ∧ ∃ ℓ S : ℝ, ∀ r > 0, ∀ x ∈ K, ∀ y ∈ K,
      ∃ L : ℕ, (L : ℝ) ≤ ℓ / r + S ∧ ChainIn C r L x y := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨∅, isCompact_empty, subset_rfl, empty_subset _, 0, 0, fun _ _ x hx => hx.elim⟩
  have hε : ∀ z ∈ K, ∃ ε > 0, closedBall z ε ⊆ Ω := fun z hz =>
    Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds (hKΩ hz))
  choose! ε hεpos hεΩ using hε
  obtain ⟨t, htK, hKt⟩ := hK.elim_nhds_subcover (fun z => ball z (ε z))
    (fun z hz => ball_mem_nhds z (hεpos z hz))
  have hJ : ∀ z ∈ K, Joinable Ω z₀ z := fun z hz =>
    joinable_of_isPreconnected hΩ hΩc (hKΩ hz₀) (hKΩ hz)
  simp only [Joinable] at hJ
  choose! Cz hCz hCzΩ ℓz Sz hz using hJ
  set C : Set E := K ∪ ⋃ z ∈ t, (closedBall z (ε z) ∪ Cz z) with hCdef
  have hCc : IsCompact C := hK.union (t.isCompact_biUnion fun z hz =>
    (isCompact_closedBall _ _).union (hCz z (htK z hz)))
  have hCΩ : C ⊆ Ω := union_subset hKΩ (iUnion₂_subset fun z hz =>
    union_subset (hεΩ z (htK z hz)) (hCzΩ z (htK z hz)))
  have hballC : ∀ z ∈ t, closedBall z (ε z) ⊆ C := fun z hz =>
    subset_union_right.trans' (subset_biUnion_of_mem (u := fun z => closedBall z (ε z) ∪ Cz z) hz
      |>.trans' subset_union_left)
  have hCzC : ∀ z ∈ t, Cz z ⊆ C := fun z hz =>
    subset_union_right.trans' (subset_biUnion_of_mem (u := fun z => closedBall z (ε z) ∪ Cz z) hz
      |>.trans' subset_union_right)
  set ℓ : ℝ := ∑ z ∈ t, (2 * ε z + 2 * |ℓz z|) with hℓdef
  set S : ℝ := ∑ z ∈ t, 2 * |Sz z| + 2 with hSdef
  have hterm_nonneg : ∀ z ∈ t, 0 ≤ 2 * ε z + 2 * |ℓz z| := fun z hz => by
    have := hεpos z (htK z hz)
    positivity
  have hℓle : ∀ i ∈ t, ∀ j ∈ t, ε i + |ℓz i| + (ε j + |ℓz j|) ≤ ℓ := by
    intro i hi j hj
    have hi' := Finset.single_le_sum hterm_nonneg hi
    have hj' := Finset.single_le_sum hterm_nonneg hj
    have := hεpos i (htK i hi)
    have := hεpos j (htK j hj)
    rcases eq_or_ne i j with rfl | hij
    · linarith
    · have := Finset.add_le_sum hterm_nonneg hi hj hij
      linarith [abs_nonneg (ℓz i), abs_nonneg (ℓz j)]
  have hSle : ∀ i ∈ t, ∀ j ∈ t, |Sz i| + |Sz j| + 2 ≤ S := by
    intro i hi j hj
    have hnn : ∀ z ∈ t, 0 ≤ 2 * |Sz z| := fun z _ => by positivity
    rcases eq_or_ne i j with rfl | hij
    · have := Finset.single_le_sum hnn hi
      linarith
    · have := Finset.add_le_sum hnn hi hj hij
      linarith [abs_nonneg (Sz i), abs_nonneg (Sz j)]
  refine ⟨C, hCc, subset_union_left, hCΩ, ℓ, S, fun r hr x hx y hy => ?_⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hKt hx)
  obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp (hKt hy)
  have hxi' : x ∈ closedBall i (ε i) := ball_subset_closedBall hxi
  have hyj' : y ∈ closedBall j (ε j) := ball_subset_closedBall hyj
  -- `x → i`, along a segment in `closedBall i (ε i)`
  have hseg₁ : segment ℝ x i ⊆ C := ((convex_closedBall i (ε i)).segment_subset hxi'
    (mem_closedBall_self (hεpos i (htK i hi)).le)).trans (hballC i hi)
  have hseg₄ : segment ℝ j y ⊆ C := ((convex_closedBall j (ε j)).segment_subset
    (mem_closedBall_self (hεpos j (htK j hj)).le) hyj').trans (hballC j hj)
  have ch₁ := chainIn_segment hr hseg₁
  have ch₄ := chainIn_segment hr hseg₄
  obtain ⟨L₂, hL₂, ch₂⟩ := hz i (htK i hi) r hr
  obtain ⟨L₃, hL₃, ch₃⟩ := hz j (htK j hj) r hr
  have hc₁ : (⌈dist x i / r⌉₊ : ℝ) ≤ ε i / r + 1 := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ dist x i / r by positivity)
    have h2 : dist x i / r ≤ ε i / r :=
      div_le_div_of_nonneg_right (by simpa [dist_comm] using hxi') hr.le
    linarith
  have hc₄ : (⌈dist j y / r⌉₊ : ℝ) ≤ ε j / r + 1 := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ dist j y / r by positivity)
    have h2 : dist j y / r ≤ ε j / r :=
      div_le_div_of_nonneg_right (by simpa [dist_comm] using hyj') hr.le
    linarith
  refine ⟨⌈dist x i / r⌉₊ + L₂ + L₃ + ⌈dist j y / r⌉₊, ?_,
    (((ch₁.trans ((ch₂.mono (hCzC i hi) le_rfl).symm)).trans
      (ch₃.mono (hCzC j hj) le_rfl)).trans ch₄)⟩
  have hb₂ : ℓz i / r ≤ |ℓz i| / r := div_le_div_of_nonneg_right (le_abs_self _) hr.le
  have hb₃ : ℓz j / r ≤ |ℓz j| / r := div_le_div_of_nonneg_right (le_abs_self _) hr.le
  have hsum : (ε i + |ℓz i| + (ε j + |ℓz j|)) / r ≤ ℓ / r :=
    div_le_div_of_nonneg_right (hℓle i hi j hj) hr.le
  have hS := hSle i hi j hj
  have hSi := le_abs_self (Sz i)
  have hSj := le_abs_self (Sz j)
  push_cast
  simp only [add_div] at hsum
  linarith

end ReactionDiffusionLib.LamLou.Internal.Ch01KS

end
