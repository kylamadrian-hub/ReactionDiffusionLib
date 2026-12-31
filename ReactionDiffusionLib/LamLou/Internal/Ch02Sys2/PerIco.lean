/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The continuous periodic extension of a function on `S × [0, 1]` (internal)

Lam–Lou §2.3. For `u` continuous on `S × [0, 1]` with `u(x, 0) = u(x, 1)` on `S`,
`perIco u (x, t) = u(x, t mod 1)` (`toIcoMod`) is `1`-periodic in `t`, agrees with `u` on
`S × [0, 1]` and is continuous on `S × ℝ` (`continuousOn_perIco`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.perIco`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.perIco_eq`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.continuousOn_perIco`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Sys2

open Set Filter Topology

variable {E : Type*}

/-- The `1`-periodic extension `(x, t) ↦ u(x, t mod 1)`. -/
def perIco (u : E × ℝ → ℝ) (X : E × ℝ) : ℝ := u (X.1, toIcoMod one_pos 0 X.2)

theorem perIco_add_one (u : E × ℝ → ℝ) (x : E) (t : ℝ) :
    perIco u (x, t + 1) = perIco u (x, t) := by
  simp only [perIco, toIcoMod_add_right]

/-- On `S × [k, k + 1]` the extension is the shift of `u` by `k`. -/
theorem perIco_eq_shift {u : E × ℝ → ℝ} {S : Set E} (hper : ∀ x ∈ S, u (x, 0) = u (x, 1))
    (k : ℤ) : ∀ X ∈ S ×ˢ Icc (k : ℝ) (k + 1), perIco u X = u (X.1, X.2 - k) := by
  intro X hX
  obtain ⟨hx, h1, h2⟩ := hX
  rcases eq_or_lt_of_le h2 with h | h
  · have e : toIcoMod one_pos (0 : ℝ) X.2 = 0 := by
      rw [toIcoMod_eq_iff]
      exact ⟨⟨le_rfl, by norm_num⟩, k + 1, by rw [h]; simp⟩
    change u (X.1, toIcoMod one_pos 0 X.2) = u (X.1, X.2 - k)
    rw [e, h, add_sub_cancel_left]
    exact hper X.1 hx
  · have e : toIcoMod one_pos (0 : ℝ) X.2 = X.2 - k := by
      rw [toIcoMod_eq_iff]
      exact ⟨⟨by linarith, by linarith⟩, k, by simp⟩
    simp only [perIco, e]

/-- **The extension agrees with `u` on `S × [0, 1]`.** -/
theorem perIco_eq {u : E × ℝ → ℝ} {S : Set E} (hper : ∀ x ∈ S, u (x, 0) = u (x, 1)) :
    ∀ X ∈ S ×ˢ Icc (0 : ℝ) 1, perIco u X = u X := by
  intro X hX
  have h := perIco_eq_shift hper 0 X (by simpa using hX)
  simpa using h

/-- **Continuity of the periodic extension.** -/
theorem continuousOn_perIco [TopologicalSpace E] {u : E × ℝ → ℝ} {S : Set E}
    (hu : ContinuousOn u (S ×ˢ Icc 0 1))
    (hper : ∀ x ∈ S, u (x, 0) = u (x, 1)) : ContinuousOn (perIco u) (S ×ˢ univ) := by
  have hk : ∀ k : ℤ, ContinuousOn (perIco u) (S ×ˢ Icc (k : ℝ) (k + 1)) := by
    intro k
    have hg : ContinuousOn (fun X : E × ℝ => u (X.1, X.2 - k)) (S ×ˢ Icc (k : ℝ) (k + 1)) :=
      hu.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn
        fun X hX => ⟨hX.1, by linarith [hX.2.1], by linarith [hX.2.2]⟩
    exact hg.congr (perIco_eq_shift hper k)
  intro X hX
  set n := ⌊X.2⌋ with hn
  have hn1 : (n : ℝ) ≤ X.2 := Int.floor_le X.2
  have hn2 : X.2 < n + 1 := Int.lt_floor_add_one X.2
  have hXn : X ∈ S ×ˢ Icc (n : ℝ) (n + 1) := ⟨hX.1, hn1, hn2.le⟩
  rcases eq_or_lt_of_le hn1 with h | h
  · -- `X.2 = n`: glue the pieces `[n - 1, n]` and `[n, n + 1]`
    have hXm : X ∈ S ×ˢ Icc (((n - 1 : ℤ) : ℝ)) ((n - 1 : ℤ) + 1) :=
      ⟨hX.1, by push_cast; linarith, by push_cast; linarith⟩
    have hU := ((hk (n - 1)) X hXm).union ((hk n) X hXn)
    refine hU.mono_of_mem_nhdsWithin ?_
    have hO : S ×ˢ Ioo ((n : ℝ) - 1) (n + 1) ⊆
        S ×ˢ Icc (((n - 1 : ℤ) : ℝ)) ((n - 1 : ℤ) + 1) ∪ S ×ˢ Icc (n : ℝ) (n + 1) := by
      intro Y hY
      rcases le_total Y.2 n with h' | h'
      · exact Or.inl ⟨hY.1, by push_cast; linarith [hY.2.1], by push_cast; linarith⟩
      · exact Or.inr ⟨hY.1, h', hY.2.2.le⟩
    refine mem_of_superset ?_ hO
    have hmem : (univ ×ˢ Ioo ((n : ℝ) - 1) (n + 1) : Set (E × ℝ)) ∈ 𝓝 X :=
      (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, by linarith, by linarith⟩
    filter_upwards [inter_mem_nhdsWithin (S ×ˢ univ) hmem] with Y hY
    exact ⟨hY.1.1, hY.2.2⟩
  · -- `n < X.2 < n + 1`: one piece is a neighbourhood
    refine ((hk n) X hXn).mono_of_mem_nhdsWithin ?_
    have hmem : (univ ×ˢ Ioo (n : ℝ) (n + 1) : Set (E × ℝ)) ∈ 𝓝 X :=
      (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, h, hn2⟩
    filter_upwards [inter_mem_nhdsWithin (S ×ˢ univ) hmem] with Y hY
    exact ⟨hY.1.1, hY.2.2.1.le, hY.2.2.2.le⟩

end ReactionDiffusionLib.LamLou.Internal.Ch02Sys2

end
