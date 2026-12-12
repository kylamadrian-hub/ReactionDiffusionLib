/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.ComPrinSuperSub.TouchingAtMax
public import ReactionDiffusionLib.Foundations.ComPrinSuperSub.C21FrechetDiff
public import ReactionDiffusionLib.Foundations.SharedDefs.MetzlerIrreducibleJacobian

/-!
# A first-touching principle for cooperative systems on a rectangle

Let `W` (components `W_k`, `k ∈ ι` finite) be `C^{2,1}` on `ℝ²` with

    W_{k,t} − d_k W_{k,yy} − c W_{k,y} − Σ_j B_{kj} W_j > 0

on `R = [t₁, t₀] × [y₁, y₂]`, `d_k ≥ 0`, `B` Metzler, and `W ≫ 0` on the parabolic boundary
(`t = t₁`, `y = y₁`, `y = y₂`). Then `W ≫ 0` on `R` (`coop_pos_rect`).

*Proof.* Otherwise take the first time `t*` at which some `W_k(t*, y*) ≤ 0`. Then `t* > t₁`,
`y*` is interior, `W ≥ 0` at time `t*`, `W_k(t*, y*) = 0`, so `W_{k,t} ≤ 0`, `W_{k,y} = 0`,
`W_{k,yy} ≥ 0` there and the operator is `≤ 0`, a contradiction.
-/

public section

namespace ReactionDiffusionLib.MaxPrin

open Set Filter Topology Comparison

theorem coop_pos_rect {ι : Type*} [Fintype ι] {c t₁ t₀ y₁ y₂ : ℝ} {d : ι → ℝ}
    {W : ℝ × ℝ → ι → ℝ} {Wt Wy Wyy : ι → ℝ × ℝ → ℝ} {B : ℝ × ℝ → ι → ι → ℝ}
    (hd : ∀ k, 0 ≤ d k)
    (hW : ∀ k, HasC21 (fun p => W p k) (Wt k) (Wy k) (Wyy k) univ)
    (hM : ∀ p, IsMetzler (B p))
    (hL : ∀ t y, t₁ ≤ t → t ≤ t₀ → y₁ ≤ y → y ≤ y₂ → ∀ k,
      0 < Wt k (t, y) - d k * Wyy k (t, y) - c * Wy k (t, y) - ∑ j, B (t, y) k j * W (t, y) j)
    (h0 : ∀ y, y₁ ≤ y → y ≤ y₂ → ∀ k, 0 < W (t₁, y) k)
    (hl : ∀ t, t₁ ≤ t → t ≤ t₀ → ∀ k, 0 < W (t, y₁) k)
    (hr : ∀ t, t₁ ≤ t → t ≤ t₀ → ∀ k, 0 < W (t, y₂) k) :
    ∀ t y, t₁ ≤ t → t ≤ t₀ → y₁ ≤ y → y ≤ y₂ → ∀ k, 0 < W (t, y) k := by
  classical
  have cW : ∀ k, Continuous fun p => W p k := fun k =>
    continuousOn_univ.1 ((hW k).continuousOn isOpen_univ)
  by_contra hne
  push Not at hne
  -- the set of bad times is compact
  set K : Set (ℝ × ℝ) := Icc t₁ t₀ ×ˢ Icc y₁ y₂
  set C : Set (ℝ × ℝ) := K ∩ ⋃ k, {p | W p k ≤ 0}
  have hC : IsCompact C :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_iUnion_of_finite fun k => isClosed_le (cW k) continuous_const)
  set Bad := Prod.fst '' C
  have hBad : IsCompact Bad := hC.image continuous_fst
  obtain ⟨t, y, ht1, ht0, hy1, hy2, k, hk⟩ := hne
  have hne' : Bad.Nonempty := ⟨t, ⟨(t, y), ⟨⟨⟨ht1, ht0⟩, hy1, hy2⟩, mem_iUnion.2 ⟨k, hk⟩⟩,
    rfl⟩⟩
  obtain ⟨⟨ts', ys⟩, ⟨⟨⟨hts1, hts0⟩, hys1, hys2⟩, hks⟩, hts⟩ := hBad.sInf_mem hne'
  simp only at hts hts1 hts0 hys1 hys2
  obtain ⟨ks, hks⟩ := mem_iUnion.1 hks
  change W (ts', ys) ks ≤ 0 at hks
  -- before `ts` everything is positive
  have hbefore : ∀ s, t₁ ≤ s → s < ts' → ∀ z, y₁ ≤ z → z ≤ y₂ → ∀ j, 0 < W (s, z) j := by
    intro s hs1 hs z hz1 hz2 j
    by_contra hc
    push Not at hc
    have hmem : s ∈ Bad := ⟨(s, z), ⟨⟨⟨hs1, by linarith⟩, hz1, hz2⟩, mem_iUnion.2 ⟨j, hc⟩⟩,
      rfl⟩
    have := csInf_le hBad.bddBelow hmem
    linarith [hts]
  have hts_gt : t₁ < ts' := by
    rcases hts1.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at hks; exact absurd (h0 ys hys1 hys2 ks) (not_lt.2 hks)
  -- at time `ts` everything is nonnegative
  have hat : ∀ z, y₁ ≤ z → z ≤ y₂ → ∀ j, 0 ≤ W (ts', z) j := by
    intro z hz1 hz2 j
    by_contra hc
    push Not at hc
    have hcont : ContinuousAt (fun s => W (s, z) j) ts' :=
      ((cW j).comp (by fun_prop : Continuous fun s : ℝ => (s, z))).continuousAt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont (-W (ts', z) j) (by linarith)
    set s := max t₁ (ts' - δ / 2)
    have hs1 : t₁ ≤ s := le_max_left _ _
    have hs2 : s < ts' := max_lt hts_gt (by linarith)
    have hd' : dist s ts' < δ := by
      rw [Real.dist_eq, abs_lt]; constructor
      · have : ts' - δ / 2 ≤ s := le_max_right _ _; linarith
      · linarith
    have h1 := hball hd'
    rw [Real.dist_eq, abs_lt] at h1
    have := hbefore s hs1 hs2 z hz1 hz2 j
    linarith [h1.2]
  have hzero : W (ts', ys) ks = 0 := le_antisymm hks (hat ys hys1 hys2 ks)
  -- `ys` is interior
  have hys1' : y₁ < ys := by
    rcases hys1.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at hzero; linarith [hl ts' hts1 hts0 ks]
  have hys2' : ys < y₂ := by
    rcases hys2.lt_or_eq with h | h
    · exact h
    · exfalso; rw [h] at hzero; linarith [hr ts' hts1 hts0 ks]
  -- derivative signs at the touching point
  have hWt : Wt ks (ts', ys) ≤ 0 := by
    have hd := ((hW ks).hasDerivAt_t (ts', ys) trivial).neg
    have hmax : ∀ᶠ s in 𝓝[<] ts', -W (s, ys) ks ≤ -W (ts', ys) ks := by
      have : ∀ᶠ s in 𝓝[<] ts', t₁ < s :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds (Ioi_mem_nhds hts_gt)
      filter_upwards [this, self_mem_nhdsWithin] with s hs hs'
      rw [hzero, neg_zero]
      linarith [hbefore s hs.le hs' ys hys1 hys2 ks]
    have := deriv_nonneg_of_left_max hd hmax
    linarith
  have hloc : IsLocalMin (fun z => W (ts', z) ks) ys := by
    have hI : Ioo y₁ y₂ ∈ 𝓝 ys := Ioo_mem_nhds hys1' hys2'
    filter_upwards [hI] with z hz
    rw [hzero]; exact hat z hz.1.le hz.2.le ks
  have hWy : Wy ks (ts', ys) = 0 := hloc.hasDerivAt_eq_zero ((hW ks).hasDerivAt_x (ts', ys) trivial)
  have hWyy : 0 ≤ Wyy ks (ts', ys) := by
    have h1 := second_deriv_nonpos_of_isLocalMax (φ := fun z => -W (ts', z) ks)
      (φ' := fun z => -Wy ks (ts', z)) (c := -Wyy ks (ts', ys)) hloc.neg
      (Filter.Eventually.of_forall fun z => ((hW ks).hasDerivAt_x (ts', z) trivial).neg)
      ((hW ks).hasDerivAt_xx (ts', ys) trivial).neg
    linarith
  have hsum : 0 ≤ ∑ j, B (ts', ys) ks j * W (ts', ys) j := by
    refine Finset.sum_nonneg fun j _ => ?_
    by_cases hj : j = ks
    · subst hj; rw [hzero, mul_zero]
    · exact mul_nonneg (hM _ ks j (Ne.symm hj)) (hat ys hys1 hys2 j)
  have hop := hL ts' ys hts1 hts0 hys1 hys2 ks
  rw [hWy] at hop
  have := mul_nonneg (hd ks) hWyy
  linarith

end ReactionDiffusionLib.MaxPrin
