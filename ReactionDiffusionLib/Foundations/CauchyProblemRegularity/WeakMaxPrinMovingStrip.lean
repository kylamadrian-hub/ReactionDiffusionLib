/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.ComPrinW21p

/-!
# Weak maximum principle on moving strips in `W^{2,1}_{p,loc}`

The solution `n` of the Cauchy problem is only in `W^{2,1}_{p,loc}` slice-wise in the fixed
frame (`IsCauchySol.strong`), and the slice-wise encoding is not invariant under the shear
`x = X(t) + y`. So comparisons on moving domains are done in the fixed frame, on domains with
moving lateral boundaries. This file proves the maximum principle on such domains, written in
the coordinates `(t, y)` of one quadrant.

* `mv_exists_eta`: on a compact set, if `P ≥ 0` forces a continuous `ψ` to be positive, then
  `ψ < η` forces `P < 0` for some `η > 0`.
* `mv_near_boundary`: if `P < 0` on the graphs of two continuous functions `α ≤ β` over
  `[t₁, T]`, then `P < 0` within distance `η` of the graphs.
* `movingStrip_weak_max`: **weak maximum principle on a moving strip**
  `{t₁ ≤ t ≤ T, α(t) ≤ y ≤ β(t)}`: if a.e. in the open strip `P > 0` implies
  `P_t − P_yy − b P_y ≤ K P`, `P ≤ 0` at `t = t₁` and `P < 0` on both lateral boundaries, then
  `P ≤ 0` on the strip. Proof: no new energy estimate. Cut `[t₁, T]` into steps of length `h`
  on which `α`, `β` move by less than `η`; on each step apply the fixed-rectangle principle
  `rect_weak_max_of_bdd_w21p` on `[s, s + h] × [α(s), β(s)]`. The points of this rectangle
  outside the strip, and its lateral edges, lie within `η` of the graphs, where `P < 0`; so the
  differential inequality is only needed inside the strip.
* `movingStrip_weak_max_of_init`: the same, starting at `t₁ = t₀` (the closed edge of the quadrant),
  with `P < 0` at `t = t₁`.
* `movingBarrier`: the barrier `e^{k(t − t₀)} (ε(1 + (y − c)²) + m)` centred at `y = c`, with its
  derivatives and the inequality `LΦ ≤ Φ_t − Φ_yy` for `k = L + 2`.
* `IsFixedFrameSub`, `IsFixedFrameSuper`: **the fixed-frame classes**. `u(t, x)` is a
  sub/supersolution of `u_t − u_xx = f((t, x), u)` on a domain `D` from time `t₀` if for every shift
  `X`, `(t, y) ↦ u(t, X + y)` is in `HasW21pDerivs` on `quadrant t₀` and the differential inequality
  holds a.e. at the points with `(t, X + y) ∈ D`. `IsFixedFrameAESub`, `IsFixedFrameAESuper`: the
  same with `HasAEDerivs` (barriers); `isFixedFrameSub_of_aeSub`, `isFixedFrameSuper_of_aeSuper`,
  `IsFixedFrameSub.mono`, `IsFixedFrameSuper.mono`.
* `cauchy_isFixedFrameSub_and_super`: the solution of the Cauchy problem is in both classes on every
  domain, from every `t₀ > 0` (field `IsCauchySol.strong`).
-/

public section

namespace ReactionDiffusionLib.Cauchy
open Set Filter Topology MeasureTheory ReactionDiffusionLib.Comparison

/-- On a compact set `S` where `P` and `ψ` are continuous, if `P ≥ 0` forces `ψ > 0`, then
for some `η > 0`, `ψ < η` forces `P < 0`. -/
private theorem mv_exists_eta {P ψ : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} (hS : IsCompact S)
    (hP : ContinuousOn P S) (hψ : ContinuousOn ψ S) (hpos : ∀ q ∈ S, 0 ≤ P q → 0 < ψ q) :
    ∃ η > 0, ∀ q ∈ S, ψ q < η → P q < 0 := by
  have hC : IsCompact (S ∩ P ⁻¹' Ici 0) :=
    hS.of_isClosed_subset (hP.preimage_isClosed_of_isClosed hS.isClosed isClosed_Ici)
      inter_subset_left
  rcases (S ∩ P ⁻¹' Ici 0).eq_empty_or_nonempty with hE | hne
  · refine ⟨1, one_pos, fun q hq _ => ?_⟩
    by_contra h
    have hq' : q ∈ S ∩ P ⁻¹' Ici 0 := ⟨hq, mem_Ici.2 (not_lt.1 h)⟩
    rw [hE] at hq'
    exact hq'
  · obtain ⟨q₀, hq₀, hmin⟩ := hC.exists_isMinOn hne (hψ.mono inter_subset_left)
    refine ⟨ψ q₀, hpos q₀ hq₀.1 hq₀.2, fun q hq hlt => ?_⟩
    by_contra h
    have h' : ψ q₀ ≤ ψ q := hmin ⟨hq, mem_Ici.2 (not_lt.1 h)⟩
    linarith

/-- **`P < 0` near the lateral boundaries.** If `P` is continuous on the closed quadrant
`[t₀, ∞) × [0, ∞)`, `t₀ ≤ t₁ ≤ T`, `α ≤ β` are continuous on `[t₁, T]` with `α > 0`, and `P < 0`
on the graphs of `α` and `β`, then for some `η > 0`, `P(t, y) < 0` whenever `t ∈ [t₁, T]` and
`|y − α(t)| < η` or `|y − β(t)| < η`. -/
private theorem mv_near_boundary {P : ℝ × ℝ → ℝ} {α β : ℝ → ℝ} {t₀ t₁ T : ℝ}
    (hP : ContinuousOn P (Ici t₀ ×ˢ Ici 0)) (ht₁ : t₀ ≤ t₁) (hT : t₁ ≤ T)
    (hα : ContinuousOn α (Icc t₁ T)) (hβ : ContinuousOn β (Icc t₁ T))
    (hα0 : ∀ t ∈ Icc t₁ T, 0 < α t) (hαβ : ∀ t ∈ Icc t₁ T, α t ≤ β t)
    (hαP : ∀ t ∈ Icc t₁ T, P (t, α t) < 0) (hβP : ∀ t ∈ Icc t₁ T, P (t, β t) < 0) :
    ∃ η > 0, ∀ t ∈ Icc t₁ T, ∀ y, (|y - α t| < η ∨ |y - β t| < η) → P (t, y) < 0 := by
  obtain ⟨tm, htm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT) hα
  obtain ⟨tM, htM, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT) hβ
  have hc0 : 0 < α tm / 2 := half_pos (hα0 tm htm)
  set S : Set (ℝ × ℝ) := Icc t₁ T ×ˢ Icc (α tm / 2) (β tM + 1) with hSdef
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hSsub : S ⊆ Ici t₀ ×ˢ Ici 0 := fun q hq =>
    ⟨mem_Ici.2 (ht₁.trans hq.1.1), mem_Ici.2 (hc0.le.trans hq.2.1)⟩
  have hPS : ContinuousOn P S := hP.mono hSsub
  have hfst : ContinuousOn (fun q : ℝ × ℝ => q.1) S := continuous_fst.continuousOn
  have hmapsTo : MapsTo (fun q : ℝ × ℝ => q.1) S (Icc t₁ T) := fun q hq => hq.1
  have hψα : ContinuousOn (fun q : ℝ × ℝ => |q.2 - α q.1|) S :=
    (continuous_snd.continuousOn.sub (hα.comp hfst hmapsTo)).abs
  have hψβ : ContinuousOn (fun q : ℝ × ℝ => |q.2 - β q.1|) S :=
    (continuous_snd.continuousOn.sub (hβ.comp hfst hmapsTo)).abs
  obtain ⟨ηα, hηα, hα'⟩ := mv_exists_eta hS hPS hψα (fun q hq hPq => by
    refine abs_pos.2 (sub_ne_zero.2 fun h => ?_)
    have := hαP q.1 hq.1
    rw [← h] at this
    linarith)
  obtain ⟨ηβ, hηβ, hβ'⟩ := mv_exists_eta hS hPS hψβ (fun q hq hPq => by
    refine abs_pos.2 (sub_ne_zero.2 fun h => ?_)
    have := hβP q.1 hq.1
    rw [← h] at this
    linarith)
  refine ⟨min (min ηα ηβ) (min (α tm / 2) 1),
    lt_min (lt_min hηα hηβ) (lt_min hc0 one_pos), fun t ht y hy => ?_⟩
  have hαm : α tm ≤ α t := hmin ht
  have hβM : β t ≤ β tM := hmax ht
  have h1 := min_le_left (min ηα ηβ) (min (α tm / 2) 1)
  have h2 := min_le_right (min ηα ηβ) (min (α tm / 2) 1)
  have h3 := min_le_left ηα ηβ
  have h4 := min_le_right ηα ηβ
  have h5 := min_le_left (α tm / 2) 1
  have h6 := min_le_right (α tm / 2) 1
  have hαβt := hαβ t ht
  rcases hy with hy | hy
  · have hyS : ((t, y) : ℝ × ℝ) ∈ S := by
      refine ⟨ht, ?_, ?_⟩ <;> simp only <;> linarith [(abs_lt.1 hy).1, (abs_lt.1 hy).2]
    exact hα' (t, y) hyS (by simp only; linarith)
  · have hyS : ((t, y) : ℝ × ℝ) ∈ S := by
      refine ⟨ht, ?_, ?_⟩ <;> simp only <;> linarith [(abs_lt.1 hy).1, (abs_lt.1 hy).2]
    exact hβ' (t, y) hyS (by simp only; linarith)


/-- **Weak maximum principle on a moving strip.** Let `P ∈ W^{2,1}_{p,loc}` on `quadrant t₀`
(`HasW21pDerivs`), `t₀ < t₁`, and `α ≤ β` continuous on `[t₁, T]` with `α > 0`. Suppose that
`|b| ≤ B` on the quadrant for `t ≤ T`, that a.e. on the open strip
`{t ≤ T, α(t) < y < β(t)}` of the quadrant `P > 0` implies `P_t − P_yy − b P_y ≤ K P`, that
`P ≤ 0` at `t = t₁` on `[α(t₁), β(t₁)]` and that `P < 0` on both lateral boundaries
`y = α(t)`, `y = β(t)`. Then `P ≤ 0` on the closed strip `{t₁ ≤ t ≤ T, α(t) ≤ y ≤ β(t)}`. -/
theorem movingStrip_weak_max {P Pt Py Pyy b : ℝ × ℝ → ℝ} {α β : ℝ → ℝ} {t₀ t₁ T K B : ℝ}
    (hP : HasW21pDerivs P Pt Py Pyy t₀) (ht₁ : t₀ < t₁)
    (hα : ContinuousOn α (Icc t₁ T)) (hβ : ContinuousOn β (Icc t₁ T))
    (hα0 : ∀ t ∈ Icc t₁ T, 0 < α t) (hαβ : ∀ t ∈ Icc t₁ T, α t ≤ β t)
    (hB : ∀ q ∈ quadrant t₀, q.1 ≤ T → |b q| ≤ B)
    (hineq : ∀ᵐ q ∂(volume.restrict (quadrant t₀)), q.1 ≤ T → α q.1 < q.2 → q.2 < β q.1 →
      0 < P q → Pt q - Pyy q - b q * Py q ≤ K * P q)
    (hinit : ∀ y ∈ Icc (α t₁) (β t₁), P (t₁, y) ≤ 0)
    (hαP : ∀ t ∈ Icc t₁ T, P (t, α t) < 0) (hβP : ∀ t ∈ Icc t₁ T, P (t, β t) < 0) :
    ∀ t ∈ Icc t₁ T, ∀ y ∈ Icc (α t) (β t), P (t, y) ≤ 0 := by
  rcases lt_or_ge T t₁ with hT | hT
  · intro t ht; exact absurd (ht.1.trans ht.2) (not_le.2 hT)
  obtain ⟨η, hη, hnear⟩ := mv_near_boundary hP.continuousOn ht₁.le hT hα hβ hα0 hαβ hαP hβP
  obtain ⟨δα, hδα, hucα⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hα) η hη
  obtain ⟨δβ, hδβ, hucβ⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hβ) η hη
  set h := min δα δβ / 2 with hhdef
  have hh : 0 < h := half_pos (lt_min hδα hδβ)
  have hhα : h < δα := by rw [hhdef]; linarith [min_le_left δα δβ, lt_min hδα hδβ]
  have hhβ : h < δβ := by rw [hhdef]; linarith [min_le_right δα δβ, lt_min hδα hδβ]
  -- moving the base time by at most `h` moves `α`, `β` by less than `η`
  have hcα : ∀ r ∈ Icc t₁ T, ∀ s ∈ Icc t₁ T, |r - s| ≤ h → |α r - α s| < η :=
    fun r hr s hs hrs => by
    have := hucα r hr s hs (by rw [Real.dist_eq]; linarith)
    rwa [Real.dist_eq] at this
  have hcβ : ∀ r ∈ Icc t₁ T, ∀ s ∈ Icc t₁ T, |r - s| ≤ h → |β r - β s| < η :=
    fun r hr s hs hrs => by
    have := hucβ r hr s hs (by rw [Real.dist_eq]; linarith)
    rwa [Real.dist_eq] at this
  have claim : ∀ N : ℕ, ∀ t ∈ Icc t₁ (min (t₁ + N * h) T), ∀ y ∈ Icc (α t) (β t),
      P (t, y) ≤ 0 := by
    intro N
    induction N with
    | zero =>
      intro t ht y hy
      have : t = t₁ := le_antisymm (by simpa using ht.2.trans (min_le_left _ _)) ht.1
      subst this
      exact hinit y hy
    | succ N ih =>
      intro t ht y hy
      by_cases hts : t ≤ min (t₁ + N * h) T
      · exact ih t ⟨ht.1, hts⟩ y hy
      set s := t₁ + N * h with hsdef
      have htT : t ≤ T := ht.2.trans (min_le_right _ _)
      have hst : s < t := by
        by_contra hcon
        exact hts (le_min (not_lt.1 hcon) htT)
      have hts' : t ≤ s + h := by
        have := ht.2.trans (min_le_left _ _)
        push_cast at this
        linarith
      have hs1 : t₁ ≤ s := by rw [hsdef]; have : (0 : ℝ) ≤ N * h := by positivity
                              linarith
      have hsI : s ∈ Icc t₁ T := ⟨hs1, (hst.trans_le htT).le⟩
      have hrI : ∀ r ∈ Icc s t, r ∈ Icc t₁ T := fun r hr => ⟨hs1.trans hr.1, hr.2.trans htT⟩
      have hrs : ∀ r ∈ Icc s t, |r - s| ≤ h := fun r hr => by
        rw [abs_of_nonneg (by linarith [hr.1])]; linarith [hr.2]
      have hαs := hα0 s hsI
      have hαβs := hαβ s hsI
      have hsub : Icc s t ×ˢ Icc (α s) (β s) ⊆ quadrant t₀ := fun q hq =>
        ⟨mem_Ioi.2 (by linarith [hq.1.1]), mem_Ioi.2 (by linarith [hq.2.1])⟩
      have hmeas : MeasurableSet (Icc s t ×ˢ Icc (α s) (β s)) :=
        measurableSet_Icc.prod measurableSet_Icc
      have hrect := rect_weak_max_of_bdd_w21p (m := 0) (K := K) (B := B) (b := b) hP
        (ht₁.trans_le hs1) hαs hαβs
        (fun q hq => hB q (hsub hq) (hq.1.2.trans htT))
        (by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hineq, ae_restrict_mem hmeas]
            with q hq hqR hPq
          have hq1 := hrI q.1 hqR.1
          rw [sub_zero]
          by_cases hin : α q.1 < q.2 ∧ q.2 < β q.1
          · exact hq hq1.2 hin.1 hin.2 hPq
          exfalso
          have hneg : P (q.1, q.2) < 0 := by
            refine hnear q.1 hq1 q.2 ?_
            have hcαq := hcα q.1 hq1 s hsI (hrs q.1 hqR.1)
            have hcβq := hcβ q.1 hq1 s hsI (hrs q.1 hqR.1)
            rcases not_and_or.1 hin with h1 | h1
            · left
              rw [abs_lt] at hcαq ⊢
              constructor <;> linarith [hqR.2.1, not_lt.1 h1]
            · right
              rw [abs_lt] at hcβq ⊢
              constructor <;> linarith [hqR.2.2, not_lt.1 h1]
          rw [Prod.mk.eta] at hneg
          linarith)
        (fun y hy => ih s ⟨hs1, le_min le_rfl hsI.2⟩ y hy)
        (fun r hr => (hnear r (hrI r hr) (α s) (Or.inl (by
          rw [abs_sub_comm]; exact hcα r (hrI r hr) s hsI (hrs r hr)))).le)
        (fun r hr => (hnear r (hrI r hr) (β s) (Or.inr (by
          rw [abs_sub_comm]; exact hcβ r (hrI r hr) s hsI (hrs r hr)))).le)
      have htI : t ∈ Icc t₁ T := ⟨ht.1, htT⟩
      have hcαt := hcα t htI s hsI (hrs t ⟨hst.le, le_rfl⟩)
      have hcβt := hcβ t htI s hsI (hrs t ⟨hst.le, le_rfl⟩)
      by_cases hy1 : y < α s
      · refine (hnear t htI y (Or.inl ?_)).le
        rw [abs_lt] at hcαt ⊢
        constructor <;> linarith [hy.1]
      by_cases hy2 : β s < y
      · refine (hnear t htI y (Or.inr ?_)).le
        rw [abs_lt] at hcβt ⊢
        constructor <;> linarith [hy.2]
      exact hrect (t, y) ⟨⟨hst.le, le_rfl⟩, ⟨not_lt.1 hy1, not_lt.1 hy2⟩⟩
  obtain ⟨N, hN⟩ := exists_nat_ge ((T - t₁) / h)
  have hNh : T ≤ t₁ + N * h := by
    have := (div_le_iff₀ hh).1 hN
    linarith
  intro t ht y hy
  exact claim N t ⟨ht.1, by rw [min_eq_right hNh]; exact ht.2⟩ y hy


/-- **Weak maximum principle on a moving strip, from the edge of the quadrant.** As
`movingStrip_weak_max`, but the initial time may be the edge `t₁ = t₀` of the quadrant
(`t₀ ≤ t₁`); the initial condition is strict: `P < 0` at `t = t₁` on `[α(t₁), β(t₁)]`. -/
theorem movingStrip_weak_max_of_init {P Pt Py Pyy b : ℝ × ℝ → ℝ} {α β : ℝ → ℝ} {t₀ t₁ T K B : ℝ}
    (hP : HasW21pDerivs P Pt Py Pyy t₀) (ht₁ : t₀ ≤ t₁)
    (hα : ContinuousOn α (Icc t₁ T)) (hβ : ContinuousOn β (Icc t₁ T))
    (hα0 : ∀ t ∈ Icc t₁ T, 0 < α t) (hαβ : ∀ t ∈ Icc t₁ T, α t ≤ β t)
    (hB : ∀ q ∈ quadrant t₀, q.1 ≤ T → |b q| ≤ B)
    (hineq : ∀ᵐ q ∂(volume.restrict (quadrant t₀)), q.1 ≤ T → α q.1 < q.2 → q.2 < β q.1 →
      0 < P q → Pt q - Pyy q - b q * Py q ≤ K * P q)
    (hinit : ∀ y ∈ Icc (α t₁) (β t₁), P (t₁, y) < 0)
    (hαP : ∀ t ∈ Icc t₁ T, P (t, α t) < 0) (hβP : ∀ t ∈ Icc t₁ T, P (t, β t) < 0) :
    ∀ t ∈ Icc t₁ T, ∀ y ∈ Icc (α t) (β t), P (t, y) ≤ 0 := by
  rcases le_or_gt T t₁ with hT | hT
  · intro t ht y hy
    rw [show t = t₁ from le_antisymm (ht.2.trans hT) ht.1] at hy ⊢
    exact (hinit y hy).le
  obtain ⟨η, hη, hnear⟩ := mv_near_boundary hP.continuousOn ht₁ hT.le hα hβ hα0 hαβ hαP hβP
  obtain ⟨δα, hδα, hucα⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hα) η hη
  obtain ⟨δβ, hδβ, hucβ⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hβ) η hη
  -- `P < 0` for a short time after `t₁` inside `[α(t₁), β(t₁)]`
  have ht₁I : t₁ ∈ Icc t₁ T := ⟨le_rfl, hT.le⟩
  set S : Set (ℝ × ℝ) := Icc t₁ T ×ˢ Icc (α t₁) (β t₁) with hSdef
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hSsub : S ⊆ Ici t₀ ×ˢ Ici 0 := fun q hq =>
    ⟨mem_Ici.2 (ht₁.trans hq.1.1), mem_Ici.2 ((hα0 t₁ ht₁I).le.trans hq.2.1)⟩
  obtain ⟨η₀, hη₀, h0'⟩ := mv_exists_eta hS (hP.continuousOn.mono hSsub)
    (show ContinuousOn (fun q : ℝ × ℝ => q.1 - t₁) S by fun_prop) (fun q hq hPq => by
      rcases hq.1.1.eq_or_lt with h | h
      · have := hinit q.2 hq.2
        rw [h, Prod.mk.eta] at this
        linarith
      · linarith)
  set θ := min (min (δα / 2) (δβ / 2)) (min (η₀ / 2) (T - t₁)) with hθdef
  have hθ : 0 < θ := lt_min (lt_min (half_pos hδα) (half_pos hδβ))
    (lt_min (half_pos hη₀) (by linarith))
  have hθ1 := min_le_left (min (δα / 2) (δβ / 2)) (min (η₀ / 2) (T - t₁))
  have hθ2 := min_le_right (min (δα / 2) (δβ / 2)) (min (η₀ / 2) (T - t₁))
  have hθ3 := min_le_left (δα / 2) (δβ / 2)
  have hθ4 := min_le_right (δα / 2) (δβ / 2)
  have hθ5 := min_le_left (η₀ / 2) (T - t₁)
  have hθ6 := min_le_right (η₀ / 2) (T - t₁)
  have hshort : ∀ t ∈ Icc t₁ (t₁ + θ), ∀ y ∈ Icc (α t) (β t), P (t, y) < 0 := by
    intro t ht y hy
    have htI : t ∈ Icc t₁ T := ⟨ht.1, by linarith [ht.2]⟩
    have hcα : |α t - α t₁| < η := by
      have := hucα t htI t₁ ht₁I (by rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
                                     linarith [ht.2])
      rwa [Real.dist_eq] at this
    have hcβ : |β t - β t₁| < η := by
      have := hucβ t htI t₁ ht₁I (by rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
                                     linarith [ht.2])
      rwa [Real.dist_eq] at this
    by_cases hy1 : y < α t₁
    · refine hnear t htI y (Or.inl ?_)
      rw [abs_lt] at hcα ⊢
      constructor <;> linarith [hy.1]
    by_cases hy2 : β t₁ < y
    · refine hnear t htI y (Or.inr ?_)
      rw [abs_lt] at hcβ ⊢
      constructor <;> linarith [hy.2]
    exact h0' (t, y) ⟨htI, not_lt.1 hy1, not_lt.1 hy2⟩ (by simp only; linarith [ht.2])
  have hrest := movingStrip_weak_max (t₁ := t₁ + θ) (T := T) (K := K) (B := B) (b := b) hP
    (by linarith) (hα.mono (Icc_subset_Icc_left (by linarith)))
    (hβ.mono (Icc_subset_Icc_left (by linarith)))
    (fun t ht => hα0 t ⟨by linarith [ht.1], ht.2⟩) (fun t ht => hαβ t ⟨by linarith [ht.1], ht.2⟩)
    hB hineq (fun y hy => (hshort (t₁ + θ) ⟨by linarith, le_rfl⟩ y hy).le)
    (fun t ht => hαP t ⟨by linarith [ht.1], ht.2⟩) (fun t ht => hβP t ⟨by linarith [ht.1], ht.2⟩)
  intro t ht y hy
  rcases le_or_gt t (t₁ + θ) with h | h
  · exact (hshort t ⟨ht.1, h⟩ y hy).le
  · exact hrest t ⟨h.le, ht.2⟩ y hy


/-! ### The barrier and the fixed-frame classes -/

/-- The barrier `Φ(t, y) = e^{k(t − t₀)} (ε(1 + (y − c)²) + m)`, centred at `y = c`. -/
@[expose] noncomputable def movingBarrier (t₀ k ε m c : ℝ) (q : ℝ × ℝ) : ℝ :=
  Real.exp (k * (q.1 - t₀)) * (ε * (1 + (q.2 - c) ^ 2) + m)

/-- Derivatives of the barrier: `Φ_t = kΦ`, `Φ_y = e^{k(t−t₀)} 2ε(y − c)`,
`Φ_yy = e^{k(t−t₀)} 2ε`. -/
theorem hasAEDerivs_movingBarrier (t₀ k ε m c : ℝ) :
    HasAEDerivs (movingBarrier t₀ k ε m c) (fun q => k * movingBarrier t₀ k ε m c q)
      (fun q => Real.exp (k * (q.1 - t₀)) * (2 * ε * (q.2 - c)))
      (fun q => Real.exp (k * (q.1 - t₀)) * (2 * ε)) t₀ := by
  unfold movingBarrier
  refine hasAEDerivs_of_continuous (by fun_prop) (by fun_prop) (by fun_prop)
    (fun s y => ?_) (fun t z => ?_) (fun t z => ?_)
  · have h := (((hasDerivAt_id' s).sub_const t₀).const_mul k).exp.mul_const
      (ε * (1 + (y - c) ^ 2) + m)
    convert h using 1; simp only; ring
  · have h := (((((hasDerivAt_id' z).sub_const c).pow 2).const_add 1).const_mul ε).add_const m
      |>.const_mul (Real.exp (k * (t - t₀)))
    convert h using 1; simp only [Nat.cast_ofNat]; ring
  · have h := (((hasDerivAt_id' z).sub_const c).const_mul (2 * ε)).const_mul
      (Real.exp (k * (t - t₀)))
    convert h using 1; simp only; ring

/-- The barrier is positive when `ε ≥ 0` and `m > 0`. -/
theorem movingBarrier_pos {t₀ k ε m c : ℝ} (q : ℝ × ℝ) (hε : 0 ≤ ε) (hm : 0 < m) :
    0 < movingBarrier t₀ k ε m c q := by
  unfold movingBarrier
  have := Real.exp_pos (k * (q.1 - t₀))
  positivity

/-- For `t ≥ t₀` and `k ≥ 0`: `Φ(t, y) ≥ ε(1 + (y − c)²) + m`. -/
theorem movingBarrier_ge {t₀ k ε m c : ℝ} {q : ℝ × ℝ} (hk : 0 ≤ k) (ht : t₀ ≤ q.1)
    (hε : 0 ≤ ε) (hm : 0 ≤ m) : ε * (1 + (q.2 - c) ^ 2) + m ≤ movingBarrier t₀ k ε m c q := by
  unfold movingBarrier
  have h1 : 1 ≤ Real.exp (k * (q.1 - t₀)) :=
    Real.one_le_exp (mul_nonneg hk (sub_nonneg.2 ht))
  have h2 : 0 ≤ ε * (1 + (q.2 - c) ^ 2) + m := by positivity
  nlinarith

/-- Barrier inequality without drift: for `k = L + 2`, `LΦ ≤ Φ_t − Φ_yy`. -/
theorem movingBarrier_ineq {t₀ k ε m c L : ℝ} (q : ℝ × ℝ) (hε : 0 ≤ ε) (hm : 0 ≤ m)
    (hk : k = L + 2) :
    L * movingBarrier t₀ k ε m c q ≤ k * movingBarrier t₀ k ε m c q -
      Real.exp (k * (q.1 - t₀)) * (2 * ε) -
        0 * (Real.exp (k * (q.1 - t₀)) * (2 * ε * (q.2 - c))) := by
  have he := Real.exp_pos (k * (q.1 - t₀))
  unfold movingBarrier
  subst hk
  nlinarith [mul_nonneg he.le (mul_nonneg hε (sq_nonneg (q.2 - c))), mul_nonneg he.le hm]

/-- **Fixed-frame subsolution on a domain `D`.** `u : ℝ × ℝ → ℝ` is a function of the fixed
frame `(t, x)`. For every shift `X`, `v(t, y) = u(t, X + y)` is in `W^{2,1}_{p,loc}` on
`quadrant t₀` (`HasW21pDerivs`), and `v_t − v_yy ≤ f((t, x), v)` a.e. at the points of the
quadrant with `(t, X + y) ∈ D`. This is the class of `IsCauchySol.strong` (all shifts `X`,
the fixed frame, no drift), with the differential inequality required only on `D`. -/
@[expose] def IsFixedFrameSub (f : ℝ × ℝ → ℝ → ℝ) (D : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ)
    (t₀ : ℝ) : Prop :=
  ∀ X : ℝ, ∃ ut uy uyy : ℝ × ℝ → ℝ,
    HasW21pDerivs (fun q => u (q.1, X + q.2)) ut uy uyy t₀ ∧
    ∀ᵐ q ∂(volume.restrict (quadrant t₀)), (q.1, X + q.2) ∈ D →
      ut q - uyy q - f (q.1, X + q.2) (u (q.1, X + q.2)) ≤ 0

/-- **Fixed-frame supersolution on a domain `D`**: as `IsFixedFrameSub` with
`v_t − v_yy ≥ f((t, x), v)` a.e. on `D`. -/
@[expose] def IsFixedFrameSuper (f : ℝ × ℝ → ℝ → ℝ) (D : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ)
    (t₀ : ℝ) : Prop :=
  ∀ X : ℝ, ∃ ut uy uyy : ℝ × ℝ → ℝ,
    HasW21pDerivs (fun q => u (q.1, X + q.2)) ut uy uyy t₀ ∧
    ∀ᵐ q ∂(volume.restrict (quadrant t₀)), (q.1, X + q.2) ∈ D →
      0 ≤ ut q - uyy q - f (q.1, X + q.2) (u (q.1, X + q.2))

/-- **Fixed-frame barrier subsolution** (`W^{2,1}_{∞,loc}`): as `IsFixedFrameSub` with `HasAEDerivs`
(derivatives bounded on compact subsets of each quadrant) in place of `HasW21pDerivs`. -/
@[expose] def IsFixedFrameAESub (f : ℝ × ℝ → ℝ → ℝ) (D : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ)
    (t₀ : ℝ) : Prop :=
  ∀ X : ℝ, ∃ ut uy uyy : ℝ × ℝ → ℝ,
    HasAEDerivs (fun q => u (q.1, X + q.2)) ut uy uyy t₀ ∧
    ∀ᵐ q ∂(volume.restrict (quadrant t₀)), (q.1, X + q.2) ∈ D →
      ut q - uyy q - f (q.1, X + q.2) (u (q.1, X + q.2)) ≤ 0

/-- **Fixed-frame barrier supersolution** (`W^{2,1}_{∞,loc}`). -/
@[expose] def IsFixedFrameAESuper (f : ℝ × ℝ → ℝ → ℝ) (D : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ)
    (t₀ : ℝ) : Prop :=
  ∀ X : ℝ, ∃ ut uy uyy : ℝ × ℝ → ℝ,
    HasAEDerivs (fun q => u (q.1, X + q.2)) ut uy uyy t₀ ∧
    ∀ᵐ q ∂(volume.restrict (quadrant t₀)), (q.1, X + q.2) ∈ D →
      0 ≤ ut q - uyy q - f (q.1, X + q.2) (u (q.1, X + q.2))

theorem isFixedFrameSub_of_aeSub {f : ℝ × ℝ → ℝ → ℝ} {D : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} {t₀ : ℝ}
    (hu : IsFixedFrameAESub f D u t₀) : IsFixedFrameSub f D u t₀ := fun X => by
  obtain ⟨ut, uy, uyy, hd, hi⟩ := hu X
  exact ⟨ut, uy, uyy, HasAEDerivs.hasW21pDerivs hd, hi⟩

theorem isFixedFrameSuper_of_aeSuper {f : ℝ × ℝ → ℝ → ℝ} {D : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} {t₀ : ℝ}
    (hu : IsFixedFrameAESuper f D u t₀) : IsFixedFrameSuper f D u t₀ := fun X => by
  obtain ⟨ut, uy, uyy, hd, hi⟩ := hu X
  exact ⟨ut, uy, uyy, HasAEDerivs.hasW21pDerivs hd, hi⟩

/-- A subsolution on `D'` is a subsolution on every `D ⊆ D'`. -/
theorem IsFixedFrameSub.mono {f : ℝ × ℝ → ℝ → ℝ} {D D' : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} {t₀ : ℝ}
    (hu : IsFixedFrameSub f D' u t₀) (hD : D ⊆ D') : IsFixedFrameSub f D u t₀ := fun X => by
  obtain ⟨ut, uy, uyy, hd, hi⟩ := hu X
  exact ⟨ut, uy, uyy, hd, by filter_upwards [hi] with q hq hqD using hq (hD hqD)⟩

/-- A supersolution on `D'` is a supersolution on every `D ⊆ D'`. -/
theorem IsFixedFrameSuper.mono {f : ℝ × ℝ → ℝ → ℝ} {D D' : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} {t₀ : ℝ}
    (hu : IsFixedFrameSuper f D' u t₀) (hD : D ⊆ D') : IsFixedFrameSuper f D u t₀ := fun X => by
  obtain ⟨ut, uy, uyy, hd, hi⟩ := hu X
  exact ⟨ut, uy, uyy, hd, by filter_upwards [hi] with q hq hqD using hq (hD hqD)⟩

/-- **The solution of the Cauchy problem is a fixed-frame sub- and supersolution** of
`n_t − n_xx = n(g(x − s(t)) − n)` on every domain, from every `t₀ > 0`
(field `IsCauchySol.strong`). -/
theorem cauchy_isFixedFrameSub_and_super {g s n₀ : ℝ → ℝ} {n : ℝ × ℝ → ℝ}
    (hn : IsCauchySol g s n₀ n) (D : Set (ℝ × ℝ)) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    IsFixedFrameSub (fun p z => z * (g (p.2 - s p.1) - z)) D n t₀ ∧
      IsFixedFrameSuper (fun p z => z * (g (p.2 - s p.1) - z)) D n t₀ := by
  refine ⟨fun X => ?_, fun X => ?_⟩ <;>
  · obtain ⟨vt, vy, vyy, hv, heq⟩ := hn.strong X t₀ ht₀
    refine ⟨vt, vy, vyy, hv, ?_⟩
    filter_upwards [heq] with q hq _
    rw [hq, sub_self]

end ReactionDiffusionLib.Cauchy
