/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.DancerHess.IndexStep

/-!
# The connecting orbit of the Dancer–Hess lemma (Lam–Lou, Lemma D.1.3, Step 4)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
Appendix D, Lemma D.1.3 (pp. 283–285). Steps 1–3 of the proof and the lemma relative to Step 4
are in `IndexStep` (`lem_D_1_3_of_step4`). This file proves Step 4 (`connectingOrbitStep4`, the
decreasing case; the increasing case is obtained in `lem_D_1_3_of_step4` from the reversed
cone) and hence Lemma D.1.3 itself (`lem_D_1_3`).

## The argument (book, Step 4)

Suppose that alternative (a) fails and that there are strict superequilibria `w ∈ Ĩ \ {u₂}`
arbitrarily close to `u₂`.

* Every strict superequilibrium `w ∈ Ĩ` satisfies `Sⁿ(w) → u₁` (`tendsto_iterate_of_strictSuper`):
  by Lemma D.1.2 (`tendsto_maximal_fixedPoint` on `[u₁, w]`) the orbit decreases to a fixed
  point `E ∈ [u₁, w]`; `E ≠ u₂` since `w ≠ u₂`, and `E ∉ Θ` by hypothesis (i), since `w >_K E`.
* Choose `δ₀ > 0` such that `u₂` is the only fixed point of `S` in `Ĩ` within distance `δ₀`
  of `u₂` (`exists_isolating_radius`). By continuity of the iterates at `u₂` there are strict
  superequilibria `w_k` whose first `k + 1` iterates stay in `B_{δ₀}(u₂)`; the exit times
  `n(k) > k` from the closed ball `B̄_{δ₀}(u₂)` exist because the orbits tend to `u₁`.
* The points `S^{n(k) − j}(S w_k)` (`j ∈ ℕ`) lie in the compact set `closure (S(Ĩ))`; one
  extraction in the compact product `ℕ → closure (S(Ĩ))` (Tychonoff, sequential compactness of
  a countable product of metric spaces) gives a backward orbit `(b_j)` with `S(b_{j+1}) = b_j`,
  `‖b₀ − u₂‖ ≥ δ₀` and `‖b_j − u₂‖ ≤ δ₀` for `j ≥ 1` (this replaces the book's diagonal
  extraction).
* `b_j` is not fixed (else `b_j = u₂`, hence `b₀ = u₂`), so `b_j` is a strict superequilibrium;
  `b_j` increases in `j` and converges (`AppC.exists_tendsto_of_monotone`) to a fixed point in
  `B̄_{δ₀}(u₂)`, that is, to `u₂`. Forward, `Sⁿ(b₀) → u₁`.

## Transcription points

* The book chooses `n(k) ≥ k` with `δ₁ ≤ ‖S^{n(k)}(w_k) − u₂‖ ≤ δ₀` (nested radii `δ_k` from the
  continuity of `S`), and uses that the backward limit lies in `B_{δ₀}(u₂)`. Here `n(k)` is the
  first exit time from the closed ball `B̄_{δ₀}(u₂)`, so all earlier iterates lie in that ball;
  this gives both `b₀ ≠ u₂` (no `δ₁` is needed) and the identification of the backward limit
  with `u₂`. The book's two successive extractions are one extraction in a product space.
* "`u₂` is the only fixed point in `B_{δ₀}(u₂)`": `δ₀` is chosen below the distance from `u₂`
  to the other fixed points (`exists_isolating_radius`), as in the book for `Θ = {θ}`.
* `S(C) ⊆ C` is not used: `S` maps `Ĩ` into `closure (S(Ĩ)) ⊆ Ĩ`, and Lemma D.1.2 is applied
  with `Ĩ` in place of `C`.

## Main results

* `ReactionDiffusionLib.LamLou.DancerHess.tendsto_iterate_of_strictSuper`
* `ReactionDiffusionLib.LamLou.DancerHess.exists_isolating_radius`
* `ReactionDiffusionLib.LamLou.DancerHess.connectingOrbitStep4`
* `ReactionDiffusionLib.LamLou.DancerHess.lem_D_1_3`
* `ReactionDiffusionLib.LamLou.DancerHess.lem_D_1_3_nonvacuous`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix D, Lemmas D.1.2 and D.1.3 and their proofs.
-/

public section

universe u

namespace ReactionDiffusionLib.LamLou.DancerHess

open Set Filter Topology Metric FixedPointIndex

section Step4

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K C : Set X} {S : X → X}

omit [NormedSpace ℝ X] in
/-- A strictly monotone map on `C` is strictly monotone on every subset of `C`. -/
theorem IsStrictlyMonotoneOn.mono_set {D : Set X} (hS : IsStrictlyMonotoneOn K C S)
    (hD : D ⊆ C) : IsStrictlyMonotoneOn K D S :=
  fun x hx y hy h => hS x (hD hx) y (hD hy) h

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- If `closure (S(I)) ⊆ I`, then `S` maps `I` into itself. -/
theorem mapsTo_of_closure_image_subset [TopologicalSpace X] {I : Set X}
    (hcl : closure (S '' I) ⊆ I) : MapsTo S I I :=
  fun _ hx => hcl (subset_closure (mem_image_of_mem S hx))

/-- **Lam–Lou, Lemma D.1.3, proof, Step 4 (forward limit).** If alternative (a) fails, every
strict superequilibrium `w ∈ Ĩ` satisfies `Sⁿ(w) → u₁`: by Lemma D.1.2 the orbit converges to
the maximal fixed point `E` of `[u₁, w]`; `E = u₂` would force `w = u₂`, and `E ∈ Θ` is
excluded by hypothesis (i) since `w >_K E`. -/
theorem tendsto_iterate_of_strictSuper (hK : IsCone K) (hS : IsStrictlyMonotoneOn K C S)
    (hcont : ContinuousOn S C) {u₁ u₂ : X} (hu₁ : u₁ ∈ C) (h₁₂ : u₂ - u₁ ∈ K)
    (hS₁ : S u₁ = u₁) (hc : IsCompact (closure (S '' orderInterval K C u₁ u₂)))
    (hcl : closure (S '' orderInterval K C u₁ u₂) ⊆ orderInterval K C u₁ u₂) {Θ : Finset X}
    (hi : ∀ θ ∈ Θ, ∀ x ∈ orderInterval K C u₁ u₂, (θ - x ∈ K \ {0} ∨ x - θ ∈ K \ {0}) →
      ¬ Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 θ))
    (hnoa : ∀ x ∈ orderInterval K C u₁ u₂, S x = x → x = u₁ ∨ x = u₂ ∨ x ∈ Θ)
    {w : X} (hw : w ∈ orderInterval K C u₁ u₂) (hsup : w - S w ∈ K \ {0}) :
    Tendsto (fun n : ℕ => S^[n] w) atTop (𝓝 u₁) := by
  set I := orderInterval K C u₁ u₂ with hIdef
  have hIC : I ⊆ C := orderInterval_subset u₁ u₂
  have hu₁I : u₁ ∈ I := ⟨hu₁, by simpa using AppC.zero_mem hK, h₁₂⟩
  have hmaps : MapsTo S I I := mapsTo_of_closure_image_subset hcl
  have hJcl : closure (S '' orderInterval K I u₁ w) ⊆ closure (S '' I) :=
    closure_mono (image_mono (orderInterval_subset u₁ w))
  obtain ⟨-, -, E, hE, hSE, -, hlim⟩ := tendsto_maximal_fixedPoint (C := I) hK
    (hS.mono_set hIC) hmaps (hcont.mono hIC) hu₁I hw
    (by rw [hS₁, sub_self]; exact AppC.zero_mem hK) hsup hw.2.1
    (hc.of_isClosed_subset isClosed_closure hJcl) (hJcl.trans hcl)
  have hwE : w = E → False := fun h => hsup.2 (show w - S w = 0 by rw [h, hSE, sub_self])
  rcases hnoa E hE.1 hSE with h | h | hEΘ
  · rwa [h] at hlim
  · refine (hwE ?_).elim
    have h0 : w - E = 0 := AppC.eq_zero_of_neg_mem hK hE.2.2 (by rw [neg_sub, h]; exact hw.2.2)
    exact sub_eq_zero.1 h0
  · exact (hi E hEΘ w hw (Or.inr ⟨hE.2.2, fun h0 => hwE (sub_eq_zero.1 h0)⟩) hlim).elim

omit [NormedSpace ℝ X] in
/-- If every fixed point of `S` in `I` lies in the finite set `{u₁, u₂} ∪ Θ` and `u₁ ≠ u₂`,
there is `δ₀ ∈ (0, ‖u₁ − u₂‖)` such that `u₂` is the only fixed point of `S` in `I` within
distance `δ₀` of `u₂`. -/
theorem exists_isolating_radius {I : Set X} {u₁ u₂ : X} {Θ : Finset X} (hne : u₁ ≠ u₂)
    (hnoa : ∀ x ∈ I, S x = x → x = u₁ ∨ x = u₂ ∨ x ∈ Θ) :
    ∃ δ₀ > 0, δ₀ < ‖u₁ - u₂‖ ∧ ∀ x ∈ I, S x = x → ‖x - u₂‖ ≤ δ₀ → x = u₂ := by
  classical
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ a ∈ insert u₁ Θ, a ≠ u₂ → δ < ‖a - u₂‖ := by
    refine (eventually_all_finset _).2 fun a _ => ?_
    by_cases ha : a = u₂
    · exact Eventually.of_forall fun _ h => (h ha).elim
    · have hpos : 0 < ‖a - u₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ha)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hpos)] with δ hδ _ using hδ
  obtain ⟨δ₀, hδ, hpos⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨δ₀, hpos, hδ u₁ (Finset.mem_insert_self _ _) hne, fun x hx hSx hxd => ?_⟩
  by_contra hxu
  have hmem : x ∈ insert u₁ Θ := by
    rcases hnoa x hx hSx with h | h | h
    · simp [h]
    · exact (hxu h).elim
    · simp [h]
  linarith [hδ x hmem hxu]

/-- **Lam–Lou, Lemma D.1.3, proof, Step 4: a backward orbit near `u₂`.** Under the hypotheses
of `ConnectingOrbitStep4`, with `δ₀` as in `exists_isolating_radius`, there is a sequence
`(b_j)` in `closure (S(Ĩ))` with `S(b_{j+1}) = b_j`, `‖b₀ − u₂‖ ≥ δ₀` and `‖b_j − u₂‖ ≤ δ₀`
for `j ≥ 1`. It is obtained from the exit times of the orbits of strict superequilibria close
to `u₂` by one extraction in the compact product `ℕ → closure (S(Ĩ))`. -/
theorem exists_backward_orbit (hK : IsCone K) (hS : IsStrictlyMonotoneOn K C S)
    (hcont : ContinuousOn S C) {u₁ u₂ : X} (hu₁ : u₁ ∈ C) (hu₂ : u₂ ∈ C) (h₁₂ : u₂ - u₁ ∈ K)
    (hS₁ : S u₁ = u₁) (hS₂ : S u₂ = u₂)
    (hc : IsCompact (closure (S '' orderInterval K C u₁ u₂)))
    (hcl : closure (S '' orderInterval K C u₁ u₂) ⊆ orderInterval K C u₁ u₂) {Θ : Finset X}
    (hi : ∀ θ ∈ Θ, ∀ x ∈ orderInterval K C u₁ u₂, (θ - x ∈ K \ {0} ∨ x - θ ∈ K \ {0}) →
      ¬ Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 θ))
    (hnoa : ∀ x ∈ orderInterval K C u₁ u₂, S x = x → x = u₁ ∨ x = u₂ ∨ x ∈ Θ)
    (hsup : ∀ δ > 0, ∃ w ∈ orderInterval K C u₁ u₂, w ≠ u₂ ∧ ‖w - u₂‖ < δ ∧
      w - S w ∈ K \ {0})
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδu : δ₀ < ‖u₁ - u₂‖) :
    ∃ b : ℕ → X, (∀ j, b j ∈ closure (S '' orderInterval K C u₁ u₂)) ∧
      (∀ j, S (b (j + 1)) = b j) ∧ δ₀ ≤ ‖b 0 - u₂‖ ∧ (∀ j, 1 ≤ j → ‖b j - u₂‖ ≤ δ₀) ∧
      (∀ j, b j - S (b j) ∈ K) := by
  classical
  set I := orderInterval K C u₁ u₂ with hIdef
  set L := closure (S '' I) with hLdef
  have hIC : I ⊆ C := orderInterval_subset u₁ u₂
  have hu₂I : u₂ ∈ I := ⟨hu₂, h₁₂, by simpa using AppC.zero_mem hK⟩
  have hmaps : MapsTo S I I := mapsTo_of_closure_image_subset hcl
  have hcontI : ContinuousOn S I := hcont.mono hIC
  have hSI : MapsTo S I L := fun _ hx => subset_closure (mem_image_of_mem S hx)
  have hmapsL : MapsTo S L L := fun _ hx => hSI (hcl hx)
  -- strict superequilibria whose first `k + 1` iterates stay in `B_{δ₀}(u₂)`
  have hnear : ∀ k : ℕ, ∃ w ∈ I, w - S w ∈ K \ {0} ∧ ∀ j ≤ k, ‖S^[j] (S w) - u₂‖ < δ₀ := by
    intro k
    have hev : ∀ᶠ x in 𝓝[I] u₂, ∀ j ∈ Finset.range (k + 1), S^[j] (S x) ∈ ball u₂ δ₀ := by
      refine (eventually_all_finset _).2 fun j _ => ?_
      have h := (hcontI.iterate hmaps (j + 1)) u₂ hu₂I
      rw [ContinuousWithinAt, Function.iterate_fixed hS₂ (j + 1)] at h
      filter_upwards [h (ball_mem_nhds u₂ hδ₀)] with x hx
      rwa [mem_preimage, Function.iterate_succ_apply] at hx
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
    obtain ⟨w, hwI, -, hwη, hw⟩ := hsup η hη
    refine ⟨w, hwI, hw, fun j hj => ?_⟩
    have := hball ⟨mem_ball.2 (by rwa [dist_eq_norm]), hwI⟩ j (Finset.mem_range.2 (by omega))
    rwa [mem_ball, dist_eq_norm] at this
  choose w hwI hwsup hwnear using hnear
  have hlimv : ∀ k, Tendsto (fun n : ℕ => S^[n] (S (w k))) atTop (𝓝 u₁) := fun k =>
    ((tendsto_add_atTop_iff_nat 1).2 (tendsto_iterate_of_strictSuper hK hS hcont hu₁ h₁₂ hS₁
      hc hcl hi hnoa (hwI k) (hwsup k))).congr fun n => Function.iterate_succ_apply _ _ _
  -- exit times from the closed ball `B̄_{δ₀}(u₂)`
  have hex : ∀ k, ∃ n, δ₀ < ‖S^[n] (S (w k)) - u₂‖ := fun k =>
    (((hlimv k).sub_const u₂).norm.eventually (lt_mem_nhds hδu)).exists
  set m : ℕ → ℕ := fun k => Nat.find (hex k) with hmdef
  have hm_spec : ∀ k, δ₀ < ‖S^[m k] (S (w k)) - u₂‖ := fun k => Nat.find_spec (hex k)
  have hm_min : ∀ k i, i < m k → ‖S^[i] (S (w k)) - u₂‖ ≤ δ₀ := fun k i h =>
    not_lt.1 (Nat.find_min (hex k) h)
  have hm_ge : ∀ k, k < m k := fun k => by
    by_contra h
    have h1 := hm_spec k
    have h2 := hwnear k (m k) (not_lt.1 h)
    linarith
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ → X, ∀ k j, a k j = S^[m k - j] (S (w k)) :=
    ⟨_, fun _ _ => rfl⟩
  have haL : ∀ k j, a k j ∈ L := fun k j => by
    rw [ha]
    exact hmapsL.iterate _ (hSI (hwI k))
  have ha_orbit : ∀ k j, j < m k → S (a k (j + 1)) = a k j := fun k j h => by
    rw [ha, ha, show m k - j = (m k - (j + 1)) + 1 by omega, Function.iterate_succ_apply']
  have ha0 : ∀ k, δ₀ < ‖a k 0 - u₂‖ := fun k => by
    rw [ha, Nat.sub_zero]
    exact hm_spec k
  have ha1 : ∀ k j, 1 ≤ j → ‖a k j - u₂‖ ≤ δ₀ := fun k j hj => by
    rw [ha]
    exact hm_min k _ (by have := hm_ge k; omega)
  have hasup : ∀ k j, a k j - S (a k j) ∈ K := fun k j => by
    rw [ha, ← Function.iterate_succ_apply]
    exact ((hS.mono_set hIC).iterate_strictSuper hmaps (hwI k) (hwsup k) _).1
  -- one extraction in the compact product `ℕ → L`
  obtain ⟨b, hb, φ, hφ, hlim⟩ := (isCompact_univ_pi fun _ : ℕ => hc).tendsto_subseq
    (x := a) fun k => mem_univ_pi.2 fun j => haL k j
  rw [tendsto_pi_nhds] at hlim
  have hbL : ∀ j, b j ∈ L := fun j => hb j (mem_univ j)
  have hlimS : ∀ j, Tendsto (fun k => S (a (φ k) j)) atTop (𝓝 (S (b j))) := fun j =>
    (hcontI (b j) (hcl (hbL j))).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hlim j, Eventually.of_forall fun k => hcl (haL _ _)⟩)
  refine ⟨b, hbL, fun j => ?_, ?_, fun j hj => ?_, fun j => ?_⟩
  · refine tendsto_nhds_unique (hlimS (j + 1)) ((hlim j).congr' ?_)
    filter_upwards [eventually_ge_atTop j] with k hk
    have := hφ.id_le k
    have := hm_ge (φ k)
    exact (ha_orbit _ _ (by simp only [id] at *; omega)).symm
  · exact ge_of_tendsto ((hlim 0).sub_const u₂).norm (Eventually.of_forall fun k => (ha0 _).le)
  · exact le_of_tendsto ((hlim j).sub_const u₂).norm (Eventually.of_forall fun k => ha1 _ _ hj)
  · exact (AppC.isClosed hK).mem_of_tendsto ((hlim j).sub (hlimS j))
      (Eventually.of_forall fun k => hasup _ _)

end Step4

/-- **Lam–Lou, Lemma D.1.3, proof, Step 4 (decreasing case).** The remaining statement
`ConnectingOrbitStep4` of `IndexStep` holds: if alternative (a) fails and there are strict
superequilibria `w ∈ Ĩ \ {u₂}` arbitrarily close to `u₂`, there is a strictly decreasing entire
orbit of `S` in `Ĩ` from `u₂` to `u₁`. The backward part is `exists_backward_orbit`, the forward
part is the orbit of its first point. -/
theorem connectingOrbitStep4 : ConnectingOrbitStep4.{u} := by
  intro X _ _ K C S u₁ u₂ Θ hK hS hcont hu₁ hu₂ h₁₂ hS₁ hS₂ hc hcl hi hnoa hsup
  set I := orderInterval K C u₁ u₂ with hIdef
  have hIC : I ⊆ C := orderInterval_subset u₁ u₂
  have hmaps : MapsTo S I I := mapsTo_of_closure_image_subset hcl
  have hne : u₁ ≠ u₂ := fun h => h₁₂.2 (by simp [h])
  obtain ⟨δ₀, hδ₀, hδu, hiso⟩ := exists_isolating_radius hne hnoa
  obtain ⟨b, hbL, hborb, hb0, hb1, hbK⟩ := exists_backward_orbit hK hS hcont hu₁ hu₂ h₁₂.1 hS₁
    hS₂ hc hcl hi hnoa hsup hδ₀ hδu
  have hbI : ∀ j, b j ∈ I := fun j => hcl (hbL j)
  -- no `b j` equals `u₂`, since `‖b₀ − u₂‖ ≥ δ₀ > 0`
  have hdown : ∀ n j, b (j + n) = u₂ → b j = u₂ := by
    intro n
    induction n with
    | zero => exact fun j h => h
    | succ n ih =>
      intro j h
      have h' := ih (j + 1) (by rw [show j + 1 + n = j + (n + 1) by omega]; exact h)
      rw [← hborb j, h', hS₂]
  have hbne : ∀ j, b j ≠ u₂ := fun j h => by
    have h0 := hdown j 0 (by simpa using h)
    rw [h0, sub_self, norm_zero] at hb0
    linarith
  -- every `b j` is a strict superequilibrium
  have hbsup1 : ∀ j, b (j + 1) - S (b (j + 1)) ∈ K \ {0} := fun j =>
    ⟨hbK _, fun h0 => hbne (j + 1)
      (hiso _ (hbI _) (sub_eq_zero.1 h0).symm (hb1 _ (by omega)))⟩
  have hbsup : ∀ j, b j - S (b j) ∈ K \ {0} := fun j => by
    have h := hS _ (hIC (hmaps (hbI (j + 1)))) _ (hIC (hbI (j + 1))) (hbsup1 j)
    rwa [hborb j] at h
  -- backward limit: `b` increases to a fixed point in `B̄_{δ₀}(u₂)`, that is, to `u₂`
  have hinc : ∀ j, b (j + 1) - b j ∈ K := fun j => by
    have h := (hbsup (j + 1)).1
    rwa [hborb j] at h
  have hbc : IsCompact (closure (range b)) :=
    hc.of_isClosed_subset isClosed_closure
      (closure_minimal (range_subset_iff.2 hbL) isClosed_closure)
  obtain ⟨z, hz, -⟩ := AppC.exists_tendsto_of_monotone hK hinc hbc
  have hzL : z ∈ closure (S '' I) := isClosed_closure.mem_of_tendsto hz (Eventually.of_forall hbL)
  have hSz : S z = z := by
    have h1 : Tendsto (fun j => S (b (j + 1))) atTop (𝓝 (S z)) :=
      ((hcont.mono hIC) z (hcl hzL)).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨(tendsto_add_atTop_iff_nat 1).2 hz, Eventually.of_forall fun j => hbI _⟩)
    exact tendsto_nhds_unique h1 (hz.congr fun j => (hborb j).symm)
  have hzd : ‖z - u₂‖ ≤ δ₀ :=
    le_of_tendsto (hz.sub_const u₂).norm (eventually_atTop.2 ⟨1, fun j hj => hb1 j hj⟩)
  have hzu : z = u₂ := hiso z (hcl hzL) hSz hzd
  -- forward limit
  have hfwd := tendsto_iterate_of_strictSuper hK hS hcont hu₁ h₁₂.1 hS₁ hc hcl hi hnoa (hbI 0)
    (hbsup 0)
  -- the entire orbit
  obtain ⟨y, hy⟩ : ∃ y : ℤ → X,
      ∀ n, y n = if 0 ≤ n then S^[n.toNat] (b 0) else b (-n).toNat := ⟨_, fun _ => rfl⟩
  have hyorb : ∀ n, S (y n) = y (n + 1) := by
    intro n
    rcases le_or_gt 0 n with h | h
    · rw [hy, hy, ite_eq_left h, ite_eq_left (by omega),
        show (n + 1).toNat = n.toNat + 1 by omega, Function.iterate_succ_apply']
    · have hb : y (n + 1) = b (-(n + 1)).toNat := by
        rw [hy]
        split_ifs with h'
        · rw [show (-(n + 1)).toNat = 0 by omega, show (n + 1).toNat = 0 by omega]
          rfl
        · rfl
      rw [hb, hy, ite_eq_right (by omega), show (-n).toNat = (-(n + 1)).toNat + 1 by omega, hborb]
  have hyI : ∀ n, y n ∈ I ∧ y n - S (y n) ∈ K \ {0} := by
    intro n
    rw [hy]
    split_ifs
    · exact ⟨hmaps.iterate _ (hbI 0),
        (hS.mono_set hIC).iterate_strictSuper hmaps (hbI 0) (hbsup 0) _⟩
    · exact ⟨hbI _, hbsup _⟩
  have hnfix : ∀ n, S (y n) ≠ y n := fun n h =>
    (hyI n).2.2 (show y n - S (y n) = 0 by rw [h, sub_self])
  refine ⟨y, fun n => (hyI n).1, hyorb, fun n => ⟨⟨(hyI (n + 1)).1.2.1, fun h0 => hnfix (n + 1)
    ?_⟩, ?_, ⟨(hyI n).1.2.2, fun h0 => hnfix n ?_⟩⟩, ?_, ?_⟩
  · rw [sub_eq_zero.1 h0, hS₁]
  · rw [← hyorb n]
    exact (hyI n).2
  · rw [← sub_eq_zero.1 h0, hS₂]
  · have ht : Tendsto (fun n : ℤ => n.toNat) atTop atTop :=
      tendsto_atTop_atTop.2 fun N => ⟨(N : ℤ), fun n hn => by omega⟩
    refine Tendsto.congr' ?_ (hfwd.comp ht)
    filter_upwards [eventually_ge_atTop 0] with n hn
    rw [hy, ite_eq_left hn]
    rfl
  · rw [hzu] at hz
    have ht : Tendsto (fun n : ℤ => (-n).toNat) atBot atTop :=
      tendsto_atBot_atTop.2 fun N => ⟨-(N : ℤ), fun n hn => by omega⟩
    refine Tendsto.congr' ?_ (hz.comp ht)
    filter_upwards [eventually_lt_atBot 0] with n hn
    rw [hy, ite_eq_right (by omega)]
    rfl

/-- **Lam–Lou, Lemma D.1.3 (Existence of a connecting orbit).** Let `u₁ <_K u₂` be isolated
fixed points of the strictly monotone continuous map `S`, `Ĩ = [u₁, u₂]`, `S(Ĩ)` with compact
closure in `Ĩ`, and `Θ ⊂ Ĩ \ {u₁, u₂}` a finite set of fixed points satisfying (i) and (ii).
Then (a) `S` has a fixed point in `Ĩ \ ({u₁, u₂} ∪ Θ)`, or (b) there is an increasing entire
orbit from `u₁` to `u₂`, or (c) there is a decreasing entire orbit from `u₂` to `u₁`.

This is `lem_D_1_3_of_step4` with Step 4 discharged by `connectingOrbitStep4`; see the
docstring of `IndexStep` for the readings of the hypotheses. -/
theorem lem_D_1_3 {X : Type u} [NormedAddCommGroup X]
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
    (∃ y : ℤ → X, IsDecreasingConnectingOrbit K C S u₁ u₂ y) :=
  lem_D_1_3_of_step4 connectingOrbitStep4 hK hC hS hcont hu₁ hu₂ hiso₁ hiso₂ h₁₂ hc hcl Θ hΘ hi
    hii

/-! ### Non-vacuity -/

private theorem isCone_Ici_zero_real : IsCone (Ici (0 : ℝ)) := by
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

/-- **Non-vacuity of Lemma D.1.3.** On `X = ℝ` with `K = C = [0, ∞)`, the map `S(x) = x²`,
`u₁ = 0`, `u₂ = 1` and `Θ = ∅` satisfy all hypotheses of `lem_D_1_3`. Alternatives (a) and (b)
fail (the only fixed points in `[0, 1]` are `0` and `1`, and `x² < x` on `(0, 1)`), so the lemma
yields alternative (c): a decreasing entire orbit from `1` to `0`. -/
theorem lem_D_1_3_nonvacuous :
    ∃ y : ℤ → ℝ, IsDecreasingConnectingOrbit (Ici 0) (Ici 0) (fun x : ℝ => x ^ 2) 0 1 y := by
  set S : ℝ → ℝ := fun x => x ^ 2 with hSdef
  have hIeq : orderInterval (Ici 0) (Ici 0) (0 : ℝ) 1 = Icc 0 1 := by
    ext x
    simp only [mem_orderInterval_iff, mem_Ici, sub_zero, sub_nonneg, mem_Icc]
    tauto
  have hSI : S '' orderInterval (Ici 0) (Ici 0) (0 : ℝ) 1 ⊆ Icc 0 1 := by
    rw [hIeq]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨by positivity, by simp only [S]; nlinarith [hx.1, hx.2]⟩
  have hfix : ∀ x : ℝ, S x = x → x = 0 ∨ x = 1 := fun x hx => by
    have h : x * (x - 1) = 0 := by
      simp only [S] at hx
      linear_combination hx
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have hS : IsStrictlyMonotoneOn (Ici 0) (Ici 0) S := by
    rintro x hx y hy ⟨h1, h2⟩
    simp only [mem_Ici, mem_singleton_iff] at hx hy h1 h2
    have hxy : x < y := lt_of_le_of_ne (by linarith) fun h => h2 (by rw [h, sub_self])
    have hpos : 0 < (y - x) * (y + x) := mul_pos (by linarith) (by linarith)
    refine ⟨?_, ?_⟩
    · simp only [S, mem_Ici]
      nlinarith
    · simp only [S, mem_singleton_iff]
      nlinarith
  have hiso : ∀ a : ℝ, (a = 0 ∨ a = 1) →
      IsIsolatedFixedPointIn S (orderInterval (Ici 0) (Ici 0) 0 1) a := by
    intro a ha
    refine ⟨by rcases ha with rfl | rfl <;> simp [S], 1 / 2, by norm_num, fun x _ hx hd => ?_⟩
    rw [Real.norm_eq_abs, abs_lt] at hd
    rcases hfix x hx with rfl | rfl <;> rcases ha with rfl | rfl <;>
      first | rfl | norm_num at hd
  rcases lem_D_1_3 (Θ := ∅) isCone_Ici_zero_real (convex_Ici 0) hS (by fun_prop)
      (mem_Ici.2 le_rfl) (mem_Ici.2 zero_le_one) (hiso 0 (Or.inl rfl)) (hiso 1 (Or.inr rfl))
      ⟨by norm_num, by norm_num⟩
      ((Metric.isBounded_Icc (0 : ℝ) 1).subset hSI).isCompact_closure
      (by rw [hIeq]; exact closure_minimal (hIeq ▸ hSI) isClosed_Icc) (by simp) (by simp)
      (by simp) with ha | hb | hc
  · obtain ⟨x, -, hx, h0, h1, -⟩ := ha
    rcases hfix x hx with h | h
    · exact (h0 h).elim
    · exact (h1 h).elim
  · obtain ⟨z, hzI, hzorb, hord, -, -⟩ := hb
    obtain ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, -⟩ := hord 0
    have hz1 := (hzI 0).2.2
    have hz2 : S (z 0) = z (0 + 1) := hzorb 0
    simp only [S, mem_Ici, mem_singleton_iff, sub_zero, sub_nonneg] at h0 h0' h1 h1' hz1 hz2
    have hpos : 0 < z 0 := lt_of_le_of_ne h0 (Ne.symm h0')
    have hlt : z 0 < z (0 + 1) := lt_of_le_of_ne (by linarith) fun h => h1' (by rw [h, sub_self])
    nlinarith
  · exact hc

end ReactionDiffusionLib.LamLou.DancerHess

end
